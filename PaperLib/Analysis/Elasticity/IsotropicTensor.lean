module

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import PaperLib.Topology.Maps.Proper
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Isotropic Tensor Functions, Spectral Invertibility, and Hilbert Monotonicity
Dimension-generic theory of permutation-symmetric vector functions and isotropic symmetric tensor
functions on real symmetric matrices `Sym(n)` and symmetric positive-definite matrices `Sym++(n)`,
including spectral well-definedness, reduced principal-value invertibility, global $C^1$
diffeomorphism criteria via Fréchet-derivative invertibility and coercivity, logarithmic-strain
transfer to `Sym++(n)`, and Frobenius/Euclidean monotonicity predicates.

## Main declarations
- `Elasticity.PosOrthant`, `Elasticity.PosDefMatrix`, `Elasticity.SymmMatrix`: domains `ℝ₊ⁿ`,
  `Sym++(n)`, and `Sym(n)`.
- `Elasticity.IsPermSymmVec`, `Elasticity.IsIsotropicTensorFun`, `Elasticity.IsSpectralTensorFun`,
  `Elasticity.isotropicTensorFun`: spectral tensor extension, symmetry, and isotropy predicates.
- `Elasticity.isotropicTensorFun_conj_orthogonal_diagonal`, `Elasticity.isotropicTensorFun_isSymm`,
  `Elasticity.isotropicTensorFun_conj_orthogonal`, `Elasticity.isotropicTensorFun_diagonal`,
  `Elasticity.isSpectralTensorFun_isotropicTensorFun`,
  `Elasticity.isIsotropicTensorFun_isotropicTensorFun`,
  `Elasticity.eq_isotropicTensorFun_of_isSpectralTensorFun`, `Elasticity.permMatrix_conj_diagonal`,
  `Elasticity.orthogonal_transpose_mem`, `Elasticity.isSymm_conj_diagonal`,
  `Elasticity.spectral_decomp_real`: well-definedness, uniqueness, and orthogonal spectral helpers.
- `Elasticity.injOn_isotropicTensorFun_posDef_iff`,
  `Elasticity.surjOn_isotropicTensorFun_posDef_iff`,
  `Elasticity.bijOn_isotropicTensorFun_posDef_iff`, `Elasticity.injOn_isotropicTensorFun_symm_iff`,
  `Elasticity.surjOn_isotropicTensorFun_symm_iff`, `Elasticity.bijOn_isotropicTensorFun_symm_iff`:
  reduced principal-value invertibility equivalences.
- `Elasticity.symmTensorMap`, `Elasticity.isSelfAdjoint_iff_isSymm`, `Elasticity.symmDiagCLM`,
  `Elasticity.symmDiagProjCLM`, `Elasticity.symmConjCLE`, `Elasticity.offDiagSymm`,
  `Elasticity.givensMatrix_mem_orthogonal`, `Elasticity.givensMatrix_conj_diagonal_eq`,
  `Elasticity.hasDerivAt_givensMatrix_conj_diagonal`,
  `Elasticity.contDiffOn_of_contDiffOn_symmTensorMap`,
  `Elasticity.fderiv_symmTensorMap_diag_of_mem_nhds`,
  `Elasticity.fderiv_symmTensorMap_offDiag_of_ne_of_mem_nhds`,
  `Elasticity.fderiv_symmTensorMap_offDiag_of_eq_of_mem_nhds`,
  `Elasticity.symm_decomp_diag_offDiag`, `Elasticity.isContDiffDiffeomorph_symmTensorMap`,
  `Elasticity.symmExpMap`, `Elasticity.symmLogMap`, `Elasticity.symmTensorMap_symmExpMap`,
  `Elasticity.exists_posDef_contDiff_inverse_of_comp_exp`,
  `Elasticity.exists_posDef_contDiff_inverse_of_posOrthant`: global $C^1$ diffeomorphism and
  logarithmic-strain invertibility theorems on `Sym(n)` and `Sym++(n)`.
- `Elasticity.IsHilbertMonotone`, `Elasticity.IsStrictHilbertMonotone`,
  `Elasticity.IsStrongHilbertMonotone`, `Elasticity.IsVectorMonotone`,
  `Elasticity.IsStrictVectorMonotone`, `Elasticity.IsStrongVectorMonotone`:
  matrix and vector monotonicity predicates, with `Fin 3` non-vacuity and sharpness witnesses.

## References

* Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
  *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat
  model and Rivlin's cube problem*, arXiv:2408.03821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity
noncomputable section
open Filter Function Matrix Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology
attribute [local instance] Matrix.frobenius_normedStarGroup

local instance instContinuousSMulSelfAdjoint {n : ℕ} :
    ContinuousSMul ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  continuous_smul := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

/-! ### Section 1: Domains, Permutation Symmetry, and Canonical Spectral Tensor Functions -/
section DomainsAndDefs

/-- The open positive orthant `{v : Fin n → ℝ | ∀ i, 0 < v i}` of principal stretches. -/
def PosOrthant (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, 0 < v i}
lemma posOrthant_def (n : ℕ) : PosOrthant n = {v | ∀ i, 0 < v i} := rfl
@[simp, grind =] lemma mem_posOrthant_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ PosOrthant n ↔ ∀ i, 0 < v i := Iff.rfl
/-- The cone `{U : Matrix (Fin n) (Fin n) ℝ | U.PosDef}` of symmetric positive-definite matrices. -/
def PosDefMatrix (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {U | U.PosDef}
lemma posDefMatrix_def (n : ℕ) : PosDefMatrix n = {U : Matrix (Fin n) (Fin n) ℝ | U.PosDef} := rfl
@[simp, grind =] lemma mem_posDefMatrix_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ PosDefMatrix n ↔ U.PosDef := Iff.rfl
/-- The real vector space `{U : Matrix (Fin n) (Fin n) ℝ | U.IsSymm}` of symmetric matrices. -/
def SymmMatrix (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {U | U.IsSymm}
lemma symmMatrix_def (n : ℕ) : SymmMatrix n = {U : Matrix (Fin n) (Fin n) ℝ | U.IsSymm} := rfl
@[simp, grind =] lemma mem_symmMatrix_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ SymmMatrix n ↔ U.IsSymm := Iff.rfl

/-- Permutation-equivariance of `f : (Fin n → ℝ) → (Fin n → ℝ)` on `D`:
`f (v ∘ σ) = f v ∘ σ` for all `σ : Equiv.Perm (Fin n)` and `v ∈ D`. -/
def IsPermSymmVec {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → f (v ∘ σ) = f v ∘ σ
lemma isPermSymmVec_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : Set (Fin n → ℝ)) :
    IsPermSymmVec f D =
      (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → f (v ∘ σ) = f v ∘ σ) := rfl
@[simp, grind =] lemma isPermSymmVec_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} : IsPermSymmVec f D ↔
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → f (v ∘ σ) = f v ∘ σ := Iff.rfl
private lemma comp_swap_eq_self {n : ℕ} {α : Type*} {v : Fin n → α} {i j : Fin n}
    (hij : v i = v j) : v ∘ Equiv.swap i j = v := by
  ext k; rcases eq_or_ne k i with rfl | hki
  · simp [hij]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
/-- A permutation-symmetric vector function preserves equal coordinates: if `v ∈ D` and
`v i = v j`, then `f v i = f v j`. -/
theorem IsPermSymmVec.apply_eq_of_eq {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} (hf : IsPermSymmVec f D) {v : Fin n → ℝ} (hv : v ∈ D)
    {i j : Fin n} (hij : v i = v j) : f v i = f v j := by
  simpa [comp_swap_eq_self hij] using congrFun (hf (Equiv.swap i j) v hv) i
/-- Isotropy of `Φ` on `D`: `Φ U` is symmetric for `U ∈ D`, and `Φ (Qᵀ * U * Q) = Qᵀ * Φ U * Q`
whenever `U ∈ D`, `Q ∈ O(n)`, and `Qᵀ * U * Q ∈ D`. -/
def IsIsotropicTensorFun {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ U ∈ D, (Φ U).IsSymm) ∧
    ∀ U ∈ D, ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      Qᵀ * U * Q ∈ D → Φ (Qᵀ * U * Q) = Qᵀ * Φ U * Q
lemma isIsotropicTensorFun_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsIsotropicTensorFun Φ D = ((∀ U ∈ D, (Φ U).IsSymm) ∧
      ∀ U ∈ D, ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Qᵀ * U * Q ∈ D → Φ (Qᵀ * U * Q) = Qᵀ * Φ U * Q) := rfl
@[simp, grind =] lemma isIsotropicTensorFun_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {D : Set (Matrix (Fin n) (Fin n) ℝ)} :
    IsIsotropicTensorFun Φ D ↔ (∀ U ∈ D, (Φ U).IsSymm) ∧
      ∀ U ∈ D, ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Qᵀ * U * Q ∈ D → Φ (Qᵀ * U * Q) = Qᵀ * Φ U * Q := Iff.rfl
/-- Spectral representation relation between `f` and `Φ` on `D`:
`Φ (Qᵀ * diag v * Q) = Qᵀ * diag (f v) * Q` whenever `Q ∈ O(n)` and `Qᵀ * diag v * Q ∈ D`. -/
def IsSpectralTensorFun {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ → Qᵀ * Matrix.diagonal v * Q ∈ D →
      Φ (Qᵀ * Matrix.diagonal v * Q) = Qᵀ * Matrix.diagonal (f v) * Q
lemma isSpectralTensorFun_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsSpectralTensorFun f Φ D = (∀ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ → Qᵀ * Matrix.diagonal v * Q ∈ D →
        Φ (Qᵀ * Matrix.diagonal v * Q) = Qᵀ * Matrix.diagonal (f v) * Q) := rfl
@[simp, grind =] lemma isSpectralTensorFun_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {D : Set (Matrix (Fin n) (Fin n) ℝ)} :
    IsSpectralTensorFun f Φ D ↔ ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ → Qᵀ * Matrix.diagonal v * Q ∈ D →
        Φ (Qᵀ * Matrix.diagonal v * Q) = Qᵀ * Matrix.diagonal (f v) * Q := Iff.rfl
/-- Canonical spectral tensor function induced by `f` on `Matrix (Fin n) (Fin n) ℝ`. -/
def isotropicTensorFun {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  @dite _ U.IsHermitian (Classical.propDecidable _)
    (fun hU ↦ (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (f hU.eigenvalues) *
      (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ) (fun _ ↦ 0)
lemma isotropicTensorFun_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Matrix (Fin n) (Fin n) ℝ) :
    isotropicTensorFun f U = @dite _ U.IsHermitian (Classical.propDecidable _)
      (fun hU ↦ (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (f hU.eigenvalues) *
        (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ) (fun _ ↦ 0) := rfl

end DomainsAndDefs

/-! ### Section 2: Spectral Well-Definedness, Isotropy, and Uniqueness -/

section WellDefinedness
/-- Conjugating a diagonal matrix by a permutation matrix permutes its diagonal entries. -/
theorem permMatrix_conj_diagonal {n : ℕ} (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal v * (Equiv.Perm.permMatrix ℝ σ)ᵀ =
      Matrix.diagonal (v ∘ σ) := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (σ.injective.ne hij)]

/-- The transpose of an orthogonal matrix lies in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem orthogonal_transpose_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ

/-- Orthogonal conjugation of a diagonal matrix is symmetric. -/
theorem isSymm_conj_diagonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (Qᵀ * Matrix.diagonal v * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Real spectral theorem written as `Qᵀ * Matrix.diagonal eigenvalues * Q`. -/
theorem spectral_decomp_real {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsHermitian) :
    U = ((hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ *
      Matrix.diagonal hU.eigenvalues * (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hU.spectral_theorem
private lemma exists_perm_of_orthogonal_conj_diagonal_eq {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} {v₁ v₂ : Fin n → ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (heq : Q₁ᵀ * Matrix.diagonal v₁ * Q₁ = Q₂ᵀ * Matrix.diagonal v₂ * Q₂) :
    ∃ σ : Equiv.Perm (Fin n), v₁ ∘ σ = v₂ := by
  let W : Matrix (Fin n) (Fin n) ℝ := Q₁ * Q₂ᵀ
  have hWW : W * Wᵀ = 1 := by
    dsimp [W]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q₂ᵀ Q₂, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₂, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₁]
  let uW : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨W, Wᵀ, hWW,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp ((Matrix.mem_orthogonalGroup_iff _ _).mpr hWW)⟩
  have hconj : Matrix.diagonal v₁ = uW.val * Matrix.diagonal v₂ * uW.val⁻¹ := by
    have h1 : Q₁ * (Q₁ᵀ * Matrix.diagonal v₁ * Q₁) * Q₁ᵀ = Matrix.diagonal v₁ := by
      calc Q₁ * (Q₁ᵀ * Matrix.diagonal v₁ * Q₁) * Q₁ᵀ =
            (Q₁ * Q₁ᵀ) * Matrix.diagonal v₁ * (Q₁ * Q₁ᵀ) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal v₁ := by
          rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hQ₁, Matrix.one_mul, Matrix.mul_one]
    rw [show uW.val⁻¹ = Wᵀ from by rw [← Matrix.coe_units_inv]; rfl,
      show uW.val = W from rfl, ← h1, heq]; dsimp [W]; simp [Matrix.mul_assoc]
  have hchar : (Matrix.diagonal v₁).charpoly = (Matrix.diagonal v₂).charpoly := by
    rw [hconj, Matrix.charpoly_units_conj]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hroots := congrArg Polynomial.roots hchar
  have hr : ∀ v : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (v i))).roots = Finset.univ.val.map v := fun v ↦ by
    rw [show (∏ i : Fin n, (Polynomial.X - Polynomial.C (v i))) =
        ((Finset.univ.val.map v).map fun a ↦ Polynomial.X - Polynomial.C a).prod by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [hr v₁, hr v₂] at hroots
  exact Function.exists_perm_of_map_univ_eq hroots.symm
private lemma conj_diagonal_eq_of_comm {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {v w : Fin n → ℝ} (himp : ∀ i j, v i = v j → w i = w j)
    (heq : Q₁ᵀ * Matrix.diagonal v * Q₁ = Q₂ᵀ * Matrix.diagonal v * Q₂) :
    Q₁ᵀ * Matrix.diagonal w * Q₁ = Q₂ᵀ * Matrix.diagonal w * Q₂ := by
  let W : Matrix (Fin n) (Fin n) ℝ := Q₁ * Q₂ᵀ
  have hQ₁_L := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₁
  have hQ₁_R := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₁
  have hQ₂_L := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₂
  have hQ₂_R := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₂
  have hcomm_v : Matrix.diagonal v * W = W * Matrix.diagonal v := by
    dsimp [W]; calc
      Matrix.diagonal v * (Q₁ * Q₂ᵀ) = Q₁ * (Q₁ᵀ * Matrix.diagonal v * Q₁) * Q₂ᵀ := by
        simp [← Matrix.mul_assoc, hQ₁_L]
      _ = Q₁ * (Q₂ᵀ * Matrix.diagonal v * Q₂) * Q₂ᵀ := by rw [heq]
      _ = (Q₁ * Q₂ᵀ) * Matrix.diagonal v := by simp [Matrix.mul_assoc, hQ₂_L]
  have hcomm_w : Matrix.diagonal w * W = W * Matrix.diagonal w := by
    ext i j; have hij := congrFun (congrFun hcomm_v i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW0 : W i j = 0
    · simp [hW0]
    · rw [himp i j (mul_right_cancel₀ hW0 (hij.trans (mul_comm _ _))), mul_comm]
  calc Q₁ᵀ * Matrix.diagonal w * Q₁ = Q₁ᵀ * (Matrix.diagonal w * W) * Q₂ := by
        dsimp [W]; simp [Matrix.mul_assoc, hQ₂_R]
    _ = Q₁ᵀ * (W * Matrix.diagonal w) * Q₂ := by rw [hcomm_w]
    _ = Q₂ᵀ * Matrix.diagonal w * Q₂ := by
      dsimp [W]; simp only [← Matrix.mul_assoc]; rw [hQ₁_R, Matrix.one_mul]

/-- Well-definedness of the spectral tensor extension: if `f` is permutation-symmetric on a
permutation-invariant domain `D`, then for every orthogonal `Q ∈ O(n)` and `v ∈ D`,
`isotropicTensorFun f (Qᵀ * diag v * Q) = Qᵀ * diag (f v) * Q`. -/
theorem isotropicTensorFun_conj_orthogonal_diagonal {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {D : Set (Fin n → ℝ)}
    (hf : IsPermSymmVec f D) (hD : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → v ∘ σ ∈ D)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : v ∈ D) :
    isotropicTensorFun f (Qᵀ * Matrix.diagonal v * Q) = Qᵀ * Matrix.diagonal (f v) * Q := by
  have hU : (Qᵀ * Matrix.diagonal v * Q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_conj_diagonal Q v)
  rw [isotropicTensorFun_def, dite_eq_left hU]
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ := orthogonal_transpose_mem hU.eigenvectorUnitary.prop
  have hspec : Q₀ᵀ * Matrix.diagonal hU.eigenvalues * Q₀ = Qᵀ * Matrix.diagonal v * Q := by
    simpa [Q₀] using (spectral_decomp_real hU).symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_orthogonal_conj_diagonal_eq hQ hQ₀ hspec.symm
  have heig : hU.eigenvalues ∈ D := hσ ▸ hD σ v hv
  obtain ⟨τ, hτ⟩ := exists_perm_of_orthogonal_conj_diagonal_eq hQ₀ hQ hspec
  let Q' : Matrix (Fin n) (Fin n) ℝ := (Equiv.Perm.permMatrix ℝ τ)ᵀ * Q
  have hQ' : Q' ∈ Matrix.orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _
    (orthogonal_transpose_mem (Matrix.permMatrix_mem_orthogonalGroup ℝ τ)) hQ
  have hdv : Qᵀ * Matrix.diagonal v * Q = Q'ᵀ * Matrix.diagonal hU.eigenvalues * Q' := by
    have hdiag_v : Matrix.diagonal v = (Equiv.Perm.permMatrix ℝ τ) *
        Matrix.diagonal hU.eigenvalues * (Equiv.Perm.permMatrix ℝ τ)ᵀ := by
      rw [permMatrix_conj_diagonal, hτ]
    calc Qᵀ * Matrix.diagonal v * Q
        = Qᵀ * ((Equiv.Perm.permMatrix ℝ τ) * Matrix.diagonal hU.eigenvalues *
            (Equiv.Perm.permMatrix ℝ τ)ᵀ) * Q := by conv_lhs => rw [hdiag_v]
      _ = Q'ᵀ * Matrix.diagonal hU.eigenvalues * Q' := by
          dsimp [Q']; rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
  have hdfv : Qᵀ * Matrix.diagonal (f v) * Q = Q'ᵀ * Matrix.diagonal (f hU.eigenvalues) * Q' := by
    have hdiag_fv : Matrix.diagonal (f v) = (Equiv.Perm.permMatrix ℝ τ) *
        Matrix.diagonal (f hU.eigenvalues) * (Equiv.Perm.permMatrix ℝ τ)ᵀ := by
      rw [permMatrix_conj_diagonal, ← hf τ hU.eigenvalues heig, hτ]
    calc Qᵀ * Matrix.diagonal (f v) * Q
        = Qᵀ * ((Equiv.Perm.permMatrix ℝ τ) * Matrix.diagonal (f hU.eigenvalues) *
            (Equiv.Perm.permMatrix ℝ τ)ᵀ) * Q := by conv_lhs => rw [hdiag_fv]
      _ = Q'ᵀ * Matrix.diagonal (f hU.eigenvalues) * Q' := by
          dsimp [Q']; rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
  have hres := conj_diagonal_eq_of_comm hQ₀ hQ' (fun _ _ h ↦ hf.apply_eq_of_eq heig h)
    (hspec.trans hdv)
  rw [← hdfv] at hres; simpa [Q₀] using hres

/-- For every `f` and `U`, `isotropicTensorFun f U` is symmetric. -/
theorem isotropicTensorFun_isSymm {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Matrix (Fin n) (Fin n) ℝ) : (isotropicTensorFun f U).IsSymm := by
  rw [isotropicTensorFun_def]
  by_cases hU : U.IsHermitian
  · rw [dite_eq_left hU]
    simpa using isSymm_conj_diagonal (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
      (f hU.eigenvalues)
  · rw [dite_eq_right hU]; exact Matrix.isSymm_zero

/-- Evaluation of `isotropicTensorFun f` on a diagonal matrix `diagonal v` when `v ∈ D`. -/
theorem isotropicTensorFun_diagonal {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} (hf : IsPermSymmVec f D)
    (hD : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → v ∘ σ ∈ D)
    {v : Fin n → ℝ} (hv : v ∈ D) :
    isotropicTensorFun f (Matrix.diagonal v) = Matrix.diagonal (f v) := by
  simpa using isotropicTensorFun_conj_orthogonal_diagonal hf hD (OneMemClass.one_mem _) hv

/-- Orthogonal conjugation equivariance of `isotropicTensorFun f` on Hermitian (symmetric) real
matrices whose eigenvalues lie in a permutation-invariant domain `D`. -/
theorem isotropicTensorFun_conj_orthogonal {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} (hf : IsPermSymmVec f D)
    (hD : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ D → v ∘ σ ∈ D)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsHermitian) (heig : hU.eigenvalues ∈ D)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    isotropicTensorFun f (Qᵀ * U * Q) = Qᵀ * isotropicTensorFun f U * Q := by
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ := orthogonal_transpose_mem hU.eigenvectorUnitary.prop
  have hU_eq : U = Q₀ᵀ * Matrix.diagonal hU.eigenvalues * Q₀ := spectral_decomp_real hU
  have hQUQ : Qᵀ * U * Q = (Q₀ * Q)ᵀ * Matrix.diagonal hU.eigenvalues * (Q₀ * Q) := by
    conv_lhs => rw [hU_eq]
    rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
  have h1 := isotropicTensorFun_conj_orthogonal_diagonal hf hD (Submonoid.mul_mem _ hQ₀ hQ) heig
  have h2 := isotropicTensorFun_conj_orthogonal_diagonal hf hD hQ₀ heig
  have h2' : Q₀ᵀ * Matrix.diagonal (f hU.eigenvalues) * Q₀ = isotropicTensorFun f U := by
    conv_rhs => rw [hU_eq]
    exact h2.symm
  calc isotropicTensorFun f (Qᵀ * U * Q)
      = (Q₀ * Q)ᵀ * Matrix.diagonal (f hU.eigenvalues) * (Q₀ * Q) := by rw [hQUQ, h1]
    _ = Qᵀ * (Q₀ᵀ * Matrix.diagonal (f hU.eigenvalues) * Q₀) * Q := by
      rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = Qᵀ * isotropicTensorFun f U * Q := by rw [h2']
private lemma posOrthant_perm_invariant (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (hv : v ∈ PosOrthant n) : v ∘ σ ∈ PosOrthant n := fun i ↦ hv (σ i)
private lemma posDef_conj_diagonal_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {v : Fin n → ℝ} :
    (Qᵀ * Matrix.diagonal v * Q).PosDef ↔ v ∈ PosOrthant n := by
  let uQ : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ⟩
  have hu : IsUnit Q := ⟨uQ, rfl⟩
  rw [show Qᵀ * Matrix.diagonal v * Q = star Q * Matrix.diagonal v * Q by
      simp [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial],
    hu.posDef_star_left_conjugate_iff, Matrix.posDef_diagonal_iff, mem_posOrthant_iff]

/-- On `SymmMatrix n`, `isotropicTensorFun f` satisfies `IsSpectralTensorFun f`. -/
theorem isSpectralTensorFun_isotropicTensorFun_symm {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPermSymmVec f Set.univ) :
    IsSpectralTensorFun f (isotropicTensorFun f) (SymmMatrix n) := fun _ v hQ _ ↦
  isotropicTensorFun_conj_orthogonal_diagonal hf (fun _ _ _ ↦ trivial) hQ (mem_univ v)

/-- On `PosDefMatrix n`, `isotropicTensorFun f` satisfies `IsSpectralTensorFun f`. -/
theorem isSpectralTensorFun_isotropicTensorFun {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPermSymmVec f (PosOrthant n)) :
    IsSpectralTensorFun f (isotropicTensorFun f) (PosDefMatrix n) := fun _ _ hQ hmem ↦
  isotropicTensorFun_conj_orthogonal_diagonal hf (posOrthant_perm_invariant n) hQ
    ((posDef_conj_diagonal_iff hQ).mp hmem)

/-- On `SymmMatrix n`, `isotropicTensorFun f` is an isotropic tensor function. -/
theorem isIsotropicTensorFun_isotropicTensorFun_symm {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPermSymmVec f Set.univ) :
    IsIsotropicTensorFun (isotropicTensorFun f) (SymmMatrix n) :=
  ⟨fun U _ ↦ isotropicTensorFun_isSymm f U, fun _ hU _ hQ _ ↦
    isotropicTensorFun_conj_orthogonal hf (fun _ _ _ ↦ trivial)
      (Matrix.isHermitian_iff_isSymm.mpr hU) trivial hQ⟩

/-- On `PosDefMatrix n`, `isotropicTensorFun f` is an isotropic tensor function. -/
theorem isIsotropicTensorFun_isotropicTensorFun {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsPermSymmVec f (PosOrthant n)) :
    IsIsotropicTensorFun (isotropicTensorFun f) (PosDefMatrix n) :=
  ⟨fun U _ ↦ isotropicTensorFun_isSymm f U, fun _ hU _ hQ _ ↦
    isotropicTensorFun_conj_orthogonal hf (posOrthant_perm_invariant n)
      hU.isHermitian (fun i ↦ hU.eigenvalues_pos i) hQ⟩

/-- Uniqueness of the spectral tensor extension: if `Φ` satisfies `IsSpectralTensorFun f Φ D` and
`f` is permutation-symmetric on `Dv`, then `Φ U = isotropicTensorFun f U` for every Hermitian
`U ∈ D` whose eigenvalues lie in `Dv`. -/
theorem eq_isotropicTensorFun_of_isSpectralTensorFun {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {D : Set (Matrix (Fin n) (Fin n) ℝ)} {Dv : Set (Fin n → ℝ)}
    (hf : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    (hspec : IsSpectralTensorFun f Φ D)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ D) (hUH : U.IsHermitian)
    (hU_eig : hUH.eigenvalues ∈ Dv) : Φ U = isotropicTensorFun f U := by
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ := orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
  have hU_eq : U = Q₀ᵀ * Matrix.diagonal hUH.eigenvalues * Q₀ := spectral_decomp_real hUH
  rw [hU_eq, hspec Q₀ hUH.eigenvalues hQ₀ (hU_eq ▸ hU),
    isotropicTensorFun_conj_orthogonal_diagonal hf hDv hQ₀ hU_eig]

end WellDefinedness

/-! ### Section 3: Principal-Value Invertibility Criteria on `Sym++(n)` and `Sym(n)` -/

section Invertibility
private lemma diagonal_injective {n : ℕ} :
    Function.Injective (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun (congrFun h i) i
private lemma injOn_isotropicTensorFun_of_injOn_perm_domain {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Dv : Set (Fin n → ℝ)}
    (hf : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    (hinj : Set.InjOn f Dv)
    {U₁ U₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : U₁.IsHermitian) (hH₂ : U₂.IsHermitian)
    (hv₁ : hH₁.eigenvalues ∈ Dv) (hv₂ : hH₂.eigenvalues ∈ Dv)
    (hEq : isotropicTensorFun f U₁ = isotropicTensorFun f U₂) : U₁ = U₂ := by
  let Q₁ : Matrix (Fin n) (Fin n) ℝ := (hH₁.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  let Q₂ : Matrix (Fin n) (Fin n) ℝ := (hH₂.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₁ := orthogonal_transpose_mem hH₁.eigenvectorUnitary.prop
  have hQ₂ := orthogonal_transpose_mem hH₂.eigenvectorUnitary.prop
  have hd₁ : U₁ = Q₁ᵀ * Matrix.diagonal hH₁.eigenvalues * Q₁ := spectral_decomp_real hH₁
  have hd₂ : U₂ = Q₂ᵀ * Matrix.diagonal hH₂.eigenvalues * Q₂ := spectral_decomp_real hH₂
  rw [hd₁, hd₂, isotropicTensorFun_conj_orthogonal_diagonal hf hDv hQ₁ hv₁,
    isotropicTensorFun_conj_orthogonal_diagonal hf hDv hQ₂ hv₂] at hEq
  obtain ⟨σ, hσ⟩ := exists_perm_of_orthogonal_conj_diagonal_eq hQ₁ hQ₂ hEq
  rw [← hf σ hH₁.eigenvalues hv₁] at hσ
  have hv_eq : hH₁.eigenvalues ∘ σ = hH₂.eigenvalues := hinj (hDv σ _ hv₁) hv₂ hσ
  let Q₂' : Matrix (Fin n) (Fin n) ℝ := (Equiv.Perm.permMatrix ℝ σ)ᵀ * Q₂
  have hQ₂' : Q₂' ∈ Matrix.orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _
    (orthogonal_transpose_mem (Matrix.permMatrix_mem_orthogonalGroup ℝ σ)) hQ₂
  have hd₂' : U₂ = Q₂'ᵀ * Matrix.diagonal hH₁.eigenvalues * Q₂' := by
    rw [hd₂, ← hv_eq, ← permMatrix_conj_diagonal hH₁.eigenvalues σ]
    simp [Q₂', Q₂, Matrix.mul_assoc]
  have hEq' : Q₁ᵀ * Matrix.diagonal (f hH₁.eigenvalues) * Q₁ =
      Q₂'ᵀ * Matrix.diagonal (f hH₁.eigenvalues) * Q₂' := by
    rw [hEq, ← hv_eq, hf σ hH₁.eigenvalues hv₁, ← permMatrix_conj_diagonal (f hH₁.eigenvalues) σ]
    simp [Q₂', Q₂, Matrix.mul_assoc]
  rw [hd₁, hd₂']
  refine conj_diagonal_eq_of_comm hQ₁ hQ₂' (fun i j hfvij ↦ ?_) hEq'
  have hswap_fv : f (hH₁.eigenvalues ∘ Equiv.swap i j) = f hH₁.eigenvalues :=
    (hf (Equiv.swap i j) hH₁.eigenvalues hv₁).trans (comp_swap_eq_self hfvij)
  simpa using (congrFun (hinj (hDv _ _ hv₁) hv₁ hswap_fv) i).symm

/-- Injectivity equivalence on `PosDefMatrix n`. -/
theorem injOn_isotropicTensorFun_posDef_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f (PosOrthant n)) :
    Set.InjOn (isotropicTensorFun f) (PosDefMatrix n) ↔ Set.InjOn f (PosOrthant n) := by
  refine ⟨fun hinj v₁ hv₁ v₂ hv₂ hfv ↦ ?_, fun hinj U₁ hU₁ U₂ hU₂ hEq ↦
    injOn_isotropicTensorFun_of_injOn_perm_domain hf (posOrthant_perm_invariant n) hinj
      hU₁.isHermitian hU₂.isHermitian (fun i ↦ hU₁.eigenvalues_pos i)
      (fun i ↦ hU₂.eigenvalues_pos i) hEq⟩
  refine diagonal_injective (hinj (Matrix.posDef_diagonal_iff.mpr hv₁)
    (Matrix.posDef_diagonal_iff.mpr hv₂) ?_)
  rw [isotropicTensorFun_diagonal hf (posOrthant_perm_invariant n) hv₁,
    isotropicTensorFun_diagonal hf (posOrthant_perm_invariant n) hv₂, hfv]

/-- Injectivity equivalence on `SymmMatrix n`. -/
theorem injOn_isotropicTensorFun_symm_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f Set.univ) :
    Set.InjOn (isotropicTensorFun f) (SymmMatrix n) ↔ Set.InjOn f Set.univ := by
  refine ⟨fun hinj v₁ hv₁ v₂ hv₂ hfv ↦ ?_, fun hinj U₁ hU₁ U₂ hU₂ hEq ↦
    injOn_isotropicTensorFun_of_injOn_perm_domain hf (fun _ _ _ ↦ trivial) hinj
      (Matrix.isHermitian_iff_isSymm.mpr hU₁) (Matrix.isHermitian_iff_isSymm.mpr hU₂)
      trivial trivial hEq⟩
  refine diagonal_injective (hinj (Matrix.isSymm_diagonal v₁) (Matrix.isSymm_diagonal v₂) ?_)
  rw [isotropicTensorFun_diagonal hf (fun _ _ _ ↦ trivial) hv₁,
    isotropicTensorFun_diagonal hf (fun _ _ _ ↦ trivial) hv₂, hfv]
private lemma surjOn_isotropicTensorFun_iff_perm_domain {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {D : Set (Matrix (Fin n) (Fin n) ℝ)} {Dv : Set (Fin n → ℝ)}
    (hf : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    (hD_symm : D ⊆ SymmMatrix n)
    (hD_eig : ∀ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ D),
      (Matrix.isHermitian_iff_isSymm.mpr (hD_symm hU)).eigenvalues ∈ Dv)
    (hD_conj : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ → v ∈ Dv → Qᵀ * Matrix.diagonal v * Q ∈ D) :
    Set.SurjOn (isotropicTensorFun f) D (SymmMatrix n) ↔ Set.SurjOn f Dv Set.univ := by
  refine ⟨fun hsurj w _ ↦ ?_, fun hsurj S hS ↦ ?_⟩
  · obtain ⟨U, hU, hSU⟩ := hsurj (Matrix.isSymm_diagonal w)
    set hUH := Matrix.isHermitian_iff_isSymm.mpr (hD_symm hU)
    let Q : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
    let ev : Fin n → ℝ := hUH.eigenvalues
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
    have hv : ev ∈ Dv := hD_eig U hU
    have hU_eq : U = Qᵀ * Matrix.diagonal ev * Q := spectral_decomp_real hUH
    rw [hU_eq, isotropicTensorFun_conj_orthogonal_diagonal hf hDv hQ hv] at hSU
    have hSU' : Qᵀ * Matrix.diagonal (f ev) * Q =
        (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal w * 1 := by simpa using hSU
    obtain ⟨σ, hσ⟩ := exists_perm_of_orthogonal_conj_diagonal_eq hQ (OneMemClass.one_mem _) hSU'
    exact ⟨ev ∘ σ, hDv σ _ hv, (hf σ ev hv).trans hσ⟩
  · set hSH := Matrix.isHermitian_iff_isSymm.mpr hS
    let Q : Matrix (Fin n) (Fin n) ℝ := (hSH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      orthogonal_transpose_mem hSH.eigenvectorUnitary.prop
    obtain ⟨v, hv, hfv⟩ := hsurj (mem_univ hSH.eigenvalues)
    refine ⟨Qᵀ * Matrix.diagonal v * Q, hD_conj Q v hQ hv, ?_⟩
    rw [isotropicTensorFun_conj_orthogonal_diagonal hf hDv hQ hv, hfv]
    exact (spectral_decomp_real hSH).symm

/-- Surjectivity equivalence on `PosDefMatrix n`. -/
theorem surjOn_isotropicTensorFun_posDef_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f (PosOrthant n)) :
    Set.SurjOn (isotropicTensorFun f) (PosDefMatrix n) (SymmMatrix n) ↔
      Set.SurjOn f (PosOrthant n) Set.univ :=
  surjOn_isotropicTensorFun_iff_perm_domain hf (posOrthant_perm_invariant n)
    (fun _ hU ↦ Matrix.isHermitian_iff_isSymm.mp hU.isHermitian)
    (fun _ hU i ↦ hU.eigenvalues_pos i) (fun _ _ hQ hv ↦ (posDef_conj_diagonal_iff hQ).mpr hv)

/-- Surjectivity equivalence on `SymmMatrix n`. -/
theorem surjOn_isotropicTensorFun_symm_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f Set.univ) :
    Set.SurjOn (isotropicTensorFun f) (SymmMatrix n) (SymmMatrix n) ↔
      Set.SurjOn f Set.univ Set.univ :=
  surjOn_isotropicTensorFun_iff_perm_domain hf (fun _ _ _ ↦ trivial)
    Subset.rfl (fun _ _ ↦ trivial) (fun Q v _ _ ↦ isSymm_conj_diagonal Q v)

/-- Bijectivity equivalence on `PosDefMatrix n`. -/
theorem bijOn_isotropicTensorFun_posDef_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f (PosOrthant n)) :
    Set.BijOn (isotropicTensorFun f) (PosDefMatrix n) (SymmMatrix n) ↔
      Set.BijOn f (PosOrthant n) Set.univ := by
  have hmaps : Set.MapsTo (isotropicTensorFun f) (PosDefMatrix n) (SymmMatrix n) :=
    fun U _ ↦ isotropicTensorFun_isSymm f U
  simp only [Set.BijOn, mapsTo_univ]
  rw [and_iff_right hmaps, and_iff_right (trivial : True),
    injOn_isotropicTensorFun_posDef_iff hf, surjOn_isotropicTensorFun_posDef_iff hf]

/-- Bijectivity equivalence on `SymmMatrix n`. -/
theorem bijOn_isotropicTensorFun_symm_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f Set.univ) :
    Set.BijOn (isotropicTensorFun f) (SymmMatrix n) (SymmMatrix n) ↔
      Set.BijOn f Set.univ Set.univ := by
  have hmaps : Set.MapsTo (isotropicTensorFun f) (SymmMatrix n) (SymmMatrix n) :=
    fun U _ ↦ isotropicTensorFun_isSymm f U
  simp only [Set.BijOn, mapsTo_univ]
  rw [and_iff_right hmaps, and_iff_right (trivial : True),
    injOn_isotropicTensorFun_symm_iff hf, surjOn_isotropicTensorFun_symm_iff hf]

end Invertibility

/-! ### Section 4: Global $C^1$ Diffeomorphisms on `Sym(n)` and `Sym++(n)` -/

section GlobalDiffeomorph

/-- For a real square matrix `A`, `IsSelfAdjoint A` holds if and only if `A` is symmetric. -/
theorem isSelfAdjoint_iff_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsSelfAdjoint A ↔ A.IsSymm :=
  Matrix.isHermitian_iff_isSelfAdjoint.symm.trans Matrix.isHermitian_iff_isSymm

/-- Symmetric-subspace lifting of `isotropicTensorFun f` to
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmTensorMap {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨isotropicTensorFun f S.val, isSelfAdjoint_iff_isSymm.mpr (isotropicTensorFun_isSymm f S.val)⟩
lemma symmTensorMap_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symmTensorMap f S = ⟨isotropicTensorFun f S.val,
      isSelfAdjoint_iff_isSymm.mpr (isotropicTensorFun_isSymm f S.val)⟩ := rfl
@[simp, grind =] lemma coe_symmTensorMap {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symmTensorMap f S : Matrix (Fin n) (Fin n) ℝ) = isotropicTensorFun f S.val := rfl

/-- Continuous linear embedding `v ↦ Matrix.diagonal v` into
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmDiagCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟨Matrix.diagonal v, isSelfAdjoint_iff_isSymm.mpr
        (Matrix.isSymm_diagonal v)⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.diagonal_add u v).symm
      map_smul' := fun r v ↦ Subtype.ext (Matrix.diagonal_smul r v) }

/-- Coercion of `symmDiagCLM n v` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp] theorem coe_symmDiagCLM {n : ℕ} (v : Fin n → ℝ) :
    (symmDiagCLM n v : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal v := rfl

/-- Continuous linear projection taking a real symmetric matrix to its diagonal entries. -/
def symmDiagProjCLM (n : ℕ) : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n → ℝ) :=
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
  LinearMap.toContinuousLinearMap
    { toFun := fun S i ↦ S.val i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Componentwise evaluation of `symmDiagProjCLM`. -/
@[simp] theorem symmDiagProjCLM_apply {n : ℕ} (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (i : Fin n) : symmDiagProjCLM n S i = S.val i i := rfl

/-- Orthogonal conjugation `S ↦ Qᵀ * S * Q` as a continuous linear equivalence on
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmConjCLE {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ≃L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
  have hL := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hR := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun S ↦ ⟨Qᵀ * S.val * Q, isSelfAdjoint_iff_isSymm.mpr <| by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSelfAdjoint_iff_isSymm.mp S.property).eq, Matrix.mul_assoc]⟩
      map_add' := fun A B ↦ Subtype.ext <| by
        simp [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A ↦ Subtype.ext <| by simp
      invFun := fun S ↦ ⟨Q * S.val * Qᵀ, isSelfAdjoint_iff_isSymm.mpr <| by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSelfAdjoint_iff_isSymm.mp S.property).eq, Matrix.mul_assoc]⟩
      left_inv := fun S ↦ Subtype.ext <| by
        change Q * (Qᵀ * S.val * Q) * Qᵀ = S.val
        simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
        rw [Matrix.mul_assoc, hL, Matrix.mul_one]
      right_inv := fun S ↦ Subtype.ext <| by
        change Qᵀ * (Q * S.val * Qᵀ) * Q = S.val
        simp only [← Matrix.mul_assoc, hR, Matrix.one_mul]
        rw [Matrix.mul_assoc, hR, Matrix.mul_one] }

/-- Coercion of `symmConjCLE Q hQ S` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp] theorem coe_symmConjCLE {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symmConjCLE Q hQ S : Matrix (Fin n) (Fin n) ℝ) = Qᵀ * S.val * Q := rfl

/-- Symmetric off-diagonal elementary matrix `E_{i j} + E_{j i}` in
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def offDiagSymm {n : ℕ} (i j : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.single i j 1 + Matrix.single j i 1, isSelfAdjoint_iff_isSymm.mpr <| by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
      add_comm]⟩

/-- Coercion of `offDiagSymm i j` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp] theorem coe_offDiagSymm {n : ℕ} (i j : Fin n) :
    (offDiagSymm i j : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.single i j 1 + Matrix.single j i 1 := rfl

/-- For `i ≠ j` and any `θ : ℝ`, the planar Givens rotation
`Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ)` lies in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem givensMatrix_mem_orthogonal {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine Matrix.givensMatrix_mem_unitaryGroup hij ?_
  simpa only [Real.norm_eq_abs, sq_abs] using Real.cos_sq_add_sin_sq θ

/-- Orthogonal conjugation of `Matrix.diagonal v` by a real planar Givens rotation
`Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ)` for `i ≠ j`. -/
theorem givensMatrix_conj_diagonal_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (v : Fin n → ℝ) (θ : ℝ) :
    (Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ * Matrix.diagonal v *
        Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ) =
      Matrix.diagonal v +
        ((v j - v i) * Real.sin θ ^ 2) •
          Matrix.diagonal (Pi.single i (1 : ℝ) - Pi.single j 1) +
        ((v i - v j) * Real.cos θ * Real.sin θ) •
          (Matrix.single i j 1 + Matrix.single j i 1) := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ)
  have hGii : G i i = Real.cos θ := Matrix.givensMatrix_apply_pp i j _ _
  have hGij : G i j = Real.sin θ := Matrix.givensMatrix_apply_pq hij _ _
  have hGji : G j i = -Real.sin θ := by
    simpa only [star_trivial] using Matrix.givensMatrix_apply_qp hij (Real.cos θ) (Real.sin θ)
  have hGjj : G j j = Real.cos θ := by
    simpa only [star_trivial] using Matrix.givensMatrix_apply_qq hij (Real.cos θ) (Real.sin θ)
  have hG_row : ∀ {a b : Fin n}, a ≠ i → a ≠ j → G a b = if a = b then 1 else 0 := fun ha hb ↦
    Matrix.givensMatrix_apply_of_ne_row ha hb _ _ _
  have hGi0 : ∀ {b : Fin n}, b ≠ i → b ≠ j → G i b = 0 := fun h1 h2 ↦ by
    dsimp [G]; rw [Matrix.givensMatrix_apply_of_ne_col h1 h2, ite_eq_right fun h ↦ h1 h.symm]
  have hGj0 : ∀ {b : Fin n}, b ≠ i → b ≠ j → G j b = 0 := fun h1 h2 ↦ by
    dsimp [G]; rw [Matrix.givensMatrix_apply_of_ne_col h1 h2, ite_eq_right fun h ↦ h2 h.symm]
  have hsum : ∀ r s : Fin n, (∑ k : Fin n, G k r * (v k * G k s)) =
      G i r * (v i * G i s) + G j r * (v j * G j s) +
        if r = s ∧ r ≠ i ∧ r ≠ j then v r else 0 := fun r s ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← add_assoc]
    congr 1; split_ifs with hrs
    · rw [Finset.sum_eq_single r (fun k hk hkr ↦ by
          have hk1 := Finset.mem_erase.mp hk; have hk2 := Finset.mem_erase.mp hk1.2
          simp only [hG_row hk2.1 hk1.1, hkr, ↓reduceIte, zero_mul])
        (fun hmem ↦ False.elim <| hmem <| Finset.mem_erase.mpr ⟨hrs.2.2,
          Finset.mem_erase.mpr ⟨hrs.2.1, Finset.mem_univ r⟩⟩)]
      simp only [← hrs.1, hG_row hrs.2.1 hrs.2.2, ↓reduceIte, one_mul, mul_one]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.mp hk; have hk2 := Finset.mem_erase.mp hk1.2
      rw [hG_row hk2.1 hk1.1, hG_row hk2.1 hk1.1]
      by_cases hkr : k = r
      · by_cases hks : k = s
        · exact False.elim (hrs ⟨hkr.symm.trans hks, hkr ▸ hk2.1, hkr ▸ hk1.1⟩)
        · simp only [hks, ↓reduceIte, mul_zero]
      · simp only [hkr, ↓reduceIte, zero_mul]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext r s; rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
  change (∑ k : Fin n, G k r * (v k * G k s)) = _
  rw [hsum r s]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hsi : s = i <;> by_cases hsj : s = j
  all_goals
    try exact absurd (hri.symm.trans hrj) hij
    try exact absurd (hsi.symm.trans hsj) hij
  · rw [hri, hsi]; simp [hGii, hGji, hij, hij.symm]; linear_combination v i * htrig
  · rw [hri, hsj]; simp [hGii, hGij, hGji, hGjj, hij, hij.symm]; ring
  · rw [hri]; simp [hGi0 hsi hsj, hGj0 hsi hsj, Ne.symm hsi, Ne.symm hsj, hij]
  · rw [hrj, hsi]; simp [hGii, hGij, hGji, hGjj, hij, hij.symm]; ring
  · rw [hrj, hsj]; simp [hGij, hGjj, hij, hij.symm]; linear_combination v j * htrig
  · rw [hrj]; simp [hGi0 hsi hsj, hGj0 hsi hsj, Ne.symm hsi, Ne.symm hsj, hij.symm]
  · rw [hsi]; simp [hGi0 hri hrj, hGj0 hri hrj, hri, hrj, Ne.symm hri, Ne.symm hrj]
  · rw [hsj]; simp [hGi0 hri hrj, hGj0 hri hrj, hri, hrj, Ne.symm hri, Ne.symm hrj]
  · rw [hGi0 hri hrj, hGi0 hsi hsj, hGj0 hri hrj, hGj0 hsi hsj]
    by_cases hrs : r = s
    · simp [hrs, hsi, hsj, Ne.symm hsi, Ne.symm hsj]
    · simp [hrs, hri, hrj, Ne.symm hri, Ne.symm hrj]

/-- Derivative at `θ = 0` of orthogonal conjugation of `Matrix.diagonal v` by a planar Givens
rotation `Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ)` (`i ≠ j`). -/
theorem hasDerivAt_givensMatrix_conj_diagonal {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (v : Fin n → ℝ) :
    HasDerivAt
      (fun θ : ℝ ↦ (⟨(Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ *
          Matrix.diagonal v * Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ),
        isSelfAdjoint_iff_isSymm.mpr (isSymm_conj_diagonal _ _)⟩ :
          selfAdjoint (Matrix (Fin n) (Fin n) ℝ)))
      ((v i - v j) • offDiagSymm i j) 0 := by
  have hcurve : ∀ θ : ℝ,
      (⟨(Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ *
          Matrix.diagonal v * Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ),
        isSelfAdjoint_iff_isSymm.mpr (isSymm_conj_diagonal _ _)⟩ :
          selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) =
        symmDiagCLM n v +
          ((v j - v i) * (Real.sin θ) ^ 2) • symmDiagCLM n (Pi.single i 1 - Pi.single j 1) +
          ((v i - v j) * Real.cos θ * Real.sin θ) • offDiagSymm i j := fun θ ↦
    Subtype.ext (givensMatrix_conj_diagonal_eq hij v θ)
  simp_rw [hcurve]
  have h1 : HasDerivAt (fun θ : ℝ ↦ (v j - v i) * (Real.sin θ) ^ 2) 0 0 := by
    simpa using ((Real.hasDerivAt_sin 0).pow 2).const_mul (v j - v i)
  have h2 : HasDerivAt (fun θ : ℝ ↦ (v i - v j) * Real.cos θ * Real.sin θ) (v i - v j) 0 := by
    rw [show (fun θ : ℝ ↦ (v i - v j) * Real.cos θ * Real.sin θ) =
        fun θ ↦ (v i - v j) * (Real.cos θ * Real.sin θ) from funext fun _ ↦ mul_assoc _ _ _]
    simpa using ((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_sin 0)).const_mul (v i - v j)
  have hd := ((hasDerivAt_const (0 : ℝ) (symmDiagCLM n v)).add
    (h1.smul_const (symmDiagCLM n (Pi.single i 1 - Pi.single j 1)))).add
    (h2.smul_const (offDiagSymm i j))
  simpa only [zero_smul, add_zero, zero_add] using
    (show HasDerivAt (fun θ : ℝ ↦ symmDiagCLM n v +
        ((v j - v i) * (Real.sin θ) ^ 2) • symmDiagCLM n (Pi.single i 1 - Pi.single j 1) +
        ((v i - v j) * Real.cos θ * Real.sin θ) • offDiagSymm i j) _ 0 from hd)

/-- If `symmTensorMap f` is $C^1$ on a domain `DU` receiving `symmDiagCLM n Dv` and `f` is
permutation-symmetric on the permutation-invariant domain `Dv`, then `f` is $C^1$ on `Dv`. -/
theorem contDiffOn_of_contDiffOn_symmTensorMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Dv : Set (Fin n → ℝ)} {DU : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))}
    (hf_symm : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    (hmaps : Set.MapsTo (symmDiagCLM n) Dv DU)
    (hcont : ContDiffOn ℝ 1 (symmTensorMap f) DU) :
    ContDiffOn ℝ 1 f Dv := by
  refine ((symmDiagProjCLM n).contDiff.comp_contDiffOn
    (hcont.comp (symmDiagCLM n).contDiff.contDiffOn hmaps)).congr fun v hv ↦ ?_
  ext k
  change f v k = (symmTensorMap f (symmDiagCLM n v)).val k k
  rw [coe_symmTensorMap, coe_symmDiagCLM, isotropicTensorFun_diagonal hf_symm hDv hv,
    Matrix.diagonal_apply_eq]

/-- Diagonal action of `fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)` on diagonal increments
when `symmTensorMap f` and `f` are differentiable at `symmDiagCLM n x` and `x`, respectively,
and `Dv ∈ 𝓝 x`. -/
theorem fderiv_symmTensorMap_diag_of_mem_nhds {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Dv : Set (Fin n → ℝ)} (hf_symm : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    {x : Fin n → ℝ} (hx_nhds : Dv ∈ 𝓝 x) (hf_diff : DifferentiableAt ℝ f x)
    (hS_diff : DifferentiableAt ℝ (symmTensorMap f) (symmDiagCLM n x)) (h : Fin n → ℝ) :
    fderiv ℝ (symmTensorMap f) (symmDiagCLM n x) (symmDiagCLM n h) =
      symmDiagCLM n (fderiv ℝ f x h) := by
  have hev : (symmTensorMap f) ∘ (symmDiagCLM n) =ᶠ[𝓝 x] (symmDiagCLM n) ∘ f := by
    filter_upwards [hx_nhds] with v hv
    exact Subtype.ext (isotropicTensorFun_diagonal hf_symm hDv hv)
  have hd1 := hS_diff.hasFDerivAt.comp x (symmDiagCLM n).hasFDerivAt
  have hd2 := (symmDiagCLM n).hasFDerivAt.comp x hf_diff.hasFDerivAt
  exact DFunLike.congr_fun (hd1.unique (hd2.congr_of_eventuallyEq hev)) h

/-- Off-diagonal eigenvector property of `fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)` for
distinct principal values `x i ≠ x j` (`i ≠ j`) with `x ∈ Dv`. -/
theorem fderiv_symmTensorMap_offDiag_of_ne_of_mem_nhds {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Dv : Set (Fin n → ℝ)} (hf_symm : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    {x : Fin n → ℝ} (hx : x ∈ Dv)
    (hS_diff : DifferentiableAt ℝ (symmTensorMap f) (symmDiagCLM n x))
    {i j : Fin n} (hij : i ≠ j) (hxne : x i ≠ x j) :
    fderiv ℝ (symmTensorMap f) (symmDiagCLM n x) (offDiagSymm i j) =
      ((f x i - f x j) / (x i - x j)) • offDiagSymm i j := by
  let γ : ℝ → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := fun θ ↦
    ⟨(Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ * Matrix.diagonal x *
        Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ),
      isSelfAdjoint_iff_isSymm.mpr (isSymm_conj_diagonal _ _)⟩
  have hγ0 : γ 0 = symmDiagCLM n x := Subtype.ext <| by
    change (Matrix.givensMatrix i j (Real.cos 0) (Real.sin 0))ᵀ * Matrix.diagonal x *
      Matrix.givensMatrix i j (Real.cos 0) (Real.sin 0) = Matrix.diagonal x
    rw [givensMatrix_conj_diagonal_eq hij x 0]; simp
  have hcomp_eq : (symmTensorMap f) ∘ γ = fun θ ↦
      ⟨(Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ))ᵀ * Matrix.diagonal (f x) *
          Matrix.givensMatrix i j (Real.cos θ) (Real.sin θ),
        isSelfAdjoint_iff_isSymm.mpr (isSymm_conj_diagonal _ _)⟩ := by
    ext θ a b
    simp [γ, isotropicTensorFun_conj_orthogonal_diagonal hf_symm hDv
      (givensMatrix_mem_orthogonal hij θ) hx]
  have hS_at_0 : HasFDerivAt (symmTensorMap f)
      (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)) (γ 0) := by
    rw [hγ0]; exact hS_diff.hasFDerivAt
  have hd_lhs : HasDerivAt ((symmTensorMap f) ∘ γ)
      (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x) ((x i - x j) • offDiagSymm i j)) 0 :=
    hS_at_0.comp_hasDerivAt 0 (hasDerivAt_givensMatrix_conj_diagonal hij x)
  have hd_rhs : HasDerivAt ((symmTensorMap f) ∘ γ) ((f x i - f x j) • offDiagSymm i j) 0 := by
    rw [hcomp_eq]; exact hasDerivAt_givensMatrix_conj_diagonal hij (f x)
  have hderiv_eq := hd_lhs.unique hd_rhs
  rw [map_smul] at hderiv_eq
  rw [← inv_smul_smul₀ (sub_ne_zero.mpr hxne) (fderiv ℝ (symmTensorMap f) _ _), hderiv_eq,
    smul_smul, div_eq_inv_mul]

/-- Off-diagonal eigenvector property of `fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)` at equal
principal values `x i = x j` (`i ≠ j`) on a neighborhood `Dv ∈ 𝓝 x`. -/
theorem fderiv_symmTensorMap_offDiag_of_eq_of_mem_nhds {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Dv : Set (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f Dv)
    (hDv : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ∈ Dv → v ∘ σ ∈ Dv)
    {x : Fin n → ℝ} (hx_nhds : Dv ∈ 𝓝 x) (hf_diff : DifferentiableAt ℝ f x)
    (hS_diff : DifferentiableAt ℝ (symmTensorMap f) (symmDiagCLM n x))
    (hHeig : ∀ᶠ S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) in 𝓝 (symmDiagCLM n x),
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property).eigenvalues ∈ Dv)
    {i j : Fin n} (hij : i ≠ j) (hxeq : x i = x j) :
    let δ : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
    fderiv ℝ f x δ = (fderiv ℝ f x δ i) • δ ∧
      fderiv ℝ (symmTensorMap f) (symmDiagCLM n x) (offDiagSymm i j) =
        (fderiv ℝ f x δ i) • offDiagSymm i j := by
  let swapCLE : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ v ∘ Equiv.swap i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ v ∘ Equiv.swap i j
      left_inv := fun v ↦ by ext k; simp
      right_inv := fun v ↦ by ext k; simp }
  have hx_fix : swapCLE x = x := comp_swap_eq_self hxeq
  have hev_swap : f ∘ swapCLE =ᶠ[𝓝 x] swapCLE ∘ f := by
    filter_upwards [hx_nhds] with v hv; exact hf_symm (Equiv.swap i j) v hv
  have hf_at : HasFDerivAt f (fderiv ℝ f x) (swapCLE x) := by
    rw [hx_fix]; exact hf_diff.hasFDerivAt
  have hfderiv_comm : (fderiv ℝ f x).comp swapCLE.toContinuousLinearMap =
      swapCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (hf_at.comp x swapCLE.hasFDerivAt).unique
      ((swapCLE.hasFDerivAt.comp x hf_diff.hasFDerivAt).congr_of_eventuallyEq hev_swap)
  let δ : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hswap_δ : swapCLE δ = -δ := by
    ext k; change δ (Equiv.swap i j k) = -δ k
    rcases eq_or_ne k i with rfl | hki
    · simp [δ, hij, hij.symm]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [δ, hij, hij.symm]
      · simp [δ, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  let w : Fin n → ℝ := fderiv ℝ f x δ
  have hw_anti : swapCLE w = -w := by
    have h1 := DFunLike.congr_fun hfderiv_comm δ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    rw [hswap_δ, map_neg] at h1; exact h1.symm
  have hw_eq_smul : w = ((w i) : ℝ) • δ := by
    have hwij : w j = -w i := by
      have hi := congrFun hw_anti j
      change w (Equiv.swap i j j) = -w j at hi; simp only [Equiv.swap_apply_right] at hi; linarith
    ext k; rcases eq_or_ne k i with rfl | hki
    · simp [δ, hij.symm]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [δ, hij, hwij]
      · have hk := congrFun hw_anti k
        change w (Equiv.swap i j k) = -w k at hk
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj] at hk
        simp [δ, hki, hkj, show w k = 0 by linarith]
  let θ₀ : ℝ := Real.pi / 4
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.givensMatrix i j (Real.cos θ₀) (Real.sin θ₀)
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := givensMatrix_mem_orthogonal hij θ₀
  have hQ_x : symmConjCLE Q hQ (symmDiagCLM n x) = symmDiagCLM n x := Subtype.ext <| by
    change Qᵀ * Matrix.diagonal x * Q = Matrix.diagonal x
    rw [givensMatrix_conj_diagonal_eq hij x θ₀]; simp [hxeq]
  have hQ_δ : symmConjCLE Q hQ (symmDiagCLM n δ) = offDiagSymm i j := by
    have hδi : δ i = 1 := by simp [δ, hij.symm]
    have hδj : δ j = -1 := by simp [δ, hij]
    have hsin : (Real.sin θ₀) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcs : Real.cos θ₀ * Real.sin θ₀ = 1 / 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    apply Subtype.ext; change Qᵀ * Matrix.diagonal δ * Q = (offDiagSymm i j).val
    rw [givensMatrix_conj_diagonal_eq hij δ θ₀, hδi, hδj, hsin,
      show ((-1 : ℝ) - 1) * (1 / 2 : ℝ) = -1 by ring,
      show (1 - (-1 : ℝ)) * Real.cos θ₀ * Real.sin θ₀ = 1 by rw [mul_assoc, hcs]; ring,
      neg_one_smul, add_neg_cancel, zero_add, one_smul, coe_offDiagSymm]
  have hev_Q : (symmTensorMap f) ∘ (symmConjCLE Q hQ) =ᶠ[𝓝 (symmDiagCLM n x)]
      (symmConjCLE Q hQ) ∘ (symmTensorMap f) := by
    filter_upwards [hHeig] with S hS
    apply Subtype.ext; simp only [Function.comp_apply, coe_symmTensorMap, coe_symmConjCLE]
    exact isotropicTensorFun_conj_orthogonal hf_symm hDv
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property) hS hQ
  have hS_at : HasFDerivAt (symmTensorMap f) (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x))
      (symmConjCLE Q hQ (symmDiagCLM n x)) := by
    rw [hQ_x]; exact hS_diff.hasFDerivAt
  have hfderiv_Q :
      (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)).comp
          (symmConjCLE Q hQ).toContinuousLinearMap =
        (symmConjCLE Q hQ).toContinuousLinearMap.comp
          (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)) :=
    (hS_at.comp (symmDiagCLM n x) (symmConjCLE Q hQ).hasFDerivAt).unique
      (((symmConjCLE Q hQ).hasFDerivAt.comp (symmDiagCLM n x)
        hS_diff.hasFDerivAt).congr_of_eventuallyEq hev_Q)
  refine ⟨hw_eq_smul, ?_⟩
  have h1 := DFunLike.congr_fun hfderiv_Q (symmDiagCLM n δ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
  rw [hQ_δ, fderiv_symmTensorMap_diag_of_mem_nhds hf_symm hDv hx_nhds hf_diff hS_diff δ] at h1
  change _ = symmConjCLE Q hQ (symmDiagCLM n w) at h1
  rwa [hw_eq_smul, map_smul, map_smul, hQ_δ] at h1

/-- Orthogonal decomposition of a real symmetric matrix `H` into diagonal entries `H i i` and
upper-triangular symmetric off-diagonal modes `offDiagSymm i j` (`i < j`). -/
theorem symm_decomp_diag_offDiag {n : ℕ} (H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    H = symmDiagCLM n (fun i ↦ H.val i i) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        H.val p.1 p.2 • offDiagSymm p.1 p.2 := by
  have hH : H.val.IsSymm := isSelfAdjoint_iff_isSymm.mp H.property
  apply Subtype.ext; ext a b
  have hcoe_sum : ∀ (s : Finset (Fin n × Fin n))
      (g : Fin n × Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)),
      (∑ p ∈ s, g p).val = ∑ p ∈ s, (g p).val := fun s g ↦ map_sum (AddSubgroup.subtype _) g s
  simp only [AddSubgroup.coe_add, coe_symmDiagCLM, hcoe_sum, Matrix.add_apply, Matrix.sum_apply,
    selfAdjoint.val_smul, coe_offDiagSymm, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Matrix.diagonal_apply_ne _ hab.ne, zero_add, Finset.sum_eq_single (a, b)]
    · simp [hab.ne, hab.ne.symm]
    · intro p hp hpne; have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [show ¬(p.1 = a ∧ p.2 = b) from fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2),
        show ¬(p.2 = a ∧ p.1 = b) from fun ⟨h2, h1⟩ ↦ lt_asymm hab (h1 ▸ h2 ▸ hp_lt)]
    · intro hmem; simp [hab] at hmem
  · rw [Matrix.diagonal_apply_eq, Finset.sum_eq_zero fun p hp ↦ ?_, add_zero]
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
    by_cases hp1 : p.1 = a
    · subst hp1; simp [hne.symm]
    · simp [hp1]
  · rw [Matrix.diagonal_apply_ne _ hba.ne', zero_add, Finset.sum_eq_single (b, a)]
    · simp [hba.ne, hba.ne', (hH.apply b a).symm]
    · intro p hp hpne; have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [show ¬(p.1 = a ∧ p.2 = b) from fun ⟨h1, h2⟩ ↦ lt_asymm hba (h1 ▸ h2 ▸ hp_lt),
        show ¬(p.2 = a ∧ p.1 = b) from fun ⟨h2, h1⟩ ↦ hpne (Prod.ext h1 h2)]
    · intro hmem; simp [hba] at hmem

private lemma isInvertible_fderiv_symmTensorMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f Set.univ) (hcont : ContDiff ℝ 1 (symmTensorMap f))
    (hinv : ∀ x, (fderiv ℝ f x).IsInvertible) (hf_inj : Function.Injective f)
    (U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (fderiv ℝ (symmTensorMap f) U).IsInvertible := by
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
  have hf_cd : ContDiff ℝ 1 f := contDiffOn_univ.mp <|
    contDiffOn_of_contDiffOn_symmTensorMap (DU := Set.univ) hf_symm (fun _ _ _ ↦ trivial)
      (fun _ _ ↦ Set.mem_univ _) hcont.contDiffOn
  have hdiag_inv : ∀ x : Fin n → ℝ,
      (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)).IsInvertible := fun x ↦ by
    let L := fderiv ℝ (symmTensorMap f) (symmDiagCLM n x)
    have hf_diff := hf_cd.differentiable one_ne_zero x
    have hS_diff := hcont.differentiable one_ne_zero (symmDiagCLM n x)
    let s := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hoff_eig : ∀ p ∈ s,
        ∃ c : ℝ, c ≠ 0 ∧ L (offDiagSymm p.1 p.2) = c • offDiagSymm p.1 p.2 := fun p hp ↦ by
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rcases eq_or_ne (x p.1) (x p.2) with hxeq | hxne
      · obtain ⟨hw, hL⟩ := fderiv_symmTensorMap_offDiag_of_eq_of_mem_nhds hf_symm
          (fun _ _ _ ↦ trivial) Filter.univ_mem hf_diff hS_diff
          (Filter.Eventually.of_forall fun _ ↦ trivial) hp_lt.ne hxeq
        let δ : Fin n → ℝ := Pi.single p.1 1 - Pi.single p.2 1
        refine ⟨fderiv ℝ f x δ p.1, fun hc0 ↦ ?_, hL⟩
        have hδ_ne : δ ≠ 0 := fun h0 ↦ by simpa [δ, hp_lt.ne.symm] using congrFun h0 p.1
        obtain ⟨L₀, hL₀⟩ := hinv x
        exact hδ_ne (L₀.injective (by rw [← ContinuousLinearEquiv.coe_coe, hL₀, hw, hc0,
          zero_smul, map_zero]))
      · refine ⟨(f x p.1 - f x p.2) / (x p.1 - x p.2), div_ne_zero (fun hsub0 ↦ ?_)
            (sub_ne_zero.mpr hxne),
          fderiv_symmTensorMap_offDiag_of_ne_of_mem_nhds hf_symm (fun _ _ _ ↦ trivial)
            (Set.mem_univ x) hS_diff hp_lt.ne hxne⟩
        have hswap_f : f (x ∘ Equiv.swap p.1 p.2) = f x :=
          (hf_symm (Equiv.swap p.1 p.2) x trivial).trans (comp_swap_eq_self (sub_eq_zero.mp hsub0))
        exact hxne (by simpa using (congrFun (hf_inj hswap_f) p.1).symm)
    have hinj : Function.Injective L := by
      intro H₁ H₂ hL_eq
      suffices ∀ H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ), L H = 0 → H = 0 from
        sub_eq_zero.mp (this (H₁ - H₂) (by rw [map_sub, hL_eq, sub_self]))
      intro H hLH
      choose c hc_ne hc_eq using hoff_eig
      let cVal : Fin n × Fin n → ℝ := fun p ↦ if hp : p ∈ s then c p hp else 0
      have hLH_exp : L H = symmDiagCLM n (fderiv ℝ f x (fun i ↦ H.val i i)) +
          ∑ p ∈ s, (H.val p.1 p.2 * cVal p) • offDiagSymm p.1 p.2 := by
        conv_lhs => rw [symm_decomp_diag_offDiag H]
        rw [map_add, fderiv_symmTensorMap_diag_of_mem_nhds hf_symm (fun _ _ _ ↦ trivial)
          Filter.univ_mem hf_diff hS_diff (fun i ↦ H.val i i), map_sum]
        congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [show cVal p = c p hp from dite_eq_left hp, map_smul, hc_eq p hp, smul_smul]
      rw [hLH] at hLH_exp
      have hcoe_sum : ∀ (g : Fin n × Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)),
          (∑ p ∈ s, g p).val = ∑ p ∈ s, (g p).val := fun g ↦ map_sum (AddSubgroup.subtype _) g s
      have hoff_zero : ∀ p ∈ s, H.val p.1 p.2 = 0 := fun p hp ↦ by
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hentry := congrFun (congrFun (congrArg Subtype.val hLH_exp.symm) p.1) p.2
        simp only [AddSubgroup.coe_zero, Matrix.zero_apply, AddSubgroup.coe_add, coe_symmDiagCLM,
          hcoe_sum, Matrix.add_apply, Matrix.sum_apply, selfAdjoint.val_smul, coe_offDiagSymm,
          Matrix.smul_apply, smul_eq_mul] at hentry
        rw [Matrix.diagonal_apply_ne _ hp_lt.ne, zero_add, Finset.sum_eq_single p] at hentry
        · rw [show cVal p = c p hp from dite_eq_left hp,
              show (Matrix.single p.1 p.2 (1 : ℝ)) p.1 p.2 +
                (Matrix.single p.2 p.1 (1 : ℝ)) p.1 p.2 = 1 by simp [hp_lt.ne.symm],
              mul_one] at hentry
          exact (mul_eq_zero.mp hentry).resolve_right (hc_ne p hp)
        · intro q hq hqp; have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          simp [show ¬(q.1 = p.1 ∧ q.2 = p.2) from fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1 h2),
            show ¬(q.2 = p.1 ∧ q.1 = p.2) from fun ⟨h2, h1⟩ ↦ lt_asymm hp_lt (h1 ▸ h2 ▸ hq_lt)]
        · intro hmem; exact absurd hp hmem
      have hdiag_zero : (fun i ↦ H.val i i) = 0 := by
        have hfderiv_zero : fderiv ℝ f x (fun i ↦ H.val i i) = 0 := by
          ext i; have hentry := congrFun (congrFun (congrArg Subtype.val hLH_exp.symm) i) i
          simp only [AddSubgroup.coe_zero, Matrix.zero_apply, AddSubgroup.coe_add, coe_symmDiagCLM,
            hcoe_sum, Matrix.add_apply, Matrix.sum_apply, selfAdjoint.val_smul] at hentry
          have hsum0 : ∑ q ∈ s, ((H.val q.1 q.2 * cVal q) • (offDiagSymm q.1 q.2).val) i i = 0 :=
            Finset.sum_eq_zero fun q hq ↦ by rw [hoff_zero q hq, zero_mul, zero_smul]; rfl
          rwa [hsum0, add_zero, Matrix.diagonal_apply_eq] at hentry
        obtain ⟨ef, hef⟩ := hinv x
        exact ef.injective (by rw [← ContinuousLinearEquiv.coe_coe, hef, hfderiv_zero, map_zero])
      rw [symm_decomp_diag_offDiag H, hdiag_zero, map_zero, zero_add]
      exact Finset.sum_eq_zero fun p hp ↦ by rw [hoff_zero p hp, zero_smul]
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, by ext y; rfl⟩
  set hUH : U.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr U.property
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ := orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
  have hU_eq : symmConjCLE Q₀ hQ₀ (symmDiagCLM n hUH.eigenvalues) = U :=
    Subtype.ext (spectral_decomp_real hUH).symm
  have hequiv : (symmTensorMap f) ∘ (symmConjCLE Q₀ hQ₀) =
      (symmConjCLE Q₀ hQ₀) ∘ (symmTensorMap f) := funext fun S ↦ Subtype.ext <| by
    simp only [Function.comp_apply, coe_symmTensorMap, coe_symmConjCLE]
    exact isotropicTensorFun_conj_orthogonal hf_symm (fun _ _ _ ↦ trivial)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property) trivial hQ₀
  have hU_at : HasFDerivAt (symmTensorMap f) (fderiv ℝ (symmTensorMap f) U)
      (symmConjCLE Q₀ hQ₀ (symmDiagCLM n hUH.eigenvalues)) := by
    rw [hU_eq]; exact (hcont.differentiable one_ne_zero U).hasFDerivAt
  have hfderiv_U :
      (fderiv ℝ (symmTensorMap f) U).comp (symmConjCLE Q₀ hQ₀).toContinuousLinearMap =
        (symmConjCLE Q₀ hQ₀).toContinuousLinearMap.comp
          (fderiv ℝ (symmTensorMap f) (symmDiagCLM n hUH.eigenvalues)) :=
    (hU_at.comp (symmDiagCLM n hUH.eigenvalues) (symmConjCLE Q₀ hQ₀).hasFDerivAt).unique
      (((symmConjCLE Q₀ hQ₀).hasFDerivAt.comp (symmDiagCLM n hUH.eigenvalues)
        (hcont.differentiable one_ne_zero _).hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (congrFun hequiv)))
  obtain ⟨e₀, he₀⟩ := hdiag_inv hUH.eigenvalues
  refine ⟨((symmConjCLE Q₀ hQ₀).symm.trans e₀).trans (symmConjCLE Q₀ hQ₀),
    ContinuousLinearMap.ext fun H ↦ ?_⟩
  have happ := DFunLike.congr_fun hfderiv_U ((symmConjCLE Q₀ hQ₀).symm H)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.trans_apply] at happ ⊢
  exact (congrArg (symmConjCLE Q₀ hQ₀) (DFunLike.congr_fun he₀ _)).trans happ.symm

private lemma frobenius_norm_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Qᵀ * A * Q‖ = ‖A‖ := by
  have hL := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hsq : ∀ B : Matrix (Fin n) (Fin n) ℝ, ‖B‖ ^ 2 = (Bᴴ * B).trace := fun B ↦ by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq]
  have hmul : (Qᵀ * A * Q)ᴴ * (Qᵀ * A * Q) = Qᵀ * (Aᴴ * A) * Q := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc Qᵀ * (Aᵀ * Q) * (Qᵀ * A * Q) = Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * (Aᵀ * A) * Q := by rw [hL]; simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hL, Matrix.one_mul]

/-- Global $C^1$ diffeomorphism criterion for isotropic symmetric tensor functions on
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem isContDiffDiffeomorph_symmTensorMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f Set.univ) (hcont : ContDiff ℝ 1 (symmTensorMap f))
    (hinv : ∀ x : Fin n → ℝ, (fderiv ℝ f x).IsInvertible)
    (hcoercive : Tendsto (fun x : Fin n → ℝ ↦ ‖f x‖) (cocompact (Fin n → ℝ)) atTop) :
    IsContDiffDiffeomorph ℝ 1 (symmTensorMap f) := by
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
  have hf_cd : ContDiff ℝ 1 f := contDiffOn_univ.mp <| contDiffOn_of_contDiffOn_symmTensorMap
    (DU := Set.univ) hf_symm (fun _ _ _ ↦ trivial) (fun _ _ ↦ Set.mem_univ _) hcont.contDiffOn
  have hf_proper : IsProperMap f :=
    isProperMap_iff_tendsto_norm_cocompact_atTop.mpr ⟨hf_cd.continuous, hcoercive⟩
  have hf_diffeo : IsContDiffDiffeomorph ℝ 1 f :=
    (isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional le_rfl hf_cd hinv).mpr hf_proper
  have hinv_mat : ∀ U, (fderiv ℝ (symmTensorMap f) U).IsInvertible :=
    isInvertible_fderiv_symmTensorMap hf_symm hcont hinv hf_diffeo.injective
  rw [isContDiffDiffeomorph_iff_preimage_isBounded_of_finiteDimensional le_rfl hcont hinv_mat]
  intro B hB; obtain ⟨R, hR⟩ := hB.exists_norm_le
  obtain ⟨M, hM⟩ := ((isProperMap_iff_preimage_isBounded_of_finiteDimensional ℝ
    hf_cd.continuous).mp hf_proper (Metric.closedBall 0 (max R 0))
    Metric.isBounded_closedBall).exists_norm_le
  rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt n * max M 0, fun U hU ↦ ?_⟩
  have hnorm_fU : ‖symmTensorMap f U‖ ≤ max R 0 := (hR _ hU).trans (le_max_left R 0)
  set hUH : U.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr U.property
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
  let ev : Fin n → ℝ := hUH.eigenvalues
  have hU_eq : U.val = Q₀ᵀ * Matrix.diagonal ev * Q₀ := spectral_decomp_real hUH
  have hfU_eq : (symmTensorMap f U).val = Q₀ᵀ * Matrix.diagonal (f ev) * Q₀ := by
    change isotropicTensorFun f U.val = _
    rw [hU_eq, isotropicTensorFun_conj_orthogonal_diagonal hf_symm
      (fun _ _ _ ↦ trivial) hQ₀ trivial]
  have hnorm_fev_le : ‖f ev‖ ≤ max R 0 := by
    rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]; intro i
    have hdiag_norm : ‖Matrix.diagonal (f ev)‖ = ‖symmTensorMap f U‖ := by
      change ‖Matrix.diagonal (f ev)‖ = ‖(symmTensorMap f U).val‖
      rw [hfU_eq, frobenius_norm_conj_orthogonal hQ₀]
    calc ‖f ev i‖ = ‖Matrix.diagonal (f ev) i i‖ := by simp
      _ ≤ ‖Matrix.diagonal (f ev)‖ := Matrix.norm_apply_le_frobenius_norm _ i i
      _ = ‖symmTensorMap f U‖ := hdiag_norm
      _ ≤ max R 0 := hnorm_fU
  have hev_le : ‖ev‖ ≤ max M 0 := (hM ev (by
    simp [Metric.mem_closedBall, dist_zero_right, hnorm_fev_le])).trans (le_max_left M 0)
  change ‖U.val‖ ≤ Real.sqrt n * max M 0
  rw [hU_eq, frobenius_norm_conj_orthogonal hQ₀, Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
  calc Real.sqrt (∑ i : Fin n, ‖ev i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin n, (max M 0) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ev i).trans hev_le) 2)
    _ = Real.sqrt ((n : ℝ) * (max M 0) ^ 2) := by simp
    _ = Real.sqrt n * max M 0 := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right M 0)]

/-! ### Logarithmic Strain Bijection and Global Diffeomorphisms on `Sym++(n)` -/
/-- Matrix exponential map on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmExpMap {n : ℕ} (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨NormedSpace.exp S.val,
    Matrix.isHermitian_iff_isSelfAdjoint.mp
      (Matrix.IsHermitian.exp (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property))⟩
lemma symmExpMap_def {n : ℕ} (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symmExpMap S = ⟨NormedSpace.exp S.val, Matrix.isHermitian_iff_isSelfAdjoint.mp
      (Matrix.IsHermitian.exp (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property))⟩ := rfl
@[simp, grind =] lemma coe_symmExpMap {n : ℕ} (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symmExpMap S : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp S.val := rfl
/-- The matrix exponential of any symmetric matrix is symmetric positive-definite. -/
theorem posDef_symmExpMap {n : ℕ} (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symmExpMap S).val.PosDef := (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property).posDef_exp
/-- Hencky matrix logarithm on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` via `cfc Real.log`. -/
def symmLogMap {n : ℕ} (U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨cfc Real.log U.val, cfc_predicate Real.log U.val⟩
lemma symmLogMap_def {n : ℕ} (U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symmLogMap U = ⟨cfc Real.log U.val, cfc_predicate Real.log U.val⟩ := rfl
@[simp, grind =] lemma coe_symmLogMap {n : ℕ} (U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (symmLogMap U : Matrix (Fin n) (Fin n) ℝ) = cfc Real.log U.val := rfl
/-- Left-inverse identity `log (exp S) = S` on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
@[simp, grind =] theorem symmLogMap_symmExpMap {n : ℕ}
    (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) : symmLogMap (symmExpMap S) = S :=
  Subtype.ext (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property).cfc_log_exp
/-- Right-inverse identity `exp (log U) = U` for positive-definite `U`. -/
theorem symmExpMap_symmLogMap {n : ℕ} {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)}
    (hU : U.val.PosDef) : symmExpMap (symmLogMap U) = U := Subtype.ext hU.exp_cfc_log
private lemma contDiff_symmExpMap {n : ℕ} {k : ℕ∞ω} : ContDiff ℝ k (symmExpMap (n := n)) := by
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
  let toPi : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun S i j ↦ S.val i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fromPi : (Fin n → Fin n → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    (selfAdjointPartL ℝ (Matrix (Fin n) (Fin n) ℝ)).comp (LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
  have hexp_pi : ContDiff ℝ k (fun M : Fin n → Fin n → ℝ ↦
      (fun i j ↦ NormedSpace.exp (Matrix.of M) i j)) := by
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let toMat : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let fromMat : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A i j ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact fromMat.contDiff.comp ((NormedSpace.contDiff_exp ℝ).comp toMat.contDiff)
  have hcomp : ContDiff ℝ k (fromPi ∘ (fun M : Fin n → Fin n → ℝ ↦
      (fun i j ↦ NormedSpace.exp (Matrix.of M) i j)) ∘ toPi) :=
    fromPi.contDiff.comp (hexp_pi.comp toPi.contDiff)
  rwa [show (fromPi ∘ (fun M : Fin n → Fin n → ℝ ↦
      (fun i j ↦ NormedSpace.exp (Matrix.of M) i j)) ∘ toPi) = symmExpMap from
    funext fun S ↦ Subtype.ext (congrArg Subtype.val
        ((symmExpMap S).property.selfAdjointPart_apply ℝ))]
    at hcomp
/-- Spectral composition identity for `symmExpMap`. -/
theorem symmTensorMap_symmExpMap {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsPermSymmVec f (PosOrthant n))
    (S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    symmTensorMap f (symmExpMap S) = symmTensorMap (f ∘ fun x i ↦ Real.exp (x i)) S := by
  have hf_exp : IsPermSymmVec (f ∘ fun x i ↦ Real.exp (x i)) Set.univ := fun σ x _ ↦
    hf σ (fun i ↦ Real.exp (x i)) fun i ↦ Real.exp_pos (x i)
  set hSH : S.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property
  let Q : Matrix (Fin n) (Fin n) ℝ := (hSH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ := orthogonal_transpose_mem hSH.eigenvectorUnitary.prop
  have hS_eq : S.val = Qᵀ * Matrix.diagonal hSH.eigenvalues * Q := spectral_decomp_real hSH
  let uQ : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ⟩
  have hexp_eq : NormedSpace.exp S.val =
      Qᵀ * Matrix.diagonal (fun i ↦ Real.exp (hSH.eigenvalues i)) * Q := by
    have hconj := Matrix.exp_units_conj' uQ (Matrix.diagonal hSH.eigenvalues)
    rw [show (uQ⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).val = Qᵀ from rfl,
      show uQ.val = Q from rfl, Matrix.exp_diagonal] at hconj
    conv_lhs => rw [hS_eq]
    rw [hconj]; congr 2; ext i j
    by_cases hij : i = j <;> simp [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, hij]
  apply Subtype.ext
  change isotropicTensorFun f (NormedSpace.exp S.val) =
    isotropicTensorFun (f ∘ fun x i ↦ Real.exp (x i)) S.val
  rw [hexp_eq, isotropicTensorFun_conj_orthogonal_diagonal hf (posOrthant_perm_invariant n) hQ
      (fun i ↦ Real.exp_pos (hSH.eigenvalues i))]
  conv_rhs => rw [hS_eq]
  rw [isotropicTensorFun_conj_orthogonal_diagonal hf_exp (fun _ _ _ ↦ trivial) hQ trivial]
  rfl
/-- Logarithmic-strain global $C^1$ invertibility criterion on `Sym++(n)`. -/
theorem exists_posDef_contDiff_inverse_of_comp_exp {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hcont : ContDiffOn ℝ 1 (symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef})
    (hinv : ∀ x : Fin n → ℝ, (fderiv ℝ (f ∘ fun y i ↦ Real.exp (y i)) x).IsInvertible)
    (hcoercive : Tendsto (fun x : Fin n → ℝ ↦ ‖(f ∘ fun y i ↦ Real.exp (y i)) x‖)
      (cocompact (Fin n → ℝ)) atTop) :
    ∃ G : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ),
      ContDiff ℝ 1 G ∧ (∀ S, (G S).val.PosDef) ∧
      (∀ U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ), U.val.PosDef → G (symmTensorMap f U) = U) ∧
      (∀ S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ), symmTensorMap f (G S) = S) := by
  let ftilde : (Fin n → ℝ) → (Fin n → ℝ) := f ∘ fun y i ↦ Real.exp (y i)
  have hft_symm : IsPermSymmVec ftilde Set.univ := fun σ x _ ↦
    hf_symm σ (fun i ↦ Real.exp (x i)) fun i ↦ Real.exp_pos (x i)
  have hft_eq : symmTensorMap ftilde = (symmTensorMap f) ∘ symmExpMap :=
    funext fun S ↦ (symmTensorMap_symmExpMap hf_symm S).symm
  have hft_cd : ContDiff ℝ 1 (symmTensorMap ftilde) := by
    rw [hft_eq]; exact hcont.comp_contDiff contDiff_symmExpMap posDef_symmExpMap
  let e :=
    (isContDiffDiffeomorph_symmTensorMap hft_symm hft_cd hinv hcoercive).toContDiffDiffeomorph
  refine ⟨symmExpMap ∘ e.symm, contDiff_symmExpMap.comp e.contDiff_symm,
    fun S ↦ posDef_symmExpMap (e.symm S), fun U hU ↦ ?_, fun S ↦ ?_⟩
  · have hU_eq : symmTensorMap f U = e (symmLogMap U) := by
      change symmTensorMap f U = symmTensorMap ftilde (symmLogMap U)
      rw [hft_eq, Function.comp_apply, symmExpMap_symmLogMap hU]
    rw [Function.comp_apply, hU_eq, e.symm_apply_apply, symmExpMap_symmLogMap hU]
  · change symmTensorMap f (symmExpMap (e.symm S)) = S
    rw [← Function.comp_apply (f := symmTensorMap f), ← hft_eq]; exact e.apply_symm_apply S
/-- Direct positive-orthant global $C^1$ invertibility criterion on `Sym++(n)`. -/
theorem exists_posDef_contDiff_inverse_of_posOrthant {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hcont : ContDiffOn ℝ 1 (symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef})
    (hinv : ∀ v ∈ PosOrthant n, (fderiv ℝ f v).IsInvertible)
    (hcoercive : ∀ R : ℝ, ∃ M : ℝ, ∀ v ∈ PosOrthant n,
      M ≤ ‖fun i ↦ Real.log (v i)‖ → R ≤ ‖f v‖) :
    ∃ G : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ),
      ContDiff ℝ 1 G ∧ (∀ S, (G S).val.PosDef) ∧
      (∀ U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ), U.val.PosDef → G (symmTensorMap f U) = U) ∧
      (∀ S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ), symmTensorMap f (G S) = S) := by
  let vexp : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ Real.exp (x i)
  have hvexp_mem : ∀ x, vexp x ∈ PosOrthant n := fun x i ↦ Real.exp_pos (x i)
  have hf_cd : ContDiffOn ℝ 1 f (PosOrthant n) := contDiffOn_of_contDiffOn_symmTensorMap hf_symm
    (posOrthant_perm_invariant n) (fun _ hv ↦ Matrix.posDef_diagonal_iff.mpr hv) hcont
  have hopen_orth : IsOpen (PosOrthant n) := by
    convert isOpen_set_pi Set.finite_univ fun (_ : Fin n) _ ↦ isOpen_Ioi (a := (0 : ℝ)); ext v; simp
  let evexp (x : Fin n → ℝ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h i ↦ Real.exp (x i) * h i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      invFun := fun h i ↦ (Real.exp (x i))⁻¹ * h i
      left_inv := fun _ ↦ by ext i; simp [(Real.exp_pos (x i)).ne']
      right_inv := fun _ ↦ by ext i; simp [(Real.exp_pos (x i)).ne'] }
  have hvexp_deriv : ∀ x : Fin n → ℝ,
      HasFDerivAt vexp (evexp x).toContinuousLinearMap x := fun x ↦ by
    rw [hasFDerivAt_pi']; intro i; let piL : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi := (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x piL.hasFDerivAt
    rwa [show (Real.exp (x i)) • piL =
        (ContinuousLinearMap.proj i).comp (evexp x).toContinuousLinearMap by
      ext h; simp [evexp, piL, smul_eq_mul]] at hi
  have hinv_comp : ∀ x : Fin n → ℝ, (fderiv ℝ (f ∘ vexp) x).IsInvertible := fun x ↦ by
    have hdf := (hf_cd.differentiableOn one_ne_zero).differentiableAt
      (hopen_orth.mem_nhds (hvexp_mem x))
    rw [(hdf.hasFDerivAt.comp x (hvexp_deriv x)).fderiv]
    obtain ⟨ef, hef⟩ := hinv (vexp x) (hvexp_mem x)
    exact ⟨(evexp x).trans ef, ContinuousLinearMap.ext fun h ↦ by
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearMap.comp_apply, ← hef]⟩
  have hcoercive_comp : Tendsto (fun x : Fin n → ℝ ↦ ‖(f ∘ vexp) x‖)
      (cocompact (Fin n → ℝ)) atTop := by
    rw [← Metric.cobounded_eq_cocompact, Filter.tendsto_atTop]
    intro R; obtain ⟨M, hM⟩ := hcoercive R
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (Filter.eventually_ge_atTop M)] with x
      (hx : M ≤ ‖x‖)
    exact hM (vexp x) (hvexp_mem x) (by simpa [vexp] using hx)
  exact exists_posDef_contDiff_inverse_of_comp_exp hf_symm hcont hinv_comp hcoercive_comp
end GlobalDiffeomorph

/-! ### Section 5: Hilbert-Space Matrix Monotonicity and Vector Monotonicity -/
section Monotonicity

/-- Hilbert-monotonicity of `Φ` on `PosDefMatrix n`. -/
def IsHilbertMonotone {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ⦃U₁ U₂ : Matrix (Fin n) (Fin n) ℝ⦄,
    U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → 0 ≤ ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ
lemma isHilbertMonotone_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsHilbertMonotone Φ = (∀ ⦃U₁ U₂⦄,
      U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → 0 ≤ ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ) := rfl
@[simp, grind =] lemma isHilbertMonotone_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} : IsHilbertMonotone Φ ↔
      ∀ ⦃U₁ U₂⦄, U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → 0 ≤ ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ :=
  Iff.rfl

/-- Strict Hilbert-monotonicity of `Φ` on `PosDefMatrix n`. -/
def IsStrictHilbertMonotone {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ⦃U₁ U₂ : Matrix (Fin n) (Fin n) ℝ⦄,
    U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → U₁ ≠ U₂ → 0 < ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ
lemma isStrictHilbertMonotone_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : IsStrictHilbertMonotone Φ =
      (∀ ⦃U₁ U₂⦄, U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → U₁ ≠ U₂ →
        0 < ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ) := rfl
@[simp, grind =] lemma isStrictHilbertMonotone_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} : IsStrictHilbertMonotone Φ ↔
      ∀ ⦃U₁ U₂⦄, U₁ ∈ PosDefMatrix n → U₂ ∈ PosDefMatrix n → U₁ ≠ U₂ →
        0 < ⟪Φ U₁ - Φ U₂, U₁ - U₂⟫_ℝ := Iff.rfl

/-- Strong (differential) Hilbert-monotonicity of a $C^1$ symmetric tensor map `Ψ` on
`{U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef}`. -/
def IsStrongHilbertMonotone {n : ℕ}
    (Ψ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    Prop :=
  ContDiffOn ℝ 1 Ψ {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef} ∧
    ∀ ⦃U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, U.val.PosDef →
      ∀ ⦃H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, H ≠ 0 → 0 < ⟪(fderiv ℝ Ψ U H).val, H.val⟫_ℝ
lemma isStrongHilbertMonotone_def {n : ℕ}
    (Ψ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    IsStrongHilbertMonotone Ψ =
      (ContDiffOn ℝ 1 Ψ {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef} ∧
        ∀ ⦃U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, U.val.PosDef →
          ∀ ⦃H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, H ≠ 0 →
            0 < ⟪(fderiv ℝ Ψ U H).val, H.val⟫_ℝ) := rfl
@[simp, grind =] lemma isStrongHilbertMonotone_iff {n : ℕ}
    {Ψ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} :
    IsStrongHilbertMonotone Ψ ↔
      ContDiffOn ℝ 1 Ψ {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef} ∧
        ∀ ⦃U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, U.val.PosDef →
          ∀ ⦃H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, H ≠ 0 →
            0 < ⟪(fderiv ℝ Ψ U H).val, H.val⟫_ℝ := Iff.rfl

/-- Vector monotonicity of `f` on `PosOrthant n`. -/
def IsVectorMonotone {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ ⦃v₁ v₂ : Fin n → ℝ⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → 0 ≤ (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂)
lemma isVectorMonotone_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : IsVectorMonotone f =
    (∀ ⦃v₁ v₂⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → 0 ≤ (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂)) := rfl
@[simp, grind =] lemma isVectorMonotone_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsVectorMonotone f ↔
      ∀ ⦃v₁ v₂⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → 0 ≤ (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂) := Iff.rfl

/-- Strict vector monotonicity of `f` on `PosOrthant n`. -/
def IsStrictVectorMonotone {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ ⦃v₁ v₂ : Fin n → ℝ⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → v₁ ≠ v₂ →
    0 < (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂)
lemma isStrictVectorMonotone_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsStrictVectorMonotone f = (∀ ⦃v₁ v₂⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → v₁ ≠ v₂ →
      0 < (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂)) := rfl
@[simp, grind =] lemma isStrictVectorMonotone_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsStrictVectorMonotone f ↔ ∀ ⦃v₁ v₂⦄, v₁ ∈ PosOrthant n → v₂ ∈ PosOrthant n → v₁ ≠ v₂ →
      0 < (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂) := Iff.rfl

/-- Strong (differential) vector monotonicity of a $C^1$ map `f` on `PosOrthant n`. -/
def IsStrongVectorMonotone {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ 1 f (PosOrthant n) ∧
    ∀ ⦃v : Fin n → ℝ⦄, v ∈ PosOrthant n → ∀ ⦃h : Fin n → ℝ⦄, h ≠ 0 → 0 < (fderiv ℝ f v h) ⬝ᵥ h
lemma isStrongVectorMonotone_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsStrongVectorMonotone f = (ContDiffOn ℝ 1 f (PosOrthant n) ∧
      ∀ ⦃v⦄, v ∈ PosOrthant n → ∀ ⦃h⦄, h ≠ 0 → 0 < (fderiv ℝ f v h) ⬝ᵥ h) := rfl
@[simp, grind =] lemma isStrongVectorMonotone_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsStrongVectorMonotone f ↔ ContDiffOn ℝ 1 f (PosOrthant n) ∧
      ∀ ⦃v⦄, v ∈ PosOrthant n → ∀ ⦃h⦄, h ≠ 0 → 0 < (fderiv ℝ f v h) ⬝ᵥ h := Iff.rfl

/-- Strict Hilbert-monotonicity implies Hilbert-monotonicity. -/
theorem IsStrictHilbertMonotone.isHilbertMonotone {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStrictHilbertMonotone Φ) : IsHilbertMonotone Φ := fun U₁ U₂ h₁ h₂ ↦
  (eq_or_ne U₁ U₂).elim (fun e ↦ by subst e; simp) (fun hne ↦ (h h₁ h₂ hne).le)

/-- Strict vector monotonicity implies vector monotonicity. -/
theorem IsStrictVectorMonotone.isVectorMonotone {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsStrictVectorMonotone f) : IsVectorMonotone f :=
  fun v₁ v₂ h₁ h₂ ↦ (eq_or_ne v₁ v₂).elim (fun e ↦ by subst e; simp) (fun hne ↦ (h h₁ h₂ hne).le)

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 3` -/
private lemma symmTensorMap_id_eq {n : ℕ} :
    symmTensorMap (id : (Fin n → ℝ) → (Fin n → ℝ)) = id := by
  funext S; apply Subtype.ext; change isotropicTensorFun id S.val = S.val
  have hSH : S.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property
  have hQ := orthogonal_transpose_mem hSH.eigenvectorUnitary.prop
  have h := isotropicTensorFun_conj_orthogonal_diagonal
    (show IsPermSymmVec (id : (Fin n → ℝ) → (Fin n → ℝ)) Set.univ from fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ trivial) hQ (Set.mem_univ hSH.eigenvalues)
  exact (congrArg (isotropicTensorFun id) (spectral_decomp_real hSH)).trans
    (h.trans (spectral_decomp_real hSH).symm)

/-- Three-dimensional intended-domain non-vacuity witness: `id` induces a global $C^1$
diffeomorphism `symmTensorMap id` that is strongly and strictly Hilbert-monotone, while `id` is
strongly and strictly vector-monotone on `PosOrthant 3`. -/
theorem isContDiffDiffeomorph_and_strongHilbertMonotone_id_fin3 :
    IsContDiffDiffeomorph ℝ 1 (symmTensorMap (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))) ∧
    IsStrongHilbertMonotone (symmTensorMap (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))) ∧
    IsStrictHilbertMonotone (isotropicTensorFun (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))) ∧
    IsStrongVectorMonotone (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ∧
    IsStrictVectorMonotone (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [symmTensorMap_id_eq]; exact isContDiffDiffeomorph_id
  · rw [symmTensorMap_id_eq, isStrongHilbertMonotone_iff]; refine ⟨contDiffOn_id, fun U _ H hH ↦ ?_⟩
    rw [(hasFDerivAt_id U).fderiv, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hH (Subtype.ext h0))
  · intro U₁ U₂ h₁ h₂ hne
    have heq : ∀ U : Matrix (Fin 3) (Fin 3) ℝ, U.PosDef → isotropicTensorFun id U = U :=
      fun U hU ↦ congrArg Subtype.val
        (congrFun symmTensorMap_id_eq ⟨U, Matrix.isHermitian_iff_isSelfAdjoint.mp hU.isHermitian⟩)
    rw [heq U₁ h₁, heq U₂ h₂, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  · refine ⟨contDiffOn_id, fun v _ h hh ↦ ?_⟩
    rw [(hasFDerivAt_id v).fderiv, ContinuousLinearMap.id_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (h k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  · intro v₁ v₂ _ _ hne; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v₁ k - v₂ k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩

/-- Three-dimensional sharpness witness: `-id` induces a global $C^1$ diffeomorphism
`symmTensorMap (-id)` that is neither Hilbert-monotone nor vector-monotone. -/
theorem isContDiffDiffeomorph_and_not_monotone_neg_id_fin3 :
    IsContDiffDiffeomorph ℝ 1 (symmTensorMap (fun v : Fin 3 → ℝ ↦ -v)) ∧
    ¬IsHilbertMonotone (isotropicTensorFun (fun v : Fin 3 → ℝ ↦ -v)) ∧
    ¬IsVectorMonotone (fun v : Fin 3 → ℝ ↦ -v) := by
  have hneg_symm : IsPermSymmVec (fun v : Fin 3 → ℝ ↦ -v) Set.univ := fun _ _ _ ↦ rfl
  have hmap_neg : symmTensorMap (fun v : Fin 3 → ℝ ↦ -v) = fun S ↦ -S := by
    funext S; apply Subtype.ext; change isotropicTensorFun (fun v : Fin 3 → ℝ ↦ -v) S.val = -S.val
    have hSH : S.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property
    have hQ := orthogonal_transpose_mem hSH.eigenvectorUnitary.prop
    rw [spectral_decomp_real hSH, isotropicTensorFun_conj_orthogonal_diagonal hneg_symm
      (fun _ _ _ ↦ trivial) hQ trivial,
      show Matrix.diagonal (-hSH.eigenvalues) = -Matrix.diagonal hSH.eigenvalues by
        ext a b; by_cases hab : a = b <;> simp [hab], Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap_neg]; exact ⟨contDiff_neg, fun S ↦ -S, neg_neg, neg_neg, contDiff_neg⟩
  · intro hmon; let v₁ : Fin 3 → ℝ := fun _ ↦ 2; let v₂ : Fin 3 → ℝ := fun _ ↦ 1
    have hineq := hmon
      (Matrix.posDef_diagonal_iff.mpr fun k ↦ show (0 : ℝ) < v₁ k by norm_num)
      (Matrix.posDef_diagonal_iff.mpr fun k ↦ show (0 : ℝ) < v₂ k by norm_num)
    rw [isotropicTensorFun_diagonal hneg_symm (fun _ _ _ ↦ trivial) trivial,
      isotropicTensorFun_diagonal hneg_symm (fun _ _ _ ↦ trivial) trivial,
      Matrix.frobenius_real_inner_eq_sum_mul] at hineq
    simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.diagonal_apply, v₁, v₂] at hineq
    norm_num at hineq
  · intro hmon
    have hineq := hmon (v₁ := fun _ : Fin 3 ↦ (2 : ℝ)) (v₂ := fun _ : Fin 3 ↦ (1 : ℝ))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    simp only [dotProduct, Fin.sum_univ_three, Pi.neg_apply, Pi.sub_apply] at hineq
    norm_num at hineq
end Monotonicity
end
end Elasticity
