module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Economy Singular Value Decompositions and Weighted Khatri–Rao Least Squares

This module develops economy-size singular value decompositions over `RCLike` fields, factored
Moore–Penrose pseudoinverses, column-major matrix vectorization and Kronecker–Hadamard–Khatri–Rao
contraction identities, Schur-product positive-definiteness and Khatri–Rao full-column-rank
criteria, and Drmač's weighted Khatri–Rao Frobenius least-squares theorem in `namespace Matrix`.

## Main declarations

Economy-size SVD over `[RCLike 𝕜]` (`Matrix.EconomySVD`, `eval`, `IsEconomySVD`, `rank_eq`,
`exists_isEconomySVD`), factored Moore–Penrose pseudoinverses (`pinv_eq`, `rightFactor_eq`,
`pinv_mul_diagonal_mul_of_isUnit`, `pinv_transpose_eq`), column-major vectorization identities
(`frobenius_inner_eq_inner_toLp_vec`, `norm_toLp_vec_sq`, `vec_mul_diagonal_mul_transpose`,
`conjTranspose_khatriRao_mulVec_vec`), Schur-product positivity
(`Matrix.PosDef.hadamard_of_posSemidef`) and Khatri–Rao rank criteria, and Drmač's weighted
Khatri–Rao Frobenius least-squares theorem (`Matrix.weightedKhatriRaoResidual`,
`weightedKhatriRaoOpt`, `frobenius_norm_weightedKhatriRaoResidual_sq_eq`, `_opt_le`,
`_eq_opt_iff`, `existsUnique_isMin_weightedKhatriRaoResidual`, `weightedKhatriRaoOpt_one_left`,
`weightedKhatriRaoOpt_one_left_of_conjTranspose_mul_self_eq_one`) with `Fin 2` witnesses.

## References

* Zlatko Drmač, Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational
  Analysis of Nonlinear Dynamics*, arXiv:2312.15837 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### 1. Economy SVD over `RCLike` fields and factored Moore–Penrose pseudoinverses -/

section EconomySVDDefs

/-- An economy-size singular value factorization of an `m × N` matrix over `𝕜` with inner rank
`r`, storing left singular vectors `W`, singular values `σ`, and right singular vectors `V`. -/
@[ext]
structure EconomySVD (m N : Type*) (r : ℕ) (𝕜 : Type*) where
  /-- Left singular vector matrix of size `m × Fin r`. -/ W : Matrix m (Fin r) 𝕜
  /-- Vector of `r` singular values. -/ σ : Fin r → ℝ
  /-- Right singular vector matrix of size `N × Fin r`. -/ V : Matrix N (Fin r) 𝕜

section
variable {m N 𝕜 : Type*} {r : ℕ}
/-- Conjugate transpose of an economy SVD, swapping `W` and `V`. -/
def EconomySVD.conjTranspose (D : EconomySVD m N r 𝕜) : EconomySVD N m r 𝕜 := ⟨D.V, D.σ, D.W⟩

theorem EconomySVD.conjTranspose_def (D : EconomySVD m N r 𝕜) :
    D.conjTranspose = ⟨D.V, D.σ, D.W⟩ := rfl

@[simp, grind =] theorem EconomySVD.conjTranspose_W (D : EconomySVD m N r 𝕜) :
    D.conjTranspose.W = D.V := rfl

@[simp, grind =] theorem EconomySVD.conjTranspose_σ (D : EconomySVD m N r 𝕜) :
    D.conjTranspose.σ = D.σ := rfl

@[simp, grind =] theorem EconomySVD.conjTranspose_V (D : EconomySVD m N r 𝕜) :
    D.conjTranspose.V = D.W := rfl

@[simp, grind =] theorem EconomySVD.conjTranspose_conjTranspose (D : EconomySVD m N r 𝕜) :
    D.conjTranspose.conjTranspose = D := rfl

section
variable [RCLike 𝕜]
/-- Reconstructed matrix `D.W * diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Vᴴ` of an economy SVD. -/
def EconomySVD.eval (D : EconomySVD m N r 𝕜) : Matrix m N 𝕜 :=
  D.W * diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Vᴴ

theorem EconomySVD.eval_def (D : EconomySVD m N r 𝕜) :
    D.eval = D.W * diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Vᴴ := rfl

@[simp, grind =] theorem EconomySVD.eval_apply (D : EconomySVD m N r 𝕜) (i : m) (j : N) :
    D.eval i j = ∑ k : Fin r, D.W i k * (D.σ k : 𝕜) * star (D.V j k) := by
  rw [EconomySVD.eval_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, conjTranspose_apply]

@[simp, grind =] theorem EconomySVD.conjTranspose_eval (D : EconomySVD m N r 𝕜) :
    D.conjTranspose.eval = D.evalᴴ := by
  ext j i
  simp only [EconomySVD.eval_apply, conjTranspose_W, conjTranspose_σ, conjTranspose_V,
    Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.star_def, RCLike.conj_ofReal]; ring

/-- Predicate asserting that `D` is an economy SVD of `A`: `D.Wᴴ * D.W = 1`, `D.Vᴴ * D.V = 1`,
`∀ i, 0 < D.σ i`, and `A = D.eval`. -/
def EconomySVD.IsEconomySVD [Fintype m] [Fintype N] (D : EconomySVD m N r 𝕜)
    (A : Matrix m N 𝕜) : Prop :=
  D.Wᴴ * D.W = 1 ∧ D.Vᴴ * D.V = 1 ∧ (∀ i, 0 < D.σ i) ∧ A = D.eval

theorem EconomySVD.isEconomySVD_def [Fintype m] [Fintype N] (D : EconomySVD m N r 𝕜)
    (A : Matrix m N 𝕜) : D.IsEconomySVD A ↔
      D.Wᴴ * D.W = 1 ∧ D.Vᴴ * D.V = 1 ∧ (∀ i, 0 < D.σ i) ∧ A = D.eval := Iff.rfl

@[simp, grind =] theorem EconomySVD.isEconomySVD_iff [Fintype m] [Fintype N]
    (D : EconomySVD m N r 𝕜) (A : Matrix m N 𝕜) : D.IsEconomySVD A ↔
      D.Wᴴ * D.W = 1 ∧ D.Vᴴ * D.V = 1 ∧ (∀ i, 0 < D.σ i) ∧ A = D.eval := Iff.rfl

/-- Conjugate-transposing an economy SVD of `A` yields an economy SVD of `Aᴴ`. -/
theorem EconomySVD.IsEconomySVD.conjTranspose [Fintype m] [Fintype N]
    {D : EconomySVD m N r 𝕜} {A : Matrix m N 𝕜} (h : D.IsEconomySVD A) :
    D.conjTranspose.IsEconomySVD Aᴴ :=
  ⟨h.2.1, h.1, h.2.2.1, by rw [EconomySVD.conjTranspose_eval, h.2.2.2]⟩
end
end
end EconomySVDDefs

section EconomySVDFacts
variable {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype N]

private lemma mulVec_injective_of_conjTranspose_mul_self_eq_one {a b : Type*} [Fintype a]
    [Fintype b] [DecidableEq b] {W : Matrix a b 𝕜} (hW : Wᴴ * W = 1) :
    Function.Injective W.mulVec := fun x y hxy ↦ by
  have hmul : (Wᴴ * W) *ᵥ x = (Wᴴ * W) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [hW, one_mulVec] using hmul

private lemma isHermitian_diagonal_ofReal {k : Type*} [DecidableEq k] (f : k → ℝ) :
    (diagonal (fun i ↦ (f i : 𝕜))).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext i; exact RCLike.conj_ofReal _

private lemma diagonal_ofReal_mul_inv {k : Type*} [Fintype k] [DecidableEq k] (σ : k → ℝ)
    (hσ : ∀ i, 0 < σ i) : diagonal (fun i ↦ (σ i : 𝕜)) * diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')

private lemma diagonal_inv_mul_ofReal {k : Type*} [Fintype k] [DecidableEq k] (σ : k → ℝ)
    (hσ : ∀ i, 0 < σ i) : diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) * diagonal (fun i ↦ (σ i : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')

/-- The left singular vectors `D.W` of an economy SVD have injective `mulVec`. -/
theorem EconomySVD.IsEconomySVD.mulVec_injective_W {r : ℕ} {D : EconomySVD m N r 𝕜}
    {A : Matrix m N 𝕜} (h : D.IsEconomySVD A) : Function.Injective D.W.mulVec :=
  mulVec_injective_of_conjTranspose_mul_self_eq_one h.1

/-- The right singular vectors `D.V` of an economy SVD have injective `mulVec`. -/
theorem EconomySVD.IsEconomySVD.mulVec_injective_V {r : ℕ} {D : EconomySVD m N r 𝕜}
    {A : Matrix m N 𝕜} (h : D.IsEconomySVD A) : Function.Injective D.V.mulVec :=
  mulVec_injective_of_conjTranspose_mul_self_eq_one h.2.1

/-- The inner dimension `r` of an economy SVD of `A` equals `A.rank`. -/
theorem EconomySVD.IsEconomySVD.rank_eq {r : ℕ} {D : EconomySVD m N r 𝕜} {A : Matrix m N 𝕜}
    (h : D.IsEconomySVD A) : A.rank = r := by
  rcases h with ⟨hW, hV, hσ, rfl⟩
  have hWrank := D.W.rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_injective_of_conjTranspose_mul_self_eq_one hW)
  have hVrank := D.V.rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_injective_of_conjTranspose_mul_self_eq_one hV)
  have hSdet : IsUnit (diagonal (fun i ↦ (D.σ i : 𝕜))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ RCLike.ofReal_ne_zero.mpr (hσ i).ne'
  rw [EconomySVD.eval_def, Matrix.mul_assoc, rank_mul_eq_right_of_rank_eq_card _ _ hWrank,
    rank_mul_eq_right_of_isUnit_det _ _ hSdet, rank_conjTranspose_of_field, hVrank,
    Fintype.card_fin]

/-- **Unconditional existence of an economy SVD over `RCLike` fields**: every finite matrix
`A : Matrix m N 𝕜` admits an economy SVD of inner rank `A.rank`. -/
theorem exists_isEconomySVD (A : Matrix m N 𝕜) :
    ∃ D : EconomySVD m N A.rank 𝕜, D.IsEconomySVD A := by
  classical
  let T : EuclideanSpace 𝕜 N →ₗ[𝕜] EuclideanSpace 𝕜 m := A.toEuclideanLin
  have hrank_eq : Module.finrank 𝕜 (LinearMap.range T) = A.rank :=
    A.rank_eq_finrank_range_toEuclideanLin.symm
  have hr_le : A.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 N) := by
    rw [finrank_euclideanSpace]; exact A.rank_le_card_width
  let idx : Fin A.rank → Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 N)) := Fin.castLE hr_le
  have hidx_inj : Function.Injective idx := Fin.castLE_injective hr_le
  let v : Fin A.rank → EuclideanSpace 𝕜 N := fun k ↦ T.rightSingularBasis (idx k)
  let u : Fin A.rank → EuclideanSpace 𝕜 m := fun k ↦ T.leftSingularVector (idx k)
  let σ : Fin A.rank → ℝ := fun k ↦ T.singularValues k
  have hσ_pos : ∀ k : Fin A.rank, 0 < σ k := fun k ↦
    T.singularValues_pos_iff_lt_finrank_range.mpr (by rw [hrank_eq]; exact k.isLt)
  let D : EconomySVD m N A.rank 𝕜 :=
    ⟨Matrix.of fun i k ↦ (u k).ofLp i, σ, Matrix.of fun j k ↦ (v k).ofLp j⟩
  have hW_gram : D.Wᴴ * D.W = 1 := by
    ext a b
    rw [show (D.Wᴴ * D.W) a b = ⟪u a, u b⟫_𝕜 by
      simp only [D, Matrix.mul_apply, conjTranspose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply', RCLike.star_def], T.inner_leftSingularVector (idx a) (idx b)]
    have hne : T.singularValues (idx a) ≠ 0 := by
      simpa only [idx, Fin.val_castLE] using (hσ_pos a).ne'
    simp only [hne, ne_eq, not_false_eq_true, and_true, hidx_inj.eq_iff, Matrix.one_apply]
  have hV_gram : D.Vᴴ * D.V = 1 := by
    ext a b
    rw [show (D.Vᴴ * D.V) a b = ⟪v a, v b⟫_𝕜 by
      simp only [D, Matrix.mul_apply, conjTranspose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply', RCLike.star_def],
      orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal (idx a) (idx b)]
    simp only [hidx_inj.eq_iff, Matrix.one_apply]
  have hT_sum : T = ∑ k : Fin A.rank, ((σ k : ℝ) : 𝕜) •
      (InnerProductSpace.rankOne 𝕜 (u k) (v k)).toLinearMap := by
    rw [T.eq_sum_singularValues_smul_rankOne]
    have hsub :
        (∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 N)), ((T.singularValues i : ℝ) : 𝕜) •
            (InnerProductSpace.rankOne 𝕜 (T.leftSingularVector i)
              (T.rightSingularBasis i)).toLinearMap) =
          ∑ i ∈ Finset.univ.image idx, ((T.singularValues i : ℝ) : 𝕜) •
            (InnerProductSpace.rankOne 𝕜 (T.leftSingularVector i)
              (T.rightSingularBasis i)).toLinearMap := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hge : A.rank ≤ (i : ℕ) := by
        by_contra hlt; push Not at hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hz : T.singularValues i = 0 :=
        T.singularValues_eq_zero_iff_le_finrank_range.mpr (by rw [hrank_eq]; exact hge)
      simp [hz]
    rw [hsub, Finset.sum_image (fun _ _ _ _ hab ↦ hidx_inj hab)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [σ, u, v, idx]
  have hA_eq : A = D.eval := by
    have hsymm := congrArg Matrix.toEuclideanLin.symm hT_sum
    rw [LinearEquiv.symm_apply_apply, map_sum] at hsymm
    conv_lhs => rw [hsymm.trans <| Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne]]
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.star_apply, EconomySVD.eval_apply, of_apply, D]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨D, hW_gram, hV_gram, hσ_pos, hA_eq⟩

/-- **Moore–Penrose pseudoinverse from an economy SVD**. -/
theorem EconomySVD.IsEconomySVD.pinv_eq {r : ℕ} {D : EconomySVD m N r 𝕜} {A : Matrix m N 𝕜}
    (h : D.IsEconomySVD A) : A.pinv = D.V * diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ := by
  classical
  rcases h with ⟨hW, hV, hσ, rfl⟩
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  let Smat : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun i ↦ (D.σ i : 𝕜)
  let Sinv : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun i ↦ ((D.σ i : 𝕜))⁻¹
  have hAG : D.eval * (D.V * Sinv * D.Wᴴ) = D.W * D.Wᴴ := by
    rw [EconomySVD.eval_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Vᴴ, hV, Matrix.one_mul, ← Matrix.mul_assoc Smat,
      diagonal_ofReal_mul_inv D.σ hσ, Matrix.one_mul]
  have hGA : (D.V * Sinv * D.Wᴴ) * D.eval = D.V * D.Vᴴ := by
    rw [EconomySVD.eval_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Wᴴ, hW, Matrix.one_mul, ← Matrix.mul_assoc Sinv,
      diagonal_inv_mul_ofReal D.σ hσ, Matrix.one_mul]
  rw [isMoorePenroseInverse_iff, hAG, hGA]
  refine ⟨?_, ?_, isHermitian_mul_conjTranspose_self D.W, isHermitian_mul_conjTranspose_self D.V⟩
  · rw [EconomySVD.eval_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Wᴴ, hW, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.Vᴴ, hV, Matrix.one_mul]

/-- Right-factor extraction: `Aᴴ * D.W * diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) = D.V`. -/
theorem EconomySVD.IsEconomySVD.rightFactor_eq {r : ℕ} {D : EconomySVD m N r 𝕜} {A : Matrix m N 𝕜}
    (h : D.IsEconomySVD A) : Aᴴ * D.W * diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) = D.V := by
  rcases h with ⟨hW, _, hσ, rfl⟩
  rw [EconomySVD.eval_def, conjTranspose_mul, conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_diagonal_ofReal D.σ).eq]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Wᴴ, hW, Matrix.one_mul, diagonal_ofReal_mul_inv D.σ hσ, Matrix.mul_one]

/-- Target Gram factorization: `A * Aᴴ = D.W * diagonal (fun i ↦ ((D.σ i ^ 2 : ℝ) : 𝕜)) * D.Wᴴ`. -/
theorem EconomySVD.IsEconomySVD.mul_conjTranspose_self {r : ℕ} {D : EconomySVD m N r 𝕜}
    {A : Matrix m N 𝕜} (h : D.IsEconomySVD A) :
    A * Aᴴ = D.W * diagonal (fun i ↦ ((D.σ i ^ 2 : ℝ) : 𝕜)) * D.Wᴴ := by
  rcases h with ⟨_, hV, _, rfl⟩
  rw [EconomySVD.eval_def, conjTranspose_mul, conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_diagonal_ofReal D.σ).eq]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Vᴴ, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp only [sq, RCLike.ofReal_mul]

/-- Source Gram factorization: `Aᴴ * A = D.V * diagonal (fun i ↦ ((D.σ i ^ 2 : ℝ) : 𝕜)) * D.Vᴴ`. -/
theorem EconomySVD.IsEconomySVD.conjTranspose_mul_self {r : ℕ} {D : EconomySVD m N r 𝕜}
    {A : Matrix m N 𝕜} (h : D.IsEconomySVD A) :
    Aᴴ * A = D.V * diagonal (fun i ↦ ((D.σ i ^ 2 : ℝ) : 𝕜)) * D.Vᴴ := by
  simpa only [EconomySVD.conjTranspose_W, EconomySVD.conjTranspose_σ,
    Matrix.conjTranspose_conjTranspose] using h.conjTranspose.mul_conjTranspose_self

/-- **Full-column-rank factored pseudoinverse**: if `Wᴴ * W = 1`, `∀ i, 0 < σ i`, and `IsUnit S`,
then `(W * diagonal (fun i ↦ (σ i : 𝕜)) * S).pinv = S⁻¹ * diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) * Wᴴ`. -/
theorem pinv_mul_diagonal_mul_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {W : Matrix m k 𝕜} (hW : Wᴴ * W = 1) {σ : k → ℝ} (hσ : ∀ i, 0 < σ i)
    {S : Matrix k k 𝕜} (hS : IsUnit S) :
    (W * diagonal (fun i ↦ (σ i : 𝕜)) * S).pinv =
      S⁻¹ * diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) * Wᴴ := by
  classical
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hSdet := (isUnit_iff_isUnit_det S).mp hS
  let Smat : Matrix k k 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  let Sinv : Matrix k k 𝕜 := diagonal fun i ↦ ((σ i : 𝕜))⁻¹
  have hAG : (W * Smat * S) * (S⁻¹ * Sinv * Wᴴ) = W * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S, mul_nonsing_inv S hSdet, Matrix.one_mul, ← Matrix.mul_assoc Smat,
      diagonal_ofReal_mul_inv σ hσ, Matrix.one_mul]
  have hGA : (S⁻¹ * Sinv * Wᴴ) * (W * Smat * S) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, ← Matrix.mul_assoc Sinv,
      diagonal_inv_mul_ofReal σ hσ, Matrix.one_mul, nonsing_inv_mul S hSdet]
  rw [isMoorePenroseInverse_iff, hAG, hGA]
  refine ⟨?_, by rw [Matrix.one_mul], isHermitian_mul_conjTranspose_self W, isHermitian_one⟩
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]

/-- Specialization of `Matrix.pinv_mul_diagonal_mul_of_isUnit` to `S ∈ unitaryGroup k 𝕜`. -/
theorem pinv_mul_diagonal_mul_of_mem_unitaryGroup {k : Type*} [Fintype k] [DecidableEq k]
    {W : Matrix m k 𝕜} (hW : Wᴴ * W = 1) {σ : k → ℝ} (hσ : ∀ i, 0 < σ i)
    {S : Matrix k k 𝕜} (hS : S ∈ unitaryGroup k 𝕜) :
    (W * diagonal (fun i ↦ (σ i : 𝕜)) * S).pinv =
      Sᴴ * diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) * Wᴴ := by
  have hunit : IsUnit S := Unitary.isUnit_coe (U := (⟨S, hS⟩ : unitaryGroup k 𝕜))
  have hinv : S⁻¹ = Sᴴ := Matrix.inv_eq_right_inv
    (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hS)
  rw [pinv_mul_diagonal_mul_of_isUnit hW hσ hunit, hinv]
end EconomySVDFacts

section PinvTranspose
/-- Transposition preserves the Moore–Penrose `{1,2,3,4}`-inverse relation over any commutative
star-semiring `R`. -/
theorem isMoorePenroseInverse_transpose_iff {R m N : Type*} [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype N] {A : Matrix m N R} {G : Matrix N m R} :
    IsMoorePenroseInverse Aᵀ Gᵀ ↔ IsMoorePenroseInverse A G := by
  have h3 : (Aᵀ * Gᵀ).IsHermitian ↔ (G * A).IsHermitian := by
    rw [← transpose_mul, IsHermitian, conjTranspose_transpose_eq_transpose_conjTranspose,
      transpose_inj, IsHermitian]
  have h4 : (Gᵀ * Aᵀ).IsHermitian ↔ (A * G).IsHermitian := by
    rw [← transpose_mul, IsHermitian, conjTranspose_transpose_eq_transpose_conjTranspose,
      transpose_inj, IsHermitian]
  rw [isMoorePenroseInverse_iff, isMoorePenroseInverse_iff, h3, h4, ← transpose_mul,
    ← transpose_mul, ← Matrix.mul_assoc, transpose_inj, ← transpose_mul, ← transpose_mul,
    ← Matrix.mul_assoc, transpose_inj]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, d, c⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, d, c⟩⟩

/-- Transposition commutes with the Moore–Penrose pseudoinverse over any star-ordered field,
generalizing the real identity to arbitrary star-ordered fields. -/
@[simp, grind =] theorem pinv_transpose_eq {R m N : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype N] (A : Matrix m N R) : Aᵀ.pinv = A.pinvᵀ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_transpose_iff.mpr (isMoorePenroseInverse_pinv A))
end PinvTranspose

/-! ### 2. Column-major vectorization, Kronecker, Hadamard, and Khatri–Rao identities -/

section ColVecDefs
variable {n m α : Type*}

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius
variable [Fintype n] [Fintype m]
/-- Under `Matrix.Norms.Frobenius`, `Matrix.vec` preserves the Frobenius inner product. -/
theorem frobenius_inner_eq_inner_toLp_vec {𝕜 : Type*} [RCLike 𝕜] (X Y : Matrix n m 𝕜) :
    ⟪X, Y⟫_𝕜 = ⟪WithLp.toLp 2 (vec X), WithLp.toLp 2 (vec Y)⟫_𝕜 := by
  rw [frobenius_inner_def, PiLp.inner_apply, Fintype.sum_prod_type]; exact Finset.sum_comm

private lemma norm_toLp_vec_eq [SeminormedAddCommGroup α] (X : Matrix n m α) :
    ‖WithLp.toLp 2 (vec X)‖ = ‖X‖ := by
  rw [PiLp.norm_eq_of_L2, frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
  simp_rw [Real.rpow_two, vec]; rw [Finset.sum_comm]

/-- Under `Matrix.Norms.Frobenius`, `‖WithLp.toLp 2 (vec X)‖ ^ 2 = ‖X‖ ^ 2`. -/
theorem norm_toLp_vec_sq [SeminormedAddCommGroup α] (X : Matrix n m α) :
    ‖WithLp.toLp 2 (vec X)‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [norm_toLp_vec_eq]
end FrobeniusNorm
end ColVecDefs

section KroneckerKhatriRaoAlgebra
/-- **Khatri–Rao vectorization identity**: `vec (B * diagonal α * Cᵀ) = (C.khatriRao B) *ᵥ α`. -/
theorem vec_mul_diagonal_mul_transpose {n m ℓ R : Type*} [CommSemiring R] [Fintype ℓ]
    [DecidableEq ℓ] (B : Matrix n ℓ R) (α : ℓ → R) (C : Matrix m ℓ R) :
    vec (B * diagonal α * Cᵀ) = (C.khatriRao B) *ᵥ α := by
  ext ⟨j, i⟩; rw [vec, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.mulVec, dotProduct, khatriRao_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right-weight Kronecker–Khatri–Rao mixed product with identity left factor. -/
theorem kronecker_one_mul_khatriRao {n m q ℓ R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq n] (Ω : Matrix m q R) (C : Matrix m ℓ R) (B : Matrix n ℓ R) :
    (Ωᵀ ⊗ₖ (1 : Matrix n n R)) * (C.khatriRao B) = (Ωᵀ * C).khatriRao B := by
  rw [kronecker_mul_khatriRao, Matrix.one_mul]

/-- **Khatri–Rao–Hadamard adjoint contraction identity**. -/
theorem conjTranspose_khatriRao_mulVec_vec {m n ℓ R : Type*} [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype n] (C : Matrix m ℓ R) (B : Matrix n ℓ R) (Y : Matrix n m R) :
    (C.khatriRao B)ᴴ *ᵥ vec Y = (Cᴴ ⊙ (Bᴴ * Y)) *ᵥ (fun _ : m ↦ (1 : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, khatriRao_apply, vec,
    hadamard_apply, Matrix.mul_apply, Fintype.sum_prod_type, star_mul', mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Gram–Hadamard identity for `Matrix.khatriRao` in Hadamard notation**. -/
theorem conjTranspose_khatriRao_mul_khatriRao_eq_hadamard {m n ℓ R : Type*} [CommSemiring R]
    [StarRing R] [Fintype m] [Fintype n] (C : Matrix m ℓ R) (B : Matrix n ℓ R) :
    (C.khatriRao B)ᴴ * (C.khatriRao B) = (Cᴴ * C) ⊙ (Bᴴ * B) :=
  conjTranspose_khatriRao_mul_khatriRao C B
end KroneckerKhatriRaoAlgebra

section SchurProductPosDef

/-- **Schur product positive-definiteness theorem**: if `P : Matrix ℓ ℓ 𝕜` is positive definite
and `Q : Matrix ℓ ℓ 𝕜` is positive semidefinite with `∀ j, 0 < RCLike.re (Q j j)`, then `P ⊙ Q`
is positive definite. -/
theorem PosDef.hadamard_of_posSemidef {ℓ 𝕜 : Type*} [RCLike 𝕜] [Finite ℓ]
    {P Q : Matrix ℓ ℓ 𝕜} (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hdiag : ∀ j, 0 < RCLike.re (Q j j)) : (P ⊙ Q).PosDef := by
  classical
  have := Fintype.ofFinite ℓ
  obtain ⟨U, d, hd, hQspec⟩ := hQ.exists_unitary_mul_diagonal_mul_conjTranspose
  have hQentry (i j : ℓ) : Q i j = ∑ k : ℓ, (d k : 𝕜) * (U : Matrix ℓ ℓ 𝕜) i k *
      star ((U : Matrix ℓ ℓ 𝕜) j k) := by
    rw [hQspec, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, conjTranspose_apply]; ring
  have hHerm : (P ⊙ Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_hadamard, hQ.isHermitian.eq, hP.isHermitian.eq, hadamard_comm]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let u : ℓ → (ℓ → 𝕜) := fun k i ↦ star ((U : Matrix ℓ ℓ 𝕜) i k) * x i
  have hquad : star x ⬝ᵥ ((P ⊙ Q) *ᵥ x) = ∑ k : ℓ, (d k : 𝕜) * (star (u k) ⬝ᵥ (P *ᵥ u k)) := by
    symm; simp only [u, dotProduct, mulVec, hadamard_apply, Pi.star_apply, hQentry, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hk₀ : ∃ k : ℓ, d k ≠ 0 ∧ (U : Matrix ℓ ℓ 𝕜) j₀ k ≠ 0 := by
    by_contra! hzero
    have hQjj : Q j₀ j₀ = 0 := by
      rw [hQentry]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hdk : d k = 0 <;> simp [hdk, hzero]
    have hpos := hdiag j₀; rw [hQjj, map_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨k₀, hdk₀, hUk₀⟩ := hk₀
  have hu₀ : u k₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h j₀; simp only [u, Pi.zero_apply, mul_eq_zero, star_eq_zero] at h0
    exact h0.elim hUk₀ hj₀
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (RCLike.ofReal_nonneg.mpr (hd k))
      (hP.posSemidef.dotProduct_mulVec_nonneg (u k)))
    ⟨k₀, Finset.mem_univ k₀, mul_pos
      (RCLike.ofReal_pos.mpr (lt_of_le_of_ne (hd k₀) (Ne.symm hdk₀)))
      (hP.dotProduct_mulVec_pos hu₀)⟩

/-- If `P : Matrix ℓ ℓ 𝕜` is positive definite and every column of `C : Matrix m ℓ 𝕜` is nonzero,
then `P ⊙ (Cᴴ * C)` is positive definite. -/
theorem PosDef.hadamard_conjTranspose_mul_self {m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Finite ℓ]
    {P : Matrix ℓ ℓ 𝕜} (hP : P.PosDef) {C : Matrix m ℓ 𝕜} (hC : ∀ j, C.col j ≠ 0) :
    (P ⊙ (Cᴴ * C)).PosDef := by
  refine hP.hadamard_of_posSemidef (posSemidef_conjTranspose_mul_self C) fun j ↦ ?_
  have hdiag : (Cᴴ * C) j j = ((∑ i : m, ‖C i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply, RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hdiag, RCLike.ofReal_re]
  obtain ⟨i₀, hi₀⟩ : ∃ i, C i j ≠ 0 := by by_contra! hzero; exact hC j (funext fun i ↦ hzero i)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

/-- If `B.mulVec` is injective and every column of `C` is nonzero, then `(Bᴴ * B) ⊙ (Cᴴ * C)` is
positive definite. -/
theorem posDef_hadamard_gram_of_mulVec_injective {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype m] [Fintype ℓ] {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hB : Function.Injective B.mulVec) (hC : ∀ j, C.col j ≠ 0) :
    ((Bᴴ * B) ⊙ (Cᴴ * C)).PosDef :=
  (PosDef.conjTranspose_mul_self B hB).hadamard_conjTranspose_mul_self hC

/-- If `(C.khatriRao B).mulVec` is injective over a nontrivial semiring, then every column of `C`
is nonzero. -/
theorem col_ne_zero_of_khatriRao_mulVec_injective {m n ℓ R : Type*} [Semiring R] [Nontrivial R]
    [Fintype ℓ] {C : Matrix m ℓ R} {B : Matrix n ℓ R}
    (hCB : Function.Injective (C.khatriRao B).mulVec) (j : ℓ) : C.col j ≠ 0 := by
  classical
  intro hzero
  have hmul : (C.khatriRao B) *ᵥ (Pi.single j (1 : R)) = (C.khatriRao B) *ᵥ 0 := by
    ext ⟨i, k⟩; have hi : C i j = 0 := congrFun hzero i
    rw [mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l = j <;> simp [hlj, hi, Pi.single_eq_of_ne]
  have h10 := congrFun (hCB hmul) j; simp at h10

/-- **Khatri–Rao full-column-rank criterion**: if `B.mulVec` is injective and every column of `C`
is nonzero, then `(C.khatriRao B).mulVec` is injective. -/
theorem khatriRao_mulVec_injective_of_mulVec_injective {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Finite n]
    [Finite m] [Fintype ℓ] {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hB : Function.Injective B.mulVec) (hC : ∀ j, C.col j ≠ 0) :
    Function.Injective (C.khatriRao B).mulVec := by
  classical
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have hpd : ((C.khatriRao B)ᴴ * (C.khatriRao B)).PosDef := by
    rw [conjTranspose_khatriRao_mul_khatriRao_eq_hadamard, hadamard_comm]
    exact posDef_hadamard_gram_of_mulVec_injective hB hC
  exact (isUnit_conjTranspose_mul_self_iff_mulVec_injective (C.khatriRao B)).mp hpd.isUnit

/-- **Orthonormal-left Khatri–Rao full-column-rank criterion**: if `Bᴴ * B = 1` and every column
of `C` is nonzero, then `(C.khatriRao B).mulVec` is injective. -/
theorem khatriRao_mulVec_injective_of_conjTranspose_mul_self_eq_one {n m ℓ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Finite m] [Fintype ℓ] [DecidableEq ℓ] {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hB : Bᴴ * B = 1) (hC : ∀ j, C.col j ≠ 0) : Function.Injective (C.khatriRao B).mulVec :=
  khatriRao_mulVec_injective_of_mulVec_injective
    (mulVec_injective_of_conjTranspose_mul_self_eq_one hB) hC

/-- Symmetric **Khatri–Rao full-column-rank criterion**: if `C.mulVec` is injective and every
column of `B` is nonzero, then `(C.khatriRao B).mulVec` is injective. -/
theorem khatriRao_mulVec_injective_of_right_mulVec_injective {n m ℓ 𝕜 : Type*} [RCLike 𝕜]
    [Finite n] [Finite m] [Fintype ℓ] {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hC : Function.Injective C.mulVec) (hB : ∀ j, B.col j ≠ 0) :
    Function.Injective (C.khatriRao B).mulVec := by
  classical
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have hpd : ((C.khatriRao B)ᴴ * (C.khatriRao B)).PosDef := by
    rw [conjTranspose_khatriRao_mul_khatriRao_eq_hadamard]
    exact posDef_hadamard_gram_of_mulVec_injective hC hB
  exact (isUnit_conjTranspose_mul_self_iff_mulVec_injective (C.khatriRao B)).mp hpd.isUnit
end SchurProductPosDef

/-! ### 3. Drmač's Weighted Khatri–Rao Frobenius Least-Squares Theorem -/

section WeightedKhatriRaoLS
section Defs
variable {p n m ℓ q R : Type*} [CommRing R] [Fintype n] [Fintype m] [Fintype ℓ] [DecidableEq ℓ]
/-- The weighted Khatri–Rao approximation residual `Ω₁ * (X - B * diagonal α * Cᵀ) * Ω`. -/
def weightedKhatriRaoResidual (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R)
    (C : Matrix m ℓ R) (Ω : Matrix m q R) (α : ℓ → R) : Matrix p q R :=
  Ω₁ * (X - B * diagonal α * Cᵀ) * Ω

theorem weightedKhatriRaoResidual_def (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R)
    (C : Matrix m ℓ R) (Ω : Matrix m q R) (α : ℓ → R) :
    weightedKhatriRaoResidual Ω₁ X B C Ω α = Ω₁ * (X - B * diagonal α * Cᵀ) * Ω := rfl

/-- Vectorization of `weightedKhatriRaoResidual` via `(Ωᵀ * C).khatriRao (Ω₁ * B)`. -/
theorem vec_weightedKhatriRaoResidual (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R)
    (C : Matrix m ℓ R) (Ω : Matrix m q R) (α : ℓ → R) :
    vec (weightedKhatriRaoResidual Ω₁ X B C Ω α) =
      (Ωᵀ ⊗ₖ Ω₁) *ᵥ vec X - ((Ωᵀ * C).khatriRao (Ω₁ * B)) *ᵥ α := by
  rw [weightedKhatriRaoResidual_def, Matrix.mul_sub, Matrix.sub_mul, vec_sub,
    ← kronecker_mul_khatriRao, ← mulVec_mulVec, ← vec_mul_diagonal_mul_transpose,
    kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose]

/-- Closed-form normal-equation solution `weightedKhatriRaoOpt` to Drmač's weighted Khatri–Rao
Frobenius least-squares problem. -/
noncomputable def weightedKhatriRaoOpt [StarRing R] [Fintype p] [Fintype q]
    (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R) (C : Matrix m ℓ R)
    (Ω : Matrix m q R) : ℓ → R :=
  ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ
    ((Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1))

theorem weightedKhatriRaoOpt_def [StarRing R] [Fintype p] [Fintype q]
    (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R) (C : Matrix m ℓ R)
    (Ω : Matrix m q R) : weightedKhatriRaoOpt Ω₁ X B C Ω =
      ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ
        ((Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) := rfl

@[simp, grind =] theorem weightedKhatriRaoOpt_zero [StarRing R] [Fintype p] [Fintype q]
    (Ω₁ : Matrix p n R) (B : Matrix n ℓ R) (C : Matrix m ℓ R) (Ω : Matrix m q R) :
    weightedKhatriRaoOpt Ω₁ (0 : Matrix n m R) B C Ω = 0 := by simp [weightedKhatriRaoOpt_def]
end Defs
private lemma weightedKhatriRaoGram_eq {p n m ℓ q R : Type*} [CommRing R] [StarRing R]
    [Fintype p] [Fintype n] [Fintype m] [Fintype q]
    (Ω₁ : Matrix p n R) (B : Matrix n ℓ R) (C : Matrix m ℓ R) (Ω : Matrix m q R) :
    ((Ωᵀ * C).khatriRao (Ω₁ * B))ᴴ * ((Ωᵀ * C).khatriRao (Ω₁ * B)) =
      (Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C) := by
  rw [conjTranspose_khatriRao_mul_khatriRao_eq_hadamard, hadamard_comm]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma weightedKhatriRaoRhs_eq {p n m ℓ q R : Type*} [CommRing R] [StarRing R]
    [Fintype p] [Fintype n] [Fintype m] [Fintype q]
    (Ω₁ : Matrix p n R) (X : Matrix n m R) (B : Matrix n ℓ R) (C : Matrix m ℓ R)
    (Ω : Matrix m q R) : ((Ωᵀ * C).khatriRao (Ω₁ * B))ᴴ *ᵥ ((Ωᵀ ⊗ₖ Ω₁) *ᵥ vec X) =
      (Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1) := by
  have htran : (Ω * Ωᴴ)ᵀ = Ωᵀᴴ * Ωᵀ := by
    rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
  calc ((Ωᵀ * C).khatriRao (Ω₁ * B))ᴴ *ᵥ ((Ωᵀ ⊗ₖ Ω₁) *ᵥ vec X)
      = (C.khatriRao B)ᴴ *ᵥ (((Ωᵀ ⊗ₖ Ω₁)ᴴ * (Ωᵀ ⊗ₖ Ω₁)) *ᵥ vec X) := by
          rw [← kronecker_mul_khatriRao, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (C.khatriRao B)ᴴ *ᵥ (((Ω * Ωᴴ)ᵀ ⊗ₖ (Ω₁ᴴ * Ω₁)) *ᵥ vec X) := by
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, htran]
    _ = (C.khatriRao B)ᴴ *ᵥ vec ((Ω₁ᴴ * Ω₁) * X * (Ω * Ωᴴ)) := by
          rw [kronecker_mulVec_vec, transpose_transpose]
    _ = (Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1) := by
          rw [conjTranspose_khatriRao_mulVec_vec]; simp only [Matrix.mul_assoc]

private lemma weighted_khatriRao_mulVec_injective {n m ℓ R : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ℓ] {Ω₁ : Matrix n n R}
    {Ω : Matrix m m R} {B : Matrix n ℓ R} {C : Matrix m ℓ R} (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    Function.Injective ((Ωᵀ * C).khatriRao (Ω₁ * B)).mulVec := by
  have hΩT : IsUnit Ωᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have hK_inj := mulVec_injective_of_isUnit (Matrix.IsUnit.kronecker hΩT hΩ₁)
  rw [← kronecker_mul_khatriRao]
  intro x y hxy; rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy; exact hCB (hK_inj hxy)

section GramAndNormal
variable {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ℓ]
/-- Under invertible square weights `Ω₁`, `Ω` and full-column-rank `C.khatriRao B`,
`(Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)` is positive definite. -/
theorem posDef_weightedKhatriRaoGram {Ω₁ : Matrix n n 𝕜} {Ω : Matrix m m 𝕜}
    {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω) (hCB : Function.Injective (C.khatriRao B).mulVec) :
    ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)).PosDef := by
  rw [← weightedKhatriRaoGram_eq]
  exact PosDef.conjTranspose_mul_self _ (weighted_khatriRao_mulVec_injective hΩ₁ hΩ hCB)
variable [DecidableEq ℓ]
/-- Under invertible square weights `Ω₁`, `Ω` and full-column-rank `C.khatriRao B`,
`(Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)` is invertible. -/
theorem isUnit_weightedKhatriRaoGram {Ω₁ : Matrix n n 𝕜} {Ω : Matrix m m 𝕜}
    {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω) (hCB : Function.Injective (C.khatriRao B).mulVec) :
    IsUnit ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)) :=
  (posDef_weightedKhatriRaoGram hΩ₁ hΩ hCB).isUnit

/-- Normal equation identity for `Matrix.weightedKhatriRaoOpt`. -/
theorem weightedKhatriRao_normal_eq (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)) *ᵥ weightedKhatriRaoOpt Ω₁ X B C Ω =
      (Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1) := by
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_weightedKhatriRaoGram hΩ₁ hΩ hCB)
  rw [weightedKhatriRaoOpt_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
section Optimality
open scoped Matrix.Norms.Frobenius
/-- **Pythagorean quadratic excess identity for Drmač's weighted Khatri–Rao problem**:
with `α_opt := weightedKhatriRaoOpt Ω₁ X B C Ω`,
`‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ ^ 2 =`
`‖weightedKhatriRaoResidual Ω₁ X B C Ω α_opt‖ ^ 2 + ‖Ω₁ * (B * diagonal (α_opt - α) * Cᵀ) * Ω‖ ^ 2`.
-/
theorem frobenius_norm_weightedKhatriRaoResidual_sq_eq (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    let α_opt := weightedKhatriRaoOpt Ω₁ X B C Ω
    ‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ ^ 2 =
      ‖weightedKhatriRaoResidual Ω₁ X B C Ω α_opt‖ ^ 2 +
        ‖Ω₁ * (B * diagonal (α_opt - α) * Cᵀ) * Ω‖ ^ 2 := by
  intro α_opt
  let S : Matrix (m × n) ℓ 𝕜 := (Ωᵀ * C).khatriRao (Ω₁ * B)
  let y : m × n → 𝕜 := (Ωᵀ ⊗ₖ Ω₁) *ᵥ vec X
  let r_opt : EuclideanSpace 𝕜 (m × n) := WithLp.toLp 2 (y - S *ᵥ α_opt)
  let d : EuclideanSpace 𝕜 (m × n) := WithLp.toLp 2 (S *ᵥ (α_opt - α))
  have hS_norm : Sᴴ *ᵥ (y - S *ᵥ α_opt) = 0 := by
    dsimp only [S, y]
    rw [mulVec_sub, weightedKhatriRaoRhs_eq, mulVec_mulVec, weightedKhatriRaoGram_eq,
      weightedKhatriRao_normal_eq Ω₁ X B C Ω hΩ₁ hΩ hCB, sub_self]
  have horth : ⟪r_opt, d⟫_𝕜 = 0 := by
    have hsum : ⟪r_opt, d⟫_𝕜 = ∑ k : ℓ, star ((Sᴴ *ᵥ (y - S *ᵥ α_opt)) k) * (α_opt - α) k := by
      simp only [r_opt, d, PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def, Matrix.mulVec,
        dotProduct, conjTranspose_apply, star_sum, star_mul', RingHomCompTriple.comp_apply,
        RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hS_norm]; simp
  have hsplit : WithLp.toLp 2 (y - S *ᵥ α) = r_opt + d := by
    ext p; have hp := congrFun (mulVec_sub S α_opt α) p
    simp only [r_opt, d, PiLp.add_apply, Pi.sub_apply, hp]; ring
  have h1 : ‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ ^ 2 = ‖r_opt + d‖ ^ 2 := by
    rw [← norm_toLp_vec_sq, vec_weightedKhatriRaoResidual, ← hsplit]
  have h2 : ‖weightedKhatriRaoResidual Ω₁ X B C Ω α_opt‖ ^ 2 = ‖r_opt‖ ^ 2 := by
    rw [← norm_toLp_vec_sq, vec_weightedKhatriRaoResidual]
  have h3 : ‖Ω₁ * (B * diagonal (α_opt - α) * Cᵀ) * Ω‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [← norm_toLp_vec_sq]
    dsimp only [d, S]
    rw [← kronecker_mul_khatriRao, ← mulVec_mulVec, ← vec_mul_diagonal_mul_transpose,
      kronecker_mulVec_vec, transpose_transpose]
  rw [h1, h2, h3, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    ← sq, ← sq]

/-- **Drmač's Weighted Khatri–Rao Frobenius Least-Squares Theorem (global optimality)**. -/
theorem frobenius_norm_weightedKhatriRaoResidual_opt_le (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    ‖weightedKhatriRaoResidual Ω₁ X B C Ω (weightedKhatriRaoOpt Ω₁ X B C Ω)‖ ≤
      ‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_weightedKhatriRaoResidual_sq_eq Ω₁ X B C Ω hΩ₁ hΩ hCB α]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Drmač's Weighted Khatri–Rao Frobenius Least-Squares Theorem (uniqueness)**. -/
theorem frobenius_norm_weightedKhatriRaoResidual_eq_opt_iff (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    ‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ =
        ‖weightedKhatriRaoResidual Ω₁ X B C Ω (weightedKhatriRaoOpt Ω₁ X B C Ω)‖ ↔
      α = weightedKhatriRaoOpt Ω₁ X B C Ω := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (fun v ↦ ‖weightedKhatriRaoResidual Ω₁ X B C Ω v‖) h⟩
  have hsq := frobenius_norm_weightedKhatriRaoResidual_sq_eq Ω₁ X B C Ω hΩ₁ hΩ hCB α
  dsimp only at hsq; rw [heq] at hsq
  have hzero : ‖Ω₁ * (B * diagonal (weightedKhatriRaoOpt Ω₁ X B C Ω - α) * Cᵀ) * Ω‖ = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hcol :
      ((Ωᵀ * C).khatriRao (Ω₁ * B)) *ᵥ (weightedKhatriRaoOpt Ω₁ X B C Ω - α) = 0 := by
    rw [← kronecker_mul_khatriRao, ← mulVec_mulVec, ← vec_mul_diagonal_mul_transpose,
      kronecker_mulVec_vec, transpose_transpose]
    rw [← norm_toLp_vec_eq] at hzero; exact congrArg WithLp.ofLp (norm_eq_zero.mp hzero)
  exact (sub_eq_zero.mp ((weighted_khatriRao_mulVec_injective hΩ₁ hΩ hCB)
    (hcol.trans (mulVec_zero _).symm))).symm

/-- Existence and uniqueness (`∃!`) of the global Frobenius minimizer. -/
theorem existsUnique_isMin_weightedKhatriRaoResidual (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    ∃! α : ℓ → 𝕜, ∀ β : ℓ → 𝕜,
      ‖weightedKhatriRaoResidual Ω₁ X B C Ω α‖ ≤ ‖weightedKhatriRaoResidual Ω₁ X B C Ω β‖ :=
  ⟨weightedKhatriRaoOpt Ω₁ X B C Ω,
    frobenius_norm_weightedKhatriRaoResidual_opt_le Ω₁ X B C Ω hΩ₁ hΩ hCB, fun α hα ↦
    (frobenius_norm_weightedKhatriRaoResidual_eq_opt_iff Ω₁ X B C Ω hΩ₁ hΩ hCB α).mp
      (le_antisymm (hα _)
        (frobenius_norm_weightedKhatriRaoResidual_opt_le Ω₁ X B C Ω hΩ₁ hΩ hCB α))⟩

/-- Bridge to Euclidean vector least-squares (`Matrix.IsLeastSquaresSol`) and `Matrix.pinv`. -/
theorem isLeastSquaresSol_weightedKhatriRaoOpt (Ω₁ : Matrix n n 𝕜) (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    let S : Matrix (m × n) ℓ 𝕜 := (Ωᵀ * C).khatriRao (Ω₁ * B)
    let b : EuclideanSpace 𝕜 (m × n) := WithLp.toLp 2 (vec (Ω₁ * X * Ω))
    S.IsLeastSquaresSol b (WithLp.toLp 2 (weightedKhatriRaoOpt Ω₁ X B C Ω)) ∧
      WithLp.toLp 2 (weightedKhatriRaoOpt Ω₁ X B C Ω) = S.pinv.toEuclideanLin b := by
  intro S b
  have hS_inj : Function.Injective S.mulVec := weighted_khatriRao_mulVec_injective hΩ₁ hΩ hCB
  have hnorm_eq : (Sᴴ * S) *ᵥ weightedKhatriRaoOpt Ω₁ X B C Ω = Sᴴ *ᵥ b.ofLp := by
    dsimp only [S, b]
    rw [weightedKhatriRaoGram_eq, weightedKhatriRao_normal_eq Ω₁ X B C Ω hΩ₁ hΩ hCB,
      ← weightedKhatriRaoRhs_eq, kronecker_mulVec_vec, transpose_transpose]
  refine ⟨(isLeastSquaresSol_iff_normal_mulVec).mpr hnorm_eq, ?_⟩
  have hdet := (isUnit_iff_isUnit_det _).mp
    ((isUnit_conjTranspose_mul_self_iff_mulVec_injective S).mpr hS_inj)
  have hopt : (Sᴴ * S)⁻¹ *ᵥ (Sᴴ *ᵥ b.ofLp) = weightedKhatriRaoOpt Ω₁ X B C Ω := by
    rw [← hnorm_eq, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  ext j; rw [toLpLin_apply, pinv_eq_of_mulVec_injective hS_inj, ← mulVec_mulVec, hopt,
    WithLp.ofLp_toLp]
end Optimality
end GramAndNormal

section Specializations
open scoped Matrix.Norms.Frobenius

/-- **One-sided specialization (`Ω₁ = 1`)** of `Matrix.weightedKhatriRaoOpt`. -/
theorem weightedKhatriRaoOpt_one_left {n m ℓ q 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype ℓ] [Fintype q] [DecidableEq ℓ]
    (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m q 𝕜) :
    weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω =
      ((Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) := by
  simp only [weightedKhatriRaoOpt_def, conjTranspose_one, Matrix.mul_one]
section
variable {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ℓ] [DecidableEq ℓ]
/-- One-sided (`Ω₁ = 1`) global Frobenius optimality of `weightedKhatriRaoOpt 1 X B C Ω`. -/
theorem frobenius_norm_weightedKhatriRaoResidual_one_left_opt_le (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    ‖(X - B * diagonal (weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω) * Cᵀ) * Ω‖ ≤
      ‖(X - B * diagonal α * Cᵀ) * Ω‖ := by
  simpa only [weightedKhatriRaoResidual_def, Matrix.one_mul] using
    frobenius_norm_weightedKhatriRaoResidual_opt_le 1 X B C Ω isUnit_one hΩ hCB α

/-- One-sided (`Ω₁ = 1`) Frobenius optimality uniqueness characterization. -/
theorem frobenius_norm_weightedKhatriRaoResidual_one_left_eq_iff (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    ‖(X - B * diagonal α * Cᵀ) * Ω‖ =
        ‖(X - B * diagonal (weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω) * Cᵀ) * Ω‖ ↔
      α = weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω := by
  simpa only [weightedKhatriRaoResidual_def, Matrix.one_mul] using
    frobenius_norm_weightedKhatriRaoResidual_eq_opt_iff 1 X B C Ω isUnit_one hΩ hCB α
end

/-- Under invertible `Ω` and nonzero columns of `C`, every column of `Ωᵀ * C` has strictly
positive squared Euclidean norm `∑ i, ‖(Ωᵀ * C) i j‖ ^ 2 > 0`. -/
theorem sum_norm_sq_col_transpose_mul_pos {m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω) {C : Matrix m ℓ 𝕜} (hC : ∀ j, C.col j ≠ 0) (j : ℓ) :
    0 < ∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 := by
  have hΩT : IsUnit Ωᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have hcol_ne : (Ωᵀ * C).col j ≠ 0 := fun hzero ↦ hC j <| mulVec_injective_of_isUnit hΩT <| by
    rw [mulVec_zero]; ext i
    simpa only [mulVec, dotProduct, Matrix.mul_apply, col_apply] using congrFun hzero i
  obtain ⟨i₀, hi₀⟩ : ∃ i, (Ωᵀ * C) i j ≠ 0 := by
    by_contra! hzero; exact hcol_ne (funext fun i ↦ hzero i)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

/-- When `Bᴴ * B = 1`, `(Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)` collapses to the diagonal matrix of
squared column norms of `Ωᵀ * C`. -/
theorem conjTranspose_mul_self_hadamard_weighted_eq_diagonal {n m ℓ q 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype m] [Fintype q] [DecidableEq ℓ]
    {B : Matrix n ℓ 𝕜} (hB : Bᴴ * B = 1) (C : Matrix m ℓ 𝕜) (Ω : Matrix m q 𝕜) :
    (Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C) =
      diagonal (fun j ↦ ((∑ i : q, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ) : 𝕜)) := by
  rw [hB, one_hadamard]; congr 1; funext j
  have hdiag : (Cᴴ * Ωᵀᴴ * Ωᵀ * C) j j = ((Ωᵀ * C)ᴴ * (Ωᵀ * C)) j j := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [diag_apply, hdiag, Matrix.mul_apply, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-- **Orthonormal-`B` specialization** (`Bᴴ * B = 1`, `Ω₁ = 1`): scales each contraction entry by
`((∑ i, ‖(Ωᵀ * C) i j‖ ^ 2)⁻¹ : 𝕜)`. -/
theorem weightedKhatriRaoOpt_one_left_of_conjTranspose_mul_self_eq_one {n m ℓ 𝕜 : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ℓ]
    [DecidableEq ℓ] (X : Matrix n m 𝕜) {B : Matrix n ℓ 𝕜} (hB : Bᴴ * B = 1) {C : Matrix m ℓ 𝕜}
    (hC : ∀ j, C.col j ≠ 0) {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω) :
    weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω =
      diagonal (fun j ↦ (((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜)) *ᵥ
        ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) := by
  have hinv :
      (diagonal (fun j : ℓ ↦ ((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ) : 𝕜)))⁻¹ =
        diagonal (fun j : ℓ ↦ (((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    rw [RCLike.ofReal_inv,
      mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (sum_norm_sq_col_transpose_mul_pos hΩ hC j).ne')]
  rw [weightedKhatriRaoOpt_one_left, conjTranspose_mul_self_hadamard_weighted_eq_diagonal hB C Ω,
    hinv]
end Specializations
end WeightedKhatriRaoLS

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses
open scoped Matrix.Norms.Frobenius

/-- Positive `Fin 2` witness for `EconomySVD`: `[[3, 0], [4, 0]]` admits a rank-`1` economy SVD
with singular value `5`, `A.rank = 1`, and `A.pinv = [[3/25, 4/25], [0, 0]]`. -/
theorem exists_isEconomySVD_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![3, 0], ![4, 0]]
    ∃ D : EconomySVD (Fin 2) (Fin 2) 1 𝕜,
      D.IsEconomySVD A ∧ A.rank = 1 ∧ A.pinv = Matrix.of ![![3 / 25, 4 / 25], ![0, 0]] := by
  intro A
  let W : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![3 / 5], ![4 / 5]]
  let V : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![1], ![0]]
  let D : EconomySVD (Fin 2) (Fin 2) 1 𝕜 := ⟨W, fun _ ↦ 5, V⟩
  have hW : D.Wᴴ * D.W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [D, W, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]; norm_num
  have hV : D.Vᴴ * D.V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : A = D.eval := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [A, D, W, V, EconomySVD.eval_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, of_apply, RCLike.star_def]
        push_cast; simp only [map_one, map_zero]; norm_num
  have hD : D.IsEconomySVD A := ⟨hW, hV, fun _ ↦ by norm_num, hA⟩
  refine ⟨D, hD, hD.rank_eq, ?_⟩; rw [hD.pinv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [D, W, V, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, conjTranspose_apply, of_apply, RCLike.star_def]
      push_cast; simp only [map_div₀, map_ofNat]; norm_num

/-- Negative `Fin 2` non-tautology witness for `EconomySVD.IsEconomySVD`. -/
theorem exists_not_isEconomySVD_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (D : EconomySVD (Fin 2) (Fin 2) 2 𝕜) (A : Matrix (Fin 2) (Fin 2) 𝕜),
      D.Wᴴ * D.W = 1 ∧ D.Vᴴ * D.V = 1 ∧ A = D.eval ∧ ¬ D.IsEconomySVD A := by
  let D : EconomySVD (Fin 2) (Fin 2) 2 𝕜 := ⟨1, ![1, 0], 1⟩
  exact ⟨D, D.eval, by simp [D], by simp [D], rfl, fun h ↦ by have h1 := h.2.2.1 1; simp [D] at h1⟩

/-- Positive `Fin 2` witness for Drmač's weighted Khatri–Rao Frobenius least-squares theorem. -/
theorem weightedKhatriRaoOpt_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let C : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![1, 1]]
    let Ω : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 2]
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 2], ![3, 4]]
    weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) 𝕜) X B C Ω = ![9 / 5, 4] ∧
      ‖(X - B * diagonal (weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) 𝕜) X B C Ω) * Cᵀ) *
          Ω‖ < ‖(X - B * diagonal (0 : Fin 2 → 𝕜) * Cᵀ) * Ω‖ := by
  intro B C Ω X
  have hB : Bᴴ * B = 1 := by simp [B]
  have hC : ∀ j : Fin 2, C.col j ≠ 0 := fun j h ↦ by
    fin_cases j <;> [have h0 := congrFun h 0; have h1 := congrFun h 1] <;> simp [C] at *
  have hΩ : IsUnit Ω := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]; norm_num
  have hrhs : (Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1) = ![9, 16] := by
    ext j; fin_cases j <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecMul_diagonal, map_ofNat, B, C, X, Ω]
        norm_num
  have hopt : weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) 𝕜) X B C Ω = ![9 / 5, 4] := by
    rw [weightedKhatriRaoOpt_one_left_of_conjTranspose_mul_self_eq_one X hB hC hΩ, hrhs]
    ext j; rw [mulVec_diagonal]; fin_cases j
    · have h0 : ∑ i : Fin 2, ‖(Ωᵀ * C) i 0‖ ^ 2 = 5 := by
        rw [Fin.sum_univ_two]; simp [Ω, C, Matrix.mul_apply]; norm_num
      change (((∑ i : Fin 2, ‖(Ωᵀ * C) i 0‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜) * (![9, 16] : Fin 2 → 𝕜) 0 =
        9 / 5
      rw [h0]; push_cast; norm_num
    · have h1 : ∑ i : Fin 2, ‖(Ωᵀ * C) i 1‖ ^ 2 = 4 := by
        rw [Fin.sum_univ_two]; simp [Ω, C, Matrix.mul_apply]; norm_num
      change (((∑ i : Fin 2, ‖(Ωᵀ * C) i 1‖ ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜) * (![9, 16] : Fin 2 → 𝕜) 1 = 4
      rw [h1]; push_cast; norm_num
  have hCB := khatriRao_mulVec_injective_of_conjTranspose_mul_self_eq_one hB hC
  have hle := frobenius_norm_weightedKhatriRaoResidual_one_left_opt_le X B C Ω hΩ hCB 0
  have hne : (0 : Fin 2 → 𝕜) ≠ weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) 𝕜) X B C Ω := by
    rw [hopt]; intro h; have h1 := congrFun h 1; norm_num at h1
  exact ⟨hopt, lt_of_le_of_ne hle fun heq ↦ hne
    ((frobenius_norm_weightedKhatriRaoResidual_one_left_eq_iff X B C Ω hΩ hCB 0).mp heq.symm)⟩

/-- Sharpness `Fin 2` witness: a zero column in `C` breaks injectivity and uniqueness. -/
theorem weightedKhatriRao_nonunique_zero_col_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    let I : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let C : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
    ¬ Function.Injective (C.khatriRao I).mulVec ∧ ¬ (∃! α : Fin 2 → 𝕜, ∀ β : Fin 2 → 𝕜,
      ‖weightedKhatriRaoResidual I X I C I α‖ ≤ ‖weightedKhatriRaoResidual I X I C I β‖) := by
  intro I C X; refine ⟨fun hinj ↦ col_ne_zero_of_khatriRao_mulVec_injective hinj 1
    (by ext i; fin_cases i <;> simp [C]), ?_⟩
  rintro ⟨α, _, huniq⟩
  have hmin (t : 𝕜) : ∀ β : Fin 2 → 𝕜,
      ‖weightedKhatriRaoResidual I X I C I ![1, t]‖ ≤
        ‖weightedKhatriRaoResidual I X I C I β‖ := fun β ↦ by
    have hres : weightedKhatriRaoResidual I X I C I ![1, t] = 0 := by
      rw [weightedKhatriRaoResidual_def, show I = 1 from rfl, Matrix.one_mul, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, C, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hres, norm_zero]; exact norm_nonneg _
  have h01 := congrFun ((huniq ![1, 0] (hmin 0)).trans (huniq ![1, 1] (hmin 1)).symm) 1
  norm_num at h01
end Witnesses
end Matrix
