module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.SpectralTermination

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG
import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

/-!
# Split vs. One-Sided Equivalence and Spectral Termination for Preconditioned Conjugate Gradients

This module establishes the exact algebraic, spectral, Krylov, and variational equivalence between
split preconditioning ($P^{-1/2} A P^{-1/2}$) and one-sided left preconditioning ($P^{-1} A$) for
Preconditioned Conjugate Gradients (PCG), together with exact finite-termination theorems under
standard Lean axioms:

1. **Split vs. one-sided similarity and shifted rank**: for SPD $P$, we prove similarity of
   $P^{-1} A$ and $P^{-1/2} A P^{-1/2}$ preserving characteristic polynomial, spectrum, minimal
   polynomial, and shifted rank $\mathrm{rank}(P^{-1/2} A P^{-1/2} - I) = \mathrm{rank}(A - P)$.
2. **One-sided Krylov and variational equivalence (Saad 2003, §9.2)**: for SPD $A$ and SPD
   preconditioner $P$ (with inverse preconditioner $K = P^{-1}$), we establish Krylov-subspace
   membership, Galerkin residual orthogonality, and energy-norm variational optimality of PCG over
   the one-sided affine Krylov space $x_0 + \mathcal{K}_k(P^{-1} A, P^{-1}(b - A x_0))$.
3. **Exact PCG termination and `[Nontrivial]` witness**: exact PCG convergence in at most the
   distinct eigenvalue count of $K^{1/2} A K^{1/2}$, the minimal polynomial degree of $P^{-1} A$,
   $\mathrm{rank}(K^{1/2} A K^{1/2} - I) + 1$, or $\mathrm{rank}(A - P) + 1$ steps, plus a
   concrete `Fin 3` SPD witness $(A, P)$ with $P \ne I$ where step `1` is strictly inexact and step
   `2` attains $A^{-1} b$.

## Main declarations

- `Matrix.leftPrecond_eq_conj_pcgPrecondMatrix`,
  `Matrix.charpoly_leftPrecond_eq_pcgPrecondMatrix`,
  `Matrix.spectrum_leftPrecond_eq_pcgPrecondMatrix`,
  `Matrix.minpoly_leftPrecond_eq_pcgPrecondMatrix`,
  `Matrix.rank_pcgPrecondMatrix_inv_sub_one_eq_rank_sub`.
- `Matrix.pcgIterate_sub_mem_krylovSubspace_leftPrecond`,
  `Matrix.pcgIterate_orthog_leftPrecond`, `Matrix.isLeast_energyNorm_pcgIterate_sub_leftPrecond`.
- `Matrix.pcgIterate_eq_of_distinctEigenvalueCount_le`,
  `Matrix.pcgIterate_eq_of_natDegree_minpoly_leftPrecond_le`,
  `Matrix.pcgIterate_eq_of_rank_sub_one_add_one_le`,
  `Matrix.pcgIterate_inv_eq_of_rank_sub_add_one_le`.
- `Matrix.exists_pcg_distinctEigenvalue_termination_fin_three`.

## References

* Samah Karim, Edgar Solomonik, *Efficient Preconditioners for Interior Point Methods via a New
  Schur Complement-Based Strategy*, arXiv:2104.12916 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder

/-! ### 1. Split vs. One-Sided Preconditioned CG Equivalence & Exact Termination -/

section SplitVsLeftPCG

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_cfc_sqrt_of_posDef {P : Matrix I I 𝕜} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) := by
  have hdet : (CFC.sqrt P).det ≠ 0 := by
    rw [hP.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hP.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hP.det_pos).1).ne'
  exact (CFC.sqrt P).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma toEuclideanLin_mul_apply_aux (M N : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_inv_cancel_aux {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧ M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply_aux, nonsing_inv_mul M hdet]; simp [toEuclideanLin],
    by rw [← toEuclideanLin_mul_apply_aux, mul_nonsing_inv M hdet]; simp [toEuclideanLin]⟩

private lemma conjAlgEquiv_aux {S : Matrix I I 𝕜} (hS : IsUnit S) :
    ∃ e : Matrix I I 𝕜 ≃ₐ[𝕜] Matrix I I 𝕜,
      (∀ X, e X = S⁻¹ * X * S) ∧ (∀ X, e.symm X = S * X * S⁻¹) := by
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  refine ⟨{
    toFun := fun X ↦ S⁻¹ * X * S
    invFun := fun X ↦ S * X * S⁻¹
    left_inv := fun X ↦ by
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv S hdet, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv S hdet,
        Matrix.one_mul]
    right_inv := fun X ↦ by
      simp only [Matrix.mul_assoc]
      rw [nonsing_inv_mul S hdet, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul S hdet,
        Matrix.one_mul]
    map_mul' := fun X Y ↦ by
      rw [show S⁻¹ * (X * Y) * S = S⁻¹ * X * (S * S⁻¹) * Y * S by
        rw [mul_nonsing_inv S hdet, Matrix.mul_one, Matrix.mul_assoc S⁻¹ X Y]]
      simp only [Matrix.mul_assoc]
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul]
  }, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Similarity between one-sided and split preconditioning**: for positive definite `P`,
`P⁻¹ * A = (CFC.sqrt P)⁻¹ * A.pcgPrecondMatrix P⁻¹ * CFC.sqrt P`. -/
theorem leftPrecond_eq_conj_pcgPrecondMatrix {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) :
    P⁻¹ * A = (CFC.sqrt P)⁻¹ * A.pcgPrecondMatrix P⁻¹ * CFC.sqrt P := by
  let S := CFC.sqrt P
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hPinv : P⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
      show S * S * (S⁻¹ * S⁻¹) = S * ((S * S⁻¹) * S⁻¹) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv S hSdet, Matrix.one_mul, mul_nonsing_inv S hSdet]
  rw [pcgPrecondMatrix_def, ← hP.posSemidef.inv_sqrt]
  change P⁻¹ * A = S⁻¹ * (S⁻¹ * A * S⁻¹) * S
  rw [show S⁻¹ * (S⁻¹ * A * S⁻¹) * S = (S⁻¹ * S⁻¹) * A * (S⁻¹ * S) by
        simp only [Matrix.mul_assoc],
    nonsing_inv_mul S hSdet, Matrix.mul_one, hPinv]

/-- **Characteristic polynomial equality** between one-sided left preconditioning `P⁻¹ * A` and
split preconditioning `A.pcgPrecondMatrix P⁻¹`. -/
theorem charpoly_leftPrecond_eq_pcgPrecondMatrix {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) :
    (P⁻¹ * A).charpoly = (A.pcgPrecondMatrix P⁻¹).charpoly := by
  have hSdet : IsUnit (CFC.sqrt P).det :=
    (CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_cfc_sqrt_of_posDef hP)
  rw [leftPrecond_eq_conj_pcgPrecondMatrix hP A, charpoly_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv (CFC.sqrt P) hSdet, Matrix.one_mul]

/-- **Spectrum equality** between one-sided left preconditioning `P⁻¹ * A` and split
preconditioning `A.pcgPrecondMatrix P⁻¹`. -/
theorem spectrum_leftPrecond_eq_pcgPrecondMatrix {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) :
    spectrum 𝕜 (P⁻¹ * A) = spectrum 𝕜 (A.pcgPrecondMatrix P⁻¹) := by
  obtain ⟨e, he, -⟩ := conjAlgEquiv_aux (isUnit_cfc_sqrt_of_posDef hP)
  rw [leftPrecond_eq_conj_pcgPrecondMatrix hP A, ← he]
  exact AlgEquiv.spectrum_eq e (A.pcgPrecondMatrix P⁻¹)

/-- **Minimal polynomial equality** between one-sided left preconditioning `P⁻¹ * A` and split
preconditioning `A.pcgPrecondMatrix P⁻¹`. -/
theorem minpoly_leftPrecond_eq_pcgPrecondMatrix {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) :
    minpoly 𝕜 (P⁻¹ * A) = minpoly 𝕜 (A.pcgPrecondMatrix P⁻¹) := by
  obtain ⟨e, he, -⟩ := conjAlgEquiv_aux (isUnit_cfc_sqrt_of_posDef hP)
  rw [leftPrecond_eq_conj_pcgPrecondMatrix hP A, ← he]
  exact minpoly.algEquiv_eq e (A.pcgPrecondMatrix P⁻¹)

/-- **Shifted rank preservation**: for positive definite `P`,
`(A.pcgPrecondMatrix P⁻¹ - 1).rank = (A - P).rank`. -/
theorem rank_pcgPrecondMatrix_inv_sub_one_eq_rank_sub {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) :
    (A.pcgPrecondMatrix P⁻¹ - 1).rank = (A - P).rank := by
  let S := CFC.sqrt P
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hSinv_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS
  have hfac : A.pcgPrecondMatrix P⁻¹ - 1 = S⁻¹ * (A - P) * S⁻¹ := by
    rw [pcgPrecondMatrix_def, ← hP.posSemidef.inv_sqrt]
    change S⁻¹ * A * S⁻¹ - 1 = S⁻¹ * (A - P) * S⁻¹
    rw [Matrix.mul_sub, Matrix.sub_mul,
      show S⁻¹ * P * S⁻¹ = 1 by
        rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
        change S⁻¹ * (S * S) * S⁻¹ = 1
        rw [← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul S hSdet, Matrix.one_mul,
          mul_nonsing_inv S hSdet]]
  rw [hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (S⁻¹.isUnit_iff_isUnit_det.mp hSinv_unit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (S⁻¹.isUnit_iff_isUnit_det.mp hSinv_unit)]

private lemma map_krylovSubspace_split_to_left {P : Matrix I I 𝕜} (hP : P.PosDef)
    (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let S := CFC.sqrt P
    let Ahat := A.pcgPrecondMatrix P⁻¹
    let rhat₀ := S⁻¹.toEuclideanLin b - Ahat.toEuclideanLin (S.toEuclideanLin x₀)
    (Module.End.krylovSubspace Ahat.toEuclideanLin rhat₀ k).map S⁻¹.toEuclideanLin =
      Module.End.krylovSubspace (P⁻¹ * A).toEuclideanLin
        (P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
  intro S Ahat rhat₀
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hPinv : P⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
      show S * S * (S⁻¹ * S⁻¹) = S * ((S * S⁻¹) * S⁻¹) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv S hSdet, Matrix.one_mul, mul_nonsing_inv S hSdet]
  have hintertwine : S⁻¹ * Ahat = (P⁻¹ * A) * S⁻¹ := by
    rw [leftPrecond_eq_conj_pcgPrecondMatrix hP A]
    change S⁻¹ * Ahat = S⁻¹ * Ahat * S * S⁻¹
    rw [Matrix.mul_assoc (S⁻¹ * Ahat) S S⁻¹, mul_nonsing_inv S hSdet, Matrix.mul_one]
  have hpow : ∀ j : ℕ, ∀ v : EuclideanSpace 𝕜 I,
      S⁻¹.toEuclideanLin ((Ahat.toEuclideanLin ^ j) v) =
        ((P⁻¹ * A).toEuclideanLin ^ j) (S⁻¹.toEuclideanLin v) := fun j v ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← toEuclideanLin_mul_apply_aux, hintertwine,
        toEuclideanLin_mul_apply_aux, ih]
  have hr₀ : S⁻¹.toEuclideanLin rhat₀ = P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀) := by
    dsimp only [rhat₀, Ahat]
    rw [map_sub, ← toEuclideanLin_mul_apply_aux, ← hPinv, ← toEuclideanLin_mul_apply_aux,
      pcgPrecondMatrix_def, ← hP.posSemidef.inv_sqrt]
    change P⁻¹.toEuclideanLin b - (S⁻¹ * (S⁻¹ * A * S⁻¹)).toEuclideanLin (S.toEuclideanLin x₀) = _
    rw [← toEuclideanLin_mul_apply_aux,
      show S⁻¹ * (S⁻¹ * A * S⁻¹) * S = (S⁻¹ * S⁻¹) * A * (S⁻¹ * S) by
        simp only [Matrix.mul_assoc],
      nonsing_inv_mul S hSdet, Matrix.mul_one, ← hPinv, toEuclideanLin_mul_apply_aux, map_sub]
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, by rw [← hr₀, ← hpow j rhat₀, hy]⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨(Ahat.toEuclideanLin ^ j) rhat₀, ⟨j, hj, rfl⟩,
      by rw [hpow j rhat₀, hr₀, hy]⟩⟩

private lemma pcgIterate_inv_eq_apply {P : Matrix I I 𝕜} (hP : P.PosDef) (A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.pcgIterate P⁻¹ b x₀ k =
      (CFC.sqrt P)⁻¹.toEuclideanLin
        ((A.pcgPrecondMatrix P⁻¹).cgIterate ((CFC.sqrt P)⁻¹.toEuclideanLin b)
          ((CFC.sqrt P).toEuclideanLin x₀) k) := by
  have hSdet : IsUnit (CFC.sqrt P).det :=
    (CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_cfc_sqrt_of_posDef hP)
  rw [pcgIterate_def, ← hP.posSemidef.inv_sqrt, nonsing_inv_nonsing_inv _ hSdet]

/-- **One-sided Krylov-subspace membership of PCG**: for SPD `A` and `P`, `A.pcgIterate P⁻¹ b x₀ k`
lies in $x_0 + \mathcal{K}_k(P^{-1} A, P^{-1}(b - A x_0))$. -/
theorem pcgIterate_sub_mem_krylovSubspace_leftPrecond {A P : Matrix I I 𝕜}
    (hA : A.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.pcgIterate P⁻¹ b x₀ k - x₀ ∈
      Module.End.krylovSubspace (P⁻¹ * A).toEuclideanLin
        (P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) k := by
  let S := CFC.sqrt P
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hAhat : (A.pcgPrecondMatrix P⁻¹).PosDef := posDef_pcgPrecondMatrix hA hP.inv
  have hmem := cgIterate_sub_mem_krylovSubspace hAhat (S⁻¹.toEuclideanLin b)
    (S.toEuclideanLin x₀) k
  have hmap := Submodule.mem_map_of_mem (f := S⁻¹.toEuclideanLin) hmem
  rw [map_krylovSubspace_split_to_left hP A b x₀ k] at hmap
  have heq : S⁻¹.toEuclideanLin ((A.pcgPrecondMatrix P⁻¹).cgIterate (S⁻¹.toEuclideanLin b)
        (S.toEuclideanLin x₀) k - S.toEuclideanLin x₀) =
      A.pcgIterate P⁻¹ b x₀ k - x₀ := by
    rw [map_sub, (toEuclideanLin_inv_cancel_aux hS x₀).1, ← pcgIterate_inv_eq_apply hP A b x₀ k]
  exact heq ▸ hmap

/-- **Galerkin residual orthogonality of PCG over the one-sided Krylov space**: for SPD `A` and
`P`, the true residual $b - A x_k$ is orthogonal to $\mathcal{K}_k(P^{-1} A, P^{-1}(b - A x_0))$.
-/
theorem pcgIterate_orthog_leftPrecond {A P : Matrix I I 𝕜} (hA : A.PosDef) (hP : P.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ Module.End.krylovSubspace (P⁻¹ * A).toEuclideanLin
      (P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) k) :
    ⟪b - A.toEuclideanLin (A.pcgIterate P⁻¹ b x₀ k), w⟫_𝕜 = 0 := by
  let S := CFC.sqrt P
  let Ahat := A.pcgPrecondMatrix P⁻¹
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hAhat : Ahat.PosDef := posDef_pcgPrecondMatrix hA hP.inv
  rw [← map_krylovSubspace_split_to_left hP A b x₀ k, Submodule.mem_map] at hw
  rcases hw with ⟨z, hz, rfl⟩
  have horth := cgIterate_orthog hAhat (S⁻¹.toEuclideanLin b) (S.toEuclideanLin x₀) k hz
  have hSinv_herm : S⁻¹.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.inv
  have hres : S⁻¹.toEuclideanLin b - Ahat.toEuclideanLin
        (Ahat.cgIterate (S⁻¹.toEuclideanLin b) (S.toEuclideanLin x₀) k) =
      S⁻¹.toEuclideanLin (b - A.toEuclideanLin (A.pcgIterate P⁻¹ b x₀ k)) := by
    rw [pcgIterate_inv_eq_apply hP A b x₀ k, map_sub]
    congr 1
    dsimp only [Ahat]
    rw [pcgPrecondMatrix_def, ← hP.posSemidef.inv_sqrt]
    change (S⁻¹ * A * S⁻¹).toEuclideanLin _ = S⁻¹.toEuclideanLin (A.toEuclideanLin
      (S⁻¹.toEuclideanLin _))
    rw [toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux]
  rw [hres, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    hSinv_herm.eq] at horth
  exact horth

/-- **Variational equivalence of split and one-sided PCG** (Saad 2003, §9.2): for SPD `A` and `P`,
`A.pcgIterate P⁻¹ b x₀ k` attains the least $A$-energy error over the one-sided affine Krylov
subspace $x_0 + \mathcal{K}_k(P^{-1} A, P^{-1}(b - A x_0))$. -/
theorem isLeast_energyNorm_pcgIterate_sub_leftPrecond {A P : Matrix I I 𝕜}
    (hA : A.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let K_left := Module.End.krylovSubspace (P⁻¹ * A).toEuclideanLin
      (P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) k
    IsLeast ((fun x ↦ A.energyNorm (x - x_star)) '' {x | x - x₀ ∈ K_left})
      (A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - x_star)) := by
  intro x_star K_left
  refine ⟨⟨A.pcgIterate P⁻¹ b x₀ k, pcgIterate_sub_mem_krylovSubspace_leftPrecond hA hP b x₀ k,
    rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let S := CFC.sqrt P
  let Ahat := A.pcgPrecondMatrix P⁻¹
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hP
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hAhat : Ahat.PosDef := posDef_pcgPrecondMatrix hA hP.inv
  have hAhat_inv : Ahat⁻¹ = S * A⁻¹ * S := Matrix.inv_eq_right_inv <| by
    have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    dsimp only [Ahat]
    rw [pcgPrecondMatrix_def, ← hP.posSemidef.inv_sqrt]
    change S⁻¹ * A * S⁻¹ * (S * A⁻¹ * S) = 1
    rw [show S⁻¹ * A * S⁻¹ * (S * A⁻¹ * S) = S⁻¹ * (A * ((S⁻¹ * S) * A⁻¹)) * S by
          simp only [Matrix.mul_assoc],
      nonsing_inv_mul S hSdet, Matrix.one_mul, mul_nonsing_inv A hAdet, Matrix.mul_one,
      nonsing_inv_mul S hSdet]
  have hy_star : Ahat⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin b) = S.toEuclideanLin x_star := by
    dsimp only [x_star]
    rw [hAhat_inv, toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux,
      (toEuclideanLin_inv_cancel_aux hS b).2]
  have hmem_split : S.toEuclideanLin x - S.toEuclideanLin x₀ ∈
      Module.End.krylovSubspace Ahat.toEuclideanLin
        (S⁻¹.toEuclideanLin b - Ahat.toEuclideanLin (S.toEuclideanLin x₀)) k := by
    change x - x₀ ∈ K_left at hx
    dsimp only [K_left] at hx
    rw [← map_krylovSubspace_split_to_left hP A b x₀ k, Submodule.mem_map] at hx
    rcases hx with ⟨z, hz, hz_eq⟩
    have hzeq : z = S.toEuclideanLin x - S.toEuclideanLin x₀ := by
      have h1 := congrArg S.toEuclideanLin hz_eq
      rw [(toEuclideanLin_inv_cancel_aux hS z).2, map_sub] at h1
      exact h1
    exact hzeq ▸ hz
  have hmin_split := ((existsUnique_cgIterate_orthog hAhat (S⁻¹.toEuclideanLin b)
    (S.toEuclideanLin x₀) k).2 (Ahat.cgIterate (S⁻¹.toEuclideanLin b) (S.toEuclideanLin x₀) k)
    (cgIterate_sub_mem_krylovSubspace hAhat _ _ k)).1.mpr
    (fun _ hw ↦ cgIterate_orthog hAhat _ _ k hw) (S.toEuclideanLin x) hmem_split
  have hen_eq : ∀ y : EuclideanSpace 𝕜 I,
      Ahat.energyNorm (y - Ahat⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin b)) =
        A.energyNorm (S⁻¹.toEuclideanLin y - x_star) := fun y ↦ by
    rw [energyNorm_pcgPrecondMatrix_eq, ← hP.posSemidef.inv_sqrt, map_sub, hy_star,
      (toEuclideanLin_inv_cancel_aux hS x_star).1]
  rw [hen_eq, hen_eq, ← pcgIterate_inv_eq_apply hP A b x₀ k,
    (toEuclideanLin_inv_cancel_aux hS x).1] at hmin_split
  exact hmin_split

private lemma pcgIterate_eq_of_split_cgIterate_eq {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ)
    (hcg : (A.pcgPrecondMatrix K).cgIterate ((CFC.sqrt K).toEuclideanLin b)
        ((CFC.sqrt K)⁻¹.toEuclideanLin x₀) k =
      (A.pcgPrecondMatrix K)⁻¹.toEuclideanLin ((CFC.sqrt K).toEuclideanLin b)) :
    A.pcgIterate K b x₀ k = A⁻¹.toEuclideanLin b := by
  let S := CFC.sqrt K
  have hS : IsUnit S := isUnit_cfc_sqrt_of_posDef hK
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hAhat_inv : (A.pcgPrecondMatrix K)⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [pcgPrecondMatrix_def]
    change S * A * S * (S⁻¹ * A⁻¹ * S⁻¹) = 1
    rw [show S * A * S * (S⁻¹ * A⁻¹ * S⁻¹) = S * (A * ((S * S⁻¹) * A⁻¹)) * S⁻¹ by
          simp only [Matrix.mul_assoc],
      mul_nonsing_inv S hSdet, Matrix.one_mul, mul_nonsing_inv A hAdet, Matrix.mul_one,
      mul_nonsing_inv S hSdet]
  rw [pcgIterate_def, hcg, hAhat_inv]
  change S.toEuclideanLin ((S⁻¹ * A⁻¹ * S⁻¹).toEuclideanLin (S.toEuclideanLin b)) = _
  rw [toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux,
    (toEuclideanLin_inv_cancel_aux hS b).1, (toEuclideanLin_inv_cancel_aux hS _).2]

/-- **PCG exact termination at the distinct eigenvalue count** of $K^{1/2} A K^{1/2}$. -/
theorem pcgIterate_eq_of_distinctEigenvalueCount_le {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (posDef_pcgPrecondMatrix hA hK).isHermitian.distinctEigenvalueCount ≤ k) :
    A.pcgIterate K b x₀ k = A⁻¹.toEuclideanLin b :=
  pcgIterate_eq_of_split_cgIterate_eq hA hK b x₀ k
    (cgIterate_eq_of_distinctEigenvalueCount_le (posDef_pcgPrecondMatrix hA hK) _ _ hk)

/-- **PCG exact termination at the minimal polynomial degree of the one-sided operator**
$P^{-1} A$. -/
theorem pcgIterate_eq_of_natDegree_minpoly_leftPrecond_le {A P : Matrix I I 𝕜}
    (hA : A.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (minpoly 𝕜 (P⁻¹ * A)).natDegree ≤ k) :
    A.pcgIterate P⁻¹ b x₀ k = A⁻¹.toEuclideanLin b := by
  rw [minpoly_leftPrecond_eq_pcgPrecondMatrix hP A] at hk
  exact pcgIterate_eq_of_split_cgIterate_eq hA hP.inv b x₀ k
    (cgIterate_eq_of_natDegree_minpoly_le (posDef_pcgPrecondMatrix hA hP.inv) _ _ hk)

/-- **PCG exact termination for low-rank perturbations of the identity**: if
`(A.pcgPrecondMatrix K - 1).rank + 1 ≤ k`, then `A.pcgIterate K b x₀ k = A⁻¹.toEuclideanLin b`. -/
theorem pcgIterate_eq_of_rank_sub_one_add_one_le {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (A.pcgPrecondMatrix K - 1).rank + 1 ≤ k) :
    A.pcgIterate K b x₀ k = A⁻¹.toEuclideanLin b :=
  pcgIterate_eq_of_split_cgIterate_eq hA hK b x₀ k
    (cgIterate_eq_of_rank_sub_one_add_one_le (posDef_pcgPrecondMatrix hA hK) _ _ hk)

/-- **PCG exact termination for low-rank preconditioner defects**: if `(A - P).rank + 1 ≤ k`,
then `A.pcgIterate P⁻¹ b x₀ k = A⁻¹.toEuclideanLin b`. -/
theorem pcgIterate_inv_eq_of_rank_sub_add_one_le {A P : Matrix I I 𝕜}
    (hA : A.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (A - P).rank + 1 ≤ k) :
    A.pcgIterate P⁻¹ b x₀ k = A⁻¹.toEuclideanLin b := by
  rw [← rank_pcgPrecondMatrix_inv_sub_one_eq_rank_sub hP A] at hk
  exact pcgIterate_eq_of_rank_sub_one_add_one_le hA hP.inv b x₀ hk

end SplitVsLeftPCG

/-! ### 2. Concrete `[Nontrivial]` Witness on `Fin 3` -/

section ConcreteWitnesses

/-- **Concrete `Fin 3` SPD PCG spectral-termination witness**: for `A = diagonal ![1, 2, 8]` and
non-identity `P = diagonal ![1, 2, 2]`, the split-preconditioned operator `P⁻¹/² A P⁻¹/²` is
`diagonal ![1, 1, 4]`, which has `(P⁻¹/² A P⁻¹/² - 1).rank = 1`, `distinctEigenvalueCount = 2`,
eigenvalue `1` of multiplicity `2`, and for `b = (1, 1, 1)` the `1`-st PCG iterate is strictly
inexact while the `2`-nd PCG iterate attains the exact solution `A⁻¹ b`. -/
theorem exists_pcg_distinctEigenvalue_termination_fin_three :
    ∃ (A P : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) (hP : P.PosDef)
      (b : EuclideanSpace ℝ (Fin 3)),
      P ≠ 1 ∧
      (A.pcgPrecondMatrix P⁻¹ - 1).rank = 1 ∧
      (posDef_pcgPrecondMatrix hA hP.inv).isHermitian.distinctEigenvalueCount = 2 ∧
      (Finset.univ.filter fun i : Fin 3 ↦
        (posDef_pcgPrecondMatrix hA hP.inv).isHermitian.eigenvalues i = 1).card = 2 ∧
      A.pcgIterate P⁻¹ b 0 1 ≠ A⁻¹.toEuclideanLin b ∧
      A.pcgIterate P⁻¹ b 0 2 = A⁻¹.toEuclideanLin b := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 8]
  let P : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 2]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP_ne : P ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [P] at h11
  have hsub_rank : (A - P).rank = 1 := by
    have hdiff : A - P = diagonal ![0, 0, 6] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, P]; norm_num
    rw [hdiff, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (![(0 : ℝ), 0, 6] : Fin 3 → ℝ) i ≠ 0) =
        {2} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_singleton]
  have hrank : (A.pcgPrecondMatrix P⁻¹ - 1).rank = 1 := by
    rw [rank_pcgPrecondMatrix_inv_sub_one_eq_rank_sub hP A, hsub_rank]
  have hAhat : (A.pcgPrecondMatrix P⁻¹).PosDef := posDef_pcgPrecondMatrix hA hP.inv
  have hmult1 : (Finset.univ.filter fun i : Fin 3 ↦ hAhat.isHermitian.eigenvalues i = 1).card =
      2 := by
    have h1 := hAhat.isHermitian.card_eigenvalues_eq_sub_rank_sub_smul 1
    simp only [RCLike.ofReal_one, one_smul] at h1
    rw [h1, hrank]; simp
  have hne1 : (Finset.univ.filter fun i : Fin 3 ↦ hAhat.isHermitian.eigenvalues i ≠ 1).card =
      1 := by
    have h1 := hAhat.isHermitian.card_eigenvalues_ne_eq_rank_sub_smul 1
    simp only [RCLike.ofReal_one, one_smul] at h1
    rw [h1, hrank]
  have hdist : hAhat.isHermitian.distinctEigenvalueCount = 2 := by
    have hle : hAhat.isHermitian.distinctEigenvalueCount ≤ 2 := by
      have h := hAhat.isHermitian.distinctEigenvalueCount_le_rank_sub_smul_add_one 1
      simp only [RCLike.ofReal_one, one_smul] at h
      omega
    have hge : 2 ≤ hAhat.isHermitian.distinctEigenvalueCount := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 <
        (Finset.univ.filter fun i : Fin 3 ↦ hAhat.isHermitian.eigenvalues i = 1).card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 <
        (Finset.univ.filter fun i : Fin 3 ↦ hAhat.isHermitian.eigenvalues i ≠ 1).card)
      rw [Finset.mem_filter] at hi hj
      have hsub : ({hAhat.isHermitian.eigenvalues i, hAhat.isHermitian.eigenvalues j} : Finset ℝ) ⊆
          Finset.image hAhat.isHermitian.eigenvalues Finset.univ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hpair : ({hAhat.isHermitian.eigenvalues i,
          hAhat.isHermitian.eigenvalues j} : Finset ℝ).card = 2 := by
        rw [Finset.card_pair]
        exact fun heq ↦ hj.2 (heq.symm.trans hi.2)
      rw [IsHermitian.distinctEigenvalueCount_def]
      exact hpair.symm.le.trans (Finset.card_le_card hsub)
    exact le_antisymm hle hge
  have hPinv : P⁻¹ = diagonal ![1, (1 / 2 : ℝ), 1 / 2] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hAinv : A⁻¹ = diagonal ![1, (1 / 2 : ℝ), 1 / 8] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hstep1 : A.pcgIterate P⁻¹ b 0 1 ≠ A⁻¹.toEuclideanLin b := by
    intro heq
    have hmem := pcgIterate_sub_mem_krylovSubspace_leftPrecond hA hP b 0 1
    rw [heq, sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_one,
      Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
    have hc2 := congrFun (congrArg WithLp.ofLp hc) 2
    simp only [hPinv, hAinv, b, toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mulVec_diagonal, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc0 hc2
    linarith
  have hstep2 : A.pcgIterate P⁻¹ b 0 2 = A⁻¹.toEuclideanLin b :=
    pcgIterate_inv_eq_of_rank_sub_add_one_le hA hP b 0 (by omega)
  exact ⟨A, P, hA, hP, b, hP_ne, hrank, hdist, hmult1, hstep1, hstep2⟩

end ConcreteWitnesses

end Matrix
