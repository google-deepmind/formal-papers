module

public import PaperLib.Analysis.Matrix.HermitianLogDetExt
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Singular Subspace Compression and Log-Determinant Sketch Bounds

Singular subspace compression and log-determinant sketch bounds over `ℝ` and `ℂ` (`[RCLike 𝕜]`),
extending `PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD`,
`TauCeti.Analysis.Matrix.PosSemidef.Determinant`, and
`PaperLib.Analysis.Matrix.HermitianLogDet`:

* **Leading singular subspace matrices**: `Matrix.leftSingularSubmatrix`,
  `Matrix.rightSingularSubmatrix`, `Matrix.leftSingularSubmatrix_apply`,
  `Matrix.rightSingularSubmatrix_apply`, `Matrix.leftSingularSubmatrix_isUnitaryCols`,
  `Matrix.rightSingularSubmatrix_isUnitaryCols`,
  `Matrix.leftSingularSubmatrix_conjTranspose_mul_self`, and
  `Matrix.rightSingularSubmatrix_conjTranspose_mul_self`.
* **Exact leading singular subspace compression and singular-value sum bound**:
  `Matrix.leftSingularSubmatrix_conjTranspose_mul`,
  `Matrix.PosSemidef.re_det_one_add_conjTranspose_mul_le`, and
  `Matrix.sum_sq_singularValues_le_re_trace`.
* **Subspace sketch determinant lower bounds (without rank cutoff, plus rank-`r` specialization)**:
  `Matrix.re_det_one_add_posSemidef_subspace_sketch` and
  `Matrix.re_det_one_add_mul_conjTranspose_of_rank_le`.
* **Concrete `Fin 2` non-vacuity and sharpness witness**:
  `Matrix.finTwo_singular_subspace_logDet_witness`.

## References

* Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, Ahmed M. Eltawil, *Boosting Spectral
  Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO*, arXiv:2603.12619 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped ComplexOrder Matrix MatrixOrder

namespace Matrix

/-! ### 1. Leading singular subspace matrices -/

section SingularSubmatrices

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Top-`r` left singular subspace matrix `U₁ : Matrix (Fin m) (Fin r) 𝕜` obtained by taking the
first `r` columns of a unitary matrix `U : unitaryGroup (Fin m) 𝕜` when `r ≤ min m n`. -/
@[expose]
def leftSingularSubmatrix {m n : ℕ} (U : unitaryGroup (Fin m) 𝕜) {r : ℕ} (hr : r ≤ min m n) :
    Matrix (Fin m) (Fin r) 𝕜 :=
  (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_left m n)))

/-- Top-`r` right singular subspace matrix `V₁ : Matrix (Fin n) (Fin r) 𝕜` obtained by taking the
first `r` columns of a unitary matrix `V : unitaryGroup (Fin n) 𝕜` when `r ≤ min m n`. -/
@[expose]
def rightSingularSubmatrix {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜) {r : ℕ} (hr : r ≤ min m n) :
    Matrix (Fin n) (Fin r) 𝕜 :=
  (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_right m n)))

/-- Definitional expansion of `Matrix.leftSingularSubmatrix`. -/
theorem leftSingularSubmatrix_def {m n : ℕ} (U : unitaryGroup (Fin m) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) :
    leftSingularSubmatrix U hr =
      (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_left m n))) :=
  rfl

/-- Definitional expansion of `Matrix.rightSingularSubmatrix`. -/
theorem rightSingularSubmatrix_def {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) :
    rightSingularSubmatrix V hr =
      (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_right m n))) :=
  rfl

/-- Entrywise evaluation of `Matrix.leftSingularSubmatrix`. -/
@[simp, grind =]
theorem leftSingularSubmatrix_apply {m n : ℕ} (U : unitaryGroup (Fin m) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) (i : Fin m) (k : Fin r) :
    leftSingularSubmatrix U hr i k =
      (U : Matrix (Fin m) (Fin m) 𝕜) i (Fin.castLE (hr.trans (min_le_left m n)) k) :=
  rfl

/-- Entrywise evaluation of `Matrix.rightSingularSubmatrix`. -/
@[simp, grind =]
theorem rightSingularSubmatrix_apply {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) (j : Fin n) (k : Fin r) :
    rightSingularSubmatrix V hr j k =
      (V : Matrix (Fin n) (Fin n) 𝕜) j (Fin.castLE (hr.trans (min_le_right m n)) k) :=
  rfl

private lemma submatrix_castLE_conjTranspose_mul_self {m r : ℕ} (W : unitaryGroup (Fin m) 𝕜)
    (hm : r ≤ m) :
    ((W : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hm))ᴴ *
      ((W : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hm)) = 1 := by
  have hWW : (W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (W : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem W.property
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hentry : ∑ i : Fin m,
      star ((W : Matrix (Fin m) (Fin m) 𝕜) i (Fin.castLE hm k₁)) *
        (W : Matrix (Fin m) (Fin m) 𝕜) i (Fin.castLE hm k₂) =
      ((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (W : Matrix (Fin m) (Fin m) 𝕜))
        (Fin.castLE hm k₁) (Fin.castLE hm k₂) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [conjTranspose_apply]
  simp only [conjTranspose_apply, submatrix_apply, id_eq]
  rw [hentry, hWW]
  by_cases h12 : k₁ = k₂
  · subst h12
    simp
  · have hne : Fin.castLE hm k₁ ≠ Fin.castLE hm k₂ :=
      fun h ↦ h12 (Fin.castLE_injective hm h)
    simp [h12, hne]

/-- The top-`r` left singular subspace matrix `U₁` has unitary columns. -/
theorem leftSingularSubmatrix_isUnitaryCols {m n : ℕ} (U : unitaryGroup (Fin m) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) :
    (leftSingularSubmatrix U hr).IsUnitaryCols :=
  (isUnitaryCols_iff).mpr (submatrix_castLE_conjTranspose_mul_self U (hr.trans (min_le_left m n)))

/-- The top-`r` right singular subspace matrix `V₁` has unitary columns. -/
theorem rightSingularSubmatrix_isUnitaryCols {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) :
    (rightSingularSubmatrix V hr).IsUnitaryCols :=
  (isUnitaryCols_iff).mpr
    (submatrix_castLE_conjTranspose_mul_self V (hr.trans (min_le_right m n)))

/-- The top-`r` left singular subspace matrix `U₁` has orthonormal columns: `U₁ᴴ * U₁ = 1`. -/
@[simp]
theorem leftSingularSubmatrix_conjTranspose_mul_self {m n : ℕ} (U : unitaryGroup (Fin m) 𝕜)
    {r : ℕ} (hr : r ≤ min m n) :
    (leftSingularSubmatrix U hr)ᴴ * leftSingularSubmatrix U hr = 1 :=
  (isUnitaryCols_iff).mp (leftSingularSubmatrix_isUnitaryCols U hr)

/-- The top-`r` right singular subspace matrix `V₁` has orthonormal columns: `V₁ᴴ * V₁ = 1`. -/
@[simp]
theorem rightSingularSubmatrix_conjTranspose_mul_self {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜)
    {r : ℕ} (hr : r ≤ min m n) :
    (rightSingularSubmatrix V hr)ᴴ * rightSingularSubmatrix V hr = 1 :=
  (isUnitaryCols_iff).mp (rightSingularSubmatrix_isUnitaryCols V hr)

end SingularSubmatrices

/-! ### 2. Exact subspace compression and singular-value sum bound -/

section SubspaceCompression

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Exact top-`r` left singular compression identity: for any full unitary SVD `IsUnitaryFullSVD A
U σ V` and any `r ≤ min m n` (without assuming `rank A ≤ r`),
`U₁ᴴ * A = diagonal (fun k : Fin r ↦ (σ ⟨k, ...⟩ : 𝕜)) * V₁ᴴ`. -/
theorem leftSingularSubmatrix_conjTranspose_mul {m n r : ℕ} (hr : r ≤ min m n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hSVD : IsUnitaryFullSVD A U σ V) :
    (leftSingularSubmatrix U hr)ᴴ * A =
      diagonal (fun k : Fin r ↦ (σ (Fin.castLE hr k) : 𝕜)) *
        (rightSingularSubmatrix V hr)ᴴ := by
  obtain ⟨_, _, hA⟩ := (isUnitaryFullSVD_iff).mp hSVD
  have hm : r ≤ m := hr.trans (min_le_left m n)
  have hn : r ≤ n := hr.trans (min_le_right m n)
  have hU'U : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hU1U : (leftSingularSubmatrix U hr)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) =
      Matrix.of fun (k : Fin r) (p : Fin m) ↦ if (p : ℕ) = (k : ℕ) then 1 else 0 := by
    ext k p
    rw [Matrix.mul_apply]
    have hsum : (∑ i : Fin m, (leftSingularSubmatrix U hr)ᴴ k i *
        (U : Matrix (Fin m) (Fin m) 𝕜) i p) =
        ((U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜))
          (Fin.castLE hm k) p := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [conjTranspose_apply, leftSingularSubmatrix_apply]
    rw [hsum, hU'U, Matrix.of_apply, Matrix.one_apply]
    by_cases hpk : (p : ℕ) = (k : ℕ)
    · have hfin : Fin.castLE hm k = p := Fin.ext hpk.symm
      simp [hpk, hfin]
    · have hfin : Fin.castLE hm k ≠ p := fun h ↦ hpk (congrArg Fin.val h).symm
      simp [hpk, hfin]
  have hU1A : (leftSingularSubmatrix U hr)ᴴ * A =
      ((leftSingularSubmatrix U hr)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)) *
        rectDiagMatrix (fun i ↦ (σ i : 𝕜)) * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    nth_rewrite 1 [hA]
    simp only [Matrix.mul_assoc]
  have hU1US :
      (Matrix.of fun (k : Fin r) (p : Fin m) ↦ if (p : ℕ) = (k : ℕ) then (1 : 𝕜) else 0) *
        rectDiagMatrix (fun i ↦ (σ i : 𝕜)) =
        Matrix.of fun (k : Fin r) (q : Fin n) ↦
          if (q : ℕ) = (k : ℕ) then (σ (Fin.castLE hr k) : 𝕜) else 0 := by
    ext k q
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, rectDiagMatrix_apply]
    rw [Finset.sum_eq_single (Fin.castLE hm k)]
    · by_cases hqk : (q : ℕ) = (k : ℕ)
      · have hkq : (k : ℕ) = (q : ℕ) := hqk.symm
        simp only [Fin.val_castLE, ↓reduceIte, one_mul, hqk, dite_true]
        congr 2
      · have hkq : (k : ℕ) ≠ (q : ℕ) := fun h ↦ hqk h.symm
        simp [hqk, hkq]
    · intro p _ hp
      have hne : (p : ℕ) ≠ (k : ℕ) := fun h ↦ hp (Fin.ext h)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hU1A, hU1U, hU1US]
  ext k j
  rw [Matrix.mul_apply, diagonal_mul]
  simp only [Matrix.of_apply, conjTranspose_apply, rightSingularSubmatrix_apply]
  rw [Finset.sum_eq_single ⟨k.val, hn.trans_lt' k.isLt⟩]
  · simp only [↓reduceIte]
    rw [show (⟨k.val, hn.trans_lt' k.isLt⟩ : Fin n) =
        Fin.castLE (hr.trans (min_le_right m n)) k from Fin.ext rfl]
  · intro q _ hq
    have hqk : (q : ℕ) ≠ (k : ℕ) := fun h ↦ hq (Fin.ext h)
    simp [hqk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma re_le_re_of_isHermitian_det_le {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hdet : A.det ≤ B.det) :
    RCLike.re A.det ≤ RCLike.re B.det := by
  have hcoe : ((RCLike.re A.det : ℝ) : 𝕜) ≤ ((RCLike.re B.det : ℝ) : 𝕜) := by
    rw [IsHermitian.ofReal_re_det hA, IsHermitian.ofReal_re_det hB]
    exact hdet
  exact RCLike.ofReal_le_ofReal.mp hcoe

/-- Orthogonal-projection compression cannot increase `RCLike.re (1 + ·).det`: for any
positive-semidefinite matrix `Y : Matrix m m 𝕜` and matrix `U₁ : Matrix m r 𝕜` with
`U₁ᴴ * U₁ = 1`, `RCLike.re (1 + U₁ᴴ * Y * U₁).det ≤ RCLike.re (1 + Y).det`. -/
theorem PosSemidef.re_det_one_add_conjTranspose_mul_le {m r : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {Y : Matrix m m 𝕜} (hY : Y.PosSemidef)
    {U₁ : Matrix m r 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) :
    RCLike.re (1 + U₁ᴴ * Y * U₁).det ≤ RCLike.re (1 + Y).det := by
  let S : Matrix m m 𝕜 := CFC.sqrt Y
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hSS : S * S = Y := CFC.sqrt_mul_sqrt_self Y
  let P : Matrix m m 𝕜 := U₁ * U₁ᴴ
  have hQ_eq : (1 - P) * (1 - P)ᴴ = 1 - P := by
    have hP_herm : Pᴴ = P := by simp [P, conjTranspose_mul]
    have hPP : P * P = P := by
      calc P * P = U₁ * (U₁ᴴ * U₁) * U₁ᴴ := by simp only [P, Matrix.mul_assoc]
        _ = (U₁ * (1 : Matrix r r 𝕜)) * U₁ᴴ := by rw [hU₁]
        _ = P := by rw [Matrix.mul_one]
    simp only [conjTranspose_sub, conjTranspose_one, hP_herm, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQ_psd : (1 - P).PosSemidef := by
    rw [← hQ_eq]
    exact posSemidef_self_mul_conjTranspose (1 - P)
  have hdiff : (1 + Sᴴ * U₁ * U₁ᴴ * S) ≤ (1 + Sᴴ * S) := by
    rw [Matrix.le_iff]
    have heq : (1 + Sᴴ * S) - (1 + Sᴴ * U₁ * U₁ᴴ * S) = Sᴴ * (1 - P) * (Sᴴ)ᴴ := by
      simp only [P, conjTranspose_conjTranspose]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    rw [heq]
    exact hQ_psd.mul_mul_conjTranspose_same Sᴴ
  have hLHS_pos : (1 + Sᴴ * U₁ * U₁ᴴ * S).PosSemidef := by
    have heq : 1 + Sᴴ * U₁ * U₁ᴴ * S =
        (1 : Matrix m m 𝕜) + (Sᴴ * U₁) * (Sᴴ * U₁)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [heq]
    exact PosSemidef.one.add (posSemidef_self_mul_conjTranspose (Sᴴ * U₁))
  have hRHS_pos : (1 + Sᴴ * S).PosSemidef :=
    PosSemidef.one.add (posSemidef_conjTranspose_mul_self S)
  have hdet_le : (1 + Sᴴ * U₁ * U₁ᴴ * S).det ≤ (1 + Sᴴ * S).det :=
    hLHS_pos.det_le_det hdiff
  have hsylv₁ : (1 + U₁ᴴ * Y * U₁).det = (1 + Sᴴ * U₁ * U₁ᴴ * S).det := by
    have hY_eq : Y = S * Sᴴ := by nth_rewrite 2 [← hS_herm.eq] at hSS; exact hSS.symm
    have h1 : 1 + U₁ᴴ * Y * U₁ = 1 + (U₁ᴴ * S) * (U₁ᴴ * S)ᴴ := by
      rw [hY_eq]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 : 1 + Sᴴ * U₁ * U₁ᴴ * S = 1 + (U₁ᴴ * S)ᴴ * (U₁ᴴ * S) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, h2, det_one_add_mul_comm]
  have hsylv₂ : (1 + Sᴴ * S).det = (1 + Y).det := by
    have h1 : Sᴴ * S = Y := by
      rw [hS_herm.eq]
      exact hSS
    rw [h1]
  have hle_re : RCLike.re (1 + Sᴴ * U₁ * U₁ᴴ * S).det ≤ RCLike.re (1 + Sᴴ * S).det :=
    re_le_re_of_isHermitian_det_le hLHS_pos.isHermitian hRHS_pos.isHermitian hdet_le
  rw [← hsylv₁, hsylv₂] at hle_re
  exact hle_re

/-- **Singular value square sum bound**: for any `A : Matrix (Fin m) (Fin n) 𝕜` and `r : ℕ`,
`∑ k : Fin r, (toEuclideanLin A).singularValues k ^ 2 ≤ RCLike.re (A * Aᴴ).trace`. -/
theorem sum_sq_singularValues_le_re_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (r : ℕ) :
    ∑ k : Fin r, (toEuclideanLin A).singularValues k ^ 2 ≤ RCLike.re (A * Aᴴ).trace := by
  obtain ⟨U, V, σ, hSVD, hσ⟩ := exists_unitary_full_svd A
  obtain ⟨_, _, hA⟩ := (isUnitaryFullSVD_iff).mp hSVD
  let D : Matrix (Fin m) (Fin n) 𝕜 := rectDiagMatrix (fun k ↦ (σ k : 𝕜))
  have hU'U : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hVV' : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem V.property
  have hAAH : A * Aᴴ =
      (U : Matrix (Fin m) (Fin m) 𝕜) * (D * Dᴴ) * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
    calc A * Aᴴ
        = ((U : Matrix (Fin m) (Fin m) 𝕜) * D * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            ((V : Matrix (Fin n) (Fin n) 𝕜) * Dᴴ * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ) := by
              rw [hA]
              dsimp only [D]
              simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) 𝕜) *
            (D * ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜)) * Dᴴ) *
            (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) 𝕜) * (D * Dᴴ) * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
            rw [hVV', Matrix.mul_one]
  have htr : RCLike.re (A * Aᴴ).trace =
      ∑ k : Fin (min m n), (toEuclideanLin A).singularValues k ^ 2 := by
    have htrC : (A * Aᴴ).trace = (D * Dᴴ).trace := by
      rw [hAAH, trace_mul_cycle, hU'U, one_mul]
    rw [htrC, rectDiagMatrix_mul_conjTranspose, trace_diagonal, map_sum]
    have hrange_m :
        (∑ i : Fin m, RCLike.re
          (if h : (i : ℕ) < min m n then (σ ⟨i, h⟩ : 𝕜) * star (σ ⟨i, h⟩ : 𝕜) else 0)) =
        ∑ k ∈ Finset.range (min m n), (toEuclideanLin A).singularValues k ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ RCLike.re
        (if h : k < min m n then (σ ⟨k, h⟩ : 𝕜) * star (σ ⟨k, h⟩ : 𝕜) else 0)) m]
      have hsub :
          ∑ k ∈ Finset.range (min m n),
            RCLike.re
              (if h : k < min m n then (σ ⟨k, h⟩ : 𝕜) * star (σ ⟨k, h⟩ : 𝕜) else 0) =
          ∑ k ∈ Finset.range m,
            RCLike.re
              (if h : k < min m n then (σ ⟨k, h⟩ : 𝕜) * star (σ ⟨k, h⟩ : 𝕜) else 0) := by
        refine Finset.sum_subset (Finset.range_mono (min_le_left m n)) fun k _ hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        simp [not_lt.mpr hk]
      rw [← hsub]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left hk]
      have hσk := hσ ⟨k, hk⟩
      simp only [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re,
        hσk, sq]
    rw [hrange_m, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (toEuclideanLin A).singularValues k ^ 2)
      (min m n)]
  rw [htr]
  have hrange_r : (∑ k : Fin r, (toEuclideanLin A).singularValues k ^ 2) =
      ∑ k ∈ Finset.range r, (toEuclideanLin A).singularValues k ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (toEuclideanLin A).singularValues k ^ 2) r
  have hrange_min : (∑ k : Fin (min m n), (toEuclideanLin A).singularValues k ^ 2) =
      ∑ k ∈ Finset.range (min m n), (toEuclideanLin A).singularValues k ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (toEuclideanLin A).singularValues k ^ 2) (min m n)
  rw [hrange_r, hrange_min]
  have hsplit : (∑ k ∈ Finset.range r, (toEuclideanLin A).singularValues k ^ 2) =
      ∑ k ∈ Finset.range (min r (min m n)), (toEuclideanLin A).singularValues k ^ 2 := by
    rcases le_total r (min m n) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle]
      symm
      refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk₂ ↦ ?_
      rw [Finset.mem_range, not_lt, min_le_iff] at hk₂
      have hk_zero : (toEuclideanLin A).singularValues k = 0 := by
        rcases hk₂ with hm_le | hn_le
        · exact (toEuclideanLin A).singularValues_of_finrank_le_right (by simpa using hm_le)
        · exact (toEuclideanLin A).singularValues_of_finrank_le (by simpa using hn_le)
      simp [hk_zero]
  rw [hsplit]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right r (min m n)))
    fun _ _ _ ↦ sq_nonneg _

end SubspaceCompression

/-! ### 3. Subspace sketch determinant lower bounds -/

section SubspaceLogDetBound

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **General subspace sketch determinant lower bound (no rank cutoff required)**: for any
`A : Matrix (Fin m) (Fin n) 𝕜`, any full unitary SVD `IsUnitaryFullSVD A U σ V`, any
`hr : r ≤ min m n`, and any positive-semidefinite matrix `X : Matrix (Fin n) (Fin n) 𝕜`
satisfying `((rightSingularSubmatrix V hr)ᴴ * X * rightSingularSubmatrix V hr -
((1 - δ : ℝ) : 𝕜) • 1).PosSemidef` for `0 ≤ δ < 1` and `0 ≤ c`,
`(1 - δ) ^ r * RCLike.re (1 + diagonal (fun k : Fin r ↦
((c * σ (Fin.castLE hr k) ^ 2 : ℝ) : 𝕜))).det ≤
RCLike.re (1 + (c : 𝕜) • (A * X * Aᴴ)).det`. -/
theorem re_det_one_add_posSemidef_subspace_sketch {m n r : ℕ} (hr : r ≤ min m n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hSVD : IsUnitaryFullSVD A U σ V)
    {X : Matrix (Fin n) (Fin n) 𝕜} (hX : X.PosSemidef) {δ c : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hc : 0 ≤ c)
    (hSketch : ((rightSingularSubmatrix V hr)ᴴ * X * rightSingularSubmatrix V hr -
      ((1 - δ : ℝ) : 𝕜) • 1).PosSemidef) :
    (1 - δ) ^ r *
      RCLike.re (1 + diagonal (fun k : Fin r ↦
        ((c * σ (Fin.castLE hr k) ^ 2 : ℝ) : 𝕜))).det ≤
      RCLike.re (1 + (c : 𝕜) • (A * X * Aᴴ)).det := by
  let U₁ : Matrix (Fin m) (Fin r) 𝕜 := leftSingularSubmatrix U hr
  let V₁ : Matrix (Fin n) (Fin r) 𝕜 := rightSingularSubmatrix V hr
  let σ₁ : Fin r → ℝ := fun k ↦ σ (Fin.castLE hr k)
  let S₁ : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun k ↦ (σ₁ k : 𝕜)
  have hS₁_herm : S₁ᴴ = S₁ := by
    ext i j
    simp only [S₁, diagonal_conjTranspose, diagonal_apply]
    split_ifs <;> simp
  have hU₁A : U₁ᴴ * A = S₁ * V₁ᴴ :=
    leftSingularSubmatrix_conjTranspose_mul hr hSVD
  have hAHU₁ : Aᴴ * U₁ = V₁ * S₁ := by
    have h := congrArg Matrix.conjTranspose hU₁A
    simpa [conjTranspose_mul, conjTranspose_conjTranspose, hS₁_herm] using h
  let Y : Matrix (Fin m) (Fin m) 𝕜 := (c : 𝕜) • (A * X * Aᴴ)
  have hY_psd : Y.PosSemidef := by
    have heq : Y = c • (A * X * Aᴴ) := by
      dsimp only [Y]
      rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
    rw [heq]
    exact (hX.mul_mul_conjTranspose_same A).smul hc
  have hcompress :=
    hY_psd.re_det_one_add_conjTranspose_mul_le (leftSingularSubmatrix_conjTranspose_mul_self U hr)
  have hU₁YU₁ : U₁ᴴ * Y * U₁ = (c : 𝕜) • (S₁ * (V₁ᴴ * X * V₁) * S₁) := by
    calc U₁ᴴ * Y * U₁
        = (c : 𝕜) • ((U₁ᴴ * A) * X * (Aᴴ * U₁)) := by
            simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (c : 𝕜) • ((S₁ * V₁ᴴ) * X * (V₁ * S₁)) := by rw [hU₁A, hAHU₁]
      _ = (c : 𝕜) • (S₁ * (V₁ᴴ * X * V₁) * S₁) := by simp only [Matrix.mul_assoc]
  let α : ℝ := 1 - δ
  have hα_pos : 0 < α := sub_pos.mpr hδ₁
  have hα_le : α ≤ 1 := sub_le_self 1 hδ₀
  let K : Matrix (Fin r) (Fin r) 𝕜 := V₁ᴴ * X * V₁
  let M₀ : Matrix (Fin r) (Fin r) 𝕜 := 1 + ((c * α : ℝ) : 𝕜) • (S₁ * S₁)
  let M₁ : Matrix (Fin r) (Fin r) 𝕜 := 1 + (c : 𝕜) • (S₁ * K * S₁)
  have hM₀_pd : M₀.PosDef := by
    let W : Matrix (Fin r) (Fin r) 𝕜 := ((Real.sqrt (c * α) : ℝ) : 𝕜) • S₁
    have hWW : W * Wᴴ = ((c * α : ℝ) : 𝕜) • (S₁ * S₁) := by
      rw [conjTranspose_smul, hS₁_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg hc hα_pos.le)]
    have hM₀_eq : M₀ = ((1 : ℝ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) + W * Wᴴ := by
      simp only [M₀, RCLike.ofReal_one, one_smul, hWW]
    rw [hM₀_eq]
    exact posDef_real_smul_one_add_mul_conjTranspose zero_lt_one W
  have hdiff_psd : (M₁ - M₀).PosSemidef := by
    have hdiff_eq : M₁ - M₀ = (c : 𝕜) • (S₁ * (K - (α : 𝕜) • 1) * S₁ᴴ) := by
      rw [hS₁_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_sub, smul_smul]
      have hca : (c : 𝕜) * (α : 𝕜) = ((c * α : ℝ) : 𝕜) := by push_cast; rfl
      rw [hca]
      simp only [M₁, M₀]
      abel
    have hsmul : (c : 𝕜) • (S₁ * (K - (α : 𝕜) • 1) * S₁ᴴ) =
        c • (S₁ * (K - (α : 𝕜) • 1) * S₁ᴴ) := by
      rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
    rw [hdiff_eq, hsmul]
    exact (hSketch.mul_mul_conjTranspose_same S₁).smul hc
  have hM₁_psd : M₁.PosSemidef := by
    have hM₁_eq : M₁ = M₀ + (M₁ - M₀) := (add_sub_cancel M₀ M₁).symm
    rw [hM₁_eq]
    exact hM₀_pd.posSemidef.add hdiff_psd
  have hdet_le : RCLike.re M₀.det ≤ RCLike.re M₁.det :=
    re_le_re_of_isHermitian_det_le hM₀_pd.isHermitian hM₁_psd.isHermitian
      (hM₀_pd.posSemidef.det_le_det (Matrix.le_iff.mpr hdiff_psd))
  have hM₀_det : RCLike.re M₀.det = ∏ k : Fin r, (1 + α * (c * σ₁ k ^ 2)) := by
    have hS₁S₁ : S₁ * S₁ = diagonal fun k : Fin r ↦ ((σ₁ k ^ 2 : ℝ) : 𝕜) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      push_cast
      ring
    have hmat : M₀ = diagonal fun k : Fin r ↦ ((1 + α * (c * σ₁ k ^ 2) : ℝ) : 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [M₀, hS₁S₁]
        ring
      · simp [M₀, hS₁S₁, hij]
    rw [hmat, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  let L : Matrix (Fin r) (Fin r) 𝕜 :=
    1 + diagonal fun k : Fin r ↦ ((c * σ₁ k ^ 2 : ℝ) : 𝕜)
  have hL_det : RCLike.re L.det = ∏ k : Fin r, (1 + c * σ₁ k ^ 2) := by
    have hmat : L = diagonal fun k : Fin r ↦ ((1 + c * σ₁ k ^ 2 : ℝ) : 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [L]
      · simp [L, hij]
    rw [hmat, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hα_prod : α ^ r * RCLike.re L.det ≤ RCLike.re M₀.det := by
    have hpow : α ^ r = ∏ _k : Fin r, α := by rw [Finset.prod_const, Finset.card_fin]
    rw [hL_det, hM₀_det, hpow, ← Finset.prod_mul_distrib]
    induction (Finset.univ : Finset (Fin r)) using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      have hfactor : α * (1 + c * σ₁ k ^ 2) ≤ 1 + α * (c * σ₁ k ^ 2) := by
        have hnonneg : 0 ≤ c * σ₁ k ^ 2 := by positivity
        calc α * (1 + c * σ₁ k ^ 2)
            = α + α * (c * σ₁ k ^ 2) := by ring
          _ ≤ 1 + α * (c * σ₁ k ^ 2) := add_le_add_left hα_le (α * (c * σ₁ k ^ 2))
      exact mul_le_mul hfactor ih
        (Finset.prod_nonneg fun j _ ↦ mul_nonneg hα_pos.le (by positivity))
        (by positivity)
  have hM₁_eq : M₁ = 1 + U₁ᴴ * Y * U₁ := by rw [hU₁YU₁]
  exact hα_prod.trans (hdet_le.trans (hM₁_eq ▸ hcompress))

/-- **Isometric-SVD subspace sketch determinant lower bound**: specialization of
`re_det_one_add_posSemidef_subspace_sketch` to factorized sketches `X = F * Fᴴ`. -/
theorem re_det_one_add_mul_conjTranspose_of_rank_le {m n r : ℕ} (hr : r ≤ min m n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hSVD : IsUnitaryFullSVD A U σ V)
    (hσ : ∀ i, σ i = (toEuclideanLin A).singularValues i)
    (F : Matrix (Fin n) (Fin r) 𝕜) {δ c : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hc : 0 ≤ c)
    (hF : ((rightSingularSubmatrix V hr)ᴴ * F * Fᴴ * rightSingularSubmatrix V hr -
      ((1 - δ : ℝ) : 𝕜) • 1).PosSemidef) :
    (1 - δ) ^ r *
      RCLike.re (1 + diagonal (fun k : Fin r ↦
        ((c * (toEuclideanLin A).singularValues k ^ 2 : ℝ) : 𝕜))).det ≤
      RCLike.re (1 + (c : 𝕜) • (A * F * Fᴴ * Aᴴ)).det := by
  have hSketch :
      ((rightSingularSubmatrix V hr)ᴴ * (F * Fᴴ) * rightSingularSubmatrix V hr -
        ((1 - δ : ℝ) : 𝕜) • 1).PosSemidef := by
    simpa only [Matrix.mul_assoc] using hF
  have hmain := re_det_one_add_posSemidef_subspace_sketch hr hSVD
    (posSemidef_self_mul_conjTranspose F) hδ₀ hδ₁ hc hSketch
  have hdiag : (fun k : Fin r ↦ ((c * σ (Fin.castLE hr k) ^ 2 : ℝ) : 𝕜)) =
      fun k : Fin r ↦ ((c * (toEuclideanLin A).singularValues k ^ 2 : ℝ) : 𝕜) := by
    funext k
    simp [hσ (Fin.castLE hr k)]
  rw [hdiag] at hmain
  simpa only [Matrix.mul_assoc] using hmain

end SubspaceLogDetBound

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witness -/

section Witnesses

/-- Concrete `2 × 2` rank-`1` singular subspace witness certifying non-vacuity and exact equality
attainment (`δ = 0`, `c = 1`, `det.re = 5`) in
`Matrix.re_det_one_add_mul_conjTranspose_of_rank_le`. -/
theorem finTwo_singular_subspace_logDet_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (U V : unitaryGroup (Fin 2) ℂ)
      (σ : Fin (min 2 2) → ℝ) (F : Matrix (Fin 2) (Fin 1) ℂ),
      IsUnitaryFullSVD A U σ V ∧
      (∀ i, σ i = (toEuclideanLin A).singularValues i) ∧
      ((rightSingularSubmatrix V (by omega : 1 ≤ min 2 2))ᴴ * F * Fᴴ *
        rightSingularSubmatrix V (by omega : 1 ≤ min 2 2) -
        ((1 - (0 : ℝ) : ℝ) : ℂ) • 1).PosSemidef ∧
      (1 - (0 : ℝ)) ^ 1 *
        (1 + diagonal (fun k : Fin 1 ↦
          (((1 : ℝ) * (toEuclideanLin A).singularValues k ^ 2 : ℝ) : ℂ))).det.re = 5 ∧
      (1 + (1 : ℂ) • (A * F * Fᴴ * Aᴴ)).det.re = 5 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 0]
  let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let d : Fin 2 → ℝ := ![2, 0]
  have hd : ∀ i, 0 ≤ d i := fun i ↦ by fin_cases i <;> dsimp [d] <;> norm_num
  have hanti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hA_eq : A = ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun i ↦ (d i : ℂ)) * (1 : unitaryGroup (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, d]
  have hσ : ∀ i : Fin 2, (toEuclideanLin A).singularValues i = d i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A d hd hanti 1 1 hA_eq
  have hSVD : IsUnitaryFullSVD A (1 : unitaryGroup (Fin 2) ℂ) d (1 : unitaryGroup (Fin 2) ℂ) := by
    refine (isUnitaryFullSVD_iff).mpr ⟨hd, hanti, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, d, rectDiagMatrix_apply]
  have hV1 :
      rightSingularSubmatrix (1 : unitaryGroup (Fin 2) ℂ) (by omega : 1 ≤ min 2 2) = F := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  have hF_gram :
      ((rightSingularSubmatrix (1 : unitaryGroup (Fin 2) ℂ) (by omega : 1 ≤ min 2 2))ᴴ * F * Fᴴ *
        rightSingularSubmatrix (1 : unitaryGroup (Fin 2) ℂ) (by omega : 1 ≤ min 2 2)) = 1 := by
    rw [hV1]
    ext i j
    fin_cases i
    fin_cases j
    simp [F, Matrix.mul_apply, conjTranspose_apply]
  have hF_psd :
      ((rightSingularSubmatrix (1 : unitaryGroup (Fin 2) ℂ) (by omega : 1 ≤ min 2 2))ᴴ * F * Fᴴ *
        rightSingularSubmatrix (1 : unitaryGroup (Fin 2) ℂ) (by omega : 1 ≤ min 2 2) -
        ((1 - (0 : ℝ) : ℝ) : ℂ) • 1).PosSemidef := by
    rw [hF_gram]
    simp [PosSemidef.zero]
  have hLHS : (1 - (0 : ℝ)) ^ 1 *
      (1 + diagonal (fun k : Fin 1 ↦
        (((1 : ℝ) * (toEuclideanLin A).singularValues k ^ 2 : ℝ) : ℂ))).det.re = 5 := by
    have h0 : (toEuclideanLin A).singularValues 0 = 2 := by simpa [d] using hσ 0
    simp [h0]
    norm_num
  have hRHS : (1 + (1 : ℂ) • (A * F * Fᴴ * Aᴴ)).det.re = 5 := by
    have hmat : 1 + (1 : ℂ) • (A * F * Fᴴ * Aᴴ) = diagonal ![5, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, F, Matrix.mul_apply, conjTranspose_apply]; norm_num
    rw [hmat, det_diagonal]
    simp
  exact ⟨A, 1, 1, d, F, hSVD, fun i ↦ (hσ i).symm, hF_psd, hLHS, hRHS⟩

end Witnesses

end Matrix
