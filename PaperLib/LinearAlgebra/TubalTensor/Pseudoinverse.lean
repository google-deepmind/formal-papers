module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TubalTensor.SVD
public import Mathlib.Algebra.Order.Star.Real

/-!
# Transform-Domain Implicit Rank, `⋆_M`-Pseudoinverses, Least Squares, and `⋆_M`-Operator Norms

Transform-domain `⋆_M`-implicit rank (`implicitRank`) and its Gram-invertibility characterization,
the `⋆_M`-Moore–Penrose pseudoinverse (`IsStarMMoorePenroseInverse`, `starMPinv`) with `t`-SVDM
representation, normal equations, and Pythagorean `t`-linear least-squares optimality, the
transform-domain `⋆_M`-operator norm (`starMOpNorm`) with mixed Frobenius submultiplicativity,
reciprocal singular-value supremum formula, and pseudoinverse Frobenius stability bounds, together
with `Fin 2` separation witnesses.

## Main declarations

* `TubalArray.implicitRank`, `TubalArray.implicitRank_le_card_mul_min`,
  `TubalArray.implicitRank_eq_card_mul_iff_forall_rank_eq`,
  `TubalArray.isStarMInvertible_transpose_starM_self_iff_implicitRank_eq`: transform-domain
  `⋆_M`-implicit rank, sharp upper bound, and Gram `⋆_M`-invertibility equivalence.
* `TubalArray.IsStarMMoorePenroseInverse`, `TubalArray.starMPinv`,
  `TubalArray.isStarMMoorePenroseInverse_iff_frontalSlice`,
  `TubalArray.IsStarMMoorePenroseInverse.unique`,
  `TubalArray.isStarMMoorePenroseInverse_starMPinv`, `TubalArray.eq_starMPinv_iff`,
  `TubalArray.TubalFullSVD.IsTSVDM.starMPinv_eq`: `⋆_M`-Moore–Penrose inverse predicate, canonical
  slicewise constructor, uniqueness, and `t`-SVDM sandwich formula.
* `TubalArray.transpose_starM_self_starM_starMPinv_starM`,
  `TubalArray.starMPinv_transpose_starM_self_starM_transpose`,
  `TubalArray.starMPinv_eq_starMInv_of_isStarMInvertible`,
  `TubalArray.eq_starMPinv_starM_of_isStarMInvertible`,
  `TubalArray.transpose_starM_starMPinv_sub_eq_zero`,
  `TubalArray.norm_sq_starM_sub_eq_add`, `TubalArray.norm_starM_starMPinv_sub_le`: `⋆_M`-normal
  equations, Gram pseudoinverse identity, full-column-rank uniqueness, residual orthogonality, and
  Pythagorean `t`-linear least-squares optimality.
* `TubalArray.starMOpNorm`, `TubalArray.TubalFullSVD.IsTSVDM.starMOpNorm_eq_sup_diagTube`,
  `TubalArray.starMOpNorm_le_norm`, `TubalArray.norm_starM_le_starMOpNorm_mul_norm`,
  `TubalArray.starMOpNorm_starMPinv_eq_sup_inv_singularValues`,
  `TubalArray.singularValues_eq_zero_or_one_le_mul_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_pinv_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_pinv_transpose_mul_self_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_starMPinv_le_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_starMPinv_transpose_starM_self_le_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_starMPinv_starM_le_of_starMOpNorm_starMPinv_le`,
  `TubalArray.norm_starMPinv_starM_le_sqrt_mul_of_starMOpNorm_starMPinv_le`: `⋆_M`-operator norm,
  leading singular-tube characterization, reciprocal singular-value formula, and pseudoinverse
  Frobenius stability bounds.

## References

* Elizabeth Newman, Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
  Projection*, arXiv:2406.06942 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Matrix InnerProductSpace

namespace TubalTensor.TubalArray

/-! ### 1. Transform-Domain `⋆_M`-Implicit Rank and Gram Invertibility -/

noncomputable section ImplicitRank

/-- Transform-domain `⋆_M`-implicit rank: sum of the matrix ranks of all
transform-domain frontal slices `(A.mode3Prod M).frontalSlice l`. -/
def implicitRank {n₁ n₂ n₃ R : Type*} [Fintype n₂] [Fintype n₃] [Field R]
    (A : TubalArray n₁ n₂ n₃ R) (M : Matrix n₃ n₃ R) : ℕ :=
  ∑ l : n₃, ((A.mode3Prod M).frontalSlice l).rank

theorem implicitRank_def {n₁ n₂ n₃ R : Type*} [Fintype n₂] [Fintype n₃] [Field R]
    (A : TubalArray n₁ n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.implicitRank M = ∑ l : n₃, ((A.mode3Prod M).frontalSlice l).rank := rfl

/-- `A.implicitRank M` is bounded above by
`Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card n₂)`. -/
theorem implicitRank_le_card_mul_min {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [Field R] (A : TubalArray n₁ n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.implicitRank M ≤ Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card n₂) := by
  rw [implicitRank_def]
  calc ∑ l : n₃, ((A.mode3Prod M).frontalSlice l).rank
      ≤ ∑ _ : n₃, min (Fintype.card n₁) (Fintype.card n₂) := Finset.sum_le_sum fun l _ ↦
        le_min (((A.mode3Prod M).frontalSlice l).rank_le_card_height)
          (((A.mode3Prod M).frontalSlice l).rank_le_card_width)
    _ = Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card n₂) := by simp

/-- `A` attains maximum implicit rank iff every transform frontal slice has rank
`min (Fintype.card n₁) (Fintype.card n₂)`. -/
theorem implicitRank_eq_card_mul_iff_forall_rank_eq {n₁ n₂ n₃ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [Field R]
    (A : TubalArray n₁ n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    A.implicitRank M = Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card n₂) ↔
      ∀ l : n₃, ((A.mode3Prod M).frontalSlice l).rank =
        min (Fintype.card n₁) (Fintype.card n₂) := by
  rw [implicitRank_def,
    show Fintype.card n₃ * min (Fintype.card n₁) (Fintype.card n₂) =
      ∑ _ : n₃, min (Fintype.card n₁) (Fintype.card n₂) by simp,
    Finset.sum_eq_sum_iff_of_le fun l _ ↦
      le_min (((A.mode3Prod M).frontalSlice l).rank_le_card_height)
        (((A.mode3Prod M).frontalSlice l).rank_le_card_width)]
  simp

/-- Under `IsUnit M.det`, `(Aᵀ ⋆_M A).IsStarMInvertible M` iff
`A.implicitRank M = Fintype.card n₃ * Fintype.card n₂`. -/
theorem isStarMInvertible_transpose_starM_self_iff_implicitRank_eq {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    (A.transpose.starM A M).IsStarMInvertible M ↔
      A.implicitRank M = Fintype.card n₃ * Fintype.card n₂ := by
  rw [isStarMInvertible_iff_isUnit_det hM, implicitRank_def,
    show Fintype.card n₃ * Fintype.card n₂ = ∑ _ : n₃, Fintype.card n₂ by simp,
    Finset.sum_eq_sum_iff_of_le fun l _ ↦ ((A.mode3Prod M).frontalSlice l).rank_le_card_width]
  simp only [Finset.mem_univ, forall_true_left]; refine forall_congr' fun l ↦ ?_
  rw [frontalSlice_mode3Prod_starM A.transpose A hM, ← transpose_mode3Prod, frontalSlice_transpose,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card]

end ImplicitRank

/-! ### 2. `⋆_M`-Moore–Penrose Pseudoinverse and `t`-Linear Least Squares -/

noncomputable section StarMPinv

private lemma matrix_isHermitian_real_iff {m : Type*} (X : Matrix m m ℝ) :
    X.IsHermitian ↔ Xᵀ = X := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma matrix_pinv_transpose_mul_self_mul_transpose {q₁ q₂ : Type*} [Fintype q₁]
    [Fintype q₂] (X : Matrix q₁ q₂ ℝ) : (Xᵀ * X).pinv * Xᵀ = X.pinv := by
  refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  let P := Xᵀ * X
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPX : P * X.pinv = Xᵀ := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv X
  have hXP : (X.pinv)ᵀ * P = X := by
    simpa only [Matrix.transpose_mul, hP_symm, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hPX
  have hPP : (P * P.pinv)ᵀ = P * P.pinv :=
    (matrix_isHermitian_real_iff _).mp (Matrix.isHermitian_mul_pinv P)
  have hPP' : (P.pinv * P)ᵀ = P.pinv * P :=
    (matrix_isHermitian_real_iff _).mp (Matrix.isHermitian_pinv_mul P)
  have hAG : X * (P.pinv * Xᵀ) = (X.pinv)ᵀ * (P * P.pinv) * Xᵀ := by
    have h₁ : X * (P.pinv * Xᵀ) = ((X.pinv)ᵀ * P) * (P.pinv * Xᵀ) :=
      congrArg (fun M ↦ M * (P.pinv * Xᵀ)) hXP.symm
    rw [h₁]; simp only [Matrix.mul_assoc]
  rw [Matrix.isMoorePenroseInverse_iff, matrix_isHermitian_real_iff, matrix_isHermitian_real_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc X * (P.pinv * Xᵀ) * X = (X.pinv)ᵀ * (P * P.pinv) * (Xᵀ * X) := by
          rw [hAG]; simp only [Matrix.mul_assoc]
      _ = (X.pinv)ᵀ * (P * P.pinv * P) := by simp only [P, Matrix.mul_assoc]
      _ = (X.pinv)ᵀ * P := by rw [Matrix.mul_pinv_mul_self]
      _ = X := hXP
  · calc (P.pinv * Xᵀ) * X * (P.pinv * Xᵀ)
        = (P.pinv * P * P.pinv) * Xᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P.pinv * Xᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · calc (X * (P.pinv * Xᵀ))ᵀ = ((X.pinv)ᵀ * (P * P.pinv) * Xᵀ)ᵀ := by rw [hAG]
      _ = X * (P * P.pinv)ᵀ * X.pinv := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = X * (P * P.pinv) * X.pinv := by rw [hPP]
      _ = ((X.pinv)ᵀ * P) * (P * P.pinv) * X.pinv :=
          congrArg (fun M ↦ M * (P * P.pinv) * X.pinv) hXP.symm
      _ = (X.pinv)ᵀ * P * (P * P.pinv) * (X.pinv * X * X.pinv) := by
          rw [Matrix.pinv_mul_self_mul_pinv]
      _ = (X.pinv)ᵀ * (P * (P * P.pinv) * X.pinv) * (X * X.pinv) := by
          simp only [Matrix.mul_assoc]
      _ = (X.pinv)ᵀ * ((P * P.pinv) * (P * X.pinv)) * (X * X.pinv) := by
          have hp_comm : P * (P * P.pinv) = (P * P.pinv) * P := by
            calc P * (P * P.pinv) = Pᵀ * (P * P.pinv)ᵀ := by rw [hP_symm, hPP]
              _ = ((P * P.pinv) * P)ᵀ := (Matrix.transpose_mul _ _).symm
              _ = P * P.pinv * P := by rw [Matrix.mul_pinv_mul_self, hP_symm]
          rw [hp_comm]; simp only [Matrix.mul_assoc]
      _ = (X.pinv)ᵀ * (P * P.pinv) * (Xᵀ * (X * X.pinv)) := by
          rw [hPX]; simp only [Matrix.mul_assoc]
      _ = (X.pinv)ᵀ * (P * P.pinv) * Xᵀ := by
          have hXX : Xᵀ * (X * X.pinv) = Xᵀ := by
            have hsym : (X * X.pinv)ᵀ = X * X.pinv :=
              (matrix_isHermitian_real_iff _).mp (Matrix.isHermitian_mul_pinv X)
            calc Xᵀ * (X * X.pinv) = Xᵀ * (X * X.pinv)ᵀ := by rw [hsym]
              _ = ((X * X.pinv) * X)ᵀ := (Matrix.transpose_mul _ _).symm
              _ = Xᵀ := by rw [Matrix.mul_pinv_mul_self]
          rw [hXX]
      _ = X * (P.pinv * Xᵀ) := hAG.symm
  · rw [show P.pinv * Xᵀ * X = P.pinv * P from Matrix.mul_assoc P.pinv Xᵀ X, hPP']

section StarMPinvCore
variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- `G : TubalArray n₂ n₁ n₃ ℝ` is a *`⋆_M`-Moore–Penrose inverse* of
`A : TubalArray n₁ n₂ n₃ ℝ` if it satisfies all four `⋆_M`-Penrose equations. -/
def IsStarMMoorePenroseInverse (A : TubalArray n₁ n₂ n₃ ℝ) (G : TubalArray n₂ n₁ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Prop :=
  (A.starM G M).starM A M = A ∧ (G.starM A M).starM G M = G ∧
    (A.starM G M).transpose = A.starM G M ∧ (G.starM A M).transpose = G.starM A M

theorem isStarMMoorePenroseInverse_def (A : TubalArray n₁ n₂ n₃ ℝ) (G : TubalArray n₂ n₁ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    A.IsStarMMoorePenroseInverse G M =
      ((A.starM G M).starM A M = A ∧ (G.starM A M).starM G M = G ∧
        (A.starM G M).transpose = A.starM G M ∧ (G.starM A M).transpose = G.starM A M) := rfl

@[simp, grind =] theorem isStarMMoorePenroseInverse_iff {A : TubalArray n₁ n₂ n₃ ℝ}
    {G : TubalArray n₂ n₁ n₃ ℝ} {M : Matrix n₃ n₃ ℝ} :
    A.IsStarMMoorePenroseInverse G M ↔
      (A.starM G M).starM A M = A ∧ (G.starM A M).starM G M = G ∧
        (A.starM G M).transpose = A.starM G M ∧ (G.starM A M).transpose = G.starM A M := Iff.rfl

/-- Under `IsUnit M.det`, `A.IsStarMMoorePenroseInverse G M` iff each transform slice of `G` is the
matrix Moore–Penrose inverse of the corresponding transform slice of `A`. -/
theorem isStarMMoorePenroseInverse_iff_frontalSlice {A : TubalArray n₁ n₂ n₃ ℝ}
    {G : TubalArray n₂ n₁ n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    A.IsStarMMoorePenroseInverse G M ↔
      ∀ l : n₃, Matrix.IsMoorePenroseInverse ((A.mode3Prod M).frontalSlice l)
        ((G.mode3Prod M).frontalSlice l) := by
  rw [isStarMMoorePenroseInverse_iff, ← mode3Prod_inj hM (A := (A.starM G M).starM A M),
    ← mode3Prod_inj hM (A := (G.starM A M).starM G M),
    ← mode3Prod_inj hM (A := (A.starM G M).transpose),
    ← mode3Prod_inj hM (A := (G.starM A M).transpose)]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ l ↦ ?_, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.isMoorePenroseInverse_iff, matrix_isHermitian_real_iff, matrix_isHermitian_real_iff]
    have s1 := congrArg (fun X ↦ X.frontalSlice l) h1
    have s2 := congrArg (fun X ↦ X.frontalSlice l) h2
    have s3 := congrArg (fun X ↦ X.frontalSlice l) h3
    have s4 := congrArg (fun X ↦ X.frontalSlice l) h4
    rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM] at s1 s2
    rw [← transpose_mode3Prod, frontalSlice_transpose, frontalSlice_mode3Prod_starM _ _ hM] at s3 s4
    exact ⟨s1, s2, s3, s4⟩
  · refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM]; exact (h l).1
  · refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM]; exact (h l).2.1
  · refine ext_frontalSlice fun l ↦ ?_
    rw [← transpose_mode3Prod, frontalSlice_transpose, frontalSlice_mode3Prod_starM _ _ hM]
    exact (matrix_isHermitian_real_iff _).mp (h l).2.2.1
  · refine ext_frontalSlice fun l ↦ ?_
    rw [← transpose_mode3Prod, frontalSlice_transpose, frontalSlice_mode3Prod_starM _ _ hM]
    exact (matrix_isHermitian_real_iff _).mp (h l).2.2.2

/-- Uniqueness of the `⋆_M`-Moore–Penrose inverse under `IsUnit M.det`. -/
theorem IsStarMMoorePenroseInverse.unique {A : TubalArray n₁ n₂ n₃ ℝ}
    {G₁ G₂ : TubalArray n₂ n₁ n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : A.IsStarMMoorePenroseInverse G₁ M) (h₂ : A.IsStarMMoorePenroseInverse G₂ M) :
    G₁ = G₂ := by
  rw [← mode3Prod_inj hM]
  exact ext_frontalSlice fun l ↦
    ((isStarMMoorePenroseInverse_iff_frontalSlice hM).mp h₁ l).eq
      ((isStarMMoorePenroseInverse_iff_frontalSlice hM).mp h₂ l)

/-- Canonical `⋆_M`-Moore–Penrose pseudoinverse, defined by taking
`Matrix.pinv` on each transform-domain frontal slice and pulling back along `M⁻¹`. -/
def starMPinv (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : TubalArray n₂ n₁ n₃ ℝ :=
  (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod M⁻¹

theorem starMPinv_def (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    A.starMPinv M =
      (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod M⁻¹ := rfl

/-- Under `IsUnit M.det`, the `l`-th transform frontal slice of `A.starMPinv M` equals
`((A.mode3Prod M).frontalSlice l).pinv`. -/
theorem frontalSlice_mode3Prod_starMPinv (A : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) (l : n₃) :
    ((A.starMPinv M).mode3Prod M).frontalSlice l = ((A.mode3Prod M).frontalSlice l).pinv := by
  rw [starMPinv_def, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one,
    frontalSlice_ofFrontalSlices]

/-- Under `IsUnit M.det`, `A.starMPinv M` satisfies `IsStarMMoorePenroseInverse A · M`. -/
theorem isStarMMoorePenroseInverse_starMPinv (A : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) : A.IsStarMMoorePenroseInverse (A.starMPinv M) M := by
  rw [isStarMMoorePenroseInverse_iff_frontalSlice hM]; intro l
  rw [frontalSlice_mode3Prod_starMPinv A hM l]; exact Matrix.isMoorePenroseInverse_pinv _

/-- Under `IsUnit M.det`, `G = A.starMPinv M` iff `A.IsStarMMoorePenroseInverse G M`. -/
theorem eq_starMPinv_iff {A : TubalArray n₁ n₂ n₃ ℝ} {G : TubalArray n₂ n₁ n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    G = A.starMPinv M ↔ A.IsStarMMoorePenroseInverse G M :=
  ⟨fun h ↦ h ▸ isStarMMoorePenroseInverse_starMPinv A hM,
    fun h ↦ h.unique hM (isStarMMoorePenroseInverse_starMPinv A hM)⟩

/-- `⋆_M`-normal equation: `(Aᵀ ⋆_M A) ⋆_M (A.starMPinv M ⋆_M B) = Aᵀ ⋆_M B`. -/
theorem transpose_starM_self_starM_starMPinv_starM {p : Type*} (A : TubalArray n₁ n₂ n₃ ℝ)
    (B : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    (A.transpose.starM A M).starM ((A.starMPinv M).starM B M) M = A.transpose.starM B M := by
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM,
    frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starM _ _ hM,
    ← transpose_mode3Prod, frontalSlice_transpose, frontalSlice_mode3Prod_starMPinv A hM l,
    ← Matrix.mul_assoc]
  have hnorm := Matrix.conjTranspose_mul_self_mul_pinv ((A.mode3Prod M).frontalSlice l)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnorm; rw [hnorm]

/-- Gram `⋆_M`-pseudoinverse identity: `((Aᵀ ⋆_M A).starMPinv M) ⋆_M Aᵀ = A.starMPinv M`. -/
theorem starMPinv_transpose_starM_self_starM_transpose (A : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    ((A.transpose.starM A M).starMPinv M).starM A.transpose M = A.starMPinv M := by
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  rw [frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starMPinv _ hM l,
    frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
    frontalSlice_mode3Prod_starMPinv A hM l]
  exact matrix_pinv_transpose_mul_self_mul_transpose _

/-- Full-column-rank specialization: whenever `Aᵀ ⋆_M A` is `⋆_M`-invertible
and `IsUnit M.det`, `A.starMPinv M = ((Aᵀ ⋆_M A).starMInv M) ⋆_M Aᵀ`. -/
theorem starMPinv_eq_starMInv_of_isStarMInvertible [DecidableEq n₂]
    (A : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hinv : (A.transpose.starM A M).IsStarMInvertible M) :
    A.starMPinv M = ((A.transpose.starM A M).starMInv M).starM A.transpose M := by
  rw [← starMPinv_transpose_starM_self_starM_transpose A hM]; congr 1
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  have hdet := (isStarMInvertible_iff_isUnit_det hM).mp hinv l
  rw [frontalSlice_mode3Prod_starMPinv _ hM l, frontalSlice_mode3Prod_starMInv _ hM l]
  exact Matrix.IsUnit.pinv_eq_inv (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)

/-- Uniqueness of normal-equation solutions under `(Aᵀ ⋆_M A).IsStarMInvertible M`. -/
theorem eq_starMPinv_starM_of_isStarMInvertible [DecidableEq n₂] {p : Type*}
    (A : TubalArray n₁ n₂ n₃ ℝ) (B : TubalArray n₁ p n₃ ℝ) {X : TubalArray n₂ p n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hinv : (A.transpose.starM A M).IsStarMInvertible M)
    (hX : (A.transpose.starM A M).starM X M = A.transpose.starM B M) :
    X = (A.starMPinv M).starM B M := by
  have hmul := congrArg (fun Y ↦ ((A.transpose.starM A M).starMInv M).starM Y M) hX
  rw [← starM_assoc _ _ _ hM, hinv.starMInv_starM hM, idTensor_starM hM, ← starM_assoc _ _ _ hM,
    ← starMPinv_eq_starMInv_of_isStarMInvertible A hM hinv] at hmul
  exact hmul

/-- First-order residual orthogonality: `Aᵀ ⋆_M (A ⋆_M (A.starMPinv M ⋆_M B) - B) = 0`. -/
theorem transpose_starM_starMPinv_sub_eq_zero {p : Type*} (A : TubalArray n₁ n₂ n₃ ℝ)
    (B : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    A.transpose.starM (A.starM ((A.starMPinv M).starM B M) M - B) M = 0 := by
  rw [sub_eq_add_neg, starM_add, starM_neg, ← sub_eq_add_neg, ← starM_assoc A.transpose A _ hM,
    transpose_starM_self_starM_starMPinv_starM A B hM, sub_self]
end StarMPinvCore

section LeastSquaresOptimality
open scoped Matrix.Norms.Frobenius
variable {n₁ n₂ p n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype p] [Fintype n₃] [DecidableEq n₃]

/-- **Pythagorean least-squares identity** for `t`-linear regression on
`M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖A ⋆_M X - B‖ ^ 2 = ‖A ⋆_M (X - A.starMPinv M ⋆_M B)‖ ^ 2 +`
`‖A ⋆_M (A.starMPinv M ⋆_M B) - B‖ ^ 2`. -/
theorem norm_sq_starM_sub_eq_add (A : TubalArray n₁ n₂ n₃ ℝ) (B : TubalArray n₁ p n₃ ℝ)
    (X : TubalArray n₂ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖A.starM X M - B‖ ^ 2 =
      ‖A.starM (X - (A.starMPinv M).starM B M) M‖ ^ 2 +
        ‖A.starM ((A.starMPinv M).starM B M) M - B‖ ^ 2 := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  have hMcols : M.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  let X₀ := (A.starMPinv M).starM B M
  let U := A.starM (X - X₀) M
  let R := A.starM X₀ M - B
  have hsplit : A.starM X M - B = U + R := by
    have hsub : A.starM (X - X₀) M = A.starM X M - A.starM X₀ M := by
      rw [sub_eq_add_neg, starM_add, starM_neg, ← sub_eq_add_neg]
    dsimp only [U, R]; rw [hsub]; abel
  have horth : ⟪U, R⟫_ℝ = 0 := by
    rw [← inner_mode3Prod_of_isOrthonormalCols hMcols U R, inner_eq_sum_frontalSlice]
    have hzero := transpose_starM_starMPinv_sub_eq_zero A B hMdet
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hl := congrArg (fun Y ↦ (Y.mode3Prod M).frontalSlice l) hzero
    rw [frontalSlice_mode3Prod_starM _ _ hMdet, ← transpose_mode3Prod, frontalSlice_transpose,
      zero_mode3Prod, frontalSlice_zero] at hl
    rw [frontalSlice_mode3Prod_starM A (X - X₀) hMdet,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc, hl,
      Matrix.mul_zero, Matrix.trace_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- **Least-squares optimality of `A.starMPinv M ⋆_M B`** on `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖A ⋆_M (A.starMPinv M ⋆_M B) - B‖ ≤ ‖A ⋆_M X - B‖` for every `X`. -/
theorem norm_starM_starMPinv_sub_le (A : TubalArray n₁ n₂ n₃ ℝ) (B : TubalArray n₁ p n₃ ℝ)
    (X : TubalArray n₂ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖A.starM ((A.starMPinv M).starM B M) M - B‖ ≤ ‖A.starM X M - B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_starM_sub_eq_add A B X hM]
  linarith [sq_nonneg ‖A.starM (X - (A.starMPinv M).starM B M) M‖]
end LeastSquaresOptimality

section TSVDMStarMPinv
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

private lemma matrix_pinv_orthogonal_mul_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ) :
    (U * S * Vᵀ).pinv = V * S.pinv * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_).symm
  rw [Matrix.isMoorePenroseInverse_iff, matrix_isHermitian_real_iff, matrix_isHermitian_real_iff]
  have hAG : (U * S * Vᵀ) * (V * S.pinv * Uᵀ) = U * (S * S.pinv) * Uᵀ := by
    calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
        = U * S * (Vᵀ * V) * S.pinv * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (S * S.pinv) * Uᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGA : (V * S.pinv * Uᵀ) * (U * S * Vᵀ) = V * (S.pinv * S) * Vᵀ := by
    calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
        = V * S.pinv * (Uᵀ * U) * S * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (S.pinv * S) * Vᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hSS₁ : (S * S.pinv)ᵀ = S * S.pinv :=
    (matrix_isHermitian_real_iff _).mp (Matrix.isHermitian_mul_pinv S)
  have hSS₂ : (S.pinv * S)ᵀ = S.pinv * S :=
    (matrix_isHermitian_real_iff _).mp (Matrix.isHermitian_pinv_mul S)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
        = U * (S * S.pinv) * (Uᵀ * U) * S * Vᵀ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = U * (S * S.pinv * S) * Vᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * S * Vᵀ := by rw [Matrix.mul_pinv_mul_self]
  · calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
        = V * (S.pinv * S) * (Vᵀ * V) * S.pinv * Uᵀ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = V * (S.pinv * S * S.pinv) * Uᵀ := by
          rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * S.pinv * Uᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSS₁]
    simp only [Matrix.mul_assoc]
  · rw [hGA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSS₂]
    simp only [Matrix.mul_assoc]

/-- **`t`-SVDM representation of `starMPinv`**: under `IsUnit M.det`, for any
`t`-SVDM `D` of `A`, `A.starMPinv M = (D.V ⋆_M D.S.starMPinv M) ⋆_M D.Uᵀ`. -/
theorem TubalFullSVD.IsTSVDM.starMPinv_eq {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) :
    A.starMPinv M = (D.V.starM (D.S.starMPinv M) M).starM D.U.transpose M := by
  have hfull := ((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp hD).2
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  rw [frontalSlice_mode3Prod_starMPinv A hM l, frontalSlice_mode3Prod_starM _ _ hM,
    frontalSlice_mode3Prod_starM _ _ hM, frontalSlice_mode3Prod_starMPinv D.S hM l,
    ← transpose_mode3Prod, frontalSlice_transpose]
  have hA_slice : (A.mode3Prod M).frontalSlice l =
      (D.U.mode3Prod M).frontalSlice l * (D.S.mode3Prod M).frontalSlice l *
        ((D.V.mode3Prod M).frontalSlice l)ᵀ := by
    rw [(hfull l).2.2.2.2, Matrix.FullSVD.eval_def, TubalFullSVD.sliceSVD_U,
      TubalFullSVD.sliceSVD_V, D.sliceSVD_sigmaMatrix_eq hD.2.2.1 M l]
  rw [hA_slice]; exact matrix_pinv_orthogonal_mul_mul_transpose (hfull l).1 (hfull l).2.1 _
end TSVDMStarMPinv
end StarMPinv

/-! ### 3. Transform-Domain `⋆_M`-Operator Norm and Pseudoinverse Stability Bounds -/

noncomputable section StarMOpNorm

section StarMOpNormGeneral
open scoped NNReal Matrix.Norms.Frobenius
variable {n₁ n₂ p n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]

/-- Transform-domain `⋆_M`-operator norm: maximum Euclidean operator norm
`‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖` across `l : n₃`. -/
def starMOpNorm [DecidableEq n₂] (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun l : n₃ ↦
    ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖₊)

theorem starMOpNorm_def [DecidableEq n₂] (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    A.starMOpNorm M =
      NNReal.toReal (Finset.univ.sup fun l : n₃ ↦
        ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖₊) := rfl

omit [Fintype n₁] [Fintype n₂] [Fintype n₃] in
/-- `A.starMOpNorm M` is nonnegative. -/
theorem starMOpNorm_nonneg {A : TubalArray n₁ n₂ n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq n₂] :
    0 ≤ A.starMOpNorm M :=
  NNReal.coe_nonneg _

/-- Each transform-domain frontal slice has Euclidean operator norm bounded by `A.starMOpNorm M`. -/
theorem opNorm_frontalSlice_mode3Prod_le_starMOpNorm [DecidableEq n₂]
    (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (l : n₃) :
    ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖ ≤ A.starMOpNorm M := by
  rw [starMOpNorm_def, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup
      (f := fun l' : n₃ ↦ ‖((A.mode3Prod M).frontalSlice l').toEuclideanLin.toContinuousLinearMap‖₊)
      (Finset.mem_univ l))

/-- For `0 ≤ C`, `A.starMOpNorm M ≤ C` iff every transform slice has operator norm `≤ C`. -/
theorem starMOpNorm_le_iff [DecidableEq n₂] {A : TubalArray n₁ n₂ n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    {C : ℝ} (hC : 0 ≤ C) :
    A.starMOpNorm M ≤ C ↔
      ∀ l : n₃, ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  rw [starMOpNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine forall_congr' fun l ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk]

private lemma opNorm_toEuclideanLin_le_frobenius [DecidableEq n₂] (X : Matrix n₁ n₂ ℝ) :
    ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg v)), mul_pow]
  have hXv : ‖X.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
      ∑ i : n₁, (∑ j : n₂, X i j * v.ofLp j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hX : ‖X‖ ^ 2 = ∑ i : n₁, ∑ j : n₂, X i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  have hv : ‖v‖ ^ 2 = ∑ j : n₂, (v.ofLp j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [hXv, hX, hv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

private lemma frobenius_mul_le_opNorm_mul_frobenius [DecidableEq n₂] [Fintype p]
    (X : Matrix n₁ n₂ ℝ) (Y : Matrix n₂ p ℝ) :
    ‖X * Y‖ ≤ ‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  have hXY : ‖X * Y‖ ^ 2 = ∑ c : p, ‖X.toEuclideanLin.toContinuousLinearMap
      (WithLp.toLp 2 (fun j ↦ Y j c))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq]
  have hY : ‖Y‖ ^ 2 = ∑ c : p, ‖WithLp.toLp 2 (fun j ↦ Y j c)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq]
  rw [hXY, hY, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.toEuclideanLin.toContinuousLinearMap.le_opNorm _) 2

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `A.starMOpNorm M ≤ ‖A‖`. -/
theorem starMOpNorm_le_norm [DecidableEq n₂] [DecidableEq n₃] (A : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    A.starMOpNorm M ≤ ‖A‖ := by
  have hMcols : M.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  refine (starMOpNorm_le_iff (norm_nonneg A)).mpr fun l ↦ ?_
  calc ‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖
      ≤ ‖(A.mode3Prod M).frontalSlice l‖ := opNorm_toEuclideanLin_le_frobenius _
    _ ≤ ‖A.mode3Prod M‖ := norm_frontalSlice_le (A.mode3Prod M) l
    _ = ‖A‖ := norm_mode3Prod_of_isOrthonormalCols hMcols A

/-- Mixed operator–Frobenius submultiplicativity on `M ∈ Matrix.orthogonalGroup n₃ ℝ`:
`‖A.starM B M‖ ≤ A.starMOpNorm M * ‖B‖`. -/
theorem norm_starM_le_starMOpNorm_mul_norm [DecidableEq n₂] [Fintype p] [DecidableEq n₃]
    (A : TubalArray n₁ n₂ n₃ ℝ) (B : TubalArray n₂ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖A.starM B M‖ ≤ A.starMOpNorm M * ‖B‖ := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  have hMcols : M.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg starMOpNorm_nonneg (norm_nonneg B)),
    ← norm_mode3Prod_of_isOrthonormalCols hMcols (A.starM B M),
    ← norm_mode3Prod_of_isOrthonormalCols hMcols B,
    norm_sq_eq_sum_frontalSlice ((A.starM B M).mode3Prod M), mul_pow,
    norm_sq_eq_sum_frontalSlice (B.mode3Prod M), Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [frontalSlice_mode3Prod_starM A B hMdet]
  have hslice := frobenius_mul_le_opNorm_mul_frobenius ((A.mode3Prod M).frontalSlice l)
    ((B.mode3Prod M).frontalSlice l)
  have hop := opNorm_frontalSlice_mode3Prod_le_starMOpNorm A M l
  calc ‖(A.mode3Prod M).frontalSlice l * (B.mode3Prod M).frontalSlice l‖ ^ 2
      ≤ (‖((A.mode3Prod M).frontalSlice l).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(B.mode3Prod M).frontalSlice l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hslice 2
    _ ≤ (A.starMOpNorm M * ‖(B.mode3Prod M).frontalSlice l‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) 2
    _ = A.starMOpNorm M ^ 2 * ‖(B.mode3Prod M).frontalSlice l‖ ^ 2 := mul_pow _ _ 2
end StarMOpNormGeneral

section StarMOpNormFin
open scoped NNReal Matrix.Norms.Frobenius
variable {n₁ n₂ : ℕ} {p n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- When `[Nonempty n₃]`, `0 < min n₁ n₂`, and `IsUnit M.det`, `A.starMOpNorm M` equals the
maximum across `l : n₃` of `(M *ᵥ D.diagTube ⟨0, h0⟩) l` for any `t`-SVDM `D` of `A`. -/
theorem TubalFullSVD.IsTSVDM.starMOpNorm_eq_sup_diagTube [Nonempty n₃] {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (h0 : 0 < min n₁ n₂)
    (hM : IsUnit M.det) (hD : D.IsTSVDM A M) :
    A.starMOpNorm M =
      Finset.univ.sup' Finset.univ_nonempty fun l : n₃ ↦ (M *ᵥ D.diagTube ⟨0, h0⟩) l := by
  have hfull := ((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp hD).2
  refine le_antisymm ?_ ?_
  · refine (starMOpNorm_le_iff ?_).mpr fun l ↦ ?_
    · obtain ⟨l₀⟩ := ‹Nonempty n₃›
      exact ((hD.2.2.2.1 l₀).1 ⟨0, h0⟩).trans
        (Finset.le_sup' (fun l' : n₃ ↦ (M *ᵥ D.diagTube ⟨0, h0⟩) l') (Finset.mem_univ l₀))
    · rw [← (hfull l).toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0]
      exact Finset.le_sup' (fun l' : n₃ ↦ (M *ᵥ D.diagTube ⟨0, h0⟩) l') (Finset.mem_univ l)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    have hzero := (hfull l).toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0
    rw [Matrix.FullSVD.toThin_s, TubalFullSVD.sliceSVD_s] at hzero
    rw [hzero]; exact opNorm_frontalSlice_mode3Prod_le_starMOpNorm A M l

private lemma compactSVD_opNNNorm_eq_sup {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    ‖X.toEuclideanLin.toContinuousLinearMap‖₊ =
      Finset.univ.sup (fun k : Fin r ↦ Real.toNNReal (D.s k)) := by
  let Snn : ℝ≥0 := Finset.univ.sup (fun k : Fin r ↦ Real.toNNReal (D.s k))
  refine le_antisymm ?_ ?_
  · refine NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg Snn) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    have hU := Matrix.isOrthonormalCols_iff.mp hD.1
    have hV := Matrix.isOrthonormalCols_iff.mp hD.2.1
    let w : Fin r → ℝ := D.Vᵀ *ᵥ v.ofLp
    have hXv : X *ᵥ v.ofLp = D.U *ᵥ (fun k ↦ D.s k * w k) := by
      rw [hD.2.2.2, Matrix.CompactSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext k; exact Matrix.mulVec_diagonal D.s w k
    have hnorm_lhs : ‖X.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
        ∑ k : Fin r, (D.s k * w k) ^ 2 := by
      have hdot : dotProduct (X *ᵥ v.ofLp) (X *ᵥ v.ofLp) =
          dotProduct (fun k ↦ D.s k * w k) (fun k ↦ D.s k * w k) := by
        rw [hXv, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
      have hlhs : ‖X.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
          dotProduct (X *ᵥ v.ofLp) (X *ᵥ v.ofLp) := by
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq]
      rw [hlhs, hdot]; simp [dotProduct, sq]
    have hw_le : ∑ k : Fin r, w k ^ 2 ≤ ‖v‖ ^ 2 := by
      have hproj : dotProduct (v.ofLp - D.V *ᵥ w) (v.ofLp - D.V *ᵥ w) =
          dotProduct v.ofLp v.ofLp - dotProduct w w := by
        have hVw : dotProduct (D.V *ᵥ w) (D.V *ᵥ w) = dotProduct w w := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hV, Matrix.vecMul_one]
        have hvVw : dotProduct v.ofLp (D.V *ᵥ w) = dotProduct w w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hVw, hvVw, dotProduct_comm (D.V *ᵥ w),
          hvVw]; ring
      have hnonneg : 0 ≤ dotProduct (v.ofLp - D.V *ᵥ w) (v.ofLp - D.V *ᵥ w) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [PiLp.norm_sq_eq_of_L2]
      have hv_dot : ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
        simp [Real.norm_eq_abs, sq, dotProduct]
      have hw_dot : ∑ k : Fin r, w k ^ 2 = dotProduct w w := by simp [sq, dotProduct]
      linarith
    rw [hnorm_lhs]
    calc ∑ k : Fin r, (D.s k * w k) ^ 2
        ≤ ∑ k : Fin r, (Snn : ℝ) ^ 2 * w k ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_pow]
          have hk_le : D.s k ≤ (Snn : ℝ) := by
            rw [← Real.coe_toNNReal (D.s k) (hD.2.2.1 k)]
            exact NNReal.coe_le_coe.mpr
              (Finset.le_sup (f := fun j : Fin r ↦ Real.toNNReal (D.s j)) (Finset.mem_univ k))
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hD.2.2.1 k) hk_le 2) (sq_nonneg _)
      _ = (Snn : ℝ) ^ 2 * ∑ k : Fin r, w k ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (Snn : ℝ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
  · refine Finset.sup_le fun k _ ↦ ?_
    let vk : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j k)
    let uk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ D.U i k)
    have hvk_norm : ‖vk‖ = 1 := by
      refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg vk])
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : ∑ j : Fin n, ‖vk j‖ ^ 2 = dotProduct (fun j ↦ D.V j k) (fun j ↦ D.V j k) := by
        simp [vk, Real.norm_eq_abs, sq, dotProduct]
      rw [hsum, hD.dotProduct_col_V k k]; simp
    have huk_norm : ‖uk‖ = 1 := by
      refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg uk])
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : ∑ i : Fin m, ‖uk i‖ ^ 2 = dotProduct (fun i ↦ D.U i k) (fun i ↦ D.U i k) := by
        simp [uk, Real.norm_eq_abs, sq, dotProduct]
      rw [hsum, hD.dotProduct_col_U k k]; simp
    have himg : X.toEuclideanLin.toContinuousLinearMap vk = D.s k • uk := by
      ext i
      change (X *ᵥ fun j ↦ D.V j k) i = D.s k * D.U i k
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hD.mulVec_col_V k) i
    have hbound := X.toEuclideanLin.toContinuousLinearMap.le_opNorm vk
    rw [himg, norm_smul, Real.norm_of_nonneg (hD.2.2.1 k), huk_norm, hvk_norm, mul_one,
      mul_one, ← coe_nnNorm, ← Real.coe_toNNReal (D.s k) (hD.2.2.1 k)] at hbound
    exact NNReal.coe_le_coe.mp hbound

private lemma isCompactSVD_pinv_of_isCompactSVD {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    (Matrix.CompactSVD.mk D.V (fun k ↦ if 0 < D.s k then (D.s k)⁻¹ else 0) D.U).IsCompactSVD
      X.pinv := by
  let τ : Fin r → ℝ := fun k ↦ if 0 < D.s k then (D.s k)⁻¹ else 0
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hsτs : Matrix.diagonal D.s * Matrix.diagonal τ * Matrix.diagonal D.s =
      Matrix.diagonal D.s := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; dsimp only [τ]
    split_ifs with hk
    · rw [mul_inv_cancel₀ hk.ne', one_mul]
    · simp [le_antisymm (not_lt.mp hk) (hD.2.2.1 k)]
  have hτsτ : Matrix.diagonal τ * Matrix.diagonal D.s * Matrix.diagonal τ =
      Matrix.diagonal τ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; dsimp only [τ]
    split_ifs with hk
    · rw [inv_mul_cancel₀ hk.ne', one_mul]
    · simp
  refine ⟨hD.2.1, hD.1, fun k ↦ by dsimp only [τ]; split_ifs with hk <;> positivity, ?_⟩
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, matrix_isHermitian_real_iff, matrix_isHermitian_real_iff,
    hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.CompactSVD.eval_def]
  have hAG : (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * Matrix.diagonal τ * D.Uᵀ) =
      D.U * (Matrix.diagonal D.s * Matrix.diagonal τ) * D.Uᵀ := by
    calc (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * Matrix.diagonal τ * D.Uᵀ)
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal τ * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal τ) * D.Uᵀ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGA : (D.V * Matrix.diagonal τ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) =
      D.V * (Matrix.diagonal τ * Matrix.diagonal D.s) * D.Vᵀ := by
    calc (D.V * Matrix.diagonal τ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal τ * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal τ * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * Matrix.diagonal τ * D.Uᵀ) *
          (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.U * (Matrix.diagonal D.s * Matrix.diagonal τ) * (D.Uᵀ * D.U) *
            Matrix.diagonal D.s * D.Vᵀ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal τ * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal D.s * D.Vᵀ := by rw [hsτs]
  · calc (D.V * Matrix.diagonal τ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) *
          (D.V * Matrix.diagonal τ * D.Uᵀ)
        = D.V * (Matrix.diagonal τ * Matrix.diagonal D.s) * (D.Vᵀ * D.V) *
            Matrix.diagonal τ * D.Uᵀ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal τ * Matrix.diagonal D.s * Matrix.diagonal τ) * D.Uᵀ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal τ * D.Uᵀ := by rw [hτsτ]
  · rw [hAG, Matrix.diagonal_mul_diagonal, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
  · rw [hGA, Matrix.diagonal_mul_diagonal, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]

private lemma isCompactSVD_pinv_transpose_mul_self_of_isCompactSVD {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    (Matrix.CompactSVD.mk D.V (fun k ↦ if 0 < D.s k then (D.s k)⁻¹ ^ 2 else 0) D.V).IsCompactSVD
      (Xᵀ * X).pinv := by
  have hgram : (Matrix.CompactSVD.mk D.V (fun k ↦ D.s k ^ 2) D.V).IsCompactSVD (Xᵀ * X) := by
    have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
    refine ⟨hD.2.1, hD.2.1, fun k ↦ sq_nonneg _, ?_⟩
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.CompactSVD.eval_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq : (fun k ↦ D.s k * D.s k) = fun k ↦ D.s k ^ 2 :=
              funext fun k ↦ (sq (D.s k)).symm
            rw [hsq]
  have hpinv := isCompactSVD_pinv_of_isCompactSVD hgram
  have hfun : (fun k : Fin r ↦ if 0 < D.s k ^ 2 then (D.s k ^ 2)⁻¹ else 0) =
      fun k : Fin r ↦ if 0 < D.s k then (D.s k)⁻¹ ^ 2 else 0 := funext fun k ↦ by
    have hpos_iff : 0 < D.s k ^ 2 ↔ 0 < D.s k :=
      ⟨fun h ↦ lt_of_le_of_ne (hD.2.2.1 k) (fun h0 ↦ by simp [← h0] at h), fun h ↦ pow_pos h 2⟩
    by_cases hk : 0 < D.s k
    · simp [hpos_iff.mpr hk, hk, inv_pow]
    · simp [mt hpos_iff.mp hk, hk]
  simpa only [hfun] using hpinv

private def invSingularValueNNReal (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (q : n₃ × Fin (min n₁ n₂)) : ℝ≥0 :=
  let σ := ((A.mode3Prod M).frontalSlice q.1).toEuclideanLin.singularValues q.2
  Real.toNNReal (if 0 < σ then σ⁻¹ else 0)

/-- Exact reciprocal singular-value formula for `(A.starMPinv M).starMOpNorm M`:
under `IsUnit M.det`, `(A.starMPinv M).starMOpNorm M` equals the supremum over `(l, r)` of the
reciprocal nonzero singular values of `(A.mode3Prod M).frontalSlice l`. -/
theorem starMOpNorm_starMPinv_eq_sup_inv_singularValues
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    (A.starMPinv M).starMOpNorm M =
      NNReal.toReal (Finset.univ.sup fun q : n₃ × Fin (min n₁ n₂) ↦
        let σ := ((A.mode3Prod M).frontalSlice q.1).toEuclideanLin.singularValues q.2
        Real.toNNReal (if 0 < σ then σ⁻¹ else 0)) := by
  rw [starMOpNorm_def]; refine congrArg NNReal.toReal ?_
  change _ = Finset.univ.sup (invSingularValueNNReal A M)
  rw [← Finset.univ_product_univ, Finset.sup_product_left]
  refine Finset.sup_congr rfl fun l _ ↦ ?_
  rw [frontalSlice_mode3Prod_starMPinv A hM l]
  let T := Matrix.canonicalThinSVD ((A.mode3Prod M).frontalSlice l)
  have hT : T.IsOrderedThinSVD ((A.mode3Prod M).frontalSlice l) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD _
  rw [compactSVD_opNNNorm_eq_sup (isCompactSVD_pinv_of_isCompactSVD hT.1)]
  refine Finset.sup_congr rfl fun r _ ↦ ?_
  dsimp only [invSingularValueNNReal]
  rw [hT.singularValues_eq r]

/-- If `(A.starMPinv M).starMOpNorm M ≤ C` and `IsUnit M.det`, then every transform-slice singular
value `σ` satisfies `σ = 0 ∨ 1 ≤ C * σ`. -/
theorem singularValues_eq_zero_or_one_le_mul_of_starMOpNorm_starMPinv_le
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : IsUnit M.det) (hbound : (A.starMPinv M).starMOpNorm M ≤ C)
    (l : n₃) (r : Fin (min n₁ n₂)) :
    ((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues r = 0 ∨
      1 ≤ C * ((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues r := by
  let σ := ((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues r
  rcases eq_or_lt_of_le (LinearMap.singularValues_nonneg _ r : 0 ≤ σ) with h0 | hpos
  · exact .inl h0.symm
  · right
    have hsup_eq : (A.starMPinv M).starMOpNorm M =
        NNReal.toReal (Finset.univ.sup (invSingularValueNNReal A M)) :=
      starMOpNorm_starMPinv_eq_sup_inv_singularValues A hM
    rw [hsup_eq] at hbound
    have hle : (invSingularValueNNReal A M (l, r) : ℝ) ≤ C :=
      (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := invSingularValueNNReal A M) (Finset.mem_univ (l, r)))).trans hbound
    have hval : (invSingularValueNNReal A M (l, r) : ℝ) = σ⁻¹ := by
      dsimp only [invSingularValueNNReal]
      change (Real.toNNReal (if 0 < σ then σ⁻¹ else 0) : ℝ) = σ⁻¹
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)]
    rw [hval] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at hmul

/-- Under `IsUnit M.det`, `(A.starMPinv M).starMOpNorm M ≤ C` bounds the Frobenius norm of each
slice pseudoinverse by `√(min n₁ n₂) * C`. -/
theorem norm_pinv_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : IsUnit M.det) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) (l : n₃) :
    ‖((A.mode3Prod M).frontalSlice l).pinv‖ ≤ Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C := by
  have hC : 0 ≤ C := starMOpNorm_nonneg.trans hbound
  let T := Matrix.canonicalThinSVD ((A.mode3Prod M).frontalSlice l)
  have hT : T.IsOrderedThinSVD ((A.mode3Prod M).frontalSlice l) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hpinv := isCompactSVD_pinv_of_isCompactSVD hT.1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]; rw [← hpinv.sum_sq_eq_sum_sq_entries]
  calc ∑ r : Fin (min n₁ n₂), (if 0 < T.s r then (T.s r)⁻¹ else 0) ^ 2
      ≤ ∑ _ : Fin (min n₁ n₂), C ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hT.singularValues_eq r]
        rcases singularValues_eq_zero_or_one_le_mul_of_starMOpNorm_starMPinv_le hM hbound l r
          with h0 | h1
        · simp only [h0, lt_self_iff_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact sq_nonneg C
        · split_ifs with hpos
          · have hinv : (((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues r)⁻¹ ≤ C :=
              (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
            exact pow_le_pow_left₀ (by positivity) hinv 2
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact sq_nonneg C
    _ = ((min n₁ n₂ : ℕ) : ℝ) * C ^ 2 := by simp

/-- Under `IsUnit M.det`, `(A.starMPinv M).starMOpNorm M ≤ C` bounds the Frobenius norm of each
Gram slice pseudoinverse `(((A.mode3Prod M).frontalSlice l)ᵀ * (A.mode3Prod M).frontalSlice l).pinv`
by `√(min n₁ n₂) * C ^ 2`. -/
theorem norm_pinv_transpose_mul_self_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : IsUnit M.det) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) (l : n₃) :
    ‖(((A.mode3Prod M).frontalSlice l)ᵀ * (A.mode3Prod M).frontalSlice l).pinv‖ ≤
      Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C ^ 2 := by
  let T := Matrix.canonicalThinSVD ((A.mode3Prod M).frontalSlice l)
  have hT : T.IsOrderedThinSVD ((A.mode3Prod M).frontalSlice l) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hpinv := isCompactSVD_pinv_transpose_mul_self_of_isCompactSVD hT.1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]; rw [← hpinv.sum_sq_eq_sum_sq_entries]
  calc ∑ r : Fin (min n₁ n₂), (if 0 < T.s r then (T.s r)⁻¹ ^ 2 else 0) ^ 2
      ≤ ∑ _ : Fin (min n₁ n₂), (C ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hT.singularValues_eq r]
        rcases singularValues_eq_zero_or_one_le_mul_of_starMOpNorm_starMPinv_le hM hbound l r
          with h0 | h1
        · simp only [h0, lt_self_iff_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
        · split_ifs with hpos
          · have hinv : (((A.mode3Prod M).frontalSlice l).toEuclideanLin.singularValues r)⁻¹ ≤ C :=
              (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
            exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hinv 2) 2
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
    _ = ((min n₁ n₂ : ℕ) : ℝ) * (C ^ 2) ^ 2 := by simp

/-- On `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `(A.starMPinv M).starMOpNorm M ≤ C` implies
`‖A.starMPinv M‖ ≤ √(Fintype.card n₃ * min n₁ n₂) * C`. -/
theorem norm_starMPinv_le_of_starMOpNorm_starMPinv_le
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖A.starMPinv M‖ ≤ Real.sqrt ((Fintype.card n₃ * min n₁ n₂ : ℕ) : ℝ) * C := by
  have hC : 0 ≤ C := starMOpNorm_nonneg.trans hbound
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  have hMcols : M.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    ← norm_mode3Prod_of_isOrthonormalCols hMcols (A.starMPinv M),
    norm_sq_eq_sum_frontalSlice ((A.starMPinv M).mode3Prod M), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ l : n₃, ‖((A.starMPinv M).mode3Prod M).frontalSlice l‖ ^ 2
      ≤ ∑ _ : n₃, (Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C) ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [frontalSlice_mode3Prod_starMPinv A hMdet l]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_pinv_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le hMdet hbound l) 2
    _ = ((Fintype.card n₃ * min n₁ n₂ : ℕ) : ℝ) * C ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, mul_assoc]

/-- On `M ∈ Matrix.orthogonalGroup n₃ ℝ`, `(A.starMPinv M).starMOpNorm M ≤ C` implies
`‖(Aᵀ ⋆_M A).starMPinv M‖ ≤ √(Fintype.card n₃ * min n₁ n₂) * C ^ 2`. -/
theorem norm_starMPinv_transpose_starM_self_le_of_starMOpNorm_starMPinv_le
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖(A.transpose.starM A M).starMPinv M‖ ≤
      Real.sqrt ((Fintype.card n₃ * min n₁ n₂ : ℕ) : ℝ) * C ^ 2 := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  have hMcols : M.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    ← norm_mode3Prod_of_isOrthonormalCols hMcols ((A.transpose.starM A M).starMPinv M),
    norm_sq_eq_sum_frontalSlice (((A.transpose.starM A M).starMPinv M).mode3Prod M), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ l : n₃, ‖(((A.transpose.starM A M).starMPinv M).mode3Prod M).frontalSlice l‖ ^ 2
      ≤ ∑ _ : n₃, (Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [frontalSlice_mode3Prod_starMPinv _ hMdet l, frontalSlice_mode3Prod_starM _ _ hMdet,
          ← transpose_mode3Prod, frontalSlice_transpose]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_pinv_transpose_mul_self_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le
            hMdet hbound l) 2
    _ = ((Fintype.card n₃ * min n₁ n₂ : ℕ) : ℝ) * (C ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, mul_assoc]

/-- Sharp operator-norm action bound: on `M ∈ Matrix.orthogonalGroup n₃ ℝ`, if
`(A.starMPinv M).starMOpNorm M ≤ C`, then `‖(A.starMPinv M).starM B M‖ ≤ C * ‖B‖`. -/
theorem norm_starMPinv_starM_le_of_starMOpNorm_starMPinv_le [Fintype p]
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} (B : TubalArray (Fin n₁) p n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} {C : ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖(A.starMPinv M).starM B M‖ ≤ C * ‖B‖ :=
  (norm_starM_le_starMOpNorm_mul_norm (A.starMPinv M) B hM).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg B))

/-- Dimension-scaled Frobenius corollary: on `M ∈ Matrix.orthogonalGroup n₃ ℝ`, if
`(A.starMPinv M).starMOpNorm M ≤ C`, then
`‖(A.starMPinv M).starM B M‖ ≤ √(min n₁ n₂) * C * ‖B‖`. -/
theorem norm_starMPinv_starM_le_sqrt_mul_of_starMOpNorm_starMPinv_le [Fintype p]
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} (B : TubalArray (Fin n₁) p n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} {C : ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖(A.starMPinv M).starM B M‖ ≤ Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C * ‖B‖ := by
  have hC : 0 ≤ C := starMOpNorm_nonneg.trans hbound
  by_cases h0 : 0 < min n₁ n₂
  · have h1 : (1 : ℝ) ≤ Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h0)
    have hmulC : C ≤ Real.sqrt ((min n₁ n₂ : ℕ) : ℝ) * C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hC
    exact (norm_starMPinv_starM_le_of_starMOpNorm_starMPinv_le B hM hbound).trans
      (mul_le_mul_of_nonneg_right hmulC (norm_nonneg B))
  · have hzero : (A.starMPinv M).starM B M = 0 := by
      have hmn : n₁ = 0 ∨ n₂ = 0 := by omega
      ext i j l; rcases hmn with rfl | rfl
      · rw [starM_def, mode3Prod_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [facewiseProd_apply]; simp
      · exact Fin.elim0 i
    rw [hzero, norm_zero]; positivity
end StarMOpNormFin
end StarMOpNorm

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Separation Witnesses -/

noncomputable section Witnesses

private lemma isUnit_det_one_fin_two : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp

/-- Positive witness: a rank-deficient `2 × 2 × 2` real tensor whose `starMPinv` satisfies
`IsStarMMoorePenroseInverse` while `A` is not `⋆_1`-invertible. -/
theorem exists_isStarMMoorePenroseInverse_not_isStarMInvertible_fin_two :
    ∃ (A G : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ),
      A.IsStarMMoorePenroseInverse G 1 ∧ ¬ A.IsStarMInvertible 1 := by
  let A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ := fDiagonal fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨A, A.starMPinv 1, isStarMMoorePenroseInverse_starMPinv A isUnit_det_one_fin_two,
    fun hinv ↦ ?_⟩
  have hdet := (isStarMInvertible_iff_isUnit_det isUnit_det_one_fin_two).mp hinv 0
  rw [mode3Prod_one, frontalSlice_fDiagonal, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  simp at hdet

/-- Negative witness: `0` is not a `⋆_1`-Moore–Penrose inverse of `idTensor 1` on `Fin 2`. -/
theorem exists_not_isStarMMoorePenroseInverse_fin_two :
    ∃ (A G : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ), ¬ A.IsStarMMoorePenroseInverse G 1 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨idTensor I₂, 0, fun h ↦ ?_⟩
  have h1 := h.1; rw [starM_zero, zero_starM] at h1
  have hslice := congrArg (fun X : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ ↦
    (X.mode3Prod I₂).frontalSlice 0 0 0) h1.symm
  rw [frontalSlice_mode3Prod_idTensor (m := Fin 2) isUnit_det_one_fin_two, zero_mode3Prod,
    frontalSlice_zero] at hslice
  simp at hslice

end Witnesses

end TubalTensor.TubalArray
