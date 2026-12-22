module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import PaperLib.NumericalAnalysis.SaddlePoint.SchurProjection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Constraint Preconditioners for Symmetric Saddle-Point Systems

Domain-agnostic algebraic and spectral theory for classical constraint preconditioners
(`Matrix.constraintPrecond`, Keller--Gould--Wathen 2000) on $2 \times 2$ block saddle-point
matrices under standard Lean axioms:

1. **Block structure and factored inverse**: definition of
   `Matrix.constraintPrecond E A = fromBlocks E Aᵀ A 0`, symmetry, explicit block LDU-based inverse
   when `E` and `A * E⁻¹ * Aᵀ` are units, and unit-eigenvalue action on constraint vectors `(0; y)`.
2. **Exact characteristic polynomial factorization and nullspace eigenproblem**: over any field
   `K`, for invertible `constraintPrecond E A`, full-row-rank `A`, and any full-column-rank basis
   matrix `Z` for `ker A`, `(constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0`
   has characteristic polynomial
   $(X - 1)^{2 |m|} \chi((Z^{\top} E Z)^{-1}(Z^{\top} G Z))(X)$, algebraic multiplicity at `1` at
   least `2 * Fintype.card m`, and non-unit eigenvalues characterized by the reduced generalized
   eigenproblem `(Zᵀ * G * Z) *ᵥ w = μ • ((Zᵀ * E * Z) *ᵥ w)`.
3. **Concrete `[Nontrivial]` witnesses**: `Fin 2` / `Fin 1` witnesses exhibiting both exact
   multiplicity `2` (when `E ≠ H`) and full multiplicity `3` (when `E = H`).

## Main declarations

- `Matrix.constraintPrecond`, `Matrix.constraintPrecond_def`,
  `Matrix.constraintPrecond_toBlocks₁₁`, `Matrix.constraintPrecond_toBlocks₁₂`,
  `Matrix.constraintPrecond_toBlocks₂₁`, `Matrix.constraintPrecond_toBlocks₂₂`,
  `Matrix.constraintPrecond_mulVec_sumElim`, `Matrix.isSymm_constraintPrecond`.
- `Matrix.constraintPrecond_inv_eq_factor`, `Matrix.constraintPrecond_inv_mul_mulVec_zero_left`,
  `Matrix.charpoly_constraintPrecond_inv_mul_eq`,
  `Matrix.two_mul_card_le_rootMultiplicity_charpoly_one_constraintPrecond`,
  `Matrix.constraintPrecond_inv_mul_mulVec_eq_smul_iff`,
  `Matrix.constraintPrecond_nonunit_eigenpair_iff_nullspace_genEigenpair`.
- `Matrix.exists_constraintPrecond_fin_two_witness`,
  `Matrix.exists_constraintPrecond_exact_hessian_witness`.

## References

* Samah Karim, Edgar Solomonik, *Efficient Preconditioners for Interior Point Methods via a New
  Schur Complement-Based Strategy*, arXiv:2104.12916 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

private lemma isUnit_mul_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma isUnit_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

/-! ### 1. Constraint Preconditioner Definition & Basic Algebra -/

section ConstraintPrecondBasic
variable {n m R : Type*}

/-- Classical constraint preconditioner `fromBlocks E Aᵀ A 0`. -/
def constraintPrecond [Zero R] (E : Matrix n n R) (A : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R := fromBlocks E Aᵀ A 0

/-- Definitional unfolding of `Matrix.constraintPrecond`. -/
theorem constraintPrecond_def [Zero R] (E : Matrix n n R) (A : Matrix m n R) :
    constraintPrecond E A = fromBlocks E Aᵀ A 0 := by rfl

@[simp, grind =] theorem constraintPrecond_toBlocks₁₁ [Zero R] (E : Matrix n n R)
    (A : Matrix m n R) : (constraintPrecond E A).toBlocks₁₁ = E := by rfl

@[simp, grind =] theorem constraintPrecond_toBlocks₁₂ [Zero R] (E : Matrix n n R)
    (A : Matrix m n R) : (constraintPrecond E A).toBlocks₁₂ = Aᵀ := by rfl

@[simp, grind =] theorem constraintPrecond_toBlocks₂₁ [Zero R] (E : Matrix n n R)
    (A : Matrix m n R) : (constraintPrecond E A).toBlocks₂₁ = A := by rfl

@[simp, grind =] theorem constraintPrecond_toBlocks₂₂ [Zero R] (E : Matrix n n R)
    (A : Matrix m n R) : (constraintPrecond E A).toBlocks₂₂ = 0 := by rfl

/-- Block matrix-vector evaluation of `constraintPrecond E A`. -/
@[simp, grind =]
theorem constraintPrecond_mulVec_sumElim [Fintype n] [Fintype m] [Semiring R]
    (E : Matrix n n R) (A : Matrix m n R) (x : n → R) (y : m → R) :
    constraintPrecond E A *ᵥ Sum.elim x y = Sum.elim (E *ᵥ x + Aᵀ *ᵥ y) (A *ᵥ x) := by
  rw [constraintPrecond_def, fromBlocks_mulVec, zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- If `E` is symmetric, then `constraintPrecond E A` is symmetric. -/
theorem isSymm_constraintPrecond [Zero R] {E : Matrix n n R} (hE : E.IsSymm)
    (A : Matrix m n R) : (constraintPrecond E A).IsSymm := by
  rw [Matrix.IsSymm, constraintPrecond_def, fromBlocks_transpose, transpose_transpose,
    transpose_zero, hE.eq]

/-- Factored inverse of `constraintPrecond E A` when `E` and `A * E⁻¹ * Aᵀ` are invertible. -/
theorem constraintPrecond_inv_eq_factor [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing R] {E : Matrix n n R} {A : Matrix m n R}
    (hE : IsUnit E) (hS : IsUnit (A * E⁻¹ * Aᵀ)) :
    (constraintPrecond E A)⁻¹ = fromBlocks 1 (-(E⁻¹ * Aᵀ)) 0 1 *
      fromBlocks E⁻¹ 0 0 (-(A * E⁻¹ * Aᵀ)⁻¹) * fromBlocks 1 0 (-(A * E⁻¹)) 1 :=
  fromBlocks_zero₂₂_inv_eq_factor hE hS

/-- Every vector `(0; y)` is a `1`-eigenvector of
`(constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0`. -/
theorem constraintPrecond_inv_mul_mulVec_zero_left [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R] {G E : Matrix n n R} {A : Matrix m n R}
    (hP : IsUnit (constraintPrecond E A)) (y : m → R) :
    ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ Sum.elim (0 : n → R) y =
      Sum.elim (0 : n → R) y := by
  have heq : fromBlocks G Aᵀ A 0 *ᵥ Sum.elim (0 : n → R) y =
      constraintPrecond E A *ᵥ Sum.elim (0 : n → R) y := by
    rw [constraintPrecond_mulVec_sumElim, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, zero_add, add_zero]
  rw [← mulVec_mulVec, heq, mulVec_mulVec, isUnit_inv_mul hP, one_mulVec]

end ConstraintPrecondBasic

/-! ### 2. Keller--Gould--Wathen Spectral Characterization -/

section ConstraintPrecondSpectrum
variable {K n m k : Type*} [Field K] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [Fintype m] [DecidableEq n] in
private lemma exists_right_inv_of_hasFullRowRank {A : Matrix m n K} (hA : A.HasFullRowRank) :
    ∃ R : Matrix n m K, A * R = 1 := by
  choose r hr using fun j : m ↦ hA.surjective_mulVec (Pi.single j 1)
  refine ⟨Matrix.of fun i j ↦ r j i, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
    congrFun (hr j) i

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
private lemma mul_nullspace_eq_zero [Fintype k] {A : Matrix m n K} {Z : Matrix n k K}
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) : A * Z = 0 := by
  classical
  ext i j
  have hj : Z.mulVecLin (Pi.single j 1) ∈ LinearMap.ker A.mulVecLin := by
    rw [← hZ_range]; exact ⟨Pi.single j 1, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_single_one] at hj
  exact congrFun hj i

private lemma transpose_mulVec_injective_of_isUnit_constraintPrecond {E : Matrix n n K}
    {A : Matrix m n K} (hP : IsUnit (constraintPrecond E A)) : Function.Injective Aᵀ.mulVec := by
  intro y₁ y₂ hy
  have h0 : constraintPrecond E A *ᵥ Sum.elim (0 : n → K) (y₁ - y₂) = 0 := by
    rw [constraintPrecond_mulVec_sumElim, mulVec_zero, mulVec_zero, zero_add, mulVec_sub, hy,
      sub_self]
    ext (i | j) <;> rfl
  have hmul := congrArg ((constraintPrecond E A)⁻¹ *ᵥ ·) h0
  rw [mulVec_mulVec, isUnit_inv_mul hP, one_mulVec, mulVec_zero] at hmul
  ext j; exact sub_eq_zero.mp (congrFun hmul (Sum.inr j))

private lemma range_transpose_eq_ker_transpose_nullspace [Fintype k]
    {E : Matrix n n K} {A : Matrix m n K} {Z : Matrix n k K}
    (hP : IsUnit (constraintPrecond E A)) (hZ_inj : Function.Injective Z.mulVec)
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) :
    LinearMap.range Aᵀ.mulVecLin = LinearMap.ker Zᵀ.mulVecLin := by
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.ker Zᵀ.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
      mul_nullspace_eq_zero hZ_range, transpose_zero, zero_mulVec]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hAT : Aᵀ.rank = Fintype.card m :=
    (rank_eq_card_iff_mulVec_injective Aᵀ).mpr
      (transpose_mulVec_injective_of_isUnit_constraintPrecond hP)
  have hA : A.rank = Fintype.card m := by rw [← rank_transpose, hAT]
  have hZ : Z.rank = Fintype.card k := (rank_eq_card_iff_mulVec_injective Z).mpr hZ_inj
  have hZT : Zᵀ.rank = Fintype.card k := by rw [rank_transpose, hZ]
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrn_ZT := LinearMap.finrank_range_add_finrank_ker Zᵀ.mulVecLin
  rw [← hZ_range, finrank_range_mulVecLin, finrank_range_mulVecLin] at hrn_A
  rw [finrank_range_mulVecLin] at hrn_ZT
  rw [finrank_range_mulVecLin]; omega

omit [DecidableEq n] in
private lemma fromCols_rightInv_nullspace_bijective [Fintype k] {A : Matrix m n K}
    {R : Matrix n m K} {Z : Matrix n k K} (hAR : A * R = 1) (hZ_inj : Function.Injective Z.mulVec)
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) :
    Function.Bijective (fromCols R Z).mulVecLin := by
  have hAZ := mul_nullspace_eq_zero hZ_range
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun v ↦ ?_⟩
  · have hsub : fromCols R Z *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hv
    set u := (v₁ - v₂) ∘ Sum.inl; set w := (v₁ - v₂) ∘ Sum.inr
    have hdec : v₁ - v₂ = Sum.elim u w := (Sum.elim_comp_inl_inr _).symm
    rw [hdec, fromCols_mulVec_sumElim] at hsub
    have hu : u = 0 := by
      have hAm := congrArg (A *ᵥ ·) hsub
      rwa [mulVec_add, mulVec_mulVec, mulVec_mulVec, hAR, hAZ, one_mulVec, zero_mulVec,
        add_zero, mulVec_zero] at hAm
    rw [hu, mulVec_zero, zero_add] at hsub
    have hw : w = 0 := hZ_inj (by simpa only [mulVec_zero] using hsub)
    exact sub_eq_zero.mp (by rw [hdec, hu, hw]; ext (i | j) <;> rfl)
  · have hker : v - R *ᵥ (A *ᵥ v) ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hAR, one_mulVec, sub_self]
    obtain ⟨w, hw⟩ := hZ_range.symm ▸ hker
    refine ⟨Sum.elim (A *ᵥ v) w, ?_⟩
    change fromCols R Z *ᵥ Sum.elim (A *ᵥ v) w = v
    rw [fromCols_mulVec_sumElim]; change R *ᵥ (A *ᵥ v) + Z *ᵥ w = v
    change Z *ᵥ w = v - R *ᵥ (A *ᵥ v) at hw; rw [hw, add_sub_cancel]

omit [DecidableEq n] in
private lemma congr_fromBlocks_fromCols (X : Matrix n n K)
    {A : Matrix m n K} {R : Matrix n m K} {Z : Matrix n k K} (hAR : A * R = 1) (hAZ : A * Z = 0) :
    let S : Matrix (n ⊕ m) ((m ⊕ k) ⊕ m) K := fromBlocks (fromCols R Z) 0 0 1
    Sᵀ * fromBlocks X Aᵀ A 0 * S =
      fromBlocks3 (Rᵀ * X * R) (Rᵀ * X * Z) 1 (Zᵀ * X * R) (Zᵀ * X * Z) 0 1 0 0 := by
  classical
  intro S
  have hAQ : A * fromCols R Z = fromCols 1 0 := by
    ext i (j | j)
    · simpa [fromCols, Matrix.mul_apply] using congrFun (congrFun hAR i) j
    · simpa [fromCols, Matrix.mul_apply] using congrFun (congrFun hAZ i) j
  have hQTAT : (fromCols R Z)ᵀ * Aᵀ = fromRows 1 0 := by
    rw [← transpose_mul, hAQ]; ext (i | i) j <;> simp [Matrix.one_apply, eq_comm]
  have hX11 : (fromCols R Z)ᵀ * X * fromCols R Z =
      fromBlocks (Rᵀ * X * R) (Rᵀ * X * Z) (Zᵀ * X * R) (Zᵀ * X * Z) := by
    ext (i | i) (j | j) <;>
      simp [fromCols, Matrix.mul_apply, transpose_apply, fromBlocks, Function.swap]
  dsimp only [S]
  rw [fromBlocks_transpose, transpose_zero, transpose_zero, transpose_one,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [hX11, hQTAT, hAQ, fromBlocks3_def]

/-- **Keller--Gould--Wathen (2000) exact characteristic polynomial factorization**: over any field
`K`, for invertible `constraintPrecond E A` with `A.HasFullRowRank` and any full-column-rank
nullspace basis matrix `Z` for `ker A`,
`((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0).charpoly =
  (X - 1) ^ (2 * |m|) * ((Zᵀ * E * Z)⁻¹ * (Zᵀ * G * Z)).charpoly`. -/
theorem charpoly_constraintPrecond_inv_mul_eq [Fintype k] [DecidableEq k]
    {G E : Matrix n n K} {A : Matrix m n K} {Z : Matrix n k K}
    (hP : IsUnit (constraintPrecond E A)) (hA : A.HasFullRowRank)
    (hZ_inj : Function.Injective Z.mulVec)
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) :
    ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0).charpoly =
      (X - 1) ^ (2 * Fintype.card m) * ((Zᵀ * E * Z)⁻¹ * (Zᵀ * G * Z)).charpoly := by
  obtain ⟨R, hAR⟩ := exists_right_inv_of_hasFullRowRank hA
  have hAZ := mul_nullspace_eq_zero hZ_range
  have hQ_bij := fromCols_rightInv_nullspace_bijective hAR hZ_inj hZ_range
  let S : Matrix (n ⊕ m) ((m ⊕ k) ⊕ m) K := fromBlocks (fromCols R Z) 0 0 1
  have hS_bij : Function.Bijective S.mulVecLin := by
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun v ↦ ?_⟩
    · have hsub : S *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hv
      have h1 : (v₁ - v₂) ∘ Sum.inl = 0 := hQ_bij.1 <| by
        ext i; simpa [S, fromBlocks_mulVec] using congrFun hsub (Sum.inl i)
      have h2 : (v₁ - v₂) ∘ Sum.inr = 0 := by
        ext j; simpa [S, fromBlocks_mulVec] using congrFun hsub (Sum.inr j)
      exact sub_eq_zero.mp (by ext (i | j); exacts [congrFun h1 i, congrFun h2 j])
    · obtain ⟨u, hu⟩ := hQ_bij.2 (v ∘ Sum.inl)
      refine ⟨Sum.elim u (v ∘ Sum.inr), ?_⟩
      change S *ᵥ Sum.elim u (v ∘ Sum.inr) = v
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, one_mulVec]
      ext (i | j); exacts [congrFun hu i, rfl]
  have hST_inj : Function.Injective Sᵀ.mulVec := fun v₁ v₂ hv ↦ sub_eq_zero.mp <| by
    have hsub : Sᵀ *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
    ext idx
    obtain ⟨w, hw⟩ := hS_bij.2 (Pi.single idx 1)
    have hdot : (Pi.single idx (1 : K)) ⬝ᵥ (v₁ - v₂) = 0 := by
      rw [← hw, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
        hsub, zero_dotProduct]
    simpa [single_dotProduct, one_mul] using hdot
  let P' := Sᵀ * constraintPrecond E A * S; let M' := Sᵀ * fromBlocks G Aᵀ A 0 * S
  have hP'_eq := congr_fromBlocks_fromCols E hAR hAZ
  have hM'_eq := congr_fromBlocks_fromCols G hAR hAZ
  have hP'_inj : Function.Injective P'.mulVec := fun v₁ v₂ hv ↦ hS_bij.1 <| by
    have hv1 : constraintPrecond E A *ᵥ (S *ᵥ v₁) = constraintPrecond E A *ᵥ (S *ᵥ v₂) :=
      hST_inj (by simpa only [P', mulVec_mulVec, Matrix.mul_assoc] using hv)
    calc S *ᵥ v₁ = (constraintPrecond E A)⁻¹ *ᵥ (constraintPrecond E A *ᵥ (S *ᵥ v₁)) := by
          rw [mulVec_mulVec, isUnit_inv_mul hP, one_mulVec]
      _ = S *ᵥ v₂ := by rw [hv1, mulVec_mulVec, isUnit_inv_mul hP, one_mulVec]
  have hE22_unit : IsUnit (Zᵀ * E * Z) := by
    rw [← linearIndependent_col_iff_isUnit, ← mulVec_injective_iff]
    intro w₁ w₂ hw
    have hsub : (Zᵀ * E * Z) *ᵥ (w₁ - w₂) = 0 := by rw [mulVec_sub, hw, sub_self]
    have hzero : P' *ᵥ vec3 (0 : m → K) (w₁ - w₂) (-((Rᵀ * E * Z) *ᵥ (w₁ - w₂))) = 0 := by
      change (Sᵀ * fromBlocks E Aᵀ A 0 * S) *ᵥ _ = 0
      rw [hP'_eq, fromBlocks3_mulVec_vec3]; simp [hsub]
    exact sub_eq_zero.mp
      (vec3_eq_zero_iff.mp (hP'_inj (by simpa only [mulVec_zero] using hzero))).2.1
  let E₂₂ := Zᵀ * E * Z
  let T₂₁ := E₂₂⁻¹ * (Zᵀ * G * R - Zᵀ * E * R); let T₂₂ := E₂₂⁻¹ * (Zᵀ * G * Z)
  let T₃₁ := Rᵀ * G * R - Rᵀ * E * R - (Rᵀ * E * Z) * T₂₁
  let T₃₂ := Rᵀ * G * Z - (Rᵀ * E * Z) * T₂₂
  let T : Matrix ((m ⊕ k) ⊕ m) ((m ⊕ k) ⊕ m) K := fromBlocks3 1 0 0 T₂₁ T₂₂ 0 T₃₁ T₃₂ 1
  have hPT : P' * T = M' := by
    change (Sᵀ * fromBlocks E Aᵀ A 0 * S) * T = Sᵀ * fromBlocks G Aᵀ A 0 * S
    rw [hP'_eq, hM'_eq, fromBlocks3_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    rw [fromBlocks3_ext_iff]
    refine ⟨by simp [T₃₁], by simp [T₃₂], rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · dsimp only [T₂₁, E₂₂]
      rw [← Matrix.mul_assoc (Zᵀ * E * Z), isUnit_mul_inv hE22_unit, Matrix.one_mul,
        add_sub_cancel]
    · dsimp only [T₂₂, E₂₂]
      rw [← Matrix.mul_assoc (Zᵀ * E * Z), isUnit_mul_inv hE22_unit, Matrix.one_mul]
  have hST_eq : S * T = ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) * S := by
    have hPS : constraintPrecond E A * (S * T) = fromBlocks G Aᵀ A 0 * S := by
      ext i j
      exact congrFun (hST_inj (show Sᵀ *ᵥ ((constraintPrecond E A * (S * T)).col j) =
          Sᵀ *ᵥ ((fromBlocks G Aᵀ A 0 * S).col j) by
        rw [← mulVec_single_one, ← mulVec_single_one, mulVec_mulVec, mulVec_mulVec]
        simpa only [P', M', Matrix.mul_assoc] using congrArg (· *ᵥ Pi.single j 1) hPT)) i
    calc S * T = ((constraintPrecond E A)⁻¹ * constraintPrecond E A) * (S * T) := by
          rw [isUnit_inv_mul hP, Matrix.one_mul]
      _ = ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) * S := by
          rw [Matrix.mul_assoc, hPS, Matrix.mul_assoc]
  let eS : ((m ⊕ k) ⊕ m → K) ≃ₗ[K] (n ⊕ m → K) := LinearEquiv.ofBijective S.mulVecLin hS_bij
  have hconj : eS.conj T.mulVecLin =
      ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0).mulVecLin :=
    LinearMap.ext fun v ↦ show S *ᵥ (T *ᵥ (eS.symm v)) =
        ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ v by
      rw [mulVec_mulVec, hST_eq, ← mulVec_mulVec]; congr 1; exact eS.apply_symm_apply v
  rw [← charpoly_mulVecLin, ← hconj, eS.charpoly_conj, charpoly_mulVecLin]
  dsimp only [T]
  rw [fromBlocks3_def, fromRows_zero, charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂,
    charpoly_one, mul_right_comm, ← pow_add, ← two_mul]

/-- **Keller--Gould--Wathen algebraic multiplicity bound**: `2 * |m|` bounds below the
multiplicity of eigenvalue `1` in `(constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0`. -/
theorem two_mul_card_le_rootMultiplicity_charpoly_one_constraintPrecond
    {G E : Matrix n n K} {A : Matrix m n K}
    (hP : IsUnit (constraintPrecond E A)) (hA : A.HasFullRowRank) :
    2 * Fintype.card m ≤
      ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0).charpoly.rootMultiplicity 1 := by
  let b := Module.finBasis K (LinearMap.ker A.mulVecLin)
  let Z : Matrix n (Fin (Module.finrank K (LinearMap.ker A.mulVecLin))) K :=
    Matrix.of fun i j ↦ (b j).val i
  have hZ_mul : ∀ w, Z *ᵥ w = ∑ j, w j • (b j).val := fun w ↦ by
    ext i; simp [Z, mulVec, dotProduct, mul_comm]
  have hZ_inj : Function.Injective Z.mulVec := fun w₁ w₂ hw ↦ by
    have hsub : Z *ᵥ (w₁ - w₂) = 0 := by rw [mulVec_sub, hw, sub_self]
    rw [hZ_mul] at hsub
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (w₁ - w₂)
      (Subtype.ext (by simpa using hsub))
    ext j; exact sub_eq_zero.mp (h0 j)
  have hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, mulVecLin_apply]; constructor
    · rintro ⟨w, rfl⟩; rw [hZ_mul]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).property
    · intro hv; refine ⟨b.repr ⟨v, hv⟩, ?_⟩
      rw [hZ_mul]
      have hsum := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hsum
  rw [Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero, map_one,
    charpoly_constraintPrecond_inv_mul_eq (G := G) hP hA hZ_inj hZ_range]
  exact dvd_mul_right _ _

/-- Block-vector characterization of non-unit eigenpairs (`μ ≠ 1`) of
`(constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0`. -/
theorem constraintPrecond_inv_mul_mulVec_eq_smul_iff
    {G E : Matrix n n K} {A : Matrix m n K} (hP : IsUnit (constraintPrecond E A))
    {μ : K} (hμ : μ ≠ 1) (x : n → K) (y : m → K) :
    ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ Sum.elim x y = μ • Sum.elim x y ↔
      A *ᵥ x = 0 ∧ (G - μ • E) *ᵥ x = (μ - 1) • (Aᵀ *ᵥ y) := by
  have hiff : ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ Sum.elim x y =
      μ • Sum.elim x y ↔
      fromBlocks G Aᵀ A 0 *ᵥ Sum.elim x y = μ • (constraintPrecond E A *ᵥ Sum.elim x y) := by
    constructor
    · intro h; have hmul := congrArg (constraintPrecond E A *ᵥ ·) h
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, isUnit_mul_inv hP, Matrix.one_mul,
        mulVec_smul] at hmul
    · intro h; have hmul := congrArg ((constraintPrecond E A)⁻¹ *ᵥ ·) h
      rwa [mulVec_smul, mulVec_mulVec, mulVec_mulVec, isUnit_inv_mul hP, one_mulVec] at hmul
  rw [hiff, constraintPrecond_mulVec_sumElim, fromBlocks_mulVec, zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]; constructor
  · intro h
    have h1 : G *ᵥ x + Aᵀ *ᵥ y = μ • (E *ᵥ x + Aᵀ *ᵥ y) := by
      ext i; simpa using congrFun h (.inl i)
    have h2 : A *ᵥ x = μ • (A *ᵥ x) := by ext j; simpa using congrFun h (.inr j)
    have hAx : A *ᵥ x = 0 :=
      (smul_eq_zero.mp (by rw [sub_smul, one_smul, sub_eq_zero]; exact h2)).resolve_left
        (sub_ne_zero.mpr hμ.symm)
    refine ⟨hAx, ?_⟩
    rw [sub_mulVec, smul_mulVec, sub_smul, one_smul]; rw [smul_add] at h1
    ext i; have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    linear_combination hi
  · rintro ⟨hAx, hrow1⟩; ext (i | j)
    · have hi := congrFun hrow1 i
      simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
        Pi.add_apply] at hi ⊢; linear_combination hi
    · simp [hAx]

/-- **Generalized eigenproblem correspondence on `ker A`**: for `μ ≠ 1` and any full-column-rank
nullspace basis `Z` of `ker A`, `μ` is an eigenvalue of
`(constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0` iff `μ` is a generalized eigenvalue of
`(Zᵀ * G * Z, Zᵀ * E * Z)`. -/
theorem constraintPrecond_nonunit_eigenpair_iff_nullspace_genEigenpair [Fintype k]
    {G E : Matrix n n K} {A : Matrix m n K} {Z : Matrix n k K}
    (hP : IsUnit (constraintPrecond E A)) (hZ_inj : Function.Injective Z.mulVec)
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) {μ : K} (hμ : μ ≠ 1) :
    (∃ v : n ⊕ m → K, v ≠ 0 ∧ ((constraintPrecond E A)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ v = μ • v) ↔
      ∃ w : k → K, w ≠ 0 ∧ (Zᵀ * G * Z) *ᵥ w = μ • ((Zᵀ * E * Z) *ᵥ w) := by
  have hker_eq := range_transpose_eq_ker_transpose_nullspace hP hZ_inj hZ_range
  constructor
  · rintro ⟨v, hv0, heig⟩
    set x := v ∘ Sum.inl; set y := v ∘ Sum.inr
    have hv_eq : v = Sum.elim x y := (Sum.elim_comp_inl_inr v).symm
    rw [hv_eq, constraintPrecond_inv_mul_mulVec_eq_smul_iff hP hμ] at heig
    obtain ⟨hAx, hrow1⟩ := heig
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      rw [hx0, mulVec_zero] at hrow1
      have hy0 : y = 0 := transpose_mulVec_injective_of_isUnit_constraintPrecond hP <| by
        simpa only [mulVec_zero] using
          (smul_eq_zero.mp hrow1.symm).resolve_left (sub_ne_zero.mpr hμ)
      exact hv0 (by rw [hv_eq, hx0, hy0]; ext (i | j) <;> rfl)
    obtain ⟨w, hw⟩ : x ∈ LinearMap.range Z.mulVecLin := by
      rw [hZ_range, LinearMap.mem_ker, mulVecLin_apply]; exact hAx
    refine ⟨w, fun hw0 ↦ hx_ne (by rw [← hw, hw0, map_zero]), ?_⟩
    have hZT_ATy : Zᵀ *ᵥ (Aᵀ *ᵥ y) = 0 := show Aᵀ *ᵥ y ∈ LinearMap.ker Zᵀ.mulVecLin from
      hker_eq ▸ ⟨y, rfl⟩
    have hmul := congrArg (Zᵀ *ᵥ ·) hrow1
    rw [mulVec_smul, hZT_ATy, smul_zero, ← hw, mulVecLin_apply, sub_mulVec, smul_mulVec,
      mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at hmul
    simpa only [Matrix.mul_assoc] using sub_eq_zero.mp hmul
  · rintro ⟨w, hw_ne, hgen⟩
    let x := Z *ᵥ w
    have hx_ne : x ≠ 0 := fun hx0 ↦ hw_ne (hZ_inj (by simpa only [mulVec_zero] using hx0))
    have hAx : A *ᵥ x = 0 := show x ∈ LinearMap.ker A.mulVecLin from hZ_range ▸ ⟨w, rfl⟩
    have hZT : Zᵀ *ᵥ ((G - μ • E) *ᵥ x) = 0 := by
      rw [sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, sub_eq_zero]
      simpa only [x, mulVec_mulVec, Matrix.mul_assoc] using hgen
    obtain ⟨y₀, hy₀⟩ : (G - μ • E) *ᵥ x ∈ LinearMap.range Aᵀ.mulVecLin := by
      rw [hker_eq, LinearMap.mem_ker, mulVecLin_apply]; exact hZT
    refine ⟨Sum.elim x ((μ - 1)⁻¹ • y₀),
      fun h0 ↦ hx_ne (by ext i; exact congrFun h0 (Sum.inl i)), ?_⟩
    rw [constraintPrecond_inv_mul_mulVec_eq_smul_iff hP hμ]
    refine ⟨hAx, ?_⟩
    rw [mulVec_smul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hμ), one_smul]; exact hy₀.symm

end ConstraintPrecondSpectrum

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` / `Fin 1` with `H = 1`, `E = diag(1, 2)`, and
`A = [1, 0]`: `constraintPrecond E A` is invertible, eigenvalue `1` has exact algebraic
multiplicity `2`, and the remaining nullspace eigenvalue is `1 / 2`. -/
theorem exists_constraintPrecond_fin_two_witness :
    ∃ (H E : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ IsUnit (constraintPrecond E A) ∧
      ((constraintPrecond E A)⁻¹ * fromBlocks H Aᵀ A 0).charpoly.rootMultiplicity 1 = 2 ∧
      ∃ v : Fin 2 ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        ((constraintPrecond E A)⁻¹ * fromBlocks H Aᵀ A 0) *ᵥ v = (1 / 2 : ℝ) • v := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hH : H.PosDef := PosDef.one
  have hA : A.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hE : E.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP_unit : IsUnit (constraintPrecond E A) := by
    have hEinv : E⁻¹ = diagonal ![1, 1 / 2] := Matrix.inv_eq_left_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
    have hS : A * E⁻¹ * Aᵀ = 1 := by
      rw [hEinv]; ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
    rw [constraintPrecond_def, fromBlocks_zero₂₂_eq_ldu A hE.isUnit, hS]
    have hneg1 : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      (isUnit_one (M := Matrix (Fin 1) (Fin 1) ℝ)).neg
    exact ((isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩).mul
      (isUnit_fromBlocks_zero₁₂.mpr ⟨hE.isUnit, hneg1⟩)).mul
      (isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩)
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hZ_inj : Function.Injective Z.mulVec := fun w₁ w₂ hw ↦ by
    ext i; fin_cases i; simpa [Z, mulVec, dotProduct] using congrFun hw 1
  have hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]; constructor
    · rintro ⟨w, rfl⟩; ext i; fin_cases i; simp [A, Z, mulVec, dotProduct]
    · intro hv; have hv0 : v 0 = 0 := by simpa [A, mulVec, dotProduct] using congrFun hv 0
      refine ⟨fun _ ↦ v 1, ?_⟩; ext i; fin_cases i <;> simp [Z, mulVec, dotProduct, hv0]
  have hZEZ : Zᵀ * E * Z = diagonal ![2] := by
    ext i j; fin_cases i; fin_cases j; simp [Z, E, Matrix.mul_apply]
  have hZGZ : Zᵀ * H * Z = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Z, H, Matrix.mul_apply]
  have hmult_cp : ((constraintPrecond E A)⁻¹ * fromBlocks H Aᵀ A 0).charpoly.rootMultiplicity 1 =
      2 := by
    have hfac := charpoly_constraintPrecond_inv_mul_eq (G := H) hP_unit hA hZ_inj hZ_range
    have hZEZ_inv : (Zᵀ * E * Z)⁻¹ = diagonal ![1 / 2] := by
      rw [hZEZ]; exact Matrix.inv_eq_left_inv <| by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [hZEZ_inv, hZGZ, Matrix.mul_one, charpoly_diagonal] at hfac
    have hchar : ((constraintPrecond E A)⁻¹ * fromBlocks H Aᵀ A 0).charpoly =
        (X - C (1 : ℝ)) ^ 2 * (X - C (1 / 2 : ℝ)) := by simpa using hfac
    rw [hchar, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℝ)))
        (X_sub_C_ne_zero (1 / 2 : ℝ))),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_X_sub_C]; norm_num
  have heig : ∃ v : Fin 2 ⊕ Fin 1 → ℝ, v ≠ 0 ∧
      ((constraintPrecond E A)⁻¹ * fromBlocks H Aᵀ A 0) *ᵥ v = (1 / 2 : ℝ) • v := by
    rw [constraintPrecond_nonunit_eigenpair_iff_nullspace_genEigenpair hP_unit hZ_inj hZ_range
      (by norm_num)]
    refine ⟨![1], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
    rw [hZGZ, hZEZ, one_mulVec]
    ext i; fin_cases i; simp [mulVec, dotProduct]
  exact ⟨H, E, A, hH, hA, hP_unit, hmult_cp, heig⟩

/-- Sharpness witness on `Fin 2` / `Fin 1`: when `E = H`, the lower bound `2 * |m| = 2` is strict
because `(constraintPrecond H A)⁻¹ * fromBlocks H Aᵀ A 0 = 1` has algebraic multiplicity `3` at
eigenvalue `1`. -/
theorem exists_constraintPrecond_exact_hessian_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ IsUnit (constraintPrecond H A) ∧
      ((constraintPrecond H A)⁻¹ * fromBlocks H Aᵀ A 0).charpoly.rootMultiplicity 1 = 3 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hH : H.PosDef := PosDef.one
  have hA : A.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hP_unit : IsUnit (constraintPrecond H A) := by
    have hS : A * H⁻¹ * Aᵀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [A, H, Matrix.mul_apply]
    rw [constraintPrecond_def, fromBlocks_zero₂₂_eq_ldu A hH.isUnit, hS]
    have hneg1 : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      (isUnit_one (M := Matrix (Fin 1) (Fin 1) ℝ)).neg
    exact ((isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩).mul
      (isUnit_fromBlocks_zero₁₂.mpr ⟨hH.isUnit, hneg1⟩)).mul
      (isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩)
  have hprod : (constraintPrecond H A)⁻¹ * fromBlocks H Aᵀ A 0 = 1 :=
    isUnit_inv_mul hP_unit
  refine ⟨H, A, hH, hA, hP_unit, ?_⟩
  rw [hprod, charpoly_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    show (X - 1 : ℝ[X]) = X - C (1 : ℝ) by simp, rootMultiplicity_X_sub_C_pow]

end Witnesses

end Matrix
