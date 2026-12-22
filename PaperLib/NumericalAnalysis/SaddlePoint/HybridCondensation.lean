module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import PaperLib.NumericalAnalysis.FiniteElement.DualPrimal

/-!
# Constrained Static Condensation and Hybridized Saddle-Point Systems

Finite-dimensional block-matrix, spectral, domain-decomposition, and assembly-equivalence theory
for $3 \times 3$ hybridized saddle-point linear systems arising in hybridized mixed finite element
and discontinuous Galerkin discretizations:

1. **Hybridized operators and recovery maps**: `Matrix.hybridSaddleMatrix`,
   `Matrix.constrainedLocalInv`, `Matrix.hybridMultiplierSchur`, `Matrix.hybridMultiplierRhs`,
   `Matrix.hybridPressureRecovery`, `Matrix.hybridVelocityRecovery`, symmetry, annihilation
   `E * C = 0`, generalized-inverse identity `C * M * C = C`, and $3 \times 3$ block LDU
   factorization.
2. **Real spectral & SPD characterizations**: positive semidefiniteness of `constrainedLocalInv`
   and `hybridMultiplierSchur`, `ker(constrainedLocalInv M E) = range(Eᵀ)`, and equivalence of
   `(hybridMultiplierSchur M E N).PosDef` with `(fromRows (-E) Nᵀ).HasFullRowRank`.
3. **Static condensation & unique solvability**: equivalence between the $3 \times 3$ hybridized
   system and skeletal Schur condensation with local recovery, plus invertibility and `∃!`
   solvability.
4. **Block-diagonal subdomain decoupling (`Matrix.blockDiagonal'`)**: preservation of full row
   rank, block-diagonal commutation for `schurComplement1` and `constrainedLocalInv`, parallel sum
   assembly of `hybridMultiplierSchur`, and subdomain-local recovery formulas.
5. **Unbroken-vs-hybridized assembly equivalence**: `(Rᵀ * M * R).PosDef`, Euclidean duality
   `ker(Nᵀ) = range(R) ⟹ ker(Rᵀ) = range(N)`, `(E * R).HasFullRowRank`, and exact solution
   identification with the unbroken $2 \times 2$ mixed system.
6. **Finite-dimensional witnesses**: paired `Fin 2` / `Fin 1` positive-definite and sharpness
   witnesses for `hybridMultiplierSchur`.

## Main declarations

- Operators & recovery: `Matrix.hybridSaddleMatrix`, `Matrix.constrainedLocalInv`,
  `Matrix.hybridMultiplierSchur`, `Matrix.hybridMultiplierRhs`, `Matrix.hybridPressureRecovery`,
  `Matrix.hybridVelocityRecovery`, `Matrix.hybridVelocityRecovery_eq_of_hybridPressureRecovery`.
- Ring identities & block LDU: `Matrix.isSymm_hybridSaddleMatrix`,
  `Matrix.isSymm_constrainedLocalInv`, `Matrix.isSymm_hybridMultiplierSchur`,
  `Matrix.hybridSaddleMatrix_eq_ldu`, `Matrix.det_hybridSaddleMatrix`,
  `Matrix.isUnit_hybridSaddleMatrix_iff`.
- Real spectral & SPD criteria: `Matrix.mul_constrainedLocalInv_eq_zero`,
  `Matrix.constrainedLocalInv_mul_transpose_eq_zero`, `Matrix.constrainedLocalInv_mul_self`,
  `Matrix.posSemidef_constrainedLocalInv`, `Matrix.constrainedLocalInv_mulVec_eq_zero_iff`,
  `Matrix.posSemidef_hybridMultiplierSchur`, `Matrix.posDef_hybridMultiplierSchur_iff_forall`,
  `Matrix.posDef_hybridMultiplierSchur_iff_hasFullRowRank`,
  `Matrix.posDef_hybridMultiplierSchur_iff_fromRows_hasFullRowRank`,
  `Matrix.isUnit_hybridMultiplierSchur`.
- Condensation & solvability: `Matrix.mulVec_hybridVelocityRecovery_of_hybridPressureRecovery`,
  `Matrix.hybridSaddleMatrix_mulVec_eq_iff_staticCondensation`,
  `Matrix.isUnit_hybridSaddleMatrix_of_posDef`,
  `Matrix.existsUnique_hybridSaddleMatrix_mulVec_of_posDef`.
- Subdomain decoupling: `Matrix.hasFullRowRank_blockDiagonal'_iff`,
  `Matrix.hasFullRowRank_blockDiagonal'`, `Matrix.schurComplement1_blockDiagonal'`,
  `Matrix.constrainedLocalInv_blockDiagonal'`, `Matrix.hybridMultiplierSchur_blockDiagonal'`,
  `Matrix.hybridPressureRecovery_blockDiagonal'_apply`,
  `Matrix.hybridVelocityRecovery_blockDiagonal'_apply`.
- Unbroken assembly: `Matrix.PosDef.transpose_mul_mul_same`,
  `Matrix.transpose_mul_eq_zero_of_ker_eq_range`,
  `Matrix.exists_mulVec_eq_of_transpose_mulVec_eq_zero`,
  `Matrix.transpose_mulVec_eq_zero_iff_exists_mulVec_eq`,
  `Matrix.hasFullRowRank_mul_of_fromRows_hasFullRowRank`,
  `Matrix.exists_hybridSaddleMatrix_mulVec_of_unbroken`,
  `Matrix.eq_of_hybridSaddleMatrix_mulVec_of_unbroken`,
  `Matrix.exists_hybridSaddleMatrix_mulVec_zero_of_unbroken`,
  `Matrix.eq_of_hybridSaddleMatrix_mulVec_zero_of_unbroken`.
- Witnesses: `Matrix.exists_hybridMultiplierSchur_posDef_witness`,
  `Matrix.exists_hybridMultiplierSchur_posSemidef_not_posDef_witness`.

## References

* V. Jain, A. Palha, M. Gerritsma, *Use of algebraic dual representations in domain
  decomposition methods for Darcy flow in 3D domain*, arXiv:2202.10073 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Hybridized Saddle-Point Matrix, Constrained Local Inverse, and Recovery Maps -/

section HybridSaddleBasic

variable {n m l R : Type*}

/-- Hybridized $3 \times 3$ saddle-point matrix
`[[M, -Eᵀ, N], [-E, 0, 0], [Nᵀ, 0, 0]]` on `(n ⊕ m) ⊕ l`. -/
def hybridSaddleMatrix [Zero R] [Neg R] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 M (-Eᵀ) N (-E) 0 0 Nᵀ 0 0

/-- Definitional unfolding of `Matrix.hybridSaddleMatrix`. -/
theorem hybridSaddleMatrix_def [Zero R] [Neg R] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) :
    hybridSaddleMatrix M E N = fromBlocks3 M (-Eᵀ) N (-E) 0 0 Nᵀ 0 0 := by rfl

@[simp, grind =] theorem hybridSaddleMatrix_apply₁₁ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i j : n) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = M i j := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₁₁]

@[simp, grind =] theorem hybridSaddleMatrix_apply₁₂ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i : n) (j : m) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = -E j i := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₁₂, Matrix.neg_apply, transpose_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₁₃ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i : n) (k : l) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inl i)) (Sum.inr k) = N i k := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₁₃]

@[simp, grind =] theorem hybridSaddleMatrix_apply₂₁ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i : m) (j : n) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = -E i j := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₂₁, Matrix.neg_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₂₂ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i j : m) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = 0 := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₂₂, Matrix.zero_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₂₃ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (i : m) (k : l) :
    hybridSaddleMatrix M E N (Sum.inl (Sum.inr i)) (Sum.inr k) = 0 := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₂₃, Matrix.zero_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₃₁ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (k : l) (j : n) :
    hybridSaddleMatrix M E N (Sum.inr k) (Sum.inl (Sum.inl j)) = N j k := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₃₁, transpose_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₃₂ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (k : l) (j : m) :
    hybridSaddleMatrix M E N (Sum.inr k) (Sum.inl (Sum.inr j)) = 0 := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₃₂, Matrix.zero_apply]

@[simp, grind =] theorem hybridSaddleMatrix_apply₃₃ [Zero R] [Neg R] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (k₁ k₂ : l) :
    hybridSaddleMatrix M E N (Sum.inr k₁) (Sum.inr k₂) = 0 := by
  rw [hybridSaddleMatrix_def, fromBlocks3_apply₃₃, Matrix.zero_apply]

/-- The transpose of `hybridSaddleMatrix M E N` is `hybridSaddleMatrix Mᵀ E N`. -/
theorem hybridSaddleMatrix_transpose [Zero R] [Neg R] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) :
    (hybridSaddleMatrix M E N)ᵀ = hybridSaddleMatrix Mᵀ E N := by
  simp only [hybridSaddleMatrix_def, fromBlocks3_transpose, transpose_zero, transpose_neg,
    transpose_transpose]

/-- If `M` is symmetric, then `hybridSaddleMatrix M E N` is symmetric. -/
theorem isSymm_hybridSaddleMatrix [Zero R] [Neg R] {M : Matrix n n R} (hM : M.IsSymm)
    (E : Matrix m n R) (N : Matrix n l R) : (hybridSaddleMatrix M E N).IsSymm := by
  rw [Matrix.IsSymm, hybridSaddleMatrix_transpose, hM.eq]

/-- Block matrix-vector multiplication for `hybridSaddleMatrix M E N` against `vec3 u p lam`. -/
@[simp, grind =]
theorem hybridSaddleMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l] [Ring R]
    (M : Matrix n n R) (E : Matrix m n R) (N : Matrix n l R)
    (u : n → R) (p : m → R) (lam : l → R) :
    hybridSaddleMatrix M E N *ᵥ vec3 u p lam =
      vec3 (M *ᵥ u - Eᵀ *ᵥ p + N *ᵥ lam) (-(E *ᵥ u)) (Nᵀ *ᵥ u) := by
  rw [hybridSaddleMatrix_def, fromBlocks3_mulVec_vec3]
  simp only [neg_mulVec, zero_mulVec, add_zero, sub_eq_add_neg]

end HybridSaddleBasic

section VelocityRecovery

variable {n m l R : Type*} [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [CommRing R]

/-- Local velocity recovery `M⁻¹ *ᵥ (Eᵀ *ᵥ p - (g + N *ᵥ lam))` from local pressure `p` and
skeletal multiplier `lam`. -/
noncomputable def hybridVelocityRecovery (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (g : n → R) (p : m → R) (lam : l → R) : n → R :=
  M⁻¹ *ᵥ (Eᵀ *ᵥ p - (g + N *ᵥ lam))

/-- Definitional unfolding of `Matrix.hybridVelocityRecovery`. -/
theorem hybridVelocityRecovery_def (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (g : n → R) (p : m → R) (lam : l → R) :
    hybridVelocityRecovery M E N g p lam = M⁻¹ *ᵥ (Eᵀ *ᵥ p - (g + N *ᵥ lam)) := by rfl

end VelocityRecovery

section CondensationOperators

variable {n m l R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- Constrained local inverse `M⁻¹ - M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹` obtained by
eliminating both local primal and local pressure unknowns. -/
noncomputable def constrainedLocalInv (M : Matrix n n R) (E : Matrix m n R) : Matrix n n R :=
  M⁻¹ - M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹

/-- Definitional unfolding of `Matrix.constrainedLocalInv`. -/
theorem constrainedLocalInv_def (M : Matrix n n R) (E : Matrix m n R) :
    constrainedLocalInv M E = M⁻¹ - M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹ := by rfl

/-- Hybridized multiplier Schur complement `Nᵀ * constrainedLocalInv M E * N`. -/
noncomputable def hybridMultiplierSchur (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) : Matrix l l R :=
  Nᵀ * constrainedLocalInv M E * N

/-- Definitional unfolding of `Matrix.hybridMultiplierSchur`. -/
theorem hybridMultiplierSchur_def (M : Matrix n n R) (E : Matrix m n R) (N : Matrix n l R) :
    hybridMultiplierSchur M E N = Nᵀ * constrainedLocalInv M E * N := by rfl

/-- Action of `hybridMultiplierSchur M E N` on a multiplier vector `lam`. -/
theorem hybridMultiplierSchur_mulVec [Fintype l] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (lam : l → R) :
    hybridMultiplierSchur M E N *ᵥ lam = Nᵀ *ᵥ (constrainedLocalInv M E *ᵥ (N *ᵥ lam)) := by
  rw [hybridMultiplierSchur_def, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Quadratic-form reduction `lam ⬝ᵥ (H *ᵥ lam) = (N *ᵥ lam) ⬝ᵥ (C *ᵥ (N *ᵥ lam))` for
`hybridMultiplierSchur`. -/
theorem dotProduct_hybridMultiplierSchur_mulVec [Fintype l] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (lam : l → R) :
    lam ⬝ᵥ (hybridMultiplierSchur M E N *ᵥ lam) =
      (N *ᵥ lam) ⬝ᵥ (constrainedLocalInv M E *ᵥ (N *ᵥ lam)) := by
  rw [hybridMultiplierSchur_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Condensed right-hand side `-h + Nᵀ *ᵥ ((M⁻¹ * Eᵀ * S⁻¹) *ᵥ f - C *ᵥ g)` for the skeletal
multiplier equation. -/
noncomputable def hybridMultiplierRhs (M : Matrix n n R) (E : Matrix m n R) (N : Matrix n l R)
    (g : n → R) (f : m → R) (h : l → R) : l → R :=
  -h + Nᵀ *ᵥ ((M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) *ᵥ f - constrainedLocalInv M E *ᵥ g)

/-- Definitional unfolding of `Matrix.hybridMultiplierRhs`. -/
theorem hybridMultiplierRhs_def (M : Matrix n n R) (E : Matrix m n R) (N : Matrix n l R)
    (g : n → R) (f : m → R) (h : l → R) :
    hybridMultiplierRhs M E N g f h =
      -h + Nᵀ *ᵥ ((M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) *ᵥ f - constrainedLocalInv M E *ᵥ g) := by
  rfl

/-- Local pressure recovery `S⁻¹ *ᵥ (f + (E * M⁻¹) *ᵥ (g + N *ᵥ lam))` from the skeletal
multiplier `lam`. -/
noncomputable def hybridPressureRecovery [Fintype l] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (g : n → R) (f : m → R) (lam : l → R) : m → R :=
  (schurComplement1 M E)⁻¹ *ᵥ (f + (E * M⁻¹) *ᵥ (g + N *ᵥ lam))

/-- Definitional unfolding of `Matrix.hybridPressureRecovery`. -/
theorem hybridPressureRecovery_def [Fintype l] (M : Matrix n n R) (E : Matrix m n R)
    (N : Matrix n l R) (g : n → R) (f : m → R) (lam : l → R) :
    hybridPressureRecovery M E N g f lam =
      (schurComplement1 M E)⁻¹ *ᵥ (f + (E * M⁻¹) *ᵥ (g + N *ᵥ lam)) := by rfl

/-- Substituting `hybridPressureRecovery` into `hybridVelocityRecovery` expresses the recovered
primal vector directly in terms of `(g, f, lam)` and `constrainedLocalInv M E`. -/
theorem hybridVelocityRecovery_eq_of_hybridPressureRecovery [Fintype l] (M : Matrix n n R)
    (E : Matrix m n R) (N : Matrix n l R) (g : n → R) (f : m → R) (lam : l → R) :
    hybridVelocityRecovery M E N g (hybridPressureRecovery M E N g f lam) lam =
      (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) *ᵥ f -
        constrainedLocalInv M E *ᵥ (g + N *ᵥ lam) := by
  set S := schurComplement1 M E
  set w := g + N *ᵥ lam
  rw [hybridVelocityRecovery_def, hybridPressureRecovery_def, constrainedLocalInv_def]
  change M⁻¹ *ᵥ (Eᵀ *ᵥ (S⁻¹ *ᵥ (f + (E * M⁻¹) *ᵥ w)) - w) =
    (M⁻¹ * Eᵀ * S⁻¹) *ᵥ f - (M⁻¹ - M⁻¹ * Eᵀ * S⁻¹ * E * M⁻¹) *ᵥ w
  rw [mulVec_add, mulVec_add, mulVec_sub, mulVec_add, sub_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  abel

/-! ### 2. Ring-Level Symmetry, Annihilation Identities, and Block LDU Factorization -/

/-- If `M` is symmetric, then `constrainedLocalInv M E` is symmetric. -/
theorem isSymm_constrainedLocalInv {M : Matrix n n R} (hM : M.IsSymm) (E : Matrix m n R) :
    (constrainedLocalInv M E).IsSymm := by
  have hS : (schurComplement1 M E)ᵀ = schurComplement1 M E := by
    rw [schurComplement1_def, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hM.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, constrainedLocalInv_def, transpose_sub, transpose_mul, transpose_mul,
    transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_nonsing_inv, hM.eq, hS]
  simp only [Matrix.mul_assoc]

/-- If `M` is symmetric, then `hybridMultiplierSchur M E N` is symmetric. -/
theorem isSymm_hybridMultiplierSchur {M : Matrix n n R} (hM : M.IsSymm) (E : Matrix m n R)
    (N : Matrix n l R) : (hybridMultiplierSchur M E N).IsSymm := by
  rw [Matrix.IsSymm, hybridMultiplierSchur_def, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_constrainedLocalInv hM E).eq, Matrix.mul_assoc]

/-- Left annihilation `E * constrainedLocalInv M E = 0` whenever `schurComplement1 M E` is a
unit. -/
theorem mul_constrainedLocalInv_eq_zero_of_isUnit {M : Matrix n n R} {E : Matrix m n R}
    (hS : IsUnit (schurComplement1 M E)) :
    E * constrainedLocalInv M E = 0 := by
  have hS_mul : schurComplement1 M E * (schurComplement1 M E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement1 M E).isUnit_iff_isUnit_det.mp hS)
  rw [constrainedLocalInv_def, Matrix.mul_sub]
  have hassoc :
      E * (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹) =
        (schurComplement1 M E * (schurComplement1 M E)⁻¹) * (E * M⁻¹) := by
    rw [schurComplement1_def]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hS_mul, Matrix.one_mul, sub_self]

/-- Right annihilation `constrainedLocalInv M E * Eᵀ = 0` whenever `schurComplement1 M E` is a
unit. -/
theorem constrainedLocalInv_mul_transpose_eq_zero_of_isUnit {M : Matrix n n R} {E : Matrix m n R}
    (hS : IsUnit (schurComplement1 M E)) :
    constrainedLocalInv M E * Eᵀ = 0 := by
  have hS_inv : (schurComplement1 M E)⁻¹ * schurComplement1 M E = 1 :=
    Matrix.nonsing_inv_mul _ ((schurComplement1 M E).isUnit_iff_isUnit_det.mp hS)
  rw [constrainedLocalInv_def, Matrix.sub_mul]
  have hassoc :
      M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹ * Eᵀ =
        (M⁻¹ * Eᵀ) * ((schurComplement1 M E)⁻¹ * schurComplement1 M E) := by
    rw [schurComplement1_def]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hS_inv, Matrix.mul_one, sub_self]

/-- Reflexive generalized-inverse identity
`constrainedLocalInv M E * M * constrainedLocalInv M E = constrainedLocalInv M E` when `M` and
`schurComplement1 M E` are units. -/
theorem constrainedLocalInv_mul_self_of_isUnit {M : Matrix n n R} {E : Matrix m n R}
    (hM : IsUnit M) (hS : IsUnit (schurComplement1 M E)) :
    constrainedLocalInv M E * M * constrainedLocalInv M E = constrainedLocalInv M E := by
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  have hCM : constrainedLocalInv M E * M = 1 - M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E := by
    rw [constrainedLocalInv_def, Matrix.sub_mul, Matrix.mul_assoc _ M⁻¹ M, hM_inv, Matrix.mul_one]
  rw [hCM, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) E (constrainedLocalInv M E),
    mul_constrainedLocalInv_eq_zero_of_isUnit hS, Matrix.mul_zero, sub_zero]

/-- Block LDU factorization of `hybridSaddleMatrix M E N` over a commutative ring whenever `M` and
`schurComplement1 M E` are invertible. -/
theorem hybridSaddleMatrix_eq_ldu [Fintype l] [DecidableEq l] {M : Matrix n n R}
    {E : Matrix m n R} (N : Matrix n l R) (hM : IsUnit M)
    (hS : IsUnit (schurComplement1 M E)) :
    hybridSaddleMatrix M E N =
      fromBlocks3 1 0 0 (-E * M⁻¹) 1 0 (Nᵀ * M⁻¹) (-Nᵀ * M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) 1 *
      fromBlocks3 M 0 0 0 (-schurComplement1 M E) 0 0 0 (-hybridMultiplierSchur M E N) *
      fromBlocks3 1 (-M⁻¹ * Eᵀ) (M⁻¹ * N) 0 1 (-(schurComplement1 M E)⁻¹ * E * M⁻¹ * N) 0 0 1 := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  have hS_mul : schurComplement1 M E * (schurComplement1 M E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement1 M E).isUnit_iff_isUnit_det.mp hS)
  have hS_inv : (schurComplement1 M E)⁻¹ * schurComplement1 M E = 1 :=
    Matrix.nonsing_inv_mul _ ((schurComplement1 M E).isUnit_iff_isUnit_det.mp hS)
  rw [hybridSaddleMatrix_def, fromBlocks3_mul, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  rw [fromBlocks3_ext_iff]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, hM_mul, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  · have h22 : E * M⁻¹ * M * (M⁻¹ * Eᵀ) = schurComplement1 M E := by
      rw [Matrix.mul_assoc E M⁻¹ M, hM_inv, Matrix.mul_one, schurComplement1_def, Matrix.mul_assoc]
    rw [h22, add_neg_cancel]
  · have h1 : E * M⁻¹ * M * (M⁻¹ * N) = E * M⁻¹ * N := by
      rw [Matrix.mul_assoc E M⁻¹ M, hM_inv, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : schurComplement1 M E * ((schurComplement1 M E)⁻¹ * E * M⁻¹ * N) = E * M⁻¹ * N := by
      calc schurComplement1 M E * ((schurComplement1 M E)⁻¹ * E * M⁻¹ * N)
          = (schurComplement1 M E * (schurComplement1 M E)⁻¹) * (E * M⁻¹ * N) := by
            simp only [Matrix.mul_assoc]
        _ = E * M⁻¹ * N := by rw [hS_mul, Matrix.one_mul]
    rw [h1, h2, neg_add_cancel]
  · rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  · have h1 : Nᵀ * M⁻¹ * M * (M⁻¹ * Eᵀ) = Nᵀ * M⁻¹ * Eᵀ := by
      rw [Matrix.mul_assoc Nᵀ M⁻¹ M, hM_inv, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : Nᵀ * M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * schurComplement1 M E =
        Nᵀ * M⁻¹ * Eᵀ := by
      rw [Matrix.mul_assoc (Nᵀ * M⁻¹ * Eᵀ), hS_inv, Matrix.mul_one]
    rw [h1, h2, neg_add_cancel]
  · have h1 : Nᵀ * M⁻¹ * M * (M⁻¹ * N) = Nᵀ * M⁻¹ * N := by
      rw [Matrix.mul_assoc Nᵀ M⁻¹ M, hM_inv, Matrix.mul_one, Matrix.mul_assoc]
    have h2 :
        Nᵀ * M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * schurComplement1 M E *
            ((schurComplement1 M E)⁻¹ * E * M⁻¹ * N) =
          Nᵀ * M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹ * N := by
      rw [Matrix.mul_assoc (Nᵀ * M⁻¹ * Eᵀ) (schurComplement1 M E)⁻¹, hS_inv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hybridMultiplierSchur_def, constrainedLocalInv_def, Matrix.mul_sub,
      Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel

/-- Determinant formula for `hybridSaddleMatrix M E N` in terms of `M`, `-schurComplement1 M E`,
and `-hybridMultiplierSchur M E N`. -/
theorem det_hybridSaddleMatrix [Fintype l] [DecidableEq l] {M : Matrix n n R} {E : Matrix m n R}
    (N : Matrix n l R) (hM : IsUnit M) (hS : IsUnit (schurComplement1 M E)) :
    (hybridSaddleMatrix M E N).det =
      M.det * (-schurComplement1 M E).det * (-hybridMultiplierSchur M E N).det := by
  rw [hybridSaddleMatrix_eq_ldu N hM hS, Matrix.det_mul, Matrix.det_mul,
    det_fromBlocks3_lowerTriangular, det_fromBlocks3_diagonal, det_fromBlocks3_upperTriangular,
    Matrix.det_one, Matrix.det_one, Matrix.det_one, one_mul, one_mul, one_mul, mul_one]

/-- When `M` and `schurComplement1 M E` are units, `hybridSaddleMatrix M E N` is a unit if and only
if `hybridMultiplierSchur M E N` is a unit. -/
theorem isUnit_hybridSaddleMatrix_iff [Fintype l] [DecidableEq l] {M : Matrix n n R}
    {E : Matrix m n R} (N : Matrix n l R) (hM : IsUnit M) (hS : IsUnit (schurComplement1 M E)) :
    IsUnit (hybridSaddleMatrix M E N) ↔ IsUnit (hybridMultiplierSchur M E N) := by
  rw [hybridSaddleMatrix_eq_ldu N hM hS]
  have hL : IsUnit (fromBlocks3 (1 : Matrix n n R) 0 0 (-E * M⁻¹) (1 : Matrix m m R) 0
      (Nᵀ * M⁻¹) (-Nᵀ * M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) (1 : Matrix l l R)) :=
    isUnit_fromBlocks3_lowerTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
  have hU : IsUnit (fromBlocks3 (1 : Matrix n n R) (-M⁻¹ * Eᵀ) (M⁻¹ * N) 0 (1 : Matrix m m R)
      (-(schurComplement1 M E)⁻¹ * E * M⁻¹ * N) 0 0 (1 : Matrix l l R)) :=
    isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
  have hnegS : IsUnit (-schurComplement1 M E) := hS.neg
  have hnegH : IsUnit (-hybridMultiplierSchur M E N) ↔ IsUnit (hybridMultiplierSchur M E N) :=
    ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hL, hU, true_and, and_true, isUnit_fromBlocks3_diagonal_iff, hM, hnegS, hnegH]

end CondensationOperators

/-! ### 3. Spectral Properties, Kernel Characterization, and Static Condensation over `ℝ` -/

section RealCondensation

variable {n m l : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Over `ℝ`, if `M` is positive definite and `E` has full row rank, then
`E * constrainedLocalInv M E = 0`. -/
theorem mul_constrainedLocalInv_eq_zero {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) :
    E * constrainedLocalInv M E = 0 :=
  mul_constrainedLocalInv_eq_zero_of_isUnit (hM.isUnit_schurComplement1 hE)

/-- Over `ℝ`, if `M` is positive definite and `E` has full row rank, then
`constrainedLocalInv M E * Eᵀ = 0`. -/
theorem constrainedLocalInv_mul_transpose_eq_zero {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) :
    constrainedLocalInv M E * Eᵀ = 0 :=
  constrainedLocalInv_mul_transpose_eq_zero_of_isUnit (hM.isUnit_schurComplement1 hE)

/-- Over `ℝ`, if `M` is positive definite and `E` has full row rank, then
`constrainedLocalInv M E * M * constrainedLocalInv M E = constrainedLocalInv M E`. -/
theorem constrainedLocalInv_mul_self {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) :
    constrainedLocalInv M E * M * constrainedLocalInv M E = constrainedLocalInv M E :=
  constrainedLocalInv_mul_self_of_isUnit hM.isUnit (hM.isUnit_schurComplement1 hE)

/-- Over `ℝ`, if `M` is positive definite and `E` has full row rank, then
`constrainedLocalInv M E` is symmetric positive semidefinite. -/
theorem posSemidef_constrainedLocalInv {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) :
    (constrainedLocalInv M E).PosSemidef := by
  have hsym := isSymm_constrainedLocalInv hM.isHermitian.isSymm E
  have hpsd := hM.posSemidef.conjTranspose_mul_mul_same (constrainedLocalInv M E)
  rwa [conjTranspose_eq_transpose_of_trivial, hsym.eq, constrainedLocalInv_mul_self hM hE] at hpsd

/-- Exact kernel characterization of `constrainedLocalInv M E`: for `M.PosDef` and
`E.HasFullRowRank`, `constrainedLocalInv M E *ᵥ w = 0` holds if and only if `w ∈ range(Eᵀ)`. -/
theorem constrainedLocalInv_mulVec_eq_zero_iff {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) {w : n → ℝ} :
    constrainedLocalInv M E *ᵥ w = 0 ↔ ∃ p : m → ℝ, Eᵀ *ᵥ p = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)
    refine ⟨((schurComplement1 M E)⁻¹ * E * M⁻¹) *ᵥ w, ?_⟩
    have hsub : M⁻¹ *ᵥ w = (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹) *ᵥ w :=
      sub_eq_zero.mp (by rwa [constrainedLocalInv_def, sub_mulVec] at hw)
    calc Eᵀ *ᵥ (((schurComplement1 M E)⁻¹ * E * M⁻¹) *ᵥ w)
        = (M * M⁻¹) *ᵥ (Eᵀ *ᵥ (((schurComplement1 M E)⁻¹ * E * M⁻¹) *ᵥ w)) := by
          rw [hM_mul, one_mulVec]
      _ = M *ᵥ ((M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹ * E * M⁻¹) *ᵥ w) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = M *ᵥ (M⁻¹ *ᵥ w) := by rw [← hsub]
      _ = w := by rw [mulVec_mulVec, hM_mul, one_mulVec]
  · rw [← hp, mulVec_mulVec, constrainedLocalInv_mul_transpose_eq_zero hM hE, zero_mulVec]

/-- Over `ℝ`, if `M` is positive definite and `E` has full row rank, then
`hybridMultiplierSchur M E N` is symmetric positive semidefinite for every `N`. -/
theorem posSemidef_hybridMultiplierSchur [Finite l] {M : Matrix n n ℝ} {E : Matrix m n ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) (N : Matrix n l ℝ) :
    (hybridMultiplierSchur M E N).PosSemidef := by
  simpa only [hybridMultiplierSchur_def, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_constrainedLocalInv hM hE).conjTranspose_mul_mul_same N

/-- Negating the top block in `fromRows (-A) B` preserves `Matrix.HasFullRowRank`. -/
private lemma fromRows_neg_left_hasFullRowRank_iff {m₁ m₂ n₁ R₁ : Type*} [Fintype n₁] [CommRing R₁]
    {A : Matrix m₁ n₁ R₁} {B : Matrix m₂ n₁ R₁} :
    (fromRows (-A) B).HasFullRowRank ↔ (fromRows A B).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec, hasFullRowRank_iff_surjective_mulVec]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (Sum.elim (-(y ∘ Sum.inl)) (y ∘ Sum.inr))
    refine ⟨x, ?_⟩
    ext (i | j)
    · have hi := congrFun hx (Sum.inl i)
      simpa only [fromRows_mulVec, Sum.elim_inl, neg_mulVec, Pi.neg_apply, Function.comp_apply,
        neg_inj] using hi
    · exact congrFun hx (Sum.inr j)
  · obtain ⟨x, hx⟩ := h (Sum.elim (-(y ∘ Sum.inl)) (y ∘ Sum.inr))
    refine ⟨x, ?_⟩
    ext (i | j)
    · have hi := congrFun hx (Sum.inl i)
      simp only [fromRows_mulVec, Sum.elim_inl, neg_mulVec, Pi.neg_apply, Function.comp_apply]
        at hi ⊢
      rw [hi, neg_neg]
    · exact congrFun hx (Sum.inr j)

/-- **Exact positive-definiteness criterion (kernel-intersection form)**: for `M.PosDef` and
`E.HasFullRowRank`, `hybridMultiplierSchur M E N` is symmetric positive definite if and only if no
nonzero multiplier `lam` maps into `range(Eᵀ)` under `N`. -/
theorem posDef_hybridMultiplierSchur_iff_forall [Fintype l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank) :
    (hybridMultiplierSchur M E N).PosDef ↔
      ∀ lam : l → ℝ, (∃ p : m → ℝ, Eᵀ *ᵥ p = N *ᵥ lam) → lam = 0 := by
  have hC_psd := posSemidef_constrainedLocalInv hM hE
  have hH_psd := posSemidef_hybridMultiplierSchur hM hE N
  refine ⟨fun hPos lam hlam ↦ ?_, fun hker ↦ ?_⟩
  · have hC0 : constrainedLocalInv M E *ᵥ (N *ᵥ lam) = 0 :=
      (constrainedLocalInv_mulVec_eq_zero_iff hM hE).mpr hlam
    have hH0 : hybridMultiplierSchur M E N *ᵥ lam = 0 := by
      rw [hybridMultiplierSchur_mulVec, hC0, mulVec_zero]
    exact hPos.mulVec_injective (by simpa only [mulVec_zero] using hH0)
  · refine posDef_iff_dotProduct_mulVec.mpr ⟨hH_psd.isHermitian, fun lam hlam_ne ↦ ?_⟩
    have hnonneg : 0 ≤ star lam ⬝ᵥ (hybridMultiplierSchur M E N *ᵥ lam) :=
      hH_psd.dotProduct_mulVec_nonneg lam
    refine lt_of_le_of_ne hnonneg (fun heq ↦ hlam_ne ?_)
    have hquad : (N *ᵥ lam) ⬝ᵥ (constrainedLocalInv M E *ᵥ (N *ᵥ lam)) = 0 := by
      have h0 : lam ⬝ᵥ (hybridMultiplierSchur M E N *ᵥ lam) = 0 := by
        simpa only [star_trivial] using heq.symm
      rwa [dotProduct_hybridMultiplierSchur_mulVec] at h0
    have hC0 : constrainedLocalInv M E *ᵥ (N *ᵥ lam) = 0 :=
      hC_psd.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hquad)
    exact hker lam ((constrainedLocalInv_mulVec_eq_zero_iff hM hE).mp hC0)

/-- **Exact positive-definiteness criterion (stacked full-row-rank form)**: for `M.PosDef` and
`E.HasFullRowRank`, `hybridMultiplierSchur M E N` is symmetric positive definite if and only if the
stacked constraint matrix `fromRows (-E) Nᵀ` has full row rank. -/
theorem posDef_hybridMultiplierSchur_iff_hasFullRowRank [Finite l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank) :
    (hybridMultiplierSchur M E N).PosDef ↔ (fromRows (-E) Nᵀ).HasFullRowRank := by
  cases nonempty_fintype l
  rw [posDef_hybridMultiplierSchur_iff_forall hM hE, hasFullRowRank_iff_transpose_mulVec_injective]
  refine ⟨fun hker q₁ q₂ hq ↦ ?_, fun hinj lam ⟨p, hp⟩ ↦ ?_⟩
  · have hsub : (fromRows (-E) Nᵀ)ᵀ *ᵥ (q₁ - q₂) = 0 := by rw [mulVec_sub, hq, sub_self]
    set d := q₁ - q₂; set p : m → ℝ := d ∘ Sum.inl; set lam : l → ℝ := d ∘ Sum.inr
    have hd : Sum.elim p lam = d := Sum.elim_comp_inl_inr d
    rw [← hd, transpose_fromRows, transpose_neg, transpose_transpose,
      fromCols_mulVec_sumElim, neg_mulVec] at hsub
    have hp_eq : Eᵀ *ᵥ p = N *ᵥ lam := by
      ext i; have hi := congrFun hsub i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi; linarith
    have hlam0 : lam = 0 := hker lam ⟨p, hp_eq⟩
    have hp0 : p = 0 := by
      rw [hlam0, mulVec_zero] at hp_eq; exact hE.transpose_mulVec_eq_zero_iff.mp hp_eq
    have hd0 : d = 0 := by rw [← hd, hp0, hlam0]; ext (_ | _) <;> rfl
    exact sub_eq_zero.mp hd0
  · have hzero : (fromRows (-E) Nᵀ)ᵀ *ᵥ Sum.elim p lam = 0 := by
      rw [transpose_fromRows, transpose_neg, transpose_transpose, fromCols_mulVec_sumElim,
        neg_mulVec, hp, neg_add_cancel]
    have h0 : Sum.elim p lam = 0 := hinj (by simpa only [mulVec_zero] using hzero)
    ext k; exact congrFun h0 (Sum.inr k)

/-- Unsigned stacked full-row-rank characterization of `(hybridMultiplierSchur M E N).PosDef`. -/
theorem posDef_hybridMultiplierSchur_iff_fromRows_hasFullRowRank [Finite l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank) :
    (hybridMultiplierSchur M E N).PosDef ↔ (fromRows E Nᵀ).HasFullRowRank := by
  rw [posDef_hybridMultiplierSchur_iff_hasFullRowRank hM hE, fromRows_neg_left_hasFullRowRank_iff]

/-- Over `ℝ`, `hybridMultiplierSchur M E N` is invertible whenever `M` is positive definite, `E`
has full row rank, and `fromRows (-E) Nᵀ` has full row rank. -/
theorem isUnit_hybridMultiplierSchur [Fintype l] [DecidableEq l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank)
    (hEN : (fromRows (-E) Nᵀ).HasFullRowRank) :
    IsUnit (hybridMultiplierSchur M E N) :=
  ((posDef_hybridMultiplierSchur_iff_hasFullRowRank hM hE).mpr hEN).isUnit

/-- The primal velocity recovered from `hybridPressureRecovery` satisfies the local divergence
constraint `E *ᵥ u = f` identically. -/
theorem mulVec_hybridVelocityRecovery_of_hybridPressureRecovery [Fintype l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} (N : Matrix n l ℝ) (hM : M.PosDef) (hE : E.HasFullRowRank)
    (g : n → ℝ) (f : m → ℝ) (lam : l → ℝ) :
    E *ᵥ hybridVelocityRecovery M E N g (hybridPressureRecovery M E N g f lam) lam = f := by
  have hS_mul : schurComplement1 M E * (schurComplement1 M E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((schurComplement1 M E).isUnit_iff_isUnit_det.mp (hM.isUnit_schurComplement1 hE))
  rw [hybridVelocityRecovery_eq_of_hybridPressureRecovery, mulVec_sub, mulVec_mulVec,
    mulVec_mulVec, mul_constrainedLocalInv_eq_zero hM hE, zero_mulVec, sub_zero]
  have hassoc : E * (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) =
      schurComplement1 M E * (schurComplement1 M E)⁻¹ := by
    rw [schurComplement1_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, hS_mul, one_mulVec]

/-- **Constrained static condensation equivalence**: for `M.PosDef` and `E.HasFullRowRank`,
`(u, p, lam)` solves `hybridSaddleMatrix M E N *ᵥ vec3 u p lam = vec3 (-g) (-f) h` if and only if
`lam` solves the condensed skeletal system `H *ᵥ lam = r_lam` and `(p, u)` are given by local
pressure and velocity recovery. -/
theorem hybridSaddleMatrix_mulVec_eq_iff_staticCondensation [Fintype l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank)
    {u : n → ℝ} {p : m → ℝ} {lam : l → ℝ} {g : n → ℝ} {f : m → ℝ} {h : l → ℝ} :
    hybridSaddleMatrix M E N *ᵥ vec3 u p lam = vec3 (-g) (-f) h ↔
      hybridMultiplierSchur M E N *ᵥ lam = hybridMultiplierRhs M E N g f h ∧
        p = hybridPressureRecovery M E N g f lam ∧
        u = hybridVelocityRecovery M E N g p lam := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  have hS_inv : (schurComplement1 M E)⁻¹ * schurComplement1 M E = 1 :=
    Matrix.nonsing_inv_mul _
      ((schurComplement1 M E).isUnit_iff_isUnit_det.mp (hM.isUnit_schurComplement1 hE))
  rw [hybridSaddleMatrix_mulVec_vec3, vec3_ext_iff, neg_inj]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hlam, hp, hu⟩ ↦ ?_⟩
  · have hMu : M *ᵥ u = Eᵀ *ᵥ p - (g + N *ᵥ lam) := by
      ext i; have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
    have hu_eq : u = hybridVelocityRecovery M E N g p lam := by
      rw [hybridVelocityRecovery_def, ← hMu, mulVec_mulVec, hM_inv, one_mulVec]
    have hSp : schurComplement1 M E *ᵥ p = f + (E * M⁻¹) *ᵥ (g + N *ᵥ lam) := by
      have hEu : E *ᵥ (M⁻¹ *ᵥ (Eᵀ *ᵥ p - (g + N *ᵥ lam))) = f := by
        rwa [← hybridVelocityRecovery_def, ← hu_eq]
      rw [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        ← schurComplement1_def] at hEu
      exact sub_eq_iff_eq_add.mp hEu
    have hp_eq : p = hybridPressureRecovery M E N g f lam := by
      rw [hybridPressureRecovery_def, ← hSp, mulVec_mulVec, hS_inv, one_mulVec]
    have hu_comb : u = (M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) *ᵥ f -
        constrainedLocalInv M E *ᵥ (g + N *ᵥ lam) := by
      rw [hu_eq, hp_eq, hybridVelocityRecovery_eq_of_hybridPressureRecovery]
    have hlam_eq : hybridMultiplierSchur M E N *ᵥ lam = hybridMultiplierRhs M E N g f h := by
      have hNu : Nᵀ *ᵥ ((M⁻¹ * Eᵀ * (schurComplement1 M E)⁻¹) *ᵥ f -
          constrainedLocalInv M E *ᵥ (g + N *ᵥ lam)) = h := by rwa [← hu_comb]
      rw [mulVec_add, sub_add_eq_sub_sub, mulVec_sub, ← hybridMultiplierSchur_mulVec] at hNu
      rw [hybridMultiplierRhs_def]; ext k; have hk := congrFun hNu k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hk ⊢; linarith
    exact ⟨hlam_eq, hp_eq, hu_eq⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hMu : M *ᵥ u = Eᵀ *ᵥ p - (g + N *ᵥ lam) := by
        rw [hu, hybridVelocityRecovery_def, mulVec_mulVec, hM_mul, one_mulVec]
      ext i; have hi := congrFun hMu i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
    · rw [hu, hp]
      exact mulVec_hybridVelocityRecovery_of_hybridPressureRecovery N hM hE g f lam
    · rw [hu, hp, hybridVelocityRecovery_eq_of_hybridPressureRecovery, mulVec_add,
        sub_add_eq_sub_sub, mulVec_sub, ← hybridMultiplierSchur_mulVec, hlam,
        hybridMultiplierRhs_def]
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-- Over `ℝ`, `hybridSaddleMatrix M E N` is invertible whenever `M` is positive definite, `E` has
full row rank, and `fromRows (-E) Nᵀ` has full row rank. -/
theorem isUnit_hybridSaddleMatrix_of_posDef [Fintype l] [DecidableEq l] {M : Matrix n n ℝ}
    {E : Matrix m n ℝ} {N : Matrix n l ℝ} (hM : M.PosDef) (hE : E.HasFullRowRank)
    (hEN : (fromRows (-E) Nᵀ).HasFullRowRank) :
    IsUnit (hybridSaddleMatrix M E N) :=
  (isUnit_hybridSaddleMatrix_iff N hM.isUnit (hM.isUnit_schurComplement1 hE)).mpr
    (isUnit_hybridMultiplierSchur hM hE hEN)

end RealCondensation

/-- Over `ℝ`, every hybridized saddle-point linear system has a unique solution whenever `M` is
positive definite, `E` has full row rank, and `fromRows (-E) Nᵀ` has full row rank. -/
theorem existsUnique_hybridSaddleMatrix_mulVec_of_posDef {n m l : Type*} [Fintype n] [Fintype m]
    [Fintype l] {M : Matrix n n ℝ} {E : Matrix m n ℝ} {N : Matrix n l ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) (hEN : (fromRows (-E) Nᵀ).HasFullRowRank)
    (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! z : (n ⊕ m) ⊕ l → ℝ, hybridSaddleMatrix M E N *ᵥ z = rhs := by
  classical
  obtain ⟨U, hU⟩ := isUnit_hybridSaddleMatrix_of_posDef hM hE hEN
  refine ⟨(↑U⁻¹ : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ) *ᵥ rhs, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [← hU, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hz, ← hU, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-! ### 4. Block-Diagonal Subdomain Decoupling (`Matrix.blockDiagonal'`) -/

section SubdomainDecoupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ν μ : ι → Type*} [∀ i, Fintype (ν i)]

/-- A dependent block-diagonal matrix `blockDiagonal' E_loc` has full row rank if and only if every
subdomain block `E_loc i` has full row rank. -/
theorem hasFullRowRank_blockDiagonal'_iff {R : Type*} [CommRing R]
    {E_loc : ∀ i : ι, Matrix (μ i) (ν i) R} :
    (blockDiagonal' E_loc).HasFullRowRank ↔ ∀ i : ι, (E_loc i).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]
  refine ⟨fun hE i ↦ ?_, fun hE y ↦ ?_⟩
  · rw [hasFullRowRank_iff_surjective_mulVec]
    intro y_i
    let y : (Σ i', μ i') → R := fun ⟨i', j⟩ ↦ if h : i' = i then y_i (h ▸ j) else 0
    obtain ⟨x, hx⟩ := hE y
    refine ⟨fun k ↦ x ⟨i, k⟩, ?_⟩
    ext j
    have hj := congrFun hx ⟨i, j⟩
    rw [blockDiagonal'_mulVec_apply] at hj
    simpa only [y, ↓reduceDIte] using hj
  · choose x_loc hx_loc using fun i ↦ (hE i).surjective_mulVec (fun j ↦ y ⟨i, j⟩)
    refine ⟨fun ⟨i, k⟩ ↦ x_loc i k, ?_⟩
    ext ⟨i, j⟩
    rw [blockDiagonal'_mulVec_apply]
    exact congrFun (hx_loc i) j

/-- If every subdomain constraint matrix `E_loc i` has full row rank, then `blockDiagonal' E_loc`
has full row rank. -/
theorem hasFullRowRank_blockDiagonal' {R : Type*} [CommRing R]
    {E_loc : ∀ i : ι, Matrix (μ i) (ν i) R} (hE : ∀ i : ι, (E_loc i).HasFullRowRank) :
    (blockDiagonal' E_loc).HasFullRowRank :=
  hasFullRowRank_blockDiagonal'_iff.mpr hE

/-- Subdomain block-diagonal commutation for `Matrix.schurComplement1`. -/
theorem schurComplement1_blockDiagonal' [∀ i, DecidableEq (ν i)]
    {M_loc : ∀ i : ι, Matrix (ν i) (ν i) ℝ} (hM : ∀ i : ι, (M_loc i).PosDef)
    (E_loc : ∀ i : ι, Matrix (μ i) (ν i) ℝ) :
    schurComplement1 (blockDiagonal' M_loc) (blockDiagonal' E_loc) =
      blockDiagonal' (fun i ↦ schurComplement1 (M_loc i) (E_loc i)) := by
  rw [schurComplement1_def, blockDiagonal'_inv_of_posDef hM, blockDiagonal'_transpose,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  simp only [schurComplement1_def]

/-- Subdomain block-diagonal commutation for `Matrix.constrainedLocalInv`. -/
theorem constrainedLocalInv_blockDiagonal' [∀ i, DecidableEq (ν i)] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {M_loc : ∀ i : ι, Matrix (ν i) (ν i) ℝ}
    {E_loc : ∀ i : ι, Matrix (μ i) (ν i) ℝ} (hM : ∀ i : ι, (M_loc i).PosDef)
    (hE : ∀ i : ι, (E_loc i).HasFullRowRank) :
    constrainedLocalInv (blockDiagonal' M_loc) (blockDiagonal' E_loc) =
      blockDiagonal' (fun i ↦ constrainedLocalInv (M_loc i) (E_loc i)) := by
  have hS_loc : ∀ i : ι, (schurComplement1 (M_loc i) (E_loc i)).PosDef :=
    fun i ↦ (hM i).posDef_schurComplement1 (hE i)
  rw [constrainedLocalInv_def, blockDiagonal'_inv_of_posDef hM,
    schurComplement1_blockDiagonal' hM E_loc, blockDiagonal'_inv_of_posDef hS_loc,
    blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul, ← blockDiagonal'_sub]
  rfl

/-- Parallel subdomain assembly of `hybridMultiplierSchur` as a sum of independent local
contributions. -/
theorem hybridMultiplierSchur_blockDiagonal' {l : Type*} [∀ i, DecidableEq (ν i)]
    [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)] {M_loc : ∀ i : ι, Matrix (ν i) (ν i) ℝ}
    {E_loc : ∀ i : ι, Matrix (μ i) (ν i) ℝ} (hM : ∀ i : ι, (M_loc i).PosDef)
    (hE : ∀ i : ι, (E_loc i).HasFullRowRank) (N : Matrix (Σ i, ν i) l ℝ) :
    hybridMultiplierSchur (blockDiagonal' M_loc) (blockDiagonal' E_loc) N =
      ∑ i : ι,
        hybridMultiplierSchur (M_loc i) (E_loc i) (Matrix.of fun k r ↦ N ⟨i, k⟩ r) := by
  ext r₁ r₂
  rw [hybridMultiplierSchur_def, constrainedLocalInv_blockDiagonal' hM hE]
  have hrow (i : ι) (k : ν i) :
      (Nᵀ * blockDiagonal' fun i' ↦ constrainedLocalInv (M_loc i') (E_loc i')) r₁ ⟨i, k⟩ =
        ∑ k' : ν i, N ⟨i, k'⟩ r₁ * constrainedLocalInv (M_loc i) (E_loc i) k' k := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, transpose_apply]
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun k' _ ↦ by rw [blockDiagonal'_apply_eq]
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun k' _ ↦ by
        rw [blockDiagonal'_apply_ne _ k' k hi', mul_zero]
    · simp
  simp only [Matrix.mul_apply, Fintype.sum_sigma, hrow, Matrix.sum_apply,
    hybridMultiplierSchur_def, transpose_apply, of_apply]

/-- Subdomain-local evaluation of `hybridPressureRecovery` for block-diagonal `M` and `E`. -/
theorem hybridPressureRecovery_blockDiagonal'_apply {l : Type*} [Fintype l]
    [∀ i, DecidableEq (ν i)] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    {M_loc : ∀ i : ι, Matrix (ν i) (ν i) ℝ} {E_loc : ∀ i : ι, Matrix (μ i) (ν i) ℝ}
    (hM : ∀ i : ι, (M_loc i).PosDef) (hE : ∀ i : ι, (E_loc i).HasFullRowRank)
    (N : Matrix (Σ i, ν i) l ℝ) (g : (Σ i, ν i) → ℝ) (f : (Σ i, μ i) → ℝ) (lam : l → ℝ)
    (i : ι) (j : μ i) :
    hybridPressureRecovery (blockDiagonal' M_loc) (blockDiagonal' E_loc) N g f lam ⟨i, j⟩ =
      hybridPressureRecovery (M_loc i) (E_loc i) (Matrix.of fun k r ↦ N ⟨i, k⟩ r)
        (fun k ↦ g ⟨i, k⟩) (fun j' ↦ f ⟨i, j'⟩) lam j := by
  have hS_loc : ∀ i' : ι, (schurComplement1 (M_loc i') (E_loc i')).PosDef :=
    fun i' ↦ (hM i').posDef_schurComplement1 (hE i')
  rw [hybridPressureRecovery_def, schurComplement1_blockDiagonal' hM E_loc,
    blockDiagonal'_inv_of_posDef hS_loc, blockDiagonal'_inv_of_posDef hM, ← blockDiagonal'_mul,
    blockDiagonal'_mulVec_apply, hybridPressureRecovery_def]
  congr 2
  ext j'
  simp only [Pi.add_apply, blockDiagonal'_mulVec_apply]
  rfl

/-- Subdomain-local evaluation of `hybridVelocityRecovery` for block-diagonal `M` and `E`. -/
theorem hybridVelocityRecovery_blockDiagonal'_apply {l : Type*} [Fintype l]
    [∀ i, DecidableEq (ν i)] [∀ i, Fintype (μ i)]
    {M_loc : ∀ i : ι, Matrix (ν i) (ν i) ℝ} (hM : ∀ i : ι, (M_loc i).PosDef)
    (E_loc : ∀ i : ι, Matrix (μ i) (ν i) ℝ) (N : Matrix (Σ i, ν i) l ℝ)
    (g : (Σ i, ν i) → ℝ) (p : (Σ i, μ i) → ℝ) (lam : l → ℝ) (i : ι) (k : ν i) :
    hybridVelocityRecovery (blockDiagonal' M_loc) (blockDiagonal' E_loc) N g p lam ⟨i, k⟩ =
      hybridVelocityRecovery (M_loc i) (E_loc i) (Matrix.of fun k' r ↦ N ⟨i, k'⟩ r)
        (fun k' ↦ g ⟨i, k'⟩) (fun j ↦ p ⟨i, j⟩) lam k := by
  rw [hybridVelocityRecovery_def, blockDiagonal'_inv_of_posDef hM, blockDiagonal'_transpose,
    blockDiagonal'_mulVec_apply, hybridVelocityRecovery_def]
  congr 2
  ext k'
  simp only [Pi.sub_apply, Pi.add_apply, blockDiagonal'_mulVec_apply]
  rfl

end SubdomainDecoupling

/-! ### 5. Exact Unbroken-vs-Hybridized Assembly Equivalence -/

section UnbrokenAssembly

variable {n n_c m l : Type*} [Fintype n]

/-- Assembling a positive-definite real matrix `M` via an injective prolongation `R` yields a
symmetric positive-definite matrix `Rᵀ * M * R`. -/
theorem PosDef.transpose_mul_mul_same [Fintype n_c] {M : Matrix n n ℝ} {R : Matrix n n_c ℝ}
    (hM : M.PosDef) (hR : Function.Injective R.mulVec) :
    (Rᵀ * M * R).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same hR

/-- If every vector in `range(R)` lies in `ker(Nᵀ)`, then `Rᵀ * N = 0`. -/
theorem transpose_mul_eq_zero_of_ker_eq_range [Fintype n_c] {N : Matrix n l ℝ}
    {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u) :
    Rᵀ * N = 0 := by
  classical
  have hNR_zero : Nᵀ * R = 0 := by
    ext r j
    have hcol : R *ᵥ Pi.single j 1 = fun i ↦ R i j := by
      ext i
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [Pi.single_eq_of_ne hj', mul_zero]
      · simp
    have hj : Nᵀ *ᵥ (fun i ↦ R i j) = 0 := hcol ▸ (hNR _).mpr ⟨Pi.single j 1, rfl⟩
    have hjr := congrFun hj r
    simpa only [Matrix.mul_apply, mulVec, dotProduct, Pi.zero_apply, Matrix.zero_apply]
      using hjr
  calc Rᵀ * N
      = (Nᵀ * R)ᵀ := by rw [transpose_mul, transpose_transpose]
    _ = 0 := by rw [hNR_zero, transpose_zero]

/-- **Euclidean orthogonal-complement duality**: over finite-dimensional `ℝ`, if
`ker(Nᵀ) ⊆ range(R)` (in particular when `ker(Nᵀ) = range(R)`), then every `w` satisfying
`Rᵀ *ᵥ w = 0` belongs to `range(N)`. -/
theorem exists_mulVec_eq_of_transpose_mulVec_eq_zero [Fintype n_c] [Fintype l]
    {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    {w : n → ℝ} (hw : Rᵀ *ᵥ w = 0) :
    ∃ lam : l → ℝ, N *ᵥ lam = w := by
  let S : Matrix n n ℝ := N * Nᵀ
  have hS_symm : Sᵀ = S := by
    simp only [S, transpose_mul, transpose_transpose]
  have hker_S : ∀ u : n → ℝ, S *ᵥ u = 0 → Nᵀ *ᵥ u = 0 := fun u hu ↦ by
    have hdot : (Nᵀ *ᵥ u) ⬝ᵥ (Nᵀ *ᵥ u) = 0 := by
      calc (Nᵀ *ᵥ u) ⬝ᵥ (Nᵀ *ᵥ u)
          = u ⬝ᵥ (N *ᵥ (Nᵀ *ᵥ u)) := by rw [dotProduct_transpose_mulVec, dotProduct_comm]
        _ = u ⬝ᵥ (S *ᵥ u) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hu, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  have hinf : LinearMap.range S.mulVecLin ⊓ LinearMap.ker S.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨z, rfl⟩, hv_ker⟩
    change S *ᵥ (S *ᵥ z) = 0 at hv_ker
    have hv_dot : (S *ᵥ z) ⬝ᵥ (S *ᵥ z) = 0 := by
      calc (S *ᵥ z) ⬝ᵥ (S *ᵥ z)
          = ((S *ᵥ z) ᵥ* S) ⬝ᵥ z := by rw [dotProduct_mulVec]
        _ = (Sᵀ *ᵥ (S *ᵥ z)) ⬝ᵥ z := by rw [mulVec_transpose]
        _ = 0 := by rw [hS_symm, hv_ker, zero_dotProduct]
    exact (Submodule.mem_bot ℝ).mpr (dotProduct_self_eq_zero.mp hv_dot)
  have hsup : LinearMap.range S.mulVecLin ⊔ LinearMap.ker S.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range S.mulVecLin) (LinearMap.ker S.mulVecLin)
    rw [hinf, finrank_bot, add_zero] at hsi
    omega
  have hw_mem : w ∈ LinearMap.range S.mulVecLin ⊔ LinearMap.ker S.mulVecLin := by
    rw [hsup]; trivial
  obtain ⟨v, ⟨z, rfl⟩, u, hu_ker, hvu⟩ := Submodule.mem_sup.mp hw_mem
  change S *ᵥ z + u = w at hvu
  have hNu : Nᵀ *ᵥ u = 0 := hker_S u hu_ker
  obtain ⟨u_c, rfl⟩ := (hNR u).mp hNu
  have hwu : w ⬝ᵥ (R *ᵥ u_c) = 0 := by
    calc w ⬝ᵥ (R *ᵥ u_c)
        = (w ᵥ* R) ⬝ᵥ u_c := by rw [dotProduct_mulVec]
      _ = (Rᵀ *ᵥ w) ⬝ᵥ u_c := by rw [mulVec_transpose]
      _ = 0 := by rw [hw, zero_dotProduct]
  have hSu : (S *ᵥ z) ⬝ᵥ (R *ᵥ u_c) = 0 := by
    calc (S *ᵥ z) ⬝ᵥ (R *ᵥ u_c)
        = (N *ᵥ (Nᵀ *ᵥ z)) ⬝ᵥ (R *ᵥ u_c) := by rw [mulVec_mulVec]
      _ = (R *ᵥ u_c) ⬝ᵥ (N *ᵥ (Nᵀ *ᵥ z)) := by rw [dotProduct_comm]
      _ = ((R *ᵥ u_c) ᵥ* N) ⬝ᵥ (Nᵀ *ᵥ z) := by rw [dotProduct_mulVec]
      _ = (Nᵀ *ᵥ (R *ᵥ u_c)) ⬝ᵥ (Nᵀ *ᵥ z) := by rw [← mulVec_transpose N (R *ᵥ u_c)]
      _ = 0 := by rw [hNu, zero_dotProduct]
  have hu_zero : R *ᵥ u_c = 0 := by
    apply dotProduct_self_eq_zero.mp
    have hsum : (S *ᵥ z + R *ᵥ u_c) ⬝ᵥ (R *ᵥ u_c) = 0 := by rw [hvu, hwu]
    rw [add_dotProduct, hSu, zero_add] at hsum
    exact hsum
  refine ⟨Nᵀ *ᵥ z, ?_⟩
  rw [mulVec_mulVec]
  simpa only [S, hu_zero, add_zero] using hvu

/-- Exact characterization `Rᵀ *ᵥ w = 0 ↔ ∃ lam, N *ᵥ lam = w` under `ker(Nᵀ) = range(R)`. -/
theorem transpose_mulVec_eq_zero_iff_exists_mulVec_eq [Fintype n_c] [Fintype l]
    {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u) {w : n → ℝ} :
    Rᵀ *ᵥ w = 0 ↔ ∃ lam : l → ℝ, N *ᵥ lam = w := by
  refine ⟨exists_mulVec_eq_of_transpose_mulVec_eq_zero hNR, fun ⟨lam, hlam⟩ ↦ ?_⟩
  rw [← hlam, mulVec_mulVec, transpose_mul_eq_zero_of_ker_eq_range hNR, zero_mulVec]

/-- If the stacked hybridized constraint matrix `fromRows (-E) Nᵀ` has full row rank and
`ker(Nᵀ) = range(R)`, then the assembled unbroken divergence matrix `E * R` has full row rank. -/
theorem hasFullRowRank_mul_of_fromRows_hasFullRowRank [Fintype n_c] {E : Matrix m n ℝ}
    {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    (hEN : (fromRows (-E) Nᵀ).HasFullRowRank) :
    (E * R).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]
  intro y
  obtain ⟨u, hu⟩ := hEN.surjective_mulVec (Sum.elim (-y) 0)
  have hEu : E *ᵥ u = y := by
    ext j
    have hj := congrFun hu (Sum.inl j)
    simpa only [fromRows_mulVec, Sum.elim_inl, neg_mulVec, Pi.neg_apply, neg_inj] using hj
  have hNu : Nᵀ *ᵥ u = 0 := by
    ext k
    exact congrFun hu (Sum.inr k)
  obtain ⟨u_c, rfl⟩ := (hNR u).mp hNu
  exact ⟨u_c, by rw [← mulVec_mulVec, hEu]⟩

/-- **Unbroken-to-hybridized lifting**: if `(u_c, p_c)` solves the unbroken $2 \times 2$ mixed
system with affine lift `u_lift` satisfying `Nᵀ *ᵥ u_lift = h`, then there exists a skeletal
multiplier `lam` such that `(u_lift + R *ᵥ u_c, p_c, lam)` solves the $3 \times 3$ hybridized
system. -/
theorem exists_hybridSaddleMatrix_mulVec_of_unbroken [Fintype n_c] [Fintype m] [Fintype l]
    {M : Matrix n n ℝ} {E : Matrix m n ℝ} {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    {g u_lift : n → ℝ} {f p_c : m → ℝ} {h : l → ℝ} {u_c : n_c → ℝ}
    (hlift : Nᵀ *ᵥ u_lift = h)
    (h_mom : (Rᵀ * M * R) *ᵥ u_c - (E * R)ᵀ *ᵥ p_c = -(Rᵀ *ᵥ (g + M *ᵥ u_lift)))
    (h_div : (E * R) *ᵥ u_c = f - E *ᵥ u_lift) :
    ∃ lam : l → ℝ,
      hybridSaddleMatrix M E N *ᵥ vec3 (u_lift + R *ᵥ u_c) p_c lam = vec3 (-g) (-f) h := by
  let u := u_lift + R *ᵥ u_c; let w := -g - M *ᵥ u + Eᵀ *ᵥ p_c
  have hRw : Rᵀ *ᵥ w = 0 := by
    have h1 : Rᵀ *ᵥ (M *ᵥ u_lift + M *ᵥ (R *ᵥ u_c)) =
        Rᵀ *ᵥ (M *ᵥ u_lift) + (Rᵀ * M * R) *ᵥ u_c := by
      simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    have h2 : Rᵀ *ᵥ (Eᵀ *ᵥ p_c) = (E * R)ᵀ *ᵥ p_c := by rw [transpose_mul, mulVec_mulVec]
    have h3 : Rᵀ *ᵥ w =
        -(Rᵀ *ᵥ (g + M *ᵥ u_lift)) - ((Rᵀ * M * R) *ᵥ u_c - (E * R)ᵀ *ᵥ p_c) := by
      change Rᵀ *ᵥ (-g - M *ᵥ (u_lift + R *ᵥ u_c) + Eᵀ *ᵥ p_c) = _
      rw [mulVec_add M, mulVec_add Rᵀ, mulVec_sub Rᵀ, mulVec_neg, h1, h2, mulVec_add Rᵀ]; abel
    rw [h3, h_mom, sub_self]
  obtain ⟨lam, hlam⟩ := exists_mulVec_eq_of_transpose_mulVec_eq_zero hNR hRw
  refine ⟨lam, ?_⟩
  rw [hybridSaddleMatrix_mulVec_vec3, vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam]; ext i; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  · have hEu : E *ᵥ u = f := by
      calc E *ᵥ (u_lift + R *ᵥ u_c)
          = E *ᵥ u_lift + (E * R) *ᵥ u_c := by rw [mulVec_add, mulVec_mulVec]
        _ = f := by rw [h_div, add_sub_cancel]
    rw [hEu]
  · have hNR_uc : Nᵀ *ᵥ (R *ᵥ u_c) = 0 := (hNR _).mpr ⟨u_c, rfl⟩
    change Nᵀ *ᵥ (u_lift + R *ᵥ u_c) = h
    rw [mulVec_add, hlift, hNR_uc, add_zero]

/-- **Exact unbroken-vs-hybridized solution identification**: when `M` is positive definite and
both `E` and `fromRows (-E) Nᵀ` have full row rank, any solution `(u, p, lam)` of the hybridized
system coincides in `(u, p)` with `(u_lift + R *ᵥ u_c, p_c)` for any solution `(u_c, p_c)` of the
assembled unbroken $2 \times 2$ mixed system. -/
theorem eq_of_hybridSaddleMatrix_mulVec_of_unbroken [Fintype n_c] [Fintype m] [Fintype l]
    {M : Matrix n n ℝ} {E : Matrix m n ℝ} {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) (hEN : (fromRows (-E) Nᵀ).HasFullRowRank)
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    {g u_lift u : n → ℝ} {f p_c p : m → ℝ} {h lam : l → ℝ} {u_c : n_c → ℝ}
    (hlift : Nᵀ *ᵥ u_lift = h)
    (h_mom : (Rᵀ * M * R) *ᵥ u_c - (E * R)ᵀ *ᵥ p_c = -(Rᵀ *ᵥ (g + M *ᵥ u_lift)))
    (h_div : (E * R) *ᵥ u_c = f - E *ᵥ u_lift)
    (h_hyb : hybridSaddleMatrix M E N *ᵥ vec3 u p lam = vec3 (-g) (-f) h) :
    u = u_lift + R *ᵥ u_c ∧ p = p_c := by
  obtain ⟨lam_c, hlam_c⟩ :=
    exists_hybridSaddleMatrix_mulVec_of_unbroken hNR hlift h_mom h_div
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_hybridSaddleMatrix_mulVec_of_posDef hM hE hEN (vec3 (-g) (-f) h)
  have heq : vec3 u p lam = vec3 (u_lift + R *ᵥ u_c) p_c lam_c :=
    (huniq _ h_hyb).trans (huniq _ hlam_c).symm
  rcases vec3_ext_iff.mp heq with ⟨hu, hp, _⟩
  exact ⟨hu, hp⟩

/-- Homogeneous continuity specialization (`h = 0`, `u_lift = 0`) of
`exists_hybridSaddleMatrix_mulVec_of_unbroken`. -/
theorem exists_hybridSaddleMatrix_mulVec_zero_of_unbroken [Fintype n_c] [Fintype m] [Fintype l]
    {M : Matrix n n ℝ} {E : Matrix m n ℝ} {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    {g : n → ℝ} {f p_c : m → ℝ} {u_c : n_c → ℝ}
    (h_mom : (Rᵀ * M * R) *ᵥ u_c - (E * R)ᵀ *ᵥ p_c = -(Rᵀ *ᵥ g))
    (h_div : (E * R) *ᵥ u_c = f) :
    ∃ lam : l → ℝ,
      hybridSaddleMatrix M E N *ᵥ vec3 (R *ᵥ u_c) p_c lam = vec3 (-g) (-f) 0 := by
  simpa only [zero_add] using
    exists_hybridSaddleMatrix_mulVec_of_unbroken (u_lift := 0) (h := 0) hNR
      (by rw [mulVec_zero])
      (by simpa only [mulVec_zero, add_zero] using h_mom)
      (by simpa only [mulVec_zero, sub_zero] using h_div)

/-- Homogeneous continuity specialization (`h = 0`, `u_lift = 0`) of
`eq_of_hybridSaddleMatrix_mulVec_of_unbroken`. -/
theorem eq_of_hybridSaddleMatrix_mulVec_zero_of_unbroken [Fintype n_c] [Fintype m] [Fintype l]
    {M : Matrix n n ℝ} {E : Matrix m n ℝ} {N : Matrix n l ℝ} {R : Matrix n n_c ℝ}
    (hM : M.PosDef) (hE : E.HasFullRowRank) (hEN : (fromRows (-E) Nᵀ).HasFullRowRank)
    (hNR : ∀ u : n → ℝ, Nᵀ *ᵥ u = 0 ↔ ∃ u_c : n_c → ℝ, R *ᵥ u_c = u)
    {g u : n → ℝ} {f p_c p : m → ℝ} {lam : l → ℝ} {u_c : n_c → ℝ}
    (h_mom : (Rᵀ * M * R) *ᵥ u_c - (E * R)ᵀ *ᵥ p_c = -(Rᵀ *ᵥ g))
    (h_div : (E * R) *ᵥ u_c = f)
    (h_hyb : hybridSaddleMatrix M E N *ᵥ vec3 u p lam = vec3 (-g) (-f) 0) :
    u = R *ᵥ u_c ∧ p = p_c := by
  simpa only [zero_add] using
    eq_of_hybridSaddleMatrix_mulVec_of_unbroken (u_lift := 0) (h := 0) hM hE hEN hNR
      (by rw [mulVec_zero])
      (by simpa only [mulVec_zero, add_zero] using h_mom)
      (by simpa only [mulVec_zero, sub_zero] using h_div)
      h_hyb

end UnbrokenAssembly

/-! ### 6. Domain-Authentic Positive and Sharpness Witnesses on `Fin 2` / `Fin 1` -/

section Witnesses

private lemma fin1_fin2_diff_hasFullRowRank :
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else -1).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]; intro y
  refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
  ext i; have hi := Fin.eq_zero i; subst hi
  change (Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else -1) *ᵥ
    fun j ↦ if j = 0 then y 0 else 0) 0 = y 0
  simp [mulVec, dotProduct]

/-- Concrete `Fin 2` / `Fin 1` positive-definite witness: with `M = 1`, `E = [1, -1]`, and
`N = [1; 1]`, `M` is symmetric positive definite, `E` and `fromRows (-E) Nᵀ` have full row rank,
`hybridMultiplierSchur M E N` is symmetric positive definite, and `hybridSaddleMatrix M E N` is
invertible. -/
theorem exists_hybridMultiplierSchur_posDef_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ),
      M.PosDef ∧ E.HasFullRowRank ∧ (fromRows (-E) Nᵀ).HasFullRowRank ∧
        (hybridMultiplierSchur M E N).PosDef ∧ IsUnit (hybridSaddleMatrix M E N) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hM : M.PosDef := PosDef.one
  have hE : E.HasFullRowRank := fin1_fin2_diff_hasFullRowRank
  have hPos : (hybridMultiplierSchur M E N).PosDef := by
    rw [posDef_hybridMultiplierSchur_iff_forall hM hE]; rintro lam ⟨p, hp⟩
    have h0 := congrFun hp 0; have h1 := congrFun hp 1
    simp only [E, N, mulVec, dotProduct, transpose_apply, of_apply, Fin.sum_univ_one] at h0 h1
    ext k; have hk := Fin.eq_zero k; subst hk; norm_num at h0 h1; simp only [Pi.zero_apply]
    linarith
  have hEN : (fromRows (-E) Nᵀ).HasFullRowRank :=
    (posDef_hybridMultiplierSchur_iff_hasFullRowRank hM hE).mp hPos
  exact ⟨M, E, N, hM, hE, hEN, hPos, isUnit_hybridSaddleMatrix_of_posDef hM hE hEN⟩

/-- Concrete `Fin 2` / `Fin 1` sharpness witness: with `M = 1`, `E = [1, -1]`, and
`N = [1; -1]`, `M` is symmetric positive definite, `E` has full row rank, and
`hybridMultiplierSchur M E N` is positive semidefinite, yet `fromRows (-E) Nᵀ` fails full row rank
and `hybridMultiplierSchur M E N` is not positive definite because `range(N) ∩ range(Eᵀ) ≠ {0}`. -/
theorem exists_hybridMultiplierSchur_posSemidef_not_posDef_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ),
      M.PosDef ∧ E.HasFullRowRank ∧ (hybridMultiplierSchur M E N).PosSemidef ∧
        ¬ (fromRows (-E) Nᵀ).HasFullRowRank ∧ ¬ (hybridMultiplierSchur M E N).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  have hM : M.PosDef := PosDef.one
  have hE : E.HasFullRowRank := fin1_fin2_diff_hasFullRowRank
  have hnotPos : ¬ (hybridMultiplierSchur M E N).PosDef := by
    rw [posDef_hybridMultiplierSchur_iff_forall hM hE]; intro hker
    have hmatch : Eᵀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = N *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; fin_cases i <;> simp [E, N, mulVec, dotProduct]
    exact one_ne_zero (congrFun (hker (fun _ ↦ 1) ⟨fun _ ↦ 1, hmatch⟩) 0)
  have hnotEN : ¬ (fromRows (-E) Nᵀ).HasFullRowRank :=
    fun hEN ↦ hnotPos ((posDef_hybridMultiplierSchur_iff_hasFullRowRank hM hE).mpr hEN)
  exact ⟨M, E, N, hM, hE, posSemidef_hybridMultiplierSchur hM hE N, hnotEN, hnotPos⟩

end Witnesses

end Matrix
