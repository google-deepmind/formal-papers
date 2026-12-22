module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.LinearAlgebra.Matrix.BlockBorder

/-!
# Isotropic Block-Bordered Matrix Pencils and Spectral Positivity Bounds

Isotropic block-bordered matrices `Matrix.scalarBlockBorder a₀ a aₙ = blockBorder (a₀ • 1) a aₙ` on
`m ⊕ Unit` and the generalized matrix pencil `(A, B) = (scalarBlockBorder a₀ a aₙ,
scalarBlockBorder b₀ b bₙ)` with `B` positive definite.

Because the leading `m × m` blocks are scalar multiples of the identity, the characteristic
determinant `(A - μ • B).det` factors explicitly into a scalar mode `(a₀ - μ * b₀) ^ (|m| - 1)`
times a quadratic polynomial `Matrix.borderedPencilQuadEval` in `μ` whose coefficients `γ₀, γ₁, γ₂`
and discriminant `Δ = γ₁ ^ 2 - 4 * γ₀ * γ₂` satisfy `γ₀ < 0` and `0 ≤ Δ` whenever `B.PosDef`.
This yields an exact closed-form spectral radius `Matrix.borderedPencilSpectralRadius`, sharp
positive-definiteness stability criteria for `B + s • A` and `B - s • A` when `|s| * R < 1`, and
critical-threshold sharpness witnesses.

## Main declarations

- **Isotropic block-bordered matrices**: `Matrix.scalarBlockBorder`,
  `Matrix.scalarBlockBorder_def`, `Matrix.scalarBlockBorder_apply_inl_inl`,
  `Matrix.scalarBlockBorder_apply_inl_inr`, `Matrix.scalarBlockBorder_apply_inr_inl`,
  `Matrix.scalarBlockBorder_apply_inr_inr`, `Matrix.scalarBlockBorder_zero`,
  `Matrix.scalarBlockBorder_add`, `Matrix.scalarBlockBorder_neg`, `Matrix.scalarBlockBorder_sub`,
  `Matrix.scalarBlockBorder_smul`, `Matrix.scalarBlockBorder_sub_smul`,
  `Matrix.transpose_scalarBlockBorder`, `Matrix.isSymm_scalarBlockBorder`,
  `Matrix.isHermitian_scalarBlockBorder_iff`,
  `Matrix.isHermitian_scalarBlockBorder_of_trivialStar`, `Matrix.scalarBlockBorder_inj`,
  `Matrix.scalarBlockBorder_mulVec`, `Matrix.dotProduct_scalarBlockBorder_mulVec`.
- **Positive definiteness and determinants**: `Matrix.posDef_smul_one_iff`,
  `Matrix.posDef_scalarBlockBorder_iff`, `Matrix.posDef_scalarBlockBorder_iff_of_isEmpty`,
  `Matrix.det_scalarBlockBorder`, `Matrix.det_scalarBlockBorder_of_isEmpty`.
- **Pencil quadratic invariants and determinant factorization**: `Matrix.borderedPencilCoeff0`,
  `Matrix.borderedPencilCoeff1`, `Matrix.borderedPencilCoeff2`,
  `Matrix.borderedPencilDiscriminant`, `Matrix.borderedPencilQuadEval`,
  `Matrix.borderedPencilQuadEval_eq_sub`, `Matrix.det_scalarBlockBorder_sub_smul`,
  `Matrix.borderedPencilCoeff0_neg_of_posDef`, `Matrix.borderedPencilDiscriminant_nonneg_of_posDef`.
- **Generalized eigenpairs**:
  `Matrix.eq_div_or_borderedPencilQuadEval_eq_zero_of_isPencilEigenpair`,
  `Matrix.borderedPencilQuadEval_eq_zero_of_isPencilEigenpair_of_card_eq_one`,
  `Matrix.exists_isPencilEigenpair_div_of_two_le_card`,
  `Matrix.exists_isPencilEigenpair_of_borderedPencilQuadEval_eq_zero`.
- **Spectral radius and positive-definiteness stability**: `Matrix.borderedPencilSpectralRadius`,
  `Matrix.borderedPencilSpectralRadius_nonneg`,
  `Matrix.borderedPencilSpectralRadius_nonneg_of_posDef`,
  `Matrix.borderedPencilSpectralRadius_eq_of_posDef`,
  `Matrix.abs_le_borderedPencilSpectralRadius_of_isPencilEigenpair`,
  `Matrix.exists_isPencilEigenpair_abs_eq_borderedPencilSpectralRadius`,
  `Matrix.posDef_add_smul_scalarBlockBorder`, `Matrix.posDef_sub_smul_scalarBlockBorder`,
  `Matrix.not_posDef_add_smul_scalarBlockBorder_sharp`.
- **Non-vacuity and sharpness witnesses**: `Matrix.borderedPencil_fin_two_witness`,
  `Matrix.borderedPencil_obstruction_witness`.

## References

* Gauthier Wissocq, Yongle Liu, Rémi Abgrall, *A positive- and bound-preserving vectorial
  lattice Boltzmann method in two dimensions*, arXiv:2411.15001 (2024) (source licensed under
  CC0 1.0).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix (IsPencilEigenpair isPencilEigenpair_iff
  posDef_add_iff_forall_isPencilEigenpair)

/-! ### 1. Isotropic Block-Bordered Matrices `scalarBlockBorder` -/

section ScalarBlockBorder

variable {m R : Type*}

/-- Isotropic block-bordered matrix `blockBorder (a₀ • 1) a aₙ` on `m ⊕ Unit`. -/
def scalarBlockBorder [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R) (aₙ : R) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) R :=
  blockBorder (a₀ • (1 : Matrix m m R)) a aₙ

/-- Definitional equation for `Matrix.scalarBlockBorder`. -/
theorem scalarBlockBorder_def [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R) (aₙ : R) :
    scalarBlockBorder a₀ a aₙ = blockBorder (a₀ • (1 : Matrix m m R)) a aₙ := rfl

/-- `(Sum.inl i, Sum.inl j)` entry of `Matrix.scalarBlockBorder`. -/
@[simp, grind =]
theorem scalarBlockBorder_apply_inl_inl [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R)
    (aₙ : R) (i j : m) :
    scalarBlockBorder a₀ a aₙ (Sum.inl i) (Sum.inl j) = if i = j then a₀ else 0 := by
  rw [scalarBlockBorder_def, blockBorder_apply_inl_inl, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- `(Sum.inl i, Sum.inr u)` entry of `Matrix.scalarBlockBorder`. -/
@[simp, grind =]
theorem scalarBlockBorder_apply_inl_inr [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R)
    (aₙ : R) (i : m) (u : Unit) :
    scalarBlockBorder a₀ a aₙ (Sum.inl i) (Sum.inr u) = a i := by
  rw [scalarBlockBorder_def, blockBorder_apply_inl_inr]

/-- `(Sum.inr u, Sum.inl j)` entry of `Matrix.scalarBlockBorder`. -/
@[simp, grind =]
theorem scalarBlockBorder_apply_inr_inl [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R)
    (aₙ : R) (u : Unit) (j : m) :
    scalarBlockBorder a₀ a aₙ (Sum.inr u) (Sum.inl j) = a j := by
  rw [scalarBlockBorder_def, blockBorder_apply_inr_inl]

/-- `(Sum.inr u, Sum.inr v)` entry of `Matrix.scalarBlockBorder`. -/
@[simp, grind =]
theorem scalarBlockBorder_apply_inr_inr [DecidableEq m] [MulZeroOneClass R] (a₀ : R) (a : m → R)
    (aₙ : R) (u v : Unit) :
    scalarBlockBorder a₀ a aₙ (Sum.inr u) (Sum.inr v) = aₙ := by
  rw [scalarBlockBorder_def, blockBorder_apply_inr_inr]

/-- Zero identity for `Matrix.scalarBlockBorder`. -/
@[simp]
theorem scalarBlockBorder_zero [DecidableEq m] [NonAssocSemiring R] :
    scalarBlockBorder (0 : R) (0 : m → R) (0 : R) = 0 := by
  ext (i | _) (j | _) <;> simp

/-- Additivity of `Matrix.scalarBlockBorder`. -/
@[simp]
theorem scalarBlockBorder_add [DecidableEq m] [NonAssocSemiring R] (a₀ b₀ : R) (a b : m → R)
    (aₙ bₙ : R) :
    scalarBlockBorder a₀ a aₙ + scalarBlockBorder b₀ b bₙ =
      scalarBlockBorder (a₀ + b₀) (a + b) (aₙ + bₙ) := by
  ext (i | _) (j | _) <;> simp
  split_ifs <;> simp

/-- Negation of `Matrix.scalarBlockBorder`. -/
@[simp]
theorem scalarBlockBorder_neg [DecidableEq m] [NonAssocRing R] (a₀ : R) (a : m → R) (aₙ : R) :
    -scalarBlockBorder a₀ a aₙ = scalarBlockBorder (-a₀) (-a) (-aₙ) := by
  ext (i | _) (j | _) <;> simp
  split_ifs <;> simp

/-- Subtraction of `Matrix.scalarBlockBorder`. -/
@[simp]
theorem scalarBlockBorder_sub [DecidableEq m] [NonAssocRing R] (a₀ b₀ : R) (a b : m → R)
    (aₙ bₙ : R) :
    scalarBlockBorder a₀ a aₙ - scalarBlockBorder b₀ b bₙ =
      scalarBlockBorder (a₀ - b₀) (a - b) (aₙ - bₙ) := by
  ext (i | _) (j | _) <;> simp
  split_ifs <;> simp

/-- Scalar multiplication of `Matrix.scalarBlockBorder`. -/
@[simp]
theorem scalarBlockBorder_smul [DecidableEq m] [MulZeroOneClass R] {α : Type*} [SMul α R]
    [IsScalarTower α R R] (c : α) (a₀ : R) (a : m → R) (aₙ : R) :
    c • scalarBlockBorder a₀ a aₙ = scalarBlockBorder (c • a₀) (c • a) (c • aₙ) := by
  ext (i | _) (j | _)
  · simp only [Matrix.smul_apply, scalarBlockBorder_apply_inl_inl]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      conv_lhs => rw [← mul_zero (1 : R), ← smul_mul_assoc, mul_zero]
  · simp
  · simp
  · simp

/-- Difference against a scalar multiple of a second isotropic block-bordered matrix. -/
theorem scalarBlockBorder_sub_smul [DecidableEq m] [Ring R] (a₀ : R) (a : m → R) (aₙ μ b₀ : R)
    (b : m → R) (bₙ : R) :
    scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ =
      scalarBlockBorder (a₀ - μ * b₀) (a - μ • b) (aₙ - μ * bₙ) := by
  rw [scalarBlockBorder_smul, scalarBlockBorder_sub, smul_eq_mul, smul_eq_mul]

/-- Transpose invariance of `Matrix.scalarBlockBorder`. -/
@[simp]
theorem transpose_scalarBlockBorder [DecidableEq m] [NonAssocSemiring R] (a₀ : R) (a : m → R)
    (aₙ : R) : (scalarBlockBorder a₀ a aₙ)ᵀ = scalarBlockBorder a₀ a aₙ := by
  rw [scalarBlockBorder_def, transpose_blockBorder, transpose_smul, transpose_one]

/-- Every `Matrix.scalarBlockBorder` matrix is symmetric (`IsSymm`). -/
@[simp]
theorem isSymm_scalarBlockBorder [DecidableEq m] [NonAssocSemiring R] (a₀ : R) (a : m → R)
    (aₙ : R) : (scalarBlockBorder a₀ a aₙ).IsSymm :=
  transpose_scalarBlockBorder a₀ a aₙ

/-- Characterization of Hermiticity for `Matrix.scalarBlockBorder` over any star semiring. -/
theorem isHermitian_scalarBlockBorder_iff [DecidableEq m] [NonAssocSemiring R] [StarRing R]
    (a₀ : R) (a : m → R) (aₙ : R) :
    (scalarBlockBorder a₀ a aₙ).IsHermitian ↔
      (IsEmpty m ∨ star a₀ = a₀) ∧ star a = a ∧ star aₙ = aₙ := by
  rw [scalarBlockBorder_def, isHermitian_blockBorder_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    by_cases hm : IsEmpty m
    · exact Or.inl hm
    · right
      obtain ⟨i⟩ := not_isEmpty_iff.mp hm
      have h := congrFun (congrFun h1 i) i
      simpa [conjTranspose_apply, smul_apply, one_apply] using h
  · rintro ⟨hm, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rcases hm with hm | ha₀
    · ext i; exact (IsEmpty.false i).elim
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [conjTranspose_apply, ha₀]
      · simp [conjTranspose_apply, hij, Ne.symm hij]

/-- Over any star semiring with trivial star, `Matrix.scalarBlockBorder` is always Hermitian. -/
theorem isHermitian_scalarBlockBorder_of_trivialStar [DecidableEq m] [NonAssocSemiring R]
    [StarRing R] [TrivialStar R] (a₀ : R) (a : m → R) (aₙ : R) :
    (scalarBlockBorder a₀ a aₙ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_scalarBlockBorder a₀ a aₙ)

/-- Injectivity of `Matrix.scalarBlockBorder` when `m` is nonempty. -/
theorem scalarBlockBorder_inj [DecidableEq m] [NonAssocSemiring R] [Nonempty m] {a₀ b₀ : R}
    {a b : m → R} {aₙ bₙ : R} :
    scalarBlockBorder a₀ a aₙ = scalarBlockBorder b₀ b bₙ ↔ a₀ = b₀ ∧ a = b ∧ aₙ = bₙ := by
  rw [scalarBlockBorder_def, scalarBlockBorder_def, blockBorder_inj]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1 ▸ rfl, h2, h3⟩⟩
  obtain ⟨i⟩ := ‹Nonempty m›
  have hi := congrFun (congrFun h1 i) i
  simpa using hi

/-- Matrix-vector action of `Matrix.scalarBlockBorder` on `Sum.elim x (fun _ ↦ c)`. -/
theorem scalarBlockBorder_mulVec [Fintype m] [DecidableEq m] [CommSemiring R] (a₀ : R)
    (a : m → R) (aₙ : R) (x : m → R) (c : R) :
    scalarBlockBorder a₀ a aₙ *ᵥ Sum.elim x (fun _ ↦ c) =
      Sum.elim (a₀ • x + c • a) (fun _ ↦ a ⬝ᵥ x + c * aₙ) := by
  rw [scalarBlockBorder_def, blockBorder_mulVec, smul_mulVec, one_mulVec]

/-- Quadratic form of `Matrix.scalarBlockBorder` on `Sum.elim x (fun _ ↦ c)`. -/
theorem dotProduct_scalarBlockBorder_mulVec [Fintype m] [DecidableEq m] [CommSemiring R] (a₀ : R)
    (a : m → R) (aₙ : R) (x : m → R) (c : R) :
    (Sum.elim x fun _ ↦ c) ⬝ᵥ
        scalarBlockBorder a₀ a aₙ *ᵥ (Sum.elim x fun _ ↦ c) =
      a₀ * (x ⬝ᵥ x) + 2 * c * (a ⬝ᵥ x) + c ^ 2 * aₙ := by
  rw [scalarBlockBorder_def, dotProduct_blockBorder_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

end ScalarBlockBorder

/-! ### 2. Positive Definiteness and Determinant of `scalarBlockBorder` -/

section PosDefAndDet

private lemma nonsing_inv_smul_one {m R : Type*} [Fintype m] [DecidableEq m] [Field R] (a₀ : R) :
    (a₀ • (1 : Matrix m m R))⁻¹ = a₀⁻¹ • (1 : Matrix m m R) := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀; simp
  · refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ ha₀,
      one_smul]

/-- Over a linearly ordered ring with trivial star and nonempty index `m`, `a₀ • 1` is positive
definite iff `0 < a₀`. -/
theorem posDef_smul_one_iff {m R : Type*} [Finite m] [DecidableEq m] [Nonempty m] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] {a₀ : R} :
    (a₀ • (1 : Matrix m m R)).PosDef ↔ 0 < a₀ := by
  have := Fintype.ofFinite m
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hne : (Pi.single i₀ (1 : R) : m → R) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 i₀
      simp at h1
    have hpos := h.dotProduct_mulVec_pos hne
    simpa [star_trivial, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_single] using hpos
  · intro ha₀
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; by_cases h : i = j <;> simp [h, Ne.symm]))
      fun x hx ↦ ?_
    rw [star_trivial, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, ?_⟩
      exact mul_self_pos.mpr hi
    exact mul_pos ha₀ hxx

/-- **Positive definiteness of an isotropic block-bordered matrix** (for `[Nonempty m]`):
`scalarBlockBorder a₀ a aₙ` is positive definite iff `0 < a₀` and `a ⬝ᵥ a < a₀ * aₙ`. -/
theorem posDef_scalarBlockBorder_iff {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
    {a₀ : R} {a : m → R} {aₙ : R} :
    (scalarBlockBorder a₀ a aₙ).PosDef ↔ 0 < a₀ ∧ a ⬝ᵥ a < a₀ * aₙ := by
  rw [scalarBlockBorder_def, posDef_blockBorder_iff, posDef_smul_one_iff]
  constructor
  · rintro ⟨ha₀, hschur⟩
    rw [schurComplementScalar_def, nonsing_inv_smul_one, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_pos] at hschur
    exact ⟨ha₀, (inv_mul_lt_iff₀ ha₀).mp hschur⟩
  · rintro ⟨ha₀, hlt⟩
    refine ⟨ha₀, ?_⟩
    rw [schurComplementScalar_def, nonsing_inv_smul_one, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_pos]
    exact (inv_mul_lt_iff₀ ha₀).mpr hlt

/-- **Positive definiteness of an isotropic block-bordered matrix** when `m` is empty:
`scalarBlockBorder a₀ a aₙ` is positive definite iff `0 < aₙ`. -/
theorem posDef_scalarBlockBorder_iff_of_isEmpty {m R : Type*} [DecidableEq m]
    [IsEmpty m] [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
    {a₀ : R} {a : m → R} {aₙ : R} :
    (scalarBlockBorder a₀ a aₙ).PosDef ↔ 0 < aₙ := by
  have := Fintype.ofFinite m
  rw [scalarBlockBorder_def, posDef_blockBorder_iff]
  have h1 : (a₀ • (1 : Matrix m m R)).PosDef :=
    PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by simp)) fun x hx ↦
      (hx (funext fun i ↦ (IsEmpty.false i).elim)).elim
  have h2 : schurComplementScalar (a₀ • (1 : Matrix m m R)) a aₙ = aₙ := by
    simp [schurComplementScalar_def, dotProduct]
  simp [h1, h2]

private lemma exists_ne_zero_scalarBlockBorder_zero_mulVec_eq_zero {m R : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] [Nontrivial R] (hcard : 2 ≤ Fintype.card m) (u : m → R) (s : R) :
    ∃ v : m ⊕ Unit → R, v ≠ 0 ∧ scalarBlockBorder 0 u s *ᵥ v = 0 := by
  have h1 : 1 < Fintype.card m := lt_of_lt_of_le (by omega) hcard
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp h1
  by_cases hu : u i₀ = 0
  · refine ⟨Sum.elim (Pi.single i₀ (1 : R)) (fun _ ↦ 0), fun h0 ↦ ?_, ?_⟩
    · have h := congrFun h0 (Sum.inl i₀)
      simp at h
    · rw [scalarBlockBorder_mulVec, zero_smul, zero_smul, add_zero, zero_mul, add_zero]
      ext (i | _)
      · simp
      · simp [dotProduct_single, hu]
  · set x : m → R := (-u i₁) • Pi.single i₀ (1 : R) + u i₀ • Pi.single i₁ (1 : R)
    refine ⟨Sum.elim x (fun _ ↦ 0), fun h0 ↦ ?_, ?_⟩
    · have h : x i₁ = 0 := by
        simpa only [Sum.elim_inl, Pi.zero_apply] using congrFun h0 (Sum.inl i₁)
      have hx : x i₁ = u i₀ := by
        simp only [x, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne.symm,
          Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact hu (hx.symm.trans h)
    · rw [scalarBlockBorder_mulVec, zero_smul, zero_smul, add_zero, zero_mul, add_zero]
      ext (i | _)
      · simp
      · simp only [Sum.elim_inr, Pi.zero_apply, x, dotProduct_add, dotProduct_smul,
          dotProduct_single, smul_eq_mul, mul_one]
        ring

/-- **Determinant of an isotropic block-bordered matrix** (for `[Nonempty m]`):
`(scalarBlockBorder a₀ a aₙ).det = a₀ ^ (Fintype.card m - 1) * (a₀ * aₙ - a ⬝ᵥ a)`. -/
theorem det_scalarBlockBorder {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Field R]
    (a₀ : R) (a : m → R) (aₙ : R) :
    (scalarBlockBorder a₀ a aₙ).det = a₀ ^ (Fintype.card m - 1) * (a₀ * aₙ - a ⬝ᵥ a) := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    by_cases hcard : Fintype.card m = 1
    · obtain ⟨i₀⟩ := ‹Nonempty m›
      have huniq : ∀ i : m, i = i₀ := by
        intro i
        have := Fintype.card_le_one_iff.mp hcard.le i i₀
        exact this
      let e : Fin 2 ≃ m ⊕ Unit :=
        { toFun := fun k ↦ if k = 0 then Sum.inl i₀ else Sum.inr ()
          invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
          left_inv := fun k ↦ by fin_cases k <;> simp
          right_inv := by
            rintro (i | ⟨⟨⟩⟩)
            · simp [huniq i]
            · simp }
      rw [hcard, Nat.sub_self, pow_zero, one_mul, zero_mul, zero_sub]
      rw [← det_submatrix_equiv_self e (scalarBlockBorder 0 a aₙ), det_fin_two]
      have hdot : a ⬝ᵥ a = a i₀ * a i₀ := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ (hi (huniq i)).elim) (by simp)]
      simp [e, hdot]
    · have h2 : 2 ≤ Fintype.card m := by have := Fintype.card_pos (α := m); omega
      have hpow : Fintype.card m - 1 ≠ 0 := by omega
      rw [zero_pow hpow, zero_mul]
      obtain ⟨v, hv_ne, hv_mul⟩ := exists_ne_zero_scalarBlockBorder_zero_mulVec_eq_zero h2 a aₙ
      exact exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩
  · have hdet : IsUnit (a₀ • (1 : Matrix m m R)).det := by
      rw [det_smul, det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha₀)
    rw [scalarBlockBorder_def, det_blockBorder hdet, det_smul, det_one, mul_one,
      schurComplementScalar_def, nonsing_inv_smul_one, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hpow : a₀ ^ Fintype.card m = a₀ ^ (Fintype.card m - 1) * a₀ := by
      rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := m))]
    rw [hpow, mul_assoc, mul_sub, mul_inv_cancel_left₀ ha₀]

/-- Determinant of `Matrix.scalarBlockBorder` when `m` is empty. -/
theorem det_scalarBlockBorder_of_isEmpty {m R : Type*} [Fintype m] [DecidableEq m] [IsEmpty m]
    [CommRing R] (a₀ : R) (a : m → R) (aₙ : R) :
    (scalarBlockBorder a₀ a aₙ).det = aₙ := by
  let e : Unit ≃ m ⊕ Unit :=
    { toFun := Sum.inr
      invFun := Sum.elim (fun i ↦ (IsEmpty.false i).elim) id
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro (i | u)
        · exact (IsEmpty.false i).elim
        · rfl }
  rw [← det_submatrix_equiv_self e (scalarBlockBorder a₀ a aₙ), det_unique]
  simp [e]

end PosDefAndDet

/-! ### 3. Pencil Quadratic Invariants and Determinant Factorization -/

section PencilInvariants

variable {m R : Type*} [Fintype m] [CommRing R]

/-- Leading quadratic coefficient `γ₀ = b ⬝ᵥ b - b₀ * bₙ` of the bordered pencil `(A, B)`. -/
def borderedPencilCoeff0 (b₀ : R) (b : m → R) (bₙ : R) : R :=
  b ⬝ᵥ b - b₀ * bₙ

/-- Definitional equation for `Matrix.borderedPencilCoeff0`. -/
theorem borderedPencilCoeff0_def (b₀ : R) (b : m → R) (bₙ : R) :
    borderedPencilCoeff0 b₀ b bₙ = b ⬝ᵥ b - b₀ * bₙ := rfl

/-- Linear quadratic coefficient `γ₁ = a₀ * bₙ + b₀ * aₙ - 2 * (a ⬝ᵥ b)` of `(A, B)`. -/
def borderedPencilCoeff1 (a₀ aₙ : R) (a : m → R) (b₀ bₙ : R) (b : m → R) : R :=
  a₀ * bₙ + b₀ * aₙ - 2 * (a ⬝ᵥ b)

/-- Definitional equation for `Matrix.borderedPencilCoeff1`. -/
theorem borderedPencilCoeff1_def (a₀ aₙ : R) (a : m → R) (b₀ bₙ : R) (b : m → R) :
    borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b = a₀ * bₙ + b₀ * aₙ - 2 * (a ⬝ᵥ b) := rfl

/-- Constant quadratic coefficient `γ₂ = a ⬝ᵥ a - a₀ * aₙ` of the bordered pencil `(A, B)`. -/
def borderedPencilCoeff2 (a₀ : R) (a : m → R) (aₙ : R) : R :=
  a ⬝ᵥ a - a₀ * aₙ

/-- Definitional equation for `Matrix.borderedPencilCoeff2`. -/
theorem borderedPencilCoeff2_def (a₀ : R) (a : m → R) (aₙ : R) :
    borderedPencilCoeff2 a₀ a aₙ = a ⬝ᵥ a - a₀ * aₙ := rfl

/-- Quadratic discriminant `Δ = γ₁ ^ 2 - 4 * γ₀ * γ₂` of the bordered pencil `(A, B)`. -/
def borderedPencilDiscriminant (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R) : R :=
  borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b ^ 2 -
    4 * borderedPencilCoeff0 b₀ b bₙ * borderedPencilCoeff2 a₀ a aₙ

/-- Definitional equation for `Matrix.borderedPencilDiscriminant`. -/
theorem borderedPencilDiscriminant_def (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R) :
    borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ =
      borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b ^ 2 -
        4 * borderedPencilCoeff0 b₀ b bₙ * borderedPencilCoeff2 a₀ a aₙ := rfl

/-- Characteristic quadratic polynomial `γ₀ * μ ^ 2 + γ₁ * μ + γ₂` of the bordered pencil. -/
def borderedPencilQuadEval (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R) (μ : R) : R :=
  borderedPencilCoeff0 b₀ b bₙ * μ ^ 2 + borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b * μ +
    borderedPencilCoeff2 a₀ a aₙ

/-- Definitional equation for `Matrix.borderedPencilQuadEval`. -/
theorem borderedPencilQuadEval_def (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R)
    (μ : R) :
    borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ =
      borderedPencilCoeff0 b₀ b bₙ * μ ^ 2 + borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b * μ +
        borderedPencilCoeff2 a₀ a aₙ := rfl

/-- Evaluation of `Matrix.borderedPencilQuadEval` at `0` equals `borderedPencilCoeff2`. -/
@[simp]
theorem borderedPencilQuadEval_zero (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R) :
    borderedPencilQuadEval a₀ a aₙ b₀ b bₙ 0 = borderedPencilCoeff2 a₀ a aₙ := by
  simp [borderedPencilQuadEval_def]

/-- **Algebraic completion identity** for `Matrix.borderedPencilQuadEval`:
`borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ =
(a - μ • b) ⬝ᵥ (a - μ • b) - (a₀ - μ * b₀) * (aₙ - μ * bₙ)`. -/
theorem borderedPencilQuadEval_eq_sub (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R)
    (μ : R) :
    borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ =
      (a - μ • b) ⬝ᵥ (a - μ • b) - (a₀ - μ * b₀) * (aₙ - μ * bₙ) := by
  rw [borderedPencilQuadEval_def, borderedPencilCoeff0_def, borderedPencilCoeff1_def,
    borderedPencilCoeff2_def, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm b a, smul_eq_mul]
  ring

end PencilInvariants

section PencilDetAndSigns

/-- **Bordered pencil determinant factorization**: for `[Nonempty m]` over a field `R`,
`(scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ).det =
-(a₀ - μ * b₀) ^ (Fintype.card m - 1) * borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ`. -/
theorem det_scalarBlockBorder_sub_smul {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Field R] (a₀ : R) (a : m → R) (aₙ b₀ : R) (b : m → R) (bₙ : R) (μ : R) :
    (scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ).det =
      -(a₀ - μ * b₀) ^ (Fintype.card m - 1) * borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ := by
  rw [scalarBlockBorder_sub_smul, det_scalarBlockBorder, borderedPencilQuadEval_eq_sub]
  ring

/-- When `scalarBlockBorder b₀ b bₙ` is positive definite and `m` is nonempty, the leading
quadratic coefficient `γ₀ = borderedPencilCoeff0 b₀ b bₙ` is strictly negative. -/
theorem borderedPencilCoeff0_neg_of_posDef {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ} (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    borderedPencilCoeff0 b₀ b bₙ < 0 := by
  rw [borderedPencilCoeff0_def, sub_neg]
  exact (posDef_scalarBlockBorder_iff.mp hB).2

private lemma dotProduct_self_nonneg_real {m : Type*} [Fintype m] (v : m → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma discrim_sub_sq_eq_neg_four_mul_quadEval {m : Type*} [Fintype m] (a₀ : ℝ)
    (a : m → ℝ) (aₙ b₀ : ℝ) (b : m → ℝ) (bₙ μ : ℝ) :
    borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ -
        (2 * borderedPencilCoeff0 b₀ b bₙ * μ + borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b) ^ 2 =
      -4 * borderedPencilCoeff0 b₀ b bₙ * borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ := by
  rw [borderedPencilDiscriminant_def, borderedPencilQuadEval_def]
  ring

/-- Evaluating `Matrix.borderedPencilQuadEval` at `a₀ / b₀` when `b₀ ≠ 0`. -/
private lemma borderedPencilQuadEval_div_eq {m R : Type*} [Fintype m] [Field R] (a₀ : R)
    (a : m → R) (aₙ : R) {b₀ : R} (hb₀ : b₀ ≠ 0) (b : m → R) (bₙ : R) :
    borderedPencilQuadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀) =
      (a - (a₀ / b₀) • b) ⬝ᵥ (a - (a₀ / b₀) • b) := by
  rw [borderedPencilQuadEval_eq_sub, div_mul_cancel₀ _ hb₀, sub_self, zero_mul, sub_zero]

/-- **Nonnegativity of the bordered pencil discriminant**: when `scalarBlockBorder b₀ b bₙ` is
positive definite and `m` is nonempty, `0 ≤ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ`. -/
theorem borderedPencilDiscriminant_nonneg_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    0 ≤ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ := by
  have hb₀ : b₀ ≠ 0 := (posDef_scalarBlockBorder_iff.mp hB).1.ne'
  have hγ₀ : borderedPencilCoeff0 b₀ b bₙ < 0 := borderedPencilCoeff0_neg_of_posDef hB
  have hQ : 0 ≤ borderedPencilQuadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀) := by
    rw [borderedPencilQuadEval_div_eq a₀ a aₙ hb₀ b bₙ]
    exact dotProduct_self_nonneg_real _
  have hid := discrim_sub_sq_eq_neg_four_mul_quadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀)
  have hprod : 0 ≤ -4 * borderedPencilCoeff0 b₀ b bₙ *
      borderedPencilQuadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀) :=
    mul_nonneg (by linarith) hQ
  linarith [sq_nonneg
    (2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀) + borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)]

end PencilDetAndSigns

/-! ### 4. Generalized Eigenpair Classification and Existence -/

section Eigenpairs

private lemma isPencilEigenpair_iff_sub_smul_mulVec_eq_zero {n R : Type*} [Fintype n]
    [CommRing R] (A B : Matrix n n R) (μ : R) (v : n → R) :
    IsPencilEigenpair A B μ v ↔ v ≠ 0 ∧ (A - μ • B) *ᵥ v = 0 := by
  rw [isPencilEigenpair_iff, sub_mulVec, smul_mulVec, sub_eq_zero]

/-- **Classification of generalized eigenpairs of a bordered pencil**: when `[Nonempty m]` and
`b₀ ≠ 0`, every generalized eigenvalue `μ` satisfies either `μ = a₀ / b₀` or
`borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0`. -/
theorem eq_div_or_borderedPencilQuadEval_eq_zero_of_isPencilEigenpair {m R : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Field R] {a₀ : R} {a : m → R} {aₙ b₀ : R} {b : m → R}
    {bₙ μ : R} {v : m ⊕ Unit → R} (hb₀ : b₀ ≠ 0)
    (h : IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) μ v) :
    μ = a₀ / b₀ ∨ borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0 := by
  rw [isPencilEigenpair_iff_sub_smul_mulVec_eq_zero] at h
  have hdet : (scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ).det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨v, h.1, h.2⟩
  rw [det_scalarBlockBorder_sub_smul, mul_eq_zero, neg_eq_zero] at hdet
  rcases hdet with hpow | hquad
  · left
    have hlin : a₀ - μ * b₀ = 0 := by
      by_contra hne
      exact pow_ne_zero _ hne hpow
    exact eq_div_of_mul_eq hb₀ (sub_eq_zero.mp hlin).symm
  · right; exact hquad

/-- When `Fintype.card m = 1`, every generalized eigenvalue `μ` of
`(scalarBlockBorder a₀ a aₙ, scalarBlockBorder b₀ b bₙ)` is a root of
`Matrix.borderedPencilQuadEval`. -/
theorem borderedPencilQuadEval_eq_zero_of_isPencilEigenpair_of_card_eq_one {m R : Type*}
    [Fintype m] [DecidableEq m] [Field R] (hcard : Fintype.card m = 1) {a₀ : R} {a : m → R}
    {aₙ b₀ : R} {b : m → R} {bₙ μ : R} {v : m ⊕ Unit → R}
    (h : IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) μ v) :
    borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0 := by
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  rw [isPencilEigenpair_iff_sub_smul_mulVec_eq_zero] at h
  have hdet : (scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ).det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨v, h.1, h.2⟩
  rw [det_scalarBlockBorder_sub_smul, hcard, Nat.sub_self, pow_zero, neg_one_mul, neg_eq_zero]
    at hdet
  exact hdet

/-- When `2 ≤ Fintype.card m` and `b₀ ≠ 0`, `a₀ / b₀` is an explicit generalized eigenvalue of
`(scalarBlockBorder a₀ a aₙ, scalarBlockBorder b₀ b bₙ)`. -/
theorem exists_isPencilEigenpair_div_of_two_le_card {m R : Type*} [Fintype m] [DecidableEq m]
    [Field R] (hcard : 2 ≤ Fintype.card m) (a₀ : R) (a : m → R) (aₙ : R) {b₀ : R}
    (hb₀ : b₀ ≠ 0) (b : m → R) (bₙ : R) :
    ∃ v : m ⊕ Unit → R,
      IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) (a₀ / b₀) v := by
  have hsub : scalarBlockBorder a₀ a aₙ - (a₀ / b₀) • scalarBlockBorder b₀ b bₙ =
      scalarBlockBorder 0 (a - (a₀ / b₀) • b) (aₙ - (a₀ / b₀) * bₙ) := by
    rw [scalarBlockBorder_sub_smul, div_mul_cancel₀ _ hb₀, sub_self]
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_ne_zero_scalarBlockBorder_zero_mulVec_eq_zero hcard
    (a - (a₀ / b₀) • b) (aₙ - (a₀ / b₀) * bₙ)
  refine ⟨v, (isPencilEigenpair_iff_sub_smul_mulVec_eq_zero _ _ _ _).mpr ⟨hv_ne, ?_⟩⟩
  rwa [hsub]

/-- Any root `μ` of `Matrix.borderedPencilQuadEval` (with `[Nonempty m]`) is a generalized
eigenvalue of `(scalarBlockBorder a₀ a aₙ, scalarBlockBorder b₀ b bₙ)`. -/
theorem exists_isPencilEigenpair_of_borderedPencilQuadEval_eq_zero {m R : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Field R] {a₀ : R} {a : m → R} {aₙ b₀ : R} {b : m → R}
    {bₙ μ : R} (hμ : borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0) :
    ∃ v : m ⊕ Unit → R,
      IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) μ v := by
  have hdet : (scalarBlockBorder a₀ a aₙ - μ • scalarBlockBorder b₀ b bₙ).det = 0 := by
    rw [det_scalarBlockBorder_sub_smul, hμ, mul_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨v, (isPencilEigenpair_iff_sub_smul_mulVec_eq_zero _ _ _ _).mpr ⟨hv_ne, hv_mul⟩⟩

end Eigenpairs

/-! ### 5. Spectral Radius Bound and Positive Definiteness Stability -/

section SpectralRadiusAndPosDef

/-- Exact generalized spectral radius bound of `(scalarBlockBorder a₀ a aₙ,
scalarBlockBorder b₀ b bₙ)` when `scalarBlockBorder b₀ b bₙ` is positive definite. -/
def borderedPencilSpectralRadius {m : Type*} [Fintype m] (a₀ : ℝ) (a : m → ℝ) (aₙ b₀ : ℝ)
    (b : m → ℝ) (bₙ : ℝ) : ℝ :=
  max (|a₀| / b₀)
    ((|borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
        Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) /
      (-2 * borderedPencilCoeff0 b₀ b bₙ))

/-- Definitional equation for `Matrix.borderedPencilSpectralRadius`. -/
theorem borderedPencilSpectralRadius_def {m : Type*} [Fintype m] (a₀ : ℝ) (a : m → ℝ)
    (aₙ b₀ : ℝ) (b : m → ℝ) (bₙ : ℝ) :
    borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ =
      max (|a₀| / b₀)
        ((|borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
            Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) /
          (-2 * borderedPencilCoeff0 b₀ b bₙ)) := rfl

/-- Nonnegativity of `Matrix.borderedPencilSpectralRadius` when `0 < b₀`. -/
theorem borderedPencilSpectralRadius_nonneg {m : Type*} [Fintype m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (b : m → ℝ) (bₙ : ℝ) :
    0 ≤ borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ :=
  (div_nonneg (abs_nonneg a₀) hb₀.le).trans (le_max_left _ _)

/-- Nonnegativity of `Matrix.borderedPencilSpectralRadius` when `scalarBlockBorder b₀ b bₙ` is
positive definite and `m` is nonempty. -/
theorem borderedPencilSpectralRadius_nonneg_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    0 ≤ borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ :=
  borderedPencilSpectralRadius_nonneg a₀ a aₙ (posDef_scalarBlockBorder_iff.mp hB).1 b bₙ

private lemma abs_div_le_quad_bound_of_posDef {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    |a₀| / b₀ ≤
      (|borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
          Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) /
        (-2 * borderedPencilCoeff0 b₀ b bₙ) := by
  have hb₀ : 0 < b₀ := (posDef_scalarBlockBorder_iff.mp hB).1
  have hγ₀ : borderedPencilCoeff0 b₀ b bₙ < 0 := borderedPencilCoeff0_neg_of_posDef hB
  have hΔ : 0 ≤ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ :=
    borderedPencilDiscriminant_nonneg_of_posDef a₀ a aₙ hB
  have hQ : 0 ≤ borderedPencilQuadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀) := by
    rw [borderedPencilQuadEval_div_eq a₀ a aₙ hb₀.ne' b bₙ]
    exact dotProduct_self_nonneg_real _
  have hid := discrim_sub_sq_eq_neg_four_mul_quadEval a₀ a aₙ b₀ b bₙ (a₀ / b₀)
  have hsq :
      (2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀) +
          borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b) ^ 2 ≤
        (Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) ^ 2 := by
    rw [Real.sq_sqrt hΔ]
    nlinarith
  have habs_lin :
      |2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀) +
          borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| ≤
        Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
  have habs_term :
      |2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀)| ≤
        |borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
          Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ) := by
    have htri := abs_sub
      (2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀) + borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)
      (borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)
    rw [add_sub_cancel_right] at htri
    linarith
  have hneg2γ₀ : 0 < -2 * borderedPencilCoeff0 b₀ b bₙ := by linarith
  have hlhs : |2 * borderedPencilCoeff0 b₀ b bₙ * (a₀ / b₀)| =
      (-2 * borderedPencilCoeff0 b₀ b bₙ) * (|a₀| / b₀) := by
    rw [abs_mul, abs_div, abs_of_pos hb₀,
      abs_of_neg (by linarith : 2 * borderedPencilCoeff0 b₀ b bₙ < 0)]
    ring
  rw [hlhs] at habs_term
  exact (le_div_iff₀' hneg2γ₀).mpr habs_term

/-- **Quadratic collapse of `Matrix.borderedPencilSpectralRadius`** under `B.PosDef` (via Cauchy
interlacing of `a₀ / b₀` between the quadratic roots). -/
theorem borderedPencilSpectralRadius_eq_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ =
      (|borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
          Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) /
        (-2 * borderedPencilCoeff0 b₀ b bₙ) :=
  max_eq_right (abs_div_le_quad_bound_of_posDef a₀ a aₙ hB)

/-- **Spectral radius bound for generalized eigenpairs**: when `[Nonempty m]` and
`(scalarBlockBorder b₀ b bₙ).PosDef`, every generalized eigenvalue `μ` satisfies
`|μ| ≤ borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ`. -/
theorem abs_le_borderedPencilSpectralRadius_of_isPencilEigenpair {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {a₀ : ℝ} {a : m → ℝ} {aₙ b₀ : ℝ} {b : m → ℝ} {bₙ μ : ℝ}
    {v : m ⊕ Unit → ℝ} (hB : (scalarBlockBorder b₀ b bₙ).PosDef)
    (h : IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) μ v) :
    |μ| ≤ borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ := by
  have hb₀ : 0 < b₀ := (posDef_scalarBlockBorder_iff.mp hB).1
  have hγ₀ : borderedPencilCoeff0 b₀ b bₙ < 0 := borderedPencilCoeff0_neg_of_posDef hB
  have hΔ : 0 ≤ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ :=
    borderedPencilDiscriminant_nonneg_of_posDef a₀ a aₙ hB
  rcases eq_div_or_borderedPencilQuadEval_eq_zero_of_isPencilEigenpair hb₀.ne' h with
      rfl | hquad
  · rw [abs_div, abs_of_pos hb₀]
    exact le_max_left _ _
  · rw [borderedPencilQuadEval_def] at hquad
    have hmul : borderedPencilCoeff0 b₀ b bₙ * (μ * μ) +
        borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b * μ + borderedPencilCoeff2 a₀ a aₙ = 0 := by
      simpa only [← sq] using hquad
    have hdisc : discrim (borderedPencilCoeff0 b₀ b bₙ) (borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)
        (borderedPencilCoeff2 a₀ a aₙ) =
        Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ) *
          Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ) := by
      rw [discrim, ← borderedPencilDiscriminant_def, Real.mul_self_sqrt hΔ]
    have hroots := (quadratic_eq_zero_iff hγ₀.ne hdisc μ).mp hmul
    have hneg2 : 0 < -2 * borderedPencilCoeff0 b₀ b bₙ := by linarith
    have habs2 : |2 * borderedPencilCoeff0 b₀ b bₙ| = -2 * borderedPencilCoeff0 b₀ b bₙ := by
      rw [abs_of_neg (by linarith : 2 * borderedPencilCoeff0 b₀ b bₙ < 0)]; ring
    have hbound : |μ| ≤ (|borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b| +
        Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)) /
        (-2 * borderedPencilCoeff0 b₀ b bₙ) := by
      rcases hroots with rfl | rfl
      · rw [abs_div, habs2]
        refine div_le_div_of_nonneg_right ?_ hneg2.le
        have htri := abs_add_le (-borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)
          (Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ))
        rwa [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
      · rw [abs_div, habs2]
        refine div_le_div_of_nonneg_right ?_ hneg2.le
        have htri := abs_sub (-borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b)
          (Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ))
        rwa [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
    exact hbound.trans (le_max_right _ _)

/-- **Attainment of the bordered pencil spectral radius**: when `[Nonempty m]` and
`(scalarBlockBorder b₀ b bₙ).PosDef`, there exists a generalized eigenpair `(μ, v)` with
`|μ| = borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ`. -/
theorem exists_isPencilEigenpair_abs_eq_borderedPencilSpectralRadius {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef) :
    ∃ (μ : ℝ) (v : m ⊕ Unit → ℝ),
      IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ) μ v ∧
        |μ| = borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ := by
  have hγ₀ : borderedPencilCoeff0 b₀ b bₙ < 0 := borderedPencilCoeff0_neg_of_posDef hB
  have hΔ : 0 ≤ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ :=
    borderedPencilDiscriminant_nonneg_of_posDef a₀ a aₙ hB
  set γ₀ := borderedPencilCoeff0 b₀ b bₙ
  set γ₁ := borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b
  set γ₂ := borderedPencilCoeff2 a₀ a aₙ
  set sΔ := Real.sqrt (borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ)
  have hsΔ : 0 ≤ sΔ := Real.sqrt_nonneg _
  have hdisc : discrim γ₀ γ₁ γ₂ = sΔ * sΔ := by
    rw [discrim, ← borderedPencilDiscriminant_def, Real.mul_self_sqrt hΔ]
  have hR : borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = (|γ₁| + sΔ) / (-2 * γ₀) :=
    borderedPencilSpectralRadius_eq_of_posDef a₀ a aₙ hB
  by_cases hγ₁ : 0 ≤ γ₁
  · set μ : ℝ := (-γ₁ - sΔ) / (2 * γ₀)
    have hmul : γ₀ * (μ * μ) + γ₁ * μ + γ₂ = 0 :=
      (quadratic_eq_zero_iff hγ₀.ne hdisc μ).mpr (Or.inr rfl)
    have hquad : borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0 := by
      rw [borderedPencilQuadEval_def, sq]; exact hmul
    obtain ⟨v, hv⟩ := exists_isPencilEigenpair_of_borderedPencilQuadEval_eq_zero hquad
    refine ⟨μ, v, hv, ?_⟩
    rw [hR, abs_of_nonneg hγ₁]
    have hnum : -γ₁ - sΔ ≤ 0 := by linarith
    have hden : 2 * γ₀ < 0 := by linarith
    rw [abs_div, abs_of_nonpos hnum, abs_of_neg hden]
    ring_nf
  · push Not at hγ₁
    set μ : ℝ := (-γ₁ + sΔ) / (2 * γ₀)
    have hmul : γ₀ * (μ * μ) + γ₁ * μ + γ₂ = 0 :=
      (quadratic_eq_zero_iff hγ₀.ne hdisc μ).mpr (Or.inl rfl)
    have hquad : borderedPencilQuadEval a₀ a aₙ b₀ b bₙ μ = 0 := by
      rw [borderedPencilQuadEval_def, sq]; exact hmul
    obtain ⟨v, hv⟩ := exists_isPencilEigenpair_of_borderedPencilQuadEval_eq_zero hquad
    refine ⟨μ, v, hv, ?_⟩
    rw [hR, abs_of_neg hγ₁]
    have hnum : 0 ≤ -γ₁ + sΔ := by linarith
    have hden : 2 * γ₀ < 0 := by linarith
    rw [abs_div, abs_of_nonneg hnum, abs_of_neg hden]
    ring_nf

/-- **Positive definiteness under scaled isotropic bordered perturbations (`B + s • A`)**: if
`B = scalarBlockBorder b₀ b bₙ` is positive definite and
`|s| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ < 1`, then `(B + s • A).PosDef`. -/
theorem posDef_add_smul_scalarBlockBorder {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {a₀ : ℝ} {a : m → ℝ} {aₙ b₀ : ℝ} {b : m → ℝ} {bₙ s : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef)
    (hs : |s| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ < 1) :
    (scalarBlockBorder b₀ b bₙ + s • scalarBlockBorder a₀ a aₙ).PosDef := by
  by_cases hs0 : s = 0
  · simpa [hs0] using hB
  · rw [add_comm]
    refine (posDef_add_iff_forall_isPencilEigenpair hB
      ((isSymm_scalarBlockBorder a₀ a aₙ).smul s)).mpr fun lam v hv ↦ ?_
    have hv' : IsPencilEigenpair (scalarBlockBorder a₀ a aₙ) (scalarBlockBorder b₀ b bₙ)
        (lam / s) v := by
      rw [isPencilEigenpair_iff] at hv ⊢
      refine ⟨hv.1, ?_⟩
      rw [smul_mulVec] at hv
      have hscaled := congrArg (fun w ↦ s⁻¹ • w) hv.2
      rw [smul_smul, inv_mul_cancel₀ hs0, one_smul, smul_smul, ← div_eq_inv_mul] at hscaled
      exact hscaled
    have hle := abs_le_borderedPencilSpectralRadius_of_isPencilEigenpair hB hv'
    rw [abs_div] at hle
    have habs : |lam| < 1 := by
      have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg s)
      rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hs0)] at hmul
      exact hmul.trans_lt hs
    exact (abs_lt.mp habs).1

/-- **Positive definiteness under subtracted scaled isotropic bordered perturbations
(`B - s • A`)**: if `B = scalarBlockBorder b₀ b bₙ` is positive definite and
`|s| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ < 1`, then `(B - s • A).PosDef`. -/
theorem posDef_sub_smul_scalarBlockBorder {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {a₀ : ℝ} {a : m → ℝ} {aₙ b₀ : ℝ} {b : m → ℝ} {bₙ s : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef)
    (hs : |s| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ < 1) :
    (scalarBlockBorder b₀ b bₙ - s • scalarBlockBorder a₀ a aₙ).PosDef := by
  rw [sub_eq_add_neg, ← neg_smul]
  refine posDef_add_smul_scalarBlockBorder hB ?_
  simpa only [abs_neg] using hs

/-- **Critical-threshold sharpness** for `Matrix.posDef_add_smul_scalarBlockBorder`: whenever
`B.PosDef` and `0 < R = borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ`, there exists a critical
step `s` with `|s| * R = 1` such that `B + s • A` fails to be positive definite. -/
theorem not_posDef_add_smul_scalarBlockBorder_sharp {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (a₀ : ℝ) (a : m → ℝ) (aₙ : ℝ) {b₀ : ℝ} {b : m → ℝ} {bₙ : ℝ}
    (hB : (scalarBlockBorder b₀ b bₙ).PosDef)
    (hR : 0 < borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ) :
    ∃ s : ℝ, |s| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = 1 ∧
      ¬ (scalarBlockBorder b₀ b bₙ + s • scalarBlockBorder a₀ a aₙ).PosDef := by
  obtain ⟨μ, v, hv, hμ⟩ := exists_isPencilEigenpair_abs_eq_borderedPencilSpectralRadius
    a₀ a aₙ hB
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hμ; linarith
  refine ⟨-(μ⁻¹), ?_, fun hpd ↦ ?_⟩
  · rw [abs_neg, abs_inv, hμ, inv_mul_cancel₀ hR.ne']
  · have hquad := hpd.dotProduct_mulVec_pos hv.ne_zero
    rw [star_trivial, add_mulVec, smul_mulVec, hv.mulVec_eq, smul_smul, neg_mul,
      inv_mul_cancel₀ hμ_ne, neg_one_smul, add_neg_cancel, dotProduct_zero] at hquad
    exact lt_irrefl 0 hquad

end SpectralRadiusAndPosDef

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity and critical-threshold sharpness witness on `Fin 2 ⊕ Unit`**:
for `B = scalarBlockBorder 3 ![1, 2] 3` and `A = scalarBlockBorder 3 ![2, 1] 0`, `B.PosDef` holds
with `B.det = 12`, `γ₀ = -4`, `γ₁ = 1`, `γ₂ = 5`, `Δ = 81`, and `R = 5 / 4`; both the scalar mode
`μ = 1` and the extreme mode `μ = 5 / 4` are generalized eigenpairs, `(B ± (1 / 2) • A).PosDef`
holds strictly inside the radius `|s| * R < 1`, and `B + (-4 / 5) • A` fails `PosDef` at the
critical threshold `|s| * R = 1`. -/
theorem borderedPencil_fin_two_witness :
    let a₀ : ℝ := 3
    let a : Fin 2 → ℝ := ![2, 1]
    let aₙ : ℝ := 0
    let b₀ : ℝ := 3
    let b : Fin 2 → ℝ := ![1, 2]
    let bₙ : ℝ := 3
    let A := scalarBlockBorder a₀ a aₙ
    let B := scalarBlockBorder b₀ b bₙ
    Nontrivial (Fin 2 ⊕ Unit) ∧ B.PosDef ∧ B.det = 12 ∧
      borderedPencilCoeff0 b₀ b bₙ = -4 ∧ borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b = 1 ∧
      borderedPencilCoeff2 a₀ a aₙ = 5 ∧ borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ = 81 ∧
      borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = 5 / 4 ∧
      IsPencilEigenpair A B 1 (Sum.elim ![1, 1] (fun _ ↦ 0)) ∧
      ¬ IsPencilEigenpair A B 2 (Sum.elim ![1, 1] (fun _ ↦ 0)) ∧
      (∃ v : Fin 2 ⊕ Unit → ℝ, IsPencilEigenpair A B (5 / 4) v) ∧
      (B + (1 / 2 : ℝ) • A).PosDef ∧ (B - (1 / 2 : ℝ) • A).PosDef ∧
      |(-4 / 5 : ℝ)| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = 1 ∧
      ¬ (B + (-4 / 5 : ℝ) • A).PosDef := by
  dsimp only
  set a₀ : ℝ := 3
  set a : Fin 2 → ℝ := ![2, 1]
  set aₙ : ℝ := 0
  set b₀ : ℝ := 3
  set b : Fin 2 → ℝ := ![1, 2]
  set bₙ : ℝ := 3
  set A := scalarBlockBorder a₀ a aₙ
  set B := scalarBlockBorder b₀ b bₙ
  have hB : B.PosDef := by
    rw [posDef_scalarBlockBorder_iff]
    norm_num [b₀, b, bₙ, dotProduct, Fin.sum_univ_two]
  have hdet : B.det = 12 := by
    rw [det_scalarBlockBorder]
    norm_num [b₀, b, bₙ, dotProduct, Fin.sum_univ_two]
  have hγ₀ : borderedPencilCoeff0 b₀ b bₙ = -4 := by
    rw [borderedPencilCoeff0_def]
    norm_num [b₀, b, bₙ, dotProduct, Fin.sum_univ_two]
  have hγ₁ : borderedPencilCoeff1 a₀ aₙ a b₀ bₙ b = 1 := by
    rw [borderedPencilCoeff1_def]
    norm_num [a₀, a, aₙ, b₀, b, bₙ, dotProduct, Fin.sum_univ_two]
  have hγ₂ : borderedPencilCoeff2 a₀ a aₙ = 5 := by
    rw [borderedPencilCoeff2_def]
    norm_num [a₀, a, aₙ, dotProduct, Fin.sum_univ_two]
  have hΔ : borderedPencilDiscriminant a₀ a aₙ b₀ b bₙ = 81 := by
    rw [borderedPencilDiscriminant_def, hγ₀, hγ₁, hγ₂]
    norm_num
  have hR : borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = 5 / 4 := by
    rw [borderedPencilSpectralRadius_def, hγ₀, hγ₁, hΔ]
    have hsqrt : Real.sqrt 81 = 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [a₀, b₀]
  have hv1 : IsPencilEigenpair A B 1 (Sum.elim ![1, 1] (fun _ ↦ 0)) := by
    rw [isPencilEigenpair_iff]
    refine ⟨fun h0 ↦ by simpa using congrFun h0 (Sum.inl 0), ?_⟩
    rw [scalarBlockBorder_mulVec, scalarBlockBorder_mulVec]
    ext (i | _)
    · fin_cases i <;> simp [a₀, b₀]
    · simp [a, b, dotProduct, Fin.sum_univ_two]; norm_num
  have hv2 : ¬ IsPencilEigenpair A B 2 (Sum.elim ![1, 1] (fun _ ↦ 0)) := by
    rw [isPencilEigenpair_iff]
    rintro ⟨_, hmul⟩
    have h0 := congrFun hmul (Sum.inl 0)
    rw [scalarBlockBorder_mulVec, scalarBlockBorder_mulVec] at h0
    simp [a₀, b₀] at h0
  have hQ54 : borderedPencilQuadEval a₀ a aₙ b₀ b bₙ (5 / 4) = 0 := by
    rw [borderedPencilQuadEval_def, hγ₀, hγ₁, hγ₂]
    norm_num
  have hv54 : ∃ v : Fin 2 ⊕ Unit → ℝ, IsPencilEigenpair A B (5 / 4) v :=
    exists_isPencilEigenpair_of_borderedPencilQuadEval_eq_zero hQ54
  have hadd : (B + (1 / 2 : ℝ) • A).PosDef :=
    posDef_add_smul_scalarBlockBorder hB (by rw [hR]; norm_num)
  have hsub : (B - (1 / 2 : ℝ) • A).PosDef :=
    posDef_sub_smul_scalarBlockBorder hB (by rw [hR]; norm_num)
  have hcrit_eq : |(-4 / 5 : ℝ)| * borderedPencilSpectralRadius a₀ a aₙ b₀ b bₙ = 1 := by
    rw [hR]; norm_num
  have hcrit_not : ¬ (B + (-4 / 5 : ℝ) • A).PosDef := by
    intro hpd
    obtain ⟨v, hv⟩ := hv54
    have hquad := hpd.dotProduct_mulVec_pos hv.ne_zero
    rw [star_trivial, add_mulVec, smul_mulVec, hv.mulVec_eq, smul_smul,
      show (-4 / 5 : ℝ) * (5 / 4) = -1 by norm_num, neg_one_smul, add_neg_cancel,
      dotProduct_zero] at hquad
    exact lt_irrefl 0 hquad
  exact ⟨inferInstance, hB, hdet, hγ₀, hγ₁, hγ₂, hΔ, hR, hv1, hv2, hv54, hadd, hsub, hcrit_eq,
    hcrit_not⟩

/-- **PosDef and card-threshold obstruction witnesses**:
1. On `Fin 2 ⊕ Unit`, `b₀ = 3, b = ![2, 3], bₙ = 3` violates `b ⬝ᵥ b < b₀ * bₙ` (`13 > 9`) and fails
   `PosDef`.
2. On `Fin 1 ⊕ Unit`, `scalarBlockBorder 3 ![1] 3` is positive definite, yet `a₀ / b₀ = 1` is not a
   generalized eigenvalue of `(scalarBlockBorder 3 ![2] 0, scalarBlockBorder 3 ![1] 3)`, showing
   that `2 ≤ Fintype.card m` cannot be dropped from
   `exists_isPencilEigenpair_div_of_two_le_card`. -/
theorem borderedPencil_obstruction_witness :
    Nontrivial (Fin 2 ⊕ Unit) ∧ ¬ (scalarBlockBorder (3 : ℝ) ![2, 3] 3).PosDef ∧
      Nontrivial (Fin 1 ⊕ Unit) ∧ (scalarBlockBorder (3 : ℝ) ![1] 3).PosDef ∧
      ¬ ∃ v : Fin 1 ⊕ Unit → ℝ,
        IsPencilEigenpair (scalarBlockBorder (3 : ℝ) ![2] 0)
          (scalarBlockBorder (3 : ℝ) ![1] 3) 1 v := by
  refine ⟨inferInstance, ?_, inferInstance, ?_, ?_⟩
  · rw [posDef_scalarBlockBorder_iff]; norm_num [dotProduct, Fin.sum_univ_two]
  · rw [posDef_scalarBlockBorder_iff]; norm_num [dotProduct]
  · rintro ⟨v, hv⟩
    have hq := borderedPencilQuadEval_eq_zero_of_isPencilEigenpair_of_card_eq_one
      (Fintype.card_fin 1) hv
    rw [borderedPencilQuadEval_eq_sub] at hq
    norm_num [dotProduct] at hq

end Witnesses

end Matrix

end
