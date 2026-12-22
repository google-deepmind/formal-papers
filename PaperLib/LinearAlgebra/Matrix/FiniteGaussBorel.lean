module

public import PaperLib.LinearAlgebra.Determinant.TridiagonalFactorization
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Nonsymmetric Gauss–Borel (`LDU`) Factorization and Leading Principal Minors

Finite-dimensional nonsymmetric Gauss–Borel (`LDU`) factorization `M = L * diagonal d * U` over
commutative rings and fields, linking unit-lower-triangular and upper-unitriangular matrix groups,
strict triangular nilpotency and Neumann inversion over general rings, leading principal
submatrices and minors along `Fin.castLE`, uniqueness and symmetric `LDLT` reduction, explicit
full and truncated inverse formulas, unconditional block bordering with Schur-complement factor,
and the exact existence criterion via invertibility of all leading principal minors (under standard
Lean axioms).

## Main declarations

* `Matrix.IsUpperUnitriangular.apply_of_lt`, `Matrix.IsUnitLowerTriangular.ext`,
  `Matrix.IsUnitLowerTriangular.map`, `Matrix.IsUnitLowerTriangular.pow`,
  `Matrix.isUpperUnitriangular_transpose_iff_isUnitLowerTriangular`,
  `Matrix.isUnitLowerTriangular_transpose_iff_isUpperUnitriangular`,
  `Matrix.IsUpperUnitriangular.mul_inv`, `Matrix.IsUpperUnitriangular.inv_mul`.
* `Matrix.pow_apply_eq_zero_of_isLowerTriangular_of_diag_eq_zero`,
  `Matrix.pow_card_eq_zero_of_isLowerTriangular_of_diag_eq_zero`,
  `Matrix.isNilpotent_of_isLowerTriangular_of_diag_eq_zero`,
  `Matrix.IsUnitLowerTriangular.isNilpotent_sub_one`, `Matrix.strict_upper_pow_apply_eq_zero`,
  `Matrix.strict_upper_pow_eq_zero`, `Matrix.strict_upper_one_add_mul_neumann`,
  `Matrix.strict_upper_neumann_mul_one_add`, `Matrix.strict_upper_isUpperUnitriangular_neumann`,
  `Matrix.strict_upper_ringInverse_one_add`, `Matrix.strict_upper_inv_one_add`,
  `Matrix.strict_lower_pow_apply_eq_zero`, `Matrix.strict_lower_pow_eq_zero`,
  `Matrix.strict_lower_one_add_mul_neumann`, `Matrix.strict_lower_neumann_mul_one_add`,
  `Matrix.strict_lower_isUnitLowerTriangular_neumann`, `Matrix.strict_lower_ringInverse_one_add`,
  `Matrix.strict_lower_inv_one_add`, `Matrix.IsUpperUnitriangular.ringInverse_eq_neumann`,
  `Matrix.IsUpperUnitriangular.inv_eq_neumann`,
  `Matrix.IsUnitLowerTriangular.ringInverse_eq_neumann`,
  `Matrix.IsUnitLowerTriangular.inv_eq_neumann`.
* `Matrix.leadingPrincipalSubmatrix_nested`,
  `Matrix.leadingPrincipalMinor_leadingPrincipalSubmatrix`,
  `Matrix.IsUnitLowerTriangular.leadingPrincipalSubmatrix`,
  `Matrix.IsUpperUnitriangular.leadingPrincipalSubmatrix`,
  `Matrix.IsUnitLowerTriangular.leadingPrincipalMinor_eq_one`,
  `Matrix.IsUpperUnitriangular.leadingPrincipalMinor_eq_one`,
  `Matrix.IsUnitLowerTriangular.leadingPrincipalSubmatrix_inv`,
  `Matrix.IsUpperUnitriangular.leadingPrincipalSubmatrix_inv`.
* `Matrix.IsGaussBorel`, `Matrix.isGaussBorel_def`, `Matrix.isGaussBorel_iff`,
  `Matrix.isGaussBorel_one`, `Matrix.isGaussBorel_diagonal`, `Matrix.IsGaussBorel.map`,
  `Matrix.IsGaussBorel.transpose`, `Matrix.IsGaussBorel.leadingPrincipalSubmatrix`,
  `Matrix.IsGaussBorel.det_eq_prod`, `Matrix.IsGaussBorel.leadingPrincipalMinor_eq_prod`,
  `Matrix.IsGaussBorel.diag_eq_div_leadingPrincipalMinor`, `Matrix.IsGaussBorel.isUnit_det`,
  `Matrix.IsGaussBorel.isUnit`, `Matrix.IsGaussBorel.isUnit_leadingPrincipalMinor`,
  `Matrix.IsGaussBorel.inv_eq`, `Matrix.IsGaussBorel.inv_eq_mul_diagonal_inv_mul`,
  `Matrix.IsGaussBorel.leadingPrincipalSubmatrix_inv`.
* `Matrix.eq_one_of_isUnitLowerTriangular_mul_diagonal_eq`, `Matrix.IsGaussBorel.unique`,
  `Matrix.IsGaussBorel.upper_eq_transpose_of_isSymm`,
  `Matrix.IsGaussBorel.lower_eq_transpose_of_isSymm`,
  `Matrix.IsGaussBorel.isSymm_iff_upper_eq_transpose`.
* `Matrix.gbBorderLower`, `Matrix.gbBorderUpper`,
  `Matrix.border_schur_of_leadingPrincipalSubmatrix`,
  `Matrix.exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor`,
  `Matrix.existsUnique_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor`,
  `Matrix.exists_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero`,
  `Matrix.existsUnique_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero`,
  `Matrix.PosDef.exists_isGaussBorel`.
* `Matrix.isGaussBorel_nonsymm_fin_two_rat`, `Matrix.exists_nonsymm_isGaussBorel_fin_two_rat`,
  `Matrix.isUnit_and_not_exists_isGaussBorel_swap_fin_two_rat`.

## References

* Manuel Mañas, Miguel Rojas, JianWen Wu, *Bivariate multiple orthogonal polynomials of mixed
  type on the step-line*, arXiv:2507.17694 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Unitriangular transpose duality, strict triangular nilpotency, and Neumann inverses -/

section UnitriangularTranspose

variable {m R : Type*}

section Basic

variable [LT m] [Zero R] [One R]

/-- Strictly sub-diagonal entries (`j < i`) of an upper-unitriangular matrix vanish. -/
theorem IsUpperUnitriangular.apply_of_lt {U : Matrix m m R}
    (hU : U.IsUpperUnitriangular) {i j : m} (hji : j < i) : U i j = 0 :=
  hU.isUpperTriangular hji

/-- `Lᵀ` is upper unitriangular if and only if `L` is unit lower triangular. -/
@[simp, grind =]
theorem isUpperUnitriangular_transpose_iff_isUnitLowerTriangular (L : Matrix m m R) :
    Lᵀ.IsUpperUnitriangular ↔ L.IsUnitLowerTriangular :=
  ⟨fun h ↦ transpose_transpose L ▸ h.transpose, IsUnitLowerTriangular.transpose⟩

/-- `Uᵀ` is unit lower triangular if and only if `U` is upper unitriangular. -/
@[simp, grind =]
theorem isUnitLowerTriangular_transpose_iff_isUpperUnitriangular (U : Matrix m m R) :
    Uᵀ.IsUnitLowerTriangular ↔ U.IsUpperUnitriangular :=
  ⟨fun h ↦ transpose_transpose U ▸ h.transpose, IsUpperUnitriangular.transpose⟩

/-- Applying a zero- and one-preserving map entrywise preserves unit-lower-triangular matrices. -/
theorem IsUnitLowerTriangular.map {S F : Type*} [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F)
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) :
    (L.map f).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def (L.map f)).mpr
    ⟨hL.isLowerTriangular.map f, fun i ↦ by simp [hL.apply_diag i]⟩

end Basic

/-- Two unit-lower-triangular matrices over a linear order are equal if their entries strictly
below the diagonal agree. -/
theorem IsUnitLowerTriangular.ext [LinearOrder m] [Zero R] [One R] {L₁ L₂ : Matrix m m R}
    (h₁ : L₁.IsUnitLowerTriangular) (h₂ : L₂.IsUnitLowerTriangular)
    (h : ∀ i j, j < i → L₁ i j = L₂ i j) : L₁ = L₂ := by
  rw [← transpose_inj]
  exact h₁.transpose.ext h₂.transpose fun i j hij ↦ h j i hij

/-- Subtracting the identity from a unit-lower-triangular matrix yields a lower-triangular
matrix. -/
theorem IsUnitLowerTriangular.isLowerTriangular_sub_one [Preorder m] [DecidableEq m]
    [AddGroupWithOne R] {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) :
    (L - 1).IsLowerTriangular := fun i j hij ↦ by
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [Matrix.sub_apply, hL.apply_of_lt hij', one_apply_ne hij'.ne, sub_zero]

/-- Diagonal entries of `L - 1` vanish whenever `L` is unit lower triangular. -/
theorem IsUnitLowerTriangular.sub_one_apply_diag [LT m] [DecidableEq m] [AddGroupWithOne R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) (i : m) : (L - 1) i i = 0 := by
  rw [Matrix.sub_apply, hL.apply_diag i, one_apply_eq, sub_self]

/-- Every natural power of a unit-lower-triangular matrix is unit lower triangular. -/
theorem IsUnitLowerTriangular.pow [Fintype m] [LinearOrder m] [Semiring R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) (k : ℕ) :
    (L ^ k).IsUnitLowerTriangular := by
  induction k with
  | zero => exact isUnitLowerTriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul hL

section CommRing

variable [Fintype m] [LinearOrder m] [CommRing R] {U : Matrix m m R}

/-- Right-inverse identity `U * U⁻¹ = 1` for an upper-unitriangular matrix over a commutative
ring. -/
theorem IsUpperUnitriangular.mul_inv (hU : U.IsUpperUnitriangular) : U * U⁻¹ = 1 :=
  mul_nonsing_inv U hU.isUnit_det

/-- Left-inverse identity `U⁻¹ * U = 1` for an upper-unitriangular matrix over a commutative
ring. -/
theorem IsUpperUnitriangular.inv_mul (hU : U.IsUpperUnitriangular) : U⁻¹ * U = 1 :=
  nonsing_inv_mul U hU.isUnit_det

end CommRing

end UnitriangularTranspose

section LowerNilpotency

variable {m R S : Type*}

/-- Entries `(M ^ k) i j` with `i < j + k` vanish for any lower-triangular matrix `M` over a
semiring whose diagonal entries vanish. -/
theorem pow_apply_eq_zero_of_isLowerTriangular_of_diag_eq_zero {n : ℕ} [Semiring S]
    {M : Matrix (Fin n) (Fin n) S} (htri : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 0)
    (k : ℕ) (i j : Fin n) (hij : i.val < j.val + k) : (M ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    exact one_apply_ne (Fin.ne_of_lt hij)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_ge r.val j.val with hrj | hjr
    · rw [htri (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr hrj)), mul_zero]
    · rcases eq_or_lt_of_le (Fin.le_def.mpr hjr) with rfl | hjr'
      · rw [hdiag j, mul_zero]
      · have hir : i.val < r.val + k := by omega
        rw [ih i r hir, zero_mul]

/-- Any lower-triangular matrix over a finite linearly ordered index set and a semiring with
vanishing diagonal satisfies `M ^ Fintype.card m = 0`. -/
theorem pow_card_eq_zero_of_isLowerTriangular_of_diag_eq_zero [Fintype m] [LinearOrder m]
    [Semiring S] {M : Matrix m m S} (htri : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 0) :
    M ^ Fintype.card m = 0 := by
  let e : m ≃o Fin (Fintype.card m) := (Fintype.orderIsoFinOfCardEq m rfl).symm
  let φ := Matrix.reindexAlgEquiv ℕ S e.toEquiv
  have htri' : (φ M).IsLowerTriangular := fun i j hij ↦ by
    have hij' : e.symm i < e.symm j := e.symm.strictMono (OrderDual.toDual_lt_toDual.mp hij)
    simpa [φ, Matrix.coe_reindexAlgEquiv] using htri (OrderDual.toDual_lt_toDual.mpr hij')
  have hdiag' : ∀ i, (φ M) i i = 0 := fun i ↦ by
    simpa [φ, Matrix.coe_reindexAlgEquiv] using hdiag (e.symm i)
  have hpow0 : (φ M) ^ Fintype.card m = 0 := by
    ext i j
    exact pow_apply_eq_zero_of_isLowerTriangular_of_diag_eq_zero htri' hdiag' (Fintype.card m)
      i j (lt_of_lt_of_le i.isLt (Nat.le_add_left (Fintype.card m) j.val))
  exact φ.injective (by rw [map_pow, hpow0, map_zero])

/-- Any lower-triangular matrix over a finite linearly ordered index set and a semiring with
vanishing diagonal is nilpotent. -/
theorem isNilpotent_of_isLowerTriangular_of_diag_eq_zero [Fintype m] [LinearOrder m]
    [Semiring S] {M : Matrix m m S} (htri : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 0) :
    _root_.IsNilpotent M :=
  ⟨Fintype.card m, pow_card_eq_zero_of_isLowerTriangular_of_diag_eq_zero htri hdiag⟩

/-- `L - 1` is nilpotent for any unit-lower-triangular matrix `L` over a ring. -/
theorem IsUnitLowerTriangular.isNilpotent_sub_one [Fintype m] [LinearOrder m] [Ring R]
    {L : Matrix m m R} (hL : L.IsUnitLowerTriangular) : _root_.IsNilpotent (L - 1) :=
  isNilpotent_of_isLowerTriangular_of_diag_eq_zero hL.isLowerTriangular_sub_one
    hL.sub_one_apply_diag

/-- Diagonal entries of `M ^ k` equal `M i i ^ k` for lower-triangular `M` over a semiring. -/
theorem pow_apply_diag_of_isLowerTriangular [Fintype m] [DecidableEq m] [LinearOrder m]
    [Semiring S] {M : Matrix m m S} (hM : M.IsLowerTriangular) (k : ℕ) (i : m) :
    (M ^ k) i i = M i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_diag_of_isLowerTriangular (Matrix.BlockTriangular.pow hM k) hM i,
      ih, pow_succ]

/-- Truncated geometric sum `∑ j ∈ Finset.range k, M ^ j` is unit lower triangular whenever `M` is
lower triangular with zero diagonal and `k > 0` on nonempty index sets. -/
theorem isUnitLowerTriangular_geom_sum_of_isLowerTriangular_of_diag_eq_zero [Fintype m]
    [DecidableEq m] [LinearOrder m] [Semiring S] {M : Matrix m m S} (hM : M.IsLowerTriangular)
    (hdiag : ∀ i, M i i = 0) {k : ℕ} (hk : Nonempty m → 0 < k) :
    (∑ j ∈ Finset.range k, M ^ j).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun r _ ↦ Matrix.BlockTriangular.pow hM r hij
  · simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single 0 ?_ fun h0 ↦
        False.elim (h0 (Finset.mem_range.mpr (hk ⟨i⟩)))]
    · simp
    · intro r _ hr
      rw [pow_apply_diag_of_isLowerTriangular hM r i, hdiag i, zero_pow hr]

/-- The full truncated geometric sum `∑ j ∈ Finset.range (Fintype.card m), M ^ j` is unit lower
triangular whenever `M` is lower triangular with zero diagonal. -/
theorem isUnitLowerTriangular_geom_sum_card_of_isLowerTriangular_of_diag_eq_zero [Fintype m]
    [DecidableEq m] [LinearOrder m] [Semiring S] {M : Matrix m m S} (hM : M.IsLowerTriangular)
    (hdiag : ∀ i, M i i = 0) :
    (∑ j ∈ Finset.range (Fintype.card m), M ^ j).IsUnitLowerTriangular :=
  isUnitLowerTriangular_geom_sum_of_isLowerTriangular_of_diag_eq_zero hM hdiag
    fun _ ↦ Fintype.card_pos

end LowerNilpotency

section StrictTriangularNeumann

private lemma neg_pow_eq_zsmul_pow {A : Type*} [Ring A] (x : A) (k : ℕ) :
    (-x) ^ k = (-1 : ℤ) ^ k • x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_neg, ← neg_one_zsmul (x ^ k * x), ← mul_zsmul,
      ← pow_succ, ← pow_succ]

section StrictlyUpper

variable {n : ℕ} {R : Type*}

/-- A strictly upper-triangular matrix (`j ≤ i → N i j = 0`) is upper triangular. -/
theorem strict_upper_isUpperTriangular [Zero R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : N.IsUpperTriangular :=
  fun i j hji ↦ hN i j hji.le

/-- Every diagonal entry of a strictly upper-triangular matrix vanishes. -/
theorem strict_upper_diag_eq_zero [Zero R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) (i : Fin n) : N i i = 0 :=
  hN i i le_rfl

/-- Adding the identity matrix to a strictly upper-triangular matrix yields an upper-unitriangular
matrix. -/
theorem strict_upper_isUpperUnitriangular_one_add [AddZeroClass R] [One R]
    {N : Matrix (Fin n) (Fin n) R} (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (1 + N).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).mpr
    ⟨fun i j hji ↦ by change j < i at hji; simp [one_apply_ne hji.ne', hN i j hji.le],
     fun i ↦ by simp [hN i i le_rfl]⟩

/-- For strictly upper-triangular `N : Matrix (Fin n) (Fin n) R` over a semiring, `(N ^ m) i j = 0`
whenever `j < i + m`. -/
theorem strict_upper_pow_apply_eq_zero [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) (m : ℕ) (i j : Fin n) (hji : j.val < i.val + m) :
    (N ^ m) i j = 0 :=
  pow_apply_eq_zero_of_isUpperTriangular_of_diag_eq_zero (strict_upper_isUpperTriangular hN)
    (strict_upper_diag_eq_zero hN) m i j hji

/-- Any strictly upper-triangular `n × n` matrix over a semiring satisfies `N ^ n = 0`. -/
theorem strict_upper_pow_eq_zero [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strict_upper_pow_apply_eq_zero hN n i j (lt_of_lt_of_le j.isLt (Nat.le_add_left n i.val))

/-- Any strictly upper-triangular `n × n` matrix over a semiring is nilpotent. -/
theorem strict_upper_isNilpotent [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : _root_.IsNilpotent N :=
  ⟨n, strict_upper_pow_eq_zero hN⟩

section Ring

variable [Ring R] {N : Matrix (Fin n) (Fin n) R}

/-- Right Neumann-inverse identity `(1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1) = 1` for
strictly upper-triangular `N` over a ring. -/
theorem strict_upper_one_add_mul_neumann (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) = 1 := by
  calc
    (1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val)
      = (1 - (-N)) * ∑ m ∈ Finset.range n, (-N) ^ m := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m • N ^ m) n, sub_neg_eq_add]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ (neg_pow_eq_zsmul_pow N m).symm
    _ = 1 - (-N) ^ n := mul_neg_geom_sum (-N) n
    _ = 1 := by rw [neg_pow_eq_zsmul_pow, strict_upper_pow_eq_zero hN, smul_zero, sub_zero]

/-- Left Neumann-inverse identity `(∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1) * (1 + N) = 1` for
strictly upper-triangular `N` over a ring. -/
theorem strict_upper_neumann_mul_one_add (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) * (1 + N) = 1 := by
  calc
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) * (1 + N)
      = (∑ m ∈ Finset.range n, (-N) ^ m) * (1 - (-N)) := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m • N ^ m) n, sub_neg_eq_add]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ (neg_pow_eq_zsmul_pow N m).symm
    _ = 1 - (-N) ^ n := geom_sum_mul_neg (-N) n
    _ = 1 := by rw [neg_pow_eq_zsmul_pow, strict_upper_pow_eq_zero hN, smul_zero, sub_zero]

/-- The Neumann inverse `∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` of `1 + N` is upper
unitriangular whenever `N` is strictly upper triangular. -/
theorem strict_upper_isUpperUnitriangular_neumann (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [strict_upper_pow_apply_eq_zero hN m.val i j (lt_of_lt_of_le hji (Nat.le_add_right _ _)),
      smul_zero]
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_eq_single ⟨0, i.pos⟩ ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    · simp
    · intro m _ hm
      have hm0 : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
      rw [strict_upper_pow_apply_eq_zero hN m.val i i (Nat.lt_add_of_pos_right hm0), smul_zero]

/-- `1 + N` is a unit in `Matrix (Fin n) (Fin n) R` over any ring whenever `N` is strictly upper
triangular. -/
theorem strict_upper_isUnit_one_add (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    IsUnit (1 + N) :=
  isUnit_iff_exists_and_exists.mpr
    ⟨⟨_, strict_upper_one_add_mul_neumann hN⟩, ⟨_, strict_upper_neumann_mul_one_add hN⟩⟩

/-- Explicit ring inverse `Ring.inverse (1 + N) = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` for
strictly upper-triangular `N` over any ring. -/
theorem strict_upper_ringInverse_one_add (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    Ring.inverse (1 + N) = ∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val :=
  (strict_upper_isUnit_one_add hN).mul_left_cancel
    ((Ring.mul_inverse_cancel (1 + N) (strict_upper_isUnit_one_add hN)).trans
      (strict_upper_one_add_mul_neumann hN).symm)

/-- Over any ring, `Ring.inverse (1 + N)` is upper unitriangular whenever `N` is strictly upper
triangular. -/
theorem strict_upper_isUpperUnitriangular_ringInverse_one_add
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (Ring.inverse (1 + N)).IsUpperUnitriangular := by
  rw [strict_upper_ringInverse_one_add hN]
  exact strict_upper_isUpperUnitriangular_neumann hN

end Ring

/-- Explicit inverse `(1 + N)⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` over any commutative
ring for strictly upper-triangular `N`. -/
theorem strict_upper_inv_one_add [CommRing R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (1 + N)⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val :=
  inv_eq_right_inv (strict_upper_one_add_mul_neumann hN)

end StrictlyUpper

section StrictlyLower

variable {n : ℕ} {R : Type*}

/-- A strictly lower-triangular matrix (`i ≤ j → N i j = 0`) is lower triangular. -/
theorem strict_lower_isLowerTriangular [Zero R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) : N.IsLowerTriangular :=
  fun i j hij ↦ hN i j (OrderDual.toDual_lt_toDual.mp hij).le

/-- Every diagonal entry of a strictly lower-triangular matrix vanishes. -/
theorem strict_lower_diag_eq_zero [Zero R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) (i : Fin n) : N i i = 0 :=
  hN i i le_rfl

/-- Adding the identity matrix to a strictly lower-triangular matrix yields a unit-lower-triangular
matrix. -/
theorem strict_lower_isUnitLowerTriangular_one_add [AddZeroClass R] [One R]
    {N : Matrix (Fin n) (Fin n) R} (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (1 + N).IsUnitLowerTriangular :=
  (isUnitLowerTriangular_def _).mpr
    ⟨fun i j hij ↦ by
        have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
        simp [one_apply_ne hij'.ne, hN i j hij'.le],
     fun i ↦ by simp [hN i i le_rfl]⟩

/-- For strictly lower-triangular `N : Matrix (Fin n) (Fin n) R` over a semiring, `(N ^ m) i j = 0`
whenever `i < j + m`. -/
theorem strict_lower_pow_apply_eq_zero [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) (m : ℕ) (i j : Fin n) (hij : i.val < j.val + m) :
    (N ^ m) i j = 0 :=
  pow_apply_eq_zero_of_isLowerTriangular_of_diag_eq_zero (strict_lower_isLowerTriangular hN)
    (strict_lower_diag_eq_zero hN) m i j hij

/-- Any strictly lower-triangular `n × n` matrix over a semiring satisfies `N ^ n = 0`. -/
theorem strict_lower_pow_eq_zero [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strict_lower_pow_apply_eq_zero hN n i j (lt_of_lt_of_le i.isLt (Nat.le_add_left n j.val))

/-- Any strictly lower-triangular `n × n` matrix over a semiring is nilpotent. -/
theorem strict_lower_isNilpotent [Semiring R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) : _root_.IsNilpotent N :=
  ⟨n, strict_lower_pow_eq_zero hN⟩

section Ring

variable [Ring R] {N : Matrix (Fin n) (Fin n) R}

/-- Right Neumann-inverse identity `(1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1) = 1` for
strictly lower-triangular `N` over a ring. -/
theorem strict_lower_one_add_mul_neumann (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) = 1 := by
  calc
    (1 + N) * (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val)
      = (1 - (-N)) * ∑ m ∈ Finset.range n, (-N) ^ m := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m • N ^ m) n, sub_neg_eq_add]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ (neg_pow_eq_zsmul_pow N m).symm
    _ = 1 - (-N) ^ n := mul_neg_geom_sum (-N) n
    _ = 1 := by rw [neg_pow_eq_zsmul_pow, strict_lower_pow_eq_zero hN, smul_zero, sub_zero]

/-- Left Neumann-inverse identity `(∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1) * (1 + N) = 1` for
strictly lower-triangular `N` over a ring. -/
theorem strict_lower_neumann_mul_one_add (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) * (1 + N) = 1 := by
  calc
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val) * (1 + N)
      = (∑ m ∈ Finset.range n, (-N) ^ m) * (1 - (-N)) := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m • N ^ m) n, sub_neg_eq_add]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ (neg_pow_eq_zsmul_pow N m).symm
    _ = 1 - (-N) ^ n := geom_sum_mul_neg (-N) n
    _ = 1 := by rw [neg_pow_eq_zsmul_pow, strict_lower_pow_eq_zero hN, smul_zero, sub_zero]

/-- The Neumann inverse `∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` of `1 + N` is unit lower
triangular whenever `N` is strictly lower triangular. -/
theorem strict_lower_isUnitLowerTriangular_neumann (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [strict_lower_pow_apply_eq_zero hN m.val i j (lt_of_lt_of_le hij' (Nat.le_add_right _ _)),
      smul_zero]
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_eq_single ⟨0, i.pos⟩ ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    · simp
    · intro m _ hm
      have hm0 : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
      rw [strict_lower_pow_apply_eq_zero hN m.val i i (Nat.lt_add_of_pos_right hm0), smul_zero]

/-- `1 + N` is a unit in `Matrix (Fin n) (Fin n) R` over any ring whenever `N` is strictly lower
triangular. -/
theorem strict_lower_isUnit_one_add (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    IsUnit (1 + N) :=
  isUnit_iff_exists_and_exists.mpr
    ⟨⟨_, strict_lower_one_add_mul_neumann hN⟩, ⟨_, strict_lower_neumann_mul_one_add hN⟩⟩

/-- Explicit ring inverse `Ring.inverse (1 + N) = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` for
strictly lower-triangular `N` over any ring. -/
theorem strict_lower_ringInverse_one_add (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    Ring.inverse (1 + N) = ∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val :=
  (strict_lower_isUnit_one_add hN).mul_left_cancel
    ((Ring.mul_inverse_cancel (1 + N) (strict_lower_isUnit_one_add hN)).trans
      (strict_lower_one_add_mul_neumann hN).symm)

/-- Over any ring, `Ring.inverse (1 + N)` is unit lower triangular whenever `N` is strictly lower
triangular. -/
theorem strict_lower_isUnitLowerTriangular_ringInverse_one_add
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (Ring.inverse (1 + N)).IsUnitLowerTriangular := by
  rw [strict_lower_ringInverse_one_add hN]
  exact strict_lower_isUnitLowerTriangular_neumann hN

end Ring

/-- Explicit inverse `(1 + N)⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • N ^ m.1` over any commutative
ring for strictly lower-triangular `N`. -/
theorem strict_lower_inv_one_add [CommRing R] {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    (1 + N)⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.val • N ^ m.val :=
  inv_eq_right_inv (strict_lower_one_add_mul_neumann hN)

end StrictlyLower

section UnitriangularNeumann

variable {n : ℕ} {R : Type*}

private lemma strict_upper_sub_one {U : Matrix (Fin n) (Fin n) R} [AddGroupWithOne R]
    (hU : U.IsUpperUnitriangular) : ∀ i j : Fin n, j ≤ i → (U - 1) i j = 0 := fun i j hji ↦ by
  rcases eq_or_lt_of_le hji with h | hlt
  · rw [h]; exact hU.sub_one_apply_diag _
  · exact hU.isUpperTriangular_sub_one hlt

private lemma strict_lower_sub_one {L : Matrix (Fin n) (Fin n) R} [AddGroupWithOne R]
    (hL : L.IsUnitLowerTriangular) : ∀ i j : Fin n, i ≤ j → (L - 1) i j = 0 := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with h | hlt
  · rw [h]; exact hL.sub_one_apply_diag _
  · exact hL.isLowerTriangular_sub_one (OrderDual.toDual_lt_toDual.mpr hlt)

section Ring

variable [Ring R] {U L : Matrix (Fin n) (Fin n) R}

/-- Over any ring, the ring inverse of an upper-unitriangular matrix `U` equals the Neumann
polynomial `∑ m : Fin n, (-1 : ℤ) ^ m.1 • (U - 1) ^ m.1`. -/
theorem IsUpperUnitriangular.ringInverse_eq_neumann (hU : U.IsUpperUnitriangular) :
    Ring.inverse U = ∑ m : Fin n, (-1 : ℤ) ^ m.val • (U - 1) ^ m.val := by
  simpa only [add_sub_cancel] using strict_upper_ringInverse_one_add (strict_upper_sub_one hU)

/-- Every upper-unitriangular `n × n` matrix over a ring is a unit in `Matrix (Fin n) (Fin n) R`. -/
theorem IsUpperUnitriangular.isUnit_of_ring (hU : U.IsUpperUnitriangular) : IsUnit U := by
  simpa only [add_sub_cancel] using strict_upper_isUnit_one_add (strict_upper_sub_one hU)

/-- Right-inverse identity `U * Ring.inverse U = 1` over any ring. -/
theorem IsUpperUnitriangular.mul_ringInverse (hU : U.IsUpperUnitriangular) :
    U * Ring.inverse U = 1 :=
  Ring.mul_inverse_cancel U hU.isUnit_of_ring

/-- Left-inverse identity `Ring.inverse U * U = 1` over any ring. -/
theorem IsUpperUnitriangular.ringInverse_mul (hU : U.IsUpperUnitriangular) :
    Ring.inverse U * U = 1 :=
  Ring.inverse_mul_cancel U hU.isUnit_of_ring

/-- Over any ring, `Ring.inverse U` is upper unitriangular whenever `U` is. -/
theorem IsUpperUnitriangular.ringInverse (hU : U.IsUpperUnitriangular) :
    (Ring.inverse U).IsUpperUnitriangular := by
  simpa only [add_sub_cancel] using
    strict_upper_isUpperUnitriangular_ringInverse_one_add (strict_upper_sub_one hU)

/-- Over any ring, the ring inverse of a unit-lower-triangular matrix `L` equals the Neumann
polynomial `∑ m : Fin n, (-1 : ℤ) ^ m.1 • (L - 1) ^ m.1`. -/
theorem IsUnitLowerTriangular.ringInverse_eq_neumann (hL : L.IsUnitLowerTriangular) :
    Ring.inverse L = ∑ m : Fin n, (-1 : ℤ) ^ m.val • (L - 1) ^ m.val := by
  simpa only [add_sub_cancel] using strict_lower_ringInverse_one_add (strict_lower_sub_one hL)

/-- Every unit-lower-triangular `n × n` matrix over a ring is a unit in
`Matrix (Fin n) (Fin n) R`. -/
theorem IsUnitLowerTriangular.isUnit_of_ring (hL : L.IsUnitLowerTriangular) : IsUnit L := by
  simpa only [add_sub_cancel] using strict_lower_isUnit_one_add (strict_lower_sub_one hL)

/-- Right-inverse identity `L * Ring.inverse L = 1` over any ring. -/
theorem IsUnitLowerTriangular.mul_ringInverse (hL : L.IsUnitLowerTriangular) :
    L * Ring.inverse L = 1 :=
  Ring.mul_inverse_cancel L hL.isUnit_of_ring

/-- Left-inverse identity `Ring.inverse L * L = 1` over any ring. -/
theorem IsUnitLowerTriangular.ringInverse_mul (hL : L.IsUnitLowerTriangular) :
    Ring.inverse L * L = 1 :=
  Ring.inverse_mul_cancel L hL.isUnit_of_ring

/-- Over any ring, `Ring.inverse L` is unit lower triangular whenever `L` is. -/
theorem IsUnitLowerTriangular.ringInverse (hL : L.IsUnitLowerTriangular) :
    (Ring.inverse L).IsUnitLowerTriangular := by
  simpa only [add_sub_cancel] using
    strict_lower_isUnitLowerTriangular_ringInverse_one_add (strict_lower_sub_one hL)

end Ring

/-- Explicit Neumann formula `U⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • (U - 1) ^ m.1` over any
commutative ring. -/
theorem IsUpperUnitriangular.inv_eq_neumann [CommRing R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperUnitriangular) :
    U⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.val • (U - 1) ^ m.val := by
  rw [← hU.ringInverse_eq_neumann]
  exact inv_eq_right_inv hU.mul_ringInverse

/-- Explicit Neumann formula `L⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.1 • (L - 1) ^ m.1` over any
commutative ring. -/
theorem IsUnitLowerTriangular.inv_eq_neumann [CommRing R] {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsUnitLowerTriangular) :
    L⁻¹ = ∑ m : Fin n, (-1 : ℤ) ^ m.val • (L - 1) ^ m.val := by
  rw [← hL.ringInverse_eq_neumann]
  exact inv_eq_right_inv hL.mul_ringInverse

end UnitriangularNeumann

end StrictTriangularNeumann

/-! ### 2. Leading principal submatrix calculus for triangular and unitriangular matrices -/

section LeadingPrincipalCalculus

variable {n k j : ℕ} {R : Type*}

/-- Iterated leading principal submatrix along `j ≤ k ≤ n` coincides with single truncation along
`j ≤ n`. -/
@[simp, grind =]
theorem leadingPrincipalSubmatrix_nested (M : Matrix (Fin n) (Fin n) R)
    (hk : k ≤ n) (hj : j ≤ k) :
    (M.leadingPrincipalSubmatrix hk).leadingPrincipalSubmatrix hj =
      M.leadingPrincipalSubmatrix (hj.trans hk) := by
  ext a b
  simp only [leadingPrincipalSubmatrix_apply, Fin.castLE_castLE]

/-- Iterated leading principal minor along `j ≤ k ≤ n` coincides with the leading `j × j` minor of
the ambient matrix. -/
@[simp, grind =]
theorem leadingPrincipalMinor_leadingPrincipalSubmatrix [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) (hj : j ≤ k) :
    (M.leadingPrincipalSubmatrix hk).leadingPrincipalMinor hj =
      M.leadingPrincipalMinor (hj.trans hk) := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_nested,
    ← leadingPrincipalMinor_def]

/-- Every leading principal submatrix of a unit-lower-triangular matrix is unit lower
triangular. -/
theorem IsUnitLowerTriangular.leadingPrincipalSubmatrix [Zero R] [One R]
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsUnitLowerTriangular) (hk : k ≤ n) :
    (L.leadingPrincipalSubmatrix hk).IsUnitLowerTriangular := by
  rw [leadingPrincipalSubmatrix_def]
  exact hL.submatrix fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)

/-- Every leading principal submatrix of an upper-unitriangular matrix is upper unitriangular. -/
theorem IsUpperUnitriangular.leadingPrincipalSubmatrix [Zero R] [One R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (hk : k ≤ n) :
    (U.leadingPrincipalSubmatrix hk).IsUpperUnitriangular := by
  rw [leadingPrincipalSubmatrix_def]
  exact hU.submatrix fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)

section CommRing

variable [CommRing R]

/-- Every leading principal minor of a unit-lower-triangular matrix over a commutative ring is
`1`. -/
@[simp]
theorem IsUnitLowerTriangular.leadingPrincipalMinor_eq_one {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsUnitLowerTriangular) (hk : k ≤ n) : L.leadingPrincipalMinor hk = 1 := by
  rw [leadingPrincipalMinor_def]; exact (hL.leadingPrincipalSubmatrix hk).det_eq_one

/-- Every leading principal minor of an upper-unitriangular matrix over a commutative ring is
`1`. -/
@[simp]
theorem IsUpperUnitriangular.leadingPrincipalMinor_eq_one {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperUnitriangular) (hk : k ≤ n) : U.leadingPrincipalMinor hk = 1 := by
  rw [leadingPrincipalMinor_def]; exact (hU.leadingPrincipalSubmatrix hk).det_eq_one

/-- Taking a leading principal submatrix commutes with inversion for any invertible
lower-triangular matrix over a commutative ring. -/
theorem IsLowerTriangular.leadingPrincipalSubmatrix_inv {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) (hk : k ≤ n) :
    (L⁻¹).leadingPrincipalSubmatrix hk = (L.leadingPrincipalSubmatrix hk)⁻¹ := by
  symm; refine inv_eq_right_inv ?_
  rw [← hL.leadingPrincipalSubmatrix_mul L⁻¹ hk, mul_nonsing_inv L hdet,
    leadingPrincipalSubmatrix_one]

/-- Taking a leading principal submatrix commutes with inversion for any invertible
upper-triangular matrix over a commutative ring. -/
theorem IsUpperTriangular.leadingPrincipalSubmatrix_inv {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) (hk : k ≤ n) :
    (U⁻¹).leadingPrincipalSubmatrix hk = (U.leadingPrincipalSubmatrix hk)⁻¹ := by
  symm; refine inv_eq_right_inv ?_
  rw [← (hU.inv hdet).leadingPrincipalSubmatrix_mul U hk, mul_nonsing_inv U hdet,
    leadingPrincipalSubmatrix_one]

/-- Taking a leading principal submatrix commutes with inversion for any unit-lower-triangular
matrix over a commutative ring. -/
theorem IsUnitLowerTriangular.leadingPrincipalSubmatrix_inv {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsUnitLowerTriangular) (hk : k ≤ n) :
    (L⁻¹).leadingPrincipalSubmatrix hk = (L.leadingPrincipalSubmatrix hk)⁻¹ :=
  hL.isLowerTriangular.leadingPrincipalSubmatrix_inv hL.isUnit_det hk

/-- Taking a leading principal submatrix commutes with inversion for any upper-unitriangular
matrix over a commutative ring. -/
theorem IsUpperUnitriangular.leadingPrincipalSubmatrix_inv {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperUnitriangular) (hk : k ≤ n) :
    (U⁻¹).leadingPrincipalSubmatrix hk = (U.leadingPrincipalSubmatrix hk)⁻¹ :=
  hU.isUpperTriangular.leadingPrincipalSubmatrix_inv hU.isUnit_det hk

end CommRing

end LeadingPrincipalCalculus

/-! ### 3. Nonsymmetric Gauss–Borel (`LDU`) factorization, truncation, inverses, and uniqueness -/

section GaussBorel

section Semiring

variable {n k : ℕ} {R S : Type*} [Semiring R]

/-- A matrix `M : Matrix (Fin n) (Fin n) R` admits a *Gauss–Borel (`LDU`) factorization*
`(L, d, U)` if `L` is unit lower triangular, `U` is upper unitriangular, every pivot `d i` is a
unit in `R`, and `M = L * diagonal d * U`. -/
def IsGaussBorel (M L : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (U : Matrix (Fin n) (Fin n) R) : Prop :=
  L.IsUnitLowerTriangular ∧ U.IsUpperUnitriangular ∧ (∀ i, IsUnit (d i)) ∧
    M = L * diagonal d * U

/-- Definitional unfolding of `Matrix.IsGaussBorel`. -/
theorem isGaussBorel_def (M L : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (U : Matrix (Fin n) (Fin n) R) :
    M.IsGaussBorel L d U =
      (L.IsUnitLowerTriangular ∧ U.IsUpperUnitriangular ∧ (∀ i, IsUnit (d i)) ∧
        M = L * diagonal d * U) := by rfl

/-- Logical equivalence unfolding `Matrix.IsGaussBorel`. -/
@[simp, grind =]
theorem isGaussBorel_iff (M L : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (U : Matrix (Fin n) (Fin n) R) :
    M.IsGaussBorel L d U ↔
      L.IsUnitLowerTriangular ∧ U.IsUpperUnitriangular ∧ (∀ i, IsUnit (d i)) ∧
        M = L * diagonal d * U := Iff.rfl

section Projections

variable {M L : Matrix (Fin n) (Fin n) R} {d : Fin n → R} {U : Matrix (Fin n) (Fin n) R}

/-- The left factor `L` of a Gauss–Borel factorization is unit lower triangular. -/
theorem IsGaussBorel.isUnitLowerTriangular (h : M.IsGaussBorel L d U) :
    L.IsUnitLowerTriangular := h.1

/-- The right factor `U` of a Gauss–Borel factorization is upper unitriangular. -/
theorem IsGaussBorel.isUpperUnitriangular (h : M.IsGaussBorel L d U) :
    U.IsUpperUnitriangular := h.2.1

/-- Every diagonal pivot `d i` of a Gauss–Borel factorization is a unit. -/
theorem IsGaussBorel.isUnit_diag (h : M.IsGaussBorel L d U) (i : Fin n) :
    IsUnit (d i) := h.2.2.1 i

/-- Product decomposition `M = L * diagonal d * U` of a Gauss–Borel factorization. -/
theorem IsGaussBorel.eq_mul (h : M.IsGaussBorel L d U) :
    M = L * diagonal d * U := h.2.2.2

end Projections

/-- The identity matrix has canonical Gauss–Borel factorization `(1, 1, 1)`. -/
theorem isGaussBorel_one : (1 : Matrix (Fin n) (Fin n) R).IsGaussBorel 1 (fun _ ↦ 1) 1 :=
  ⟨isUnitLowerTriangular_one, isUpperUnitriangular_one, fun _ ↦ isUnit_one, by simp⟩

/-- Any diagonal matrix with unit diagonal entries has canonical Gauss–Borel factorization
`(1, d, 1)`. -/
theorem isGaussBorel_diagonal {d : Fin n → R} (hd : ∀ i, IsUnit (d i)) :
    (diagonal d).IsGaussBorel 1 d 1 :=
  ⟨isUnitLowerTriangular_one, isUpperUnitriangular_one, hd, by simp⟩

/-- Ring homomorphisms preserve Gauss–Borel factorizations entrywise. -/
theorem IsGaussBorel.map [Semiring S] (f : R →+* S)
    {M L : Matrix (Fin n) (Fin n) R} {d : Fin n → R} {U : Matrix (Fin n) (Fin n) R}
    (h : M.IsGaussBorel L d U) :
    (M.map f).IsGaussBorel (L.map f) (f ∘ d) (U.map f) := by
  refine ⟨h.isUnitLowerTriangular.map f, h.isUpperUnitriangular.map f,
    fun i ↦ (h.isUnit_diag i).map f, ?_⟩
  have hdiag : (diagonal d).map f = diagonal (f ∘ d) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h.eq_mul, ← RingHom.mapMatrix_apply, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply, hdiag]

/-- **Truncation stability of Gauss–Borel factorization**: every leading `k × k` principal
submatrix of a matrix with Gauss–Borel factorization `(L, d, U)` has Gauss–Borel factorization
given by the leading `k × k` blocks of `L`, `d`, and `U`. -/
theorem IsGaussBorel.leadingPrincipalSubmatrix
    {M L : Matrix (Fin n) (Fin n) R} {d : Fin n → R} {U : Matrix (Fin n) (Fin n) R}
    (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    (M.leadingPrincipalSubmatrix hk).IsGaussBorel (L.leadingPrincipalSubmatrix hk)
      (fun i ↦ d (Fin.castLE hk i)) (U.leadingPrincipalSubmatrix hk) := by
  refine ⟨h.isUnitLowerTriangular.leadingPrincipalSubmatrix hk,
    h.isUpperUnitriangular.leadingPrincipalSubmatrix hk,
    fun i ↦ h.isUnit_diag (Fin.castLE hk i), ?_⟩
  rw [h.eq_mul, leadingPrincipalSubmatrix_mul_mul_of_triangular
      h.isUnitLowerTriangular.isLowerTriangular h.isUpperUnitriangular.isUpperTriangular hk,
    leadingPrincipalSubmatrix_diagonal]
  rfl

/-- **Borel intersection uniqueness**: if `A * diagonal d₁ = diagonal d₂ * B` for a
unit-lower-triangular matrix `A`, an upper-unitriangular matrix `B`, and unit pivots `d₁`, then
`A = 1`, `d₁ = d₂`, and `B = 1`. -/
theorem eq_one_of_isUnitLowerTriangular_mul_diagonal_eq {m : Type*} [Fintype m] [LinearOrder m]
    {A B : Matrix m m R} {d₁ d₂ : m → R} (hA : A.IsUnitLowerTriangular)
    (hB : B.IsUpperUnitriangular) (hd₁ : ∀ i, IsUnit (d₁ i))
    (hEq : A * diagonal d₁ = diagonal d₂ * B) :
    A = 1 ∧ d₁ = d₂ ∧ B = 1 := by
  have hentry (i j : m) : A i j * d₁ j = d₂ i * B i j := by
    simpa only [mul_diagonal, diagonal_mul] using congrFun (congrFun hEq i) j
  have hd : d₁ = d₂ := funext fun i ↦ by
    have hii := hentry i i; rwa [hA.apply_diag i, hB.apply_diag i, one_mul, mul_one] at hii
  subst hd
  refine ⟨hA.ext isUnitLowerTriangular_one fun i j hji ↦ ?_, rfl,
    hB.ext isUpperUnitriangular_one fun i j hij ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hd₁ j
    have hij0 : A i j * u = 0 := by rw [hu, hentry i j, hB.apply_of_lt hji, mul_zero]
    have hA0 : A i j = 0 := by
      simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using congrArg (· * (↑u⁻¹ : R)) hij0
    rw [hA0, one_apply_ne hji.ne']
  · obtain ⟨u, hu⟩ := hd₁ i
    have hij0 : (u : R) * B i j = 0 := by rw [hu, ← hentry i j, hA.apply_of_lt hij, zero_mul]
    have hB0 : B i j = 0 := by
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
        congrArg ((↑u⁻¹ : R) * ·) hij0
    rw [hB0, one_apply_ne hij.ne]

end Semiring

/-- Transposing a Gauss–Borel factorization `M = L * diagonal d * U` over a commutative semiring
yields the Gauss–Borel factorization `Mᵀ = Uᵀ * diagonal d * Lᵀ` of `Mᵀ`. -/
theorem IsGaussBorel.transpose {n : ℕ} {R : Type*} [CommSemiring R]
    {M L : Matrix (Fin n) (Fin n) R} {d : Fin n → R} {U : Matrix (Fin n) (Fin n) R}
    (h : M.IsGaussBorel L d U) :
    Mᵀ.IsGaussBorel Uᵀ d Lᵀ := by
  refine ⟨h.isUpperUnitriangular.transpose, h.isUnitLowerTriangular.transpose, h.isUnit_diag, ?_⟩
  rw [h.eq_mul, transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

section CommRing

variable {n k : ℕ} {R : Type*} [CommRing R]
  {M L : Matrix (Fin n) (Fin n) R} {d : Fin n → R} {U : Matrix (Fin n) (Fin n) R}

/-- The determinant of a matrix with Gauss–Borel factorization `(L, d, U)` is `∏ i, d i`. -/
theorem IsGaussBorel.det_eq_prod (h : M.IsGaussBorel L d U) :
    M.det = ∏ i : Fin n, d i := by
  rw [h.eq_mul, det_mul, det_mul, h.isUnitLowerTriangular.det_eq_one, det_diagonal,
    h.isUpperUnitriangular.det_eq_one, one_mul, mul_one]

/-- Every leading `k × k` principal minor of `M` equals the product of the first `k` pivots. -/
theorem IsGaussBorel.leadingPrincipalMinor_eq_prod (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    M.leadingPrincipalMinor hk = ∏ i : Fin k, d (Fin.castLE hk i) := by
  rw [leadingPrincipalMinor_def, (h.leadingPrincipalSubmatrix hk).det_eq_prod]

/-- Successive leading principal minors satisfy `Δ_{i+1}(M) = Δ_i(M) * d i`. -/
theorem IsGaussBorel.leadingPrincipalMinor_succ_eq_mul_diag (h : M.IsGaussBorel L d U)
    (i : Fin n) :
    M.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      M.leadingPrincipalMinor i.isLt.le * d i := by
  rw [h.leadingPrincipalMinor_eq_prod (Nat.succ_le_of_lt i.isLt),
    h.leadingPrincipalMinor_eq_prod i.isLt.le, Fin.prod_univ_castSucc]; rfl

/-- The determinant of any matrix admitting a Gauss–Borel factorization is a unit. -/
theorem IsGaussBorel.isUnit_det (h : M.IsGaussBorel L d U) : IsUnit M.det := by
  rw [h.det_eq_prod]; exact IsUnit.prod_univ_iff.mpr h.isUnit_diag

/-- Any matrix admitting a Gauss–Borel factorization is invertible (`IsUnit M`). -/
theorem IsGaussBorel.isUnit (h : M.IsGaussBorel L d U) : IsUnit M :=
  (isUnit_iff_isUnit_det M).mpr h.isUnit_det

/-- Every leading principal minor of a matrix admitting a Gauss–Borel factorization is a unit. -/
theorem IsGaussBorel.isUnit_leadingPrincipalMinor (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    IsUnit (M.leadingPrincipalMinor hk) := by
  rw [leadingPrincipalMinor_def]; exact (h.leadingPrincipalSubmatrix hk).isUnit_det

/-- Right-eliminated identity `M * U⁻¹ = L * diagonal d`. -/
theorem IsGaussBorel.mul_inv_eq_mul_diagonal (h : M.IsGaussBorel L d U) :
    M * U⁻¹ = L * diagonal d := by
  rw [h.eq_mul, Matrix.mul_assoc, h.isUpperUnitriangular.mul_inv, Matrix.mul_one]

/-- Left-eliminated identity `L⁻¹ * M = diagonal d * U`. -/
theorem IsGaussBorel.inv_mul_eq_diagonal_mul (h : M.IsGaussBorel L d U) :
    L⁻¹ * M = diagonal d * U := by
  rw [h.eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.isUnitLowerTriangular.inv_mul,
    Matrix.one_mul]

/-- Two-sided unitriangular elimination `L⁻¹ * M * U⁻¹ = diagonal d`. -/
theorem IsGaussBorel.inv_mul_mul_inv_eq_diagonal (h : M.IsGaussBorel L d U) :
    L⁻¹ * M * U⁻¹ = diagonal d := by
  rw [h.inv_mul_eq_diagonal_mul, Matrix.mul_assoc, h.isUpperUnitriangular.mul_inv, Matrix.mul_one]

/-- Explicit inverse formula `M⁻¹ = U⁻¹ * diagonal (Ring.inverse ∘ d) * L⁻¹` over any commutative
ring. -/
theorem IsGaussBorel.inv_eq (h : M.IsGaussBorel L d U) :
    M⁻¹ = U⁻¹ * diagonal (fun i ↦ Ring.inverse (d i)) * L⁻¹ := by
  refine inv_eq_right_inv ?_
  have hdiag : diagonal d * diagonal (fun i ↦ Ring.inverse (d i)) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := R) using 2
    ext i; exact Ring.mul_inverse_cancel (d i) (h.isUnit_diag i)
  calc
    M * (U⁻¹ * diagonal (fun i ↦ Ring.inverse (d i)) * L⁻¹)
      = (M * U⁻¹) * diagonal (fun i ↦ Ring.inverse (d i)) * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L * (diagonal d * diagonal (fun i ↦ Ring.inverse (d i))) * L⁻¹ := by
          rw [h.mul_inv_eq_mul_diagonal]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, h.isUnitLowerTriangular.mul_inv]

/-- Explicit inverse of a leading `k × k` principal submatrix via the leading `k × k` blocks of
`U⁻¹` and `L⁻¹`. -/
theorem IsGaussBorel.leadingPrincipalSubmatrix_inv (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    (M.leadingPrincipalSubmatrix hk)⁻¹ =
      U⁻¹.leadingPrincipalSubmatrix hk *
        diagonal (fun i ↦ Ring.inverse (d (Fin.castLE hk i))) *
        L⁻¹.leadingPrincipalSubmatrix hk := by
  rw [(h.leadingPrincipalSubmatrix hk).inv_eq,
    h.isUpperUnitriangular.leadingPrincipalSubmatrix_inv hk,
    h.isUnitLowerTriangular.leadingPrincipalSubmatrix_inv hk]

/-- **Uniqueness of Gauss–Borel factorization**: over any commutative ring, the unitriangular
factors and pivot vector in `M = L * diagonal d * U` are uniquely determined by `M`. -/
theorem IsGaussBorel.unique {L₁ L₂ : Matrix (Fin n) (Fin n) R} {d₁ d₂ : Fin n → R}
    {U₁ U₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : M.IsGaussBorel L₁ d₁ U₁) (h₂ : M.IsGaussBorel L₂ d₂ U₂) :
    L₁ = L₂ ∧ d₁ = d₂ ∧ U₁ = U₂ := by
  have hrel : (L₂⁻¹ * L₁) * diagonal d₁ = diagonal d₂ * (U₂ * U₁⁻¹) := by
    calc
      (L₂⁻¹ * L₁) * diagonal d₁
        = L₂⁻¹ * (L₁ * diagonal d₁ * (U₁ * U₁⁻¹)) := by
            rw [h₁.isUpperUnitriangular.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = L₂⁻¹ * (L₁ * diagonal d₁ * U₁) * U₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L₂⁻¹ * (L₂ * diagonal d₂ * U₂) * U₁⁻¹ := by rw [← h₁.eq_mul, ← h₂.eq_mul]
      _ = diagonal d₂ * (U₂ * U₁⁻¹) := by
            simp only [← Matrix.mul_assoc, h₂.isUnitLowerTriangular.inv_mul, Matrix.one_mul]
  obtain ⟨hL, hd, hU⟩ := eq_one_of_isUnitLowerTriangular_mul_diagonal_eq
    (h₂.isUnitLowerTriangular.inv.mul h₁.isUnitLowerTriangular)
    (h₂.isUpperUnitriangular.mul h₁.isUpperUnitriangular.inv)
    h₁.isUnit_diag hrel
  refine ⟨?_, hd, ?_⟩
  · calc L₁ = (L₂ * L₂⁻¹) * L₁ := by rw [h₂.isUnitLowerTriangular.mul_inv, Matrix.one_mul]
      _ = L₂ * (L₂⁻¹ * L₁) := by rw [Matrix.mul_assoc]
      _ = L₂ := by rw [hL, Matrix.mul_one]
  · calc U₁ = 1 * U₁ := (Matrix.one_mul U₁).symm
      _ = (U₂ * U₁⁻¹) * U₁ := by rw [← hU]
      _ = U₂ := by rw [Matrix.mul_assoc, h₁.isUpperUnitriangular.inv_mul, Matrix.mul_one]

/-- **Symmetric reduction (`U = Lᵀ`)**: if `M` is symmetric and `M.IsGaussBorel L d U`, then
`U = Lᵀ`. -/
theorem IsGaussBorel.upper_eq_transpose_of_isSymm (h : M.IsGaussBorel L d U) (hM : M.IsSymm) :
    U = Lᵀ :=
  (h.unique (hM.eq ▸ h.transpose)).2.2

/-- **Symmetric reduction (`L = Uᵀ`)**: if `M` is symmetric and `M.IsGaussBorel L d U`, then
`L = Uᵀ`. -/
theorem IsGaussBorel.lower_eq_transpose_of_isSymm (h : M.IsGaussBorel L d U) (hM : M.IsSymm) :
    L = Uᵀ :=
  (h.unique (hM.eq ▸ h.transpose)).1

/-- A matrix `M` with Gauss–Borel factorization `(L, d, U)` is symmetric if and only if `U = Lᵀ`. -/
theorem IsGaussBorel.isSymm_iff_upper_eq_transpose (h : M.IsGaussBorel L d U) :
    M.IsSymm ↔ U = Lᵀ := by
  refine ⟨h.upper_eq_transpose_of_isSymm, fun hUL ↦ ?_⟩
  rw [IsSymm, h.eq_mul, hUL, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

end CommRing

section Field

variable {n k : ℕ} {K : Type*} [Field K]
  {M L : Matrix (Fin n) (Fin n) K} {d : Fin n → K} {U : Matrix (Fin n) (Fin n) K}

/-- Over a field, every pivot `d i` of a Gauss–Borel factorization is nonzero. -/
theorem IsGaussBorel.diag_ne_zero (h : M.IsGaussBorel L d U) (i : Fin n) : d i ≠ 0 :=
  (h.isUnit_diag i).ne_zero

/-- Over a field, every leading principal minor of a Gauss–Borel factorizable matrix is nonzero. -/
theorem IsGaussBorel.leadingPrincipalMinor_ne_zero (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    M.leadingPrincipalMinor hk ≠ 0 :=
  (h.isUnit_leadingPrincipalMinor hk).ne_zero

/-- **Jacobi–Darboux pivot ratio**: over a field, the `i`-th pivot equals the ratio
`Δ_{i+1}(M) / Δ_i(M)` of consecutive leading principal minors. -/
theorem IsGaussBorel.diag_eq_div_leadingPrincipalMinor (h : M.IsGaussBorel L d U) (i : Fin n) :
    d i = M.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) /
      M.leadingPrincipalMinor i.isLt.le := by
  rw [h.leadingPrincipalMinor_succ_eq_mul_diag i,
    mul_div_cancel_left₀ _ (h.leadingPrincipalMinor_ne_zero i.isLt.le)]

/-- Explicit inverse formula `M⁻¹ = U⁻¹ * diagonal d⁻¹ * L⁻¹` over a field. -/
theorem IsGaussBorel.inv_eq_mul_diagonal_inv_mul (h : M.IsGaussBorel L d U) :
    M⁻¹ = U⁻¹ * diagonal d⁻¹ * L⁻¹ := by
  rw [h.inv_eq]; congr 2; ext i j; simp only [diagonal_apply, Pi.inv_apply, Ring.inverse_eq_inv']

/-- Explicit truncated inverse formula over a field. -/
theorem IsGaussBorel.leadingPrincipalSubmatrix_inv_eq_mul_diagonal_inv_mul
    (h : M.IsGaussBorel L d U) (hk : k ≤ n) :
    (M.leadingPrincipalSubmatrix hk)⁻¹ =
      U⁻¹.leadingPrincipalSubmatrix hk *
        diagonal (fun i ↦ (d (Fin.castLE hk i))⁻¹) *
        L⁻¹.leadingPrincipalSubmatrix hk := by
  rw [h.leadingPrincipalSubmatrix_inv hk]; congr 2; ext i j
  simp only [diagonal_apply, Ring.inverse_eq_inv']

end Field

end GaussBorel

/-! ### 4. Bordering, Schur-complement step, and existence criterion -/

section Existence

/-- Lower-unitriangular `(n + 1) × (n + 1)` bordering of `L₀ : Matrix (Fin n) (Fin n) R` by
bottom row `ℓ : Fin n → R`, zero right column, and bottom-right entry `1`. -/
def gbBorderLower {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 ℓ j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₀ i' j') j) i

/-- Definitional unfolding of `Matrix.gbBorderLower`. -/
theorem gbBorderLower_def {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) :
    gbBorderLower L₀ ℓ =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases 1 ℓ j)
          (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₀ i' j') j) i := by rfl

/-- Top-left block entries of `Matrix.gbBorderLower`. -/
@[simp, grind =]
theorem gbBorderLower_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) (i j : Fin n) :
    gbBorderLower L₀ ℓ i.castSucc j.castSucc = L₀ i j := by
  rw [gbBorderLower_def, of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- Bottom-row off-diagonal entries of `Matrix.gbBorderLower`. -/
@[simp, grind =]
theorem gbBorderLower_last_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) (j : Fin n) :
    gbBorderLower L₀ ℓ (Fin.last n) j.castSucc = ℓ j := by
  rw [gbBorderLower_def, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Right-column off-diagonal entries of `Matrix.gbBorderLower` vanish. -/
@[simp, grind =]
theorem gbBorderLower_castSucc_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) (i : Fin n) :
    gbBorderLower L₀ ℓ i.castSucc (Fin.last n) = 0 := by
  rw [gbBorderLower_def, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Bottom-right entry of `Matrix.gbBorderLower` equals `1`. -/
@[simp, grind =]
theorem gbBorderLower_last_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) :
    gbBorderLower L₀ ℓ (Fin.last n) (Fin.last n) = 1 := by
  rw [gbBorderLower_def, of_apply, Fin.lastCases_last, Fin.lastCases_last]

/-- The leading `n × n` principal submatrix of `Matrix.gbBorderLower L₀ ℓ` recovers `L₀`. -/
@[simp]
theorem gbBorderLower_leadingPrincipalSubmatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (L₀ : Matrix (Fin n) (Fin n) R) (ℓ : Fin n → R) :
    (gbBorderLower L₀ ℓ).leadingPrincipalSubmatrix (Nat.le_succ n) = L₀ := by
  ext i j
  have hi : Fin.castLE (Nat.le_succ n) i = i.castSucc := Fin.ext rfl
  have hj : Fin.castLE (Nat.le_succ n) j = j.castSucc := Fin.ext rfl
  rw [leadingPrincipalSubmatrix_apply, hi, hj, gbBorderLower_castSucc_castSucc]

/-- Bordering a unit-lower-triangular matrix by `Matrix.gbBorderLower` preserves unit lower
triangularity. -/
theorem IsUnitLowerTriangular.gbBorderLower {n : ℕ} {R : Type*} [Zero R] [One R]
    {L₀ : Matrix (Fin n) (Fin n) R} (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin n → R) :
    (gbBorderLower L₀ ℓ).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_,
    fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by simp [hL₀.apply_diag i']) i⟩
  revert hij
  refine Fin.lastCases (fun hlt ↦ False.elim ((Fin.le_last j).not_gt hlt)) (fun i' ↦ ?_) i
  refine Fin.lastCases (fun _ ↦ by simp) (fun j' hlt ↦ ?_) j
  simp only [gbBorderLower_castSucc_castSucc]
  exact hL₀.apply_of_lt (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- Upper-unitriangular `(n + 1) × (n + 1)` bordering of `U₀ : Matrix (Fin n) (Fin n) R` by
right column `u : Fin n → R`, zero bottom row, and bottom-right entry `1`. -/
def gbBorderUpper {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (gbBorderLower U₀ᵀ u)ᵀ

/-- Definitional unfolding of `Matrix.gbBorderUpper`. -/
theorem gbBorderUpper_def {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    gbBorderUpper U₀ u = (gbBorderLower U₀ᵀ u)ᵀ := by rfl

/-- Transposing `Matrix.gbBorderUpper` reduces to `Matrix.gbBorderLower`. -/
@[simp]
theorem gbBorderUpper_transpose {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    (gbBorderUpper U₀ u)ᵀ = gbBorderLower U₀ᵀ u := by
  rw [gbBorderUpper_def, transpose_transpose]

/-- Top-left block entries of `Matrix.gbBorderUpper`. -/
@[simp, grind =]
theorem gbBorderUpper_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (i j : Fin n) :
    gbBorderUpper U₀ u i.castSucc j.castSucc = U₀ i j := by
  rw [gbBorderUpper_def, transpose_apply, gbBorderLower_castSucc_castSucc, transpose_apply]

/-- Right-column off-diagonal entries of `Matrix.gbBorderUpper`. -/
@[simp, grind =]
theorem gbBorderUpper_castSucc_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (i : Fin n) :
    gbBorderUpper U₀ u i.castSucc (Fin.last n) = u i := by
  rw [gbBorderUpper_def, transpose_apply, gbBorderLower_last_castSucc]

/-- Bottom-row off-diagonal entries of `Matrix.gbBorderUpper` vanish. -/
@[simp, grind =]
theorem gbBorderUpper_last_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (j : Fin n) :
    gbBorderUpper U₀ u (Fin.last n) j.castSucc = 0 := by
  rw [gbBorderUpper_def, transpose_apply, gbBorderLower_castSucc_last]

/-- Bottom-right entry of `Matrix.gbBorderUpper` equals `1`. -/
@[simp, grind =]
theorem gbBorderUpper_last_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    gbBorderUpper U₀ u (Fin.last n) (Fin.last n) = 1 := by
  rw [gbBorderUpper_def, transpose_apply, gbBorderLower_last_last]

/-- The leading `n × n` principal submatrix of `Matrix.gbBorderUpper U₀ u` recovers `U₀`. -/
@[simp]
theorem gbBorderUpper_leadingPrincipalSubmatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (U₀ : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    (gbBorderUpper U₀ u).leadingPrincipalSubmatrix (Nat.le_succ n) = U₀ := by
  ext i j
  have hi : Fin.castLE (Nat.le_succ n) i = i.castSucc := Fin.ext rfl
  have hj : Fin.castLE (Nat.le_succ n) j = j.castSucc := Fin.ext rfl
  rw [leadingPrincipalSubmatrix_apply, hi, hj, gbBorderUpper_castSucc_castSucc]

/-- Bordering an upper-unitriangular matrix by `Matrix.gbBorderUpper` preserves upper
unitriangularity. -/
theorem IsUpperUnitriangular.gbBorderUpper {n : ℕ} {R : Type*} [Zero R] [One R]
    {U₀ : Matrix (Fin n) (Fin n) R} (hU₀ : U₀.IsUpperUnitriangular) (u : Fin n → R) :
    (gbBorderUpper U₀ u).IsUpperUnitriangular :=
  (isUpperUnitriangular_transpose_iff_isUnitLowerTriangular _).mpr
    (hU₀.transpose.gbBorderLower u)

/-- **Unconditional block-bordering and Schur-complement step**: given a Gauss–Borel factorization
`(L₀, d₀, U₀)` of the leading `n × n` principal submatrix `M₀` of `M`, the bordered factors
`L = gbBorderLower L₀ ℓ` and `U = gbBorderUpper U₀ u` with Schur complement
`s = M (Fin.last n) (Fin.last n) - r ⬝ᵥ (M₀⁻¹ *ᵥ c)` satisfy
`M = L * diagonal (Fin.lastCases s d₀) * U` and `M.det = M₀.det * s` unconditionally.
Consequently `IsUnit s ↔ IsUnit M.det`, and when `IsUnit M.det` the triple
`(L, Fin.lastCases s d₀, U)` is a Gauss–Borel factorization of `M`. -/
theorem border_schur_of_leadingPrincipalSubmatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {L₀ : Matrix (Fin n) (Fin n) R} {d₀ : Fin n → R} {U₀ : Matrix (Fin n) (Fin n) R}
    (h₀ : (M.leadingPrincipalSubmatrix (Nat.le_succ n)).IsGaussBorel L₀ d₀ U₀) :
    let r : Fin n → R := fun j ↦ M (Fin.last n) j.castSucc
    let c : Fin n → R := fun i ↦ M i.castSucc (Fin.last n)
    let ℓ : Fin n → R := fun m ↦ (r ᵥ* U₀⁻¹) m * Ring.inverse (d₀ m)
    let u : Fin n → R := fun m ↦ Ring.inverse (d₀ m) * (L₀⁻¹ *ᵥ c) m
    let s : R :=
      M (Fin.last n) (Fin.last n) -
        r ⬝ᵥ ((M.leadingPrincipalSubmatrix (Nat.le_succ n))⁻¹ *ᵥ c)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := gbBorderLower L₀ ℓ
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := gbBorderUpper U₀ u
    L.IsUnitLowerTriangular ∧ U.IsUpperUnitriangular ∧
      s = M (Fin.last n) (Fin.last n) - ∑ m : Fin n, ℓ m * d₀ m * u m ∧
      M = L * diagonal (Fin.lastCases s d₀) * U ∧
      M.det = (M.leadingPrincipalSubmatrix (Nat.le_succ n)).det * s ∧
      (IsUnit s ↔ IsUnit M.det) ∧
      (IsUnit M.det → M.IsGaussBorel L (Fin.lastCases s d₀) U) := by
  intro r c ℓ u s L U
  have hL : L.IsUnitLowerTriangular := h₀.isUnitLowerTriangular.gbBorderLower ℓ
  have hU : U.IsUpperUnitriangular := h₀.isUpperUnitriangular.gbBorderUpper u
  have hquad : r ⬝ᵥ ((M.leadingPrincipalSubmatrix (Nat.le_succ n))⁻¹ *ᵥ c) =
      ∑ m : Fin n, ℓ m * d₀ m * u m := by
    rw [h₀.inv_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hdiag : diagonal (fun m ↦ Ring.inverse (d₀ m)) *ᵥ (L₀⁻¹ *ᵥ c) = u := by
      ext m; rw [mulVec_diagonal]
    rw [hdiag, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ℓ]
    rw [mul_assoc ((r ᵥ* U₀⁻¹) m) (Ring.inverse (d₀ m)) (d₀ m),
      Ring.inverse_mul_cancel (d₀ m) (h₀.isUnit_diag m), mul_one]
  have hs_eq : s = M (Fin.last n) (Fin.last n) - ∑ m : Fin n, ℓ m * d₀ m * u m := by
    dsimp only [s]; rw [hquad]
  have hM_eq : M = L * diagonal (Fin.lastCases s d₀) * U := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [mul_diagonal]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [L, U, gbBorderLower_last_castSucc, gbBorderUpper_castSucc_last,
        gbBorderLower_last_last, gbBorderUpper_last_last, Fin.lastCases_castSucc,
        Fin.lastCases_last, mul_one, one_mul, hs_eq]
      ring
    · simp only [L, U, gbBorderLower_last_castSucc, gbBorderUpper_castSucc_castSucc,
        gbBorderLower_last_last, gbBorderUpper_last_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_last, mul_zero, add_zero]
      have hℓd : (fun m ↦ ℓ m * d₀ m) = r ᵥ* U₀⁻¹ := funext fun m ↦ by
        dsimp only [ℓ]
        rw [mul_assoc, Ring.inverse_mul_cancel (d₀ m) (h₀.isUnit_diag m), mul_one]
      have hr : (r ᵥ* U₀⁻¹) ᵥ* U₀ = r := by
        rw [vecMul_vecMul, h₀.isUpperUnitriangular.inv_mul, vecMul_one]
      have hsum : ∑ x : Fin n, ℓ x * d₀ x * U₀ x j' = ((r ᵥ* U₀⁻¹) ᵥ* U₀) j' := by
        rw [vecMul, dotProduct]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [congrFun hℓd x]
      rw [hsum, hr]
    · simp only [L, U, gbBorderLower_castSucc_castSucc, gbBorderUpper_castSucc_last,
        gbBorderLower_castSucc_last, gbBorderUpper_last_last, Fin.lastCases_castSucc,
        Fin.lastCases_last, zero_mul, add_zero]
      have hdu : (fun m ↦ d₀ m * u m) = L₀⁻¹ *ᵥ c := funext fun m ↦ by
        dsimp only [u]
        rw [← mul_assoc, Ring.mul_inverse_cancel (d₀ m) (h₀.isUnit_diag m), one_mul]
      have hc : L₀ *ᵥ (L₀⁻¹ *ᵥ c) = c := by
        rw [mulVec_mulVec, h₀.isUnitLowerTriangular.mul_inv, one_mulVec]
      have hsum : ∑ x : Fin n, L₀ i' x * d₀ x * u x = (L₀ *ᵥ (L₀⁻¹ *ᵥ c)) i' := by
        rw [mulVec, dotProduct, ← hdu]
        exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
      rw [hsum, hc]
    · simp only [L, U, gbBorderLower_castSucc_castSucc, gbBorderUpper_castSucc_castSucc,
        gbBorderLower_castSucc_last, gbBorderUpper_last_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_last, zero_mul, add_zero]
      have h00 := congrFun (congrFun h₀.eq_mul i') j'
      have hcast (a : Fin n) : Fin.castLE (Nat.le_succ n) a = a.castSucc := Fin.ext rfl
      rw [Matrix.mul_apply, leadingPrincipalSubmatrix_apply, hcast, hcast] at h00
      simpa only [mul_diagonal] using h00
  have hdet_eq : M.det = (M.leadingPrincipalSubmatrix (Nat.le_succ n)).det * s := by
    conv_lhs => rw [hM_eq]
    rw [det_mul, det_mul, hL.det_eq_one, det_diagonal, hU.det_eq_one, one_mul, mul_one,
      Fin.prod_univ_castSucc, Fin.lastCases_last]
    simp only [Fin.lastCases_castSucc, ← h₀.det_eq_prod]
  have hs_iff : IsUnit s ↔ IsUnit M.det := by
    refine ⟨fun hs ↦ ?_, fun hdet ↦ isUnit_of_mul_isUnit_right (hdet_eq ▸ hdet)⟩
    rw [hdet_eq]; exact h₀.isUnit_det.mul hs
  refine ⟨hL, hU, hs_eq, hM_eq, hdet_eq, hs_iff, fun hdet ↦ ?_⟩
  rw [isGaussBorel_iff]
  exact ⟨hL, hU, fun i ↦ Fin.lastCases (by simpa using hs_iff.mpr hdet)
    (fun j ↦ by simpa using h₀.isUnit_diag j) i, hM_eq⟩

section CommRing

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Gauss–Borel existence criterion over a commutative ring**: a square matrix
`M : Matrix (Fin n) (Fin n) R` admits a Gauss–Borel factorization `M = L * diagonal d * U` if and
only if every leading principal minor of order `1 ≤ k ≤ n` is a unit in `R`. -/
theorem exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor
    (M : Matrix (Fin n) (Fin n) R) :
    (∃ L d U, M.IsGaussBorel L d U) ↔
      ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k → IsUnit (M.leadingPrincipalMinor hk) := by
  refine ⟨fun ⟨L, d, U, h⟩ k hk _ ↦ h.isUnit_leadingPrincipalMinor hk, ?_⟩
  induction n with
  | zero =>
    intro _
    exact ⟨1, Fin.elim0, 1, isUnitLowerTriangular_one, isUpperUnitriangular_one,
      fun i ↦ i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro hmin
    have hlead : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k →
        IsUnit ((M.leadingPrincipalSubmatrix (Nat.le_succ n)).leadingPrincipalMinor hk) := by
      intro k hk hk1; rw [leadingPrincipalMinor_leadingPrincipalSubmatrix]
      exact hmin k (hk.trans (Nat.le_succ n)) hk1
    obtain ⟨L₀, d₀, U₀, h₀⟩ := ih (M.leadingPrincipalSubmatrix (Nat.le_succ n)) hlead
    have hdet : IsUnit M.det := by
      simpa only [leadingPrincipalMinor_self] using hmin (n + 1) le_rfl (Nat.succ_pos n)
    rcases border_schur_of_leadingPrincipalSubmatrix M h₀ with ⟨_, _, _, _, _, _, hGB⟩
    exact ⟨_, _, _, hGB hdet⟩

/-- `Fin n`-indexed Gauss–Borel existence criterion: `M` admits a Gauss–Borel factorization if and
only if for every `k : Fin n`, the `(k + 1) × (k + 1)` leading principal minor is a unit. -/
theorem exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor
    (M : Matrix (Fin n) (Fin n) R) :
    (∃ L d U, M.IsGaussBorel L d U) ↔
      ∀ k : Fin n, IsUnit (M.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) := by
  rw [exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor]
  refine ⟨fun h k ↦ h (k.val + 1) (Nat.succ_le_of_lt k.isLt) (Nat.succ_pos k.val),
    fun h k hk hk1 ↦ ?_⟩
  rcases k with _ | k'; · omega
  · exact h ⟨k', hk⟩

/-- If every leading principal minor of order `1 ≤ k ≤ n` is a unit, then `M` admits a unique
Gauss–Borel factorization `(L, d, U)`. -/
theorem existsUnique_isGaussBorel_of_forall_isUnit_leadingPrincipalMinor
    {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k → IsUnit (M.leadingPrincipalMinor hk)) :
    ∃! p : Matrix (Fin n) (Fin n) R × (Fin n → R) × Matrix (Fin n) (Fin n) R,
      M.IsGaussBorel p.1 p.2.1 p.2.2 := by
  obtain ⟨L, d, U, h⟩ := (exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor M).mpr hM
  refine ⟨⟨L, d, U⟩, h, ?_⟩
  rintro ⟨L', d', U'⟩ h'; obtain ⟨rfl, rfl, rfl⟩ := h'.unique h; rfl

/-- Unique existence of a Gauss–Borel factorization is equivalent to invertibility of all leading
principal minors of order `1 ≤ k ≤ n`. -/
theorem existsUnique_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor
    (M : Matrix (Fin n) (Fin n) R) :
    (∃! p : Matrix (Fin n) (Fin n) R × (Fin n → R) × Matrix (Fin n) (Fin n) R,
      M.IsGaussBorel p.1 p.2.1 p.2.2) ↔
      ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k → IsUnit (M.leadingPrincipalMinor hk) :=
  ⟨fun ⟨⟨L, d, U⟩, h, _⟩ ↦
    (exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor M).mp ⟨L, d, U, h⟩,
    existsUnique_isGaussBorel_of_forall_isUnit_leadingPrincipalMinor⟩

/-- `Fin n`-indexed unique-existence criterion for Gauss–Borel factorization over a commutative
ring. -/
theorem existsUnique_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor
    (M : Matrix (Fin n) (Fin n) R) :
    (∃! p : Matrix (Fin n) (Fin n) R × (Fin n → R) × Matrix (Fin n) (Fin n) R,
      M.IsGaussBorel p.1 p.2.1 p.2.2) ↔
      ∀ k : Fin n, IsUnit (M.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) := by
  rw [existsUnique_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor,
    ← exists_isGaussBorel_iff_forall_isUnit_leadingPrincipalMinor,
    exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor]

end CommRing

section Field

variable {n : ℕ} {K : Type*} [Field K]

/-- **Gauss–Borel existence criterion over a field**: `M` admits a Gauss–Borel factorization if and
only if all `(k + 1) × (k + 1)` leading principal minors are nonzero. -/
theorem exists_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero
    (M : Matrix (Fin n) (Fin n) K) :
    (∃ L d U, M.IsGaussBorel L d U) ↔
      ∀ k : Fin n, M.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) ≠ 0 := by
  simp only [exists_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor, isUnit_iff_ne_zero]

/-- **Gauss–Borel unique-existence criterion over a field**: `M` admits a unique Gauss–Borel
factorization if and only if all `(k + 1) × (k + 1)` leading principal minors are nonzero. -/
theorem existsUnique_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero
    (M : Matrix (Fin n) (Fin n) K) :
    (∃! p : Matrix (Fin n) (Fin n) K × (Fin n → K) × Matrix (Fin n) (Fin n) K,
      M.IsGaussBorel p.1 p.2.1 p.2.2) ↔
      ∀ k : Fin n, M.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) ≠ 0 := by
  simp only [existsUnique_isGaussBorel_iff_forall_fin_isUnit_leadingPrincipalMinor,
    isUnit_iff_ne_zero]

end Field

/-- Every real positive-definite matrix `M` admits a symmetric Gauss–Borel (`L D Lᵀ`) factorization
with strictly positive pivots. -/
theorem PosDef.exists_isGaussBorel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ L d, M.IsGaussBorel L d Lᵀ ∧ ∀ i, 0 < d i := by
  have hSymm : M.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian
  obtain ⟨L, d, U, hGB⟩ :=
    (exists_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero M).mpr
      fun k ↦ (hM.leadingPrincipalMinor_pos (Nat.succ_le_of_lt k.isLt)).ne'
  obtain rfl : U = Lᵀ := hGB.upper_eq_transpose_of_isSymm hSymm
  refine ⟨L, d, hGB, fun i ↦ ?_⟩
  rw [hGB.diag_eq_div_leadingPrincipalMinor i]
  exact div_pos (hM.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt))
    (hM.leadingPrincipalMinor_pos i.isLt.le)

end Existence

/-! ### 5. Concrete benchmark witnesses over `ℚ` -/

section Witnesses

/-- Explicit Gauss–Borel factorization of the nonsymmetric matrix `[[2, 6], [4, 15]]` over `ℚ`:
`L = [[1, 0], [2, 1]]`, `d = [2, 3]`, `U = [[1, 3], [0, 1]]`. -/
theorem isGaussBorel_nonsymm_fin_two_rat :
    (Matrix.of ![![(2 : ℚ), 6], ![4, 15]]).IsGaussBorel
      (Matrix.of ![![(1 : ℚ), 0], ![2, 1]])
      ![(2 : ℚ), 3]
      (Matrix.of ![![(1 : ℚ), 3], ![0, 1]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUnitLowerTriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · change i < j at hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> rfl
  · rw [isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · change j < i at hji; fin_cases i <;> fin_cases j <;> simp at hji ⊢
    · fin_cases i <;> rfl
  · intro i; fin_cases i <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Nonsymmetric benchmark witness over `ℚ`: `[[2, 6], [4, 15]]` admits a Gauss–Borel factorization
`(L, d, U)` with `L ≠ Uᵀ` and `U ≠ Lᵀ`. -/
theorem exists_nonsymm_isGaussBorel_fin_two_rat :
    ∃ L d U, (Matrix.of ![![(2 : ℚ), 6], ![4, 15]]).IsGaussBorel L d U ∧ L ≠ Uᵀ ∧ U ≠ Lᵀ := by
  refine ⟨Matrix.of ![![(1 : ℚ), 0], ![2, 1]], ![(2 : ℚ), 3],
    Matrix.of ![![(1 : ℚ), 3], ![0, 1]], isGaussBorel_nonsymm_fin_two_rat, ?_, ?_⟩
  · intro hEq; have h10 := congrFun (congrFun hEq 1) 0; norm_num [transpose_apply] at h10
  · intro hEq; have h01 := congrFun (congrFun hEq 0) 1; norm_num [transpose_apply] at h01

/-- Sharpness witness over `ℚ`: the `2 × 2` swap matrix `[[0, 1], [1, 0]]` has determinant `-1`
and is invertible (`IsUnit`), yet admits no unpivoted Gauss–Borel factorization because its first
leading principal minor vanishes. -/
theorem isUnit_and_not_exists_isGaussBorel_swap_fin_two_rat :
    let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(0 : ℚ), 1], ![1, 0]]
    S.det = -1 ∧ IsUnit S ∧ ¬ ∃ L d U, S.IsGaussBorel L d U := by
  dsimp only
  have hdet : (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).det = -1 := by rw [det_fin_two]; norm_num
  refine ⟨hdet, (isUnit_iff_isUnit_det _).mpr (by rw [hdet]; norm_num), ?_⟩
  rw [exists_isGaussBorel_iff_forall_leadingPrincipalMinor_ne_zero]
  push Not
  refine ⟨0, ?_⟩
  rw [leadingPrincipalMinor_def, det_fin_one]; rfl

end Witnesses

end Matrix
