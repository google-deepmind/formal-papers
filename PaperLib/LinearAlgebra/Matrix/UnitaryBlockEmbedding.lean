module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary Block-Diagonal Subgroup Embedding

This module develops the block-diagonal embedding of `N × N` matrices into `M × M` matrices for
`N ≤ M` obtained by padding with an `(M - N) × (M - N)` identity block in the lower-right corner,
and establishes the induced injective group homomorphism and multiplicative equivalence from the
unitary group `U(N)` onto the nested subgroup of `U(M)`.

## Main definitions

* `Matrix.padBlockEquiv`: the index equivalence `Fin N ⊕ Fin (M - N) ≃ Fin M` for `N ≤ M`.
* `Matrix.unitaryPadBlock`: block-diagonal padding `A ↦ diag(A, I_{M - N})`.
* `Matrix.unitaryEmbedHom`: the injective group homomorphism
  `Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin M) ℂ`.
* `Matrix.nestedUnitarySubgroup`: the image subgroup of `Matrix.unitaryEmbedHom` in
  `Matrix.unitaryGroup (Fin M) ℂ`.
* `Matrix.unitarySubgroupMulEquiv`: the multiplicative equivalence
  `Matrix.unitaryGroup (Fin N) ℂ ≃* Matrix.nestedUnitarySubgroup N M hNM`.

All results are proved under standard Lean axioms.

## References

* M. M. Fedin, A. A. Morozov, *Mathematical aspects of the decomposition of diagonal U(N)
  operators*, arXiv:2510.11735 (2025) (source licensed under CC BY 4.0).
-/

namespace Matrix

public section

/-- The canonical index equivalence `Fin N ⊕ Fin (M - N) ≃ Fin M` for `N ≤ M`, sending the left
summand to `{0, …, N - 1}` and the right summand to `{N, …, M - 1}`. -/
def padBlockEquiv (N M : ℕ) (hNM : N ≤ M) : Fin N ⊕ Fin (M - N) ≃ Fin M :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM))

/-- Definitional unfolding of `padBlockEquiv`. -/
theorem padBlockEquiv_def (N M : ℕ) (hNM : N ≤ M) :
    padBlockEquiv N M hNM = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM)) := by
  rfl

/-- `padBlockEquiv` maps left indices via `Fin.castLE`. -/
@[simp]
theorem padBlockEquiv_inl (N M : ℕ) (hNM : N ≤ M) (i : Fin N) :
    padBlockEquiv N M hNM (Sum.inl i) = Fin.castLE hNM i := by
  ext
  simp [padBlockEquiv]

/-- `padBlockEquiv` shifts right indices by `N`. -/
@[simp]
theorem padBlockEquiv_inr_val (N M : ℕ) (hNM : N ≤ M) (j : Fin (M - N)) :
    (padBlockEquiv N M hNM (Sum.inr j) : ℕ) = N + j := by
  simp [padBlockEquiv]

/-- The inverse of `padBlockEquiv` sends `Fin.castLE hNM i` back to `Sum.inl i`. -/
@[simp]
theorem padBlockEquiv_symm_castLE (N M : ℕ) (hNM : N ≤ M) (i : Fin N) :
    (padBlockEquiv N M hNM).symm (Fin.castLE hNM i) = Sum.inl i := by
  rw [← padBlockEquiv_inl N M hNM i, Equiv.symm_apply_apply]

private theorem padBlockEquiv_symm_of_lt {N M : ℕ} (hNM : N ≤ M) (k : Fin M) (hk : (k : ℕ) < N) :
    (padBlockEquiv N M hNM).symm k = Sum.inl ⟨k, hk⟩ := by
  apply (padBlockEquiv N M hNM).injective
  rw [Equiv.apply_symm_apply, padBlockEquiv_inl]
  ext
  rfl

private theorem padBlockEquiv_symm_of_le {N M : ℕ} (hNM : N ≤ M) (k : Fin M) (hk : N ≤ (k : ℕ)) :
    (padBlockEquiv N M hNM).symm k = Sum.inr ⟨(k : ℕ) - N, Nat.sub_lt_sub_right hk k.isLt⟩ := by
  apply (padBlockEquiv N M hNM).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [padBlockEquiv_inr_val]
  exact (Nat.add_sub_of_le hk).symm

/-- Embeds an `N × N` matrix `A` into an `M × M` matrix (`N ≤ M`) as the block-diagonal matrix
`diag(A, I_{M - N})`. -/
def unitaryPadBlock {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin M) (Fin M) R :=
  (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (M - N)) (Fin (M - N)) R)).submatrix
    (padBlockEquiv N M hNM).symm (padBlockEquiv N M hNM).symm

/-- Definitional unfolding of `unitaryPadBlock`. -/
theorem unitaryPadBlock_def {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    unitaryPadBlock N M hNM A =
      (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (M - N)) (Fin (M - N)) R)).submatrix
        (padBlockEquiv N M hNM).symm (padBlockEquiv N M hNM).symm := by
  rfl

/-- Extracting the leading `N × N` principal submatrix of `unitaryPadBlock N M hNM A` recovers
`A`. -/
@[simp]
theorem unitaryPadBlock_submatrix_castLE {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    (unitaryPadBlock N M hNM A).submatrix (Fin.castLE hNM) (Fin.castLE hNM) = A := by
  ext i j
  simp [unitaryPadBlock]

/-- Entry evaluation of `unitaryPadBlock` on the leading `N × N` block. -/
@[simp]
theorem unitaryPadBlock_apply_castLE {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    unitaryPadBlock N M hNM A (Fin.castLE hNM i) (Fin.castLE hNM j) = A i j := by
  simp [unitaryPadBlock]

/-- Entry evaluation of `unitaryPadBlock` on the trailing `(M - N) × (M - N)` identity block. -/
@[simp]
theorem unitaryPadBlock_apply_inr {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) (j k : Fin (M - N)) :
    unitaryPadBlock N M hNM A
      (padBlockEquiv N M hNM (Sum.inr j))
      (padBlockEquiv N M hNM (Sum.inr k)) =
      if j = k then 1 else 0 := by
  simp [unitaryPadBlock, Matrix.one_apply]

/-- The upper-right off-diagonal block of `unitaryPadBlock` vanishes. -/
@[simp]
theorem unitaryPadBlock_apply_castLE_inr {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) (i : Fin N) (j : Fin (M - N)) :
    unitaryPadBlock N M hNM A (Fin.castLE hNM i) (padBlockEquiv N M hNM (Sum.inr j)) = 0 := by
  simp [unitaryPadBlock]

/-- The lower-left off-diagonal block of `unitaryPadBlock` vanishes. -/
@[simp]
theorem unitaryPadBlock_apply_inr_castLE {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) (i : Fin (M - N)) (j : Fin N) :
    unitaryPadBlock N M hNM A (padBlockEquiv N M hNM (Sum.inr i)) (Fin.castLE hNM j) = 0 := by
  simp [unitaryPadBlock]

/-- The block-diagonal embedding `unitaryPadBlock` is injective. -/
theorem unitaryPadBlock_injective {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) :
    Function.Injective (unitaryPadBlock (R := R) N M hNM) := by
  intro A B h
  have hsub := congrArg (fun X ↦ X.submatrix (Fin.castLE hNM) (Fin.castLE hNM)) h
  simpa using hsub

/-- Padding the `N × N` identity matrix yields the `M × M` identity matrix. -/
@[simp]
theorem unitaryPadBlock_one {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) :
    unitaryPadBlock N M hNM (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  rw [unitaryPadBlock, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block-diagonal padding is multiplicative. -/
theorem unitaryPadBlock_mul {R : Type*} [Semiring R]
    (N M : ℕ) (hNM : N ≤ M) (A B : Matrix (Fin N) (Fin N) R) :
    unitaryPadBlock N M hNM A * unitaryPadBlock N M hNM B =
      unitaryPadBlock N M hNM (A * B) := by
  rw [unitaryPadBlock, unitaryPadBlock, unitaryPadBlock,
    Matrix.submatrix_mul_equiv _ _ _ (padBlockEquiv N M hNM).symm]
  simp [Matrix.fromBlocks_multiply]

/-- Block-diagonal padding commutes with conjugate transposition. -/
@[simp]
theorem unitaryPadBlock_conjTranspose {R : Type*} [NonAssocSemiring R] [StarRing R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    (unitaryPadBlock N M hNM A)ᴴ = unitaryPadBlock N M hNM Aᴴ := by
  simp [unitaryPadBlock, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]

/-- Computing `Uᴴ * U` commutes with block-diagonal padding. -/
theorem unitaryPadBlock_conjTranspose_mul_self {R : Type*} [Semiring R] [StarRing R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    (unitaryPadBlock N M hNM A)ᴴ * unitaryPadBlock N M hNM A =
      unitaryPadBlock N M hNM (Aᴴ * A) := by
  rw [unitaryPadBlock_conjTranspose, unitaryPadBlock_mul]

/-- Computing `U * Uᴴ` commutes with block-diagonal padding. -/
theorem unitaryPadBlock_mul_conjTranspose_self {R : Type*} [Semiring R] [StarRing R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    unitaryPadBlock N M hNM A * (unitaryPadBlock N M hNM A)ᴴ =
      unitaryPadBlock N M hNM (A * Aᴴ) := by
  rw [unitaryPadBlock_conjTranspose, unitaryPadBlock_mul]

/-- A matrix `A` is unitary if and only if its block-diagonal padding `diag(A, I_{M - N})` is
unitary. -/
theorem unitaryPadBlock_mem_unitaryGroup_iff {R : Type*} [CommRing R] [StarRing R]
    (N M : ℕ) (hNM : N ≤ M) (A : Matrix (Fin N) (Fin N) R) :
    unitaryPadBlock N M hNM A ∈ Matrix.unitaryGroup (Fin M) R ↔
      A ∈ Matrix.unitaryGroup (Fin N) R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    unitaryPadBlock_mul_conjTranspose_self, ← unitaryPadBlock_one N M hNM]
  exact (unitaryPadBlock_injective N M hNM).eq_iff

/-- Block-diagonal padding of a diagonal matrix yields the diagonal matrix extended by `1` on
indices `≥ N`. -/
theorem unitaryPadBlock_diagonal {R : Type*} [Zero R] [One R]
    (N M : ℕ) (hNM : N ≤ M) (d : Fin N → R) :
    unitaryPadBlock N M hNM (Matrix.diagonal d) =
      Matrix.diagonal (fun k : Fin M ↦ if hk : (k : ℕ) < N then d ⟨k, hk⟩ else 1) := by
  ext i j
  by_cases hi : (i : ℕ) < N <;> by_cases hj : (j : ℕ) < N
  · rw [unitaryPadBlock, Matrix.submatrix_apply,
      padBlockEquiv_symm_of_lt hNM i hi, padBlockEquiv_symm_of_lt hNM j hj]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hi, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨(i : ℕ), hi⟩ : Fin N) ≠ ⟨(j : ℕ), hj⟩ := by
        intro h
        exact hij (Fin.ext (congrArg (Fin.val (n := N)) h))
      simp [hij, hne]
  · rw [unitaryPadBlock, Matrix.submatrix_apply,
      padBlockEquiv_symm_of_lt hNM i hi, padBlockEquiv_symm_of_le hNM j (Nat.le_of_not_lt hj)]
    have hij : i ≠ j := by
      intro h
      subst h
      exact hj hi
    simp [hij]
  · rw [unitaryPadBlock, Matrix.submatrix_apply,
      padBlockEquiv_symm_of_le hNM i (Nat.le_of_not_lt hi), padBlockEquiv_symm_of_lt hNM j hj]
    have hij : i ≠ j := by
      intro h
      subst h
      exact hi hj
    simp [hij]
  · rw [unitaryPadBlock, Matrix.submatrix_apply,
      padBlockEquiv_symm_of_le hNM i (Nat.le_of_not_lt hi),
      padBlockEquiv_symm_of_le hNM j (Nat.le_of_not_lt hj)]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.diagonal_apply, hi, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨(i : ℕ) - N, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩ :
          Fin (M - N)) ≠ ⟨(j : ℕ) - N, Nat.sub_lt_sub_right (Nat.le_of_not_lt hj) j.isLt⟩ := by
        intro h
        have hval : (i : ℕ) - N = (j : ℕ) - N := congrArg (Fin.val (n := M - N)) h
        have hi' : N ≤ (i : ℕ) := Nat.le_of_not_lt hi
        have hj' : N ≤ (j : ℕ) := Nat.le_of_not_lt hj
        exact hij (Fin.ext (by omega))
      simp [hij, hne]

/-- Block-diagonal padding embeds a complex diagonal phase matrix into `Matrix (Fin M) (Fin M) ℂ`
by extending the real phase vector with zeros on indices `≥ N`. -/
theorem unitaryPadBlock_diagonal_exp (N M : ℕ) (hNM : N ≤ M) (α : Fin N → ℝ) :
    unitaryPadBlock N M hNM
      (Matrix.diagonal (fun j : Fin N ↦ Complex.exp (Complex.I * (α j : ℂ)))) =
      Matrix.diagonal (fun k : Fin M ↦
        Complex.exp (Complex.I * ((if hk : (k : ℕ) < N then α ⟨k, hk⟩ else 0 : ℝ) : ℂ))) := by
  rw [unitaryPadBlock_diagonal]
  congr 1
  funext k
  by_cases hk : (k : ℕ) < N
  · simp [hk]
  · simp [hk]

/-- The group homomorphism `U(N) →* U(M)` for `N ≤ M` given by padding with `I_{M - N}`. -/
def unitaryEmbedHom (N M : ℕ) (hNM : N ≤ M) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin M) ℂ where
  toFun U := ⟨unitaryPadBlock N M hNM U.val,
    (unitaryPadBlock_mem_unitaryGroup_iff N M hNM U.val).mpr U.property⟩
  map_one' := Subtype.ext (unitaryPadBlock_one N M hNM)
  map_mul' U V := Subtype.ext (unitaryPadBlock_mul N M hNM U.val V.val).symm

/-- The underlying matrix of `unitaryEmbedHom N M hNM U` is `unitaryPadBlock N M hNM U`. -/
@[simp]
theorem unitaryEmbedHom_val (N M : ℕ) (hNM : N ≤ M) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (unitaryEmbedHom N M hNM U : Matrix (Fin M) (Fin M) ℂ) =
      unitaryPadBlock N M hNM (U : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

/-- The unitary block-diagonal embedding `unitaryEmbedHom` is injective. -/
theorem unitaryEmbedHom_injective (N M : ℕ) (hNM : N ≤ M) :
    Function.Injective (unitaryEmbedHom N M hNM) := by
  intro U V h
  apply Subtype.ext
  exact unitaryPadBlock_injective N M hNM (congrArg Subtype.val h)

/-- Whenever `N < M`, the trailing identity block is nonempty: there exists a tail index
`k : Fin M` with `N ≤ k` whose diagonal entry equals `1` for every matrix in the image of
`unitaryEmbedHom`. -/
theorem unitaryEmbedHom_tail_nonempty (N M : ℕ) (hNM : N < M) :
    ∃ k : Fin M, N ≤ (k : ℕ) ∧
      ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        (unitaryEmbedHom N M hNM.le U : Matrix (Fin M) (Fin M) ℂ) k k = 1 := by
  let j0 : Fin (M - N) := ⟨0, Nat.sub_pos_of_lt hNM⟩
  refine ⟨padBlockEquiv N M hNM.le (Sum.inr j0), ?_, ?_⟩
  · rw [padBlockEquiv_inr_val]
    exact Nat.le_add_right N j0
  · intro U
    simp

/-- The nested unitary subgroup `U(N) ≤ U(M)` realized as the range of `unitaryEmbedHom`. -/
def nestedUnitarySubgroup (N M : ℕ) (hNM : N ≤ M) :
    Subgroup (Matrix.unitaryGroup (Fin M) ℂ) :=
  (unitaryEmbedHom N M hNM).range

/-- Membership characterization for `nestedUnitarySubgroup`. -/
@[simp]
theorem mem_nestedUnitarySubgroup_iff (N M : ℕ) (hNM : N ≤ M)
    (V : Matrix.unitaryGroup (Fin M) ℂ) :
    V ∈ nestedUnitarySubgroup N M hNM ↔
      ∃ U : Matrix.unitaryGroup (Fin N) ℂ, unitaryEmbedHom N M hNM U = V :=
  MonoidHom.mem_range

private theorem submatrix_castLE_mem_unitaryGroup {N M : ℕ} (hNM : N ≤ M)
    (V : nestedUnitarySubgroup N M hNM) :
    (V.val : Matrix (Fin M) (Fin M) ℂ).submatrix (Fin.castLE hNM) (Fin.castLE hNM) ∈
      Matrix.unitaryGroup (Fin N) ℂ := by
  obtain ⟨U, hU⟩ := (mem_nestedUnitarySubgroup_iff N M hNM V.val).mp V.property
  rw [← hU, unitaryEmbedHom_val, unitaryPadBlock_submatrix_castLE]
  exact U.property

/-- Multiplicative equivalence between `U(N)` and the nested subgroup `nestedUnitarySubgroup`
of `U(M)`. -/
def unitarySubgroupMulEquiv (N M : ℕ) (hNM : N ≤ M) :
    Matrix.unitaryGroup (Fin N) ℂ ≃* nestedUnitarySubgroup N M hNM where
  toFun U := ⟨unitaryEmbedHom N M hNM U, ⟨U, rfl⟩⟩
  invFun V := ⟨(V.val : Matrix (Fin M) (Fin M) ℂ).submatrix (Fin.castLE hNM) (Fin.castLE hNM),
    submatrix_castLE_mem_unitaryGroup hNM V⟩
  left_inv U := by
    apply Subtype.ext
    simp
  right_inv V := by
    obtain ⟨U, hU⟩ := (mem_nestedUnitarySubgroup_iff N M hNM V.val).mp V.property
    apply Subtype.ext
    apply Subtype.ext
    simp [← hU]
  map_mul' U V := by
    apply Subtype.ext
    exact map_mul (unitaryEmbedHom N M hNM) U V

/-- The underlying `M × M` matrix of `unitarySubgroupMulEquiv N M hNM U` is
`unitaryPadBlock N M hNM U`. -/
@[simp]
theorem unitarySubgroupMulEquiv_coe_val (N M : ℕ) (hNM : N ≤ M)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((unitarySubgroupMulEquiv N M hNM U : Matrix.unitaryGroup (Fin M) ℂ) :
      Matrix (Fin M) (Fin M) ℂ) = unitaryPadBlock N M hNM (U : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

/-- Taking the leading `N × N` submatrix of the image under `unitarySubgroupMulEquiv` recovers
the original unitary matrix. -/
theorem unitarySubgroupMulEquiv_submatrix_castLE (N M : ℕ) (hNM : N ≤ M)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((unitarySubgroupMulEquiv N M hNM U : Matrix.unitaryGroup (Fin M) ℂ) :
      Matrix (Fin M) (Fin M) ℂ).submatrix (Fin.castLE hNM) (Fin.castLE hNM) =
      (U : Matrix (Fin N) (Fin N) ℂ) := by
  simp

/-- The inverse of `unitarySubgroupMulEquiv` extracts the leading `N × N` principal submatrix. -/
@[simp]
theorem unitarySubgroupMulEquiv_symm_val (N M : ℕ) (hNM : N ≤ M)
    (V : nestedUnitarySubgroup N M hNM) :
    ((unitarySubgroupMulEquiv N M hNM).symm V : Matrix (Fin N) (Fin N) ℂ) =
      ((V : Matrix.unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ).submatrix
        (Fin.castLE hNM) (Fin.castLE hNM) := by
  rfl

/-- Concrete non-vacuity witness embedding a non-identity `3 × 3` unitary matrix into `U(4)`. -/
theorem unitaryPadBlock_three_four_witness :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      U ≠ 1 ∧
      (unitaryEmbedHom 3 4 (by omega) U : Matrix (Fin 4) (Fin 4) ℂ)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = Complex.I ∧
      (unitaryEmbedHom 3 4 (by omega) U : Matrix (Fin 4) (Fin 4) ℂ)
        ⟨3, by omega⟩ ⟨3, by omega⟩ = 1 ∧
      unitaryEmbedHom 3 4 (by omega) U ∈ nestedUnitarySubgroup 3 4 (by omega) := by
  let d : Fin 3 → ℂ := ![Complex.I, -1, -Complex.I]
  have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d]
  refine ⟨⟨Matrix.diagonal d, hd⟩, ?_, ?_, ?_, ⟨⟨Matrix.diagonal d, hd⟩, rfl⟩⟩
  · intro h1
    have h00 := congrArg (fun M : Matrix.unitaryGroup (Fin 3) ℂ ↦
      (M : Matrix (Fin 3) (Fin 3) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩) h1
    simp only [d, Submonoid.coe_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
    have him := congrArg Complex.im h00
    simp at him
  · have hcast : (⟨0, by omega⟩ : Fin 4) = Fin.castLE (by omega : 3 ≤ 4) ⟨0, by omega⟩ := rfl
    rw [unitaryEmbedHom_val, hcast, unitaryPadBlock_apply_castLE]
    simp [d]
  · have hinr : (⟨3, by omega⟩ : Fin 4) =
        padBlockEquiv 3 4 (by omega) (Sum.inr ⟨0, by omega⟩) := by
      apply Fin.ext
      rw [padBlockEquiv_inr_val]
      rfl
    rw [unitaryEmbedHom_val, hinr, unitaryPadBlock_apply_inr]
    simp

end

end Matrix
