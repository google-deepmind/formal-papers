module

public import PaperLib.LinearAlgebra.Matrix.MMatrix

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.Connected

/-!
# Principal Submatrices and Inverse Positivity of Nonsingular M-Matrices

This module develops principal submatrix inheritance, entrywise inverse nonnegativity, diagonal
inverse positivity, and the Berman–Plemmons strict inverse positivity characterization for real
nonsingular M-matrices, extending `PaperLib.LinearAlgebra.Matrix.MMatrix`:

1. **Principal submatrix inheritance and symmetries**: principal submatrices along injective
   index maps and `Matrix.submatrixClass` inherit `Matrix.IsPMatrix`
   (`Matrix.IsPMatrix.submatrix_of_injective`, `Matrix.IsPMatrix.submatrixClass`),
   `Matrix.IsNonsingularMMatrix` (`Matrix.IsNonsingularMMatrix.submatrix_of_injective`,
   `Matrix.IsNonsingularMMatrix.submatrixClass`), and `Matrix.IsMMatrix`
   (`Matrix.IsMMatrix.submatrix_of_injective`, `Matrix.IsMMatrix.submatrixClass`), complementing
   `Matrix.IsZMatrix.submatrix_of_injective`, together with simultaneous reindexing equivalences and
   transposition invariance.
2. **Entrywise nonnegativity and positive diagonal of the inverse**: for any nonsingular M-matrix
   `A : Matrix ι ι ℝ`, writing `A = α • (1 - α⁻¹ • N)` with `N ≥ 0` and `perronRoot N < α` yields
   convergent Neumann partial sums `∑ k < K, (α⁻¹ • N) ^ k = α • A⁻¹ - α • A⁻¹ * (α⁻¹ • N) ^ K`
   tending entrywise to `α • A⁻¹`, proving `Matrix.IsNonsingularMMatrix.isEntrywiseNonneg_inv`,
   `Matrix.IsNonsingularMMatrix.inv_apply_nonneg`, and `Matrix.IsNonsingularMMatrix.inv_diag_pos`,
   as well as inverse monotonicity (`Matrix.IsNonsingularMMatrix.vec_nonneg_of_mulVec_nonneg`,
   `Matrix.IsNonsingularMMatrix.vec_le_of_mulVec_le`).
3. **Berman–Plemmons strict inverse positivity**: a nonsingular M-matrix `A` that is
   block-irreducible has strictly positive inverse entries `0 < A⁻¹ i j` for all `i, j`
   (`Matrix.IsNonsingularMMatrix.inv_apply_pos_of_isBlockIrreducible`). Conversely, on a nonempty
   index type, strict entrywise positivity of `A⁻¹` characterizes `A.IsBlockIrreducible`
   (`Matrix.IsNonsingularMMatrix.inv_pos_iff_isBlockIrreducible`). Equivalent forms via
   Perron–Frobenius irreducibility of `α • 1 - A`
   (`Matrix.IsNonsingularMMatrix.inv_pos_of_isIrreducible`,
   `Matrix.IsIrreducible.inv_smul_one_sub_pos`,
   `Matrix.IsZMatrix.isBlockIrreducible_iff_isIrreducible_smul_one_sub`,
   `Matrix.IsNonsingularMMatrix.inv_pos_iff_isIrreducible_smul_one_sub`) and via strong connectivity
   of the off-diagonal positive-entry graph of `-A`
   (`Matrix.IsZMatrix.isBlockIrreducible_iff_forall_reflTransGen_neg`,
   `Matrix.IsNonsingularMMatrix.inv_pos_of_forall_reflTransGen_neg`) are also provided,
   together with strict positivity of solutions
   (`Matrix.IsNonsingularMMatrix.pos_of_mulVec_nonneg_ne_zero`).
4. **Concrete `Fin 2` witnesses**: the block-irreducible nonsingular M-matrix
   `![![2, -1], ![-1, 2]]` with explicit strictly positive inverse
   `![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]]`, and the block-reducible upper-triangular nonsingular
   M-matrix `![![1, -1], ![0, 1]]` whose inverse `![![1, 1], ![0, 1]]` is entrywise nonnegative
   with positive diagonal yet fails strict entrywise positivity.

## Main declarations

* `Matrix.IsPMatrix.submatrix_of_injective`, `Matrix.IsPMatrix.submatrixClass`,
  `Matrix.IsNonsingularMMatrix.submatrix_of_injective`,
  `Matrix.IsNonsingularMMatrix.submatrixClass`, `Matrix.IsMMatrix.submatrix_of_injective`,
  `Matrix.IsMMatrix.submatrixClass`, `Matrix.isNonsingularMMatrix_submatrix_equiv_iff`,
  `Matrix.isMMatrix_submatrix_equiv_iff`, `Matrix.IsNonsingularMMatrix.transpose`,
  `Matrix.isNonsingularMMatrix_transpose_iff`, `Matrix.IsMMatrix.transpose`,
  `Matrix.isMMatrix_transpose_iff`.
* `Matrix.IsNonsingularMMatrix.isEntrywiseNonneg_inv`,
  `Matrix.IsNonsingularMMatrix.inv_apply_nonneg`,
  `Matrix.IsNonsingularMMatrix.inv_diag_pos`,
  `Matrix.IsNonsingularMMatrix.vec_nonneg_of_mulVec_nonneg`,
  `Matrix.IsNonsingularMMatrix.vec_le_of_mulVec_le`.
* `Matrix.IsNonsingularMMatrix.inv_apply_pos_of_isBlockIrreducible`,
  `Matrix.IsNonsingularMMatrix.isBlockIrreducible_of_inv_pos`,
  `Matrix.IsNonsingularMMatrix.inv_pos_iff_isBlockIrreducible`,
  `Matrix.IsZMatrix.isBlockIrreducible_iff_isIrreducible_smul_one_sub`,
  `Matrix.IsNonsingularMMatrix.inv_pos_of_isIrreducible`,
  `Matrix.IsIrreducible.inv_smul_one_sub_pos`,
  `Matrix.IsNonsingularMMatrix.inv_pos_iff_isIrreducible_smul_one_sub`,
  `Matrix.IsZMatrix.isBlockIrreducible_iff_forall_reflTransGen_neg`,
  `Matrix.IsNonsingularMMatrix.inv_pos_of_forall_reflTransGen_neg`,
  `Matrix.IsNonsingularMMatrix.pos_of_mulVec_nonneg_ne_zero`.
* `Matrix.exists_isNonsingularMMatrix_isBlockIrreducible_inv_pos_twoByTwo`,
  `Matrix.exists_isNonsingularMMatrix_not_inv_pos_twoByTwo`.

## References

* Jiayu Shao, Lihua You, *On some properties of three different types of triangular blocked
  tensors*, arXiv:1604.08442 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Principal submatrix inheritance and symmetries -/

section PrincipalSubmatrix

/-- Principal submatrices along injective maps inherit `Matrix.IsPMatrix`. -/
theorem IsPMatrix.submatrix_of_injective {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [CommRing R] [PartialOrder R] {A : Matrix ι ι R} (hA : A.IsPMatrix)
    {f : κ → ι} (hf : Function.Injective f) : (A.submatrix f f).IsPMatrix :=
  hA.submatrix_injective hf

/-- Principal submatrices on subsets `J : Set ι` (`Matrix.submatrixClass`) inherit
`Matrix.IsPMatrix`. -/
theorem IsPMatrix.submatrixClass {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]
    {A : Matrix ι ι R} (hA : A.IsPMatrix) (J : Set ι) [DecidableEq J] :
    (submatrixClass A J).IsPMatrix := by
  rw [submatrixClass_def]
  exact hA.submatrix_of_injective Subtype.val_injective

section RealSubmatrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every principal submatrix along an injective index map of a nonsingular M-matrix is a
nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.submatrix_of_injective {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {f : κ → ι} (hf : Function.Injective f) :
    (A.submatrix f f).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.submatrix_of_injective hf, hA.isPMatrix.submatrix_of_injective hf⟩

/-- Every principal submatrix `Matrix.submatrixClass A J` of a nonsingular M-matrix is a
nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.submatrixClass {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (J : Set ι) [Fintype J] [DecidableEq J] : (submatrixClass A J).IsNonsingularMMatrix := by
  rw [submatrixClass_def]
  exact hA.submatrix_of_injective Subtype.val_injective

/-- Every principal submatrix along an injective index map of an M-matrix is an M-matrix. -/
theorem IsMMatrix.submatrix_of_injective {A : Matrix ι ι ℝ} (hA : A.IsMMatrix)
    {f : κ → ι} (hf : Function.Injective f) : (A.submatrix f f).IsMMatrix := by
  obtain ⟨hZ, hshift⟩ := isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hZ.submatrix_of_injective hf, fun ε hε ↦ ?_⟩
  have hsub : A.submatrix f f + ε • (1 : Matrix κ κ ℝ) =
      (A + ε • (1 : Matrix ι ι ℝ)).submatrix f f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hf.ne hij]
  rw [hsub]
  exact (hshift ε hε).submatrix_of_injective hf

/-- Every principal submatrix `Matrix.submatrixClass A J` of an M-matrix is an M-matrix. -/
theorem IsMMatrix.submatrixClass {A : Matrix ι ι ℝ} (hA : A.IsMMatrix)
    (J : Set ι) [Fintype J] [DecidableEq J] : (submatrixClass A J).IsMMatrix := by
  rw [submatrixClass_def]
  exact hA.submatrix_of_injective Subtype.val_injective

/-- Simultaneous reindexing along an equivalence preserves and reflects nonsingular M-matrices. -/
theorem isNonsingularMMatrix_submatrix_equiv_iff {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (A.submatrix e e).IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_of_injective e.symm.injective,
    fun h ↦ h.submatrix_of_injective e.injective⟩

/-- Simultaneous reindexing along an equivalence preserves and reflects M-matrices. -/
theorem isMMatrix_submatrix_equiv_iff {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (A.submatrix e e).IsMMatrix ↔ A.IsMMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_of_injective e.symm.injective,
    fun h ↦ h.submatrix_of_injective e.injective⟩

end RealSubmatrix

section Transpose

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transposition preserves nonsingular M-matrices. -/
theorem IsNonsingularMMatrix.transpose {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    Aᵀ.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.transpose, hA.isPMatrix.transpose⟩

/-- A real square matrix is a nonsingular M-matrix iff its transpose is. -/
theorem isNonsingularMMatrix_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsNonsingularMMatrix.transpose⟩

/-- Transposition preserves M-matrices. -/
theorem IsMMatrix.transpose {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) : Aᵀ.IsMMatrix := by
  obtain ⟨hZ, hshift⟩ := isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hZ.transpose, fun ε hε ↦ ?_⟩
  have htr : Aᵀ + ε • (1 : Matrix ι ι ℝ) = (A + ε • (1 : Matrix ι ι ℝ))ᵀ := by
    simp [transpose_add, transpose_smul, transpose_one]
  rw [htr]
  exact (hshift ε hε).transpose

/-- A real square matrix is an M-matrix iff its transpose is. -/
theorem isMMatrix_transpose_iff {A : Matrix ι ι ℝ} : Aᵀ.IsMMatrix ↔ A.IsMMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsMMatrix.transpose⟩

end Transpose

end PrincipalSubmatrix

/-! ### 2. Inverse nonnegativity and diagonal positivity of nonsingular M-matrices -/

section InverseNonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nonsingularMMatrix_inv_bounds {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    (∀ i j : ι, 0 ≤ A⁻¹ i j) ∧ (∀ i : ι, 0 < A⁻¹ i i) := by
  obtain ⟨α, N, _, hN, hρ, hEq⟩ := isNonsingularMMatrix_iff.mp hA
  have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  let B : Matrix ι ι ℝ := α⁻¹ • N
  have hB_nn : B.IsEntrywiseNonneg := hN.smul (inv_nonneg.mpr hα_pos.le)
  have hB_pow : ∀ k : ℕ, B ^ k = (α⁻¹ ^ k) • (N ^ k) := fun k ↦ smul_pow α⁻¹ N k
  obtain ⟨C, hC_pos, r, ⟨hr_pos, hr_lt⟩, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hρ
  have hB_tendsto (i j : ι) : Tendsto (fun k : ℕ ↦ (B ^ k) i j) atTop (𝓝 0) := by
    have hq0 : 0 ≤ r / α := div_nonneg hr_pos.le hα_pos.le
    have hq1 : r / α < 1 := (div_lt_one hα_pos).mpr hr_lt
    have hlim : Tendsto (fun k : ℕ ↦ C * (r / α) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
    refine squeeze_zero_norm (fun k ↦ ?_) hlim
    rw [hB_pow k, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hα_pos.le) k)]
    calc α⁻¹ ^ k * |(N ^ k) i j|
        ≤ α⁻¹ ^ k * (C * r ^ k) :=
          mul_le_mul_of_nonneg_left (hbound k i j) (pow_nonneg (inv_nonneg.mpr hα_pos.le) k)
      _ = C * (r / α) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hA_fac : A = α • ((1 : Matrix ι ι ℝ) - B) := by
    rw [hEq, smul_sub, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  have hinv_sub : (α • A⁻¹) * (1 - B) = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hA_fac, Matrix.nonsing_inv_mul A hdet]
  have hinv_B : (α • A⁻¹) * B = α • A⁻¹ - 1 := by
    have hsub : α • A⁻¹ - (α • A⁻¹) * B = 1 := by
      calc α • A⁻¹ - (α • A⁻¹) * B = (α • A⁻¹) * (1 - B) := by
              rw [Matrix.mul_sub, Matrix.mul_one]
        _ = 1 := hinv_sub
    exact (sub_eq_of_eq_add' (eq_add_of_sub_eq hsub)).symm
  let S : ℕ → Matrix ι ι ℝ := fun K ↦ ∑ k ∈ Finset.range K, B ^ k
  have hS_eq : ∀ K : ℕ, S K = α • A⁻¹ - (α • A⁻¹) * B ^ K := by
    intro K
    induction K with
    | zero => simp [S]
    | succ K ih =>
      rw [show S (K + 1) = S K + B ^ K from Finset.sum_range_succ _ K, ih, pow_succ',
        ← Matrix.mul_assoc, hinv_B, sub_mul, Matrix.one_mul]
      abel
  have hS_tendsto (i j : ι) : Tendsto (fun K : ℕ ↦ (S K) i j) atTop (𝓝 (α * A⁻¹ i j)) := by
    have hsum_lim : Tendsto (fun K : ℕ ↦ ∑ l : ι, (α * A⁻¹ i l) * (B ^ K) l j) atTop (𝓝 0) := by
      have hterm : ∀ l : ι, Tendsto (fun K : ℕ ↦ (α * A⁻¹ i l) * (B ^ K) l j) atTop (𝓝 0) :=
        fun l ↦ by simpa using tendsto_const_nhds.mul (hB_tendsto l j)
      simpa using tendsto_finsetSum Finset.univ fun l _ ↦ hterm l
    have heq : (fun K : ℕ ↦ (S K) i j) =
        fun K : ℕ ↦ α * A⁻¹ i j - ∑ l : ι, (α * A⁻¹ i l) * (B ^ K) l j := by
      funext K
      rw [hS_eq K, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
      simp [Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    simpa using tendsto_const_nhds.sub hsum_lim
  constructor
  · intro i j
    have hge : 0 ≤ α * A⁻¹ i j := ge_of_tendsto (hS_tendsto i j) <|
      Filter.Eventually.of_forall fun K ↦ by
        dsimp only [S]
        rw [Matrix.sum_apply]
        exact Finset.sum_nonneg fun k _ ↦ (hB_nn.pow k).apply i j
    exact nonneg_of_mul_nonneg_right hge hα_pos
  · intro i
    have hge : 1 ≤ α * A⁻¹ i i := ge_of_tendsto (hS_tendsto i i) <|
      Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ by
        dsimp only [S]
        rw [Matrix.sum_apply]
        have h0 : (B ^ 0) i i = 1 := by simp
        calc (1 : ℝ) = (B ^ 0) i i := h0.symm
          _ ≤ ∑ k ∈ Finset.range K, (B ^ k) i i :=
              Finset.single_le_sum (fun k _ ↦ (hB_nn.pow k).apply i i)
                (Finset.mem_range.mpr hK)⟩
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hge) hα_pos.le

/-- Entrywise nonnegativity of the inverse of any real nonsingular M-matrix (`A⁻¹ ≥ 0` entrywise).
-/
theorem IsNonsingularMMatrix.inv_apply_nonneg {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (i j : ι) : 0 ≤ A⁻¹ i j :=
  (nonsingularMMatrix_inv_bounds hA).1 i j

/-- The inverse of any real nonsingular M-matrix is entrywise nonnegative. -/
theorem IsNonsingularMMatrix.isEntrywiseNonneg_inv {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A⁻¹.IsEntrywiseNonneg :=
  fun i j ↦ hA.inv_apply_nonneg i j

/-- Every diagonal entry of the inverse of a real nonsingular M-matrix is strictly positive. -/
theorem IsNonsingularMMatrix.inv_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (i : ι) : 0 < A⁻¹ i i :=
  (nonsingularMMatrix_inv_bounds hA).2 i

/-- Inverse monotonicity (nonnegativity): if `A` is a nonsingular M-matrix and `0 ≤ A *ᵥ x`, then
`0 ≤ x`. -/
theorem IsNonsingularMMatrix.vec_nonneg_of_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {x : ι → ℝ} (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hx_eq : x = A⁻¹ *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  intro i
  rw [hx_eq]
  exact hA.isEntrywiseNonneg_inv.mulVec_nonneg hx i

/-- Inverse comparison monotonicity: if `A` is a nonsingular M-matrix and `A *ᵥ x ≤ A *ᵥ y`, then
`x ≤ y`. -/
theorem IsNonsingularMMatrix.vec_le_of_mulVec_le {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {x y : ι → ℝ} (hxy : A *ᵥ x ≤ A *ᵥ y) : x ≤ y := by
  have hnn : 0 ≤ A *ᵥ (y - x) := by
    rw [Matrix.mulVec_sub]
    intro i
    exact sub_nonneg.mpr (hxy i)
  intro i
  exact sub_nonneg.mp (hA.vec_nonneg_of_mulVec_nonneg hnn i)

end InverseNonneg

/-! ### 3. Berman–Plemmons strict inverse positivity for irreducible nonsingular M-matrices -/

section BermanPlemmons

private lemma exists_notMem_finset {ι : Type*} [Fintype ι] {s : Finset ι}
    (hsu : s ≠ Finset.univ) : ∃ i : ι, i ∉ s := by
  by_contra hall
  push Not at hall
  exact hsu (Finset.eq_univ_of_forall hall)

/-- On a nonempty finite index type, a Z-matrix `A` is block-irreducible iff the off-diagonal
positive-entry graph of `-A` (`a ≠ b ∧ 0 < (-A) a b`, equivalently `a ≠ b ∧ A a b < 0`) is
strongly connected. -/
theorem IsZMatrix.isBlockIrreducible_iff_forall_reflTransGen_neg {ι R : Type*} [Fintype ι]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] [Nonempty ι] {A : Matrix ι ι R}
    (hZ : A.IsZMatrix) :
    A.IsBlockIrreducible ↔
      ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < (-A) a b) i j := by
  have hoff : ∀ i j, i ≠ j → 0 ≤ (-A) i j := fun i j hij ↦
    neg_nonneg.mpr (hZ.offDiag_nonpos hij)
  constructor
  · intro hirr
    exact ((isBlockIrreducible_neg_iff A).mpr hirr).forall_reflTransGen_ne_and_pos hoff
  · intro hconn
    rw [forall_reflTransGen_ne_and_pos_iff (-A) hoff] at hconn
    refine ⟨‹Nonempty ι›, fun ⟨s, hs_ne, hsu, hzero⟩ ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := exists_notMem_finset hsu
    obtain ⟨j₀, hj₀⟩ := hs_ne
    refine hconn (s : Set ι)ᶜ ⟨i₀, hi₀⟩ ?_ fun i hi j hj ↦ ?_
    · intro huniv
      have hj_in : j₀ ∈ (s : Set ι)ᶜ := huniv ▸ Set.mem_univ j₀
      exact hj_in hj₀
    · simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hi hj
      simp [hzero i hi j hj]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Berman–Plemmons theorem (block-irreducible form)**: the inverse of a block-irreducible real
nonsingular M-matrix has strictly positive entries everywhere (`0 < A⁻¹ i j`). -/
theorem IsNonsingularMMatrix.inv_apply_pos_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hirr : A.IsBlockIrreducible) (i j : ι) : 0 < A⁻¹ i j := by
  let s : Finset ι := Finset.univ.filter fun k ↦ 0 < A⁻¹ k j
  have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA.inv_diag_pos j⟩
  have hs_ne : s.Nonempty := ⟨j, hj_mem⟩
  by_cases hsu : s = Finset.univ
  · have hi_mem : i ∈ s := by rw [hsu]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi_mem).2
  · exfalso
    apply hirr.not_isBlockReducible
    refine ⟨s, hs_ne, hsu, fun a ha k hk ↦ ?_⟩
    have ha_inv : A⁻¹ a j = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩))
        (hA.inv_apply_nonneg a j)
    have haj : a ≠ j := fun h ↦ ha (h ▸ hj_mem)
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    have hprod : (A * A⁻¹) a j = 0 := by
      rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_apply_ne haj]
    have hsum_s : ∑ l ∈ s, A a l * A⁻¹ l j = 0 := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl s] at hprod
      have hcompl : ∑ l ∈ sᶜ, A a l * A⁻¹ l j = 0 := Finset.sum_eq_zero fun l hl ↦ by
        have hl_not : l ∉ s := Finset.mem_compl.mp hl
        have hl0 : A⁻¹ l j = 0 :=
          le_antisymm
            (not_lt.mp fun hlt ↦ hl_not (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩))
            (hA.inv_apply_nonneg l j)
        rw [hl0, mul_zero]
      linarith
    have hnonpos : ∀ l ∈ s, A a l * A⁻¹ l j ≤ 0 := fun l hl ↦ by
      have hal : a ≠ l := fun h ↦ ha (h ▸ hl)
      have hl_pos : 0 < A⁻¹ l j := (Finset.mem_filter.mp hl).2
      exact mul_nonpos_of_nonpos_of_nonneg (hA.isZMatrix.offDiag_nonpos hal) hl_pos.le
    have hk_term : A a k * A⁻¹ k j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_s k hk
    have hk_pos : 0 < A⁻¹ k j := (Finset.mem_filter.mp hk).2
    exact (mul_eq_zero.mp hk_term).resolve_right hk_pos.ne'

/-- **Converse Berman–Plemmons theorem**: on a nonempty finite index type, if a nonsingular
M-matrix `A` has strictly entrywise positive inverse, then `A` is block-irreducible. -/
theorem IsNonsingularMMatrix.isBlockIrreducible_of_inv_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hpos : ∀ i j : ι, 0 < A⁻¹ i j) : A.IsBlockIrreducible := by
  refine ⟨‹Nonempty ι›, fun ⟨s, hs_ne, hsu, hzero⟩ ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hs_ne
  obtain ⟨i₀, hi₀⟩ := exists_notMem_finset hsu
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let sc : Finset ι := sᶜ
  let As : Matrix sc sc ℝ := A.submatrix Subtype.val Subtype.val
  have hAs : As.IsNonsingularMMatrix := hA.submatrix_of_injective Subtype.val_injective
  let v : sc → ℝ := fun x ↦ A⁻¹ x.val j₀
  have hv0 : As *ᵥ v = 0 := by
    ext x
    have hx_not : x.val ∉ s := Finset.mem_compl.mp x.property
    have hne : x.val ≠ j₀ := fun h ↦ hx_not (h ▸ hj₀)
    have hprod : (A * A⁻¹) x.val j₀ = 0 := by
      rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl s] at hprod
    have hs_zero : ∑ k ∈ s, A x.val k * A⁻¹ k j₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero x.val hx_not k hk, zero_mul]
    have hsc_zero : ∑ k ∈ sc, A x.val k * A⁻¹ k j₀ = 0 := by
      change ∑ k ∈ sᶜ, A x.val k * A⁻¹ k j₀ = 0
      linarith
    rw [← Finset.sum_coe_sort sc (fun k ↦ A x.val k * A⁻¹ k j₀)] at hsc_zero
    simpa [Matrix.mulVec, dotProduct, As, v] using hsc_zero
  have hv_eq : v = 0 := hAs.isPMatrix.mulVec_injective (hv0.trans (Matrix.mulVec_zero As).symm)
  have hi₀_zero : A⁻¹ i₀ j₀ = 0 := congrFun hv_eq ⟨i₀, Finset.mem_compl.mpr hi₀⟩
  exact (hpos i₀ j₀).ne' hi₀_zero

/-- **Berman–Plemmons equivalence**: on a nonempty finite index type, the inverse of a nonsingular
M-matrix `A` is strictly positive entrywise if and only if `A` is block-irreducible. -/
theorem IsNonsingularMMatrix.inv_pos_iff_isBlockIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : (∀ i j : ι, 0 < A⁻¹ i j) ↔ A.IsBlockIrreducible :=
  ⟨hA.isBlockIrreducible_of_inv_pos, hA.inv_apply_pos_of_isBlockIrreducible⟩

/-- On a nonempty finite index type, a Z-matrix `A` is block-irreducible if and only if
`α • 1 - A` is irreducible in the Perron–Frobenius sense for any `α` strictly exceeding all
diagonal entries of `A`. -/
theorem IsZMatrix.isBlockIrreducible_iff_isIrreducible_smul_one_sub {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] [Nonempty ι] {A : Matrix ι ι R} (hZ : A.IsZMatrix)
    {α : R} (hα : ∀ i, A i i < α) :
    A.IsBlockIrreducible ↔ (α • (1 : Matrix ι ι R) - A).IsIrreducible := by
  constructor
  · intro hirr
    exact hirr.isIrreducible_smul_one_sub hZ hα
  · intro hirr
    have hbirr : (α • (1 : Matrix ι ι R) - A).IsBlockIrreducible := hirr.isBlockIrreducible
    have heq : α • (1 : Matrix ι ι R) - A = -A + diagonal (fun _ ↦ α) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, sub_eq_neg_add]
    rw [heq, isBlockIrreducible_add_diagonal_iff, isBlockIrreducible_neg_iff] at hbirr
    exact hbirr

/-- Strict entrywise inverse positivity of a nonsingular M-matrix `A` whenever `α • 1 - A` is
irreducible in the Perron–Frobenius sense for some `α : ℝ`. -/
theorem IsNonsingularMMatrix.inv_pos_of_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {α : ℝ} (hirr : (α • (1 : Matrix ι ι ℝ) - A).IsIrreducible)
    (i j : ι) : 0 < A⁻¹ i j := by
  have : Nonempty ι := ⟨i⟩
  have hbirr : (α • (1 : Matrix ι ι ℝ) - A).IsBlockIrreducible := hirr.isBlockIrreducible
  have heq : α • (1 : Matrix ι ι ℝ) - A = -A + diagonal (fun _ ↦ α) := by
    ext r c
    by_cases hrc : r = c <;> simp [hrc, sub_eq_neg_add]
  rw [heq, isBlockIrreducible_add_diagonal_iff, isBlockIrreducible_neg_iff] at hbirr
  exact hA.inv_apply_pos_of_isBlockIrreducible hbirr i j

/-- For an irreducible nonnegative matrix `N` and `perronRoot N < α`, `(α • 1 - N)⁻¹` is strictly
positive entrywise. -/
theorem IsIrreducible.inv_smul_one_sub_pos {N : Matrix ι ι ℝ} (hN : N.IsIrreducible) {α : ℝ}
    (hρ : perronRoot N < α) (i j : ι) : 0 < (α • (1 : Matrix ι ι ℝ) - N)⁻¹ i j := by
  have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  have hM : (α • (1 : Matrix ι ι ℝ) - N).IsNonsingularMMatrix :=
    ⟨α, N, hα_pos.le, fun r c ↦ hN.nonneg r c, hρ, rfl⟩
  exact hM.inv_pos_of_isIrreducible (α := α) (by simpa using hN) i j

/-- On a nonempty finite index type, a nonsingular M-matrix `A` has strictly positive inverse iff
`α • 1 - A` is irreducible for any `α` strictly exceeding all diagonal entries of `A`. -/
theorem IsNonsingularMMatrix.inv_pos_iff_isIrreducible_smul_one_sub [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) {α : ℝ} (hα : ∀ i, A i i < α) :
    (∀ i j : ι, 0 < A⁻¹ i j) ↔ (α • (1 : Matrix ι ι ℝ) - A).IsIrreducible := by
  rw [hA.inv_pos_iff_isBlockIrreducible,
    hA.isZMatrix.isBlockIrreducible_iff_isIrreducible_smul_one_sub hα]

/-- If `A` is a nonsingular M-matrix whose off-diagonal negative-entry graph (`0 < (-A) a b`) is
strongly connected, then every entry of `A⁻¹` is strictly positive. -/
theorem IsNonsingularMMatrix.inv_pos_of_forall_reflTransGen_neg {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < (-A) a b) i j)
    (i j : ι) : 0 < A⁻¹ i j := by
  have : Nonempty ι := ⟨i⟩
  exact hA.inv_apply_pos_of_isBlockIrreducible
    ((hA.isZMatrix.isBlockIrreducible_iff_forall_reflTransGen_neg).mpr hconn) i j

/-- Strict positivity of solutions for block-irreducible nonsingular M-matrices: if `0 ≤ A *ᵥ x`
and `A *ᵥ x ≠ 0`, then `0 < x i` for all `i`. -/
theorem IsNonsingularMMatrix.pos_of_mulVec_nonneg_ne_zero {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hirr : A.IsBlockIrreducible) {x : ι → ℝ}
    (hx : 0 ≤ A *ᵥ x) (hne : A *ᵥ x ≠ 0) (i : ι) : 0 < x i := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hx_eq : x = A⁻¹ *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hj_pos : 0 < (A *ᵥ x) j := lt_of_le_of_ne (hx j) hj.symm
  rw [hx_eq, Matrix.mulVec, dotProduct]
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hA.inv_apply_nonneg i k) (hx k))
    ⟨j, Finset.mem_univ j, mul_pos (hA.inv_apply_pos_of_isBlockIrreducible hirr i j) hj_pos⟩

end BermanPlemmons

/-! ### 4. Concrete `Fin 2` witnesses (non-vacuity and sharpness) -/

section Witnesses

private lemma fin_two_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isNonsingularMMatrix_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 0 1 ≤ 0) (h10 : A 1 0 ≤ 0) (h00 : 0 < A 0 0) (h11 : 0 < A 1 1)
    (hdet : 0 < A.det) : A.IsNonsingularMMatrix := by
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rwa [principalMinor_univ]
    · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl <;>
        simpa [principalMinor_singleton]
  exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![2, -1], ![-1, 2]]` is a
block-irreducible nonsingular M-matrix with explicit inverse `![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]]`
whose entries are all strictly positive. -/
theorem exists_isNonsingularMMatrix_isBlockIrreducible_inv_pos_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsNonsingularMMatrix ∧ A.IsBlockIrreducible ∧
        A⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] ∧
        ∀ i j : Fin 2, 0 < A⁻¹ i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hns : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_fin_two (by norm_num [A]) (by norm_num [A])
      (by norm_num [A]) (by norm_num [A]) (by rw [det_fin_two]; norm_num [A])
  have hbirr : A.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hsu, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide); norm_num [A] at this
    · have := hzero 0 (by decide) 1 (by decide); norm_num [A] at this
  have hinv_eq : A⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨A, hns, hbirr, hinv_eq, hns.inv_apply_pos_of_isBlockIrreducible hbirr⟩

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: the upper-triangular matrix
`![![1, -1], ![0, 1]]` is a block-reducible nonsingular M-matrix with explicit inverse
`![![1, 1], ![0, 1]]`, which is entrywise nonnegative with strictly positive diagonal yet fails
strict entrywise positivity (`A⁻¹ 1 0 = 0`). -/
theorem exists_isNonsingularMMatrix_not_inv_pos_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsNonsingularMMatrix ∧ A.IsBlockReducible ∧
        A⁻¹ = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] ∧
        A⁻¹.IsEntrywiseNonneg ∧ (∀ i : Fin 2, 0 < A⁻¹ i i) ∧
        ¬ ∀ i j : Fin 2, 0 < A⁻¹ i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 1]]
  have hns : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_fin_two (by norm_num [A]) (by norm_num [A])
      (by norm_num [A]) (by norm_num [A]) (by rw [det_fin_two]; norm_num [A])
  have hred : A.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, by decide, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hinv_eq : A⁻¹ = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot_pos : ¬ ∀ i j : Fin 2, 0 < A⁻¹ i j := fun h ↦ by
    have h10 := h 1 0
    rw [hinv_eq] at h10
    norm_num at h10
  exact ⟨A, hns, hred, hinv_eq, hns.isEntrywiseNonneg_inv, hns.inv_diag_pos, hnot_pos⟩

end Witnesses

end Matrix
