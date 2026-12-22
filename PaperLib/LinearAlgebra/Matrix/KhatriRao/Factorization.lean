module

public import PaperLib.LinearAlgebra.Matrix.KhatriRao.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Logical Matrices, Rectangular Column-Stochastic Closure, and STP–Khatri–Rao Factorization

Logical matrices (`PaperLib.Matrix.IsLogicalMatrix`), rectangular column-stochastic matrices
(`PaperLib.Matrix.IsColStochastic`), closure under matrix multiplication,
`PaperLib.Matrix.kroneckerReindex`, `Matrix.semiTensor`, `Matrix.khatriRao`,
`PaperLib.Matrix.khatriRaoReindex`, `PaperLib.Matrix.iteratedKhatriRao`,
`Matrix.iteratedLexKronecker`, `PaperLib.Matrix.stpPowerReduced`, and
`PaperLib.Matrix.stpPowerReducedPow`, preservation of `Convexity.StdSimplex`, and Cheng's
STP–Khatri–Rao consistency factorization inside `namespace PaperLib.Matrix`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.IsLogicalMatrix`, `PaperLib.Matrix.IsLogicalMatrix.colSelector`: logical
  matrices whose columns are standard basis vectors, with column-selector maps.
* `PaperLib.Matrix.IsColStochastic`, `PaperLib.Matrix.IsColStochastic.mulVecStdSimplex`:
  rectangular column-stochastic matrices and their induced maps on `Convexity.StdSimplex`.
* `PaperLib.Matrix.stpFactorCols`, `PaperLib.Matrix.stpFactorRows`,
  `PaperLib.Matrix.stpFactorProd`: iterated left semi-tensor products of identity-padded factors.

## Main results

* **Logical & rectangular column-stochastic closure**:
  `PaperLib.Matrix.IsLogicalMatrix.isColStochastic`,
  `PaperLib.Matrix.isColStochastic_iff_mem_colStochastic`,
  `PaperLib.Matrix.isColStochastic_mul`, `PaperLib.Matrix.isColStochastic_kroneckerReindex`,
  `PaperLib.Matrix.isColStochastic_semiTensor`,
  `PaperLib.Matrix.isColStochastic_khatriRaoReindex`,
  `PaperLib.Matrix.isColStochastic_iteratedKhatriRao`,
  `PaperLib.Matrix.isColStochastic_iteratedLexKronecker`,
  `PaperLib.Matrix.isColStochastic_stpPowerReduced`,
  `PaperLib.Matrix.isColStochastic_stpPowerReducedPow`,
  `PaperLib.Matrix.IsColStochastic.mulVec_mem_stdSimplex`.
* **STP–Khatri–Rao consistency factorization**:
  `PaperLib.Matrix.stpFactorProd_eq_iteratedLexKronecker`,
  `PaperLib.Matrix.iteratedLexKronecker_eq_stpFactorProd`,
  `PaperLib.Matrix.iteratedLexKronecker_mul_stpPowerReducedPow`,
  `PaperLib.Matrix.iteratedKhatriRao_eq_semiTensor_iteratedLexKronecker`,
  `PaperLib.Matrix.iteratedLexKronecker_mulVec_iteratedSemiTensorVec_const`.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  DOI: `10.1137/1.9781611971262`.
* D. Cheng, *Semi-tensor product of matrices and its application to Morgen's problem*,
  Science in China Series F: Information Sciences (2001), DOI: `10.1007/bf02714570`.
* D. Cheng, H. Qi, and Z. Li, *Analysis and Control of Boolean Networks: A Semi-Tensor Product
  Approach*, Springer, 2010, Chapter 2, DOI: `10.1007/978-0-85729-097-7_2`.
* D. Cheng, H.-S. Qi, and Y. Zhao, *An Introduction to Semi-Tensor Product of Matrices and Its
  Applications*, World Scientific, 2011, DOI: `10.1142/8323`.
* Changxi Li, Jun-e Feng, Daizhan Cheng, Xiao Zhang, *A Remark on Evolution Equation of
  Stochastic Logical Dynamic Systems*, arXiv:2203.01722 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Kronecker

/-! ### 1. Private helpers -/

section Helpers

private lemma kroneckerReindex_one_unit_apply {m n a : ℕ} {R : Type*} [Semiring R]
    (ha : a = 1) (A : Matrix (Fin m) (Fin n) R) (r : Fin (m * a)) (c : Fin (n * a)) :
    kroneckerReindex A (1 : Matrix (Fin a) (Fin a) R) r c =
      A (Fin.cast (by rw [ha, mul_one]) r) (Fin.cast (by rw [ha, mul_one]) c) := by
  subst ha
  rw [kroneckerReindex_apply]
  have hmod1 : r.modNat = 0 := Subsingleton.elim _ _
  have hmod2 : c.modNat = 0 := Subsingleton.elim _ _
  rw [hmod1, hmod2, Matrix.one_apply_eq, mul_one]
  congr 1 <;> ext <;> simp [Fin.divNat]

private lemma kroneckerReindex_one_mul_one_kroneckerReindex {m k p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin p) (Fin q) R) :
    kroneckerReindex A (1 : Matrix (Fin p) (Fin p) R) *
      kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) B = kroneckerReindex A B := by
  ext r c
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv]
  simp only [kroneckerReindex_apply_finProdFinEquiv, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j₁, Finset.sum_eq_single i₂]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · intro a _ ha; simp [ha]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

private lemma mem_range_stdSimplex_iff {n R : Type*} [Fintype n] [Semiring R] [PartialOrder R]
    {x : n → R} :
    x ∈ Set.range (fun s : Convexity.StdSimplex R n ↦ ⇑s.weights) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp

end Helpers

/-! ### 2. Logical and rectangular column-stochastic matrices -/

section LogicalAndStochastic

/-- A matrix `A : Matrix m n R` is **logical** if every column `j : n` is a standard basis vector
`δ_m^i` for some row index `i : m`. -/
def IsLogicalMatrix {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) : Prop :=
  by classical exact ∀ j : n, ∃ i : m, ∀ r : m, A r j = if r = i then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_def {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) :
    IsLogicalMatrix A ↔
      ∀ j : n, ∃ i : m, ∀ r : m, A r j = by classical exact if r = i then 1 else 0 := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsLogicalMatrix` with an explicit `[DecidableEq m]`
instance. -/
@[grind =]
theorem isLogicalMatrix_iff {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) :
    IsLogicalMatrix A ↔ ∀ j : n, ∃ i : m, ∀ r : m, A r j = if r = i then 1 else 0 := by
  simp only [isLogicalMatrix_def]
  refine forall_congr' fun j ↦ exists_congr fun i ↦ forall_congr' fun r ↦ ?_
  by_cases h : r = i <;> simp [h]

/-- Row selector `n → m` picking for each column `j` of a logical matrix a row index `i` where
column `j` equals `δ_m^i`. -/
noncomputable def IsLogicalMatrix.colSelector {m n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : IsLogicalMatrix A) : n → m :=
  fun j ↦ (hA j).choose

/-- Entrywise indicator formula for a logical matrix in terms of `hA.colSelector`. -/
theorem IsLogicalMatrix.apply_eq_ite {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    {A : Matrix m n R} (hA : IsLogicalMatrix A) (r : m) (j : n) :
    A r j = if r = hA.colSelector j then 1 else 0 := by
  have hspec := (hA j).choose_spec r
  change A r j = @ite R (r = hA.colSelector j) (Classical.propDecidable _) 1 0 at hspec
  rw [hspec]
  by_cases h : r = hA.colSelector j <;> simp [h]

/-- Every column `j` of a logical matrix has entry `1` at row `hA.colSelector j`. -/
theorem IsLogicalMatrix.apply_colSelector_self {m n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : IsLogicalMatrix A) (j : n) :
    A (hA.colSelector j) j = 1 := by
  have hspec := (hA j).choose_spec (hA.colSelector j)
  change A (hA.colSelector j) j =
    @ite R (hA.colSelector j = hA.colSelector j) (Classical.propDecidable _) 1 0 at hspec
  simpa using hspec

/-- Every column `j` of a logical matrix has `0` outside row `hA.colSelector j`. -/
theorem IsLogicalMatrix.apply_ne_colSelector {m n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : IsLogicalMatrix A) {r : m} {j : n} (h : r ≠ hA.colSelector j) :
    A r j = 0 := by
  have hspec := (hA j).choose_spec r
  change A r j = @ite R (r = hA.colSelector j) (Classical.propDecidable _) 1 0 at hspec
  simpa [h] using hspec

/-- A rectangular matrix `A : Matrix m n R` is **column-stochastic** if all entries are
nonnegative and every column sums to `1`. -/
def IsColStochastic {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1

/-- Definitional expansion of `PaperLib.Matrix.IsColStochastic`. -/
theorem isColStochastic_def {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) :
    IsColStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 := by rfl

/-- Characterization of `PaperLib.Matrix.IsColStochastic` by entrywise nonnegativity and unit
column sums. -/
@[grind =]
theorem isColStochastic_iff {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) :
    IsColStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 := by rfl

/-- Nonnegativity of every entry of a column-stochastic matrix. -/
theorem IsColStochastic.nonneg {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    {A : Matrix m n R} (hA : IsColStochastic A) (i : m) (j : n) : 0 ≤ A i j :=
  hA.1 i j

/-- Every column of a column-stochastic matrix sums to `1`. -/
theorem IsColStochastic.sum_col {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    {A : Matrix m n R} (hA : IsColStochastic A) (j : n) : ∑ i, A i j = 1 :=
  hA.2 j

/-- Square-matrix bridge: `Matrix.IsColStochastic A` coincides with membership in Mathlib's
`Matrix.colStochastic R n`. -/
theorem isColStochastic_iff_mem_colStochastic {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] (A : Matrix n n R) :
    IsColStochastic A ↔ A ∈ colStochastic R n := by
  rw [isColStochastic_iff, mem_colStochastic_iff_sum]

/-- Every logical matrix over an ordered semiring with `0 ≤ 1` is column-stochastic. -/
theorem IsLogicalMatrix.isColStochastic {m n R : Type*} [Fintype m] [Semiring R]
    [PartialOrder R] [ZeroLEOneClass R] {A : Matrix m n R} (hA : IsLogicalMatrix A) :
    IsColStochastic A := by
  classical
  rw [isColStochastic_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [hA.apply_eq_ite]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp [hA.apply_eq_ite]

/-- The identity matrix is logical. -/
@[grind ←]
theorem isLogicalMatrix_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    IsLogicalMatrix (1 : Matrix n n R) := by
  rw [isLogicalMatrix_iff]
  exact fun j ↦ ⟨j, fun r ↦ by simp [Matrix.one_apply]⟩

/-- Reindexing rows and columns preserves `Matrix.IsLogicalMatrix`. -/
theorem IsLogicalMatrix.reindex {m n m' n' R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : IsLogicalMatrix A) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    IsLogicalMatrix (Matrix.reindex e₁ e₂ A) := by
  classical
  rw [isLogicalMatrix_iff]
  intro j'
  refine ⟨e₁ (hA.colSelector (e₂.symm j')), fun r' ↦ ?_⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hA.apply_eq_ite]
  simp [e₁.symm_apply_eq]

/-- Matrix multiplication preserves `Matrix.IsLogicalMatrix`. -/
theorem IsLogicalMatrix.mul {l m n R : Type*} [Fintype m] [Semiring R]
    {A : Matrix l m R} {B : Matrix m n R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) :
    IsLogicalMatrix (A * B) := by
  classical
  rw [isLogicalMatrix_iff]
  intro j
  refine ⟨hA.colSelector (hB.colSelector j), fun r ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (hB.colSelector j)]
  · rw [hB.apply_colSelector_self, mul_one, hA.apply_eq_ite]
  · intro k _ hk; rw [hB.apply_ne_colSelector hk, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- `PaperLib.Matrix.kroneckerReindex` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_kroneckerReindex {m₁ n₁ m₂ n₂ : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m₁) (Fin n₁) R} {B : Matrix (Fin m₂) (Fin n₂) R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) :
    IsLogicalMatrix (kroneckerReindex A B) := by
  rw [isLogicalMatrix_iff]
  intro c
  refine ⟨finProdFinEquiv (hA.colSelector c.divNat, hB.colSelector c.modNat), fun r ↦ ?_⟩
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [kroneckerReindex_apply]
  have hdiv : (finProdFinEquiv (r₁, r₂)).divNat = r₁ :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r₁, r₂))
  have hmod : (finProdFinEquiv (r₁, r₂)).modNat = r₂ :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r₁, r₂))
  rw [hdiv, hmod, hA.apply_eq_ite, hB.apply_eq_ite]
  by_cases h1 : r₁ = hA.colSelector c.divNat <;> by_cases h2 : r₂ = hB.colSelector c.modNat
  · subst h1 h2; simp
  · have hne : finProdFinEquiv (r₁, r₂) ≠
        finProdFinEquiv (hA.colSelector c.divNat, hB.colSelector c.modNat) := fun h ↦
      h2 (congrArg Prod.snd (finProdFinEquiv.injective h))
    simp [h2, hne]
  · have hne : finProdFinEquiv (r₁, r₂) ≠
        finProdFinEquiv (hA.colSelector c.divNat, hB.colSelector c.modNat) := fun h ↦
      h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h1, hne]
  · have hne : finProdFinEquiv (r₁, r₂) ≠
        finProdFinEquiv (hA.colSelector c.divNat, hB.colSelector c.modNat) := fun h ↦
      h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h1, hne]

/-- `Matrix.semiTensor` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_semiTensor {m n p q : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin p) (Fin q) R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) :
    IsLogicalMatrix (semiTensor A B) := by
  rw [semiTensor_def]
  refine (isLogicalMatrix_kroneckerReindex hA isLogicalMatrix_one).mul ?_
  exact (isLogicalMatrix_kroneckerReindex hB isLogicalMatrix_one).reindex
    (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).trans
      (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).symm))
    (Equiv.refl _)

/-- `Matrix.khatriRao` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_khatriRao {l m p R : Type*} [MulZeroOneClass R]
    {A : Matrix l m R} {B : Matrix p m R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) :
    IsLogicalMatrix (khatriRao A B) := by
  classical
  rw [isLogicalMatrix_iff]
  intro c
  refine ⟨(hA.colSelector c, hB.colSelector c), fun ⟨r₁, r₂⟩ ↦ ?_⟩
  rw [khatriRao_apply, hA.apply_eq_ite, hB.apply_eq_ite]
  by_cases h1 : r₁ = hA.colSelector c <;> by_cases h2 : r₂ = hB.colSelector c
  · subst h1 h2; simp
  · have hne : (r₁, r₂) ≠ (hA.colSelector c, hB.colSelector c) := fun h ↦
      h2 (congrArg Prod.snd h)
    simp [h2, hne]
  · have hne : (r₁, r₂) ≠ (hA.colSelector c, hB.colSelector c) := fun h ↦
      h1 (congrArg Prod.fst h)
    simp [h1, hne]
  · have hne : (r₁, r₂) ≠ (hA.colSelector c, hB.colSelector c) := fun h ↦
      h1 (congrArg Prod.fst h)
    simp [h1, hne]

/-- `Matrix.khatriRaoReindex` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_khatriRaoReindex {p q n : ℕ} {R : Type*} [MulZeroOneClass R]
    {A : Matrix (Fin p) (Fin n) R} {B : Matrix (Fin q) (Fin n) R}
    (hA : IsLogicalMatrix A) (hB : IsLogicalMatrix B) :
    IsLogicalMatrix (khatriRaoReindex A B) := by
  rw [khatriRaoReindex_def]
  exact (isLogicalMatrix_khatriRao hA hB).reindex finProdFinEquiv (Equiv.refl _)

/-- `Matrix.iteratedKhatriRao` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_iteratedKhatriRao {d n : ℕ} {p : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R} (hA : ∀ s, IsLogicalMatrix (A s)) :
    IsLogicalMatrix (iteratedKhatriRao A) := by
  rw [isLogicalMatrix_iff]
  intro c
  refine ⟨lexMultiIndexEquiv p (fun s ↦ (hA s).colSelector c), fun r ↦ ?_⟩
  rw [iteratedKhatriRao_apply]
  by_cases hr : r = lexMultiIndexEquiv p (fun s ↦ (hA s).colSelector c)
  · subst hr
    simp only [Equiv.symm_apply_apply, ↓reduceIte]
    exact Finset.prod_eq_one fun s _ ↦ (hA s).apply_colSelector_self c
  · have hne : (lexMultiIndexEquiv p).symm r ≠ fun s ↦ (hA s).colSelector c := fun h ↦ hr <| by
      simpa using congrArg (lexMultiIndexEquiv p) h
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have hzero : ∏ t : Fin d, A t ((lexMultiIndexEquiv p).symm r t) c = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) ((hA s).apply_ne_colSelector hs)
    simp [hr, hzero]

/-- `Matrix.iteratedLexKronecker` preserves `Matrix.IsLogicalMatrix`. -/
theorem isLogicalMatrix_iteratedLexKronecker {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R} (hA : ∀ s, IsLogicalMatrix (A s)) :
    IsLogicalMatrix (iteratedLexKronecker A) := by
  rw [isLogicalMatrix_iff]
  intro c
  refine ⟨lexMultiIndexEquiv m (fun s ↦ (hA s).colSelector ((lexMultiIndexEquiv n).symm c s)),
    fun r ↦ ?_⟩
  rw [iteratedLexKronecker_apply]
  by_cases hr : r = lexMultiIndexEquiv m
      (fun s ↦ (hA s).colSelector ((lexMultiIndexEquiv n).symm c s))
  · subst hr
    simp only [Equiv.symm_apply_apply, ↓reduceIte]
    exact Finset.prod_eq_one fun s _ ↦ (hA s).apply_colSelector_self _
  · have hne : (lexMultiIndexEquiv m).symm r ≠
        fun s ↦ (hA s).colSelector ((lexMultiIndexEquiv n).symm c s) := fun h ↦ hr <| by
      simpa using congrArg (lexMultiIndexEquiv m) h
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have hzero : ∏ t : Fin d, A t ((lexMultiIndexEquiv m).symm r t)
        ((lexMultiIndexEquiv n).symm c t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) ((hA s).apply_ne_colSelector hs)
    simp [hr, hzero]

/-- Every power-reducing matrix `Matrix.stpPowerReduced k R` is logical. -/
theorem isLogicalMatrix_stpPowerReduced (k : ℕ) (R : Type*) [Zero R] [One R] :
    IsLogicalMatrix (stpPowerReduced k R) := by
  rw [isLogicalMatrix_iff]
  exact fun c ↦ ⟨finProdFinEquiv (c, c), fun r ↦ stpPowerReduced_apply k R r c⟩

/-- Every higher-order power-reducing matrix `Matrix.stpPowerReducedPow k R m` is logical. -/
theorem isLogicalMatrix_stpPowerReducedPow (k : ℕ) (R : Type*) [Semiring R] (m : ℕ) :
    IsLogicalMatrix (stpPowerReducedPow k R m) := by
  rw [isLogicalMatrix_iff]
  exact fun c ↦ ⟨_, fun r ↦ stpPowerReducedPow_apply k R m r c⟩

/-- The identity matrix is column-stochastic over any ordered semiring with `0 ≤ 1`. -/
@[grind ←]
theorem isColStochastic_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [ZeroLEOneClass R] :
    IsColStochastic (1 : Matrix n n R) :=
  isLogicalMatrix_one.isColStochastic

/-- Reindexing rows and columns preserves `Matrix.IsColStochastic`. -/
theorem IsColStochastic.reindex {m n m' n' R : Type*} [Fintype m] [Fintype m'] [Semiring R]
    [PartialOrder R] {A : Matrix m n R} (hA : IsColStochastic A) (e₁ : m ≃ m') (e₂ : n ≃ n') :
    IsColStochastic (Matrix.reindex e₁ e₂ A) := by
  rw [isColStochastic_iff]
  refine ⟨fun i' j' ↦ hA.nonneg _ _, fun j' ↦ ?_⟩
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
    (e₁.symm.sum_comp (fun i ↦ A i (e₂.symm j'))).trans (hA.sum_col (e₂.symm j'))

/-- Matrix multiplication preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_mul {l m n R : Type*} [Fintype l] [Fintype m] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix l m R} {B : Matrix m n R}
    (hA : IsColStochastic A) (hB : IsColStochastic B) :
    IsColStochastic (A * B) := by
  rw [isColStochastic_iff]
  refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (hB.nonneg k j),
    fun j ↦ ?_⟩
  calc ∑ i, (A * B) i j
      = ∑ i, ∑ k, A i k * B k j := by simp only [Matrix.mul_apply]
    _ = ∑ k, (∑ i, A i k) * B k j := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, B k j := by simp [hA.sum_col]
    _ = 1 := hB.sum_col j

/-- `PaperLib.Matrix.kroneckerReindex` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_kroneckerReindex {m₁ n₁ m₂ n₂ : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin m₁) (Fin n₁) R} {B : Matrix (Fin m₂) (Fin n₂) R}
    (hA : IsColStochastic A) (hB : IsColStochastic B) :
    IsColStochastic (kroneckerReindex A B) := by
  rw [isColStochastic_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [kroneckerReindex_apply]
    exact mul_nonneg (hA.nonneg _ _) (hB.nonneg _ _)
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hsum : ∀ x : Fin m₁, ∑ y : Fin m₂, kroneckerReindex A B (finProdFinEquiv (x, y)) j =
        A x j.divNat := fun x ↦ by
      calc ∑ y : Fin m₂, kroneckerReindex A B (finProdFinEquiv (x, y)) j
          = ∑ y : Fin m₂, A x j.divNat * B y j.modNat := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [kroneckerReindex_apply]
            have h1 : (finProdFinEquiv (x, y)).divNat = x :=
              congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (x, y))
            have h2 : (finProdFinEquiv (x, y)).modNat = y :=
              congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (x, y))
            rw [h1, h2]
        _ = A x j.divNat * ∑ y : Fin m₂, B y j.modNat := (Finset.mul_sum ..).symm
        _ = A x j.divNat := by rw [hB.sum_col, mul_one]
    simp_rw [hsum]
    exact hA.sum_col j.divNat

/-- `Matrix.semiTensor` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_semiTensor {m n p q : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin p) (Fin q) R}
    (hA : IsColStochastic A) (hB : IsColStochastic B) :
    IsColStochastic (semiTensor A B) := by
  rw [semiTensor_def]
  refine isColStochastic_mul (isColStochastic_kroneckerReindex hA isColStochastic_one) ?_
  exact (isColStochastic_kroneckerReindex hB isColStochastic_one).reindex
    (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).trans
      (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).symm))
    (Equiv.refl _)

/-- `Matrix.khatriRao` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_khatriRao {l m p R : Type*} [Fintype l] [Fintype p] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix l m R} {B : Matrix p m R}
    (hA : IsColStochastic A) (hB : IsColStochastic B) :
    IsColStochastic (khatriRao A B) := by
  rw [isColStochastic_iff]
  refine ⟨fun ⟨r₁, r₂⟩ c ↦ mul_nonneg (hA.nonneg r₁ c) (hB.nonneg r₂ c), fun c ↦ ?_⟩
  simp only [Fintype.sum_prod_type, khatriRao_apply, ← Finset.mul_sum, hB.sum_col, mul_one,
    hA.sum_col]

/-- `Matrix.khatriRaoReindex` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_khatriRaoReindex {p q n : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin p) (Fin n) R} {B : Matrix (Fin q) (Fin n) R}
    (hA : IsColStochastic A) (hB : IsColStochastic B) :
    IsColStochastic (khatriRaoReindex A B) := by
  rw [khatriRaoReindex_def]
  exact (isColStochastic_khatriRao hA hB).reindex finProdFinEquiv (Equiv.refl _)

/-- `Matrix.iteratedKhatriRao` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_iteratedKhatriRao {d n : ℕ} {p : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R} (hA : ∀ s, IsColStochastic (A s)) :
    IsColStochastic (iteratedKhatriRao A) := by
  rw [isColStochastic_iff]
  refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
  · rw [iteratedKhatriRao_apply]
    exact Finset.prod_nonneg fun s _ ↦ (hA s).nonneg _ c
  · rw [← (lexMultiIndexEquiv p).sum_comp]
    simp only [iteratedKhatriRao_apply_lex]
    rw [← Fintype.prod_sum fun s i ↦ A s i c]
    exact Finset.prod_eq_one fun s _ ↦ (hA s).sum_col c

/-- `Matrix.iteratedLexKronecker` preserves `Matrix.IsColStochastic`. -/
theorem isColStochastic_iteratedLexKronecker {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R} (hA : ∀ s, IsColStochastic (A s)) :
    IsColStochastic (iteratedLexKronecker A) := by
  rw [isColStochastic_iff]
  refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
  · rw [iteratedLexKronecker_apply]
    exact Finset.prod_nonneg fun s _ ↦ (hA s).nonneg _ _
  · rw [← (lexMultiIndexEquiv m).sum_comp]
    simp only [iteratedLexKronecker_apply, Equiv.symm_apply_apply]
    rw [← Fintype.prod_sum fun s i ↦ A s i ((lexMultiIndexEquiv n).symm c s)]
    exact Finset.prod_eq_one fun s _ ↦ (hA s).sum_col _

/-- `Matrix.stpPowerReduced k R` is column-stochastic over any ordered semiring with `0 ≤ 1`. -/
theorem isColStochastic_stpPowerReduced (k : ℕ) (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] :
    IsColStochastic (stpPowerReduced k R) :=
  (isLogicalMatrix_stpPowerReduced k R).isColStochastic

/-- `Matrix.stpPowerReducedPow k R m` is column-stochastic over any ordered semiring with
`0 ≤ 1`. -/
theorem isColStochastic_stpPowerReducedPow (k : ℕ) (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] (m : ℕ) :
    IsColStochastic (stpPowerReducedPow k R m) :=
  (isLogicalMatrix_stpPowerReducedPow k R m).isColStochastic

/-- A column-stochastic matrix maps probability vectors in `Convexity.StdSimplex R n` to
probability vectors in `Convexity.StdSimplex R m`. -/
theorem IsColStochastic.mulVec_mem_stdSimplex {m n R : Type*} [Fintype m] [Fintype n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R}
    (hA : IsColStochastic A) {x : n → R}
    (hx : x ∈ Set.range (fun s : Convexity.StdSimplex R n ↦ ⇑s.weights)) :
    A *ᵥ x ∈ Set.range (fun s : Convexity.StdSimplex R m ↦ ⇑s.weights) := by
  rw [mem_range_stdSimplex_iff] at hx ⊢
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (hx.1 j), ?_⟩
  calc ∑ i, (A *ᵥ x) i
      = ∑ i, ∑ j, A i j * x j := by simp only [mulVec, dotProduct]
    _ = ∑ j, (∑ i, A i j) * x j := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ j, x j := by simp [hA.sum_col]
    _ = 1 := hx.2

/-- Induced map `Convexity.StdSimplex R n → Convexity.StdSimplex R m` of a column-stochastic
matrix `A`. -/
noncomputable def IsColStochastic.mulVecStdSimplex {m n R : Type*} [Fintype m] [Fintype n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R}
    (hA : IsColStochastic A) (s : Convexity.StdSimplex R n) : Convexity.StdSimplex R m where
  weights := Finsupp.equivFunOnFinite.symm (A *ᵥ ⇑s.weights)
  nonneg := fun i ↦ by
    change 0 ≤ (Finsupp.equivFunOnFinite.symm (A *ᵥ ⇑s.weights)) i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (s.weights_nonneg j)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    calc ∑ i, (A *ᵥ ⇑s.weights) i
        = ∑ i, ∑ j, A i j * s.weights j := by simp only [mulVec, dotProduct]
      _ = ∑ j, (∑ i, A i j) * s.weights j := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ = ∑ j, s.weights j := by simp [hA.sum_col]
      _ = 1 := s.total_of_fintype

@[simp, grind =]
theorem IsColStochastic.mulVecStdSimplex_weights {m n R : Type*} [Fintype m] [Fintype n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R}
    (hA : IsColStochastic A) (s : Convexity.StdSimplex R n) (i : m) :
    (hA.mulVecStdSimplex s).weights i = (A *ᵥ ⇑s.weights) i :=
  Finsupp.equivFunOnFinite_symm_apply_apply (A *ᵥ ⇑s.weights) i

end LogicalAndStochastic

/-! ### 3. STP–Khatri–Rao consistency factorization -/

section StpKhatriRaoFactorization

/-- Column dimension of the `d`-factor semi-tensor product `⋉_{s=0}^{d-1} (I_{k^s} ⊗ₗ Q_s)`. -/
@[expose]
def stpFactorCols {d : ℕ} (p : Fin d → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if h : m < d then
      let c := stpFactorCols p k m
      let r := k ^ m * p ⟨m, h⟩
      k ^ m * k * (Nat.lcm c r / r)
    else 1

/-- Row dimension of the `d`-factor semi-tensor product `⋉_{s=0}^{d-1} (I_{k^s} ⊗ₗ Q_s)`. -/
@[expose]
def stpFactorRows {d : ℕ} (p : Fin d → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if h : m < d then
      let c := stpFactorCols p k m
      let r := k ^ m * p ⟨m, h⟩
      stpFactorRows p k m * (Nat.lcm c r / c)
    else 1

theorem stpFactorCols_succ_of_lt {d : ℕ} (p : Fin d → ℕ) (k : ℕ) {m : ℕ} (hm : m < d) :
    stpFactorCols p k (m + 1) =
      k ^ m * k * (Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / (k ^ m * p ⟨m, hm⟩)) := by
  simp [stpFactorCols, hm]

theorem stpFactorRows_succ_of_lt {d : ℕ} (p : Fin d → ℕ) (k : ℕ) {m : ℕ} (hm : m < d) :
    stpFactorRows p k (m + 1) =
      stpFactorRows p k m *
        (Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / stpFactorCols p k m) := by
  simp [stpFactorRows, hm]

theorem stpFactorCols_eq {d : ℕ} (p : Fin d → ℕ) {k : ℕ} (hk : k ≠ 0)
    (hp : ∀ s, p s ≠ 0) (m : ℕ) (hm : m ≤ d) :
    stpFactorCols p k m = k ^ m := by
  induction m with
  | zero => simp [stpFactorCols]
  | succ m ih =>
    have hm_lt : m < d := hm
    have hih := ih (Nat.le_of_lt hm)
    rw [stpFactorCols_succ_of_lt p k hm_lt, hih]
    have hpm : p ⟨m, hm_lt⟩ ≠ 0 := hp ⟨m, hm_lt⟩
    have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
    have hlcm : Nat.lcm (k ^ m) (k ^ m * p ⟨m, hm_lt⟩) = k ^ m * p ⟨m, hm_lt⟩ :=
      Nat.lcm_eq_right (dvd_mul_right _ _)
    rw [hlcm, Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hkm hpm)), mul_one, pow_succ]

theorem stpFactorRows_eq {d : ℕ} (p : Fin d → ℕ) {k : ℕ} (hk : k ≠ 0)
    (hp : ∀ s, p s ≠ 0) (m : ℕ) (hm : m ≤ d) :
    stpFactorRows p k m = ∏ s : Fin m, p (Fin.castLE hm s) := by
  induction m with
  | zero => simp [stpFactorRows]
  | succ m ih =>
    have hm_lt : m < d := hm
    have hih := ih (Nat.le_of_lt hm)
    rw [stpFactorRows_succ_of_lt p k hm_lt, hih, stpFactorCols_eq p hk hp m (Nat.le_of_lt hm)]
    have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
    have hlcm : Nat.lcm (k ^ m) (k ^ m * p ⟨m, hm_lt⟩) = k ^ m * p ⟨m, hm_lt⟩ :=
      Nat.lcm_eq_right (dvd_mul_right _ _)
    rw [hlcm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkm), Fin.prod_univ_castSucc]
    rfl

/-- Iterated left semi-tensor product `⋉_{s=0}^{m-1} (I_{k^s} ⊗ₗ Q_s)` with
`stpFactorProd Q 0 = 1`. -/
def stpFactorProd {d k : ℕ} {p : Fin d → ℕ} {R : Type*} [Semiring R]
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    (m : ℕ) → Matrix (Fin (stpFactorRows p k m)) (Fin (stpFactorCols p k m)) R
  | 0 => (1 : Matrix (Fin 1) (Fin 1) R)
  | m + 1 =>
    if hm : m < d then
      Matrix.reindex
        (finCongr (stpFactorRows_succ_of_lt p k hm).symm)
        (finCongr (stpFactorCols_succ_of_lt p k hm).symm)
        (semiTensor (stpFactorProd Q m)
          (kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) (Q ⟨m, hm⟩)))
    else 0

@[simp, grind =]
theorem stpFactorProd_zero {d k : ℕ} {p : Fin d → ℕ} {R : Type*} [Semiring R]
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    stpFactorProd Q 0 = (1 : Matrix (Fin 1) (Fin 1) R) := by rfl

theorem stpFactorProd_succ_of_lt {d k : ℕ} {p : Fin d → ℕ} {R : Type*} [Semiring R]
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) {m : ℕ} (hm : m < d) :
    stpFactorProd Q (m + 1) =
      Matrix.reindex
        (finCongr (stpFactorRows_succ_of_lt p k hm).symm)
        (finCongr (stpFactorCols_succ_of_lt p k hm).symm)
        (semiTensor (stpFactorProd Q m)
          (kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) (Q ⟨m, hm⟩))) := by
  simp [stpFactorProd, hm]

/-- `Matrix.stpFactorProd` preserves column-stochasticity for all prefixes `m ≤ d`. -/
theorem isColStochastic_stpFactorProd {d k : ℕ} {p : Fin d → ℕ} {R : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R} (hQ : ∀ s, IsColStochastic (Q s))
    {m : ℕ} (hm : m ≤ d) :
    IsColStochastic (stpFactorProd Q m) := by
  induction m with
  | zero => exact isColStochastic_one
  | succ m ih =>
    have hm_lt : m < d := hm
    rw [stpFactorProd_succ_of_lt Q hm_lt]
    exact (isColStochastic_semiTensor (ih (Nat.le_of_lt hm))
      (isColStochastic_kroneckerReindex isColStochastic_one (hQ ⟨m, hm_lt⟩))).reindex _ _

private lemma kroneckerReindex_one_unit_entry {m₁ n₁ q : ℕ} {R : Type*} [Semiring R]
    (hq : q = 1) (A : Matrix (Fin m₁) (Fin n₁) R)
    (r' : Fin (m₁ * q)) (c' : Fin (n₁ * q)) (r : Fin m₁) (c : Fin n₁)
    (hr : r'.val = r.val) (hc : c'.val = c.val) :
    kroneckerReindex A (1 : Matrix (Fin q) (Fin q) R) r' c' = A r c := by
  have hdivr : r'.divNat = r := by ext; simp [Fin.divNat, hq, hr]
  have hmodr : r'.modNat = Fin.cast hq.symm 0 := by ext; simp [Fin.modNat, hq, Nat.mod_one]
  have hdivc : c'.divNat = c := by ext; simp [Fin.divNat, hq, hc]
  have hmodc : c'.modNat = Fin.cast hq.symm 0 := by ext; simp [Fin.modNat, hq, Nat.mod_one]
  rw [kroneckerReindex_apply, hdivr, hmodr, hdivc, hmodc, Matrix.one_apply_eq, mul_one]

private lemma stpFactorProd_step_eq_kronecker {d k : ℕ} {p : Fin d → ℕ} {R : Type*}
    [Semiring R] (hk : k ≠ 0) (hp : ∀ s, p s ≠ 0) {m : ℕ} (hm : m < d)
    (A : Matrix (Fin (stpFactorRows p k m)) (Fin (stpFactorCols p k m)) R)
    (B : Matrix (Fin (p ⟨m, hm⟩)) (Fin k) R) :
    Matrix.reindex
        (finCongr ((stpFactorRows_succ_of_lt p k hm).trans
          (by rw [stpFactorCols_eq p hk hp m (Nat.le_of_lt hm),
            Nat.lcm_eq_right (dvd_mul_right _ _),
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (pow_ne_zero m hk))])))
        (finCongr ((stpFactorCols_succ_of_lt p k hm).trans
          (by rw [stpFactorCols_eq p hk hp m (Nat.le_of_lt hm),
            Nat.lcm_eq_right (dvd_mul_right _ _),
            Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero m hk) (hp ⟨m, hm⟩))),
            mul_one])))
        (Matrix.reindex
          (finCongr (stpFactorRows_succ_of_lt p k hm).symm)
          (finCongr (stpFactorCols_succ_of_lt p k hm).symm)
          (semiTensor A (kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) B))) =
      kroneckerReindex
        (Matrix.reindex (Equiv.refl _) (finCongr (stpFactorCols_eq p hk hp m (Nat.le_of_lt hm))) A)
        B := by
  have hc : stpFactorCols p k m = k ^ m := stpFactorCols_eq p hk hp m (Nat.le_of_lt hm)
  have hkm : k ^ m ≠ 0 := pow_ne_zero m hk
  have hpm : p ⟨m, hm⟩ ≠ 0 := hp ⟨m, hm⟩
  have hkp : k ^ m * p ⟨m, hm⟩ ≠ 0 := mul_ne_zero hkm hpm
  have hdivR : Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / stpFactorCols p k m =
      p ⟨m, hm⟩ := by
    rw [hc, Nat.lcm_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkm)]
  have hdivC : Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / (k ^ m * p ⟨m, hm⟩) = 1 := by
    rw [hc, Nat.lcm_eq_right (dvd_mul_right _ _), Nat.div_self (Nat.pos_of_ne_zero hkp)]
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    semiTensor_def, Matrix.mul_apply]
  have hrhs : kroneckerReindex
      (Matrix.reindex (Equiv.refl _) (finCongr hc) A) B r c =
      (kroneckerReindex (Matrix.reindex (Equiv.refl _) (finCongr hc) A)
          (1 : Matrix (Fin (p ⟨m, hm⟩)) (Fin (p ⟨m, hm⟩)) R) *
        kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) B) r c := by
    rw [kroneckerReindex_one_mul_one_kroneckerReindex]
  rw [hrhs, Matrix.mul_apply]
  have hdim : k ^ m * p ⟨m, hm⟩ = stpFactorCols p k m *
      (Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / stpFactorCols p k m) := by
    rw [hdivR, hc]
  let e : Fin (k ^ m * p ⟨m, hm⟩) ≃ Fin (stpFactorCols p k m *
      (Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) / stpFactorCols p k m)) :=
    finCongr hdim
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [kroneckerReindex_apply, kroneckerReindex_apply]
    have he_val : ∀ x : Fin (k ^ m * p ⟨m, hm⟩), (e x).val = x.val := fun x ↦ by simp [e]
    have hdivt : (e t).divNat = (finCongr hc).symm t.divNat := by
      ext; simp [Fin.divNat, he_val, hdivR]
    have hmodt : (e t).modNat = Fin.cast hdivR.symm t.modNat := by
      ext; simp [Fin.modNat, he_val, hdivR]
    set rr : Fin (stpFactorRows p k m * (Nat.lcm (stpFactorCols p k m) (k ^ m * p ⟨m, hm⟩) /
        stpFactorCols p k m)) := (finCongr _).symm ((finCongr _).symm r)
    have hval_r : rr.val = r.val := rfl
    have hdivr' : rr.divNat = r.divNat := by ext; simp [Fin.divNat, hval_r, hdivR]
    have hmodr' : rr.modNat = Fin.cast hdivR.symm r.modNat := by
      ext; simp [Fin.modNat, hval_r, hdivR]
    change A rr.divNat (e t).divNat * (1 : Matrix _ _ R) rr.modNat (e t).modNat =
      A r.divNat ((finCongr hc).symm t.divNat) * (1 : Matrix _ _ R) r.modNat t.modNat
    rw [hdivr', hmodr', hdivt, hmodt]
    congr 1
    by_cases hmod : r.modNat = t.modNat
    · have heq : Fin.cast hdivR.symm r.modNat = Fin.cast hdivR.symm t.modNat := by rw [hmod]
      rw [Matrix.one_apply, Matrix.one_apply]
      simp [hmod]
    · have hne : Fin.cast hdivR.symm r.modNat ≠ Fin.cast hdivR.symm t.modNat := fun h ↦
        hmod (Fin.cast_injective _ h)
      rw [Matrix.one_apply, Matrix.one_apply]
      simp [hmod, hne]
  · exact kroneckerReindex_one_unit_entry hdivC
      (kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) B) _ _ t c rfl rfl

private theorem stpFactorProd_eq_iteratedLexKronecker_prefix {d k : ℕ} {p : Fin d → ℕ}
    {R : Type*} [CommSemiring R] (hk : k ≠ 0) (hp : ∀ s, p s ≠ 0)
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) (m : ℕ) (hm : m ≤ d) :
    Matrix.reindex
      (finCongr (stpFactorRows_eq p hk hp m hm))
      (finCongr ((stpFactorCols_eq p hk hp m hm).trans
        ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm))
      (stpFactorProd Q m) =
      iteratedLexKronecker (fun s : Fin m ↦ Q (Fin.castLE hm s)) := by
  induction m with
  | zero =>
    ext r c
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, iteratedLexKronecker_zero_dim]
    rw [stpFactorProd_zero]
    have h1 : (finCongr (stpFactorRows_eq p hk hp 0 hm)).symm r =
        (finCongr ((stpFactorCols_eq p hk hp 0 hm).trans
          ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm)).symm c := by
      ext
      have hr0 : ((finCongr (stpFactorRows_eq p hk hp 0 hm)).symm r).val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((finCongr _).symm r).isLt)
      have hc0 : ((finCongr ((stpFactorCols_eq p hk hp 0 hm).trans
          ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm)).symm c).val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((finCongr _).symm c).isLt)
      exact hr0.trans hc0.symm
    rw [h1]
    exact Matrix.one_apply_eq _
  | succ m ih =>
    have hm_lt : m < d := hm
    have hm_le : m ≤ d := Nat.le_of_lt hm
    have hih := ih hm_le
    have hstep := stpFactorProd_step_eq_kronecker hk hp hm_lt (stpFactorProd Q m) (Q ⟨m, hm_lt⟩)
    have hrows_m : stpFactorRows p k m = ∏ s : Fin m, p (Fin.castLE hm_le s) :=
      stpFactorRows_eq p hk hp m hm_le
    have hcols_m : stpFactorCols p k m = k ^ m := stpFactorCols_eq p hk hp m hm_le
    have hcols_prod_m : (k ^ m) = ∏ _ : Fin m, k := ((Finset.prod_const k).trans (by
      rw [Finset.card_fin])).symm
    ext r c
    obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv (fun s : Fin (m + 1) ↦ p (Fin.castLE hm s))).surjective r
    obtain ⟨j, rfl⟩ := (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).surjective c
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, iteratedLexKronecker_apply_lex]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    let r₀ : Fin (stpFactorRows p k (m + 1)) :=
      (finCongr (stpFactorRows_eq p hk hp (m + 1) hm)).symm
        (lexMultiIndexEquiv (fun s : Fin (m + 1) ↦ p (Fin.castLE hm s)) i)
    let c₀ : Fin (stpFactorCols p k (m + 1)) :=
      (finCongr ((stpFactorCols_eq p hk hp (m + 1) hm).trans
        ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm)).symm
        (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) j)
    let r₁ : Fin (stpFactorRows p k m * p ⟨m, hm_lt⟩) :=
      Fin.cast (by rw [hrows_m, Fin.prod_univ_castSucc]; rfl)
        (lexMultiIndexEquiv (fun s : Fin (m + 1) ↦ p (Fin.castLE hm s)) i)
    let c₁ : Fin (k ^ m * k) :=
      Fin.cast ((Fin.prod_univ_castSucc (fun _ : Fin (m + 1) ↦ k)).trans (by rw [hcols_prod_m]))
        (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) j)
    have hstep' := congrFun (congrFun hstep r₁) c₁
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply] at hstep'
    have hLHS : stpFactorProd Q (m + 1) r₀ c₀ =
        kroneckerReindex
          (Matrix.reindex (Equiv.refl _) (finCongr hcols_m) (stpFactorProd Q m))
          (Q ⟨m, hm_lt⟩) r₁ c₁ := by
      have hcast := congrFun (congrFun (stpFactorProd_succ_of_lt Q hm_lt) r₀) c₀
      rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hcast
      have hrow_eq : (finCongr ((stpFactorRows_succ_of_lt p k hm_lt).trans (by
          rw [stpFactorCols_eq p hk hp m hm_le, Nat.lcm_eq_right (dvd_mul_right _ _),
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (pow_ne_zero m hk))]))).symm r₁ =
          r₀ := by
        ext; rfl
      have hcol_eq : (finCongr ((stpFactorCols_succ_of_lt p k hm_lt).trans (by
          rw [stpFactorCols_eq p hk hp m hm_le, Nat.lcm_eq_right (dvd_mul_right _ _),
            Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero m hk) (hp ⟨m, hm_lt⟩))),
            mul_one]))).symm c₁ =
          c₀ := by
        ext; rfl
      have hsub_r : (finCongr (stpFactorRows_succ_of_lt p k hm_lt).symm).symm
          ((finCongr ((stpFactorRows_succ_of_lt p k hm_lt).trans (by
            rw [stpFactorCols_eq p hk hp m hm_le, Nat.lcm_eq_right (dvd_mul_right _ _),
              Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (pow_ne_zero m hk))]))).symm r₁) =
          (finCongr (stpFactorRows_succ_of_lt p k hm_lt).symm).symm r₀ := by
        rw [hrow_eq]
      have hsub_c : (finCongr (stpFactorCols_succ_of_lt p k hm_lt).symm).symm
          ((finCongr ((stpFactorCols_succ_of_lt p k hm_lt).trans (by
            rw [stpFactorCols_eq p hk hp m hm_le, Nat.lcm_eq_right (dvd_mul_right _ _),
              Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero m hk) (hp ⟨m, hm_lt⟩))),
              mul_one]))).symm c₁) =
          (finCongr (stpFactorCols_succ_of_lt p k hm_lt).symm).symm c₀ := by
        rw [hcol_eq]
      have hstep_full :
          (semiTensor (stpFactorProd Q m)
            (kroneckerReindex (1 : Matrix (Fin (k ^ m)) (Fin (k ^ m)) R) (Q ⟨m, hm_lt⟩)))
            ((finCongr (stpFactorRows_succ_of_lt p k hm_lt).symm).symm r₀)
            ((finCongr (stpFactorCols_succ_of_lt p k hm_lt).symm).symm c₀) =
          kroneckerReindex
            (Matrix.reindex (Equiv.refl _) (finCongr hcols_m) (stpFactorProd Q m))
            (Q ⟨m, hm_lt⟩) r₁ c₁ := by
        rw [← hsub_r, ← hsub_c]
        exact hstep'
      exact hcast.trans hstep_full
    have hr_eq : r₁ = finProdFinEquiv (Fin.cast hrows_m.symm
          (lexMultiIndexEquiv (fun s : Fin m ↦ p (Fin.castLE hm_le s)) (fun s ↦ i s.castSucc)),
          i (Fin.last m)) := by
      ext
      have hv := congrArg Fin.val (lexMultiIndexEquiv_castSucc
        (fun s : Fin (m + 1) ↦ p (Fin.castLE hm s)) i)
      simp only [r₁, Fin.val_cast, finProdFinEquiv_apply_val, finCongr_apply] at hv ⊢
      exact hv
    have hc_eq : c₁ = finProdFinEquiv (Fin.cast hcols_prod_m.symm
          (lexMultiIndexEquiv (fun _ : Fin m ↦ k) (fun s ↦ j s.castSucc)), j (Fin.last m)) := by
      ext
      have hv := congrArg Fin.val (lexMultiIndexEquiv_castSucc
        (fun _ : Fin (m + 1) ↦ k) j)
      simpa only [c₁, Fin.val_cast, finProdFinEquiv_apply_val, finCongr_apply] using hv
    have hih_entry := congrFun (congrFun hih
      (lexMultiIndexEquiv (fun s : Fin m ↦ p (Fin.castLE hm_le s)) (fun s ↦ i s.castSucc)))
      (lexMultiIndexEquiv (fun _ : Fin m ↦ k) (fun s ↦ j s.castSucc))
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      iteratedLexKronecker_apply_lex] at hih_entry
    have hcol_cast : (finCongr hcols_m).symm (Fin.cast hcols_prod_m.symm
        (lexMultiIndexEquiv (fun _ : Fin m ↦ k) (fun s ↦ j s.castSucc))) =
        Fin.cast (by rw [hcols_m, ← hcols_prod_m])
          (lexMultiIndexEquiv (fun _ : Fin m ↦ k) (fun s ↦ j s.castSucc)) := by
      ext; rfl
    change stpFactorProd Q (m + 1) r₀ c₀ =
      (∏ s : Fin m, Q (Fin.castLE hm_le s) (i s.castSucc) (j s.castSucc)) *
        Q ⟨m, hm_lt⟩ (i (Fin.last m)) (j (Fin.last m))
    rw [hLHS, hr_eq, hc_eq, kroneckerReindex_apply_finProdFinEquiv]
    change (stpFactorProd Q m) (Fin.cast hrows_m.symm _)
        ((finCongr hcols_m).symm (Fin.cast hcols_prod_m.symm _)) *
        Q ⟨m, hm_lt⟩ (i (Fin.last m)) (j (Fin.last m)) = _
    rw [hcol_cast, hih_entry]

/-- Recursive STP factorization (`k ≠ 0`, `∀ s, p s ≠ 0`): the iterated left semi-tensor product
`⋉_{s=0}^{d-1} (I_{k^s} ⊗ₗ Q_s)` (`stpFactorProd Q d`) equals `iteratedLexKronecker Q` up to
canonical dimension casts. -/
theorem stpFactorProd_eq_iteratedLexKronecker {d k : ℕ} {p : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (hk : k ≠ 0) (hp : ∀ s, p s ≠ 0)
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    Matrix.reindex
      (finCongr ((stpFactorRows_eq p hk hp d le_rfl).trans
        (Finset.prod_congr rfl fun _ _ ↦ rfl)))
      (finCongr ((stpFactorCols_eq p hk hp d le_rfl).trans
        ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm))
      (stpFactorProd Q d) =
      iteratedLexKronecker Q := by
  have h := stpFactorProd_eq_iteratedLexKronecker_prefix hk hp Q d le_rfl
  ext r c
  exact congrFun (congrFun h r) c

/-- Reverse form of `Matrix.stpFactorProd_eq_iteratedLexKronecker`, expressing
`Matrix.iteratedLexKronecker Q` as the reindexed `d`-fold left semi-tensor product
`Matrix.stpFactorProd Q d`. -/
theorem iteratedLexKronecker_eq_stpFactorProd {d k : ℕ} {p : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (hk : k ≠ 0) (hp : ∀ s, p s ≠ 0)
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    iteratedLexKronecker Q =
      Matrix.reindex
        (finCongr (stpFactorRows_eq p hk hp d le_rfl))
        (finCongr ((stpFactorCols_eq p hk hp d le_rfl).trans
          ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm))
        (stpFactorProd Q d) :=
  (stpFactorProd_eq_iteratedLexKronecker hk hp Q).symm

/-- STP–Khatri–Rao consistency factorization for `d = m + 1` modes and arbitrary column dimension
`k`: multiplying `iteratedLexKronecker Q` on the right by `stpPowerReducedPow k R m` (cast along
`k ^ (m + 1) = ∏ _ : Fin (m + 1), k`) recovers `iteratedKhatriRao Q`. -/
theorem iteratedLexKronecker_mul_stpPowerReducedPow_succ {m k : ℕ} {p : Fin (m + 1) → ℕ}
    {R : Type*} [CommSemiring R] (Q : (s : Fin (m + 1)) → Matrix (Fin (p s)) (Fin k) R) :
    iteratedLexKronecker Q *
        Matrix.reindex
          (finCongr ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm)
          (Equiv.refl _)
          (stpPowerReducedPow k R m) =
      iteratedKhatriRao Q := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single
      (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change iteratedLexKronecker Q r _ * stpPowerReducedPow k R m
        (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))) c = _
    rw [stpPowerReducedPow_apply_lex]
    simp [iteratedLexKronecker_apply, iteratedKhatriRao_apply]
  · intro j _ hj
    obtain ⟨idx, rfl⟩ := (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).surjective j
    have hne : idx ≠ fun _ ↦ c := fun h ↦ hj (congrArg (lexMultiIndexEquiv _) h)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change iteratedLexKronecker Q r _ * stpPowerReducedPow k R m
        (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) idx)) c = 0
    rw [stpPowerReducedPow_apply_lex]
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- STP–Khatri–Rao consistency factorization (`0 < d`): for `Q s : Matrix (Fin (p s)) (Fin k) R`
(in particular for `k = ∏ t, p t`), multiplying `iteratedLexKronecker Q` on the right by the
power-reduced matrix `stpPowerReducedPow k R (d - 1)` yields `iteratedKhatriRao Q`. -/
theorem iteratedLexKronecker_mul_stpPowerReducedPow {d k : ℕ} (hd : 0 < d) {p : Fin d → ℕ}
    {R : Type*} [CommSemiring R] (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    iteratedLexKronecker Q *
        Matrix.reindex
          (finCongr (by rw [Nat.sub_add_cancel hd]; exact ((Finset.prod_const k).trans (by
            rw [Finset.card_fin])).symm))
          (Equiv.refl _)
          (stpPowerReducedPow k R (d - 1)) =
      iteratedKhatriRao Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hd)
  exact iteratedLexKronecker_mul_stpPowerReducedPow_succ Q

/-- Semi-tensor form of the STP–Khatri–Rao consistency factorization (`0 < d`, `k ≠ 0`):
`iteratedKhatriRao Q` equals `semiTensor (iteratedLexKronecker Q) (stpPowerReducedPow k R (d - 1))`
after canonical `finCongr` row/column reindexing. -/
theorem iteratedKhatriRao_eq_semiTensor_iteratedLexKronecker {d k : ℕ} (hd : 0 < d) (hk : k ≠ 0)
    {p : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R) :
    Matrix.reindex
      (finCongr (by
        rw [Nat.sub_add_cancel hd,
          (by rw [Finset.prod_const, Finset.card_fin] : (∏ _ : Fin d, k) = k ^ d),
          Nat.lcm_self, Nat.div_self (pow_ne_zero d hk |> Nat.pos_of_ne_zero), mul_one]))
      (finCongr (by
        rw [Nat.sub_add_cancel hd,
          (by rw [Finset.prod_const, Finset.card_fin] : (∏ _ : Fin d, k) = k ^ d),
          Nat.lcm_self, Nat.div_self (pow_ne_zero d hk |> Nat.pos_of_ne_zero), mul_one]))
      (semiTensor (iteratedLexKronecker Q) (stpPowerReducedPow k R (d - 1))) =
      iteratedKhatriRao Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hd)
  have hprod : (∏ _ : Fin (m + 1), k) = k ^ (m + 1) :=
    (Finset.prod_const k).trans (by rw [Finset.card_fin])
  have hkm : k ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hk
  have hdiv1 : Nat.lcm (∏ _ : Fin (m + 1), k) (k ^ (m + 1)) / (∏ _ : Fin (m + 1), k) = 1 := by
    rw [hprod, Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hkm)]
  have hdiv2 : Nat.lcm (∏ _ : Fin (m + 1), k) (k ^ (m + 1)) / (k ^ (m + 1)) = 1 := by
    rw [hprod, Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hkm)]
  ext r c
  rw [← iteratedLexKronecker_mul_stpPowerReducedPow_succ Q, Matrix.reindex_apply,
    Matrix.submatrix_apply, semiTensor_def, Matrix.mul_apply, Matrix.mul_apply]
  let e : Fin (∏ _ : Fin m.succ, k) ≃
      Fin ((∏ _ : Fin m.succ, k) *
        (Nat.lcm (∏ _ : Fin m.succ, k) (k ^ (m.succ - 1 + 1)) / (∏ _ : Fin m.succ, k))) :=
    finCongr (by rw [Nat.sub_add_cancel hd, hdiv1, mul_one])
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv1' : Nat.lcm (∏ _ : Fin m.succ, k) (k ^ (m.succ - 1 + 1)) / (∏ _ : Fin m.succ, k) =
      1 := by
    simpa [Nat.sub_add_cancel hd] using hdiv1
  have hdiv2' : Nat.lcm (∏ _ : Fin m.succ, k) (k ^ (m.succ - 1 + 1)) / (k ^ (m.succ - 1 + 1)) =
      1 := by
    simpa [Nat.sub_add_cancel hd] using hdiv2
  refine congrArg₂ (· * ·) ?_ ?_
  · exact kroneckerReindex_one_unit_entry hdiv1' (iteratedLexKronecker Q) _ _ r j rfl (by simp [e])
  · rw [Matrix.submatrix_apply, id_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact kroneckerReindex_one_unit_entry hdiv2' (stpPowerReducedPow k R m) _ _
      ((finCongr hprod.symm).symm j) c (by simp [e]) rfl

/-- Iterated Khatri–Rao product of `d = m + 1` copies of `1 : Matrix (Fin k) (Fin k) R` equals
the power-reduced matrix `stpPowerReducedPow k R m`. -/
theorem iteratedKhatriRao_one {k : ℕ} {R : Type*} [CommSemiring R] (m : ℕ) :
    iteratedKhatriRao (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin k) (Fin k) R)) =
      Matrix.reindex
        (finCongr ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm)
        (Equiv.refl _)
        (stpPowerReducedPow k R m) := by
  have h := iteratedLexKronecker_mul_stpPowerReducedPow_succ
    (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin k) (Fin k) R))
  rw [iteratedLexKronecker_one, Matrix.one_mul] at h
  exact h.symm

/-- Constant-vector specialization of `Matrix.iteratedLexKronecker_mulVec_iteratedSemiTensorVec`:
`(Q₀ ⊗ ⋯ ⊗ Q_{d-1}) *ᵥ v^{⊗ d} = (Q₀ *ᵥ v) ⊗ ⋯ ⊗ (Q_{d-1} *ᵥ v)`. -/
theorem iteratedLexKronecker_mulVec_iteratedSemiTensorVec_const {d k : ℕ} {p : Fin d → ℕ}
    {R : Type*} [CommSemiring R] (Q : (s : Fin d) → Matrix (Fin (p s)) (Fin k) R)
    (v : Fin k → R) :
    iteratedLexKronecker Q *ᵥ iteratedSemiTensorVec (fun _ : Fin d ↦ v) =
      iteratedSemiTensorVec (fun s ↦ Q s *ᵥ v) :=
  iteratedLexKronecker_mulVec_iteratedSemiTensorVec Q (fun _ ↦ v)

end StpKhatriRaoFactorization

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: explicit `Fin 2` column-wise Khatri–Rao product over `ℤ`. -/
private theorem khatriRaoReindex_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![3, 4]]
    let B : Matrix (Fin 2) (Fin 2) ℤ := ![![5, 6], ![7, 8]]
    khatriRaoReindex A B ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 ∧
      khatriRaoReindex A B ⟨1, by decide⟩ ⟨0, by decide⟩ = 7 ∧
      khatriRaoReindex A B ⟨2, by decide⟩ ⟨1, by decide⟩ = 24 ∧
      khatriRaoReindex A B ⟨3, by decide⟩ ⟨1, by decide⟩ = 32 := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [khatriRaoReindex_apply]; decide)

/-- Sharpness witness: on `p = ![1 / 2, 1 / 2]`, the power-reducing matrix satisfies
`stpPowerReduced 2 ℝ *ᵥ p ≠ vecKronecker p p` (power reduction acts linearly on basis vectors,
whereas `p ⊗ₗ p` is quadratic in `p`). -/
private theorem stpPowerReduced_two_mulVec_half_ne_vecKronecker :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (stpPowerReduced 2 ℝ *ᵥ p) ⟨0, by decide⟩ = 1 / 2 ∧
      vecKronecker p p ⟨0, by decide⟩ = 1 / 4 ∧
      stpPowerReduced 2 ℝ *ᵥ p ≠ vecKronecker p p := by
  intro p
  have h1 : (stpPowerReduced 2 ℝ *ᵥ p) ⟨0, by decide⟩ = 1 / 2 := by
    have h := stpPowerReduced_mulVec_apply p 0 0
    have h0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = ⟨0, by decide⟩ := by decide
    rw [h0] at h
    simpa [p] using h
  have h2 : vecKronecker p p ⟨0, by decide⟩ = 1 / 4 := by
    have h0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = ⟨0, by decide⟩ := by decide
    rw [← h0, vecKronecker_finProdFinEquiv]
    simp [p]; norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have heval := congrFun heq ⟨0, by decide⟩
  rw [h1, h2] at heval
  norm_num at heval

/-- Column-stochastic `Fin 2` witness for `PaperLib.Matrix.iteratedKhatriRao`,
`PaperLib.Matrix.IsColStochastic`, and simplex preservation
`IsColStochastic.mulVec_mem_stdSimplex`. -/
private theorem iteratedKhatriRao_fin_two_stochastic_witness :
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => ![![(1 : ℝ) / 3, 1 / 2], ![2 / 3, 1 / 2]]
      | 1 => ![![(1 : ℝ) / 4, 3 / 4], ![3 / 4, 1 / 4]]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsColStochastic (iteratedKhatriRao Q) ∧
      (iteratedKhatriRao Q *ᵥ p) ∈
        Set.range (fun s : Convexity.StdSimplex ℝ (Fin (∏ _ : Fin 2, 2)) ↦ ⇑s.weights) ∧
      iteratedKhatriRao Q ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 12 := by
  intro Q p
  have hQ : ∀ s : Fin 2, IsColStochastic (Q s) := fun s ↦ by
    fin_cases s <;>
    · rw [isColStochastic_iff]
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num
      · fin_cases j <;> simp [Q, Fin.sum_univ_two] <;> norm_num
  have hstoch : IsColStochastic (iteratedKhatriRao Q) := isColStochastic_iteratedKhatriRao hQ
  have hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) := by
    rw [mem_range_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [p]
    · rw [Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have h00 : iteratedKhatriRao Q ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 12 := by
    rw [iteratedKhatriRao_apply, Fin.prod_univ_two]
    have hsymm : (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2)).symm ⟨0, by decide⟩ = 0 := by
      apply (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2)).injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [lexMultiIndexEquiv_val]
    rw [hsymm]
    simp [Q]
    norm_num
  exact ⟨hstoch, hstoch.mulVec_mem_stdSimplex hp, h00⟩

/-- Concrete `Fin 2` consistency factorization witness verifying `stpPowerReducedPow 2 ℤ 1`,
`IsLogicalMatrix`, and `iteratedLexKronecker Q * stpPowerReducedPow 2 ℤ 1 = iteratedKhatriRao Q`.
-/
private theorem stpPowerReducedPow_fin_two_witness :
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
      | 0 => ![![1, 0], ![0, 1]]
      | 1 => ![![0, 1], ![1, 0]]
    IsLogicalMatrix (stpPowerReducedPow 2 ℤ 1) ∧
      iteratedLexKronecker Q *
        Matrix.reindex
          (finCongr ((Finset.prod_const 2).trans (by rw [Finset.card_fin])).symm)
          (Equiv.refl _)
          (stpPowerReducedPow 2 ℤ 1) =
        iteratedKhatriRao Q ∧
      (stpPowerReducedPow 2 ℤ 1 *ᵥ Pi.single (1 : Fin 2) (1 : ℤ)) ⟨3, by decide⟩ = 1 := by
  intro Q
  refine ⟨isLogicalMatrix_stpPowerReducedPow 2 ℤ 1,
    iteratedLexKronecker_mul_stpPowerReducedPow (by decide : 0 < 2) Q, ?_⟩
  rw [stpPowerReducedPow_mulVec_single_eq_single, Pi.single_apply]
  have h3 : Fin.cast ((Finset.prod_const 2).trans (by rw [Finset.card_fin]))
      (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) (fun _ ↦ (1 : Fin 2))) = ⟨3, by decide⟩ := by
    ext
    have h1 : lexStride (fun _ : Fin 2 ↦ 2) 1 = 1 := lexStride_last _
    simp [Fin.val_cast, lexMultiIndexEquiv_val, Fin.sum_univ_two, lexStride_zero, h1]
  rw [h3]
  simp

end Witnesses

end PaperLib.Matrix
