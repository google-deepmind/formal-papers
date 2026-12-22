module

public import PaperLib.LinearAlgebra.Matrix.NMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import PaperLib.Optimization.Complementarity.Q0Matrix
public import PaperLib.Optimization.Complementarity.QMatrix
public import PaperLib.Optimization.Conic.CopositiveCone
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Complementarity Matrix Classes: N₀, P*, and Almost Copositive Matrices

This module develops fundamental matrix classes arising in the theory of Linear Complementarity
Problems (`Complementarity.IsLCPSolution`), building on `Matrix.IsNMatrix`
(`PaperLib.LinearAlgebra.Matrix.NMatrix`), `Matrix.IsCopositive`
(`PaperLib.Optimization.Conic.StandardQuadratic.Basic` and
`PaperLib.Optimization.Conic.CopositiveCone`), and `Matrix.IsQ0Matrix`
(`PaperLib.Optimization.Complementarity.Q0Matrix`):

1. **N₀-matrices (`Matrix.IsN0Matrix`) and N₀-matrices of exact order `k`
   (`Matrix.IsN0MatrixOfExactOrder`)**: square matrices over partially ordered commutative rings
   whose nonempty finite principal minors are nonpositive, inclusion of N-matrices
   (`Matrix.IsNMatrix.isN0Matrix`), diagonal nonpositivity, determinant nonpositivity, transpose
   and injective principal submatrix closure, and `n × n` matrices (`1 ≤ k ≤ n`) whose principal
   submatrices of order `n - k` are N₀-matrices while all principal minors of order strictly
   greater than `n - k` are positive.
2. **P*-matrices (`Matrix.IsPStarMatrix`)**: finite real square matrices admitting a parameter
   `τ > 0` such that `(1 + τ) * ∑_{xᵢ(Ax)ᵢ > 0} xᵢ(Ax)ᵢ + ∑_{xᵢ(Ax)ᵢ ≤ 0} xᵢ(Ax)ᵢ ≥ 0` for all
   `x : ι → ℝ`, including inclusions of monotone matrices (`Complementarity.IsMonotoneMatrix`) and
   P-matrices (`Matrix.IsPMatrix`) via the Fiedler–Pták sign-reversal theorem and unit-sphere
   compactness.
3. **Copositive invariance and almost copositive (`Matrix.IsAlmostCopositive`) matrices**:
   invariance of `Matrix.IsCopositive` under transposition and injective principal submatrices,
   inclusion of monotone matrices, and non-copositive matrices whose proper principal submatrices
   are all copositive.
4. **Non-degenerate finite witnesses**: explicit `Fin 2` and `Fin 3` witnesses for `IsNMatrix`,
   `IsN0MatrixOfExactOrder`, `IsAlmostCopositive`, and `IsQ0Matrix` separating from `IsQMatrix`.

## Main declarations

- `Matrix.IsN0Matrix`, `Matrix.isN0Matrix_def`, `Matrix.isN0Matrix_iff`,
  `Matrix.IsN0Matrix.principalMinor_nonpos`, `Matrix.IsNMatrix.isN0Matrix`,
  `Matrix.IsN0Matrix.diag_nonpos`, `Matrix.IsN0Matrix.det_nonpos`, `Matrix.IsN0Matrix.transpose`,
  `Matrix.isN0Matrix_transpose_iff`, `Matrix.IsN0Matrix.submatrix_injective`,
  `Matrix.IsN0Matrix.submatrix_equiv`.
- `Matrix.IsN0MatrixOfExactOrder`, `Matrix.isN0MatrixOfExactOrder_def`,
  `Matrix.isN0MatrixOfExactOrder_iff`, `Matrix.IsN0MatrixOfExactOrder.det_pos`,
  `Matrix.IsN0MatrixOfExactOrder.principalMinor_nonpos_of_card_le`.
- `Matrix.IsPStarMatrix`, `Matrix.isPStarMatrix_def`, `Matrix.isPStarMatrix_iff`,
  `Complementarity.IsMonotoneMatrix.isPStarMatrix`, `Matrix.IsPMatrix.isPStarMatrix`.
- `Complementarity.IsMonotoneMatrix.isCopositive`, `Matrix.IsCopositive.transpose`,
  `Matrix.isCopositive_transpose_iff`, `Matrix.IsCopositive.submatrix_injective`.
- `Matrix.IsAlmostCopositive`, `Matrix.isAlmostCopositive_def`, `Matrix.isAlmostCopositive_iff`,
  `Matrix.IsAlmostCopositive.not_isCopositive`, `Matrix.IsAlmostCopositive.diag_nonneg`.
- `Matrix.exists_isNMatrix_fin_two`, `Matrix.exists_isNMatrix_fin_three`,
  `Matrix.exists_isN0MatrixOfExactOrder_fin_two`, `Matrix.exists_isN0MatrixOfExactOrder_fin_three`,
  `Matrix.exists_isAlmostCopositive_fin_two`, `Matrix.exists_isAlmostCopositive_fin_three`,
  `Matrix.exists_isQ0Matrix_not_isQMatrix_fin_two`,
  `Matrix.exists_isQ0Matrix_not_isQMatrix_fin_three`.
-/

public section

namespace Matrix

/-! ### N₀-matrices and N₀-matrices of exact order `k` -/

section N0Matrices

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- A square matrix `A : Matrix ι ι R` is an **N₀-matrix** if every nonempty finite principal
minor `A.principalMinor s` is nonpositive. -/
def IsN0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≤ 0

/-- Definitional expansion of `Matrix.IsN0Matrix`. -/
theorem isN0Matrix_def (A : Matrix ι ι R) :
    A.IsN0Matrix ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≤ 0 :=
  Iff.rfl

/-- `A.IsN0Matrix` holds if and only if every nonempty finite principal minor is nonpositive. -/
@[simp, grind =]
theorem isN0Matrix_iff {A : Matrix ι ι R} :
    A.IsN0Matrix ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≤ 0 :=
  Iff.rfl

/-- Every nonempty finite principal minor of an N₀-matrix is nonpositive. -/
theorem IsN0Matrix.principalMinor_nonpos {A : Matrix ι ι R} (hA : A.IsN0Matrix) {s : Finset ι}
    (hs : s.Nonempty) : A.principalMinor s ≤ 0 :=
  hA s hs

/-- Every N-matrix is an N₀-matrix. -/
theorem IsNMatrix.isN0Matrix {A : Matrix ι ι R} (hA : A.IsNMatrix) : A.IsN0Matrix :=
  fun _ hs ↦ (hA.principalMinor_neg hs).le

/-- Every diagonal entry of an N₀-matrix is nonpositive. -/
theorem IsN0Matrix.diag_nonpos {A : Matrix ι ι R} (hA : A.IsN0Matrix) (i : ι) : A i i ≤ 0 := by
  simpa [principalMinor_singleton] using hA.principalMinor_nonpos (Finset.singleton_nonempty i)

/-- Every finite N₀-matrix on a nonempty index type has nonpositive determinant. -/
theorem IsN0Matrix.det_nonpos [Fintype ι] [Nonempty ι] {A : Matrix ι ι R} (hA : A.IsN0Matrix) :
    A.det ≤ 0 := by
  rw [← principalMinor_univ]
  exact hA.principalMinor_nonpos Finset.univ_nonempty

/-- The transpose of an N₀-matrix is an N₀-matrix. -/
theorem IsN0Matrix.transpose {A : Matrix ι ι R} (hA : A.IsN0Matrix) : Aᵀ.IsN0Matrix := by
  intro s hs
  rw [principalMinor_transpose]
  exact hA.principalMinor_nonpos hs

/-- A square matrix is an N₀-matrix if and only if its transpose is an N₀-matrix. -/
@[grind =]
theorem isN0Matrix_transpose_iff {A : Matrix ι ι R} : Aᵀ.IsN0Matrix ↔ A.IsN0Matrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsN0Matrix.transpose⟩

/-- Any principal submatrix of an N₀-matrix along an injective index map is an N₀-matrix. -/
theorem IsN0Matrix.submatrix_injective {κ : Type*} [DecidableEq κ] {A : Matrix ι ι R}
    (hA : A.IsN0Matrix) {e : κ → ι} (he : Function.Injective e) : (A.submatrix e e).IsN0Matrix := by
  intro s hs
  let emb : κ ↪ ι := ⟨e, he⟩
  change (A.submatrix emb emb).principalMinor s ≤ 0
  rw [principalMinor_submatrix A emb s]
  exact hA.principalMinor_nonpos (Finset.Nonempty.map hs)

/-- Simultaneous row and column permutation preserves `Matrix.IsN0Matrix`. -/
theorem IsN0Matrix.submatrix_equiv {κ : Type*} [DecidableEq κ] {A : Matrix ι ι R}
    (hA : A.IsN0Matrix) (e : κ ≃ ι) : (A.submatrix e e).IsN0Matrix :=
  hA.submatrix_injective e.injective

/-- A finite square matrix `A : Matrix ι ι R` is an **N₀-matrix of exact order `k`** (`1 ≤ k ≤ n`)
if every principal submatrix of order `n - k` is an N₀-matrix while every principal minor of order
strictly greater than `n - k` is strictly positive. -/
def IsN0MatrixOfExactOrder [Fintype ι] (A : Matrix ι ι R) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card ι ∧
    (∀ s : Finset ι, s.card = Fintype.card ι - k →
      (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsN0Matrix) ∧
    (∀ s : Finset ι, Fintype.card ι - k < s.card → 0 < A.principalMinor s)

/-- Definitional expansion of `Matrix.IsN0MatrixOfExactOrder`. -/
theorem isN0MatrixOfExactOrder_def [Fintype ι] (A : Matrix ι ι R) (k : ℕ) :
    A.IsN0MatrixOfExactOrder k ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧
        (∀ s : Finset ι, s.card = Fintype.card ι - k →
          (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsN0Matrix) ∧
        (∀ s : Finset ι, Fintype.card ι - k < s.card → 0 < A.principalMinor s) :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsN0MatrixOfExactOrder`. -/
@[simp, grind =]
theorem isN0MatrixOfExactOrder_iff [Fintype ι] {A : Matrix ι ι R} {k : ℕ} :
    A.IsN0MatrixOfExactOrder k ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧
        (∀ s : Finset ι, s.card = Fintype.card ι - k →
          (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsN0Matrix) ∧
        (∀ s : Finset ι, Fintype.card ι - k < s.card → 0 < A.principalMinor s) :=
  Iff.rfl

/-- Every finite N₀-matrix of exact order `k` has strictly positive determinant. -/
theorem IsN0MatrixOfExactOrder.det_pos [Fintype ι] {A : Matrix ι ι R} {k : ℕ}
    (hA : A.IsN0MatrixOfExactOrder k) : 0 < A.det := by
  rcases hA with ⟨hk1, hkn, _, hgt⟩
  rw [← principalMinor_univ]
  apply hgt Finset.univ
  rw [Finset.card_univ]
  omega

/-- Every nonempty principal minor of order at most `Fintype.card ι - k` of an N₀-matrix of
exact order `k` is nonpositive. -/
theorem IsN0MatrixOfExactOrder.principalMinor_nonpos_of_card_le [Fintype ι] {A : Matrix ι ι R}
    {k : ℕ} (hA : A.IsN0MatrixOfExactOrder k) {s : Finset ι} (hs : s.Nonempty)
    (hscard : s.card ≤ Fintype.card ι - k) : A.principalMinor s ≤ 0 := by
  rcases hA with ⟨_, hkn, hle, _⟩
  obtain ⟨t, hst, htcard⟩ := Finset.exists_superset_card_eq hscard (Nat.sub_le _ _)
  have htN0 := hle t htcard
  let u : Finset {i // i ∈ t} := Finset.univ.filter fun x ↦ x.val ∈ s
  have hu_ne : u.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact ⟨⟨i₀, hst hi₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let emb : {i // i ∈ t} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : u.map emb = s := by
    ext i
    simp only [u, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨_, _, his, rfl⟩ ↦ his, fun his ↦ ⟨i, hst his, his, rfl⟩⟩
  have hminor_eq :
      (A.submatrix (Subtype.val : {i // i ∈ t} → ι) Subtype.val).principalMinor u =
        A.principalMinor s := by
    have hpm := principalMinor_submatrix A emb u
    rw [hmap] at hpm
    exact hpm
  rw [← hminor_eq]
  exact htN0.principalMinor_nonpos hu_ne

end N0Matrices

/-! ### P*-matrices and inclusions from monotone and P-matrices -/

section PStarMatrices

variable {ι : Type*} [Fintype ι]

/-- A finite real square matrix `A : Matrix ι ι ℝ` is a **P*-matrix** (Kojima–Megiddo–Noma–
Yoshise) if there exists `τ > 0` such that
`(1 + τ) * ∑_{xᵢ(Ax)ᵢ > 0} xᵢ(Ax)ᵢ + ∑_{xᵢ(Ax)ᵢ ≤ 0} xᵢ(Ax)ᵢ ≥ 0` for all `x : ι → ℝ`. -/
def IsPStarMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧
    ∀ x : ι → ℝ,
      0 ≤ (1 + τ) *
            (∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
              Finset.univ, x i * (A *ᵥ x) i) +
          ∑ i ∈ @Finset.filter _ (fun i ↦ x i * (A *ᵥ x) i ≤ 0) (Classical.decPred _)
            Finset.univ, x i * (A *ᵥ x) i

/-- Definitional expansion of `Matrix.IsPStarMatrix`. -/
theorem isPStarMatrix_def (A : Matrix ι ι ℝ) :
    A.IsPStarMatrix ↔
      ∃ τ : ℝ, 0 < τ ∧
        ∀ x : ι → ℝ,
          0 ≤ (1 + τ) *
                (∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
                  Finset.univ, x i * (A *ᵥ x) i) +
              ∑ i ∈ @Finset.filter _ (fun i ↦ x i * (A *ᵥ x) i ≤ 0) (Classical.decPred _)
                Finset.univ, x i * (A *ᵥ x) i :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsPStarMatrix`. -/
@[simp, grind =]
theorem isPStarMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsPStarMatrix ↔
      ∃ τ : ℝ, 0 < τ ∧
        ∀ x : ι → ℝ,
          0 ≤ (1 + τ) *
                (∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
                  Finset.univ, x i * (A *ᵥ x) i) +
              ∑ i ∈ @Finset.filter _ (fun i ↦ x i * (A *ᵥ x) i ≤ 0) (Classical.decPred _)
                Finset.univ, x i * (A *ᵥ x) i :=
  Iff.rfl

private lemma pStar_posSum_eq_sum_max (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
      Finset.univ, x i * (A *ᵥ x) i) =
      ∑ i : ι, max (x i * (A *ᵥ x) i) 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < x i * (A *ᵥ x) i)]
  have h1 :
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < x i * (A *ᵥ x) i), max (x i * (A *ᵥ x) i) 0) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < x i * (A *ᵥ x) i), x i * (A *ᵥ x) i :=
    Finset.sum_congr rfl fun i hi ↦ max_eq_left (Finset.mem_filter.mp hi).2.le
  have h2 :
      (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < x i * (A *ᵥ x) i), max (x i * (A *ᵥ x) i) 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ max_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2)
  linarith

private lemma pStar_negSum_eq_sum_min (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (∑ i ∈ @Finset.filter _ (fun i ↦ x i * (A *ᵥ x) i ≤ 0) (Classical.decPred _)
      Finset.univ, x i * (A *ᵥ x) i) =
      ∑ i : ι, min (x i * (A *ᵥ x) i) 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i * (A *ᵥ x) i ≤ 0)]
  have h1 :
      (∑ i ∈ Finset.univ.filter (fun i ↦ x i * (A *ᵥ x) i ≤ 0), min (x i * (A *ᵥ x) i) 0) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ x i * (A *ᵥ x) i ≤ 0), x i * (A *ᵥ x) i :=
    Finset.sum_congr rfl fun i hi ↦ min_eq_left (Finset.mem_filter.mp hi).2
  have h2 :
      (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i * (A *ᵥ x) i ≤ 0), min (x i * (A *ᵥ x) i) 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ min_eq_right (not_le.mp (Finset.mem_filter.mp hi).2).le
  linarith

private lemma pStar_posSum_add_negSum_eq_dotProduct (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
      Finset.univ, x i * (A *ᵥ x) i) +
      (∑ i ∈ @Finset.filter _ (fun i ↦ x i * (A *ᵥ x) i ≤ 0) (Classical.decPred _)
        Finset.univ, x i * (A *ᵥ x) i) =
        x ⬝ᵥ (A *ᵥ x) := by
  rw [pStar_posSum_eq_sum_max, pStar_negSum_eq_sum_min, ← Finset.sum_add_distrib]
  simp only [max_add_min, add_zero, dotProduct]

private lemma pStar_posSum_nonneg (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ @Finset.filter _ (fun i ↦ 0 < x i * (A *ᵥ x) i) (Classical.decPred _)
      Finset.univ, x i * (A *ᵥ x) i := by
  classical
  exact Finset.sum_nonneg fun _ hi ↦ (Finset.mem_filter.mp hi).2.le

/-- Every monotone matrix is a P*-matrix (with `τ = 1`, or indeed any `τ > 0`). -/
theorem _root_.Complementarity.IsMonotoneMatrix.isPStarMatrix {M : Matrix ι ι ℝ}
    (hM : Complementarity.IsMonotoneMatrix M) : M.IsPStarMatrix := by
  refine ⟨1, one_pos, fun x ↦ ?_⟩
  have hdot := hM x
  rw [← pStar_posSum_add_negSum_eq_dotProduct M x] at hdot
  have hpos := pStar_posSum_nonneg M x
  linarith

private lemma continuous_pStar_max_euclidean (A : Matrix ι ι ℝ) :
    Continuous fun u : EuclideanSpace ℝ ι ↦ ∑ i : ι, max (u.ofLp i * (A *ᵥ u.ofLp) i) 0 := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hu : Continuous fun u : EuclideanSpace ℝ ι ↦ u.ofLp i :=
    PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
  have hAu : Continuous fun u : EuclideanSpace ℝ ι ↦ (A *ᵥ u.ofLp) i := by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)
  exact (hu.mul hAu).max continuous_const

private lemma continuous_pStar_min_euclidean (A : Matrix ι ι ℝ) :
    Continuous fun u : EuclideanSpace ℝ ι ↦ ∑ i : ι, min (u.ofLp i * (A *ᵥ u.ofLp) i) 0 := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hu : Continuous fun u : EuclideanSpace ℝ ι ↦ u.ofLp i :=
    PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
  have hAu : Continuous fun u : EuclideanSpace ℝ ι ↦ (A *ᵥ u.ofLp) i := by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)
  exact (hu.mul hAu).min continuous_const

/-- Every finite real P-matrix is a P*-matrix (proved via the Fiedler–Pták sign-reversal
theorem and compactness of the Euclidean unit sphere). -/
theorem IsPMatrix.isPStarMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    A.IsPStarMatrix := by
  classical
  by_cases hemp : IsEmpty ι
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    simp
  rw [not_isEmpty_iff] at hemp
  obtain ⟨i₀⟩ := hemp
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ ι) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by
    simp [S, EuclideanSpace.single, PiLp.norm_single]⟩
  let fPos : EuclideanSpace ℝ ι → ℝ := fun u ↦ ∑ i : ι, max (u.ofLp i * (A *ᵥ u.ofLp) i) 0
  let fNeg : EuclideanSpace ℝ ι → ℝ := fun u ↦ ∑ i : ι, min (u.ofLp i * (A *ᵥ u.ofLp) i) 0
  obtain ⟨uMin, huMinS, huMin⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_pStar_max_euclidean A).continuousOn
  obtain ⟨uMax, huMaxS, huMax⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_pStar_min_euclidean A).continuousOn
  have hm_pos : 0 < fPos uMin := by
    have hu_ne : uMin ≠ 0 := by
      intro h0
      simp [S, h0] at huMinS
    have hof_ne : uMin.ofLp ≠ 0 := fun h0 ↦ hu_ne (WithLp.ofLp_injective 2 h0)
    obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hof_ne
    have hle : max (uMin.ofLp i * (A *ᵥ uMin.ofLp) i) 0 ≤ fPos uMin :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (uMin.ofLp j * (A *ᵥ uMin.ofLp) j) 0)
        (Finset.mem_univ i)
    exact lt_of_lt_of_le (lt_max_of_lt_left hi) hle
  set m : ℝ := fPos uMin
  set M : ℝ := max (-fNeg uMax) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ 0
  set τ : ℝ := M / m + 1
  have hτ_pos : 0 < τ := by positivity
  refine ⟨τ, hτ_pos, fun x ↦ ?_⟩
  rw [pStar_posSum_eq_sum_max, pStar_negSum_eq_sum_min]
  by_cases hx : x = 0
  · subst hx
    simp
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  set r : ℝ := ‖v‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ ι := r⁻¹ • v
  have huS : u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hscale_coord : ∀ i : ι,
      u.ofLp i * (A *ᵥ u.ofLp) i = (r⁻¹) ^ 2 * (x i * (A *ᵥ x) i) := fun i ↦ by
    have hu_of : u.ofLp = r⁻¹ • x := rfl
    rw [hu_of, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hc_pos : 0 < (r⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hr_pos)
  have hfPos_u : fPos u = (r⁻¹) ^ 2 * ∑ i : ι, max (x i * (A *ᵥ x) i) 0 := by
    simp only [fPos, hscale_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (x i * (A *ᵥ x) i) with h | h
    · have h1 : 0 ≤ (r⁻¹) ^ 2 * (x i * (A *ᵥ x) i) := mul_nonneg hc_pos.le h
      rw [max_eq_left h1, max_eq_left h]
    · have h1 : (r⁻¹) ^ 2 * (x i * (A *ᵥ x) i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le h
      rw [max_eq_right h1, max_eq_right h, mul_zero]
  have hfNeg_u : fNeg u = (r⁻¹) ^ 2 * ∑ i : ι, min (x i * (A *ᵥ x) i) 0 := by
    simp only [fNeg, hscale_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (x i * (A *ᵥ x) i) 0 with h | h
    · have h1 : (r⁻¹) ^ 2 * (x i * (A *ᵥ x) i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le h
      rw [min_eq_left h1, min_eq_left h]
    · have h1 : 0 ≤ (r⁻¹) ^ 2 * (x i * (A *ᵥ x) i) := mul_nonneg hc_pos.le h
      rw [min_eq_right h1, min_eq_right h, mul_zero]
  have hm_le : m ≤ fPos u := huMin huS
  have hneg_ge : -M ≤ fNeg u := by
    have h1 : fNeg uMax ≤ fNeg u := huMax huS
    have h2 : -fNeg uMax ≤ M := le_max_left _ 0
    linarith
  have hτm : M ≤ τ * m := by
    have hdiv : M / m ≤ τ := by linarith
    exact (div_le_iff₀ hm_pos).mp hdiv
  have hcomb_u : 0 ≤ (1 + τ) * fPos u + fNeg u := by
    nlinarith [hm_pos]
  rw [hfPos_u, hfNeg_u] at hcomb_u
  have hfact : (1 + τ) * ((r⁻¹) ^ 2 * ∑ i : ι, max (x i * (A *ᵥ x) i) 0) +
      (r⁻¹) ^ 2 * ∑ i : ι, min (x i * (A *ᵥ x) i) 0 =
        (r⁻¹) ^ 2 * ((1 + τ) * (∑ i : ι, max (x i * (A *ᵥ x) i) 0) +
          ∑ i : ι, min (x i * (A *ᵥ x) i) 0) := by
    ring
  rw [hfact] at hcomb_u
  exact nonneg_of_mul_nonneg_right hcomb_u hc_pos

end PStarMatrices

/-! ### Copositive closure and almost copositive matrices -/

end Matrix

namespace Complementarity

/-- Every monotone matrix is copositive. -/
theorem IsMonotoneMatrix.isCopositive {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) : M.IsCopositive :=
  fun x _ ↦ hM x

end Complementarity

namespace Matrix

section CopositiveMatrices

variable {ι : Type*} [Fintype ι]

/-- The transpose of a copositive matrix is copositive. -/
theorem IsCopositive.transpose {A : Matrix ι ι ℝ} (hA : A.IsCopositive) : Aᵀ.IsCopositive := by
  intro x hx
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
  exact hA x hx

/-- A square real matrix is copositive if and only if its transpose is copositive. -/
@[grind =]
theorem isCopositive_transpose_iff {A : Matrix ι ι ℝ} : Aᵀ.IsCopositive ↔ A.IsCopositive :=
  ⟨fun h ↦ by simpa using h.transpose, IsCopositive.transpose⟩

/-- Any principal submatrix of a copositive matrix along an injective index map is copositive. -/
theorem IsCopositive.submatrix_injective {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ}
    (hA : A.IsCopositive) {e : κ → ι} (_he : Function.Injective e) :
    (A.submatrix e e).IsCopositive := by
  classical
  intro y hy
  let x : ι → ℝ := fun i ↦ ∑ k : κ, if e k = i then y k else 0
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ Finset.sum_nonneg fun k _ ↦ by
    by_cases hki : e k = i <;> simp [hki, hy k]
  have hMv : ∀ i : ι, (A *ᵥ x) i = ∑ l : κ, A i (e l) * y l := fun i ↦ by
    simp only [mulVec, dotProduct, x, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_ite]
  have hdot : x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ ((A.submatrix e e) *ᵥ y) := by
    simp only [dotProduct, x, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hMv (e k)]
      simp [mulVec, dotProduct]
  exact hdot ▸ hA x hx_nn

/-- A finite real square matrix `A : Matrix ι ι ℝ` is **almost copositive** if every proper
principal submatrix `A_{s,s}` (`s ≠ Finset.univ`) is copositive while `A` itself is not
copositive. -/
def IsAlmostCopositive (A : Matrix ι ι ℝ) : Prop :=
  (∀ s : Finset ι, s ≠ Finset.univ →
    (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsCopositive) ∧
    ¬ A.IsCopositive

/-- Definitional expansion of `Matrix.IsAlmostCopositive`. -/
theorem isAlmostCopositive_def (A : Matrix ι ι ℝ) :
    A.IsAlmostCopositive ↔
      (∀ s : Finset ι, s ≠ Finset.univ →
        (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsCopositive) ∧
        ¬ A.IsCopositive :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsAlmostCopositive`. -/
@[simp, grind =]
theorem isAlmostCopositive_iff {A : Matrix ι ι ℝ} :
    A.IsAlmostCopositive ↔
      (∀ s : Finset ι, s ≠ Finset.univ →
        (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsCopositive) ∧
        ¬ A.IsCopositive :=
  Iff.rfl

/-- An almost copositive matrix is not copositive. -/
theorem IsAlmostCopositive.not_isCopositive {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostCopositive) : ¬ A.IsCopositive :=
  hA.2

/-- Every diagonal entry of an almost copositive matrix on a nontrivial finite index type is
nonnegative. -/
theorem IsAlmostCopositive.diag_nonneg [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostCopositive) (i : ι) : 0 ≤ A i i := by
  have hne : ({i} : Finset ι) ≠ Finset.univ := by
    intro huniv
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    have ha : a ∈ ({i} : Finset ι) := huniv ▸ Finset.mem_univ a
    have hb : b ∈ ({i} : Finset ι) := huniv ▸ Finset.mem_univ b
    rw [Finset.mem_singleton] at ha hb
    exact hab (ha.trans hb.symm)
  have hsub := hA.1 {i} hne
  simpa using hsub.diag_nonneg ⟨i, Finset.mem_singleton_self i⟩

end CopositiveMatrices

/-! ### Non-degenerate finite witnesses on `Fin 2` and `Fin 3` -/

section FiniteWitnesses

private lemma finset_fin_two_cases (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · right; right; right
    ext i; fin_cases i <;> simp [h0, h1]
  · right; left
    ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left
    ext i; fin_cases i <;> simp [h0, h1]
  · left
    ext i; fin_cases i <;> simp [h0, h1]

private lemma finset_fin_three_cases (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨
      s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = Finset.univ := by
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s
  · right; right; right; right; right; right; right
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · left
    ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma principalMinor_pair_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3)
    (hab : a ≠ b) :
    A.principalMinor ({a, b} : Finset (Fin 3)) = A a a * A b b - A a b * A b a := by
  let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
    { toFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x ↦ if x.val = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.property with hxa | hxb
        · exact Subtype.ext (by simp [hxa])
        · have hxb' : x.val = b := Finset.mem_singleton.mp hxb
          exact Subtype.ext (by simp [hxb', hab.symm]) }
  rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
  simp [e]

/-- Concrete `Fin 2` witness of an N-matrix (which is also an N₀-matrix and not a P-matrix). -/
theorem exists_isNMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsNMatrix ∧ A.IsN0Matrix ∧ ¬ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), -2], ![-2, -1]]
  have hN : A.IsNMatrix := by
    rw [isNMatrix_iff]
    intro s hs
    rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl
    · exact absurd hs Finset.not_nonempty_empty
    · rw [principalMinor_singleton]; norm_num [A]
    · rw [principalMinor_singleton]; norm_num [A]
    · rw [principalMinor_univ, det_fin_two]; norm_num [A]
  refine ⟨A, hN, hN.isN0Matrix, fun hP ↦ ?_⟩
  linarith [hN.diag_neg 0, hP.diag_pos 0]

/-- Concrete `Fin 3` witness of an N-matrix with principal minors `-1`, `-3`, and `-5`. -/
theorem exists_isNMatrix_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsNMatrix ∧ A.det = -5 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(-1 : ℝ), -2, -2], ![-2, -1, -2], ![-2, -2, -1]]
  have hN : A.IsNMatrix := by
    rw [isNMatrix_iff]
    intro s hs
    rcases finset_fin_three_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hs Finset.not_nonempty_empty
    · rw [principalMinor_singleton]; norm_num [A]
    · rw [principalMinor_singleton]; norm_num [A]
    · rw [principalMinor_singleton]; norm_num [A]
    · rw [principalMinor_pair_fin_three A 0 1 (by decide)]; norm_num [A]
    · rw [principalMinor_pair_fin_three A 0 2 (by decide)]; norm_num [A]
    · rw [principalMinor_pair_fin_three A 1 2 (by decide)]; norm_num [A]
    · rw [principalMinor_univ, det_fin_three]; norm_num [A]
  refine ⟨A, hN, ?_⟩
  rw [det_fin_three]
  norm_num [A]

/-- Concrete `Fin 2` witness of an N₀-matrix of exact order `1`. -/
theorem exists_isN0MatrixOfExactOrder_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsN0MatrixOfExactOrder 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
  refine ⟨A, le_rfl, by norm_num, ?_, ?_⟩
  · intro s hscard t ht
    have hsub : t ⊆ Finset.univ := Finset.subset_univ t
    have htcard1 : t.card ≤ 1 := by
      calc t.card ≤ (Finset.univ : Finset {i // i ∈ s}).card := Finset.card_le_card hsub
        _ = s.card := Fintype.card_coe s
        _ = 1 := by simpa using hscard
    have ht1 : t.card = 1 := Nat.le_antisymm htcard1 (Finset.card_pos.mpr ht)
    obtain ⟨⟨x, _⟩, rfl⟩ := Finset.card_eq_one.mp ht1
    rw [principalMinor_singleton]
    change A x x ≤ 0
    fin_cases x <;> norm_num [A]
  · intro s hscard
    have hscard_le : s.card ≤ 2 := Finset.card_le_univ s
    have hscard_gt : 1 < s.card := by simpa using hscard
    have hscard2 : s.card = 2 := by omega
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard2)
    subst huniv
    rw [principalMinor_univ, det_fin_two]
    norm_num [A]

/-- Concrete `Fin 3` witness of an N₀-matrix of exact order `1`. -/
theorem exists_isN0MatrixOfExactOrder_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsN0MatrixOfExactOrder 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]]
  refine ⟨A, le_rfl, by norm_num, ?_, ?_⟩
  · intro s hscard t ht
    let emb : {i // i ∈ s} ↪ Fin 3 := ⟨Subtype.val, Subtype.val_injective⟩
    change (A.submatrix emb emb).principalMinor t ≤ 0
    rw [principalMinor_submatrix A emb t]
    rcases finset_fin_three_cases (t.map emb) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
    · have hne := Finset.Nonempty.map (f := emb) ht
      rw [h3] at hne
      exact absurd hne Finset.not_nonempty_empty
    · rw [h3, principalMinor_singleton]; norm_num [A]
    · rw [h3, principalMinor_singleton]; norm_num [A]
    · rw [h3, principalMinor_singleton]; norm_num [A]
    · rw [h3, principalMinor_pair_fin_three A 0 1 (by decide)]; norm_num [A]
    · rw [h3, principalMinor_pair_fin_three A 0 2 (by decide)]; norm_num [A]
    · rw [h3, principalMinor_pair_fin_three A 1 2 (by decide)]; norm_num [A]
    · have hcard3 : (t.map emb).card = 3 := by rw [h3]; rfl
      rw [Finset.card_map] at hcard3
      have htle : t.card ≤ 2 := by
        calc t.card ≤ (Finset.univ : Finset {i // i ∈ s}).card :=
              Finset.card_le_card (Finset.subset_univ t)
          _ = s.card := Fintype.card_coe s
          _ = 2 := by simpa using hscard
      omega
  · intro s hscard
    have hscard_le : s.card ≤ 3 := Finset.card_le_univ s
    have hscard_gt : 2 < s.card := by simpa using hscard
    have hscard3 : s.card = 3 := by omega
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard3)
    subst huniv
    rw [principalMinor_univ, det_fin_three]
    norm_num [A]

private lemma submatrix_quadForm_eq_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : Finset ι) (y : {i // i ∈ s} → ℝ) :
    y ⬝ᵥ ((A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val) *ᵥ y) =
      (fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0) ⬝ᵥ
        (A *ᵥ fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0) := by
  let x : ι → ℝ := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
  have hinner : ∀ i₀ : ι,
      (∑ b : {i // i ∈ s}, A i₀ b.val * y b) = ∑ j : ι, A i₀ j * x j := fun i₀ ↦ by
    have hs : (∑ b : {i // i ∈ s}, A i₀ b.val * y b) = ∑ j ∈ s, A i₀ j * x j :=
      (Finset.sum_congr rfl fun b _ ↦ by simp [x, b.property]).trans
        (Finset.sum_coe_sort s fun j ↦ A i₀ j * x j)
    rw [hs]
    exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [x, hj]
  simp only [dotProduct, mulVec, submatrix_apply]
  simp_rw [hinner]
  have houter : (∑ a : {i // i ∈ s}, y a * ∑ j : ι, A a.val j * x j) =
      ∑ i ∈ s, x i * ∑ j : ι, A i j * x j :=
    (Finset.sum_congr rfl fun a _ ↦ by simp [x, a.property]).trans
      (Finset.sum_coe_sort s fun i ↦ x i * ∑ j : ι, A i j * x j)
  rw [houter]
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [x, hi]

/-- Concrete `Fin 2` witness of an almost copositive matrix (`![![1, -2], ![-2, 1]]`). -/
theorem exists_isAlmostCopositive_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsAlmostCopositive := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -2], ![-2, 1]]
  refine ⟨A, ?_, ?_⟩
  · intro s hne y _
    rw [submatrix_quadForm_eq_extend]
    let x : Fin 2 → ℝ := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
    change 0 ≤ x ⬝ᵥ (A *ᵥ x)
    have hquad : x ⬝ᵥ (A *ᵥ x) = x 0 ^ 2 - 4 * x 0 * x 1 + x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, A]
      ring
    rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl
    · simp [x, dotProduct]
    · have hx1 : x 1 = 0 := by simp [x]
      rw [hquad, hx1]; nlinarith [sq_nonneg (x 0)]
    · have hx0 : x 0 = 0 := by simp [x]
      rw [hquad, hx0]; nlinarith [sq_nonneg (x 1)]
    · exact absurd rfl hne
  · intro hcop
    have hneg := hcop ![1, 1] fun i ↦ by fin_cases i <;> norm_num
    simp [dotProduct, mulVec, Fin.sum_univ_two, A] at hneg
    linarith

/-- Concrete `Fin 3` witness of an almost copositive matrix (`![![1, -1, -1], ![-1, 1, -1],
![-1, -1, 1]]`). -/
theorem exists_isAlmostCopositive_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsAlmostCopositive := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
  refine ⟨A, ?_, ?_⟩
  · intro s hne y _
    rw [submatrix_quadForm_eq_extend]
    let x : Fin 3 → ℝ := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
    change 0 ≤ x ⬝ᵥ (A *ᵥ x)
    have hquad : x ⬝ᵥ (A *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, A]
      ring
    rcases finset_fin_three_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [x, dotProduct]
    · have hx1 : x 1 = 0 := by simp [x]
      have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx1, hx2]; nlinarith [sq_nonneg (x 0)]
    · have hx0 : x 0 = 0 := by simp [x]
      have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx0, hx2]; nlinarith [sq_nonneg (x 1)]
    · have hx0 : x 0 = 0 := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      rw [hquad, hx0, hx1]; nlinarith [sq_nonneg (x 2)]
    · have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx2]; nlinarith [sq_nonneg (x 0 - x 1)]
    · have hx1 : x 1 = 0 := by simp [x]
      rw [hquad, hx1]; nlinarith [sq_nonneg (x 2 - x 0)]
    · have hx0 : x 0 = 0 := by simp [x]
      rw [hquad, hx0]; nlinarith [sq_nonneg (x 1 - x 2)]
    · exact absurd rfl hne
  · intro hcop
    have hneg := hcop ![1, 1, 1] fun i ↦ by fin_cases i <;> norm_num
    simp [dotProduct, mulVec, Fin.sum_univ_three, A] at hneg
    linarith

/-- Concrete `Fin 2` witness separating `Matrix.IsQ0Matrix` from `Matrix.IsQMatrix`. -/
theorem exists_isQ0Matrix_not_isQMatrix_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsQ0Matrix ∧ ¬ M.IsQMatrix := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  refine ⟨M, ?_, ?_⟩
  · rintro q ⟨x, _, hMx⟩
    have hq1 : 0 ≤ q 1 := by
      simpa [M] using hMx 1
    let z : Fin 2 → ℝ := ![max (-q 0) 0, 0]
    have hMz0 : (M *ᵥ z + q) 0 = max (-q 0) 0 + q 0 := by
      simp [M, z]
    have hMz1 : (M *ᵥ z + q) 1 = q 1 := by
      simp [M, z]
    refine ⟨z, Complementarity.isLCPSolution_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i
      · exact le_max_right _ 0
      · exact le_rfl
    · intro i
      fin_cases i
      · change 0 ≤ (M *ᵥ z + q) 0
        rw [hMz0]
        rcases le_total (-q 0) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      · change 0 ≤ (M *ᵥ z + q) 1
        rw [hMz1]; exact hq1
    · intro i
      fin_cases i
      · change z 0 * (M *ᵥ z + q) 0 = 0
        rw [hMz0]
        change max (-q 0) 0 * (max (-q 0) 0 + q 0) = 0
        rcases le_total (-q 0) 0 with h | h
        · rw [max_eq_right h]; ring
        · rw [max_eq_left h]; ring
      · simp [z]
  · intro hQ
    obtain ⟨x, hx⟩ := hQ ![0, -1]
    have h1 := (Complementarity.isLCPSolution_iff.mp hx).2.1 1
    simp [M, dotProduct, Fin.sum_univ_two] at h1
    linarith

/-- Concrete `Fin 3` witness separating `Matrix.IsQ0Matrix` from `Matrix.IsQMatrix`. -/
theorem exists_isQ0Matrix_not_isQMatrix_fin_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsQ0Matrix ∧ ¬ M.IsQMatrix := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), 1, 0], ![0, 1, 1], ![0, 0, 0]]
  refine ⟨M, ?_, ?_⟩
  · rintro q ⟨x, _, hMx⟩
    have hq2 : 0 ≤ q 2 := by
      simpa [M] using hMx 2
    let z1 : ℝ := max (-q 1) 0
    let z0 : ℝ := max (-(z1 + q 0)) 0
    let z : Fin 3 → ℝ := ![z0, z1, 0]
    have hMz0 : (M *ᵥ z + q) 0 = z0 + z1 + q 0 := by
      simp [M, z]
    have hMz1 : (M *ᵥ z + q) 1 = z1 + q 1 := by
      simp [M, z]
    have hMz2 : (M *ᵥ z + q) 2 = q 2 := by
      simp [M, z]
    refine ⟨z, Complementarity.isLCPSolution_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i
      · exact le_max_right _ 0
      · exact le_max_right _ 0
      · exact le_rfl
    · intro i
      fin_cases i
      · change 0 ≤ (M *ᵥ z + q) 0
        rw [hMz0]
        rcases le_total (-(z1 + q 0)) 0 with h | h
        · dsimp only [z0]; rw [max_eq_right h]; linarith
        · dsimp only [z0]; rw [max_eq_left h]; linarith
      · change 0 ≤ (M *ᵥ z + q) 1
        rw [hMz1]
        rcases le_total (-q 1) 0 with h | h
        · dsimp only [z1]; rw [max_eq_right h]; linarith
        · dsimp only [z1]; rw [max_eq_left h]; linarith
      · change 0 ≤ (M *ᵥ z + q) 2
        rw [hMz2]; exact hq2
    · intro i
      fin_cases i
      · change z 0 * (M *ᵥ z + q) 0 = 0
        rw [hMz0]
        change z0 * (z0 + z1 + q 0) = 0
        rcases le_total (-(z1 + q 0)) 0 with h | h
        · dsimp only [z0]; rw [max_eq_right h]; ring
        · dsimp only [z0]; rw [max_eq_left h]; ring
      · change z 1 * (M *ᵥ z + q) 1 = 0
        rw [hMz1]
        change z1 * (z1 + q 1) = 0
        rcases le_total (-q 1) 0 with h | h
        · dsimp only [z1]; rw [max_eq_right h]; ring
        · dsimp only [z1]; rw [max_eq_left h]; ring
      · simp [z]
  · intro hQ
    obtain ⟨x, hx⟩ := hQ ![0, 0, -1]
    have h2 := (Complementarity.isLCPSolution_iff.mp hx).2.1 2
    simp [M, dotProduct, Fin.sum_univ_three] at h2
    linarith

end FiniteWitnesses

end Matrix
