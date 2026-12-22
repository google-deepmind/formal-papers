module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coordinate Block Partitions and Randomized Row-Block Sketch Ensembles

For `A : Matrix m n ℝ` and embeddings `ι : ℓ ↪ m`, this module develops coordinate selection
matrices, row submatrices, diagonal coordinate projectors, permuted contiguous row-block partitions,
and canonical discrete `PMF` sketch ensembles realizing `Matrix.IsSketchLaw`:

1. **Coordinate selection matrices, row submatrices, and block projectors**
   (`Matrix.colSelectMatrix`, `Matrix.rowSubmatrix`, `Matrix.rowBlockProj`): isometry
   `I_{:,I}ᵀ I_{:,I} = 1`, injectivity of `colSelectMatrix`, projector `P_I = I_{:,I} I_{:,I}ᵀ`,
   positive definiteness of covering sums, and injectivity/rank/independence equivalences.
2. **Permuted contiguous row-block partitions of `Fin m`** (`Matrix.rowBlockCount`,
   `Matrix.permRowBlockSet`, `Matrix.permRowBlockNormSq`, `Matrix.permRowBlockWeight`): partition
   of `Fin m` into `⌈m / ℓ⌉` pairwise disjoint nonempty blocks of size `≤ ℓ`, subset-extension
   linear independence, and positive definiteness of spectral-norm-squared block-projector sums.
3. **Canonical `PMF` sketch laws** (`Matrix.weightedRowSketchPMF`, `Matrix.uniformRowSketchPMF`,
   `Matrix.rowNormSketchPMF`, `Matrix.uniformSubsetSketchPMF`, `Matrix.equalBlockEmbed`,
   `Matrix.fixedBlockSketchPMF`, `Matrix.fixedUniformBlockSketchPMF`,
   `Matrix.fixedNormBlockSketchPMF`, `Matrix.randomPermUniformBlockSketchPMF`,
   `Matrix.randomPermNormBlockSketchPMF`): admissibility (`Matrix.IsSketchLaw`), exact
   second-moment projector identities, unit Rayleigh constant `Λ_min = 1` for single-row Kaczmarz
   laws, and `[Nontrivial]` `2 × 2` witnesses.

## Main declarations

- `Matrix.colSelectMatrix`, `Matrix.transpose_colSelectMatrix_mul_self`,
  `Matrix.norm_colSelectMatrix_toEuclideanLin`, `Matrix.colSelectMatrix_injective`,
  `Matrix.range_eq_of_colSelectMatrix_eq`, `Matrix.colSelectMatrix_inj_of_strictMono`,
  `Matrix.rowSubmatrix`, `Matrix.transpose_colSelectMatrix_mul`,
  `Matrix.mul_colSelectMatrix_transpose`, `Matrix.norm_transpose_mul_colSelectMatrix`,
  `Matrix.injective_transpose_mul_colSelectMatrix_iff_linearIndependent`,
  `Matrix.injective_transpose_mul_colSelectMatrix_iff_rank`, `Matrix.rowBlockProj`,
  `Matrix.colSelectMatrix_mul_transpose`, `Matrix.posDef_sum_smul_rowBlockProj`,
  `Matrix.posDef_sum_smul_colSelectMatrix_mul_transpose`.
- `Matrix.rowBlockCount`, `Matrix.permRowBlockSet`, `Matrix.existsUnique_mem_permRowBlockSet`,
  `Matrix.sum_rowBlockProj_permRowBlockSet`, `Matrix.linearIndependent_orderEmbOfFin_of_card_le`,
  `Matrix.permRowBlockNormSq`, `Matrix.permRowBlockWeight`,
  `Matrix.posDef_sum_permRowBlockWeight_smul_rowBlockProj`,
  `Matrix.posDef_avg_permRowBlockWeight_smul_rowBlockProj`.
- `Matrix.singleRowEmbed`, `Matrix.weightedRowSketchPMF`, `Matrix.uniformRowSketchPMF`,
  `Matrix.rowNormSketchPMF`, `Matrix.isSketchLaw_weightedRowSketchPMF`,
  `Matrix.isSketchLaw_uniformRowSketchPMF`, `Matrix.sketchRayleighMin_uniformRowSketchPMF`,
  `Matrix.uniformSubsetSketchPMF`, `Matrix.weighted_sum_uniformSubsetSketchPMF`,
  `Matrix.isSketchLaw_uniformSubsetSketchPMF`, `Matrix.equalBlockEmbed`,
  `Matrix.fixedBlockSketchPMF`, `Matrix.fixedUniformBlockSketchPMF`, `Matrix.equalBlockNormSq`,
  `Matrix.equalBlockNormPMF`, `Matrix.fixedNormBlockSketchPMF`,
  `Matrix.randomPermUniformBlockSketchPMF`, `Matrix.randomPermNormBlockSketchPMF`,
  `Matrix.isSketchLaw_fixedBlockSketchPMF`, `Matrix.isSketchLaw_fixedUniformBlockSketchPMF`,
  `Matrix.isSketchLaw_fixedNormBlockSketchPMF`,
  `Matrix.isSketchLaw_randomPermUniformBlockSketchPMF`,
  `Matrix.isSketchLaw_randomPermNormBlockSketchPMF`.

## References

* Nicolás A. Barnafi, Massimiliano Lupo Pasini, *Two-Level Sketching Alternating Anderson
  acceleration for Complex Physics Applications*, arXiv:2505.08587 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Coordinate column-selection matrices, row submatrices, and block projectors -/

section ColSelectAndBlockProj

/-- Coordinate column-selection matrix $I_{:,\mathcal{I}} \in M_{m \times \ell}(\mathbb{R})$
associated to `ι : ℓ ↪ m`, with entry `1` at `(ι j, j)` and `0` elsewhere. -/
def colSelectMatrix (m : Type*) [DecidableEq m] {ℓ : Type*} (ι : ℓ ↪ m) : Matrix m ℓ ℝ :=
  Matrix.of fun i j ↦ if i = ι j then 1 else 0

/-- Definitional expansion of `Matrix.colSelectMatrix`. -/
theorem colSelectMatrix_def (m : Type*) [DecidableEq m] {ℓ : Type*} (ι : ℓ ↪ m) :
    colSelectMatrix m ι = Matrix.of fun i j ↦ if i = ι j then 1 else 0 := by rfl

/-- Entrywise formula for `Matrix.colSelectMatrix m ι`. -/
@[simp, grind =]
theorem colSelectMatrix_apply (m : Type*) [DecidableEq m] {ℓ : Type*} (ι : ℓ ↪ m) (i : m)
    (j : ℓ) : colSelectMatrix m ι i j = if i = ι j then 1 else 0 := by rfl

/-- Columns of `Matrix.colSelectMatrix m ι` are orthonormal: `I_{:,I}ᵀ * I_{:,I} = 1`. -/
@[simp high, grind =]
theorem transpose_colSelectMatrix_mul_self {m ℓ : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq ℓ] (ι : ℓ ↪ m) : (colSelectMatrix m ι)ᵀ * colSelectMatrix m ι = 1 := by
  ext j₁ j₂; rcases eq_or_ne j₁ j₂ with rfl | h; · simp [Matrix.mul_apply]
  · rw [Matrix.one_apply_ne h, Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i (ι j₁) with rfl | hi <;> simp [*, ι.injective.ne h]

/-- `Matrix.colSelectMatrix m ι` induces a Euclidean isometry on `EuclideanSpace ℝ ℓ`. -/
theorem norm_colSelectMatrix_toEuclideanLin {m ℓ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ℓ] [DecidableEq ℓ] (ι : ℓ ↪ m) (u : EuclideanSpace ℝ ℓ) :
    ‖(colSelectMatrix m ι).toEuclideanLin u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hgram : (colSelectMatrix m ι)ᴴ * (1 : Matrix m m ℝ) * colSelectMatrix m ι = 1 := by
    simp [conjTranspose_eq_transpose_of_trivial]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hgram] using
    (colSelectMatrix m ι).inner_toEuclideanLin_toEuclideanLin 1 u

/-- Squared Euclidean norm of `(colSelectMatrix m ι)ᵀ` applied to `x : EuclideanSpace ℝ m`. -/
theorem norm_transpose_colSelectMatrix_toEuclideanLin_sq {m ℓ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ℓ] (ι : ℓ ↪ m) (x : EuclideanSpace ℝ m) :
    ‖(colSelectMatrix m ι)ᵀ.toEuclideanLin x‖ ^ 2 = ∑ j : ℓ, (x (ι j)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((colSelectMatrix m ι)ᵀ.toEuclideanLin x) j = x (ι j) := by
    simp [toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [hj, Real.norm_eq_abs, sq_abs]

/-- `ι ↦ colSelectMatrix m ι` is unconditionally injective on embeddings `ℓ ↪ m`. -/
theorem colSelectMatrix_injective (m ℓ : Type*) [DecidableEq m] :
    Function.Injective (colSelectMatrix m : (ℓ ↪ m) → Matrix m ℓ ℝ) := fun ι₁ ι₂ h ↦ by
  ext j; by_contra hne; simpa [hne] using congr_fun (congr_fun h (ι₁ j)) j

/-- Two embeddings yield the same `Matrix.colSelectMatrix` if and only if they are equal. -/
@[simp] theorem colSelectMatrix_inj {m ℓ : Type*} [DecidableEq m] {ι₁ ι₂ : ℓ ↪ m} :
    colSelectMatrix m ι₁ = colSelectMatrix m ι₂ ↔ ι₁ = ι₂ := (colSelectMatrix_injective m ℓ).eq_iff

/-- Equal column-selection matrices arise from embeddings with identical ranges. -/
theorem range_eq_of_colSelectMatrix_eq {m ℓ : Type*} [DecidableEq m] {ι₁ ι₂ : ℓ ↪ m}
    (h : colSelectMatrix m ι₁ = colSelectMatrix m ι₂) : Set.range ι₁ = Set.range ι₂ := by
  rw [colSelectMatrix_inj.mp h]

private lemma le_of_strictMono_range_subset {m ℓ : Type*} [LinearOrder m] [LinearOrder ℓ]
    [Finite ℓ] {ι₁ ι₂ : ℓ → m} (h₁ : StrictMono ι₁) (h₂ : StrictMono ι₂)
    (hrng : Set.range ι₁ ⊆ Set.range ι₂) (j : ℓ) : ι₂ j ≤ ι₁ j := by
  cases nonempty_fintype ℓ
  by_contra! hlt
  let S := Finset.univ.filter fun x : ℓ ↦ ι₁ x < ι₂ x
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
  have hj₀ : ι₁ (S.min' hS) < ι₂ (S.min' hS) := (Finset.mem_filter.mp (S.min'_mem hS)).2
  obtain ⟨k, hk⟩ := hrng ⟨S.min' hS, rfl⟩
  have hkj : k < S.min' hS := h₂.lt_iff_lt.mp (hk.symm ▸ hj₀)
  have hle : ι₂ k ≤ ι₁ k := le_of_not_gt fun hgt ↦
    not_lt_of_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)) hkj
  exact lt_irrefl _ ((hk ▸ hle).trans_lt (h₁ hkj))

/-- Strictly monotone embeddings from a finite linear order into a linear order have equal
column-selection matrices iff they have equal ranges. -/
theorem colSelectMatrix_inj_of_strictMono {m ℓ : Type*} [LinearOrder m] [LinearOrder ℓ]
    [Finite ℓ] {ι₁ ι₂ : ℓ ↪ m} (h₁ : StrictMono ι₁) (h₂ : StrictMono ι₂) :
    colSelectMatrix m ι₁ = colSelectMatrix m ι₂ ↔ Set.range ι₁ = Set.range ι₂ := by
  refine ⟨range_eq_of_colSelectMatrix_eq, fun hrng ↦ colSelectMatrix_inj.mpr ?_⟩
  ext j; exact le_antisymm (le_of_strictMono_range_subset h₂ h₁ hrng.symm.subset j)
    (le_of_strictMono_range_subset h₁ h₂ hrng.subset j)

/-- Row submatrix $A_{\mathcal{I},:} \in M_{\ell \times n}(\mathbb{R})$ extracted along `ι`. -/
def rowSubmatrix {m n ℓ : Type*} (A : Matrix m n ℝ) (ι : ℓ ↪ m) : Matrix ℓ n ℝ := A.submatrix ι id

/-- Definitional expansion of `Matrix.rowSubmatrix`. -/
theorem rowSubmatrix_def {m n ℓ : Type*} (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    A.rowSubmatrix ι = A.submatrix ι id := by rfl

/-- Entrywise formula for `Matrix.rowSubmatrix`. -/
@[simp, grind =]
theorem rowSubmatrix_apply {m n ℓ : Type*} (A : Matrix m n ℝ) (ι : ℓ ↪ m) (j : ℓ) (k : n) :
    A.rowSubmatrix ι j k = A (ι j) k := by rfl

/-- Left-multiplying `A` by `(colSelectMatrix m ι)ᵀ` extracts `A.rowSubmatrix ι`. -/
@[simp, grind =] theorem transpose_colSelectMatrix_mul {m n ℓ : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (ι : ℓ ↪ m) : (colSelectMatrix m ι)ᵀ * A = A.rowSubmatrix ι := by
  ext j k; simp [Matrix.mul_apply]

/-- Right-multiplying `Aᵀ` by `colSelectMatrix m ι` yields `(A.rowSubmatrix ι)ᵀ`. -/
@[simp, grind =] theorem mul_colSelectMatrix_transpose {m n ℓ : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (ι : ℓ ↪ m) : Aᵀ * colSelectMatrix m ι = (A.rowSubmatrix ι)ᵀ := by
  ext k j; simp [Matrix.mul_apply]

/-- The Euclidean operator norm of `Aᵀ * colSelectMatrix m ι` equals `‖A.rowSubmatrix ι‖`. -/
theorem norm_transpose_mul_colSelectMatrix {m n ℓ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ℓ] [DecidableEq ℓ] (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    ‖Aᵀ * colSelectMatrix m ι‖ = ‖A.rowSubmatrix ι‖ := by
  rw [mul_colSelectMatrix_transpose, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose]

private lemma injective_transpose_toEuclideanLin_iff_linearIndependent {n ℓ : Type*}
    [Fintype ℓ] [DecidableEq ℓ] (B : Matrix ℓ n ℝ) :
    Function.Injective Bᵀ.toEuclideanLin ↔ LinearIndependent ℝ (fun j : ℓ ↦ B j) := by
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  refine ⟨fun hinj g hg j ↦ ?_, fun hli u hu ↦ ?_⟩
  · have hu0 : Bᵀ.toEuclideanLin (WithLp.toLp 2 g) = 0 :=
      WithLp.ofLp_injective 2 <| funext fun k ↦ by
        simpa [toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hg k
    exact congr_fun (congr_arg WithLp.ofLp (hinj _ hu0)) j
  · refine WithLp.ofLp_injective 2 <| funext fun j ↦ hli u.ofLp (funext fun k ↦ ?_) j
    simpa [toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm] using
      congr_fun (congr_arg WithLp.ofLp hu) k

private lemma injective_transpose_toEuclideanLin_iff_rank {n ℓ : Type*} [Finite n] [Fintype ℓ]
    [DecidableEq ℓ] (B : Matrix ℓ n ℝ) :
    Function.Injective Bᵀ.toEuclideanLin ↔ B.rank = Fintype.card ℓ := by
  rw [← B.rank_transpose, Bᵀ.rank_eq_finrank_range_toEuclideanLin, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker Bᵀ.toEuclideanLin
  rw [finrank_euclideanSpace] at hrn; omega

/-- `(Aᵀ * colSelectMatrix m ι).toEuclideanLin` is injective iff `j ↦ A (ι j)` is independent. -/
theorem injective_transpose_mul_colSelectMatrix_iff_linearIndependent {m n ℓ : Type*}
    [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    Function.Injective (Aᵀ * colSelectMatrix m ι).toEuclideanLin ↔
      LinearIndependent ℝ (fun j : ℓ ↦ A (ι j)) := by
  rw [mul_colSelectMatrix_transpose]
  exact injective_transpose_toEuclideanLin_iff_linearIndependent _

/-- `Aᵀ * colSelectMatrix m ι` is Euclidean-injective iff `(A.rowSubmatrix ι).rank = |ℓ|`. -/
theorem injective_transpose_mul_colSelectMatrix_iff_rank {m n ℓ : Type*}
    [Fintype m] [DecidableEq m] [Finite n] [Fintype ℓ] [DecidableEq ℓ]
    (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    Function.Injective (Aᵀ * colSelectMatrix m ι).toEuclideanLin ↔
      (A.rowSubmatrix ι).rank = Fintype.card ℓ := by
  rw [mul_colSelectMatrix_transpose]; exact injective_transpose_toEuclideanLin_iff_rank _

/-- `(A.rowSubmatrix ι).rank = Fintype.card ℓ` iff `j ↦ A (ι j)` is `ℝ`-linearly independent. -/
theorem rank_rowSubmatrix_eq_card_iff_linearIndependent {m n ℓ : Type*} [Finite n] [Fintype ℓ]
    (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    (A.rowSubmatrix ι).rank = Fintype.card ℓ ↔ LinearIndependent ℝ (fun j : ℓ ↦ A (ι j)) := by
  classical
  rw [← injective_transpose_toEuclideanLin_iff_rank,
    injective_transpose_toEuclideanLin_iff_linearIndependent]; rfl

private lemma opNorm_rowSubmatrix_sq_pos_of_linearIndependent {m n ℓ : Type*} [Fintype n]
    [DecidableEq n] [Fintype ℓ] [Nonempty ℓ] {A : Matrix m n ℝ} {ι : ℓ ↪ m}
    (hli : LinearIndependent ℝ (fun j ↦ A (ι j))) : 0 < ‖A.rowSubmatrix ι‖ ^ 2 := by
  obtain ⟨j₀⟩ := ‹Nonempty ℓ›
  exact pow_pos (norm_pos_iff.mpr fun h0 : A.rowSubmatrix ι = 0 ↦
    hli.ne_zero j₀ (funext fun k ↦ congr_fun (congr_fun h0 j₀) k)) 2

/-- Diagonal coordinate block projector $P_s \in M_{m \times m}(\mathbb{R})$ onto `s : Finset m`. -/
def rowBlockProj (m : Type*) [DecidableEq m] (s : Finset m) : Matrix m m ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ s then (1 : ℝ) else 0

/-- Definitional expansion of `Matrix.rowBlockProj`. -/
theorem rowBlockProj_def (m : Type*) [DecidableEq m] (s : Finset m) :
    rowBlockProj m s = Matrix.diagonal fun i ↦ if i ∈ s then (1 : ℝ) else 0 := by rfl

/-- Entrywise formula for `Matrix.rowBlockProj m s`. -/
@[simp, grind =] theorem rowBlockProj_apply (m : Type*) [DecidableEq m] (s : Finset m) (i j : m) :
    rowBlockProj m s i j = if i = j then (if i ∈ s then 1 else 0) else 0 := by
  rw [rowBlockProj_def, Matrix.diagonal_apply]

/-- The transpose of `Matrix.rowBlockProj m s` equals `Matrix.rowBlockProj m s`. -/
@[simp, grind =] theorem transpose_rowBlockProj (m : Type*) [DecidableEq m] (s : Finset m) :
    (rowBlockProj m s)ᵀ = rowBlockProj m s := by rw [rowBlockProj_def, Matrix.diagonal_transpose]

/-- `Matrix.rowBlockProj m s` is symmetric. -/
theorem isSymm_rowBlockProj (m : Type*) [DecidableEq m] (s : Finset m) :
    (rowBlockProj m s).IsSymm := transpose_rowBlockProj m s

/-- `Matrix.rowBlockProj m s` is idempotent (`P_s * P_s = P_s`). -/
@[simp, grind =]
theorem rowBlockProj_mul_self {m : Type*} [Fintype m] [DecidableEq m] (s : Finset m) :
    rowBlockProj m s * rowBlockProj m s = rowBlockProj m s := by
  rw [rowBlockProj_def, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring

/-- `Matrix.rowBlockProj m s` is positive semidefinite. -/
theorem posSemidef_rowBlockProj {m : Type*} [DecidableEq m] (s : Finset m) :
    (rowBlockProj m s).PosSemidef := by
  rw [rowBlockProj_def]; refine PosSemidef.diagonal fun i ↦ ?_
  change 0 ≤ if i ∈ s then (1 : ℝ) else 0; split_ifs <;> norm_num

/-- `colSelectMatrix m ι * (colSelectMatrix m ι)ᵀ` equals `rowBlockProj m (Finset.univ.map ι)`. -/
@[simp, grind =]
theorem colSelectMatrix_mul_transpose {m ℓ : Type*} [DecidableEq m] [Fintype ℓ] (ι : ℓ ↪ m) :
    colSelectMatrix m ι * (colSelectMatrix m ι)ᵀ = rowBlockProj m (Finset.univ.map ι) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colSelectMatrix_apply, rowBlockProj_apply,
    Finset.mem_map, Finset.mem_univ, true_and]; rcases eq_or_ne i₁ i₂ with rfl | h
  · simp only [↓reduceIte]; by_cases hmem : ∃ j : ℓ, ι j = i₁
    · simp only [hmem, ↓reduceIte]; obtain ⟨j₀, rfl⟩ := hmem
      refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (by simp)).trans (by simp)
      have hne : ι j₀ ≠ ι j := fun heq ↦ hj (ι.injective heq).symm; simp [hne]
    · simp only [hmem, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i₁ ≠ ι j := fun heq ↦ hmem ⟨j, heq.symm⟩; simp [hne]
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne i₁ (ι j) with rfl | h₁
    · have h₂ : i₂ ≠ ι j := fun h₂ ↦ h h₂.symm; simp [h₂]
    · simp [h₁]

/-- Squared Euclidean norm of `rowBlockProj m s` applied to `x : EuclideanSpace ℝ m`. -/
theorem norm_rowBlockProj_toEuclideanLin_sq {m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset m) (x : EuclideanSpace ℝ m) :
    ‖(rowBlockProj m s).toEuclideanLin x‖ ^ 2 = ∑ i ∈ s, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : m) : ‖((rowBlockProj m s).toEuclideanLin x) i‖ ^ 2 =
      if i ∈ s then (x i) ^ 2 else 0 := by
    have hi : ((rowBlockProj m s).toEuclideanLin x) i = if i ∈ s then x i else 0 := by
      simp [rowBlockProj_def, toEuclideanLin, Matrix.mulVec_diagonal]
    rw [hi]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, ← Finset.sum_filter]; congr 1; ext i; simp

/-- Summing `rowBlockProj` over an exact partition of `m` recovers `1`. -/
theorem sum_rowBlockProj_of_existsUnique {m T : Type*} [DecidableEq m] [Fintype T]
    {blocks : T → Finset m} (hpart : ∀ i : m, ∃! r : T, i ∈ blocks r) :
    ∑ r : T, rowBlockProj m (blocks r) = 1 := by
  ext i j; simp only [Matrix.sum_apply, rowBlockProj_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]; obtain ⟨r₀, hr₀, huniq⟩ := hpart i
    refine (Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (by simp)).trans (by simp [hr₀])
    have hni : i ∉ blocks r := fun hmem ↦ hr (huniq r hmem); simp [hni]
  · simp [hij]

/-- **Positive definiteness of covering block-projector sums**: strictly positively weighted
covering sums `∑ r, p r • rowBlockProj m (blocks r)` are positive definite. -/
theorem posDef_sum_smul_rowBlockProj {m T : Type*} [DecidableEq m] [Fintype T]
    (blocks : T → Finset m) (p : T → ℝ) (hp : ∀ r : T, 0 < p r)
    (hcov : ∀ i : m, ∃ r : T, i ∈ blocks r) :
    (∑ r : T, p r • rowBlockProj m (blocks r)).PosDef := by
  have hdiag : ∑ r : T, p r • rowBlockProj m (blocks r) =
      Matrix.diagonal (fun i : m ↦ ∑ r : T, if i ∈ blocks r then p r else 0) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, rowBlockProj_apply, smul_eq_mul,
      Matrix.diagonal_apply]; rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
    · simp [hij]
  rw [hdiag]; refine PosDef.diagonal fun i ↦ ?_; obtain ⟨r₀, hr₀⟩ := hcov i
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, by simp [hr₀, hp r₀]⟩
  split_ifs; exacts [(hp r).le, le_rfl]

/-- **Positive definiteness of covering column-selection outer products**: if `ι r : ℓ r ↪ m`
jointly cover `m` and `0 < p r`, then `∑ r, p r • (I_{:,I_r} * I_{:,I_r}ᵀ)` is positive definite. -/
theorem posDef_sum_smul_colSelectMatrix_mul_transpose {m T : Type*} [DecidableEq m]
    [Fintype T] {ℓ : T → Type*} [∀ r, Fintype (ℓ r)] (ι : ∀ r : T, ℓ r ↪ m) (p : T → ℝ)
    (hp : ∀ r : T, 0 < p r) (hcov : ∀ i : m, ∃ (r : T) (j : ℓ r), ι r j = i) :
    (∑ r : T, p r • (colSelectMatrix m (ι r) * (colSelectMatrix m (ι r))ᵀ)).PosDef := by
  simp_rw [colSelectMatrix_mul_transpose]
  refine posDef_sum_smul_rowBlockProj (fun r ↦ Finset.univ.map (ι r)) p hp fun i ↦ ?_
  obtain ⟨r, j, hj⟩ := hcov i; exact ⟨r, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩⟩

end ColSelectAndBlockProj

/-! ### Permuted contiguous row-block partitions of `Fin m` and spectral-norm block weights -/

section ContiguousRowBlocks

/-- Number of contiguous row blocks $\lceil m / \ell \rceil = (m + \ell - 1) / \ell$. -/
def rowBlockCount (m ℓ : ℕ) : ℕ := (m + ℓ - 1) / ℓ

/-- Definitional expansion of `Matrix.rowBlockCount`. -/
theorem rowBlockCount_def (m ℓ : ℕ) : rowBlockCount m ℓ = (m + ℓ - 1) / ℓ := by rfl

/-- For `1 ≤ ℓ ≤ m`, `0 < rowBlockCount m ℓ`. -/
theorem rowBlockCount_pos {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m) : 0 < rowBlockCount m ℓ :=
  Nat.div_pos (by omega) (by omega)

/-- When `m = t * ℓ` with `0 < ℓ`, `rowBlockCount (t * ℓ) ℓ = t`. -/
@[simp, grind =]
theorem rowBlockCount_mul_right (t : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) : rowBlockCount (t * ℓ) ℓ = t := by
  rw [rowBlockCount_def]; have heq : t * ℓ + ℓ - 1 = (ℓ - 1) + ℓ * t := by rw [mul_comm t ℓ]; omega
  rw [heq, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt (by omega), zero_add]

/-- The `r`-th `ϖ`-permuted contiguous row block
$\mathcal{I}_{\varpi, r} = \varpi(\{k \in \mathrm{Fin}\,m : r\ell \le k < (r + 1)\ell\})$. -/
def permRowBlockSet {m : ℕ} (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ)
    (r : Fin (rowBlockCount m ℓ)) : Finset (Fin m) :=
  (Finset.univ.filter fun k : Fin m ↦ r.val * ℓ ≤ k.val ∧ k.val < (r.val + 1) * ℓ).map
    ϖ.toEmbedding

/-- Definitional expansion of `Matrix.permRowBlockSet`. -/
theorem permRowBlockSet_def {m : ℕ} (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ)
    (r : Fin (rowBlockCount m ℓ)) : permRowBlockSet ϖ ℓ r =
      (Finset.univ.filter fun k : Fin m ↦ r.val * ℓ ≤ k.val ∧ k.val < (r.val + 1) * ℓ).map
        ϖ.toEmbedding := by rfl

/-- Membership characterization for `Matrix.permRowBlockSet ϖ ℓ r`. -/
@[simp, grind =] theorem mem_permRowBlockSet_iff {m : ℕ} (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ)
    (r : Fin (rowBlockCount m ℓ)) (i : Fin m) : i ∈ permRowBlockSet ϖ ℓ r ↔
      r.val * ℓ ≤ (ϖ.symm i).val ∧ (ϖ.symm i).val < (r.val + 1) * ℓ := by
  rw [permRowBlockSet_def, Finset.mem_map]; refine ⟨?_, fun h ↦ ⟨ϖ.symm i, by simp [h], by simp⟩⟩
  rintro ⟨k, hk, rfl⟩; simpa using hk

/-- Exact cardinality of `permRowBlockSet ϖ ℓ r`: `min ((r + 1) * ℓ) m - r * ℓ`. -/
theorem card_permRowBlockSet {m : ℕ} (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ)
    (r : Fin (rowBlockCount m ℓ)) :
    (permRowBlockSet ϖ ℓ r).card = min ((r.val + 1) * ℓ) m - r.val * ℓ := by
  rw [permRowBlockSet_def, Finset.card_map, ← Nat.card_Ico]
  refine Finset.card_bij (fun (k : Fin m) _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr ⟨hk.1, lt_min hk.2 k.isLt⟩
  · intro x hx; rw [Finset.mem_Ico] at hx
    exact ⟨⟨x, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩,
      by simp [hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)], rfl⟩

/-- Every block `permRowBlockSet ϖ ℓ r` has cardinality at least `1` when `1 ≤ ℓ`. -/
theorem card_permRowBlockSet_pos {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ)
    (r : Fin (rowBlockCount m ℓ)) : 1 ≤ (permRowBlockSet ϖ ℓ r).card := by
  rw [card_permRowBlockSet]; have hmul : r.val * ℓ + ℓ ≤ m + ℓ - 1 := by
    simpa [add_one_mul] using (Nat.le_div_iff_mul_le hℓ).mp (Nat.succ_le_of_lt r.isLt)
  have := add_one_mul r.val ℓ; omega

/-- Every block `permRowBlockSet ϖ ℓ r` is nonempty when `1 ≤ ℓ`. -/
theorem nonempty_permRowBlockSet {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ)
    (r : Fin (rowBlockCount m ℓ)) : (permRowBlockSet ϖ ℓ r).Nonempty :=
  Finset.card_pos.mp (card_permRowBlockSet_pos ϖ hℓ r)

/-- Every block `permRowBlockSet ϖ ℓ r` has cardinality at most `ℓ`. -/
theorem card_permRowBlockSet_le {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m))
    (r : Fin (rowBlockCount m ℓ)) : (permRowBlockSet ϖ ℓ r).card ≤ ℓ := by
  rw [card_permRowBlockSet]
  have := (min_le_left ((r.val + 1) * ℓ) m).trans (by rw [add_one_mul]); omega

/-- Every non-final block (`r.val + 1 < rowBlockCount m ℓ`) has exact cardinality `ℓ`. -/
theorem card_permRowBlockSet_eq_of_lt {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m))
    {r : Fin (rowBlockCount m ℓ)} (hr : r.val + 1 < rowBlockCount m ℓ) :
    (permRowBlockSet ϖ ℓ r).card = ℓ := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by simp [rowBlockCount_def, h0] at hr
  have hm' : (r.val + 2) * ℓ ≤ m + ℓ - 1 :=
    (Nat.le_div_iff_mul_le hℓ).mp (by rw [← rowBlockCount_def]; omega)
  have hexp : (r.val + 2) * ℓ = (r.val + 1) * ℓ + ℓ := by ring
  rw [card_permRowBlockSet, min_eq_left (by omega), add_one_mul]; omega

/-- Distinct block indices produce disjoint row blocks. -/
theorem disjoint_permRowBlockSet {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m))
    {r₁ r₂ : Fin (rowBlockCount m ℓ)} (hne : r₁ ≠ r₂) :
    Disjoint (permRowBlockSet ϖ ℓ r₁) (permRowBlockSet ϖ ℓ r₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; rw [mem_permRowBlockSet_iff] at h₁ h₂
  rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
  · have hle : (r₁.val + 1) * ℓ ≤ r₂.val * ℓ := Nat.mul_le_mul_right ℓ hlt; omega
  · exact hne (Fin.ext heq)
  · have hle : (r₂.val + 1) * ℓ ≤ r₁.val * ℓ := Nat.mul_le_mul_right ℓ hgt; omega

/-- For `1 ≤ ℓ`, every row index `i : Fin m` belongs to a unique block `permRowBlockSet ϖ ℓ r`. -/
theorem existsUnique_mem_permRowBlockSet {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ)
    (i : Fin m) : ∃! r : Fin (rowBlockCount m ℓ), i ∈ permRowBlockSet ϖ ℓ r := by
  let k := (ϖ.symm i).val; have hk_lt : k < m := (ϖ.symm i).isLt
  have hmod : (k / ℓ) * ℓ + k % ℓ = k := by simpa [mul_comm] using Nat.div_add_mod k ℓ
  have hrem : k % ℓ < ℓ := Nat.mod_lt k hℓ; have hdiv_lt : k / ℓ < rowBlockCount m ℓ := by
    rw [rowBlockCount_def, Nat.lt_div_iff_mul_lt hℓ]; omega
  have hk_mem : i ∈ permRowBlockSet ϖ ℓ ⟨k / ℓ, hdiv_lt⟩ := by
    rw [mem_permRowBlockSet_iff]; change (k / ℓ) * ℓ ≤ k ∧ k < (k / ℓ + 1) * ℓ
    rw [add_one_mul]; omega
  refine ⟨⟨k / ℓ, hdiv_lt⟩, hk_mem, fun r hr ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (disjoint_permRowBlockSet ϖ hne) hr hk_mem

/-- Summing `rowBlockProj` across all `permRowBlockSet ϖ ℓ r` yields `1`. -/
theorem sum_rowBlockProj_permRowBlockSet {m ℓ : ℕ} (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ) :
    ∑ r : Fin (rowBlockCount m ℓ), rowBlockProj (Fin m) (permRowBlockSet ϖ ℓ r) = 1 :=
  sum_rowBlockProj_of_existsUnique (existsUnique_mem_permRowBlockSet ϖ hℓ)

/-- **Subset-extension row linear independence**: under `ℓ`-row linear independence (`ℓ ≤ m`), any
`s : Finset (Fin m)` with `s.card ≤ ℓ` has linearly independent rows along `s.orderEmbOfFin rfl`. -/
theorem linearIndependent_orderEmbOfFin_of_card_le {m ℓ : ℕ} {n : Type*}
    (A : Matrix (Fin m) n ℝ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j)))
    {s : Finset (Fin m)} (hs : s.card ≤ ℓ) :
    LinearIndependent ℝ (fun j : Fin s.card ↦ A (s.orderEmbOfFin rfl j)) := by
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hm)
  let e := t.orderIsoOfFin ht
  let ι : Fin ℓ ↪ Fin m := ⟨fun k ↦ (e k).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let f : Fin s.card → Fin ℓ := fun j ↦
    e.symm ⟨s.orderEmbOfFin rfl j, hst (Finset.orderEmbOfFin_mem s rfl j)⟩
  have hf : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv := congr_arg (Subtype.val : t → Fin m) (e.symm.injective h)
    exact (s.orderEmbOfFin rfl).injective hv
  have heq : (fun j : Fin s.card ↦ A (s.orderEmbOfFin rfl j)) = (fun k ↦ A (ι k)) ∘ f := by
    ext j k; change A (s.orderEmbOfFin rfl j) k = A (e (e.symm ⟨s.orderEmbOfFin rfl j, _⟩)).val k
    rw [e.apply_symm_apply]
  exact heq ▸ (hA ι).comp f hf

/-- Under `ℓ`-row linear independence (`ℓ ≤ m`), every `s` with `s.card ≤ ℓ` yields an injective
sketched transpose `(Aᵀ * colSelectMatrix (Fin m) (s.orderEmbOfFin rfl)).toEuclideanLin`. -/
theorem injective_transpose_mul_colSelectMatrix_orderEmbOfFin {m ℓ : ℕ} {n : Type*}
    (A : Matrix (Fin m) n ℝ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j)))
    {s : Finset (Fin m)} (hs : s.card ≤ ℓ) : Function.Injective
      (Aᵀ * colSelectMatrix (Fin m) (s.orderEmbOfFin rfl).toEmbedding).toEuclideanLin :=
  (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr
    (A.linearIndependent_orderEmbOfFin_of_card_le hm hA hs)

/-- Under `ℓ`-row linear independence (`ℓ ≤ m`), every nonempty `s` with `s.card ≤ ℓ` satisfies
`0 < ‖A.rowSubmatrix (s.orderEmbOfFin rfl)‖ ^ 2`. -/
theorem opNorm_rowSubmatrix_orderEmbOfFin_sq_pos {m ℓ : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix (Fin m) n ℝ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j)))
    {s : Finset (Fin m)} (hs_ne : s.Nonempty) (hs : s.card ≤ ℓ) :
    0 < ‖A.rowSubmatrix (s.orderEmbOfFin rfl).toEmbedding‖ ^ 2 :=
  have : Nonempty (Fin s.card) := ⟨⟨0, Finset.card_pos.mpr hs_ne⟩⟩
  opNorm_rowSubmatrix_sq_pos_of_linearIndependent
    (A.linearIndependent_orderEmbOfFin_of_card_le hm hA hs)

/-- Sum of squared spectral norms across the `ϖ`-permuted contiguous row-block partition of `A`. -/
noncomputable def permRowBlockNormSq {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ) : ℝ :=
  ∑ r : Fin (rowBlockCount m ℓ),
    ‖A.rowSubmatrix ((permRowBlockSet ϖ ℓ r).orderEmbOfFin rfl).toEmbedding‖ ^ 2

/-- Definitional expansion of `Matrix.permRowBlockNormSq`. -/
theorem permRowBlockNormSq_def {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ) : A.permRowBlockNormSq ϖ ℓ =
      ∑ r : Fin (rowBlockCount m ℓ),
        ‖A.rowSubmatrix ((permRowBlockSet ϖ ℓ r).orderEmbOfFin rfl).toEmbedding‖ ^ 2 := by rfl

/-- Spectral-norm-squared block weight `‖A_{I_{ϖ, r},:}‖ ^ 2 / A.permRowBlockNormSq ϖ ℓ`. -/
noncomputable def permRowBlockWeight {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ) (r : Fin (rowBlockCount m ℓ)) : ℝ :=
  ‖A.rowSubmatrix ((permRowBlockSet ϖ ℓ r).orderEmbOfFin rfl).toEmbedding‖ ^ 2 /
    A.permRowBlockNormSq ϖ ℓ

/-- Definitional expansion of `Matrix.permRowBlockWeight`. -/
theorem permRowBlockWeight_def {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (ℓ : ℕ) (r : Fin (rowBlockCount m ℓ)) :
    A.permRowBlockWeight ϖ ℓ r =
      ‖A.rowSubmatrix ((permRowBlockSet ϖ ℓ r).orderEmbOfFin rfl).toEmbedding‖ ^ 2 /
        A.permRowBlockNormSq ϖ ℓ := by rfl

/-- For `1 ≤ ℓ ≤ m` and `A` with `ℓ`-row linear independence, `0 < A.permRowBlockNormSq ϖ ℓ`. -/
theorem permRowBlockNormSq_pos {m ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    0 < A.permRowBlockNormSq ϖ ℓ := by
  let r₀ : Fin (rowBlockCount m ℓ) := ⟨0, rowBlockCount_pos hℓ hm⟩
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ r₀,
    A.opNorm_rowSubmatrix_orderEmbOfFin_sq_pos hm hA
      (nonempty_permRowBlockSet ϖ hℓ r₀) (card_permRowBlockSet_le ϖ r₀)⟩

/-- For `1 ≤ ℓ ≤ m` and `A` with `ℓ`-row linear independence, `0 < A.permRowBlockWeight ϖ ℓ r`. -/
theorem permRowBlockWeight_pos {m ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j)))
    (r : Fin (rowBlockCount m ℓ)) : 0 < A.permRowBlockWeight ϖ ℓ r :=
  div_pos (A.opNorm_rowSubmatrix_orderEmbOfFin_sq_pos hm hA
    (nonempty_permRowBlockSet ϖ hℓ r) (card_permRowBlockSet_le ϖ r))
    (A.permRowBlockNormSq_pos ϖ hℓ hm hA)

/-- Under `ℓ`-row linear independence (`1 ≤ ℓ ≤ m`), `∑ r, A.permRowBlockWeight ϖ ℓ r = 1`. -/
theorem sum_permRowBlockWeight {m ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    ∑ r : Fin (rowBlockCount m ℓ), A.permRowBlockWeight ϖ ℓ r = 1 := by
  simp_rw [permRowBlockWeight_def, ← Finset.sum_div, ← permRowBlockNormSq_def]
  exact div_self (A.permRowBlockNormSq_pos ϖ hℓ hm hA).ne'

/-- Weighting `rowBlockProj (Fin m) (permRowBlockSet ϖ ℓ r)` by `A.permRowBlockWeight ϖ ℓ r`
yields a positive-definite `m × m` matrix. -/
theorem posDef_sum_permRowBlockWeight_smul_rowBlockProj {m ℓ : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix (Fin m) n ℝ) (ϖ : Equiv.Perm (Fin m)) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    (∑ r : Fin (rowBlockCount m ℓ),
      A.permRowBlockWeight ϖ ℓ r • rowBlockProj (Fin m) (permRowBlockSet ϖ ℓ r)).PosDef :=
  posDef_sum_smul_rowBlockProj (permRowBlockSet ϖ ℓ) (A.permRowBlockWeight ϖ ℓ)
    (A.permRowBlockWeight_pos ϖ hℓ hm hA)
    (fun i ↦ (existsUnique_mem_permRowBlockSet ϖ hℓ i).exists)

private lemma posDef_sum_fintype {m α : Type*} [Fintype α] [Nonempty α]
    {M : α → Matrix m m ℝ} (hM : ∀ a : α, (M a).PosDef) : (∑ a : α, M a).PosDef :=
  Finset.sum_induction_nonempty M Matrix.PosDef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Finset.univ_nonempty fun a _ ↦ hM a

/-- Uniformly averaging `A.permRowBlockWeight ϖ ℓ r • rowBlockProj` over `Equiv.Perm (Fin m)`
yields a positive-definite `m × m` matrix. -/
theorem posDef_avg_permRowBlockWeight_smul_rowBlockProj {m ℓ : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix (Fin m) n ℝ) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
      ∑ ϖ : Equiv.Perm (Fin m), ∑ r : Fin (rowBlockCount m ℓ),
        A.permRowBlockWeight ϖ ℓ r • rowBlockProj (Fin m) (permRowBlockSet ϖ ℓ r)).PosDef :=
  (posDef_sum_fintype fun ϖ ↦ A.posDef_sum_permRowBlockWeight_smul_rowBlockProj ϖ hℓ hm hA).smul
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

end ContiguousRowBlocks

/-! ### Canonical `PMF` sketch ensembles and `IsSketchLaw` instances -/

section PMFFinitePushforward

private lemma sum_bind_toReal_smul {α β M : Type*} [Fintype α] [AddCommMonoid M] [Module ℝ M]
    (p : PMF α) (k : α → PMF β) (hk : ∀ a, (k a).support.Finite)
    (hfin : (p.bind k).support.Finite) (F : β → M) :
    ∑ b ∈ hfin.toFinset, ((p.bind k) b).toReal • F b =
      ∑ a : α, (p a).toReal • ∑ b ∈ (hk a).toFinset, (k a b).toReal • F b := by
  have hb_eq (b : β) : ((p.bind k) b).toReal • F b =
      ∑ a : α, (p a).toReal • ((k a b).toReal • F b) := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((k a).apply_ne_top b)), Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_smul]
  simp_rw [hb_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.smul_sum]; by_cases ha : p a = 0; · simp [ha]
  · congr 1; refine (Finset.sum_subset (fun b hb ↦ ?_) (fun b _ hb ↦ ?_)).symm
    · exact hfin.mem_toFinset.mpr ((PMF.mem_support_bind_iff _ _ _).mpr
        ⟨a, (PMF.mem_support_iff p a).mpr ha, (hk a).mem_toFinset.mp hb⟩)
    · simp [(PMF.apply_eq_zero_iff (k a) b).mpr fun hmem ↦ hb ((hk a).mem_toFinset.mpr hmem)]

private lemma sum_map_toReal_smul {α β M : Type*} [Fintype α] [AddCommMonoid M] [Module ℝ M]
    (p : PMF α) (g : α → β) (hfin : (p.map g).support.Finite) (F : β → M) :
    ∑ b ∈ hfin.toFinset, ((p.map g) b).toReal • F b = ∑ a : α, (p a).toReal • F (g a) := by
  refine (sum_bind_toReal_smul p (fun a ↦ PMF.pure (g a)) (fun _ ↦ by simp) hfin F).trans (by simp)

private lemma sum_ofReal_div_eq_one {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {s : ℝ} (hs : ∑ a, w a = s) (hpos : 0 < s) : ∑ a : α, ENNReal.ofReal (w a / s) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (hw a) hpos.le, ← Finset.sum_div, hs,
    div_self hpos.ne', ENNReal.ofReal_one]

private lemma sum_const_card_inv (α : Type*) [Fintype α] [Nonempty α] :
    ∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
  simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)]

private lemma support_finite_map {α β : Type*} [Finite α] (p : PMF α) (g : α → β) :
    (p.map g).support.Finite := by rw [PMF.support_map]; exact p.support.toFinite.image g

private lemma support_finite_bind {α β : Type*} [Finite α] (p : PMF α) (k : α → PMF β)
    (hk : ∀ a, (k a).support.Finite) : (p.bind k).support.Finite := by
  rw [PMF.support_bind]; exact Set.Finite.biUnion p.support.toFinite fun a _ ↦ hk a

private lemma toReal_pos_of_support_univ {α : Type*} {p : PMF α} (hp : p.support = Set.univ)
    (a : α) : 0 < (p a).toReal :=
  ENNReal.toReal_pos ((PMF.mem_support_iff p a).mp (by simp [hp])) (p.apply_ne_top a)

private lemma linearIndependent_fin_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : Fin 1 → V} (hv : v 0 ≠ 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]; intro g hg j; fin_cases j
  exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hg)).resolve_right hv

end PMFFinitePushforward

/-! #### Single-row Kaczmarz ensembles (`ℓ = Fin 1`) -/

section SingleRowKaczmarz

/-- Canonical embedding `Fin 1 ↪ m` selecting a single row index `i : m`. -/
def singleRowEmbed {m : Type*} (i : m) : Fin 1 ↪ m :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Definitional expansion of `Matrix.singleRowEmbed`. -/
theorem singleRowEmbed_def {m : Type*} (i : m) :
    singleRowEmbed i = ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩ := by rfl

/-- Evaluation of `Matrix.singleRowEmbed i` at any index in `Fin 1`. -/
@[simp, grind =]
theorem singleRowEmbed_apply {m : Type*} (i : m) (j : Fin 1) : singleRowEmbed i j = i := by rfl

/-- The image finset of `Matrix.singleRowEmbed i` is the singleton `{i}`. -/
@[grind =] theorem map_univ_singleRowEmbed {m : Type*} (i : m) :
    Finset.univ.map (singleRowEmbed i) = {i} := by ext x; simp [eq_comm]

/-- Weighted single-row Kaczmarz `PMF` pushing `p : PMF m` forward to `e_i ∈ M_{m × 1}(ℝ)`. -/
noncomputable def weightedRowSketchPMF {m : Type*} [DecidableEq m] (p : PMF m) :
    PMF (Matrix m (Fin 1) ℝ) := p.map fun i ↦ colSelectMatrix m (singleRowEmbed i)

/-- Definitional expansion of `Matrix.weightedRowSketchPMF`. -/
theorem weightedRowSketchPMF_def {m : Type*} [DecidableEq m] (p : PMF m) :
    weightedRowSketchPMF p = p.map fun i ↦ colSelectMatrix m (singleRowEmbed i) := by rfl

/-- Support of `Matrix.weightedRowSketchPMF p` as the image of `p.support` under row selection. -/
@[simp] theorem support_weightedRowSketchPMF {m : Type*} [DecidableEq m] (p : PMF m) :
    (weightedRowSketchPMF p).support =
      (fun i ↦ colSelectMatrix m (singleRowEmbed i)) '' p.support :=
  by rw [weightedRowSketchPMF_def, PMF.support_map]

/-- On a finite row index set `m`, `weightedRowSketchPMF p` has finite support. -/
theorem support_finite_weightedRowSketchPMF {m : Type*} [Finite m] [DecidableEq m] (p : PMF m) :
    (weightedRowSketchPMF p).support.Finite := support_finite_map p _

/-- Second-moment projector sum for `weightedRowSketchPMF p`. -/
theorem sum_weightedRowSketchPMF_proj {m : Type*} [Finite m] [DecidableEq m] (p : PMF m)
    (hfin : (weightedRowSketchPMF p).support.Finite := support_finite_weightedRowSketchPMF p) :
    ∑ S ∈ hfin.toFinset, (weightedRowSketchPMF p S).toReal • (S * Sᵀ) =
      Matrix.diagonal fun i ↦ (p i).toReal := by
  cases nonempty_fintype m
  refine (sum_map_toReal_smul p _ hfin (fun S ↦ S * Sᵀ)).trans ?_
  simp_rw [colSelectMatrix_mul_transpose, map_univ_singleRowEmbed]; ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, rowBlockProj_apply, Finset.mem_singleton,
    smul_eq_mul, Matrix.diagonal_apply]; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- **Admissibility of weighted single-row Kaczmarz laws**: if `p.support = Set.univ` and every row
of `A` is nonzero, then `A.IsSketchLaw (weightedRowSketchPMF p)`. -/
theorem isSketchLaw_weightedRowSketchPMF {m n : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {p : PMF m} (hp : p.support = Set.univ) (hA : ∀ i : m, A i ≠ 0) :
    A.IsSketchLaw (weightedRowSketchPMF p) := by
  refine ⟨support_finite_weightedRowSketchPMF p, ?_, ?_⟩
  · intro S hS; obtain ⟨i, -, rfl⟩ := support_weightedRowSketchPMF p ▸ hS
    exact (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr
      (linearIndependent_fin_one (hA i))
  · rw [sum_weightedRowSketchPMF_proj p]; exact PosDef.diagonal (toReal_pos_of_support_univ hp)

/-- Every full-support weighted single-row Kaczmarz law has inner Rayleigh constant `Λ_min = 1`. -/
theorem sketchRayleighMin_weightedRowSketchPMF {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : Matrix m n ℝ} {p : PMF m} (hp : p.support = Set.univ)
    (hA : ∀ i : m, A i ≠ 0) : A.sketchRayleighMin (weightedRowSketchPMF p) = 1 :=
  (isSketchLaw_weightedRowSketchPMF hp hA).sketchRayleighMin_eq_one_of_card_eq_one (by simp)

/-- Uniform single-row Kaczmarz `PMF` assigning mass `(|m|)⁻¹` to each coordinate column `e_i`. -/
noncomputable def uniformRowSketchPMF (m : Type*) [Fintype m] [Nonempty m] [DecidableEq m] :
    PMF (Matrix m (Fin 1) ℝ) :=
  weightedRowSketchPMF <|
    PMF.ofFintype (fun _ ↦ (Fintype.card m : ℝ≥0∞)⁻¹) (by exact sum_const_card_inv m)

/-- Definitional expansion of `Matrix.uniformRowSketchPMF`. -/
theorem uniformRowSketchPMF_def (m : Type*) [Fintype m] [Nonempty m] [DecidableEq m] :
    uniformRowSketchPMF m = weightedRowSketchPMF
      (PMF.ofFintype (fun _ ↦ (Fintype.card m : ℝ≥0∞)⁻¹)
        (by exact sum_const_card_inv m)) := by rfl

/-- `uniformRowSketchPMF m` has finite support. -/
theorem support_finite_uniformRowSketchPMF (m : Type*) [Fintype m] [Nonempty m] [DecidableEq m] :
    (uniformRowSketchPMF m).support.Finite := support_finite_weightedRowSketchPMF _

/-- `Matrix.uniformRowSketchPMF m` assigns mass `(Fintype.card m : ℝ≥0∞)⁻¹` to each row selector.
-/
@[simp, grind =]
theorem uniformRowSketchPMF_colSelectMatrix {m : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
    (i : m) :
    uniformRowSketchPMF m (colSelectMatrix m (singleRowEmbed i)) = (Fintype.card m : ℝ≥0∞)⁻¹ := by
  rw [uniformRowSketchPMF_def, weightedRowSketchPMF_def, PMF.map_apply, tsum_fintype]
  refine (Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (by simp)).trans (by simp)
  have hne : colSelectMatrix m (singleRowEmbed i) ≠ colSelectMatrix m (singleRowEmbed i') :=
    fun h ↦ hi' (congr_arg (fun f : Fin 1 ↪ m ↦ f 0) (colSelectMatrix_inj.mp h)).symm
  simp [hne]

/-- Second-moment projector identity for uniform single-row Kaczmarz sampling. -/
theorem sum_uniformRowSketchPMF_proj (m : Type*) [Fintype m] [Nonempty m] [DecidableEq m]
    (hfin : (uniformRowSketchPMF m).support.Finite := support_finite_uniformRowSketchPMF m) :
    ∑ S ∈ hfin.toFinset, (uniformRowSketchPMF m S).toReal • (S * Sᵀ) =
      (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℝ) :=
  (sum_weightedRowSketchPMF_proj _ hfin).trans <| by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, ENNReal.toReal_inv]

/-- **Admissibility of uniform single-row Kaczmarz sampling** when every row of `A` is nonzero. -/
theorem isSketchLaw_uniformRowSketchPMF {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
    {A : Matrix m n ℝ} (hA : ∀ i : m, A i ≠ 0) : A.IsSketchLaw (uniformRowSketchPMF m) := by
  refine isSketchLaw_weightedRowSketchPMF ?_ hA; ext i; simp [ENNReal.natCast_ne_top]

/-- Uniform single-row Kaczmarz sampling achieves inner Rayleigh constant `Λ_min = 1`. -/
theorem sketchRayleighMin_uniformRowSketchPMF {m n : Type*} [Fintype m] [Nonempty m]
    [DecidableEq m] [Fintype n] {A : Matrix m n ℝ} (hA : ∀ i : m, A i ≠ 0) :
    A.sketchRayleighMin (uniformRowSketchPMF m) = 1 :=
  (isSketchLaw_uniformRowSketchPMF hA).sketchRayleighMin_eq_one_of_card_eq_one (Fintype.card_fin 1)

private lemma frobeniusNormSq_pos {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) : 0 < ∑ i : m, ∑ k : n, (A i k) ^ 2 := by
  obtain ⟨i₀, k₀, hik⟩ : ∃ (i : m) (k : n), A i k ≠ 0 := by
    by_contra! hall; exact hA (Matrix.ext hall)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hik⟩⟩

/-- Strohmer--Vershynin Kaczmarz `PMF` sampling row `i` proportionally to `∑ k, (A i k) ^ 2`. -/
noncomputable def rowNormSketchPMF {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (hA : A ≠ 0) : PMF (Matrix m (Fin 1) ℝ) :=
  weightedRowSketchPMF <| PMF.ofFintype
    (fun i : m ↦ ENNReal.ofReal ((∑ k : n, (A i k) ^ 2) / ∑ i' : m, ∑ k : n, (A i' k) ^ 2))
    (by
      exact sum_ofReal_div_eq_one (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) rfl
        (frobeniusNormSq_pos hA))

/-- Definitional expansion of `Matrix.rowNormSketchPMF`. -/
theorem rowNormSketchPMF_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (hA : A ≠ 0) : A.rowNormSketchPMF hA = weightedRowSketchPMF (PMF.ofFintype
      (fun i : m ↦ ENNReal.ofReal ((∑ k : n, (A i k) ^ 2) / ∑ i' : m, ∑ k : n, (A i' k) ^ 2))
      (by
        exact sum_ofReal_div_eq_one (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) rfl
          (frobeniusNormSq_pos hA))) := by rfl

/-- **Admissibility of Strohmer--Vershynin row-norm-squared Kaczmarz sampling** when `hA : A ≠ 0`
and every row of `A` is nonzero. -/
theorem isSketchLaw_rowNormSketchPMF {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (hrows : ∀ i : m, A i ≠ 0) :
    A.IsSketchLaw (A.rowNormSketchPMF hA) := by
  refine isSketchLaw_weightedRowSketchPMF ?_ hrows; ext i
  simp only [PMF.mem_support_ofFintype_iff, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
    not_le]; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (hrows i)
  exact div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩) (frobeniusNormSq_pos hA)

end SingleRowKaczmarz

/-! #### Uniform `ℓ`-subset row sampling -/

section UniformSubsetSampling

/-- Uniform `PMF` over the `m.choose ℓ` order-preserving coordinate column-selection matrices
`colSelectMatrix (Fin m) (s.orderEmbOfFin hs)` (`s ⊆ Fin m`, `s.card = ℓ`). -/
noncomputable def uniformSubsetSketchPMF (m ℓ : ℕ) (hm : ℓ ≤ m) :
    PMF (Matrix (Fin m) (Fin ℓ) ℝ) :=
  (PMF.ofFintype (fun _ : (Finset.univ : Finset (Fin m)).powersetCard ℓ ↦ (m.choose ℓ : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
      (ENNReal.natCast_ne_top _)])).map fun s ↦ colSelectMatrix (Fin m)
        (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).toEmbedding

/-- Definitional expansion of `Matrix.uniformSubsetSketchPMF`. -/
theorem uniformSubsetSketchPMF_def (m ℓ : ℕ) (hm : ℓ ≤ m) :
    uniformSubsetSketchPMF m ℓ hm = (PMF.ofFintype
      (fun _ : (Finset.univ : Finset (Fin m)).powersetCard ℓ ↦ (m.choose ℓ : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
        (ENNReal.natCast_ne_top _)])).map fun s ↦ colSelectMatrix (Fin m)
          (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).toEmbedding := by rfl

/-- `uniformSubsetSketchPMF m ℓ hm` has finite support. -/
theorem support_finite_uniformSubsetSketchPMF (m ℓ : ℕ) (hm : ℓ ≤ m) :
    (uniformSubsetSketchPMF m ℓ hm).support.Finite := support_finite_map _ _

/-- Support membership characterization for `Matrix.uniformSubsetSketchPMF`. -/
theorem mem_support_uniformSubsetSketchPMF_iff {m ℓ : ℕ} (hm : ℓ ≤ m)
    (S : Matrix (Fin m) (Fin ℓ) ℝ) : S ∈ (uniformSubsetSketchPMF m ℓ hm).support ↔
      ∃ (s : Finset (Fin m)) (hs : s.card = ℓ),
        colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding = S := by
  rw [uniformSubsetSketchPMF_def, PMF.mem_support_map_iff]
  refine ⟨fun ⟨⟨s, hsP⟩, _, h⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hsP).2, h⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩,
    by simp [ENNReal.natCast_ne_top], rfl⟩

/-- `Matrix.uniformSubsetSketchPMF` assigns mass `(m.choose ℓ : ℝ≥0∞)⁻¹` to each `ℓ`-subset
selector. -/
@[simp, grind =] theorem uniformSubsetSketchPMF_colSelectMatrix {m ℓ : ℕ} (hm : ℓ ≤ m)
    (s : Finset (Fin m)) (hs : s.card = ℓ) : uniformSubsetSketchPMF m ℓ hm
      (colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding) = (m.choose ℓ : ℝ≥0∞)⁻¹ := by
  have hsP : s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  rw [uniformSubsetSketchPMF_def, PMF.map_apply, tsum_fintype]
  refine (Finset.sum_eq_single ⟨s, hsP⟩ (fun ⟨s', hs'P⟩ _ hne ↦ ?_) (by simp)).trans (by simp)
  have hmat : colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding ≠ colSelectMatrix (Fin m)
      (s'.orderEmbOfFin (Finset.mem_powersetCard.mp hs'P).2).toEmbedding := fun heq ↦ by
    have hrng := range_eq_of_colSelectMatrix_eq heq
    change Set.range (s.orderEmbOfFin hs) = Set.range (s'.orderEmbOfFin _) at hrng
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hrng
    exact hne (Subtype.ext hrng.symm)
  simp [hmat]

private lemma card_powersetCard_mem_fin (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin m) :
    (((Finset.univ : Finset (Fin m)).powersetCard ℓ).filter fun s ↦ i ∈ s).card =
      (m - 1).choose (ℓ - 1) := by
  have hbij : (((Finset.univ : Finset (Fin m)).powersetCard ℓ).filter fun s ↦ i ∈ s).card =
      (((Finset.univ : Finset (Fin m)).erase i).powersetCard (ℓ - 1)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.erase_subset_erase i hs.1.1, by rw [Finset.card_erase_of_mem hs.2, hs.1.2]⟩
    · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, heq, Finset.insert_erase hs₂.2]
    · intro t ht; rw [Finset.mem_powersetCard] at ht
      have hni : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨insert i t, ?_, Finset.erase_insert hni⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]; rw [Finset.card_insert_of_notMem hni, ht.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- **Second-moment projector identity for `uniformSubsetSketchPMF`**: for `1 ≤ ℓ ≤ m`,
`∑ S, D(S) • (S * Sᵀ) = ((ℓ : ℝ) / m) • 1`. -/
theorem weighted_sum_uniformSubsetSketchPMF (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hfin : (uniformSubsetSketchPMF m ℓ hm).support.Finite :=
      support_finite_uniformSubsetSketchPMF m ℓ hm) :
    ∑ S ∈ hfin.toFinset, (uniformSubsetSketchPMF m ℓ hm S).toReal • (S * Sᵀ) =
      ((ℓ : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let P := (Finset.univ : Finset (Fin m)).powersetCard ℓ
  refine (sum_map_toReal_smul _ _ hfin (fun S ↦ S * Sᵀ)).trans ?_
  have hmap (s : P) :
      Finset.univ.map (s.val.orderEmbOfFin
          (Finset.mem_powersetCard.mp s.property).2).toEmbedding = s.val := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change x ∈ Set.range (s.val.orderEmbOfFin _) ↔ x ∈ s.val
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  simp_rw [colSelectMatrix_mul_transpose, hmap, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.smul_sum]
  rw [Finset.sum_coe_sort P fun s ↦ rowBlockProj (Fin m) s]; ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, rowBlockProj_apply, Matrix.one_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_powersetCard_mem_fin m ℓ hℓ i]
    have hbinom : (m : ℝ) * ((m - 1).choose (ℓ - 1) : ℝ) = (m.choose ℓ : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast (by simpa [Nat.sub_add_cancel (hℓ.trans hm), Nat.sub_add_cancel hℓ] using
        Nat.add_one_mul_choose_eq (m - 1) (ℓ - 1) : m * (m - 1).choose (ℓ - 1) = m.choose ℓ * ℓ)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch_ne : (m.choose ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    field_simp; linarith
  · simp [hij]

/-- **Admissibility of uniform `ℓ`-subset sampling**: if `1 ≤ ℓ ≤ m` and every `ℓ` distinct rows of
`A` are linearly independent, then `A.IsSketchLaw (uniformSubsetSketchPMF m ℓ hm)`. -/
theorem isSketchLaw_uniformSubsetSketchPMF {m ℓ : ℕ} {n : Type*}
    (A : Matrix (Fin m) n ℝ) (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    A.IsSketchLaw (uniformSubsetSketchPMF m ℓ hm) := by
  refine ⟨support_finite_uniformSubsetSketchPMF m ℓ hm, ?_, ?_⟩
  · intro S hS; obtain ⟨s, hs, rfl⟩ := (mem_support_uniformSubsetSketchPMF_iff hm S).mp hS
    exact (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr (hA _)
  · rw [weighted_sum_uniformSubsetSketchPMF m ℓ hℓ hm]
    exact PosDef.one.smul (div_pos (Nat.cast_pos.mpr hℓ) (Nat.cast_pos.mpr (hℓ.trans hm)))

end UniformSubsetSampling

/-! #### Equal-width row-block partition ensembles (`m = t * ℓ`) -/

section EqualWidthBlockSampling

/-- The `r`-th equal-width block embedding `j ↦ ϖ ⟨r * ℓ + j, _⟩` (`m = t * ℓ`). -/
def equalBlockEmbed {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m)) (r : Fin t) :
    Fin ℓ ↪ Fin m where
  toFun j := ϖ ⟨r.val * ℓ + j.val, by
    have := Nat.mul_le_mul_right ℓ (Nat.add_one_le_iff.mpr r.isLt)
    rw [add_one_mul] at this; omega⟩
  inj' j₁ j₂ h := Fin.ext (by have := congr_arg Fin.val (ϖ.injective h); dsimp at this; omega)

/-- Definitional expansion of `Matrix.equalBlockEmbed`. -/
theorem equalBlockEmbed_def {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (r : Fin t) (j : Fin ℓ) : equalBlockEmbed hm ϖ r j = ϖ ⟨r.val * ℓ + j.val, by
      have := Nat.mul_le_mul_right ℓ (Nat.add_one_le_iff.mpr r.isLt)
      rw [add_one_mul] at this; omega⟩ := by rfl

/-- Index formula `(ϖ.symm (equalBlockEmbed hm ϖ r j)).val = r.val * ℓ + j.val`. -/
@[simp, grind =] theorem equalBlockEmbed_apply {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (r : Fin t) (j : Fin ℓ) : (ϖ.symm (equalBlockEmbed hm ϖ r j)).val = r.val * ℓ + j.val := by
  rw [equalBlockEmbed_def]; simp

/-- Membership characterization for the image finset of `Matrix.equalBlockEmbed`. -/
@[grind =]
theorem mem_map_univ_equalBlockEmbed_iff {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (r : Fin t) (i : Fin m) : i ∈ Finset.univ.map (equalBlockEmbed hm ϖ r) ↔
      r.val * ℓ ≤ (ϖ.symm i).val ∧ (ϖ.symm i).val < (r.val + 1) * ℓ := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]; refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨j, rfl⟩; rw [equalBlockEmbed_apply, add_one_mul]; have := j.isLt; omega
  · rw [add_one_mul] at hhi
    refine ⟨⟨(ϖ.symm i).val - r.val * ℓ, by omega⟩, ϖ.symm.injective ?_⟩
    ext; rw [equalBlockEmbed_apply]; dsimp; omega

/-- For `m = t * ℓ` and `0 < ℓ`, `univ.map (equalBlockEmbed hm ϖ r)` equals `permRowBlockSet`. -/
theorem map_univ_equalBlockEmbed_eq_permRowBlockSet {m t ℓ : ℕ} (hm : m = t * ℓ) (hℓ : 0 < ℓ)
    (ϖ : Equiv.Perm (Fin m)) (r : Fin t) : Finset.univ.map (equalBlockEmbed hm ϖ r) =
      permRowBlockSet ϖ ℓ (r.cast (by rw [hm, rowBlockCount_mul_right t hℓ])) := by
  ext i; rw [mem_map_univ_equalBlockEmbed_iff, mem_permRowBlockSet_iff]; rfl

/-- Every index `i : Fin m` belongs to a unique equal-width block `equalBlockEmbed hm ϖ r`. -/
theorem existsUnique_mem_map_univ_equalBlockEmbed {m t ℓ : ℕ} (hm : m = t * ℓ)
    (ϖ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∃! r : Fin t, i ∈ Finset.univ.map (equalBlockEmbed hm ϖ r) := by
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ by have := i.isLt; simp [hm, h0] at this
  have ht : t = rowBlockCount m ℓ := by rw [hm, rowBlockCount_mul_right t hℓ]
  simp_rw [map_univ_equalBlockEmbed_eq_permRowBlockSet hm hℓ]
  exact (finCongr ht).existsUnique_congr_left.mpr (existsUnique_mem_permRowBlockSet ϖ hℓ i)

/-- Summing `rowBlockProj` across all equal-width blocks recovers `1`. -/
theorem sum_rowBlockProj_equalBlockEmbed {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m)) :
    ∑ r : Fin t, rowBlockProj (Fin m) (Finset.univ.map (equalBlockEmbed hm ϖ r)) = 1 :=
  sum_rowBlockProj_of_existsUnique (existsUnique_mem_map_univ_equalBlockEmbed hm ϖ)

/-- For `0 < ℓ`, `r ↦ colSelectMatrix (Fin m) (equalBlockEmbed hm ϖ r)` is injective on `Fin t`. -/
theorem colSelectMatrix_equalBlockEmbed_injective {m t ℓ : ℕ} (hm : m = t * ℓ) (hℓ : 0 < ℓ)
    (ϖ : Equiv.Perm (Fin m)) :
    Function.Injective fun r : Fin t ↦ colSelectMatrix (Fin m) (equalBlockEmbed hm ϖ r) := by
  intro r₁ r₂ heq; have hj₀ := congr_arg (fun f : Fin ℓ ↪ Fin m ↦ (ϖ.symm (f ⟨0, hℓ⟩)).val)
    (colSelectMatrix_inj.mp heq); simp only [equalBlockEmbed_apply, add_zero] at hj₀
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hℓ hj₀)

/-- Equal-width row-block `PMF` for a fixed permutation `ϖ` and block weights `q : PMF (Fin t)`. -/
noncomputable def fixedBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (q : PMF (Fin t)) : PMF (Matrix (Fin m) (Fin ℓ) ℝ) :=
  q.map fun r ↦ colSelectMatrix (Fin m) (equalBlockEmbed hm ϖ r)

/-- Definitional expansion of `Matrix.fixedBlockSketchPMF`. -/
theorem fixedBlockSketchPMF_def {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (q : PMF (Fin t)) : fixedBlockSketchPMF hm ϖ q =
      q.map fun r ↦ colSelectMatrix (Fin m) (equalBlockEmbed hm ϖ r) := by rfl

/-- Support of `Matrix.fixedBlockSketchPMF` as the image of `q.support` under block selection. -/
@[simp] theorem support_fixedBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (q : PMF (Fin t)) : (fixedBlockSketchPMF hm ϖ q).support =
      (fun r ↦ colSelectMatrix (Fin m) (equalBlockEmbed hm ϖ r)) '' q.support :=
  by rw [fixedBlockSketchPMF_def, PMF.support_map]

/-- `fixedBlockSketchPMF hm ϖ q` has finite support. -/
theorem support_finite_fixedBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (q : PMF (Fin t)) : (fixedBlockSketchPMF hm ϖ q).support.Finite := support_finite_map q _

/-- Second-moment projector sum for `fixedBlockSketchPMF hm ϖ q`. -/
theorem sum_fixedBlockSketchPMF_proj {m t ℓ : ℕ} (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m))
    (q : PMF (Fin t)) (hfin : (fixedBlockSketchPMF hm ϖ q).support.Finite :=
      support_finite_fixedBlockSketchPMF hm ϖ q) :
    ∑ S ∈ hfin.toFinset, (fixedBlockSketchPMF hm ϖ q S).toReal • (S * Sᵀ) = ∑ r : Fin t,
      (q r).toReal • rowBlockProj (Fin m) (Finset.univ.map (equalBlockEmbed hm ϖ r)) := by
  refine (sum_map_toReal_smul q _ hfin (fun S ↦ S * Sᵀ)).trans ?_
  simp_rw [colSelectMatrix_mul_transpose]

/-- Linear-independence form of `Matrix.isSketchLaw_fixedBlockSketchPMF` (no `[Fintype n]`). -/
theorem isSketchLaw_fixedBlockSketchPMF_of_linearIndependent {m t ℓ : ℕ} {n : Type*}
    {A : Matrix (Fin m) n ℝ} (hm : m = t * ℓ) {ϖ : Equiv.Perm (Fin m)} {q : PMF (Fin t)}
    (hq : q.support = Set.univ)
    (hli : ∀ r : Fin t, LinearIndependent ℝ (fun j : Fin ℓ ↦ A (equalBlockEmbed hm ϖ r j))) :
    A.IsSketchLaw (fixedBlockSketchPMF hm ϖ q) := by
  refine ⟨support_finite_fixedBlockSketchPMF hm ϖ q, ?_, ?_⟩
  · intro S hS; obtain ⟨r, -, rfl⟩ := support_fixedBlockSketchPMF hm ϖ q ▸ hS
    exact (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr (hli r)
  · rw [sum_fixedBlockSketchPMF_proj hm ϖ q]
    exact posDef_sum_smul_rowBlockProj _ _ (toReal_pos_of_support_univ hq)
      fun i ↦ (existsUnique_mem_map_univ_equalBlockEmbed hm ϖ i).exists

/-- **Admissibility of deterministic equal-width row-block sampling**: if `q.support = Set.univ`
and each block has rank `ℓ`, then `A.IsSketchLaw (fixedBlockSketchPMF hm ϖ q)`. -/
theorem isSketchLaw_fixedBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Finite n]
    {A : Matrix (Fin m) n ℝ} (hm : m = t * ℓ) {ϖ : Equiv.Perm (Fin m)} {q : PMF (Fin t)}
    (hq : q.support = Set.univ)
    (hrank : ∀ r : Fin t, (A.rowSubmatrix (equalBlockEmbed hm ϖ r)).rank = ℓ) :
    A.IsSketchLaw (fixedBlockSketchPMF hm ϖ q) :=
  isSketchLaw_fixedBlockSketchPMF_of_linearIndependent hm hq fun r ↦
    (A.rank_rowSubmatrix_eq_card_iff_linearIndependent _).mp (by simpa using hrank r)

/-- Equal-width row-block `PMF` with fixed permutation `ϖ` and uniform weights `1 / t`. -/
noncomputable def fixedUniformBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t)
    (ϖ : Equiv.Perm (Fin m)) : PMF (Matrix (Fin m) (Fin ℓ) ℝ) :=
  fixedBlockSketchPMF hm ϖ <| PMF.ofFintype (fun _ : Fin t ↦ (t : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr ht.ne') (ENNReal.natCast_ne_top _)])

/-- Definitional expansion of `Matrix.fixedUniformBlockSketchPMF`. -/
theorem fixedUniformBlockSketchPMF_def {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t)
    (ϖ : Equiv.Perm (Fin m)) : fixedUniformBlockSketchPMF hm ht ϖ =
      fixedBlockSketchPMF hm ϖ (PMF.ofFintype (fun _ : Fin t ↦ (t : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr ht.ne')
          (ENNReal.natCast_ne_top _)])) := by rfl

/-- `fixedUniformBlockSketchPMF hm ht ϖ` has finite support. -/
theorem support_finite_fixedUniformBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t)
    (ϖ : Equiv.Perm (Fin m)) : (fixedUniformBlockSketchPMF hm ht ϖ).support.Finite :=
  support_finite_fixedBlockSketchPMF hm ϖ _

/-- Second-moment projector identity for `fixedUniformBlockSketchPMF`: `(t : ℝ)⁻¹ • 1`. -/
theorem sum_fixedUniformBlockSketchPMF_proj {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t)
    (ϖ : Equiv.Perm (Fin m)) (hfin : (fixedUniformBlockSketchPMF hm ht ϖ).support.Finite :=
      support_finite_fixedUniformBlockSketchPMF hm ht ϖ) :
    ∑ S ∈ hfin.toFinset, (fixedUniformBlockSketchPMF hm ht ϖ S).toReal • (S * Sᵀ) =
      (t : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine (sum_fixedBlockSketchPMF_proj hm ϖ _ hfin).trans ?_
  simp_rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.smul_sum,
    sum_rowBlockProj_equalBlockEmbed hm ϖ]

/-- Admissibility of `fixedUniformBlockSketchPMF` when every block has rank `ℓ`. -/
theorem isSketchLaw_fixedUniformBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Finite n]
    {A : Matrix (Fin m) n ℝ} (hm : m = t * ℓ) (ht : 0 < t) {ϖ : Equiv.Perm (Fin m)}
    (hrank : ∀ r : Fin t, (A.rowSubmatrix (equalBlockEmbed hm ϖ r)).rank = ℓ) :
    A.IsSketchLaw (fixedUniformBlockSketchPMF hm ht ϖ) := by
  refine isSketchLaw_fixedBlockSketchPMF hm ?_ hrank; ext r; simp [ENNReal.natCast_ne_top]

/-- Sum of squared spectral norms across the equal-width `ϖ`-permuted blocks of `A`. -/
noncomputable def equalBlockNormSq {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ r : Fin t, ‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2

/-- Definitional expansion of `Matrix.equalBlockNormSq`. -/
theorem equalBlockNormSq_def {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (ϖ : Equiv.Perm (Fin m)) :
    A.equalBlockNormSq hm ϖ = ∑ r : Fin t, ‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2 := by rfl

/-- For any nonzero matrix `A ≠ 0` (`m = t * ℓ`), `0 < A.equalBlockNormSq hm ϖ`. -/
theorem equalBlockNormSq_pos {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) :
    0 < A.equalBlockNormSq hm ϖ := by
  obtain ⟨i₀, k₀, hik⟩ : ∃ (i : Fin m) (k : n), A i k ≠ 0 := by
    by_contra! hall; exact hA (Matrix.ext hall)
  obtain ⟨r₀, hr₀, -⟩ := existsUnique_mem_map_univ_equalBlockEmbed hm ϖ i₀
  obtain ⟨j₀, hj₀⟩ := Finset.mem_map.mp hr₀
  have hsub_ne : A.rowSubmatrix (equalBlockEmbed hm ϖ r₀) ≠ 0 := fun h0 ↦
    hik (by simpa [rowSubmatrix_apply, hj₀.2] using congr_fun (congr_fun h0 j₀) k₀)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨r₀, Finset.mem_univ r₀, pow_pos (norm_pos_iff.mpr hsub_ne) 2⟩

/-- Block-index `PMF` on `Fin t` proportional to `‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2`. -/
noncomputable def equalBlockNormPMF {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) :
    PMF (Fin t) := PMF.ofFintype
    (fun r : Fin t ↦ ENNReal.ofReal
      (‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2 / A.equalBlockNormSq hm ϖ))
    (by
      exact sum_ofReal_div_eq_one (fun _ ↦ sq_nonneg _) (A.equalBlockNormSq_def hm ϖ).symm
        (A.equalBlockNormSq_pos hm hA ϖ))

/-- Definitional expansion of `Matrix.equalBlockNormPMF`. -/
theorem equalBlockNormPMF_def {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) :
    A.equalBlockNormPMF hm hA ϖ = PMF.ofFintype
      (fun r : Fin t ↦ ENNReal.ofReal
        (‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2 / A.equalBlockNormSq hm ϖ))
      (by
        exact sum_ofReal_div_eq_one (fun _ ↦ sq_nonneg _) (A.equalBlockNormSq_def hm ϖ).symm
          (A.equalBlockNormSq_pos hm hA ϖ)) := by rfl

/-- Real-valued probability mass of `Matrix.equalBlockNormPMF` at block `r`. -/
@[simp, grind =]
theorem toReal_equalBlockNormPMF_apply {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) (r : Fin t) :
    (A.equalBlockNormPMF hm hA ϖ r).toReal =
      ‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2 / A.equalBlockNormSq hm ϖ := by
  rw [equalBlockNormPMF_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (sq_nonneg _) (A.equalBlockNormSq_pos hm hA ϖ).le

/-- Equal-width row-block `PMF` with fixed permutation `ϖ` and spectral-norm-squared weights. -/
noncomputable def fixedNormBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) :
    PMF (Matrix (Fin m) (Fin ℓ) ℝ) := fixedBlockSketchPMF hm ϖ (A.equalBlockNormPMF hm hA ϖ)

/-- Definitional expansion of `Matrix.fixedNormBlockSketchPMF`. -/
theorem fixedNormBlockSketchPMF_def {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) (ϖ : Equiv.Perm (Fin m)) :
    A.fixedNormBlockSketchPMF hm hA ϖ =
      fixedBlockSketchPMF hm ϖ (A.equalBlockNormPMF hm hA ϖ) := by rfl

/-- Admissibility of `fixedNormBlockSketchPMF` when `0 < ℓ` and every block has rank `ℓ`. -/
theorem isSketchLaw_fixedNormBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix (Fin m) n ℝ} (hm : m = t * ℓ) (hA : A ≠ 0) (hℓ : 0 < ℓ) {ϖ : Equiv.Perm (Fin m)}
    (hrank : ∀ r : Fin t, (A.rowSubmatrix (equalBlockEmbed hm ϖ r)).rank = ℓ) :
    A.IsSketchLaw (A.fixedNormBlockSketchPMF hm hA ϖ) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩; refine isSketchLaw_fixedBlockSketchPMF hm ?_ hrank; ext r
  simp only [equalBlockNormPMF_def, PMF.mem_support_ofFintype_iff, Set.mem_univ, iff_true, ne_eq,
    ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (opNorm_rowSubmatrix_sq_pos_of_linearIndependent
    ((A.rank_rowSubmatrix_eq_card_iff_linearIndependent _).mp (by simpa using hrank r)))
    (A.equalBlockNormSq_pos hm hA ϖ)

/-- Equal-width row-block `PMF` sampling `ϖ : Equiv.Perm (Fin m)` and `r : Fin t` uniformly. -/
noncomputable def randomPermUniformBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t) :
    PMF (Matrix (Fin m) (Fin ℓ) ℝ) :=
  (PMF.ofFintype (fun _ : Equiv.Perm (Fin m) ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹)
    (by exact sum_const_card_inv _)).bind fun ϖ ↦ fixedUniformBlockSketchPMF hm ht ϖ

/-- Definitional expansion of `Matrix.randomPermUniformBlockSketchPMF`. -/
theorem randomPermUniformBlockSketchPMF_def {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t) :
    randomPermUniformBlockSketchPMF hm ht =
      (PMF.ofFintype (fun _ : Equiv.Perm (Fin m) ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])).bind fun ϖ ↦ fixedUniformBlockSketchPMF hm ht ϖ := by rfl

/-- `randomPermUniformBlockSketchPMF hm ht` has finite support. -/
theorem support_finite_randomPermUniformBlockSketchPMF {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t) :
    (randomPermUniformBlockSketchPMF hm ht).support.Finite :=
  support_finite_bind _ _ fun ϖ ↦ support_finite_fixedUniformBlockSketchPMF hm ht ϖ

/-- Second-moment projector identity for `randomPermUniformBlockSketchPMF`: `(t : ℝ)⁻¹ • 1`. -/
theorem sum_randomPermUniformBlockSketchPMF_proj {m t ℓ : ℕ} (hm : m = t * ℓ) (ht : 0 < t)
    (hfin : (randomPermUniformBlockSketchPMF hm ht).support.Finite :=
      support_finite_randomPermUniformBlockSketchPMF hm ht) :
    ∑ S ∈ hfin.toFinset, (randomPermUniformBlockSketchPMF hm ht S).toReal • (S * Sᵀ) =
      (t : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine (sum_bind_toReal_smul _ _
    (fun ϖ ↦ support_finite_fixedUniformBlockSketchPMF hm ht ϖ) hfin (fun S ↦ S * Sᵀ)).trans ?_
  simp_rw [sum_fixedUniformBlockSketchPMF_proj hm ht, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]; rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Admissibility of uniform-random permutation row-block sampling** under `ℓ`-row linear
independence (`m = t * ℓ`, `0 < t`). -/
theorem isSketchLaw_randomPermUniformBlockSketchPMF {m t ℓ : ℕ} {n : Type*}
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (ht : 0 < t)
    (hA : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    A.IsSketchLaw (randomPermUniformBlockSketchPMF hm ht) := by
  refine ⟨support_finite_randomPermUniformBlockSketchPMF hm ht, ?_, ?_⟩
  · intro S hS; rw [randomPermUniformBlockSketchPMF_def, PMF.mem_support_bind_iff] at hS
    obtain ⟨ϖ, -, hSϖ⟩ := hS; obtain ⟨r, -, rfl⟩ := support_fixedBlockSketchPMF hm ϖ _ ▸ hSϖ
    exact (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr (hA _)
  · rw [sum_randomPermUniformBlockSketchPMF_proj hm ht]
    exact PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr ht))

/-- Equal-width row-block `PMF` sampling `ϖ` uniformly and `r` via `A.equalBlockNormPMF`. -/
noncomputable def randomPermNormBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) : PMF (Matrix (Fin m) (Fin ℓ) ℝ) :=
  (PMF.ofFintype (fun _ : Equiv.Perm (Fin m) ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹)
    (by exact sum_const_card_inv _)).bind fun ϖ ↦ A.fixedNormBlockSketchPMF hm hA ϖ

/-- Definitional expansion of `Matrix.randomPermNormBlockSketchPMF`. -/
theorem randomPermNormBlockSketchPMF_def {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) : A.randomPermNormBlockSketchPMF hm hA =
      (PMF.ofFintype (fun _ : Equiv.Perm (Fin m) ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])).bind fun ϖ ↦ A.fixedNormBlockSketchPMF hm hA ϖ := by rfl

/-- `A.randomPermNormBlockSketchPMF hm hA` has finite support. -/
theorem support_finite_randomPermNormBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0) :
    (A.randomPermNormBlockSketchPMF hm hA).support.Finite :=
  support_finite_bind _ _ fun ϖ ↦ support_finite_fixedBlockSketchPMF hm ϖ _

/-- Second-moment projector identity for `A.randomPermNormBlockSketchPMF hm hA`. -/
theorem sum_randomPermNormBlockSketchPMF_proj {m t ℓ : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0)
    (hfin : (A.randomPermNormBlockSketchPMF hm hA).support.Finite :=
      A.support_finite_randomPermNormBlockSketchPMF hm hA) :
    ∑ S ∈ hfin.toFinset, (A.randomPermNormBlockSketchPMF hm hA S).toReal • (S * Sᵀ) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ • ∑ ϖ : Equiv.Perm (Fin m), ∑ r : Fin t,
        (‖A.rowSubmatrix (equalBlockEmbed hm ϖ r)‖ ^ 2 / A.equalBlockNormSq hm ϖ) •
          rowBlockProj (Fin m) (Finset.univ.map (equalBlockEmbed hm ϖ r)) := by
  refine (sum_bind_toReal_smul _ _
    (fun ϖ ↦ support_finite_fixedBlockSketchPMF hm ϖ _) hfin (fun S ↦ S * Sᵀ)).trans ?_
  simp only [sum_fixedBlockSketchPMF_proj hm, toReal_equalBlockNormPMF_apply, PMF.ofFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.smul_sum]

/-- **Admissibility of uniform-random permutation spectral-norm-squared row-block sampling** under
`ℓ`-row linear independence (`m = t * ℓ`, `hA : A ≠ 0`). -/
theorem isSketchLaw_randomPermNormBlockSketchPMF {m t ℓ : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix (Fin m) n ℝ) (hm : m = t * ℓ) (hA : A ≠ 0)
    (hli : ∀ ι : Fin ℓ ↪ Fin m, LinearIndependent ℝ (fun j ↦ A (ι j))) :
    A.IsSketchLaw (A.randomPermNormBlockSketchPMF hm hA) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact hA (Subsingleton.elim A 0)
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun hℓ0 ↦ by simp [hℓ0] at hm; omega
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  refine ⟨A.support_finite_randomPermNormBlockSketchPMF hm hA, ?_, ?_⟩
  · intro S hS; rw [randomPermNormBlockSketchPMF_def, PMF.mem_support_bind_iff] at hS
    obtain ⟨ϖ, -, hSϖ⟩ := hS; obtain ⟨r, -, rfl⟩ := support_fixedBlockSketchPMF hm ϖ _ ▸ hSϖ
    exact (A.injective_transpose_mul_colSelectMatrix_iff_linearIndependent _).mpr (hli _)
  · rw [A.sum_randomPermNormBlockSketchPMF_proj hm hA]
    refine (posDef_sum_fintype fun ϖ ↦ posDef_sum_smul_rowBlockProj _ _ (fun r ↦ ?_)
      fun i ↦ (existsUnique_mem_map_univ_equalBlockEmbed hm ϖ i).exists).smul
      (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    exact div_pos (opNorm_rowSubmatrix_sq_pos_of_linearIndependent (hli _))
      (A.equalBlockNormSq_pos hm hA ϖ)

end EqualWidthBlockSampling

/-! ### Non-vacuity and separation witnesses on `Matrix (Fin 2) (Fin 2) ℝ` -/

section FinTwoWitnesses

/-- Concrete `[Nontrivial]` positive witness on `Matrix (Fin 2) (Fin 2) ℝ`: for `A = 1`, all
canonical single-row, subset, and random-permutation block sketch ensembles satisfy
`Matrix.IsSketchLaw`, and `A.sketchRayleighMin (uniformRowSketchPMF (Fin 2)) = 1`. -/
theorem isSketchLaw_canonical_ensembles_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.IsSketchLaw (uniformRowSketchPMF (Fin 2)) ∧
      A.sketchRayleighMin (uniformRowSketchPMF (Fin 2)) = 1 ∧
      A.IsSketchLaw (uniformSubsetSketchPMF 2 1 (by decide)) ∧
      A.IsSketchLaw (randomPermUniformBlockSketchPMF (m := 2) (t := 2) (ℓ := 1) rfl (by decide)) ∧
      A.IsSketchLaw
        (A.randomPermNormBlockSketchPMF (m := 2) (t := 2) (ℓ := 1) rfl one_ne_zero) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hrows : ∀ i : Fin 2, A i ≠ 0 := fun i h0 ↦ by simpa [A] using congr_fun h0 i
  have hli1 : ∀ ι : Fin 1 ↪ Fin 2, LinearIndependent ℝ (fun j ↦ A (ι j)) := fun ι ↦
    linearIndependent_fin_one (hrows (ι 0))
  exact ⟨isSketchLaw_uniformRowSketchPMF hrows, sketchRayleighMin_uniformRowSketchPMF hrows,
    A.isSketchLaw_uniformSubsetSketchPMF (by decide) (by decide) hli1,
    A.isSketchLaw_randomPermUniformBlockSketchPMF rfl (by decide) hli1,
    A.isSketchLaw_randomPermNormBlockSketchPMF (t := 2) (ℓ := 1) rfl one_ne_zero hli1⟩

/-- Concrete `[Nontrivial]` negative witness on `Matrix (Fin 2) (Fin 2) ℝ`: the nonzero rank-`1`
matrix with first row `(1, 1)` and second row `(0, 0)` fails `IsSketchLaw` under
`uniformRowSketchPMF (Fin 2)`, and `rowBlockProj (Fin 2) {0}` is PSD without being PD. -/
theorem not_isSketchLaw_rankDeficient_fin_two :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    A₀ ≠ 0 ∧ ¬ A₀.IsSketchLaw (uniformRowSketchPMF (Fin 2)) ∧
      (rowBlockProj (Fin 2) {0}).PosSemidef ∧ ¬ (rowBlockProj (Fin 2) {0}).PosDef := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp at h00, ?_,
    posSemidef_rowBlockProj {0}, fun hpd ↦ by have hd := hpd.diag_pos (i := 1); simp at hd⟩
  intro hD; let S₁ : Matrix (Fin 2) (Fin 1) ℝ := colSelectMatrix (Fin 2) (singleRowEmbed 1)
  have hS₁ : S₁ ∈ (uniformRowSketchPMF (Fin 2)).support := by simp [S₁, PMF.mem_support_iff]
  exact hD.transpose_mul_ne_zero hS₁
    (by ext k j; fin_cases j; simp [S₁, Matrix.mul_apply, Function.swap])

end FinTwoWitnesses

end Matrix
