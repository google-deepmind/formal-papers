module

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bilinear Forms Graphs, Distance Spheres, and the $L$-Shaped Metric Basis Bound

This module develops the bilinear forms graph $H_F(\iota, \kappa)$ on `Matrix ι κ F` over an
arbitrary field `F`, where two matrices `A` and `B` are adjacent iff `(A - B).rank = 1`:

1. **Definition, boundary cases, and symmetries**: `SimpleGraph.bilinearFormsGraph`, edgeless and
   complete boundary cases, affine translations `bilinearFormsGraphTranslation`,
   `isVertexTransitive_bilinearFormsGraph`, `bilinearFormsGraphTransposeIso`, and
   `bilinearFormsGraphCongr`.
2. **Rank-one decomposition, shortest-path metric, connectedness, and diameter**:
   `exists_sum_vecMulVec_rank_one`, `rank_sub_le_length_walk_bilinearFormsGraph`,
   `connected_bilinearFormsGraph`, `edist_bilinearFormsGraph`, `dist_bilinearFormsGraph`, and
   `diam_bilinearFormsGraph`.
3. **Finite-field sphere cardinalities and regularity**: `natCard_distSphere_bilinearFormsGraph`,
   `natCard_maxRank_bilinearFormsGraph`, and `isRegularOfDegree_bilinearFormsGraph`.
4. **$L$-shaped resolving set and metric dimension bound**: `lShapeMatrices`,
   `isMetricGenerator_lShapeMatrices` via block-shear rank elimination over any field `F`,
   `metricDim_bilinearFormsGraph_le` (`≤ q ^ (m + n - 1)`), and exact values on `⊤` and `1 × n`.
5. **Non-vacuity and sharpness witnesses**: `H₂(1, 2)` (`metricDim = 3 < 4`) and `H₂(2, 2)`
   (`diam = 2`, sphere counts `1, 9, 6`, and `4 ≤ metricDim ≤ 8`).

## References

* Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*,
  arXiv:2608.27788 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open scoped Matrix

/-! ### 1. Definition, Boundary Cases, and Symmetries -/

section DefinitionAndSymmetry

/-- The **bilinear forms graph** on `Matrix ι κ F`, in which two matrices `A` and `B` are
adjacent if and only if `(A - B).rank = 1`. -/
def bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype κ] :
    SimpleGraph (Matrix ι κ F) where
  Adj A B := (A - B).rank = 1
  symm := ⟨fun A B h ↦ by rwa [← neg_sub, Matrix.rank_neg]⟩
  loopless := ⟨fun A h ↦ by simp at h⟩

/-- Definitional expansion of `SimpleGraph.bilinearFormsGraph` adjacency. -/
theorem bilinearFormsGraph_def (F ι κ : Type*) [Field F] [Fintype κ] :
    (bilinearFormsGraph F ι κ).Adj = fun A B : Matrix ι κ F ↦ (A - B).rank = 1 := by rfl

/-- Adjacency in `bilinearFormsGraph`: `A` and `B` are adjacent iff `(A - B).rank = 1`. -/
@[simp, grind =]
theorem bilinearFormsGraph_adj {F ι κ : Type*} [Field F] [Fintype κ]
    (A B : Matrix ι κ F) : (bilinearFormsGraph F ι κ).Adj A B ↔ (A - B).rank = 1 := by
  exact Iff.rfl

private lemma rank_single_one {F ι κ : Type*} [Field F] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] (i₀ : ι) (j₀ : κ) : (Matrix.single i₀ j₀ (1 : F)).rank = 1 := by
  have hle : (Matrix.single i₀ j₀ (1 : F)).rank ≤ 1 := Matrix.rank_single_le_one i₀ j₀ 1
  have hne : Matrix.single i₀ j₀ (1 : F) ≠ 0 := fun h ↦ by
    simpa [Matrix.single] using congrFun (congrFun h i₀) j₀
  have hpos := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hne)
  omega

/-- `bilinearFormsGraph F ι κ` is edgeless (`⊥`) iff `ι` or `κ` is empty. -/
theorem bilinearFormsGraph_eq_bot_iff (F ι κ : Type*) [Field F] [Fintype κ] :
    bilinearFormsGraph F ι κ = ⊥ ↔ IsEmpty ι ∨ IsEmpty κ := by
  classical
  rw [eq_bot_iff_forall_not_adj]
  refine ⟨fun h ↦ ?_, fun h A B ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨⟨i₀⟩, ⟨j₀⟩⟩ := hnot
    exact h (Matrix.single i₀ j₀ 1) 0 (by
      rw [bilinearFormsGraph_adj, sub_zero]; exact rank_single_one i₀ j₀)
  · rw [bilinearFormsGraph_adj]; rcases h with hι | hκ <;> simp [Subsingleton.elim (A - B) 0]

/-- When `ι` has at most one element, `bilinearFormsGraph F ι κ = ⊤`. -/
theorem bilinearFormsGraph_eq_top_of_subsingleton_left (F ι κ : Type*) [Field F]
    [Fintype κ] [Subsingleton ι] : bilinearFormsGraph F ι κ = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext A B; rw [bilinearFormsGraph_adj, top_adj]
  refine ⟨fun h hab ↦ by subst hab; simp at h, fun hne ↦ ?_⟩
  have hle := (A - B).rank_le_card_height.trans (Fintype.card_le_one_iff_subsingleton.mpr ‹_›)
  have hpos := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp (sub_ne_zero.mpr hne))
  omega

/-- When `κ` has at most one element, `bilinearFormsGraph F ι κ = ⊤`. -/
theorem bilinearFormsGraph_eq_top_of_subsingleton_right (F ι κ : Type*) [Field F]
    [Fintype κ] [Subsingleton κ] : bilinearFormsGraph F ι κ = ⊤ := by
  ext A B; rw [bilinearFormsGraph_adj, top_adj]
  refine ⟨fun h hab ↦ by subst hab; simp at h, fun hne ↦ ?_⟩
  have hle := (A - B).rank_le_card_width.trans (Fintype.card_le_one_iff_subsingleton.mpr ‹_›)
  have hpos := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp (sub_ne_zero.mpr hne))
  omega

/-- For any `n : ℕ`, `bilinearFormsGraph F (Fin 1) (Fin n) = ⊤`. -/
@[simp]
theorem bilinearFormsGraph_fin_one_left_eq_top (F : Type*) [Field F] (n : ℕ) :
    bilinearFormsGraph F (Fin 1) (Fin n) = ⊤ :=
  bilinearFormsGraph_eq_top_of_subsingleton_left F (Fin 1) (Fin n)

/-- For any `m : ℕ`, `bilinearFormsGraph F (Fin m) (Fin 1) = ⊤`. -/
@[simp]
theorem bilinearFormsGraph_fin_one_right_eq_top (F : Type*) [Field F] (m : ℕ) :
    bilinearFormsGraph F (Fin m) (Fin 1) = ⊤ :=
  bilinearFormsGraph_eq_top_of_subsingleton_right F (Fin m) (Fin 1)

/-- Affine translation `X ↦ X + C` as a graph automorphism of `bilinearFormsGraph F ι κ`. -/
def bilinearFormsGraphTranslation (F ι κ : Type*) [Field F] [Fintype κ]
    (C : Matrix ι κ F) : bilinearFormsGraph F ι κ ≃g bilinearFormsGraph F ι κ where
  toFun X := X + C; invFun X := X - C
  left_inv X := add_sub_cancel_right X C; right_inv X := sub_add_cancel X C
  map_rel_iff' {A B} := by
    change (bilinearFormsGraph F ι κ).Adj (A + C) (B + C) ↔ (bilinearFormsGraph F ι κ).Adj A B
    simp [bilinearFormsGraph_adj, add_sub_add_right_eq_sub]

/-- Definitional characterization of `SimpleGraph.bilinearFormsGraphTranslation`. -/
theorem bilinearFormsGraphTranslation_def (F ι κ : Type*) [Field F] [Fintype κ]
    (C A : Matrix ι κ F) : bilinearFormsGraphTranslation F ι κ C A = A + C := by rfl

/-- Forward application of `SimpleGraph.bilinearFormsGraphTranslation`. -/
@[simp, grind =]
theorem bilinearFormsGraphTranslation_apply (F ι κ : Type*) [Field F] [Fintype κ]
    (C A : Matrix ι κ F) : bilinearFormsGraphTranslation F ι κ C A = A + C := by rfl

/-- Inverse application of `SimpleGraph.bilinearFormsGraphTranslation`. -/
@[simp, grind =]
theorem bilinearFormsGraphTranslation_symm_apply (F ι κ : Type*) [Field F] [Fintype κ]
    (C A : Matrix ι κ F) : (bilinearFormsGraphTranslation F ι κ C).symm A = A - C := by rfl

/-- Every bilinear forms graph `bilinearFormsGraph F ι κ` is vertex-transitive. -/
theorem isVertexTransitive_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype κ] :
    (bilinearFormsGraph F ι κ).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun A B ↦ ⟨bilinearFormsGraphTranslation F ι κ (B - A), by simp⟩

/-- Matrix transposition gives `bilinearFormsGraph F ι κ ≃g bilinearFormsGraph F κ ι`. -/
def bilinearFormsGraphTransposeIso (F ι κ : Type*) [Field F] [Fintype ι] [Fintype κ] :
    bilinearFormsGraph F ι κ ≃g bilinearFormsGraph F κ ι where
  toFun A := Aᵀ; invFun B := Bᵀ
  left_inv := Matrix.transpose_transpose; right_inv := Matrix.transpose_transpose
  map_rel_iff' {A B} := by
    change (bilinearFormsGraph F κ ι).Adj Aᵀ Bᵀ ↔ (bilinearFormsGraph F ι κ).Adj A B
    rw [bilinearFormsGraph_adj, bilinearFormsGraph_adj, ← Matrix.transpose_sub,
      Matrix.rank_transpose]

/-- Forward application of `SimpleGraph.bilinearFormsGraphTransposeIso`. -/
@[simp, grind =]
theorem bilinearFormsGraphTransposeIso_apply (F ι κ : Type*) [Field F] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ F) : bilinearFormsGraphTransposeIso F ι κ A = Aᵀ := by rfl

/-- Inverse application of `SimpleGraph.bilinearFormsGraphTransposeIso`. -/
@[simp, grind =]
theorem bilinearFormsGraphTransposeIso_symm_apply (F ι κ : Type*) [Field F] [Fintype ι]
    [Fintype κ] (B : Matrix κ ι F) : (bilinearFormsGraphTransposeIso F ι κ).symm B = Bᵀ := by rfl

/-- Index equivalences `eι : ι ≃ ι'` and `eκ : κ ≃ κ'` induce
`bilinearFormsGraph F ι κ ≃g bilinearFormsGraph F ι' κ'`. -/
def bilinearFormsGraphCongr {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (F : Type*) [Field F] (eι : ι ≃ ι') (eκ : κ ≃ κ') :
    bilinearFormsGraph F ι κ ≃g bilinearFormsGraph F ι' κ' where
  toFun A := A.reindex eι eκ; invFun B := B.reindex eι.symm eκ.symm
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_rel_iff' {A B} := by
    change (bilinearFormsGraph F ι' κ').Adj (A.reindex eι eκ) (B.reindex eι eκ) ↔
      (bilinearFormsGraph F ι κ).Adj A B
    rw [bilinearFormsGraph_adj, bilinearFormsGraph_adj,
      show A.reindex eι eκ - B.reindex eι eκ = (A - B).reindex eι eκ by ext i j; simp,
      Matrix.rank_reindex]

/-- Forward application of `SimpleGraph.bilinearFormsGraphCongr`. -/
@[simp, grind =]
theorem bilinearFormsGraphCongr_apply {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (F : Type*) [Field F] (eι : ι ≃ ι') (eκ : κ ≃ κ') (A : Matrix ι κ F) :
    bilinearFormsGraphCongr F eι eκ A = A.reindex eι eκ := by rfl

/-- Inverse application of `SimpleGraph.bilinearFormsGraphCongr`. -/
@[simp, grind =]
theorem bilinearFormsGraphCongr_symm_apply {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (F : Type*) [Field F] (eι : ι ≃ ι') (eκ : κ ≃ κ') (B : Matrix ι' κ' F) :
    (bilinearFormsGraphCongr F eι eκ).symm B = B.reindex eι.symm eκ.symm := by rfl

end DefinitionAndSymmetry

/-! ### 2. Rank-One Decomposition, Shortest-Path Metric, Connectedness, and Diameter -/

section RankDecomposition

variable {F ι κ : Type*} [Field F] [Finite κ]

private lemma rank_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι κ F) :
    (∑ k ∈ s, f k).rank ≤ ∑ k ∈ s, (f k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Rank-one decomposition**: every matrix `M : Matrix ι κ F` of rank `r := M.rank` is a sum
of `r` rank-one outer products `Matrix.vecMulVec (u k) (v k)` (`k : Fin r`). -/
theorem exists_sum_vecMulVec_rank_one (M : Matrix ι κ F) :
    ∃ (u : Fin M.rank → ι → F) (v : Fin M.rank → κ → F),
      (∀ k : Fin M.rank, (Matrix.vecMulVec (u k) (v k)).rank = 1) ∧
        M = ∑ k : Fin M.rank, Matrix.vecMulVec (u k) (v k) := by
  obtain ⟨L, R, hLR⟩ := M.exists_eq_mul_fin_rank
  have hsum : M = ∑ j : Fin M.rank, Matrix.vecMulVec (L.col j) (R.row j) := by
    ext i j; simp [hLR, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine ⟨L.col, R.row, fun k ↦ ?_, hsum⟩
  have hle : (Matrix.vecMulVec (L.col k) (R.row k)).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hne0 : (Matrix.vecMulVec (L.col k) (R.row k)).rank ≠ 0 := fun hzero ↦ by
    have hdel : M = ∑ j ∈ Finset.univ.erase k, Matrix.vecMulVec (L.col j) (R.row j) := by
      conv_lhs => rw [hsum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        Matrix.rank_eq_zero_iff.mp hzero, zero_add]
    have hbd := (congrArg Matrix.rank hdel).le.trans (rank_sum_le _ _)
    have hcard : (∑ j ∈ Finset.univ.erase k, (Matrix.vecMulVec (L.col j) (R.row j)).rank) ≤
        (Finset.univ.erase k).card :=
      (Finset.sum_le_sum fun j _ ↦ Matrix.rank_vecMulVec_le _ _).trans (by simp)
    have hlt : (Finset.univ.erase k).card < M.rank := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt k.pos Nat.zero_lt_one
    omega
  exact Nat.le_antisymm hle (Nat.pos_of_ne_zero hne0)

end RankDecomposition

section MetricAndDiameter

section ImplicitGraphVars

variable {F ι κ : Type*} [Field F] [Fintype κ]

/-- Every walk from `A` to `B` in `bilinearFormsGraph F ι κ` has length `≥ (A - B).rank`. -/
theorem rank_sub_le_length_walk_bilinearFormsGraph {A B : Matrix ι κ F}
    (w : (bilinearFormsGraph F ι κ).Walk A B) : (A - B).rank ≤ w.length := by
  induction w with
  | nil => simp
  | @cons A C D hadj w' ih =>
    have hrank : (A - C).rank = 1 := (bilinearFormsGraph_adj A C).mp hadj
    have hadd := Matrix.rank_add_le (A - C) (C - D)
    rw [show A - C + (C - D) = A - D by abel] at hadd; simp only [Walk.length_cons]; omega

private lemma exists_walk_bilinearFormsGraph_of_rank_eq :
    ∀ (d : ℕ) (A B : Matrix ι κ F),
      (A - B).rank = d → ∃ w : (bilinearFormsGraph F ι κ).Walk A B, w.length = d
  | 0, A, B, hd => by
    obtain rfl : A = B := sub_eq_zero.mp (Matrix.rank_eq_zero_iff.mp hd); exact ⟨.nil, rfl⟩
  | d + 1, A, B, hd => by
    have hBA : (B - A).rank = d + 1 := by rwa [← neg_sub, Matrix.rank_neg]
    obtain ⟨u, v, hrk, hsum⟩ := exists_sum_vecMulVec_rank_one (B - A)
    let e0 : Fin (B - A).rank := ⟨0, by omega⟩
    let T0 := Matrix.vecMulVec (u e0) (v e0)
    let M' := ∑ k ∈ Finset.univ.erase e0, Matrix.vecMulVec (u k) (v k)
    have hsplit : B - A = T0 + M' := by
      rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)]
    have hM'_le : M'.rank ≤ d := (rank_sum_le _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ by rw [hrk k]).trans_eq <| by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ e0),
          Finset.card_univ, Fintype.card_fin, hBA, Nat.add_sub_cancel]
    have hM'_ge : d + 1 ≤ 1 + M'.rank := by
      have h := Matrix.rank_add_le T0 M'; rwa [← hsplit, hBA, hrk e0] at h
    let C := A + T0
    have hadj : (bilinearFormsGraph F ι κ).Adj A C := by
      rw [bilinearFormsGraph_adj, show A - C = -T0 from by simp [C], Matrix.rank_neg, hrk e0]
    have hCB : (C - B).rank = d := by
      rw [show C - B = -M' by
        rw [← neg_sub B C, show B - C = M' by
          rw [show B - C = (B - A) - T0 by simp [C, sub_add_eq_sub_sub], hsplit,
            add_sub_cancel_left]], Matrix.rank_neg]; omega
    obtain ⟨w', hw'⟩ := exists_walk_bilinearFormsGraph_of_rank_eq d C B hCB
    exact ⟨.cons hadj w', by simp [hw']⟩

/-- Between any two matrices `A` and `B`, there exists a walk of length `(A - B).rank`. -/
theorem exists_walk_bilinearFormsGraph_length_eq (A B : Matrix ι κ F) :
    ∃ w : (bilinearFormsGraph F ι κ).Walk A B, w.length = (A - B).rank :=
  exists_walk_bilinearFormsGraph_of_rank_eq (A - B).rank A B rfl

/-- Extended distance in `bilinearFormsGraph F ι κ` equals `((A - B).rank : ℕ∞)`. -/
@[simp, grind =]
theorem edist_bilinearFormsGraph (A B : Matrix ι κ F) :
    (bilinearFormsGraph F ι κ).edist A B = ((A - B).rank : ℕ∞) := by
  refine le_antisymm ?_
    (le_iInf fun w ↦ Nat.cast_le.mpr (rank_sub_le_length_walk_bilinearFormsGraph w))
  obtain ⟨w, hw⟩ := exists_walk_bilinearFormsGraph_length_eq A B
  exact (edist_le w).trans_eq (by simp [hw])

/-- Shortest-path distance in `bilinearFormsGraph F ι κ` equals `(A - B).rank`. -/
@[simp, grind =]
theorem dist_bilinearFormsGraph (A B : Matrix ι κ F) :
    (bilinearFormsGraph F ι κ).dist A B = (A - B).rank := by
  rw [SimpleGraph.dist, edist_bilinearFormsGraph, ENat.toNat_natCast]

end ImplicitGraphVars

/-- `SimpleGraph.bilinearFormsGraph F ι κ` is always preconnected. -/
theorem preconnected_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype κ] :
    (bilinearFormsGraph F ι κ).Preconnected := fun A B ↦
  let ⟨w, _⟩ := exists_walk_bilinearFormsGraph_length_eq A B; ⟨w⟩

/-- `SimpleGraph.bilinearFormsGraph F ι κ` is always connected. -/
theorem connected_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype κ] :
    (bilinearFormsGraph F ι κ).Connected := ⟨preconnected_bilinearFormsGraph F ι κ⟩

private lemma exists_matrix_rank_eq (F ι κ : Type*) [Field F] [Fintype ι] [Fintype κ] :
    ∃ M : Matrix ι κ F, M.rank = min (Fintype.card ι) (Fintype.card κ) := by
  set r : ℕ := min (Fintype.card ι) (Fintype.card κ)
  let eι : Fin r ⊕ Fin (Fintype.card ι - r) ≃ ι :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_left _ _)))).trans
      (Fintype.equivFin ι).symm
  let eκ : Fin r ⊕ Fin (Fintype.card κ - r) ≃ κ :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_right _ _)))).trans
      (Fintype.equivFin κ).symm
  refine ⟨(Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 0).reindex eι eκ, ?_⟩
  rw [Matrix.rank_reindex, Matrix.rank_fromBlocks_zero, Matrix.rank_one, Matrix.rank_zero,
    add_zero, Fintype.card_fin]

/-- Extended diameter of `bilinearFormsGraph F ι κ` equals `min |ι| |κ|`. -/
theorem ediam_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype ι] [Fintype κ] :
    (bilinearFormsGraph F ι κ).ediam = (min (Fintype.card ι) (Fintype.card κ) : ℕ) := by
  refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
  · rw [edist_bilinearFormsGraph, Nat.cast_le, le_min_iff]
    exact ⟨(A - B).rank_le_card_height, (A - B).rank_le_card_width⟩
  · obtain ⟨M, hM⟩ := exists_matrix_rank_eq F ι κ
    exact (show (bilinearFormsGraph F ι κ).edist M 0 =
        (min (Fintype.card ι) (Fintype.card κ) : ℕ) by
      rw [edist_bilinearFormsGraph, sub_zero, hM]) ▸ edist_le_ediam

/-- Diameter of `bilinearFormsGraph F ι κ` equals `min (Fintype.card ι) (Fintype.card κ)`. -/
theorem diam_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype ι] [Fintype κ] :
    (bilinearFormsGraph F ι κ).diam = min (Fintype.card ι) (Fintype.card κ) := by
  rw [diam, ediam_bilinearFormsGraph, ENat.toNat_natCast]

end MetricAndDiameter

/-! ### 3. Finite-Field Sphere Cardinalities and Regularity -/

section FiniteFieldSpheres

variable {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]

/-- Over a finite field `F`, the distance sphere `{B | dist A B = r}` in
`bilinearFormsGraph F ι κ` has cardinality `Matrix.rankCount |F| |ι| |κ| r`. -/
theorem natCard_distSphere_bilinearFormsGraph (A : Matrix ι κ F) (r : ℕ) :
    Nat.card {B : Matrix ι κ F // (bilinearFormsGraph F ι κ).dist A B = r} =
      Matrix.rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) r := by
  let e : {B : Matrix ι κ F // (bilinearFormsGraph F ι κ).dist A B = r} ≃
      {X : Matrix ι κ F // X.rank = r} :=
    { toFun := fun B ↦ ⟨A - B.val, by simpa [dist_bilinearFormsGraph] using B.property⟩
      invFun := fun X ↦ ⟨A - X.val, by simp [dist_bilinearFormsGraph, X.property]⟩
      left_inv := fun B ↦ Subtype.ext (sub_sub_cancel A B.val)
      right_inv := fun X ↦ Subtype.ext (sub_sub_cancel A X.val) }
  rw [Nat.card_congr e, Matrix.natCard_rank_eq]

/-- Over a finite field `F` of order `q`, the maximum-distance sphere at radius `min |ι| |κ|`
has cardinality `∏ i ∈ Finset.range (min |ι| |κ|), (q ^ max |ι| |κ| - q ^ i)`. -/
theorem natCard_maxRank_bilinearFormsGraph (A : Matrix ι κ F) :
    Nat.card {B : Matrix ι κ F //
        (bilinearFormsGraph F ι κ).dist A B = min (Fintype.card ι) (Fintype.card κ)} =
      ∏ i ∈ Finset.range (min (Fintype.card ι) (Fintype.card κ)),
        (Fintype.card F ^ max (Fintype.card ι) (Fintype.card κ) - Fintype.card F ^ i) := by
  rw [natCard_distSphere_bilinearFormsGraph]
  rcases le_total (Fintype.card ι) (Fintype.card κ) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, Matrix.rankCount_eq_qBinom_mul_prod, qBinom_self,
      one_mul]
  · rw [min_eq_right hle, max_eq_left hle, Matrix.rankCount_eq_prod_mul_qBinom, qBinom_self,
      mul_one]

/-- When `|κ| ≤ |ι|`, the sphere of full-column-rank matrices around `A` has cardinality
`∏ i ∈ Finset.range |κ|, (|F| ^ |ι| - |F| ^ i)`. -/
theorem natCard_maxRank_bilinearFormsGraph_of_le (A : Matrix ι κ F)
    (hle : Fintype.card κ ≤ Fintype.card ι) :
    Nat.card {B : Matrix ι κ F // (bilinearFormsGraph F ι κ).dist A B = Fintype.card κ} =
      ∏ i ∈ Finset.range (Fintype.card κ),
        (Fintype.card F ^ Fintype.card ι - Fintype.card F ^ i) := by
  simpa [min_eq_right hle, max_eq_left hle] using natCard_maxRank_bilinearFormsGraph A

/-- Every vertex `A` in `bilinearFormsGraph F ι κ` over a finite field `F` has degree
`Matrix.rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) 1`. -/
@[simp]
theorem degree_bilinearFormsGraph (A : Matrix ι κ F) [(bilinearFormsGraph F ι κ).LocallyFinite] :
    (bilinearFormsGraph F ι κ).degree A =
      Matrix.rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) 1 := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  let e : (bilinearFormsGraph F ι κ).neighborSet A ≃
      {B : Matrix ι κ F // (bilinearFormsGraph F ι κ).dist A B = 1} :=
    { toFun := fun ⟨B, hB⟩ ↦ ⟨B, by
        rw [mem_neighborSet] at hB
        simpa [dist_bilinearFormsGraph] using (bilinearFormsGraph_adj A B).mp hB⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨B, by
        rw [mem_neighborSet, bilinearFormsGraph_adj]; simpa [dist_bilinearFormsGraph] using hB⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, natCard_distSphere_bilinearFormsGraph]

end FiniteFieldSpheres

/-- Over a finite field `F`, `bilinearFormsGraph F ι κ` is regular of degree
`Matrix.rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) 1`. -/
theorem isRegularOfDegree_bilinearFormsGraph (F ι κ : Type*) [Field F] [Fintype F] [Fintype ι]
    [Fintype κ] [(bilinearFormsGraph F ι κ).LocallyFinite] :
    (bilinearFormsGraph F ι κ).IsRegularOfDegree
      (Matrix.rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) 1) := fun A ↦
  degree_bilinearFormsGraph A

/-! ### 4. The $L$-Shaped Resolving Set and Metric Dimension Upper Bound -/

section LShapeResolvingSet

/-- The set of **$L$-shaped matrices** in `Matrix (Fin m) (Fin n) F`, consisting of all matrices
whose entries `(i, j)` vanish whenever `i.1 ≠ 0` and `j.1 ≠ 0`. -/
def lShapeMatrices (F : Type*) [Zero F] (m n : ℕ) : Set (Matrix (Fin m) (Fin n) F) :=
  {B | ∀ (i : Fin m) (j : Fin n), i.val ≠ 0 → j.val ≠ 0 → B i j = 0}

/-- Definitional expansion of `SimpleGraph.lShapeMatrices`. -/
theorem lShapeMatrices_def (F : Type*) [Zero F] (m n : ℕ) :
    lShapeMatrices F m n = {B | ∀ (i : Fin m) (j : Fin n), i.val ≠ 0 → j.val ≠ 0 → B i j = 0} := by
  rfl

/-- Membership characterization for `SimpleGraph.lShapeMatrices`. -/
theorem mem_lShapeMatrices {F : Type*} [Zero F] {m n : ℕ} {B : Matrix (Fin m) (Fin n) F} :
    B ∈ lShapeMatrices F m n ↔ ∀ (i : Fin m) (j : Fin n), i.val ≠ 0 → j.val ≠ 0 → B i j = 0 :=
  Iff.rfl

/-- Characterization of `SimpleGraph.lShapeMatrices` via `i ≠ 0` and `j ≠ 0` when `m, n ≥ 1`. -/
theorem mem_lShapeMatrices_iff_ne_zero {F : Type*} [Zero F] {m n : ℕ} [NeZero m] [NeZero n]
    {B : Matrix (Fin m) (Fin n) F} :
    B ∈ lShapeMatrices F m n ↔ ∀ (i : Fin m) (j : Fin n), i ≠ 0 → j ≠ 0 → B i j = 0 := by
  rw [mem_lShapeMatrices]
  exact ⟨fun h i j hi hj ↦ h i j (fun hv ↦ hi (Fin.ext (hv.trans (Fin.val_zero m).symm)))
      (fun hv ↦ hj (Fin.ext (hv.trans (Fin.val_zero n).symm))),
    fun h i j hi hj ↦ h i j (fun h0 ↦ hi (congrArg Fin.val h0))
      (fun h0 ↦ hj (congrArg Fin.val h0))⟩

private def finZeroSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ; invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by rcases x with a | _ <;> [exact congrArg Sum.inl (Subsingleton.elim 0 a); rfl]
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

private def equivLShapeMatricesSucc {F : Type*} [Zero F] (m' n' : ℕ) :
    lShapeMatrices F (m' + 1) (n' + 1) ≃ F × (Fin n' → F) × (Fin m' → F) where
  toFun B := (B.val 0 0, fun j ↦ B.val 0 j.succ, fun i ↦ B.val i.succ 0)
  invFun p := ⟨Matrix.of fun i j ↦
      Fin.cases (Fin.cases p.1 p.2.1 j) (fun i' ↦ Fin.cases (p.2.2 i') (fun _ ↦ 0) j) i,
    fun i j hi hj ↦ by
      obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hi)
      obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hj); rfl⟩
  left_inv B := Subtype.ext <| by
    ext i j; cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> rfl
    | succ i' => cases j using Fin.cases <;>
        [rfl; exact (B.property i'.succ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).symm]
  right_inv _ := rfl

/-- For `1 ≤ m` and `1 ≤ n`, `lShapeMatrices F m n` has cardinality `|F| ^ (m + n - 1)`. -/
theorem natCard_lShapeMatrices (F : Type*) [Zero F] [Fintype F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card (lShapeMatrices F m n) = Fintype.card F ^ (m + n - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.card_congr (equivLShapeMatricesSucc m' n'), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show m' + 1 + (n' + 1) - 1 = 1 + (n' + m') by omega, pow_add, pow_add, pow_one]

/-- The finset of $L$-shaped matrices in `Matrix (Fin m) (Fin n) F` when `F` is finite. -/
noncomputable def lShapeMatricesFinset (F : Type*) [Zero F] [Fintype F] (m n : ℕ) :
    Finset (Matrix (Fin m) (Fin n) F) := by
  classical
  exact Finset.univ.filter fun B ↦ ∀ (i : Fin m) (j : Fin n), i.val ≠ 0 → j.val ≠ 0 → B i j = 0

/-- Coercion of `lShapeMatricesFinset` to `Set` equals `lShapeMatrices`. -/
@[simp, grind =]
theorem coe_lShapeMatricesFinset (F : Type*) [Zero F] [Fintype F] (m n : ℕ) :
    (lShapeMatricesFinset F m n : Set (Matrix (Fin m) (Fin n) F)) = lShapeMatrices F m n := by
  classical ext B; simp [lShapeMatricesFinset, lShapeMatrices]

/-- For `1 ≤ m` and `1 ≤ n`, `(lShapeMatricesFinset F m n).card = |F| ^ (m + n - 1)`. -/
@[simp]
theorem card_lShapeMatricesFinset (F : Type*) [Zero F] [Fintype F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (lShapeMatricesFinset F m n).card = Fintype.card F ^ (m + n - 1) := by
  classical
  let e : lShapeMatricesFinset F m n ≃ lShapeMatrices F m n :=
    { toFun := fun ⟨B, hB⟩ ↦ ⟨B, coe_lShapeMatricesFinset F m n ▸ Finset.mem_coe.mpr hB⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨B, Finset.mem_coe.mp (coe_lShapeMatricesFinset F m n ▸ hB)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    natCard_lShapeMatrices F hm hn]

/-- `Set.ncard` form of `SimpleGraph.natCard_lShapeMatrices`. -/
theorem ncard_lShapeMatrices (F : Type*) [Zero F] [Fintype F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (lShapeMatrices F m n).ncard = Fintype.card F ^ (m + n - 1) := by
  rw [← coe_lShapeMatricesFinset F m n, Set.ncard_coe_finset, card_lShapeMatricesFinset F hm hn]

private def blockArrow {F : Type*} {m' n' : ℕ} (α : F) (u : Fin n' → F) (v' : Fin m' → F)
    (M : Matrix (Fin m') (Fin n') F) : Matrix (Fin 1 ⊕ Fin m') (Fin 1 ⊕ Fin n') F :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ α) (Matrix.replicateRow (Fin 1) u)
    (Matrix.replicateCol (Fin 1) v') M

private lemma blockArrow_transpose {F : Type*} {m' n' : ℕ} (α : F) (u : Fin n' → F)
    (v' : Fin m' → F) (M : Matrix (Fin m') (Fin n') F) :
    (blockArrow α u v' M)ᵀ = blockArrow α v' u Mᵀ := by
  rw [blockArrow, Matrix.fromBlocks_transpose, Matrix.transpose_replicateRow,
    Matrix.transpose_replicateCol]; rfl

private lemma lShape_blockArrow_mem {F : Type*} [Zero F] {m' n' : ℕ} (x : F) (y : Fin n' → F)
    (z : Fin m' → F) :
    ((blockArrow x y z 0).submatrix (finZeroSumEquiv m').symm (finZeroSumEquiv n').symm) ∈
      lShapeMatrices F (m' + 1) (n' + 1) := fun i j hi hj ↦ by
  obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hi)
  obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hj)
  simp [finZeroSumEquiv, blockArrow]

section BlockArrowRank

variable {F : Type*} [Field F]

private lemma rank_le_blockArrow {m' n' : ℕ} (α : F) (u : Fin n' → F) (v' : Fin m' → F)
    (M : Matrix (Fin m') (Fin n') F) : M.rank ≤ (blockArrow α u v' M).rank :=
  (show M = (blockArrow α u v' M).submatrix Sum.inr Sum.inr by ext i j; simp [blockArrow]) ▸
    Matrix.rank_submatrix_le _ _ _

private lemma rank_add_one_le_blockArrow_of_notMem_colRange {m' n' : ℕ} (α : F)
    (u : Fin n' → F) {v' : Fin m' → F} {M : Matrix (Fin m') (Fin n') F}
    (hv' : v' ∉ LinearMap.range M.mulVecLin) : M.rank + 1 ≤ (blockArrow α u v' M).rank := by
  let Bbot : Matrix (Fin m') (Fin 1 ⊕ Fin n') F := (blockArrow α u v' M).submatrix Sum.inr id
  have hBbot_le : Bbot.rank ≤ (blockArrow α u v' M).rank := Matrix.rank_submatrix_le _ _ _
  have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.range Bbot.mulVecLin := by
    rintro _ ⟨x, rfl⟩; exact ⟨Sum.elim 0 x, by ext i; simp [Bbot, blockArrow, Matrix.mulVec,
      dotProduct]⟩
  have hv'_mem : v' ∈ LinearMap.range Bbot.mulVecLin :=
    ⟨Sum.elim (fun _ ↦ 1) 0, by ext i; simp [Bbot, blockArrow, Matrix.mulVec, dotProduct]⟩
  have hlt : M.rank < Bbot.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hrange_le fun h ↦ hv' (h ▸ hv'_mem))
  omega

private lemma rank_add_one_le_blockArrow_of_notMem_rowRange {m' n' : ℕ} (α : F)
    {u : Fin n' → F} (v' : Fin m' → F) {M : Matrix (Fin m') (Fin n') F}
    (hu : u ∉ LinearMap.range Mᵀ.mulVecLin) : M.rank + 1 ≤ (blockArrow α u v' M).rank := by
  have h := rank_add_one_le_blockArrow_of_notMem_colRange (M := Mᵀ) α v' hu
  rwa [Matrix.rank_transpose, ← blockArrow_transpose, Matrix.rank_transpose] at h

private lemma rank_blockArrow_of_mem_ranges {m' n' : ℕ} (α : F) (c : Fin m' → F)
    (d : Fin n' → F) (M : Matrix (Fin m') (Fin n') F) :
    (blockArrow α (Mᵀ *ᵥ c) (M *ᵥ d) M).rank =
      M.rank + (by classical exact if α = c ⬝ᵥ (M *ᵥ d) then 0 else 1) := by
  classical
  let L : Matrix (Fin 1 ⊕ Fin m') (Fin 1 ⊕ Fin m') F :=
    Matrix.blockUpperShear (-(Matrix.replicateRow (Fin 1) c))
  let R : Matrix (Fin 1 ⊕ Fin n') (Fin 1 ⊕ Fin n') F :=
    Matrix.blockLowerShear (-(Matrix.replicateCol (Fin 1) d))
  have hLdet : IsUnit L.det := by rw [Matrix.det_blockUpperShear]; exact isUnit_one
  have hRdet : IsUnit R.det := by rw [Matrix.det_blockLowerShear]; exact isUnit_one
  have hmul : L * blockArrow α (Mᵀ *ᵥ c) (M *ᵥ d) M * R =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ α - c ⬝ᵥ (M *ᵥ d)) 0 0 M := by
    have h1 : Matrix.replicateRow (Fin 1) (Mᵀ *ᵥ c) = Matrix.replicateRow (Fin 1) c * M := by
      rw [← Matrix.replicateRow_vecMul, Matrix.mulVec_transpose]
    have h2 : Matrix.replicateCol (Fin 1) (M *ᵥ d) = M * Matrix.replicateCol (Fin 1) d :=
      Matrix.replicateCol_mulVec M d
    have h3 : Matrix.replicateRow (Fin 1) c * Matrix.replicateCol (Fin 1) (M *ᵥ d) =
        Matrix.of fun _ _ : Fin 1 ↦ c ⬝ᵥ (M *ᵥ d) := by
      ext _ _; simp [Matrix.mul_apply, dotProduct]
    simp only [L, R, Matrix.blockUpperShear_def, Matrix.blockLowerShear_def, blockArrow,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, zero_add]
    rw [← h1, ← h2]; simp only [add_neg_cancel, Matrix.zero_mul, h3]
    congr 1; ext _ _; simp [sub_eq_add_neg]
  rw [show (blockArrow α (Mᵀ *ᵥ c) (M *ᵥ d) M).rank =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ α - c ⬝ᵥ (M *ᵥ d)) 0 0 M).rank by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hRdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hLdet], Matrix.rank_fromBlocks_zero]
  split_ifs with hα
  · rw [add_zero, sub_eq_zero.mpr hα, show (Matrix.of fun _ _ : Fin 1 ↦ (0 : F)) = 0 from rfl,
      Matrix.rank_zero, zero_add]
  · have hdet1 : (Matrix.of fun _ _ : Fin 1 ↦ α - c ⬝ᵥ (M *ᵥ d)).det ≠ 0 := by
      simpa [Matrix.det_fin_one, sub_ne_zero] using hα
    rw [show (Matrix.of fun _ _ : Fin 1 ↦ α - c ⬝ᵥ (M *ᵥ d)).rank = 1 by
      simpa using Matrix.rank_of_det_ne_zero hdet1, Nat.add_comm]

private lemma rank_blockArrow_eq_iff {m' n' : ℕ} (α : F) (u : Fin n' → F) (v' : Fin m' → F)
    (M : Matrix (Fin m') (Fin n') F) :
    (blockArrow α u v' M).rank = M.rank ↔
      ∃ c d, Mᵀ *ᵥ c = u ∧ M *ᵥ d = v' ∧ α = c ⬝ᵥ (M *ᵥ d) := by
  classical
  constructor
  · intro hrank
    have hu : u ∈ LinearMap.range Mᵀ.mulVecLin := by
      by_contra hnot; have := rank_add_one_le_blockArrow_of_notMem_rowRange α v' hnot; omega
    have hv' : v' ∈ LinearMap.range M.mulVecLin := by
      by_contra hnot; have := rank_add_one_le_blockArrow_of_notMem_colRange α u hnot; omega
    obtain ⟨c, hc⟩ := hu; obtain ⟨d, hd⟩ := hv'
    change Mᵀ *ᵥ c = u at hc; change M *ᵥ d = v' at hd
    have hmem := rank_blockArrow_of_mem_ranges α c d M
    rw [← hc, ← hd] at hrank; rw [hrank] at hmem
    exact ⟨c, d, hc, hd, by split_ifs at hmem with hdot <;> [exact hdot; omega]⟩
  · rintro ⟨c, d, rfl, rfl, rfl⟩; rw [rank_blockArrow_of_mem_ranges]; simp

end BlockArrowRank

/-- For all `m, n ≥ 1` and any field `F`, the $L$-shaped matrices `lShapeMatrices F m n` form a
metric generator (resolving set) of `bilinearFormsGraph F (Fin m) (Fin n)`. -/
theorem isMetricGenerator_lShapeMatrices {F : Type*} [Field F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bilinearFormsGraph F (Fin m) (Fin n)).IsMetricGenerator (lShapeMatrices F m n) := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [(connected_bilinearFormsGraph F (Fin (m' + 1)) (Fin (n' + 1))).isMetricGenerator_iff_dist]
  intro A₁ A₂; contrapose!; intro hdist
  let a₁ := A₁ 0 0; let w₁ : Fin n' → F := fun j ↦ A₁ 0 j.succ
  let v₁ : Fin m' → F := fun i ↦ A₁ i.succ 0
  let M₁ : Matrix (Fin m') (Fin n') F := Matrix.of fun i j ↦ A₁ i.succ j.succ
  let a₂ := A₂ 0 0; let w₂ : Fin n' → F := fun j ↦ A₂ 0 j.succ
  let v₂ : Fin m' → F := fun i ↦ A₂ i.succ 0
  let M₂ : Matrix (Fin m') (Fin n') F := Matrix.of fun i j ↦ A₂ i.succ j.succ
  have hrank_eq : ∀ (x : F) (y : Fin n' → F) (z : Fin m' → F),
      (blockArrow (a₁ - x) (w₁ - y) (v₁ - z) M₁).rank =
        (blockArrow (a₂ - x) (w₂ - y) (v₂ - z) M₂).rank := fun x y z ↦ by
    let B := (blockArrow x y z 0).submatrix (finZeroSumEquiv m').symm (finZeroSumEquiv n').symm
    have hd := hdist B (lShape_blockArrow_mem x y z)
    rw [dist_bilinearFormsGraph, dist_bilinearFormsGraph] at hd
    have hA1 : (A₁ - B).rank = (blockArrow (a₁ - x) (w₁ - y) (v₁ - z) M₁).rank := by
      rw [← Matrix.rank_submatrix (A₁ - B) (finZeroSumEquiv m') (finZeroSumEquiv n')]
      congr 1; ext (i | i) (j | j) <;> simp [B, finZeroSumEquiv, blockArrow, a₁, w₁, v₁, M₁]
    have hA2 : (A₂ - B).rank = (blockArrow (a₂ - x) (w₂ - y) (v₂ - z) M₂).rank := by
      rw [← Matrix.rank_submatrix (A₂ - B) (finZeroSumEquiv m') (finZeroSumEquiv n')]
      congr 1; ext (i | i) (j | j) <;> simp [B, finZeroSumEquiv, blockArrow, a₂, w₂, v₂, M₂]
    rwa [← neg_sub A₁ B, Matrix.rank_neg, hA1, ← neg_sub A₂ B, Matrix.rank_neg, hA2] at hd
  have hle_rank : ∀ {a₁' a₂' : F} {w₁' w₂' : Fin n' → F} {v₁' v₂' : Fin m' → F}
      {M₁' M₂' : Matrix (Fin m') (Fin n') F},
      (∀ x y z, (blockArrow (a₁' - x) (w₁' - y) (v₁' - z) M₁').rank =
        (blockArrow (a₂' - x) (w₂' - y) (v₂' - z) M₂').rank) → M₂'.rank ≤ M₁'.rank :=
    fun {a₁' a₂' w₁' w₂' v₁' v₂' M₁' M₂'} heq ↦ by
      have h1 := rank_le_blockArrow (a₂' - a₁') (w₂' - w₁') (v₂' - v₁') M₂'
      have h0 : (blockArrow (0 : F) 0 0 M₁').rank = M₁'.rank :=
        (rank_blockArrow_eq_iff _ _ _ _).mpr ⟨0, 0, by simp, by simp, by simp⟩
      rw [← heq a₁' w₁' v₁', sub_self, sub_self, sub_self, h0] at h1; exact h1
  have hM_rank : M₁.rank = M₂.rank :=
    le_antisymm (hle_rank fun x y z ↦ (hrank_eq x y z).symm) (hle_rank hrank_eq)
  have hspan_mem : ∀ {a₁' a₂' : F} {w₁' w₂' y : Fin n' → F} {v₁' v₂' z : Fin m' → F}
      {M₁' M₂' : Matrix (Fin m') (Fin n') F}, M₁'.rank = M₂'.rank →
      (∀ x, (blockArrow (a₁' - x) (w₁' - y) (v₁' - z) M₁').rank =
        (blockArrow (a₂' - x) (w₂' - y) (v₂' - z) M₂').rank) →
      w₁' - y ∈ LinearMap.range M₁'ᵀ.mulVecLin ∧ v₁' - z ∈ LinearMap.range M₁'.mulVecLin →
      w₂' - y ∈ LinearMap.range M₂'ᵀ.mulVecLin ∧ v₂' - z ∈ LinearMap.range M₂'.mulVecLin := by
    rintro a₁' a₂' w₁' w₂' y v₁' v₂' z M₁' M₂' hrk heq ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    have h1 : (blockArrow (a₁' - (a₁' - c ⬝ᵥ (M₁' *ᵥ d))) (w₁' - y) (v₁' - z) M₁').rank =
        M₁'.rank := (rank_blockArrow_eq_iff _ _ _ _).mpr ⟨c, d, hc, hd, by ring⟩
    rw [heq, hrk, rank_blockArrow_eq_iff] at h1
    obtain ⟨c₂, d₂, hc₂, hd₂, -⟩ := h1; exact ⟨⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩
  have hspan_iff : ∀ y z,
      (w₁ - y ∈ LinearMap.range M₁ᵀ.mulVecLin ∧ v₁ - z ∈ LinearMap.range M₁.mulVecLin) ↔
        (w₂ - y ∈ LinearMap.range M₂ᵀ.mulVecLin ∧ v₂ - z ∈ LinearMap.range M₂.mulVecLin) :=
    fun y z ↦ ⟨hspan_mem hM_rank (hrank_eq · y z),
      hspan_mem hM_rank.symm (fun x ↦ (hrank_eq x y z).symm)⟩
  obtain ⟨hdw_mem₂, hdv_mem₂⟩ :
      w₂ - w₁ ∈ LinearMap.range M₂ᵀ.mulVecLin ∧ v₂ - v₁ ∈ LinearMap.range M₂.mulVecLin := by
    simpa using (hspan_iff w₁ v₁).mp ⟨by simp, by simp⟩
  obtain ⟨hdw_mem₁, hdv_mem₁⟩ :
      w₁ - w₂ ∈ LinearMap.range M₁ᵀ.mulVecLin ∧ v₁ - v₂ ∈ LinearMap.range M₁.mulVecLin := by
    simpa using (hspan_iff w₂ v₂).mpr ⟨by simp, by simp⟩
  have hrow_eq : LinearMap.range M₁ᵀ.mulVecLin = LinearMap.range M₂ᵀ.mulVecLin := by
    refine le_antisymm ?_ ?_ <;> intro u hu
    · have h := (hspan_iff (w₁ - u) v₁).mp ⟨by simpa using hu, by simp⟩
      exact (show u = w₂ - (w₁ - u) - (w₂ - w₁) by abel) ▸
        (LinearMap.range M₂ᵀ.mulVecLin).sub_mem h.1 hdw_mem₂
    · have h := (hspan_iff (w₂ - u) v₂).mpr ⟨by simpa using hu, by simp⟩
      exact (show u = w₁ - (w₂ - u) - (w₁ - w₂) by abel) ▸
        (LinearMap.range M₁ᵀ.mulVecLin).sub_mem h.1 hdw_mem₁
  have hcol_eq : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin := by
    refine le_antisymm ?_ ?_ <;> intro v' hv'
    · have h := (hspan_iff w₁ (v₁ - v')).mp ⟨by simp, by simpa using hv'⟩
      exact (show v' = v₂ - (v₁ - v') - (v₂ - v₁) by abel) ▸
        (LinearMap.range M₂.mulVecLin).sub_mem h.2 hdv_mem₂
    · have h := (hspan_iff w₂ (v₂ - v')).mpr ⟨by simp, by simpa using hv'⟩
      exact (show v' = v₁ - (v₂ - v') - (v₁ - v₂) by abel) ▸
        (LinearMap.range M₁.mulVecLin).sub_mem h.2 hdv_mem₁
  obtain ⟨c₀, hc₀⟩ := hdw_mem₂; change M₂ᵀ *ᵥ c₀ = w₂ - w₁ at hc₀
  obtain ⟨d₀, hd₀⟩ := hdv_mem₂; change M₂ *ᵥ d₀ = v₂ - v₁ at hd₀
  have hc_dot : ∀ c' : Fin m' → F, a₂ - a₁ = c' ⬝ᵥ (v₂ - v₁) := fun c' ↦ by
    obtain ⟨c, hc⟩ : M₂ᵀ *ᵥ c' - M₂ᵀ *ᵥ c₀ ∈ LinearMap.range M₁ᵀ.mulVecLin :=
      hrow_eq ▸ ⟨c' - c₀, by change M₂ᵀ *ᵥ (c' - c₀) = _; rw [Matrix.mulVec_sub]⟩
    change M₁ᵀ *ᵥ c = M₂ᵀ *ᵥ c' - M₂ᵀ *ᵥ c₀ at hc
    have hrank1 : (blockArrow (a₁ - a₁) (w₁ - (w₁ - M₁ᵀ *ᵥ c)) (v₁ - v₁) M₁).rank = M₁.rank :=
      (rank_blockArrow_eq_iff _ _ _ _).mpr ⟨c, 0, by simp, by simp, by simp⟩
    rw [hrank_eq, hM_rank, show w₂ - (w₁ - M₁ᵀ *ᵥ c) = M₂ᵀ *ᵥ c' by rw [hc, hc₀]; abel,
      show v₂ - v₁ = M₂ *ᵥ d₀ from hd₀.symm] at hrank1
    have hev := rank_blockArrow_of_mem_ranges (a₂ - a₁) c' d₀ M₂
    rw [hrank1] at hev; split_ifs at hev with hdot <;> [rwa [hd₀] at hdot; omega]
  have ha_eq : a₁ = a₂ := by
    have h0 := hc_dot 0; simp only [zero_dotProduct] at h0; exact (sub_eq_zero.mp h0).symm
  have hv_eq : v₁ = v₂ := by
    ext i; have hi := hc_dot (Pi.single i 1)
    rw [ha_eq, sub_self, single_dotProduct, one_mul] at hi; exact (sub_eq_zero.mp hi.symm).symm
  have hd_dot : ∀ d' : Fin n' → F, (w₂ - w₁) ⬝ᵥ d' = 0 := fun d' ↦ by
    obtain ⟨d, hd⟩ : M₂ *ᵥ d' - M₂ *ᵥ d₀ ∈ LinearMap.range M₁.mulVecLin :=
      hcol_eq ▸ ⟨d' - d₀, by change M₂ *ᵥ (d' - d₀) = _; rw [Matrix.mulVec_sub]⟩
    change M₁ *ᵥ d = M₂ *ᵥ d' - M₂ *ᵥ d₀ at hd
    have hrank1 : (blockArrow (a₁ - a₁) (w₁ - w₁) (v₁ - (v₁ - M₁ *ᵥ d)) M₁).rank = M₁.rank :=
      (rank_blockArrow_eq_iff _ _ _ _).mpr ⟨0, d, by simp, by simp, by simp⟩
    rw [hrank_eq, hM_rank, show w₂ - w₁ = M₂ᵀ *ᵥ c₀ from hc₀.symm,
      show v₂ - (v₁ - M₁ *ᵥ d) = M₂ *ᵥ d' by rw [hd, hd₀]; abel, ha_eq, sub_self] at hrank1
    have hev := rank_blockArrow_of_mem_ranges (0 : F) c₀ d' M₂; rw [hrank1] at hev
    have hdot : (0 : F) = c₀ ⬝ᵥ (M₂ *ᵥ d') := by split_ifs at hev with h <;> [exact h; omega]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc₀] at hdot; exact hdot.symm
  have hw_eq : w₁ = w₂ := by
    ext j; have hj := hd_dot (Pi.single j 1)
    rw [dotProduct_single, mul_one] at hj; exact (sub_eq_zero.mp hj).symm
  have hM_eq : M₁ = M₂ := by
    ext i j
    have hij : ∀ (c : Fin m' → F) (d : Fin n' → F), c ⬝ᵥ (M₁ *ᵥ d) = c ⬝ᵥ (M₂ *ᵥ d) := by
      intro c d
      obtain ⟨c', hc'⟩ : M₁ᵀ *ᵥ c ∈ LinearMap.range M₂ᵀ.mulVecLin := hrow_eq ▸ ⟨c, rfl⟩
      obtain ⟨d', hd'⟩ : M₂ *ᵥ d ∈ LinearMap.range M₁.mulVecLin := hcol_eq ▸ ⟨d, rfl⟩
      change M₂ᵀ *ᵥ c' = M₁ᵀ *ᵥ c at hc'; change M₁ *ᵥ d' = M₂ *ᵥ d at hd'
      let x := a₁ - c ⬝ᵥ (M₁ *ᵥ d'); let y := w₁ - M₁ᵀ *ᵥ c; let z := v₁ - M₁ *ᵥ d'
      have h1 : (blockArrow (a₁ - x) (w₁ - y) (v₁ - z) M₁).rank = M₁.rank :=
        (rank_blockArrow_eq_iff _ _ _ _).mpr ⟨c, d', by simp [y], by simp [z], by simp [x]⟩
      have h2eq : blockArrow (a₂ - x) (w₂ - y) (v₂ - z) M₂ =
          blockArrow (a₂ - x) (M₂ᵀ *ᵥ c') (M₂ *ᵥ d) M₂ := by
        congr 1
        · rw [← hw_eq]; change w₁ - (w₁ - M₁ᵀ *ᵥ c) = _; rw [sub_sub_cancel]; exact hc'.symm
        · rw [← hv_eq]; change v₁ - (v₁ - M₁ *ᵥ d') = M₂ *ᵥ d; rw [sub_sub_cancel]; exact hd'
      rw [hrank_eq, hM_rank, h2eq] at h1
      have hev := rank_blockArrow_of_mem_ranges (a₂ - x) c' d M₂; rw [h1] at hev
      have hdot : a₂ - x = c' ⬝ᵥ (M₂ *ᵥ d) := by split_ifs at hev with h <;> [exact h; omega]
      have hL : a₂ - x = c ⬝ᵥ (M₂ *ᵥ d) := by
        rw [← ha_eq]; dsimp only [x]; rw [sub_sub_cancel]; exact congrArg (c ⬝ᵥ ·) hd'
      have hR : c' ⬝ᵥ (M₂ *ᵥ d) = c ⬝ᵥ (M₁ *ᵥ d) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc', Matrix.mulVec_transpose,
          ← Matrix.dotProduct_mulVec]
      exact (hL.symm.trans (hdot.trans hR)).symm
    simpa [Matrix.mulVec_single, single_dotProduct] using hij (Pi.single i 1) (Pi.single j 1)
  ext i j; cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> [exact ha_eq; exact congrFun hw_eq _]
  | succ _ =>
    cases j using Fin.cases <;> [exact congrFun hv_eq _; exact congrFun (congrFun hM_eq _) _]

/-- **Upper bound on metric dimension of bilinear forms graphs**: over any finite field `F` of
order `q := Fintype.card F` and for all `1 ≤ m`, `1 ≤ n`,
`(bilinearFormsGraph F (Fin m) (Fin n)).metricDim ≤ q ^ (m + n - 1)`. -/
theorem metricDim_bilinearFormsGraph_le {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bilinearFormsGraph F (Fin m) (Fin n)).metricDim ≤ Fintype.card F ^ (m + n - 1) := by
  classical
  exact (metricDim_le_of_isMetricGenerator <|
    coe_lShapeMatricesFinset F m n ▸ isMetricGenerator_lShapeMatrices hm hn).trans_eq
    (card_lShapeMatricesFinset F hm hn)

/-- Exact metric dimension of any finite complete graph `⊤` on a nonempty vertex type `V`:
`(⊤ : SimpleGraph V).metricDim = Fintype.card V - 1`. -/
theorem metricDim_top_eq {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).metricDim = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  apply le_antisymm
  · have hgen : (⊤ : SimpleGraph V).IsMetricGenerator
        ((Finset.univ.erase v₀ : Finset V) : Set V) := fun x y hxy ↦ by
      by_cases hx : x = v₀
      · subst hx; exact ⟨y, by simp [hxy.symm], by simp [edist_top_of_ne hxy.symm]⟩
      · exact ⟨x, by simp [hx], by simp [(edist_pos_of_ne hxy).ne]⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
      metricDim_le_of_isMetricGenerator hgen
  · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_metricDim
    have hcompl : (Finset.univ \ S).card ≤ 1 := by
      rw [Finset.card_le_one]; intro x hx y hy; by_contra hne; obtain ⟨w, hw, hdiff⟩ := hS hne
      have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hw)
      have hwy : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hw)
      exact hdiff (by simp [edist_top_of_ne hwx, edist_top_of_ne hwy])
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at hsum; omega

/-- Exact metric dimension of `1 × n` bilinear forms graphs: `metricDim = |F| ^ n - 1`. -/
theorem metricDim_bilinearFormsGraph_fin_one_left {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (bilinearFormsGraph F (Fin 1) (Fin n)).metricDim = Fintype.card F ^ n - 1 := by
  rw [bilinearFormsGraph_fin_one_left_eq_top, metricDim_top_eq]
  exact congrArg (· - 1) (by change Fintype.card (Fin 1 → Fin n → F) = _; simp)

/-- Exact metric dimension of `m × 1` bilinear forms graphs: `metricDim = |F| ^ m - 1`. -/
theorem metricDim_bilinearFormsGraph_fin_one_right {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    (bilinearFormsGraph F (Fin m) (Fin 1)).metricDim = Fintype.card F ^ m - 1 := by
  rw [bilinearFormsGraph_fin_one_right_eq_top, metricDim_top_eq]
  exact congrArg (· - 1) (by change Fintype.card (Fin m → Fin 1 → F) = _; simp)

end LShapeResolvingSet

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `H₂(1, 2)`: `lShapeMatrices (ZMod 2) 1 2` is a metric generator. -/
theorem isMetricGenerator_lShapeMatrices_zmod_two_one_two :
    Nontrivial (Matrix (Fin 1) (Fin 2) (ZMod 2)) ∧
      (bilinearFormsGraph (ZMod 2) (Fin 1) (Fin 2)).IsMetricGenerator
        (lShapeMatrices (ZMod 2) 1 2) :=
  ⟨⟨⟨0, Matrix.single 0 0 1, fun h ↦ by simpa [Matrix.single] using congrFun (congrFun h 0) 0⟩⟩,
    isMetricGenerator_lShapeMatrices le_rfl (by decide)⟩

/-- Exact metric dimension witness on `H₂(1, 2)`: `metricDim = 3 < 2 ^ (1 + 2 - 1) = 4`. -/
theorem metricDim_bilinearFormsGraph_zmod_two_one_two :
    (bilinearFormsGraph (ZMod 2) (Fin 1) (Fin 2)).metricDim = 3 := by
  rw [metricDim_bilinearFormsGraph_fin_one_left, ZMod.card]; decide

/-- Non-vacuity witness on `H₂(2, 2)`: `lShapeMatrices (ZMod 2) 2 2` is an `8`-element metric
generator. -/
theorem isMetricGenerator_lShapeMatrices_zmod_two_two_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).IsMetricGenerator
        (lShapeMatrices (ZMod 2) 2 2) :=
  ⟨⟨⟨0, Matrix.single 0 0 1, fun h ↦ by simpa [Matrix.single] using congrFun (congrFun h 0) 0⟩⟩,
    isMetricGenerator_lShapeMatrices (by decide) (by decide)⟩

/-- Diameter witness on `H₂(2, 2)`: `diam = 2`. -/
theorem diam_bilinearFormsGraph_zmod_two_two_two :
    (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).diam = 2 := by
  rw [diam_bilinearFormsGraph, Fintype.card_fin, min_self]

/-- Distance-sphere cardinality witnesses on `H₂(2, 2)` around `0`: sizes `1, 9, 6`. -/
theorem natCard_distSphere_bilinearFormsGraph_zmod_two_two_two :
    Nat.card {B : Matrix (Fin 2) (Fin 2) (ZMod 2) //
        (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).dist 0 B = 0} = 1 ∧
      Nat.card {B : Matrix (Fin 2) (Fin 2) (ZMod 2) //
          (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).dist 0 B = 1} = 9 ∧
      Nat.card {B : Matrix (Fin 2) (Fin 2) (ZMod 2) //
          (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).dist 0 B = 2} = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [natCard_distSphere_bilinearFormsGraph, ZMod.card, Fintype.card_fin]; decide)

/-- Pigeonhole lower bound `4 ≤ (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).metricDim`. -/
theorem four_le_metricDim_bilinearFormsGraph_zmod_two_two_two :
    4 ≤ (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).metricDim := by
  classical
  let G := bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [← hcard]; by_contra! hlt
  let code : {x : Matrix (Fin 2) (Fin 2) (ZMod 2) // x ∉ S} → (S → Bool) :=
    fun x v ↦ decide (G.dist v.val x.val = 1)
  have hcode_inj : Function.Injective code := fun x y hxy ↦ Subtype.ext <| by
    by_contra hne
    obtain ⟨v, hv, hne_dist⟩ :=
      (connected_bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).isMetricGenerator_iff_dist
        (S : Set _) |>.mp hS hne
    change G.dist v x.val ≠ G.dist v y.val at hne_dist
    have hbd : ∀ z ∉ S, G.dist v z = 1 ∨ G.dist v z = 2 := fun z hz ↦ by
      have hp : 0 < G.dist v z :=
        (connected_bilinearFormsGraph _ _ _).pos_dist_of_ne (fun h ↦ hz (h ▸ hv))
      have hl : G.dist v z ≤ 2 := by
        simpa [G, dist_bilinearFormsGraph] using (v - z).rank_le_width
      omega
    have hx := hbd x.val x.property; have hy := hbd y.val y.property
    have hiff : G.dist v x.val = 1 ↔ G.dist v y.val = 1 := by
      simpa only [code, decide_eq_decide] using congrFun hxy ⟨v, hv⟩
    omega
  have hcard_le := Fintype.card_le_of_injective code hcode_inj
  have htot : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
    change Fintype.card (Fin 2 → Fin 2 → ZMod 2) = 16; simp [ZMod.card]
  rw [Fintype.card_subtype_compl, htot, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] at hcard_le
  have hbad : 2 ^ S.card ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : S.card ≤ 3)
  omega

/-- Upper bound witness on `H₂(2, 2)`: `metricDim ≤ 8`. -/
theorem metricDim_bilinearFormsGraph_zmod_two_two_two_le :
    (bilinearFormsGraph (ZMod 2) (Fin 2) (Fin 2)).metricDim ≤ 8 := by
  simpa [ZMod.card] using
    metricDim_bilinearFormsGraph_le (F := ZMod 2) (m := 2) (n := 2) (by decide) (by decide)

end Witnesses

end SimpleGraph
