module

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(r, λ)`-Designs, Difference Matrices, and Tile Pasting

This module develops $(r, \lambda)$-designs via their $\{0, 1\}$-valued block-point incidence
matrices, generalized difference matrices over finite additive groups, left- and abelian
column-shift invariance, the prime-power Galois field multiplication difference matrix construction,
row-shifted tile matrices and tile pasting along difference matrices, the Kronecker block-Gram
inner-product theorem for pasted designs (yielding both $(r', \lambda')$-designs and group
divisible designs), and concrete positive and negative witnesses.

## Main declarations

- **$(r, \lambda)$-designs (`BlockDesign`)**:
  - `BlockDesign.IsRLambdaDesign`, `BlockDesign.isRLambdaDesign_def`,
    `BlockDesign.isRLambdaDesign_iff`, `BlockDesign.IsRLambdaDesign.transpose_mul_eq`,
    `BlockDesign.isRLambdaDesign_of_transpose_mul_eq`: matrix characterization of
    $(r, \lambda)$-designs via $H^\top H = (r - \lambda) I + \lambda J$.
  - `BlockDesign.incidenceMatrix`, `BlockDesign.isRLambdaDesign_incidenceMatrix_of_blocks`,
    `BlockDesign.isRLambdaDesign_of_isBIBD`, `BlockDesign.isRLambdaDesign_of_finset_isBIBD`:
    bridges from indexed block families, `BlockIncidence.IsBIBD`, and `Finset.IsBIBD`.
  - `BlockDesign.IsRLambdaDesign.sum_transpose_mul_eq_of_partition`,
    `BlockDesign.IsRLambdaDesign.sum_transpose_mul_eq_sigma`: Gram-matrix decomposition across
    block partitions.
- **Difference matrices & prime-power constructions (`Matrix`)**:
  - `Matrix.IsDifferenceMatrix`, `Matrix.isDifferenceMatrix_def`,
    `Matrix.isDifferenceMatrix_iff`, `Matrix.isDifferenceMatrix_iff_multiset`,
    `Matrix.IsDifferenceMatrix.map_sub_eq_nsmul`: difference matrices of index $\eta$ over finite
    additive groups.
  - `Matrix.IsDifferenceMatrix.shiftColFun_left`, `Matrix.IsDifferenceMatrix.shiftCol_left`,
    `Matrix.IsDifferenceMatrix.add_colFun`, `Matrix.IsDifferenceMatrix.add_col`,
    `Matrix.IsDifferenceMatrix.submatrix`: column-shift invariance and reindexing.
  - `Matrix.galoisFieldMulDM`, `Matrix.isDifferenceMatrix_mul_of_divisionRing`,
    `Matrix.isDifferenceMatrix_galoisFieldMulDM`, `Matrix.exists_isDifferenceMatrix_of_isPrimePow`:
    prime-power $(q, q; 1)$-difference matrices from finite division rings and `GaloisField`.
- **Tile matrices, pasting & block-Gram theorems (`Matrix`, `BlockDesign`)**:
  - `Matrix.tileMatrix`, `Matrix.tileMatrix_def`, `Matrix.tileMatrix_apply`,
    `Matrix.tileMatrix_transpose_mul_self`, `Matrix.tileMatrix_transpose_mul_shift`,
    `Matrix.sum_tileMatrix_transpose_mul`: row-shifted tile matrices and their Gram identities.
  - `Matrix.pasteTiles`, `Matrix.pasteTiles_def`, `Matrix.pasteTiles_apply`,
    `Matrix.pasteTilesColBlock`, `Matrix.pasteTilesColBlock_def`,
    `Matrix.pasteTilesColBlock_apply`: difference-matrix pasting of shifted tiles and column
    blocks.
  - `BlockDesign.IsRLambdaDesign.pasteTilesColBlock_transpose_mul_self`,
    `BlockDesign.IsRLambdaDesign.pasteTilesColBlock_transpose_mul_of_ne`,
    `BlockDesign.IsRLambdaDesign.pasteTiles_transpose_mul_eq`,
    `BlockDesign.IsRLambdaDesign.isRLambdaDesign_pasteTiles_of_eq`,
    `BlockDesign.IsRLambdaDesign.isGroupDivisibleDesign_pasteTiles_transpose`: block-wise and
    Kronecker inner-product theorems for `Matrix.pasteTiles`, plus derived $(r', \lambda')$-design
    and group divisible design criteria.
- **Concrete witnesses (`Matrix`, `BlockDesign`)**:
  - `Matrix.zmodTwoMulDM`, `Matrix.isDifferenceMatrix_zmodTwoMulDM`,
    `Matrix.zmodTwoColConst`, `Matrix.not_isDifferenceMatrix_zmodTwoColConst`,
    `BlockDesign.fanoLines`, `BlockDesign.isRLambdaDesign_fanoLines`,
    `BlockDesign.isGroupDivisibleDesign_fanoPaste`: $(2, 2; 1)$-DM and non-DM over $\mathbb{Z}/2$,
    Fano $(3, 1)$-design, and pasted $(21, 21; 7, 9; 7, 7)$-GDD witnesses.

## References

* Shoko Chisaki, Ryoh Fuji-Hara, Nobuko Miyamoto, *GDD type Spanning Bipartite Block Designs*,
  arXiv:2308.16402 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Kronecker Matrix

/-! ### Section 1: `(r, λ)`-Designs -/

namespace BlockDesign

section RLambdaDesign

variable {B V : Type*}

/-- A $\{0, 1\}$-valued block-by-point matrix $H \in \mathrm{Mat}_{B \times V}(\mathbb{R})$ is an
$(r, \lambda)$-*design* (`BlockDesign.IsRLambdaDesign`) if every point column sums to $r$ and any
two distinct point columns have inner product $\lambda$. -/
@[expose] def IsRLambdaDesign [Fintype B] (H : Matrix B V ℝ) (r lam : ℕ) : Prop :=
  AssociationScheme.IsZeroOneMatrix H ∧ (∀ v : V, ∑ i : B, H i v = r) ∧
    ∀ u v : V, u ≠ v → (Hᵀ * H) u v = lam

/-- Definitional unfolding of `BlockDesign.IsRLambdaDesign`. -/
lemma isRLambdaDesign_def [Fintype B] (H : Matrix B V ℝ) (r lam : ℕ) :
    IsRLambdaDesign H r lam ↔
      AssociationScheme.IsZeroOneMatrix H ∧ (∀ v : V, ∑ i : B, H i v = r) ∧
        ∀ u v : V, u ≠ v → (Hᵀ * H) u v = lam :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsRLambdaDesign`. -/
@[simp, grind =]
lemma isRLambdaDesign_iff [Fintype B] {H : Matrix B V ℝ} {r lam : ℕ} :
    IsRLambdaDesign H r lam ↔
      AssociationScheme.IsZeroOneMatrix H ∧ (∀ v : V, ∑ i : B, H i v = r) ∧
        ∀ u v : V, u ≠ v → (Hᵀ * H) u v = lam :=
  Iff.rfl

/-- Every entry of an $(r, \lambda)$-design incidence matrix lies in $\{0, 1\}$. -/
lemma IsRLambdaDesign.isZeroOne [Fintype B] {H : Matrix B V ℝ} {r lam : ℕ}
    (hH : IsRLambdaDesign H r lam) : AssociationScheme.IsZeroOneMatrix H :=
  hH.1

/-- Every column of an $(r, \lambda)$-design incidence matrix sums to $r$. -/
lemma IsRLambdaDesign.col_sum [Fintype B] {H : Matrix B V ℝ} {r lam : ℕ}
    (hH : IsRLambdaDesign H r lam) (v : V) : ∑ i : B, H i v = r :=
  hH.2.1 v

/-- Distinct columns $u \ne v$ of an $(r, \lambda)$-design have inner product $\lambda$. -/
lemma IsRLambdaDesign.transpose_mul_of_ne [Fintype B] {H : Matrix B V ℝ} {r lam : ℕ}
    (hH : IsRLambdaDesign H r lam) {u v : V} (huv : u ≠ v) : (Hᵀ * H) u v = lam :=
  hH.2.2 u v huv

/-- Every diagonal entry of $H^\top H$ for an $(r, \lambda)$-design equals $r$. -/
lemma IsRLambdaDesign.transpose_mul_diag [Fintype B] {H : Matrix B V ℝ} {r lam : ℕ}
    (hH : IsRLambdaDesign H r lam) (v : V) : (Hᵀ * H) v v = r := by
  calc
    (Hᵀ * H) v v = ∑ i : B, H i v * H i v := by simp [Matrix.mul_apply]
    _ = ∑ i : B, H i v := Finset.sum_congr rfl fun i _ ↦ hH.isZeroOne.mul_self_entry i v
    _ = r := hH.col_sum v

/-- Fundamental Gram identity for an $(r, \lambda)$-design:
$H^\top H = (r - \lambda) I + \lambda J$. -/
theorem IsRLambdaDesign.transpose_mul_eq [Fintype B] [DecidableEq V]
    {H : Matrix B V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam) :
    Hᵀ * H =
      ((r : ℝ) - lam) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • AssociationScheme.allOnes V ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [hH.transpose_mul_diag u]
  · simp [hH.transpose_mul_of_ne huv, huv]

/-- Equivalent form of the Gram identity for an $(r, \lambda)$-design:
$H^\top H = r I + \lambda (J - I)$. -/
lemma IsRLambdaDesign.transpose_mul_eq_add [Fintype B] [DecidableEq V]
    {H : Matrix B V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam) :
    Hᵀ * H =
      (r : ℝ) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1) := by
  rw [hH.transpose_mul_eq]
  ext u v
  by_cases huv : u = v <;> simp [huv]

/-- Converse characterization: a $\{0, 1\}$-matrix $H \in \mathrm{Mat}_{B \times V}(\mathbb{R})$
satisfying $H^\top H = (r - \lambda) I + \lambda J$ is an $(r, \lambda)$-design. -/
theorem isRLambdaDesign_of_transpose_mul_eq [Fintype B] [DecidableEq V]
    {H : Matrix B V ℝ} {r lam : ℕ} (hzo : AssociationScheme.IsZeroOneMatrix H)
    (heq : Hᵀ * H =
      ((r : ℝ) - lam) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • AssociationScheme.allOnes V ℝ) :
    IsRLambdaDesign H r lam := by
  refine ⟨hzo, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · have hdiag := congr_fun (congr_fun heq v) v
    have hsq : (Hᵀ * H) v v = ∑ i : B, H i v := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_apply]; exact hzo.mul_self_entry i v
    rw [hsq] at hdiag
    simpa using hdiag
  · simpa [huv] using congr_fun (congr_fun heq u) v

/-- Real-valued block-by-point $\{0, 1\}$ incidence matrix of an indexed block family
`blocks : B → Finset V`. -/
@[expose] noncomputable def incidenceMatrix (blocks : B → Finset V) : Matrix B V ℝ :=
  BlockIncidence.incidenceMatrix ℝ blocks

/-- Definitional unfolding of `BlockDesign.incidenceMatrix`. -/
lemma incidenceMatrix_def (blocks : B → Finset V) :
    incidenceMatrix blocks = BlockIncidence.incidenceMatrix ℝ blocks :=
  rfl

/-- Entry `(b, v)` of `BlockDesign.incidenceMatrix blocks` equals `1` when `v ∈ blocks b`. -/
@[simp, grind =]
lemma incidenceMatrix_apply_of_mem {blocks : B → Finset V} {b : B} {v : V} (h : v ∈ blocks b) :
    incidenceMatrix blocks b v = 1 :=
  BlockIncidence.incidenceMatrix_apply_of_mem ℝ h

/-- Entry `(b, v)` of `BlockDesign.incidenceMatrix blocks` equals `0` when `v ∉ blocks b`. -/
@[simp, grind =]
lemma incidenceMatrix_apply_of_notMem {blocks : B → Finset V} {b : B} {v : V}
    (h : v ∉ blocks b) :
    incidenceMatrix blocks b v = 0 :=
  BlockIncidence.incidenceMatrix_apply_of_notMem ℝ h

/-- Entrywise `if`-`then`-`else` evaluation of `BlockDesign.incidenceMatrix blocks`. -/
lemma incidenceMatrix_apply (blocks : B → Finset V) (b : B) (v : V) [Decidable (v ∈ blocks b)] :
    incidenceMatrix blocks b v = if v ∈ blocks b then 1 else 0 :=
  BlockIncidence.incidenceMatrix_apply ℝ blocks b v

/-- Every `BlockDesign.incidenceMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_incidenceMatrix (blocks : B → Finset V) :
    AssociationScheme.IsZeroOneMatrix (incidenceMatrix blocks) := fun b v ↦ by
  classical
  by_cases h : v ∈ blocks b
  · exact Or.inr (incidenceMatrix_apply_of_mem h)
  · exact Or.inl (incidenceMatrix_apply_of_notMem h)

/-- Column sum of `BlockDesign.incidenceMatrix blocks` at `v` equals
`(BlockIncidence.pointPencil blocks v).card`. -/
lemma sum_col_incidenceMatrix [Fintype B] (blocks : B → Finset V) (v : V) :
    ∑ b : B, incidenceMatrix blocks b v = ((BlockIncidence.pointPencil blocks v).card : ℝ) :=
  BlockIncidence.sum_incidenceMatrix_col ℝ blocks v

/-- Entry `(u, v)` of `(incidenceMatrix blocks)ᵀ * incidenceMatrix blocks` counts the blocks
containing both `u` and `v`. -/
lemma transpose_mul_incidenceMatrix_apply [Fintype B] [DecidableEq V] (blocks : B → Finset V)
    (u v : V) :
    ((incidenceMatrix blocks)ᵀ * incidenceMatrix blocks) u v =
      (((Finset.univ : Finset B).filter fun b ↦
        u ∈ blocks b ∧ v ∈ blocks b).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ b : B, (incidenceMatrix blocks)ᵀ u b * incidenceMatrix blocks b v =
      if u ∈ blocks b ∧ v ∈ blocks b then (1 : ℝ) else 0 := fun b ↦ by
    rw [Matrix.transpose_apply]
    by_cases hu : u ∈ blocks b <;> by_cases hv : v ∈ blocks b <;> simp [hu, hv]
  simp_rw [hterm]
  simp

/-- An indexed block family `blocks : B → Finset V` with constant point degree `r` and constant
pair-containment count `lam` yields an `(r, lam)`-design incidence matrix. -/
theorem isRLambdaDesign_incidenceMatrix_of_blocks [Fintype B] [DecidableEq V]
    {blocks : B → Finset V} {r lam : ℕ}
    (hdeg : ∀ v : V, (BlockIncidence.pointPencil blocks v).card = r)
    (hpair : ∀ u v : V, u ≠ v →
      ((Finset.univ : Finset B).filter fun b ↦ u ∈ blocks b ∧ v ∈ blocks b).card = lam) :
    IsRLambdaDesign (incidenceMatrix blocks) r lam := by
  refine ⟨isZeroOneMatrix_incidenceMatrix blocks, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [sum_col_incidenceMatrix, hdeg v]
  · rw [transpose_mul_incidenceMatrix_apply, hpair u v huv]

/-- The incidence matrix of an indexed `(v, k, lam)`-BIBD (`BlockIncidence.IsBIBD`) with
`2 ≤ k` and `(k - 1) * r = (v - 1) * lam` is an `(r, lam)`-design. -/
theorem isRLambdaDesign_of_isBIBD [Fintype B] [Fintype V] {blocks : B → Finset V}
    {v k lam r : ℕ} (hB : BlockIncidence.IsBIBD blocks v k lam) (hk : 2 ≤ k)
    (hr : (k - 1) * r = (v - 1) * lam) :
    IsRLambdaDesign (incidenceMatrix blocks) r lam := by
  classical
  refine isRLambdaDesign_incidenceMatrix_of_blocks (fun x ↦ ?_) (fun x y hxy ↦ ?_)
  · have hmul := hB.card_pointPencil_mul_sub_one_eq x
    exact Nat.mul_right_cancel (by omega : 0 < k - 1) (hmul.trans (hr.symm.trans (mul_comm _ _)))
  · exact hB.card_filter_pair_eq hxy

/-- The incidence matrix of a set-based `(v, k, lam)`-BIBD (`Finset.IsBIBD`) with `2 ≤ k` and
`(k - 1) * r = (v - 1) * lam` is an `(r, lam)`-design. -/
theorem isRLambdaDesign_of_finset_isBIBD [Fintype V] {B : Finset (Finset V)}
    {v k lam r : ℕ} (hB : B.IsBIBD v k lam) (hk : 2 ≤ k)
    (hr : (k - 1) * r = (v - 1) * lam) :
    IsRLambdaDesign (incidenceMatrix fun b : B ↦ b.val) r lam :=
  isRLambdaDesign_of_isBIBD (Finset.isBIBD_iff_blockIncidence.mp hB) hk hr

/-- Partitioning the block rows of a matrix $H$ along $g : B \to \iota$ decomposes $H^\top H$ as
the sum of the part Gram matrices. -/
lemma sum_submatrix_transpose_mul [Fintype B] {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] (H : Matrix B V R) (g : B → ι) :
    ∑ i : ι, (H.submatrix (Subtype.val : {b : B // g b = i} → B) id)ᵀ *
        H.submatrix (Subtype.val : {b : B // g b = i} → B) id = Hᵀ * H := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq]
  have h := (Equiv.sigmaFiberEquiv g).sum_comp fun b : B ↦ H b u * H b v
  rw [Fintype.sum_sigma] at h
  exact h

/-- Partitioned $(r, \lambda)$-design Gram-matrix sum: partitioning the blocks of an
$(r, \lambda)$-design $H$ via $g : B \to \iota$ expresses $(r - \lambda) I + \lambda J$ as the sum
of the part Gram matrices. -/
theorem IsRLambdaDesign.sum_transpose_mul_eq_of_partition [Fintype B] [DecidableEq V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix B V ℝ} {r lam : ℕ}
    (hH : IsRLambdaDesign H r lam) (g : B → ι) :
    ∑ i : ι, (H.submatrix (Subtype.val : {b : B // g b = i} → B) id)ᵀ *
        H.submatrix (Subtype.val : {b : B // g b = i} → B) id =
      ((r : ℝ) - lam) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • AssociationScheme.allOnes V ℝ := by
  rw [sum_submatrix_transpose_mul, hH.transpose_mul_eq]

/-- Sigma-indexed partitioned $(r, \lambda)$-design Gram-matrix sum: if the vertical concatenation
of matrices $H_i \in \mathrm{Mat}_{B_i \times V}(\mathbb{R})$ ($i \in \iota$) is an
$(r, \lambda)$-design, then $\sum_{i \in \iota} H_i^\top H_i = (r - \lambda) I + \lambda J$. -/
theorem IsRLambdaDesign.sum_transpose_mul_eq_sigma {ι : Type*} [Fintype ι] {B_i : ι → Type*}
    [∀ i, Fintype (B_i i)] [DecidableEq V] (H : ∀ i : ι, Matrix (B_i i) V ℝ)
    {r lam : ℕ}
    (hH : IsRLambdaDesign (Matrix.of fun (p : Σ i : ι, B_i i) v ↦ H p.1 p.2 v) r lam) :
    ∑ i : ι, (H i)ᵀ * H i =
      ((r : ℝ) - lam) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • AssociationScheme.allOnes V ℝ := by
  rw [← hH.transpose_mul_eq]
  ext u v
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

end RLambdaDesign

end BlockDesign

/-! ### Section 2: Difference Matrices, Shift Invariance, and Prime-Power Constructions -/

namespace Matrix

section DifferenceMatrixDefs

variable {R C E : Type*}

/-- A matrix $D \in \mathrm{Mat}_{R \times C}(E)$ over a finite additive group $(E, +)$ is a
*difference matrix* of index $\eta$ (`Matrix.IsDifferenceMatrix`) if $|R| = \eta |E|$ and for any
two distinct columns $j_1 \ne j_2$ and every $d \in E$, exactly $\eta$ rows $i \in R$ satisfy
$D_{i, j_1} - D_{i, j_2} = d$. -/
@[expose] def IsDifferenceMatrix [Fintype R] [Fintype E] [AddGroup E] (D : Matrix R C E)
    (η : ℕ) : Prop :=
  Fintype.card R = η * Fintype.card E ∧
    ∀ j₁ j₂ : C, j₁ ≠ j₂ → ∀ d : E,
      (by classical exact (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card) = η

/-- Definitional unfolding of `Matrix.IsDifferenceMatrix` without `[DecidableEq E]`. -/
lemma isDifferenceMatrix_def [Fintype R] [Fintype E] [AddGroup E] (D : Matrix R C E) (η : ℕ) :
    D.IsDifferenceMatrix η ↔
      Fintype.card R = η * Fintype.card E ∧
        ∀ j₁ j₂ : C, j₁ ≠ j₂ → ∀ d : E,
          (by classical
            exact (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card) = η :=
  Iff.rfl

/-- Characterization of `Matrix.IsDifferenceMatrix` using an explicit `[DecidableEq E]`. -/
@[simp, grind =]
lemma isDifferenceMatrix_iff [Fintype R] [Fintype E] [AddGroup E] [DecidableEq E]
    {D : Matrix R C E} {η : ℕ} :
    D.IsDifferenceMatrix η ↔
      Fintype.card R = η * Fintype.card E ∧
        ∀ j₁ j₂ : C, j₁ ≠ j₂ → ∀ d : E,
          (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card = η := by
  rw [isDifferenceMatrix_def]; congr!

/-- The row cardinality of a difference matrix of index $\eta$ over $E$ equals $\eta |E|$. -/
lemma IsDifferenceMatrix.card_rows [Fintype R] [Fintype E] [AddGroup E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    Fintype.card R = η * Fintype.card E :=
  hD.1

/-- For any two distinct columns $j_1 \ne j_2$ of a difference matrix of index $\eta$ and any
$d \in E$, exactly $\eta$ rows satisfy $D_{i, j_1} - D_{i, j_2} = d$. -/
lemma IsDifferenceMatrix.card_filter_sub_eq [Fintype R] [Fintype E] [AddGroup E] [DecidableEq E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) {j₁ j₂ : C}
    (hj : j₁ ≠ j₂) (d : E) :
    (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card = η :=
  (isDifferenceMatrix_iff.mp hD).2 j₁ j₂ hj d

/-- Multiset characterization of `Matrix.IsDifferenceMatrix`: $|R| = \eta |E|$ and for any two
distinct columns $j_1 \ne j_2$, the multiset of differences $D_{i, j_1} - D_{i, j_2}$ equals
$\eta$ copies of `E`. -/
theorem isDifferenceMatrix_iff_multiset [Fintype R] [Fintype E] [AddGroup E]
    {D : Matrix R C E} {η : ℕ} :
    D.IsDifferenceMatrix η ↔
      Fintype.card R = η * Fintype.card E ∧
        ∀ j₁ j₂ : C, j₁ ≠ j₂ →
          (Finset.univ.val.map fun i : R ↦ D i j₁ - D i j₂) =
            η • (Finset.univ : Finset E).val := by
  classical
  rw [isDifferenceMatrix_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun j₁ j₂ _ ↦ ?_
  constructor
  · intro h
    ext d
    have hcnt : ((Finset.univ : Finset R).val.map fun i : R ↦ D i j₁ - D i j₂).count d =
        (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card := by
      rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
      congr 1
      ext i
      simp [eq_comm]
    have hmem : ((Finset.univ : Finset E).val).count d = 1 :=
      Multiset.count_eq_one_of_mem (Finset.univ : Finset E).nodup (Finset.mem_univ d)
    rw [hcnt, Multiset.count_nsmul, hmem, mul_one, h d]
  · intro h d
    have hcnt := congrArg (Multiset.count d) h
    have hmap : ((Finset.univ : Finset R).val.map fun i : R ↦ D i j₁ - D i j₂).count d =
        (Finset.univ.filter fun i : R ↦ D i j₁ - D i j₂ = d).card := by
      rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
      congr 1
      ext i
      simp [eq_comm]
    have hmem : ((Finset.univ : Finset E).val).count d = 1 :=
      Multiset.count_eq_one_of_mem (Finset.univ : Finset E).nodup (Finset.mem_univ d)
    rw [hmap, Multiset.count_nsmul, hmem, mul_one] at hcnt
    exact hcnt

/-- For any two distinct columns $j_1 \ne j_2$ of a difference matrix of index $\eta$, the
multiset of differences $D_{i, j_1} - D_{i, j_2}$ equals $\eta$ copies of `E`. -/
lemma IsDifferenceMatrix.map_sub_eq_nsmul [Fintype R] [Fintype E] [AddGroup E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) {j₁ j₂ : C}
    (hj : j₁ ≠ j₂) :
    (Finset.univ.val.map fun i : R ↦ D i j₁ - D i j₂) = η • (Finset.univ : Finset E).val :=
  (isDifferenceMatrix_iff_multiset.mp hD).2 j₁ j₂ hj

/-- Left-shifting every column $j$ of a difference matrix $D$ over an arbitrary (possibly
non-abelian) additive group $E$ by $c(j)$ preserves `Matrix.IsDifferenceMatrix`. -/
theorem IsDifferenceMatrix.shiftColFun_left [Fintype R] [Fintype E] [AddGroup E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (c : C → E) :
    (Matrix.of fun i j ↦ c j + D i j).IsDifferenceMatrix η := by
  classical
  rw [isDifferenceMatrix_iff]
  refine ⟨hD.card_rows, fun j₁ j₂ hj d ↦ ?_⟩
  rw [← hD.card_filter_sub_eq hj (-c j₁ + (d + c j₂))]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Matrix.of_apply]
  constructor <;> intro hi
  · have h1 : c j₁ + (D i j₁ - D i j₂) = d + c j₂ := by
      rw [← hi]
      simp [sub_eq_add_neg, add_assoc]
    calc D i j₁ - D i j₂ = -c j₁ + (c j₁ + (D i j₁ - D i j₂)) := by simp
      _ = -c j₁ + (d + c j₂) := by rw [h1]
  · calc (c j₁ + D i j₁) - (c j₂ + D i j₂)
        = c j₁ + (D i j₁ - D i j₂) - c j₂ := by simp [sub_eq_add_neg, add_assoc]
      _ = c j₁ + (-c j₁ + (d + c j₂)) - c j₂ := by rw [hi]
      _ = d := by simp [sub_eq_add_neg, add_assoc]

/-- Left-shifting a single column $j_0$ of a difference matrix $D$ over an arbitrary additive
group $E$ by $c \in E$ preserves `Matrix.IsDifferenceMatrix`. -/
theorem IsDifferenceMatrix.shiftCol_left [Fintype R] [Fintype E] [AddGroup E] [DecidableEq C]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (j₀ : C) (c : E) :
    (Matrix.of fun i j ↦ if j = j₀ then c + D i j else D i j).IsDifferenceMatrix η := by
  have heq : (Matrix.of fun i j ↦ if j = j₀ then c + D i j else D i j) =
      Matrix.of fun i j ↦ (if j = j₀ then c else 0) + D i j := by
    ext i j; by_cases hj : j = j₀ <;> simp [hj]
  rw [heq]
  exact hD.shiftColFun_left fun j ↦ if j = j₀ then c else 0

/-- Shifting every column $j$ of a difference matrix $D$ over an abelian additive group $E$ by
$c(j)$ preserves `Matrix.IsDifferenceMatrix`. -/
theorem IsDifferenceMatrix.add_colFun [Fintype R] [Fintype E] [AddCommGroup E]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (c : C → E) :
    (Matrix.of fun i j ↦ D i j + c j).IsDifferenceMatrix η := by
  have heq : (Matrix.of fun i j ↦ D i j + c j) = Matrix.of fun i j ↦ c j + D i j :=
    Matrix.ext fun i j ↦ add_comm _ _
  rw [heq]
  exact hD.shiftColFun_left c

/-- Shifting a single column $j_0$ of a difference matrix $D$ over an abelian additive group $E$ by
$c \in E$ preserves `Matrix.IsDifferenceMatrix`. -/
theorem IsDifferenceMatrix.add_col [Fintype R] [Fintype E] [AddCommGroup E] [DecidableEq C]
    {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (j₀ : C) (c : E) :
    (Matrix.of fun i j ↦ if j = j₀ then D i j + c else D i j).IsDifferenceMatrix η := by
  have heq : (Matrix.of fun i j ↦ if j = j₀ then D i j + c else D i j) =
      Matrix.of fun i j ↦ if j = j₀ then c + D i j else D i j := by
    ext i j; by_cases hj : j = j₀ <;> simp [hj, add_comm]
  rw [heq]
  exact hD.shiftCol_left j₀ c

/-- Reindexing rows by an equivalence and selecting columns along an injection preserves
`Matrix.IsDifferenceMatrix`. -/
theorem IsDifferenceMatrix.submatrix {R' C' : Type*} [Fintype R] [Fintype R'] [Fintype E]
    [AddGroup E] {D : Matrix R C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (eR : R' ≃ R)
    {fC : C' → C} (hfC : Function.Injective fC) : (D.submatrix eR fC).IsDifferenceMatrix η := by
  classical
  rw [isDifferenceMatrix_iff]
  refine ⟨(Fintype.card_congr eR).trans hD.card_rows, fun j₁ j₂ hj d ↦ ?_⟩
  rw [← hD.card_filter_sub_eq (hfC.ne hj) d]
  refine Finset.card_bij (fun i _ ↦ eR i) ?_ (fun _ _ _ _ h ↦ eR.injective h) ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨eR.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eR.apply_symm_apply i⟩
    simpa using hi.2

end DifferenceMatrixDefs

section GaloisFieldDifferenceMatrix

/-- The multiplication table of `GaloisField p n`, forming a $(p^n, p^n; 1)$-difference matrix. -/
@[expose] noncomputable def galoisFieldMulDM (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Matrix (GaloisField p n) (GaloisField p n) (GaloisField p n) :=
  Matrix.of (· * ·)

/-- Definitional unfolding of `Matrix.galoisFieldMulDM`. -/
lemma galoisFieldMulDM_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    galoisFieldMulDM p n = Matrix.of (· * ·) :=
  rfl

/-- Entrywise evaluation of `Matrix.galoisFieldMulDM`. -/
@[simp, grind =]
lemma galoisFieldMulDM_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : GaloisField p n) :
    galoisFieldMulDM p n x y = x * y :=
  rfl

/-- The multiplication table of any finite division ring $F$ is a difference matrix of index `1`
over $(F, +)$. -/
theorem isDifferenceMatrix_mul_of_divisionRing (F : Type*) [DivisionRing F] [Fintype F] :
    (Matrix.of ((· * ·) : F → F → F)).IsDifferenceMatrix 1 := by
  classical
  rw [isDifferenceMatrix_iff]
  refine ⟨(one_mul _).symm, fun j₁ j₂ hj d ↦ ?_⟩
  have hne : j₁ - j₂ ≠ 0 := sub_ne_zero.mpr hj
  have hcard : (Finset.univ.filter fun i : F ↦
      (Matrix.of ((· * ·) : F → F → F)) i j₁ -
        (Matrix.of ((· * ·) : F → F → F)) i j₂ = d).card =
      ({d * (j₁ - j₂)⁻¹} : Finset F).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply, Finset.mem_singleton,
      ← mul_sub]
    exact (eq_mul_inv_iff_mul_eq₀ hne).symm
  rw [hcard, Finset.card_singleton]

/-- For every prime $p$ and exponent $n \in \mathbb{N}$, `Matrix.galoisFieldMulDM p n` is a
difference matrix of index `1` over `(GaloisField p n, +)`. -/
theorem isDifferenceMatrix_galoisFieldMulDM (p : ℕ) [Fact p.Prime] (n : ℕ)
    [Fintype (GaloisField p n)] : (galoisFieldMulDM p n).IsDifferenceMatrix 1 :=
  isDifferenceMatrix_mul_of_divisionRing (GaloisField p n)

/-- For every prime power $q$, there exist a finite abelian group $E$ of cardinality $q$ and a
$q \times q$ difference matrix of index `1` over $E$. -/
theorem exists_isDifferenceMatrix_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (D : Matrix (Fin q) (Fin q) E),
      Fintype.card E = q ∧ D.IsDifferenceMatrix 1 := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  let e : Fin (p ^ n) ≃ GaloisField p n := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨GaloisField p n, inferInstance, inferInstance,
    (galoisFieldMulDM p n).submatrix e e, hcard,
    (isDifferenceMatrix_galoisFieldMulDM p n).submatrix e e.injective⟩

end GaloisFieldDifferenceMatrix

end Matrix

/-! ### Section 3: Tile Matrices, Pasting, and Block-Gram Theorems -/

namespace Matrix

section TileMatrix

/-- The $y$-shifted tile matrix of $H \in \mathrm{Mat}_{E \times V}(R)$, whose $(x, v)$-entry is
$H_{x + y, v}$. -/
@[expose] def tileMatrix {E V R : Type*} [Add E] (H : Matrix E V R) (y : E) : Matrix E V R :=
  Matrix.of fun x v ↦ H (x + y) v

/-- Definitional unfolding of `Matrix.tileMatrix`. -/
lemma tileMatrix_def {E V R : Type*} [Add E] (H : Matrix E V R) (y : E) :
    tileMatrix H y = Matrix.of fun x v ↦ H (x + y) v :=
  rfl

/-- Entrywise evaluation of `Matrix.tileMatrix`. -/
@[simp, grind =]
lemma tileMatrix_apply {E V R : Type*} [Add E] (H : Matrix E V R) (y x : E) (v : V) :
    tileMatrix H y x v = H (x + y) v :=
  rfl

/-- Shifting by `0` leaves `H` unchanged. -/
@[simp]
lemma tileMatrix_zero {E V R : Type*} [AddMonoid E] (H : Matrix E V R) :
    tileMatrix H 0 = H := by
  ext x v; simp

/-- Every tile matrix of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_tileMatrix {E V R : Type*} [Add E] [Zero R] [One R] {H : Matrix E V R}
    (hH : AssociationScheme.IsZeroOneMatrix H) (y : E) :
    AssociationScheme.IsZeroOneMatrix (tileMatrix H y) :=
  fun x v ↦ hH (x + y) v

/-- Shifting rows does not change the Gram matrix:
`(tileMatrix H y)ᵀ * tileMatrix H y = Hᵀ * H`. -/
theorem tileMatrix_transpose_mul_self {E V R : Type*} [Fintype E] [AddGroup E]
    [NonUnitalNonAssocSemiring R] (H : Matrix E V R) (y : E) :
    (tileMatrix H y)ᵀ * tileMatrix H y = Hᵀ * H := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tileMatrix_apply]
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl

/-- Shift invariance of cross-Gram products of tile matrices over an abelian group $E$:
`(tileMatrix H x)ᵀ * tileMatrix H y = (tileMatrix H (x + d))ᵀ * tileMatrix H (y + d)`. -/
theorem tileMatrix_transpose_mul_shift {E V R : Type*} [Fintype E] [AddCommGroup E]
    [NonUnitalNonAssocSemiring R] (H : Matrix E V R) (x y d : E) :
    (tileMatrix H x)ᵀ * tileMatrix H y = (tileMatrix H (x + d))ᵀ * tileMatrix H (y + d) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tileMatrix_apply]
  exact (Fintype.sum_equiv (Equiv.addRight d)
    (fun z ↦ H (z + (x + d)) u * H (z + (y + d)) v)
    (fun z ↦ H (z + x) u * H (z + y) v)
    fun z ↦ by
      change H (z + (x + d)) u * H (z + (y + d)) v = H ((z + d) + x) u * H ((z + d) + y) v
      rw [add_comm x d, add_assoc, add_comm y d, add_assoc]).symm

/-- Difference reduction for cross-Gram products of tile matrices:
`(tileMatrix H x)ᵀ * tileMatrix H y = Hᵀ * tileMatrix H (y - x)`. -/
lemma tileMatrix_transpose_mul_eq_sub {E V R : Type*} [Fintype E] [AddCommGroup E]
    [NonUnitalNonAssocSemiring R] (H : Matrix E V R) (x y : E) :
    (tileMatrix H x)ᵀ * tileMatrix H y = Hᵀ * tileMatrix H (y - x) := by
  rw [tileMatrix_transpose_mul_shift H x y (-x), add_neg_cancel, tileMatrix_zero,
    ← sub_eq_add_neg]

/-- Summing cross-Gram products `(tileMatrix H x)ᵀ * tileMatrix H y` over all $y \in E$ yields
$(r^2) J$ whenever every column of $H$ sums to $r$. -/
theorem sum_tileMatrix_transpose_mul {E V R : Type*} [Fintype E] [AddGroup E] [Semiring R]
    {H : Matrix E V R} {r : R} (hcol : ∀ v : V, ∑ x : E, H x v = r) (x : E) :
    ∑ y : E, (tileMatrix H x)ᵀ * tileMatrix H y =
      (r ^ 2) • AssociationScheme.allOnes V R := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, tileMatrix_apply,
    Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  have hinner : ∀ z : E, ∑ y : E, H (z + x) u * H (z + y) v = H (z + x) u * r := fun z ↦ by
    rw [← Finset.mul_sum,
      Fintype.sum_equiv (Equiv.addLeft z) (fun y ↦ H (z + y) v) (fun w ↦ H w v) fun _ ↦ rfl,
      hcol v]
  simp_rw [hinner]
  rw [← Finset.sum_mul,
    Fintype.sum_equiv (Equiv.addRight x) (fun z ↦ H (z + x) u) (fun w ↦ H w u) fun _ ↦ rfl,
    hcol u, sq]

end TileMatrix

section PasteTiles

/-- Pasting a tile matrix $H \in \mathrm{Mat}_{E \times V}(R)$ along a matrix
$D \in \mathrm{Mat}_{I \times C}(E)$ replaces each $(i, j)$ block position with
`tileMatrix H (D i j)`. -/
@[expose] def pasteTiles {E V I C R : Type*} [Add E] (H : Matrix E V R) (D : Matrix I C E) :
    Matrix (I × E) (C × V) R :=
  Matrix.of fun p q ↦ tileMatrix H (D p.1 q.1) p.2 q.2

/-- Definitional unfolding of `Matrix.pasteTiles`. -/
lemma pasteTiles_def {E V I C R : Type*} [Add E] (H : Matrix E V R) (D : Matrix I C E) :
    pasteTiles H D = Matrix.of fun p q ↦ tileMatrix H (D p.1 q.1) p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.pasteTiles`. -/
@[simp, grind =]
lemma pasteTiles_apply {E V I C R : Type*} [Add E] (H : Matrix E V R) (D : Matrix I C E)
    (p : I × E) (q : C × V) : pasteTiles H D p q = H (p.2 + D p.1 q.1) q.2 :=
  rfl

/-- Pasting a $\{0, 1\}$-matrix produces a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_pasteTiles {E V I C R : Type*} [Add E] [Zero R] [One R]
    {H : Matrix E V R} (hH : AssociationScheme.IsZeroOneMatrix H) (D : Matrix I C E) :
    AssociationScheme.IsZeroOneMatrix (pasteTiles H D) :=
  fun p q ↦ hH (p.2 + D p.1 q.1) q.2

/-- The $j$-th column block of `Matrix.pasteTiles H D`, obtained by fixing column coordinate $j$.
-/
@[expose] def pasteTilesColBlock {E V I C R : Type*} [Add E] (H : Matrix E V R)
    (D : Matrix I C E) (j : C) : Matrix (I × E) V R :=
  (pasteTiles H D).submatrix id fun v ↦ (j, v)

/-- Definitional unfolding of `Matrix.pasteTilesColBlock`. -/
lemma pasteTilesColBlock_def {E V I C R : Type*} [Add E] (H : Matrix E V R) (D : Matrix I C E)
    (j : C) : pasteTilesColBlock H D j = (pasteTiles H D).submatrix id fun v ↦ (j, v) :=
  rfl

/-- Entrywise evaluation of `Matrix.pasteTilesColBlock`. -/
@[simp, grind =]
lemma pasteTilesColBlock_apply {E V I C R : Type*} [Add E] (H : Matrix E V R)
    (D : Matrix I C E) (j : C) (p : I × E) (v : V) :
    pasteTilesColBlock H D j p v = H (p.2 + D p.1 j) v :=
  rfl

/-- The $(j_1, j_2)$ block of `(pasteTiles H D)ᵀ * pasteTiles H D` equals the product of the
$j_1$-th and $j_2$-th column blocks. -/
lemma pasteTiles_transpose_mul_submatrix {E V I C R : Type*} [Fintype I] [Fintype E] [Add E]
    [NonUnitalNonAssocSemiring R] (H : Matrix E V R) (D : Matrix I C E) (j₁ j₂ : C) :
    ((pasteTiles H D)ᵀ * pasteTiles H D).submatrix (fun u ↦ (j₁, u)) (fun v ↦ (j₂, v)) =
      (pasteTilesColBlock H D j₁)ᵀ * pasteTilesColBlock H D j₂ := by
  ext u v; simp [Matrix.mul_apply]

/-- Block inner-product formula: `(pasteTilesColBlock H D j₁)ᵀ * pasteTilesColBlock H D j₂`
equals the sum over $i \in I$ of the tile Gram products
`(tileMatrix H (D i j₁))ᵀ * tileMatrix H (D i j₂)`. -/
lemma transpose_pasteTilesColBlock_mul {E V I C R : Type*} [Fintype I] [Fintype E] [Add E]
    [NonUnitalNonAssocSemiring R] (H : Matrix E V R) (D : Matrix I C E) (j₁ j₂ : C) :
    (pasteTilesColBlock H D j₁)ᵀ * pasteTilesColBlock H D j₂ =
      ∑ i : I, (tileMatrix H (D i j₁))ᵀ * tileMatrix H (D i j₂) := by
  ext u v
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Diagonal block inner product for `pasteTilesColBlock`: `(colBlock j)ᵀ * colBlock j` equals
`|I| • (Hᵀ * H)` over any additive group $E$. -/
lemma pasteTilesColBlock_transpose_mul_self_eq {E V I C R : Type*} [Fintype I] [Fintype E]
    [AddGroup E] [Semiring R] (H : Matrix E V R) (D : Matrix I C E) (j : C) :
    (pasteTilesColBlock H D j)ᵀ * pasteTilesColBlock H D j =
      (Fintype.card I : R) • (Hᵀ * H) := by
  rw [transpose_pasteTilesColBlock_mul]
  simp_rw [tileMatrix_transpose_mul_self]
  ext u v; simp

/-- Off-diagonal block inner product for `pasteTilesColBlock`: when $D$ is a difference matrix of
index $\eta$ over an abelian group $E$ and every column of $H$ sums to $r$, distinct column blocks
$j_1 \ne j_2$ satisfy `(colBlock j₁)ᵀ * colBlock j₂ = (η * r^2) • J`. -/
lemma pasteTilesColBlock_transpose_mul_of_ne_of_colSum {E V I C R : Type*} [Fintype I]
    [Fintype E] [AddCommGroup E] [Semiring R] {H : Matrix E V R} {D : Matrix I C E} {r : R}
    {η : ℕ} (hcol : ∀ v : V, ∑ x : E, H x v = r) (hD : D.IsDifferenceMatrix η)
    {j₁ j₂ : C} (hj : j₁ ≠ j₂) :
    (pasteTilesColBlock H D j₁)ᵀ * pasteTilesColBlock H D j₂ =
      ((η : R) * r ^ 2) • AssociationScheme.allOnes V R := by
  classical
  rw [transpose_pasteTilesColBlock_mul]
  have hsub : ∑ i : I, (tileMatrix H (D i j₁))ᵀ * tileMatrix H (D i j₂) =
      ∑ i : I, Hᵀ * tileMatrix H (D i j₂ - D i j₁) :=
    Finset.sum_congr rfl fun i _ ↦ tileMatrix_transpose_mul_eq_sub H (D i j₁) (D i j₂)
  rw [hsub]
  have hfib : ∑ i : I, Hᵀ * tileMatrix H (D i j₂ - D i j₁) =
      ∑ d : E, ∑ _i ∈ Finset.univ.filter (fun i : I ↦ D i j₂ - D i j₁ = d),
        Hᵀ * tileMatrix H d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : I ↦ D i j₂ - D i j₁)
      (fun i _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib]
  have hconst : ∑ d : E, ∑ _i ∈ Finset.univ.filter (fun i : I ↦ D i j₂ - D i j₁ = d),
        Hᵀ * tileMatrix H d =
      η • ∑ d : E, (tileMatrix H 0)ᵀ * tileMatrix H d := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_const, hD.card_filter_sub_eq hj.symm d, tileMatrix_zero]
  rw [hconst, sum_tileMatrix_transpose_mul hcol 0]
  ext u v
  simp

end PasteTiles

end Matrix

namespace BlockDesign

section PasteTilesInnerProduct

variable {E V I C : Type*} [Fintype E] [Fintype I] [AddCommGroup E]

/-- Diagonal block inner-product formula for `Matrix.pasteTiles H D`: when $H$ is an
$(r, \lambda)$-design with $b = |E|$ blocks and $D$ is a difference matrix of index $\eta$, the
$(j, j)$ diagonal block of `(pasteTiles H D)ᵀ * pasteTiles H D` equals
`((η * |E|) • (r I + λ (J - I)))`. -/
theorem IsRLambdaDesign.pasteTilesColBlock_transpose_mul_self [DecidableEq V]
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) (j : C) :
    (Matrix.pasteTilesColBlock H D j)ᵀ * Matrix.pasteTilesColBlock H D j =
    ((η * Fintype.card E : ℕ) : ℝ) •
      ((r : ℝ) • (1 : Matrix V V ℝ) +
        (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1)) := by
  rw [Matrix.pasteTilesColBlock_transpose_mul_self_eq, hD.card_rows, hH.transpose_mul_eq_add]

/-- Off-diagonal block inner-product formula for `Matrix.pasteTiles H D`: when $H$ is an
$(r, \lambda)$-design and $D$ is a difference matrix of index $\eta$, the $(j_1, j_2)$ block
($j_1 \ne j_2$) of `(pasteTiles H D)ᵀ * pasteTiles H D` equals `(η * r^2) • J`. -/
theorem IsRLambdaDesign.pasteTilesColBlock_transpose_mul_of_ne
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) {j₁ j₂ : C}
    (hj : j₁ ≠ j₂) :
    (Matrix.pasteTilesColBlock H D j₁)ᵀ * Matrix.pasteTilesColBlock H D j₂ =
      ((η : ℝ) * (r : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ :=
  Matrix.pasteTilesColBlock_transpose_mul_of_ne_of_colSum hH.col_sum hD hj

/-- Full Kronecker block-Gram theorem for tile pasting: when
$H \in \mathrm{Mat}_{E \times V}(\mathbb{R})$ is an $(r, \lambda)$-design with $b = |E|$ blocks
and $D \in \mathrm{Mat}_{I \times C}(E)$ is a difference matrix of index $\eta$,
$(P^\top P) = I_C \otimes \bigl(\eta b \bigl(r I_V + \lambda (J_V - I_V)\bigr)\bigr) +
(J_C - I_C) \otimes (\eta r^2 J_V)$ for $P = \mathrm{pasteTiles}(H, D)$. -/
theorem IsRLambdaDesign.pasteTiles_transpose_mul_eq [DecidableEq C] [DecidableEq V]
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    (Matrix.pasteTiles H D)ᵀ * Matrix.pasteTiles H D =
      (1 : Matrix C C ℝ) ⊗ₖ
        (((η * Fintype.card E : ℕ) : ℝ) •
          ((r : ℝ) • (1 : Matrix V V ℝ) +
            (lam : ℝ) • (AssociationScheme.allOnes V ℝ - 1))) +
      (AssociationScheme.allOnes C ℝ - 1) ⊗ₖ
        (((η : ℝ) * (r : ℝ) ^ 2) • AssociationScheme.allOnes V ℝ) := by
  ext ⟨j₁, u⟩ ⟨j₂, v⟩
  have hblk := congr_fun (congr_fun (Matrix.pasteTiles_transpose_mul_submatrix H D j₁ j₂) u) v
  simp only [Matrix.submatrix_apply] at hblk
  rw [hblk]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [hH.pasteTilesColBlock_transpose_mul_self hD j₁]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      Matrix.sub_apply, AssociationScheme.allOnes_apply, sub_self, zero_mul, add_zero]
  · rw [hH.pasteTilesColBlock_transpose_mul_of_ne hD hj]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hj, zero_mul,
      Matrix.sub_apply, AssociationScheme.allOnes_apply, sub_zero, one_mul, zero_add]

/-- When $|E| \lambda = r^2$, pasting an $(r, \lambda)$-design $H$ with a difference matrix $D$ of
index $\eta$ produces an $(\eta |E| r, \eta r^2)$-design. -/
theorem IsRLambdaDesign.isRLambdaDesign_pasteTiles_of_eq
    {H : Matrix E V ℝ} {r lam : ℕ} (hH : IsRLambdaDesign H r lam)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η)
    (heq : Fintype.card E * lam = r ^ 2) :
    IsRLambdaDesign (Matrix.pasteTiles H D) (η * Fintype.card E * r) (η * r ^ 2) := by
  classical
  refine isRLambdaDesign_of_transpose_mul_eq (Matrix.isZeroOneMatrix_pasteTiles hH.isZeroOne D) ?_
  rw [hH.pasteTiles_transpose_mul_eq hD]
  have heqR : (Fintype.card E : ℝ) * lam = (r : ℝ) ^ 2 := by exact_mod_cast heq
  ext ⟨j₁, u⟩ ⟨j₂, v⟩
  by_cases hj : j₁ = j₂ <;> by_cases huv : u = v <;>
    simp [hj, huv, Matrix.kroneckerMap_apply]
  nlinarith [heqR]

/-- If $H$ is an $(r, \lambda)$-design with constant block size $k$ on $n = |V| \ge 2$ points and
$D$ is a difference matrix of index $\eta$ with $m = |C|$ columns, then `(pasteTiles H D)ᵀ` is a
group divisible design with parameters
$(\eta |E| r, |C| k; \eta |E| \lambda, \eta r^2; |C|, |V|)$. -/
theorem IsRLambdaDesign.isGroupDivisibleDesign_pasteTiles_transpose [Fintype V] [Fintype C]
    [DecidableEq C]
    {H : Matrix E V ℝ} {r lam k : ℕ} (hH : IsRLambdaDesign H r lam)
    (hrow : ∀ x : E, ∑ v : V, H x v = k) (hn : 2 ≤ Fintype.card V)
    {D : Matrix I C E} {η : ℕ} (hD : D.IsDifferenceMatrix η) :
    IsGroupDivisibleDesign (Prod.fst : C × V → C) (Matrix.pasteTiles H D)ᵀ
      (η * Fintype.card E * r) (Fintype.card C * k) (η * Fintype.card E * lam) (η * r ^ 2)
      (Fintype.card C) (Fintype.card V) where
  isZeroOne := (Matrix.isZeroOneMatrix_pasteTiles hH.isZeroOne D).transpose
  card_groups := rfl
  two_le_n := hn
  card_fiber c := by
    rw [← Finset.card_univ (α := V)]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ⟨c₁, v₁⟩ h₁ ⟨c₂, v₂⟩ h₂ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.trans h₂.symm) hv
    · intro v _; exact ⟨(c, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  row_sum p := by
    classical
    have hdiag := congr_fun (congr_fun (hH.pasteTiles_transpose_mul_eq hD) p) p
    have hmul : ((Matrix.pasteTiles H D)ᵀ * Matrix.pasteTiles H D) p p =
        ∑ q : I × E, (Matrix.pasteTiles H D)ᵀ p q := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.transpose_apply]
      exact (Matrix.isZeroOneMatrix_pasteTiles hH.isZeroOne D).mul_self_entry q p
    rw [hmul] at hdiag
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, AssociationScheme.allOnes_apply, one_mul, sub_self, mul_zero,
      zero_mul, add_zero, smul_eq_mul] at hdiag
    rw [hdiag]
    push_cast
    ring
  col_sum q := by
    simp only [Matrix.transpose_apply, Matrix.pasteTiles_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : C, ∑ v : V, H (q.2 + D q.1 j) v = (k : ℝ) := fun j ↦ hrow _
    simp [hinner]
  same_group_pair p₁ p₂ hne hg := by
    classical
    rcases p₁ with ⟨j₁, u⟩
    rcases p₂ with ⟨j₂, v⟩
    dsimp at hg
    subst hg
    have huv : u ≠ v := fun h ↦ hne (congrArg (Prod.mk j₁) h)
    have he := congr_fun (congr_fun (hH.pasteTiles_transpose_mul_eq hD) (j₁, u)) (j₁, v)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne huv, AssociationScheme.allOnes_apply, one_mul,
      sub_self, sub_zero, mul_zero, zero_mul, add_zero, smul_eq_mul, mul_one] at he
    rw [Matrix.transpose_transpose, he]
    push_cast
    ring
  diff_group_pair p₁ p₂ hg := by
    classical
    rcases p₁ with ⟨j₁, u⟩
    rcases p₂ with ⟨j₂, v⟩
    dsimp at hg
    have he := congr_fun (congr_fun (hH.pasteTiles_transpose_mul_eq hD) (j₁, u)) (j₂, v)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_ne hg, AssociationScheme.allOnes_apply, zero_mul, sub_zero, one_mul,
      zero_add, smul_eq_mul, mul_one] at he
    rw [Matrix.transpose_transpose, he]
    push_cast
    ring

end PasteTilesInnerProduct

end BlockDesign

/-! ### Section 4: Positive and Negative Concrete Witnesses -/

namespace Matrix

section DifferenceMatrixWitnesses

/-- Multiplication table of `ZMod 2`, giving a `(2, 2; 1)`-difference matrix over `ZMod 2`. -/
@[expose] def zmodTwoMulDM : Matrix (ZMod 2) (ZMod 2) (ZMod 2) := Matrix.of (· * ·)

/-- `Matrix.zmodTwoMulDM` is a `(2, 2; 1)`-difference matrix over `ZMod 2`. -/
theorem isDifferenceMatrix_zmodTwoMulDM : zmodTwoMulDM.IsDifferenceMatrix 1 :=
  isDifferenceMatrix_mul_of_divisionRing (ZMod 2)

/-- Nontrivial positive witness for `Matrix.IsDifferenceMatrix` over `ZMod 2`. -/
theorem exists_nontrivial_isDifferenceMatrix :
    ∃ (R C E : Type) (_ : Fintype R) (_ : Fintype E) (_ : AddCommGroup E)
      (_ : Nontrivial R) (_ : Nontrivial C) (_ : Nontrivial E) (D : Matrix R C E),
      D.IsDifferenceMatrix 1 :=
  ⟨ZMod 2, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, zmodTwoMulDM, isDifferenceMatrix_zmodTwoMulDM⟩

/-- Column-constant matrix on `ZMod 2` whose two columns are identical, failing
`Matrix.IsDifferenceMatrix` for every index $\eta$. -/
@[expose] def zmodTwoColConst : Matrix (ZMod 2) (ZMod 2) (ZMod 2) := Matrix.of fun i _ ↦ i

/-- `Matrix.zmodTwoColConst` is not a difference matrix for any $\eta \in \mathbb{N}$. -/
theorem not_isDifferenceMatrix_zmodTwoColConst (η : ℕ) :
    ¬ zmodTwoColConst.IsDifferenceMatrix η := by
  intro h
  have hrow := h.card_rows
  rw [ZMod.card] at hrow
  have hη : η = 1 := by omega
  have hdiff := h.card_filter_sub_eq (j₁ := 0) (j₂ := 1) (by decide) 1
  simp [zmodTwoColConst, hη] at hdiff

/-- Nontrivial negative witness for `Matrix.IsDifferenceMatrix` over `ZMod 2`. -/
theorem exists_nontrivial_not_isDifferenceMatrix :
    ∃ (R C E : Type) (_ : Fintype R) (_ : Fintype E) (_ : AddCommGroup E)
      (_ : Nontrivial R) (_ : Nontrivial C) (_ : Nontrivial E) (D : Matrix R C E),
      ∀ η : ℕ, ¬ D.IsDifferenceMatrix η :=
  ⟨ZMod 2, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, zmodTwoColConst, not_isDifferenceMatrix_zmodTwoColConst⟩

end DifferenceMatrixWitnesses

end Matrix

namespace BlockDesign

section RLambdaWitnesses

/-- The $7$ cyclic Fano lines `g ↦ {g, g + 1, g + 3}` on `ZMod 7`. -/
@[expose] def fanoLines : ZMod 7 → Finset (ZMod 7) := fun g ↦ {g, g + 1, g + 3}

/-- Definitional unfolding of `BlockDesign.fanoLines`. -/
lemma fanoLines_def : fanoLines = fun g : ZMod 7 ↦ {g, g + 1, g + 3} := rfl

/-- Membership characterization for `BlockDesign.fanoLines`. -/
@[simp, grind =]
lemma mem_fanoLines_iff (g v : ZMod 7) :
    v ∈ fanoLines g ↔ v = g ∨ v = g + 1 ∨ v = g + 3 := by
  simp [fanoLines]

/-- `BlockDesign.fanoLines` is an indexed `(7, 3, 1)`-BIBD on `ZMod 7`. -/
theorem isBIBD_fanoLines : BlockIncidence.IsBIBD fanoLines 7 3 1 := by
  rw [BlockIncidence.isBIBD_iff]
  refine ⟨ZMod.card 7, by decide, fun g ↦ ?_, fun T hT ↦ ?_⟩
  · fin_cases g <;> decide
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    have hcount : ∀ a b : ZMod 7, a ≠ b →
        ((Finset.univ : Finset (ZMod 7)).filter fun g ↦ {a, b} ⊆ fanoLines g).card = 1 := by
      decide
    exact hcount x y hxy

/-- `BlockDesign.incidenceMatrix fanoLines` is a `(3, 1)`-design on `ZMod 7`. -/
theorem isRLambdaDesign_fanoLines : IsRLambdaDesign (incidenceMatrix fanoLines) 3 1 :=
  isRLambdaDesign_of_isBIBD isBIBD_fanoLines (by decide) (by decide)

/-- Nontrivial positive witness for `BlockDesign.IsRLambdaDesign` from the Fano plane. -/
theorem exists_nontrivial_isRLambdaDesign :
    ∃ (B V : Type) (_ : Fintype B) (_ : Fintype V) (_ : Nontrivial B) (_ : Nontrivial V)
      (H : Matrix B V ℝ), IsRLambdaDesign H 3 1 :=
  let _ : Nontrivial (ZMod 7) := ⟨⟨0, 1, by decide⟩⟩
  ⟨ZMod 7, ZMod 7, inferInstance, inferInstance, inferInstance, inferInstance,
    incidenceMatrix fanoLines, isRLambdaDesign_fanoLines⟩

/-- A single-entry `Fin 2 × Fin 2` matrix is not an `(r, lam)`-design for any `r, lam : ℕ`. -/
theorem not_isRLambdaDesign_singleEntry_finTwo (r lam : ℕ) :
    ¬ IsRLambdaDesign
        (Matrix.of fun i v : Fin 2 ↦ if i = 0 ∧ v = 0 then (1 : ℝ) else 0) r lam := by
  intro h
  have h0 := h.col_sum 0
  have h1 := h.col_sum 1
  simp at h0 h1
  linarith

/-- Nontrivial negative witness for `BlockDesign.IsRLambdaDesign` on `Fin 2`. -/
theorem exists_nontrivial_not_isRLambdaDesign :
    ∃ (B V : Type) (_ : Fintype B) (_ : Fintype V) (_ : Nontrivial B) (_ : Nontrivial V)
      (H : Matrix B V ℝ), ∀ r lam : ℕ, ¬ IsRLambdaDesign H r lam :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    Matrix.of (fun i v : Fin 2 ↦ if i = 0 ∧ v = 0 then 1 else 0),
    not_isRLambdaDesign_singleEntry_finTwo⟩

/-- Pasting the Fano `(3, 1)`-design with the multiplication `(7, 7; 1)`-difference matrix over
`ZMod 7` produces a `(21, 21; 7, 9; 7, 7)` group divisible design on `49` points and `49` blocks.
-/
theorem isGroupDivisibleDesign_fanoPaste :
    IsGroupDivisibleDesign (Prod.fst : ZMod 7 × ZMod 7 → ZMod 7)
      (Matrix.pasteTiles (incidenceMatrix fanoLines)
        (Matrix.of ((· * ·) : ZMod 7 → ZMod 7 → ZMod 7)))ᵀ
      21 21 7 9 7 7 := by
  have hrow : ∀ g : ZMod 7, ∑ v : ZMod 7, incidenceMatrix fanoLines g v = (3 : ℕ) :=
    fun g ↦ by
    rw [incidenceMatrix_def, BlockIncidence.sum_incidenceMatrix_row, isBIBD_fanoLines.card_blocks g]
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hDM : (Matrix.of ((· * ·) : ZMod 7 → ZMod 7 → ZMod 7)).IsDifferenceMatrix 1 :=
    Matrix.isDifferenceMatrix_mul_of_divisionRing (ZMod 7)
  have h7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hgdd := isRLambdaDesign_fanoLines.isGroupDivisibleDesign_pasteTiles_transpose hrow
    (by rw [h7]; decide) hDM
  rw [show 1 * Fintype.card (ZMod 7) * 3 = 21 from by rw [h7],
    show Fintype.card (ZMod 7) * 3 = 21 from by rw [h7],
    show 1 * Fintype.card (ZMod 7) * 1 = 7 from by rw [h7],
    show 1 * 3 ^ 2 = 9 from by decide, h7] at hgdd
  exact hgdd

end RLambdaWitnesses

end BlockDesign
