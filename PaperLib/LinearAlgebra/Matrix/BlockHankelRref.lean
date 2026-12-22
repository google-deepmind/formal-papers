module

public import PaperLib.LinearAlgebra.Matrix.RowEchelon
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reduced Row-Echelon Structure of Skew-Lower-Triangular Block Hankel Matrices

Block-column decomposition of reduced row-echelon forms, prefix invariance, rank-increment
monotonicity, row-space nestedness, and block-triangularizing left multipliers with full-row-rank
trailing blocks for skew-lower-triangular block Hankel matrices over arbitrary fields.

## Main declarations

- `Matrix.skewLowerBlockHankel`: the skew-lower-triangular block Hankel matrix `D^[i]` of order `i`
  with `(p, q)` block equal to `D (p + q + 1 - i)` for `p + q ≥ i - 1` and `0` otherwise, together
  with `_def`, `_apply`, `_zero`, `_one`, and block-recurrence lemmas.
- `Matrix.blockRrefRank`, `Matrix.blockRrefDiagBlock`, `Matrix.blockRrefFullRow`: grouping the
  reduced row-echelon form of a block-column matrix `M : Matrix (Fin r) (Fin i × Fin m) K` by
  block column `j : Fin i`, establishing RREF, full row rank `blockRrefRank M j`, rank additivity
  `M.rank = ∑ j, blockRrefRank M j`, and uniqueness via
  `PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq`.
- `Matrix.blockRrefRank_skewLowerBlockHankel_eq`,
  `Matrix.blockRrefDiagBlock_skewLowerBlockHankel_eq`,
  `Matrix.blockRrefRank_skewLowerBlockHankel_eq_sub`,
  `Matrix.span_range_blockRrefDiagBlock_mono`,
  `Matrix.blockRrefRank_skewLowerBlockHankel_mono`,
  `Matrix.rank_sub_skewLowerBlockHankel_mono`: prefix invariance, rank increment formula
  `e_j = rank(D^[j+1]) - rank(D^[j])`, nestedness `span (range E_j) ≤ span (range E_k)`, and
  monotonicity `e_j ≤ e_k` for `j ≤ k < n`.
- `Matrix.prevBlockRrefSpan`, `Matrix.prevBlockRrefRank`, `Matrix.vcatBlocks`,
  `Matrix.trailingBlockCol`, `Matrix.exists_mul_skewLowerBlockHankel_blockUpper`,
  `Matrix.span_range_vcatBlocks_eq_of_eq_sub`, `Matrix.isUnit_vcatBlocks_of_eq_sub_of_eq`,
  `Matrix.rank_trailingBlockCol_eq`, `Matrix.isUnit_trailingBlockCol_of_sum_eq`: block
  upper-triangularization `Q * D^[i]` with prescribed diagonal blocks `F_j` and full row rank of
  the trailing `m`-column block `Q_1`.

## References

* Shida Cao, Bin Zhou, Guang-Ren Duan, *Determination of the output injection of invertible
  linear systems for guaranteeing a regular relative degree*, arXiv:2609.20018 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Part 1: Skew-Lower-Triangular Block Hankel Matrices -/

section SkewBlockHankel

variable {R : Type*} [Zero R] {m : ℕ}

/-- The skew-lower-triangular block Hankel matrix of order `i` formed from a matrix sequence
`D : ℕ → Matrix (Fin m) (Fin m) R`, whose `(p, q)` block is `D (p + q + 1 - i)` when
`p + q ≥ i - 1` and `0` when `p + q < i - 1`. -/
def skewLowerBlockHankel (D : ℕ → Matrix (Fin m) (Fin m) R) (i : ℕ) :
    Matrix (Fin i × Fin m) (Fin i × Fin m) R :=
  Matrix.of fun p q ↦
    if p.1.val + q.1.val < i - 1 then 0 else D (p.1.val + q.1.val + 1 - i) p.2 q.2

/-- Definitional unfolding of `Matrix.skewLowerBlockHankel`. -/
theorem skewLowerBlockHankel_def (D : ℕ → Matrix (Fin m) (Fin m) R) (i : ℕ) :
    skewLowerBlockHankel D i =
      Matrix.of fun p q ↦
        if p.1.val + q.1.val < i - 1 then 0 else D (p.1.val + q.1.val + 1 - i) p.2 q.2 := by
  unfold skewLowerBlockHankel; rfl

/-- Entrywise evaluation of `Matrix.skewLowerBlockHankel`. -/
@[simp, grind =]
theorem skewLowerBlockHankel_apply (D : ℕ → Matrix (Fin m) (Fin m) R) (i : ℕ)
    (p q : Fin i × Fin m) :
    skewLowerBlockHankel D i p q =
      if p.1.val + q.1.val < i - 1 then 0 else D (p.1.val + q.1.val + 1 - i) p.2 q.2 := by
  simp [skewLowerBlockHankel_def]

/-- Entries of `skewLowerBlockHankel D i` strictly above the skew anti-diagonal vanish. -/
theorem skewLowerBlockHankel_eq_zero_of_lt (D : ℕ → Matrix (Fin m) (Fin m) R) {i : ℕ}
    {p q : Fin i × Fin m} (h : p.1.val + q.1.val < i - 1) :
    skewLowerBlockHankel D i p q = 0 := by
  simp [h]

/-- Entries of `skewLowerBlockHankel D i` on or below the skew anti-diagonal evaluate `D`. -/
theorem skewLowerBlockHankel_eq_of_le (D : ℕ → Matrix (Fin m) (Fin m) R) {i : ℕ}
    {p q : Fin i × Fin m} (h : i - 1 ≤ p.1.val + q.1.val) :
    skewLowerBlockHankel D i p q = D (p.1.val + q.1.val + 1 - i) p.2 q.2 := by
  simp [not_lt.mpr h]

/-- The skew-lower-triangular block Hankel matrix of the zero sequence is zero. -/
@[simp]
theorem skewLowerBlockHankel_zero_seq (m i : ℕ) :
    skewLowerBlockHankel (fun _ ↦ (0 : Matrix (Fin m) (Fin m) R)) i = 0 := by
  ext p q; simp

/-- The order-`0` skew-lower-triangular block Hankel matrix is empty (hence zero). -/
@[simp]
theorem skewLowerBlockHankel_zero (D : ℕ → Matrix (Fin m) (Fin m) R) :
    skewLowerBlockHankel D 0 = 0 := by
  ext p; exact Fin.elim0 p.1

/-- The order-`1` skew-lower-triangular block Hankel matrix consists of the single block `D 0`. -/
theorem skewLowerBlockHankel_one (D : ℕ → Matrix (Fin m) (Fin m) R)
    (p q : Fin 1 × Fin m) :
    skewLowerBlockHankel D 1 p q = D 0 p.2 q.2 := by
  simp

/-- Top-left `i × k` block of `skewLowerBlockHankel D (i + k)` is identically zero. -/
theorem skewLowerBlockHankel_add_castAdd_castAdd (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i k : ℕ} (p : Fin i) (r : Fin m) (q : Fin k) (c : Fin m) :
    skewLowerBlockHankel D (i + k)
      (Fin.castAdd k p, r) (Fin.cast (Nat.add_comm k i) (Fin.castAdd i q), c) = 0 := by
  apply skewLowerBlockHankel_eq_zero_of_lt
  simp only [Fin.val_castAdd, Fin.val_cast]; omega

/-- Top-right `i × i` block of `skewLowerBlockHankel D (i + k)` equals `skewLowerBlockHankel D i`.
-/
theorem skewLowerBlockHankel_add_castAdd_natAdd (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i k : ℕ} (p : Fin i) (r : Fin m) (q : Fin i) (c : Fin m) :
    skewLowerBlockHankel D (i + k)
      (Fin.castAdd k p, r) (Fin.cast (Nat.add_comm k i) (Fin.natAdd k q), c) =
      skewLowerBlockHankel D i (p, r) (q, c) := by
  simp only [skewLowerBlockHankel_apply, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Bottom-left `k × k` block of `skewLowerBlockHankel D (i + k)` equals
`skewLowerBlockHankel D k`. -/
theorem skewLowerBlockHankel_add_natAdd_castAdd (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i k : ℕ} (p : Fin k) (r : Fin m) (q : Fin k) (c : Fin m) :
    skewLowerBlockHankel D (i + k)
      (Fin.natAdd i p, r) (Fin.cast (Nat.add_comm k i) (Fin.castAdd i q), c) =
      skewLowerBlockHankel D k (p, r) (q, c) := by
  simp only [skewLowerBlockHankel_apply, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Top-left `(0 .. i-1, 0)` block column of `skewLowerBlockHankel D (i + 1)` is zero. -/
theorem skewLowerBlockHankel_succ_castSucc_zero (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i : ℕ} (p : Fin i) (r c : Fin m) :
    skewLowerBlockHankel D (i + 1) (p.castSucc, r) (0, c) = 0 := by
  apply skewLowerBlockHankel_eq_zero_of_lt
  simp only [Fin.val_castSucc, Fin.val_zero, add_zero, add_tsub_cancel_right]; exact p.isLt

/-- Top-right `(0 .. i-1, 1 .. i)` block of `skewLowerBlockHankel D (i + 1)` equals
`skewLowerBlockHankel D i`. -/
theorem skewLowerBlockHankel_succ_castSucc_succ (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i : ℕ} (p : Fin i) (r : Fin m) (q : Fin i) (c : Fin m) :
    skewLowerBlockHankel D (i + 1) (p.castSucc, r) (q.succ, c) =
      skewLowerBlockHankel D i (p, r) (q, c) := by
  simp only [skewLowerBlockHankel_apply, Fin.val_castSucc, Fin.val_succ, add_tsub_cancel_right]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Top row `(0, 0 .. i-1)` of `skewLowerBlockHankel D (i + 1)` vanishes on the first `i`
block columns. -/
theorem skewLowerBlockHankel_succ_zero_castSucc (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i : ℕ} (r : Fin m) (q : Fin i) (c : Fin m) :
    skewLowerBlockHankel D (i + 1) (0, r) (q.castSucc, c) = 0 := by
  apply skewLowerBlockHankel_eq_zero_of_lt
  simp only [Fin.val_zero, Fin.val_castSucc, zero_add, add_tsub_cancel_right]; exact q.isLt

/-- Shifting the block row index down by `1` on the first `i` block columns of
`skewLowerBlockHankel D (i + 1)` recovers `skewLowerBlockHankel D i`. -/
theorem skewLowerBlockHankel_succ_succ_castSucc (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i : ℕ} (p : Fin i) (r : Fin m) (q : Fin i) (c : Fin m) :
    skewLowerBlockHankel D (i + 1) (p.succ, r) (q.castSucc, c) =
      skewLowerBlockHankel D i (p, r) (q, c) := by
  simp only [skewLowerBlockHankel_apply, Fin.val_succ, Fin.val_castSucc, add_tsub_cancel_right]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Bottom-left `(i, 0)` block of `skewLowerBlockHankel D (i + 1)` equals `D 0`. -/
theorem skewLowerBlockHankel_succ_last_zero (D : ℕ → Matrix (Fin m) (Fin m) R)
    (i : ℕ) (r c : Fin m) :
    skewLowerBlockHankel D (i + 1) (Fin.last i, r) (0, c) = D 0 r c := by
  simp [skewLowerBlockHankel_apply]

/-- Bottom-right `(i, 1 .. i)` block of `skewLowerBlockHankel D (i + 1)` has `(0, q')` block
equal to `D (q' + 1)`. -/
theorem skewLowerBlockHankel_succ_last_succ (D : ℕ → Matrix (Fin m) (Fin m) R)
    {i : ℕ} (r : Fin m) (q : Fin i) (c : Fin m) :
    skewLowerBlockHankel D (i + 1) (Fin.last i, r) (q.succ, c) = D (q.val + 1) r c := by
  simp only [skewLowerBlockHankel_apply, Fin.val_last, Fin.val_succ, add_tsub_cancel_right]
  split_ifs <;> first | omega | (congr 1; omega)

end SkewBlockHankel

/-! ### Part 2: Block-Column Partition of Reduced Row-Echelon Forms -/

section BlockRref

variable {K : Type*} [Field K] [DecidableEq K]

/-- Flattened list of rows of `M : Matrix ρ (Fin i × Fin m) K` along `finProdFinEquiv`. -/
noncomputable def flattenBlockRows {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) : List (Fin (i * m) → K) :=
  List.ofFn fun idx : Fin (Fintype.card ρ) ↦ fun x : Fin (i * m) ↦
    M ((Fintype.equivFin ρ).symm idx) (finProdFinEquiv.symm x)

/-- The sublist of `(pivot column, reduced row)` pairs of `TauCeti.rowReduce` whose pivot lies
in block column `j : Fin i`. -/
noncomputable def blockRrefList {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    List (Fin (i * m) × (Fin (i * m) → K)) :=
  (TauCeti.rowReduce (flattenBlockRows M)).filter fun q ↦
    decide ((finProdFinEquiv.symm q.1).1 = j)

/-- The number of reduced row-echelon pivots of `M : Matrix ρ (Fin i × Fin m) K` falling
in block column `j : Fin i`. -/
noncomputable def blockRrefRank {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) : ℕ :=
  (blockRrefList M j).length

/-- Definitional unfolding of `Matrix.blockRrefRank`. -/
theorem blockRrefRank_def {ρ : Type*} [Fintype ρ] {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K)
    (j : Fin i) :
    blockRrefRank M j = (blockRrefList M j).length := by
  unfold blockRrefRank; rfl

/-- The diagonal block `E_j` in block column `j : Fin i` of the reduced row-echelon form of
`M : Matrix ρ (Fin i × Fin m) K`. -/
noncomputable def blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    Matrix (Fin (blockRrefRank M j)) (Fin m) K :=
  Matrix.of fun s c ↦
    ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).2 (finProdFinEquiv (j, c))

/-- Definitional unfolding of `Matrix.blockRrefDiagBlock`. -/
theorem blockRrefDiagBlock_def {ρ : Type*} [Fintype ρ] {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K)
    (j : Fin i) :
    blockRrefDiagBlock M j =
      Matrix.of fun s c ↦
        ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).2 (finProdFinEquiv (j, c)) := by
  unfold blockRrefDiagBlock; rfl

/-- Entrywise evaluation of `Matrix.blockRrefDiagBlock`. -/
@[simp, grind =]
theorem blockRrefDiagBlock_apply {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i)
    (s : Fin (blockRrefRank M j)) (c : Fin m) :
    blockRrefDiagBlock M j s c =
      ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).2 (finProdFinEquiv (j, c)) := by
  simp [blockRrefDiagBlock_def]

/-- The `s`-th full reduced row-echelon row of `M` whose pivot lies in block column `j`. -/
noncomputable def blockRrefFullRow {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K)
    (j : Fin i) (s : Fin (blockRrefRank M j)) (p : Fin i × Fin m) : K :=
  ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).2 (finProdFinEquiv p)

private lemma val_finProdFinEquiv {i m : ℕ} (a : Fin i) (c : Fin m) :
    (finProdFinEquiv (a, c) : ℕ) = a.val * m + c.val := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring

private lemma finProdFinEquiv_lt_of_fst_lt {i m : ℕ} {a b : Fin i} (hab : a < b)
    (c d : Fin m) :
    finProdFinEquiv (a, c) < finProdFinEquiv (b, d) := by
  change (finProdFinEquiv (a, c) : ℕ) < (finProdFinEquiv (b, d) : ℕ)
  rw [val_finProdFinEquiv, val_finProdFinEquiv]
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ c))
  calc
    a.val * m + c.val < a.val * m + m := Nat.add_lt_add_left c.isLt _
    _ = (a.val + 1) * m := by ring
    _ ≤ b.val * m := Nat.mul_le_mul_right m hab
    _ ≤ b.val * m + d.val := Nat.le_add_right _ _

private lemma finProdFinEquiv_snd_lt_iff {i m : ℕ} (j : Fin i) (c d : Fin m) :
    finProdFinEquiv (j, c) < finProdFinEquiv (j, d) ↔ c < d := by
  change (finProdFinEquiv (j, c) : ℕ) < (finProdFinEquiv (j, d) : ℕ) ↔ c.val < d.val
  rw [val_finProdFinEquiv, val_finProdFinEquiv]; omega

private lemma mem_blockRrefList_iff {ρ : Type*} [Fintype ρ] {i m : ℕ}
    {M : Matrix ρ (Fin i × Fin m) K} {j : Fin i} {q : Fin (i * m) × (Fin (i * m) → K)} :
    q ∈ blockRrefList M j ↔
      q ∈ TauCeti.rowReduce (flattenBlockRows M) ∧ (finProdFinEquiv.symm q.1).1 = j := by
  simp [blockRrefList]

private noncomputable def blockRrefPivotCol {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) : Fin m :=
  (finProdFinEquiv.symm ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).1).2

private lemma finProdFinEquiv_blockRrefPivotCol {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) :
    finProdFinEquiv (j, blockRrefPivotCol M j s) =
      ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).1 := by
  have hmem :=
    (mem_blockRrefList_iff.mp (List.get_mem (blockRrefList M j) (s.cast (blockRrefRank_def M j)))).2
  have hp : (j, blockRrefPivotCol M j s) =
      finProdFinEquiv.symm ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).1 :=
    Prod.ext hmem.symm rfl
  rw [hp, Equiv.apply_symm_apply]

private lemma strictMono_blockRrefPivotCol {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    StrictMono (blockRrefPivotCol M j) := by
  have hp : ((blockRrefList M j).map Prod.fst).Pairwise (· < ·) :=
    ((TauCeti.pairwise_map_fst_rowReduce (flattenBlockRows M)).sublist
      (List.filter_sublist.map Prod.fst))
  have hget : StrictMono fun s : Fin (blockRrefRank M j) ↦
      ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).1 := by
    have hget' : StrictMono fun s : Fin (blockRrefList M j).length ↦
        ((blockRrefList M j).get s).1 :=
      List.pairwise_iff_get.mp (List.pairwise_map.mp hp)
    intro s₁ s₂ hlt
    exact hget' hlt
  intro s₁ s₂ hlt
  rw [← finProdFinEquiv_snd_lt_iff j, finProdFinEquiv_blockRrefPivotCol,
    finProdFinEquiv_blockRrefPivotCol]
  exact hget hlt

private lemma isLeadingEntry_blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) :
    (blockRrefDiagBlock M j).IsLeadingEntry s (blockRrefPivotCol M j s) := by
  have hmem :=
    (mem_blockRrefList_iff.mp (List.get_mem (blockRrefList M j) (s.cast (blockRrefRank_def M j)))).1
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rw [blockRrefDiagBlock_apply]
    apply TauCeti.rowReduce_eq_zero_of_lt (flattenBlockRows M) hmem
    rw [← finProdFinEquiv_blockRrefPivotCol, finProdFinEquiv_snd_lt_iff]; exact hc
  · rw [blockRrefDiagBlock_apply, finProdFinEquiv_blockRrefPivotCol,
      TauCeti.rowReduce_self (flattenBlockRows M) hmem]; exact one_ne_zero

/-- Every diagonal block `blockRrefDiagBlock M j` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    (blockRrefDiagBlock M j).IsReducedRowEchelon where
  isRowEchelon := by
    intro s₁ s₂ hlt c₂ hz; by_contra hne
    have hc₁ := isLeadingEntry_blockRrefDiagBlock M j s₂
    have hle_c : blockRrefPivotCol M j s₂ ≤ c₂ := not_lt.mp fun h ↦ hne (hc₁.1 c₂ h)
    exact (isLeadingEntry_blockRrefDiagBlock M j s₁).2
      (hz _ ((strictMono_blockRrefPivotCol M j hlt).trans_le hle_c))
  eq_one s c hc := by
    obtain rfl := (isLeadingEntry_blockRrefDiagBlock M j s).unique hc
    have hmem := (mem_blockRrefList_iff.mp
      (List.get_mem (blockRrefList M j) (s.cast (blockRrefRank_def M j)))).1
    rw [blockRrefDiagBlock_apply, finProdFinEquiv_blockRrefPivotCol]
    exact TauCeti.rowReduce_self (flattenBlockRows M) hmem
  eq_zero s₁ s₂ c hlt hc := by
    obtain rfl := (isLeadingEntry_blockRrefDiagBlock M j s₂).unique hc
    have hmem₁ := (mem_blockRrefList_iff.mp
      (List.get_mem (blockRrefList M j) (s₁.cast (blockRrefRank_def M j)))).1
    have hmem₂ := (mem_blockRrefList_iff.mp
      (List.get_mem (blockRrefList M j) (s₂.cast (blockRrefRank_def M j)))).1
    rw [blockRrefDiagBlock_apply, finProdFinEquiv_blockRrefPivotCol]
    apply TauCeti.rowReduce_eq_zero_of_ne (flattenBlockRows M) hmem₁ hmem₂
    intro heq; have hlt_c := strictMono_blockRrefPivotCol M j hlt
    rw [← finProdFinEquiv_snd_lt_iff j, finProdFinEquiv_blockRrefPivotCol,
      finProdFinEquiv_blockRrefPivotCol, heq] at hlt_c
    exact lt_irrefl _ hlt_c

/-- Every row of `blockRrefDiagBlock M j` is nonzero. -/
theorem blockRrefDiagBlock_row_ne_zero {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) :
    blockRrefDiagBlock M j s ≠ 0 :=
  (isLeadingEntry_blockRrefDiagBlock M j s).row_ne_zero

/-- The rows of `blockRrefDiagBlock M j` are linearly independent over `K`. -/
theorem linearIndependent_blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    LinearIndependent K (blockRrefDiagBlock M j) :=
  PaperLib.Matrix.IsReducedRowEchelon.linearIndependent
    (isReducedRowEchelon_blockRrefDiagBlock M j) (blockRrefDiagBlock_row_ne_zero M j)

/-- Each diagonal block `blockRrefDiagBlock M j` has full row rank `blockRrefRank M j`. -/
theorem rank_blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    (blockRrefDiagBlock M j).rank = blockRrefRank M j := by
  rw [← Matrix.finrank_span_range_row, Matrix.row_def,
    PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range
      (isReducedRowEchelon_blockRrefDiagBlock M j) (blockRrefDiagBlock_row_ne_zero M j)]

/-- The row space of `blockRrefDiagBlock M j` has dimension `blockRrefRank M j`. -/
theorem finrank_span_range_blockRrefDiagBlock {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    Module.finrank K (Submodule.span K (Set.range (blockRrefDiagBlock M j))) =
      blockRrefRank M j :=
  PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range
    (isReducedRowEchelon_blockRrefDiagBlock M j) (blockRrefDiagBlock_row_ne_zero M j)

/-- Each block-column rank `blockRrefRank M j` is bounded above by the block width `m`. -/
theorem blockRrefRank_le {ρ : Type*} [Fintype ρ] {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K)
    (j : Fin i) : blockRrefRank M j ≤ m :=
  PaperLib.Matrix.IsReducedRowEchelon.le_of_row_ne_zero
    (isReducedRowEchelon_blockRrefDiagBlock M j) (blockRrefDiagBlock_row_ne_zero M j)

/-- The sum of block-column RREF ranks equals the total rank of `M`. -/
theorem sum_blockRrefRank_eq_rank {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) :
    ∑ j : Fin i, blockRrefRank M j = M.rank := by
  have hlen : (TauCeti.rowReduce (flattenBlockRows M)).length = M.rank := by
    let M' : Matrix (Fin (Fintype.card ρ)) (Fin (i * m)) K :=
      M.reindex (Fintype.equivFin ρ) finProdFinEquiv
    have h1 := TauCeti.length_rowReduce_ofFn M'
    have hfl : List.ofFn M' = flattenBlockRows M := by unfold flattenBlockRows; congr 1
    rw [hfl, Matrix.rank_reindex] at h1; exact h1
  rw [← hlen]; simp only [blockRrefRank_def, blockRrefList]
  induction TauCeti.rowReduce (flattenBlockRows M) with
  | nil => simp
  | cons q qs ih =>
    simp only [List.length_cons]
    have hsplit : ∀ j : Fin i,
        (List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) (q :: qs)).length =
        (if (finProdFinEquiv.symm q.1).1 = j then 1 else 0) +
          (List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) qs).length := by
      intro j; simp only [List.filter_cons]
      split_ifs with h₁ h₂ h₂
      · simp [Nat.add_comm]
      · exact absurd (of_decide_eq_true h₁) h₂
      · exact absurd (decide_eq_true h₂) h₁
      · simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h), ih, Nat.add_comm]

/-- Uniqueness of `blockRrefDiagBlock M j`: any `k × m` reduced row-echelon matrix with no zero
rows spanning the same row space as `blockRrefDiagBlock M j` has `k = blockRrefRank M j` and
coincides with `blockRrefDiagBlock M j` up to row reindexing. -/
theorem eq_blockRrefDiagBlock_of_isReducedRowEchelon {ρ : Type*} [Fintype ρ] {i m k : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i)
    {A : Matrix (Fin k) (Fin m) K} (hA : A.IsReducedRowEchelon) (hA0 : ∀ s, A s ≠ 0)
    (hspan : Submodule.span K (Set.range A) =
      Submodule.span K (Set.range (blockRrefDiagBlock M j))) :
    ∃ h : k = blockRrefRank M j,
      A.reindex (finCongr h) (Equiv.refl (Fin m)) = blockRrefDiagBlock M j := by
  have hk : k = blockRrefRank M j := by
    rw [← PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range hA hA0, hspan,
      finrank_span_range_blockRrefDiagBlock]
  refine ⟨hk, ?_⟩
  let A' : Matrix (Fin (blockRrefRank M j)) (Fin m) K :=
    A.reindex (finCongr hk) (Equiv.refl (Fin m))
  have hA' : A'.IsReducedRowEchelon := ⟨fun _ _ hlt _ hz ↦ hA.isRowEchelon hlt hz,
    fun _ _ hc ↦ hA.eq_one hc, fun _ _ _ hlt hc ↦ hA.eq_zero hlt hc⟩
  have hA'0 : ∀ s, A' s ≠ 0 := fun s ↦ hA0 ((finCongr hk).symm s)
  have hA'span : Submodule.span K (Set.range A') =
      Submodule.span K (Set.range (blockRrefDiagBlock M j)) := by
    rw [← hspan]; congr 1; ext v
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨(finCongr hk).symm s, by ext c; simpa [A'] using congr_fun hs c⟩,
      fun ⟨s, hs⟩ ↦ ⟨finCongr hk s, by ext c; simpa [A'] using congr_fun hs c⟩⟩
  exact PaperLib.Matrix.IsReducedRowEchelon.eq_of_span_range_eq hA'
    (isReducedRowEchelon_blockRrefDiagBlock M j) hA'0 (blockRrefDiagBlock_row_ne_zero M j) hA'span

/-! #### Bridge Lemmas for `blockRrefFullRow` -/

private lemma span_flattenBlockRows_eq {K' : Type*} [Field K'] {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K') :
    Submodule.span K' {v | v ∈ flattenBlockRows M} =
      Submodule.span K' (Set.range fun idx : Fin (Fintype.card ρ) ↦ fun x : Fin (i * m) ↦
        M ((Fintype.equivFin ρ).symm idx) (finProdFinEquiv.symm x)) := by
  congr 1; ext v; exact List.mem_ofFn' _ v

/-- Every full RREF row `blockRrefFullRow M j s` belongs to the row space of `M`. -/
theorem blockRrefFullRow_mem_span_range {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) :
    blockRrefFullRow M j s ∈ Submodule.span K (Set.range M.row) := by
  have hmem := (mem_blockRrefList_iff.mp
    (List.get_mem (blockRrefList M j) (s.cast (blockRrefRank_def M j)))).1
  have hv : ((blockRrefList M j).get (s.cast (blockRrefRank_def M j))).2 ∈
      Submodule.span K {v | v ∈ (TauCeti.rowReduce (flattenBlockRows M)).map Prod.snd} :=
    Submodule.subset_span (List.mem_map_of_mem hmem)
  rw [TauCeti.span_rowReduce, span_flattenBlockRows_eq,
    Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨α, hα⟩ := hv
  rw [← (Fintype.equivFin ρ).symm.surjective.range_comp M.row, Matrix.row_def,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨α, funext fun p ↦ ?_⟩
  have hp := congr_fun hα (finProdFinEquiv p)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply,
    Function.comp_apply] at hp ⊢
  simpa [blockRrefFullRow] using hp

/-- Every full RREF row with pivot in block column `j` vanishes identically in all block columns
`j' < j`. -/
theorem blockRrefFullRow_eq_zero_of_lt {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) {j j' : Fin i} (hjj' : j' < j)
    (s : Fin (blockRrefRank M j)) (c : Fin m) :
    blockRrefFullRow M j s (j', c) = 0 := by
  have hmem := (mem_blockRrefList_iff.mp
    (List.get_mem (blockRrefList M j) (s.cast (blockRrefRank_def M j)))).1
  unfold blockRrefFullRow
  apply TauCeti.rowReduce_eq_zero_of_lt (flattenBlockRows M) hmem
  rw [← finProdFinEquiv_blockRrefPivotCol]
  exact finProdFinEquiv_lt_of_fst_lt hjj' c _

/-- On its diagonal block `j`, `blockRrefFullRow M j s` equals `blockRrefDiagBlock M j s`. -/
theorem blockRrefFullRow_apply_self {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) (s : Fin (blockRrefRank M j)) (c : Fin m) :
    blockRrefFullRow M j s (j, c) = blockRrefDiagBlock M j s c := by
  simp [blockRrefFullRow, blockRrefDiagBlock_apply]

/-- Every vector in the row space of `M` is a linear combination of `blockRrefFullRow M j s`. -/
theorem exists_coeffs_of_mem_span_range {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) {w : Fin i × Fin m → K}
    (hw : w ∈ Submodule.span K (Set.range M.row)) :
    ∃ α : ∀ j : Fin i, Fin (blockRrefRank M j) → K,
      w = ∑ j : Fin i, ∑ s : Fin (blockRrefRank M j), α j s • blockRrefFullRow M j s := by
  rw [← (Fintype.equivFin ρ).symm.surjective.range_comp M.row, Matrix.row_def,
    Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨β, rfl⟩ := hw
  let w' : Fin (i * m) → K :=
    fun x ↦ (∑ idx : Fin (Fintype.card ρ), β idx • M ((Fintype.equivFin ρ).symm idx))
      (finProdFinEquiv.symm x)
  have hw' : w' ∈
      Submodule.span K {v | v ∈ (TauCeti.rowReduce (flattenBlockRows M)).map Prod.snd} := by
    rw [TauCeti.span_rowReduce, span_flattenBlockRows_eq, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨β, funext fun x ↦ by simp [w']⟩
  let L := TauCeti.rowReduce (flattenBlockRows M)
  let S : Submodule K (Fin (i * m) → K) :=
    LinearMap.range (Fintype.linearCombination K fun idx : Fin L.length ↦ (L.get idx).2)
  have hle : Submodule.span K {v | v ∈ L.map Prod.snd} ≤ S := by
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, List.mem_map] at hv
    obtain ⟨q, hq, rfl⟩ := hv; obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨Pi.single idx 1, by simp [Fintype.linearCombination_apply]⟩
  obtain ⟨γ, hγ⟩ := hle hw'
  have hlist : ∀ (L' : List (Fin (i * m) × (Fin (i * m) → K))) (c : Fin L'.length → K),
      ∃ α : ∀ j : Fin i,
        Fin (L'.filter fun q ↦ decide ((finProdFinEquiv.symm q.1).1 = j)).length → K,
        ∀ x : Fin (i * m),
          (∑ idx : Fin L'.length, c idx * (L'.get idx).2 x) =
            ∑ j : Fin i, ∑ s : Fin (L'.filter fun q ↦
                decide ((finProdFinEquiv.symm q.1).1 = j)).length,
              α j s * ((L'.filter fun q ↦
                decide ((finProdFinEquiv.symm q.1).1 = j)).get s).2 x := by
    intro L'
    induction L' with
    | nil =>
      exact fun _ ↦ ⟨fun _ s ↦ Fin.elim0 s,
        fun _ ↦ (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun s _ ↦ Fin.elim0 s).symm⟩
    | cons q qs ih =>
      intro c
      obtain ⟨α', hα'⟩ := ih fun idx ↦ c idx.succ
      let j₀ : Fin i := (finProdFinEquiv.symm q.1).1
      refine ⟨fun j s ↦
        if hj : j = j₀ then
          Fin.cases (c 0) (fun s' ↦ α' j₀ s') (s.cast (by simp [hj, j₀]))
        else
          α' j (s.cast (by rw [List.filter_cons, decide_eq_false (Ne.symm hj)]; rfl)), fun x ↦ ?_⟩
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have hsucc : ∀ idx : Fin qs.length, (q :: qs).get idx.succ = qs.get idx := fun _ ↦ rfl
      have h0 : c 0 * q.2 x = ∑ j : Fin i, if j = j₀ then c 0 * q.2 x else 0 := by simp
      simp only [List.get_cons_zero, hsucc]
      rw [hα' x, h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        have hflt :
            List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j₀)) (q :: qs) =
              q :: List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j₀)) qs := by
          rw [List.filter_cons, decide_eq_true rfl]; rfl
        simp only [↓reduceDIte, ite_true]
        let L1 := List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j₀)) (q :: qs)
        let L2 := List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j₀)) qs
        have hlen1 : L1.length = L2.length + 1 := by simp [L1, L2, hflt]
        have hrhs :
            (∑ s : Fin L1.length,
                Fin.cases (c 0) (fun s' ↦ α' j₀ s') (s.cast hlen1) * (L1.get s).2 x) =
              ∑ s : Fin (L2.length + 1),
                Fin.cases (c 0) (fun s' ↦ α' j₀ s') s * (L1.get (s.cast hlen1.symm)).2 x :=
          Finset.sum_equiv (finCongr hlen1) (fun _ ↦ by simp) fun s _ ↦ by simp
        change c 0 * q.2 x + ∑ s : Fin L2.length, α' j₀ s * (L2.get s).2 x =
          ∑ s : Fin L1.length,
            Fin.cases (c 0) (fun s' ↦ α' j₀ s') (s.cast hlen1) * (L1.get s).2 x
        rw [hrhs, Fin.sum_univ_succ]
        simp only [L1, L2, hflt, List.get_eq_getElem, Fin.val_cast]; rfl
      · have hflt :
            List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) (q :: qs) =
              List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) qs := by
          rw [List.filter_cons, decide_eq_false (Ne.symm hj)]; rfl
        simp only [hj, ↓reduceDIte, ite_false, zero_add]
        let L1 := List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) (q :: qs)
        let L2 := List.filter (fun q' ↦ decide ((finProdFinEquiv.symm q'.1).1 = j)) qs
        have hlen1 : L1.length = L2.length := congr_arg List.length hflt
        change ∑ s : Fin L2.length, α' j s * (L2.get s).2 x =
          ∑ s : Fin L1.length, α' j (s.cast hlen1) * (L1.get s).2 x
        refine Finset.sum_equiv (finCongr hlen1.symm) (fun _ ↦ by simp) fun s _ ↦ ?_
        simp only [L1, L2, hflt, List.get_eq_getElem, finCongr_apply, Fin.val_cast]; rfl
  obtain ⟨α, hα⟩ := hlist L γ
  refine ⟨α, funext fun p ↦ ?_⟩
  have h1 := congr_fun hγ (finProdFinEquiv p)
  simp only [Fintype.linearCombination_apply, w', Equiv.symm_apply_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 ⊢
  rw [← h1]
  have h2 := hα (finProdFinEquiv p)
  convert h2 using 2 with j _
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rfl

end BlockRref

/-! ### Part 3: Prefix Invariance, Row-Space Nestedness, and Rank Monotonicity -/

section SkewBlockHankelRref

variable {K : Type*} [Field K] [DecidableEq K]

private lemma mem_span_range_blockRrefDiagBlock_iff {ρ : Type*} [Fintype ρ] {i m : ℕ}
    (M : Matrix ρ (Fin i × Fin m) K) (k : Fin i) (v : Fin m → K) :
    v ∈ Submodule.span K (Set.range (blockRrefDiagBlock M k)) ↔
      ∃ w ∈ Submodule.span K (Set.range M.row),
        (∀ k₀ < k, ∀ c : Fin m, w (k₀, c) = 0) ∧ (∀ c : Fin m, w (k, c) = v c) := by
  constructor
  · intro hv
    change v ∈ Submodule.span K (Set.range fun s ↦ blockRrefDiagBlock M k s) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨α, rfl⟩ := hv
    refine ⟨∑ s : Fin (blockRrefRank M k), α s • blockRrefFullRow M k s,
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (blockRrefFullRow_mem_span_range M k s),
      fun k₀ hk₀ c ↦ ?_, fun c ↦ ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        blockRrefFullRow_eq_zero_of_lt M hk₀, mul_zero, Finset.sum_const_zero]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockRrefFullRow_apply_self]
  · rintro ⟨w, hw, hzero, hval⟩
    obtain ⟨α, rfl⟩ := exists_coeffs_of_mem_span_range M hw
    have hα_lt : ∀ (m₀ : ℕ) (hm₀ : m₀ < i),
        (⟨m₀, hm₀⟩ : Fin i) < k → ∀ s : Fin (blockRrefRank M ⟨m₀, hm₀⟩), α ⟨m₀, hm₀⟩ s = 0 := by
      intro m₀
      induction m₀ using Nat.strongRecOn with
      | ind m₀ ih =>
        intro hm₀ hk₀
        let k₀ : Fin i := ⟨m₀, hm₀⟩
        have hlin : ∑ s : Fin (blockRrefRank M k₀), α k₀ s • blockRrefDiagBlock M k₀ s = 0 := by
          ext c
          have hwc := hzero k₀ hk₀ c
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwc ⊢
          rw [← hwc, Finset.sum_eq_single k₀]
          · exact Finset.sum_congr rfl fun s _ ↦ by rw [blockRrefFullRow_apply_self]
          · intro j _ hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [ih j.val hlt j.isLt (hlt.trans hk₀)]
            · simp [blockRrefFullRow_eq_zero_of_lt M hgt]
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
        exact Fintype.linearIndependent_iff.mp (linearIndependent_blockRrefDiagBlock M k₀) _ hlin
    change v ∈ Submodule.span K (Set.range fun s ↦ blockRrefDiagBlock M k s)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨α k, funext fun c ↦ ?_⟩
    have hwc := hval c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwc ⊢
    rw [← hwc, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [blockRrefFullRow_apply_self]
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hα_lt j.val j.isLt hlt]
      · simp [blockRrefFullRow_eq_zero_of_lt M hgt]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma span_range_blockRrefDiagBlock_skewLowerBlockHankel_add {m t j : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (k : Fin j) :
    Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D j) k)) =
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D (t + j))
        (Fin.cast (Nat.add_comm j t) (Fin.castAdd t k)))) := by
  ext v
  rw [mem_span_range_blockRrefDiagBlock_iff, mem_span_range_blockRrefDiagBlock_iff]
  constructor
  · rintro ⟨w_j, hw_j, hz_j, hv_j⟩
    rw [Matrix.row_def, Submodule.mem_span_range_iff_exists_fun] at hw_j
    obtain ⟨β, rfl⟩ := hw_j
    let w : Fin (t + j) × Fin m → K :=
      ∑ p : Fin j × Fin m, β p • (skewLowerBlockHankel D (t + j)).row (Fin.natAdd t p.1, p.2)
    have hw_mem : w ∈ Submodule.span K (Set.range (skewLowerBlockHankel D (t + j)).row) :=
      Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Fin.natAdd t p.1, p.2), rfl⟩)
    have hagree : ∀ (q : Fin j) (c : Fin m),
        w (Fin.cast (Nat.add_comm j t) (Fin.castAdd t q), c) =
          (∑ p : Fin j × Fin m, β p • (skewLowerBlockHankel D j).row p) (q, c) := by
      intro q c
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [skewLowerBlockHankel_add_natAdd_castAdd D p.1 p.2 q c]
    refine ⟨w, hw_mem, fun q₀ hq₀ c ↦ ?_, fun c ↦ ?_⟩
    · let q : Fin j := ⟨q₀.val, lt_trans hq₀ k.isLt⟩
      have hq_eq : q₀ = Fin.cast (Nat.add_comm j t) (Fin.castAdd t q) := Fin.ext rfl
      rw [hq_eq, hagree q c]; exact hz_j q hq₀ c
    · rw [hagree k c]; exact hv_j c
  · rintro ⟨w, hw, hz, hv⟩
    rw [Matrix.row_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨γ, rfl⟩ := hw
    let w_j : Fin j × Fin m → K :=
      ∑ p : Fin j × Fin m, γ (Fin.natAdd t p.1, p.2) • (skewLowerBlockHankel D j).row p
    have hwj_mem : w_j ∈ Submodule.span K (Set.range (skewLowerBlockHankel D j).row) :=
      Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    have hagree : ∀ (q : Fin j) (c : Fin m),
        w_j (q, c) =
          (∑ p : Fin (t + j) × Fin m, γ p • (skewLowerBlockHankel D (t + j)).row p)
            (Fin.cast (Nat.add_comm j t) (Fin.castAdd t q), c) := by
      intro q c
      simp only [w_j, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_add]
      have htop :
          (∑ p₁ : Fin t, ∑ r : Fin m,
            γ (Fin.castAdd j p₁, r) *
              skewLowerBlockHankel D (t + j) (Fin.castAdd j p₁, r)
                (Fin.cast (Nat.add_comm j t) (Fin.castAdd t q), c)) = 0 :=
        Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun r _ ↦ by
          rw [skewLowerBlockHankel_add_castAdd_castAdd D p₁ r q c, mul_zero]
      rw [htop, zero_add]
      exact Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [skewLowerBlockHankel_add_natAdd_castAdd D p₂ r q c]
    refine ⟨w_j, hwj_mem, fun q₀ hq₀ c ↦ ?_, fun c ↦ ?_⟩
    · rw [hagree q₀ c]; exact hz (Fin.cast (Nat.add_comm j t) (Fin.castAdd t q₀)) hq₀ c
    · rw [hagree k c]; exact hv c

private lemma span_range_blockRrefDiagBlock_skewLowerBlockHankel_congr {m n₁ n₂ : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hn : n₁ = n₂) (k : Fin n₁) :
    Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n₁) k)) =
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n₂)
        ⟨k.val, hn ▸ k.isLt⟩)) := by
  subst hn; rfl

private lemma span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq {m n j : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjn : j ≤ n) (k : Fin j) :
    Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D j) k)) =
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
        ⟨k.val, lt_of_lt_of_le k.isLt hjn⟩)) :=
  (span_range_blockRrefDiagBlock_skewLowerBlockHankel_add (t := n - j) D k).trans
    (span_range_blockRrefDiagBlock_skewLowerBlockHankel_congr D (Nat.sub_add_cancel hjn) _)

/-- Prefix invariance of block RREF ranks for `skewLowerBlockHankel`: for `j ≤ n` and `k : Fin j`,
the `k`-th block-column RREF rank of `D^[j]` equals that of `D^[n]`. -/
theorem blockRrefRank_skewLowerBlockHankel_eq {m n j : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjn : j ≤ n) (k : Fin j) :
    blockRrefRank (skewLowerBlockHankel D j) k =
      blockRrefRank (skewLowerBlockHankel D n) ⟨k.val, lt_of_lt_of_le k.isLt hjn⟩ :=
  (eq_blockRrefDiagBlock_of_isReducedRowEchelon (skewLowerBlockHankel D n)
    ⟨k.val, lt_of_lt_of_le k.isLt hjn⟩
    (isReducedRowEchelon_blockRrefDiagBlock (skewLowerBlockHankel D j) k)
    (blockRrefDiagBlock_row_ne_zero (skewLowerBlockHankel D j) k)
    (span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D hjn k)).1

/-- Prefix invariance of block RREF diagonal blocks for `skewLowerBlockHankel`: for `j ≤ n` and
`k : Fin j`, `blockRrefDiagBlock (skewLowerBlockHankel D j) k` coincides with that of
`skewLowerBlockHankel D n` up to row reindexing. -/
theorem blockRrefDiagBlock_skewLowerBlockHankel_eq {m n j : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjn : j ≤ n) (k : Fin j) :
    (blockRrefDiagBlock (skewLowerBlockHankel D j) k).reindex
        (finCongr (blockRrefRank_skewLowerBlockHankel_eq D hjn k)) (Equiv.refl (Fin m)) =
      blockRrefDiagBlock (skewLowerBlockHankel D n) ⟨k.val, lt_of_lt_of_le k.isLt hjn⟩ :=
  (eq_blockRrefDiagBlock_of_isReducedRowEchelon (skewLowerBlockHankel D n)
    ⟨k.val, lt_of_lt_of_le k.isLt hjn⟩
    (isReducedRowEchelon_blockRrefDiagBlock (skewLowerBlockHankel D j) k)
    (blockRrefDiagBlock_row_ne_zero (skewLowerBlockHankel D j) k)
    (span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D hjn k)).2

/-- The trailing block-column RREF rank of `D^[j + 1]` equals the rank increment
`rank(D^[j + 1]) - rank(D^[j])`. -/
theorem blockRrefRank_skewLowerBlockHankel_eq_sub {m : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (j : ℕ) :
    blockRrefRank (skewLowerBlockHankel D (j + 1)) (Fin.last j) =
      (skewLowerBlockHankel D (j + 1)).rank - (skewLowerBlockHankel D j).rank := by
  have hsum1 := sum_blockRrefRank_eq_rank (skewLowerBlockHankel D (j + 1))
  have hsum0 := sum_blockRrefRank_eq_rank (skewLowerBlockHankel D j)
  rw [Fin.sum_univ_castSucc] at hsum1
  have hpref :
      (∑ k : Fin j, blockRrefRank (skewLowerBlockHankel D (j + 1)) k.castSucc) =
        ∑ k : Fin j, blockRrefRank (skewLowerBlockHankel D j) k :=
    Finset.sum_congr rfl fun k _ ↦ (blockRrefRank_skewLowerBlockHankel_eq D (Nat.le_succ j) k).symm
  rw [hpref, hsum0] at hsum1; omega

private lemma span_range_blockRrefDiagBlock_last_le_last_succ {m i : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) :
    Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D (i + 1))
        (Fin.last i))) ≤
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D (i + 2))
        (Fin.last (i + 1)))) := by
  intro v hv
  rw [mem_span_range_blockRrefDiagBlock_iff] at hv ⊢
  obtain ⟨w, hw, hz, hval⟩ := hv
  rw [Matrix.row_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨β, rfl⟩ := hw
  let w' : Fin (i + 2) × Fin m → K :=
    ∑ p : Fin (i + 1) × Fin m, β p • (skewLowerBlockHankel D (i + 2)).row (p.1.castSucc, p.2)
  have hw'_mem : w' ∈ Submodule.span K (Set.range (skewLowerBlockHankel D (i + 2)).row) :=
    Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p.1.castSucc, p.2), rfl⟩)
  refine ⟨w', hw'_mem, fun q' hq' c ↦ ?_, fun c ↦ ?_⟩
  · revert hq'
    refine Fin.cases (fun _ ↦ ?_) (fun q hq' ↦ ?_) q'
    · simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [skewLowerBlockHankel_succ_castSucc_zero D p.1 p.2 c, mul_zero]
    · have hq : q < Fin.last i := Fin.succ_lt_succ_iff.mp hq'
      have hq_eq : w' (q.succ, c) =
          (∑ p : Fin (i + 1) × Fin m, β p • (skewLowerBlockHankel D (i + 1)).row p) (q, c) := by
        simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [skewLowerBlockHankel_succ_castSucc_succ D p.1 p.2 q c]
      rw [hq_eq]; exact hz q hq c
  · have hlast : Fin.last (i + 1) = (Fin.last i).succ := Fin.ext rfl
    have hq_eq : w' ((Fin.last i).succ, c) =
        (∑ p : Fin (i + 1) × Fin m, β p • (skewLowerBlockHankel D (i + 1)).row p)
          (Fin.last i, c) := by
      simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [skewLowerBlockHankel_succ_castSucc_succ D p.1 p.2 (Fin.last i) c]
    rw [hlast, hq_eq]; exact hval c

/-- Row-space nestedness for `skewLowerBlockHankel`: for `j ≤ k < n`, the row space of `E_j` is
contained in the row space of `E_k`. -/
theorem span_range_blockRrefDiagBlock_mono {m n j k : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjk : j ≤ k) (hkn : k < n) :
    Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
        ⟨j, lt_of_le_of_lt hjk hkn⟩)) ≤
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n) ⟨k, hkn⟩)) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hkn
    have h0 :
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D (k + 1))
          (Fin.last k))) =
          Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
            ⟨k, hk_lt⟩)) :=
      span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D (Nat.succ_le_of_lt hk_lt) (Fin.last k)
    have h1 :
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D (k + 2))
          (Fin.last (k + 1)))) =
          Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
            ⟨k + 1, hkn⟩)) :=
      span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D (Nat.succ_le_of_lt hkn)
        (Fin.last (k + 1))
    exact (ih hk_lt).trans
      (h0.symm.trans_le ((span_range_blockRrefDiagBlock_last_le_last_succ D).trans h1.le))

/-- Monotonicity of block-column RREF ranks `e_j ≤ e_k` for `j ≤ k < n`. -/
theorem blockRrefRank_skewLowerBlockHankel_mono {m n j k : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjk : j ≤ k) (hkn : k < n) :
    blockRrefRank (skewLowerBlockHankel D n) ⟨j, lt_of_le_of_lt hjk hkn⟩ ≤
      blockRrefRank (skewLowerBlockHankel D n) ⟨k, hkn⟩ := by
  conv_lhs => rw [← finrank_span_range_blockRrefDiagBlock]
  conv_rhs => rw [← finrank_span_range_blockRrefDiagBlock]
  exact Submodule.finrank_mono (span_range_blockRrefDiagBlock_mono D hjk hkn)

end SkewBlockHankelRref

/-- Monotonicity of rank increments `rank(D^[j + 1]) - rank(D^[j]) ≤ rank(D^[k + 1]) - rank(D^[k])`
for `j ≤ k`. -/
theorem rank_sub_skewLowerBlockHankel_mono {K : Type*} [Field K] {m j k : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (hjk : j ≤ k) :
    (skewLowerBlockHankel D (j + 1)).rank - (skewLowerBlockHankel D j).rank ≤
      (skewLowerBlockHankel D (k + 1)).rank - (skewLowerBlockHankel D k).rank := by
  classical
  rw [← blockRrefRank_skewLowerBlockHankel_eq_sub D j,
    ← blockRrefRank_skewLowerBlockHankel_eq_sub D k,
    blockRrefRank_skewLowerBlockHankel_eq D (Nat.succ_le_succ hjk) (Fin.last j)]
  exact blockRrefRank_skewLowerBlockHankel_mono D hjk (Nat.lt_succ_self k)

/-! ### Part 4: Block-Upper-Triangularization and Trailing-Block Full Row Rank -/

section BlockTriangularize

private lemma linearIndependent_row_of_rank_eq {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (h : A.rank = r) : LinearIndependent K A.row :=
  linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Fintype.card_fin]; exact h.symm.trans (Matrix.finrank_span_range_row A).symm)

private lemma rank_eq_of_linearIndependent_row {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (h : LinearIndependent K A.row) : A.rank = r := by
  rw [← Matrix.finrank_span_range_row, finrank_span_eq_card h, Fintype.card_fin]

private lemma isUnit_det_of_rank_eq {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (h : A.rank = m) : IsUnit A.det := by
  have hcol : LinearIndependent K A.transpose.col := linearIndependent_row_of_rank_eq A h
  have hinj : Function.Injective (Matrix.toLin' A.transpose) :=
    Matrix.mulVec_injective_iff.mpr hcol
  have hsurj : Function.Surjective (Matrix.toLin' A.transpose) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose B hB using fun j : Fin m ↦ hsurj (Pi.single j 1)
  have hmul : A.transpose * Matrix.of (fun r c ↦ B c r) = 1 := by
    ext r c; have hc := congr_fun (hB c) r
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, Pi.single_apply, mul_comm] using hc
  have hdet : A.det * (Matrix.of (fun r c ↦ B c r)).det = 1 := by
    rw [← Matrix.det_transpose A, ← Matrix.det_mul, hmul, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

/-- The previous diagonal-block row space `span(range E_{j-1})` (or `⊥` when `j = 0`). -/
noncomputable def prevBlockRrefSpan {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) : Submodule K (Fin m → K) :=
  if h : j.val = 0 then ⊥
  else Submodule.span K (Set.range (blockRrefDiagBlock M
    ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans j.isLt⟩))

/-- Definitional unfolding of `Matrix.prevBlockRrefSpan`. -/
theorem prevBlockRrefSpan_def {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    prevBlockRrefSpan M j =
      if h : j.val = 0 then ⊥
      else Submodule.span K (Set.range (blockRrefDiagBlock M
        ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans j.isLt⟩)) := by
  unfold prevBlockRrefSpan; rfl

@[simp]
theorem prevBlockRrefSpan_zero {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (hi : 0 < i) :
    prevBlockRrefSpan M ⟨0, hi⟩ = ⊥ := by simp [prevBlockRrefSpan_def]

@[simp]
theorem prevBlockRrefSpan_succ {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m k : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (hk : k + 1 < i) :
    prevBlockRrefSpan M ⟨k + 1, hk⟩ =
      Submodule.span K (Set.range (blockRrefDiagBlock M ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  simp [prevBlockRrefSpan_def]

/-- The previous block-column RREF rank `e_{j-1}` (or `0` when `j = 0`). -/
noncomputable def prevBlockRrefRank {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) : ℕ :=
  if h : j.val = 0 then 0
  else blockRrefRank M ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans j.isLt⟩

/-- Definitional unfolding of `Matrix.prevBlockRrefRank`. -/
theorem prevBlockRrefRank_def {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    prevBlockRrefRank M j =
      if h : j.val = 0 then 0
      else blockRrefRank M
        ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans j.isLt⟩ := by
  unfold prevBlockRrefRank; rfl

@[simp]
theorem prevBlockRrefRank_zero {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (hi : 0 < i) :
    prevBlockRrefRank M ⟨0, hi⟩ = 0 := by simp [prevBlockRrefRank_def]

@[simp]
theorem prevBlockRrefRank_succ {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m k : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (hk : k + 1 < i) :
    prevBlockRrefRank M ⟨k + 1, hk⟩ = blockRrefRank M ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevBlockRrefRank_def]

/-- Dimension of `prevBlockRrefSpan M j`. -/
theorem finrank_prevBlockRrefSpan {K : Type*} [Field K] [DecidableEq K] {ρ : Type*} [Fintype ρ]
    {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (j : Fin i) :
    Module.finrank K (prevBlockRrefSpan M j) = prevBlockRrefRank M j := by
  rcases j with ⟨_ | j₀, hj⟩
  · simp
  · rw [prevBlockRrefSpan_succ, prevBlockRrefRank_succ, finrank_span_range_blockRrefDiagBlock]

/-- For `skewLowerBlockHankel D n`, `prevBlockRrefSpan` is contained in the current diagonal
block's row space. -/
theorem prevBlockRrefSpan_le_span_range {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (j : Fin n) :
    prevBlockRrefSpan (skewLowerBlockHankel D n) j ≤
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n) j)) := by
  rw [prevBlockRrefSpan_def]
  split_ifs with h
  · exact bot_le
  · exact span_range_blockRrefDiagBlock_mono D (Nat.sub_le j.val 1) j.isLt

/-- For `skewLowerBlockHankel D n`, `prevBlockRrefRank` is bounded above by `blockRrefRank`. -/
theorem prevBlockRrefRank_le {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    (D : ℕ → Matrix (Fin m) (Fin m) K) (j : Fin n) :
    prevBlockRrefRank (skewLowerBlockHankel D n) j ≤
      blockRrefRank (skewLowerBlockHankel D n) j := by
  rw [← finrank_prevBlockRrefSpan, ← finrank_span_range_blockRrefDiagBlock]
  exact Submodule.finrank_mono (prevBlockRrefSpan_le_span_range D j)

/-- Vertical stacking of a family of `f j × m` matrices `F j` (`j : Fin i`) into a single
`(∑ j, f j) × m` matrix via `finSigmaFinEquiv`. -/
def vcatBlocks {i m : ℕ} {f : Fin i → ℕ} {R : Type*}
    (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) R) :
    Matrix (Fin (∑ j : Fin i, f j)) (Fin m) R :=
  Matrix.of fun idx c ↦ F (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 c

/-- Definitional unfolding of `Matrix.vcatBlocks`. -/
theorem vcatBlocks_def {i m : ℕ} {f : Fin i → ℕ} {R : Type*}
    (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) R) :
    vcatBlocks F =
      Matrix.of fun idx c ↦ F (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 c := by
  unfold vcatBlocks; rfl

/-- Entrywise evaluation of `Matrix.vcatBlocks`. -/
@[simp, grind =]
theorem vcatBlocks_apply {i m : ℕ} {f : Fin i → ℕ} {R : Type*}
    (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) R) (idx : Fin (∑ j : Fin i, f j)) (c : Fin m) :
    vcatBlocks F idx c = F (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 c := by
  simp [vcatBlocks_def]

/-- Block-row evaluation of `Matrix.vcatBlocks` at `finSigmaFinEquiv ⟨j, s⟩`. -/
@[simp]
theorem vcatBlocks_finSigmaFinEquiv {i m : ℕ} {f : Fin i → ℕ} {R : Type*}
    (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) R) (j : Fin i) (s : Fin (f j)) :
    vcatBlocks F (finSigmaFinEquiv ⟨j, s⟩) = F j s := by
  ext c; rw [vcatBlocks_apply, Equiv.symm_apply_apply]

/-- The row space of `vcatBlocks F` is the supremum of the row spaces of the component blocks `F j`.
-/
theorem span_range_vcatBlocks_eq_iSup {K : Type*} [Semiring K] {i m : ℕ} {f : Fin i → ℕ}
    (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K) :
    Submodule.span K (Set.range (vcatBlocks F)) =
      ⨆ j : Fin i, Submodule.span K (Set.range (F j)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨idx, rfl⟩
    let p := finSigmaFinEquiv.symm idx
    have hp : vcatBlocks F idx = F p.1 p.2 := by ext c; simp [p]
    rw [hp]; exact Submodule.mem_iSup_of_mem p.1 (Submodule.subset_span ⟨p.2, rfl⟩)
  · refine iSup_le fun j ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨finSigmaFinEquiv ⟨j, s⟩, vcatBlocks_finSigmaFinEquiv F j s⟩

/-- The trailing (last) `m`-column block `Q_1 : Matrix (Fin r) (Fin m) R` of a block-row matrix
`Q : Matrix (Fin r) (Fin i × Fin m) R` (defined as `0` when `i = 0`). -/
def trailingBlockCol {r i m : ℕ} {R : Type*} [Zero R]
    (Q : Matrix (Fin r) (Fin i × Fin m) R) : Matrix (Fin r) (Fin m) R :=
  if hi : 0 < i then Matrix.of fun row c ↦ Q row (⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩, c)
  else 0

/-- Definitional unfolding of `Matrix.trailingBlockCol`. -/
theorem trailingBlockCol_def {r i m : ℕ} {R : Type*} [Zero R]
    (Q : Matrix (Fin r) (Fin i × Fin m) R) :
    trailingBlockCol Q =
      if hi : 0 < i then Matrix.of fun row c ↦ Q row (⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩, c)
      else 0 := by
  unfold trailingBlockCol; rfl

@[simp]
theorem trailingBlockCol_zero {r m : ℕ} {R : Type*} [Zero R]
    (Q : Matrix (Fin r) (Fin 0 × Fin m) R) :
    trailingBlockCol Q = 0 := by
  simp [trailingBlockCol_def]

@[simp]
theorem trailingBlockCol_succ {r i m : ℕ} {R : Type*} [Zero R]
    (Q : Matrix (Fin r) (Fin (i + 1) × Fin m) R) :
    trailingBlockCol Q = Matrix.of fun row c ↦ Q row (Fin.last i, c) := by
  simp [trailingBlockCol_def, Fin.last]

@[simp, grind =]
theorem trailingBlockCol_succ_apply {r i m : ℕ} {R : Type*} [Zero R]
    (Q : Matrix (Fin r) (Fin (i + 1) × Fin m) R) (row : Fin r) (c : Fin m) :
    trailingBlockCol Q row c = Q row (Fin.last i, c) := by simp

/-- Existence of a block-upper-triangularizing left multiplier `Q` for `skewLowerBlockHankel D i`
whose diagonal blocks are any prescribed matrices `F j` with row spaces contained in `E_j`. -/
theorem exists_mul_skewLowerBlockHankel_blockUpper {K : Type*} [Field K] [DecidableEq K]
    {m n i : ℕ} (D : ℕ → Matrix (Fin m) (Fin m) K) (hin : i ≤ n)
    {f : Fin i → ℕ} (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K)
    (hFspan : ∀ j : Fin i,
      Submodule.span K (Set.range (F j)) ≤
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩))) :
    ∃ Q : Matrix (Fin (∑ j : Fin i, f j)) (Fin i × Fin m) K,
      (∀ (j : Fin i) (s : Fin (f j)) (c : Fin m),
        (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j, c) = F j s c) ∧
      (∀ (j j' : Fin i), j' < j → ∀ (s : Fin (f j)) (c : Fin m),
        (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j', c) = 0) := by
  have hex_row : ∀ (j : Fin i) (s : Fin (f j)),
      ∃ q : Fin i × Fin m → K,
        (∀ c : Fin m, (q ᵥ* skewLowerBlockHankel D i) (j, c) = F j s c) ∧
        (∀ j' : Fin i, j' < j → ∀ c : Fin m, (q ᵥ* skewLowerBlockHankel D i) (j', c) = 0) := by
    intro j s
    have hmem_n : F j s ∈
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)) :=
      hFspan j (Submodule.subset_span ⟨s, rfl⟩)
    rw [← span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D hin j] at hmem_n
    change F j s ∈
      Submodule.span K (Set.range fun t ↦ blockRrefDiagBlock (skewLowerBlockHankel D i) j t)
        at hmem_n
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_n
    obtain ⟨κ, hκ⟩ := hmem_n
    let w : Fin i × Fin m → K :=
      ∑ t : Fin (blockRrefRank (skewLowerBlockHankel D i) j),
        κ t • blockRrefFullRow (skewLowerBlockHankel D i) j t
    have hw_mem : w ∈ Submodule.span K (Set.range (skewLowerBlockHankel D i).row) :=
      Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ _ (blockRrefFullRow_mem_span_range (skewLowerBlockHankel D i) j t)
    rw [Matrix.row_def, Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨q, hq⟩ := hw_mem
    refine ⟨q, fun c ↦ ?_, fun j' hj' c ↦ ?_⟩
    · have hqc := congr_fun hq (j, c)
      have hκc := congr_fun hκ c
      simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
        blockRrefFullRow_apply_self] at hqc hκc ⊢
      rw [hqc, hκc]
    · have hqc := congr_fun hq (j', c)
      simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
        blockRrefFullRow_eq_zero_of_lt (skewLowerBlockHankel D i) hj', mul_zero,
        Finset.sum_const_zero] at hqc ⊢
      exact hqc
  choose q hq_diag hq_below using hex_row
  refine ⟨Matrix.of fun idx p ↦ q (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 p,
    fun j s c ↦ ?_, fun j j' hj' s c ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.of_apply]; rw [Equiv.symm_apply_apply]; exact hq_diag j s c
  · simp only [Matrix.mul_apply, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
    exact hq_below j s j' hj' c

/-- When each `F j` has full row rank `d''_j = e_j - e_{j-1}` and is disjoint from `E_{j-1}`,
the stacked matrix `vcatBlocks F` spans the row space of `E_{i-1}`. -/
theorem span_range_vcatBlocks_eq_of_eq_sub {K : Type*} [Field K] [DecidableEq K]
    {m n i : ℕ} (D : ℕ → Matrix (Fin m) (Fin m) K) (hi : 0 < i) (hin : i ≤ n)
    {f : Fin i → ℕ} (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K)
    (hFrank : ∀ j : Fin i, (F j).rank = f j)
    (hFspan : ∀ j : Fin i,
      Submodule.span K (Set.range (F j)) ≤
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)))
    (hFdisj : ∀ j : Fin i,
      Disjoint (Submodule.span K (Set.range (F j)))
        (prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩))
    (hf : ∀ j : Fin i,
      f j = blockRrefRank (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩ -
        prevBlockRrefRank (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩) :
    Submodule.span K (Set.range (vcatBlocks F)) =
      Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
        ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt hi Nat.zero_lt_one) hin⟩)) := by
  let H := skewLowerBlockHankel D n
  let V : ∀ k : ℕ, k < i → Submodule K (Fin m → K) := fun k hk ↦
    Submodule.span K (Set.range (blockRrefDiagBlock H ⟨k, lt_of_lt_of_le hk hin⟩))
  have hprefix : ∀ (k : ℕ) (hk : k < i),
      (⨆ (j : Fin i) (_ : j.val ≤ k), Submodule.span K (Set.range (F j))) = V k hk := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have hsup0 :
          (⨆ (j : Fin i) (_ : j.val ≤ 0), Submodule.span K (Set.range (F j))) =
            Submodule.span K (Set.range (F ⟨0, hk0⟩)) := by
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          have hj0 : j = ⟨0, hk0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
          subst hj0; exact le_rfl
        · exact le_iSup₂ (f := fun (j : Fin i) (_ : j.val ≤ 0) ↦ Submodule.span K (Set.range (F j)))
            ⟨0, hk0⟩ (le_refl 0)
      rw [hsup0]
      apply Submodule.eq_of_le_of_finrank_eq (hFspan ⟨0, hk0⟩)
      have hrank0 : Module.finrank K (Submodule.span K (Set.range (F ⟨0, hk0⟩))) = f ⟨0, hk0⟩ :=
        (Matrix.finrank_span_range_row (F ⟨0, hk0⟩)).trans (hFrank ⟨0, hk0⟩)
      rw [hrank0, hf ⟨0, hk0⟩, prevBlockRrefRank_zero, Nat.sub_zero,
        finrank_span_range_blockRrefDiagBlock]
    | succ k ih =>
      intro hk1
      have hk : k < i := Nat.lt_of_succ_lt hk1
      have hsup_split :
          (⨆ (j : Fin i) (_ : j.val ≤ k + 1), Submodule.span K (Set.range (F j))) =
            V k hk ⊔ Submodule.span K (Set.range (F ⟨k + 1, hk1⟩)) := by
        rw [← ih hk]
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          rcases Nat.of_le_succ hj with hle | heq
          · exact le_sup_of_le_left
              (le_iSup₂ (f :=
                  fun (j' : Fin i) (_ : j'.val ≤ k) ↦ Submodule.span K (Set.range (F j')))
                j hle)
          · have hj_eq : j = ⟨k + 1, hk1⟩ := Fin.ext heq
            subst hj_eq; exact le_sup_right
        · refine sup_le (iSup₂_le fun j hj ↦ ?_) ?_
          · exact le_iSup₂
              (f := fun (j' : Fin i) (_ : j'.val ≤ k + 1) ↦ Submodule.span K (Set.range (F j')))
              j (Nat.le_succ_of_le hj)
          · exact le_iSup₂
              (f := fun (j' : Fin i) (_ : j'.val ≤ k + 1) ↦ Submodule.span K (Set.range (F j')))
              ⟨k + 1, hk1⟩ (le_refl (k + 1))
      rw [hsup_split]
      have hV_le : V k hk ≤ V (k + 1) hk1 :=
        span_range_blockRrefDiagBlock_mono D (Nat.le_succ k) (lt_of_lt_of_le hk1 hin)
      have hle : V k hk ⊔ Submodule.span K (Set.range (F ⟨k + 1, hk1⟩)) ≤ V (k + 1) hk1 :=
        sup_le hV_le (hFspan ⟨k + 1, hk1⟩)
      have hprev_eq : prevBlockRrefSpan H ⟨k + 1, lt_of_lt_of_le hk1 hin⟩ = V k hk :=
        prevBlockRrefSpan_succ H (lt_of_lt_of_le hk1 hin)
      have hdisj : Disjoint (V k hk) (Submodule.span K (Set.range (F ⟨k + 1, hk1⟩))) := by
        rw [← hprev_eq]; exact (hFdisj ⟨k + 1, hk1⟩).symm
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        (V k hk) (Submodule.span K (Set.range (F ⟨k + 1, hk1⟩)))
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
      have hrank1 :
          Module.finrank K (Submodule.span K (Set.range (F ⟨k + 1, hk1⟩))) = f ⟨k + 1, hk1⟩ :=
        (Matrix.finrank_span_range_row (F ⟨k + 1, hk1⟩)).trans (hFrank ⟨k + 1, hk1⟩)
      have hdim_F :
          Module.finrank K (Submodule.span K (Set.range (F ⟨k + 1, hk1⟩))) =
            blockRrefRank H ⟨k + 1, lt_of_lt_of_le hk1 hin⟩ -
              blockRrefRank H ⟨k, lt_of_lt_of_le hk hin⟩ := by
        rw [hrank1, hf ⟨k + 1, hk1⟩, prevBlockRrefRank_succ H (lt_of_lt_of_le hk1 hin)]
      have hrank_le :
          blockRrefRank H ⟨k, lt_of_lt_of_le hk hin⟩ ≤
            blockRrefRank H ⟨k + 1, lt_of_lt_of_le hk1 hin⟩ :=
        blockRrefRank_skewLowerBlockHankel_mono D (Nat.le_succ k) (lt_of_lt_of_le hk1 hin)
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [hdim, finrank_span_range_blockRrefDiagBlock, hdim_F,
        finrank_span_range_blockRrefDiagBlock]
      omega
  rw [span_range_vcatBlocks_eq_iSup]
  have hlast :
      (⨆ j : Fin i, Submodule.span K (Set.range (F j))) =
        ⨆ (j : Fin i) (_ : j.val ≤ i - 1), Submodule.span K (Set.range (F j)) := by
    apply le_antisymm
    · refine iSup_le fun j ↦ ?_
      exact le_iSup₂
        (f := fun (j' : Fin i) (_ : j'.val ≤ i - 1) ↦ Submodule.span K (Set.range (F j')))
        j (Nat.le_sub_one_of_lt j.isLt)
    · refine iSup₂_le fun j _ ↦ le_iSup (fun j' : Fin i ↦ Submodule.span K (Set.range (F j'))) j
  rw [hlast]
  exact hprefix (i - 1) (Nat.sub_lt hi Nat.zero_lt_one)

/-- When `f j = d''_j` for all `j : Fin i` and `∑ j, f j = m`, the stacked matrix `vcatBlocks F`
is nonsingular. -/
theorem isUnit_vcatBlocks_of_eq_sub_of_eq {K : Type*} [Field K] [DecidableEq K]
    {m n i : ℕ} (D : ℕ → Matrix (Fin m) (Fin m) K) (hin : i ≤ n)
    {f : Fin i → ℕ} (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K)
    (hFrank : ∀ j : Fin i, (F j).rank = f j)
    (hFspan : ∀ j : Fin i,
      Submodule.span K (Set.range (F j)) ≤
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)))
    (hFdisj : ∀ j : Fin i,
      Disjoint (Submodule.span K (Set.range (F j)))
        (prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩))
    (hf : ∀ j : Fin i,
      f j = blockRrefRank (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩ -
        prevBlockRrefRank (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)
    (hsum : ∑ j : Fin i, f j = m) :
    IsUnit ((vcatBlocks F).reindex (finCongr hsum) (Equiv.refl (Fin m))).det := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.det_isEmpty]; exact isUnit_one
  · have hi : 0 < i := by
      by_contra hi0
      have hi_eq : i = 0 := Nat.eq_zero_of_not_pos hi0
      subst hi_eq; simp at hsum; omega
    apply isUnit_det_of_rank_eq
    rw [Matrix.rank_reindex, ← Matrix.finrank_span_range_row, Matrix.row_def,
      span_range_vcatBlocks_eq_of_eq_sub D hi hin F hFrank hFspan hFdisj hf,
      finrank_span_range_blockRrefDiagBlock]
    have hsum_tel : ∀ (k : ℕ) (hk : k < i),
        (∑ j : Fin i with j.val ≤ k, f j) =
          blockRrefRank (skewLowerBlockHankel D n) ⟨k, lt_of_lt_of_le hk hin⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk0
        have hfilt : (Finset.univ.filter fun j : Fin i ↦ j.val ≤ 0) = {⟨0, hk0⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton, hf ⟨0, hk0⟩, prevBlockRrefRank_zero, Nat.sub_zero]
      | succ k ih =>
        intro hk1
        have hk : k < i := Nat.lt_of_succ_lt hk1
        have hfilt :
            (Finset.univ.filter fun j : Fin i ↦ j.val ≤ k + 1) =
              insert ⟨k + 1, hk1⟩ (Finset.univ.filter fun j : Fin i ↦ j.val ≤ k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨k + 1, hk1⟩ : Fin i) ∉ Finset.univ.filter (fun j : Fin i ↦ j.val ≤ k) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, ih hk, hf ⟨k + 1, hk1⟩,
          prevBlockRrefRank_succ _ (lt_of_lt_of_le hk1 hin)]
        have hmono :
            blockRrefRank (skewLowerBlockHankel D n) ⟨k, lt_of_lt_of_le hk hin⟩ ≤
              blockRrefRank (skewLowerBlockHankel D n) ⟨k + 1, lt_of_lt_of_le hk1 hin⟩ :=
          blockRrefRank_skewLowerBlockHankel_mono D (Nat.le_succ k) (lt_of_lt_of_le hk1 hin)
        dsimp only at hmono ⊢
        omega
    have hall : (Finset.univ.filter fun j : Fin i ↦ j.val ≤ i - 1) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.le_sub_one_of_lt j.isLt
    have hlast := hsum_tel (i - 1) (Nat.sub_lt hi Nat.zero_lt_one)
    rw [hall] at hlast
    omega

/-- For any left multiplier `Q` making `Q * D^[i]` block upper-triangular with diagonal blocks `F j`
satisfying full row rank and disjointness from `E_{j-1}`, the trailing `m`-column block `Q_1` has
full row rank `∑ j, f j`. -/
theorem rank_trailingBlockCol_eq {K : Type*} [Field K] [DecidableEq K]
    {m n i : ℕ} (D : ℕ → Matrix (Fin m) (Fin m) K) (hin : i ≤ n)
    {f : Fin i → ℕ} (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K)
    (hFrank : ∀ j : Fin i, (F j).rank = f j)
    (hFspan : ∀ j : Fin i,
      Submodule.span K (Set.range (F j)) ≤
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)))
    (hFdisj : ∀ j : Fin i,
      Disjoint (Submodule.span K (Set.range (F j)))
        (prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩))
    {Q : Matrix (Fin (∑ j : Fin i, f j)) (Fin i × Fin m) K}
    (hdiag : ∀ (j : Fin i) (s : Fin (f j)) (c : Fin m),
      (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j, c) = F j s c)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (f j)) (c : Fin m),
      (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j', c) = 0) :
    (trailingBlockCol Q).rank = ∑ j : Fin i, f j := by
  apply rank_eq_of_linearIndependent_row
  rw [Fintype.linearIndependent_iff]
  intro u hu
  cases i with
  | zero => intro idx; exact Fin.elim0 (finSigmaFinEquiv.symm idx).1
  | succ i' =>
    have hu_col : ∀ c : Fin m, (∑ idx, u idx * Q idx (Fin.last i', c)) = 0 := by
      intro c
      have hc := congr_fun hu c
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        trailingBlockCol_succ_apply, Pi.zero_apply] using hc
    let w : Fin (i' + 1) × Fin m → K :=
      ∑ idx : Fin (∑ j : Fin (i' + 1), f j),
        u idx • (Q * skewLowerBlockHankel D (i' + 1)).row idx
    have hw_expand : ∀ (q' : Fin (i' + 1)) (c : Fin m),
        w (q', c) =
          ∑ p₀ : Fin i', ∑ r : Fin m,
            (∑ idx, u idx * Q idx (p₀.castSucc, r)) *
              skewLowerBlockHankel D (i' + 1) (p₀.castSucc, r) (q', c) := by
      intro q' c
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        Matrix.mul_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have hlast0 :
          (∑ r : Fin m, ∑ idx, u idx * (Q idx (Fin.last i', r) *
            skewLowerBlockHankel D (i' + 1) (Fin.last i', r) (q', c))) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hfac :
              (∑ idx, u idx * (Q idx (Fin.last i', r) *
                skewLowerBlockHankel D (i' + 1) (Fin.last i', r) (q', c))) =
              (∑ idx, u idx * Q idx (Fin.last i', r)) *
                skewLowerBlockHankel D (i' + 1) (Fin.last i', r) (q', c) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun idx _ ↦ by ring
          rw [hfac, hu_col r, zero_mul]
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun idx _ ↦ by ring
    have hw_zero : ∀ c : Fin m, w (0, c) = 0 := by
      intro c; rw [hw_expand]
      exact Finset.sum_eq_zero fun p₀ _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [skewLowerBlockHankel_succ_castSucc_zero D p₀ r c, mul_zero]
    have hu0 : ∀ s : Fin (f 0), u (finSigmaFinEquiv ⟨0, s⟩) = 0 := by
      have hlin0 : ∑ s : Fin (f 0), u (finSigmaFinEquiv ⟨0, s⟩) • F 0 s = 0 := by
        ext c
        have hw0 := hw_zero c
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hw0 ⊢
        rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Fin.sum_univ_succ] at hw0
        have htail :
            (∑ j : Fin i', ∑ s : Fin (f j.succ),
              u (finSigmaFinEquiv ⟨j.succ, s⟩) *
                (Q * skewLowerBlockHankel D (i' + 1))
                  (finSigmaFinEquiv ⟨j.succ, s⟩) (0, c)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ by
            rw [hbelow j.succ 0 (Fin.succ_pos j) s c, mul_zero]
        rw [htail, add_zero] at hw0
        convert hw0 using 2 with s _
        rw [hdiag 0 s c]
      exact Fintype.linearIndependent_iff.mp
        (linearIndependent_row_of_rank_eq (F 0) (hFrank 0)) _ hlin0
    let w_bar : Fin i' × Fin m → K :=
      ∑ p₀ : Fin i', ∑ r : Fin m,
        (∑ idx, u idx * Q idx (p₀.castSucc, r)) • (skewLowerBlockHankel D i').row (p₀, r)
    have hw_bar_mem : w_bar ∈ Submodule.span K (Set.range (skewLowerBlockHankel D i').row) :=
      Submodule.sum_mem _ fun p₀ _ ↦ Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p₀, r), rfl⟩)
    have hw_succ : ∀ (q : Fin i') (c : Fin m), w (q.succ, c) = w_bar (q, c) := by
      intro q c; rw [hw_expand]
      simp only [w_bar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      refine Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [skewLowerBlockHankel_succ_castSucc_succ D p₀ r q c]
    obtain ⟨α, hα⟩ := exists_coeffs_of_mem_span_range (skewLowerBlockHankel D i') hw_bar_mem
    have hind : ∀ (m₀ : ℕ) (hm₀ : m₀ < i'),
        (∀ s : Fin (f (⟨m₀, hm₀⟩ : Fin i').succ),
          u (finSigmaFinEquiv ⟨(⟨m₀, hm₀⟩ : Fin i').succ, s⟩) = 0) ∧
        (∀ t : Fin (blockRrefRank (skewLowerBlockHankel D i') ⟨m₀, hm₀⟩),
          α ⟨m₀, hm₀⟩ t = 0) := by
      intro m₀
      induction m₀ using Nat.strongRecOn with
      | ind m₀ ih =>
        intro hm₀
        let k : Fin i' := ⟨m₀, hm₀⟩
        have hlhs : ∀ c : Fin m,
            w (k.succ, c) =
              ∑ s : Fin (f k.succ), u (finSigmaFinEquiv ⟨k.succ, s⟩) * F k.succ s c := by
          intro c
          simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
          rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Fin.sum_univ_succ]
          have h0 :
              (∑ s : Fin (f 0), u (finSigmaFinEquiv ⟨0, s⟩) *
                (Q * skewLowerBlockHankel D (i' + 1))
                  (finSigmaFinEquiv ⟨0, s⟩) (k.succ, c)) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by rw [hu0 s, zero_mul]
          rw [h0, zero_add, Finset.sum_eq_single k]
          · exact Finset.sum_congr rfl fun s _ ↦ by rw [hdiag k.succ s c]
          · intro j _ hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Finset.sum_eq_zero fun s _ ↦ by rw [(ih j.val hlt j.isLt).1 s, zero_mul]
            · exact Finset.sum_eq_zero fun s _ ↦ by
                rw [hbelow j.succ k.succ (Fin.succ_lt_succ_iff.mpr hgt) s c, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        have hrhs : ∀ c : Fin m,
            w_bar (k, c) =
              ∑ t : Fin (blockRrefRank (skewLowerBlockHankel D i') k),
                α k t * blockRrefDiagBlock (skewLowerBlockHankel D i') k t c := by
          intro c; rw [hα]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · exact Finset.sum_congr rfl fun t _ ↦ by rw [blockRrefFullRow_apply_self]
          · intro l _ hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Finset.sum_eq_zero fun t _ ↦ by rw [(ih l.val hlt l.isLt).2 t, zero_mul]
            · exact Finset.sum_eq_zero fun t _ ↦ by
                rw [blockRrefFullRow_eq_zero_of_lt (skewLowerBlockHankel D i') hgt t c, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        let v : Fin m → K := ∑ s : Fin (f k.succ), u (finSigmaFinEquiv ⟨k.succ, s⟩) • F k.succ s
        have hv_eq :
            v = ∑ t : Fin (blockRrefRank (skewLowerBlockHankel D i') k),
              α k t • blockRrefDiagBlock (skewLowerBlockHankel D i') k t := by
          ext c; have hvc := hw_succ k c; rw [hlhs c, hrhs c] at hvc
          simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hvc
        have hv_mem_F : v ∈ Submodule.span K (Set.range (F k.succ)) :=
          Submodule.sum_mem _ fun s _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
        have hv_mem_prev :
            v ∈ prevBlockRrefSpan (skewLowerBlockHankel D n)
              ⟨k.succ.val, lt_of_lt_of_le k.succ.isLt hin⟩ := by
          have hk_lt : k.val + 1 < n := lt_of_lt_of_le k.succ.isLt hin
          have hprev_eq :
              prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨k.val + 1, hk_lt⟩ =
                Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
                  ⟨k.val, Nat.lt_of_succ_lt hk_lt⟩)) :=
            prevBlockRrefSpan_succ (skewLowerBlockHankel D n) hk_lt
          change v ∈ prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨k.val + 1, hk_lt⟩
          rw [hprev_eq,
            ← span_range_blockRrefDiagBlock_skewLowerBlockHankel_eq D
              (Nat.le_of_succ_le hin) k, hv_eq]
          exact Submodule.sum_mem _ fun t _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
        have hv0 : v = 0 :=
          (Submodule.disjoint_def.mp (hFdisj k.succ)) v hv_mem_F hv_mem_prev
        exact ⟨Fintype.linearIndependent_iff.mp
            (linearIndependent_row_of_rank_eq (F k.succ) (hFrank k.succ)) _ hv0,
          Fintype.linearIndependent_iff.mp
            (linearIndependent_blockRrefDiagBlock (skewLowerBlockHankel D i') k) _
            (hv_eq.symm.trans hv0)⟩
    intro idx
    obtain ⟨⟨j, s⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    exact Fin.cases hu0 (fun k ↦ (hind k.val k.isLt).1) j s

/-- When `∑ j, f j = m`, the trailing `m × m` block `trailingBlockCol Q` is nonsingular. -/
theorem isUnit_trailingBlockCol_of_sum_eq {K : Type*} [Field K] [DecidableEq K]
    {m n i : ℕ} (D : ℕ → Matrix (Fin m) (Fin m) K) (hin : i ≤ n)
    {f : Fin i → ℕ} (F : ∀ j : Fin i, Matrix (Fin (f j)) (Fin m) K)
    (hFrank : ∀ j : Fin i, (F j).rank = f j)
    (hFspan : ∀ j : Fin i,
      Submodule.span K (Set.range (F j)) ≤
        Submodule.span K (Set.range (blockRrefDiagBlock (skewLowerBlockHankel D n)
          ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)))
    (hFdisj : ∀ j : Fin i,
      Disjoint (Submodule.span K (Set.range (F j)))
        (prevBlockRrefSpan (skewLowerBlockHankel D n) ⟨j.val, lt_of_lt_of_le j.isLt hin⟩))
    {Q : Matrix (Fin (∑ j : Fin i, f j)) (Fin i × Fin m) K}
    (hdiag : ∀ (j : Fin i) (s : Fin (f j)) (c : Fin m),
      (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j, c) = F j s c)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (f j)) (c : Fin m),
      (Q * skewLowerBlockHankel D i) (finSigmaFinEquiv ⟨j, s⟩) (j', c) = 0)
    (hsum : ∑ j : Fin i, f j = m) :
    IsUnit ((trailingBlockCol Q).reindex (finCongr hsum) (Equiv.refl (Fin m))).det := by
  apply isUnit_det_of_rank_eq
  rw [Matrix.rank_reindex, rank_trailingBlockCol_eq D hin F hFrank hFspan hFdisj hdiag hbelow, hsum]

end BlockTriangularize

end Matrix
end
