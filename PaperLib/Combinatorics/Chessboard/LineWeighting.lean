module

public import PaperLib.Combinatorics.Chessboard.QueensCompletion

/-!
# Tagged Chessboard Lines, Fractional Line Weightings, and Non-Completability

Combinatorial line-weighting theory for the $n$-queens completion problem on `squareBoard n`,
formalizing the fractional line-cover obstruction method of Glock, Munhá Correia, and Sudakov
(2022): tagged lines `QueenLine n` of cardinality $6n - 2$ ($n \ge 1$), cell incidence sets
`QueenLine.squares` and incident line constructors (`rowOf`, `colOf`, `diagOf`, `antidiagOf`),
total line weight `lineWeightSum`, covering predicates `CoversSquare` and `CoversSet`,
`[0, 1]`-truncation `truncateUnitWeight`, incidence double counting, the non-completability
criterion, and concrete $4 \times 4$ certificate and LP integrality-gap benchmarks.

## Main declarations

- **Tagged lines & incidences**: `QueenLine`, `queenLineEquiv`, `instFintypeQueenLine`,
  `card_queenLine`, `card_queenLine_zero`, `QueenLine.squares`, `QueenLine.isClique_squares`,
  `IsPartialNQueens.subsingleton_inter_squares`, `IsPartialNQueens.ncard_inter_squares_le_one`,
  `QueenLine.rowOf`, `QueenLine.colOf`, `QueenLine.diagOf`, `QueenLine.antidiagOf`,
  `QueenLine.mem_squares_iff`, `QueenLine.injOn_rowOf`, `QueenLine.injOn_colOf`,
  `QueenLine.injOn_diagOf`, `QueenLine.injOn_antidiagOf`.
- **Weightings, covering & non-completability**: `lineWeightSum`, `lineWeightSum_eq_four_sums`,
  `lineWeightSum_eq_finset_Icc`, `CoversSquare`, `CoversSet`, `truncateUnitWeight`,
  `ncard_le_mul_lineWeightSum_of_coversSet`, `ncard_le_lineWeightSum_of_coversSet`,
  `not_isCompletableNQueens_of_nonneg_lineWeight`, `not_isCompletableNQueens_of_lineWeight`,
  `completionThreshold_lt_of_nonneg_lineWeight`, `completionThreshold_lt_of_lineWeight`.
- **Benchmarks on `squareBoard 4`**: `unattackedSquares_four_pair`,
  `not_isCompletableNQueens_four_pair_certificate`, `lineWeightSum_ge_three_four_singleton`,
  `exists_lineWeight_eq_three_four_singleton`.

## References

* Hugo Møller Nielsen, *Improved asymptotic upper bound on the $n$-queens completion threshold*,
  arXiv:2606.24400 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Chessboard

/-! ### 1. Tagged Chessboard Line Family `QueenLine` -/
section QueenLineFamily

/-- Tagged chessboard line on `squareBoard n`, representing the formal disjoint union of the $n$
rows ($1 \le i \le n$), $n$ columns ($1 \le j \le n$), $2n - 1$ diagonals ($1 \le k \le 2n - 1$,
$j - i + n = k$), and $2n - 1$ antidiagonals ($1 \le k \le 2n - 1$, $i + j - 1 = k$). -/
inductive QueenLine (n : ℕ) : Type
  /-- The $i$-th row ($1 \le i \le n$, first coordinate $x = i$ in matrix indexing). -/
  | row (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) n) : QueenLine n
  /-- The $j$-th column ($1 \le j \le n$, second coordinate $y = j$ in matrix indexing). -/
  | col (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) n) : QueenLine n
  /-- The $k$-th diagonal ($1 \le k \le 2n - 1$, $y - x + n = k$). -/
  | diag (k : ℤ) (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) : QueenLine n
  /-- The $k$-th antidiagonal ($1 \le k \le 2n - 1$, $x + y - 1 = k$). -/
  | antidiag (k : ℤ) (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) : QueenLine n
  deriving DecidableEq

/-- Canonical equivalence between `QueenLine n` and the fourfold disjoint union of integer
intervals `Icc 1 n ⊕ Icc 1 n ⊕ Icc 1 (2n - 1) ⊕ Icc 1 (2n - 1)`. -/
def queenLineEquiv (n : ℕ) :
    QueenLine n ≃ Set.Icc (1 : ℤ) n ⊕ Set.Icc (1 : ℤ) n ⊕
      Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) ⊕ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) where
  toFun
    | .row i hi => Sum.inl ⟨i, hi⟩
    | .col j hj => Sum.inr (Sum.inl ⟨j, hj⟩)
    | .diag k hk => Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩))
    | .antidiag k hk => Sum.inr (Sum.inr (Sum.inr ⟨k, hk⟩))
  invFun
    | Sum.inl ⟨i, hi⟩ => .row i hi
    | Sum.inr (Sum.inl ⟨j, hj⟩) => .col j hj
    | Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩)) => .diag k hk
    | Sum.inr (Sum.inr (Sum.inr ⟨k, hk⟩)) => .antidiag k hk
  left_inv L := by cases L <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

@[simp] lemma queenLineEquiv_row {n : ℕ} (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) n) :
    queenLineEquiv n (.row i hi) = Sum.inl ⟨i, hi⟩ := rfl

@[simp] lemma queenLineEquiv_col {n : ℕ} (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) n) :
    queenLineEquiv n (.col j hj) = Sum.inr (Sum.inl ⟨j, hj⟩) := rfl

@[simp] lemma queenLineEquiv_diag {n : ℕ} (k : ℤ) (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    queenLineEquiv n (.diag k hk) = Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩)) := rfl

@[simp] lemma queenLineEquiv_antidiag {n : ℕ} (k : ℤ)
    (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    queenLineEquiv n (.antidiag k hk) = Sum.inr (Sum.inr (Sum.inr ⟨k, hk⟩)) := rfl

@[simp] lemma queenLineEquiv_symm_inl {n : ℕ} (i : Set.Icc (1 : ℤ) n) :
    (queenLineEquiv n).symm (Sum.inl i) = .row i.val i.property := rfl

@[simp] lemma queenLineEquiv_symm_inr_inl {n : ℕ} (j : Set.Icc (1 : ℤ) n) :
    (queenLineEquiv n).symm (Sum.inr (Sum.inl j)) = .col j.val j.property := rfl

@[simp] lemma queenLineEquiv_symm_inr_inr_inl {n : ℕ} (k : Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    (queenLineEquiv n).symm (Sum.inr (Sum.inr (Sum.inl k))) = .diag k.val k.property := rfl

@[simp] lemma queenLineEquiv_symm_inr_inr_inr {n : ℕ} (k : Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    (queenLineEquiv n).symm (Sum.inr (Sum.inr (Sum.inr k))) = .antidiag k.val k.property := rfl

/-- Canonical `Fintype` instance on `QueenLine n` induced by `queenLineEquiv n`. -/
instance instFintypeQueenLine (n : ℕ) : Fintype (QueenLine n) :=
  Fintype.ofEquiv _ (queenLineEquiv n).symm

/-- For $n \ge 1$, the tagged chessboard line family `QueenLine n` has cardinality $6n - 2$. -/
theorem card_queenLine {n : ℕ} (hn : 1 ≤ n) : Fintype.card (QueenLine n) = 6 * n - 2 := by
  have h1 : Fintype.card (Set.Icc (1 : ℤ) n) = n := Int.ofNat.inj (by simp)
  have h2 : Fintype.card (Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) = 2 * n - 1 := by
    simp only [Fintype.card_ofFinset, Int.card_Icc]; omega
  rw [Fintype.card_congr (queenLineEquiv n), Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    h1, h2]; omega

/-- On the empty $0 \times 0$ board, `QueenLine 0` has cardinality $0$. -/
@[simp] theorem card_queenLine_zero : Fintype.card (QueenLine 0) = 0 := by
  rw [Fintype.card_congr (queenLineEquiv 0), Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  have h1 : Fintype.card (Set.Icc (1 : ℤ) (0 : ℕ)) = 0 := Int.ofNat.inj (by simp)
  have h2 : Fintype.card (Set.Icc (1 : ℤ) (2 * ((0 : ℕ) : ℤ) - 1)) = 0 := Int.ofNat.inj (by simp)
  omega

namespace QueenLine
/-- The set of cells on `squareBoard n` incident to `L : QueenLine n` in matrix coordinates
(`row i` fixes $x = i$, `col j` fixes $y = j$, `diag k` fixes $y - x + n = k$, `antidiag k` fixes
$x + y - 1 = k$). -/
def squares {n : ℕ} : QueenLine n → Set (squareBoard n)
  | .row i _ => boardCol (squareBoard n) i
  | .col j _ => boardRow (squareBoard n) j
  | .diag k _ => boardDiag (squareBoard n) ((n : ℤ) - k)
  | .antidiag k _ => boardAntidiag (squareBoard n) (k + 1)

lemma squares_row {n : ℕ} (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) n) :
    (QueenLine.row i hi).squares = boardCol (squareBoard n) i := rfl

lemma squares_col {n : ℕ} (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) n) :
    (QueenLine.col j hj).squares = boardRow (squareBoard n) j := rfl

lemma squares_diag {n : ℕ} (k : ℤ) (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    (QueenLine.diag k hk).squares = boardDiag (squareBoard n) ((n : ℤ) - k) := rfl

lemma squares_antidiag {n : ℕ} (k : ℤ) (hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)) :
    (QueenLine.antidiag k hk).squares = boardAntidiag (squareBoard n) (k + 1) := rfl

@[simp, grind =] lemma mem_squares_row {n : ℕ} {i : ℤ} {hi : i ∈ Set.Icc (1 : ℤ) n}
    {v : squareBoard n} : v ∈ (QueenLine.row i hi).squares ↔ v.val.1 = i := Iff.rfl

@[simp, grind =] lemma mem_squares_col {n : ℕ} {j : ℤ} {hj : j ∈ Set.Icc (1 : ℤ) n}
    {v : squareBoard n} : v ∈ (QueenLine.col j hj).squares ↔ v.val.2 = j := Iff.rfl

@[simp, grind =] lemma mem_squares_diag {n : ℕ} {k : ℤ} {hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)}
    {v : squareBoard n} : v ∈ (QueenLine.diag k hk).squares ↔ v.val.2 - v.val.1 + (n : ℤ) = k := by
  rw [squares_diag, mem_boardDiag_iff]; omega

@[simp, grind =] lemma mem_squares_antidiag {n : ℕ} {k : ℤ}
    {hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1)} {v : squareBoard n} :
    v ∈ (QueenLine.antidiag k hk).squares ↔ v.val.1 + v.val.2 - 1 = k := by
  rw [squares_antidiag, mem_boardAntidiag_iff]; omega

/-- The incidence set of every tagged line in `QueenLine n` is a clique in
`queenGraph (squareBoard n)`. -/
theorem isClique_squares {n : ℕ} :
    ∀ L : QueenLine n, (queenGraph (squareBoard n)).IsClique L.squares
  | .row i _ => isClique_boardCol (squareBoard n) i
  | .col j _ => isClique_boardRow (squareBoard n) j
  | .diag k _ => isClique_boardDiag (squareBoard n) ((n : ℤ) - k)
  | .antidiag k _ => isClique_boardAntidiag (squareBoard n) (k + 1)

/-- The tagged row line through `v : squareBoard n`. -/
def rowOf {n : ℕ} (v : squareBoard n) : QueenLine n :=
  .row v.val.1 (Set.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.property).1,
      (mem_squareBoard_iff.mp v.property).2.1⟩)

/-- The tagged column line through `v : squareBoard n`. -/
def colOf {n : ℕ} (v : squareBoard n) : QueenLine n :=
  .col v.val.2
    (Set.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.property).2.2.1,
        (mem_squareBoard_iff.mp v.property).2.2.2⟩)

/-- The tagged diagonal line (`j - i + n`) through `v : squareBoard n`. -/
def diagOf {n : ℕ} (v : squareBoard n) : QueenLine n :=
  .diag (v.val.2 - v.val.1 + n)
    (Set.mem_Icc.mpr ⟨by have := mem_squareBoard_iff.mp v.property; omega,
      by have := mem_squareBoard_iff.mp v.property; omega⟩)

/-- The tagged antidiagonal line (`i + j - 1`) through `v : squareBoard n`. -/
def antidiagOf {n : ℕ} (v : squareBoard n) : QueenLine n :=
  .antidiag (v.val.1 + v.val.2 - 1)
    (Set.mem_Icc.mpr ⟨by have := mem_squareBoard_iff.mp v.property; omega,
      by have := mem_squareBoard_iff.mp v.property; omega⟩)

lemma rowOf_def {n : ℕ} (v : squareBoard n) : rowOf v = .row v.val.1
    (Set.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.property).1,
        (mem_squareBoard_iff.mp v.property).2.1⟩) := rfl

lemma colOf_def {n : ℕ} (v : squareBoard n) : colOf v = .col v.val.2
    (Set.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.property).2.2.1,
        (mem_squareBoard_iff.mp v.property).2.2.2⟩) :=
  rfl

lemma diagOf_def {n : ℕ} (v : squareBoard n) : diagOf v = .diag (v.val.2 - v.val.1 + n)
    (Set.mem_Icc.mpr ⟨by have := mem_squareBoard_iff.mp v.property; omega,
      by have := mem_squareBoard_iff.mp v.property; omega⟩) := rfl

lemma antidiagOf_def {n : ℕ} (v : squareBoard n) : antidiagOf v = .antidiag (v.val.1 + v.val.2 - 1)
    (Set.mem_Icc.mpr ⟨by have := mem_squareBoard_iff.mp v.property; omega,
      by have := mem_squareBoard_iff.mp v.property; omega⟩) := rfl

@[simp, grind =] lemma mem_squares_rowOf {n : ℕ} {u v : squareBoard n} :
    u ∈ (rowOf v).squares ↔ u.val.1 = v.val.1 := Iff.rfl

@[simp, grind =] lemma mem_squares_colOf {n : ℕ} {u v : squareBoard n} :
    u ∈ (colOf v).squares ↔ u.val.2 = v.val.2 := Iff.rfl

@[simp, grind =] lemma mem_squares_diagOf {n : ℕ} {u v : squareBoard n} :
    u ∈ (diagOf v).squares ↔ u.val.2 - u.val.1 = v.val.2 - v.val.1 := by
  rw [diagOf_def, mem_squares_diag]; omega

@[simp, grind =] lemma mem_squares_antidiagOf {n : ℕ} {u v : squareBoard n} :
    u ∈ (antidiagOf v).squares ↔ u.val.1 + u.val.2 = v.val.1 + v.val.2 := by
  rw [antidiagOf_def, mem_squares_antidiag]; omega

lemma self_mem_squares_rowOf {n : ℕ} (v : squareBoard n) : v ∈ (rowOf v).squares := by simp

lemma self_mem_squares_colOf {n : ℕ} (v : squareBoard n) : v ∈ (colOf v).squares := by simp

lemma self_mem_squares_diagOf {n : ℕ} (v : squareBoard n) : v ∈ (diagOf v).squares := by simp

lemma self_mem_squares_antidiagOf {n : ℕ} (v : squareBoard n) : v ∈ (antidiagOf v).squares := by
  simp

/-- Exact characterization of the tagged lines incident to `v : squareBoard n`: `v ∈ L.squares` iff
`L` is one of `rowOf v`, `colOf v`, `diagOf v`, or `antidiagOf v`. -/
theorem mem_squares_iff {n : ℕ} {L : QueenLine n} {v : squareBoard n} :
    v ∈ L.squares ↔ L = rowOf v ∨ L = colOf v ∨ L = diagOf v ∨ L = antidiagOf v := by
  cases L <;>
    · simp only [mem_squares_row, mem_squares_col, mem_squares_diag, mem_squares_antidiag,
        rowOf_def, colOf_def, diagOf_def, antidiagOf_def, row.injEq, col.injEq, diag.injEq,
        antidiag.injEq, reduceCtorEq, false_or, or_false]; exact eq_comm

@[simp] lemma rowOf_eq_rowOf_iff {n : ℕ} {u v : squareBoard n} :
    rowOf u = rowOf v ↔ u.val.1 = v.val.1 := by simp [rowOf_def]

@[simp] lemma colOf_eq_colOf_iff {n : ℕ} {u v : squareBoard n} :
    colOf u = colOf v ↔ u.val.2 = v.val.2 := by simp [colOf_def]

@[simp] lemma diagOf_eq_diagOf_iff {n : ℕ} {u v : squareBoard n} :
    diagOf u = diagOf v ↔ u.val.2 - u.val.1 = v.val.2 - v.val.1 := by
  simp only [diagOf_def, diag.injEq]; omega

@[simp] lemma antidiagOf_eq_antidiagOf_iff {n : ℕ} {u v : squareBoard n} :
    antidiagOf u = antidiagOf v ↔ u.val.1 + u.val.2 = v.val.1 + v.val.2 := by
  simp only [antidiagOf_def, antidiag.injEq]; omega

/-- `QueenLine.rowOf` is injective on any partial $n$-queens configuration `U`. -/
theorem injOn_rowOf {n : ℕ} {U : Set (squareBoard n)} (hU : IsPartialNQueens n U) :
    Set.InjOn (rowOf (n := n)) U := fun u hu v hv heq ↦
  by_contra fun hne ↦ (isPartialNQueens_iff.mp hU u hu v hv hne).1 (rowOf_eq_rowOf_iff.mp heq)

/-- `QueenLine.colOf` is injective on any partial $n$-queens configuration `U`. -/
theorem injOn_colOf {n : ℕ} {U : Set (squareBoard n)} (hU : IsPartialNQueens n U) :
    Set.InjOn (colOf (n := n)) U := fun u hu v hv heq ↦
  by_contra fun hne ↦ (isPartialNQueens_iff.mp hU u hu v hv hne).2.1 (colOf_eq_colOf_iff.mp heq)

/-- `QueenLine.diagOf` is injective on any partial $n$-queens configuration `U`. -/
theorem injOn_diagOf {n : ℕ} {U : Set (squareBoard n)} (hU : IsPartialNQueens n U) :
    Set.InjOn (diagOf (n := n)) U := fun u hu v hv heq ↦ by
  by_contra hne; have := (isPartialNQueens_iff.mp hU u hu v hv hne).2.2.1
  have := diagOf_eq_diagOf_iff.mp heq; omega

/-- `QueenLine.antidiagOf` is injective on any partial $n$-queens configuration `U`. -/
theorem injOn_antidiagOf {n : ℕ} {U : Set (squareBoard n)} (hU : IsPartialNQueens n U) :
    Set.InjOn (antidiagOf (n := n)) U := fun u hu v hv heq ↦
  by_contra fun hne ↦
    (isPartialNQueens_iff.mp hU u hu v hv hne).2.2.2 (antidiagOf_eq_antidiagOf_iff.mp heq)

@[simp] lemma rowOf_ne_colOf {n : ℕ} (u v : squareBoard n) : rowOf u ≠ colOf v := nofun

@[simp] lemma rowOf_ne_diagOf {n : ℕ} (u v : squareBoard n) : rowOf u ≠ diagOf v := nofun

@[simp] lemma rowOf_ne_antidiagOf {n : ℕ} (u v : squareBoard n) : rowOf u ≠ antidiagOf v := nofun

@[simp] lemma colOf_ne_diagOf {n : ℕ} (u v : squareBoard n) : colOf u ≠ diagOf v := nofun

@[simp] lemma colOf_ne_antidiagOf {n : ℕ} (u v : squareBoard n) : colOf u ≠ antidiagOf v := nofun

@[simp] lemma diagOf_ne_antidiagOf {n : ℕ} (u v : squareBoard n) : diagOf u ≠ antidiagOf v := nofun

lemma disjoint_range_rowOf_colOf (n : ℕ) :
    Disjoint (Set.range (rowOf (n := n))) (Set.range (colOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ rowOf_ne_colOf u v (hu.trans hv.symm)

lemma disjoint_range_rowOf_diagOf (n : ℕ) :
    Disjoint (Set.range (rowOf (n := n))) (Set.range (diagOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ rowOf_ne_diagOf u v (hu.trans hv.symm)

lemma disjoint_range_rowOf_antidiagOf (n : ℕ) :
    Disjoint (Set.range (rowOf (n := n))) (Set.range (antidiagOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ rowOf_ne_antidiagOf u v (hu.trans hv.symm)

lemma disjoint_range_colOf_diagOf (n : ℕ) :
    Disjoint (Set.range (colOf (n := n))) (Set.range (diagOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ colOf_ne_diagOf u v (hu.trans hv.symm)

lemma disjoint_range_colOf_antidiagOf (n : ℕ) :
    Disjoint (Set.range (colOf (n := n))) (Set.range (antidiagOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ colOf_ne_antidiagOf u v (hu.trans hv.symm)

lemma disjoint_range_diagOf_antidiagOf (n : ℕ) :
    Disjoint (Set.range (diagOf (n := n))) (Set.range (antidiagOf (n := n))) :=
  Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ diagOf_ne_antidiagOf u v (hu.trans hv.symm)

end QueenLine

/-- Every partial $n$-queens configuration meets each tagged chessboard line in at most one cell. -/
theorem IsPartialNQueens.subsingleton_inter_squares {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) : ∀ L : QueenLine n, (Q ∩ L.squares).Subsingleton
  | .row i _ => hQ.subsingleton_inter_boardCol i
  | .col j _ => hQ.subsingleton_inter_boardRow j
  | .diag k _ => hQ.subsingleton_inter_boardDiag ((n : ℤ) - k)
  | .antidiag k _ => hQ.subsingleton_inter_boardAntidiag (k + 1)

/-- Every partial $n$-queens configuration has at most one queen on each tagged chessboard line. -/
theorem IsPartialNQueens.ncard_inter_squares_le_one {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (L : QueenLine n) : (Q ∩ L.squares).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (hQ.subsingleton_inter_squares L)

end QueenLineFamily

/-! ### 2. Total Line Weight and Square/Set Covering -/
section LineWeightAndCovering

/-- Total weight `∑ L : QueenLine n, w L` of all tagged chessboard lines on `squareBoard n`. -/
noncomputable def lineWeightSum {n : ℕ} (w : QueenLine n → ℝ) : ℝ := ∑ L : QueenLine n, w L

lemma lineWeightSum_def {n : ℕ} (w : QueenLine n → ℝ) :
    lineWeightSum w = ∑ L : QueenLine n, w L := rfl

@[simp] lemma lineWeightSum_zero (n : ℕ) : lineWeightSum (0 : QueenLine n → ℝ) = 0 := by
  simp [lineWeightSum_def]

lemma lineWeightSum_nonneg {n : ℕ} {w : QueenLine n → ℝ} (hw : ∀ L, 0 ≤ w L) :
    0 ≤ lineWeightSum w := Finset.sum_nonneg fun L _ ↦ hw L

lemma lineWeightSum_mono {n : ℕ} {w₁ w₂ : QueenLine n → ℝ} (h : ∀ L, w₁ L ≤ w₂ L) :
    lineWeightSum w₁ ≤ lineWeightSum w₂ := Finset.sum_le_sum fun L _ ↦ h L

/-- Decomposition of `lineWeightSum w` into the four sums over rows, columns, diagonals, and
antidiagonals indexed by `Set.Icc`. -/
theorem lineWeightSum_eq_four_sums {n : ℕ} (w : QueenLine n → ℝ) :
    lineWeightSum w =
      (∑ i : Set.Icc (1 : ℤ) n, w (.row i.val i.property)) +
        (∑ j : Set.Icc (1 : ℤ) n, w (.col j.val j.property)) +
        (∑ k : Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1), w (.diag k.val k.property)) +
        (∑ k : Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1), w (.antidiag k.val k.property)) := by
  rw [lineWeightSum_def, ← Equiv.sum_comp (queenLineEquiv n).symm, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [queenLineEquiv_symm_inl, queenLineEquiv_symm_inr_inl, queenLineEquiv_symm_inr_inr_inl,
    queenLineEquiv_symm_inr_inr_inr, add_assoc]

private lemma sum_coe_Icc_eq_finset_Icc (a b : ℤ) (f : ∀ x, x ∈ Set.Icc a b → ℝ) :
    (∑ x : Set.Icc a b, f x.val x.property) =
      ∑ x ∈ Finset.Icc a b, if hx : x ∈ Set.Icc a b then f x hx else 0 :=
  Finset.sum_bij (fun (x : Set.Icc a b) _ ↦ x.val) (fun x _ ↦ Finset.mem_Icc.mpr x.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, Finset.mem_Icc.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by simp [x.property])

/-- Decomposition of `lineWeightSum w` into four sums over `Finset.Icc (1 : ℤ) n` and
`Finset.Icc (1 : ℤ) (2 * n - 1)` using dependent `if`, allowing direct interval evaluation over
`Finset.Icc`. -/
theorem lineWeightSum_eq_finset_Icc {n : ℕ} (w : QueenLine n → ℝ) :
    lineWeightSum w =
      (∑ i ∈ Finset.Icc (1 : ℤ) n,
        if hi : i ∈ Set.Icc (1 : ℤ) n then w (.row i hi) else 0) +
      (∑ j ∈ Finset.Icc (1 : ℤ) n,
        if hj : j ∈ Set.Icc (1 : ℤ) n then w (.col j hj) else 0) +
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
        if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.diag k hk) else 0) +
      (∑ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 1),
        if hk : k ∈ Set.Icc (1 : ℤ) (2 * (n : ℤ) - 1) then w (.antidiag k hk) else 0) := by
  rw [lineWeightSum_eq_four_sums,
    sum_coe_Icc_eq_finset_Icc (1 : ℤ) n (fun i hi ↦ w (.row i hi)),
    sum_coe_Icc_eq_finset_Icc (1 : ℤ) n (fun j hj ↦ w (.col j hj)),
    sum_coe_Icc_eq_finset_Icc (1 : ℤ) (2 * (n : ℤ) - 1) (fun k hk ↦ w (.diag k hk)),
    sum_coe_Icc_eq_finset_Icc (1 : ℤ) (2 * (n : ℤ) - 1) (fun k hk ↦ w (.antidiag k hk))]

/-- A line weighting `w : QueenLine n → ℝ` covers `v : squareBoard n` if the four tagged lines
through `v` have total weight at least `1`. -/
def CoversSquare {n : ℕ} (w : QueenLine n → ℝ) (v : squareBoard n) : Prop :=
  1 ≤ w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
    w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v)

lemma coversSquare_def {n : ℕ} (w : QueenLine n → ℝ) (v : squareBoard n) :
    CoversSquare w v ↔ 1 ≤ w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
      w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v) := Iff.rfl

@[simp, grind =] lemma coversSquare_iff {n : ℕ} {w : QueenLine n → ℝ} {v : squareBoard n} :
    CoversSquare w v ↔ 1 ≤ w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
      w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v) := Iff.rfl

/-- A line weighting `w : QueenLine n → ℝ` covers `S ⊆ squareBoard n` if it covers every `v ∈ S`. -/
def CoversSet {n : ℕ} (w : QueenLine n → ℝ) (S : Set (squareBoard n)) : Prop :=
  ∀ v ∈ S, CoversSquare w v

lemma coversSet_def {n : ℕ} (w : QueenLine n → ℝ) (S : Set (squareBoard n)) :
    CoversSet w S ↔ ∀ v ∈ S, CoversSquare w v := Iff.rfl

lemma coversSet_iff {n : ℕ} {w : QueenLine n → ℝ} {S : Set (squareBoard n)} :
    CoversSet w S ↔ ∀ v ∈ S, CoversSquare w v := Iff.rfl

@[simp] lemma coversSet_empty {n : ℕ} (w : QueenLine n → ℝ) : CoversSet w ∅ :=
  fun _ hv ↦ False.elim hv

@[simp] lemma coversSet_singleton {n : ℕ} {w : QueenLine n → ℝ} {v : squareBoard n} :
    CoversSet w {v} ↔ CoversSquare w v := forall_eq

lemma CoversSet.mono {n : ℕ} {w : QueenLine n → ℝ} {S₁ S₂ : Set (squareBoard n)}
    (hsub : S₁ ⊆ S₂) (hcov : CoversSet w S₂) : CoversSet w S₁ := fun v hv ↦ hcov v (hsub hv)
end LineWeightAndCovering

/-! ### 3. Line-Weighting Non-Completability Criterion -/
section NonCompletabilityCriterion

private lemma four_line_sum_eq_sum_univ {n : ℕ} (w : QueenLine n → ℝ) (v : squareBoard n)
    [DecidablePred fun L : QueenLine n ↦ v ∈ L.squares] :
    w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
        w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v) =
      ∑ L : QueenLine n, if v ∈ L.squares then w L else 0 := by
  let F : Finset (QueenLine n) :=
    {QueenLine.rowOf v, QueenLine.colOf v, QueenLine.diagOf v, QueenLine.antidiagOf v}
  have hfilter : Finset.univ.filter (fun L : QueenLine n ↦ v ∈ L.squares) = F := by
    ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueenLine.mem_squares_iff, F,
      Finset.mem_insert, Finset.mem_singleton]
  rw [← Finset.sum_filter, hfilter]; dsimp only [F]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals simp

/-- Bounded-multiplicity incidence double counting: if a nonnegative line weighting `w` covers `S`
and every tagged line `L : QueenLine n` meets `S` in at most `k` squares, then
`(S.ncard : ℝ) ≤ k * lineWeightSum w`. -/
theorem ncard_le_mul_lineWeightSum_of_coversSet {n k : ℕ} {w : QueenLine n → ℝ}
    {S : Set (squareBoard n)} (hw : ∀ L, 0 ≤ w L) (hcov : CoversSet w S)
    (hmult : ∀ L : QueenLine n, (S ∩ L.squares).ncard ≤ k) :
    (S.ncard : ℝ) ≤ (k : ℝ) * lineWeightSum w := by
  classical
  have hS : S.Finite := Set.toFinite S
  let F : Finset (squareBoard n) := hS.toFinset
  have h1 : (S.ncard : ℝ) ≤ ∑ v ∈ F, (w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
      w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v)) := by
    rw [Set.ncard_eq_toFinset_card S hS, ← mul_one (F.card : ℝ), ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ hcov v (hS.mem_toFinset.mp hv)
  have h2 : (∑ v ∈ F, (w (QueenLine.rowOf v) + w (QueenLine.colOf v) +
      w (QueenLine.diagOf v) + w (QueenLine.antidiagOf v))) =
      ∑ L : QueenLine n, ((S ∩ L.squares).ncard : ℝ) * w L := by
    simp_rw [four_line_sum_eq_sum_univ w]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hSL : (S ∩ L.squares).Finite := Set.toFinite (S ∩ L.squares)
    have hfeq : F.filter (fun v ↦ v ∈ L.squares) = hSL.toFinset := by
      ext v; simp only [Finset.mem_filter, hS.mem_toFinset, hSL.mem_toFinset, Set.mem_inter_iff, F]
    rw [hfeq, ← Set.ncard_eq_toFinset_card (S ∩ L.squares) hSL]
  have h3 : (∑ L : QueenLine n, ((S ∩ L.squares).ncard : ℝ) * w L) ≤
      (k : ℝ) * lineWeightSum w := by
    rw [lineWeightSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmult L)) (hw L)
  exact (h1.trans_eq h2).trans h3

/-- Incidence double-counting upper bound: if a nonnegative line weighting `w` covers `Λ`, then
every partial $n$-queens configuration `U ⊆ Λ` satisfies `(U.ncard : ℝ) ≤ lineWeightSum w`. -/
theorem ncard_le_lineWeightSum_of_coversSet {n : ℕ} {w : QueenLine n → ℝ}
    {Λ U : Set (squareBoard n)} (hw : ∀ L, 0 ≤ w L) (hcov : CoversSet w Λ)
    (hUΛ : U ⊆ Λ) (hU : IsPartialNQueens n U) : (U.ncard : ℝ) ≤ lineWeightSum w := by
  simpa using ncard_le_mul_lineWeightSum_of_coversSet (k := 1) hw (hcov.mono hUΛ)
    hU.ncard_inter_squares_le_one

/-- `[0, 1]`-truncation `min (w L) 1` of a line weighting `w : QueenLine n → ℝ`. -/
noncomputable def truncateUnitWeight {n : ℕ} (w : QueenLine n → ℝ) (L : QueenLine n) : ℝ :=
  min (w L) 1

lemma truncateUnitWeight_def {n : ℕ} (w : QueenLine n → ℝ) (L : QueenLine n) :
    truncateUnitWeight w L = min (w L) 1 := rfl

@[simp, grind =] lemma truncateUnitWeight_apply {n : ℕ} (w : QueenLine n → ℝ) (L : QueenLine n) :
    truncateUnitWeight w L = min (w L) 1 := rfl

/-- Truncating a nonnegative line weighting at `1` yields a `[0, 1]`-valued line weighting. -/
theorem truncateUnitWeight_mem_Icc {n : ℕ} {w : QueenLine n → ℝ} (hw : ∀ L, 0 ≤ w L)
    (L : QueenLine n) : truncateUnitWeight w L ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (hw L) zero_le_one, min_le_right (w L) 1⟩

lemma coversSquare_truncateUnitWeight {n : ℕ} {w : QueenLine n → ℝ} (hw : ∀ L, 0 ≤ w L)
    {v : squareBoard n} (hcov : CoversSquare w v) : CoversSquare (truncateUnitWeight w) v := by
  rw [coversSquare_iff] at hcov ⊢; simp only [truncateUnitWeight_apply]
  have h0 (L : QueenLine n) : 0 ≤ min (w L) 1 := le_min (hw L) zero_le_one
  have := h0 (.rowOf v); have := h0 (.colOf v); have := h0 (.diagOf v); have := h0 (.antidiagOf v)
  rcases le_or_gt 1 (w (.rowOf v)) with hr | hr; · linarith [min_eq_right hr]
  rcases le_or_gt 1 (w (.colOf v)) with hc | hc; · linarith [min_eq_right hc]
  rcases le_or_gt 1 (w (.diagOf v)) with hd | hd; · linarith [min_eq_right hd]
  rcases le_or_gt 1 (w (.antidiagOf v)) with ha | ha; · linarith [min_eq_right ha]
  linarith [min_eq_left hr.le, min_eq_left hc.le, min_eq_left hd.le, min_eq_left ha.le]

/-- Truncating a nonnegative line weighting at `1` preserves covering of any set of squares. -/
theorem coversSet_truncateUnitWeight {n : ℕ} {w : QueenLine n → ℝ} {S : Set (squareBoard n)}
    (hw : ∀ L, 0 ≤ w L) (hcov : CoversSet w S) : CoversSet (truncateUnitWeight w) S :=
  fun v hv ↦ coversSquare_truncateUnitWeight hw (hcov v hv)

/-- Truncating a line weighting at `1` does not increase `lineWeightSum`. -/
theorem lineWeightSum_truncateUnitWeight_le {n : ℕ} (w : QueenLine n → ℝ) :
    lineWeightSum (truncateUnitWeight w) ≤ lineWeightSum w :=
  lineWeightSum_mono fun L ↦ min_le_left (w L) 1

/-- **Line-Weighting Non-Completability Criterion** (Glock–Munhá Correia–Sudakov, nonnegative
form): if `Q'` is a partial $n$-queens configuration and `w : QueenLine n → ℝ` is nonnegative,
covers `unattackedSquares n Q'`, and satisfies `lineWeightSum w < n - Q'.ncard`, then `Q'` cannot
be completed to an $n$-queens configuration. -/
theorem not_isCompletableNQueens_of_nonneg_lineWeight {n : ℕ} {Q' : Set (squareBoard n)}
    {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q') (hw : ∀ L, 0 ≤ w L)
    (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : ¬ IsCompletableNQueens n Q' := by
  rintro ⟨U, hdisj, hQU⟩
  obtain ⟨hU_sub, hU_part, hU_card⟩ := IsNQueensConfig.completion_subset_unattackedSquares hdisj hQU
  have hle := ncard_le_lineWeightSum_of_coversSet hw hcov hU_sub hU_part
  rw [hU_card, Nat.cast_sub hQ'.ncard_le] at hle; exact not_lt_of_ge hle hlt

/-- **Line-Weighting Non-Completability Criterion** (Glock–Munhá Correia–Sudakov, `[0, 1]`-valued
form): if `Q'` is a partial $n$-queens configuration and `w : QueenLine n → ℝ` takes values in
`[0, 1]`, covers `unattackedSquares n Q'`, and satisfies `lineWeightSum w < n - Q'.ncard`, then
`Q'` cannot be completed to an $n$-queens configuration. -/
theorem not_isCompletableNQueens_of_lineWeight {n : ℕ} {Q' : Set (squareBoard n)}
    {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q') (hw : ∀ L, w L ∈ Set.Icc (0 : ℝ) 1)
    (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : ¬ IsCompletableNQueens n Q' :=
  not_isCompletableNQueens_of_nonneg_lineWeight hQ' (fun L ↦ (hw L).1) hcov hlt

/-- For $n \ge 4$, a nonnegative line weighting `w` covering `unattackedSquares n Q'` with
`lineWeightSum w < n - Q'.ncard` certifies `completionThreshold n < Q'.ncard`. -/
theorem completionThreshold_lt_of_nonneg_lineWeight {n : ℕ} (hn : 4 ≤ n)
    {Q' : Set (squareBoard n)} {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q')
    (hw : ∀ L, 0 ≤ w L) (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : completionThreshold n < Q'.ncard :=
  completionThreshold_lt_of_not_isCompletable hn hQ'
    (not_isCompletableNQueens_of_nonneg_lineWeight hQ' hw hcov hlt)

/-- For $n \ge 4$, a `[0, 1]`-valued line weighting `w` covering `unattackedSquares n Q'` with
`lineWeightSum w < n - Q'.ncard` certifies `completionThreshold n < Q'.ncard`. -/
theorem completionThreshold_lt_of_lineWeight {n : ℕ} (hn : 4 ≤ n)
    {Q' : Set (squareBoard n)} {w : QueenLine n → ℝ} (hQ' : IsPartialNQueens n Q')
    (hw : ∀ L, w L ∈ Set.Icc (0 : ℝ) 1) (hcov : CoversSet w (unattackedSquares n Q'))
    (hlt : lineWeightSum w < (n : ℝ) - (Q'.ncard : ℝ)) : completionThreshold n < Q'.ncard :=
  completionThreshold_lt_of_nonneg_lineWeight hn hQ' (fun L ↦ (hw L).1) hcov hlt
end NonCompletabilityCriterion

/-! ### 4. Concrete Certificate and LP Integrality Gap on `squareBoard 4` -/
section FourBoardWitnesses

/-- On `squareBoard 4`, the partial $4$-queens configuration `{(1, 1), (2, 3)}` leaves `(4, 2)` as
its unique unattacked square. -/
theorem unattackedSquares_four_pair :
    unattackedSquares 4
      {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩} =
      {⟨(4, 2), by rw [mem_squareBoard_iff]; omega⟩} := by
  ext ⟨⟨i, j⟩, hv⟩; have := mem_squareBoard_iff.mp hv
  simp only [mem_unattackedSquares_iff_lines, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.mk.injEq, Prod.mk.injEq, forall_eq_or_imp, forall_eq]; omega

/-- Concrete line-weighting certificate on `squareBoard 4`: assigning weight `1` to row `4` and `0`
elsewhere covers `unattackedSquares 4 {(1, 1), (2, 3)} = {(4, 2)}` with total weight `1 < 4 - 2`,
certifying `¬ IsCompletableNQueens 4 {(1, 1), (2, 3)}`. -/
theorem not_isCompletableNQueens_four_pair_certificate :
    ¬ IsCompletableNQueens 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩,
      ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩} := by
  let q₁ : squareBoard 4 := ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
  let q₂ : squareBoard 4 := ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩
  let L₀ : QueenLine 4 := .row 4 (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  let w : QueenLine 4 → ℝ := fun L ↦ if L = L₀ then 1 else 0
  have hne : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg (fun x : squareBoard 4 ↦ x.val.1) h; simp [q₁, q₂] at this
  have hQ' : IsPartialNQueens 4 {q₁, q₂} := isPartialNQueens_iff.mpr fun u hu v hv huv ↦ by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact False.elim (huv rfl) | (dsimp [q₁, q₂]; omega)
  have hw (L : QueenLine 4) : w L ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [w]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hcov : CoversSet w (unattackedSquares 4 {q₁, q₂}) := by
    change CoversSet w (unattackedSquares 4 {⟨(1, 1), _⟩, ⟨(2, 3), _⟩})
    rw [unattackedSquares_four_pair, coversSet_singleton, coversSquare_iff]
    simp [w, L₀, QueenLine.rowOf_def, QueenLine.colOf_def, QueenLine.diagOf_def,
      QueenLine.antidiagOf_def]
  refine not_isCompletableNQueens_of_lineWeight hQ' hw hcov ?_
  rw [lineWeightSum_def, Set.ncard_pair hne]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w]; norm_num

private lemma ncard_le_two_of_forall_three {α : Type*} [Finite α] {T : Set α}
    (h : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a = b ∨ a = c ∨ b = c) : T.ncard ≤ 2 := by
  classical
  have hfin : T.Finite := Set.toFinite T
  rw [Set.ncard_eq_toFinset_card T hfin]; by_contra hgt; push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  rcases h a (hfin.mem_toFinset.mp ha) b (hfin.mem_toFinset.mp hb) c (hfin.mem_toFinset.mp hc) with
    rfl | rfl | rfl
  exacts [hab rfl, hac rfl, hbc rfl]

private lemma ncard_unattackedSquares_four_singleton :
    (unattackedSquares 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩}).ncard = 6 := by
  let F : Finset (squareBoard 4) :=
    {⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩, ⟨(2, 4), by rw [mem_squareBoard_iff]; omega⟩,
     ⟨(3, 2), by rw [mem_squareBoard_iff]; omega⟩, ⟨(3, 4), by rw [mem_squareBoard_iff]; omega⟩,
     ⟨(4, 2), by rw [mem_squareBoard_iff]; omega⟩, ⟨(4, 3), by rw [mem_squareBoard_iff]; omega⟩}
  have hset : (F : Set (squareBoard 4)) =
      unattackedSquares 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩} := by
    ext ⟨⟨i, j⟩, hv⟩; have := mem_squareBoard_iff.mp hv
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_unattackedSquares_iff_lines, Subtype.mk.injEq, Prod.mk.injEq,
      forall_eq]; omega
  rw [← hset, Set.ncard_coe_finset]; decide

private lemma ncard_inter_squares_four_singleton_le_two (L : QueenLine 4) :
    (unattackedSquares 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩} ∩ L.squares).ncard ≤ 2 := by
  refine ncard_le_two_of_forall_three fun ⟨⟨x₁, y₁⟩, hb₁⟩ hu₁ ⟨⟨x₂, y₂⟩, hb₂⟩ hu₂
      ⟨⟨x₃, y₃⟩, hb₃⟩ hu₃ ↦ ?_
  have hm₁ := mem_squareBoard_iff.mp hb₁; have hm₂ := mem_squareBoard_iff.mp hb₂
  have hm₃ := mem_squareBoard_iff.mp hb₃; have ha₁ := mem_unattackedSquares_iff_lines.mp hu₁.1 _ rfl
  have ha₂ := mem_unattackedSquares_iff_lines.mp hu₂.1 _ rfl
  have ha₃ := mem_unattackedSquares_iff_lines.mp hu₃.1 _ rfl
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  cases L <;> · simp only [Set.mem_inter_iff, QueenLine.mem_squares_row, QueenLine.mem_squares_col,
      QueenLine.mem_squares_diag, QueenLine.mem_squares_antidiag] at hu₁ hu₂ hu₃
                dsimp at hm₁ hm₂ hm₃ ha₁ ha₂ ha₃ hu₁ hu₂ hu₃; omega

/-- Linear-programming integrality gap on `squareBoard 4`: although `{(1, 1)}` is not completable
(`not_isCompletableNQueens_four_singleton_witness`), every nonnegative `w : QueenLine 4 → ℝ`
covering `unattackedSquares 4 {(1, 1)}` satisfies `3 ≤ lineWeightSum w`. -/
theorem lineWeightSum_ge_three_four_singleton {w : QueenLine 4 → ℝ} (hw : ∀ L, 0 ≤ w L)
    (hcov : CoversSet w
      (unattackedSquares 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩})) :
    3 ≤ lineWeightSum w := by
  have h := ncard_le_mul_lineWeightSum_of_coversSet (k := 2) hw hcov
    ncard_inter_squares_four_singleton_le_two
  rw [ncard_unattackedSquares_four_singleton] at h; norm_num at h; linarith

/-- Sharpness of `lineWeightSum_ge_three_four_singleton`: the `[0, 1]`-valued weighting supported
on `diag 3`, `diag 5`, and `antidiag 5` covers `unattackedSquares 4 {(1, 1)}` with sum `3`. -/
theorem exists_lineWeight_eq_three_four_singleton :
    ∃ w : QueenLine 4 → ℝ, (∀ L, w L ∈ Set.Icc (0 : ℝ) 1) ∧
      CoversSet w (unattackedSquares 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩}) ∧
      lineWeightSum w = 3 := by
  let F : Finset (QueenLine 4) := {.diag 3 (Set.mem_Icc.mpr ⟨by omega, by omega⟩),
    .diag 5 (Set.mem_Icc.mpr ⟨by omega, by omega⟩),
    .antidiag 5 (Set.mem_Icc.mpr ⟨by omega, by omega⟩)}
  refine ⟨fun L ↦ if L ∈ F then 1 else 0, fun L ↦ ?_, fun ⟨⟨i, j⟩, hv⟩ hu ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · have hm := mem_squareBoard_iff.mp hv; have hn := mem_unattackedSquares_iff_lines.mp hu _ rfl
    dsimp at hm hn; rw [coversSquare_iff]
    rcases (show (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
      (i = 4 ∧ j = 2) ∨ (i = 4 ∧ j = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [F, QueenLine.rowOf_def, QueenLine.colOf_def, QueenLine.diagOf_def,
        QueenLine.antidiagOf_def]
  · rw [lineWeightSum_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [show F.card = 3 by decide]
end FourBoardWitnesses
end Combinatorics.Chessboard
