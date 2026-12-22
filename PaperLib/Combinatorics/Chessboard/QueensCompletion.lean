module

public import PaperLib.Combinatorics.Chessboard.QueenLines

/-!
# Partial $n$-Queens Configurations, Pauls' Existence Theorem, and the Completion Threshold

Foundational theory of the $n$-queens and $n$-queens completion problems on the finite square
chessboard `squareBoard n` ($\{1, \ldots, n\}^2 \subseteq \mathbb{Z} \times \mathbb{Z}$), built
directly on the Queen graph `queenGraph (squareBoard n)` and the four queen-line families
`boardCol`, `boardRow`, `boardDiag`, and `boardAntidiag`:

- partial $n$-queens configurations (`IsPartialNQueens`), their coordinate and line-intersection
  characterizations, finiteness, monotonicity, and the cardinality bound $|Q| \le n$;
- full $n$-queens configurations (`IsNQueensConfig`), their queen-line characterization, and unique
  occupancy of every row $1 \le i \le n$ and column $1 \le j \le n$;
- completable partial configurations (`IsCompletableNQueens`), downward closure under subsets, the
  set of unattacked squares (`unattackedSquares`) as the complement of closed neighborhoods (and of
  four-line unions), and structural constraints on completions;
- Pauls' (1874) $n$-queens existence theorem via the explicit Hoffman–Loessi–Moore modular column
  construction (`paulsQueensCol`, `paulsQueensConfig`), together with impossibility for $n = 2, 3$
  and the complete solvability criterion $n = 0 \lor n = 1 \lor 4 \le n$;
- the $n$-queens completion threshold $qc(n)$ (`completionThreshold`), its attainment and upper
  bound $qc(n) < n$ for $n \ge 4$, and concrete witnesses on `squareBoard 4` establishing
  `completionThreshold 4 = 0`.

## Main declarations

- **Partial & full $n$-queens**: `Combinatorics.Chessboard.IsPartialNQueens`,
  `Combinatorics.Chessboard.isPartialNQueens_def`, `Combinatorics.Chessboard.isPartialNQueens_iff`,
  `Combinatorics.Chessboard.IsPartialNQueens.finite`,
  `Combinatorics.Chessboard.IsPartialNQueens.subset`,
  `Combinatorics.Chessboard.IsPartialNQueens.subsingleton_inter_boardCol`,
  `Combinatorics.Chessboard.IsPartialNQueens.subsingleton_inter_boardRow`,
  `Combinatorics.Chessboard.IsPartialNQueens.subsingleton_inter_boardDiag`,
  `Combinatorics.Chessboard.IsPartialNQueens.subsingleton_inter_boardAntidiag`,
  `Combinatorics.Chessboard.IsPartialNQueens.ncard_inter_boardCol_le_one`,
  `Combinatorics.Chessboard.IsPartialNQueens.ncard_inter_boardRow_le_one`,
  `Combinatorics.Chessboard.IsPartialNQueens.ncard_inter_boardDiag_le_one`,
  `Combinatorics.Chessboard.IsPartialNQueens.ncard_inter_boardAntidiag_le_one`,
  `Combinatorics.Chessboard.IsPartialNQueens.ncard_le`,
  `Combinatorics.Chessboard.IsNQueensConfig`, `Combinatorics.Chessboard.isNQueensConfig_def`,
  `Combinatorics.Chessboard.isNQueensConfig_iff`,
  `Combinatorics.Chessboard.isNQueensConfig_iff_lines`,
  `Combinatorics.Chessboard.IsNQueensConfig.exists_row`,
  `Combinatorics.Chessboard.IsNQueensConfig.exists_col`.
- **Completability & unattacked squares**: `Combinatorics.Chessboard.IsCompletableNQueens`,
  `Combinatorics.Chessboard.isCompletableNQueens_def`,
  `Combinatorics.Chessboard.isCompletableNQueens_iff`,
  `Combinatorics.Chessboard.IsCompletableNQueens.isPartialNQueens`,
  `Combinatorics.Chessboard.IsCompletableNQueens.mono`,
  `Combinatorics.Chessboard.unattackedSquares`, `Combinatorics.Chessboard.unattackedSquares_def`,
  `Combinatorics.Chessboard.mem_unattackedSquares_iff`,
  `Combinatorics.Chessboard.mem_unattackedSquares_iff_lines`,
  `Combinatorics.Chessboard.unattackedSquares_eq_compl_iUnion`,
  `Combinatorics.Chessboard.unattackedSquares_eq_compl_iUnion_four_lines`,
  `Combinatorics.Chessboard.IsNQueensConfig.completion_subset_unattackedSquares`.
- **Pauls' existence theorem**: `Combinatorics.Chessboard.paulsQueensCol`,
  `Combinatorics.Chessboard.paulsQueensConfig`,
  `Combinatorics.Chessboard.isNQueensConfig_paulsQueensConfig`,
  `Combinatorics.Chessboard.exists_isNQueensConfig_of_four_le`,
  `Combinatorics.Chessboard.exists_isNQueensConfig_zero`,
  `Combinatorics.Chessboard.exists_isNQueensConfig_one`,
  `Combinatorics.Chessboard.not_exists_isNQueensConfig_two`,
  `Combinatorics.Chessboard.not_exists_isNQueensConfig_three`,
  `Combinatorics.Chessboard.exists_isNQueensConfig_iff`,
  `Combinatorics.Chessboard.empty_isCompletableNQueens_of_four_le`.
- **Completion threshold & witnesses**: `Combinatorics.Chessboard.completionThreshold`,
  `Combinatorics.Chessboard.completionThreshold_def`,
  `Combinatorics.Chessboard.completionThreshold_lt`,
  `Combinatorics.Chessboard.le_completionThreshold_iff`,
  `Combinatorics.Chessboard.isCompletableNQueens_of_le_completionThreshold`,
  `Combinatorics.Chessboard.completionThreshold_lt_of_not_isCompletable`,
  `Combinatorics.Chessboard.isNQueensConfig_four_witness`,
  `Combinatorics.Chessboard.isCompletableNQueens_four_pair_witness`,
  `Combinatorics.Chessboard.not_isCompletableNQueens_four_singleton_witness`,
  `Combinatorics.Chessboard.completionThreshold_four`.

## References

* Hugo Møller Nielsen, *Improved asymptotic upper bound on the $n$-queens completion threshold*,
  arXiv:2606.24400 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Chessboard

open SimpleGraph

/-! ### 1. Partial $n$-Queens Configurations -/

section PartialNQueens

/-- A partial $n$-queens configuration on `squareBoard n` is a set of pairwise non-attacking
cells, i.e., an independent set in `queenGraph (squareBoard n)`. -/
def IsPartialNQueens (n : ℕ) (Q : Set (squareBoard n)) : Prop :=
  (queenGraph (squareBoard n)).IsIndepSet Q

/-- Definitional unfolding of `Combinatorics.Chessboard.IsPartialNQueens`. -/
lemma isPartialNQueens_def (n : ℕ) (Q : Set (squareBoard n)) :
    IsPartialNQueens n Q ↔ (queenGraph (squareBoard n)).IsIndepSet Q := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Chessboard.IsPartialNQueens`: distinct queens
disagree in both coordinates, diagonal difference, and antidiagonal sum. -/
@[simp, grind =]
lemma isPartialNQueens_iff {n : ℕ} {Q : Set (squareBoard n)} :
    IsPartialNQueens n Q ↔
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
        q₁.val.1 ≠ q₂.val.1 ∧ q₁.val.2 ≠ q₂.val.2 ∧
          q₁.val.1 - q₁.val.2 ≠ q₂.val.1 - q₂.val.2 ∧
              q₁.val.1 + q₁.val.2 ≠ q₂.val.1 + q₂.val.2 := by
  rw [isPartialNQueens_def, isIndepSet_iff]
  refine ⟨fun h q₁ hq₁ q₂ hq₂ hne ↦ ?_, fun h q₁ hq₁ q₂ hq₂ hne hadj ↦ ?_⟩
  · have hnadj : ¬ (queenGraph (squareBoard n)).Adj q₁ q₂ := h hq₁ hq₂ hne
    rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hnadj
    have hval : q₁.val ≠ q₂.val := Subtype.coe_ne_coe.mpr hne
    tauto
  · rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hadj
    have hcoords := h q₁ hq₁ q₂ hq₂ hne
    tauto

/-- The empty set is a partial $n$-queens configuration on `squareBoard n`. -/
theorem isPartialNQueens_empty (n : ℕ) : IsPartialNQueens n ∅ := by
  simp

/-- Any singleton cell is a partial $n$-queens configuration on `squareBoard n`. -/
theorem isPartialNQueens_singleton {n : ℕ} (q : squareBoard n) : IsPartialNQueens n {q} := by
  rw [isPartialNQueens_iff]
  intro q₁ hq₁ q₂ hq₂ hne
  exact False.elim (hne (hq₁.trans hq₂.symm))

private lemma IsPartialNQueens.injOn_fst {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) : Set.InjOn (fun v : squareBoard n ↦ v.val.1) Q :=
  fun q₁ hq₁ q₂ hq₂ heq ↦
    by_contra fun hne ↦ (isPartialNQueens_iff.mp hQ q₁ hq₁ q₂ hq₂ hne).1 heq

private lemma IsPartialNQueens.injOn_snd {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) : Set.InjOn (fun v : squareBoard n ↦ v.val.2) Q :=
  fun q₁ hq₁ q₂ hq₂ heq ↦
    by_contra fun hne ↦ (isPartialNQueens_iff.mp hQ q₁ hq₁ q₂ hq₂ hne).2.1 heq

private lemma image_fst_subset_Icc (n : ℕ) (Q : Set (squareBoard n)) :
    (fun v : squareBoard n ↦ v.val.1) '' Q ⊆ Set.Icc (1 : ℤ) n := by
  rintro _ ⟨q, _, rfl⟩
  have hq := mem_squareBoard_iff.mp q.property
  exact ⟨hq.1, hq.2.1⟩

private lemma image_snd_subset_Icc (n : ℕ) (Q : Set (squareBoard n)) :
    (fun v : squareBoard n ↦ v.val.2) '' Q ⊆ Set.Icc (1 : ℤ) n := by
  rintro _ ⟨q, _, rfl⟩
  have hq := mem_squareBoard_iff.mp q.property
  exact ⟨hq.2.2.1, hq.2.2.2⟩

private lemma ncard_Icc_one_nat (n : ℕ) : (Set.Icc (1 : ℤ) n).ncard = n := by
  have hfin : (Set.Icc (1 : ℤ) n).Finite := Set.finite_Icc (1 : ℤ) n
  rw [Set.ncard_eq_toFinset_card _ hfin,
    show hfin.toFinset = Finset.Icc (1 : ℤ) n by ext; simp, Int.card_Icc]
  omega

/-- Every partial $n$-queens configuration on `squareBoard n` is finite. -/
theorem IsPartialNQueens.finite {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) : Q.Finite :=
  ((Set.finite_Icc (1 : ℤ) n).subset (image_fst_subset_Icc n Q)).of_finite_image hQ.injOn_fst

/-- Any subset of a partial $n$-queens configuration is a partial $n$-queens configuration. -/
theorem IsPartialNQueens.subset {n : ℕ} {Q₁ Q₂ : Set (squareBoard n)}
    (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsPartialNQueens n Q₂) : IsPartialNQueens n Q₁ := by
  rw [isPartialNQueens_def] at hQ₂ ⊢
  exact hQ₂.mono hsub

/-- A partial $n$-queens configuration meets each column `boardCol (squareBoard n) i` in at most
one cell. -/
theorem IsPartialNQueens.subsingleton_inter_boardCol {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (i : ℤ) : (Q ∩ boardCol (squareBoard n) i).Subsingleton := by
  rw [Set.inter_comm]
  exact (isClique_boardCol (squareBoard n) i).subsingleton_inter_isIndepSet hQ

/-- A partial $n$-queens configuration meets each row `boardRow (squareBoard n) j` in at most one
cell. -/
theorem IsPartialNQueens.subsingleton_inter_boardRow {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (j : ℤ) : (Q ∩ boardRow (squareBoard n) j).Subsingleton := by
  rw [Set.inter_comm]
  exact (isClique_boardRow (squareBoard n) j).subsingleton_inter_isIndepSet hQ

/-- A partial $n$-queens configuration meets each diagonal `boardDiag (squareBoard n) c` in at most
one cell. -/
theorem IsPartialNQueens.subsingleton_inter_boardDiag {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (c : ℤ) : (Q ∩ boardDiag (squareBoard n) c).Subsingleton := by
  rw [Set.inter_comm]
  exact (isClique_boardDiag (squareBoard n) c).subsingleton_inter_isIndepSet hQ

/-- A partial $n$-queens configuration meets each antidiagonal `boardAntidiag (squareBoard n) d` in
at most one cell. -/
theorem IsPartialNQueens.subsingleton_inter_boardAntidiag {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (d : ℤ) : (Q ∩ boardAntidiag (squareBoard n) d).Subsingleton := by
  rw [Set.inter_comm]
  exact (isClique_boardAntidiag (squareBoard n) d).subsingleton_inter_isIndepSet hQ

/-- A partial $n$-queens configuration has at most one queen on each column `boardCol`. -/
theorem IsPartialNQueens.ncard_inter_boardCol_le_one {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (i : ℤ) : (Q ∩ boardCol (squareBoard n) i).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (hQ.subsingleton_inter_boardCol i)

/-- A partial $n$-queens configuration has at most one queen on each row `boardRow`. -/
theorem IsPartialNQueens.ncard_inter_boardRow_le_one {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (j : ℤ) : (Q ∩ boardRow (squareBoard n) j).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (hQ.subsingleton_inter_boardRow j)

/-- A partial $n$-queens configuration has at most one queen on each diagonal `boardDiag`. -/
theorem IsPartialNQueens.ncard_inter_boardDiag_le_one {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (c : ℤ) : (Q ∩ boardDiag (squareBoard n) c).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (hQ.subsingleton_inter_boardDiag c)

/-- A partial $n$-queens configuration has at most one queen on each antidiagonal
`boardAntidiag`. -/
theorem IsPartialNQueens.ncard_inter_boardAntidiag_le_one {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) (d : ℤ) : (Q ∩ boardAntidiag (squareBoard n) d).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (hQ.subsingleton_inter_boardAntidiag d)

/-- Every partial $n$-queens configuration on `squareBoard n` has cardinality at most $n$. -/
theorem IsPartialNQueens.ncard_le {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsPartialNQueens n Q) : Q.ncard ≤ n := by
  calc
    Q.ncard = ((fun v : squareBoard n ↦ v.val.1) '' Q).ncard := hQ.injOn_fst.ncard_image.symm
    _ ≤ (Set.Icc (1 : ℤ) n).ncard :=
      Set.ncard_le_ncard (image_fst_subset_Icc n Q) (Set.finite_Icc (1 : ℤ) n)
    _ = n := ncard_Icc_one_nat n

end PartialNQueens

/-! ### 2. Full $n$-Queens Configurations -/

section NQueensConfig

/-- An $n$-queens configuration on `squareBoard n` is a partial $n$-queens configuration of
cardinality $n$. -/
def IsNQueensConfig (n : ℕ) (Q : Set (squareBoard n)) : Prop :=
  IsPartialNQueens n Q ∧ Q.ncard = n

/-- Definitional unfolding of `Combinatorics.Chessboard.IsNQueensConfig`. -/
lemma isNQueensConfig_def (n : ℕ) (Q : Set (squareBoard n)) :
    IsNQueensConfig n Q ↔ IsPartialNQueens n Q ∧ Q.ncard = n := Iff.rfl

/-- Simp characterization of `Combinatorics.Chessboard.IsNQueensConfig`. -/
@[simp, grind =]
lemma isNQueensConfig_iff {n : ℕ} {Q : Set (squareBoard n)} :
    IsNQueensConfig n Q ↔ IsPartialNQueens n Q ∧ Q.ncard = n := Iff.rfl

/-- Every $n$-queens configuration is a partial $n$-queens configuration. -/
theorem IsNQueensConfig.isPartialNQueens {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsNQueensConfig n Q) : IsPartialNQueens n Q := hQ.1

/-- Every $n$-queens configuration has cardinality $n$. -/
theorem IsNQueensConfig.ncard_eq {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsNQueensConfig n Q) : Q.ncard = n := hQ.2

/-- Line-intersection characterization of `Combinatorics.Chessboard.IsNQueensConfig`: a subset
`Q ⊆ squareBoard n` is an $n$-queens configuration iff `Q.ncard = n` and `Q` meets every column,
row, diagonal, and antidiagonal in at most one square. -/
theorem isNQueensConfig_iff_lines {n : ℕ} {Q : Set (squareBoard n)} :
    IsNQueensConfig n Q ↔
      Q.ncard = n ∧
        (∀ i : ℤ, (Q ∩ boardCol (squareBoard n) i).ncard ≤ 1) ∧
        (∀ j : ℤ, (Q ∩ boardRow (squareBoard n) j).ncard ≤ 1) ∧
        (∀ c : ℤ, (Q ∩ boardDiag (squareBoard n) c).ncard ≤ 1) ∧
        (∀ d : ℤ, (Q ∩ boardAntidiag (squareBoard n) d).ncard ≤ 1) := by
  refine ⟨fun ⟨hQ, hcard⟩ ↦ ⟨hcard, hQ.ncard_inter_boardCol_le_one,
      hQ.ncard_inter_boardRow_le_one, hQ.ncard_inter_boardDiag_le_one,
      hQ.ncard_inter_boardAntidiag_le_one⟩, ?_⟩
  rintro ⟨hcard, hcol, hrow, hdiag, hanti⟩
  refine ⟨isPartialNQueens_iff.mpr fun q₁ hq₁ q₂ hq₂ hne ↦ ⟨?_, ?_, ?_, ?_⟩, hcard⟩
  · intro heq
    have hsub := Set.ncard_le_one_iff_subsingleton.mp (hcol q₁.val.1)
    exact hne (hsub ⟨hq₁, mem_boardCol_iff.mpr rfl⟩ ⟨hq₂, mem_boardCol_iff.mpr heq.symm⟩)
  · intro heq
    have hsub := Set.ncard_le_one_iff_subsingleton.mp (hrow q₁.val.2)
    exact hne (hsub ⟨hq₁, mem_boardRow_iff.mpr rfl⟩ ⟨hq₂, mem_boardRow_iff.mpr heq.symm⟩)
  · intro heq
    have hsub := Set.ncard_le_one_iff_subsingleton.mp (hdiag (q₁.val.1 - q₁.val.2))
    exact hne (hsub ⟨hq₁, mem_boardDiag_iff.mpr rfl⟩ ⟨hq₂, mem_boardDiag_iff.mpr heq.symm⟩)
  · intro heq
    have hsub := Set.ncard_le_one_iff_subsingleton.mp (hanti (q₁.val.1 + q₁.val.2))
    exact hne (hsub ⟨hq₁, mem_boardAntidiag_iff.mpr rfl⟩
      ⟨hq₂, mem_boardAntidiag_iff.mpr heq.symm⟩)

/-- In an $n$-queens configuration `Q`, every first coordinate $1 \le i \le n$ contains a unique
queen `(i, j) ∈ Q`. -/
theorem IsNQueensConfig.exists_row {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsNQueensConfig n Q) {i : ℤ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) :
    ∃! j : ℤ, ∃ h : (i, j) ∈ squareBoard n, ⟨(i, j), h⟩ ∈ Q := by
  have himg_card : ((fun v : squareBoard n ↦ v.val.1) '' Q).ncard = (Set.Icc (1 : ℤ) n).ncard := by
    rw [hQ.1.injOn_fst.ncard_image, hQ.2, ncard_Icc_one_nat]
  have himg_eq : (fun v : squareBoard n ↦ v.val.1) '' Q = Set.Icc (1 : ℤ) n :=
    Set.eq_of_subset_of_ncard_le (image_fst_subset_Icc n Q) himg_card.ge (Set.finite_Icc (1 : ℤ) n)
  have hi_mem : i ∈ (fun v : squareBoard n ↦ v.val.1) '' Q := himg_eq ▸ ⟨hi₁, hi₂⟩
  obtain ⟨q, hqQ, hqi⟩ := hi_mem
  have hmem : (i, q.val.2) ∈ squareBoard n := by
    convert q.property using 1
    exact Prod.ext hqi.symm rfl
  refine ⟨q.val.2, ⟨hmem, ?_⟩, ?_⟩
  · convert hqQ using 1
    exact Subtype.ext (Prod.ext hqi.symm rfl)
  · rintro j' ⟨h', hj'Q⟩
    have hq_eq : (⟨(i, j'), h'⟩ : squareBoard n) = q :=
      hQ.1.injOn_fst hj'Q hqQ hqi.symm
    exact congrArg (fun v : squareBoard n ↦ v.val.2) hq_eq

/-- In an $n$-queens configuration `Q`, every second coordinate $1 \le j \le n$ contains a unique
queen `(i, j) ∈ Q`. -/
theorem IsNQueensConfig.exists_col {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsNQueensConfig n Q) {j : ℤ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) :
    ∃! i : ℤ, ∃ h : (i, j) ∈ squareBoard n, ⟨(i, j), h⟩ ∈ Q := by
  have himg_card : ((fun v : squareBoard n ↦ v.val.2) '' Q).ncard = (Set.Icc (1 : ℤ) n).ncard := by
    rw [hQ.1.injOn_snd.ncard_image, hQ.2, ncard_Icc_one_nat]
  have himg_eq : (fun v : squareBoard n ↦ v.val.2) '' Q = Set.Icc (1 : ℤ) n :=
    Set.eq_of_subset_of_ncard_le (image_snd_subset_Icc n Q) himg_card.ge (Set.finite_Icc (1 : ℤ) n)
  have hj_mem : j ∈ (fun v : squareBoard n ↦ v.val.2) '' Q := himg_eq ▸ ⟨hj₁, hj₂⟩
  obtain ⟨q, hqQ, hqj⟩ := hj_mem
  have hmem : (q.val.1, j) ∈ squareBoard n := by
    convert q.property using 1
    exact Prod.ext rfl hqj.symm
  refine ⟨q.val.1, ⟨hmem, ?_⟩, ?_⟩
  · convert hqQ using 1
    exact Subtype.ext (Prod.ext rfl hqj.symm)
  · rintro i' ⟨h', hi'Q⟩
    have hq_eq : (⟨(i', j), h'⟩ : squareBoard n) = q :=
      hQ.1.injOn_snd hi'Q hqQ hqj.symm
    exact congrArg (fun v : squareBoard n ↦ v.val.1) hq_eq

end NQueensConfig

/-! ### 3. Completable Partial Configurations and Unattacked Squares -/

section CompletableAndUnattacked

/-- A configuration `Q'` on `squareBoard n` is completable to an $n$-queens configuration if there
exists a disjoint set `U` of additional queens such that `Q' ∪ U` is an $n$-queens
configuration. -/
def IsCompletableNQueens (n : ℕ) (Q' : Set (squareBoard n)) : Prop :=
  ∃ U : Set (squareBoard n), Disjoint Q' U ∧ IsNQueensConfig n (Q' ∪ U)

/-- Definitional unfolding of `Combinatorics.Chessboard.IsCompletableNQueens`. -/
lemma isCompletableNQueens_def (n : ℕ) (Q' : Set (squareBoard n)) :
    IsCompletableNQueens n Q' ↔
      ∃ U : Set (squareBoard n), Disjoint Q' U ∧ IsNQueensConfig n (Q' ∪ U) := Iff.rfl

/-- Subset characterization of `Combinatorics.Chessboard.IsCompletableNQueens`: `Q'` is completable
iff it is contained in an $n$-queens configuration `Q`. -/
theorem isCompletableNQueens_iff {n : ℕ} {Q' : Set (squareBoard n)} :
    IsCompletableNQueens n Q' ↔ ∃ Q : Set (squareBoard n), Q' ⊆ Q ∧ IsNQueensConfig n Q := by
  refine ⟨fun ⟨U, _, hQU⟩ ↦ ⟨Q' ∪ U, Set.subset_union_left, hQU⟩, ?_⟩
  rintro ⟨Q, hsub, hQ⟩
  refine ⟨Q \ Q', disjoint_sdiff_self_right, ?_⟩
  rwa [Set.union_sdiff_cancel hsub]

/-- Every completable configuration on `squareBoard n` is a partial $n$-queens configuration. -/
theorem IsCompletableNQueens.isPartialNQueens {n : ℕ} {Q' : Set (squareBoard n)}
    (h : IsCompletableNQueens n Q') : IsPartialNQueens n Q' := by
  obtain ⟨Q, hsub, hQ⟩ := isCompletableNQueens_iff.mp h
  exact hQ.1.subset hsub

/-- Completability is downward closed under subsets: if `Q₁ ⊆ Q₂` and `Q₂` is completable, then
`Q₁` is completable. -/
theorem IsCompletableNQueens.mono {n : ℕ} {Q₁ Q₂ : Set (squareBoard n)}
    (hsub : Q₁ ⊆ Q₂) (h : IsCompletableNQueens n Q₂) : IsCompletableNQueens n Q₁ := by
  obtain ⟨Q, hQ₂, hQ⟩ := isCompletableNQueens_iff.mp h
  exact isCompletableNQueens_iff.mpr ⟨Q, hsub.trans hQ₂, hQ⟩

/-- Every full $n$-queens configuration is completable (via `U = ∅`). -/
theorem IsNQueensConfig.isCompletableNQueens {n : ℕ} {Q : Set (squareBoard n)}
    (hQ : IsNQueensConfig n Q) : IsCompletableNQueens n Q :=
  isCompletableNQueens_iff.mpr ⟨Q, Set.Subset.rfl, hQ⟩

/-- The set of squares on `squareBoard n` neither occupied nor attacked by any queen in `Q'`. -/
def unattackedSquares (n : ℕ) (Q' : Set (squareBoard n)) : Set (squareBoard n) :=
  {v | ∀ q ∈ Q', v ≠ q ∧ ¬ (queenGraph (squareBoard n)).Adj q v}

/-- Definitional unfolding of `Combinatorics.Chessboard.unattackedSquares`. -/
lemma unattackedSquares_def (n : ℕ) (Q' : Set (squareBoard n)) :
    unattackedSquares n Q' =
      {v | ∀ q ∈ Q', v ≠ q ∧ ¬ (queenGraph (squareBoard n)).Adj q v} := rfl

/-- Membership in `Combinatorics.Chessboard.unattackedSquares`. -/
@[simp, grind =]
lemma mem_unattackedSquares_iff {n : ℕ} {Q' : Set (squareBoard n)} {v : squareBoard n} :
    v ∈ unattackedSquares n Q' ↔ ∀ q ∈ Q', v ≠ q ∧ ¬ (queenGraph (squareBoard n)).Adj q v :=
  Iff.rfl

/-- Coordinate-line characterization of `Combinatorics.Chessboard.unattackedSquares`. -/
theorem mem_unattackedSquares_iff_lines {n : ℕ} {Q' : Set (squareBoard n)} {v : squareBoard n} :
    v ∈ unattackedSquares n Q' ↔
      ∀ q ∈ Q', v.val.1 ≠ q.val.1 ∧ v.val.2 ≠ q.val.2 ∧
        v.val.1 - v.val.2 ≠ q.val.1 - q.val.2 ∧ v.val.1 + v.val.2 ≠ q.val.1 + q.val.2 := by
  rw [mem_unattackedSquares_iff]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨hne, hnadj⟩ := h q hq
    rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hnadj
    have hval : q.val ≠ v.val := Subtype.coe_ne_coe.mpr hne.symm
    exact ⟨fun h1 ↦ hnadj ⟨hval, Or.inl h1.symm⟩,
      fun h2 ↦ hnadj ⟨hval, Or.inr (Or.inl h2.symm)⟩,
      fun h3 ↦ hnadj ⟨hval, Or.inr (Or.inr (Or.inl h3.symm))⟩,
      fun h4 ↦ hnadj ⟨hval, Or.inr (Or.inr (Or.inr h4.symm))⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h q hq
    refine ⟨fun heq ↦ h1 (congrArg (fun x : squareBoard n ↦ x.val.1) heq), ?_⟩
    rw [queenGraph_adj, queenAdj_iff_sub_or_add]
    rintro ⟨_, hline⟩
    rcases hline with hline | hline | hline | hline <;> omega

/-- The unattacked squares of `Q'` equal the complement of the union of closed neighborhoods of
`q ∈ Q'` in `queenGraph (squareBoard n)`. -/
theorem unattackedSquares_eq_compl_iUnion (n : ℕ) (Q' : Set (squareBoard n)) :
    unattackedSquares n Q' =
      (⋃ q ∈ Q', (queenGraph (squareBoard n)).closedNeighborSet q)ᶜ := by
  ext v
  simp only [mem_unattackedSquares_iff, Set.mem_compl_iff, Set.mem_iUnion, mem_closedNeighborSet,
    exists_prop, not_exists, not_and, not_or]

/-- The unattacked squares of `Q'` equal the complement of the union of the four queen lines
through each `q ∈ Q'`. -/
theorem unattackedSquares_eq_compl_iUnion_four_lines (n : ℕ) (Q' : Set (squareBoard n)) :
    unattackedSquares n Q' =
      (⋃ q ∈ Q', boardCol (squareBoard n) q.val.1 ∪ boardRow (squareBoard n) q.val.2 ∪
        boardDiag (squareBoard n) (q.val.1 - q.val.2) ∪
        boardAntidiag (squareBoard n) (q.val.1 + q.val.2))ᶜ := by
  rw [unattackedSquares_eq_compl_iUnion]
  simp only [closedNeighborSet_queenGraph_eq_four_lines]

/-- With no pre-placed queens, every square on `squareBoard n` is unattacked. -/
@[simp]
theorem unattackedSquares_empty (n : ℕ) : unattackedSquares n ∅ = Set.univ := by
  ext v
  simp

/-- If `U` is a disjoint completion of `Q'` to an $n$-queens configuration `Q' ∪ U`, then `U` lies
inside `unattackedSquares n Q'`, forms a partial $n$-queens configuration, and has cardinality
`n - Q'.ncard`. -/
theorem IsNQueensConfig.completion_subset_unattackedSquares {n : ℕ}
    {Q' U : Set (squareBoard n)} (hdisj : Disjoint Q' U) (hQU : IsNQueensConfig n (Q' ∪ U)) :
    U ⊆ unattackedSquares n Q' ∧ IsPartialNQueens n U ∧ U.ncard = n - Q'.ncard := by
  refine ⟨fun u hu ↦ mem_unattackedSquares_iff.mpr fun q hq ↦ ?_,
    hQU.1.subset Set.subset_union_right, ?_⟩
  · have hne : u ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj hq (heq ▸ hu)
    exact ⟨hne, hQU.1 (Set.mem_union_left U hq) (Set.mem_union_right Q' hu) hne.symm⟩
  · have hunion : (Q' ∪ U).ncard = Q'.ncard + U.ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite Q') (Set.toFinite U)
    have htotal : Q'.ncard + U.ncard = n := hunion ▸ hQU.2
    omega

end CompletableAndUnattacked

/-! ### 4. Pauls' (1874) $n$-Queens Existence Theorem -/

section PaulsExistence

/-- Explicit Hoffman–Loessi–Moore column assignment `j = paulsQueensCol n i` (`1 ≤ i ≤ n`)
realizing Pauls' (1874) $n$-queens theorem for `n = 1` and all `n ≥ 4` (and returning `0` on the
unsolvable sizes `n ∈ {0, 2, 3}`). -/
def paulsQueensCol (n : ℕ) (i : ℤ) : ℤ :=
  if n = 1 then 1
  else if n < 4 then 0
  else if n % 2 = 0 then
    let m : ℤ := (n : ℤ) / 2
    if n % 6 ≠ 2 then
      if i ≤ m then 2 * i else 2 * (i - m) - 1
    else
      if i ≤ m then 2 * i
      else if i = m + 1 then 3
      else if i = m + 2 then 1
      else if i ≤ (n : ℤ) - 1 then 2 * (i - m) + 1
      else 5
  else if (n - 1) % 6 ≠ 2 then
    let m : ℤ := ((n : ℤ) - 1) / 2
    if i ≤ m then 2 * i
    else if i ≤ (n : ℤ) - 1 then 2 * (i - m) - 1
    else n
  else
    let m : ℤ := ((n : ℤ) - 1) / 2
    if i ≤ m - 1 then 2 * i + 2
    else if i = m then 2
    else if i ≤ 2 * m - 1 then 2 * (i - m) + 3
    else if i = 2 * m then 1
    else 3

/-- Definitional unfolding of `Combinatorics.Chessboard.paulsQueensCol`. -/
lemma paulsQueensCol_def (n : ℕ) (i : ℤ) :
    paulsQueensCol n i =
      if n = 1 then 1
      else if n < 4 then 0
      else if n % 2 = 0 then
        let m : ℤ := (n : ℤ) / 2
        if n % 6 ≠ 2 then
          if i ≤ m then 2 * i else 2 * (i - m) - 1
        else
          if i ≤ m then 2 * i
          else if i = m + 1 then 3
          else if i = m + 2 then 1
          else if i ≤ (n : ℤ) - 1 then 2 * (i - m) + 1
          else 5
      else if (n - 1) % 6 ≠ 2 then
        let m : ℤ := ((n : ℤ) - 1) / 2
        if i ≤ m then 2 * i
        else if i ≤ (n : ℤ) - 1 then 2 * (i - m) - 1
        else n
      else
        let m : ℤ := ((n : ℤ) - 1) / 2
        if i ≤ m - 1 then 2 * i + 2
        else if i = m then 2
        else if i ≤ 2 * m - 1 then 2 * (i - m) + 3
        else if i = 2 * m then 1
        else 3 := rfl

/-- For odd $n \ge 5$ with $(n - 1) \bmod 6 \ne 2$, `paulsQueensCol n` extends
`paulsQueensCol (n - 1)` on $1 \le i \le n - 1$ by placing the $n$-th queen at $(n, n)$. -/
theorem paulsQueensCol_odd_of_sub_one_mod_six_ne_two {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hmod : (n - 1) % 6 ≠ 2) {i : ℤ} (hi₂ : i ≤ n) :
    paulsQueensCol n i = if i ≤ (n : ℤ) - 1 then paulsQueensCol (n - 1) i else n := by
  have hn1 : n ≠ 1 := by omega
  have hn4 : ¬ n < 4 := by omega
  have hneven : ¬ n % 2 = 0 := by omega
  have hnm1_ne1 : n - 1 ≠ 1 := by omega
  have hnm1_lt4 : ¬ n - 1 < 4 := by omega
  have hnm1_even : (n - 1) % 2 = 0 := by omega
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [paulsQueensCol_def n i, paulsQueensCol_def (n - 1) i]
  simp only [hn1, hn4, hneven, hmod, hnm1_ne1, hnm1_lt4, hnm1_even, hcast, ↓reduceIte,
    ne_eq, not_false_eq_true]
  split_ifs <;> omega

/-- Pauls' explicit $n$-queens configuration on `squareBoard n`, defined as the graph of
`paulsQueensCol n` over $1 \le i \le n$ (and empty for $n \in \{0, 2, 3\}$). -/
def paulsQueensConfig (n : ℕ) : Set (squareBoard n) :=
  {v | v.val.2 = paulsQueensCol n v.val.1}

/-- Definitional unfolding of `Combinatorics.Chessboard.paulsQueensConfig`. -/
lemma paulsQueensConfig_def (n : ℕ) :
    paulsQueensConfig n = {v : squareBoard n | v.val.2 = paulsQueensCol n v.val.1} := rfl

/-- Membership in `Combinatorics.Chessboard.paulsQueensConfig`. -/
@[simp, grind =]
lemma mem_paulsQueensConfig_iff {n : ℕ} {v : squareBoard n} :
    v ∈ paulsQueensConfig n ↔ v.val.2 = paulsQueensCol n v.val.1 := Iff.rfl

/-- `paulsQueensConfig 0` is empty. -/
@[simp]
theorem paulsQueensConfig_zero : paulsQueensConfig 0 = ∅ := by
  ext v
  have hv := mem_squareBoard_iff.mp v.property
  omega

/-- `paulsQueensConfig 2` is empty. -/
@[simp]
theorem paulsQueensConfig_two : paulsQueensConfig 2 = ∅ := by
  ext v
  have hv := mem_squareBoard_iff.mp v.property
  simp only [mem_paulsQueensConfig_iff, paulsQueensCol_def, Set.mem_empty_iff_false, iff_false]
  omega

/-- `paulsQueensConfig 3` is empty. -/
@[simp]
theorem paulsQueensConfig_three : paulsQueensConfig 3 = ∅ := by
  ext v
  have hv := mem_squareBoard_iff.mp v.property
  simp only [mem_paulsQueensConfig_iff, paulsQueensCol_def, Set.mem_empty_iff_false, iff_false]
  omega

private lemma isNQueensConfig_graph_of_lt {n : ℕ} (f : ℤ → ℤ)
    (hbnd : ∀ i : ℤ, 1 ≤ i → i ≤ n → 1 ≤ f i ∧ f i ≤ n)
    (hlt : ∀ i₁ i₂ : ℤ, 1 ≤ i₁ → i₁ < i₂ → i₂ ≤ n →
      f i₁ ≠ f i₂ ∧ i₁ - f i₁ ≠ i₂ - f i₂ ∧ i₁ + f i₁ ≠ i₂ + f i₂) :
    IsNQueensConfig n {v : squareBoard n | v.val.2 = f v.val.1} := by
  let g : Set.Icc (1 : ℤ) n → squareBoard n := fun k ↦
    ⟨(k.val, f k.val), mem_squareBoard_iff.mpr
      ⟨k.property.1, k.property.2, (hbnd k.val k.property.1 k.property.2).1,
          (hbnd k.val k.property.1 k.property.2).2⟩⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ heq ↦
    Subtype.ext (congrArg (fun v : squareBoard n ↦ v.val.1) heq)
  have hg_range : Set.range g = {v : squareBoard n | v.val.2 = f v.val.1} := by
    ext v
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨k, rfl⟩
      rfl
    · have hv_mem := mem_squareBoard_iff.mp v.property
      exact ⟨⟨v.val.1, hv_mem.1, hv_mem.2.1⟩, Subtype.ext (Prod.ext rfl hv.symm)⟩
  have hcard : {v : squareBoard n | v.val.2 = f v.val.1}.ncard = n := by
    rw [← hg_range, Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq, ncard_Icc_one_nat]
  refine ⟨isPartialNQueens_iff.mpr fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, hcard⟩
  have hq₁_mem := mem_squareBoard_iff.mp q₁.property
  have hq₂_mem := mem_squareBoard_iff.mp q₂.property
  have hne_fst : q₁.val.1 ≠ q₂.val.1 := fun heq ↦
    hne (Subtype.ext (Prod.ext heq (hq₁.trans ((congrArg f heq).trans hq₂.symm))))
  rcases lt_or_gt_of_ne hne_fst with hlt₁₂ | hlt₂₁
  · obtain ⟨h1, h2, h3⟩ := hlt q₁.val.1 q₂.val.1 hq₁_mem.1 hlt₁₂ hq₂_mem.2.1
    rw [hq₁, hq₂]
    exact ⟨hne_fst, h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hlt q₂.val.1 q₁.val.1 hq₂_mem.1 hlt₂₁ hq₁_mem.2.1
    rw [hq₁, hq₂]
    exact ⟨hne_fst, h1.symm, h2.symm, h3.symm⟩

private lemma isNQueensConfig_even_not_two {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hmod : n % 6 ≠ 2) : IsNQueensConfig n (paulsQueensConfig n) := by
  set m : ℤ := (n : ℤ) / 2
  have hm_rel : (n : ℤ) = 2 * m ∧ 2 ≤ m ∧ m % 3 ≠ 1 := by omega
  let f : ℤ → ℤ := fun i ↦ if i ≤ m then 2 * i else 2 * (i - m) - 1
  have hf_eq : paulsQueensConfig n = {v : squareBoard n | v.val.2 = f v.val.1} := by
    ext v
    have hn1 : n ≠ 1 := by omega
    have hn4 : ¬ n < 4 := by omega
    simp only [mem_paulsQueensConfig_iff, Set.mem_ofPred_eq, paulsQueensCol_def, hn1, hn4, heven,
      hmod, ↓reduceIte, ne_eq, not_false_eq_true, f, m]
  rw [hf_eq]
  refine isNQueensConfig_graph_of_lt f (fun i hi₁ hi₂ ↦ ?_) (fun i₁ i₂ hi₁ hlt hi₂ ↦ ?_)
  · dsimp [f]; split_ifs <;> omega
  · dsimp [f]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩

private lemma isNQueensConfig_even_two {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hmod : n % 6 = 2) : IsNQueensConfig n (paulsQueensConfig n) := by
  set m : ℤ := (n : ℤ) / 2
  obtain ⟨k, hk_eq, hk_ge⟩ : ∃ k : ℤ, m = 3 * k + 1 ∧ 1 ≤ k := ⟨(m - 1) / 3, by omega, by omega⟩
  have hn_eq : (n : ℤ) = 2 * m := by omega
  let f : ℤ → ℤ := fun i ↦
    if i ≤ m then 2 * i
    else if i = m + 1 then 3
    else if i = m + 2 then 1
    else if i ≤ (n : ℤ) - 1 then 2 * (i - m) + 1
    else 5
  have hf_eq : paulsQueensConfig n = {v : squareBoard n | v.val.2 = f v.val.1} := by
    ext v
    have hn1 : n ≠ 1 := by omega
    have hn4 : ¬ n < 4 := by omega
    simp only [mem_paulsQueensConfig_iff, Set.mem_ofPred_eq, paulsQueensCol_def, hn1, hn4, heven,
      hmod, ↓reduceIte, ne_eq, not_true_eq_false, f, m]
  rw [hf_eq]
  refine isNQueensConfig_graph_of_lt f (fun i hi₁ hi₂ ↦ ?_) (fun i₁ i₂ hi₁ hlt hi₂ ↦ ?_)
  · dsimp [f]; split_ifs <;> omega
  · dsimp [f]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩

private lemma isNQueensConfig_odd_not_three {n : ℕ} (hn : 4 ≤ n) (hodd : n % 2 = 1)
    (hmod : (n - 1) % 6 ≠ 2) : IsNQueensConfig n (paulsQueensConfig n) := by
  set m : ℤ := ((n : ℤ) - 1) / 2
  have hm_rel : (n : ℤ) = 2 * m + 1 ∧ 2 ≤ m ∧ m % 3 ≠ 1 := by omega
  let f : ℤ → ℤ := fun i ↦
    if i ≤ m then 2 * i
    else if i ≤ (n : ℤ) - 1 then 2 * (i - m) - 1
    else n
  have hf_eq : paulsQueensConfig n = {v : squareBoard n | v.val.2 = f v.val.1} := by
    ext v
    have hn1 : n ≠ 1 := by omega
    have hn4 : ¬ n < 4 := by omega
    have hneven : ¬ n % 2 = 0 := by omega
    simp only [mem_paulsQueensConfig_iff, Set.mem_ofPred_eq, paulsQueensCol_def, hn1, hn4, hneven,
      hmod, ↓reduceIte, ne_eq, not_false_eq_true, f, m]
  rw [hf_eq]
  refine isNQueensConfig_graph_of_lt f (fun i hi₁ hi₂ ↦ ?_) (fun i₁ i₂ hi₁ hlt hi₂ ↦ ?_)
  · dsimp [f]; split_ifs <;> omega
  · dsimp [f]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩

private lemma isNQueensConfig_odd_three {n : ℕ} (hn : 4 ≤ n) (hodd : n % 2 = 1)
    (hmod : (n - 1) % 6 = 2) : IsNQueensConfig n (paulsQueensConfig n) := by
  set m : ℤ := ((n : ℤ) - 1) / 2
  obtain ⟨k, hk_eq, hk_ge⟩ : ∃ k : ℤ, m = 3 * k + 1 ∧ 1 ≤ k := ⟨(m - 1) / 3, by omega, by omega⟩
  have hn_eq : (n : ℤ) = 2 * m + 1 := by omega
  let f : ℤ → ℤ := fun i ↦
    if i ≤ m - 1 then 2 * i + 2
    else if i = m then 2
    else if i ≤ 2 * m - 1 then 2 * (i - m) + 3
    else if i = 2 * m then 1
    else 3
  have hf_eq : paulsQueensConfig n = {v : squareBoard n | v.val.2 = f v.val.1} := by
    ext v
    have hn1 : n ≠ 1 := by omega
    have hn4 : ¬ n < 4 := by omega
    have hneven : ¬ n % 2 = 0 := by omega
    simp only [mem_paulsQueensConfig_iff, Set.mem_ofPred_eq, paulsQueensCol_def, hn1, hn4, hneven,
      hmod, ↓reduceIte, ne_eq, not_true_eq_false, f, m]
  rw [hf_eq]
  refine isNQueensConfig_graph_of_lt f (fun i hi₁ hi₂ ↦ ?_) (fun i₁ i₂ hi₁ hlt hi₂ ↦ ?_)
  · dsimp [f]; split_ifs <;> omega
  · dsimp [f]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩

/-- **Pauls' Theorem (Hoffman–Loessi–Moore explicit construction)**: for $n = 0$, $n = 1$, or
$n \ge 4$, `paulsQueensConfig n` is an $n$-queens configuration on `squareBoard n`. -/
theorem isNQueensConfig_paulsQueensConfig {n : ℕ} (hn : n = 0 ∨ n = 1 ∨ 4 ≤ n) :
    IsNQueensConfig n (paulsQueensConfig n) := by
  rcases hn with rfl | rfl | hn
  · rw [paulsQueensConfig_def]
    exact isNQueensConfig_graph_of_lt (paulsQueensCol 0)
      (fun _ hi₁ hi₂ ↦ by omega) (fun _ _ hi₁ hlt hi₂ ↦ by omega)
  · rw [paulsQueensConfig_def]
    exact isNQueensConfig_graph_of_lt (paulsQueensCol 1)
      (fun i hi₁ hi₂ ↦ by rw [paulsQueensCol_def]; simp)
      (fun _ _ hi₁ hlt hi₂ ↦ by omega)
  · by_cases heven : n % 2 = 0
    · by_cases hmod : n % 6 = 2
      · exact isNQueensConfig_even_two hn heven hmod
      · exact isNQueensConfig_even_not_two hn heven hmod
    · have hodd : n % 2 = 1 := by omega
      by_cases hmod : (n - 1) % 6 = 2
      · exact isNQueensConfig_odd_three hn hodd hmod
      · exact isNQueensConfig_odd_not_three hn hodd hmod

/-- For every $n \ge 4$, there exists an $n$-queens configuration on `squareBoard n`. -/
theorem exists_isNQueensConfig_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ Q : Set (squareBoard n), IsNQueensConfig n Q :=
  ⟨paulsQueensConfig n, isNQueensConfig_paulsQueensConfig (Or.inr (Or.inr hn))⟩

/-- On the empty $0 \times 0$ board `squareBoard 0`, there exists a $0$-queens configuration. -/
theorem exists_isNQueensConfig_zero : ∃ Q : Set (squareBoard 0), IsNQueensConfig 0 Q :=
  ⟨paulsQueensConfig 0, isNQueensConfig_paulsQueensConfig (Or.inl rfl)⟩

/-- On the $1 \times 1$ board `squareBoard 1`, there exists a $1$-queens configuration. -/
theorem exists_isNQueensConfig_one : ∃ Q : Set (squareBoard 1), IsNQueensConfig 1 Q :=
  ⟨paulsQueensConfig 1, isNQueensConfig_paulsQueensConfig (Or.inr (Or.inl rfl))⟩

private lemma mk_ne_of_fst_ne {n : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    {h₁ : (i₁, j₁) ∈ squareBoard n} {h₂ : (i₂, j₂) ∈ squareBoard n} (hne : i₁ ≠ i₂) :
    (⟨(i₁, j₁), h₁⟩ : squareBoard n) ≠ ⟨(i₂, j₂), h₂⟩ :=
  fun h ↦ hne (by simpa using congrArg (fun v : squareBoard n ↦ v.val.1) h)

/-- No $2$-queens configuration exists on `squareBoard 2`. -/
theorem not_exists_isNQueensConfig_two : ¬ ∃ Q : Set (squareBoard 2), IsNQueensConfig 2 Q := by
  rintro ⟨Q, hQ⟩
  obtain ⟨j₁, ⟨h₁, hq₁⟩, -⟩ := hQ.exists_row (i := 1) (by omega) (by omega)
  obtain ⟨j₂, ⟨h₂, hq₂⟩, -⟩ := hQ.exists_row (i := 2) (by omega) (by omega)
  have hb₁ := mem_squareBoard_iff.mp h₁
  have hb₂ := mem_squareBoard_iff.mp h₂
  have hsep := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₂ (mk_ne_of_fst_ne (by decide))
  dsimp at hsep
  omega

/-- No $3$-queens configuration exists on `squareBoard 3`. -/
theorem not_exists_isNQueensConfig_three : ¬ ∃ Q : Set (squareBoard 3), IsNQueensConfig 3 Q := by
  rintro ⟨Q, hQ⟩
  obtain ⟨j₁, ⟨h₁, hq₁⟩, -⟩ := hQ.exists_row (i := 1) (by omega) (by omega)
  obtain ⟨j₂, ⟨h₂, hq₂⟩, -⟩ := hQ.exists_row (i := 2) (by omega) (by omega)
  obtain ⟨j₃, ⟨h₃, hq₃⟩, -⟩ := hQ.exists_row (i := 3) (by omega) (by omega)
  have hb₁ := mem_squareBoard_iff.mp h₁
  have hb₂ := mem_squareBoard_iff.mp h₂
  have hb₃ := mem_squareBoard_iff.mp h₃
  have hsep₁₂ := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₂ (mk_ne_of_fst_ne (by decide))
  have hsep₁₃ := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₃ (mk_ne_of_fst_ne (by decide))
  have hsep₂₃ := isPartialNQueens_iff.mp hQ.1 _ hq₂ _ hq₃ (mk_ne_of_fst_ne (by decide))
  dsimp at hsep₁₂ hsep₁₃ hsep₂₃
  omega

/-- Complete solvability characterization for the $n$-queens problem: `squareBoard n` admits an
$n$-queens configuration iff $n = 0$, $n = 1$, or $n \ge 4$. -/
theorem exists_isNQueensConfig_iff {n : ℕ} :
    (∃ Q : Set (squareBoard n), IsNQueensConfig n Q) ↔ n = 0 ∨ n = 1 ∨ 4 ≤ n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ⟨paulsQueensConfig n, isNQueensConfig_paulsQueensConfig hn⟩⟩
  by_contra hbad
  have hn23 : n = 2 ∨ n = 3 := by omega
  rcases hn23 with rfl | rfl
  · exact not_exists_isNQueensConfig_two h
  · exact not_exists_isNQueensConfig_three h

/-- For $n \ge 4$, the empty configuration on `squareBoard n` is completable to an $n$-queens
configuration. -/
theorem empty_isCompletableNQueens_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    IsCompletableNQueens n ∅ := by
  obtain ⟨Q, hQ⟩ := exists_isNQueensConfig_of_four_le hn
  exact isCompletableNQueens_iff.mpr ⟨Q, Set.empty_subset Q, hQ⟩

end PaulsExistence

/-! ### 5. The $n$-Queens Completion Threshold -/

section CompletionThreshold

/-- The $n$-queens completion threshold $qc(n)$: the supremum of $k < n$ such that every partial
$n$-queens configuration on `squareBoard n` of size at most $k$ can be completed to an $n$-queens
configuration. -/
noncomputable def completionThreshold (n : ℕ) : ℕ :=
  sSup {k : ℕ | k < n ∧ ∀ Q' : Set (squareBoard n),
    IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q'}

/-- Definitional unfolding of `Combinatorics.Chessboard.completionThreshold`. -/
lemma completionThreshold_def (n : ℕ) :
    completionThreshold n =
      sSup {k : ℕ | k < n ∧ ∀ Q' : Set (squareBoard n),
        IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q'} := rfl

private lemma completionThresholdSet_nonempty {n : ℕ} (hn : 4 ≤ n) :
    {k : ℕ | k < n ∧ ∀ Q' : Set (squareBoard n),
      IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q'}.Nonempty := by
  refine ⟨0, by omega, fun Q' _ hcard ↦ ?_⟩
  have hQ'_empty : Q' = ∅ := (Set.ncard_eq_zero (Set.toFinite Q')).mp (Nat.eq_zero_of_le_zero hcard)
  rw [hQ'_empty]
  exact empty_isCompletableNQueens_of_four_le hn

private lemma completionThresholdSet_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | k < n ∧ ∀ Q' : Set (squareBoard n),
      IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q'} :=
  ⟨n, fun _ hk ↦ hk.1.le⟩

/-- For $n \ge 4$, the completion threshold satisfies `completionThreshold n < n`. -/
theorem completionThreshold_lt {n : ℕ} (hn : 4 ≤ n) : completionThreshold n < n := by
  rw [completionThreshold_def]
  have hle : sSup {k : ℕ | k < n ∧ ∀ Q' : Set (squareBoard n),
      IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q'} ≤ n - 1 :=
    csSup_le (completionThresholdSet_nonempty hn) fun k hk ↦ Nat.le_sub_one_of_lt hk.1
  omega

/-- Attainment and downward-closure characterization of `completionThreshold n` for $n \ge 4$:
`k ≤ completionThreshold n` iff `k < n` and every partial $n$-queens configuration of size at most
`k` is completable. -/
theorem le_completionThreshold_iff {n k : ℕ} (hn : 4 ≤ n) :
    k ≤ completionThreshold n ↔
      k < n ∧ ∀ Q' : Set (squareBoard n),
        IsPartialNQueens n Q' → Q'.ncard ≤ k → IsCompletableNQueens n Q' := by
  rw [completionThreshold_def]
  refine ⟨fun hle ↦ ?_, fun hk ↦ le_csSup (completionThresholdSet_bddAbove n) hk⟩
  have hmem := Nat.sSup_mem (completionThresholdSet_nonempty hn) (completionThresholdSet_bddAbove n)
  exact ⟨lt_of_le_of_lt hle hmem.1, fun Q' hQ' hcard ↦ hmem.2 Q' hQ' (hcard.trans hle)⟩

/-- For $n \ge 4$, every partial $n$-queens configuration on `squareBoard n` of size at most
`completionThreshold n` can be completed to an $n$-queens configuration. -/
theorem isCompletableNQueens_of_le_completionThreshold {n : ℕ} (hn : 4 ≤ n)
    {Q' : Set (squareBoard n)} (hQ' : IsPartialNQueens n Q')
    (hcard : Q'.ncard ≤ completionThreshold n) : IsCompletableNQueens n Q' :=
  ((le_completionThreshold_iff hn).mp le_rfl).2 Q' hQ' hcard

/-- Any non-completable partial $n$-queens configuration `Q'` on `squareBoard n` ($n \ge 4$)
certifies the strict upper bound `completionThreshold n < Q'.ncard`. -/
theorem completionThreshold_lt_of_not_isCompletable {n : ℕ} (hn : 4 ≤ n)
    {Q' : Set (squareBoard n)} (hQ' : IsPartialNQueens n Q')
    (hnc : ¬ IsCompletableNQueens n Q') : completionThreshold n < Q'.ncard := by
  by_contra hge
  push Not at hge
  exact hnc (isCompletableNQueens_of_le_completionThreshold hn hQ' hge)

end CompletionThreshold

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses on `squareBoard 4` -/

section Witnesses

/-- Concrete $4$-queens configuration `{(1, 2), (2, 4), (3, 1), (4, 3)}` on `squareBoard 4`. -/
theorem isNQueensConfig_four_witness :
    IsNQueensConfig 4
      {⟨(1, 2), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(2, 4), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(3, 1), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(4, 3), by rw [mem_squareBoard_iff]; omega⟩} := by
  have heq :
      ({⟨(1, 2), by rw [mem_squareBoard_iff]; omega⟩,
        ⟨(2, 4), by rw [mem_squareBoard_iff]; omega⟩,
        ⟨(3, 1), by rw [mem_squareBoard_iff]; omega⟩,
        ⟨(4, 3), by rw [mem_squareBoard_iff]; omega⟩} : Set (squareBoard 4)) =
        paulsQueensConfig 4 := by
    ext ⟨⟨i, j⟩, hv⟩
    have hmem := mem_squareBoard_iff.mp hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq, Prod.mk.injEq,
      mem_paulsQueensConfig_iff, paulsQueensCol_def]
    split_ifs <;> omega
  rw [heq]
  exact isNQueensConfig_paulsQueensConfig (Or.inr (Or.inr (by decide)))

/-- Concrete completable $2$-queen configuration `{(1, 2), (2, 4)}` on `squareBoard 4`. -/
theorem isCompletableNQueens_four_pair_witness :
    IsCompletableNQueens 4
      {⟨(1, 2), by rw [mem_squareBoard_iff]; omega⟩,
       ⟨(2, 4), by rw [mem_squareBoard_iff]; omega⟩} := by
  refine isCompletableNQueens_iff.mpr ⟨_, ?_, isNQueensConfig_four_witness⟩
  intro x hx
  rcases hx with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Sharpness witness on `squareBoard 4`: the corner singleton `{(1, 1)}` is a partial $4$-queens
configuration that cannot be completed to a $4$-queens configuration. -/
theorem not_isCompletableNQueens_four_singleton_witness :
    ¬ IsCompletableNQueens 4 {⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩} := by
  intro hcomp
  obtain ⟨Q, hsub, hQ⟩ := isCompletableNQueens_iff.mp hcomp
  have hq₁ : (⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ : squareBoard 4) ∈ Q := hsub rfl
  obtain ⟨j₂, ⟨h₂, hq₂⟩, -⟩ := hQ.exists_row (i := 2) (by omega) (by omega)
  obtain ⟨j₃, ⟨h₃, hq₃⟩, -⟩ := hQ.exists_row (i := 3) (by omega) (by omega)
  obtain ⟨j₄, ⟨h₄, hq₄⟩, -⟩ := hQ.exists_row (i := 4) (by omega) (by omega)
  have hb₂ := mem_squareBoard_iff.mp h₂
  have hb₃ := mem_squareBoard_iff.mp h₃
  have hb₄ := mem_squareBoard_iff.mp h₄
  have hs₁₂ := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₂ (mk_ne_of_fst_ne (by decide))
  have hs₁₃ := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₃ (mk_ne_of_fst_ne (by decide))
  have hs₁₄ := isPartialNQueens_iff.mp hQ.1 _ hq₁ _ hq₄ (mk_ne_of_fst_ne (by decide))
  have hs₂₃ := isPartialNQueens_iff.mp hQ.1 _ hq₂ _ hq₃ (mk_ne_of_fst_ne (by decide))
  have hs₂₄ := isPartialNQueens_iff.mp hQ.1 _ hq₂ _ hq₄ (mk_ne_of_fst_ne (by decide))
  have hs₃₄ := isPartialNQueens_iff.mp hQ.1 _ hq₃ _ hq₄ (mk_ne_of_fst_ne (by decide))
  dsimp at hs₁₂ hs₁₃ hs₁₄ hs₂₃ hs₂₄ hs₃₄
  omega

/-- The $4$-queens completion threshold is `0`: a single corner queen at `(1, 1)` already obstructs
completion on `squareBoard 4`. -/
theorem completionThreshold_four : completionThreshold 4 = 0 := by
  let q : squareBoard 4 := ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
  have hlt := completionThreshold_lt_of_not_isCompletable (by decide)
    (isPartialNQueens_singleton q) not_isCompletableNQueens_four_singleton_witness
  rw [Set.ncard_singleton] at hlt
  omega

end Witnesses

end Combinatorics.Chessboard
