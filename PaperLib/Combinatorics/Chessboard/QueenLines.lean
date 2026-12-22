module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

/-!
# Queen Lines, Degrees, Diameter, Claw-Freeness, and King Grid Lower Bounds

Line-incidence and neighborhood geometry of chessboard graphs on subsets
$B \subseteq \mathbb{Z} \times \mathbb{Z}$:

- the four queen lines (`boardCol`, `boardRow`, `boardDiag`, `boardAntidiag`), their clique
  property, pairwise intersections, and neighborhood decompositions;
- clique-cover bounds on independent sets, $K_{1,5}$-freeness, diameter~$2$ and complete graph
  square on rectangular boards, and the exact claw-freeness threshold
  `(queenGraph (squareBoard n)).IsClawFree ↔ n ≤ 3` (with non-claw-freeness on infinite boards);
- the exact integer degree formula on `squareBoard n` and the multiplicity bound of~$4$ on
  maximum-degree cells;
- sharp finite intersection bounds between lines and closed neighborhoods, plus infinitude and
  finiteness of lines on `quarterPlaneBoard` and `wholePlaneBoard`;
- the $3$-spaced King grid odd independent set on `squareBoard n` yielding
  $\lfloor (n + 2) / 3 \rfloor^2 \le \alpha_{\mathrm{od}}(\mathcal{K}_n)$.

## Main declarations

- **Lines**: `boardCol`, `boardRow`, `boardDiag`, `boardAntidiag`, `isClique_board*`,
  `board*_inter_board*_eq_singleton`, `closedNeighborSet_queenGraph_eq_four_lines`,
  `neighborSet_queenGraph_eq_four_lines_sdiff`, `neighborSet_queenGraph_subset_four_lines`.
- **Clique cover, diameter, square, claw-freeness**:
  `finite_neighborSet_queenGraph_inter_of_isIndepSet`,
  `ncard_neighborSet_queenGraph_inter_le_four`, `indepSetFreeOn_neighborSet_queenGraph_five`,
  `edist_queenGraph_le_two_of_isRectangularBoard`, `ediam_queenGraph_le_two_of_isRectangularBoard`,
  `square_queenGraph_eq_top_of_isRectangularBoard`, `ediam_queenGraph_squareBoard`,
  `diam_queenGraph_squareBoard`, `isClawFree_queenGraph_squareBoard_of_le_three`,
  `not_isClawFree_queenGraph_squareBoard`, `isClawFree_queenGraph_squareBoard_iff`,
  `not_isClawFree_queenGraph_quarterPlaneBoard`, `not_isClawFree_queenGraph_wholePlaneBoard`.
- **Degrees & intersections**: `degree_queenGraph_squareBoard_int`,
  `degree_queenGraph_squareBoard_le`, `ncard_maxDegree_queenGraph_squareBoard_le_four`,
  `finite_board*_inter_closedNeighborSet`, `ncard_board*_inter_closedNeighborSet_le_three`,
  `ncard_board*_inter_closedNeighborSet_le_four`,
  `ncard_board*_inter_closedNeighborSet_union_le_eight`, `infinite_board*_quarterPlaneBoard`,
  `finite_boardAntidiag_quarterPlaneBoard`, `infinite_board*_wholePlaneBoard`.
- **King grid**: `kingSpacedGrid`, `isIndepSet_kingSpacedGrid`,
  `subsingleton_neighborSet_kingGraph_inter_kingSpacedGrid`, `isOddIndepSet_kingSpacedGrid`,
  `ncard_kingSpacedGrid`, `oddIndepNumber_kingGraph_squareBoard_ge`.

## References

* Domingos M. Cardoso, Inês Serôdio Costa, Rui Duarte, *Sharp bounds on the least eigenvalue of
  a graph determined from edge clique partitions*, arXiv:2201.01224 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Chessboard

open SimpleGraph

/-! ### 1. Four Queen Lines Through a Cell -/

section FourLines

/-- The column $x = a$ restricted to a board $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def boardCol (B : Set (ℤ × ℤ)) (a : ℤ) : Set B := {v | v.val.1 = a}

/-- The row $y = b$ restricted to a board $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def boardRow (B : Set (ℤ × ℤ)) (b : ℤ) : Set B := {v | v.val.2 = b}

/-- The diagonal $x - y = c$ restricted to a board $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def boardDiag (B : Set (ℤ × ℤ)) (c : ℤ) : Set B := {v | v.val.1 - v.val.2 = c}

/-- The antidiagonal $x + y = d$ restricted to $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def boardAntidiag (B : Set (ℤ × ℤ)) (d : ℤ) : Set B := {v | v.val.1 + v.val.2 = d}

lemma boardCol_def (B : Set (ℤ × ℤ)) (a : ℤ) : boardCol B a = {v : B | v.val.1 = a} := rfl

lemma boardRow_def (B : Set (ℤ × ℤ)) (b : ℤ) : boardRow B b = {v : B | v.val.2 = b} := rfl

lemma boardDiag_def (B : Set (ℤ × ℤ)) (c : ℤ) :
    boardDiag B c = {v : B | v.val.1 - v.val.2 = c} := rfl

lemma boardAntidiag_def (B : Set (ℤ × ℤ)) (d : ℤ) :
    boardAntidiag B d = {v : B | v.val.1 + v.val.2 = d} := rfl

@[simp, grind =] lemma mem_boardCol_iff {B : Set (ℤ × ℤ)} {a : ℤ} {v : B} :
    v ∈ boardCol B a ↔ v.val.1 = a := Iff.rfl

@[simp, grind =] lemma mem_boardRow_iff {B : Set (ℤ × ℤ)} {b : ℤ} {v : B} :
    v ∈ boardRow B b ↔ v.val.2 = b := Iff.rfl

@[simp, grind =] lemma mem_boardDiag_iff {B : Set (ℤ × ℤ)} {c : ℤ} {v : B} :
    v ∈ boardDiag B c ↔ v.val.1 - v.val.2 = c := Iff.rfl

@[simp, grind =] lemma mem_boardAntidiag_iff {B : Set (ℤ × ℤ)} {d : ℤ} {v : B} :
    v ∈ boardAntidiag B d ↔ v.val.1 + v.val.2 = d := Iff.rfl

/-- Every column is a clique in `queenGraph B`. -/
theorem isClique_boardCol (B : Set (ℤ × ℤ)) (a : ℤ) : (queenGraph B).IsClique (boardCol B a) :=
  fun _ hu _ hv huv ↦ (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
    ⟨Subtype.coe_ne_coe.mpr huv, Or.inl (hu.trans hv.symm)⟩

/-- Every row is a clique in `queenGraph B`. -/
theorem isClique_boardRow (B : Set (ℤ × ℤ)) (b : ℤ) : (queenGraph B).IsClique (boardRow B b) :=
  fun _ hu _ hv huv ↦ (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
    ⟨Subtype.coe_ne_coe.mpr huv, Or.inr (Or.inl (hu.trans hv.symm))⟩

/-- Every diagonal is a clique in `queenGraph B`. -/
theorem isClique_boardDiag (B : Set (ℤ × ℤ)) (c : ℤ) : (queenGraph B).IsClique (boardDiag B c) :=
  fun _ hu _ hv huv ↦ (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
    ⟨Subtype.coe_ne_coe.mpr huv, Or.inr (Or.inr (Or.inl (hu.trans hv.symm)))⟩

/-- Every antidiagonal is a clique in `queenGraph B`. -/
theorem isClique_boardAntidiag (B : Set (ℤ × ℤ)) (d : ℤ) :
    (queenGraph B).IsClique (boardAntidiag B d) :=
  fun _ hu _ hv huv ↦ (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
    ⟨Subtype.coe_ne_coe.mpr huv, Or.inr (Or.inr (Or.inr (hu.trans hv.symm)))⟩

private lemma subsingleton_col_row (B : Set (ℤ × ℤ)) (a b : ℤ) :
    (boardCol B a ∩ boardRow B b).Subsingleton := fun _ hu _ hv ↦
  Subtype.ext (Prod.ext (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm))

private lemma subsingleton_col_diag (B : Set (ℤ × ℤ)) (a c : ℤ) :
    (boardCol B a ∩ boardDiag B c).Subsingleton := fun _ ⟨h1, h2⟩ _ ⟨h3, h4⟩ ↦
  Subtype.ext (Prod.ext (by change _ = _ at h1 h3; omega) (by change _ = _ at h1 h2 h3 h4; omega))

private lemma subsingleton_col_antidiag (B : Set (ℤ × ℤ)) (a d : ℤ) :
    (boardCol B a ∩ boardAntidiag B d).Subsingleton := fun _ ⟨h1, h2⟩ _ ⟨h3, h4⟩ ↦
  Subtype.ext (Prod.ext (by change _ = _ at h1 h3; omega) (by change _ = _ at h1 h2 h3 h4; omega))

private lemma subsingleton_row_diag (B : Set (ℤ × ℤ)) (b c : ℤ) :
    (boardRow B b ∩ boardDiag B c).Subsingleton := fun _ ⟨h1, h2⟩ _ ⟨h3, h4⟩ ↦
  Subtype.ext (Prod.ext (by change _ = _ at h1 h2 h3 h4; omega) (by change _ = _ at h1 h3; omega))

private lemma subsingleton_row_antidiag (B : Set (ℤ × ℤ)) (b d : ℤ) :
    (boardRow B b ∩ boardAntidiag B d).Subsingleton := fun _ ⟨h1, h2⟩ _ ⟨h3, h4⟩ ↦
  Subtype.ext (Prod.ext (by change _ = _ at h1 h2 h3 h4; omega) (by change _ = _ at h1 h3; omega))

private lemma subsingleton_diag_antidiag (B : Set (ℤ × ℤ)) (c d : ℤ) :
    (boardDiag B c ∩ boardAntidiag B d).Subsingleton := fun _ ⟨h1, h2⟩ _ ⟨h3, h4⟩ ↦
  Subtype.ext (Prod.ext (by change _ = _ at h1 h2 h3 h4; omega)
    (by change _ = _ at h1 h2 h3 h4; omega))

lemma boardCol_inter_boardRow_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardCol B v.val.1 ∩ boardRow B v.val.2 = {v} :=
  (subsingleton_col_row B v.val.1 v.val.2).eq_singleton_of_mem ⟨rfl, rfl⟩

lemma boardCol_inter_boardDiag_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardCol B v.val.1 ∩ boardDiag B (v.val.1 - v.val.2) = {v} :=
  (subsingleton_col_diag B v.val.1 (v.val.1 - v.val.2)).eq_singleton_of_mem ⟨rfl, rfl⟩

lemma boardCol_inter_boardAntidiag_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardCol B v.val.1 ∩ boardAntidiag B (v.val.1 + v.val.2) = {v} :=
  (subsingleton_col_antidiag B v.val.1 (v.val.1 + v.val.2)).eq_singleton_of_mem ⟨rfl, rfl⟩

lemma boardRow_inter_boardDiag_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardRow B v.val.2 ∩ boardDiag B (v.val.1 - v.val.2) = {v} :=
  (subsingleton_row_diag B v.val.2 (v.val.1 - v.val.2)).eq_singleton_of_mem ⟨rfl, rfl⟩

lemma boardRow_inter_boardAntidiag_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardRow B v.val.2 ∩ boardAntidiag B (v.val.1 + v.val.2) = {v} :=
  (subsingleton_row_antidiag B v.val.2 (v.val.1 + v.val.2)).eq_singleton_of_mem ⟨rfl, rfl⟩

lemma boardDiag_inter_boardAntidiag_eq_singleton (B : Set (ℤ × ℤ)) (v : B) :
    boardDiag B (v.val.1 - v.val.2) ∩ boardAntidiag B (v.val.1 + v.val.2) = {v} :=
  (subsingleton_diag_antidiag B (v.val.1 - v.val.2) (v.val.1 +
      v.val.2)).eq_singleton_of_mem ⟨rfl, rfl⟩

/-- The closed neighborhood of `v` in `queenGraph B` is the union of the four queen lines through
`v`. -/
theorem closedNeighborSet_queenGraph_eq_four_lines (B : Set (ℤ × ℤ)) (v : B) :
    (queenGraph B).closedNeighborSet v =
      boardCol B v.val.1 ∪ boardRow B v.val.2 ∪ boardDiag B (v.val.1 - v.val.2) ∪
        boardAntidiag B (v.val.1 + v.val.2) := by
  ext w
  simp only [mem_closedNeighborSet, queenGraph_adj, queenAdj_iff_sub_or_add, Set.mem_union,
    mem_boardCol_iff, mem_boardRow_iff, mem_boardDiag_iff, mem_boardAntidiag_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | ⟨_, h⟩); · left; left; left; rfl
    rcases h with h | h | h | h <;> simp [h]
  · by_cases hwv : w = v
    · exact Or.inl hwv
    · refine Or.inr ⟨Subtype.coe_ne_coe.mpr (Ne.symm hwv), ?_⟩
      rcases h with ((h | h) | h) | h <;> simp [h]

/-- The open neighborhood of `v` in `queenGraph B` is the union of the four queen lines through
`v`, punctured at `v`. -/
theorem neighborSet_queenGraph_eq_four_lines_sdiff (B : Set (ℤ × ℤ)) (v : B) :
    (queenGraph B).neighborSet v =
      (boardCol B v.val.1 ∪ boardRow B v.val.2 ∪ boardDiag B (v.val.1 - v.val.2) ∪
        boardAntidiag B (v.val.1 + v.val.2)) \ {v} := by
  rw [← closedNeighborSet_queenGraph_eq_four_lines]
  ext w; simp only [mem_neighborSet, Set.mem_sdiff, mem_closedNeighborSet, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨Or.inr h, h.ne.symm⟩, fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩

/-- The open neighborhood of `v` in `queenGraph B` is contained in the union of the four queen
lines through `v`. -/
theorem neighborSet_queenGraph_subset_four_lines (B : Set (ℤ × ℤ)) (v : B) :
    (queenGraph B).neighborSet v ⊆
      boardCol B v.val.1 ∪ boardRow B v.val.2 ∪ boardDiag B (v.val.1 - v.val.2) ∪
        boardAntidiag B (v.val.1 + v.val.2) := by
  rw [neighborSet_queenGraph_eq_four_lines_sdiff]; exact Set.sdiff_subset

end FourLines

/-! ### 2. Clique Cover, $K_{1,5}$-Freeness, Diameter, Graph Square, and Claw-Freeness -/

section CliqueCoverDiamClaw

private def queenFourLines (B : Set (ℤ × ℤ)) (v : B) : Fin 4 → Set B
  | 0 => boardCol B v.val.1
  | 1 => boardRow B v.val.2
  | 2 => boardDiag B (v.val.1 - v.val.2)
  | 3 => boardAntidiag B (v.val.1 + v.val.2)

private lemma isClique_queenFourLines (B : Set (ℤ × ℤ)) (v : B) (i : Fin 4) :
    (queenGraph B).IsClique (queenFourLines B v i) := by
  fin_cases i
  exacts [isClique_boardCol B v.val.1, isClique_boardRow B v.val.2,
    isClique_boardDiag B (v.val.1 - v.val.2), isClique_boardAntidiag B (v.val.1 + v.val.2)]

private lemma neighborSet_subset_iUnion_queenFourLines (B : Set (ℤ × ℤ)) (v : B) :
    (queenGraph B).neighborSet v ⊆ ⋃ i : Fin 4, queenFourLines B v i := fun _ hw ↦ by
  rcases neighborSet_queenGraph_subset_four_lines B v hw with ((h | h) | h) | h
  exacts [Set.mem_iUnion.mpr ⟨0, h⟩, Set.mem_iUnion.mpr ⟨1, h⟩,
    Set.mem_iUnion.mpr ⟨2, h⟩, Set.mem_iUnion.mpr ⟨3, h⟩]

/-- Every independent set of `queenGraph B` meets each vertex neighborhood in a finite set. -/
theorem finite_neighborSet_queenGraph_inter_of_isIndepSet {B : Set (ℤ × ℤ)} {S : Set B}
    (hS : (queenGraph B).IsIndepSet S) (v : B) : ((queenGraph B).neighborSet v ∩ S).Finite :=
  hS.finite_neighborSet_inter_of_subset_iUnion_isClique
    (isClique_queenFourLines B v) (neighborSet_subset_iUnion_queenFourLines B v)

/-- Every independent set of `queenGraph B` meets each vertex neighborhood in at most four
vertices. -/
theorem ncard_neighborSet_queenGraph_inter_le_four {B : Set (ℤ × ℤ)} {S : Set B}
    (hS : (queenGraph B).IsIndepSet S) (v : B) : ((queenGraph B).neighborSet v ∩ S).ncard ≤ 4 := by
  simpa using hS.ncard_neighborSet_inter_le_of_subset_iUnion_isClique
    (isClique_queenFourLines B v) (neighborSet_subset_iUnion_queenFourLines B v)

/-- Every Queen graph is $K_{1,5}$-free: no vertex neighborhood contains a $5$-element independent
set. -/
theorem indepSetFreeOn_neighborSet_queenGraph_five (B : Set (ℤ × ℤ)) (v : B) :
    (queenGraph B).IndepSetFreeOn ((queenGraph B).neighborSet v) 5 :=
  indepSetFreeOn_neighborSet_of_subset_iUnion_isClique
    (isClique_queenFourLines B v) (neighborSet_subset_iUnion_queenFourLines B v)

/-- Any two cells on a rectangular board lie at extended distance at most $2$ in `queenGraph B`. -/
theorem edist_queenGraph_le_two_of_isRectangularBoard {B : Set (ℤ × ℤ)}
    (hB : IsRectangularBoard B) (u v : B) : (queenGraph B).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (queenGraph B).Adj u v
    · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)).trans (by decide)
    · have h1 : u.val.1 ≠ v.val.1 :=
        fun h ↦ hadj ((queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
        ⟨Subtype.coe_ne_coe.mpr huv, Or.inl h⟩)
      have h2 : u.val.2 ≠ v.val.2 :=
          fun h ↦ hadj ((queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
        ⟨Subtype.coe_ne_coe.mpr huv, Or.inr (Or.inl h)⟩)
      let w : B := ⟨(u.val.1, v.val.2), hB.fst_snd_mem u.property v.property⟩
      have huw : (queenGraph B).Adj u w := (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
        ⟨fun h ↦ h2 (by simpa [w] using congrArg Prod.snd h), Or.inl rfl⟩
      have hwv : (queenGraph B).Adj w v := (queenGraph_adj.trans queenAdj_iff_sub_or_add).mpr
        ⟨fun h ↦ h1 (by simpa [w] using congrArg Prod.fst h), Or.inr (Or.inl rfl)⟩
      exact edist_le (Walk.cons huw (Walk.cons hwv .nil))

/-- The Queen graph on any rectangular board has extended diameter at most $2$. -/
theorem ediam_queenGraph_le_two_of_isRectangularBoard {B : Set (ℤ × ℤ)}
    (hB : IsRectangularBoard B) : (queenGraph B).ediam ≤ 2 :=
  ediam_le_of_edist_le fun u v ↦ edist_queenGraph_le_two_of_isRectangularBoard hB u v

/-- The graph square of `queenGraph B` on any rectangular board is complete (`⊤`). -/
theorem square_queenGraph_eq_top_of_isRectangularBoard {B : Set (ℤ × ℤ)}
    (hB : IsRectangularBoard B) : (queenGraph B).square = ⊤ :=
  square_eq_top_of_ediam_le_two _ (ediam_queenGraph_le_two_of_isRectangularBoard hB)

/-- For $n \ge 3$, the Queen graph on `squareBoard n` has extended diameter exactly $2$. -/
theorem ediam_queenGraph_squareBoard {n : ℕ} (hn : 3 ≤ n) :
    (queenGraph (squareBoard n)).ediam = 2 := by
  refine le_antisymm
    (ediam_queenGraph_le_two_of_isRectangularBoard (isRectangularBoard_squareBoard n)) ?_
  let u : squareBoard n := ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
  let v : squareBoard n := ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩
  have hne : u ≠ v := fun h ↦ by
    have := congrArg (fun x : squareBoard n ↦ x.val.1) h; simp [u, v] at this
  have hnadj : ¬ (queenGraph (squareBoard n)).Adj u v := by
    rw [queenGraph_adj, queenAdj_iff_sub_or_add]; dsimp [u, v]; omega
  have h1lt : 1 < (queenGraph (squareBoard n)).edist u v := by
    by_contra hle; push Not at hle; exact (edist_le_one_iff_adj_or_eq.mp hle).elim hnadj hne
  exact (Order.add_one_le_of_lt h1lt).trans edist_le_ediam

/-- For $n \ge 3$, the Queen graph on `squareBoard n` has diameter exactly $2$. -/
theorem diam_queenGraph_squareBoard {n : ℕ} (hn : 3 ≤ n) :
    (queenGraph (squareBoard n)).diam = 2 := by
  rw [diam_def, ← ediam_def, ediam_queenGraph_squareBoard hn]; rfl

private lemma not_isClawFree_queenGraph_of_claw_mem {B : Set (ℤ × ℤ)}
    (hc : ((2 : ℤ), (2 : ℤ)) ∈ B) (h1 : ((1 : ℤ), (2 : ℤ)) ∈ B)
    (h2 : ((2 : ℤ), (4 : ℤ)) ∈ B) (h3 : ((3 : ℤ), (1 : ℤ)) ∈ B) :
    ¬ (queenGraph B).IsClawFree := by
  classical
  intro hcf
  let c : B := ⟨(2, 2), hc⟩; let a : B := ⟨(1, 2), h1⟩
  let b : B := ⟨(2, 4), h2⟩; let d : B := ⟨(3, 1), h3⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg (fun x : B ↦ x.val.1) h; simp [a, b] at this
  have had : a ≠ d := fun h ↦ by have := congrArg (fun x : B ↦ x.val.1) h; simp [a, d] at this
  have hbd : b ≠ d := fun h ↦ by have := congrArg (fun x : B ↦ x.val.1) h; simp [b, d] at this
  refine (isClawFree_iff _).mp hcf c {a, b, d} (fun _ hu ↦ ?_) ⟨fun _ hu _ hv huv hadj ↦ ?_, by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]; simp [hab, had]⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;>
      · rw [mem_neighborSet, queenGraph_adj, queenAdj_iff_sub_or_add]
        exact ⟨fun h ↦ by simp [c, a, b, d] at h, by dsimp [c, a, b, d]; omega⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hadj
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact huv rfl | (dsimp [a, b, d] at hadj; omega)

private lemma not_queenAdj_coords {B : Set (ℤ × ℤ)} {u v : B} (huv : u ≠ v)
    (hn : ¬ (queenGraph B).Adj u v) :
    u.val.1 ≠ v.val.1 ∧ u.val.2 ≠ v.val.2 ∧ u.val.1 - u.val.2 ≠ v.val.1 - v.val.2 ∧
      u.val.1 + u.val.2 ≠ v.val.1 + v.val.2 := by
  rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hn
  have : u.val ≠ v.val := Subtype.coe_ne_coe.mpr huv; tauto

/-- For $n \le 3$, the Queen graph on `squareBoard n` has no $3$-element independent set at all,
and is therefore claw-free. -/
theorem isClawFree_queenGraph_squareBoard_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (queenGraph (squareBoard n)).IsClawFree := by
  rw [isClawFree_iff]; intro _ t _ ⟨hindep, hcard⟩
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
  have hu := mem_squareBoard_iff.mp u.property; have hv := mem_squareBoard_iff.mp v.property
  have hw := mem_squareBoard_iff.mp w.property
  have := not_queenAdj_coords huv (hindep (by simp) (by simp) huv)
  have := not_queenAdj_coords huw (hindep (by simp) (by simp) huw)
  have := not_queenAdj_coords hvw (hindep (by simp) (by simp) hvw); omega

/-- For $n \ge 4$, the Queen graph on `squareBoard n` is not claw-free (witnessed by center
$(2, 2)$ with leaves $(1, 2)$, $(2, 4)$, $(3, 1)$). -/
theorem not_isClawFree_queenGraph_squareBoard {n : ℕ} (hn : 4 ≤ n) :
    ¬ (queenGraph (squareBoard n)).IsClawFree :=
  not_isClawFree_queenGraph_of_claw_mem
    (by rw [mem_squareBoard_iff]; omega) (by rw [mem_squareBoard_iff]; omega)
    (by rw [mem_squareBoard_iff]; omega) (by rw [mem_squareBoard_iff]; omega)

/-- Exact claw-freeness characterization for finite square Queen graphs:
`queenGraph (squareBoard n)` is claw-free iff $n \le 3$. -/
theorem isClawFree_queenGraph_squareBoard_iff {n : ℕ} :
    (queenGraph (squareBoard n)).IsClawFree ↔ n ≤ 3 :=
  ⟨fun h ↦ by by_contra hgt; exact not_isClawFree_queenGraph_squareBoard (by omega) h,
    isClawFree_queenGraph_squareBoard_of_le_three⟩

/-- The quarter-plane Queen graph is not claw-free. -/
theorem not_isClawFree_queenGraph_quarterPlaneBoard :
    ¬ (queenGraph quarterPlaneBoard).IsClawFree :=
  not_isClawFree_queenGraph_of_claw_mem
    (by rw [mem_quarterPlaneBoard_iff]; omega) (by rw [mem_quarterPlaneBoard_iff]; omega)
    (by rw [mem_quarterPlaneBoard_iff]; omega) (by rw [mem_quarterPlaneBoard_iff]; omega)

/-- The whole-plane Queen graph is not claw-free. -/
theorem not_isClawFree_queenGraph_wholePlaneBoard :
    ¬ (queenGraph wholePlaneBoard).IsClawFree :=
  not_isClawFree_queenGraph_of_claw_mem
    (mem_wholePlaneBoard_iff.mpr trivial) (mem_wholePlaneBoard_iff.mpr trivial)
    (mem_wholePlaneBoard_iff.mpr trivial) (mem_wholePlaneBoard_iff.mpr trivial)

end CliqueCoverDiamClaw

/-! ### 3. Degree Formula and Maximum-Degree Cells on `squareBoard n` -/

section DegreeFormula

private lemma ncard_Icc_int {l r : ℤ} (h : l ≤ r) : ((Set.Icc l r).ncard : ℤ) = r + 1 - l := by
  have hfin : (Set.Icc l r).Finite := Set.finite_Icc l r
  rw [Set.ncard_eq_toFinset_card _ hfin,
    show hfin.toFinset = Finset.Icc l r by ext; simp, Int.card_Icc]; omega

private lemma ncard_eq_Icc_int {α : Type*} {S : Set α} {l r : ℤ} (hlr : l ≤ r)
    (f : Set.Icc l r → α) (hinj : Function.Injective f) (hrange : Set.range f = S) :
    (S.ncard : ℤ) = r + 1 - l := by
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq, ncard_Icc_int hlr]

private lemma ncard_line_by_fst {n : ℕ} {S : Set (squareBoard n)} {l r : ℤ} (hlr : l ≤ r)
    (g : ℤ → ℤ) (hgB : ∀ k ∈ Set.Icc l r, (k, g k) ∈ squareBoard n)
    (hgS : ∀ k (hk : k ∈ Set.Icc l r), (⟨(k, g k), hgB k hk⟩ : squareBoard n) ∈ S)
    (hS : ∀ u ∈ S, u.val.1 ∈ Set.Icc l r ∧ u.val.2 = g u.val.1) : (S.ncard : ℤ) = r + 1 - l :=
  ncard_eq_Icc_int hlr (fun k ↦ ⟨(k.val, g k.val), hgB k.val k.property⟩)
    (fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun u : squareBoard n ↦ u.val.1) h))
    (Set.ext fun u ↦ ⟨fun ⟨k, hk⟩ ↦ hk ▸ hgS k.val k.property, fun hu ↦
      ⟨⟨u.val.1, (hS u hu).1⟩, Subtype.ext (Prod.ext rfl (hS u hu).2.symm)⟩⟩)

private lemma ncard_boardCol_squareBoard {n : ℕ} (hn : 1 ≤ n) (v : squareBoard n) :
    ((boardCol (squareBoard n) v.val.1).ncard : ℤ) = n := by
  have hv := mem_squareBoard_iff.mp v.property
  have h := ncard_eq_Icc_int (S := boardCol (squareBoard n) v.val.1) (l := 1) (r := n)
    (by exact_mod_cast hn)
    (fun k ↦ ⟨(v.val.1, k.val), by
      rw [mem_squareBoard_iff]; have := Set.mem_Icc.mp k.property; omega⟩)
    (fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun u : squareBoard n ↦ u.val.2) h))
    (Set.ext fun u ↦ ⟨fun ⟨_, hk⟩ ↦ hk ▸ rfl, fun hu ↦
      ⟨⟨u.val.2, by have := mem_squareBoard_iff.mp u.property; exact ⟨this.2.2.1, this.2.2.2⟩⟩,
        Subtype.ext (Prod.ext (mem_boardCol_iff.mp hu).symm rfl)⟩⟩); omega

private lemma ncard_boardRow_squareBoard {n : ℕ} (hn : 1 ≤ n) (v : squareBoard n) :
    ((boardRow (squareBoard n) v.val.2).ncard : ℤ) = n := by
  have hv := mem_squareBoard_iff.mp v.property
  have h := ncard_line_by_fst (S := boardRow (squareBoard n) v.val.2) (l := 1) (r := n)
    (by exact_mod_cast hn) (fun _ ↦ v.val.2)
    (fun _ hk ↦ by rw [mem_squareBoard_iff]; have := Set.mem_Icc.mp hk; omega) (fun _ _ ↦ rfl)
    fun u hu ↦ by have := mem_squareBoard_iff.mp u.property; exact ⟨⟨this.1, this.2.1⟩, hu⟩
  omega

private lemma ncard_boardDiag_squareBoard {n : ℕ} (v : squareBoard n) :
    ((boardDiag (squareBoard n) (v.val.1 - v.val.2)).ncard : ℤ) = n - |v.val.1 - v.val.2| := by
  have hv := mem_squareBoard_iff.mp v.property; set c : ℤ := v.val.1 - v.val.2
  have h := ncard_line_by_fst (S := boardDiag (squareBoard n) c)
    (l := max 1 (1 + c)) (r := min n (n + c)) (by omega) (fun k ↦ k - c)
    (fun _ hk ↦ by rw [mem_squareBoard_iff]; have := Set.mem_Icc.mp hk; omega)
    (fun _ _ ↦ by rw [mem_boardDiag_iff]; dsimp; omega)
    fun u hu ↦ by
      have := mem_squareBoard_iff.mp u.property; have := mem_boardDiag_iff.mp hu
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rcases le_or_gt 0 c with hc | hc <;> simp only [abs_of_nonneg, abs_of_neg, hc] <;> omega

private lemma ncard_boardAntidiag_squareBoard {n : ℕ} (v : squareBoard n) :
    ((boardAntidiag (squareBoard n) (v.val.1 + v.val.2)).ncard : ℤ) =
        n - |v.val.1 + v.val.2 - n - 1| := by
  have hv := mem_squareBoard_iff.mp v.property; set d : ℤ := v.val.1 + v.val.2
  have h := ncard_line_by_fst (S := boardAntidiag (squareBoard n) d)
    (l := max 1 (d - n)) (r := min n (d - 1)) (by omega) (fun k ↦ d - k)
    (fun _ hk ↦ by rw [mem_squareBoard_iff]; have := Set.mem_Icc.mp hk; omega)
    (fun _ _ ↦ by rw [mem_boardAntidiag_iff]; dsimp; omega)
    fun u hu ↦ by
      have := mem_squareBoard_iff.mp u.property; have := mem_boardAntidiag_iff.mp hu
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rcases le_or_gt 0 (d - n - 1) with hd | hd <;> simp only [abs_of_nonneg, abs_of_neg, hd] <;> omega

private lemma disjoint_sdiff_of_inter_eq_singleton {α : Type*} {A B : Set α} {v : α}
    (h : A ∩ B = {v}) : Disjoint (A \ {v}) (B \ {v}) :=
  Set.disjoint_left.mpr fun _ hxA hxB ↦ hxA.2 (Set.mem_singleton_iff.mp (h ▸ ⟨hxA.1, hxB.1⟩))

private lemma ncard_sdiff_int {α : Type*} {S : Set α} {v : α} {m : ℤ}
    (hv : v ∈ S) (hfin : S.Finite) (hm : (S.ncard : ℤ) = m) : ((S \ {v}).ncard : ℤ) + 1 = m := by
  rw [← hm]; exact_mod_cast Set.ncard_sdiff_singleton_add_one hv hfin

/-- Exact integer degree formula for any cell $v = (a, b)$ in the Queen graph on `squareBoard n`
($n \ge 1$): $\deg(v) = 4n - 4 - |a - b| - |a + b - n - 1|$. -/
theorem degree_queenGraph_squareBoard_int {n : ℕ} (hn : 1 ≤ n) (v : squareBoard n) :
    ((queenGraph (squareBoard n)).degree v : ℤ) =
      4 * n - 4 - |v.val.1 - v.val.2| - |v.val.1 + v.val.2 - n - 1| := by
  set S₁ := boardCol (squareBoard n) v.val.1 \ {v}; set S₂ := boardRow (squareBoard n) v.val.2 \ {v}
  set S₃ := boardDiag (squareBoard n) (v.val.1 - v.val.2) \ {v}
  set S₄ := boardAntidiag (squareBoard n) (v.val.1 + v.val.2) \ {v}
  have hd12 := disjoint_sdiff_of_inter_eq_singleton (boardCol_inter_boardRow_eq_singleton _ v)
  have hd13 := disjoint_sdiff_of_inter_eq_singleton (boardCol_inter_boardDiag_eq_singleton _ v)
  have hd14 := disjoint_sdiff_of_inter_eq_singleton (boardCol_inter_boardAntidiag_eq_singleton _ v)
  have hd23 := disjoint_sdiff_of_inter_eq_singleton (boardRow_inter_boardDiag_eq_singleton _ v)
  have hd24 := disjoint_sdiff_of_inter_eq_singleton (boardRow_inter_boardAntidiag_eq_singleton _ v)
  have hd34 := disjoint_sdiff_of_inter_eq_singleton (boardDiag_inter_boardAntidiag_eq_singleton _ v)
  have hunion : (queenGraph (squareBoard n)).neighborSet v = S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    rw [neighborSet_queenGraph_eq_four_lines_sdiff]
    simp only [S₁, S₂, S₃, S₄, Set.union_sdiff_distrib]
  have hdeg : (queenGraph (squareBoard n)).degree v =
      S₁.ncard + S₂.ncard + S₃.ncard + S₄.ncard := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset, hunion,
      Set.ncard_union_eq (Disjoint.union_left (Disjoint.union_left hd14 hd24) hd34),
      Set.ncard_union_eq (Disjoint.union_left hd13 hd23), Set.ncard_union_eq hd12]
  have hs1 := ncard_sdiff_int (v := v) rfl (Set.toFinite _) (ncard_boardCol_squareBoard hn v)
  have hs2 := ncard_sdiff_int (v := v) rfl (Set.toFinite _) (ncard_boardRow_squareBoard hn v)
  have hs3 := ncard_sdiff_int (v := v) rfl (Set.toFinite _) (ncard_boardDiag_squareBoard v)
  have hs4 := ncard_sdiff_int (v := v) rfl (Set.toFinite _) (ncard_boardAntidiag_squareBoard v)
  have hdegZ : ((queenGraph (squareBoard n)).degree v : ℤ) =
      (S₁.ncard : ℤ) + S₂.ncard + S₃.ncard + S₄.ncard := by exact_mod_cast hdeg
  simp only [S₁, S₂, S₃, S₄] at hdegZ; omega

/-- Upper bound on vertex degrees in `queenGraph (squareBoard n)` for $n \ge 1$:
$\deg(v) \le 4n - 4 - \mathbf{1}_{2 \mid n}$. -/
theorem degree_queenGraph_squareBoard_le {n : ℕ} (hn : 1 ≤ n) (v : squareBoard n) :
    ((queenGraph (squareBoard n)).degree v : ℤ) ≤ 4 * n - 4 - if Even n then 1 else 0 := by
  rw [degree_queenGraph_squareBoard_int hn v]
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := heven
    have hge : 1 ≤ |v.val.1 - v.val.2| + |v.val.1 + v.val.2 - (k + k : ℕ) - 1| := by
      rcases le_or_gt 0 (v.val.1 - v.val.2) with h1 | h1 <;>
        rcases le_or_gt 0 (v.val.1 + v.val.2 - (k + k : ℕ) - 1) with h2 | h2 <;>
        simp only [abs_of_nonneg, abs_of_neg, h1, h2] <;> omega
    omega
  · have := abs_nonneg (v.val.1 - v.val.2); have := abs_nonneg (v.val.1 + v.val.2 - n - 1); omega

private lemma ncard_le_four_of_subset_four {α : Type*} {S : Set α} {p₁ p₂ p₃ p₄ : α}
    (h : S ⊆ {p₁, p₂, p₃, p₄}) : S.ncard ≤ 4 := by
  have h1 := Set.ncard_le_ncard h; have h2 := Set.ncard_insert_le p₁ {p₂, p₃, p₄}
  have h3 := Set.ncard_insert_le p₂ {p₃, p₄}; have h4 := Set.ncard_insert_le p₃ {p₄}
  rw [Set.ncard_singleton] at h4; omega

/-- At most four cells attain the maximum degree in `queenGraph (squareBoard n)` for $n \ge 1$. -/
theorem ncard_maxDegree_queenGraph_squareBoard_le_four {n : ℕ} (hn : 1 ≤ n) :
    {v : squareBoard n | ∀ w, (queenGraph (squareBoard n)).degree w ≤
      (queenGraph (squareBoard n)).degree v}.ncard ≤ 4 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let p₁ : squareBoard (k + k) := ⟨(k, k), by rw [mem_squareBoard_iff]; omega⟩
    let p₂ : squareBoard (k + k) := ⟨(k, k + 1), by rw [mem_squareBoard_iff]; omega⟩
    let p₃ : squareBoard (k + k) := ⟨(k + 1, k), by rw [mem_squareBoard_iff]; omega⟩
    let p₄ : squareBoard (k + k) := ⟨(k + 1, k + 1), by rw [mem_squareBoard_iff]; omega⟩
    refine ncard_le_four_of_subset_four (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) (p₄ := p₄) fun v hv ↦ ?_
    have hge := Nat.cast_le (α := ℤ).mpr (hv p₁)
    rw [degree_queenGraph_squareBoard_int hn p₁, degree_queenGraph_squareBoard_int hn v] at hge
    have hp1 : |p₁.val.1 - p₁.val.2| + |p₁.val.1 + p₁.val.2 - ↑(k + k) - 1| = 1 := by
      dsimp [p₁]; simp only [sub_self, abs_zero, zero_add, zero_sub, abs_neg, abs_one]
    have hcases : (v.val.1 = k ∧ v.val.2 = k) ∨ (v.val.1 = k ∧ v.val.2 = k + 1) ∨
        (v.val.1 = k + 1 ∧ v.val.2 = k) ∨ (v.val.1 = k + 1 ∧ v.val.2 = k + 1) := by
      rcases le_or_gt 0 (v.val.1 - v.val.2) with h1 | h1 <;>
        rcases le_or_gt 0 (v.val.1 + v.val.2 - ↑(k + k) - 1) with h2 | h2 <;>
        simp only [abs_of_nonneg, abs_of_neg, h1, h2] at hge <;> omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [Subtype.ext_iff, Prod.ext_iff, p₁, p₂, p₃, p₄, h1, h2]
  · let c : squareBoard (2 * k + 1) := ⟨(k + 1, k + 1), by rw [mem_squareBoard_iff]; omega⟩
    have hsub : {v : squareBoard (2 * k + 1) | ∀ w,
        (queenGraph (squareBoard (2 * k + 1))).degree w ≤
          (queenGraph (squareBoard (2 * k + 1))).degree v} ⊆ {c} := fun v hv ↦ by
      have hge := Nat.cast_le (α := ℤ).mpr (hv c)
      rw [degree_queenGraph_squareBoard_int hn c, degree_queenGraph_squareBoard_int hn v] at hge
      have hc0 : |c.val.1 - c.val.2| + |c.val.1 + c.val.2 - ↑(2 * k + 1) - 1| = 0 := by
        dsimp [c]; rw [sub_self, show (k : ℤ) + 1 + (k + 1) - (2 * k + 1) - 1 = 0 by omega]
        norm_num
      have := abs_nonneg (v.val.1 - v.val.2); have :=
          abs_nonneg (v.val.1 + v.val.2 - ↑(2 * k + 1) - 1)
      have ha : v.val.1 - v.val.2 = 0 := abs_eq_zero.mp (by omega)
      have hb : v.val.1 + v.val.2 - ↑(2 * k + 1) - 1 = 0 := abs_eq_zero.mp (by omega)
      exact Set.mem_singleton_iff.mpr (Subtype.ext (Prod.ext (by dsimp [c]; omega)
        (by dsimp [c]; omega)))
    exact (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_singleton]; omega)

end DegreeFormula

/-! ### 4. Line Intersections with Closed Neighborhoods and Infinite Board Lines -/

section LineIntersections

section ClosedNeighborInter

variable {B : Set (ℤ × ℤ)}

private lemma line_inter_aux {L : Set B} {x : B}
    (hc : (L ∩ boardCol B x.val.1).Subsingleton) (hr : (L ∩ boardRow B x.val.2).Subsingleton)
    (hd : (L ∩ boardDiag B (x.val.1 - x.val.2)).Subsingleton)
    (ha : (L ∩ boardAntidiag B (x.val.1 + x.val.2)).Subsingleton)
    (h0 : L ∩ boardCol B x.val.1 = ∅ ∨ L ∩ boardRow B x.val.2 = ∅ ∨
      L ∩ boardDiag B (x.val.1 - x.val.2) = ∅ ∨ L ∩ boardAntidiag B (x.val.1 + x.val.2) = ∅) :
    (L ∩ (queenGraph B).closedNeighborSet x).Finite ∧
      (L ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 := by
  set C := L ∩ boardCol B x.val.1; set R := L ∩ boardRow B x.val.2
  set D := L ∩ boardDiag B (x.val.1 - x.val.2); set A := L ∩ boardAntidiag B (x.val.1 + x.val.2)
  have heq : L ∩ (queenGraph B).closedNeighborSet x = C ∪ R ∪ D ∪ A := by
    rw [closedNeighborSet_queenGraph_eq_four_lines]
    simp only [Set.inter_union_distrib_left, C, R, D, A]
  rw [heq]
  refine ⟨((hc.finite.union hr.finite).union hd.finite).union ha.finite, ?_⟩
  have h1 := (Set.ncard_le_one hc.finite).mpr hc; have h2 := (Set.ncard_le_one hr.finite).mpr hr
  have h3 := (Set.ncard_le_one hd.finite).mpr hd; have h4 := (Set.ncard_le_one ha.finite).mpr ha
  have hsum : (C ∪ R ∪ D ∪ A).ncard ≤ C.ncard + R.ncard + D.ncard + A.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
  rcases h0 with h | h | h | h <;>
    (have hz := congrArg Set.ncard h; rw [Set.ncard_empty] at hz; omega)

private lemma boardCol_inter_aux {a : ℤ} {x : B} (hx : x.val.1 ≠ a) :
    (boardCol B a ∩ (queenGraph B).closedNeighborSet x).Finite ∧
      (boardCol B a ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 :=
  have h0 : boardCol B a ∩ boardCol B x.val.1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ hx (h2.symm.trans h1)
  line_inter_aux (h0 ▸ Set.subsingleton_empty) (subsingleton_col_row B a x.val.2)
    (subsingleton_col_diag B a (x.val.1 - x.val.2)) (subsingleton_col_antidiag B a (x.val.1 +
        x.val.2))
    (Or.inl h0)

private lemma boardRow_inter_aux {b : ℤ} {x : B} (hx : x.val.2 ≠ b) :
    (boardRow B b ∩ (queenGraph B).closedNeighborSet x).Finite ∧
      (boardRow B b ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 :=
  have h0 : boardRow B b ∩ boardRow B x.val.2 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ hx (h2.symm.trans h1)
  line_inter_aux (Set.inter_comm .. ▸ subsingleton_col_row B x.val.1 b)
      (h0 ▸ Set.subsingleton_empty)
    (subsingleton_row_diag B b (x.val.1 - x.val.2)) (subsingleton_row_antidiag B b (x.val.1 +
        x.val.2))
    (Or.inr (Or.inl h0))

private lemma boardDiag_inter_aux {c : ℤ} {x : B} (hx : x.val.1 - x.val.2 ≠ c) :
    (boardDiag B c ∩ (queenGraph B).closedNeighborSet x).Finite ∧
      (boardDiag B c ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 :=
  have h0 : boardDiag B c ∩ boardDiag B (x.val.1 - x.val.2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ hx (h2.symm.trans h1)
  line_inter_aux (Set.inter_comm .. ▸ subsingleton_col_diag B x.val.1 c)
    (Set.inter_comm .. ▸ subsingleton_row_diag B x.val.2 c) (h0 ▸ Set.subsingleton_empty)
    (subsingleton_diag_antidiag B c (x.val.1 + x.val.2)) (Or.inr (Or.inr (Or.inl h0)))

private lemma boardAntidiag_inter_aux {d : ℤ} {x : B} (hx : x.val.1 + x.val.2 ≠ d) :
    (boardAntidiag B d ∩ (queenGraph B).closedNeighborSet x).Finite ∧
      (boardAntidiag B d ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 :=
  have h0 : boardAntidiag B d ∩ boardAntidiag B (x.val.1 + x.val.2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ hx (h2.symm.trans h1)
  line_inter_aux (Set.inter_comm .. ▸ subsingleton_col_antidiag B x.val.1 d)
    (Set.inter_comm .. ▸ subsingleton_row_antidiag B x.val.2 d)
    (Set.inter_comm .. ▸ subsingleton_diag_antidiag B (x.val.1 - x.val.2) d)
    (h0 ▸ Set.subsingleton_empty) (Or.inr (Or.inr (Or.inr h0)))

private lemma inter_union_ncard_le_eight {α : Type*} {L A C : Set α}
    (hA : (L ∩ A).ncard ≤ 4) (hC : (L ∩ C).ncard ≤ 4) : (L ∩ (A ∪ C)).ncard ≤ 8 := by
  rw [Set.inter_union_distrib_left]; exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hA hC)

/-- Any column missing `x` meets `(queenGraph B).closedNeighborSet x` in a finite set. -/
theorem finite_boardCol_inter_closedNeighborSet {a : ℤ} {x : B} (hx : x.val.1 ≠ a) :
    (boardCol B a ∩ (queenGraph B).closedNeighborSet x).Finite := (boardCol_inter_aux hx).1

/-- Any column missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $3$ cells. -/
theorem ncard_boardCol_inter_closedNeighborSet_le_three {a : ℤ} {x : B} (hx : x.val.1 ≠ a) :
    (boardCol B a ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 := (boardCol_inter_aux hx).2

/-- Any column missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $4$ cells. -/
theorem ncard_boardCol_inter_closedNeighborSet_le_four {a : ℤ} {x : B} (hx : x.val.1 ≠ a) :
    (boardCol B a ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 4 :=
  (ncard_boardCol_inter_closedNeighborSet_le_three hx).trans (by omega)

/-- Any column missing `x` and `y` meets $N[x] \cup N[y]$ in at most $8$ cells. -/
theorem ncard_boardCol_inter_closedNeighborSet_union_le_eight {a : ℤ} {x y : B}
    (hx : x.val.1 ≠ a) (hy : y.val.1 ≠ a) :
    (boardCol B a ∩ ((queenGraph B).closedNeighborSet x ∪
      (queenGraph B).closedNeighborSet y)).ncard ≤ 8 :=
  inter_union_ncard_le_eight (ncard_boardCol_inter_closedNeighborSet_le_four hx)
    (ncard_boardCol_inter_closedNeighborSet_le_four hy)

/-- Any row missing `x` meets `(queenGraph B).closedNeighborSet x` in a finite set. -/
theorem finite_boardRow_inter_closedNeighborSet {b : ℤ} {x : B} (hx : x.val.2 ≠ b) :
    (boardRow B b ∩ (queenGraph B).closedNeighborSet x).Finite := (boardRow_inter_aux hx).1

/-- Any row missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $3$ cells. -/
theorem ncard_boardRow_inter_closedNeighborSet_le_three {b : ℤ} {x : B} (hx : x.val.2 ≠ b) :
    (boardRow B b ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 := (boardRow_inter_aux hx).2

/-- Any row missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $4$ cells. -/
theorem ncard_boardRow_inter_closedNeighborSet_le_four {b : ℤ} {x : B} (hx : x.val.2 ≠ b) :
    (boardRow B b ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 4 :=
  (ncard_boardRow_inter_closedNeighborSet_le_three hx).trans (by omega)

/-- Any row missing `x` and `y` meets $N[x] \cup N[y]$ in at most $8$ cells. -/
theorem ncard_boardRow_inter_closedNeighborSet_union_le_eight {b : ℤ} {x y : B}
    (hx : x.val.2 ≠ b) (hy : y.val.2 ≠ b) :
    (boardRow B b ∩ ((queenGraph B).closedNeighborSet x ∪
      (queenGraph B).closedNeighborSet y)).ncard ≤ 8 :=
  inter_union_ncard_le_eight (ncard_boardRow_inter_closedNeighborSet_le_four hx)
    (ncard_boardRow_inter_closedNeighborSet_le_four hy)

/-- Any diagonal missing `x` meets `(queenGraph B).closedNeighborSet x` in a finite set. -/
theorem finite_boardDiag_inter_closedNeighborSet {c : ℤ} {x : B} (hx : x.val.1 - x.val.2 ≠ c) :
    (boardDiag B c ∩ (queenGraph B).closedNeighborSet x).Finite := (boardDiag_inter_aux hx).1

/-- Any diagonal missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $3$ cells. -/
theorem ncard_boardDiag_inter_closedNeighborSet_le_three {c : ℤ} {x : B} (hx : x.val.1 -
    x.val.2 ≠ c) :
    (boardDiag B c ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 := (boardDiag_inter_aux hx).2

/-- Any diagonal missing `x` meets `(queenGraph B).closedNeighborSet x` in at most $4$ cells. -/
theorem ncard_boardDiag_inter_closedNeighborSet_le_four {c : ℤ} {x : B} (hx : x.val.1 -
    x.val.2 ≠ c) :
    (boardDiag B c ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 4 :=
  (ncard_boardDiag_inter_closedNeighborSet_le_three hx).trans (by omega)

/-- Any diagonal missing `x` and `y` meets $N[x] \cup N[y]$ in at most $8$ cells. -/
theorem ncard_boardDiag_inter_closedNeighborSet_union_le_eight {c : ℤ} {x y : B}
    (hx : x.val.1 - x.val.2 ≠ c) (hy : y.val.1 - y.val.2 ≠ c) :
    (boardDiag B c ∩ ((queenGraph B).closedNeighborSet x ∪
      (queenGraph B).closedNeighborSet y)).ncard ≤ 8 :=
  inter_union_ncard_le_eight (ncard_boardDiag_inter_closedNeighborSet_le_four hx)
    (ncard_boardDiag_inter_closedNeighborSet_le_four hy)

/-- Any antidiagonal missing `x` meets `(queenGraph B).closedNeighborSet x` in a finite set. -/
theorem finite_boardAntidiag_inter_closedNeighborSet {d : ℤ} {x : B} (hx : x.val.1 + x.val.2 ≠ d) :
    (boardAntidiag B d ∩ (queenGraph B).closedNeighborSet x).Finite :=
  (boardAntidiag_inter_aux hx).1

/-- Any antidiagonal missing `x` meets $N[x]$ in at most $3$ cells. -/
theorem ncard_boardAntidiag_inter_closedNeighborSet_le_three {d : ℤ} {x : B}
    (hx : x.val.1 +
        x.val.2 ≠ d) : (boardAntidiag B d ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 3 :=
  (boardAntidiag_inter_aux hx).2

/-- Any antidiagonal missing `x` meets $N[x]$ in at most $4$ cells. -/
theorem ncard_boardAntidiag_inter_closedNeighborSet_le_four {d : ℤ} {x : B}
    (hx : x.val.1 +
        x.val.2 ≠ d) : (boardAntidiag B d ∩ (queenGraph B).closedNeighborSet x).ncard ≤ 4 :=
  (ncard_boardAntidiag_inter_closedNeighborSet_le_three hx).trans (by omega)

/-- Any antidiagonal missing `x` and `y` meets $N[x] \cup N[y]$ in at most $8$ cells. -/
theorem ncard_boardAntidiag_inter_closedNeighborSet_union_le_eight {d : ℤ} {x y : B}
    (hx : x.val.1 + x.val.2 ≠ d) (hy : y.val.1 + y.val.2 ≠ d) :
    (boardAntidiag B d ∩ ((queenGraph B).closedNeighborSet x ∪
      (queenGraph B).closedNeighborSet y)).ncard ≤ 8 :=
  inter_union_ncard_le_eight (ncard_boardAntidiag_inter_closedNeighborSet_le_four hx)
    (ncard_boardAntidiag_inter_closedNeighborSet_le_four hy)

end ClosedNeighborInter

private lemma infinite_of_nat_coords {B : Set (ℤ × ℤ)} {L : Set B} (f : ℕ → ℤ × ℤ)
    (hB : ∀ k, f k ∈ B) (hL : ∀ k, (⟨f k, hB k⟩ : B) ∈ L) (hinj : Function.Injective f) :
    L.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k ↦ (⟨f k, hB k⟩ : B))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h)) hL

/-- Every column $x = a$ with $a \ge 1$ on `quarterPlaneBoard` is infinite. -/
theorem infinite_boardCol_quarterPlaneBoard {a : ℤ} (ha : 1 ≤ a) :
    (boardCol quarterPlaneBoard a).Infinite :=
  infinite_of_nat_coords (fun k ↦ (a, (k : ℤ) + 1))
    (fun _ ↦ by rw [mem_quarterPlaneBoard_iff]; omega) (fun _ ↦ rfl)
    fun _ _ h ↦ by have := congrArg Prod.snd h; dsimp at this; omega

/-- Every row $y = b$ with $b \ge 1$ on `quarterPlaneBoard` is infinite. -/
theorem infinite_boardRow_quarterPlaneBoard {b : ℤ} (hb : 1 ≤ b) :
    (boardRow quarterPlaneBoard b).Infinite :=
  infinite_of_nat_coords (fun k ↦ ((k : ℤ) + 1, b))
    (fun _ ↦ by rw [mem_quarterPlaneBoard_iff]; omega) (fun _ ↦ rfl)
    fun _ _ h ↦ by have := congrArg Prod.fst h; dsimp at this; omega

/-- Every diagonal $x - y = c$ on `quarterPlaneBoard` is infinite. -/
theorem infinite_boardDiag_quarterPlaneBoard (c : ℤ) :
    (boardDiag quarterPlaneBoard c).Infinite :=
  infinite_of_nat_coords (fun k ↦ (max 1 (1 - c) + k + c, max 1 (1 - c) + k))
    (fun _ ↦ by rw [mem_quarterPlaneBoard_iff]; omega)
    (fun _ ↦ by rw [mem_boardDiag_iff]; dsimp; omega)
    fun _ _ h ↦ by have := congrArg Prod.snd h; dsimp at this; omega

/-- Every antidiagonal $x + y = d$ on `quarterPlaneBoard` is finite. -/
theorem finite_boardAntidiag_quarterPlaneBoard (d : ℤ) :
    (boardAntidiag quarterPlaneBoard d).Finite := by
  have hsub : Subtype.val '' boardAntidiag quarterPlaneBoard d ⊆
      Set.Icc (1 : ℤ) (d - 1) ×ˢ Set.Icc (1 : ℤ) (d - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    have := mem_quarterPlaneBoard_iff.mp u.property; have := mem_boardAntidiag_iff.mp hu
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (((Set.finite_Icc (1 : ℤ) (d - 1)).prod (Set.finite_Icc (1 : ℤ) (d - 1))).subset
    hsub).of_finite_image Subtype.val_injective.injOn

/-- Every column on `wholePlaneBoard` is infinite. -/
theorem infinite_boardCol_wholePlaneBoard (a : ℤ) : (boardCol wholePlaneBoard a).Infinite :=
  infinite_of_nat_coords (fun k ↦ (a, (k : ℤ))) (fun _ ↦ mem_wholePlaneBoard_iff.mpr trivial)
    (fun _ ↦ rfl) fun _ _ h ↦ by have := congrArg Prod.snd h; dsimp at this; omega

/-- Every row on `wholePlaneBoard` is infinite. -/
theorem infinite_boardRow_wholePlaneBoard (b : ℤ) : (boardRow wholePlaneBoard b).Infinite :=
  infinite_of_nat_coords (fun k ↦ ((k : ℤ), b)) (fun _ ↦ mem_wholePlaneBoard_iff.mpr trivial)
    (fun _ ↦ rfl) fun _ _ h ↦ by have := congrArg Prod.fst h; dsimp at this; omega

/-- Every diagonal on `wholePlaneBoard` is infinite. -/
theorem infinite_boardDiag_wholePlaneBoard (c : ℤ) : (boardDiag wholePlaneBoard c).Infinite :=
  infinite_of_nat_coords (fun k ↦ ((k : ℤ) + c, (k : ℤ)))
    (fun _ ↦ mem_wholePlaneBoard_iff.mpr trivial)
    (fun _ ↦ by rw [mem_boardDiag_iff]; dsimp; omega)
    fun _ _ h ↦ by have := congrArg Prod.snd h; dsimp at this; omega

/-- Every antidiagonal on `wholePlaneBoard` is infinite. -/
theorem infinite_boardAntidiag_wholePlaneBoard (d : ℤ) :
    (boardAntidiag wholePlaneBoard d).Infinite :=
  infinite_of_nat_coords (fun k ↦ ((k : ℤ), d - (k : ℤ)))
    (fun _ ↦ mem_wholePlaneBoard_iff.mpr trivial)
    (fun _ ↦ by rw [mem_boardAntidiag_iff]; dsimp; omega)
    fun _ _ h ↦ by have := congrArg Prod.fst h; dsimp at this; omega

end LineIntersections

/-! ### 5. King Graph 3-Spaced Grid Lower Bound -/

section KingSpacedGrid

/-- The $3$-spaced grid $\{(x, y) \in \{1, \ldots, n\}^2 : x \equiv y \equiv 1 \pmod 3\}$ on
`squareBoard n`. -/
def kingSpacedGrid (n : ℕ) : Set (squareBoard n) := {v | v.val.1 % 3 = 1 ∧ v.val.2 % 3 = 1}

lemma kingSpacedGrid_def (n : ℕ) :
    kingSpacedGrid n = {v : squareBoard n | v.val.1 % 3 = 1 ∧ v.val.2 % 3 = 1} := rfl

@[simp, grind =] lemma mem_kingSpacedGrid_iff {n : ℕ} {v : squareBoard n} :
    v ∈ kingSpacedGrid n ↔ v.val.1 % 3 = 1 ∧ v.val.2 % 3 = 1 := Iff.rfl

/-- The $3$-spaced grid is an independent set of `kingGraph (squareBoard n)`. -/
theorem isIndepSet_kingSpacedGrid (n : ℕ) :
    (kingGraph (squareBoard n)).IsIndepSet (kingSpacedGrid n) := by
  intro u hu v hv huv hadj
  rw [kingGraph_adj, kingAdj_def] at hadj
  have h1 := hadj.2.1; have h2 := hadj.2.2; rw [abs_le] at h1 h2
  have := hu.1; have := hu.2; have := hv.1; have := hv.2
  exact huv (Subtype.ext (Prod.ext (by omega) (by omega)))

/-- Every vertex of `squareBoard n` has at most one King-neighbor in `kingSpacedGrid n`. -/
theorem subsingleton_neighborSet_kingGraph_inter_kingSpacedGrid (n : ℕ) (v : squareBoard n) :
    ((kingGraph (squareBoard n)).neighborSet v ∩ kingSpacedGrid n).Subsingleton := by
  intro u hu w hw
  have hadju := (kingGraph_adj.trans (kingAdj_def _ _)).mp hu.1
  have hadjw := (kingGraph_adj.trans (kingAdj_def _ _)).mp hw.1
  have hu1 := hadju.2.1; have hu2 := hadju.2.2; have hw1 := hadjw.2.1; have hw2 := hadjw.2.2
  rw [abs_le] at hu1 hu2 hw1 hw2
  have := hu.2.1; have := hu.2.2; have := hw.2.1; have := hw.2.2
  exact Subtype.ext (Prod.ext (by omega) (by omega))

/-- The $3$-spaced grid is an odd independent set of `kingGraph (squareBoard n)`. -/
theorem isOddIndepSet_kingSpacedGrid (n : ℕ) :
    (kingGraph (squareBoard n)).IsOddIndepSet (kingSpacedGrid n) :=
  (isIndepSet_kingSpacedGrid n).isOddIndepSet_of_subsingleton_neighborSet_inter fun v _ ↦
    subsingleton_neighborSet_kingGraph_inter_kingSpacedGrid n v

/-- Cardinality of the $3$-spaced grid: `|(kingSpacedGrid n)| = ((n + 2) / 3) ^ 2`. -/
theorem ncard_kingSpacedGrid (n : ℕ) : (kingSpacedGrid n).ncard = ((n + 2) / 3) ^ 2 := by
  let k : ℕ := (n + 2) / 3
  let f : Fin k × Fin k → squareBoard n := fun p ↦
    ⟨(3 * (p.1 : ℤ) + 1, 3 * (p.2 : ℤ) + 1), by
      rw [mem_squareBoard_iff]; have := p.1.isLt; have := p.2.isLt; omega⟩
  have hfinj : Function.Injective f := fun p q hpq ↦ by
    have h1 := congrArg (fun u : squareBoard n ↦ u.val.1) hpq
    have h2 := congrArg (fun u : squareBoard n ↦ u.val.2) hpq
    dsimp [f] at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hrange : Set.range f = kingSpacedGrid n := Set.ext fun v ↦
    ⟨fun ⟨_, hp⟩ ↦ hp ▸ by rw [mem_kingSpacedGrid_iff]; dsimp [f]; omega, fun hv ↦ by
      rw [mem_kingSpacedGrid_iff] at hv; have hvb := mem_squareBoard_iff.mp v.property
      exact ⟨(⟨((v.val.1 - 1) / 3).toNat, by omega⟩, ⟨((v.val.2 - 1) / 3).toNat, by omega⟩),
        Subtype.ext (Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega))⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Quadratic lower bound on the odd independence number of the $n \times n$ King graph:
$\lfloor (n + 2) / 3 \rfloor^2 \le \alpha_{\mathrm{od}}(\mathcal{K}_n)$. -/
theorem oddIndepNumber_kingGraph_squareBoard_ge (n : ℕ) :
    ((n + 2) / 3) ^ 2 ≤ (kingGraph (squareBoard n)).oddIndepNumber :=
  ncard_kingSpacedGrid n ▸ (isOddIndepSet_kingSpacedGrid n).ncard_le_oddIndepNumber

end KingSpacedGrid

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete degree witnesses on `squareBoard 3`: center $(2, 2)$ has degree $8$ and corner
$(1, 1)$ has degree $6$. -/
theorem queenGraph_squareBoard_three_degree_witness :
    (queenGraph (squareBoard 3)).degree ⟨(2, 2), by rw [mem_squareBoard_iff]; omega⟩ = 8 ∧
      (queenGraph (squareBoard 3)).degree ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ = 6 := by
  have h1 := degree_queenGraph_squareBoard_int (n := 3) (by omega)
    ⟨(2, 2), by rw [mem_squareBoard_iff]; omega⟩
  have h2 := degree_queenGraph_squareBoard_int (n := 3) (by omega)
    ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
  norm_num at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Sharp claw-freeness separation witness: `queenGraph (squareBoard 3)` is claw-free whereas
`queenGraph (squareBoard 4)` is not. -/
theorem queenGraph_squareBoard_clawFree_separation_witness :
    (queenGraph (squareBoard 3)).IsClawFree ∧ ¬ (queenGraph (squareBoard 4)).IsClawFree :=
  ⟨isClawFree_queenGraph_squareBoard_of_le_three (by omega),
    not_isClawFree_queenGraph_squareBoard (by omega)⟩

/-- Concrete King odd-independent-set witness on `squareBoard 4`: `kingSpacedGrid 4` is a
$4$-element odd independent set, giving $4 \le \alpha_{\mathrm{od}}(\mathcal{K}_4)$. -/
theorem kingGraph_squareBoard_four_oddIndep_witness :
    (kingGraph (squareBoard 4)).IsOddIndepSet (kingSpacedGrid 4) ∧
      (kingSpacedGrid 4).ncard = 4 ∧ 4 ≤ (kingGraph (squareBoard 4)).oddIndepNumber :=
  ⟨isOddIndepSet_kingSpacedGrid 4, by simpa using ncard_kingSpacedGrid 4,
    by simpa using oddIndepNumber_kingGraph_squareBoard_ge 4⟩

end Witnesses

end Combinatorics.Chessboard
