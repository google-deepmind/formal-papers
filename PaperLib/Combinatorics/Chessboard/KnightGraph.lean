module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Chessboard.PrinceGraph
public import PaperLib.Combinatorics.WordRepresentable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.WordRepresentable.Comparability
import Mathlib.Algebra.Order.Group.Abs

/-!
# Word-Representability and Symmetries of Knight Graphs

This module extends the canonical Knight adjacency relation `Combinatorics.Chessboard.knightAdj`
and Knight simple graph `Combinatorics.Chessboard.knightGraph` (defined in
`PaperLib.Combinatorics.Chessboard.PrinceGraph`) on arbitrary chessboard subsets
$B \subseteq \mathbb{Z} \times \mathbb{Z}$. It establishes translation, transposition, and central
inversion invariance of Knight adjacency, edge-disjointness from the Queen graph, the explicit
checkerboard bipartition `IsBipartiteWith`, permutation- and word-representability for every finite
Knight graph (in particular on rectangular and square chessboards), bundled graph isomorphisms
(`≃g`) realizing planar symmetries, and concrete adjacency and isolation witnesses on the
$3 \times 3$ rectangular board.

## Main declarations

- **Adjacency invariance and edge-disjointness**:
  `Combinatorics.Chessboard.knightAdj_ne`, `Combinatorics.Chessboard.knightAdj_vadd`,
  `Combinatorics.Chessboard.knightAdj_swap`, `Combinatorics.Chessboard.knightAdj_neg`, and
  `Combinatorics.Chessboard.disjoint_knightGraph_queenGraph`.
- **Bipartiteness and word-representability**:
  `Combinatorics.Chessboard.knightGraph_isBipartiteWith`,
  `Combinatorics.Chessboard.knightGraph_isBipartite`,
  `Combinatorics.Chessboard.knightGraph_isPermRepresentable_of_finite`,
  `Combinatorics.Chessboard.knightGraph_isWordRepresentable_of_finite`,
  `Combinatorics.Chessboard.knightGraph_rectBoard_isWordRepresentable`, and
  `Combinatorics.Chessboard.knightGraph_squareBoard_isWordRepresentable`.
- **Canonical bundled symmetries (`≃g`)**:
  `Combinatorics.Chessboard.knightGraphTranslateIso`,
  `Combinatorics.Chessboard.knightGraphSwapIso`,
  `Combinatorics.Chessboard.knightGraphNegIso`, and
  `Combinatorics.Chessboard.knightGraphRectBoardSwapIso`.
- **Non-vacuity and isolation witnesses**:
  `Combinatorics.Chessboard.knightGraph_rectBoard_three_adj_witness` and
  `Combinatorics.Chessboard.knightGraph_rectBoard_three_center_isolated`.

## References

* Sergey Kitaev, Artem Pyatkin, *On the representation number of chessboard graphs*,
  arXiv:2609.22311 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Chessboard

open scoped Pointwise

/-! ### Adjacency invariance and edge-disjointness -/

section KnightAdjacency

/-- Knight-adjacent cells are distinct. -/
lemma knightAdj_ne {u v : ℤ × ℤ} (h : knightAdj u v) : u ≠ v := by
  rintro rfl
  exact knightAdj_irrefl u h

/-- Knight adjacency is invariant under translation. -/
lemma knightAdj_vadd (a b : ℤ) (u v : ℤ × ℤ) :
    knightAdj ((a, b) +ᵥ u) ((a, b) +ᵥ v) ↔ knightAdj u v := by
  rw [knightAdj_iff, knightAdj_iff]
  have h1 : ((a, b) +ᵥ u).1 - ((a, b) +ᵥ v).1 = u.1 - v.1 := by
    simp only [vadd_eq_add, Prod.fst_add]
    omega
  have h2 : ((a, b) +ᵥ u).2 - ((a, b) +ᵥ v).2 = u.2 - v.2 := by
    simp only [vadd_eq_add, Prod.snd_add]
    omega
  rw [h1, h2]

/-- Knight adjacency is invariant under coordinate transposition. -/
lemma knightAdj_swap (u v : ℤ × ℤ) :
    knightAdj (Prod.swap u) (Prod.swap v) ↔ knightAdj u v := by
  rw [knightAdj_iff, knightAdj_iff]
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩

/-- Knight adjacency is invariant under central inversion. -/
lemma knightAdj_neg (u v : ℤ × ℤ) : knightAdj (-u) (-v) ↔ knightAdj u v := by
  rw [knightAdj_iff, knightAdj_iff]
  have h1 : |(-u).1 - (-v).1| = |u.1 - v.1| := by
    simp only [Prod.fst_neg]
    rw [show -u.1 - -v.1 = -(u.1 - v.1) by omega, abs_neg]
  have h2 : |(-u).2 - (-v).2| = |u.2 - v.2| := by
    simp only [Prod.snd_neg]
    rw [show -u.2 - -v.2 = -(u.2 - v.2) by omega, abs_neg]
  rw [h1, h2]

private lemma not_queenAdj_of_knightAdj {u v : ℤ × ℤ} (hk : knightAdj u v) : ¬ queenAdj u v := by
  rw [knightAdj_iff] at hk
  rw [queenAdj_iff_abs]
  rintro ⟨_, h1 | h2 | h3⟩
  · rcases hk with ⟨hx, _⟩ | ⟨hx, _⟩ <;> simp [h1] at hx
  · rcases hk with ⟨_, hy⟩ | ⟨_, hy⟩ <;> simp [h2] at hy
  · rcases hk with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

/-- No edge of the Knight graph is an edge of the Queen graph on the same board. -/
theorem disjoint_knightGraph_queenGraph (B : Set (ℤ × ℤ)) :
    Disjoint (knightGraph B) (queenGraph B) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, knightGraph_adj, queenGraph_adj, SimpleGraph.bot_adj, iff_false,
    not_and]
  exact not_queenAdj_of_knightAdj

end KnightAdjacency

/-! ### Checkerboard bipartition and word-representability -/

section BipartitenessAndWordRepresentability

private lemma knightAdj_parity_cases {u v : ℤ × ℤ} (h : knightAdj u v) :
    ((u.1 + u.2) % 2 = 0 ∧ (v.1 + v.2) % 2 = 1) ∨
      ((u.1 + u.2) % 2 = 1 ∧ (v.1 + v.2) % 2 = 0) := by
  rw [knightAdj_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h1
    rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at h2
    omega
  · rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at h1
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h2
    omega

/-- Every Knight graph is bipartite with respect to the checkerboard parity coloring
$(x + y) \bmod 2 \in \{0, 1\}$. -/
theorem knightGraph_isBipartiteWith (B : Set (ℤ × ℤ)) :
    (knightGraph B).IsBipartiteWith
      {u : B | (u.val.1 + u.val.2) % 2 = 0} {u : B | (u.val.1 + u.val.2) % 2 = 1} where
  disjoint := Set.disjoint_left.mpr fun _ (h0 : _ = 0) (h1 : _ = 1) ↦ by omega
  mem_of_adj := fun _ _ huv ↦ knightAdj_parity_cases (knightGraph_adj.mp huv)

/-- Every Knight graph on any board $B \subseteq \mathbb{Z} \times \mathbb{Z}$ is bipartite. -/
theorem knightGraph_isBipartite (B : Set (ℤ × ℤ)) : (knightGraph B).IsBipartite :=
  isBipartite_knightGraph B

/-- Every finite Knight graph is permutation-representable. -/
theorem knightGraph_isPermRepresentable_of_finite (B : Set (ℤ × ℤ)) [Finite B] :
    (knightGraph B).IsPermRepresentable :=
  (knightGraph_isBipartite B).isPermRepresentable

/-- Every finite Knight graph is word-representable. -/
theorem knightGraph_isWordRepresentable_of_finite (B : Set (ℤ × ℤ)) [Finite B] :
    (knightGraph B).IsWordRepresentable :=
  (knightGraph_isPermRepresentable_of_finite B).isWordRepresentable

/-- Every Knight graph on a finite $m \times n$ rectangular chessboard is word-representable. -/
theorem knightGraph_rectBoard_isWordRepresentable (m n : ℕ) :
    (knightGraph (rectBoard m n)).IsWordRepresentable :=
  knightGraph_isWordRepresentable_of_finite (rectBoard m n)

/-- Every Knight graph on a finite $n \times n$ square chessboard is word-representable. -/
theorem knightGraph_squareBoard_isWordRepresentable (n : ℕ) :
    (knightGraph (squareBoard n)).IsWordRepresentable :=
  knightGraph_isWordRepresentable_of_finite (squareBoard n)

end BipartitenessAndWordRepresentability

/-! ### Canonical bundled symmetries -/

section GraphIsomorphisms

/-- Translation by $(a, b) \in \mathbb{Z} \times \mathbb{Z}$ induces a canonical graph isomorphism
`knightGraph B ≃g knightGraph ((a, b) +ᵥ B)`. -/
def knightGraphTranslateIso (B : Set (ℤ × ℤ)) (a b : ℤ) :
    knightGraph B ≃g knightGraph ((a, b) +ᵥ B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨(a, b) +ᵥ w.val, Set.vadd_mem_vadd_set w.property⟩
      invFun := fun z ↦
        ⟨(z.val.1 - a, z.val.2 - b), by
          obtain ⟨w, hw, hzw⟩ := Set.mem_vadd_set.mp z.property
          have h1 := congr_arg Prod.fst hzw
          have h2 := congr_arg Prod.snd hzw
          dsimp [vadd_eq_add] at h1 h2
          convert hw using 1
          ext <;> omega⟩
      left_inv := fun w ↦ by ext <;> dsimp [vadd_eq_add] <;> omega
      right_inv := fun z ↦ by ext <;> dsimp [vadd_eq_add] <;> omega }
  map_rel_iff' {w₁ w₂} := by
    simp only [knightGraph_adj, Equiv.coe_fn_mk, knightAdj_vadd]

@[simp, grind =] lemma knightGraphTranslateIso_apply (B : Set (ℤ × ℤ)) (a b : ℤ) (w : B) :
    (knightGraphTranslateIso B a b w : ℤ × ℤ) = (a + w.val.1, b + w.val.2) := by
  exact Eq.symm rfl

@[simp, grind =] lemma knightGraphTranslateIso_symm_apply (B : Set (ℤ × ℤ)) (a b : ℤ)
    (z : ↑((a, b) +ᵥ B)) :
    ((knightGraphTranslateIso B a b).symm z : ℤ × ℤ) = (z.val.1 - a, z.val.2 - b) := by
  exact Eq.symm rfl

/-- Coordinate transposition `Prod.swap` induces a canonical graph isomorphism
`knightGraph B ≃g knightGraph (Prod.swap '' B)`. -/
def knightGraphSwapIso (B : Set (ℤ × ℤ)) :
    knightGraph B ≃g knightGraph (Prod.swap '' B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨Prod.swap w.val, Set.mem_image_of_mem Prod.swap w.property⟩
      invFun := fun z ↦
        ⟨Prod.swap z.val, by obtain ⟨w, hw, hzw⟩ := z.property; rwa [← hzw, Prod.swap_swap]⟩
      left_inv := fun w ↦ Subtype.ext (Prod.swap_swap w.val)
      right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val) }
  map_rel_iff' {w₁ w₂} := by
    simp only [knightGraph_adj, Equiv.coe_fn_mk, knightAdj_swap]

@[simp, grind =] lemma knightGraphSwapIso_apply (B : Set (ℤ × ℤ)) (w : B) :
    (knightGraphSwapIso B w : ℤ × ℤ) = Prod.swap w.val := by
  exact Eq.symm rfl

@[simp, grind =] lemma knightGraphSwapIso_symm_apply (B : Set (ℤ × ℤ)) (z : ↑(Prod.swap '' B)) :
    ((knightGraphSwapIso B).symm z : ℤ × ℤ) = Prod.swap z.val := by
  exact Eq.symm rfl

/-- Central inversion `-` induces a canonical graph isomorphism
`knightGraph B ≃g knightGraph (-B)`. -/
def knightGraphNegIso (B : Set (ℤ × ℤ)) :
    knightGraph B ≃g knightGraph (-B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨-w.val, Set.neg_mem_neg.mpr w.property⟩
      invFun := fun z ↦ ⟨-z.val, Set.mem_neg.mp z.property⟩
      left_inv := fun w ↦ Subtype.ext (neg_neg w.val)
      right_inv := fun z ↦ Subtype.ext (neg_neg z.val) }
  map_rel_iff' {w₁ w₂} := by
    simp only [knightGraph_adj, Equiv.coe_fn_mk, knightAdj_neg]

@[simp, grind =] lemma knightGraphNegIso_apply (B : Set (ℤ × ℤ)) (w : B) :
    (knightGraphNegIso B w : ℤ × ℤ) = -w.val := by
  exact Eq.symm rfl

@[simp, grind =] lemma knightGraphNegIso_symm_apply (B : Set (ℤ × ℤ)) (z : ↑(-B)) :
    ((knightGraphNegIso B).symm z : ℤ × ℤ) = -z.val := by
  exact Eq.symm rfl

/-- Coordinate transposition induces a canonical graph isomorphism between the Knight graphs on
`rectBoard m n` and `rectBoard n m`. -/
def knightGraphRectBoardSwapIso (m n : ℕ) :
    knightGraph (rectBoard m n) ≃g knightGraph (rectBoard n m) where
  toEquiv :=
    { toFun := fun w ↦
        ⟨Prod.swap w.val, by
          have hw := mem_rectBoard_iff.mp w.property
          rw [mem_rectBoard_iff]
          exact ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩⟩
      invFun := fun z ↦
        ⟨Prod.swap z.val, by
          have hz := mem_rectBoard_iff.mp z.property
          rw [mem_rectBoard_iff]
          exact ⟨hz.2.2.1, hz.2.2.2, hz.1, hz.2.1⟩⟩
      left_inv := fun w ↦ Subtype.ext (Prod.swap_swap w.val)
      right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val) }
  map_rel_iff' {w₁ w₂} := by
    simp only [knightGraph_adj, Equiv.coe_fn_mk, knightAdj_swap]

@[simp, grind =] lemma knightGraphRectBoardSwapIso_apply (m n : ℕ) (w : rectBoard m n) :
    (knightGraphRectBoardSwapIso m n w : ℤ × ℤ) = Prod.swap w.val := by
  exact Eq.symm rfl

@[simp, grind =] lemma knightGraphRectBoardSwapIso_symm_apply (m n : ℕ) (z : rectBoard n m) :
    ((knightGraphRectBoardSwapIso m n).symm z : ℤ × ℤ) = Prod.swap z.val := by
  exact Eq.symm rfl

end GraphIsomorphisms

/-! ### Non-vacuity and isolation witnesses -/

section Witnesses

/-- Concrete adjacency and non-adjacency witness on `knightGraph (rectBoard 3 3)`: `(1, 1)` is
adjacent to `(2, 3)` and not adjacent to `(1, 2)`. -/
theorem knightGraph_rectBoard_three_adj_witness :
    (knightGraph (rectBoard 3 3)).Adj
        ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
        ⟨(2, 3), by rw [mem_rectBoard_iff]; omega⟩ ∧
      ¬ (knightGraph (rectBoard 3 3)).Adj
        ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
        ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩ := by
  rw [knightGraph_adj, knightGraph_adj, knightAdj_iff, knightAdj_iff]
  decide

/-- The center square `(2, 2)` is an isolated vertex in `knightGraph (rectBoard 3 3)`. -/
theorem knightGraph_rectBoard_three_center_isolated :
    ∀ v : rectBoard 3 3,
      ¬ (knightGraph (rectBoard 3 3)).Adj
        ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩ v := by
  intro v hv
  have hvmem := mem_rectBoard_iff.mp v.property
  rw [knightGraph_adj, knightAdj_iff] at hv
  dsimp only at hv
  rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at h2
    omega
  · rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at h1
    omega

end Witnesses

end Combinatorics.Chessboard
