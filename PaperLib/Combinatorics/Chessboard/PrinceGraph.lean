module

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Algebra.Order.Group.Abs

/-!
# Leaper, Knight, Generalized Knight, and $k$-Prince Chessboard Graphs

Adjacency relations and simple graphs on $B \subseteq \mathbb{Z} \times \mathbb{Z}$ for
$(a, b)$-leapers, knights, generalized $k$-knights, and $k$-princes (Manhattan distance $k$),
with inclusion hierarchies, bridges to `Combinatorics.Grid.rectGridGraph`, `rookGraph`, and
`kingGraph`, board symmetries (`≃g`), odd-step bipartiteness, and even-step parity obstructions
to connectedness and Hamiltonicity. Proved under standard Lean axioms.

## Main declarations

- **Adjacencies & graphs**: `leaperAdj`, `knightAdj`, `genKnightAdj`, `princeAdj`, `leaperGraph`,
  `knightGraph`, `genKnightGraph`, `princeGraph` (with `_def`, `princeAdj_iff_of_pos`, `_adj`,
  `DecidableRel`, `_irrefl`, `_symm`, `_comm`).
- **Inclusions, bridges & symmetries**: `leaperAdj_implies_princeAdj`,
  `leaperGraph_le_princeGraph`, `knightGraph_eq_genKnightGraph_three`,
  `knightGraph_le_princeGraph_three`, `genKnightGraph_le_princeGraph`,
  `princeGraph_one_eq_genKnightGraph_one`, `princeGraph_one_eq_rookGraph_inf_kingGraph`,
  `princeGraphOneIsoRectGrid`, `princeGraphTranslateIso`, `princeGraphSwapIso`,
  `princeGraphNegIso`, `leaperGraphTranslateIso`, `leaperGraphSwapIso`, `leaperGraphNegIso`.
- **Bipartiteness & parity**: `boardParity`, `princeGraphColoring`,
  `isBipartite_princeGraph_of_odd`, `isBipartiteWith_princeGraph_of_odd`,
  `isBipartite_leaperGraph_of_odd`, `isBipartite_knightGraph`,
  `isBipartite_genKnightGraph_of_odd`, `parity_eq_of_princeAdj_even`,
  `parity_eq_of_walk_princeGraph_even`, `parity_eq_of_reachable_princeGraph_even`,
  `not_connected_princeGraph_of_even`, `not_isHamiltonian_princeGraph_of_even`,
  `isHamiltonian_princeGraph_rectBoard_iff_of_even`.

## References

* Lorenzo Mella, *A solution to the 7-prince's tour problem*, arXiv:2307.16868 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Chessboard

open scoped Pointwise

/-! ### Leaper, knight, generalized knight, and $k$-prince adjacencies and graphs -/

section AdjacenciesAndGraphs

/-- An $(a, b)$-leaper move on $\mathbb{Z}^2$: two distinct cells whose coordinate differences
have absolute values $\{a, b\}$. -/
def leaperAdj (a b : ℕ) (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ ((|u.1 - v.1| = (a : ℤ) ∧ |u.2 - v.2| = (b : ℤ)) ∨
    (|u.1 - v.1| = (b : ℤ) ∧ |u.2 - v.2| = (a : ℤ)))

/-- Standard knight adjacency on $\mathbb{Z}^2$, namely $(1, 2)$-leaper adjacency. -/
def knightAdj (u v : ℤ × ℤ) : Prop := leaperAdj 1 2 u v

/-- Generalized $k$-knight adjacency on $\mathbb{Z}^2$: $k \ge 1$ and $(1, k - 1)$-leaper move.
-/
def genKnightAdj (k : ℕ) (u v : ℤ × ℤ) : Prop := 1 ≤ k ∧ leaperAdj 1 (k - 1) u v

/-- $k$-prince adjacency on $\mathbb{Z}^2$: distinct cells at Manhattan distance $k$. -/
def princeAdj (k : ℕ) (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ |u.1 - v.1| + |u.2 - v.2| = (k : ℤ)

lemma leaperAdj_def (a b : ℕ) (u v : ℤ × ℤ) :
    leaperAdj a b u v ↔ u ≠ v ∧ ((|u.1 - v.1| = (a : ℤ) ∧ |u.2 - v.2| = (b : ℤ)) ∨
      (|u.1 - v.1| = (b : ℤ) ∧ |u.2 - v.2| = (a : ℤ))) := by rfl

lemma knightAdj_def (u v : ℤ × ℤ) : knightAdj u v ↔ leaperAdj 1 2 u v := by rfl

lemma genKnightAdj_def (k : ℕ) (u v : ℤ × ℤ) :
    genKnightAdj k u v ↔ 1 ≤ k ∧ leaperAdj 1 (k - 1) u v := by rfl

lemma princeAdj_def (k : ℕ) (u v : ℤ × ℤ) :
    princeAdj k u v ↔ u ≠ v ∧ |u.1 - v.1| + |u.2 - v.2| = (k : ℤ) := by rfl

/-- For positive $k$, `princeAdj k u v` reduces to $|u_1 - v_1| + |u_2 - v_2| = k$. -/
lemma princeAdj_iff_of_pos {k : ℕ} (hk : 0 < k) {u v : ℤ × ℤ} :
    princeAdj k u v ↔ |u.1 - v.1| + |u.2 - v.2| = (k : ℤ) := by
  rw [princeAdj_def]; refine ⟨And.right, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq; simp only [sub_self, abs_zero, add_zero] at h; omega

/-- Coordinate-difference characterization of `knightAdj` without `u ≠ v`. -/
lemma knightAdj_iff {u v : ℤ × ℤ} :
    knightAdj u v ↔
      (|u.1 - v.1| = 1 ∧ |u.2 - v.2| = 2) ∨ (|u.1 - v.1| = 2 ∧ |u.2 - v.2| = 1) := by
  rw [knightAdj_def, leaperAdj_def]; refine ⟨And.right, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq; simp at h

@[simp] lemma genKnightAdj_zero (u v : ℤ × ℤ) : ¬ genKnightAdj 0 u v := by
  rw [genKnightAdj_def]; omega

@[simp] lemma princeAdj_zero (u v : ℤ × ℤ) : ¬ princeAdj 0 u v := by
  rw [princeAdj_def]; rintro ⟨hne, h⟩
  have ha := abs_nonneg (u.1 - v.1); have hb := abs_nonneg (u.2 - v.2)
  exact hne (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (by omega)))
    (sub_eq_zero.mp (abs_eq_zero.mp (by omega))))

lemma leaperAdj_swap_step {a b : ℕ} {u v : ℤ × ℤ} : leaperAdj a b u v ↔ leaperAdj b a u v := by
  rw [leaperAdj_def, leaperAdj_def, or_comm]

lemma genKnightAdj_three_iff {u v : ℤ × ℤ} : genKnightAdj 3 u v ↔ knightAdj u v := by
  rw [genKnightAdj_def, knightAdj_def]; simp

/-- Unit Manhattan distance ($1$-prince) in coordinate form. -/
lemma princeAdj_one_iff {u v : ℤ × ℤ} :
    princeAdj 1 u v ↔ (|u.1 - v.1| = 1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ |u.2 - v.2| = 1) := by
  rw [princeAdj_iff_of_pos Nat.one_pos]
  have ha := abs_nonneg (u.1 - v.1); have hb := abs_nonneg (u.2 - v.2)
  constructor
  · intro h
    rcases (by omega : (|u.1 - v.1| = 1 ∧ |u.2 - v.2| = 0) ∨
        (|u.1 - v.1| = 0 ∧ |u.2 - v.2| = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, sub_eq_zero.mp (abs_eq_zero.mp h2)⟩
    · exact Or.inr ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]

lemma princeAdj_one_iff_genKnightAdj_one {u v : ℤ × ℤ} :
    princeAdj 1 u v ↔ genKnightAdj 1 u v := by
  rw [princeAdj_one_iff, genKnightAdj_def, leaperAdj_def]
  simp only [le_refl, Nat.sub_self, Nat.cast_one, Nat.cast_zero, abs_eq_zero, sub_eq_zero,
    true_and]
  refine ⟨fun h ↦ ⟨fun heq ↦ ?_, h⟩, And.right⟩; subst heq; simp at h

/-- Decidability of `Combinatorics.Chessboard.leaperAdj`. -/
instance instDecidableRelLeaperAdj (a b : ℕ) : DecidableRel (leaperAdj a b) :=
  fun u v ↦ decidable_of_iff _ (leaperAdj_def a b u v).symm

/-- Decidability of `Combinatorics.Chessboard.knightAdj`. -/
instance instDecidableRelKnightAdj : DecidableRel knightAdj :=
  fun u v ↦ decidable_of_iff _ (knightAdj_def u v).symm

/-- Decidability of `Combinatorics.Chessboard.genKnightAdj`. -/
instance instDecidableRelGenKnightAdj (k : ℕ) : DecidableRel (genKnightAdj k) :=
  fun u v ↦ decidable_of_iff _ (genKnightAdj_def k u v).symm

/-- Decidability of `Combinatorics.Chessboard.princeAdj`. -/
instance instDecidableRelPrinceAdj (k : ℕ) : DecidableRel (princeAdj k) :=
  fun u v ↦ decidable_of_iff _ (princeAdj_def k u v).symm

@[simp] lemma leaperAdj_irrefl (a b : ℕ) (u : ℤ × ℤ) : ¬ leaperAdj a b u u := by
  rw [leaperAdj_def]; exact fun h ↦ h.1 rfl

@[simp] lemma knightAdj_irrefl (u : ℤ × ℤ) : ¬ knightAdj u u := by
  rw [knightAdj_def]; exact leaperAdj_irrefl 1 2 u

@[simp] lemma genKnightAdj_irrefl (k : ℕ) (u : ℤ × ℤ) : ¬ genKnightAdj k u u := by
  rw [genKnightAdj_def]; exact fun h ↦ leaperAdj_irrefl 1 (k - 1) u h.2

@[simp] lemma princeAdj_irrefl (k : ℕ) (u : ℤ × ℤ) : ¬ princeAdj k u u := by
  rw [princeAdj_def]; exact fun h ↦ h.1 rfl

lemma leaperAdj_symm {a b : ℕ} {u v : ℤ × ℤ} : leaperAdj a b u v → leaperAdj a b v u := by
  rw [leaperAdj_def, leaperAdj_def]; rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨hne.symm, Or.inl ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩
  · exact ⟨hne.symm, Or.inr ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩

lemma knightAdj_symm {u v : ℤ × ℤ} : knightAdj u v → knightAdj v u := by
  rw [knightAdj_def, knightAdj_def]; exact leaperAdj_symm

lemma genKnightAdj_symm {k : ℕ} {u v : ℤ × ℤ} : genKnightAdj k u v → genKnightAdj k v u := by
  rw [genKnightAdj_def, genKnightAdj_def]; exact And.imp_right leaperAdj_symm

lemma princeAdj_symm {k : ℕ} {u v : ℤ × ℤ} : princeAdj k u v → princeAdj k v u := by
  rw [princeAdj_def, princeAdj_def]; rintro ⟨hne, h⟩
  exact ⟨hne.symm, by rwa [abs_sub_comm u.1, abs_sub_comm u.2] at h⟩

lemma leaperAdj_comm {a b : ℕ} {u v : ℤ × ℤ} : leaperAdj a b u v ↔ leaperAdj a b v u :=
  ⟨leaperAdj_symm, leaperAdj_symm⟩

lemma knightAdj_comm {u v : ℤ × ℤ} : knightAdj u v ↔ knightAdj v u :=
  ⟨knightAdj_symm, knightAdj_symm⟩

lemma genKnightAdj_comm {k : ℕ} {u v : ℤ × ℤ} : genKnightAdj k u v ↔ genKnightAdj k v u :=
  ⟨genKnightAdj_symm, genKnightAdj_symm⟩

lemma princeAdj_comm {k : ℕ} {u v : ℤ × ℤ} : princeAdj k u v ↔ princeAdj k v u :=
  ⟨princeAdj_symm, princeAdj_symm⟩

/-- The $(a, b)$-leaper simple graph on a board $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def leaperGraph (a b : ℕ) (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := leaperAdj a b u.val v.val
  symm := ⟨fun _ _ h ↦ leaperAdj_symm h⟩
  loopless := ⟨fun _ h ↦ leaperAdj_irrefl a b _ h⟩

/-- The standard knight simple graph on a board $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def knightGraph (B : Set (ℤ × ℤ)) : SimpleGraph B := leaperGraph 1 2 B

/-- The generalized $k$-knight simple graph on $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def genKnightGraph (k : ℕ) (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := genKnightAdj k u.val v.val
  symm := ⟨fun _ _ h ↦ genKnightAdj_symm h⟩
  loopless := ⟨fun _ h ↦ genKnightAdj_irrefl k _ h⟩

/-- The $k$-prince simple graph on $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def princeGraph (k : ℕ) (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := princeAdj k u.val v.val
  symm := ⟨fun _ _ h ↦ princeAdj_symm h⟩
  loopless := ⟨fun _ h ↦ princeAdj_irrefl k _ h⟩

lemma leaperGraph_def (a b : ℕ) (B : Set (ℤ × ℤ)) : leaperGraph a b B =
    { Adj := fun u v ↦ leaperAdj a b u.val v.val, symm := ⟨fun _ _ h ↦ leaperAdj_symm h⟩,
      loopless := ⟨fun _ h ↦ leaperAdj_irrefl a b _ h⟩ } := by rfl

lemma knightGraph_def (B : Set (ℤ × ℤ)) : knightGraph B = leaperGraph 1 2 B := by rfl

lemma genKnightGraph_def (k : ℕ) (B : Set (ℤ × ℤ)) : genKnightGraph k B =
    { Adj := fun u v ↦ genKnightAdj k u.val v.val, symm := ⟨fun _ _ h ↦ genKnightAdj_symm h⟩,
      loopless := ⟨fun _ h ↦ genKnightAdj_irrefl k _ h⟩ } := by rfl

lemma princeGraph_def (k : ℕ) (B : Set (ℤ × ℤ)) : princeGraph k B =
    { Adj := fun u v ↦ princeAdj k u.val v.val, symm := ⟨fun _ _ h ↦ princeAdj_symm h⟩,
      loopless := ⟨fun _ h ↦ princeAdj_irrefl k _ h⟩ } := by rfl

@[simp, grind =] lemma leaperGraph_adj {a b : ℕ} {B : Set (ℤ × ℤ)} {u v : B} :
    (leaperGraph a b B).Adj u v ↔ leaperAdj a b u.val v.val := by rfl

@[simp, grind =] lemma knightGraph_adj {B : Set (ℤ × ℤ)} {u v : B} :
    (knightGraph B).Adj u v ↔ knightAdj u.val v.val := by rfl

@[simp, grind =] lemma genKnightGraph_adj {k : ℕ} {B : Set (ℤ × ℤ)} {u v : B} :
    (genKnightGraph k B).Adj u v ↔ genKnightAdj k u.val v.val := by rfl

@[simp, grind =] lemma princeGraph_adj {k : ℕ} {B : Set (ℤ × ℤ)} {u v : B} :
    (princeGraph k B).Adj u v ↔ princeAdj k u.val v.val := by rfl

/-- Decidability of adjacency in `Combinatorics.Chessboard.leaperGraph`. -/
instance instDecidableRelLeaperGraphAdj (a b : ℕ) (B : Set (ℤ × ℤ)) :
    DecidableRel (leaperGraph a b B).Adj := fun _ _ ↦ decidable_of_iff _ leaperGraph_adj.symm

/-- Decidability of adjacency in `Combinatorics.Chessboard.knightGraph`. -/
instance instDecidableRelKnightGraphAdj (B : Set (ℤ × ℤ)) : DecidableRel (knightGraph B).Adj :=
  fun _ _ ↦ decidable_of_iff _ knightGraph_adj.symm

/-- Decidability of adjacency in `Combinatorics.Chessboard.genKnightGraph`. -/
instance instDecidableRelGenKnightGraphAdj (k : ℕ) (B : Set (ℤ × ℤ)) :
    DecidableRel (genKnightGraph k B).Adj := fun _ _ ↦ decidable_of_iff _ genKnightGraph_adj.symm

/-- Decidability of adjacency in `Combinatorics.Chessboard.princeGraph`. -/
instance instDecidableRelPrinceGraphAdj (k : ℕ) (B : Set (ℤ × ℤ)) :
    DecidableRel (princeGraph k B).Adj := fun _ _ ↦ decidable_of_iff _ princeGraph_adj.symm

lemma leaperGraph_swap_step (a b : ℕ) (B : Set (ℤ × ℤ)) :
    leaperGraph a b B = leaperGraph b a B := by
  ext; simp only [leaperGraph_adj]; exact leaperAdj_swap_step

@[simp] lemma genKnightGraph_zero (B : Set (ℤ × ℤ)) : genKnightGraph 0 B = ⊥ := by ext; simp

@[simp] lemma princeGraph_zero (B : Set (ℤ × ℤ)) : princeGraph 0 B = ⊥ := by ext; simp

end AdjacenciesAndGraphs

/-! ### Inclusions, canonical bridges, and symmetries -/

section InclusionsAndBridges

/-- Every $(a, b)$-leaper move is an $(a + b)$-prince move. -/
theorem leaperAdj_implies_princeAdj {a b : ℕ} {u v : ℤ × ℤ} (h : leaperAdj a b u v) :
    princeAdj (a + b) u v := by
  rw [leaperAdj_def] at h; rw [princeAdj_def]; refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, Nat.cast_add]
  · rw [h1, h2, Nat.cast_add, add_comm]

/-- Every $(a, b)$-leaper graph is a spanning subgraph of `princeGraph (a + b) B`. -/
theorem leaperGraph_le_princeGraph (a b : ℕ) (B : Set (ℤ × ℤ)) :
    leaperGraph a b B ≤ princeGraph (a + b) B := fun _ _ h ↦
  princeGraph_adj.mpr (leaperAdj_implies_princeAdj (leaperGraph_adj.mp h))

/-- The knight graph coincides with the generalized $3$-knight graph on any board $B$. -/
theorem knightGraph_eq_genKnightGraph_three (B : Set (ℤ × ℤ)) :
    knightGraph B = genKnightGraph 3 B := by
  ext; simp only [knightGraph_adj, genKnightGraph_adj]; exact genKnightAdj_three_iff.symm

/-- Every knight graph is a spanning subgraph of the $3$-prince graph on $B$. -/
theorem knightGraph_le_princeGraph_three (B : Set (ℤ × ℤ)) :
    knightGraph B ≤ princeGraph 3 B := fun _ _ h ↦
  princeGraph_adj.mpr
    (leaperAdj_implies_princeAdj ((knightAdj_def _ _).mp (knightGraph_adj.mp h)))

/-- For $k \ge 1$, `genKnightGraph k B` is a spanning subgraph of `princeGraph k B`. -/
theorem genKnightGraph_le_princeGraph {k : ℕ} (hk : 1 ≤ k) (B : Set (ℤ × ℤ)) :
    genKnightGraph k B ≤ princeGraph k B := by
  intro u v h; rw [genKnightGraph_adj, genKnightAdj_def] at h
  rw [princeGraph_adj, ← Nat.add_sub_of_le hk]; exact leaperAdj_implies_princeAdj h.2

/-- The $1$-prince graph coincides with the generalized $1$-knight graph on any board $B$. -/
theorem princeGraph_one_eq_genKnightGraph_one (B : Set (ℤ × ℤ)) :
    princeGraph 1 B = genKnightGraph 1 B := by
  ext; simp only [princeGraph_adj, genKnightGraph_adj]; exact princeAdj_one_iff_genKnightAdj_one

/-- The $1$-prince graph is the edge intersection of `rookGraph B` and `kingGraph B`. -/
theorem princeGraph_one_eq_rookGraph_inf_kingGraph (B : Set (ℤ × ℤ)) :
    princeGraph 1 B = rookGraph B ⊓ kingGraph B := by
  ext u v
  simp only [princeGraph_adj, SimpleGraph.inf_adj, rookGraph_adj, kingGraph_adj,
    princeAdj_one_iff, rookAdj_def, kingAdj_def]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hne : u.val ≠ v.val := fun h ↦ by simp [h] at h1
      exact ⟨⟨hne, Or.inr h2⟩, hne, by rw [h1], by simp [h2]⟩
    · have hne : u.val ≠ v.val := fun h ↦ by simp [h] at h2
      exact ⟨⟨hne, Or.inl h1⟩, hne, by simp [h1], by rw [h2]⟩
  · rintro ⟨⟨hne, h1 | h2⟩, ⟨_, ha1, ha2⟩⟩
    · right; refine ⟨h1, ?_⟩
      have := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Prod.ext h1 h)); omega
    · left; refine ⟨?_, h2⟩
      have := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (Prod.ext h h2)); omega

/-- Canonical isomorphism `princeGraph 1 (rectBoard m n) ≃g Combinatorics.Grid.rectGridGraph m n`.
-/
def princeGraphOneIsoRectGrid (m n : ℕ) :
    princeGraph 1 (rectBoard m n) ≃g Combinatorics.Grid.rectGridGraph m n where
  toEquiv := rectBoardEquivFin m n
  map_rel_iff' {u v} := by
    rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def,
      princeGraph_adj, princeAdj_iff_of_pos Nat.one_pos]
    have hu := mem_rectBoard_iff.mp u.property; have hv := mem_rectBoard_iff.mp v.property
    simp only [rectBoardEquivFin_apply]
    constructor <;> intro h <;> zify at * <;>
      · rw [Int.toNat_of_nonneg (show 0 ≤ u.val.1 - 1 by omega),
          Int.toNat_of_nonneg (show 0 ≤ v.val.1 - 1 by omega),
          Int.toNat_of_nonneg (show 0 ≤ u.val.2 - 1 by omega),
          Int.toNat_of_nonneg (show 0 ≤ v.val.2 - 1 by omega)] at *
        simpa [sub_sub_sub_cancel_right] using h

lemma princeGraphOneIsoRectGrid_def (m n : ℕ) :
    (princeGraphOneIsoRectGrid m n).toEquiv = rectBoardEquivFin m n := by rfl

@[simp, grind =] lemma princeGraphOneIsoRectGrid_apply {m n : ℕ} (u : rectBoard m n) :
    princeGraphOneIsoRectGrid m n u = rectBoardEquivFin m n u := by rfl

@[simp, grind =] lemma princeGraphOneIsoRectGrid_symm_apply {m n : ℕ} (w : Fin m × Fin n) :
    ((princeGraphOneIsoRectGrid m n).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := by rfl

private def boardTranslateEquiv (B : Set (ℤ × ℤ)) (u v : ℤ) : B ≃ ↑((u, v) +ᵥ B) where
  toFun w := ⟨(u, v) +ᵥ w.val, Set.vadd_mem_vadd_set w.property⟩
  invFun z := ⟨(z.val.1 - u, z.val.2 - v), by
    obtain ⟨w, hw, hzw⟩ := Set.mem_vadd_set.mp z.property
    have h1 := congr_arg Prod.fst hzw; have h2 := congr_arg Prod.snd hzw
    dsimp [vadd_eq_add] at h1 h2; convert hw using 1; ext <;> omega⟩
  left_inv w := by ext <;> dsimp [vadd_eq_add] <;> omega
  right_inv z := by ext <;> dsimp [vadd_eq_add] <;> omega

private def boardSwapEquiv (B : Set (ℤ × ℤ)) : B ≃ ↑(Prod.swap '' B) where
  toFun w := ⟨Prod.swap w.val, Set.mem_image_of_mem Prod.swap w.property⟩
  invFun z := ⟨Prod.swap z.val, by obtain ⟨w, hw, hzw⟩ := z.property; rwa [← hzw, Prod.swap_swap]⟩
  left_inv w := Subtype.ext (Prod.swap_swap w.val)
  right_inv z := Subtype.ext (Prod.swap_swap z.val)

private def boardNegEquiv (B : Set (ℤ × ℤ)) : B ≃ ↑(-B) where
  toFun w := ⟨-w.val, Set.neg_mem_neg.mpr w.property⟩
  invFun z := ⟨-z.val, Set.mem_neg.mp z.property⟩
  left_inv w := Subtype.ext (neg_neg w.val)
  right_inv z := Subtype.ext (neg_neg z.val)

/-- Translation by $(u, v)$ induces `princeGraph k B ≃g princeGraph k ((u, v) +ᵥ B)`. -/
def princeGraphTranslateIso (k : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ) :
    princeGraph k B ≃g princeGraph k ((u, v) +ᵥ B) where
  toEquiv := boardTranslateEquiv B u v
  map_rel_iff' {w₁ w₂} := by
    rw [princeGraph_adj, princeGraph_adj, princeAdj_def, princeAdj_def]
    simp only [boardTranslateEquiv, Equiv.coe_fn_mk, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      add_sub_add_left_eq_sub, ne_eq, Prod.ext_iff]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun _ ↦ hne (by omega), h⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun _ ↦ hne (by omega), h⟩⟩

@[simp, grind =] lemma princeGraphTranslateIso_apply (k : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ)
    (w : B) :
    (princeGraphTranslateIso k B u v w : ℤ × ℤ) = (u + w.val.1, v + w.val.2) := by rfl

@[simp, grind =] lemma princeGraphTranslateIso_symm_apply (k : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ)
    (z : ↑((u, v) +ᵥ B)) :
    ((princeGraphTranslateIso k B u v).symm z : ℤ × ℤ) = (z.val.1 - u, z.val.2 - v) := by rfl

/-- Coordinate swap induces `princeGraph k B ≃g princeGraph k (Prod.swap '' B)`. -/
def princeGraphSwapIso (k : ℕ) (B : Set (ℤ × ℤ)) :
    princeGraph k B ≃g princeGraph k (Prod.swap '' B) where
  toEquiv := boardSwapEquiv B
  map_rel_iff' {w₁ w₂} := by
    rw [princeGraph_adj, princeGraph_adj, princeAdj_def, princeAdj_def]
    simp only [boardSwapEquiv, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, ne_eq, Prod.ext_iff,
      add_comm]; tauto

@[simp, grind =] lemma princeGraphSwapIso_apply (k : ℕ) (B : Set (ℤ × ℤ)) (w : B) :
    (princeGraphSwapIso k B w : ℤ × ℤ) = Prod.swap w.val := by rfl

@[simp, grind =] lemma princeGraphSwapIso_symm_apply (k : ℕ) (B : Set (ℤ × ℤ))
    (z : ↑(Prod.swap '' B)) :
    ((princeGraphSwapIso k B).symm z : ℤ × ℤ) = Prod.swap z.val := by rfl

/-- Central inversion induces `princeGraph k B ≃g princeGraph k (-B)`. -/
def princeGraphNegIso (k : ℕ) (B : Set (ℤ × ℤ)) : princeGraph k B ≃g princeGraph k (-B) where
  toEquiv := boardNegEquiv B
  map_rel_iff' {w₁ w₂} := by
    rw [princeGraph_adj, princeGraph_adj, princeAdj_def, princeAdj_def]
    simp only [boardNegEquiv, Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg, neg_sub_neg,
      abs_sub_comm, ne_eq, Prod.ext_iff, neg_inj]

@[simp, grind =] lemma princeGraphNegIso_apply (k : ℕ) (B : Set (ℤ × ℤ)) (w : B) :
    (princeGraphNegIso k B w : ℤ × ℤ) = -w.val := by rfl

@[simp, grind =] lemma princeGraphNegIso_symm_apply (k : ℕ) (B : Set (ℤ × ℤ)) (z : ↑(-B)) :
    ((princeGraphNegIso k B).symm z : ℤ × ℤ) = -z.val := by rfl

/-- Translation by $(u, v)$ induces `leaperGraph a b B ≃g leaperGraph a b ((u, v) +ᵥ B)`. -/
def leaperGraphTranslateIso (a b : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ) :
    leaperGraph a b B ≃g leaperGraph a b ((u, v) +ᵥ B) where
  toEquiv := boardTranslateEquiv B u v
  map_rel_iff' {w₁ w₂} := by
    rw [leaperGraph_adj, leaperGraph_adj, leaperAdj_def, leaperAdj_def]
    simp only [boardTranslateEquiv, Equiv.coe_fn_mk, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      add_sub_add_left_eq_sub, ne_eq, Prod.ext_iff]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun _ ↦ hne (by omega), h⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun _ ↦ hne (by omega), h⟩⟩

@[simp, grind =] lemma leaperGraphTranslateIso_apply (a b : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ)
    (w : B) :
    (leaperGraphTranslateIso a b B u v w : ℤ × ℤ) = (u + w.val.1, v + w.val.2) := by rfl

@[simp, grind =] lemma leaperGraphTranslateIso_symm_apply (a b : ℕ) (B : Set (ℤ × ℤ)) (u v : ℤ)
    (z : ↑((u, v) +ᵥ B)) :
    ((leaperGraphTranslateIso a b B u v).symm z : ℤ × ℤ) = (z.val.1 - u, z.val.2 - v) := by rfl

/-- Coordinate swap induces `leaperGraph a b B ≃g leaperGraph a b (Prod.swap '' B)`. -/
def leaperGraphSwapIso (a b : ℕ) (B : Set (ℤ × ℤ)) :
    leaperGraph a b B ≃g leaperGraph a b (Prod.swap '' B) where
  toEquiv := boardSwapEquiv B
  map_rel_iff' {w₁ w₂} := by
    rw [leaperGraph_adj, leaperGraph_adj, leaperAdj_def, leaperAdj_def]
    simp only [boardSwapEquiv, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, ne_eq, Prod.ext_iff]
    tauto

@[simp, grind =] lemma leaperGraphSwapIso_apply (a b : ℕ) (B : Set (ℤ × ℤ)) (w : B) :
    (leaperGraphSwapIso a b B w : ℤ × ℤ) = Prod.swap w.val := by rfl

@[simp, grind =] lemma leaperGraphSwapIso_symm_apply (a b : ℕ) (B : Set (ℤ × ℤ))
    (z : ↑(Prod.swap '' B)) :
    ((leaperGraphSwapIso a b B).symm z : ℤ × ℤ) = Prod.swap z.val := by rfl

/-- Central inversion induces `leaperGraph a b B ≃g leaperGraph a b (-B)`. -/
def leaperGraphNegIso (a b : ℕ) (B : Set (ℤ × ℤ)) :
    leaperGraph a b B ≃g leaperGraph a b (-B) where
  toEquiv := boardNegEquiv B
  map_rel_iff' {w₁ w₂} := by
    rw [leaperGraph_adj, leaperGraph_adj, leaperAdj_def, leaperAdj_def]
    simp only [boardNegEquiv, Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg, neg_sub_neg,
      abs_sub_comm, ne_eq, Prod.ext_iff, neg_inj]

@[simp, grind =] lemma leaperGraphNegIso_apply (a b : ℕ) (B : Set (ℤ × ℤ)) (w : B) :
    (leaperGraphNegIso a b B w : ℤ × ℤ) = -w.val := by rfl

@[simp, grind =] lemma leaperGraphNegIso_symm_apply (a b : ℕ) (B : Set (ℤ × ℤ)) (z : ↑(-B)) :
    ((leaperGraphNegIso a b B).symm z : ℤ × ℤ) = -z.val := by rfl

end InclusionsAndBridges

/-! ### Bipartiteness for odd moves and parity obstructions for even moves -/

section BipartitenessAndParity

/-- Checkerboard parity $(u_1 + u_2) \bmod 2 \in \mathrm{Fin}\,2$ of $u \in \mathbb{Z}^2$. -/
def boardParity (u : ℤ × ℤ) : Fin 2 := ⟨((u.1 + u.2) % 2).toNat, by omega⟩

lemma boardParity_def (u : ℤ × ℤ) :
    boardParity u = ⟨((u.1 + u.2) % 2).toNat, by omega⟩ := by rfl

@[simp, grind =] lemma val_boardParity (u : ℤ × ℤ) :
    (boardParity u : ℕ) = ((u.1 + u.2) % 2).toNat := by rfl

lemma boardParity_eq_iff (u v : ℤ × ℤ) :
    boardParity u = boardParity v ↔ (u.1 + u.2) % 2 = (v.1 + v.2) % 2 := by
  rw [Fin.ext_iff, val_boardParity, val_boardParity]; omega

lemma boardParity_ne_iff (u v : ℤ × ℤ) :
    boardParity u ≠ boardParity v ↔ (u.1 + u.2) % 2 ≠ (v.1 + v.2) % 2 :=
  not_congr (boardParity_eq_iff u v)

@[simp, grind =] lemma boardParity_swap (u : ℤ × ℤ) : boardParity u.swap = boardParity u := by
  rw [boardParity_eq_iff, Prod.fst_swap, Prod.snd_swap, add_comm]

@[simp, grind =] lemma boardParity_neg (u : ℤ × ℤ) : boardParity (-u) = boardParity u := by
  rw [boardParity_eq_iff, Prod.fst_neg, Prod.snd_neg]; omega

private lemma coord_sum_mod_two_of_princeAdj {k : ℕ} {u v : ℤ × ℤ} (h : princeAdj k u v) :
    ((u.1 + u.2) - (v.1 + v.2)) % 2 = (k : ℤ) % 2 := by
  rw [princeAdj_def] at h
  rcases abs_cases (u.1 - v.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (u.2 - v.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

lemma boardParity_ne_of_princeAdj_odd {k : ℕ} (hk : Odd k) {u v : ℤ × ℤ} (h : princeAdj k u v) :
    boardParity u ≠ boardParity v := by
  have hm := coord_sum_mod_two_of_princeAdj h
  obtain ⟨m, rfl⟩ := hk; rw [boardParity_ne_iff]; omega

/-- Canonical proper $2$-coloring of `princeGraph k B` for odd $k$ via checkerboard parity. -/
def princeGraphColoring {k : ℕ} (hk : Odd k) (B : Set (ℤ × ℤ)) :
    (princeGraph k B).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun u ↦ boardParity u.val)
    fun h ↦ boardParity_ne_of_princeAdj_odd hk (princeGraph_adj.mp h)

lemma princeGraphColoring_def {k : ℕ} (hk : Odd k) (B : Set (ℤ × ℤ)) :
    princeGraphColoring hk B = SimpleGraph.Coloring.mk (fun u ↦ boardParity u.val)
      (fun h ↦ boardParity_ne_of_princeAdj_odd hk (princeGraph_adj.mp h)) := by rfl

@[simp, grind =] lemma princeGraphColoring_apply {k : ℕ} (hk : Odd k) {B : Set (ℤ × ℤ)} (u : B) :
    princeGraphColoring hk B u = boardParity u.val := by rfl

/-- For every odd $k \in \mathbb{N}$ and board $B$, `princeGraph k B` is bipartite. -/
theorem isBipartite_princeGraph_of_odd {k : ℕ} (hk : Odd k) (B : Set (ℤ × ℤ)) :
    (princeGraph k B).IsBipartite := ⟨princeGraphColoring hk B⟩

/-- Explicit checkerboard bipartition of `princeGraph k B` for odd $k \in \mathbb{N}$. -/
theorem isBipartiteWith_princeGraph_of_odd {k : ℕ} (hk : Odd k) (B : Set (ℤ × ℤ)) :
    (princeGraph k B).IsBipartiteWith
      {u : B | boardParity u.val = 0} {u : B | boardParity u.val = 1} where
  disjoint := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    have : (0 : Fin 2) = 1 := h0.symm.trans h1; omega
  mem_of_adj u v hadj := by
    have hne := boardParity_ne_of_princeAdj_odd hk (princeGraph_adj.mp hadj)
    rcases (by omega : boardParity u.val = 0 ∨ boardParity u.val = 1) with hu | hu <;>
      rcases (by omega : boardParity v.val = 0 ∨ boardParity v.val = 1) with hv | hv <;> simp_all

/-- Whenever $a + b$ is odd, `leaperGraph a b B` is bipartite. -/
theorem isBipartite_leaperGraph_of_odd {a b : ℕ} (hab : Odd (a + b)) (B : Set (ℤ × ℤ)) :
    (leaperGraph a b B).IsBipartite :=
  ⟨(princeGraphColoring hab B).comp (.ofLE (leaperGraph_le_princeGraph a b B))⟩

/-- Every standard knight graph `knightGraph B` is bipartite. -/
theorem isBipartite_knightGraph (B : Set (ℤ × ℤ)) : (knightGraph B).IsBipartite :=
  isBipartite_leaperGraph_of_odd (by decide : Odd (1 + 2)) B

/-- For every odd $k \in \mathbb{N}$ and board $B$, `genKnightGraph k B` is bipartite. -/
theorem isBipartite_genKnightGraph_of_odd {k : ℕ} (hk : Odd k) (B : Set (ℤ × ℤ)) :
    (genKnightGraph k B).IsBipartite := by
  have hk1 : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  exact ⟨(princeGraphColoring hk B).comp (.ofLE (genKnightGraph_le_princeGraph hk1 B))⟩

/-- Even $k$-prince moves preserve the checkerboard parity `(u.1 + u.2) % 2`. -/
theorem parity_eq_of_princeAdj_even {k : ℕ} (hk : Even k) {u v : ℤ × ℤ} (h : princeAdj k u v) :
    (u.1 + u.2) % 2 = (v.1 + v.2) % 2 := by
  have hm := coord_sum_mod_two_of_princeAdj h; obtain ⟨m, rfl⟩ := hk; omega

/-- Every walk in `princeGraph k B` with $k$ even preserves `(u.val.1 + u.val.2) % 2`. -/
theorem parity_eq_of_walk_princeGraph_even {k : ℕ} (hk : Even k) {B : Set (ℤ × ℤ)} {u v : B}
    (w : (princeGraph k B).Walk u v) : (u.val.1 + u.val.2) % 2 = (v.val.1 + v.val.2) % 2 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (parity_eq_of_princeAdj_even hk (princeGraph_adj.mp hadj)).trans ih

/-- Reachability in `princeGraph k B` for even $k$ preserves `(u.val.1 + u.val.2) % 2`. -/
theorem parity_eq_of_reachable_princeGraph_even {k : ℕ} (hk : Even k) {B : Set (ℤ × ℤ)} {u v : B}
    (h : (princeGraph k B).Reachable u v) : (u.val.1 + u.val.2) % 2 = (v.val.1 + v.val.2) % 2 := by
  obtain ⟨w⟩ := h; exact parity_eq_of_walk_princeGraph_even hk w

/-- When $k$ is even and $B$ has cells of both parities, `princeGraph k B` is disconnected. -/
theorem not_connected_princeGraph_of_even {k : ℕ} (hk : Even k) {B : Set (ℤ × ℤ)}
    (h : ∃ u v : B, (u.val.1 + u.val.2) % 2 ≠ (v.val.1 + v.val.2) % 2) :
    ¬ (princeGraph k B).Connected := by
  rintro hconn; obtain ⟨u, v, huv⟩ := h
  exact huv (parity_eq_of_reachable_princeGraph_even hk (hconn.preconnected u v))

/-- When $k$ is even and $B$ is finite with cells of both parities, `princeGraph k B` is not
Hamiltonian. -/
theorem not_isHamiltonian_princeGraph_of_even {k : ℕ} (hk : Even k) {B : Set (ℤ × ℤ)}
    [Fintype B] (h : ∃ u v : B, (u.val.1 + u.val.2) % 2 ≠ (v.val.1 + v.val.2) % 2) :
    ¬ (princeGraph k B).IsHamiltonian :=
  fun hham ↦ not_connected_princeGraph_of_even hk h hham.connected

/-- For even $k$, `princeGraph k (rectBoard m n)` is Hamiltonian iff $m = 1$ and $n = 1$. -/
theorem isHamiltonian_princeGraph_rectBoard_iff_of_even {k : ℕ} (hk : Even k) (m n : ℕ) :
    (princeGraph k (rectBoard m n)).IsHamiltonian ↔ m = 1 ∧ n = 1 := by
  refine ⟨fun hham ↦ ?_, fun ⟨hm, hn⟩ ↦ ?_⟩
  · by_contra hne
    rcases (by omega : m = 0 ∨ n = 0 ∨ (1 ≤ m ∧ 1 ≤ n ∧ (2 ≤ m ∨ 2 ≤ n))) with
      rfl | rfl | ⟨hm, hn, hm2 | hn2⟩
    · have : IsEmpty (rectBoard 0 n) :=
        ⟨fun u ↦ by have := mem_rectBoard_iff.mp u.property; omega⟩
      exact SimpleGraph.not_isHamiltonian_of_isEmpty hham
    · have : IsEmpty (rectBoard m 0) :=
        ⟨fun u ↦ by have := mem_rectBoard_iff.mp u.property; omega⟩
      exact SimpleGraph.not_isHamiltonian_of_isEmpty hham
    · exact not_isHamiltonian_princeGraph_of_even hk ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩,
        ⟨(2, 1), by rw [mem_rectBoard_iff]; omega⟩, by dsimp; omega⟩ hham
    · exact not_isHamiltonian_princeGraph_of_even hk ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩,
        ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩, by dsimp; omega⟩ hham
  · subst hm hn; exact SimpleGraph.IsHamiltonian.of_card_eq_one (card_rectBoard 1 1)

end BipartitenessAndParity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Adjacency and non-adjacency witnesses on `squareBoard 3`: `(1, 1)` and `(2, 3)` are
adjacent in `knightGraph` and `princeGraph 3`, while `(1, 1)` and `(3, 3)` are non-adjacent in
`princeGraph 3`. -/
theorem knightGraph_squareBoard_three_adj_witness :
    (knightGraph (squareBoard 3)).Adj ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩ ∧
      (princeGraph 3 (squareBoard 3)).Adj ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩ ∧
      ¬ (princeGraph 3 (squareBoard 3)).Adj ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩ := by
  simp only [knightGraph_adj, knightAdj_def, leaperAdj_def, princeGraph_adj, princeAdj_def]
  decide

/-- Strict inclusion `knightGraph (squareBoard 4) < princeGraph 3 (squareBoard 4)` via `(1, 1)`
and `(1, 4)`. -/
theorem knightGraph_lt_princeGraph_three_squareBoard_four :
    knightGraph (squareBoard 4) < princeGraph 3 (squareBoard 4) := by
  refine lt_of_le_of_ne (knightGraph_le_princeGraph_three (squareBoard 4)) fun heq ↦ ?_
  have hadj : (princeGraph 3 (squareBoard 4)).Adj ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
      ⟨(1, 4), by rw [mem_squareBoard_iff]; omega⟩ := by
    rw [princeGraph_adj, princeAdj_def]; decide
  have hnadj : ¬ (knightGraph (squareBoard 4)).Adj ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
      ⟨(1, 4), by rw [mem_squareBoard_iff]; omega⟩ := by
    rw [knightGraph_adj, knightAdj_def, leaperAdj_def]; decide
  rw [← heq] at hadj; exact hnadj hadj

/-- Concrete parity obstruction on `squareBoard 2`: for every even $k$, `princeGraph k
(squareBoard 2)` is neither connected nor Hamiltonian, witnessed by `(1, 1)` and `(1, 2)`. -/
theorem not_isHamiltonian_princeGraph_squareBoard_two_of_even {k : ℕ} (hk : Even k) :
    ¬ (princeGraph k (squareBoard 2)).Connected ∧
      ¬ (princeGraph k (squareBoard 2)).IsHamiltonian := by
  have hpar : ∃ u v : squareBoard 2, (u.val.1 + u.val.2) % 2 ≠ (v.val.1 + v.val.2) % 2 :=
    ⟨⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩,
      ⟨(1, 2), by rw [mem_squareBoard_iff]; omega⟩, by decide⟩
  exact ⟨not_connected_princeGraph_of_even hk hpar, not_isHamiltonian_princeGraph_of_even hk hpar⟩

end Witnesses

end Combinatorics.Chessboard
