module

public import PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeBlowUp
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Structural, Tree, Independence, and Bipartition API for Double Brooms

Reusable edge-count, tree, independence-number, and extremal bipartition theory for the canonical
**double broom** `SimpleGraph.doubleBroom k a b`
(`PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal`) on
`Fin (k - 1) ⊕ Fin a ⊕ Fin b`: a central path on `k - 1` vertices (`0 — 1 — … — (k - 2)`) with
`a` left pendant leaves attached to `0` and `b` right pendant leaves attached to `k - 2` (`2 ≤ k`).

## Main declarations

- **Adjacency projections & decidability**: `SimpleGraph.doubleBroom_adj_inl_inl`,
  `SimpleGraph.doubleBroom_adj_inl_inr_inl`, `SimpleGraph.doubleBroom_adj_inr_inl_inl`,
  `SimpleGraph.doubleBroom_adj_inl_inr_inr`, `SimpleGraph.doubleBroom_adj_inr_inr_inl`,
  `SimpleGraph.not_doubleBroom_adj_inr_inr`, `SimpleGraph.instDecidableRelDoubleBroomAdj`.
- **Edge count & tree property (`2 ≤ k`)**: `SimpleGraph.ncard_edgeSet_doubleBroom`,
  `SimpleGraph.card_edgeFinset_doubleBroom`, `SimpleGraph.isTree_doubleBroom`.
- **Independence number & bipartition witness (`2 ≤ k`)**:
  `SimpleGraph.indepNum_doubleBroom`, `SimpleGraph.doubleBroom_bipartite_witness`,
  `SimpleGraph.card_edgeFinset_doubleBroom_8_5_3`.

## References

* Cheng Chi, Long-Tu Yuan, *The Tur\'an number for the edge blow-up of trees: the missing case*,
  arXiv:2206.05162 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Adjacency Projections and Decidability -/

section Adjacency

@[grind =]
theorem doubleBroom_adj_inl_inl {k a b : ℕ} {i j : Fin (k - 1)} :
    (doubleBroom k a b).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

@[grind =]
theorem doubleBroom_adj_inl_inr_inl {k a b : ℕ} {i : Fin (k - 1)} {x : Fin a} :
    (doubleBroom k a b).Adj (.inl i) (.inr (.inl x)) ↔ i.val = 0 := Iff.rfl

@[grind =]
theorem doubleBroom_adj_inr_inl_inl {k a b : ℕ} {x : Fin a} {j : Fin (k - 1)} :
    (doubleBroom k a b).Adj (.inr (.inl x)) (.inl j) ↔ j.val = 0 := Iff.rfl

@[grind =]
theorem doubleBroom_adj_inl_inr_inr {k a b : ℕ} {i : Fin (k - 1)} {y : Fin b} :
    (doubleBroom k a b).Adj (.inl i) (.inr (.inr y)) ↔ i.val + 2 = k := Iff.rfl

@[grind =]
theorem doubleBroom_adj_inr_inr_inl {k a b : ℕ} {y : Fin b} {j : Fin (k - 1)} :
    (doubleBroom k a b).Adj (.inr (.inr y)) (.inl j) ↔ j.val + 2 = k := Iff.rfl

theorem not_doubleBroom_adj_inr_inr {k a b : ℕ} (x y : Fin a ⊕ Fin b) :
    ¬ (doubleBroom k a b).Adj (.inr x) (.inr y) := by
  rcases x with _ | _ <;> rcases y with _ | _ <;> exact not_false

/-- Decidability of adjacency in `SimpleGraph.doubleBroom k a b`. -/
instance instDecidableRelDoubleBroomAdj (k a b : ℕ) :
    DecidableRel (doubleBroom k a b).Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .inl i, .inr (.inl _) => inferInstanceAs <| Decidable (i.val = 0)
  | .inr (.inl _), .inl j => inferInstanceAs <| Decidable (j.val = 0)
  | .inl i, .inr (.inr _) => inferInstanceAs <| Decidable (i.val + 2 = k)
  | .inr (.inr _), .inl j => inferInstanceAs <| Decidable (j.val + 2 = k)
  | .inr _, .inr _ => isFalse (not_doubleBroom_adj_inr_inr _ _)

end Adjacency

/-! ### 2. Edge Count and Tree Property (`2 ≤ k`) -/

section EdgeCountAndTree

private noncomputable def doubleBroomEdgeEquiv {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    (Fin (k - 2) ⊕ Fin a ⊕ Fin b) ≃ (doubleBroom k a b).edgeSet := by
  let f : Fin (k - 2) ⊕ Fin a ⊕ Fin b → (doubleBroom k a b).edgeSet
    | .inl i => ⟨s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩), by simp⟩
    | .inr (.inl x) => ⟨s(.inl ⟨0, by omega⟩, .inr (.inl x)), by simp⟩
    | .inr (.inr y) => ⟨s(.inl ⟨k - 2, by omega⟩, .inr (.inr y)), by simp; omega⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (i₁ | x₁ | y₁) (i₂ | x₂ | y₂) h <;>
      have hsym := Subtype.mk.inj h <;>
      rw [Sym2.eq_iff] at hsym
    · rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (Sum.inl.inj h1)
        exact congrArg Sum.inl (Fin.ext (by dsimp at hv; exact hv))
      · have hv1 := congrArg Fin.val (Sum.inl.inj h1)
        have hv2 := congrArg Fin.val (Sum.inl.inj h2)
        dsimp at hv1 hv2
        omega
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    · rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h2))
      · cases h1
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases Sum.inr.inj h2
      · cases h1
    · rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases Sum.inr.inj h2
      · cases h1
    · rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj (Sum.inr.inj h2))
      · cases h1
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rcases u with i | x | y <;> rcases v with j | x' | y'
    · rw [mem_edgeSet, doubleBroom_adj_inl_inl] at he
      rcases he with hij | hji
      · refine ⟨.inl ⟨i.val, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩))⟩
        · exact congrArg Sum.inl (Fin.ext rfl)
        · exact congrArg Sum.inl (Fin.ext hij)
      · refine ⟨.inl ⟨j.val, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩))⟩
        · exact congrArg Sum.inl (Fin.ext rfl)
        · exact congrArg Sum.inl (Fin.ext hji)
    · rw [mem_edgeSet, doubleBroom_adj_inl_inr_inl] at he
      refine ⟨.inr (.inl x'), Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨?_, rfl⟩))⟩
      exact congrArg Sum.inl (Fin.ext he.symm)
    · rw [mem_edgeSet, doubleBroom_adj_inl_inr_inr] at he
      refine ⟨.inr (.inr y'), Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨?_, rfl⟩))⟩
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rw [mem_edgeSet, doubleBroom_adj_inr_inl_inl] at he
      refine ⟨.inr (.inl x), Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨?_, rfl⟩))⟩
      exact congrArg Sum.inl (Fin.ext he.symm)
    · rw [mem_edgeSet] at he; exact False.elim (not_doubleBroom_adj_inr_inr _ _ he)
    · rw [mem_edgeSet] at he; exact False.elim (not_doubleBroom_adj_inr_inr _ _ he)
    · rw [mem_edgeSet, doubleBroom_adj_inr_inr_inl] at he
      refine ⟨.inr (.inr y), Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨?_, rfl⟩))⟩
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rw [mem_edgeSet] at he; exact False.elim (not_doubleBroom_adj_inr_inr _ _ he)
    · rw [mem_edgeSet] at he; exact False.elim (not_doubleBroom_adj_inr_inr _ _ he)

/-- For `2 ≤ k`, the edge set of `doubleBroom k a b` has cardinality `(k - 2) + a + b`. -/
theorem ncard_edgeSet_doubleBroom {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    (doubleBroom k a b).edgeSet.ncard = (k - 2) + a + b := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (doubleBroomEdgeEquiv hk a b),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `2 ≤ k`, the edge finset of `doubleBroom k a b` has cardinality `(k - 2) + a + b`. -/
theorem card_edgeFinset_doubleBroom {k : ℕ} (hk : 2 ≤ k) (a b : ℕ)
    [Fintype (doubleBroom k a b).edgeSet] :
    (doubleBroom k a b).edgeFinset.card = (k - 2) + a + b := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_doubleBroom hk a b]

private theorem reachable_doubleBroom_spine {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    ∀ n : ℕ, ∀ hn : n < k - 1,
      (doubleBroom k a b).Reachable (.inl ⟨0, by omega⟩) (.inl ⟨n, hn⟩)
  | 0, _ => Reachable.refl _
  | n + 1, hn =>
    (reachable_doubleBroom_spine hk a b n (by omega)).trans
      (Adj.reachable (by simp))

private theorem reachable_doubleBroom_root {k : ℕ} (hk : 2 ≤ k) (a b : ℕ)
    (v : Fin (k - 1) ⊕ Fin a ⊕ Fin b) :
    (doubleBroom k a b).Reachable (.inl ⟨0, by omega⟩) v := by
  rcases v with i | x | y
  · exact reachable_doubleBroom_spine hk a b i.val i.isLt
  · exact Adj.reachable (by simp)
  · exact (reachable_doubleBroom_spine hk a b (k - 2) (by omega)).trans
      (Adj.reachable (by simp; omega))

private theorem connected_doubleBroom {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    (doubleBroom k a b).Connected :=
  { preconnected := fun u v ↦
      (reachable_doubleBroom_root hk a b u).symm.trans (reachable_doubleBroom_root hk a b v)
    nonempty := ⟨.inl ⟨0, by omega⟩⟩ }

/-- For `2 ≤ k`, `doubleBroom k a b` is a tree. -/
theorem isTree_doubleBroom {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    (doubleBroom k a b).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_doubleBroom hk a b, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_doubleBroom hk a b, Nat.card_eq_fintype_card,
    card_doubleBroom]
  omega

end EdgeCountAndTree

/-! ### 3. Independence Number and Bipartition Witness for Even-Spine Double Brooms -/

section IndependenceAndBipartition

private abbrev DBVert (k s t : ℕ) := Fin (2 * k) ⊕ Fin s ⊕ Fin t

private def dbEvenSet (k s t : ℕ) : Set (DBVert k s t) :=
  {z | match z with
    | .inl i => i.val % 2 = 0
    | .inr (.inl _) => False
    | .inr (.inr _) => True}

private def dbOddSet (k s t : ℕ) : Set (DBVert k s t) :=
  {z | match z with
    | .inl i => i.val % 2 = 1
    | .inr (.inl _) => True
    | .inr (.inr _) => False}

private theorem dbEvenSet_union_dbOddSet (k s t : ℕ) :
    dbEvenSet k s t ∪ dbOddSet k s t = Set.univ := by
  ext (i | a | b)
  · simp only [Set.mem_union, dbEvenSet, dbOddSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  · simp [dbEvenSet, dbOddSet]
  · simp [dbEvenSet, dbOddSet]

private theorem isBipartiteWith_dbEvenSet_dbOddSet {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) :
    (doubleBroom (2 * k + 1) s t).IsBipartiteWith (dbEvenSet k s t) (dbOddSet k s t) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro (i | a | b) h1 h2
    · simp only [dbEvenSet, dbOddSet, Set.mem_ofPred_eq] at h1 h2
      omega
    · exact h1
    · exact h2
  · rintro (i₁ | a₁ | b₁) (i₂ | a₂ | b₂) hadj
    · rw [doubleBroom_adj_inl_inl] at hadj
      by_cases hpar : i₁.val % 2 = 0
      · left
        exact ⟨by dsimp [dbEvenSet]; exact hpar, by dsimp [dbOddSet]; omega⟩
      · right
        exact ⟨by dsimp [dbOddSet]; omega, by dsimp [dbEvenSet]; omega⟩
    · rw [doubleBroom_adj_inl_inr_inl] at hadj
      left
      exact ⟨by dsimp [dbEvenSet]; omega, trivial⟩
    · rw [doubleBroom_adj_inl_inr_inr] at hadj
      right
      exact ⟨by dsimp [dbOddSet]; omega, trivial⟩
    · rw [doubleBroom_adj_inr_inl_inl] at hadj
      right
      exact ⟨trivial, by dsimp [dbEvenSet]; omega⟩
    · exact False.elim (not_doubleBroom_adj_inr_inr _ _ hadj)
    · exact False.elim (not_doubleBroom_adj_inr_inr _ _ hadj)
    · rw [doubleBroom_adj_inr_inr_inl] at hadj
      left
      exact ⟨trivial, by dsimp [dbOddSet]; omega⟩
    · exact False.elim (not_doubleBroom_adj_inr_inr _ _ hadj)
    · exact False.elim (not_doubleBroom_adj_inr_inr _ _ hadj)

private noncomputable def dbEvenEquiv (k s t : ℕ) : Fin k ⊕ Fin t ≃ dbEvenSet k s t := by
  let f : Fin k ⊕ Fin t → dbEvenSet k s t := fun z ↦ match z with
    | .inl j => ⟨.inl ⟨2 * j.val, by omega⟩, by dsimp [dbEvenSet]; omega⟩
    | .inr b => ⟨.inr (.inr b), trivial⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (j₁ | b₁) (j₂ | b₂) h
    · have hval := congrArg Fin.val (Sum.inl.inj (Subtype.mk.inj h))
      exact congrArg Sum.inl (Fin.ext (by dsimp [f] at hval; omega))
    · cases Subtype.mk.inj h
    · cases Subtype.mk.inj h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj (Subtype.mk.inj h)))
  · rintro ⟨(i | a | b), hi⟩
    · dsimp [dbEvenSet] at hi
      refine ⟨.inl ⟨i.val / 2, by omega⟩, Subtype.ext ?_⟩
      exact congrArg Sum.inl (Fin.ext (by dsimp [f]; omega))
    · exact False.elim hi
    · exact ⟨.inr b, rfl⟩

private noncomputable def dbOddEquiv (k s t : ℕ) : Fin k ⊕ Fin s ≃ dbOddSet k s t := by
  let f : Fin k ⊕ Fin s → dbOddSet k s t := fun z ↦ match z with
    | .inl j => ⟨.inl ⟨2 * j.val + 1, by omega⟩, by dsimp [dbOddSet]; omega⟩
    | .inr a => ⟨.inr (.inl a), trivial⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (j₁ | a₁) (j₂ | a₂) h
    · have hval := congrArg Fin.val (Sum.inl.inj (Subtype.mk.inj h))
      exact congrArg Sum.inl (Fin.ext (by dsimp [f] at hval; omega))
    · cases Subtype.mk.inj h
    · cases Subtype.mk.inj h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj (Subtype.mk.inj h)))
  · rintro ⟨(i | a | b), hi⟩
    · dsimp [dbOddSet] at hi
      refine ⟨.inl ⟨i.val / 2, by omega⟩, Subtype.ext ?_⟩
      exact congrArg Sum.inl (Fin.ext (by dsimp [f]; omega))
    · exact ⟨.inr a, rfl⟩
    · exact False.elim hi

private theorem ncard_dbEvenSet (k s t : ℕ) :
    (dbEvenSet k s t).ncard = k + t := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (dbEvenEquiv k s t),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private theorem ncard_dbOddSet (k s t : ℕ) :
    (dbOddSet k s t).ncard = k + s := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (dbOddEquiv k s t),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private theorem ncard_neighborSet_doubleBroom_pos {k : ℕ} (hk : 2 ≤ k) (s t : ℕ)
    (v : DBVert k s t) :
    1 ≤ ((doubleBroom (2 * k + 1) s t).neighborSet v).ncard := by
  refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
  rcases v with i | a | b
  · by_cases hi : i.val = 0
    · refine ⟨.inl ⟨1, by omega⟩, ?_⟩
      rw [mem_neighborSet, doubleBroom_adj_inl_inl]
      left; dsimp; omega
    · refine ⟨.inl ⟨i.val - 1, by omega⟩, ?_⟩
      rw [mem_neighborSet, doubleBroom_adj_inl_inl]
      right; dsimp; omega
  · exact ⟨.inl ⟨0, by omega⟩, by simp⟩
  · exact ⟨.inl ⟨2 * k - 1, by omega⟩, by simp; omega⟩

private theorem neighborSet_doubleBroom_rightLeaf {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) (b : Fin t) :
    (doubleBroom (2 * k + 1) s t).neighborSet (.inr (.inr b)) =
      {.inl ⟨2 * k - 1, by omega⟩} := by
  ext (i | x | y)
  · rw [mem_neighborSet, doubleBroom_adj_inr_inr_inl, Set.mem_singleton_iff, Sum.inl.injEq,
      Fin.ext_iff]
    dsimp; omega
  · rw [mem_neighborSet]
    exact iff_of_false (not_doubleBroom_adj_inr_inr _ _) fun h ↦ by cases h
  · rw [mem_neighborSet]
    exact iff_of_false (not_doubleBroom_adj_inr_inr _ _) fun h ↦ by cases h

private theorem neighborSet_doubleBroom_leftLeaf {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) (a : Fin s) :
    (doubleBroom (2 * k + 1) s t).neighborSet (.inr (.inl a)) =
      {.inl ⟨0, by omega⟩} := by
  ext (i | x | y)
  · rw [mem_neighborSet, doubleBroom_adj_inr_inl_inl, Set.mem_singleton_iff, Sum.inl.injEq,
      Fin.ext_iff]
  · rw [mem_neighborSet]
    exact iff_of_false (not_doubleBroom_adj_inr_inr _ _) fun h ↦ by cases h
  · rw [mem_neighborSet]
    exact iff_of_false (not_doubleBroom_adj_inr_inr _ _) fun h ↦ by cases h

private theorem minDegreeOn_doubleBroom_even {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) (ht : 1 ≤ t) :
    (doubleBroom (2 * k + 1) s t).minDegreeOn (dbEvenSet k s t) = 1 := by
  let x₀ : DBVert k s t := .inr (.inr ⟨0, ht⟩)
  have hx₀ : x₀ ∈ dbEvenSet k s t := trivial
  apply le_antisymm
  · have hle := (doubleBroom (2 * k + 1) s t).minDegreeOn_le_ncard_neighborSet hx₀
    rwa [neighborSet_doubleBroom_rightLeaf hk s t ⟨0, ht⟩, Set.ncard_singleton] at hle
  · rw [(doubleBroom (2 * k + 1) s t).le_minDegreeOn_iff ⟨x₀, hx₀⟩]
    intro v _
    exact ncard_neighborSet_doubleBroom_pos hk s t v

private theorem minDegreeOn_doubleBroom_odd {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) (hs : 1 ≤ s) :
    (doubleBroom (2 * k + 1) s t).minDegreeOn (dbOddSet k s t) = 1 := by
  let x₀ : DBVert k s t := .inr (.inl ⟨0, hs⟩)
  have hx₀ : x₀ ∈ dbOddSet k s t := trivial
  apply le_antisymm
  · have hle := (doubleBroom (2 * k + 1) s t).minDegreeOn_le_ncard_neighborSet hx₀
    rwa [neighborSet_doubleBroom_leftLeaf hk s t ⟨0, hs⟩, Set.ncard_singleton] at hle
  · rw [(doubleBroom (2 * k + 1) s t).le_minDegreeOn_iff ⟨x₀, hx₀⟩]
    intro v _
    exact ncard_neighborSet_doubleBroom_pos hk s t v

private def dbIndepPart {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) : DBVert k s t → Fin (k + 1)
  | .inl i =>
    if h0 : i.val = 0 then ⟨0, by omega⟩
    else if h1 : i.val = 2 * k - 1 then ⟨1, by omega⟩
    else ⟨(i.val - 1) / 2 + 2, by omega⟩
  | .inr (.inl _) => ⟨0, by omega⟩
  | .inr (.inr _) => ⟨1, by omega⟩

private theorem dbIndepPart_val_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) {v : DBVert k s t} :
    (dbIndepPart hk s t v).val = 0 ↔
      v = .inl ⟨0, by omega⟩ ∨ ∃ a : Fin s, v = .inr (.inl a) := by
  rcases v with i | a | b
  · dsimp only [dbIndepPart]
    split_ifs with h0 h1
    · exact iff_of_true rfl (Or.inl (congrArg Sum.inl (Fin.ext h0)))
    · constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩)
        · have hval := congrArg Fin.val (Sum.inl.inj h)
          dsimp at hval; omega
        · cases h
    · constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩)
        · have hval := congrArg Fin.val (Sum.inl.inj h)
          dsimp at hval; omega
        · cases h
  · constructor
    · intro _; right; exact ⟨a, rfl⟩
    · intro _; rfl
  · constructor
    · intro h; dsimp [dbIndepPart] at h; omega
    · rintro (h | ⟨_, h⟩) <;> cases h

private theorem dbIndepPart_val_eq_one_iff {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) {v : DBVert k s t} :
    (dbIndepPart hk s t v).val = 1 ↔
      v = .inl ⟨2 * k - 1, by omega⟩ ∨ ∃ b : Fin t, v = .inr (.inr b) := by
  rcases v with i | a | b
  · dsimp only [dbIndepPart]
    split_ifs with h0 h1
    · constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩)
        · have hval := congrArg Fin.val (Sum.inl.inj h)
          dsimp at hval; omega
        · cases h
    · exact iff_of_true rfl (Or.inl (congrArg Sum.inl (Fin.ext h1)))
    · constructor
      · intro h; dsimp at h; omega
      · rintro (h | ⟨_, h⟩)
        · have hval := congrArg Fin.val (Sum.inl.inj h)
          dsimp at hval; omega
        · cases h
  · constructor
    · intro h; dsimp [dbIndepPart] at h; omega
    · rintro (h | ⟨_, h⟩) <;> cases h
  · constructor
    · intro _; right; exact ⟨b, rfl⟩
    · intro _; rfl

private theorem dbIndepPart_val_eq_ge_two {k : ℕ} (hk : 2 ≤ k) (s t : ℕ) {c : Fin (k + 1)}
    (hc0 : c.val ≠ 0) (hc1 : c.val ≠ 1) {v : DBVert k s t} (hv : dbIndepPart hk s t v = c) :
    v = .inl ⟨2 * (c.val - 2) + 1, by omega⟩ ∨ v = .inl ⟨2 * (c.val - 2) + 2, by omega⟩ := by
  have hval : (dbIndepPart hk s t v).val = c.val := congrArg Fin.val hv
  rcases v with i | a | b
  · dsimp only [dbIndepPart] at hval
    split_ifs at hval with h0 h1
    · dsimp at hval; omega
    · dsimp at hval; omega
    · dsimp at hval
      have hcases : i.val = 2 * (c.val - 2) + 1 ∨ i.val = 2 * (c.val - 2) + 2 := by omega
      rcases hcases with hi | hi
      · left; exact congrArg Sum.inl (Fin.ext hi)
      · right; exact congrArg Sum.inl (Fin.ext hi)
  · dsimp [dbIndepPart] at hval; omega
  · dsimp [dbIndepPart] at hval; omega

private theorem card_filter_dbIndepPart_le {k : ℕ} (hk : 2 ≤ k) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {I : Finset (DBVert k s t)}
    (hI : (doubleBroom (2 * k + 1) s t).IsIndepSet (I : Set (DBVert k s t)))
    (c : Fin (k + 1)) :
    (I.filter fun v ↦ dbIndepPart hk s t v = c).card ≤
      if c.val = 0 then s else if c.val = 1 then t else 1 := by
  classical
  split_ifs with hc0 hc1
  · by_cases h0 : (.inl ⟨0, by omega⟩ : DBVert k s t) ∈ I
    · have hsub : I.filter (fun v ↦ dbIndepPart hk s t v = c) ⊆ {.inl ⟨0, by omega⟩} := by
        intro v hv
        obtain ⟨hvI, hpv⟩ := Finset.mem_filter.mp hv
        have hv0 : (dbIndepPart hk s t v).val = 0 := (congrArg Fin.val hpv).trans hc0
        rcases (dbIndepPart_val_eq_zero_iff hk s t).mp hv0 with rfl | ⟨a, rfl⟩
        · exact Finset.mem_singleton_self _
        · exfalso
          have hadj : (doubleBroom (2 * k + 1) s t).Adj (.inl ⟨0, by omega⟩) (.inr (.inl a)) :=
            (doubleBroom_adj_inl_inr_inl).mpr rfl
          exact hI h0 hvI hadj.ne hadj
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton]; exact hs)
    · have hsub : I.filter (fun v ↦ dbIndepPart hk s t v = c) ⊆
          Finset.univ.image (fun a : Fin s ↦ (Sum.inr (.inl a) : DBVert k s t)) := by
        intro v hv
        obtain ⟨hvI, hpv⟩ := Finset.mem_filter.mp hv
        have hv0 : (dbIndepPart hk s t v).val = 0 := (congrArg Fin.val hpv).trans hc0
        rcases (dbIndepPart_val_eq_zero_iff hk s t).mp hv0 with rfl | ⟨a, rfl⟩
        · exact False.elim (h0 hvI)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · by_cases h1 : (.inl ⟨2 * k - 1, by omega⟩ : DBVert k s t) ∈ I
    · have hsub : I.filter (fun v ↦ dbIndepPart hk s t v = c) ⊆
          {.inl ⟨2 * k - 1, by omega⟩} := by
        intro v hv
        obtain ⟨hvI, hpv⟩ := Finset.mem_filter.mp hv
        have hv1 : (dbIndepPart hk s t v).val = 1 := (congrArg Fin.val hpv).trans hc1
        rcases (dbIndepPart_val_eq_one_iff hk s t).mp hv1 with rfl | ⟨b, rfl⟩
        · exact Finset.mem_singleton_self _
        · exfalso
          have hadj : (doubleBroom (2 * k + 1) s t).Adj (.inl ⟨2 * k - 1, by omega⟩)
              (.inr (.inr b)) :=
            doubleBroom_adj_inl_inr_inr.mpr (by dsimp; omega)
          exact hI h1 hvI hadj.ne hadj
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton]; exact ht)
    · have hsub : I.filter (fun v ↦ dbIndepPart hk s t v = c) ⊆
          Finset.univ.image (fun b : Fin t ↦ (Sum.inr (.inr b) : DBVert k s t)) := by
        intro v hv
        obtain ⟨hvI, hpv⟩ := Finset.mem_filter.mp hv
        have hv1 : (dbIndepPart hk s t v).val = 1 := (congrArg Fin.val hpv).trans hc1
        rcases (dbIndepPart_val_eq_one_iff hk s t).mp hv1 with rfl | ⟨b, rfl⟩
        · exact False.elim (h1 hvI)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · let u : DBVert k s t := .inl ⟨2 * (c.val - 2) + 1, by omega⟩
    let w : DBVert k s t := .inl ⟨2 * (c.val - 2) + 2, by omega⟩
    have huw_adj : (doubleBroom (2 * k + 1) s t).Adj u w := by
      rw [doubleBroom_adj_inl_inl]
      left; rfl
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxI, hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyI, hpy⟩ := Finset.mem_filter.mp hy
    rcases dbIndepPart_val_eq_ge_two hk s t hc0 hc1 hpx with hx_eq | hx_eq <;>
      rcases dbIndepPart_val_eq_ge_two hk s t hc0 hc1 hpy with hy_eq | hy_eq
    · rw [hx_eq, hy_eq]
    · exact False.elim (hI hxI hyI (by rw [hx_eq, hy_eq]; exact huw_adj.ne)
        (by rw [hx_eq, hy_eq]; exact huw_adj))
    · exact False.elim (hI hxI hyI (by rw [hx_eq, hy_eq]; exact huw_adj.symm.ne)
        (by rw [hx_eq, hy_eq]; exact huw_adj.symm))
    · rw [hx_eq, hy_eq]

private theorem indepNum_doubleBroom_le {k s t : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (doubleBroom (2 * k + 1) s t).indepNum ≤ k - 1 + s + t := by
  obtain ⟨I, hI⟩ := (doubleBroom (2 * k + 1) s t).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  classical
  have hfib : I.card = ∑ c : Fin (k + 1), (I.filter fun v ↦ dbIndepPart hk s t v = c).card :=
    Finset.card_eq_sum_card_fiberwise (f := dbIndepPart hk s t) (s := I) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  let g : Fin (k + 1) → ℕ := fun c ↦ if c.val = 0 then s else if c.val = 1 then t else 1
  let c0 : Fin (k + 1) := ⟨0, by omega⟩
  let c1 : Fin (k + 1) := ⟨1, by omega⟩
  have hc0 : c0 ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
  have hc1 : c1 ∈ (Finset.univ : Finset (Fin (k + 1))).erase c0 := by
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have hval := congrArg Fin.val h
    dsimp [c0, c1] at hval
    omega
  have hsum_g : ∑ c : Fin (k + 1), g c = k - 1 + s + t := by
    rw [← Finset.add_sum_erase _ _ hc0, ← Finset.add_sum_erase _ _ hc1]
    have hg0 : g c0 = s := by dsimp [g, c0]
    have hg1 : g c1 = t := by dsimp [g, c1]
    have hrest : ∑ c ∈ (Finset.univ.erase c0).erase c1, g c = k - 1 := by
      have hcongr : ∑ c ∈ (Finset.univ.erase c0).erase c1, g c =
          ∑ _c ∈ (Finset.univ.erase c0).erase c1, 1 := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hc
        have hc1' : c.val ≠ 1 := fun h ↦ hc.1 (Fin.ext h)
        have hc0' : c.val ≠ 0 := fun h ↦ hc.2.1 (Fin.ext h)
        dsimp [g]
        split_ifs <;> omega
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc1,
        Finset.card_erase_of_mem hc0, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hg0, hg1, hrest]
    omega
  rw [hfib]
  exact (Finset.sum_le_sum fun c _ ↦
    card_filter_dbIndepPart_le hk hs ht hI.isIndepSet c).trans_eq hsum_g

private theorem le_indepNum_doubleBroom {k s t : ℕ} (hk : 2 ≤ k) :
    k - 1 + s + t ≤ (doubleBroom (2 * k + 1) s t).indepNum := by
  let φ : Fin (k - 1) ⊕ Fin s ⊕ Fin t → DBVert k s t := fun z ↦ match z with
    | .inl m => .inl ⟨2 * m.val + 1, by omega⟩
    | .inr (.inl a) => .inr (.inl a)
    | .inr (.inr b) => .inr (.inr b)
  have hφ_inj : Function.Injective φ := by
    rintro (m₁ | a₁ | b₁) (m₂ | a₂ | b₂) h
    · have hval := congrArg Fin.val (Sum.inl.inj h)
      exact congrArg Sum.inl (Fin.ext (by dsimp at hval; omega))
    · cases h
    · cases h
    · cases h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h))
    · cases Sum.inr.inj h
    · cases h
    · cases Sum.inr.inj h
    · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj (Sum.inr.inj h))
  let S_ind : Finset (DBVert k s t) := Finset.univ.image φ
  have hS_ind : (doubleBroom (2 * k + 1) s t).IsIndepSet (S_ind : Set (DBVert k s t)) := by
    intro x hx y hy _ hadj
    simp only [S_ind, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    rcases u with m₁ | a₁ | b₁ <;> rcases v with m₂ | a₂ | b₂
    · rw [doubleBroom_adj_inl_inl] at hadj
      dsimp [φ] at hadj
      omega
    · rw [doubleBroom_adj_inl_inr_inl] at hadj
      dsimp at hadj
      omega
    · rw [doubleBroom_adj_inl_inr_inr] at hadj
      dsimp at hadj
      have hm := m₁.isLt
      omega
    · rw [doubleBroom_adj_inr_inl_inl] at hadj
      dsimp at hadj
      omega
    · exact not_doubleBroom_adj_inr_inr _ _ hadj
    · exact not_doubleBroom_adj_inr_inr _ _ hadj
    · rw [doubleBroom_adj_inr_inr_inl] at hadj
      dsimp at hadj
      have hm := m₂.isLt
      omega
    · exact not_doubleBroom_adj_inr_inr _ _ hadj
    · exact not_doubleBroom_adj_inr_inr _ _ hadj
  have hcard : S_ind.card = k - 1 + s + t := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  exact hcard ▸ hS_ind.card_le_indepNum

/-- For `2 ≤ k` and `1 ≤ s, t`, the independence number of `doubleBroom (2 * k + 1) s t` equals
`k - 1 + s + t`. -/
theorem indepNum_doubleBroom {k s t : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (doubleBroom (2 * k + 1) s t).indepNum = k - 1 + s + t :=
  le_antisymm (indepNum_doubleBroom_le hk hs ht) (le_indepNum_doubleBroom hk)

/-- For `2 ≤ k, s, t`, `doubleBroom (2 * k + 1) s t` is a tree admitting a covering bipartition
`(A, B)` with `A.ncard = k + min s t`, `B.ncard = k + max s t`, `A.ncard ≤ B.ncard`,
`minDegreeOn A = 1`, and `indepNum = k - 1 + s + t > B.ncard`. -/
theorem doubleBroom_bipartite_witness {k s t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ∃ A B : Set (Fin (2 * k) ⊕ Fin s ⊕ Fin t),
      (doubleBroom (2 * k + 1) s t).IsTree ∧
      (doubleBroom (2 * k + 1) s t).IsBipartiteWith A B ∧
      A ∪ B = Set.univ ∧
      A.ncard = k + min s t ∧
      B.ncard = k + max s t ∧
      A.ncard ≤ B.ncard ∧
      (doubleBroom (2 * k + 1) s t).minDegreeOn A = 1 ∧
      (doubleBroom (2 * k + 1) s t).indepNum = k - 1 + s + t ∧
      B.ncard < (doubleBroom (2 * k + 1) s t).indepNum := by
  have hTree : (doubleBroom (2 * k + 1) s t).IsTree := isTree_doubleBroom (by omega) s t
  have hBip := isBipartiteWith_dbEvenSet_dbOddSet hk s t
  have hcov := dbEvenSet_union_dbOddSet k s t
  have hEven := ncard_dbEvenSet k s t
  have hOdd := ncard_dbOddSet k s t
  have hind := indepNum_doubleBroom hk (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  by_cases hts : t ≤ s
  · refine ⟨dbEvenSet k s t, dbOddSet k s t, hTree, hBip, hcov, ?_, ?_, ?_,
      minDegreeOn_doubleBroom_even hk s t (by omega), hind, ?_⟩
    · rw [hEven, Nat.min_eq_right hts]
    · rw [hOdd, Nat.max_eq_left hts]
    · rw [hEven, hOdd]; omega
    · rw [hOdd, hind]; omega
  · refine ⟨dbOddSet k s t, dbEvenSet k s t, hTree, hBip.symm,
      (Set.union_comm _ _).trans hcov, ?_, ?_, ?_,
      minDegreeOn_doubleBroom_odd hk s t (by omega), hind, ?_⟩
    · rw [hOdd, Nat.min_eq_left (by omega)]
    · rw [hEven, Nat.max_eq_right (by omega)]
    · rw [hOdd, hEven]; omega
    · rw [hEven, hind]; omega

/-- Concrete witness: the double broom `doubleBroom 8 5 3` is a tree with `14` edges. -/
theorem card_edgeFinset_doubleBroom_8_5_3 :
    (doubleBroom 8 5 3).edgeFinset.card = 14 ∧ (doubleBroom 8 5 3).IsTree :=
  ⟨card_edgeFinset_doubleBroom (by decide) 5 3, isTree_doubleBroom (by decide) 5 3⟩

end IndependenceAndBipartition

end SimpleGraph
