module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

/-!
# Ternary Trees, Caterpillar Trees, and Rooted Ternary-Tree Children

This module develops finite ternary trees (subcubic trees with all vertex degrees in `{1, 3}`),
explicit `n`-leaf caterpillar ternary trees, and leaf-rooted parent--children decompositions on
canonical `SimpleGraph I` carriers under standard Lean axioms:

1. **Ternary trees (`SimpleGraph.IsTernaryTree`)**: finite trees whose every vertex has
   neighbor-set cardinality `1` (leaf) or `3` (internal vertex), equivalence with
   `T.degree v = 1 ∨ T.degree v = 3`, edge and leaf lower bounds (`exists_adj`, `two_le_card`,
   `two_le_card_leaves`), neighbor-triple decomposition (`exists_three_adj`), isomorphism
   invariance (`SimpleGraph.Iso.isTernaryTree_iff`), and concrete witnesses on `pathGraph 2`,
   `pathGraph 3`, and `clawGraph 3`.
2. **Caterpillar ternary trees (`SimpleGraph.IsTernaryTree.caterpillar`)**: explicit ternary trees
   on `Fin (2 * n - 2)` having `n` leaves for every `2 ≤ n` (`isTernaryTree_caterpillar`,
   `card_leaves_caterpillar`), constructed inductively via double leaf attachment.
3. **Leaf-rooted ternary-tree children (`SimpleGraph.IsTernaryTree.treeChildren`)**: existence of
   a root leaf (`exists_leaf`), existence and canonical selection of the ordered pair of children
   of any internal vertex away from a leaf root (`exists_two_children_of_internal`,
   `treeChildren`, `treeChildren_spec`), and internal-degree recognition for non-root parents
   (`ncard_eq_three_of_treeParent_ne`).

## Main declarations

- `SimpleGraph.IsTernaryTree`, `SimpleGraph.isTernaryTree_def`, `SimpleGraph.isTernaryTree_iff`,
  `SimpleGraph.isTernaryTree_iff_degree`, `SimpleGraph.IsTernaryTree.two_le_card`,
  `SimpleGraph.IsTernaryTree.two_le_card_leaves`, `SimpleGraph.mem_leaves_iff_ncard_eq_one`,
  `SimpleGraph.IsTernaryTree.mem_internalNodes_iff_ncard_eq_three`,
  `SimpleGraph.IsTernaryTree.exists_three_adj`.
- `SimpleGraph.Iso.ncard_neighborSet`, `SimpleGraph.Iso.isTernaryTree_iff`,
  `SimpleGraph.isTernaryTree_pathGraph_two`, `SimpleGraph.not_isTernaryTree_pathGraph_three`,
  `SimpleGraph.isTernaryTree_clawGraph_three`.
- `SimpleGraph.IsTernaryTree.caterpillar`,
  `SimpleGraph.IsTernaryTree.isTernaryTree_caterpillar`,
  `SimpleGraph.IsTernaryTree.card_leaves_caterpillar`.
- `SimpleGraph.IsTernaryTree.exists_leaf`,
  `SimpleGraph.IsTernaryTree.exists_two_children_of_internal`,
  `SimpleGraph.IsTernaryTree.ncard_eq_three_of_treeParent_ne`,
  `SimpleGraph.IsTernaryTree.treeChildren`, `SimpleGraph.IsTernaryTree.treeChildren_spec`.

## References

* Eva Fluck, *Tangles and Hierarchical Clustering*, arXiv:2203.08731 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Ternary Trees and Concrete Graph Witnesses -/

section TernaryTree

variable {I J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}

/-- A simple graph `T : SimpleGraph I` is a *ternary tree* if `I` is finite, `T` is a tree, and
every vertex has degree `1` (leaf) or `3` (internal vertex). -/
def IsTernaryTree (T : SimpleGraph I) : Prop :=
  Finite I ∧ T.IsTree ∧ ∀ v : I, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3

/-- Definitional equality unfolding `SimpleGraph.IsTernaryTree`. -/
theorem isTernaryTree_def (T : SimpleGraph I) :
    T.IsTernaryTree =
      (Finite I ∧ T.IsTree ∧ ∀ v : I, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3) :=
  propext Iff.rfl

/-- Equivalence unfolding `SimpleGraph.IsTernaryTree`. -/
@[simp, grind =]
theorem isTernaryTree_iff {T : SimpleGraph I} :
    T.IsTernaryTree ↔
      Finite I ∧ T.IsTree ∧ ∀ v : I, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3 :=
  Iff.rfl

/-- The vertex type of any ternary tree is finite. -/
theorem IsTernaryTree.finite (hT : T.IsTernaryTree) : Finite I :=
  hT.1

/-- Every ternary tree is a tree. -/
theorem IsTernaryTree.isTree (hT : T.IsTernaryTree) : T.IsTree :=
  hT.2.1

/-- Every vertex of a ternary tree has neighbor-set cardinality `1` or `3`. -/
theorem IsTernaryTree.ncard_neighborSet (hT : T.IsTernaryTree) (v : I) :
    (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3 :=
  hT.2.2 v

/-- On a `Fintype` with decidable adjacency, `T.IsTernaryTree` is equivalent to `T.IsTree` and
every vertex having degree `1` or `3`. -/
theorem isTernaryTree_iff_degree [Fintype I] [DecidableRel T.Adj] :
    T.IsTernaryTree ↔ T.IsTree ∧ ∀ v : I, T.degree v = 1 ∨ T.degree v = 3 := by
  simp only [isTernaryTree_iff, Finite.of_fintype, true_and, ← card_neighborSet_eq_degree,
    Set.fintypeCard_eq_ncard]

/-- On a finite vertex type with decidable adjacency, every vertex of a ternary tree has degree
`1` or `3`. -/
theorem IsTernaryTree.degree_eq_one_or_three [Fintype I] [DecidableRel T.Adj]
    (hT : T.IsTernaryTree) (v : I) : T.degree v = 1 ∨ T.degree v = 3 :=
  (isTernaryTree_iff_degree.mp hT).2 v

/-- Every ternary tree has at least one edge. -/
theorem IsTernaryTree.exists_adj (hT : T.IsTernaryTree) : ∃ s t : I, T.Adj s t := by
  obtain ⟨s⟩ := hT.isTree.connected.nonempty
  have hpos : 0 < (T.neighborSet s).ncard := by
    rcases hT.ncard_neighborSet s with h1 | h3 <;> omega
  obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact ⟨s, t, ht⟩

/-- Every ternary tree has at least two vertices. -/
theorem IsTernaryTree.two_le_card (hT : T.IsTernaryTree) : 2 ≤ Nat.card I := by
  have : Finite I := hT.finite
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨s, t, hst⟩ := hT.exists_adj
  have : Nontrivial I := ⟨⟨s, t, hst.ne⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact Nat.succ_le_of_lt Fintype.one_lt_card

/-- Every ternary tree has at least two leaves. -/
theorem IsTernaryTree.two_le_card_leaves [Fintype I] [DecidableRel T.Adj]
    (hT : T.IsTernaryTree) : 2 ≤ T.leaves.card :=
  hT.isTree.two_le_card_leaves (Nat.card_eq_fintype_card (α := I) ▸ hT.two_le_card)

/-- A vertex of a finite simple graph belongs to `T.leaves` iff its neighbor set has `ncard = 1`. -/
theorem mem_leaves_iff_ncard_eq_one [Fintype I] [DecidableRel T.Adj] {v : I} :
    v ∈ T.leaves ↔ (T.neighborSet v).ncard = 1 := by
  rw [mem_leaves_iff, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

/-- A vertex of a ternary tree belongs to `T.internalNodes` iff its neighbor set has `ncard = 3`. -/
theorem IsTernaryTree.mem_internalNodes_iff_ncard_eq_three [Fintype I] [DecidableRel T.Adj]
    (hT : T.IsTernaryTree) {v : I} :
    v ∈ T.internalNodes ↔ (T.neighborSet v).ncard = 3 := by
  rw [mem_internalNodes_iff, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  rcases hT.ncard_neighborSet v with h1 | h3
  · simp [h1]
  · simp [h3]

/-- An internal vertex of a ternary tree has exactly three pairwise distinct neighbors. -/
theorem IsTernaryTree.exists_three_adj (hT : T.IsTernaryTree) {s : I}
    (hs : (T.neighborSet s).ncard = 3) :
    ∃ u₁ u₂ u₃ : I, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      T.Adj s u₁ ∧ T.Adj s u₂ ∧ T.Adj s u₃ ∧
      ∀ w : I, T.Adj s w → w = u₁ ∨ w = u₂ ∨ w = u₃ := by
  classical
  have : Finite I := hT.finite
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : (T.neighborFinset s).card = 3 := by
    rw [T.card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hs]
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
  have hadj : ∀ w, T.Adj s w ↔ w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w ↦ by
    rw [← mem_neighborFinset, hset]
    simp [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨u₁, u₂, u₃, h12, h13, h23, (hadj u₁).mpr (Or.inl rfl),
    (hadj u₂).mpr (Or.inr (Or.inl rfl)), (hadj u₃).mpr (Or.inr (Or.inr rfl)),
    fun w hw ↦ (hadj w).mp hw⟩

/-- A graph isomorphism preserves neighbor-set cardinality. -/
theorem Iso.ncard_neighborSet (e : T ≃g T') (x : I) :
    (T'.neighborSet (e x)).ncard = (T.neighborSet x).ncard := by
  have himg : T'.neighborSet (e x) = e '' T.neighborSet x := by
    ext y
    refine ⟨fun h ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using h),
      e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨_, hz, rfl⟩; exact e.map_adj_iff.mpr hz
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `SimpleGraph.IsTernaryTree`. -/
theorem Iso.isTernaryTree_iff (e : T ≃g T') : T.IsTernaryTree ↔ T'.IsTernaryTree := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Finite I := h.finite
    refine ⟨Finite.of_equiv I e.toEquiv, e.isTree_iff.mp h.isTree, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y; rw [e.ncard_neighborSet x]; exact h.ncard_neighborSet x
  · have : Finite J := h.finite
    refine ⟨Finite.of_equiv J e.symm.toEquiv, e.isTree_iff.mpr h.isTree, fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := e.symm.surjective x; rw [e.symm.ncard_neighborSet y]
    exact h.ncard_neighborSet y

/-- The 2-vertex complete graph `pathGraph 2` (`K₂`) is a ternary tree. -/
theorem isTernaryTree_pathGraph_two : (pathGraph 2).IsTernaryTree := by
  rw [isTernaryTree_iff_degree]
  refine ⟨isTree_pathGraph_add_one 1, fun v ↦ ?_⟩
  fin_cases v <;> exact Or.inl (by decide)

/-- The 3-vertex path `pathGraph 3` (`P₃`) is not a ternary tree since vertex `1` has degree `2`. -/
theorem not_isTernaryTree_pathGraph_three : ¬(pathGraph 3).IsTernaryTree := by
  rw [isTernaryTree_iff_degree]
  rintro ⟨_, hdeg⟩
  rcases hdeg 1 with h1 | h3 <;> [exact absurd h1 (by decide); exact absurd h3 (by decide)]

/-- The 4-vertex star `clawGraph 3` (`K_{1,3}`) is a ternary tree. -/
theorem isTernaryTree_clawGraph_three : (clawGraph 3).IsTernaryTree := by
  rw [isTernaryTree_iff_degree]
  refine ⟨isTree_clawGraph 3, ?_⟩
  rintro (_ | i)
  · exact Or.inr (degree_clawGraph_none 3)
  · exact Or.inl (degree_clawGraph_some 3 i)

/-! ### 2. Caterpillar Ternary Trees -/

/-- Explicit caterpillar ternary tree on `Fin (2 * n - 2)` having `n` leaves for every `2 ≤ n`.
Vertices `0` and `2i + 2` together with `2n - 3` are leaves, and vertices `1, 3, …, 2n - 5` form
internal nodes of degree `3`. -/
def IsTernaryTree.caterpillar (n : ℕ) : SimpleGraph (Fin (2 * n - 2)) where
  Adj u v :=
    ((u.val = 0 ∧ v.val = 1) ∨ (u.val % 2 = 1 ∧ (v.val = u.val + 1 ∨ v.val = u.val + 2))) ∨
    ((v.val = 0 ∧ u.val = 1) ∨ (v.val % 2 = 1 ∧ (u.val = v.val + 1 ∨ u.val = v.val + 2)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with (h | h) | (h | h) <;> omega⟩

/-- Definitional expansion of adjacency in `SimpleGraph.IsTernaryTree.caterpillar`. -/
theorem IsTernaryTree.caterpillar_def (n : ℕ) (u v : Fin (2 * n - 2)) :
    (IsTernaryTree.caterpillar n).Adj u v =
      (((u.val = 0 ∧ v.val = 1) ∨ (u.val % 2 = 1 ∧ (v.val = u.val + 1 ∨ v.val = u.val + 2))) ∨
       ((v.val = 0 ∧ u.val = 1) ∨ (v.val % 2 = 1 ∧ (u.val = v.val + 1 ∨ u.val = v.val + 2)))) :=
  propext Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.IsTernaryTree.caterpillar`. -/
@[simp, grind =]
theorem IsTernaryTree.caterpillar_adj {n : ℕ} {u v : Fin (2 * n - 2)} :
    (IsTernaryTree.caterpillar n).Adj u v ↔
      (((u.val = 0 ∧ v.val = 1) ∨ (u.val % 2 = 1 ∧ (v.val = u.val + 1 ∨ v.val = u.val + 2))) ∨
       ((v.val = 0 ∧ u.val = 1) ∨ (v.val % 2 = 1 ∧ (u.val = v.val + 1 ∨ u.val = v.val + 2)))) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.IsTernaryTree.caterpillar`. -/
instance IsTernaryTree.instDecidableRelCaterpillarAdj (n : ℕ) :
    DecidableRel (IsTernaryTree.caterpillar n).Adj := fun _ _ ↦
  decidable_of_iff _ IsTernaryTree.caterpillar_adj.symm

private lemma isTernaryTree_attachTwoLeaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTernaryTree) {ℓ : V}
    (hℓ : ℓ ∈ T.leaves) :
    ((T.adjoinLeaf ℓ).adjoinLeaf (some ℓ)).IsTernaryTree ∧
      ((T.adjoinLeaf ℓ).adjoinLeaf (some ℓ)).leaves.card = T.leaves.card + 1 := by
  let T₁ := T.adjoinLeaf ℓ
  let T₂ := T₁.adjoinLeaf (some ℓ)
  have htree : T₂.IsTree := isTree_attachLeaf (isTree_attachLeaf hT.isTree ℓ) (some ℓ)
  have hdeg_none : T₂.degree none = 1 := degree_attachLeaf_none T₁ (some ℓ)
  have hdeg_some_none : T₂.degree (some none) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_eq_one.mpr ⟨some (some ℓ), ?_⟩
    ext x; rcases x with _ | _ | v <;> simp [T₂, T₁]
  have hdeg_some_some : ∀ v : V,
      T₂.degree (some (some v)) = if v = ℓ then 3 else T.degree v := fun v ↦ by
    by_cases hv : v = ℓ
    · subst hv
      rw [← card_neighborFinset_eq_degree]
      simp only [↓reduceIte]
      obtain ⟨u, hu⟩ := mem_leaves_iff_isTerminalVertex.mp hℓ
      have hset : T₂.neighborFinset (some (some v)) = {none, some none, some (some u)} := by
        ext x
        rcases x with _ | _ | w
        · simp [T₂, T₁]
        · simp [T₂, T₁]
        · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            Option.some.injEq, reduceCtorEq, false_or]
          dsimp only [T₂, T₁]
          rw [attachLeaf_adj_some_some, attachLeaf_adj_some_some]
          exact ⟨fun h ↦ hu.2 w h, fun h ↦ h ▸ hu.1⟩
      rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim), ← card_neighborFinset_eq_degree,
        ← T.card_neighborFinset_eq_degree v]
      have hset : T₂.neighborFinset (some (some v)) =
          (T.neighborFinset v).image (Option.some ∘ Option.some) := by
        ext x
        rcases x with _ | _ | w <;> simp [T₂, T₁, hv]
      rw [hset, Finset.card_image_of_injective _
        ((Option.some_injective _).comp (Option.some_injective _))]
  have htern : T₂.IsTernaryTree := by
    rw [isTernaryTree_iff_degree]
    refine ⟨htree, ?_⟩
    rintro (_ | _ | v)
    · exact Or.inl hdeg_none
    · exact Or.inl hdeg_some_none
    · rw [hdeg_some_some v]
      split_ifs with hv
      · exact Or.inr rfl
      · exact hT.degree_eq_one_or_three v
  have hleaves : T₂.leaves =
      insert none (insert (some none) ((T.leaves.erase ℓ).image (Option.some ∘ Option.some))) := by
    ext x
    rcases x with _ | _ | v
    · simp [mem_leaves_iff, hdeg_none]
    · simp [mem_leaves_iff, hdeg_some_none]
    · simp only [mem_leaves_iff, hdeg_some_some, Finset.mem_insert, Finset.mem_image,
        Finset.mem_erase, Function.comp_apply, Option.some.injEq, reduceCtorEq, false_or]
      constructor
      · intro hv
        split_ifs at hv with hvl
        · omega
        · exact ⟨v, ⟨hvl, hv⟩, rfl⟩
      · rintro ⟨w, ⟨hwl, hw⟩, hweq⟩
        subst hweq
        rw [ite_eq_right_iff.mpr (fun h ↦ (hwl h).elim)]
        exact hw
  refine ⟨htern, ?_⟩
  rw [hleaves, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ ((Option.some_injective _).comp (Option.some_injective _)),
    Finset.card_erase_of_mem hℓ]
  have h1 : 1 ≤ T.leaves.card := Finset.card_pos.mpr ⟨ℓ, hℓ⟩
  omega

private def caterpillarTwoIsoPathGraph :
    IsTernaryTree.caterpillar 2 ≃g pathGraph 2 where
  toEquiv := Equiv.refl _
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;>
      simp [pathGraph_adj]

private def caterpillarSuccIso {n : ℕ} (hn : 2 ≤ n) :
    ((IsTernaryTree.caterpillar n).adjoinLeaf ⟨2 * n - 3, by omega⟩).adjoinLeaf
        (some ⟨2 * n - 3, by omega⟩) ≃g
      IsTernaryTree.caterpillar (n + 1) := by
  let toFun : Option (Option (Fin (2 * n - 2))) → Fin (2 * (n + 1) - 2)
    | none => ⟨2 * n - 2, by omega⟩
    | some none => ⟨2 * n - 1, by omega⟩
    | some (some j) => ⟨j.val, by omega⟩
  let invFun : Fin (2 * (n + 1) - 2) → Option (Option (Fin (2 * n - 2)))
    | ⟨i, hi⟩ =>
      if h1 : i = 2 * n - 2 then none
      else if h2 : i = 2 * n - 1 then some none
      else some (some ⟨i, by omega⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · rintro (_ | _ | ⟨j, hj⟩)
    · simp [toFun, invFun]
    · simp [toFun, invFun]; omega
    · simp only [toFun, invFun]
      split_ifs <;> simp_all; omega
  · rintro ⟨i, hi⟩
    dsimp [invFun, toFun]
    split_ifs <;> simp_all
  · intro x y
    rcases x with _ | _ | ⟨i, hi⟩ <;> rcases y with _ | _ | ⟨j, hj⟩ <;>
      simp [toFun] <;> omega

private lemma caterpillar_isTernaryTree_and_leaves :
    ∀ k : ℕ, (IsTernaryTree.caterpillar (k + 2)).IsTernaryTree ∧
      (IsTernaryTree.caterpillar (k + 2)).leaves.card = k + 2 := by
  intro k; induction k with
  | zero =>
    have hiso := caterpillarTwoIsoPathGraph
    refine ⟨hiso.isTernaryTree_iff.mpr isTernaryTree_pathGraph_two, ?_⟩
    rw [hiso.card_leaves_eq]; decide
  | succ k ih =>
    have hn : 2 ≤ k + 2 := by omega
    let last : Fin (2 * (k + 2) - 2) := ⟨2 * (k + 2) - 3, by omega⟩
    let nbr : Fin (2 * (k + 2) - 2) :=
      if k = 0 then ⟨0, by omega⟩ else ⟨2 * (k + 2) - 5, by omega⟩
    have hlast : last ∈ (IsTernaryTree.caterpillar (k + 2)).leaves := by
      rw [mem_leaves_iff, ← card_neighborFinset_eq_degree]
      refine Finset.card_eq_one.mpr ⟨nbr, ?_⟩
      ext w; simp only [mem_neighborFinset, IsTernaryTree.caterpillar_adj, Finset.mem_singleton,
        Fin.ext_iff]; dsimp only [last, nbr]
      rcases k with _ | k' <;> simp <;> omega
    have hstep := isTernaryTree_attachTwoLeaves ih.1 hlast
    have hiso := caterpillarSuccIso hn
    refine ⟨hiso.isTernaryTree_iff.mp hstep.1, ?_⟩
    rw [← hiso.card_leaves_eq, hstep.2, ih.2]

/-- For every `2 ≤ n`, `IsTernaryTree.caterpillar n` is a ternary tree. -/
theorem IsTernaryTree.isTernaryTree_caterpillar {n : ℕ} (hn : 2 ≤ n) :
    (IsTernaryTree.caterpillar n).IsTernaryTree := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (caterpillar_isTernaryTree_and_leaves k).1

/-- For every `2 ≤ n`, `IsTernaryTree.caterpillar n` has exactly `n` leaves. -/
theorem IsTernaryTree.card_leaves_caterpillar {n : ℕ} (hn : 2 ≤ n) :
    (IsTernaryTree.caterpillar n).leaves.card = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (caterpillar_isTernaryTree_and_leaves k).2

/-! ### 3. Leaf-Rooted Ternary-Tree Children -/

/-- Every ternary tree has at least one leaf (vertex with neighbor set of cardinality `1`). -/
theorem IsTernaryTree.exists_leaf (hT : T.IsTernaryTree) :
    ∃ r : I, (T.neighborSet r).ncard = 1 := by
  classical
  have : Finite I := hT.finite
  let _ : Fintype I := Fintype.ofFinite I
  have h2 : 0 < T.leaves.card := lt_of_lt_of_le (by omega) hT.two_le_card_leaves
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h2
  exact ⟨r, mem_leaves_iff_ncard_eq_one.mp hr⟩

/-- Rooted at a leaf `r`, every internal vertex `s` of a ternary tree has two distinct children
`c₁` and `c₂`, distinct from its parent `p = hT.isTree.treeParent r s`, exhausting all neighbors
of `s`. -/
theorem IsTernaryTree.exists_two_children_of_internal (hT : T.IsTernaryTree) {r s : I}
    (hr : (T.neighborSet r).ncard = 1) (hs : (T.neighborSet s).ncard = 3) :
    let p := hT.isTree.treeParent r s
    ∃ c₁ c₂ : I, c₁ ≠ c₂ ∧ c₁ ≠ p ∧ c₂ ≠ p ∧
      hT.isTree.IsChild r s c₁ ∧ hT.isTree.IsChild r s c₂ ∧
      ∀ w : I, T.Adj s w → w = p ∨ w = c₁ ∨ w = c₂ := by
  have hTr := hT.isTree
  have hsr : s ≠ r := fun h ↦ by subst h; omega
  have hp_child : hTr.IsChild r (hTr.treeParent r s) s := hTr.isChild_treeParent hsr
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, ha1, ha2, ha3, hall⟩ := hT.exists_three_adj hs
  have hchild : ∀ {w : I}, T.Adj s w → w ≠ hTr.treeParent r s → hTr.IsChild r s w := by
    intro w hsw hwp
    rcases (hTr.adj_iff_isChild_or_isChild (o := r)).mp hsw with hc | hp
    · exact hc
    · exact (hwp (hp.unique_parent hp_child)).elim
  rcases hall (hTr.treeParent r s) hp_child.adj.symm with rfl | rfl | rfl
  · exact ⟨u₂, u₃, h23, h12.symm, h13.symm, hchild ha2 h12.symm, hchild ha3 h13.symm, hall⟩
  · exact ⟨u₁, u₃, h13, h12, h23.symm, hchild ha1 h12, hchild ha3 h23.symm, fun w hw ↦ by
      rcases hall w hw with rfl | rfl | rfl <;> tauto⟩
  · exact ⟨u₁, u₂, h12, h13, h23, hchild ha1 h13, hchild ha2 h23, fun w hw ↦ by
      rcases hall w hw with rfl | rfl | rfl <;> tauto⟩

/-- In a ternary tree rooted at `r`, if a non-root vertex `v ≠ r` has non-root parent
`hT.isTree.treeParent r v ≠ r`, then that parent is an internal vertex (neighbor-set cardinality
`3`). -/
theorem IsTernaryTree.ncard_eq_three_of_treeParent_ne (hT : T.IsTernaryTree) {r v : I}
    (hv : v ≠ r) (ht : hT.isTree.treeParent r v ≠ r) :
    (T.neighborSet (hT.isTree.treeParent r v)).ncard = 3 := by
  have hTr := hT.isTree
  have hvp : v ≠ hTr.treeParent r (hTr.treeParent r v) := by
    intro h
    have h1 := hTr.vertexLength_treeParent_add_one hv
    have h2 := hTr.vertexLength_treeParent_add_one ht
    have hlt : T.vertexLength r (hTr.treeParent r (hTr.treeParent r v)) < T.vertexLength r v := by
      omega
    rw [← h] at hlt
    exact hlt.ne rfl
  rcases hT.ncard_neighborSet (hTr.treeParent r v) with h1 | h3
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have hv_a : v ∈ T.neighborSet (hTr.treeParent r v) := hTr.adj_treeParent hv
    have hp_a : hTr.treeParent r (hTr.treeParent r v) ∈ T.neighborSet (hTr.treeParent r v) :=
      (hTr.adj_treeParent ht).symm
    rw [ha, Set.mem_singleton_iff] at hv_a hp_a
    exact (hvp (hv_a.trans hp_a.symm)).elim
  · exact h3

/-- Canonical ordered pair of children `(c₁, c₂)` of an internal vertex `s` in a ternary tree
rooted at a leaf `r` (defaulting to `(s, s)` outside that domain). -/
noncomputable def IsTernaryTree.treeChildren (hT : T.IsTernaryTree) (r s : I) : I × I :=
  let _ := Classical.propDecidable ((T.neighborSet r).ncard = 1 ∧ (T.neighborSet s).ncard = 3)
  if h : (T.neighborSet r).ncard = 1 ∧ (T.neighborSet s).ncard = 3 then
    let hex := hT.exists_two_children_of_internal h.1 h.2
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  else (s, s)

/-- Specification of `SimpleGraph.IsTernaryTree.treeChildren` for a leaf root `r` and internal
vertex `s`: the two returned vertices are distinct children of `s`, distinct from the parent
`hT.isTree.treeParent r s`, and together with the parent exhaust all neighbors of `s`. -/
theorem IsTernaryTree.treeChildren_spec (hT : T.IsTernaryTree) {r s : I}
    (hr : (T.neighborSet r).ncard = 1) (hs : (T.neighborSet s).ncard = 3) :
    let p := hT.isTree.treeParent r s
    let c := hT.treeChildren r s
    c.1 ≠ c.2 ∧ c.1 ≠ p ∧ c.2 ≠ p ∧
      hT.isTree.IsChild r s c.1 ∧ hT.isTree.IsChild r s c.2 ∧
      ∀ w : I, T.Adj s w → w = p ∨ w = c.1 ∨ w = c.2 := by
  dsimp only [IsTernaryTree.treeChildren]
  simp only [hr, hs, and_self, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec
    (hT.exists_two_children_of_internal hr hs))

end TernaryTree

end SimpleGraph
