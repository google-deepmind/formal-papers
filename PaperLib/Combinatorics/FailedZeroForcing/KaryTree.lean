module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Rooted $m$-ary Trees, Full $m$-ary Trees, Complete $m$-ary Trees, and Twin-Leaf Modules

This module develops rooted $m$-ary trees, full $m$-ary trees, complete $m$-ary trees in
breadth-first heap indexing, and the existence of twin-leaf $2$-element graph modules in finite
full $m$-ary trees directly on top of `SimpleGraph.IsTree.children`
(`PaperLib.Combinatorics.SimpleGraph.RootedTree`) and `SimpleGraph.IsModule`
(`PaperLib.Combinatorics.StructuralDecomposition.Modular`).

## Main declarations

- `SimpleGraph.IsRootedKaryTree`, `SimpleGraph.IsKaryTree`,
  `SimpleGraph.IsRootedFullKaryTree`, `SimpleGraph.IsFullKaryTree`, together with their `_def`,
  `_iff`, monotonicity, implication bridges, and graph-isomorphism invariance lemmas
  (`SimpleGraph.Iso.isRootedKaryTree_iff`, `SimpleGraph.Iso.isKaryTree_iff`,
  `SimpleGraph.Iso.isRootedFullKaryTree_iff`, `SimpleGraph.Iso.isFullKaryTree_iff`).
- `SimpleGraph.IsTree.isModule_pair_of_children_empty`,
  `SimpleGraph.IsRootedFullKaryTree.exists_isModule_ncard_two`,
  `SimpleGraph.IsFullKaryTree.exists_isModule_ncard_two`: every finite full $m$-ary tree with
  `2 ≤ m` and `2 ≤ Nat.card V` contains a $2$-element module consisting of sibling leaves.
- `SimpleGraph.completeKaryTree`, `SimpleGraph.completeKaryTree_adj`,
  `SimpleGraph.instDecidableRelCompleteKaryTreeAdj`, `SimpleGraph.isTree_completeKaryTree`,
  `SimpleGraph.isChild_completeKaryTree_iff`, `SimpleGraph.isRootedKaryTree_completeKaryTree`,
  `SimpleGraph.isKaryTree_completeKaryTree`: canonical breadth-first complete $m$-ary trees on
  `Fin n`.
- `SimpleGraph.completeKaryTreeTwoFourIsoPathGraphFour`,
  `SimpleGraph.isKaryTree_completeKaryTree_two_four`,
  `SimpleGraph.not_isFullKaryTree_completeKaryTree_two_four`,
  `SimpleGraph.isFullKaryTree_completeKaryTree_two_three`,
  `SimpleGraph.isFullKaryTree_bot_fin_one`,
  `SimpleGraph.not_isKaryTree_cycleGraph_three`: concrete isomorphism and `[Nontrivial]`
  positive, negative, and boundary witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Rooted and Full $m$-ary Trees -/

section KaryTreeDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve and reflect the rooted-tree child relation. -/
theorem Iso.isChild_iff (e : G ≃g H) (hG : G.IsTree) {r u v : V} :
    (e.isTree_iff.mp hG).IsChild (e r) (e u) (e v) ↔ hG.IsChild r u v := by
  rw [(e.isTree_iff.mp hG).isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq,
    e.map_adj_iff, e.dist_eq, e.dist_eq]

/-- The child set of `e u` in the image rooted tree `(H, e r)` is the direct image under `e` of
the child set of `u` in `(G, r)`. -/
theorem Iso.children_image (e : G ≃g H) (hG : G.IsTree) (r u : V) :
    (e.isTree_iff.mp hG).children (e r) (e u) = e '' hG.children r u := by
  ext w
  constructor
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [IsTree.mem_children_iff] at hw ⊢
    rw [← e.isChild_iff hG, e.apply_symm_apply]
    exact hw
  · rintro ⟨v, hv, rfl⟩
    rw [IsTree.mem_children_iff] at hv ⊢
    exact (e.isChild_iff hG).mpr hv

/-- A simple graph `G` rooted at `r` is a *rooted `m`-ary tree* if `G` is a tree and every vertex
`u` has finitely many children, at most `m` in number, relative to `r`. -/
def IsRootedKaryTree (G : SimpleGraph V) (r : V) (m : ℕ) : Prop :=
  ∃ hG : G.IsTree, ∀ u : V, (hG.children r u).Finite ∧ (hG.children r u).ncard ≤ m

/-- Definitional unfolding of `SimpleGraph.IsRootedKaryTree`. -/
theorem isRootedKaryTree_def (G : SimpleGraph V) (r : V) (m : ℕ) :
    G.IsRootedKaryTree r m =
      (∃ hG : G.IsTree, ∀ u : V, (hG.children r u).Finite ∧ (hG.children r u).ncard ≤ m) := rfl

/-- Equivalence unfolding `SimpleGraph.IsRootedKaryTree`. -/
@[grind =]
theorem isRootedKaryTree_iff {r : V} {m : ℕ} :
    G.IsRootedKaryTree r m ↔
      ∃ hG : G.IsTree, ∀ u : V, (hG.children r u).Finite ∧ (hG.children r u).ncard ≤ m := Iff.rfl

/-- Every rooted `m`-ary tree is a tree. -/
theorem IsRootedKaryTree.isTree {r : V} {m : ℕ} (h : G.IsRootedKaryTree r m) : G.IsTree := h.1

/-- Increasing the arity bound preserves the rooted `m`-ary tree property. -/
theorem IsRootedKaryTree.mono {r : V} {m m' : ℕ} (h : G.IsRootedKaryTree r m) (hmm' : m ≤ m') :
    G.IsRootedKaryTree r m' :=
  let ⟨hG, hchild⟩ := h
  ⟨hG, fun u ↦ ⟨(hchild u).1, (hchild u).2.trans hmm'⟩⟩

private theorem isRootedKaryTree_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {r : V₁} {m : ℕ} (h : G₁.IsRootedKaryTree r m) :
    G₂.IsRootedKaryTree (e r) m := by
  obtain ⟨hG₁, hchild⟩ := h
  refine ⟨e.isTree_iff.mp hG₁, fun w ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective w
  rw [e.children_image hG₁ r u]
  exact ⟨(hchild u).1.image e, by
    rw [Set.ncard_image_of_injective _ e.injective]; exact (hchild u).2⟩

/-- Graph isomorphisms preserve and reflect rooted `m`-ary trees. -/
theorem Iso.isRootedKaryTree_iff (e : G ≃g H) {r : V} {m : ℕ} :
    G.IsRootedKaryTree r m ↔ H.IsRootedKaryTree (e r) m :=
  ⟨isRootedKaryTree_of_iso e, fun hH ↦ by
    simpa [e.symm_apply_apply] using isRootedKaryTree_of_iso e.symm hH⟩

/-- A simple graph `G` is an *`m`-ary tree* if there exists a root `r` making `(G, r)` a rooted
`m`-ary tree. -/
def IsKaryTree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ r : V, G.IsRootedKaryTree r m

/-- Definitional unfolding of `SimpleGraph.IsKaryTree`. -/
theorem isKaryTree_def (G : SimpleGraph V) (m : ℕ) :
    G.IsKaryTree m = (∃ r : V, G.IsRootedKaryTree r m) := rfl

/-- Equivalence unfolding `SimpleGraph.IsKaryTree`. -/
@[grind =]
theorem isKaryTree_iff {m : ℕ} :
    G.IsKaryTree m ↔ ∃ r : V, G.IsRootedKaryTree r m := Iff.rfl

/-- Every `m`-ary tree is a tree. -/
theorem IsKaryTree.isTree {m : ℕ} (h : G.IsKaryTree m) : G.IsTree :=
  let ⟨_, hr⟩ := h
  hr.isTree

/-- Increasing the arity bound preserves the `m`-ary tree property. -/
theorem IsKaryTree.mono {m m' : ℕ} (h : G.IsKaryTree m) (hmm' : m ≤ m') : G.IsKaryTree m' :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.mono hmm'⟩

/-- Graph isomorphisms preserve and reflect `m`-ary trees. -/
theorem Iso.isKaryTree_iff (e : G ≃g H) {m : ℕ} : G.IsKaryTree m ↔ H.IsKaryTree m :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨e r, e.isRootedKaryTree_iff.mp hr⟩,
    fun ⟨r', hr'⟩ ↦ ⟨e.symm r', e.symm.isRootedKaryTree_iff.mp hr'⟩⟩

/-- A simple graph `G` rooted at `r` is a *rooted full `m`-ary tree* if `G` is a tree and every
vertex `u` has either no children or finitely many children with exact cardinality `m`. -/
def IsRootedFullKaryTree (G : SimpleGraph V) (r : V) (m : ℕ) : Prop :=
  ∃ hG : G.IsTree,
    ∀ u : V, hG.children r u = ∅ ∨ ((hG.children r u).Finite ∧ (hG.children r u).ncard = m)

/-- Definitional unfolding of `SimpleGraph.IsRootedFullKaryTree`. -/
theorem isRootedFullKaryTree_def (G : SimpleGraph V) (r : V) (m : ℕ) :
    G.IsRootedFullKaryTree r m =
      (∃ hG : G.IsTree,
        ∀ u : V, hG.children r u = ∅ ∨ ((hG.children r u).Finite ∧ (hG.children r u).ncard = m)) :=
  rfl

/-- Equivalence unfolding `SimpleGraph.IsRootedFullKaryTree`. -/
@[grind =]
theorem isRootedFullKaryTree_iff {r : V} {m : ℕ} :
    G.IsRootedFullKaryTree r m ↔
      ∃ hG : G.IsTree,
        ∀ u : V, hG.children r u = ∅ ∨ ((hG.children r u).Finite ∧ (hG.children r u).ncard = m) :=
  Iff.rfl

/-- Every rooted full `m`-ary tree is a rooted `m`-ary tree. -/
theorem IsRootedFullKaryTree.isRootedKaryTree {r : V} {m : ℕ} (h : G.IsRootedFullKaryTree r m) :
    G.IsRootedKaryTree r m := by
  obtain ⟨hG, hfull⟩ := h
  refine ⟨hG, fun u ↦ ?_⟩
  rcases hfull u with hempty | ⟨hfin, hcard⟩
  · rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  · exact ⟨hfin, le_of_eq hcard⟩

/-- Every rooted full `m`-ary tree is a tree. -/
theorem IsRootedFullKaryTree.isTree {r : V} {m : ℕ} (h : G.IsRootedFullKaryTree r m) : G.IsTree :=
  h.isRootedKaryTree.isTree

private theorem isRootedFullKaryTree_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {r : V₁} {m : ℕ} (h : G₁.IsRootedFullKaryTree r m) :
    G₂.IsRootedFullKaryTree (e r) m := by
  obtain ⟨hG₁, hfull⟩ := h
  refine ⟨e.isTree_iff.mp hG₁, fun w ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective w
  rw [e.children_image hG₁ r u]
  rcases hfull u with hempty | ⟨hfin, hcard⟩
  · exact Or.inl (by simp [hempty])
  · exact Or.inr ⟨hfin.image e, by rw [Set.ncard_image_of_injective _ e.injective, hcard]⟩

/-- Graph isomorphisms preserve and reflect rooted full `m`-ary trees. -/
theorem Iso.isRootedFullKaryTree_iff (e : G ≃g H) {r : V} {m : ℕ} :
    G.IsRootedFullKaryTree r m ↔ H.IsRootedFullKaryTree (e r) m :=
  ⟨isRootedFullKaryTree_of_iso e, fun hH ↦ by
    simpa [e.symm_apply_apply] using isRootedFullKaryTree_of_iso e.symm hH⟩

/-- A simple graph `G` is a *full `m`-ary tree* if there exists a root `r` making `(G, r)` a rooted
full `m`-ary tree. -/
def IsFullKaryTree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ r : V, G.IsRootedFullKaryTree r m

/-- Definitional unfolding of `SimpleGraph.IsFullKaryTree`. -/
theorem isFullKaryTree_def (G : SimpleGraph V) (m : ℕ) :
    G.IsFullKaryTree m = (∃ r : V, G.IsRootedFullKaryTree r m) := rfl

/-- Equivalence unfolding `SimpleGraph.IsFullKaryTree`. -/
@[grind =]
theorem isFullKaryTree_iff {m : ℕ} :
    G.IsFullKaryTree m ↔ ∃ r : V, G.IsRootedFullKaryTree r m := Iff.rfl

/-- Every full `m`-ary tree is an `m`-ary tree. -/
theorem IsFullKaryTree.isKaryTree {m : ℕ} (h : G.IsFullKaryTree m) : G.IsKaryTree m :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.isRootedKaryTree⟩

/-- Every full `m`-ary tree is a tree. -/
theorem IsFullKaryTree.isTree {m : ℕ} (h : G.IsFullKaryTree m) : G.IsTree :=
  h.isKaryTree.isTree

/-- Graph isomorphisms preserve and reflect full `m`-ary trees. -/
theorem Iso.isFullKaryTree_iff (e : G ≃g H) {m : ℕ} : G.IsFullKaryTree m ↔ H.IsFullKaryTree m :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨e r, e.isRootedFullKaryTree_iff.mp hr⟩,
    fun ⟨r', hr'⟩ ↦ ⟨e.symm r', e.symm.isRootedFullKaryTree_iff.mp hr'⟩⟩

end KaryTreeDefs

/-! ### Twin-Leaf $2$-Element Modules in Finite Full $m$-ary Trees -/

section TwinLeafModules

variable {V : Type*}

private theorem IsTree.adj_iff_eq_parent_of_children_empty {G : SimpleGraph V} (hG : G.IsTree)
    {r u v x : V} (hv : hG.IsChild r u v) (he : hG.children r v = ∅) :
    G.Adj x v ↔ x = u := by
  constructor
  · intro hadj
    rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with hchild | hup
    · exact hchild.unique_parent hv
    · have hxmem : x ∈ hG.children r v := hup
      rw [he] at hxmem
      exact hxmem.elim
  · rintro rfl
    exact hv.adj

/-- Two sibling leaves (childless vertices sharing a common parent `u`) in a rooted tree `(G, r)`
form a graph module `{v₁, v₂}` of `G`. -/
theorem IsTree.isModule_pair_of_children_empty {G : SimpleGraph V} (hG : G.IsTree)
    {r u v₁ v₂ : V} (h₁ : hG.IsChild r u v₁) (h₂ : hG.IsChild r u v₂)
    (he₁ : hG.children r v₁ = ∅) (he₂ : hG.children r v₂ = ∅) :
    G.IsModule ({v₁, v₂} : Set V) := by
  rw [isModule_iff]
  intro x _ a b ha hb
  have hmem_iff : ∀ w ∈ ({v₁, v₂} : Set V), (G.Adj x w ↔ x = u) := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact hG.adj_iff_eq_parent_of_children_empty h₁ he₁
    · rw [Set.mem_singleton_iff.mp hw']
      exact hG.adj_iff_eq_parent_of_children_empty h₂ he₂
  exact (hmem_iff a ha).trans (hmem_iff b hb).symm

/-- Every finite rooted full `m`-ary tree with `2 ≤ m` and at least `2` vertices contains a
`2`-element module (realized by two sibling leaves of a deepest internal vertex). -/
theorem IsRootedFullKaryTree.exists_isModule_ncard_two [Finite V] {G : SimpleGraph V}
    {r : V} {m : ℕ} (hG : G.IsRootedFullKaryTree r m) (hm : 2 ≤ m) (hcard : 2 ≤ Nat.card V) :
    ∃ M : Set V, G.IsModule M ∧ M.ncard = 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hTree, hfull⟩ := hG
  have hr_nonempty : (hTree.children r r).Nonempty := by
    have hex : ∃ w : V, w ≠ r := by
      by_contra hno
      push Not at hno
      have hsub : Subsingleton V := ⟨fun a b ↦ (hno a).trans (hno b).symm⟩
      have hle : Nat.card V ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hwr⟩ := hex
    obtain ⟨c, ⟨hrc, _⟩, _⟩ :=
      (hTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := w)).mp
        ⟨hTree.isAncestor_root r w, hwr⟩
    exact ⟨c, hrc⟩
  let internal : Finset V := Finset.univ.filter fun u ↦ (hTree.children r u).Nonempty
  have hinternal_nonempty : internal.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_nonempty⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := internal.exists_max_image (G.vertexLength r) hinternal_nonempty
  have hu_nonempty : (hTree.children r u).Nonempty := (Finset.mem_filter.mp hu_mem).2
  have hu_card : (hTree.children r u).ncard = m := by
    rcases hfull u with hempty | ⟨_, hncard⟩
    · exact (hu_nonempty.ne_empty hempty).elim
    · exact hncard
  have hlt : 1 < (hTree.children r u).ncard := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hlt
  have hleaf : ∀ v ∈ hTree.children r u, hTree.children r v = ∅ := by
    intro v hv
    by_contra hne_empty
    have hv_nonempty : (hTree.children r v).Nonempty := Set.ne_empty_iff_nonempty.mp hne_empty
    have hv_mem : v ∈ internal := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_nonempty⟩
    have hle := hu_max v hv_mem
    have hstep := (hTree.mem_children_iff.mp hv).vertexLength_eq
    omega
  exact ⟨{v₁, v₂},
    hTree.isModule_pair_of_children_empty hv₁ hv₂ (hleaf v₁ hv₁) (hleaf v₂ hv₂),
    Set.ncard_pair hne⟩

/-- Every finite full `m`-ary tree with `2 ≤ m` and at least `2` vertices contains a `2`-element
module. -/
theorem IsFullKaryTree.exists_isModule_ncard_two [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hG : G.IsFullKaryTree m) (hm : 2 ≤ m) (hcard : 2 ≤ Nat.card V) :
    ∃ M : Set V, G.IsModule M ∧ M.ncard = 2 := by
  obtain ⟨r, hr⟩ := hG
  exact hr.exists_isModule_ncard_two hm hcard

end TwinLeafModules

/-! ### Complete $m$-ary Trees and Concrete Witnesses -/

section CompleteKaryTree

/-- The *complete `m`-ary tree* on `n` vertices (`Fin n`), in breadth-first heap indexing:
for `0 < m`, each positive vertex `j > 0` is adjacent to its unique parent `⌊(j - 1) / m⌋`. -/
def completeKaryTree (m n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := 0 < m ∧ ((0 < j.val ∧ (j.val - 1) / m = i.val) ∨
    (0 < i.val ∧ (i.val - 1) / m = j.val))
  symm.symm _ _ h := ⟨h.1, h.2.symm⟩
  loopless.irrefl i h := by
    rcases h with ⟨_, ⟨hi, hdiv⟩ | ⟨hi, hdiv⟩⟩ <;>
      have hlt : (i.val - 1) / m < i.val :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hi Nat.one_pos) <;>
      omega

/-- Definitional unfolding of adjacency in `SimpleGraph.completeKaryTree`. -/
theorem completeKaryTree_def (m n : ℕ) :
    (completeKaryTree m n).Adj = fun i j ↦
      0 < m ∧ ((0 < j.val ∧ (j.val - 1) / m = i.val) ∨
        (0 < i.val ∧ (i.val - 1) / m = j.val)) := rfl

@[simp, grind =]
theorem completeKaryTree_adj {m n : ℕ} {i j : Fin n} :
    (completeKaryTree m n).Adj i j ↔
      0 < m ∧ ((0 < j.val ∧ (j.val - 1) / m = i.val) ∨
        (0 < i.val ∧ (i.val - 1) / m = j.val)) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.completeKaryTree`. -/
instance instDecidableRelCompleteKaryTreeAdj (m n : ℕ) :
    DecidableRel (completeKaryTree m n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ completeKaryTree_adj

private theorem completeKaryTree_exists_path_le_val {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v : Fin n) :
    ∃ p : (completeKaryTree m n).Walk ⟨0, hn⟩ v,
      p.IsPath ∧ ∀ w ∈ p.support, w.val ≤ v.val := by
  obtain ⟨k, hk⟩ := v
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨.nil, Walk.IsPath.nil, fun w hw ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hw
        subst hw
        exact le_rfl⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hplt : (k - 1) / m < k :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hkpos Nat.one_pos)
      obtain ⟨p, hp, hle⟩ := ih ((k - 1) / m) hplt (hplt.trans hk)
      have hadj : (completeKaryTree m n).Adj ⟨(k - 1) / m, hplt.trans hk⟩ ⟨k, hk⟩ :=
        completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨hkpos, rfl⟩⟩
      have hnotmem : (⟨k, hk⟩ : Fin n) ∉ p.support := fun hmem ↦ by
        have := hle ⟨k, hk⟩ hmem
        dsimp only at this
        omega
      refine ⟨p.concat hadj, hp.concat hnotmem hadj, fun w hw ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact (hle w hw).trans (le_of_lt hplt)
      · exact le_rfl

/-- For `1 ≤ m` and `1 ≤ n`, the complete `m`-ary tree `completeKaryTree m n` is a tree. -/
theorem isTree_completeKaryTree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeKaryTree m n).IsTree := by
  rw [isTree_iff_connected_and_card]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (completeKaryTree m n).Connected :=
    ⟨fun u v ↦ by
      obtain ⟨pu, _, _⟩ := completeKaryTree_exists_path_le_val hm hn u
      obtain ⟨pv, _, _⟩ := completeKaryTree_exists_path_le_val hm hn v
      exact ⟨pu.reverse.append pv⟩⟩
  refine ⟨hconn, ?_⟩
  let parentOf (j : {x : Fin n // 0 < x.val}) : Fin n :=
    ⟨(j.val.val - 1) / m,
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.sub_lt j.property Nat.one_pos)
        (Nat.le_of_lt j.val.isLt))⟩
  have hparent_lt : ∀ j : {x : Fin n // 0 < x.val}, (parentOf j).val < j.val.val := fun j ↦
    lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt j.property Nat.one_pos)
  let edgeOf (j : {x : Fin n // 0 < x.val}) : (completeKaryTree m n).edgeSet :=
    ⟨s(parentOf j, j.val), completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨j.property, rfl⟩⟩⟩
  have hedge_bij : Function.Bijective edgeOf := by
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ heq
      have hsym : s(parentOf j₁, j₁.val) = s(parentOf j₂, j₂.val) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, hj⟩ | ⟨h1, h2⟩
      · exact Subtype.ext hj
      · have hlt₁ := hparent_lt j₁
        have hlt₂ := hparent_lt j₂
        have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        rcases completeKaryTree_adj.mp he with ⟨_, ⟨hj, hdiv⟩ | ⟨hi, hdiv⟩⟩
        · refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
          have hp : parentOf ⟨j, hj⟩ = i := Fin.ext hdiv
          dsimp only [edgeOf]
          rw [hp]
        · refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
          have hp : parentOf ⟨i, hi⟩ = j := Fin.ext hdiv
          dsimp only [edgeOf]
          rw [hp, Sym2.eq_swap]
  have hcard_edge : Nat.card (completeKaryTree m n).edgeSet = Nat.card {x : Fin n // 0 < x.val} :=
    (Nat.card_congr (Equiv.ofBijective edgeOf hedge_bij)).symm
  have hcard_pos : Nat.card {x : Fin n // 0 < x.val} = n - 1 := by
    let equivFin : {x : Fin n // 0 < x.val} ≃ Fin (n - 1) :=
      { toFun := fun j ↦ ⟨j.val.val - 1, by omega⟩
        invFun := fun k ↦ ⟨⟨k.val + 1, by omega⟩, Nat.succ_pos k.val⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext (by dsimp only; omega))
        right_inv := fun _ ↦ Fin.ext rfl }
    rw [Nat.card_congr equivFin, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard_edge, hcard_pos, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Exact characterization of the rooted-tree child relation in `completeKaryTree m n` rooted at
`0`: `v` is a child of `u` iff `0 < v.val` and `(v.val - 1) / m = u.val`. -/
theorem isChild_completeKaryTree_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u v : Fin n) :
    (isTree_completeKaryTree hm hn).IsChild ⟨0, hn⟩ u v ↔
      0 < v.val ∧ (v.val - 1) / m = u.val := by
  have hTree := isTree_completeKaryTree hm hn
  have hforward : ∀ {a b : Fin n}, 0 < b.val → (b.val - 1) / m = a.val →
      hTree.IsChild ⟨0, hn⟩ a b := by
    intro a b hb hdiv
    obtain ⟨p, hp, hle⟩ := completeKaryTree_exists_path_le_val hm hn a
    have hlt : a.val < b.val := by
      rw [← hdiv]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hb Nat.one_pos)
    have hadj : (completeKaryTree m n).Adj a b :=
      completeKaryTree_adj.mpr ⟨by omega, Or.inl ⟨hb, hdiv⟩⟩
    have hnotmem : b ∉ p.support := fun hmem ↦ by
      have := hle b hmem
      omega
    have huniq : p.concat hadj = hTree.uniquePath ⟨0, hn⟩ b :=
      hTree.uniquePath_eq_of_isPath (hp.concat hnotmem hadj)
    refine ⟨hadj, ?_⟩
    rw [IsTree.isAncestor_def, ← huniq, Walk.support_concat, List.mem_append]
    exact Or.inl p.end_mem_support
  constructor
  · intro hchild
    rcases completeKaryTree_adj.mp hchild.adj with ⟨_, hok | hrev⟩
    · exact hok
    · have hback : hTree.IsChild ⟨0, hn⟩ v u := hforward hrev.1 hrev.2
      have h1 := hchild.vertexLength_eq
      have h2 := hback.vertexLength_eq
      omega
  · rintro ⟨hv, hdiv⟩
    exact hforward hv hdiv

/-- For `1 ≤ m` and `1 ≤ n`, `completeKaryTree m n` rooted at `⟨0, hn⟩` is a rooted `m`-ary
tree. -/
theorem isRootedKaryTree_completeKaryTree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeKaryTree m n).IsRootedKaryTree ⟨0, hn⟩ m := by
  have hTree := isTree_completeKaryTree hm hn
  refine ⟨hTree, fun u ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hfin' : (hTree.children ⟨0, hn⟩ u).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin']
  have hle : hfin'.toFinset.card ≤ (Finset.Ico (u.val * m + 1) (u.val * m + 1 + m)).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun v hv ↦ ?_)
      (fun a _ b _ hab ↦ Fin.val_injective hab)
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, IsTree.mem_children_iff,
      isChild_completeKaryTree_iff hm hn] at hv
    rcases hv with ⟨hvpos, hdiv⟩
    have hmul_le : u.val * m ≤ v.val - 1 := by
      rw [← hdiv, Nat.mul_comm]
      exact Nat.mul_div_le (v.val - 1) m
    have hlt_mul : v.val - 1 < u.val * m + m := by
      have hmod := Nat.div_add_mod (v.val - 1) m
      have hmodlt := Nat.mod_lt (v.val - 1) (by omega : 0 < m)
      rw [hdiv, Nat.mul_comm] at hmod
      omega
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega
  simpa [Nat.card_Ico] using hle

/-- For `1 ≤ m` and `1 ≤ n`, `completeKaryTree m n` is an `m`-ary tree. -/
theorem isKaryTree_completeKaryTree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeKaryTree m n).IsKaryTree m :=
  ⟨⟨0, hn⟩, isRootedKaryTree_completeKaryTree hm hn⟩

/-- Explicit graph isomorphism `completeKaryTree 2 4 ≃g pathGraph 4` mapping `0 ↦ 2`, `1 ↦ 1`,
`2 ↦ 3`, `3 ↦ 0` (matching the edge chain `3 — 1 — 0 — 2` to `0 — 1 — 2 — 3`). -/
def completeKaryTreeTwoFourIsoPathGraphFour : completeKaryTree 2 4 ≃g pathGraph 4 where
  toFun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0
  invFun | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Explicit evaluation formula for `SimpleGraph.completeKaryTreeTwoFourIsoPathGraphFour`. -/
theorem completeKaryTreeTwoFourIsoPathGraphFour_apply (i : Fin 4) :
    completeKaryTreeTwoFourIsoPathGraphFour i =
      match i with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 := rfl

/-- Explicit evaluation formula for `SimpleGraph.completeKaryTreeTwoFourIsoPathGraphFour.symm`. -/
theorem completeKaryTreeTwoFourIsoPathGraphFour_symm_apply (i : Fin 4) :
    completeKaryTreeTwoFourIsoPathGraphFour.symm i =
      match i with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_apply_zero :
    completeKaryTreeTwoFourIsoPathGraphFour 0 = 2 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_apply_one :
    completeKaryTreeTwoFourIsoPathGraphFour 1 = 1 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_apply_two :
    completeKaryTreeTwoFourIsoPathGraphFour 2 = 3 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_apply_three :
    completeKaryTreeTwoFourIsoPathGraphFour 3 = 0 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_symm_apply_zero :
    completeKaryTreeTwoFourIsoPathGraphFour.symm 0 = 3 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_symm_apply_one :
    completeKaryTreeTwoFourIsoPathGraphFour.symm 1 = 1 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_symm_apply_two :
    completeKaryTreeTwoFourIsoPathGraphFour.symm 2 = 0 := rfl

@[simp] theorem completeKaryTreeTwoFourIsoPathGraphFour_symm_apply_three :
    completeKaryTreeTwoFourIsoPathGraphFour.symm 3 = 2 := rfl

/-- Positive `[Nontrivial]` witness: `completeKaryTree 2 4` is a binary (`2`-ary) tree. -/
theorem isKaryTree_completeKaryTree_two_four : (completeKaryTree 2 4).IsKaryTree 2 :=
  isKaryTree_completeKaryTree (by decide) (by decide)

/-- Negative `[Nontrivial]` witness: `completeKaryTree 2 4` is not a full binary tree under any
choice of root (since it is isomorphic to the prime graph `pathGraph 4` and therefore admits no
`2`-element module). -/
theorem not_isFullKaryTree_completeKaryTree_two_four :
    ¬ (completeKaryTree 2 4).IsFullKaryTree 2 := by
  intro hfull
  obtain ⟨M, hM, hMcard⟩ :=
    hfull.exists_isModule_ncard_two le_rfl (by simp [Nat.card_eq_fintype_card])
  let e := completeKaryTreeTwoFourIsoPathGraphFour
  have hM' : (pathGraph 4).IsModule (e '' M) := e.isModule_image_iff.mpr hM
  have hM'card : (e '' M).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ e.injective, hMcard]
  rcases isPrimeGraph_pathGraph_four hM' with huniv | hsub
  · have h4 : (e '' M).ncard = 4 := by
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · obtain ⟨a, ha, b, hb, hab⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (e '' M).ncard)
    exact hab (hsub ha hb)

/-- Positive `[Nontrivial]` witness: `completeKaryTree 2 3` is a full binary tree (rooted at `0`,
where `0` has children `{1, 2}` and `1`, `2` are leaves). -/
theorem isFullKaryTree_completeKaryTree_two_three : (completeKaryTree 2 3).IsFullKaryTree 2 := by
  refine ⟨⟨0, by decide⟩, isTree_completeKaryTree (by decide) (by decide), fun u ↦ ?_⟩
  fin_cases u
  · right
    have hset : (isTree_completeKaryTree (m := 2) (n := 3) (by decide) (by decide)).children
        ⟨0, by decide⟩ ⟨0, by decide⟩ = {1, 2} := by
      ext v
      rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff (by decide) (by decide)]
      fin_cases v <;> decide
    dsimp only
    rw [hset]
    exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  · left
    dsimp only
    ext v
    rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff (by decide) (by decide)]
    fin_cases v <;> simp
  · left
    dsimp only
    ext v
    rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff (by decide) (by decide)]
    fin_cases v <;> simp

/-- Boundary witness: the `1`-vertex edgeless tree `(⊥ : SimpleGraph (Fin 1))` is a full `m`-ary
tree for every `m : ℕ` (its sole vertex has no children). -/
theorem isFullKaryTree_bot_fin_one (m : ℕ) : (⊥ : SimpleGraph (Fin 1)).IsFullKaryTree m := by
  refine ⟨0, IsTree.of_subsingleton, fun u ↦ Or.inl ?_⟩
  ext v
  simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
  intro hchild
  exact hchild.adj

/-- Negative `[Nontrivial]` witness: the triangle graph `cycleGraph 3` is not an `m`-ary tree for
any `m : ℕ` (since it contains a `3`-cycle and therefore fails to be a tree). -/
theorem not_isKaryTree_cycleGraph_three (m : ℕ) : ¬ (cycleGraph 3).IsKaryTree m := by
  intro h
  have hcard : (cycleGraph 3).edgeFinset.card + 1 = Fintype.card (Fin 3) := h.isTree.card_edgeFinset
  have hedges : (cycleGraph 3).edgeFinset.card = 3 := by decide
  rw [hedges, Fintype.card_fin] at hcard
  omega

end CompleteKaryTree

end SimpleGraph
