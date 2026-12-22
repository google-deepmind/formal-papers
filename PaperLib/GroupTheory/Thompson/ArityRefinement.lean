module

public import PaperLib.GroupTheory.Thompson.ArityLeaf

/-!
# Leaf Grafting, Caret Splitting, Refinement, and Cone Partitions for `ArityTree`

This module develops grafting, single-leaf caret splitting, tree refinement, least common
refinements, and Cantor cone-partition reconstruction for uniform `ι`-ary rooted trees
`ArityTree ι` over a finite linearly ordered branching alphabet `ι`:

1. **Leaf grafting (`ArityTree.graftAtLeaf`, `ArityTree.graftLeaves`)**: single-leaf subtree
   replacement and simultaneous multi-leaf grafting, internal/leaf counts, and ordered leaf-address
   formulas.
2. **Single-leaf caret splitting (`ArityTree.splitLeaf`, `ArityTree.splitLeafSumEquiv`)**:
   expansion of a leaf into `corolla ι`, count and leaf-address formulas, and the canonical index
   decomposition equivalence `Fin (t.splitLeaf i).numLeaves ≃ {k : Fin t.numLeaves // k ≠ i} ⊕ ι`.
3. **Tree refinement and common refinement (`ArityTree.IsRefinement`, `ArityTree.SplitStar`,
   `ArityTree.supTree`)**: prefix characterization, internal-path inclusion characterization,
   equivalence of `IsRefinement` and finite split chains `SplitStar`, and the join-semilattice
   operation `supTree`.
4. **Antichain completion and cone-partition reconstruction
   (`ArityTree.exists_tree_of_pairwise_addrIncomparable`,
   `ArityTree.exists_unique_tree_of_cone_partition`)**: unique `ArityTree ι` determined by a finite
   clopen word-cylinder partition of `ℕ → ι`, plus `Bool` bridges to `BinaryTree Unit`.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace PaperLib.ArityTree

/-! ### 1. Leaf grafting (`graftAtLeaf` and `graftLeaves`) -/

section Grafting

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Replace the `i`-th leaf of `t` (in left-to-right order) with the subtree `sub`. -/
def graftAtLeaf : (t : ArityTree ι) → Fin t.numLeaves → ArityTree ι → ArityTree ι
  | .leaf, _, sub => sub
  | .node c, i, sub =>
    let p := nodeLeafEquiv c i
    .node (Function.update c p.1 ((c p.1).graftAtLeaf p.2 sub))

/-- Definitional expansion of `ArityTree.graftAtLeaf`. -/
theorem graftAtLeaf_def (t : ArityTree ι) (i : Fin t.numLeaves) (sub : ArityTree ι) :
    t.graftAtLeaf i sub = match t, i with
      | .leaf, _ => sub
      | .node c, i =>
        let p := nodeLeafEquiv c i
        .node (Function.update c p.1 ((c p.1).graftAtLeaf p.2 sub)) := by
  cases t <;> rfl

/-- Grafting `sub` at the unique leaf of `.leaf` returns `sub`. -/
@[simp, grind =] theorem graftAtLeaf_leaf (i : Fin (.leaf : ArityTree ι).numLeaves)
    (sub : ArityTree ι) : (.leaf : ArityTree ι).graftAtLeaf i sub = sub := by rfl

/-- Grafting at leaf `(nodeLeafEquiv c).symm ⟨a, j⟩` of `.node c` grafts inside child `c a`. -/
theorem graftAtLeaf_node_symm (c : ι → ArityTree ι) (a : ι) (j : Fin (c a).numLeaves)
    (sub : ArityTree ι) :
    (node c).graftAtLeaf ((nodeLeafEquiv c).symm ⟨a, j⟩) sub =
      .node (Function.update c a ((c a).graftAtLeaf j sub)) := by
  rw [graftAtLeaf_def]
  dsimp only
  generalize h : nodeLeafEquiv c ((nodeLeafEquiv c).symm ⟨a, j⟩) = p
  rw [Equiv.apply_symm_apply] at h; subst h; rfl

/-- Grafting `.leaf` at any leaf of `t` leaves `t` unchanged. -/
@[simp] theorem graftAtLeaf_leaf_right (t : ArityTree ι) (i : Fin t.numLeaves) :
    t.graftAtLeaf i .leaf = t := by
  induction t with
  | leaf => rfl
  | node c ih =>
    let p := nodeLeafEquiv c i
    change node (Function.update c p.1 ((c p.1).graftAtLeaf p.2 .leaf)) = node c
    rw [ih p.1 p.2, Function.update_eq_self]

/-- Grafting `sub` at any leaf of `t` adds `sub.numInternal` internal vertices. -/
@[simp, grind =] theorem numInternal_graftAtLeaf (t : ArityTree ι) (i : Fin t.numLeaves)
    (sub : ArityTree ι) : (t.graftAtLeaf i sub).numInternal = t.numInternal + sub.numInternal := by
  induction t with
  | leaf => simp
  | node c ih =>
    let p := nodeLeafEquiv c i
    change (node (Function.update c p.1 ((c p.1).graftAtLeaf p.2 sub))).numInternal =
      (node c).numInternal + sub.numInternal
    rw [numInternal_node, numInternal_node,
      ← Finset.add_sum_erase Finset.univ
        (fun a ↦ (Function.update c p.1 ((c p.1).graftAtLeaf p.2 sub) a).numInternal)
        (Finset.mem_univ p.1),
      ← Finset.add_sum_erase Finset.univ (fun a ↦ (c a).numInternal) (Finset.mem_univ p.1),
      Function.update_self, ih p.1 p.2]
    have hrest : ∑ a ∈ Finset.univ.erase p.1,
        (Function.update c p.1 ((c p.1).graftAtLeaf p.2 sub) a).numInternal =
        ∑ a ∈ Finset.univ.erase p.1, (c a).numInternal :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
    rw [hrest]; omega

/-- Additive leaf-count identity for `ArityTree.graftAtLeaf`:
`(t.graftAtLeaf i sub).numLeaves + 1 = t.numLeaves + sub.numLeaves`. -/
theorem numLeaves_graftAtLeaf_add_one (t : ArityTree ι) (i : Fin t.numLeaves)
    (sub : ArityTree ι) : (t.graftAtLeaf i sub).numLeaves + 1 = t.numLeaves + sub.numLeaves := by
  have h₁ := (t.graftAtLeaf i sub).numLeaves_add_numInternal
  have h₂ := t.numLeaves_add_numInternal
  have h₃ := sub.numLeaves_add_numInternal
  rw [numInternal_graftAtLeaf] at h₁
  have hmul : Fintype.card ι * (t.numInternal + sub.numInternal) =
      Fintype.card ι * t.numInternal + Fintype.card ι * sub.numInternal :=
    Nat.mul_add _ _ _
  omega

/-- For nonempty `ι`, grafting `sub` at leaf `i` of `t` replaces one leaf with `sub.numLeaves`
leaves. -/
@[simp, grind =] theorem numLeaves_graftAtLeaf [Nonempty ι] (t : ArityTree ι)
    (i : Fin t.numLeaves) (sub : ArityTree ι) :
    (t.graftAtLeaf i sub).numLeaves = t.numLeaves - 1 + sub.numLeaves := by
  have h := numLeaves_graftAtLeaf_add_one t i sub
  have ht := t.numLeaves_pos
  omega

/-- For nonempty `ι`, subtraction-free leaf-count formula for `ArityTree.graftAtLeaf` in terms of
`sub.numInternal`. -/
theorem numLeaves_graftAtLeaf_eq_add [Nonempty ι] (t : ArityTree ι) (i : Fin t.numLeaves)
    (sub : ArityTree ι) :
    (t.graftAtLeaf i sub).numLeaves = t.numLeaves + (Fintype.card ι - 1) * sub.numInternal := by
  have h₁ := (t.graftAtLeaf i sub).numLeaves_add_numInternal
  have h₂ := t.numLeaves_add_numInternal
  rw [numInternal_graftAtLeaf] at h₁
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  rw [hd] at h₁ h₂ ⊢; simp only [Nat.add_sub_cancel]; nlinarith

private lemma list_split_of_mem_nodup {α : Type*} :
    ∀ (l : List α), l.Nodup → ∀ (a : α), a ∈ l →
      ∃ pre post : List α, l = pre ++ a :: post ∧ a ∉ pre ∧ a ∉ post
  | [], _, _, ha => by simp at ha
  | x :: xs, hnd, a, ha => by
    classical
    rw [List.nodup_cons] at hnd
    rcases eq_or_ne x a with rfl | hxa
    · exact ⟨[], xs, rfl, by simp, hnd.1⟩
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hxa.symm
      obtain ⟨pre, post, rfl, h1, h2⟩ := list_split_of_mem_nodup xs hnd.2 a ha'
      exact ⟨x :: pre, post, rfl, by simp [Ne.symm hxa, h1], h2⟩

private lemma flatMap_eq_of_not_mem {α β : Type*} (l : List α) {a : α} (ha : a ∉ l)
    (f g : α → List β) (hfg : ∀ b ≠ a, f b = g b) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [List.flatMap_cons, hfg b (Ne.symm ha.1), ih ha.2]

private lemma sum_toFinset_eq_filter_lt (c : ι → ArityTree ι) {a : ι}
    {pre post : List ι} (hord : orderedAlphabet ι = pre ++ a :: post) :
    ((pre.flatMap fun b ↦ (c b).leaves.map (b :: ·)).length) =
      ∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves := by
  have hnd : (orderedAlphabet ι).Nodup := nodup_orderedAlphabet ι
  have hpw : (orderedAlphabet ι).Pairwise (· < ·) := pairwise_orderedAlphabet ι
  rw [hord, List.nodup_append, List.nodup_cons] at hnd
  rw [hord, List.pairwise_append, List.pairwise_cons] at hpw
  have hpre_lt : ∀ b ∈ pre, b < a := fun b hb ↦ hpw.2.2 b hb a List.mem_cons_self
  have hpost_gt : ∀ b ∈ post, a < b := fun b hb ↦ hpw.2.1.1 b hb
  have hset : pre.toFinset = Finset.univ.filter (· < a) := by
    ext b; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hpre_lt b, fun hba ↦ ?_⟩
    have hmem : b ∈ orderedAlphabet ι := mem_orderedAlphabet ι b
    rw [hord, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hb | rfl | hb
    · exact hb
    · exact False.elim (lt_irrefl _ hba)
    · exact False.elim (lt_asymm hba (hpost_gt b hb))
  rw [List.length_flatMap, ← hset, ← List.sum_toFinset _ hnd.1]
  simp [List.length_map]

/-- Explicit leaf-list formula for `ArityTree.graftAtLeaf`: leaf `i` is replaced in-place by
`sub.leaves` prefixed with `t.leafAddr i`. -/
theorem leaves_graftAtLeaf (t : ArityTree ι) (i : Fin t.numLeaves) (sub : ArityTree ι) :
    (t.graftAtLeaf i sub).leaves =
      t.leaves.take i.val ++ sub.leaves.map (t.leafAddr i ++ ·) ++ t.leaves.drop (i.val + 1) := by
  induction t with
  | leaf =>
    have hi0 : i.val = 0 := by simpa using i.isLt
    rw [graftAtLeaf_leaf, leafAddr_leaf, leaves_leaf, hi0]; simp
  | node c ih =>
    let a := (nodeLeafEquiv c i).1
    let j := (nodeLeafEquiv c i).2
    have hidx : i.val = (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + j.val :=
      (nodeLeafEquiv_def c i a j).mp rfl
    have haddr : (node c).leafAddr i = a :: (c a).leafAddr j := leafAddr_node c i
    obtain ⟨pre, post, hord, ha_pre, ha_post⟩ :=
      list_split_of_mem_nodup (orderedAlphabet ι) (nodup_orderedAlphabet ι) a
        (mem_orderedAlphabet ι a)
    have hpre_len := sum_toFinset_eq_filter_lt c hord
    let f : ι → List (List ι) := fun b ↦ (c b).leaves.map (b :: ·)
    let f' : ι → List (List ι) :=
      fun b ↦ ((Function.update c a ((c a).graftAtLeaf j sub)) b).leaves.map (b :: ·)
    have hff' : ∀ b ≠ a, f' b = f b := fun b hb ↦ by simp [f, f', Function.update_of_ne hb]
    have hLHS : ((node c).graftAtLeaf i sub).leaves =
        pre.flatMap f ++ ((c a).graftAtLeaf j sub).leaves.map (a :: ·) ++ post.flatMap f := by
      change (node (Function.update c a ((c a).graftAtLeaf j sub))).leaves = _
      rw [leaves_node, hord, List.flatMap_append, List.flatMap_cons,
        flatMap_eq_of_not_mem pre ha_pre f' f hff',
        flatMap_eq_of_not_mem post ha_post f' f hff']
      simp [Function.update_self, List.append_assoc]
    have hRHS_base : (node c).leaves =
        pre.flatMap f ++ ((c a).leaves.map (a :: ·) ++ post.flatMap f) := by
      rw [leaves_node, hord, List.flatMap_append, List.flatMap_cons]
    have hj_le : j.val ≤ ((c a).leaves.map (a :: ·)).length := by
      rw [List.length_map, length_leaves]; exact j.isLt.le
    have hj_succ : j.val + 1 ≤ ((c a).leaves.map (a :: ·)).length := by
      rw [List.length_map, length_leaves]; exact j.isLt
    have hi_eq : i.val = (pre.flatMap f).length + j.val := by rw [hidx, hpre_len]
    have htake : (node c).leaves.take i.val =
        pre.flatMap f ++ ((c a).leaves.take j.val).map (a :: ·) := by
      rw [hRHS_base, hi_eq, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.take_append_of_le_length hj_le, List.map_take]
    have hdrop : (node c).leaves.drop (i.val + 1) =
        ((c a).leaves.drop (j.val + 1)).map (a :: ·) ++ post.flatMap f := by
      rw [hRHS_base, show i.val + 1 = (pre.flatMap f).length + (j.val + 1) by omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_append_of_le_length hj_succ, List.map_drop]
    rw [hLHS, htake, hdrop, ih a j, haddr]
    simp only [List.map_append, List.map_map, Function.comp_def, List.cons_append,
      List.append_assoc]

/-- Simultaneously graft `f i` at every leaf `i : Fin t.numLeaves` of `t`. -/
def graftLeaves : (t : ArityTree ι) → (Fin t.numLeaves → ArityTree ι) → ArityTree ι
  | .leaf, f => f ⟨0, Nat.zero_lt_one⟩
  | .node c, f => .node fun a ↦ (c a).graftLeaves fun j ↦ f ((nodeLeafEquiv c).symm ⟨a, j⟩)

/-- Definitional expansion of `ArityTree.graftLeaves`. -/
theorem graftLeaves_def (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι) :
    t.graftLeaves f = match t with
      | .leaf => f ⟨0, Nat.zero_lt_one⟩
      | .node c => .node fun a ↦ (c a).graftLeaves fun j ↦ f ((nodeLeafEquiv c).symm ⟨a, j⟩) := by
  cases t <;> rfl

/-- Grafting `f` on `.leaf` returns `f 0`. -/
@[simp, grind =] theorem graftLeaves_leaf (f : Fin (.leaf : ArityTree ι).numLeaves → ArityTree ι) :
    (.leaf : ArityTree ι).graftLeaves f = f ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- Grafting `f` on `.node c` recurses into each child `c a`. -/
@[simp, grind =] theorem graftLeaves_node (c : ι → ArityTree ι)
    (f : Fin (node c).numLeaves → ArityTree ι) :
    (node c).graftLeaves f =
      .node fun a ↦ (c a).graftLeaves fun j ↦ f ((nodeLeafEquiv c).symm ⟨a, j⟩) := by rfl

/-- Grafting `.leaf` at every leaf of `t` recovers `t`. -/
@[simp] theorem graftLeaves_const_leaf (t : ArityTree ι) :
    t.graftLeaves (fun _ ↦ .leaf) = t := by
  induction t with
  | leaf => rw [graftLeaves_leaf]
  | node c ih => simp_rw [graftLeaves_node, ih]

omit [LinearOrder ι] in
private lemma fin_leaf_eq (i : Fin (.leaf : ArityTree ι).numLeaves) :
    i = ⟨0, Nat.zero_lt_one⟩ := by
  apply Fin.ext; exact Nat.lt_one_iff.mp (numLeaves_leaf (ι := ι) ▸ i.isLt)

/-- Internal-vertex count of `t.graftLeaves f`. -/
@[simp, grind =] theorem numInternal_graftLeaves (t : ArityTree ι)
    (f : Fin t.numLeaves → ArityTree ι) :
    (t.graftLeaves f).numInternal = t.numInternal + ∑ i : Fin t.numLeaves, (f i).numInternal := by
  induction t with
  | leaf =>
    rw [graftLeaves_leaf, numInternal_leaf, Nat.zero_add]; symm
    exact Finset.sum_eq_single (⟨0, Nat.zero_lt_one⟩ : Fin (.leaf : ArityTree ι).numLeaves)
      (fun i _ hi ↦ absurd (fin_leaf_eq i) hi) (fun h ↦ absurd (Finset.mem_univ _) h)
  | node c ih =>
    rw [graftLeaves_node, numInternal_node, numInternal_node]
    simp_rw [ih, Finset.sum_add_distrib]
    have hsum :
        (∑ x : ι, ∑ j : Fin (c x).numLeaves, (f ((nodeLeafEquiv c).symm ⟨x, j⟩)).numInternal) =
        ∑ i : Fin (node c).numLeaves, (f i).numInternal := by
      rw [← Fintype.sum_sigma']
      exact Equiv.sum_comp (nodeLeafEquiv c).symm (fun i ↦ (f i).numInternal)
    omega

/-- Leaf count of `t.graftLeaves f`. -/
@[simp, grind =] theorem numLeaves_graftLeaves (t : ArityTree ι)
    (f : Fin t.numLeaves → ArityTree ι) :
    (t.graftLeaves f).numLeaves = ∑ i : Fin t.numLeaves, (f i).numLeaves := by
  induction t with
  | leaf =>
    rw [graftLeaves_leaf]; symm
    exact Finset.sum_eq_single (⟨0, Nat.zero_lt_one⟩ : Fin (.leaf : ArityTree ι).numLeaves)
      (fun i _ hi ↦ absurd (fin_leaf_eq i) hi) (fun h ↦ absurd (Finset.mem_univ _) h)
  | node c ih =>
    rw [graftLeaves_node, numLeaves_node]
    simp_rw [ih]
    rw [← Fintype.sum_sigma']
    exact Equiv.sum_comp (nodeLeafEquiv c).symm (fun i ↦ (f i).numLeaves)

private lemma flatMap_nodeLeafEquiv_eq_finRange (c : ι → ArityTree ι) :
    ((orderedAlphabet ι).flatMap fun a ↦
      (List.finRange (c a).numLeaves).map fun j ↦ (nodeLeafEquiv c).symm ⟨a, j⟩) =
      List.finRange (node c).numLeaves := by
  let L := (orderedAlphabet ι).flatMap fun a ↦
    (List.finRange (c a).numLeaves).map fun j ↦ (nodeLeafEquiv c).symm ⟨a, j⟩
  have hpw : L.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ ↦ List.pairwise_map.mpr ?_, ?_⟩
    · exact (List.pairwise_lt_finRange _).imp fun hj ↦
        (nodeLeafEquiv_symm_lt_iff c a _ a _).mpr (Or.inr ⟨rfl, hj⟩)
    · exact (pairwise_orderedAlphabet ι).imp fun hab x hx y hy ↦ by
        obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hy
        exact (nodeLeafEquiv_symm_lt_iff c _ j₁ _ j₂).mpr (Or.inl hab)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd h₁ (lt_asymm h₂)) hpw
    (List.pairwise_lt_finRange _) ?_
  refine List.perm_of_nodup_nodup_toFinset_eq (hpw.imp ne_of_lt) (List.nodup_finRange _) ?_
  ext i
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    mem_orderedAlphabet, iff_true]
  exact ⟨(nodeLeafEquiv c i).1, (nodeLeafEquiv c i).2, Equiv.symm_apply_apply _ _⟩

/-- Ordered leaf-list formula for `ArityTree.graftLeaves`: each leaf address `t.leafAddr i` is
expanded into `(f i).leaves` prefixed by `t.leafAddr i`. -/
theorem leaves_graftLeaves (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι) :
    (t.graftLeaves f).leaves =
      (List.finRange t.numLeaves).flatMap fun i ↦ (f i).leaves.map (t.leafAddr i ++ ·) := by
  induction t with
  | leaf =>
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
      (by simp : (List.finRange (.leaf : ArityTree ι).numLeaves).length = 1)
    have hx0 : x = ⟨0, Nat.zero_lt_one⟩ := fin_leaf_eq x
    rw [graftLeaves_leaf, hx, hx0, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      leafAddr_leaf]; simp
  | node c ih =>
    rw [graftLeaves_node, leaves_node, ← flatMap_nodeLeafEquiv_eq_finRange c, List.flatMap_assoc]
    refine congrArg List.flatten (List.map_congr_left fun a _ ↦ ?_)
    rw [ih, List.map_flatMap, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun j _ ↦ ?_)
    simp only [Function.comp_def, List.map_map, leafAddr_node_symm, List.cons_append]

end Grafting

/-! ### 2. Single-leaf caret splitting (`splitLeaf` and `splitLeafSumEquiv`) -/

section BranchOrder

/-- Canonical order equivalence between a finite linearly ordered alphabet `ι` and
`Fin (Fintype.card ι)`. -/
def branchOrderEquiv (ι : Type*) [LinearOrder ι] [Fintype ι] : ι ≃ Fin (Fintype.card ι) :=
  (Fintype.orderIsoFinOfCardEq ι rfl).symm.toEquiv

/-- `(branchOrderEquiv ι).symm r` equals `(orderedAlphabet ι)[r.1]`. -/
theorem branchOrderEquiv_symm_apply {ι : Type*} [LinearOrder ι] [Fintype ι]
    (r : Fin (Fintype.card ι)) :
    (branchOrderEquiv ι).symm r =
      (orderedAlphabet ι)[r.val]'(by rw [length_orderedAlphabet]; exact r.isLt) := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have hord : (List.finRange (Fintype.card ι)).map e = orderedAlphabet ι := by
    have h : (e : Fin (Fintype.card ι) → ι) = Finset.univ.orderEmbOfFin Finset.card_univ :=
      funext fun _ ↦ rfl
    rw [h, Finset.listMap_orderEmbOfFin_finRange, orderedAlphabet_def]
  change e r = _
  simp_rw [← hord, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

end BranchOrder

section Splitting

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Split the `i`-th leaf of `t` into the single-caret corolla `ArityTree.corolla`. -/
def splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) : ArityTree ι :=
  t.graftAtLeaf i corolla

/-- Definitional expansion of `ArityTree.splitLeaf`. -/
theorem splitLeaf_def (t : ArityTree ι) (i : Fin t.numLeaves) :
    t.splitLeaf i = t.graftAtLeaf i corolla := by rfl

/-- Splitting a single leaf increases `numInternal` by `1`. -/
@[simp, grind =] theorem numInternal_splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) :
    (t.splitLeaf i).numInternal = t.numInternal + 1 := by
  rw [splitLeaf_def, numInternal_graftAtLeaf, numInternal_corolla]

/-- Splitting a single leaf of `t` adds `Fintype.card ι - 1` leaves. -/
@[simp, grind =] theorem numLeaves_splitLeaf [Nonempty ι] (t : ArityTree ι) (i : Fin t.numLeaves) :
    (t.splitLeaf i).numLeaves = t.numLeaves + (Fintype.card ι - 1) := by
  rw [splitLeaf_def, numLeaves_graftAtLeaf_eq_add, numInternal_corolla, Nat.mul_one]

/-- Leaf list of `corolla ι`: singleton words `[a]` ordered along `orderedAlphabet ι`. -/
@[simp] theorem leaves_corolla :
    (corolla : ArityTree ι).leaves = (orderedAlphabet ι).map (fun a ↦ [a]) := by
  rw [corolla_def, leaves_node]; induction orderedAlphabet ι with
  | nil => rfl
  | cons a as ih => simpa using ih

/-- Explicit leaf-list formula for `ArityTree.splitLeaf`. -/
theorem leaves_splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) :
    (t.splitLeaf i).leaves = t.leaves.take i.val ++
      ((orderedAlphabet ι).map fun a ↦ t.leafAddr i ++ [a]) ++ t.leaves.drop (i.val + 1) := by
  simpa [splitLeaf_def, List.map_map, Function.comp_def] using t.leaves_graftAtLeaf i corolla

/-- Strictly before the split index `i`, `t.splitLeaf i` preserves leaf addresses. -/
theorem leafAddr_splitLeaf_of_lt {t : ArityTree ι} {i : Fin t.numLeaves}
    {k : Fin (t.splitLeaf i).numLeaves} (hk : k.val < i.val) :
    (t.splitLeaf i).leafAddr k = t.leafAddr ⟨k.val, lt_trans hk i.isLt⟩ := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  rw [leafAddr_def]; simp only [leaves_splitLeaf, List.append_assoc]
  rw [List.getElem_append_left (by omega), List.getElem_take, leafAddr_def]

section NonemptySplit

variable [Nonempty ι]

/-- At `i.1 + (branchOrderEquiv ι a).1`, `t.splitLeaf i` has child leaf address
`t.leafAddr i ++ [a]`. -/
theorem leafAddr_splitLeaf_mid (t : ArityTree ι) (i : Fin t.numLeaves) (a : ι) :
    (t.splitLeaf i).leafAddr
      ⟨i.val + (branchOrderEquiv ι a).val, by
        rw [t.numLeaves_splitLeaf]; have := i.isLt; have := (branchOrderEquiv ι a).isLt; omega⟩ =
      t.leafAddr i ++ [a] := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  have hmid_len : ((orderedAlphabet ι).map fun b ↦ t.leafAddr i ++ [b]).length =
      Fintype.card ι := by simp
  rw [leafAddr_def]; simp only [leaves_splitLeaf, List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  have hlt : i.val + (branchOrderEquiv ι a).val - (t.leaves.take i.val).length <
      ((orderedAlphabet ι).map fun b ↦ t.leafAddr i ++ [b]).length := by
    rw [htake_len, hmid_len]; have := (branchOrderEquiv ι a).isLt; omega
  rw [List.getElem_append_left hlt, List.getElem_map]
  simp_rw [htake_len, Nat.add_sub_cancel_left]
  rw [← branchOrderEquiv_symm_apply, Equiv.symm_apply_apply]

/-- At indices `i.1 + Fintype.card ι ≤ k.1`, `t.splitLeaf i` shifts original leaf indices up by
`Fintype.card ι - 1`. -/
theorem leafAddr_splitLeaf_of_gt {t : ArityTree ι} {i : Fin t.numLeaves}
    {k : Fin (t.splitLeaf i).numLeaves} (hk : i.val + Fintype.card ι ≤ k.val) :
    (t.splitLeaf i).leafAddr k =
      t.leafAddr ⟨k.val - (Fintype.card ι - 1), by
        have hk2 := k.isLt.trans_eq (t.numLeaves_splitLeaf i)
        have := Fintype.card_pos (α := ι)
        omega⟩ := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  have hleft_len : (t.leaves.take i.val ++
      ((orderedAlphabet ι).map fun a ↦ t.leafAddr i ++ [a])).length = i.val + Fintype.card ι := by
    simp [htake_len]
  rw [leafAddr_def (t.splitLeaf i) k]; simp only [leaves_splitLeaf]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  conv_rhs => rw [leafAddr_def]
  congr 1; dsimp only; rw [hleft_len]
  have hc := Fintype.card_pos (α := ι); omega

private def splitPhi {t : ArityTree ι} (m k : Fin t.numLeaves) :
    Fin (t.splitLeaf m).numLeaves :=
  ⟨if k.val < m.val then k.val else k.val + (Fintype.card ι - 1), by
    rw [t.numLeaves_splitLeaf]; have := k.isLt; split_ifs <;> omega⟩

/-- Canonical decomposition of leaf indices of `t.splitLeaf i` into unsplit leaves `k ≠ i` and the
`ι`-indexed children of the split leaf `i`. -/
def splitLeafSumEquiv (t : ArityTree ι) (i : Fin t.numLeaves) :
    Fin (t.splitLeaf i).numLeaves ≃ {k : Fin t.numLeaves // k ≠ i} ⊕ ι where
  toFun p :=
    if h₁ : p.val < i.val then
      .inl ⟨⟨p.val, lt_trans h₁ i.isLt⟩, fun heq ↦ h₁.ne (congrArg Fin.val heq)⟩
    else if h₂ : p.val < i.val + Fintype.card ι then
      .inr ((branchOrderEquiv ι).symm ⟨p.val - i.val, by omega⟩)
    else .inl ⟨⟨p.val - (Fintype.card ι - 1), by
        have hp2 := p.isLt.trans_eq (t.numLeaves_splitLeaf i)
        have hc := Fintype.card_pos (α := ι); omega⟩,
      fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; have := Fintype.card_pos (α := ι); omega⟩
  invFun
    | .inl ⟨k, _⟩ => splitPhi i k
    | .inr a => ⟨i.val + (branchOrderEquiv ι a).val, by
        rw [t.numLeaves_splitLeaf]; have := i.isLt; have := (branchOrderEquiv ι a).isLt; omega⟩
  left_inv p := by
    apply Fin.ext
    by_cases h₁ : p.val < i.val
    · simp [h₁, splitPhi]
    · by_cases h₂ : p.val < i.val + Fintype.card ι
      · simp [h₁, h₂, Equiv.apply_symm_apply]; omega
      · have hc := Fintype.card_pos (α := ι)
        simp [h₁, h₂, splitPhi, show ¬ p.val - (Fintype.card ι - 1) < i.val by omega]; omega
  right_inv
    | .inl ⟨k, hk⟩ => by
      have hkne : k.val ≠ i.val := Fin.val_ne_iff.mpr hk
      by_cases h₁ : k.val < i.val
      · simp [splitPhi, h₁]
      · have hc := Fintype.card_pos (α := ι)
        simp [splitPhi, h₁, show ¬ k.val + (Fintype.card ι - 1) < i.val by omega,
          show ¬ k.val + (Fintype.card ι - 1) < i.val + Fintype.card ι by omega]
    | .inr a => by
      have h₁ : ¬ i.val + (branchOrderEquiv ι a).val < i.val := by omega
      have h₂ : i.val + (branchOrderEquiv ι a).val < i.val + Fintype.card ι := by
        have := (branchOrderEquiv ι a).isLt; omega
      simp [h₁, h₂]

/-- Evaluating `(t.splitLeaf i).leafAddr` on an unsplit leaf `.inl k` under `splitLeafSumEquiv`
recovers `t.leafAddr k.1`. -/
theorem leafAddr_splitLeafSumEquiv_symm_inl (t : ArityTree ι) (i : Fin t.numLeaves)
    (k : {k : Fin t.numLeaves // k ≠ i}) :
    (t.splitLeaf i).leafAddr ((splitLeafSumEquiv t i).symm (.inl k)) = t.leafAddr k.val := by
  by_cases hlt : k.val < i
  · have hidx : (splitLeafSumEquiv t i).symm (.inl k) =
        ⟨k.val.val, by
          rw [t.numLeaves_splitLeaf]; exact lt_of_lt_of_le k.val.isLt (Nat.le_add_right _ _)⟩ :=
      Fin.ext (by simp [splitLeafSumEquiv, splitPhi, hlt])
    rw [hidx, leafAddr_splitLeaf_of_lt hlt]
  · have hidx : (splitLeafSumEquiv t i).symm (.inl k) =
        ⟨k.val.val + (Fintype.card ι - 1), by
          rw [t.numLeaves_splitLeaf]; have := k.val.isLt; omega⟩ :=
      Fin.ext (by simp [splitLeafSumEquiv, splitPhi, hlt])
    have hk_gt : i.val + Fintype.card ι ≤ k.val.val + (Fintype.card ι - 1) := by
      have hne : k.val.val ≠ i.val := Fin.val_ne_iff.mpr k.property
      have hle : i.val ≤ k.val.val := le_of_not_gt hlt
      have hc := Fintype.card_pos (α := ι)
      omega
    rw [hidx, leafAddr_splitLeaf_of_gt hk_gt]
    simp

/-- Evaluating `(t.splitLeaf i).leafAddr` on a split child `.inr a` under `splitLeafSumEquiv`
yields `t.leafAddr i ++ [a]`. -/
theorem leafAddr_splitLeafSumEquiv_symm_inr (t : ArityTree ι) (i : Fin t.numLeaves) (a : ι) :
    (t.splitLeaf i).leafAddr ((splitLeafSumEquiv t i).symm (.inr a)) = t.leafAddr i ++ [a] :=
  leafAddr_splitLeaf_mid t i a

end NonemptySplit

end Splitting

/-! ### 3. Tree refinement, `SplitStar`, and common refinement `supTree` -/

section Refinement

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Tree refinement: `IsRefinement t₁ t₂` holds when every leaf address of `t₂` extends some leaf
address of `t₁`. -/
def IsRefinement (t₁ t₂ : ArityTree ι) : Prop := ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v

/-- Definitional expansion of `ArityTree.IsRefinement`. -/
theorem isRefinement_def (t₁ t₂ : ArityTree ι) :
    IsRefinement t₁ t₂ = ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v := by rfl

/-- Logical equivalence unfolding `ArityTree.IsRefinement`. -/
@[grind =] theorem isRefinement_iff {t₁ t₂ : ArityTree ι} :
    IsRefinement t₁ t₂ ↔ ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v := by rfl

/-- Tree refinement `ArityTree.IsRefinement` is reflexive. -/
theorem IsRefinement.refl (t : ArityTree ι) : IsRefinement t t :=
  fun v hv ↦ ⟨v, hv, List.prefix_refl v⟩

/-- Tree refinement `ArityTree.IsRefinement` is transitive. -/
theorem IsRefinement.trans {t₁ t₂ t₃ : ArityTree ι}
    (h₁₂ : IsRefinement t₁ t₂) (h₂₃ : IsRefinement t₂ t₃) : IsRefinement t₁ t₃ :=
  fun w hw ↦ let ⟨v, hv, hvw⟩ := h₂₃ w hw; let ⟨u, hu, huv⟩ := h₁₂ v hv; ⟨u, hu, huv.trans hvw⟩

/-- Every tree refines `.leaf`. -/
@[simp] theorem isRefinement_leaf_left (t : ArityTree ι) : IsRefinement .leaf t :=
  fun _ _ ↦ ⟨[], by simp, List.nil_prefix⟩

/-- Only `.leaf` is refined by `.leaf`. -/
@[simp] theorem isRefinement_leaf_right_iff {t : ArityTree ι} :
    IsRefinement t .leaf ↔ t = .leaf :=
  ⟨fun h ↦ let ⟨_, hu, hpre⟩ := h [] (by simp)
    nil_mem_leaves_iff.mp ((List.prefix_nil.mp hpre) ▸ hu),
   fun h ↦ h ▸ IsRefinement.refl .leaf⟩

/-- Grafting any subtree `sub` at leaf `i` of `t` yields a refinement of `t`. -/
theorem isRefinement_graftAtLeaf (t : ArityTree ι) (i : Fin t.numLeaves) (sub : ArityTree ι) :
    IsRefinement t (t.graftAtLeaf i sub) := by
  intro v hv; rw [leaves_graftAtLeaf] at hv; simp only [List.mem_append, List.mem_map] at hv
  rcases hv with (hv | ⟨_, _, rfl⟩) | hv
  · exact ⟨v, List.mem_of_mem_take hv, List.prefix_refl v⟩
  · exact ⟨t.leafAddr i, t.leafAddr_mem_leaves i, List.prefix_append _ _⟩
  · exact ⟨v, List.mem_of_mem_drop hv, List.prefix_refl v⟩

/-- Splitting leaf `i` of `t` via `ArityTree.splitLeaf` yields a refinement of `t`. -/
theorem isRefinement_splitLeaf (t : ArityTree ι) (i : Fin t.numLeaves) :
    IsRefinement t (t.splitLeaf i) := t.isRefinement_graftAtLeaf i corolla

/-- Simultaneous grafting `t.graftLeaves f` yields a refinement of `t`. -/
theorem isRefinement_graftLeaves (t : ArityTree ι) (f : Fin t.numLeaves → ArityTree ι) :
    IsRefinement t (t.graftLeaves f) := by
  intro v hv; rw [leaves_graftLeaves, List.mem_flatMap] at hv
  obtain ⟨i, _, hi⟩ := hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨t.leafAddr i, t.leafAddr_mem_leaves i, List.prefix_append _ _⟩

/-- Multi-step caret-splitting relation on `ArityTree ι`: `SplitStar t₁ t₂` holds when `t₂` is
obtained from `t₁` by zero or more single-leaf splits `ArityTree.splitLeaf`. -/
inductive SplitStar (t₁ : ArityTree ι) : ArityTree ι → Prop
  | refl : SplitStar t₁ t₁
  | step {t₂ : ArityTree ι} :
      SplitStar t₁ t₂ → (i : Fin t₂.numLeaves) → SplitStar t₁ (t₂.splitLeaf i)

/-- Multi-step caret splitting `ArityTree.SplitStar` is transitive. -/
theorem SplitStar.trans {t₁ t₂ t₃ : ArityTree ι}
    (h₁₂ : SplitStar t₁ t₂) (h₂₃ : SplitStar t₂ t₃) : SplitStar t₁ t₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ i ih => exact ih.step i

section NonemptyRefinement

variable [Nonempty ι]

/-- Childwise decomposition of `ArityTree.IsRefinement` on internal nodes. -/
@[simp] theorem isRefinement_node_node_iff {c₁ c₂ : ι → ArityTree ι} :
    IsRefinement (node c₁) (node c₂) ↔ ∀ a : ι, IsRefinement (c₁ a) (c₂ a) := by
  constructor
  · intro h a v hv
    obtain ⟨u, hu, huv⟩ := h (a :: v) (cons_mem_leaves_iff.mpr ⟨c₂, rfl, hv⟩)
    rcases u with _ | ⟨b, u'⟩
    · simp at hu
    · rw [cons_mem_leaves_iff] at hu
      obtain ⟨c, hc, hu'⟩ := hu
      obtain rfl := node_injective hc
      obtain rfl : b = a := by obtain ⟨w, hw⟩ := huv; exact (List.cons.inj hw).1
      exact ⟨u', hu', (List.cons_prefix_cons.mp huv).2⟩
  · intro h w hw
    rw [leaves_node, List.mem_flatMap] at hw
    obtain ⟨a, _, ha⟩ := hw; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, hu, huv⟩ := h a v hv
    exact ⟨a :: u, cons_mem_leaves_iff.mpr ⟨c₁, rfl, hu⟩, List.cons_prefix_cons.mpr ⟨rfl, huv⟩⟩

/-- Tree refinement `ArityTree.IsRefinement` is antisymmetric on nonempty alphabets. -/
theorem IsRefinement.antisymm {t₁ t₂ : ArityTree ι}
    (h₁₂ : IsRefinement t₁ t₂) (h₂₁ : IsRefinement t₂ t₁) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf => exact (isRefinement_leaf_right_iff.mp h₂₁).symm
  | node c₁ ih =>
    cases t₂ with
    | leaf => exact isRefinement_leaf_right_iff.mp h₁₂
    | node c₂ =>
      obtain hc₁₂ := isRefinement_node_node_iff.mp h₁₂
      obtain hc₂₁ := isRefinement_node_node_iff.mp h₂₁
      exact congrArg node (funext fun a ↦ ih a (hc₁₂ a) (hc₂₁ a))

/-- `t₂` refines `t₁` if and only if every internal-node path of `t₁` is an internal-node path of
`t₂`. -/
theorem isRefinement_iff_forall_isInternalPath {t₁ t₂ : ArityTree ι} :
    IsRefinement t₁ t₂ ↔ ∀ p : List ι, t₁.IsInternalPath p → t₂.IsInternalPath p := by
  induction t₁ generalizing t₂ with
  | leaf => simp
  | node c₁ ih =>
    cases t₂ with
    | leaf =>
      simp only [isRefinement_leaf_right_iff, node_ne_leaf, false_iff, not_forall]
      exact ⟨[], isInternalPath_node_nil c₁, isInternalPath_leaf []⟩
    | node c₂ =>
      rw [isRefinement_node_node_iff]
      simp_rw [ih]
      refine ⟨fun H p hp ↦ ?_, fun H a p hp ↦ ?_⟩
      · cases p with
        | nil => exact isInternalPath_node_nil c₂
        | cons a p' =>
          rw [isInternalPath_node_cons] at hp ⊢
          exact H a p' hp
      · simpa [isInternalPath_node_cons] using
          H (a :: p) (by simpa [isInternalPath_node_cons] using hp)

omit [Nonempty ι] in
private lemma graftAtLeaf_cast {t₁ t₂ : ArityTree ι} (h : t₁ = t₂) (i : Fin t₁.numLeaves)
    (sub : ArityTree ι) : t₁.graftAtLeaf i sub = t₂.graftAtLeaf (i.cast (by subst h; rfl)) sub := by
  subst h; rfl

omit [Nonempty ι] in
private lemma splitStar_update {c : ι → ArityTree ι} (a : ι) {s₁ s₂ : ArityTree ι}
    (h : SplitStar s₁ s₂) :
    SplitStar (.node (Function.update c a s₁)) (.node (Function.update c a s₂)) := by
  induction h with
  | refl => exact .refl
  | @step s' _ j ih =>
    let j' : Fin (Function.update c a s' a).numLeaves :=
      j.cast (congrArg ArityTree.numLeaves (Function.update_self a s' c).symm)
    have heq : node (Function.update c a (s'.splitLeaf j)) =
        (node (Function.update c a s')).splitLeaf
          ((nodeLeafEquiv (Function.update c a s')).symm ⟨a, j'⟩) := by
      rw [splitLeaf_def, splitLeaf_def, graftAtLeaf_node_symm, Function.update_idem]
      congr 1; funext b; by_cases hb : b = a
      · subst hb; simp only [Function.update_self]
        exact (graftAtLeaf_cast (Function.update_self b s' c) j' corolla).symm
      · simp [Function.update_of_ne hb]
    exact heq ▸ ih.step _

omit [Nonempty ι] in
private lemma splitStar_node_of_forall {c₁ c₂ : ι → ArityTree ι}
    (h : ∀ a : ι, SplitStar (c₁ a) (c₂ a)) : SplitStar (.node c₁) (.node c₂) := by
  classical
  have step_aux : ∀ S : Finset ι,
      SplitStar (.node c₁) (.node fun a ↦ if a ∈ S then c₂ a else c₁ a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using SplitStar.refl
    | @insert a S ha ih =>
      have h₁ : (fun b ↦ if b ∈ S then c₂ b else c₁ b) =
          Function.update (fun b ↦ if b ∈ S then c₂ b else c₁ b) a (c₁ a) := by
        ext b; by_cases hb : b = a
        · subst hb; simp [ha]
        · simp [Function.update_of_ne hb]
      have h₂ : (fun b ↦ if b ∈ insert a S then c₂ b else c₁ b) =
          Function.update (fun b ↦ if b ∈ S then c₂ b else c₁ b) a (c₂ a) := by
        ext b; by_cases hb : b = a
        · subst hb; simp
        · simp [Finset.mem_insert, hb]
      refine ih.trans ?_
      rw [h₁, h₂]
      exact splitStar_update a (h a)
  simpa using step_aux Finset.univ

private lemma splitStar_leaf_left (t : ArityTree ι) : SplitStar .leaf t := by
  induction t with
  | leaf => exact .refl
  | node c ih =>
    have h0 : SplitStar (.leaf : ArityTree ι) corolla :=
      SplitStar.refl.step ⟨0, (.leaf : ArityTree ι).numLeaves_pos⟩
    exact h0.trans (splitStar_node_of_forall ih)

/-- A tree `t₂` refines `t₁` (`ArityTree.IsRefinement t₁ t₂`) if and only if `t₂` is obtained from
`t₁` by a finite sequence of single-leaf splits (`ArityTree.SplitStar t₁ t₂`). -/
theorem isRefinement_iff_splitStar {t₁ t₂ : ArityTree ι} :
    IsRefinement t₁ t₂ ↔ SplitStar t₁ t₂ := by
  constructor
  · intro h
    induction t₁ generalizing t₂ with
    | leaf => exact splitStar_leaf_left t₂
    | node c₁ ih =>
      cases t₂ with
      | leaf => exact False.elim (by simpa using isRefinement_leaf_right_iff.mp h)
      | node c₂ => exact splitStar_node_of_forall fun a ↦ ih a (isRefinement_node_node_iff.mp h a)
  · intro h; induction h with
    | refl => exact IsRefinement.refl _
    | step _ i ih => exact ih.trans (isRefinement_splitLeaf _ i)

/-- Every refinement preserves or increases `numInternal`. -/
theorem IsRefinement.numInternal_le {t₁ t₂ : ArityTree ι} (h : IsRefinement t₁ t₂) :
    t₁.numInternal ≤ t₂.numInternal := by
  have hstar := isRefinement_iff_splitStar.mp h; clear h
  induction hstar with
  | refl => exact le_rfl
  | step _ i ih => rw [numInternal_splitLeaf]; exact Nat.le_succ_of_le ih

/-- Every refinement preserves or increases `numLeaves`. -/
theorem IsRefinement.numLeaves_le {t₁ t₂ : ArityTree ι} (h : IsRefinement t₁ t₂) :
    t₁.numLeaves ≤ t₂.numLeaves := by
  have h₁ := t₁.numLeaves_add_numInternal
  have h₂ := t₂.numLeaves_add_numInternal
  have hint := h.numInternal_le
  have hmul : Fintype.card ι * t₁.numInternal ≤ Fintype.card ι * t₂.numInternal :=
    Nat.mul_le_mul_left _ hint
  have hc := Fintype.card_pos (α := ι)
  nlinarith

end NonemptyRefinement

end Refinement

section SupTree

variable {ι : Type*}

/-- The least common refinement (superposition) of two `ι`-ary trees `t₁` and `t₂`. -/
def supTree : ArityTree ι → ArityTree ι → ArityTree ι
  | .leaf, t => t
  | .node c, .leaf => .node c
  | .node c₁, .node c₂ => .node fun a ↦ supTree (c₁ a) (c₂ a)

/-- Definitional expansion of `ArityTree.supTree`. -/
theorem supTree_def (t₁ t₂ : ArityTree ι) :
    supTree t₁ t₂ = match t₁, t₂ with
      | .leaf, t => t
      | .node c, .leaf => .node c
      | .node c₁, .node c₂ => .node fun a ↦ supTree (c₁ a) (c₂ a) := by
  cases t₁ <;> cases t₂ <;> rfl

/-- `.leaf` is a left identity for `ArityTree.supTree`. -/
@[simp, grind =] theorem supTree_leaf_left (t : ArityTree ι) : supTree .leaf t = t := by rfl

/-- `.leaf` is a right identity for `ArityTree.supTree`. -/
@[simp, grind =] theorem supTree_leaf_right (t : ArityTree ι) : supTree t .leaf = t := by
  cases t <;> rfl

/-- Nodewise recursion rule for `ArityTree.supTree`. -/
@[simp, grind =] theorem supTree_node_node (c₁ c₂ : ι → ArityTree ι) :
    supTree (.node c₁) (.node c₂) = .node fun a ↦ supTree (c₁ a) (c₂ a) := by rfl

/-- Superposition `ArityTree.supTree` is commutative. -/
theorem supTree_comm (t₁ t₂ : ArityTree ι) : supTree t₁ t₂ = supTree t₂ t₁ := by
  induction t₁ generalizing t₂ with
  | leaf => simp
  | node c₁ ih => cases t₂ with
    | leaf => rfl
    | node c₂ => simp [ih]

/-- Superposition `ArityTree.supTree` is idempotent. -/
@[simp] theorem supTree_idem (t : ArityTree ι) : supTree t t = t := by
  induction t with
  | leaf => rfl
  | node c ih => simp [ih]

/-- Internal paths of `supTree t₁ t₂` are the union of internal paths of `t₁` and `t₂`. -/
@[simp] theorem isInternalPath_supTree_iff (t₁ t₂ : ArityTree ι) (p : List ι) :
    (supTree t₁ t₂).IsInternalPath p ↔ t₁.IsInternalPath p ∨ t₂.IsInternalPath p := by
  induction t₁ generalizing t₂ p with
  | leaf => simp
  | node c₁ ih => cases t₂ with
    | leaf => simp
    | node c₂ => cases p with
      | nil => simp
      | cons a p' => simp [isInternalPath_node_cons, ih]

/-- The internal-vertex count of `supTree t₁ t₂` is bounded by `t₁.numInternal + t₂.numInternal`. -/
theorem numInternal_supTree_le [Fintype ι] (t₁ t₂ : ArityTree ι) :
    (supTree t₁ t₂).numInternal ≤ t₁.numInternal + t₂.numInternal := by
  induction t₁ generalizing t₂ with
  | leaf => simp
  | node c₁ ih => cases t₂ with
    | leaf => simp
    | node c₂ =>
      simp only [supTree_node_node, numInternal_node]
      have hsum : (∑ a : ι, (supTree (c₁ a) (c₂ a)).numInternal) ≤
          ∑ a : ι, ((c₁ a).numInternal + (c₂ a).numInternal) :=
        Finset.sum_le_sum fun a _ ↦ ih a (c₂ a)
      rw [Finset.sum_add_distrib] at hsum
      omega

section SupRefinement

variable [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- `ArityTree.supTree t₁ t₂` refines `t₁`. -/
theorem isRefinement_supTree_left (t₁ t₂ : ArityTree ι) : IsRefinement t₁ (supTree t₁ t₂) :=
  isRefinement_iff_forall_isInternalPath.mpr fun p hp ↦
    (isInternalPath_supTree_iff t₁ t₂ p).mpr (Or.inl hp)

/-- `ArityTree.supTree t₁ t₂` refines `t₂`. -/
theorem isRefinement_supTree_right (t₁ t₂ : ArityTree ι) : IsRefinement t₂ (supTree t₁ t₂) :=
  supTree_comm t₁ t₂ ▸ isRefinement_supTree_left t₂ t₁

/-- `ArityTree.supTree t₁ t₂` is the least upper bound of `t₁` and `t₂` under
`ArityTree.IsRefinement`. -/
theorem supTree_minimal {t₁ t₂ t₃ : ArityTree ι}
    (h₁ : IsRefinement t₁ t₃) (h₂ : IsRefinement t₂ t₃) : IsRefinement (supTree t₁ t₂) t₃ :=
  isRefinement_iff_forall_isInternalPath.mpr fun p hp ↦
    ((isInternalPath_supTree_iff t₁ t₂ p).mp hp).elim
      (isRefinement_iff_forall_isInternalPath.mp h₁ p)
      (isRefinement_iff_forall_isInternalPath.mp h₂ p)

end SupRefinement

end SupTree

/-! ### 4. Antichain completion, cone partitions, and `BinaryTree` bridges -/

section ConePartitions

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private lemma exists_tree_of_pairwise_addrIncomparable_aux (N : ℕ) (S : Finset (List ι))
    (hS : (S : Set (List ι)).Pairwise AddrIncomparable) (hN : ∀ u ∈ S, u.length ≤ N) :
    ∃ t : ArityTree ι, ∀ u ∈ S, u ∈ t.leaves := by
  induction N generalizing S with
  | zero =>
    refine ⟨.leaf, fun u hu ↦ ?_⟩
    have hlen := hN u hu; rw [Nat.le_zero, List.length_eq_zero_iff] at hlen; simp [hlen]
  | succ N ih =>
    by_cases hnil : [] ∈ S
    · refine ⟨.leaf, fun u hu ↦ ?_⟩
      by_cases hu_nil : u = []
      · simp [hu_nil]
      · exact False.elim ((addrIncomparable_iff.mp (hS hu hnil hu_nil)).2 List.nil_prefix)
    · have hpre_inc (a : ι) :
          ((S.preimage (a :: ·) List.cons_injective.injOn : Finset (List ι)) :
            Set (List ι)).Pairwise AddrIncomparable := fun u hu v hv huv ↦ by
        have hau : (a :: u) ∈ S := Finset.mem_preimage.mp hu
        have hav : (a :: v) ∈ S := Finset.mem_preimage.mp hv
        have hane : (a :: u) ≠ (a :: v) := fun h ↦ huv (List.cons.inj h).2
        simpa using addrIncomparable_append_left (w := [a]).mp (hS hau hav hane)
      choose c hc using fun a : ι ↦ ih _ (hpre_inc a) fun u hu ↦ by
        have hlen := hN (a :: u) (Finset.mem_preimage.mp hu); simp at hlen; omega
      refine ⟨.node c, fun u hu ↦ ?_⟩
      rcases u with _ | ⟨a, u'⟩
      · exact False.elim (hnil hu)
      · exact cons_mem_leaves_iff.mpr ⟨c, rfl,
          hc a u' ((Finset.mem_preimage (f := (a :: ·))).mpr hu)⟩

/-- **Antichain completion**: any finite set `S : Finset (List ι)` of pairwise
prefix-incomparable addresses can be extended to the leaf list of some `t : ArityTree ι`. -/
theorem exists_tree_of_pairwise_addrIncomparable {S : Finset (List ι)}
    (hS : (S : Set (List ι)).Pairwise AddrIncomparable) :
    ∃ t : ArityTree ι, ∀ u ∈ S, u ∈ t.leaves :=
  exists_tree_of_pairwise_addrIncomparable_aux (S.sup List.length) S hS fun _ hu ↦
    Finset.le_sup (f := List.length) hu

/-- The cardinality of `t.leaves.toFinset` equals `t.numLeaves`. -/
@[simp] theorem card_leaves_toFinset (t : ArityTree ι) :
    t.leaves.toFinset.card = t.numLeaves := by
  rw [List.toFinset_card_of_nodup t.nodup_leaves, t.length_leaves]

section NonemptyConePartitions

variable [Nonempty ι]

/-- An `ArityTree ι` is uniquely determined by the `Finset` of its leaf addresses. -/
theorem leaves_toFinset_injective :
    Function.Injective fun t : ArityTree ι ↦ t.leaves.toFinset := by
  intro t₁ t₂ h; change t₁.leaves.toFinset = t₂.leaves.toFinset at h
  refine IsRefinement.antisymm (fun v hv ↦ ⟨v, ?_, List.prefix_refl v⟩)
    (fun u hu ↦ ⟨u, ?_, List.prefix_refl u⟩)
  · exact List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr hv)
  · exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hu)

/-- **Cone-partition reconstruction**: every finite set `S : Finset (List ι)` of pairwise
prefix-incomparable addresses whose word cylinders cover `ℕ → ι` is the leaf-address set of a
unique `t : ArityTree ι`. -/
theorem exists_unique_tree_of_cone_partition {S : Finset (List ι)}
    (hS : (S : Set (List ι)).Pairwise AddrIncomparable)
    (hcov : (⋃ u ∈ S, PiNat.wordCylinder u) = Set.univ) :
    ∃! t : ArityTree ι, t.leaves.toFinset = S := by
  obtain ⟨t, ht⟩ := exists_tree_of_pairwise_addrIncomparable hS
  have ht_eq : t.leaves.toFinset = S := by
    ext v; rw [List.mem_toFinset]; refine ⟨fun hv ↦ ?_, fun hv ↦ ht v hv⟩
    obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := ι) v
    have hx_univ : x ∈ ⋃ u ∈ S, PiNat.wordCylinder u := hcov ▸ Set.mem_univ x
    obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp hx_univ
    by_cases huv : v = u
    · exact huv ▸ huS
    · have hdisj := disjoint_wordCylinder_iff_addrIncomparable.mpr
        (t.addrIncomparable_of_mem_leaves hv (ht u huS) huv)
      exact False.elim (Set.disjoint_left.mp hdisj hx hxu)
  exact ⟨t, ht_eq, fun _ ht' ↦ leaves_toFinset_injective (ht'.trans ht_eq.symm)⟩

end NonemptyConePartitions

end ConePartitions

section BinaryBridges

/-- `ArityTree.boolEquivBinaryTree` preserves and reflects `IsRefinement`. -/
theorem isRefinement_boolEquivBinaryTree_iff {t₁ t₂ : ArityTree Bool} :
    BinaryTree.IsRefinement (boolEquivBinaryTree t₁) (boolEquivBinaryTree t₂) ↔
      IsRefinement t₁ t₂ := by
  simp [BinaryTree.isRefinement_iff, isRefinement_iff]

/-- `ArityTree.boolEquivBinaryTree` commutes with `supTree`. -/
@[simp] theorem supTree_boolEquivBinaryTree (t₁ t₂ : ArityTree Bool) :
    boolEquivBinaryTree (supTree t₁ t₂) =
      BinaryTree.supTree (boolEquivBinaryTree t₁) (boolEquivBinaryTree t₂) := by
  induction t₁ generalizing t₂ with
  | leaf => simp
  | node c₁ ih => cases t₂ with
    | leaf => simp
    | node c₂ => simp [ih false, ih true]

end BinaryBridges

end PaperLib.ArityTree
