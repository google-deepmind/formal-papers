module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Count

import Mathlib.Data.List.Nodup

/-!
# Dewey Addresses, Multiset Labels, and Subtree Lookup on Ordered Trees

This module develops under standard Lean axioms root relabeling (`OrderedTree.relabelRoot`),
vertex-label multisets (`OrderedTree.labels`), pre-order Dewey address lists
(`OrderedTree.positions`), partial and totalized address-indexed subtree lookup
(`OrderedTree.subtreeAtPos?`, `OrderedTree.subtreeAtPos`), and address-indexed vertex labels
(`OrderedTree.labelAtPos`) on `OrderedTree α`.

## Main declarations

- `OrderedTree.relabelRoot`, `OrderedTree.relabelRoot_def`, `OrderedTree.relabelRoot_node`,
  `OrderedTree.label_relabelRoot`, `OrderedTree.children_relabelRoot`,
  `OrderedTree.relabelRoot_relabelRoot`, `OrderedTree.relabelRoot_label`,
  `OrderedTree.nodeCount_relabelRoot`: root relabeling and its structural invariants.
- `OrderedTree.labels`, `OrderedTree.labels_node`, `OrderedTree.labels_node_listSum`,
  `OrderedTree.labels_leaf`, `OrderedTree.label_mem_labels`, `OrderedTree.labels_relabelRoot`,
  `OrderedTree.erase_label_labels_node`, `OrderedTree.erase_labels_relabelRoot`,
  `OrderedTree.card_labels`: vertex-label multisets, root-erasure identities, and cardinality
  equality with `OrderedTree.nodeCount`.
- `OrderedTree.positions`, `OrderedTree.positions_node`, `OrderedTree.positions_leaf`,
  `OrderedTree.positions_relabelRoot`, `OrderedTree.nil_mem_positions`,
  `OrderedTree.cons_mem_positions_iff`, `OrderedTree.positions_nodup`,
  `OrderedTree.length_positions`, `OrderedTree.dropLast_mem_positions`,
  `OrderedTree.mem_positions_of_prefix`: pre-order lists of 0-indexed Dewey addresses from the
  root `[]`, duplicate-freeness, length equality with `OrderedTree.nodeCount`, and prefix closure.
- `OrderedTree.subtreeAtPos?`, `OrderedTree.subtreeAtPos?_nil`, `OrderedTree.subtreeAtPos?_cons`,
  `OrderedTree.subtreeAtPos`, `OrderedTree.subtreeAtPos_nil`,
  `OrderedTree.subtreeAtPos_cons_of_lt`, `OrderedTree.subtreeAtPos_relabelRoot_of_mem_of_ne_nil`,
  `OrderedTree.mem_positions_iff_isSome_subtreeAtPos?`, `OrderedTree.subtreeAtPos_append`,
  `OrderedTree.mem_positions_append_iff`, `OrderedTree.subtreeAtPos_mem_children_dropLast`:
  partial and totalized subtree lookup at Dewey addresses and path-concatenation laws.
- `OrderedTree.labelAtPos`, `OrderedTree.labelAtPos_def`, `OrderedTree.labelAtPos_nil`,
  `OrderedTree.labelAtPos_cons_of_lt`, `OrderedTree.labelAtPos_append`,
  `OrderedTree.multiset_map_labelAtPos_positions`,
  `OrderedTree.count_labels_eq_length_filter_positions`,
  `OrderedTree.mem_labels_iff_exists_mem_positions`,
  `OrderedTree.labelAtPos_mem_erase_label_of_ne_nil`, `OrderedTree.filter_positions_children`:
  address-indexed vertex labels, multiset reconstruction from `positions`, and direct-child
  address filtering.
- `OrderedTree.exists_deweyAddress_witness`: concrete non-vacuity and separation witness on
  `OrderedTree ℕ`.

## References

* Sherry H. F. Yan, Lihong Yang, Yunwei Huang, Xue Zhu, *Quasi-Stirling Permutations on
  Multisets*, arXiv:2106.04348 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace OrderedTree

variable {α : Type*}

private theorem mem_multiset_listSum {x : α} {L : List (Multiset α)} :
    x ∈ L.sum ↔ ∃ M ∈ L, x ∈ M := by
  induction L with
  | nil => simp
  | cons A As ih => simp [ih, or_and_right, exists_or]

/-! ### 1. Root Relabeling -/

/-- Replaces the root label of an ordered tree with `a` while keeping its children unchanged. -/
def relabelRoot (a : α) : OrderedTree α → OrderedTree α
  | .node _ cs => .node a cs

/-- Definitional characterization of `OrderedTree.relabelRoot`. -/
theorem relabelRoot_def (a : α) (T : OrderedTree α) :
    T.relabelRoot a = node a T.children := by
  cases T
  rfl

/-- Root relabeling on an explicit node `node l cs` replaces `l` with `a`. -/
@[simp, grind =]
theorem relabelRoot_node (a l : α) (cs : List (OrderedTree α)) :
    (node l cs).relabelRoot a = node a cs := by
  rw [relabelRoot]

/-- The root label of `T.relabelRoot a` is `a`. -/
@[simp, grind =]
theorem label_relabelRoot (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).label = a := by
  cases T
  rw [relabelRoot_node, label_node]

/-- Root relabeling preserves the direct child list of `T`. -/
@[simp, grind =]
theorem children_relabelRoot (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).children = T.children := by
  cases T
  rw [relabelRoot_node, children_node, children_node]

/-- Relabeling the root twice overwrites the first new label with the second. -/
@[simp]
theorem relabelRoot_relabelRoot (a b : α) (T : OrderedTree α) :
    (T.relabelRoot a).relabelRoot b = T.relabelRoot b := by
  cases T
  rw [relabelRoot_node, relabelRoot_node, relabelRoot_node]

/-- Relabeling the root of `T` with its own root label `T.label` recovers `T`. -/
@[simp]
theorem relabelRoot_label (T : OrderedTree α) :
    T.relabelRoot T.label = T := by
  cases T
  rw [label_node, relabelRoot_node]

/-- Root relabeling preserves the total vertex count `nodeCount`. -/
@[simp]
theorem nodeCount_relabelRoot (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).nodeCount = T.nodeCount := by
  cases T
  rw [relabelRoot_node, nodeCount_node, nodeCount_node]

/-! ### 2. Vertex Label Multisets -/

/-- Multiset of all vertex labels of an ordered tree. -/
def labels : OrderedTree α → Multiset α
  | .node lbl cs => lbl ::ₘ (Multiset.ofList (cs.map labels)).sum
termination_by t => sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem ‹_›
  simp_all only [node.sizeOf_spec]
  omega

/-- Recursive decomposition of `OrderedTree.labels` at a node via `Multiset.sum`. -/
@[simp, grind =]
theorem labels_node (lbl : α) (cs : List (OrderedTree α)) :
    (node lbl cs).labels = lbl ::ₘ (Multiset.ofList (cs.map labels)).sum := by
  rw [labels]

/-- Recursive decomposition of `OrderedTree.labels` at a node via `List.sum`. -/
theorem labels_node_listSum (lbl : α) (cs : List (OrderedTree α)) :
    (node lbl cs).labels = lbl ::ₘ (cs.map labels).sum := by
  rw [labels_node, Multiset.sum_coe]

/-- The label multiset of a single-vertex leaf `node lbl []` is `{lbl}`. -/
theorem labels_leaf (lbl : α) : (node lbl []).labels = {lbl} := by
  simp

/-- The root label of any ordered tree belongs to its label multiset. -/
theorem label_mem_labels (T : OrderedTree α) : T.label ∈ T.labels := by
  cases T
  simp

/-- Relabeling the root with `a` replaces one occurrence of `T.label` with `a` in `T.labels`. -/
theorem labels_relabelRoot [DecidableEq α] (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).labels = a ::ₘ T.labels.erase T.label := by
  cases T
  simp

/-- Erasing the root label `lbl` from `(node lbl cs).labels` leaves the sum of child label
multisets. -/
theorem erase_label_labels_node [DecidableEq α] (lbl : α) (cs : List (OrderedTree α)) :
    (node lbl cs).labels.erase lbl = (Multiset.ofList (cs.map labels)).sum := by
  simp

/-- Erasing the new root label `a` after `T.relabelRoot a` agrees with erasing `T.label` from
`T.labels`. -/
@[simp]
theorem erase_labels_relabelRoot [DecidableEq α] (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).labels.erase a = T.labels.erase T.label := by
  cases T
  simp

/-- The cardinality of the vertex-label multiset `T.labels` equals `T.nodeCount`. -/
@[simp]
theorem card_labels (T : OrderedTree α) : T.labels.card = T.nodeCount := by
  induction T with
  | node lbl cs ih =>
    simp only [labels_node, Multiset.card_cons, Multiset.sum_coe, nodeCount_node]
    have hcard : ∀ L : List (Multiset α), L.sum.card = (L.map Multiset.card).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons a as iha => simp [iha]
    rw [hcard, List.map_map, show List.map (Multiset.card ∘ labels) cs = cs.map nodeCount from
      List.map_congr_left ih]
    omega

/-! ### 3. Dewey Vertex Addresses -/

/-- Preorder list of Dewey addresses (0-indexed child paths from the root `[]`) of all vertices
in an ordered tree. -/
def positions : OrderedTree α → List (List ℕ)
  | .node _ cs => [] :: (cs.zipIdx.attach.flatMap fun x ↦ x.val.1.positions.map (x.val.2 :: ·))
termination_by t => sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.fst_mem_of_mem_zipIdx x.property)
  simp_all only [node.sizeOf_spec]
  omega

private theorem flatMap_attach_eq {β γ : Type*} (L : List β) (f : β → List γ) :
    (L.attach.flatMap fun x ↦ f x.val) = L.flatMap f := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.attach_cons, List.flatMap_map, ih]

/-- Recursive decomposition of `OrderedTree.positions` at a node via `List.zipIdx`. -/
@[simp, grind =]
theorem positions_node (lbl : α) (cs : List (OrderedTree α)) :
    (node lbl cs).positions =
      [] :: (cs.zipIdx.flatMap fun p ↦ p.1.positions.map (p.2 :: ·)) := by
  rw [positions]
  exact congrArg ([] :: ·) (flatMap_attach_eq cs.zipIdx fun p ↦ p.1.positions.map (p.2 :: ·))

/-- The Dewey address list of a single-vertex leaf `node lbl []` is `[[]]`. -/
theorem positions_leaf (lbl : α) : (node lbl []).positions = [[]] := by
  simp

/-- Root relabeling preserves the Dewey address list `positions`. -/
@[simp]
theorem positions_relabelRoot (a : α) (T : OrderedTree α) :
    (T.relabelRoot a).positions = T.positions := by
  cases T
  simp

/-- The root address `[]` belongs to `T.positions` for every ordered tree `T`. -/
@[simp]
theorem nil_mem_positions (T : OrderedTree α) : [] ∈ T.positions := by
  cases T
  simp

/-- A nonempty Dewey address `i :: p` belongs to `T.positions` iff `i < T.children.length` and
`p` belongs to `(T.children[i]).positions`. -/
@[simp]
theorem cons_mem_positions_iff (T : OrderedTree α) (i : ℕ) (p : List ℕ) :
    (i :: p) ∈ T.positions ↔ ∃ hi : i < T.children.length, p ∈ (T.children[i]).positions := by
  rcases T with ⟨lbl, cs⟩
  simp only [positions_node, children_node, List.mem_cons, reduceCtorEq, false_or,
    List.mem_flatMap, List.mem_map]
  refine ⟨?_, fun ⟨hi, hp⟩ ↦ ⟨(cs[i], i),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), p, hp, rfl⟩⟩
  rintro ⟨⟨c, idx⟩, hmem, q, hq, heq⟩
  injection heq with hidx hpq
  subst hidx hpq
  rcases List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hmem) with ⟨hi, rfl⟩
  exact ⟨hi, hq⟩

/-- The preorder list `T.positions` of Dewey addresses has no duplicate entries. -/
theorem positions_nodup (T : OrderedTree α) : T.positions.Nodup := by
  induction T with
  | node lbl cs ih =>
    rw [positions_node, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, not_exists, not_and]
      rintro ⟨c, idx⟩ _ q _ h
      exact nomatch h
    · rw [List.nodup_flatMap]
      refine ⟨fun ⟨c, idx⟩ hmem ↦
        (ih c (List.fst_mem_of_mem_zipIdx hmem)).map (fun _ _ h ↦ by injection h), ?_⟩
      have hnd : cs.zipIdx.Nodup := List.Nodup.of_map Prod.snd
        (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
      refine hnd.pairwise_of_forall_ne fun ⟨c₁, i₁⟩ h₁ ⟨c₂, i₂⟩ h₂ hne ↦ ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
      injection heq with hi _
      subst hi
      rw [List.mk_mem_zipIdx_iff_getElem?] at h₁ h₂
      exact hne (Prod.ext (Option.some.inj (h₁.symm.trans h₂)) rfl)

/-- The length of `T.positions` equals `T.nodeCount`. -/
@[simp]
theorem length_positions (T : OrderedTree α) : T.positions.length = T.nodeCount := by
  induction T with
  | node lbl cs ih =>
    simp only [positions_node, List.length_cons, List.length_flatMap, List.length_map,
      nodeCount_node]
    have hfst : List.map (fun p : OrderedTree α × ℕ ↦ p.1.positions.length) cs.zipIdx =
        (cs.zipIdx.map Prod.fst).map (fun c ↦ c.positions.length) := by
      rw [List.map_map]
      rfl
    rw [hfst, List.zipIdx_map_fst, List.map_congr_left ih]
    omega

/-- Dropping the last step of any valid Dewey address in `T.positions` yields a valid Dewey
address in `T.positions`. -/
theorem dropLast_mem_positions {T : OrderedTree α} {p : List ℕ} (hp : p ∈ T.positions) :
    p.dropLast ∈ T.positions := by
  induction p generalizing T with
  | nil => simp
  | cons i q ih =>
    rcases q with _ | ⟨j, q'⟩
    · simp
    · rcases (cons_mem_positions_iff T i (j :: q')).mp hp with ⟨hi, hjq⟩
      exact (cons_mem_positions_iff T i (j :: q').dropLast).mpr ⟨hi, ih hjq⟩

/-- Every prefix of a valid Dewey address in `T.positions` is a valid Dewey address in
`T.positions`. -/
theorem mem_positions_of_prefix {T : OrderedTree α} {u p : List ℕ}
    (h : u <+: p) (hp : p ∈ T.positions) : u ∈ T.positions := by
  induction u generalizing T p with
  | nil => exact nil_mem_positions T
  | cons i u' ih =>
    rcases h with ⟨q, rfl⟩
    rcases (cons_mem_positions_iff T i (u' ++ q)).mp hp with ⟨hi, hq⟩
    exact (cons_mem_positions_iff T i u').mpr ⟨hi, ih ⟨q, rfl⟩ hq⟩

/-! ### 4. Subtree Lookup at Dewey Addresses -/

/-- Partial subtree lookup at Dewey address `p`, returning `none` when `p` is out of bounds. -/
def subtreeAtPos? : OrderedTree α → List ℕ → Option (OrderedTree α)
  | T, [] => some T
  | .node _ cs, i :: p => (cs[i]?).bind (·.subtreeAtPos? p)

/-- Partial subtree lookup at the root address `[]` returns `some T`. -/
@[simp, grind =]
theorem subtreeAtPos?_nil (T : OrderedTree α) : T.subtreeAtPos? [] = some T := by
  rw [subtreeAtPos?]

/-- Partial subtree lookup at `i :: p` on `node lbl cs` binds `cs[i]?` with lookup at `p`. -/
@[simp, grind =]
theorem subtreeAtPos?_cons (lbl : α) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ) :
    (node lbl cs).subtreeAtPos? (i :: p) = (cs[i]?).bind (·.subtreeAtPos? p) := by
  rw [subtreeAtPos?]

/-- Totalized subtree lookup at Dewey address `p` (defaults to the current node out of bounds). -/
def subtreeAtPos : OrderedTree α → List ℕ → OrderedTree α
  | T, [] => T
  | .node lbl cs, i :: p =>
    match cs[i]? with
    | some c => c.subtreeAtPos p
    | none => .node lbl cs

/-- Totalized subtree lookup at the root address `[]` returns `T`. -/
@[simp, grind =]
theorem subtreeAtPos_nil (T : OrderedTree α) : T.subtreeAtPos [] = T := by
  rw [subtreeAtPos]

/-- Totalized subtree lookup at a valid child index `i < T.children.length` descends into
`T.children[i]`. -/
@[simp]
theorem subtreeAtPos_cons_of_lt (T : OrderedTree α) {i : ℕ} (hi : i < T.children.length)
    (p : List ℕ) : T.subtreeAtPos (i :: p) = (T.children[i]).subtreeAtPos p := by
  rcases T with ⟨lbl, cs⟩
  simp only [children_node] at hi
  simp [subtreeAtPos, List.getElem?_eq_getElem hi]

/-- Root relabeling leaves the subtree at every nonempty valid Dewey address unchanged. -/
theorem subtreeAtPos_relabelRoot_of_mem_of_ne_nil (a : α) {T : OrderedTree α} {p : List ℕ}
    (hp : p ∈ T.positions) (hne : p ≠ []) :
    (T.relabelRoot a).subtreeAtPos p = T.subtreeAtPos p := by
  rcases p with _ | ⟨i, q⟩
  · exact absurd rfl hne
  · rcases (cons_mem_positions_iff T i q).mp hp with ⟨hi, _⟩
    simp [hi]

/-- A Dewey address `p` belongs to `T.positions` iff `T.subtreeAtPos? p` is `some`. -/
theorem mem_positions_iff_isSome_subtreeAtPos? (T : OrderedTree α) (p : List ℕ) :
    p ∈ T.positions ↔ (T.subtreeAtPos? p).isSome := by
  induction p generalizing T with
  | nil => simp
  | cons i q ih =>
    rw [cons_mem_positions_iff]
    rcases T with ⟨lbl, cs⟩
    simp only [children_node, subtreeAtPos?_cons]
    cases hget : cs[i]? with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, iff_false, not_exists]
      intro hi _
      rw [List.getElem?_eq_getElem hi] at hget
      exact nomatch hget
    | some c =>
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
      simp only [Option.bind_some, ← ih]
      exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨hi, hq⟩⟩

/-- For any valid Dewey address `p ∈ T.positions`, looking up `p ++ q` equals looking up `q` in
`T.subtreeAtPos p`. -/
theorem subtreeAtPos_append {T : OrderedTree α} {p : List ℕ} (hp : p ∈ T.positions)
    (q : List ℕ) : T.subtreeAtPos (p ++ q) = (T.subtreeAtPos p).subtreeAtPos q := by
  induction p generalizing T with
  | nil => simp
  | cons i p' ih =>
    rcases (cons_mem_positions_iff T i p').mp hp with ⟨hi, hp'⟩
    simp [List.cons_append, hi, ih hp']

/-- For `u ∈ T.positions`, `u ++ q` is a valid Dewey address in `T` iff `q` is a valid Dewey
address in `T.subtreeAtPos u`. -/
theorem mem_positions_append_iff {T : OrderedTree α} {u : List ℕ} (hu : u ∈ T.positions)
    (q : List ℕ) : u ++ q ∈ T.positions ↔ q ∈ (T.subtreeAtPos u).positions := by
  induction u generalizing T with
  | nil => simp
  | cons i u' ih =>
    rcases (cons_mem_positions_iff T i u').mp hu with ⟨hi, hu'⟩
    simp [List.cons_append, hi, ih hu']

/-- Every non-root valid subtree `T.subtreeAtPos p` is a direct child of its parent subtree
`T.subtreeAtPos p.dropLast`. -/
theorem subtreeAtPos_mem_children_dropLast {T : OrderedTree α} {p : List ℕ}
    (hp : p ∈ T.positions) (hne : p ≠ []) :
    T.subtreeAtPos p ∈ (T.subtreeAtPos p.dropLast).children := by
  have hcat : p.dropLast ++ [p.getLast hne] = p := List.dropLast_append_getLast hne
  have hu : p.dropLast ∈ T.positions := dropLast_mem_positions hp
  have hmem : [p.getLast hne] ∈ (T.subtreeAtPos p.dropLast).positions := by
    rw [← mem_positions_append_iff hu, hcat]
    exact hp
  rcases (cons_mem_positions_iff (T.subtreeAtPos p.dropLast) (p.getLast hne) []).mp hmem with
    ⟨hi, _⟩
  have heq : T.subtreeAtPos p = ((T.subtreeAtPos p.dropLast).children)[p.getLast hne] := by
    conv_lhs => rw [← hcat]
    rw [subtreeAtPos_append hu, subtreeAtPos_cons_of_lt _ hi, subtreeAtPos_nil]
  rw [heq]
  exact List.getElem_mem hi

/-! ### 5. Address-Indexed Vertex Labels and Child Filtering -/

/-- Label of the vertex at Dewey address `p` (equal to the root label of `T.subtreeAtPos p`). -/
def labelAtPos (T : OrderedTree α) (p : List ℕ) : α :=
  (T.subtreeAtPos p).label

/-- Definitional characterization of `OrderedTree.labelAtPos`. -/
theorem labelAtPos_def (T : OrderedTree α) (p : List ℕ) :
    T.labelAtPos p = (T.subtreeAtPos p).label := by
  rw [labelAtPos]

/-- The vertex label at the root address `[]` is `T.label`. -/
@[simp, grind =]
theorem labelAtPos_nil (T : OrderedTree α) : T.labelAtPos [] = T.label := by
  rw [labelAtPos, subtreeAtPos_nil]

/-- At a valid child index `i < T.children.length`, `T.labelAtPos (i :: p)` equals
`(T.children[i]).labelAtPos p`. -/
@[simp]
theorem labelAtPos_cons_of_lt (T : OrderedTree α) {i : ℕ} (hi : i < T.children.length)
    (p : List ℕ) : T.labelAtPos (i :: p) = (T.children[i]).labelAtPos p := by
  simp [labelAtPos, hi]

/-- For `p ∈ T.positions`, the label at `p ++ q` in `T` equals the label at `q` in
`T.subtreeAtPos p`. -/
theorem labelAtPos_append {T : OrderedTree α} {p : List ℕ} (hp : p ∈ T.positions)
    (q : List ℕ) : T.labelAtPos (p ++ q) = (T.subtreeAtPos p).labelAtPos q := by
  simp [labelAtPos, subtreeAtPos_append hp]

/-- Mapping `T.labelAtPos` across `T.positions` recovers the vertex-label multiset `T.labels`. -/
theorem multiset_map_labelAtPos_positions (T : OrderedTree α) :
    Multiset.ofList (T.positions.map T.labelAtPos) = T.labels := by
  induction T with
  | node lbl cs ih =>
    simp only [positions_node, List.map_cons, labelAtPos_nil, label_node, List.map_flatMap,
      List.map_map, labels_node, Multiset.sum_coe]
    rw [← Multiset.cons_coe, Multiset.cons_inj_right]
    have hflat : ∀ (L : List (OrderedTree α × ℕ)) (g : OrderedTree α × ℕ → List α),
        Multiset.ofList (L.flatMap g) = (L.map (fun x ↦ Multiset.ofList (g x))).sum :=
      fun L g ↦ by
        induction L with
        | nil => simp
        | cons a as iha =>
          rw [List.flatMap_cons, ← Multiset.coe_add, iha, List.map_cons, List.sum_cons]
    refine (hflat cs.zipIdx _).trans ?_
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ h₂
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hi_cs : i < cs.length := by simpa using h₂
    exact (congrArg Multiset.ofList (List.map_congr_left fun q _ ↦
      labelAtPos_cons_of_lt (node lbl cs) hi_cs q)).trans (ih cs[i] (List.getElem_mem hi_cs))

/-- The multiplicity of `x` in `T.labels` equals the number of Dewey addresses `p ∈ T.positions`
with `T.labelAtPos p = x`. -/
theorem count_labels_eq_length_filter_positions [DecidableEq α] (T : OrderedTree α) (x : α) :
    T.labels.count x = (T.positions.filter (fun p ↦ decide (T.labelAtPos p = x))).length := by
  rw [← multiset_map_labelAtPos_positions, Multiset.coe_count]
  have hcnt : ∀ L : List (List ℕ),
      (L.map T.labelAtPos).count x = (L.filter fun p ↦ decide (T.labelAtPos p = x)).length :=
    fun L ↦ by
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases h : T.labelAtPos a = x <;> simp [h, eq_comm, ih]
  exact hcnt T.positions

/-- A label `x` belongs to `T.labels` iff `T.labelAtPos p = x` for some `p ∈ T.positions`. -/
theorem mem_labels_iff_exists_mem_positions (T : OrderedTree α) (x : α) :
    x ∈ T.labels ↔ ∃ p ∈ T.positions, T.labelAtPos p = x := by
  rw [← multiset_map_labelAtPos_positions, Multiset.mem_coe, List.mem_map]

/-- For every non-root valid Dewey address `p ∈ T.positions`, `T.labelAtPos p` lies in
`T.labels.erase T.label`. -/
theorem labelAtPos_mem_erase_label_of_ne_nil [DecidableEq α] {T : OrderedTree α} {p : List ℕ}
    (hp : p ∈ T.positions) (hne : p ≠ []) : T.labelAtPos p ∈ T.labels.erase T.label := by
  rcases T with ⟨lbl, cs⟩
  rcases p with _ | ⟨i, q⟩
  · exact absurd rfl hne
  · rcases (cons_mem_positions_iff (node lbl cs) i q).mp hp with ⟨hi, hq⟩
    simp only [children_node] at hi hq
    rw [labelAtPos_cons_of_lt (node lbl cs) hi, label_node, erase_label_labels_node,
      Multiset.sum_coe, mem_multiset_listSum]
    exact ⟨cs[i].labels, List.mem_map_of_mem (List.getElem_mem hi),
      (mem_labels_iff_exists_mem_positions _ _).mpr ⟨q, hq, rfl⟩⟩

/-- Filtering `T.positions` to direct child extensions `p ++ [i]` of `p ∈ T.positions` preserves
left-to-right child order. -/
theorem filter_positions_children (T : OrderedTree α) {p : List ℕ} (hp : p ∈ T.positions) :
    T.positions.filter
        (fun q ↦ decide (∃ i < (T.subtreeAtPos p).children.length, q = p ++ [i])) =
      (List.range (T.subtreeAtPos p).children.length).map (fun i ↦ p ++ [i]) := by
  induction p generalizing T with
  | nil =>
    rcases T with ⟨lbl, cs⟩
    simp only [subtreeAtPos_nil, children_node, List.nil_append, positions_node, List.filter_cons]
    have hnil : ¬ ∃ i < cs.length, ([] : List ℕ) = [i] := by
      rintro ⟨_, _, h⟩
      exact nomatch h
    simp only [hnil, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap]
    have hflat : (cs.zipIdx.flatMap fun x ↦
        (x.1.positions.map (x.2 :: ·)).filter (fun q ↦ decide (∃ i < cs.length, q = [i]))) =
        cs.zipIdx.flatMap (fun x ↦ [[x.2]]) := by
      refine List.flatMap_congr fun ⟨⟨cl, ccs⟩, idx⟩ hmem ↦ ?_
      rcases List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hmem) with
        ⟨hidx, _⟩
      rw [positions_node, List.map_cons, List.filter_cons]
      have hhead : ∃ i < cs.length, [idx] = [i] := ⟨idx, hidx, rfl⟩
      have htail :
          ((ccs.zipIdx.flatMap fun x ↦ x.1.positions.map (x.2 :: ·)).map (idx :: ·)).filter
            (fun q ↦ decide (∃ i < cs.length, q = [i])) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_map, List.mem_flatMap] at hq
        rcases hq with ⟨_, ⟨⟨_, _⟩, _, _, _, rfl⟩, rfl⟩
        simp
      simp only [hhead, decide_true, ↓reduceIte, htail]
    have hfl_eq : cs.zipIdx.flatMap (fun x ↦ [[x.2]]) = cs.zipIdx.map (fun x ↦ [x.2]) := by
      induction cs.zipIdx with
      | nil => rfl
      | cons a as iha => simp [iha]
    rw [hflat, hfl_eq]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  | cons idx₀ p' ih =>
    rcases (cons_mem_positions_iff T idx₀ p').mp hp with ⟨hi₀, hp'⟩
    rcases T with ⟨lbl, cs⟩
    simp only [children_node] at hi₀ hp'
    simp only [subtreeAtPos_cons_of_lt (node lbl cs) hi₀, children_node, List.cons_append,
      positions_node, List.filter_cons]
    let dlen : ℕ := (((cs[idx₀]'hi₀).subtreeAtPos p').children).length
    have hnil : decide (∃ i < ((cs[idx₀]'hi₀).subtreeAtPos p').children.length,
        ([] : List ℕ) = idx₀ :: (p' ++ [i])) = false := by
      simp
    rw [hnil]
    simp only [Bool.false_eq_true, ↓reduceIte, List.filter_flatMap]
    let P : List ℕ → Bool := fun q ↦ decide (∃ i < dlen, q = idx₀ :: (p' ++ [i]))
    have hcongr : (cs.zipIdx.flatMap fun x ↦ (x.1.positions.map (x.2 :: ·)).filter P) =
        cs.zipIdx.flatMap fun x ↦
          if x.2 = idx₀ then ((cs[idx₀]).positions.map (idx₀ :: ·)).filter P else [] := by
      refine List.flatMap_congr fun ⟨c, idx⟩ hmem ↦ ?_
      rw [List.mk_mem_zipIdx_iff_getElem?] at hmem
      by_cases heq : idx = idx₀
      · subst heq
        rcases Option.some.inj (hmem.symm.trans (List.getElem?_eq_getElem hi₀)) with rfl
        simp
      · simp only [heq, ↓reduceIte, List.filter_eq_nil_iff]
        intro q hq
        rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
        simp [P, heq]
    have hsel : ∀ (k : ℕ) (xs : List (OrderedTree α)) (L : List (List ℕ)),
        ((xs.zipIdx k).flatMap fun x ↦ if x.2 = idx₀ then L else []) =
          if k ≤ idx₀ ∧ idx₀ < k + xs.length then L else [] := fun k xs L ↦ by
      induction xs generalizing k with
      | nil => simp
      | cons a as iha =>
        rw [List.zipIdx_cons, List.flatMap_cons, iha (k + 1)]
        simp only [List.length_cons]
        by_cases hk : k = idx₀
        · subst hk
          have hn : ¬ (k + 1 ≤ k ∧ k < k + 1 + as.length) := by omega
          have hy : k ≤ k ∧ k < k + (as.length + 1) := by omega
          simp [hn, hy]
        · have heqv : (k + 1 ≤ idx₀ ∧ idx₀ < k + 1 + as.length) ↔
              (k ≤ idx₀ ∧ idx₀ < k + (as.length + 1)) := by
            omega
          simp [hk, heqv]
    change (cs.zipIdx.flatMap fun x ↦ (x.1.positions.map (x.2 :: ·)).filter P) = _
    rw [hcongr, hsel 0 cs]
    simp only [Nat.zero_le, Nat.zero_add, hi₀, and_self, ↓reduceIte, List.filter_map]
    have hflt : (cs[idx₀]).positions.filter (P ∘ (idx₀ :: ·)) =
        (cs[idx₀]).positions.filter (fun r ↦ decide (∃ i < dlen, r = p' ++ [i])) :=
      List.filter_congr fun r _ ↦ by simp [P]
    rw [hflt, ih (cs[idx₀]) hp', List.map_map]
    rfl

/-! ### 6. Concrete Non-Vacuity and Separation Witness -/

/-- Concrete positive and separation witness on `OrderedTree ℕ`: on the `4`-vertex tree
`node 10 [node 20 [], node 30 [node 40 []]]`, `positions` is duplicate-free, `card_labels`
matches `nodeCount = 4`, `subtreeAtPos?` returns `some (node 40 [])` with `labelAtPos = 40` at
the valid non-root address `[1, 0]`, and `subtreeAtPos?` returns `none` at the out-of-bounds
address `[2]`. -/
theorem exists_deweyAddress_witness :
    ∃ t : OrderedTree ℕ,
      t.positions.Nodup ∧
      t.labels.card = t.nodeCount ∧
      t.nodeCount = 4 ∧
      [1, 0] ∈ t.positions ∧
      t.subtreeAtPos? [1, 0] = some (node 40 []) ∧
      t.labelAtPos [1, 0] = 40 ∧
      [2] ∉ t.positions ∧
      t.subtreeAtPos? [2] = none := by
  let t : OrderedTree ℕ := node 10 [node 20 [], node 30 [node 40 []]]
  refine ⟨t, t.positions_nodup, t.card_labels, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t]
  · simp [t]
  · simp [t]
  · simp [t]
  · simp [t]

end OrderedTree
