module

public import PaperLib.Combinatorics.RecursiveTree.LeafHeight
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Label Functoriality, Maximum Out-Degree, Level Slices, and Level-Regular Ordered Trees

This module extends polymorphic rooted ordered trees `OrderedTree α` with functorial vertex-label
mapping (`OrderedTree.map`), maximum out-degree (`OrderedTree.maxDegree`), depth-indexed level
slices (`OrderedTree.levelNodes`, `OrderedTree.levelLabels`) with vertex-count decompositions and
exponential degree-depth upper bounds, and level-regular / complete `k`-ary tree predicates
(`OrderedTree.IsLevelRegular`, `OrderedTree.IsCompleteKAry`) with canonical constant-label
constructors (`OrderedTree.constLevelRegular`, `OrderedTree.constKAry`).

## Main declarations

- `OrderedTree.map`, `OrderedTree.mapList`, `OrderedTree.map_def`, `OrderedTree.map_node`,
  `OrderedTree.map_leaf`, `OrderedTree.map_id`, `OrderedTree.map_id'`, `OrderedTree.map_comp`,
  `OrderedTree.map_congr`: functorial label mapping and structural preservation lemmas.
- `OrderedTree.maxDegree`, `OrderedTree.maxDegreeList`, `OrderedTree.maxDegree_def`,
  `OrderedTree.length_children_le_maxDegree`, `OrderedTree.maxDegree_child_le_of_mem`,
  `OrderedTree.maxDegree_le_iff`, `OrderedTree.maxDegree_eq_zero_iff_isLeaf`: maximum out-degree.
- `OrderedTree.levelNodes`, `OrderedTree.levelLabels`, `OrderedTree.levelNodes_eq_nil_iff`,
  `OrderedTree.eq_of_forall_levelLabels_eq`, `OrderedTree.sum_length_levelNodes_eq_nodeCount`,
  `OrderedTree.sum_Icc_length_levelNodes_eq_nodeCount_sub_one`,
  `OrderedTree.length_levelNodes_le_pow_maxDegree`, `OrderedTree.nodeCount_sub_one_le_sum_Icc_pow`,
  `OrderedTree.nodeCount_le_exp`, `OrderedTree.nodeCount_sub_one_le_exp`: level slices, skeleton
  plus level-label extensionality, levelwise vertex sums, and exponential degree-depth bounds.
- `OrderedTree.IsLevelRegular`, `OrderedTree.IsCompleteKAry`, `OrderedTree.constLevelRegular`,
  `OrderedTree.constKAry`, `OrderedTree.exists_isCompleteKAry`,
  `OrderedTree.exists_isLevelRegular_not_isCompleteKAry`, `OrderedTree.exists_not_isLevelRegular`:
  level-regular and complete `k`-ary ordered trees, exact enumerative invariants, and witnesses.

## References

* Tatiana Brailovskaya, Miklós Z. Rácz, *Tree trace reconstruction using subtraces*,
  arXiv:2102.01541 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrderedTree

/-! ### 1. Functorial Label Mapping `OrderedTree.map` -/

section Map

variable {α β γ : Type*}

mutual
  /-- Functorial mapping of vertex labels along `f : α → β`, preserving the planar skeleton. -/
  def map (f : α → β) : OrderedTree α → OrderedTree β
    | .node l cs => .node (f l) (mapList f cs)

  /-- Auxiliary mapping of vertex labels across a list of child subtrees. -/
  def mapList (f : α → β) : List (OrderedTree α) → List (OrderedTree β)
    | [] => []
    | c :: cs => map f c :: mapList f cs
end

private theorem mapList_eq_map (f : α → β) :
    ∀ cs : List (OrderedTree α), mapList f cs = cs.map (OrderedTree.map f)
  | [] => rfl
  | c :: cs => by simp only [mapList, List.map_cons, mapList_eq_map f cs]

@[simp, grind =] theorem map_node (f : α → β) (l : α) (cs : List (OrderedTree α)) :
    (node l cs).map f = node (f l) (cs.map (OrderedTree.map f)) := by rw [map, mapList_eq_map]

/-- Characterization of `OrderedTree.map` in terms of `label` and `children`. -/
theorem map_def (f : α → β) (t : OrderedTree α) :
    t.map f = node (f t.label) (t.children.map (OrderedTree.map f)) := by
  rcases t with ⟨l, cs⟩; exact map_node f l cs

@[simp, grind =] theorem map_leaf (f : α → β) (l : α) : (node l []).map f = node (f l) [] := rfl

@[simp, grind =] theorem map_id (t : OrderedTree α) : t.map id = t := by
  induction t with
  | node l cs ih =>
    rw [map_node, id_eq]
    exact congrArg (node l) ((List.map_congr_left ih).trans (List.map_id cs))

/-- Mapping `fun x ↦ x` over an ordered tree returns the tree unchanged. -/
@[simp, grind =] theorem map_id' (t : OrderedTree α) : t.map (fun x ↦ x) = t := t.map_id

/-- Functorial composition law for `OrderedTree.map`. -/
theorem map_comp (g : β → γ) (f : α → β) (t : OrderedTree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | node l cs ih =>
    rw [map_node, map_node, map_node, List.map_map, Function.comp_apply]
    exact congrArg (node (g (f l))) (List.map_congr_left ih)

/-- Congruence for `OrderedTree.map`: functions agreeing on `t.preOrderLabels` yield equal trees. -/
theorem map_congr {f g : α → β} {t : OrderedTree α}
    (h : ∀ x ∈ t.preOrderLabels, f x = g x) : t.map f = t.map g := by
  induction t with
  | node l cs ih =>
    rw [map_node, map_node, h l (mem_preOrderLabels_node_iff.mpr (Or.inl rfl))]
    refine congrArg (node (g l)) (List.map_congr_left fun c hc ↦ ih c hc fun x hx ↦ ?_)
    exact h x (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hx⟩))

@[simp, grind =] theorem label_map (f : α → β) (t : OrderedTree α) :
    (t.map f).label = f t.label := by
  rcases t with ⟨l, cs⟩; rw [map_node, label_node, label_node]

@[simp, grind =] theorem children_map (f : α → β) (t : OrderedTree α) :
    (t.map f).children = t.children.map (OrderedTree.map f) := by
  rcases t with ⟨l, cs⟩; rw [map_node, children_node, children_node]

/-- Label mapping preserves total vertex count `nodeCount`. -/
@[simp, grind =] theorem nodeCount_map (f : α → β) (t : OrderedTree α) :
    (t.map f).nodeCount = t.nodeCount := by
  induction t with
  | node l cs ih =>
    rw [map_node, nodeCount_node, nodeCount_node, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left ih)

@[simp, grind =] theorem slotCount_map (f : α → β) (t : OrderedTree α) :
    (t.map f).slotCount = t.slotCount := by rw [slotCount_def, slotCount_def, nodeCount_map]

@[simp, grind =] theorem isLeaf_map_iff (f : α → β) (t : OrderedTree α) :
    (t.map f).IsLeaf ↔ t.IsLeaf := by rw [isLeaf_def, isLeaf_def, children_map, List.map_eq_nil_iff]

/-- Label mapping preserves the leaf count `numLeaves`. -/
@[simp, grind =] theorem numLeaves_map (f : α → β) (t : OrderedTree α) :
    (t.map f).numLeaves = t.numLeaves := by
  induction t with
  | node l cs ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp
    · rw [map_node, numLeaves_node_of_ne_nil (f l) (by simp),
        numLeaves_node_of_ne_nil l (List.cons_ne_nil c cs), List.map_map]
      exact congrArg List.sum (List.map_congr_left ih)

/-- Label mapping preserves the internal-vertex count `numNonleaves`. -/
@[simp, grind =] theorem numNonleaves_map (f : α → β) (t : OrderedTree α) :
    (t.map f).numNonleaves = t.numNonleaves := by
  induction t with
  | node l cs ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp
    · rw [map_node, numNonleaves_node_of_ne_nil (f l) (by simp),
        numNonleaves_node_of_ne_nil l (List.cons_ne_nil c cs), List.map_map]
      exact congrArg (1 + List.sum ·) (List.map_congr_left ih)

private theorem heightList_map (f : α → β) :
    ∀ cs : List (OrderedTree α), (∀ c ∈ cs, (c.map f).height = c.height) →
      heightList (cs.map (OrderedTree.map f)) = heightList cs
  | [], _ => by simp
  | c :: cs, ih => by
    rw [List.map_cons, heightList_cons, heightList_cons, ih c List.mem_cons_self,
      heightList_map f cs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- Label mapping preserves edge-length height `height`. -/
@[simp, grind =] theorem height_map (f : α → β) (t : OrderedTree α) :
    (t.map f).height = t.height := by
  induction t with
  | node l cs ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp
    · rw [map_node, height_node_of_ne_nil (f l) (by simp),
        height_node_of_ne_nil l (List.cons_ne_nil c cs), heightList_map f (c :: cs) ih]

/-- Label mapping commutes with depth-first pre-order traversal `preOrderLabels`. -/
@[simp, grind =] theorem preOrderLabels_map (f : α → β) (t : OrderedTree α) :
    (t.map f).preOrderLabels = t.preOrderLabels.map f := by
  induction t with
  | node l cs ih =>
    rw [map_node, preOrderLabels_node, preOrderLabels_node, List.map_cons]; congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih c List.mem_cons_self,
        ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

end Map

/-! ### 2. Maximum Out-Degree `OrderedTree.maxDegree` -/

section MaxDegree

variable {α β : Type*}

mutual
  /-- Maximum out-degree (number of direct children) over all vertices of a rooted ordered tree. -/
  def maxDegree : OrderedTree α → ℕ
    | .node _ cs => max cs.length (maxDegreeList cs)

  /-- Maximum out-degree across a list of ordered trees, defaulting to `0` on the empty list. -/
  def maxDegreeList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => max (maxDegree c) (maxDegreeList cs)
end

@[simp, grind =] theorem maxDegreeList_nil : maxDegreeList ([] : List (OrderedTree α)) = 0 := rfl

@[simp, grind =] theorem maxDegreeList_cons (c : OrderedTree α) (cs : List (OrderedTree α)) :
    maxDegreeList (c :: cs) = max c.maxDegree (maxDegreeList cs) := rfl

/-- Characterization of `OrderedTree.maxDegree` in terms of `children`. -/
theorem maxDegree_def (t : OrderedTree α) :
    t.maxDegree = max t.children.length (maxDegreeList t.children) := by rcases t; rfl

@[simp, grind =] theorem maxDegree_leaf (l : α) : (node l []).maxDegree = 0 := rfl

/-- Recursive unfolding of `OrderedTree.maxDegree` at `node l cs`. -/
theorem maxDegree_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).maxDegree = max cs.length (maxDegreeList cs) := rfl

/-- The root out-degree `t.children.length` never exceeds `t.maxDegree`. -/
theorem length_children_le_maxDegree (t : OrderedTree α) : t.children.length ≤ t.maxDegree := by
  rw [maxDegree_def]; exact Nat.le_max_left _ _

private theorem maxDegreeList_le_iff {cs : List (OrderedTree α)} {k : ℕ} :
    maxDegreeList cs ≤ k ↔ ∀ c ∈ cs, c.maxDegree ≤ k := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [maxDegreeList_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

/-- Every direct child `c ∈ t.children` has `c.maxDegree ≤ t.maxDegree`. -/
theorem maxDegree_child_le_of_mem {t c : OrderedTree α} (hc : c ∈ t.children) :
    c.maxDegree ≤ t.maxDegree := by
  rw [maxDegree_def t]
  exact Nat.le_trans (maxDegreeList_le_iff.mp le_rfl c hc) (Nat.le_max_right _ _)

/-- Recursive upper-bound characterization of `OrderedTree.maxDegree`: `t.maxDegree ≤ k` iff the
root has at most `k` children and every direct child has `maxDegree ≤ k`. -/
theorem maxDegree_le_iff {t : OrderedTree α} {k : ℕ} :
    t.maxDegree ≤ k ↔ t.children.length ≤ k ∧ ∀ c ∈ t.children, c.maxDegree ≤ k := by
  rw [maxDegree_def, Nat.max_le, maxDegreeList_le_iff]

/-- Label mapping preserves `maxDegree`. -/
@[simp, grind =] theorem maxDegree_map (f : α → β) (t : OrderedTree α) :
    (t.map f).maxDegree = t.maxDegree := by
  induction t with
  | node l cs ih =>
    rw [map_node, maxDegree_node, maxDegree_node, List.length_map]; congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      rw [List.map_cons, maxDegreeList_cons, maxDegreeList_cons, ih c List.mem_cons_self,
        ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- An ordered tree has maximum out-degree `0` iff it is a leaf. -/
theorem maxDegree_eq_zero_iff_isLeaf (t : OrderedTree α) : t.maxDegree = 0 ↔ t.IsLeaf := by
  rw [← Nat.le_zero, maxDegree_le_iff, Nat.le_zero, List.length_eq_zero_iff, isLeaf_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

end MaxDegree

/-! ### 3. Level-Slice Subtree and Label Lists and Exponential Vertex-Count Bounds -/

section LevelSlices

variable {α β : Type*}

/-- Left-to-right list of subtrees rooted at depth `ℓ` in an ordered tree `t`. -/
def levelNodes (t : OrderedTree α) : ℕ → List (OrderedTree α)
  | 0 => [t]
  | ℓ + 1 => (t.children.map (fun c ↦ c.levelNodes ℓ)).flatten

/-- Left-to-right list of vertex labels at depth `ℓ` in an ordered tree `t`. -/
def levelLabels (t : OrderedTree α) (ℓ : ℕ) : List α := (t.levelNodes ℓ).map label

/-- Definitional characterization of `OrderedTree.levelNodes`. -/
theorem levelNodes_def (t : OrderedTree α) (ℓ : ℕ) :
    t.levelNodes ℓ =
      match ℓ with
      | 0 => [t]
      | ℓ + 1 => (t.children.map (fun c ↦ c.levelNodes ℓ)).flatten := by cases ℓ <;> rfl

/-- Definitional characterization of `OrderedTree.levelLabels`. -/
theorem levelLabels_def (t : OrderedTree α) (ℓ : ℕ) :
    t.levelLabels ℓ = (t.levelNodes ℓ).map label := rfl

@[simp, grind =] theorem levelNodes_zero (t : OrderedTree α) : t.levelNodes 0 = [t] := rfl

@[simp, grind =] theorem levelNodes_node_succ (l : α) (cs : List (OrderedTree α)) (ℓ : ℕ) :
    (node l cs).levelNodes (ℓ + 1) = (cs.map (fun c ↦ c.levelNodes ℓ)).flatten := rfl

/-- A single-vertex leaf `node l []` has no vertices at positive depth `ℓ + 1`. -/
@[grind =] theorem levelNodes_leaf_succ (l : α) (ℓ : ℕ) : (node l []).levelNodes (ℓ + 1) = [] := rfl

@[simp, grind =] theorem levelLabels_zero (t : OrderedTree α) : t.levelLabels 0 = [t.label] := rfl

/-- Depth-`(ℓ + 1)` labels of `node l cs` concatenate the depth-`ℓ` label lists of `cs`. -/
theorem levelLabels_node_succ (l : α) (cs : List (OrderedTree α)) (ℓ : ℕ) :
    (node l cs).levelLabels (ℓ + 1) = (cs.map (fun c ↦ c.levelLabels ℓ)).flatten := by
  rw [levelLabels_def, levelNodes_node_succ, List.map_flatten, List.map_map]; rfl

@[simp, grind =] theorem length_levelLabels (t : OrderedTree α) (ℓ : ℕ) :
    (t.levelLabels ℓ).length = (t.levelNodes ℓ).length := List.length_map _

@[simp, grind =] theorem levelNodes_map (f : α → β) (t : OrderedTree α) (ℓ : ℕ) :
    (t.map f).levelNodes ℓ = (t.levelNodes ℓ).map (OrderedTree.map f) := by
  induction ℓ generalizing t with
  | zero => rfl
  | succ ℓ ih =>
    rcases t with ⟨l, cs⟩
    rw [map_node, levelNodes_node_succ, levelNodes_node_succ, List.map_flatten, List.map_map,
      List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun c _ ↦ ih c)

@[simp, grind =] theorem levelLabels_map (f : α → β) (t : OrderedTree α) (ℓ : ℕ) :
    (t.map f).levelLabels ℓ = (t.levelLabels ℓ).map f := by
  rw [levelLabels_def, levelNodes_map, List.map_map, levelLabels_def, List.map_map]
  exact List.map_congr_left fun s _ ↦ label_map f s

/-- At any depth `ℓ` strictly exceeding `t.height`, `t.levelNodes ℓ` is empty. -/
theorem levelNodes_eq_nil_of_height_lt {t : OrderedTree α} {ℓ : ℕ} (h : t.height < ℓ) :
    t.levelNodes ℓ = [] := by
  induction ℓ generalizing t with
  | zero => omega
  | succ ℓ ih =>
    rcases t with ⟨l, cs⟩
    rw [levelNodes_node_succ, List.flatten_eq_nil_iff]
    intro xs hxs; rcases List.mem_map.mp hxs with ⟨c, hc, rfl⟩
    have hlt := height_child_lt_of_mem (l := l) hc; exact ih (by omega)

private theorem exists_mem_height_eq_heightList :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → ∃ c ∈ cs, c.height = heightList cs
  | [], hcs => absurd rfl hcs
  | [d], _ => ⟨d, List.mem_cons_self, by simp⟩
  | d :: e :: es, _ => by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList (List.cons_ne_nil e es)
    rw [heightList_cons]
    by_cases h : heightList (e :: es) ≤ d.height
    · exact ⟨d, List.mem_cons_self, (Nat.max_eq_left h).symm⟩
    · exact ⟨m, List.mem_cons_of_mem d hm, by rw [hmeq, Nat.max_eq_right (by omega)]⟩

/-- At every depth `ℓ ≤ t.height`, `t.levelNodes ℓ` is nonempty. -/
theorem levelNodes_ne_nil_of_le_height {t : OrderedTree α} {ℓ : ℕ} (h : ℓ ≤ t.height) :
    t.levelNodes ℓ ≠ [] := by
  induction ℓ generalizing t with
  | zero => simp
  | succ ℓ ih =>
    rcases t with ⟨l, cs⟩
    have hcs : cs ≠ [] := by rintro rfl; simp at h
    obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList hcs
    rw [height_node_of_ne_nil l hcs, ← hmeq] at h
    have hm_ne : m.levelNodes ℓ ≠ [] := ih (by omega)
    rw [levelNodes_node_succ]
    exact fun hflat ↦ hm_ne (List.flatten_eq_nil_iff.mp hflat _ (List.mem_map.mpr ⟨m, hm, rfl⟩))

/-- `t.levelNodes ℓ` is empty iff `t.height < ℓ`. -/
@[simp, grind =] theorem levelNodes_eq_nil_iff {t : OrderedTree α} {ℓ : ℕ} :
    t.levelNodes ℓ = [] ↔ t.height < ℓ :=
  ⟨fun h ↦ Nat.lt_of_not_ge fun hle ↦ levelNodes_ne_nil_of_le_height hle h,
    levelNodes_eq_nil_of_height_lt⟩

private theorem eq_of_flatten_eq_of_map_length_eq {γ : Type*} :
    ∀ {xss yss : List (List γ)},
      xss.map List.length = yss.map List.length → xss.flatten = yss.flatten → xss = yss
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | xs :: xss, ys :: yss, hlen, hflat => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    obtain ⟨hhead, htail⟩ := List.append_inj (by simpa using hflat) hlen.1
    exact List.cons_eq_cons.mpr ⟨hhead, eq_of_flatten_eq_of_map_length_eq hlen.2 htail⟩

private theorem eq_list_of_map_unit_eq_and_levelLabels_eq :
    ∀ {cs₁ cs₂ : List (OrderedTree α)},
      (∀ c₁ ∈ cs₁, ∀ c₂ : OrderedTree α, c₁.map (fun _ ↦ ()) = c₂.map (fun _ ↦ ()) →
        (∀ ℓ, c₁.levelLabels ℓ = c₂.levelLabels ℓ) → c₁ = c₂) →
      cs₁.map (OrderedTree.map (fun _ ↦ ())) = cs₂.map (OrderedTree.map (fun _ ↦ ())) →
      (∀ ℓ, cs₁.map (fun c ↦ c.levelLabels ℓ) = cs₂.map (fun c ↦ c.levelLabels ℓ)) → cs₁ = cs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hskel, _ => by simp at hskel
  | _ :: _, [], _, hskel, _ => by simp at hskel
  | c₁ :: cs₁, c₂ :: cs₂, ih, hskel, hlev => by
    simp only [List.map_cons, List.cons.injEq] at hskel
    exact List.cons_eq_cons.mpr
      ⟨ih c₁ List.mem_cons_self c₂ hskel.1 fun ℓ ↦ (List.cons.inj (hlev ℓ)).1,
        eq_list_of_map_unit_eq_and_levelLabels_eq (fun d hd ↦ ih d (List.mem_cons_of_mem c₁ hd))
          hskel.2 fun ℓ ↦ (List.cons.inj (hlev ℓ)).2⟩

/-- Two ordered trees with the same `Unit` skeleton and identical label lists at every depth `ℓ`
are equal. -/
theorem eq_of_forall_levelLabels_eq {t₁ t₂ : OrderedTree α}
    (hskel : t₁.map (fun _ ↦ ()) = t₂.map (fun _ ↦ ()))
    (hlev : ∀ ℓ, t₁.levelLabels ℓ = t₂.levelLabels ℓ) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | node l₁ cs₁ ih =>
    rcases t₂ with ⟨l₂, cs₂⟩
    have hl : l₁ = l₂ := by simpa using hlev 0
    subst hl
    have hcs_skel :
        cs₁.map (OrderedTree.map (fun _ ↦ ())) = cs₂.map (OrderedTree.map (fun _ ↦ ())) := by
      simpa using hskel
    congr 1
    refine eq_list_of_map_unit_eq_and_levelLabels_eq ih hcs_skel fun ℓ ↦ ?_
    refine eq_of_flatten_eq_of_map_length_eq ?_
      (by simpa only [levelLabels_node_succ] using hlev (ℓ + 1))
    have hlen : ∀ cs : List (OrderedTree α),
        (cs.map (fun c ↦ c.levelLabels ℓ)).map List.length =
          (cs.map (OrderedTree.map (fun _ ↦ ()))).map (fun u ↦ (u.levelNodes ℓ).length) := by
      intro cs; rw [List.map_map, List.map_map]
      exact List.map_congr_left fun c _ ↦ by simp [Function.comp_apply]
    rw [hlen cs₁, hlen cs₂, hcs_skel]

private theorem length_flatten_map {β γ : Type*} (f : β → List γ) :
    ∀ l : List β, (l.map f).flatten.length = (l.map fun x ↦ (f x).length).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      length_flatten_map f xs]

private theorem sum_finset_list_map {ι β : Type*} (s : Finset ι) (f : ι → β → ℕ) :
    ∀ l : List β, ∑ i ∈ s, (l.map (f i)).sum = (l.map fun x ↦ ∑ i ∈ s, f i x).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_finset_list_map s f xs]

private theorem sum_length_levelNodes_eq_nodeCount_of_height_le {t : OrderedTree α} {N : ℕ}
    (hN : t.height ≤ N) :
    ∑ ℓ ∈ Finset.range (N + 1), (t.levelNodes ℓ).length = t.nodeCount := by
  induction N generalizing t with
  | zero =>
    have hnc := (isLeaf_iff_nodeCount_eq_one t).mp
      ((height_eq_zero_iff_isLeaf t).mp (Nat.eq_zero_of_le_zero hN))
    simp [hnc]
  | succ N ih =>
    rcases t with ⟨l, cs⟩
    rw [Finset.sum_range_succ', levelNodes_zero, List.length_singleton, Nat.add_comm,
      nodeCount_node]
    congr 1; simp only [levelNodes_node_succ, length_flatten_map]; rw [sum_finset_list_map]
    refine congrArg List.sum (List.map_congr_left fun c hc ↦ ih ?_)
    have hlt := height_child_lt_of_mem (l := l) hc; omega

/-- Summing `(t.levelNodes ℓ).length` over `0 ≤ ℓ ≤ t.height` equals `t.nodeCount`. -/
theorem sum_length_levelNodes_eq_nodeCount (t : OrderedTree α) :
    ∑ ℓ ∈ Finset.range (t.height + 1), (t.levelNodes ℓ).length = t.nodeCount :=
  sum_length_levelNodes_eq_nodeCount_of_height_le le_rfl

private theorem range_succ_eq_insert_zero_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private theorem sum_Icc_length_levelNodes_eq_nodeCount_sub_one_of_height_le {t : OrderedTree α}
    {N : ℕ} (hN : t.height ≤ N) :
    ∑ ℓ ∈ Finset.Icc 1 N, (t.levelNodes ℓ).length = t.nodeCount - 1 := by
  have htot := sum_length_levelNodes_eq_nodeCount_of_height_le hN
  rw [range_succ_eq_insert_zero_Icc, Finset.sum_insert (by simp), levelNodes_zero,
    List.length_singleton] at htot
  omega

/-- Summing `(t.levelNodes ℓ).length` over `1 ≤ ℓ ≤ t.height` equals `t.nodeCount - 1`. -/
theorem sum_Icc_length_levelNodes_eq_nodeCount_sub_one (t : OrderedTree α) :
    ∑ ℓ ∈ Finset.Icc 1 t.height, (t.levelNodes ℓ).length = t.nodeCount - 1 :=
  sum_Icc_length_levelNodes_eq_nodeCount_sub_one_of_height_le le_rfl

private theorem sum_map_le_length_mul {β : Type*} (f : β → ℕ) (M : ℕ) :
    ∀ l : List β, (∀ x ∈ l, f x ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := sum_map_le_length_mul f M xs fun y hy ↦ h y (List.mem_cons_of_mem x hy); omega

/-- Degree-power upper bound: `(t.levelNodes ℓ).length ≤ t.maxDegree ^ ℓ`. -/
theorem length_levelNodes_le_pow_maxDegree (t : OrderedTree α) (ℓ : ℕ) :
    (t.levelNodes ℓ).length ≤ t.maxDegree ^ ℓ := by
  induction ℓ generalizing t with
  | zero => simp
  | succ ℓ ih =>
    rcases t with ⟨l, cs⟩; rw [levelNodes_node_succ, length_flatten_map, pow_succ']
    have hch : ∀ c ∈ cs, (c.levelNodes ℓ).length ≤ (node l cs).maxDegree ^ ℓ := fun c hc ↦
      Nat.le_trans (ih c) (Nat.pow_le_pow_left (maxDegree_child_le_of_mem (t := node l cs) hc) ℓ)
    exact Nat.le_trans (sum_map_le_length_mul _ _ cs hch)
      (Nat.mul_le_mul_right _ (length_children_le_maxDegree (node l cs)))

/-- If `t.maxDegree ≤ k`, then `(t.levelNodes ℓ).length ≤ k ^ ℓ` at every depth `ℓ`. -/
theorem length_levelNodes_le_pow_of_maxDegree_le {t : OrderedTree α} {k : ℕ}
    (hk : t.maxDegree ≤ k) (ℓ : ℕ) : (t.levelNodes ℓ).length ≤ k ^ ℓ :=
  Nat.le_trans (t.length_levelNodes_le_pow_maxDegree ℓ) (Nat.pow_le_pow_left hk ℓ)

/-- Geometric-sum upper bound on non-root vertices: whenever `t.maxDegree ≤ k` and `t.height ≤ d`,
`t.nodeCount - 1 ≤ ∑ ℓ ∈ Finset.Icc 1 d, k ^ ℓ`. -/
theorem nodeCount_sub_one_le_sum_Icc_pow {t : OrderedTree α} {k d : ℕ}
    (hk : t.maxDegree ≤ k) (hd : t.height ≤ d) :
    t.nodeCount - 1 ≤ ∑ ℓ ∈ Finset.Icc 1 d, k ^ ℓ := by
  rw [← sum_Icc_length_levelNodes_eq_nodeCount_sub_one_of_height_le hd]
  exact Finset.sum_le_sum fun ℓ _ ↦ length_levelNodes_le_pow_of_maxDegree_le hk ℓ

private theorem sum_range_pow_le_add_one_pow (k : ℕ) :
    ∀ d : ℕ, ∑ ℓ ∈ Finset.range (d + 1), k ^ ℓ ≤ (k + 1) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ', pow_zero]
    have hmul : ∑ ℓ ∈ Finset.range (d + 1), k ^ (ℓ + 1) =
        k * ∑ ℓ ∈ Finset.range (d + 1), k ^ ℓ := by simp only [pow_succ', Finset.mul_sum]
    have h1 : 1 ≤ (k + 1) ^ d := Nat.one_le_pow d (k + 1) (Nat.succ_pos k)
    have hpow : (k + 1) ^ (d + 1) = k * (k + 1) ^ d + (k + 1) ^ d := by
      rw [pow_succ', Nat.add_mul, Nat.one_mul]
    have hk_le := Nat.mul_le_mul_left k (sum_range_pow_le_add_one_pow k d); omega

/-- Exponential vertex-count upper bound: whenever `t.maxDegree ≤ k` and `t.height ≤ d`,
`(t.nodeCount : ℝ) ≤ Real.exp (2 * (k : ℝ) * (d : ℝ))`. -/
theorem nodeCount_le_exp {t : OrderedTree α} {k d : ℕ}
    (hk : t.maxDegree ≤ k) (hd : t.height ≤ d) :
    (t.nodeCount : ℝ) ≤ Real.exp (2 * (k : ℝ) * (d : ℝ)) := by
  have hsum : t.nodeCount ≤ (k + 1) ^ d := by
    rw [← sum_length_levelNodes_eq_nodeCount_of_height_le hd]
    exact (Finset.sum_le_sum fun ℓ _ ↦ length_levelNodes_le_pow_of_maxDegree_le hk ℓ).trans
      (sum_range_pow_le_add_one_pow k d)
  have hnat : (t.nodeCount : ℝ) ≤ (((k + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hsum
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hnat
  have hpow : ((k : ℝ) + 1) ^ d ≤ Real.exp (k : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (k : ℝ)) d
  rw [← Real.exp_natCast_mul] at hpow
  have hmono : (d : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * (d : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  exact hnat.trans (hpow.trans (Real.exp_le_exp.mpr hmono))

/-- Exponential non-root vertex-count upper bound: whenever `t.maxDegree ≤ k` and `t.height ≤ d`,
`((t.nodeCount - 1 : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * (d : ℝ))`. -/
theorem nodeCount_sub_one_le_exp {t : OrderedTree α} {k d : ℕ}
    (hk : t.maxDegree ≤ k) (hd : t.height ≤ d) :
    ((t.nodeCount - 1 : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * (d : ℝ)) :=
  (by exact_mod_cast Nat.sub_le t.nodeCount 1 : ((t.nodeCount - 1 : ℕ) : ℝ) ≤ t.nodeCount).trans
    (nodeCount_le_exp hk hd)

end LevelSlices

/-! ### 4. Level-Regular Ordered Trees and Complete `k`-Ary Trees -/

section LevelRegular

variable {α β : Type*}

/-- Predicate asserting that `t` is level-regular with degree profile `K = [k₀, …, k_{d-1}]`: every
vertex at depth `ℓ < K.length` has out-degree `K[ℓ]`, and every vertex at depth `K.length` is a
leaf. -/
def IsLevelRegular : List ℕ → OrderedTree α → Prop
  | [], t => t.children = []
  | k :: ks, t => t.children.length = k ∧ ∀ c ∈ t.children, IsLevelRegular ks c

/-- Predicate asserting that `t` is a complete `k`-ary ordered tree of depth `d`, i.e.,
level-regular with constant degree profile `List.replicate d k`. -/
def IsCompleteKAry (k d : ℕ) (t : OrderedTree α) : Prop := t.IsLevelRegular (List.replicate d k)

/-- Definitional characterization of `OrderedTree.IsLevelRegular`. -/
theorem isLevelRegular_def (K : List ℕ) (t : OrderedTree α) :
    t.IsLevelRegular K ↔
      match K with
      | [] => t.children = []
      | k :: ks => t.children.length = k ∧ ∀ c ∈ t.children, c.IsLevelRegular ks := by
  cases K <;> rfl

@[simp, grind =] theorem isLevelRegular_nil_iff (t : OrderedTree α) :
    t.IsLevelRegular [] ↔ t.children = [] := Iff.rfl

@[simp, grind =] theorem isLevelRegular_cons_iff (k : ℕ) (ks : List ℕ) (t : OrderedTree α) :
    t.IsLevelRegular (k :: ks) ↔
      t.children.length = k ∧ ∀ c ∈ t.children, c.IsLevelRegular ks := Iff.rfl

/-- Computable decidability of `OrderedTree.IsLevelRegular`. -/
instance instDecidableIsLevelRegular :
    ∀ (K : List ℕ) (t : OrderedTree α), Decidable (t.IsLevelRegular K)
  | [], t => decidable_of_iff (t.children = []) Iff.rfl
  | k :: ks, t =>
    let _ : DecidablePred (IsLevelRegular (α := α) ks) := instDecidableIsLevelRegular ks
    decidable_of_iff (t.children.length = k ∧ ∀ c ∈ t.children, c.IsLevelRegular ks) Iff.rfl

@[simp, grind =] theorem isLevelRegular_map_iff (f : α → β) (K : List ℕ) (t : OrderedTree α) :
    (t.map f).IsLevelRegular K ↔ t.IsLevelRegular K := by
  induction K generalizing t with
  | nil => rw [isLevelRegular_nil_iff, isLevelRegular_nil_iff, children_map, List.map_eq_nil_iff]
  | cons k ks ih =>
    rw [isLevelRegular_cons_iff, isLevelRegular_cons_iff, children_map, List.length_map,
      List.forall_mem_map]
    exact and_congr Iff.rfl (forall_congr' fun c ↦ imp_congr_right fun _ ↦ ih c)

/-- Definitional characterization of `OrderedTree.IsCompleteKAry`. -/
theorem isCompleteKAry_def (k d : ℕ) (t : OrderedTree α) :
    t.IsCompleteKAry k d ↔ t.IsLevelRegular (List.replicate d k) := Iff.rfl

/-- Computable decidability of `OrderedTree.IsCompleteKAry`. -/
instance instDecidableIsCompleteKAry (k d : ℕ) (t : OrderedTree α) :
    Decidable (t.IsCompleteKAry k d) :=
  inferInstanceAs (Decidable (t.IsLevelRegular (List.replicate d k)))

@[simp, grind =] theorem isCompleteKAry_zero_iff (k : ℕ) (t : OrderedTree α) :
    t.IsCompleteKAry k 0 ↔ t.children = [] := Iff.rfl

/-- Recursive characterization of `IsCompleteKAry` at depth `d + 1`. -/
theorem isCompleteKAry_succ_iff (k d : ℕ) (t : OrderedTree α) :
    t.IsCompleteKAry k (d + 1) ↔
      t.children.length = k ∧ ∀ c ∈ t.children, c.IsCompleteKAry k d := by
  simp [isCompleteKAry_def, List.replicate_succ]

@[simp, grind =] theorem isCompleteKAry_map_iff (f : α → β) (k d : ℕ) (t : OrderedTree α) :
    (t.map f).IsCompleteKAry k d ↔ t.IsCompleteKAry k d := by
  rw [isCompleteKAry_def, isCompleteKAry_def, isLevelRegular_map_iff]

/-- Canonical level-regular ordered tree with degree profile `K` and constant vertex label `a`. -/
def constLevelRegular (a : α) : List ℕ → OrderedTree α
  | [] => node a []
  | k :: ks => node a (List.replicate k (constLevelRegular a ks))

/-- Definitional characterization of `OrderedTree.constLevelRegular`. -/
theorem constLevelRegular_def (a : α) (K : List ℕ) :
    constLevelRegular a K =
      match K with
      | [] => node a []
      | k :: ks => node a (List.replicate k (constLevelRegular a ks)) := by cases K <;> rfl

@[simp, grind =] theorem constLevelRegular_nil (a : α) : constLevelRegular a [] = node a [] := rfl

@[simp, grind =] theorem constLevelRegular_cons (a : α) (k : ℕ) (ks : List ℕ) :
    constLevelRegular a (k :: ks) = node a (List.replicate k (constLevelRegular a ks)) := rfl

/-- `constLevelRegular a K` satisfies `IsLevelRegular K`. -/
@[simp] theorem isLevelRegular_constLevelRegular (a : α) (K : List ℕ) :
    (constLevelRegular a K).IsLevelRegular K := by
  induction K with
  | nil => simp
  | cons k ks ih =>
    simp only [constLevelRegular_cons, isLevelRegular_cons_iff, children_node,
      List.length_replicate, true_and]
    exact fun c hc ↦ (List.eq_of_mem_replicate hc) ▸ ih

/-- Canonical complete `k`-ary ordered tree of depth `d` with constant vertex label `a`. -/
def constKAry (a : α) (k d : ℕ) : OrderedTree α := constLevelRegular a (List.replicate d k)

/-- Definitional characterization of `OrderedTree.constKAry`. -/
theorem constKAry_def (a : α) (k d : ℕ) :
    constKAry a k d = constLevelRegular a (List.replicate d k) := rfl

@[simp, grind =] theorem constKAry_zero (a : α) (k : ℕ) : constKAry a k 0 = node a [] := rfl

/-- At depth `d + 1`, `constKAry a k (d + 1)` attaches `k` copies of `constKAry a k d` under `a`. -/
theorem constKAry_succ (a : α) (k d : ℕ) :
    constKAry a k (d + 1) = node a (List.replicate k (constKAry a k d)) := by
  rw [constKAry_def, List.replicate_succ, constLevelRegular_cons, ← constKAry_def]

/-- `constKAry a k d` satisfies `IsCompleteKAry k d`. -/
@[simp] theorem isCompleteKAry_constKAry (a : α) (k d : ℕ) :
    (constKAry a k d).IsCompleteKAry k d :=
  isLevelRegular_constLevelRegular a (List.replicate d k)

/-- Every `K`-level-regular ordered tree has edge-length height at most `K.length`. -/
theorem IsLevelRegular.height_le {K : List ℕ} {t : OrderedTree α} (h : t.IsLevelRegular K) :
    t.height ≤ K.length := by
  induction K generalizing t with
  | nil =>
    rw [(height_eq_zero_iff_isLeaf t).mpr ((isLeaf_def t).mpr ((isLevelRegular_nil_iff t).mp h))]
    exact Nat.zero_le _
  | cons k ks ih =>
    rcases t with ⟨l, _ | ⟨c, cs⟩⟩
    · simp
    · obtain ⟨_, hcs⟩ := (isLevelRegular_cons_iff k ks (node l (c :: cs))).mp h
      obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList (List.cons_ne_nil c cs)
      have hm_le := ih (hcs m hm)
      rw [height_node_of_ne_nil l (List.cons_ne_nil c cs), ← hmeq, List.length_cons]; omega

private theorem sum_replicate_nat : ∀ r m : ℕ, (List.replicate r m).sum = r * m
  | 0, _ => by simp
  | r + 1, m => by
    simp only [List.replicate_succ, List.sum_cons, sum_replicate_nat r m, Nat.succ_mul]; omega

/-- In a `K`-level-regular tree `t`, `(t.levelNodes ℓ).length = (K.take ℓ).prod` whenever
`ℓ ≤ K.length`. -/
theorem IsLevelRegular.length_levelNodes {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) {ℓ : ℕ} (hℓ : ℓ ≤ K.length) :
    (t.levelNodes ℓ).length = (K.take ℓ).prod := by
  induction ℓ generalizing K t with
  | zero => simp
  | succ ℓ ih =>
    rcases K with _ | ⟨k, ks⟩
    · simp at hℓ
    · rcases t with ⟨l, cs⟩
      obtain ⟨hlen, hcs⟩ := (isLevelRegular_cons_iff k ks (node l cs)).mp h
      rw [List.length_cons] at hℓ
      rw [levelNodes_node_succ, length_flatten_map, List.take_succ_cons, List.prod_cons]
      have hmap : cs.map (fun c ↦ (c.levelNodes ℓ).length) = List.replicate k (ks.take ℓ).prod := by
        rw [List.eq_replicate_iff, List.length_map]
        refine ⟨hlen, fun x hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact ih (hcs c hc) (by omega)
      rw [hmap, sum_replicate_nat]

/-- In a complete `k`-ary tree of depth `d`, `(t.levelNodes ℓ).length = k ^ ℓ` for `ℓ ≤ d`. -/
theorem IsCompleteKAry.length_levelNodes {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) {ℓ : ℕ} (hℓ : ℓ ≤ d) : (t.levelNodes ℓ).length = k ^ ℓ := by
  rw [IsLevelRegular.length_levelNodes h (by simpa using hℓ), List.take_replicate,
    min_eq_left hℓ, List.prod_replicate]

/-- Total vertex count of a `K`-level-regular tree:
`t.nodeCount = ∑ ℓ ∈ Finset.range (K.length + 1), (K.take ℓ).prod`. -/
theorem IsLevelRegular.nodeCount_eq {K : List ℕ} {t : OrderedTree α} (h : t.IsLevelRegular K) :
    t.nodeCount = ∑ ℓ ∈ Finset.range (K.length + 1), (K.take ℓ).prod := by
  rw [← sum_length_levelNodes_eq_nodeCount_of_height_le h.height_le]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ h.length_levelNodes (by rw [Finset.mem_range] at hℓ; omega)

/-- Total vertex count of a complete `k`-ary tree of depth `d`:
`t.nodeCount = ∑ ℓ ∈ Finset.range (d + 1), k ^ ℓ`. -/
theorem IsCompleteKAry.nodeCount_eq {k d : ℕ} {t : OrderedTree α} (h : t.IsCompleteKAry k d) :
    t.nodeCount = ∑ ℓ ∈ Finset.range (d + 1), k ^ ℓ := by
  rw [IsLevelRegular.nodeCount_eq h, List.length_replicate]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_range] at hℓ; rw [List.take_replicate, min_eq_left (by omega), List.prod_replicate]

private theorem IsLevelRegular.map_unit_eq_constLevelRegular {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) : t.map (fun _ ↦ ()) = constLevelRegular () K := by
  induction K generalizing t with
  | nil =>
    rcases t with ⟨l, cs⟩
    have hcs : cs = [] := (isLevelRegular_nil_iff (node l cs)).mp h; subst hcs; rfl
  | cons k ks ih =>
    rcases t with ⟨l, cs⟩
    obtain ⟨hlen, hcs⟩ := (isLevelRegular_cons_iff k ks (node l cs)).mp h
    rw [map_node, constLevelRegular_cons]; congr 1; rw [List.eq_replicate_iff, List.length_map]
    refine ⟨hlen, fun u hu ↦ ?_⟩
    rcases List.mem_map.mp hu with ⟨c, hc, rfl⟩; exact ih (hcs c hc)

/-- Any two `K`-level-regular trees have identical `Unit` skeleton. -/
theorem IsLevelRegular.map_unit_eq {K : List ℕ} {t₁ : OrderedTree α} {t₂ : OrderedTree β}
    (h₁ : t₁.IsLevelRegular K) (h₂ : t₂.IsLevelRegular K) :
    t₁.map (fun _ ↦ ()) = t₂.map (fun _ ↦ ()) := by
  rw [h₁.map_unit_eq_constLevelRegular, h₂.map_unit_eq_constLevelRegular]

/-- Any two complete `k`-ary trees of depth `d` have identical `Unit` skeleton. -/
theorem IsCompleteKAry.map_unit_eq {k d : ℕ} {t₁ : OrderedTree α} {t₂ : OrderedTree β}
    (h₁ : t₁.IsCompleteKAry k d) (h₂ : t₂.IsCompleteKAry k d) :
    t₁.map (fun _ ↦ ()) = t₂.map (fun _ ↦ ()) := IsLevelRegular.map_unit_eq h₁ h₂

private theorem one_le_list_prod : ∀ {K : List ℕ}, (∀ k ∈ K, 1 ≤ k) → 1 ≤ K.prod
  | [], _ => by simp
  | k :: ks, h => by
    rw [List.prod_cons]
    exact Nat.mul_le_mul (h k List.mem_cons_self)
      (one_le_list_prod fun x hx ↦ h x (List.mem_cons_of_mem k hx))

/-- When every entry of `K` is at least `1`, any `K`-level-regular tree `t` has
`t.height = K.length`. -/
theorem IsLevelRegular.height_eq {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) (hpos : ∀ k ∈ K, 1 ≤ k) : t.height = K.length := by
  have hle := h.height_le
  have hne : t.levelNodes K.length ≠ [] := fun hnil ↦ by
    have hlen := h.length_levelNodes le_rfl
    rw [hnil, List.length_nil, List.take_length] at hlen
    have h1 := one_le_list_prod hpos; omega
  have hge := Nat.le_of_not_lt (mt levelNodes_eq_nil_iff.mpr hne); omega

/-- When `1 ≤ k`, every complete `k`-ary tree of depth `d` has exact edge-length height `d`. -/
theorem IsCompleteKAry.height_eq {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) (hk : 1 ≤ k) : t.height = d := by
  simpa using IsLevelRegular.height_eq h fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ hk

/-- When every entry of `K` is at least `1`, any `K`-level-regular tree `t` has `K.prod` leaves. -/
theorem IsLevelRegular.numLeaves_eq {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) (hpos : ∀ k ∈ K, 1 ≤ k) : t.numLeaves = K.prod := by
  induction K generalizing t with
  | nil =>
    rcases t with ⟨l, cs⟩
    have hcs : cs = [] := (isLevelRegular_nil_iff (node l cs)).mp h; subst hcs; simp
  | cons k ks ih =>
    rcases t with ⟨l, cs⟩
    obtain ⟨hlen, hcs⟩ := (isLevelRegular_cons_iff k ks (node l cs)).mp h
    simp only [children_node] at hlen hcs
    have hk1 : 1 ≤ k := hpos k List.mem_cons_self
    have hne : cs ≠ [] := by rintro rfl; simp at hlen; omega
    rw [numLeaves_node_of_ne_nil l hne, List.prod_cons]
    have hmap : cs.map numLeaves = List.replicate k ks.prod := by
      rw [List.eq_replicate_iff, List.length_map]
      refine ⟨hlen, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact ih (hcs c hc) fun m hm ↦ hpos m (List.mem_cons_of_mem k hm)
    rw [hmap, sum_replicate_nat]

/-- When `1 ≤ k`, every complete `k`-ary tree of depth `d` has `k ^ d` leaves. -/
theorem IsCompleteKAry.numLeaves_eq {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) (hk : 1 ≤ k) : t.numLeaves = k ^ d := by
  simpa using IsLevelRegular.numLeaves_eq h fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ hk

/-- For any nonempty profile `K ≠ []` and `K`-level-regular tree `t`, `K.prod ≤ t.nodeCount - 1`. -/
theorem IsLevelRegular.prod_le_nodeCount_sub_one {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) (hd : K ≠ []) : K.prod ≤ t.nodeCount - 1 := by
  have hmem : K.length ∈ Finset.Icc 1 K.length :=
    Finset.mem_Icc.mpr ⟨List.length_pos_iff.mpr hd, le_rfl⟩
  have hle := Finset.single_le_sum (f := fun ℓ ↦ (t.levelNodes ℓ).length)
    (fun _ _ ↦ Nat.zero_le _) hmem
  rw [sum_Icc_length_levelNodes_eq_nodeCount_sub_one_of_height_le h.height_le,
    h.length_levelNodes le_rfl, List.take_length] at hle
  exact hle

/-- For any nonempty profile `K ≠ []` and `K`-level-regular tree `t`, `K.prod < t.nodeCount`. -/
theorem IsLevelRegular.prod_lt_nodeCount {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) (hd : K ≠ []) : K.prod < t.nodeCount := by
  have hle := h.prod_le_nodeCount_sub_one hd; have h1 := t.one_le_nodeCount; omega

private theorem pow_length_le_prod {kmin : ℕ} :
    ∀ {K : List ℕ}, (∀ k ∈ K, kmin ≤ k) → kmin ^ K.length ≤ K.prod
  | [], _ => by simp
  | k :: ks, hk => by
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hk k List.mem_cons_self)
      (pow_length_le_prod fun x hx ↦ hk x (List.mem_cons_of_mem k hx))

/-- Lower bound on non-root vertices of a `K`-level-regular tree: if `∀ k ∈ K, kmin ≤ k` and
`K ≠ []`, then `kmin ^ K.length ≤ t.nodeCount - 1`. -/
theorem IsLevelRegular.pow_le_nodeCount_sub_one {K : List ℕ} {t : OrderedTree α} {kmin : ℕ}
    (h : t.IsLevelRegular K) (hk : ∀ k ∈ K, kmin ≤ k) (hd : K ≠ []) :
    kmin ^ K.length ≤ t.nodeCount - 1 :=
  Nat.le_trans (pow_length_le_prod hk) (h.prod_le_nodeCount_sub_one hd)

/-- Strict lower bound on total vertices of a `K`-level-regular tree: if `∀ k ∈ K, kmin ≤ k` and
`K ≠ []`, then `kmin ^ K.length < t.nodeCount`. -/
theorem IsLevelRegular.pow_lt_nodeCount {K : List ℕ} {t : OrderedTree α} {kmin : ℕ}
    (h : t.IsLevelRegular K) (hk : ∀ k ∈ K, kmin ≤ k) (hd : K ≠ []) :
    kmin ^ K.length < t.nodeCount :=
  Nat.lt_of_le_of_lt (pow_length_le_prod hk) (h.prod_lt_nodeCount hd)

/-- For `1 ≤ d`, every complete `k`-ary tree of depth `d` satisfies `k ^ d ≤ t.nodeCount - 1`. -/
theorem IsCompleteKAry.pow_le_nodeCount_sub_one {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) (hd : 1 ≤ d) : k ^ d ≤ t.nodeCount - 1 := by
  have hne : List.replicate d k ≠ [] := by cases d with | zero => omega | succ _ => simp
  simpa using IsLevelRegular.prod_le_nodeCount_sub_one h hne

/-- For `1 ≤ d`, every complete `k`-ary tree of depth `d` satisfies `k ^ d < t.nodeCount`. -/
theorem IsCompleteKAry.pow_lt_nodeCount {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) (hd : 1 ≤ d) : k ^ d < t.nodeCount := by
  have hle := h.pow_le_nodeCount_sub_one hd; have h1 := t.one_le_nodeCount; omega

/-- If every entry of `K` is bounded above by `kmax`, then any `K`-level-regular tree `t` satisfies
`t.maxDegree ≤ kmax`. -/
theorem IsLevelRegular.maxDegree_le {K : List ℕ} {t : OrderedTree α} {kmax : ℕ}
    (h : t.IsLevelRegular K) (hk : ∀ k ∈ K, k ≤ kmax) : t.maxDegree ≤ kmax := by
  induction K generalizing t with
  | nil =>
    rw [(maxDegree_eq_zero_iff_isLeaf t).mpr ((isLeaf_def t).mpr ((isLevelRegular_nil_iff t).mp h))]
    exact Nat.zero_le kmax
  | cons k ks ih =>
    obtain ⟨hlen, hcs⟩ := (isLevelRegular_cons_iff k ks t).mp h
    rw [maxDegree_le_iff, hlen]
    exact ⟨hk k List.mem_cons_self,
      fun c hc ↦ ih (hcs c hc) fun x hx ↦ hk x (List.mem_cons_of_mem k hx)⟩

/-- Every complete `k`-ary tree of depth `d` has `maxDegree ≤ k`. -/
theorem IsCompleteKAry.maxDegree_le {k d : ℕ} {t : OrderedTree α} (h : t.IsCompleteKAry k d) :
    t.maxDegree ≤ k :=
  IsLevelRegular.maxDegree_le h fun _ hx ↦ le_of_eq (List.eq_of_mem_replicate hx)

private theorem maxDegreeList_eq_of_ne_nil {cs : List (OrderedTree α)} {m : ℕ}
    (hne : cs ≠ []) (h : ∀ c ∈ cs, c.maxDegree = m) : maxDegreeList cs = m := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    rcases cs with _ | ⟨d, ds⟩
    · rw [maxDegreeList_cons, maxDegreeList_nil, h c List.mem_cons_self, Nat.max_zero]
    · rw [maxDegreeList_cons, h c List.mem_cons_self,
        ih (List.cons_ne_nil d ds) fun x hx ↦ h x (List.mem_cons_of_mem c hx), Nat.max_self]

/-- When every entry of `K` is at least `1`, any `K`-level-regular tree `t` has exact maximum
out-degree `t.maxDegree = K.foldr max 0`. -/
theorem IsLevelRegular.maxDegree_eq {K : List ℕ} {t : OrderedTree α}
    (h : t.IsLevelRegular K) (hpos : ∀ k ∈ K, 1 ≤ k) : t.maxDegree = K.foldr max 0 := by
  induction K generalizing t with
  | nil =>
    rw [(maxDegree_eq_zero_iff_isLeaf t).mpr ((isLeaf_def t).mpr ((isLevelRegular_nil_iff t).mp h))]
    rfl
  | cons k ks ih =>
    rcases t with ⟨l, cs⟩
    obtain ⟨hlen, hcs⟩ := (isLevelRegular_cons_iff k ks (node l cs)).mp h
    simp only [children_node] at hlen hcs
    have hk1 : 1 ≤ k := hpos k List.mem_cons_self
    have hne : cs ≠ [] := by rintro rfl; simp at hlen; omega
    rw [maxDegree_node, hlen, List.foldr_cons]
    exact congrArg (max k) (maxDegreeList_eq_of_ne_nil hne fun c hc ↦
      ih (hcs c hc) fun x hx ↦ hpos x (List.mem_cons_of_mem k hx))

/-- For `1 ≤ d`, every complete `k`-ary tree of depth `d` has exact maximum out-degree `k`. -/
theorem IsCompleteKAry.maxDegree_eq {k d : ℕ} {t : OrderedTree α}
    (h : t.IsCompleteKAry k d) (hd : 1 ≤ d) : t.maxDegree = k := by
  rcases d with _ | d
  · omega
  · obtain ⟨hlen, _⟩ := (isCompleteKAry_succ_iff k d t).mp h
    exact le_antisymm h.maxDegree_le (hlen ▸ length_children_le_maxDegree t)

end LevelRegular

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` `OrderedTree ℕ`: `constKAry 0 2 2` is a complete binary tree
of depth `2`. -/
theorem exists_isCompleteKAry : ∃ t : OrderedTree ℕ, t.IsCompleteKAry 2 2 :=
  ⟨constKAry 0 2 2, isCompleteKAry_constKAry 0 2 2⟩

/-- Separating witness on `[Nontrivial]` `OrderedTree ℕ`: `constLevelRegular 0 [2, 3]` is
level-regular with profile `[2, 3]` but is not a complete `k`-ary tree for any `k, d`. -/
theorem exists_isLevelRegular_not_isCompleteKAry :
    ∃ t : OrderedTree ℕ, t.IsLevelRegular [2, 3] ∧ ∀ k d, ¬ t.IsCompleteKAry k d := by
  refine ⟨constLevelRegular 0 [2, 3], isLevelRegular_constLevelRegular 0 [2, 3], fun k d h ↦ ?_⟩
  rcases d with _ | (_ | d)
  · rw [isCompleteKAry_zero_iff] at h; simp at h
  · rw [isCompleteKAry_succ_iff] at h
    have hchild := h.2 (constLevelRegular 0 [3]) (by simp)
    rw [isCompleteKAry_zero_iff] at hchild; simp at hchild
  · rw [isCompleteKAry_succ_iff] at h
    obtain ⟨hk, hcs⟩ := h
    simp only [constLevelRegular_cons, children_node, List.length_replicate] at hk hcs
    have hchild := hcs (constLevelRegular 0 [3]) (by simp)
    rw [isCompleteKAry_succ_iff] at hchild
    simp only [constLevelRegular_cons, children_node, List.length_replicate] at hchild; omega

/-- Negative witness on `[Nontrivial]` `OrderedTree ℕ`: the unbalanced tree
`node 0 [node 1 [], node 2 [node 3 []]]` is not level-regular for any profile `K`. -/
theorem exists_not_isLevelRegular : ∃ t : OrderedTree ℕ, ∀ K, ¬ t.IsLevelRegular K := by
  refine ⟨node 0 [node 1 [], node 2 [node 3 []]], fun K h ↦ ?_⟩
  rcases K with _ | ⟨k, _ | ⟨k', ks'⟩⟩
  · simp at h
  · rw [isLevelRegular_cons_iff] at h
    have h2 := h.2 (node 2 [node 3 []]) (by simp); simp at h2
  · rw [isLevelRegular_cons_iff] at h
    have h1 := h.2 (node 1 []) (by simp)
    have h2 := h.2 (node 2 [node 3 []]) (by simp)
    simp only [isLevelRegular_cons_iff, children_node, List.length_nil, List.length_singleton]
      at h1 h2
    omega

end Witnesses

end OrderedTree

end
