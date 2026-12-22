module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection

import Mathlib.Data.List.Cycle

/-!
# Properly Edge-Colored Walks and Cycles

This module develops properly edge-colored walks and cycles on simple graphs (`SimpleGraph V`)
and edge labelings (`SimpleGraph.EdgeLabeling`), built on `SimpleGraph.Walk.edgeList` from
`PaperLib.Combinatorics.EdgeColoring.RainbowConnection`:

1. **Endpoint edge colors (`SimpleGraph.Walk.firstEdgeColor?`,
   `SimpleGraph.Walk.lastEdgeColor?`)**: optional first and last edge colors of a walk, avoiding
   unguarded defaults on trivial walks, with a full `@[simp]` calculus under `nil`, `cons`,
   `concat`, `append`, `reverse`, `copy`, `map`, `compRight`, and `isSome` characterizations.
2. **Properly edge-colored walks (`SimpleGraph.Walk.IsProperlyColored`)**: a walk `p : G.Walk u v`
   is properly colored under `c : G.EdgeLabeling α` if `(p.edgeList.map (c ·)).IsChain (· ≠ ·)`.
   Establishes step, concatenation, reversal, contiguous subwalks (`takeUntil`, `dropUntil`,
   `IsSubwalk`, `tail`, `dropLast`, `take`, `drop`), injective relabeling (`compRight`), graph
   homomorphisms (`map`, `mapLe`), rainbow implication (`IsRainbow.isProperlyColored`),
   subsingleton length bound, and local non-backtracking.
3. **Properly edge-colored cycles (`SimpleGraph.Walk.IsProperlyColoredCycle`)**: a closed walk
   `p : G.Walk u u` is a properly colored cycle if `p.IsCycle`, `p.IsProperlyColored c`, and its
   first and last edge colors differ. Establishes copy, reversal, relabeling, and homomorphism
   transport, rainbow implication, cyclic rotation invariance (`IsProperlyColoredCycle.rotate`,
   `isProperlyColoredCycle_iff_forall_rotate`), modular consecutive edge-color distinctness
   (`IsProperlyColoredCycle.adj_edge_colors_ne`, `IsProperlyColoredCycle.adj_getVert_colors_ne`),
   the `[Subsingleton α]` obstruction, and even-length parity under two-color palettes.
4. **Concrete witnesses (`SimpleGraph.exists_isProperlyColoredCycle_top_fin3`,
   `SimpleGraph.exists_isProperlyColoredCycle_not_isRainbow_cycleGraph_four`,
   `SimpleGraph.not_exists_isProperlyColoredCycle_top_fin3_fin2`)**: rainbow $3$-cycle in `K₃`,
   non-rainbow properly $2$-colored $4$-cycle in `cycleGraph 4`, and impossibility of $2$-colored
   cycles in `K₃`.

## Main declarations

- `SimpleGraph.Walk.firstEdgeColor?`, `SimpleGraph.Walk.lastEdgeColor?`,
  `SimpleGraph.Walk.firstEdgeColor?_toWalk`, `SimpleGraph.Walk.lastEdgeColor?_toWalk`
- `SimpleGraph.Walk.IsProperlyColored`, `SimpleGraph.Walk.isProperlyColored_iff_forall_getElem`,
  `SimpleGraph.Walk.isProperlyColored_append`, `SimpleGraph.Walk.IsRainbow.isProperlyColored`
- `SimpleGraph.Walk.IsProperlyColoredCycle`, `SimpleGraph.Walk.IsRainbow.isProperlyColoredCycle`,
  `SimpleGraph.Walk.IsProperlyColoredCycle.rotate`,
  `SimpleGraph.Walk.isProperlyColoredCycle_rotate`,
  `SimpleGraph.Walk.isProperlyColoredCycle_iff_forall_rotate`,
  `SimpleGraph.Walk.IsProperlyColoredCycle.adj_edge_colors_ne`,
  `SimpleGraph.Walk.IsProperlyColoredCycle.adj_getVert_colors_ne`,
  `SimpleGraph.Walk.not_isProperlyColoredCycle_of_subsingleton`,
  `SimpleGraph.Walk.IsProperlyColoredCycle.even_length_of_card_le_two`
- `SimpleGraph.exists_isProperlyColoredCycle_top_fin3`,
  `SimpleGraph.exists_isProperlyColoredCycle_not_isRainbow_cycleGraph_four`,
  `SimpleGraph.not_exists_isProperlyColoredCycle_top_fin3_fin2`

## References

* Leyou Xu, Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges*,
  arXiv:2605.21165 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

namespace Walk

/-! ### Endpoint Edge Colors -/

section EndpointColors

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The color of the first edge of a walk `p : G.Walk u v` under an edge labeling
`c : G.EdgeLabeling α`, or `none` if `p` is trivial (`p.Nil`). -/
def firstEdgeColor? {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) : Option α :=
  (p.edgeList.head?).map c

/-- The color of the last edge of a walk `p : G.Walk u v` under an edge labeling
`c : G.EdgeLabeling α`, or `none` if `p` is trivial (`p.Nil`). -/
def lastEdgeColor? {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) : Option α :=
  (p.edgeList.getLast?).map c

/-- Definitional expansion of `SimpleGraph.Walk.firstEdgeColor?`. -/
lemma firstEdgeColor?_def {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.firstEdgeColor? c = (p.edgeList.head?).map c := rfl

/-- Definitional expansion of `SimpleGraph.Walk.lastEdgeColor?`. -/
lemma lastEdgeColor?_def {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.lastEdgeColor? c = (p.edgeList.getLast?).map c := rfl

@[simp, grind =]
theorem firstEdgeColor?_nil {u : V} (c : G.EdgeLabeling α) :
    (Walk.nil : G.Walk u u).firstEdgeColor? c = none := rfl

@[simp, grind =]
theorem lastEdgeColor?_nil {u : V} (c : G.EdgeLabeling α) :
    (Walk.nil : G.Walk u u).lastEdgeColor? c = none := rfl

@[simp, grind =]
theorem firstEdgeColor?_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (Walk.cons h p).firstEdgeColor? c = some (c ⟨s(u, v), h⟩) := rfl

@[simp]
theorem lastEdgeColor?_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (Walk.cons h p).lastEdgeColor? c = (p.lastEdgeColor? c).or (some (c ⟨s(u, v), h⟩)) := by
  simp only [lastEdgeColor?, edgeList_cons]; cases p.edgeList <;> rfl

/-- Prepending an edge does not change `lastEdgeColor?` when the tail walk `p` is nonempty. -/
theorem lastEdgeColor?_cons_of_not_nil {u v w : V} (h : G.Adj u v) {p : G.Walk v w}
    (hp : ¬ p.Nil) (c : G.EdgeLabeling α) :
    (Walk.cons h p).lastEdgeColor? c = p.lastEdgeColor? c := by
  cases p with | nil => exact (hp .nil).elim | cons _ _ => simp

/-- The first edge color of a single-edge walk `h.toWalk` is `some (c ⟨s(u, v), h⟩)`. -/
theorem firstEdgeColor?_toWalk {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    h.toWalk.firstEdgeColor? c = some (c ⟨s(u, v), h⟩) := rfl

/-- The last edge color of a single-edge walk `h.toWalk` is `some (c ⟨s(u, v), h⟩)`. -/
theorem lastEdgeColor?_toWalk {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    h.toWalk.lastEdgeColor? c = some (c ⟨s(u, v), h⟩) := rfl

@[simp]
theorem firstEdgeColor?_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w)
    (c : G.EdgeLabeling α) :
    (p.concat h).firstEdgeColor? c = (p.firstEdgeColor? c).or (some (c ⟨s(v, w), h⟩)) := by
  simp only [firstEdgeColor?, edgeList_concat, List.concat_eq_append]; cases p.edgeList <;> rfl

/-- Appending a single edge preserves `firstEdgeColor?` when the prefix walk `p` is nonempty. -/
theorem firstEdgeColor?_concat_of_not_nil {u v w : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (h : G.Adj v w) (c : G.EdgeLabeling α) :
    (p.concat h).firstEdgeColor? c = p.firstEdgeColor? c := by
  cases p with | nil => exact (hp .nil).elim | cons _ _ => simp

@[simp, grind =]
theorem lastEdgeColor?_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w)
    (c : G.EdgeLabeling α) :
    (p.concat h).lastEdgeColor? c = some (c ⟨s(v, w), h⟩) := by
  simp only [lastEdgeColor?, edgeList_concat, List.concat_eq_append, List.getLast?_concat]; rfl

@[simp]
theorem firstEdgeColor?_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (p.append q).firstEdgeColor? c = (p.firstEdgeColor? c).or (q.firstEdgeColor? c) := by
  simp only [firstEdgeColor?, edgeList_append, List.head?_append]; cases p.edgeList.head? <;> rfl

/-- Concatenating a walk `q` on the right preserves `firstEdgeColor?` when `p` is nonempty. -/
theorem firstEdgeColor?_append_of_not_nil {u v w : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (q : G.Walk v w) (c : G.EdgeLabeling α) :
    (p.append q).firstEdgeColor? c = p.firstEdgeColor? c := by
  cases p with | nil => exact (hp .nil).elim | cons _ _ => simp

@[simp]
theorem lastEdgeColor?_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (p.append q).lastEdgeColor? c = (q.lastEdgeColor? c).or (p.lastEdgeColor? c) := by
  simp only [lastEdgeColor?, edgeList_append, List.getLast?_append]
  cases q.edgeList.getLast? <;> rfl

/-- Concatenating a walk `p` on the left preserves `lastEdgeColor?` when `q` is nonempty. -/
theorem lastEdgeColor?_append_of_not_nil {u v w : V} (p : G.Walk u v) {q : G.Walk v w}
    (hq : ¬ q.Nil) (c : G.EdgeLabeling α) :
    (p.append q).lastEdgeColor? c = q.lastEdgeColor? c := by
  cases q with
  | nil => exact (hq .nil).elim
  | cons h r =>
    simp only [lastEdgeColor?_append, lastEdgeColor?_cons]
    cases r.lastEdgeColor? c <;> rfl

@[simp]
theorem firstEdgeColor?_reverse {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.reverse.firstEdgeColor? c = p.lastEdgeColor? c := by
  simp only [firstEdgeColor?, lastEdgeColor?, edgeList_reverse, List.head?_reverse]

@[simp]
theorem lastEdgeColor?_reverse {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.reverse.lastEdgeColor? c = p.firstEdgeColor? c := by
  simp only [firstEdgeColor?, lastEdgeColor?, edgeList_reverse, List.getLast?_reverse]

@[simp]
theorem firstEdgeColor?_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : G.EdgeLabeling α) : (p.copy hu hv).firstEdgeColor? c = p.firstEdgeColor? c := by
  subst_vars; rfl

@[simp]
theorem lastEdgeColor?_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : G.EdgeLabeling α) : (p.copy hu hv).lastEdgeColor? c = p.lastEdgeColor? c := by
  subst_vars; rfl

@[simp]
theorem firstEdgeColor?_map (f : G →g G') {u v : V} (p : G.Walk u v) (c : G'.EdgeLabeling α) :
    (p.map f).firstEdgeColor? c = p.firstEdgeColor? (c.pullback f) := by
  simp only [firstEdgeColor?, edgeList_map, List.head?_map]; cases p.edgeList.head? <;> rfl

@[simp]
theorem lastEdgeColor?_map (f : G →g G') {u v : V} (p : G.Walk u v) (c : G'.EdgeLabeling α) :
    (p.map f).lastEdgeColor? c = p.lastEdgeColor? (c.pullback f) := by
  simp only [lastEdgeColor?, edgeList_map, List.getLast?_map]; cases p.edgeList.getLast? <;> rfl

/-- The first edge color of `p.mapLe h` agrees with `p` under the pullback labeling. -/
theorem firstEdgeColor?_mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v)
    (c : H.EdgeLabeling α) :
    (p.mapLe h).firstEdgeColor? c = p.firstEdgeColor? (c.pullback (.ofLE h)) :=
  firstEdgeColor?_map (.ofLE h) p c

/-- The last edge color of `p.mapLe h` agrees with `p` under the pullback labeling. -/
theorem lastEdgeColor?_mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v)
    (c : H.EdgeLabeling α) :
    (p.mapLe h).lastEdgeColor? c = p.lastEdgeColor? (c.pullback (.ofLE h)) :=
  lastEdgeColor?_map (.ofLE h) p c

@[simp]
theorem firstEdgeColor?_compRight {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α)
    (f : α → β) : p.firstEdgeColor? (c.compRight f) = (p.firstEdgeColor? c).map f := by
  simp only [firstEdgeColor?]; cases p.edgeList.head? <;> rfl

@[simp]
theorem lastEdgeColor?_compRight {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α)
    (f : α → β) : p.lastEdgeColor? (c.compRight f) = (p.lastEdgeColor? c).map f := by
  simp only [lastEdgeColor?]; cases p.edgeList.getLast? <;> rfl

@[simp]
theorem firstEdgeColor?_eq_none_iff {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.firstEdgeColor? c = none ↔ p.Nil := by cases p <;> simp

@[simp]
theorem lastEdgeColor?_eq_none_iff {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.lastEdgeColor? c = none ↔ p.Nil := by
  cases p with
  | nil => simp
  | cons _ q => rw [lastEdgeColor?_cons]; cases q.lastEdgeColor? c <;> simp

@[simp]
theorem firstEdgeColor?_isSome_iff_not_nil {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    (p.firstEdgeColor? c).isSome ↔ ¬ p.Nil := by cases p <;> simp

@[simp]
theorem lastEdgeColor?_isSome_iff_not_nil {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    (p.lastEdgeColor? c).isSome ↔ ¬ p.Nil := by
  cases p with
  | nil => simp
  | cons _ q => rw [lastEdgeColor?_cons]; cases q.lastEdgeColor? c <;> simp

/-- Indexing formula for `SimpleGraph.Walk.edgeList` in terms of `SimpleGraph.Walk.getVert`. -/
theorem edgeList_getElem {u v : V} (p : G.Walk u v) {i : ℕ} (hi : i < p.edgeList.length) :
    p.edgeList[i] =
      ⟨s(p.getVert i, p.getVert (i + 1)), p.adj_getVert_succ (p.length_edgeList ▸ hi)⟩ := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h q ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [edgeList_cons, List.getElem_cons_succ, getVert_cons_succ]
      exact ih (by simpa using hi)

/-- Explicit color formula for the first edge of a non-nil walk via `p.snd`. -/
theorem firstEdgeColor?_eq_some_of_not_nil {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (c : G.EdgeLabeling α) : p.firstEdgeColor? c = some (c.get u p.snd (p.adj_snd hp)) := by
  cases p with | nil => exact (hp .nil).elim | cons h _ => simp [EdgeLabeling.get_eq]

/-- Explicit color formula for the last edge of a non-nil walk via `p.penultimate`. -/
theorem lastEdgeColor?_eq_some_of_not_nil {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (c : G.EdgeLabeling α) :
    p.lastEdgeColor? c = some (c.get p.penultimate v (p.adj_penultimate hp)) := by
  have hlen : p.edgeList.length = p.length := length_edgeList p
  have hpos : 0 < p.length := not_nil_iff_lt_length.mp hp
  have hlt : p.length - 1 < p.edgeList.length := by omega
  change Option.map (c ·) p.edgeList.getLast? = _
  rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (hlen ▸ hlt), Option.map_some,
    edgeList_getElem p hlt]
  congr 1
  exact congrArg c (Subtype.ext (by simp [penultimate, show p.length - 1 + 1 = p.length by omega]))

/-- Explicit `edgeList[0]` formula for `firstEdgeColor?` on a non-nil walk. -/
theorem firstEdgeColor?_eq_some_getElem {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (c : G.EdgeLabeling α) :
    p.firstEdgeColor? c =
      some (c (p.edgeList[0]'(by rw [length_edgeList]; exact not_nil_iff_lt_length.mp hp))) := by
  have hpos : 0 < p.edgeList.length := by rw [length_edgeList]; exact not_nil_iff_lt_length.mp hp
  rw [firstEdgeColor?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl

/-- Explicit `edgeList[p.length - 1]` formula for `lastEdgeColor?` on a non-nil walk. -/
theorem lastEdgeColor?_eq_some_getElem {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil)
    (c : G.EdgeLabeling α) :
    p.lastEdgeColor? c = some (c (p.edgeList[p.length - 1]'(by
      rw [length_edgeList]; exact Nat.sub_lt (not_nil_iff_lt_length.mp hp) one_pos))) := by
  have hlen : p.edgeList.length = p.length := length_edgeList p
  have hpos : 0 < p.length := not_nil_iff_lt_length.mp hp
  have hlt : p.length - 1 < p.edgeList.length := by omega
  rw [lastEdgeColor?, List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (hlen ▸ hlt)]; rfl

end EndpointColors

/-! ### Properly Edge-Colored Walks -/

section IsProperlyColored

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A walk `p : G.Walk u v` is *properly edge-colored* (or *properly colored*) under an edge
labeling `c : G.EdgeLabeling α` if every pair of consecutive edges along `p` receives distinct
colors. -/
def IsProperlyColored {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) : Prop :=
  (p.edgeList.map (c ·)).IsChain (· ≠ ·)

/-- Definitional expansion of `SimpleGraph.Walk.IsProperlyColored`. -/
lemma isProperlyColored_def {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.IsProperlyColored c = (p.edgeList.map (c ·)).IsChain (· ≠ ·) := rfl

@[grind =]
theorem isProperlyColored_iff {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α} :
    p.IsProperlyColored c ↔ (p.edgeList.map (c ·)).IsChain (· ≠ ·) := Iff.rfl

/-- Index-wise characterization of `SimpleGraph.Walk.IsProperlyColored`: consecutive edges at
indices `i` and `i + 1` carry distinct colors. -/
theorem isProperlyColored_iff_forall_getElem {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} :
    p.IsProperlyColored c ↔
      ∀ (i : ℕ) (hi : i + 1 < p.edgeList.length), c p.edgeList[i] ≠ c p.edgeList[i + 1] := by
  rw [isProperlyColored_iff, List.isChain_iff_getElem]
  simp only [List.length_map, List.getElem_map]

@[simp]
theorem isProperlyColored_nil {u : V} (c : G.EdgeLabeling α) :
    (Walk.nil : G.Walk u u).IsProperlyColored c := by simp [isProperlyColored_iff]

/-- Every single-edge walk `h.toWalk` is properly edge-colored. -/
theorem isProperlyColored_toWalk {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    h.toWalk.IsProperlyColored c := by simp [Adj.toWalk, isProperlyColored_iff]

@[simp]
theorem isProperlyColored_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (Walk.cons h p).IsProperlyColored c ↔
      (∀ b ∈ p.firstEdgeColor? c, c ⟨s(u, v), h⟩ ≠ b) ∧ p.IsProperlyColored c := by
  rw [isProperlyColored_iff, isProperlyColored_iff, edgeList_cons, List.map_cons,
    List.isChain_cons]
  have hhead : (p.edgeList.map (c ·)).head? = p.firstEdgeColor? c := by
    rw [firstEdgeColor?_def, List.head?_map]
  rw [hhead]

@[simp]
theorem isProperlyColored_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w)
    (c : G.EdgeLabeling α) :
    (p.concat h).IsProperlyColored c ↔
      p.IsProperlyColored c ∧ ∀ a ∈ p.lastEdgeColor? c, a ≠ c ⟨s(v, w), h⟩ := by
  rw [isProperlyColored_iff, isProperlyColored_iff, edgeList_concat, List.concat_eq_append,
    List.map_append, List.map_singleton, List.isChain_append]
  have hlast : (p.edgeList.map (c ·)).getLast? = p.lastEdgeColor? c := by
    rw [lastEdgeColor?_def, List.getLast?_map]
  rw [hlast]; simp

@[simp]
theorem isProperlyColored_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : G.EdgeLabeling α) : (p.copy hu hv).IsProperlyColored c ↔ p.IsProperlyColored c := by
  subst_vars; rfl

theorem isProperlyColored_cons_toWalk_iff {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v)
    (c : G.EdgeLabeling α) :
    (Walk.cons h₁ h₂.toWalk).IsProperlyColored c ↔ c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  simp [Adj.toWalk]

/-- Characterization of proper coloring of a concatenated walk `p.append q`: both `p` and `q`
must be properly colored, and whenever both are nonempty the last edge of `p` and first edge of
`q` must receive distinct colors. -/
theorem isProperlyColored_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (c : G.EdgeLabeling α) :
    (p.append q).IsProperlyColored c ↔
      p.IsProperlyColored c ∧ q.IsProperlyColored c ∧
        ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ q.firstEdgeColor? c, a ≠ b := by
  rw [isProperlyColored_iff, isProperlyColored_iff, isProperlyColored_iff, edgeList_append,
    List.map_append, List.isChain_append]
  have hlast : (p.edgeList.map (c ·)).getLast? = p.lastEdgeColor? c := by
    rw [lastEdgeColor?_def, List.getLast?_map]
  have hhead : (q.edgeList.map (c ·)).head? = q.firstEdgeColor? c := by
    rw [firstEdgeColor?_def, List.head?_map]
  rw [hlast, hhead]

/-- Concatenating two properly colored walks produces a properly colored walk when their meeting
edge colors differ. -/
theorem IsProperlyColored.append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColored c) (hq : q.IsProperlyColored c)
    (hjoin : ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ q.firstEdgeColor? c, a ≠ b) :
    (p.append q).IsProperlyColored c :=
  (isProperlyColored_append p q c).mpr ⟨hp, hq, hjoin⟩

/-- The prefix of a properly colored concatenation `p.append q` is properly colored. -/
theorem IsProperlyColored.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsProperlyColored c) : p.IsProperlyColored c :=
  ((isProperlyColored_append p q c).mp h).1

/-- The suffix of a properly colored concatenation `p.append q` is properly colored. -/
theorem IsProperlyColored.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsProperlyColored c) : q.IsProperlyColored c :=
  ((isProperlyColored_append p q c).mp h).2.1

/-- Reversing a properly colored walk yields a properly colored walk. -/
theorem IsProperlyColored.reverse {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsProperlyColored c) : p.reverse.IsProperlyColored c := by
  rw [isProperlyColored_iff, edgeList_reverse, List.map_reverse, List.isChain_reverse]
  exact h.imp fun _ _ hne ↦ hne.symm

@[simp]
theorem isProperlyColored_reverse_iff {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.reverse.IsProperlyColored c ↔ p.IsProperlyColored c :=
  ⟨fun h ↦ by simpa using h.reverse, IsProperlyColored.reverse⟩

/-- Taking an initial segment up to a vertex preserves proper edge coloring. -/
theorem IsProperlyColored.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk v w}
    {c : G.EdgeLabeling α} (h : p.IsProperlyColored c) (hu : u ∈ p.support) :
    (p.takeUntil u hu).IsProperlyColored c :=
  IsProperlyColored.of_append_left (q := p.dropUntil u hu) (by rwa [Walk.take_spec])

/-- Taking a terminal segment from a vertex preserves proper edge coloring. -/
theorem IsProperlyColored.dropUntil [DecidableEq V] {u v w : V} {p : G.Walk v w}
    {c : G.EdgeLabeling α} (h : p.IsProperlyColored c) (hu : u ∈ p.support) :
    (p.dropUntil u hu).IsProperlyColored c :=
  IsProperlyColored.of_append_right (p := p.takeUntil u hu) (by rwa [Walk.take_spec])

/-- Any contiguous subwalk of a properly colored walk is properly colored. -/
theorem IsProperlyColored.of_isSubwalk {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁}
    {q : G.Walk u₂ v₂} {c : G.EdgeLabeling α} (hq : q.IsProperlyColored c)
    (hpq : p.IsSubwalk q) : p.IsProperlyColored c := by
  obtain ⟨r₁, r₂, rfl⟩ := hpq
  exact hq.of_append_left.of_append_right

/-- Dropping the first step of a properly colored walk preserves proper edge coloring. -/
theorem IsProperlyColored.tail {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsProperlyColored c) : p.tail.IsProperlyColored c := by
  cases p with | nil => simp | cons ha q => simpa using ((isProperlyColored_cons ha q c).mp h).2

/-- Dropping the last step of a properly colored walk preserves proper edge coloring. -/
theorem IsProperlyColored.dropLast {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsProperlyColored c) : p.dropLast.IsProperlyColored c := by
  rw [← isProperlyColored_reverse_iff]; simpa [Walk.reverse_dropLast] using h.reverse.tail

/-- Taking the first `n` steps of a properly colored walk preserves proper edge coloring. -/
theorem IsProperlyColored.take {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsProperlyColored c) (n : ℕ) : (p.take n).IsProperlyColored c :=
  h.of_isSubwalk (p.isSubwalk_take n)

/-- Dropping the first `n` steps of a properly colored walk preserves proper edge coloring. -/
theorem IsProperlyColored.drop {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsProperlyColored c) (n : ℕ) : (p.drop n).IsProperlyColored c :=
  h.of_isSubwalk (p.isSubwalk_drop n)

/-- Post-composing an edge labeling with an injective map preserves and reflects properly colored
walks. -/
@[simp]
theorem isProperlyColored_compRight_iff_of_injective {u v : V} (p : G.Walk u v)
    (c : G.EdgeLabeling α) {f : α → β} (hf : Function.Injective f) :
    p.IsProperlyColored (c.compRight f) ↔ p.IsProperlyColored c := by
  have hmap : p.edgeList.map (c.compRight f ·) = (p.edgeList.map (c ·)).map f := by
    rw [List.map_map]; rfl
  rw [isProperlyColored_iff, isProperlyColored_iff, hmap, List.isChain_map]
  exact List.IsChain.iff fun _ _ ↦ hf.ne_iff

/-- Post-composing a coloring by an injective map preserves properly colored walks. -/
theorem IsProperlyColored.compRight_of_injective {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} (h : p.IsProperlyColored c) {f : α → β}
    (hf : Function.Injective f) : p.IsProperlyColored (c.compRight f) :=
  (isProperlyColored_compRight_iff_of_injective p c hf).mpr h

/-- A walk that is properly colored under `c.compRight f` is already properly colored under `c`. -/
theorem IsProperlyColored.of_compRight {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    {f : α → β} (h : p.IsProperlyColored (c.compRight f)) : p.IsProperlyColored c := by
  have hmap : p.edgeList.map (c.compRight f ·) = (p.edgeList.map (c ·)).map f := by
    rw [List.map_map]; rfl
  rw [isProperlyColored_iff, hmap, List.isChain_map] at h
  exact h.imp fun _ _ hne heq ↦ hne (congrArg f heq)

/-- A mapped walk `p.map f` is properly colored under `c` iff `p` is properly colored under the
pullback labeling `c.pullback f`. -/
@[simp]
theorem isProperlyColored_map_iff (f : G →g G') {u v : V} (p : G.Walk u v)
    (c : G'.EdgeLabeling α) :
    (p.map f).IsProperlyColored c ↔ p.IsProperlyColored (c.pullback f) := by
  have hmap : (p.map f).edgeList.map (c ·) = p.edgeList.map (c.pullback f ·) := by
    rw [edgeList_map, List.map_map]; rfl
  rw [isProperlyColored_iff, isProperlyColored_iff, hmap]

/-- Pushing forward a walk properly colored under `c.pullback f` gives a properly colored walk. -/
theorem IsProperlyColored.map {f : G →g G'} {u v : V} {p : G.Walk u v}
    {c : G'.EdgeLabeling α} (h : p.IsProperlyColored (c.pullback f)) :
    (p.map f).IsProperlyColored c :=
  (isProperlyColored_map_iff f p c).mpr h

theorem isProperlyColored_mapLe_iff {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v)
    (c : H.EdgeLabeling α) :
    (p.mapLe h).IsProperlyColored c ↔ p.IsProperlyColored (c.pullback (.ofLE h)) :=
  isProperlyColored_map_iff (.ofLE h) p c

/-- Embedding a walk into a supergraph `H ≥ G` preserves proper coloring under pullback. -/
theorem IsProperlyColored.mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} {p : G.Walk u v}
    {c : H.EdgeLabeling α} (hp : p.IsProperlyColored (c.pullback (.ofLE h))) :
    (p.mapLe h).IsProperlyColored c := hp.map

/-- Every rainbow walk is properly edge-colored. -/
theorem IsRainbow.isProperlyColored {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (hp : p.IsRainbow c) : p.IsProperlyColored c := by
  rw [isRainbow_iff, List.nodup_iff_pairwise_ne] at hp; exact hp.isChain

/-- Under a subsingleton-valued edge labeling, any properly colored walk has length at most `1`. -/
theorem IsProperlyColored.length_le_one_of_subsingleton [Subsingleton α] {u v : V}
    {p : G.Walk u v} {c : G.EdgeLabeling α} (hp : p.IsProperlyColored c) : p.length ≤ 1 := by
  cases p with
  | nil => simp
  | cons h₁ q =>
    cases q with
    | nil => simp
    | cons h₂ r =>
      have hcons := (isProperlyColored_cons h₁ (Walk.cons h₂ r) c).mp hp
      exact False.elim (hcons.1 (c ⟨s(_, _), h₂⟩) (by simp) (Subsingleton.elim _ _))

/-- A properly edge-colored walk is locally non-backtracking: vertices two steps apart along `p`
are distinct. -/
theorem IsProperlyColored.getVert_ne_add_two {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColored c) {i : ℕ} (hi : i + 2 ≤ p.length) :
    p.getVert i ≠ p.getVert (i + 2) := by
  intro heq
  have hlen : p.edgeList.length = p.length := length_edgeList p
  have hne := isProperlyColored_iff_forall_getElem.mp hp i (by omega)
  have hi1 : i < p.edgeList.length := by omega
  have hi2 : i + 1 < p.edgeList.length := by omega
  rw [edgeList_getElem p hi1, edgeList_getElem p hi2] at hne
  apply hne; congr 1; ext; simp [heq, Sym2.eq_swap]

end IsProperlyColored

/-! ### Properly Edge-Colored Cycles and Rotations -/

section IsProperlyColoredCycle

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A closed walk `p : G.Walk u u` is a *properly edge-colored cycle* under `c : G.EdgeLabeling α`
if `p` is a simple cycle, `p` is properly edge-colored, and the colors of its first and last edges
(closing the cycle at `u`) are distinct. -/
def IsProperlyColoredCycle {u : V} (p : G.Walk u u) (c : G.EdgeLabeling α) : Prop :=
  p.IsCycle ∧ p.IsProperlyColored c ∧
    ∀ a ∈ p.firstEdgeColor? c, ∀ b ∈ p.lastEdgeColor? c, a ≠ b

/-- Definitional expansion of `SimpleGraph.Walk.IsProperlyColoredCycle`. -/
lemma isProperlyColoredCycle_def {u : V} (p : G.Walk u u) (c : G.EdgeLabeling α) :
    p.IsProperlyColoredCycle c =
      (p.IsCycle ∧ p.IsProperlyColored c ∧
        ∀ a ∈ p.firstEdgeColor? c, ∀ b ∈ p.lastEdgeColor? c, a ≠ b) := rfl

@[grind =]
theorem isProperlyColoredCycle_iff {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α} :
    p.IsProperlyColoredCycle c ↔
      p.IsCycle ∧ p.IsProperlyColored c ∧
        ∀ a ∈ p.firstEdgeColor? c, ∀ b ∈ p.lastEdgeColor? c, a ≠ b :=
  Iff.rfl

/-- Every properly edge-colored cycle is a simple cycle. -/
theorem IsProperlyColoredCycle.isCycle {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    (hp : p.IsProperlyColoredCycle c) : p.IsCycle := hp.1

/-- Every properly edge-colored cycle is a properly colored closed walk. -/
theorem IsProperlyColoredCycle.isProperlyColored {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) : p.IsProperlyColored c := hp.2.1

/-- The first and last edge colors of a properly edge-colored cycle are distinct. -/
theorem IsProperlyColoredCycle.first_ne_last {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    (hp : p.IsProperlyColoredCycle c) {a b : α} (ha : a ∈ p.firstEdgeColor? c)
    (hb : b ∈ p.lastEdgeColor? c) : a ≠ b :=
  hp.2.2 a ha b hb

@[simp]
theorem not_isProperlyColoredCycle_nil {u : V} (c : G.EdgeLabeling α) :
    ¬ (Walk.nil : G.Walk u u).IsProperlyColoredCycle c := by simp [isProperlyColoredCycle_iff]

@[simp]
theorem isProperlyColoredCycle_copy {u u' : V} (p : G.Walk u u) (hu : u = u')
    (c : G.EdgeLabeling α) :
    (p.copy hu hu).IsProperlyColoredCycle c ↔ p.IsProperlyColoredCycle c := by subst hu; rfl

/-- Reversing a properly edge-colored cycle yields a properly edge-colored cycle. -/
theorem IsProperlyColoredCycle.reverse {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    (hp : p.IsProperlyColoredCycle c) : p.reverse.IsProperlyColoredCycle c := by
  refine ⟨hp.isCycle.reverse, hp.isProperlyColored.reverse, fun a ha b hb ↦ ?_⟩
  rw [firstEdgeColor?_reverse] at ha; rw [lastEdgeColor?_reverse] at hb
  exact (hp.first_ne_last hb ha).symm

@[simp]
theorem isProperlyColoredCycle_reverse_iff {u : V} (p : G.Walk u u) (c : G.EdgeLabeling α) :
    p.reverse.IsProperlyColoredCycle c ↔ p.IsProperlyColoredCycle c :=
  ⟨fun h ↦ by simpa using h.reverse, IsProperlyColoredCycle.reverse⟩

/-- Post-composing an edge labeling with an injective map preserves and reflects properly colored
cycles. -/
@[simp]
theorem isProperlyColoredCycle_compRight_iff_of_injective {u : V} (p : G.Walk u u)
    (c : G.EdgeLabeling α) {f : α → β} (hf : Function.Injective f) :
    p.IsProperlyColoredCycle (c.compRight f) ↔ p.IsProperlyColoredCycle c := by
  simp only [isProperlyColoredCycle_iff, isProperlyColored_compRight_iff_of_injective _ _ hf,
    firstEdgeColor?_compRight, lastEdgeColor?_compRight, Option.mem_def, Option.map_eq_some_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h a ha b hb heq ↦ h (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩ (congrArg f heq),
    fun h a ⟨a', ha', hfa⟩ b ⟨b', hb', hfb⟩ ↦ hfa ▸ hfb ▸ hf.ne (h a' ha' b' hb')⟩

/-- Post-composing a coloring by an injective map preserves properly colored cycles. -/
theorem IsProperlyColoredCycle.compRight_of_injective {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) {f : α → β}
    (hf : Function.Injective f) : p.IsProperlyColoredCycle (c.compRight f) :=
  (isProperlyColoredCycle_compRight_iff_of_injective p c hf).mpr hp

/-- A cycle that is properly colored under `c.compRight f` is already properly colored under `c`.
-/
theorem IsProperlyColoredCycle.of_compRight {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    {f : α → β} (hp : p.IsProperlyColoredCycle (c.compRight f)) :
    p.IsProperlyColoredCycle c := by
  refine ⟨hp.isCycle, hp.isProperlyColored.of_compRight, fun a ha b hb heq ↦ ?_⟩
  have ha' : f a ∈ p.firstEdgeColor? (c.compRight f) := by
    rw [firstEdgeColor?_compRight, Option.mem_def, Option.map_eq_some_iff]; exact ⟨a, ha, rfl⟩
  have hb' : f b ∈ p.lastEdgeColor? (c.compRight f) := by
    rw [lastEdgeColor?_compRight, Option.mem_def, Option.map_eq_some_iff]; exact ⟨b, hb, rfl⟩
  exact hp.first_ne_last ha' hb' (congrArg f heq)

/-- A mapped closed walk `p.map f` is a properly colored cycle under `c` if and only if `p.map f`
is a cycle and `p` is a properly colored cycle under `c.pullback f`. -/
theorem isProperlyColoredCycle_map_iff (f : G →g G') {u : V} (p : G.Walk u u)
    (c : G'.EdgeLabeling α) :
    (p.map f).IsProperlyColoredCycle c ↔
      (p.map f).IsCycle ∧ p.IsProperlyColoredCycle (c.pullback f) := by
  simp only [isProperlyColoredCycle_iff, isProperlyColored_map_iff, firstEdgeColor?_map,
    lastEdgeColor?_map]
  exact ⟨fun ⟨hc, hp, hn⟩ ↦ ⟨hc, hc.of_map, hp, hn⟩, fun ⟨hc, _, hp, hn⟩ ↦ ⟨hc, hp, hn⟩⟩

@[simp]
theorem isProperlyColoredCycle_map_iff_of_injective {f : G →g G'} (hf : Function.Injective f)
    {u : V} (p : G.Walk u u) (c : G'.EdgeLabeling α) :
    (p.map f).IsProperlyColoredCycle c ↔ p.IsProperlyColoredCycle (c.pullback f) := by
  rw [isProperlyColoredCycle_map_iff, Walk.isCycle_map_iff_of_injective hf, and_iff_right_iff_imp]
  exact fun h ↦ h.isCycle

/-- Pushing forward a properly colored cycle along an injective graph homomorphism preserves the
properly colored cycle property. -/
theorem IsProperlyColoredCycle.map_of_injective {f : G →g G'} (hf : Function.Injective f)
    {u : V} {p : G.Walk u u} {c : G'.EdgeLabeling α}
    (hp : p.IsProperlyColoredCycle (c.pullback f)) : (p.map f).IsProperlyColoredCycle c :=
  (isProperlyColoredCycle_map_iff_of_injective hf p c).mpr hp

/-- Pulling back a properly colored cycle `p.map f` gives a properly colored cycle under
`c.pullback f`. -/
theorem IsProperlyColoredCycle.of_map {f : G →g G'} {u : V} {p : G.Walk u u}
    {c : G'.EdgeLabeling α} (hp : (p.map f).IsProperlyColoredCycle c) :
    p.IsProperlyColoredCycle (c.pullback f) :=
  ((isProperlyColoredCycle_map_iff f p c).mp hp).2

theorem isProperlyColoredCycle_mapLe_iff {H : SimpleGraph V} (h : G ≤ H) {u : V} (p : G.Walk u u)
    (c : H.EdgeLabeling α) :
    (p.mapLe h).IsProperlyColoredCycle c ↔ p.IsProperlyColoredCycle (c.pullback (.ofLE h)) :=
  isProperlyColoredCycle_map_iff_of_injective Function.injective_id p c

/-- Embedding a properly colored cycle into a supergraph `H ≥ G` preserves the properly colored
cycle property under pullback. -/
theorem IsProperlyColoredCycle.mapLe {H : SimpleGraph V} (h : G ≤ H) {u : V} {p : G.Walk u u}
    {c : H.EdgeLabeling α} (hp : p.IsProperlyColoredCycle (c.pullback (.ofLE h))) :
    (p.mapLe h).IsProperlyColoredCycle c := hp.map_of_injective Function.injective_id

/-- Every rainbow simple cycle is a properly edge-colored cycle. -/
theorem IsRainbow.isProperlyColoredCycle {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    (hr : p.IsRainbow c) (hp : p.IsCycle) : p.IsProperlyColoredCycle c := by
  refine ⟨hp, hr.isProperlyColored, fun a ha b hb ↦ ?_⟩
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  rw [firstEdgeColor?_eq_some_getElem hp.not_nil, Option.mem_def, Option.some.injEq] at ha
  rw [lastEdgeColor?_eq_some_getElem hp.not_nil, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  have hnd : (p.edgeList.map (c ·)).Nodup := isRainbow_iff.mp hr
  have hlen : p.edgeList.length = p.length := length_edgeList p
  have h0 : 0 < (p.edgeList.map (c ·)).length := by simp [hlen]; omega
  have hlast : p.length - 1 < (p.edgeList.map (c ·)).length := by simp [hlen]; omega
  intro heq
  have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, h0⟩) (a₂ := ⟨p.length - 1, hlast⟩)
    (by simpa using heq)
  have h0eq : (0 : ℕ) = p.length - 1 := congrArg Fin.val hidx
  omega

/-- The edge list of a rotated closed walk `p.rotate v hv` is a cyclic permutation of
`p.edgeList`. -/
theorem edgeList_rotate [DecidableEq V] {u : V} (p : G.Walk u u) {v : V} (hv : v ∈ p.support) :
    (p.rotate v hv).edgeList ~r p.edgeList := by
  rw [Walk.rotate, edgeList_append]
  exact List.IsRotated.trans List.isRotated_append (by rw [← edgeList_append, Walk.take_spec])

private lemma cycle_chain_ne_iff {l : List α} (hl : l ≠ []) :
    Cycle.Chain (· ≠ ·) (l : Cycle α) ↔
      l.IsChain (· ≠ ·) ∧ ∀ a ∈ l.head?, ∀ b ∈ l.getLast?, a ≠ b := by
  rw [Cycle.chain_ne_nil (· ≠ ·) hl, List.isChain_cons, List.getLast?_eq_getLast_of_ne_nil hl]
  refine ⟨fun ⟨hhead, hchain⟩ ↦ ⟨hchain, fun a ha b hb ↦ ?_⟩,
    fun ⟨hchain, hne⟩ ↦ ⟨fun a ha ↦ (hne a ha _ rfl).symm, hchain⟩⟩
  simp only [Option.mem_def, Option.some.injEq] at hb
  subst hb; exact (hhead a ha).symm

/-- Rotating a closed walk at any vertex in its support preserves and reflects the properly
edge-colored cycle property. -/
@[simp]
theorem isProperlyColoredCycle_rotate [DecidableEq V] {u v : V} (p : G.Walk u u)
    (hv : v ∈ p.support) (c : G.EdgeLabeling α) :
    (p.rotate v hv).IsProperlyColoredCycle c ↔ p.IsProperlyColoredCycle c := by
  by_cases hcyc : p.IsCycle
  · have hcyc' : (p.rotate v hv).IsCycle := (Walk.isCycle_rotate hv).mpr hcyc
    have hne : p.edgeList.map (c ·) ≠ [] := by simp [edgeList_eq_nil, hcyc.not_nil]
    have hne' : (p.rotate v hv).edgeList.map (c ·) ≠ [] := by simp [edgeList_eq_nil, hcyc'.not_nil]
    have hrot : (p.rotate v hv).edgeList.map (c ·) ~r p.edgeList.map (c ·) :=
      (edgeList_rotate p hv).map _
    have hchain :
        Cycle.Chain (· ≠ ·) (((p.rotate v hv).edgeList.map (c ·) : List α) : Cycle α) ↔
          Cycle.Chain (· ≠ ·) ((p.edgeList.map (c ·) : List α) : Cycle α) := by
      rw [Cycle.coe_eq_coe.mpr hrot]
    rw [cycle_chain_ne_iff hne', cycle_chain_ne_iff hne] at hchain
    have hl1 : (p.rotate v hv).edgeList.head?.map c =
        ((p.rotate v hv).edgeList.map (c ·)).head? := (List.head?_map).symm
    have hl2 : (p.rotate v hv).edgeList.getLast?.map c =
        ((p.rotate v hv).edgeList.map (c ·)).getLast? := (List.getLast?_map).symm
    have hr1 : p.edgeList.head?.map c = (p.edgeList.map (c ·)).head? := (List.head?_map).symm
    have hr2 : p.edgeList.getLast?.map c = (p.edgeList.map (c ·)).getLast? :=
      (List.getLast?_map).symm
    rw [isProperlyColoredCycle_iff, isProperlyColoredCycle_iff, isProperlyColored_iff,
      isProperlyColored_iff, firstEdgeColor?_def, firstEdgeColor?_def, lastEdgeColor?_def,
      lastEdgeColor?_def, hl1, hl2, hr1, hr2]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hcyc, hchain.mp h⟩, fun ⟨_, h⟩ ↦ ⟨hcyc', hchain.mpr h⟩⟩
  · have hcyc' : ¬ (p.rotate v hv).IsCycle := by rwa [Walk.isCycle_rotate hv]
    simp [isProperlyColoredCycle_iff, hcyc, hcyc']

/-- Rotating a properly edge-colored cycle to any vertex in its support yields a properly
edge-colored cycle. -/
theorem IsProperlyColoredCycle.rotate [DecidableEq V] {u v : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) (hv : v ∈ p.support) :
    (p.rotate v hv).IsProperlyColoredCycle c :=
  (isProperlyColoredCycle_rotate p hv c).mpr hp

/-- If a rotation `p.rotate v hv` is a properly edge-colored cycle, then so is `p`. -/
theorem IsProperlyColoredCycle.of_rotate [DecidableEq V] {u v : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} {hv : v ∈ p.support}
    (hp : (p.rotate v hv).IsProperlyColoredCycle c) : p.IsProperlyColoredCycle c :=
  (isProperlyColoredCycle_rotate p hv c).mp hp

private lemma rotate_start [DecidableEq V] {u : V} (p : G.Walk u u) :
    p.rotate u p.start_mem_support = p := by
  rw [Walk.rotate, Walk.dropUntil_first, Walk.takeUntil_first, Walk.append_nil]

/-- A simple cycle `p` is a properly edge-colored cycle under `c` if and only if every vertex
rotation `p.rotate v hv` (`v ∈ p.support`) is a properly edge-colored walk under `c`. -/
theorem isProperlyColoredCycle_iff_forall_rotate [DecidableEq V] {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (c : G.EdgeLabeling α) :
    p.IsProperlyColoredCycle c ↔
      ∀ (v : V) (hv : v ∈ p.support), (p.rotate v hv).IsProperlyColored c := by
  refine ⟨fun h v hv ↦ (h.rotate hv).isProperlyColored, fun hrot ↦ ?_⟩
  have hwalk : p.IsProperlyColored c := by simpa [rotate_start] using hrot u p.start_mem_support
  refine ⟨hp, hwalk, fun a ha b hb ↦ ?_⟩
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ w _ h₁ q =>
    have hlen : 2 ≤ q.length := by
      have h3 := hp.three_le_length; simp only [length_cons] at h3; omega
    have hq_notnil : ¬ q.Nil := not_nil_iff_lt_length.mpr (by omega)
    have huw : u ≠ w := G.ne_of_adj h₁
    have hw_sup : w ∈ (Walk.cons h₁ q).support := List.mem_cons_of_mem u q.start_mem_support
    have hrot_w := hrot w hw_sup
    have hdrop : (Walk.cons h₁ q).dropUntil w hw_sup = q := by simp [Walk.dropUntil, huw]
    have htake : (Walk.cons h₁ q).takeUntil w hw_sup = Walk.cons h₁ Walk.nil := by
      rw [Walk.takeUntil_cons q.start_mem_support huw h₁, Walk.takeUntil_first]
    rw [Walk.rotate, hdrop, htake, isProperlyColored_append] at hrot_w
    have ha_eq : c ⟨s(u, w), h₁⟩ = a := by simpa using ha
    have hb_mem : b ∈ q.lastEdgeColor? c := by
      rwa [lastEdgeColor?_cons_of_not_nil h₁ hq_notnil] at hb
    exact ha_eq ▸ (hrot_w.2.2 b hb_mem (c ⟨s(u, w), h₁⟩) (by simp)).symm

/-- Consecutive edges along a properly edge-colored cycle (in modular cyclic order on
`Fin p.length`, including the wraparound from the last edge back to the first) receive distinct
colors. -/
theorem IsProperlyColoredCycle.adj_edge_colors_ne {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) (i : Fin p.length) :
    c (p.edgeList[i.val]'(by rw [length_edgeList]; exact i.isLt)) ≠
      c (p.edgeList[(i.val + 1) % p.length]'(by
        rw [length_edgeList]; exact Nat.mod_lt _ i.pos)) := by
  have hi : i.val < p.length := i.isLt
  have hlen : p.edgeList.length = p.length := length_edgeList p
  by_cases hlt : i.val + 1 < p.length
  · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hchain := isProperlyColored_iff_forall_getElem.mp hp.isProperlyColored i.val (by omega)
    intro heq; apply hchain; simpa only [hmod] using heq
  · have heq : i.val + 1 = p.length := by omega
    have hlast : i.val = p.length - 1 := by omega
    have hmod : (i.val + 1) % p.length = 0 := by rw [heq, Nat.mod_self]
    have hf : c (p.edgeList[0]'(by omega)) ∈ p.firstEdgeColor? c := by
      rw [firstEdgeColor?_eq_some_getElem hp.isCycle.not_nil]; rfl
    have hl : c (p.edgeList[p.length - 1]'(by omega)) ∈ p.lastEdgeColor? c := by
      rw [lastEdgeColor?_eq_some_getElem hp.isCycle.not_nil]; rfl
    intro heq'
    have hl' : p.edgeList[i.val]'(by omega) = p.edgeList[p.length - 1]'(by omega) := by congr 1
    have hf' : p.edgeList[(i.val + 1) % p.length]'(by
        rw [hlen]; exact Nat.mod_lt _ i.pos) = p.edgeList[0]'(by omega) := by congr 1
    rw [hl', hf'] at heq'
    exact hp.first_ne_last hf hl heq'.symm

private lemma getVert_mod_length {u : V} (p : G.Walk u u) (i : Fin p.length) :
    p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1) := by
  have hi := i.isLt
  by_cases hlt : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i.val + 1 = p.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- Consecutive edges along a properly edge-colored cycle, expressed directly via `p.getVert`
and `EdgeLabeling.get`, receive distinct colors (including wraparound from `p.length - 1` to
`0`). -/
theorem IsProperlyColoredCycle.adj_getVert_colors_ne {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) (i : Fin p.length) :
    c.get (p.getVert i.val) (p.getVert (i.val + 1)) (p.adj_getVert_succ i.isLt) ≠
      c.get (p.getVert ((i.val + 1) % p.length)) (p.getVert ((i.val + 1) % p.length + 1))
        (p.adj_getVert_succ (Nat.mod_lt _ i.pos)) := by
  have h1 : p.edgeList[i.val]'(by rw [length_edgeList]; exact i.isLt) =
      ⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ :=
    edgeList_getElem p _
  have h2 : p.edgeList[(i.val + 1) % p.length]'(by
      rw [length_edgeList]; exact Nat.mod_lt _ i.pos) =
      ⟨s(p.getVert ((i.val + 1) % p.length), p.getVert ((i.val + 1) % p.length + 1)),
        p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ := edgeList_getElem p _
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, ← h1, ← h2]
  exact hp.adj_edge_colors_ne i

/-- Consecutive edges incident to `p.getVert j.val` along a properly edge-colored cycle receive
distinct colors for any vertex index `j : Fin p.length`. -/
theorem IsProperlyColoredCycle.adj_getVert_edge_colors_ne {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) (j : Fin p.length)
    (h₁ : G.Adj (p.getVert ((j.val + p.length - 1) % p.length)) (p.getVert j.val))
    (h₂ : G.Adj (p.getVert j.val) (p.getVert ((j.val + 1) % p.length))) :
    c.get (p.getVert ((j.val + p.length - 1) % p.length)) (p.getVert j.val) h₁ ≠
      c.get (p.getVert j.val) (p.getVert ((j.val + 1) % p.length)) h₂ := by
  let i : Fin p.length := ⟨(j.val + p.length - 1) % p.length, Nat.mod_lt _ j.pos⟩
  have hij : (i.val + 1) % p.length = j.val := by
    change ((j.val + p.length - 1) % p.length + 1) % p.length = j.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.val + p.length - 1 + 1 = j.val + p.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hvert1 : p.getVert (i.val + 1) = p.getVert j.val := by rw [← getVert_mod_length p i, hij]
  intro heq; apply hp.adj_getVert_colors_ne i; simp only [EdgeLabeling.get_eq] at heq ⊢
  have he1 : (⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ :
      G.edgeSet) = ⟨s(p.getVert ((j.val + p.length - 1) % p.length), p.getVert j.val), h₁⟩ :=
    Subtype.ext (congrArg (s(p.getVert i.val, ·)) hvert1)
  have he2 : (⟨s(p.getVert ((i.val + 1) % p.length),
      p.getVert ((i.val + 1) % p.length + 1)), p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ :
      G.edgeSet) = ⟨s(p.getVert j.val, p.getVert ((j.val + 1) % p.length)), h₂⟩ :=
    Subtype.ext (congrArg₂ (s(·, ·)) (congrArg p.getVert hij) (by rw [hij, getVert_mod_length p j]))
  rw [he1, he2]; exact heq

/-- At the basepoint `u` of a properly edge-colored cycle `p : G.Walk u u`, the incoming edge
`{p.penultimate, u}` and outgoing edge `{u, p.snd}` receive distinct colors. -/
theorem IsProperlyColoredCycle.get_penultimate_ne_snd {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling α} (hp : p.IsProperlyColoredCycle c) :
    c.get p.penultimate u (p.adj_penultimate hp.isCycle.not_nil) ≠
      c.get u p.snd (p.adj_snd hp.isCycle.not_nil) := by
  have hf : c.get u p.snd (p.adj_snd hp.isCycle.not_nil) ∈ p.firstEdgeColor? c := by
    rw [firstEdgeColor?_eq_some_of_not_nil hp.isCycle.not_nil]; rfl
  have hl : c.get p.penultimate u (p.adj_penultimate hp.isCycle.not_nil) ∈
      p.lastEdgeColor? c := by rw [lastEdgeColor?_eq_some_of_not_nil hp.isCycle.not_nil]; rfl
  exact (hp.first_ne_last hf hl).symm

/-- No closed walk can be a properly edge-colored cycle when the color palette `α` is a
`Subsingleton`. -/
theorem not_isProperlyColoredCycle_of_subsingleton [Subsingleton α] {u : V} (p : G.Walk u u)
    (c : G.EdgeLabeling α) : ¬ p.IsProperlyColoredCycle c := fun hp ↦ by
  have := hp.isProperlyColored.length_le_one_of_subsingleton
  have := hp.isCycle.three_le_length; omega

/-- Any properly edge-colored cycle under a palette of cardinality at most `2` has even
length. -/
theorem IsProperlyColoredCycle.even_length_of_card_le_two [Fintype α]
    (hcard : Fintype.card α ≤ 2) {u : V} {p : G.Walk u u} {c : G.EdgeLabeling α}
    (hp : p.IsProperlyColoredCycle c) : Even p.length := by
  have hlen3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have hlen_el : p.edgeList.length = p.length := length_edgeList p
  let a₀ : α := c (p.edgeList[0]'(by omega))
  let a₁ : α := c (p.edgeList[1]'(by omega))
  have h01 : a₀ ≠ a₁ := by
    have h := hp.adj_edge_colors_ne ⟨0, by omega⟩
    have hmod : (0 + 1) % p.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [a₀, a₁, hmod] using h
  have hall : ∀ x : α, x = a₀ ∨ x = a₁ := by
    intro x; by_contra hx
    have hx0 : x ≠ a₀ := fun h0 ↦ hx (Or.inl h0)
    have hx1 : x ≠ a₁ := fun h1 ↦ hx (Or.inr h1)
    let g : Fin 3 → α := fun i ↦ match i with | 0 => a₀ | 1 => a₁ | 2 => x
    have hinj : Function.Injective g := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first
        | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
        | exact (hx0 hij).elim | exact (hx0 hij.symm).elim
        | exact (hx1 hij).elim | exact (hx1 hij.symm).elim
    have h3 : 3 ≤ Fintype.card α := by simpa using Fintype.card_le_of_injective g hinj
    omega
  have halt : ∀ k (hk : k < p.length),
      c (p.edgeList[k]'(by omega)) = if Even k then a₀ else a₁ := by
    intro k hk; induction k with
    | zero => simp [a₀]
    | succ k ih =>
      have hk' : k < p.length := by omega
      have ihk := ih hk'
      have hmod : (k + 1) % p.length = k + 1 := Nat.mod_eq_of_lt hk
      have hne : c (p.edgeList[k]'(by omega)) ≠ c (p.edgeList[k + 1]'(by omega)) := by
        simpa [hmod] using hp.adj_edge_colors_ne ⟨k, hk'⟩
      rcases hall (c (p.edgeList[k + 1]'(by omega))) with hx | hx <;> rw [hx] at hne ⊢
      · by_cases he : Even k
        · simp only [he, ↓reduceIte] at ihk; exact absurd ihk hne
        · simp [Nat.even_add_one.mpr he]
      · by_cases he : Even k
        · simp [show ¬ Even (k + 1) by simpa [Nat.even_add_one] using he]
        · simp only [he, ↓reduceIte] at ihk; exact absurd ihk hne
  by_contra hodd
  have heven_pred : Even (p.length - 1) := by
    rw [Nat.not_even_iff_odd] at hodd; rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hlast := halt (p.length - 1) (by omega)
  simp only [heven_pred, ↓reduceIte] at hlast
  have hmod : ((p.length - 1) + 1) % p.length = 0 := by
    rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
  have h0 : c (p.edgeList[p.length - 1]'(by omega)) ≠ a₀ := by
    simpa [a₀, hmod] using hp.adj_edge_colors_ne ⟨p.length - 1, by omega⟩
  exact h0 hlast

/-- Any properly `Fin 2`-colored cycle has even length. -/
theorem IsProperlyColoredCycle.even_length_fin_two {u : V} {p : G.Walk u u}
    {c : G.EdgeLabeling (Fin 2)} (hp : p.IsProperlyColoredCycle c) : Even p.length :=
  hp.even_length_of_card_le_two (by simp)

end IsProperlyColoredCycle

end Walk

/-! ### Concrete Witnesses and Obstructions -/

section Witnesses

/-- Witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): there exists a length-`3` cycle and a
`Fin 3`-edge coloring making it both a properly colored cycle and a rainbow walk. -/
theorem exists_isProperlyColoredCycle_top_fin3 :
    ∃ (p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0)
      (c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3)),
      p.IsProperlyColoredCycle c ∧ p.IsRainbow c ∧ p.length = 3 := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  let c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ -(u + v)) (by intro u v _; simp [add_comm])
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [p], ?_⟩
    · rw [Walk.isTrail_def]
      change ([s((0 : Fin 3), 1), s(1, 2), s(2, 0)] : List (Sym2 (Fin 3))).Nodup; decide
    · change ([1, 2, 0] : List (Fin 3)).Nodup; decide
  have hp_rb : p.IsRainbow c := by
    rw [Walk.isRainbow_iff]; change [c.get 0 1 h01, c.get 1 2 h12, c.get 2 0 h20].Nodup
    have hc01 : c.get 0 1 h01 = (2 : Fin 3) := by simp only [c, EdgeLabeling.get_mk]; decide
    have hc12 : c.get 1 2 h12 = (0 : Fin 3) := by simp [c, EdgeLabeling.get_mk]
    have hc20 : c.get 2 0 h20 = (1 : Fin 3) := by simp only [c, EdgeLabeling.get_mk]; decide
    rw [hc01, hc12, hc20]; decide
  exact ⟨p, c, hp_rb.isProperlyColoredCycle hp_cyc, hp_rb, rfl⟩

/-- Witness on `cycleGraph 4`: there exists a properly `Fin 2`-edge-colored $4$-cycle that is not
rainbow. -/
theorem exists_isProperlyColoredCycle_not_isRainbow_cycleGraph_four :
    ∃ (p : (cycleGraph 4).Walk 0 0) (c : (cycleGraph 4).EdgeLabeling (Fin 2)),
      p.IsProperlyColoredCycle c ∧ ¬ p.IsRainbow c ∧ p.length = 4 := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h30 : (cycleGraph 4).Adj 3 0 := by decide
  let p : (cycleGraph 4).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  let c : (cycleGraph 4).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u + v = 1 then 0 else 1) (by intro u v _; simp [add_comm])
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def]; refine ⟨?_, by simp [p], ?_⟩
    · rw [Walk.isTrail_def]
      change ([s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)] : List (Sym2 (Fin 4))).Nodup; decide
    · change ([1, 2, 3, 0] : List (Fin 4)).Nodup; decide
  have hclist : p.edgeList.map (c ·) = [(0 : Fin 2), 1, 0, 1] := by
    change [c.get 0 1 h01, c.get 1 2 h12, c.get 2 3 h23, c.get 3 0 h30] = [0, 1, 0, 1]
    have hc01 : c.get 0 1 h01 = (0 : Fin 2) := by simp [c, EdgeLabeling.get_mk]
    have hc12 : c.get 1 2 h12 = (1 : Fin 2) := by simp only [c, EdgeLabeling.get_mk]; decide
    have hc23 : c.get 2 3 h23 = (0 : Fin 2) := by simp only [c, EdgeLabeling.get_mk]; decide
    have hc30 : c.get 3 0 h30 = (1 : Fin 2) := by simp only [c, EdgeLabeling.get_mk]; decide
    rw [hc01, hc12, hc23, hc30]
  have hp_prop : p.IsProperlyColored c := by rw [Walk.isProperlyColored_iff, hclist]; decide
  have hp_first_last : ∀ a ∈ p.firstEdgeColor? c, ∀ b ∈ p.lastEdgeColor? c, a ≠ b := by
    intro a ha b hb
    have ha' : a ∈ (p.edgeList.map (c ·)).head? := by rw [List.head?_map]; exact ha
    have hb' : b ∈ (p.edgeList.map (c ·)).getLast? := by rw [List.getLast?_map]; exact hb
    rw [hclist] at ha' hb'
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.mem_def, Option.some.injEq] at ha' hb'
    subst ha' hb'; decide
  exact ⟨p, c, ⟨hp_cyc, hp_prop, hp_first_last⟩, by rw [Walk.isRainbow_iff, hclist]; decide, rfl⟩

/-- Strictness of the color budget on `K₃`: no cycle at `0` in `(⊤ : SimpleGraph (Fin 3))` can
be properly `Fin 2`-edge-colored. -/
theorem not_exists_isProperlyColoredCycle_top_fin3_fin2 :
    ¬ ∃ (p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0)
      (c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)),
      p.IsProperlyColoredCycle c := by
  rintro ⟨p, c, hp⟩
  have h3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have hle : p.length ≤ 3 := by
    simpa [Walk.length_support] using hp.isCycle.support_nodup.length_le_card
  have heven : Even p.length := hp.even_length_fin_two
  rw [show p.length = 3 by omega] at heven; exact absurd heven (by decide)

end Witnesses

end SimpleGraph
