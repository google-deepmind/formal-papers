module

public import TauCeti.Combinatorics.Graph.Connectivity.Component

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Set.Finite.Range

/-!
# Two-Edge-Colored Multigraphs and Alternating Walks

This module introduces the two-color edge palette (`Graph.EdgeColor`), two-edge-colorings on
multigraphs (`Graph.TwoEdgeColoring`), walk vertex sets and edge-color sequences
(`Graph.Walk.vertexSet`, `Graph.Walk.colors`, `Graph.Walk.firstColor`, `Graph.Walk.lastColor`),
and monochromatic/alternating walk, trail, path, and cycle predicates on `Graph α β`, together
with even-length and vertex-cardinality bounds for two-colored alternating cycles.

## Main declarations

- `Graph.EdgeColor`, `Graph.EdgeColor.equivBool`, `Graph.EdgeColor.flip`,
  `Graph.TwoEdgeColoring`: two-color palette and two-edge-colorings of `Graph α β`.
- `Graph.Walk.vertexSet`, `Graph.Walk.colors`, `Graph.Walk.firstColor`, `Graph.Walk.lastColor`:
  walk vertex sets and endpoint-color extractors for edge-colored walks.
- `Graph.Walk.IsMonochromatic`, `Graph.Walk.IsAlternating`, `Graph.Walk.IsAlternatingTrail`,
  `Graph.Walk.IsAlternatingPath`, `Graph.Walk.IsAlternatingCycle`: colored walk predicates.
- `Graph.Walk.IsAlternatingCycle.even_length`, `Graph.Walk.IsAlternatingCycle.two_le_length`,
  `Graph.Walk.IsAlternatingCycle.four_le_length`, `Graph.Walk.IsAlternatingCycle.ncard_vertexSet`,
  `Graph.Walk.IsAlternatingCycle.even_ncard_vertexSet`: parity, minimum length, and vertex-set
  cardinality bounds for alternating cycles in two-edge-colored multigraphs.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v w

namespace Graph

/-! ### Two-color palette -/

/-- The two edge colors used in 2-edge-colored multigraphs. -/
inductive EdgeColor : Type
  | blue
  | red
  deriving DecidableEq, Repr

namespace EdgeColor

/-- Equivalence between `EdgeColor` and `Bool`. -/
@[expose] def equivBool : EdgeColor ≃ Bool where
  toFun
    | blue => true
    | red => false
  invFun
    | true => blue
    | false => red
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite cardinality instance for `EdgeColor`. -/
instance instFintypeEdgeColor : Fintype EdgeColor :=
  Fintype.ofEquiv Bool equivBool.symm

/-- Swaps `blue` and `red`. -/
@[expose] def flip : EdgeColor → EdgeColor
  | blue => red
  | red => blue

@[simp, grind =]
theorem flip_blue : flip blue = red := rfl

@[simp, grind =]
theorem flip_red : flip red = blue := rfl

@[simp, grind =]
theorem flip_flip (c : EdgeColor) : c.flip.flip = c := by
  cases c <;> rfl

@[simp]
theorem flip_ne_self (c : EdgeColor) : c.flip ≠ c := by
  cases c <;> decide

@[simp]
theorem self_ne_flip (c : EdgeColor) : c ≠ c.flip := by
  cases c <;> decide

/-- Two colors in `EdgeColor` differ if and only if one is the flip of the other. -/
theorem ne_iff_eq_flip {c₁ c₂ : EdgeColor} : c₁ ≠ c₂ ↔ c₁ = c₂.flip := by
  cases c₁ <;> cases c₂ <;> decide

/-- Color flip relation is symmetric. -/
theorem eq_flip_iff {c₁ c₂ : EdgeColor} : c₁ = c₂.flip ↔ c₂ = c₁.flip := by
  cases c₁ <;> cases c₂ <;> decide

/-- Every element of `EdgeColor` is either `blue` or `red`. -/
theorem eq_blue_or_eq_red (c : EdgeColor) : c = blue ∨ c = red := by
  cases c <;> simp

/-- Any two colors in `EdgeColor` are either equal or flips of each other. -/
theorem eq_or_eq_flip (c₁ c₂ : EdgeColor) : c₁ = c₂ ∨ c₁ = c₂.flip := by
  cases c₁ <;> cases c₂ <;> simp

/-- Flipping edge colors is injective. -/
theorem flip_injective : Function.Injective flip := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp_all

end EdgeColor

/-- A 2-edge-coloring assigns a blue or red color to each actual edge of `G`. -/
abbrev TwoEdgeColoring {α : Type u} {β : Type v} (G : Graph α β) : Type _ :=
  E(G) → EdgeColor

/-! ### Walk vertex sets, colors, and alternating walks -/

namespace Walk

variable {α : Type u} {β : Type v} {κ : Type w} {G : Graph α β}
variable {x y z w : α}

/-- The set of vertices visited by a walk. -/
def vertexSet (p : G.Walk x y) : Set α := {z | z ∈ p.support}

theorem vertexSet_def (p : G.Walk x y) : p.vertexSet = {z | z ∈ p.support} := by rfl

@[simp, grind =]
theorem mem_vertexSet_iff (p : G.Walk x y) (a : α) : a ∈ p.vertexSet ↔ a ∈ p.support :=
  Iff.rfl

@[simp, grind =]
theorem vertexSet_nil : (nil : G.Walk x x).vertexSet = {x} := by
  ext a
  simp

@[simp, grind =]
theorem vertexSet_cons (e : β) (h : G.IsLink e x y) (p : G.Walk y z) :
    (cons e h p).vertexSet = insert x p.vertexSet := by
  ext a
  simp

@[simp, grind =]
theorem vertexSet_toWalk {e : β} (h : G.IsLink e x y) :
    h.toWalk.vertexSet = {x, y} := by
  ext a
  simp

@[simp, grind =]
theorem vertexSet_append (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).vertexSet = p.vertexSet ∪ q.vertexSet := by
  ext a
  simp only [mem_vertexSet_iff, mem_union, support_append, List.mem_append]
  constructor
  · rintro (ha | ha)
    · exact Or.inl ha
    · exact Or.inr (List.mem_of_mem_tail ha)
  · rintro (ha | ha)
    · exact Or.inl ha
    · rw [← q.cons_tail_support, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl p.end_mem_support
      · exact Or.inr ha

@[simp, grind =]
theorem vertexSet_reverse (p : G.Walk x y) : p.reverse.vertexSet = p.vertexSet := by
  ext a
  simp

@[simp, grind =]
theorem vertexSet_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).vertexSet = p.vertexSet := by
  ext a
  simp

/-- The starting vertex of a walk lies in its vertex set. -/
theorem start_mem_vertexSet (p : G.Walk x y) : x ∈ p.vertexSet :=
  p.start_mem_support

/-- The ending vertex of a walk lies in its vertex set. -/
theorem end_mem_vertexSet_self (p : G.Walk x y) : y ∈ p.vertexSet :=
  p.end_mem_support

/-- Every walk visits a nonempty set of vertices. -/
theorem vertexSet_nonempty (p : G.Walk x y) : p.vertexSet.Nonempty :=
  ⟨x, p.start_mem_vertexSet⟩

/-- The vertex set of any walk is finite. -/
theorem vertexSet_finite (p : G.Walk x y) : p.vertexSet.Finite := by
  simp [vertexSet_def]

/-- The vertex set of a walk starting in `V(G)` is contained in `V(G)`. -/
theorem vertexSet_subset_vertexSet (p : G.Walk x y) (hx : x ∈ V(G)) : p.vertexSet ⊆ V(G) :=
  fun _ ha ↦ p.support_subset_vertexSet hx _ ha

/-- The vertex set of any walk of positive length is contained in `V(G)`. -/
theorem vertexSet_subset_vertexSet_of_pos (p : G.Walk x y) (hp : 0 < p.length) :
    p.vertexSet ⊆ V(G) :=
  fun _ ha ↦ p.support_subset_vertexSet_of_pos hp _ ha

/-- The list of colors of the edges traversed by a walk under an edge coloring `c`. -/
def colors (p : G.Walk x y) (c : E(G) → κ) : List κ :=
  p.edgesAttach.map c

theorem colors_def (p : G.Walk x y) (c : E(G) → κ) : p.colors c = p.edgesAttach.map c := by rfl

@[simp, grind =]
theorem colors_nil (c : E(G) → κ) : (nil : G.Walk x x).colors c = [] := by
  simp [colors_def]

@[simp, grind =]
theorem colors_cons (e : β) (h : G.IsLink e x y) (p : G.Walk y z) (c : E(G) → κ) :
    (cons e h p).colors c = c ⟨e, h.edge_mem⟩ :: p.colors c := by
  simp [colors_def]

@[simp, grind =]
theorem colors_toWalk {e : β} (h : G.IsLink e x y) (c : E(G) → κ) :
    h.toWalk.colors c = [c ⟨e, h.edge_mem⟩] := by
  simp [h.toWalk_eq_cons]

@[simp, grind =]
theorem colors_append (p : G.Walk x y) (q : G.Walk y z) (c : E(G) → κ) :
    (p.append q).colors c = p.colors c ++ q.colors c := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih]

@[simp, grind =]
theorem colors_reverse (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.colors c = (p.colors c).reverse := by
  induction p with
  | nil => simp
  | cons e h p ih =>
      simp only [reverse_cons, colors_append, ih, colors_toWalk, colors_cons, List.reverse_cons]

@[simp, grind =]
theorem colors_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (c : E(G) → κ) : (p.copy hx hy).colors c = p.colors c := by
  subst x'
  subst y'
  simp

@[simp, grind =]
theorem length_colors (p : G.Walk x y) (c : E(G) → κ) : (p.colors c).length = p.length := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih]

/-- Indexing into the color list `p.colors c` recovers the color of the `k`-th edge of `p`. -/
theorem colors_getElem (p : G.Walk x y) (c : E(G) → κ) (k : ℕ) (hk : k < p.length) :
    (p.colors c)[k]'(by rw [length_colors]; exact hk) =
      c ⟨p.edges[k]'(by rw [length_edges]; exact hk),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ := by
  induction p generalizing k with
  | nil => simp at hk
  | cons e h p ih =>
      cases k with
      | zero => simp
      | succ k' => simpa using ih k' (by simp only [length_cons] at hk; omega)

/-- A walk between distinct vertices is nonempty. -/
theorem not_nil_of_ne (p : G.Walk x y) (hxy : x ≠ y) : ¬ p.Nil :=
  fun h ↦ hxy h.eq

/-- The color list of a nonempty walk is nonempty. -/
theorem colors_ne_nil_of_not_nil {p : G.Walk x y} (hp : ¬ p.Nil) (c : E(G) → κ) :
    p.colors c ≠ [] := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons e h p => simp

/-- The color of the first edge traversed by a nonempty walk. -/
def firstColor (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) : κ :=
  (p.colors c).head (p.colors_ne_nil_of_not_nil hp c)

/-- The color of the last edge traversed by a nonempty walk. -/
def lastColor (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) : κ :=
  (p.colors c).getLast (p.colors_ne_nil_of_not_nil hp c)

theorem firstColor_def (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) :
    p.firstColor c hp = (p.colors c).head (p.colors_ne_nil_of_not_nil hp c) := by rfl

theorem lastColor_def (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) :
    p.lastColor c hp = (p.colors c).getLast (p.colors_ne_nil_of_not_nil hp c) := by rfl

/-- The first color of a nonempty walk equals the `0`-th entry of `p.colors c`. -/
theorem firstColor_eq_head (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) :
    p.firstColor c hp = (p.colors c).head (p.colors_ne_nil_of_not_nil hp c) := by rfl

/-- The last color of a nonempty walk equals `List.getLast` of `p.colors c`. -/
theorem lastColor_eq_getLast (p : G.Walk x y) (c : E(G) → κ) (hp : ¬ p.Nil) :
    p.lastColor c hp = (p.colors c).getLast (p.colors_ne_nil_of_not_nil hp c) := by rfl

@[simp]
theorem firstColor_cons (e : β) (h : G.IsLink e x y) (p : G.Walk y z) (c : E(G) → κ) :
    (cons e h p).firstColor c not_nil_cons = c ⟨e, h.edge_mem⟩ := by
  simp [firstColor]

@[simp]
theorem firstColor_toWalk {e : β} (h : G.IsLink e x y) (c : E(G) → κ) :
    h.toWalk.firstColor c (by rw [h.toWalk_eq_cons]; exact not_nil_cons) = c ⟨e, h.edge_mem⟩ := by
  simp [firstColor]

@[simp]
theorem lastColor_toWalk {e : β} (h : G.IsLink e x y) (c : E(G) → κ) :
    h.toWalk.lastColor c (by rw [h.toWalk_eq_cons]; exact not_nil_cons) = c ⟨e, h.edge_mem⟩ := by
  simp [lastColor]

@[simp]
theorem lastColor_cons_nil (e : β) (h : G.IsLink e x y) (c : E(G) → κ) :
    (cons e h nil).lastColor c not_nil_cons = c ⟨e, h.edge_mem⟩ := by
  simp [lastColor]

@[simp]
theorem lastColor_cons_of_not_nil (e : β) (h : G.IsLink e x y) {p : G.Walk y z} (hp : ¬ p.Nil)
    (c : E(G) → κ) :
    (cons e h p).lastColor c not_nil_cons = p.lastColor c hp := by
  simp [lastColor, p.colors_ne_nil_of_not_nil hp c]

/-- The first color of `p.append q` agrees with `p.firstColor` when `p` is nonempty. -/
theorem firstColor_append_left {p : G.Walk x y} (q : G.Walk y z) (hp : ¬ p.Nil)
    (hpq : ¬ (p.append q).Nil) (c : E(G) → κ) :
    (p.append q).firstColor c hpq = p.firstColor c hp := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons e h p => simp [firstColor]

/-- The first color of `p.append q` agrees with `q.firstColor` when `p` is empty. -/
theorem firstColor_append_right {p : G.Walk x y} {q : G.Walk y z} (hp : p.Nil) (hq : ¬ q.Nil)
    (hpq : ¬ (p.append q).Nil) (c : E(G) → κ) :
    (p.append q).firstColor c hpq = q.firstColor c hq := by
  cases hp
  simp [firstColor]

/-- The last color of `p.append q` agrees with `q.lastColor` when `q` is nonempty. -/
theorem lastColor_append_right (p : G.Walk x y) {q : G.Walk y z} (hq : ¬ q.Nil)
    (hpq : ¬ (p.append q).Nil) (c : E(G) → κ) :
    (p.append q).lastColor c hpq = q.lastColor c hq := by
  simp only [lastColor, colors_append]
  exact List.getLast_append_of_right_ne_nil _ _ (q.colors_ne_nil_of_not_nil hq c)

/-- The last color of `p.append q` agrees with `p.lastColor` when `q` is empty. -/
theorem lastColor_append_left {p : G.Walk x y} {q : G.Walk y z} (hq : q.Nil) (hp : ¬ p.Nil)
    (hpq : ¬ (p.append q).Nil) (c : E(G) → κ) :
    (p.append q).lastColor c hpq = p.lastColor c hp := by
  cases hq
  simp [lastColor]

@[simp]
theorem firstColor_reverse {p : G.Walk x y} (hp : ¬ p.Nil) (hpr : ¬ p.reverse.Nil)
    (c : E(G) → κ) :
    p.reverse.firstColor c hpr = p.lastColor c hp := by
  simp [firstColor, lastColor, List.head_reverse]

@[simp]
theorem lastColor_reverse {p : G.Walk x y} (hp : ¬ p.Nil) (hpr : ¬ p.reverse.Nil)
    (c : E(G) → κ) :
    p.reverse.lastColor c hpr = p.firstColor c hp := by
  simp [firstColor, lastColor, List.getLast_reverse]

@[simp]
theorem firstColor_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (hp : ¬ p.Nil) (hpc : ¬ (p.copy hx hy).Nil) (c : E(G) → κ) :
    (p.copy hx hy).firstColor c hpc = p.firstColor c hp := by
  subst x'
  subst y'
  simp [firstColor]

@[simp]
theorem lastColor_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (hp : ¬ p.Nil) (hpc : ¬ (p.copy hx hy).Nil) (c : E(G) → κ) :
    (p.copy hx hy).lastColor c hpc = p.lastColor c hp := by
  subst x'
  subst y'
  simp [lastColor]

/-- A walk is monochromatic if all edges it traverses have the same color. -/
def IsMonochromatic (p : G.Walk x y) (c : E(G) → κ) : Prop :=
  (p.colors c).Pairwise (· = ·)

theorem isMonochromatic_def (p : G.Walk x y) (c : E(G) → κ) :
    p.IsMonochromatic c ↔ (p.colors c).Pairwise (· = ·) := Iff.rfl

/-- Characterization of monochromaticity by pairwise equality of all traversed edge colors. -/
theorem isMonochromatic_iff (p : G.Walk x y) (c : E(G) → κ) :
    p.IsMonochromatic c ↔ ∀ γ₁ ∈ p.colors c, ∀ γ₂ ∈ p.colors c, γ₁ = γ₂ := by
  rw [isMonochromatic_def]
  induction p.colors c with
  | nil => simp
  | cons a l ih =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, ih]
      constructor
      · rintro ⟨ha, hl⟩
        refine ⟨⟨trivial, fun γ₂ h₂ ↦ ha γ₂ h₂⟩, fun γ₁ h₁ ↦ ⟨(ha γ₁ h₁).symm, hl γ₁ h₁⟩⟩
      · rintro ⟨⟨_, ha⟩, hl⟩
        exact ⟨ha, fun γ₁ h₁ γ₂ h₂ ↦ (hl γ₁ h₁).2 γ₂ h₂⟩

@[simp]
theorem isMonochromatic_nil (c : E(G) → κ) : (nil : G.Walk x x).IsMonochromatic c := by
  simp [IsMonochromatic]

@[simp]
theorem isMonochromatic_toWalk {e : β} (h : G.IsLink e x y) (c : E(G) → κ) :
    h.toWalk.IsMonochromatic c := by
  simp [IsMonochromatic]

@[simp]
theorem isMonochromatic_cons (e : β) (h : G.IsLink e x y) (p : G.Walk y z) (c : E(G) → κ) :
    (cons e h p).IsMonochromatic c ↔
      (∀ γ ∈ p.colors c, c ⟨e, h.edge_mem⟩ = γ) ∧ p.IsMonochromatic c := by
  simp [IsMonochromatic, List.pairwise_cons]

@[simp]
theorem isMonochromatic_reverse (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.IsMonochromatic c ↔ p.IsMonochromatic c := by
  simp only [isMonochromatic_iff, colors_reverse, List.mem_reverse]

/-- A walk is alternating if no two consecutive edges have the same color. -/
def IsAlternating (p : G.Walk x y) (c : E(G) → κ) : Prop :=
  (p.colors c).IsChain (· ≠ ·)

theorem isAlternating_def (p : G.Walk x y) (c : E(G) → κ) :
    p.IsAlternating c ↔ (p.colors c).IsChain (· ≠ ·) := Iff.rfl

@[simp]
theorem isAlternating_nil (c : E(G) → κ) : (nil : G.Walk x x).IsAlternating c := by
  simp [IsAlternating]

@[simp]
theorem isAlternating_toWalk {e : β} (h : G.IsLink e x y) (c : E(G) → κ) :
    h.toWalk.IsAlternating c := by
  simp [IsAlternating]

@[simp]
theorem isAlternating_cons (e : β) (h : G.IsLink e x y) (p : G.Walk y z) (c : E(G) → κ) :
    (cons e h p).IsAlternating c ↔
      (∀ hp : ¬ p.Nil, c ⟨e, h.edge_mem⟩ ≠ p.firstColor c hp) ∧ p.IsAlternating c := by
  rw [IsAlternating, colors_cons, List.isChain_cons]
  refine and_congr ?_ Iff.rfl
  cases p with
  | nil => simp
  | cons f hf p => simp [firstColor]

@[simp]
theorem isAlternating_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (c : E(G) → κ) : (p.copy hx hy).IsAlternating c ↔ p.IsAlternating c := by
  subst x'
  subst y'
  simp [IsAlternating]

/-- Concatenation `p.append q` is alternating iff both parts alternate and their junction edges
differ in color when both are nonempty. -/
theorem isAlternating_append_iff (p : G.Walk x y) (q : G.Walk y z) (c : E(G) → κ) :
    (p.append q).IsAlternating c ↔
      p.IsAlternating c ∧ q.IsAlternating c ∧
        (∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil), p.lastColor c hp ≠ q.firstColor c hq) := by
  rw [IsAlternating, colors_append, List.isChain_append, isAlternating_def, isAlternating_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases p with
  | nil => simp
  | cons e h p =>
      cases q with
      | nil => simp
      | cons f hf q =>
          simp [lastColor, firstColor, List.getLast?_eq_getLast_of_ne_nil]

/-- Concatenating two alternating walks whose junction edge colors differ yields an alternating
walk. -/
theorem IsAlternating.append {p : G.Walk x y} {q : G.Walk y z} {c : E(G) → κ}
    (hp : p.IsAlternating c) (hq : q.IsAlternating c)
    (hjoin : ∀ (hp0 : ¬ p.Nil) (hq0 : ¬ q.Nil), p.lastColor c hp0 ≠ q.firstColor c hq0) :
    (p.append q).IsAlternating c :=
  (isAlternating_append_iff p q c).mpr ⟨hp, hq, hjoin⟩

/-- The left prefix of an alternating walk concatenation is alternating. -/
theorem IsAlternating.of_append_left {p : G.Walk x y} {q : G.Walk y z} {c : E(G) → κ}
    (hpq : (p.append q).IsAlternating c) : p.IsAlternating c :=
  ((isAlternating_append_iff p q c).mp hpq).1

/-- The right suffix of an alternating walk concatenation is alternating. -/
theorem IsAlternating.of_append_right {p : G.Walk x y} {q : G.Walk y z} {c : E(G) → κ}
    (hpq : (p.append q).IsAlternating c) : q.IsAlternating c :=
  ((isAlternating_append_iff p q c).mp hpq).2.1

@[simp]
theorem isAlternating_reverse (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.IsAlternating c ↔ p.IsAlternating c := by
  rw [isAlternating_def, colors_reverse, List.isChain_reverse, isAlternating_def]
  exact List.IsChain.iff fun a b ↦ ne_comm

section SplitAlternating

variable [DecidableEq α]

/-- Any prefix `takeUntil` of an alternating walk is alternating. -/
protected theorem IsAlternating.takeUntil {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternating c) {a : α} (ha : a ∈ p.support) :
    (p.takeUntil a ha).IsAlternating c := by
  have hsup : (p.takeUntil a ha).append (p.dropUntil a ha) = p :=
    p.takeUntil_append_dropUntil ha
  rw [← hsup] at hp
  exact hp.of_append_left

/-- Any suffix `dropUntil` of an alternating walk is alternating. -/
protected theorem IsAlternating.dropUntil {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternating c) {a : α} (ha : a ∈ p.support) :
    (p.dropUntil a ha).IsAlternating c := by
  have hsup : (p.takeUntil a ha).append (p.dropUntil a ha) = p :=
    p.takeUntil_append_dropUntil ha
  rw [← hsup] at hp
  exact hp.of_append_right

end SplitAlternating

/-- An alternating trail is a trail whose consecutive edges have distinct colors. -/
def IsAlternatingTrail (p : G.Walk x y) (c : E(G) → κ) : Prop :=
  p.IsTrail ∧ p.IsAlternating c

theorem isAlternatingTrail_def (p : G.Walk x y) (c : E(G) → κ) :
    p.IsAlternatingTrail c ↔ p.IsTrail ∧ p.IsAlternating c := Iff.rfl

@[simp]
theorem isAlternatingTrail_nil (c : E(G) → κ) : (nil : G.Walk x x).IsAlternatingTrail c := by
  simp [IsAlternatingTrail]

@[simp]
theorem isAlternatingTrail_reverse (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.IsAlternatingTrail c ↔ p.IsAlternatingTrail c := by
  simp [IsAlternatingTrail]

/-- Extracts `IsTrail` from `IsAlternatingTrail`. -/
theorem IsAlternatingTrail.isTrail {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingTrail c) : p.IsTrail := hp.1

/-- Extracts `IsAlternating` from `IsAlternatingTrail`. -/
theorem IsAlternatingTrail.isAlternating {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingTrail c) : p.IsAlternating c := hp.2

/-- An alternating path is a path whose consecutive edges have distinct colors. -/
def IsAlternatingPath (p : G.Walk x y) (c : E(G) → κ) : Prop :=
  p.IsPath ∧ p.IsAlternating c

theorem isAlternatingPath_def (p : G.Walk x y) (c : E(G) → κ) :
    p.IsAlternatingPath c ↔ p.IsPath ∧ p.IsAlternating c := Iff.rfl

@[simp]
theorem isAlternatingPath_nil (c : E(G) → κ) : (nil : G.Walk x x).IsAlternatingPath c := by
  simp [IsAlternatingPath, isPath_iff_nil]

@[simp]
theorem isAlternatingPath_copy {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y')
    (c : E(G) → κ) : (p.copy hx hy).IsAlternatingPath c ↔ p.IsAlternatingPath c := by
  simp [IsAlternatingPath]

@[simp]
theorem isAlternatingPath_reverse (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.IsAlternatingPath c ↔ p.IsAlternatingPath c := by
  simp [IsAlternatingPath]

/-- Extracts `IsPath` from `IsAlternatingPath`. -/
theorem IsAlternatingPath.isPath {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingPath c) : p.IsPath := hp.1

/-- Extracts `IsAlternating` from `IsAlternatingPath`. -/
theorem IsAlternatingPath.isAlternating {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingPath c) : p.IsAlternating c := hp.2

/-- Every alternating path is an alternating trail. -/
theorem IsAlternatingPath.isAlternatingTrail {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingPath c) : p.IsAlternatingTrail c :=
  ⟨hp.isPath.isTrail, hp.isAlternating⟩

section SplitAlternatingPath

variable [DecidableEq α]

/-- Any prefix `takeUntil` of an alternating path is an alternating path. -/
protected theorem IsAlternatingPath.takeUntil {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingPath c) {a : α} (ha : a ∈ p.support) :
    (p.takeUntil a ha).IsAlternatingPath c :=
  ⟨hp.isPath.takeUntil ha, hp.isAlternating.takeUntil ha⟩

/-- Any suffix `dropUntil` of an alternating path is an alternating path. -/
protected theorem IsAlternatingPath.dropUntil {p : G.Walk x y} {c : E(G) → κ}
    (hp : p.IsAlternatingPath c) {a : α} (ha : a ∈ p.support) :
    (p.dropUntil a ha).IsAlternatingPath c :=
  ⟨hp.isPath.dropUntil ha, hp.isAlternating.dropUntil ha⟩

end SplitAlternatingPath

/-- An alternating cycle is a cycle whose consecutive edges, including the wraparound pair, have
distinct colors. -/
def IsAlternatingCycle {x : α} (p : G.Walk x x) (c : E(G) → κ) : Prop :=
  p.IsCycle ∧ p.IsAlternating c ∧ ∀ hp : ¬ p.Nil, p.firstColor c hp ≠ p.lastColor c hp

theorem isAlternatingCycle_def {x : α} (p : G.Walk x x) (c : E(G) → κ) :
    p.IsAlternatingCycle c ↔
      p.IsCycle ∧ p.IsAlternating c ∧ ∀ hp : ¬ p.Nil, p.firstColor c hp ≠ p.lastColor c hp :=
  Iff.rfl

/-- Extracts `IsCycle` from `IsAlternatingCycle`. -/
theorem IsAlternatingCycle.isCycle {p : G.Walk x x} {c : E(G) → κ}
    (hp : p.IsAlternatingCycle c) : p.IsCycle := hp.1

/-- Extracts `IsAlternating` from `IsAlternatingCycle`. -/
theorem IsAlternatingCycle.isAlternating {p : G.Walk x x} {c : E(G) → κ}
    (hp : p.IsAlternatingCycle c) : p.IsAlternating c := hp.2.1

/-- The first and last edges of an alternating cycle have distinct colors. -/
theorem IsAlternatingCycle.firstColor_ne_lastColor {p : G.Walk x x} {c : E(G) → κ}
    (hp : p.IsAlternatingCycle c) :
    p.firstColor c hp.isCycle.not_nil ≠ p.lastColor c hp.isCycle.not_nil :=
  hp.2.2 hp.isCycle.not_nil

@[simp]
theorem isAlternatingCycle_copy {x x' : α} (p : G.Walk x x) (hx : x = x') (c : E(G) → κ) :
    (p.copy hx hx).IsAlternatingCycle c ↔ p.IsAlternatingCycle c := by
  subst x'
  simp [IsAlternatingCycle]

@[simp]
theorem isAlternatingCycle_reverse {x : α} (p : G.Walk x x) (c : E(G) → κ) :
    p.reverse.IsAlternatingCycle c ↔ p.IsAlternatingCycle c := by
  simp only [isAlternatingCycle_def, isCycle_reverse, isAlternating_reverse]
  refine and_congr_right fun hc ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h hp
    have hpr : ¬ p.reverse.Nil := by simpa [← length_eq_zero_iff] using hp
    simpa [firstColor_reverse hp hpr, lastColor_reverse hp hpr, ne_comm] using h hpr
  · intro h hpr
    have hp : ¬ p.Nil := by simpa [← length_eq_zero_iff] using hpr
    simpa [firstColor_reverse hp hpr, lastColor_reverse hp hpr, ne_comm] using h hp

section TwoColoredCycleLemmas

private lemma even_length_of_isChain_ne_of_head_ne_getLast {l : List EdgeColor}
    (hl : l ≠ []) (hchain : l.IsChain (· ≠ ·)) (hwrap : l.head hl ≠ l.getLast hl) :
    Even l.length := by
  have hparity : ∀ (n : ℕ) (xs : List EdgeColor) (hxs : xs ≠ []),
      xs.length = n → xs.IsChain (· ≠ ·) →
      (Even xs.length → xs.head hxs ≠ xs.getLast hxs) ∧
      (Odd xs.length → xs.head hxs = xs.getLast hxs) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro xs hxs hn hchain_xs
        match xs with
        | [] => exact (hxs rfl).elim
        | [a] => exact ⟨fun hev ↦ by simp at hev, fun _ ↦ rfl⟩
        | [a, b] =>
            rw [List.isChain_cons_cons] at hchain_xs
            refine ⟨fun _ ↦ hchain_xs.1, fun hod ↦ ?_⟩
            obtain ⟨k, hk⟩ := hod; simp only [List.length_cons, List.length_nil] at hk; omega
        | a :: b :: c :: xs' =>
            rw [List.isChain_cons_cons, List.isChain_cons_cons] at hchain_xs
            have hac : a = c := by
              have h1 := hchain_xs.1; have h2 := hchain_xs.2.1
              cases a <;> cases b <;> cases c <;> simp_all
            have hlt : (c :: xs').length < n := by simp only [List.length_cons] at hn ⊢; omega
            have hih := ih (c :: xs').length hlt (c :: xs') (List.cons_ne_nil c xs') rfl
              hchain_xs.2.2
            have hlen : (a :: b :: c :: xs').length = (c :: xs').length + 2 := by simp
            have hhead : (a :: b :: c :: xs').head hxs =
                (c :: xs').head (List.cons_ne_nil c xs') := by simpa [List.head_cons] using hac
            have hlast : (a :: b :: c :: xs').getLast hxs =
                (c :: xs').getLast (List.cons_ne_nil c xs') := rfl
            rw [hlen, hhead, hlast]
            exact ⟨fun hev ↦ hih.1 (by simpa [Nat.even_add] using hev),
              fun hod ↦ hih.2 (by simpa [Nat.odd_add] using hod)⟩
  rcases Nat.even_or_odd l.length with hev | hod
  · exact hev
  · exact absurd ((hparity l.length l hl rfl hchain).2 hod) hwrap

/-- Every alternating cycle in a 2-edge-colored multigraph has even length. -/
theorem IsAlternatingCycle.even_length {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : Even p.length := by
  rw [← p.length_colors c]
  exact even_length_of_isChain_ne_of_head_ne_getLast
    (p.colors_ne_nil_of_not_nil hp.isCycle.not_nil c) hp.isAlternating
    hp.firstColor_ne_lastColor

/-- Every alternating cycle in a 2-edge-colored multigraph has length at least `2`. -/
theorem IsAlternatingCycle.two_le_length {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : 2 ≤ p.length := by
  have hpos : 0 < p.length := by
    cases p with
    | nil => exact (hp.isCycle.ne_nil rfl).elim
    | cons _ _ _ => simp
  obtain ⟨k, hk⟩ := hp.even_length; omega

/-- Every alternating cycle in a simple 2-edge-colored graph has length at least `4`. -/
theorem IsAlternatingCycle.four_le_length [G.Simple] {x : α} {p : G.Walk x x}
    {c : G.TwoEdgeColoring} (hp : p.IsAlternatingCycle c) : 4 ≤ p.length := by
  have hev := hp.even_length; have h2 := hp.two_le_length
  by_contra hlt
  have hlen : p.length = 2 := by obtain ⟨k, hk⟩ := hev; omega
  cases p with
  | nil => simp at hlen
  | cons e₁ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons e₂ h₂ p₂ =>
          cases p₂ with
          | cons _ _ _ => simp at hlen
          | nil =>
              have heq : e₁ = e₂ := h₁.eq h₂.symm
              have hnodup := hp.isCycle.isTrail; rw [isTrail_def] at hnodup; simp [heq] at hnodup

/-- The vertex set cardinality of an alternating cycle equals its length. -/
theorem IsAlternatingCycle.ncard_vertexSet {x : α} {p : G.Walk x x} {c : E(G) → κ}
    (hp : p.IsAlternatingCycle c) : p.vertexSet.ncard = p.length := by
  classical
  have hnodup : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.isCycle.support_tail_nodup
  have hdrop : p.support.dropLast ++ [x] = p.support := by
    simpa using List.dropLast_append_getLast p.support_ne_nil
  have hset : p.vertexSet = (p.support.dropLast.toFinset : Set α) := by
    ext z; simp only [mem_vertexSet_iff, Finset.mem_coe, List.mem_toFinset]
    refine ⟨fun hz ↦ ?_, fun hz ↦ List.dropLast_subset _ hz⟩
    have hz' : z ∈ p.support.dropLast ++ [x] := by rwa [hdrop]
    rcases List.mem_append.mp hz' with hz' | hz'
    · exact hz'
    · rw [List.mem_singleton] at hz'; subst z
      cases p with
      | nil => exact (hp.isCycle.ne_nil rfl).elim
      | cons e h q => rw [support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil]; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_dropLast,
    length_support]
  omega

/-- Every alternating cycle in a 2-edge-colored multigraph has an even number of vertices. -/
theorem IsAlternatingCycle.even_ncard_vertexSet {x : α} {p : G.Walk x x}
    {c : G.TwoEdgeColoring} (hp : p.IsAlternatingCycle c) : Even p.vertexSet.ncard :=
  hp.ncard_vertexSet ▸ hp.even_length

end TwoColoredCycleLemmas

end Walk

end Graph
