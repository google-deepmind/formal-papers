module

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Convex and Biconvex Bipartite Graphs, Straight Orderings, and Straight Paths

Reusable simple-graph theory under standard Lean axioms for convex orderings
(`SimpleGraph.IsConvexOrdering`), convex bipartite graphs (`SimpleGraph.IsConvexBipartite`),
biconvex orderings (`SimpleGraph.IsBiconvexOrdering`), biconvex bipartite graphs
(`SimpleGraph.IsBiconvexBipartite`), straight biconvex orderings
(`SimpleGraph.IsBiconvexSOrdering`), straight walks (`SimpleGraph.Walk.IsSPath`), and separating
witnesses (`pathGraph 4` and `SimpleGraph.subdividedClaw`).

## Main declarations

* **Convex and biconvex orderings & classes**: `SimpleGraph.IsConvexOrdering`,
  `SimpleGraph.IsConvexBipartite`, `SimpleGraph.IsBiconvexOrdering`,
  `SimpleGraph.IsBiconvexBipartite`, consecutive-neighbor and extreme-propagation lemmas
  (`SimpleGraph.IsConvexOrdering.adj_of_le_of_le`,
  `SimpleGraph.IsBiconvexOrdering.adj_of_le_of_le_left`,
  `SimpleGraph.IsBiconvexOrdering.adj_of_lt_of_lt_left`,
  `SimpleGraph.IsBiconvexOrdering.adj_of_le_of_le_right`,
  `SimpleGraph.IsBiconvexOrdering.adj_of_lt_of_lt_right`), part-swap and `OrderDual` symmetries
  (`SimpleGraph.dualLinearOrder`, `SimpleGraph.IsBiconvexOrdering.symm`,
  `SimpleGraph.IsBiconvexOrdering.dual`), induced-subgraph closure
  (`SimpleGraph.restrictSetLinearOrder`, `SimpleGraph.IsConvexBipartite.induce`,
  `SimpleGraph.IsBiconvexBipartite.induce`), isomorphism invariance
  (`SimpleGraph.Iso.isConvexBipartite_iff`, `SimpleGraph.Iso.isBiconvexBipartite_iff`), and
  connected-bipartition uniqueness (`SimpleGraph.Connected.isBipartiteWith_eq_or_eq_swap`).
* **Straight orderings and straight walks**: `SimpleGraph.IsBiconvexSOrdering`,
  `SimpleGraph.Walk.IsSPath`, `SimpleGraph.IsBiconvexSOrdering.symm`,
  `SimpleGraph.IsBiconvexSOrdering.dual`, `SimpleGraph.IsBiconvexSOrdering.induce`,
  `SimpleGraph.Iso.exists_isBiconvexSOrdering_iff`, `SimpleGraph.Walk.IsSPath.of_isSubwalk`,
  `SimpleGraph.Walk.IsSPath.reverse`, `SimpleGraph.Walk.isSPath_reverse_iff`.
* **Concrete witnesses & subdivided-claw separation**:
  `SimpleGraph.isBiconvexSOrdering_pathGraph_four`,
  `SimpleGraph.isBiconvexBipartite_pathGraph_four`,
  `SimpleGraph.isConvexBipartite_subdividedClaw`,
  `SimpleGraph.not_isBiconvexBipartite_subdividedClaw`.

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Convex Orderings, Biconvex Orderings, and Bipartite Classes -/

section ConvexAndBiconvex

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `(A, B)` equipped with `[LinearOrder B]` is a **convex ordering** of `G` if `(A, B)` is a
bipartition of `G` covering `Set.univ` and every vertex `a ∈ A` has an order-connected
neighborhood in `B`. -/
@[expose] def IsConvexOrdering (G : SimpleGraph V) (A B : Set V) [LinearOrder B] : Prop :=
  G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    ∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val}

lemma isConvexOrdering_def (G : SimpleGraph V) (A B : Set V) [LinearOrder B] :
    G.IsConvexOrdering A B =
      (G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        ∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val}) := rfl

@[simp, grind =] theorem isConvexOrdering_iff {A B : Set V} [LinearOrder B] :
    G.IsConvexOrdering A B ↔
      G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        ∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val} := Iff.rfl

/-- A convex ordering `(A, B)` of `G` gives `G.IsBipartiteWith A B`. -/
theorem IsConvexOrdering.isBipartiteWith {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) : G.IsBipartiteWith A B := h.1

/-- The parts `A` and `B` of a convex ordering are disjoint. -/
theorem IsConvexOrdering.disjoint {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) : Disjoint A B := h.1.disjoint

/-- The parts `A` and `B` of a convex ordering cover `Set.univ`. -/
theorem IsConvexOrdering.union_eq_univ {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) : A ∪ B = Set.univ := h.2.1

/-- Every graph admitting a convex ordering is bipartite. -/
theorem IsConvexOrdering.isBipartite {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) : G.IsBipartite := h.1.isBipartite

/-- Order-connectedness of right neighborhoods `{b : B | G.Adj a b.1}` under a convex ordering. -/
theorem IsConvexOrdering.ordConnected_right {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) {a : V} (ha : a ∈ A) :
    Set.OrdConnected {b : B | G.Adj a b.val} := h.2.2 a ha

/-- Consecutive-neighbor property on `B` under a convex ordering (`b₁ ≤ b₂ ≤ b₃`). -/
theorem IsConvexOrdering.adj_of_le_of_le {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) {a : V} {b₁ b₂ b₃ : B}
    (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) (hadj₁ : G.Adj a b₁.val) (hadj₃ : G.Adj a b₃.val) :
    G.Adj a b₂.val :=
  (h.ordConnected_right (h.1.mem_of_mem_adj' b₁.property hadj₁)).out hadj₁ hadj₃ ⟨h₁₂, h₂₃⟩

/-- Strict consecutive-neighbor property on `B` under a convex ordering (`b₁ < b₂ < b₃`). -/
theorem IsConvexOrdering.adj_of_lt_of_lt {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) {a : V} {b₁ b₂ b₃ : B}
    (h₁₂ : b₁ < b₂) (h₂₃ : b₂ < b₃) (hadj₁ : G.Adj a b₁.val) (hadj₃ : G.Adj a b₃.val) :
    G.Adj a b₂.val :=
  h.adj_of_le_of_le h₁₂.le h₂₃.le hadj₁ hadj₃

/-- If `a` is adjacent to both the minimum and maximum vertices of `B` under a convex ordering,
then `a` is adjacent to every vertex of `B`. -/
theorem IsConvexOrdering.adj_forall_of_isLeast_of_isGreatest {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) {a : V} {bMin bMax : B}
    (hMin : IsLeast (Set.univ : Set B) bMin) (hMax : IsGreatest (Set.univ : Set B) bMax)
    (hadjMin : G.Adj a bMin.val) (hadjMax : G.Adj a bMax.val) (b : B) : G.Adj a b.val :=
  h.adj_of_le_of_le (hMin.2 (Set.mem_univ b)) (hMax.2 (Set.mem_univ b)) hadjMin hadjMax

/-- A simple graph `G` is **convex bipartite** if it admits a convex ordering `(A, B)`. -/
@[expose] def IsConvexBipartite (G : SimpleGraph V) : Prop :=
  ∃ (A B : Set V) (_ : LinearOrder B), G.IsConvexOrdering A B

lemma isConvexBipartite_def (G : SimpleGraph V) :
    G.IsConvexBipartite = ∃ (A B : Set V) (_ : LinearOrder B), G.IsConvexOrdering A B := rfl

@[simp, grind =] theorem isConvexBipartite_iff :
    G.IsConvexBipartite ↔ ∃ (A B : Set V) (_ : LinearOrder B), G.IsConvexOrdering A B := Iff.rfl

/-- Any convex ordering of `G` witnesses `G.IsConvexBipartite`. -/
theorem IsConvexOrdering.isConvexBipartite {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) : G.IsConvexBipartite := ⟨A, B, ‹_›, h⟩

/-- Every convex bipartite graph is bipartite. -/
theorem IsConvexBipartite.isBipartite (h : G.IsConvexBipartite) : G.IsBipartite :=
  let ⟨_, _, _, hord⟩ := h; hord.isBipartite

/-- `(A, B)` equipped with `[LinearOrder A]` and `[LinearOrder B]` is a **biconvex ordering** of
`G` if `(A, B)` is a bipartition of `G` covering `Set.univ`, every `b ∈ B` has an order-connected
neighborhood in `A`, and every `a ∈ A` has an order-connected neighborhood in `B`. -/
@[expose] def IsBiconvexOrdering (G : SimpleGraph V) (A B : Set V)
    [LinearOrder A] [LinearOrder B] : Prop :=
  G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    (∀ b ∈ B, Set.OrdConnected {a : A | G.Adj a.val b}) ∧
    (∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val})

lemma isBiconvexOrdering_def (G : SimpleGraph V) (A B : Set V)
    [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexOrdering A B =
      (G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (∀ b ∈ B, Set.OrdConnected {a : A | G.Adj a.val b}) ∧
        (∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val})) := rfl

@[simp, grind =] theorem isBiconvexOrdering_iff {A B : Set V}
    [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexOrdering A B ↔
      G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (∀ b ∈ B, Set.OrdConnected {a : A | G.Adj a.val b}) ∧
        (∀ a ∈ A, Set.OrdConnected {b : B | G.Adj a b.val}) := Iff.rfl

/-- A biconvex ordering `(A, B)` of `G` gives `G.IsBipartiteWith A B`. -/
theorem IsBiconvexOrdering.isBipartiteWith {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : G.IsBipartiteWith A B := h.1

/-- The parts `A` and `B` of a biconvex ordering are disjoint. -/
theorem IsBiconvexOrdering.disjoint {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : Disjoint A B := h.1.disjoint

/-- The parts `A` and `B` of a biconvex ordering cover `Set.univ`. -/
theorem IsBiconvexOrdering.union_eq_univ {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : A ∪ B = Set.univ := h.2.1

/-- Every graph admitting a biconvex ordering is bipartite. -/
theorem IsBiconvexOrdering.isBipartite {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : G.IsBipartite := h.1.isBipartite

/-- Order-connectedness of left neighborhoods `{a : A | G.Adj a.1 b}` under a biconvex ordering. -/
theorem IsBiconvexOrdering.ordConnected_left {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {b : V} (hb : b ∈ B) :
    Set.OrdConnected {a : A | G.Adj a.val b} := h.2.2.1 b hb

/-- Order-connectedness of right neighborhoods `{b : B | G.Adj a b.1}` under a biconvex
ordering. -/
theorem IsBiconvexOrdering.ordConnected_right {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {a : V} (ha : a ∈ A) :
    Set.OrdConnected {b : B | G.Adj a b.val} := h.2.2.2 a ha

/-- Every biconvex ordering `(A, B)` of `G` is in particular a convex ordering `(A, B)` of `G`. -/
theorem IsBiconvexOrdering.isConvexOrdering {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : G.IsConvexOrdering A B := ⟨h.1, h.2.1, h.2.2.2⟩

/-- Consecutive-neighbor property on `A` (`a₁ ≤ a₂ ≤ a₃`): if `b` is adjacent to both `a₁` and
`a₃`, then `b` is adjacent to `a₂`. -/
theorem IsBiconvexOrdering.adj_of_le_of_le_left {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {a₁ a₂ a₃ : A} {b : V}
    (h₁₂ : a₁ ≤ a₂) (h₂₃ : a₂ ≤ a₃) (hadj₁ : G.Adj a₁.val b) (hadj₃ : G.Adj a₃.val b) :
    G.Adj a₂.val b :=
  (h.ordConnected_left (h.1.mem_of_mem_adj a₁.property hadj₁)).out hadj₁ hadj₃ ⟨h₁₂, h₂₃⟩

/-- Strict consecutive-neighbor property on `A` (`a₁ < a₂ < a₃`). -/
theorem IsBiconvexOrdering.adj_of_lt_of_lt_left {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {a₁ a₂ a₃ : A} {b : V}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (hadj₁ : G.Adj a₁.val b) (hadj₃ : G.Adj a₃.val b) :
    G.Adj a₂.val b :=
  h.adj_of_le_of_le_left h₁₂.le h₂₃.le hadj₁ hadj₃

/-- Consecutive-neighbor property on `B` (`b₁ ≤ b₂ ≤ b₃`): if `a` is adjacent to both `b₁` and
`b₃`, then `a` is adjacent to `b₂`. -/
theorem IsBiconvexOrdering.adj_of_le_of_le_right {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {a : V} {b₁ b₂ b₃ : B}
    (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) (hadj₁ : G.Adj a b₁.val) (hadj₃ : G.Adj a b₃.val) :
    G.Adj a b₂.val :=
  h.isConvexOrdering.adj_of_le_of_le h₁₂ h₂₃ hadj₁ hadj₃

/-- Strict consecutive-neighbor property on `B` (`b₁ < b₂ < b₃`). -/
theorem IsBiconvexOrdering.adj_of_lt_of_lt_right {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) {a : V} {b₁ b₂ b₃ : B}
    (h₁₂ : b₁ < b₂) (h₂₃ : b₂ < b₃) (hadj₁ : G.Adj a b₁.val) (hadj₃ : G.Adj a b₃.val) :
    G.Adj a b₂.val :=
  h.isConvexOrdering.adj_of_lt_of_lt h₁₂ h₂₃ hadj₁ hadj₃

/-- If `b` is adjacent to both the minimum and maximum vertices of `A` under a biconvex ordering,
then `b` is adjacent to every vertex of `A`. -/
theorem IsBiconvexOrdering.adj_forall_of_isLeast_of_isGreatest_left {A B : Set V}
    [LinearOrder A] [LinearOrder B] (h : G.IsBiconvexOrdering A B) {aMin aMax : A} {b : V}
    (hMin : IsLeast (Set.univ : Set A) aMin) (hMax : IsGreatest (Set.univ : Set A) aMax)
    (hadjMin : G.Adj aMin.val b) (hadjMax : G.Adj aMax.val b) (a : A) : G.Adj a.val b :=
  h.adj_of_le_of_le_left (hMin.2 (Set.mem_univ a)) (hMax.2 (Set.mem_univ a)) hadjMin hadjMax

/-- If `a` is adjacent to both the minimum and maximum vertices of `B` under a biconvex ordering,
then `a` is adjacent to every vertex of `B`. -/
theorem IsBiconvexOrdering.adj_forall_of_isLeast_of_isGreatest_right {A B : Set V}
    [LinearOrder A] [LinearOrder B] (h : G.IsBiconvexOrdering A B) {a : V} {bMin bMax : B}
    (hMin : IsLeast (Set.univ : Set B) bMin) (hMax : IsGreatest (Set.univ : Set B) bMax)
    (hadjMin : G.Adj a bMin.val) (hadjMax : G.Adj a bMax.val) (b : B) : G.Adj a b.val :=
  h.isConvexOrdering.adj_forall_of_isLeast_of_isGreatest hMin hMax hadjMin hadjMax b

/-- A simple graph `G` is **biconvex bipartite** if it admits a biconvex ordering `(A, B)`. -/
@[expose] def IsBiconvexBipartite (G : SimpleGraph V) : Prop :=
  ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexOrdering A B

lemma isBiconvexBipartite_def (G : SimpleGraph V) :
    G.IsBiconvexBipartite =
      ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexOrdering A B := rfl

@[simp, grind =] theorem isBiconvexBipartite_iff :
    G.IsBiconvexBipartite ↔
      ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexOrdering A B := Iff.rfl

/-- Any biconvex ordering of `G` witnesses `G.IsBiconvexBipartite`. -/
theorem IsBiconvexOrdering.isBiconvexBipartite {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : G.IsBiconvexBipartite := ⟨A, B, ‹_›, ‹_›, h⟩

/-- Every biconvex bipartite graph is convex bipartite. -/
theorem IsBiconvexBipartite.isConvexBipartite (h : G.IsBiconvexBipartite) : G.IsConvexBipartite :=
  let ⟨A, B, _, ordB, hord⟩ := h; ⟨A, B, ordB, hord.isConvexOrdering⟩

/-- Every biconvex bipartite graph is bipartite. -/
theorem IsBiconvexBipartite.isBipartite (h : G.IsBiconvexBipartite) : G.IsBipartite :=
  h.isConvexBipartite.isBipartite

/-- Swapping `(A, B) ↦ (B, A)` preserves `SimpleGraph.IsBiconvexOrdering`. -/
theorem IsBiconvexOrdering.symm {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) : G.IsBiconvexOrdering B A := by
  refine ⟨h.1.symm, Set.union_comm A B ▸ h.2.1, ?_, ?_⟩
  · intro a ha; convert h.2.2.2 a ha using 1; ext b; exact G.adj_comm b.val a
  · intro b hb; convert h.2.2.1 b hb using 1; ext a; exact G.adj_comm b a.val

/-- Symmetry equivalence of `SimpleGraph.IsBiconvexOrdering` under swapping `A` and `B`. -/
theorem isBiconvexOrdering_comm {A B : Set V} [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexOrdering A B ↔ G.IsBiconvexOrdering B A := ⟨.symm, .symm⟩

/-- Canonical dual linear order on a type `α` lifted from `OrderDual α` (`αᵒᵈ`). -/
abbrev dualLinearOrder (α : Type*) [LinearOrder α] : LinearOrder α :=
  LinearOrder.lift' (OrderDual.toDual : α → αᵒᵈ) OrderDual.toDual.injective

lemma dualLinearOrder_def (α : Type*) [LinearOrder α] :
    dualLinearOrder α =
      LinearOrder.lift' (OrderDual.toDual : α → αᵒᵈ) OrderDual.toDual.injective := rfl

/-- Non-strict inequality in `dualLinearOrder α` reverses inequality in `α`. -/
theorem dualLinearOrder_le_iff {α : Type*} [LinearOrder α] {x y : α} :
    @LE.le α (dualLinearOrder α).toLE x y ↔ y ≤ x := Iff.rfl

/-- Strict inequality in `dualLinearOrder α` reverses strict inequality in `α`. -/
theorem dualLinearOrder_lt_iff {α : Type*} [LinearOrder α] {x y : α} :
    @LT.lt α (dualLinearOrder α).toLT x y ↔ y < x := Iff.rfl

private lemma ordConnected_dualLinearOrder {α : Type*} [LinearOrder α] {s : Set α}
    (hs : Set.OrdConnected s) :
    @Set.OrdConnected α (dualLinearOrder α).toPreorder s :=
  @Set.OrdConnected.mk α (dualLinearOrder α).toPreorder s
    fun _ hx _ hy _ hz ↦ hs.out hy hx ⟨hz.2, hz.1⟩

/-- Reversing the linear order on `B` via `OrderDual` preserves `IsConvexOrdering`. -/
theorem IsConvexOrdering.dual_right {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) :
    @IsConvexOrdering V G A B (dualLinearOrder B) :=
  ⟨h.1, h.2.1, fun a ha ↦ ordConnected_dualLinearOrder (h.2.2 a ha)⟩

/-- Reversing the linear order on `A` via `OrderDual` preserves `IsBiconvexOrdering`. -/
theorem IsBiconvexOrdering.dual_left {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) :
    @IsBiconvexOrdering V G A B (dualLinearOrder A) ‹LinearOrder B› :=
  ⟨h.1, h.2.1, fun b hb ↦ ordConnected_dualLinearOrder (h.2.2.1 b hb), h.2.2.2⟩

/-- Reversing the linear order on `B` via `OrderDual` preserves `IsBiconvexOrdering`. -/
theorem IsBiconvexOrdering.dual_right {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) :
    @IsBiconvexOrdering V G A B ‹LinearOrder A› (dualLinearOrder B) :=
  ⟨h.1, h.2.1, h.2.2.1, fun a ha ↦ ordConnected_dualLinearOrder (h.2.2.2 a ha)⟩

/-- Simultaneously reversing the linear orders on `A` and `B` via `OrderDual` preserves
`IsBiconvexOrdering`. -/
theorem IsBiconvexOrdering.dual {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) :
    @IsBiconvexOrdering V G A B (dualLinearOrder A) (dualLinearOrder B) :=
  @IsBiconvexOrdering.dual_right V G A B (dualLinearOrder A) ‹LinearOrder B› h.dual_left

/-- Restricting a linear order on `X : Set V` to `Subtype.val ⁻¹' X : Set S`. -/
abbrev restrictSetLinearOrder {S X : Set V} [LinearOrder X] :
    LinearOrder (Subtype.val ⁻¹' X : Set S) :=
  LinearOrder.lift' (fun x : (Subtype.val ⁻¹' X : Set S) ↦ (⟨x.val.val, x.property⟩ : X))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : X ↦ a.val) h)))

/-- Non-strict inequality in `restrictSetLinearOrder` reduces to inequality in `X`. -/
theorem restrictSetLinearOrder_le_iff {S X : Set V} [LinearOrder X]
    {x y : (Subtype.val ⁻¹' X : Set S)} :
    @LE.le _ restrictSetLinearOrder.toLE x y ↔
      (⟨x.val.val, x.property⟩ : X) ≤ (⟨y.val.val, y.property⟩ : X) := Iff.rfl

/-- Strict inequality in `restrictSetLinearOrder` reduces to strict inequality in `X`. -/
theorem restrictSetLinearOrder_lt_iff {S X : Set V} [LinearOrder X]
    {x y : (Subtype.val ⁻¹' X : Set S)} :
    @LT.lt _ restrictSetLinearOrder.toLT x y ↔
      (⟨x.val.val, x.property⟩ : X) < (⟨y.val.val, y.property⟩ : X) := Iff.rfl

/-- Restricting a convex ordering `(A, B)` of `G` to `S : Set V` yields a convex ordering of
`G.induce S`. -/
theorem IsConvexOrdering.induce {A B : Set V} [LinearOrder B]
    (h : G.IsConvexOrdering A B) (S : Set V) :
    @IsConvexOrdering S (G.induce S) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      restrictSetLinearOrder :=
  ⟨⟨Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp h.1.disjoint hxA hxB,
      fun _ _ hadj ↦ h.1.mem_of_adj hadj⟩,
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.eq_univ_iff_forall.mp h.2.1 x.val,
    fun a ha ↦ @Set.OrdConnected.mk _ restrictSetLinearOrder.toPreorder _
      fun b₁ hb₁ b₂ hb₂ _ hb₃ ↦
        (h.2.2 a.val ha).out (x := ⟨b₁.val.val, b₁.property⟩) hb₁ (y :=
            ⟨b₂.val.val, b₂.property⟩) hb₂ hb₃⟩

/-- Every induced subgraph `G.induce S` of a convex bipartite graph `G` is convex bipartite. -/
theorem IsConvexBipartite.induce (h : G.IsConvexBipartite) (S : Set V) :
    (G.induce S).IsConvexBipartite :=
  let ⟨A, B, _, hord⟩ := h
  ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B, restrictSetLinearOrder, hord.induce S⟩

/-- Restricting a biconvex ordering `(A, B)` of `G` to `S : Set V` yields a biconvex ordering of
`G.induce S`. -/
theorem IsBiconvexOrdering.induce {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexOrdering A B) (S : Set V) :
    @IsBiconvexOrdering S (G.induce S) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      restrictSetLinearOrder restrictSetLinearOrder :=
  have hconv := h.isConvexOrdering.induce S
  ⟨hconv.1, hconv.2.1,
    fun b hb ↦ @Set.OrdConnected.mk _ restrictSetLinearOrder.toPreorder _
      fun a₁ ha₁ a₂ ha₂ _ ha₃ ↦
        (h.2.2.1 b.val hb).out (x := ⟨a₁.val.val, a₁.property⟩) ha₁ (y :=
            ⟨a₂.val.val, a₂.property⟩) ha₂ ha₃,
    hconv.2.2⟩

/-- Every induced subgraph `G.induce S` of a biconvex bipartite graph `G` is biconvex
bipartite. -/
theorem IsBiconvexBipartite.induce (h : G.IsBiconvexBipartite) (S : Set V) :
    (G.induce S).IsBiconvexBipartite :=
  let ⟨A, B, _, _, hord⟩ := h
  ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B, restrictSetLinearOrder, restrictSetLinearOrder,
    hord.induce S⟩

private lemma isConvexBipartite_of_iso (e : G ≃g H) (h : H.IsConvexBipartite) :
    G.IsConvexBipartite := by
  obtain ⟨A, B, ordB, hord⟩ := h
  let ordB' : LinearOrder (e ⁻¹' B) :=
    LinearOrder.lift' (fun b : (e ⁻¹' B : Set V) ↦ (⟨e b.val, b.property⟩ : B))
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  refine ⟨e ⁻¹' A, e ⁻¹' B, ordB', ⟨?_, ?_, ?_⟩⟩
  · exact ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hord.1.disjoint hxA hxB,
      fun x y hadj ↦ hord.1.mem_of_adj (e.map_adj_iff.mpr hadj)⟩
  · exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.eq_univ_iff_forall.mp hord.2.1 (e x)
  · intro a ha; refine ⟨fun b₁ hb₁ b₂ hb₂ b₃ hb₃ ↦ ?_⟩
    exact e.map_adj_iff.mp ((hord.2.2 (e a) ha).out (x := ⟨e b₁.val, b₁.property⟩)
      (e.map_adj_iff.mpr hb₁) (y := ⟨e b₂.val, b₂.property⟩) (e.map_adj_iff.mpr hb₂) hb₃)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsConvexBipartite`. -/
theorem Iso.isConvexBipartite_iff (e : G ≃g H) :
    G.IsConvexBipartite ↔ H.IsConvexBipartite :=
  ⟨isConvexBipartite_of_iso e.symm, isConvexBipartite_of_iso e⟩

private lemma isBiconvexBipartite_of_iso (e : G ≃g H) (h : H.IsBiconvexBipartite) :
    G.IsBiconvexBipartite := by
  obtain ⟨A, B, ordA, ordB, hord⟩ := h
  let ordA' : LinearOrder (e ⁻¹' A) :=
    LinearOrder.lift' (fun a : (e ⁻¹' A : Set V) ↦ (⟨e a.val, a.property⟩ : A))
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  let ordB' : LinearOrder (e ⁻¹' B) :=
    LinearOrder.lift' (fun b : (e ⁻¹' B : Set V) ↦ (⟨e b.val, b.property⟩ : B))
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  refine ⟨e ⁻¹' A, e ⁻¹' B, ordA', ordB', ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hord.1.disjoint hxA hxB,
      fun x y hadj ↦ hord.1.mem_of_adj (e.map_adj_iff.mpr hadj)⟩
  · exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.eq_univ_iff_forall.mp hord.2.1 (e x)
  · intro b hb; refine ⟨fun a₁ ha₁ a₂ ha₂ a₃ ha₃ ↦ ?_⟩
    exact e.map_adj_iff.mp ((hord.2.2.1 (e b) hb).out (x := ⟨e a₁.val, a₁.property⟩)
      (e.map_adj_iff.mpr ha₁) (y := ⟨e a₂.val, a₂.property⟩) (e.map_adj_iff.mpr ha₂) ha₃)
  · intro a ha; refine ⟨fun b₁ hb₁ b₂ hb₂ b₃ hb₃ ↦ ?_⟩
    exact e.map_adj_iff.mp ((hord.2.2.2 (e a) ha).out (x := ⟨e b₁.val, b₁.property⟩)
      (e.map_adj_iff.mpr hb₁) (y := ⟨e b₂.val, b₂.property⟩) (e.map_adj_iff.mpr hb₂) hb₃)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsBiconvexBipartite`. -/
theorem Iso.isBiconvexBipartite_iff (e : G ≃g H) :
    G.IsBiconvexBipartite ↔ H.IsBiconvexBipartite :=
  ⟨isBiconvexBipartite_of_iso e.symm, isBiconvexBipartite_of_iso e⟩

/-- In a connected simple graph `G`, any two bipartitions `(A₁, B₁)` and `(A₂, B₂)` covering
`Set.univ` coincide up to swapping the two parts. -/
theorem Connected.isBipartiteWith_eq_or_eq_swap (hconn : G.Connected) {A₁ B₁ A₂ B₂ : Set V}
    (hb₁ : G.IsBipartiteWith A₁ B₁) (hu₁ : A₁ ∪ B₁ = Set.univ)
    (hb₂ : G.IsBipartiteWith A₂ B₂) (hu₂ : A₂ ∪ B₂ = Set.univ) :
    (A₁ = A₂ ∧ B₁ = B₂) ∨ (A₁ = B₂ ∧ B₁ = A₂) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have memR {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) (x : V) :
      x ∈ B ↔ x ∉ A := ⟨fun hxB hxA ↦ Set.disjoint_left.mp hb.disjoint hxA hxB,
    fun hxA ↦ (Set.eq_univ_iff_forall.mp hu x).resolve_left hxA⟩
  have step {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ)
      {x y : V} (hxy : G.Adj x y) : x ∈ A ↔ y ∉ A :=
    ⟨fun hx hy ↦ Set.disjoint_left.mp hb.disjoint hy (hb.mem_of_mem_adj hx hxy),
      fun hy ↦ hb.mem_of_mem_adj' ((memR hb hu y).mpr hy) hxy⟩
  have walk_inv {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) :
      ∀ {x y : V} (_ : G.Walk x y), (x ∈ A₁ ↔ x ∈ A) → (y ∈ A₁ ↔ y ∈ A) := by
    intro x y p; induction p with
    | nil => exact id
    | @cons _ _ _ hab _ ih =>
      have h1 := step hb₁ hu₁ hab; have h2 := step hb hu hab; exact fun h ↦ ih (by tauto)
  by_cases hs : v₀ ∈ A₁ ↔ v₀ ∈ A₂
  · have hA : A₁ = A₂ := Set.ext fun x ↦ let ⟨p⟩ := hconn.preconnected v₀ x; walk_inv hb₂ hu₂ p hs
    exact .inl ⟨hA, Set.ext fun x ↦ by rw [memR hb₁ hu₁, memR hb₂ hu₂, hA]⟩
  · have hu₂' : B₂ ∪ A₂ = Set.univ := Set.union_comm A₂ B₂ ▸ hu₂
    have hs' : v₀ ∈ A₁ ↔ v₀ ∈ B₂ := by rw [memR hb₂ hu₂]; tauto
    have hAB : A₁ = B₂ := Set.ext fun x ↦
      let ⟨p⟩ := hconn.preconnected v₀ x; walk_inv hb₂.symm hu₂' p hs'
    exact .inr ⟨hAB, Set.ext fun x ↦ by rw [memR hb₁ hu₁, memR hb₂.symm hu₂', hAB]⟩

/-- In a connected graph `G` with `G.IsBipartiteWith A B` and `B.Nonempty`, every vertex `a ∈ A`
has at least one neighbor in `B`. -/
theorem IsBipartiteWith.exists_adj_mem_right_of_connected {A B : Set V}
    (hb : G.IsBipartiteWith A B) (hconn : G.Connected) (hB : B.Nonempty) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, G.Adj a b := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨p⟩ := hconn.preconnected a b₀
  cases p with
  | nil => exact False.elim (Set.disjoint_left.mp hb.disjoint ha hb₀)
  | @cons _ w _ haw _ => exact ⟨w, hb.mem_of_mem_adj ha haw, haw⟩

/-- In a connected graph `G` with `G.IsBipartiteWith A B` and `A.Nonempty`, every vertex `b ∈ B`
has at least one neighbor in `A`. -/
theorem IsBipartiteWith.exists_adj_mem_left_of_connected {A B : Set V}
    (hb : G.IsBipartiteWith A B) (hconn : G.Connected) (hA : A.Nonempty) {b : V} (hbB : b ∈ B) :
    ∃ a ∈ A, G.Adj a b :=
  let ⟨a, ha, hba⟩ := hb.symm.exists_adj_mem_right_of_connected hconn hA hbB
  ⟨a, ha, hba.symm⟩

end ConvexAndBiconvex

/-! ### 2. Cross Edges, Biconvex `S`-Orderings, and `S`-Paths -/

section SOrderingAndSPath

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `(A, B)` equipped with `[LinearOrder A]` and `[LinearOrder B]` is a **biconvex `S`-ordering**
(straight biconvex ordering) of `G` if it is a biconvex ordering of `G` and every pair of cross
edges `a₁ b₂`, `a₂ b₁` (`a₁ < a₂` in `A`, `b₁ < b₂` in `B`) forces `G.Adj a₁.1 b₁.1` or
`G.Adj a₂.1 b₂.1`. -/
@[expose] def IsBiconvexSOrdering (G : SimpleGraph V) (A B : Set V)
    [LinearOrder A] [LinearOrder B] : Prop :=
  G.IsBiconvexOrdering A B ∧
    ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
      a₁ < a₂ → b₁ < b₂ → G.Adj a₁.val b₂.val → G.Adj a₂.val b₁.val →
        G.Adj a₁.val b₁.val ∨ G.Adj a₂.val b₂.val

lemma isBiconvexSOrdering_def (G : SimpleGraph V) (A B : Set V)
    [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexSOrdering A B =
      (G.IsBiconvexOrdering A B ∧
        ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
          a₁ < a₂ → b₁ < b₂ → G.Adj a₁.val b₂.val → G.Adj a₂.val b₁.val →
            G.Adj a₁.val b₁.val ∨ G.Adj a₂.val b₂.val) := rfl

@[simp, grind =] theorem isBiconvexSOrdering_iff {A B : Set V}
    [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexSOrdering A B ↔
      G.IsBiconvexOrdering A B ∧
        ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
          a₁ < a₂ → b₁ < b₂ → G.Adj a₁.val b₂.val → G.Adj a₂.val b₁.val →
            G.Adj a₁.val b₁.val ∨ G.Adj a₂.val b₂.val := Iff.rfl

/-- Every biconvex `S`-ordering of `G` is a biconvex ordering of `G`. -/
theorem IsBiconvexSOrdering.isBiconvexOrdering {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsBiconvexOrdering A B := h.1

/-- Every biconvex `S`-ordering of `G` is a convex ordering of `G`. -/
theorem IsBiconvexSOrdering.isConvexOrdering {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsConvexOrdering A B := h.1.isConvexOrdering

/-- Every biconvex `S`-ordering `(A, B)` of `G` gives `G.IsBipartiteWith A B`. -/
theorem IsBiconvexSOrdering.isBipartiteWith {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsBipartiteWith A B := h.1.isBipartiteWith

/-- The parts `A` and `B` of a biconvex `S`-ordering are disjoint. -/
theorem IsBiconvexSOrdering.disjoint {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : Disjoint A B := h.1.disjoint

/-- The parts `A` and `B` of a biconvex `S`-ordering cover `Set.univ`. -/
theorem IsBiconvexSOrdering.union_eq_univ {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : A ∪ B = Set.univ := h.1.union_eq_univ

/-- Every graph admitting a biconvex `S`-ordering is bipartite. -/
theorem IsBiconvexSOrdering.isBipartite {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsBipartite := h.1.isBipartite

/-- Any biconvex `S`-ordering of `G` witnesses `G.IsBiconvexBipartite`. -/
theorem IsBiconvexSOrdering.isBiconvexBipartite {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsBiconvexBipartite := h.1.isBiconvexBipartite

/-- Cross-edge resolution in a biconvex `S`-ordering. -/
theorem IsBiconvexSOrdering.adj_or_adj_of_cross {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (h₁₂ : G.Adj a₁.val b₂.val) (h₂₁ : G.Adj a₂.val b₁.val) :
    G.Adj a₁.val b₁.val ∨ G.Adj a₂.val b₂.val := h.2 ha hb h₁₂ h₂₁

/-- Swapping `(A, B) ↦ (B, A)` preserves `SimpleGraph.IsBiconvexSOrdering`. -/
theorem IsBiconvexSOrdering.symm {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) : G.IsBiconvexSOrdering B A :=
  ⟨h.1.symm, fun _ _ _ _ hb ha h₁₂ h₂₁ ↦
    (h.2 ha hb h₂₁.symm h₁₂.symm).imp Adj.symm Adj.symm⟩

/-- Symmetry equivalence of `SimpleGraph.IsBiconvexSOrdering` under swapping `A` and `B`. -/
theorem isBiconvexSOrdering_comm {A B : Set V} [LinearOrder A] [LinearOrder B] :
    G.IsBiconvexSOrdering A B ↔ G.IsBiconvexSOrdering B A := ⟨.symm, .symm⟩

/-- Simultaneously reversing the linear orders on `A` and `B` via `OrderDual` preserves
`SimpleGraph.IsBiconvexSOrdering`. -/
theorem IsBiconvexSOrdering.dual {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) :
    @IsBiconvexSOrdering V G A B (dualLinearOrder A) (dualLinearOrder B) :=
  ⟨h.1.dual, fun _ _ _ _ ha hb h₁₂ h₂₁ ↦ (h.2 ha hb h₂₁ h₁₂).symm⟩

/-- Restricting a biconvex `S`-ordering `(A, B)` of `G` to `S : Set V` yields a biconvex
`S`-ordering of `G.induce S`. -/
theorem IsBiconvexSOrdering.induce {A B : Set V} [LinearOrder A] [LinearOrder B]
    (h : G.IsBiconvexSOrdering A B) (S : Set V) :
    @IsBiconvexSOrdering S (G.induce S) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      restrictSetLinearOrder restrictSetLinearOrder :=
  ⟨h.1.induce S, fun a₁ a₂ b₁ b₂ ha hb h₁₂ h₂₁ ↦
    h.2 (a₁ := ⟨a₁.val.val, a₁.property⟩) (a₂ := ⟨a₂.val.val, a₂.property⟩)
      (b₁ := ⟨b₁.val.val, b₁.property⟩) (b₂ := ⟨b₂.val.val, b₂.property⟩) ha hb h₁₂ h₂₁⟩

private lemma exists_isBiconvexSOrdering_of_iso (e : G ≃g H)
    (h : ∃ (A B : Set W) (_ : LinearOrder A) (_ : LinearOrder B), H.IsBiconvexSOrdering A B) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B := by
  obtain ⟨A, B, ordA, ordB, hS⟩ := h
  let ordA' : LinearOrder (e ⁻¹' A) :=
    LinearOrder.lift' (fun a : (e ⁻¹' A : Set V) ↦ (⟨e a.val, a.property⟩ : A))
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  let ordB' : LinearOrder (e ⁻¹' B) :=
    LinearOrder.lift' (fun b : (e ⁻¹' B : Set V) ↦ (⟨e b.val, b.property⟩ : B))
      (fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)))
  refine ⟨e ⁻¹' A, e ⁻¹' B, ordA', ordB', ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hS.1.1.disjoint hxA hxB,
      fun x y hadj ↦ hS.1.1.mem_of_adj (e.map_adj_iff.mpr hadj)⟩
  · exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.eq_univ_iff_forall.mp hS.1.2.1 (e x)
  · intro b hb; refine ⟨fun a₁ ha₁ a₂ ha₂ a₃ ha₃ ↦ ?_⟩
    exact e.map_adj_iff.mp ((hS.1.2.2.1 (e b) hb).out (x := ⟨e a₁.val, a₁.property⟩)
      (e.map_adj_iff.mpr ha₁) (y := ⟨e a₂.val, a₂.property⟩) (e.map_adj_iff.mpr ha₂) ha₃)
  · intro a ha; refine ⟨fun b₁ hb₁ b₂ hb₂ b₃ hb₃ ↦ ?_⟩
    exact e.map_adj_iff.mp ((hS.1.2.2.2 (e a) ha).out (x := ⟨e b₁.val, b₁.property⟩)
      (e.map_adj_iff.mpr hb₁) (y := ⟨e b₂.val, b₂.property⟩) (e.map_adj_iff.mpr hb₂) hb₃)
  · intro a₁ a₂ b₁ b₂ ha hb h₁₂ h₂₁
    exact (hS.2 (a₁ := ⟨e a₁.val, a₁.property⟩) (a₂ := ⟨e a₂.val, a₂.property⟩)
      (b₁ := ⟨e b₁.val, b₁.property⟩) (b₂ := ⟨e b₂.val, b₂.property⟩) ha hb
      (e.map_adj_iff.mpr h₁₂) (e.map_adj_iff.mpr h₂₁)).imp e.map_adj_iff.mp e.map_adj_iff.mp

/-- Graph isomorphisms preserve and reflect the existence of a biconvex `S`-ordering. -/
theorem Iso.exists_isBiconvexSOrdering_iff (e : G ≃g H) :
    (∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B) ↔
      (∃ (A B : Set W) (_ : LinearOrder A) (_ : LinearOrder B), H.IsBiconvexSOrdering A B) :=
  ⟨exists_isBiconvexSOrdering_of_iso e.symm, exists_isBiconvexSOrdering_of_iso e⟩

/-- A walk `p : G.Walk u v` is an **`S`-path** (straight walk) with respect to `(A, B)` if `p`
contains no pair of cross edges `s(a₁.1, b₂.1)` and `s(a₂.1, b₁.1)` (`a₁ < a₂`, `b₁ < b₂`). -/
@[expose] def Walk.IsSPath {G : SimpleGraph V} (A B : Set V) [LinearOrder A] [LinearOrder B]
    {u v : V} (p : G.Walk u v) : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
    a₁ < a₂ → b₁ < b₂ →
      ¬ (s(a₁.val, b₂.val) ∈ p.edges ∧ s(a₂.val, b₁.val) ∈ p.edges)

lemma Walk.isSPath_def {G : SimpleGraph V} (A B : Set V) [LinearOrder A] [LinearOrder B]
    {u v : V} (p : G.Walk u v) :
    p.IsSPath A B =
      (∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        a₁ < a₂ → b₁ < b₂ →
          ¬ (s(a₁.val, b₂.val) ∈ p.edges ∧ s(a₂.val, b₁.val) ∈ p.edges)) := rfl

@[simp, grind =] theorem Walk.isSPath_iff {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} {p : G.Walk u v} :
    p.IsSPath A B ↔
      ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄,
        a₁ < a₂ → b₁ < b₂ →
          ¬ (s(a₁.val, b₂.val) ∈ p.edges ∧ s(a₂.val, b₁.val) ∈ p.edges) := Iff.rfl

/-- Elimination rule for `SimpleGraph.Walk.IsSPath` forbidding pairs of cross edges in `p.edges`. -/
theorem Walk.IsSPath.not_and_mem_edges {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} {p : G.Walk u v} (hp : p.IsSPath A B) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ < a₂) (hb : b₁ < b₂) :
    ¬ (s(a₁.val, b₂.val) ∈ p.edges ∧ s(a₂.val, b₁.val) ∈ p.edges) := hp ha hb

/-- Every trivial walk `Walk.nil` is an `S`-path. -/
theorem Walk.isSPath_nil {A B : Set V} [LinearOrder A] [LinearOrder B] (u : V) :
    (Walk.nil : G.Walk u u).IsSPath A B := by simp

/-- Any subwalk of an `S`-path is an `S`-path. -/
theorem Walk.IsSPath.of_isSubwalk {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hp : p.IsSPath A B) (hsub : q.IsSubwalk p) : q.IsSPath A B := by
  obtain ⟨ru, rv, rfl⟩ := hsub
  exact fun _ _ _ _ ha hb ⟨h1, h2⟩ ↦
    hp ha hb ⟨by simp [Walk.edges_append, h1], by simp [Walk.edges_append, h2]⟩

/-- Reversing an `S`-path produces an `S`-path. -/
theorem Walk.IsSPath.reverse {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} {p : G.Walk u v} (hp : p.IsSPath A B) : p.reverse.IsSPath A B :=
  fun _ _ _ _ ha hb h ↦ hp ha hb
    (by simpa only [Walk.edges_reverse, List.mem_reverse] using h)

/-- Reversing a walk preserves and reflects `SimpleGraph.Walk.IsSPath`. -/
@[grind =] theorem Walk.isSPath_reverse_iff {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} (p : G.Walk u v) : p.reverse.IsSPath A B ↔ p.IsSPath A B :=
  ⟨fun h ↦ p.reverse_reverse ▸ h.reverse, Walk.IsSPath.reverse⟩

/-- Swapping `(A, B) ↦ (B, A)` preserves `SimpleGraph.Walk.IsSPath`. -/
theorem Walk.IsSPath.symm {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} {p : G.Walk u v} (hp : p.IsSPath A B) : p.IsSPath B A :=
  fun b₁ b₂ a₁ a₂ hb ha ⟨h1, h2⟩ ↦
    hp ha hb ⟨Sym2.eq_swap (a := b₂.val) (b := a₁.val) ▸ h2,
      Sym2.eq_swap (a := b₁.val) (b := a₂.val) ▸ h1⟩

/-- Symmetry equivalence of `SimpleGraph.Walk.IsSPath` under swapping `A` and `B`. -/
theorem Walk.isSPath_comm {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} (p : G.Walk u v) : p.IsSPath A B ↔ p.IsSPath B A := ⟨.symm, .symm⟩

/-- Simultaneously reversing `<_A` and `<_B` via `OrderDual` preserves `Walk.IsSPath`. -/
theorem Walk.IsSPath.dual {A B : Set V} [LinearOrder A] [LinearOrder B]
    {u v : V} {p : G.Walk u v} (hp : p.IsSPath A B) :
    @Walk.IsSPath V G A B (dualLinearOrder A) (dualLinearOrder B) u v p :=
  fun _ _ _ _ ha hb ⟨h1, h2⟩ ↦ hp ha hb ⟨h2, h1⟩

end SOrderingAndSPath

/-! ### 3. Concrete Witnesses and Subdivided-Claw Separation -/

section SubdividedClaw

/-- The `4`-vertex path `pathGraph 4` equipped with `A = {0, 2}` (`0 < 2`) and `B = {1, 3}`
(`1 < 3`) is a biconvex `S`-ordering. -/
theorem isBiconvexSOrdering_pathGraph_four :
    (pathGraph 4).IsBiconvexSOrdering ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) := by
  let A : Set (Fin 4) := {0, 2}
  let B : Set (Fin 4) := {1, 3}
  have memA (x : Fin 4) : x ∈ A ↔ x = 0 ∨ x = 2 := by simp [A]
  have memB (x : Fin 4) : x ∈ B ↔ x = 1 ∨ x = 3 := by simp [B]
  have hbip : (pathGraph 4).IsBipartiteWith A B :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA] at hxA; rw [memB] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA, memB]; revert u v hadj; decide }
  have huniv : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, memA, memB, Set.mem_univ, iff_true]; revert x; decide
  refine ⟨⟨hbip, huniv, ?_, ?_⟩, ?_⟩
  · intro b _; refine ⟨?_⟩; rintro ⟨a₁, ha₁⟩ h1 ⟨a₃, ha₃⟩ h3 ⟨a₂, ha₂⟩ ⟨h12, h23⟩
    change a₁ ≤ a₂ at h12; change a₂ ≤ a₃ at h23
    have h2 : a₂ = a₁ ∨ a₂ = a₃ := by
      rcases (memA a₁).mp ha₁ with rfl | rfl <;>
        rcases (memA a₂).mp ha₂ with rfl | rfl <;>
        rcases (memA a₃).mp ha₃ with rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact False.elim ((by decide : ¬ ((2 : Fin 4) ≤ 0)) h12) |
          exact False.elim ((by decide : ¬ ((2 : Fin 4) ≤ 0)) h23)
    rcases h2 with rfl | rfl; exacts [h1, h3]
  · intro a _; refine ⟨?_⟩; rintro ⟨b₁, hb₁⟩ h1 ⟨b₃, hb₃⟩ h3 ⟨b₂, hb₂⟩ ⟨h12, h23⟩
    change b₁ ≤ b₂ at h12; change b₂ ≤ b₃ at h23
    have h2 : b₂ = b₁ ∨ b₂ = b₃ := by
      rcases (memB b₁).mp hb₁ with rfl | rfl <;>
        rcases (memB b₂).mp hb₂ with rfl | rfl <;>
        rcases (memB b₃).mp hb₃ with rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 1)) h12) |
          exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 1)) h23)
    rcases h2 with rfl | rfl; exacts [h1, h3]
  · rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ha hb h12 _
    change a₁ < a₂ at ha; change b₁ < b₂ at hb
    have ha1 : a₁ = 0 := by
      rcases (memA a₁).mp ha₁ with rfl | rfl
      · rfl
      · rcases (memA a₂).mp ha₂ with rfl | rfl
        · exact False.elim ((by decide : ¬ ((2 : Fin 4) < 0)) ha)
        · exact False.elim ((by decide : ¬ ((2 : Fin 4) < 2)) ha)
    have hb2 : b₂ = 3 := by
      rcases (memB b₂).mp hb₂ with rfl | rfl
      · rcases (memB b₁).mp hb₁ with rfl | rfl
        · exact False.elim ((by decide : ¬ ((1 : Fin 4) < 1)) hb)
        · exact False.elim ((by decide : ¬ ((3 : Fin 4) < 1)) hb)
      · rfl
    have hnot : ¬ (pathGraph 4).Adj 0 3 := by decide
    exact False.elim (hnot (ha1 ▸ hb2 ▸ h12))

/-- The `4`-vertex path `pathGraph 4` is biconvex bipartite. -/
theorem isBiconvexBipartite_pathGraph_four : (pathGraph 4).IsBiconvexBipartite :=
  isBiconvexSOrdering_pathGraph_four.isBiconvexBipartite

/-- The `7`-vertex subdivided claw `subdividedClaw` is convex bipartite (`A = {0, 4, 5, 6}`,
`B = {1, 2, 3}` ordered `1 < 2 < 3`). -/
theorem isConvexBipartite_subdividedClaw : subdividedClaw.IsConvexBipartite := by
  let A : Set (Fin 7) := {0, 4, 5, 6}
  let B : Set (Fin 7) := {1, 2, 3}
  have memA (x : Fin 7) : x ∈ A ↔ x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by simp [A]
  have memB (x : Fin 7) : x ∈ B ↔ x = 1 ∨ x = 2 ∨ x = 3 := by simp [B]
  have hbip : subdividedClaw.IsBipartiteWith A B :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA] at hxA; rw [memB] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA, memB]; revert u v hadj; decide }
  have huniv : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, memA, memB, Set.mem_univ, iff_true]; revert x; decide
  refine ⟨A, B, inferInstance, ⟨hbip, huniv, fun a ha ↦ ⟨?_⟩⟩⟩
  rintro ⟨b₁, hb₁⟩ h1 ⟨b₃, hb₃⟩ h3 ⟨b₂, hb₂⟩ ⟨h12, h23⟩
  change subdividedClaw.Adj a b₁ at h1; change subdividedClaw.Adj a b₃ at h3
  change b₁ ≤ b₂ at h12; change b₂ ≤ b₃ at h23; change subdividedClaw.Adj a b₂
  rcases (memA a).mp ha with rfl | rfl | rfl | rfl
  · rcases (memB b₂).mp hb₂ with rfl | rfl | rfl <;> decide
  · obtain rfl : b₁ = 1 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 4 x → x = 1) b₁ h1
    obtain rfl : b₃ = 1 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 4 x → x = 1) b₃ h3
    obtain rfl : b₂ = 1 := le_antisymm h23 h12
    exact h1
  · obtain rfl : b₁ = 2 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 5 x → x = 2) b₁ h1
    obtain rfl : b₃ = 2 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 5 x → x = 2) b₃ h3
    obtain rfl : b₂ = 2 := le_antisymm h23 h12
    exact h1
  · obtain rfl : b₁ = 3 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 6 x → x = 3) b₁ h1
    obtain rfl : b₃ = 3 :=
      (by decide : ∀ x : Fin 7, subdividedClaw.Adj 6 x → x = 3) b₃ h3
    obtain rfl : b₂ = 3 := le_antisymm h23 h12
    exact h1

/-- The `7`-vertex subdivided claw `subdividedClaw` is not biconvex bipartite, strictly separating
convex bipartite trees from biconvex bipartite graphs. -/
theorem not_isBiconvexBipartite_subdividedClaw : ¬ subdividedClaw.IsBiconvexBipartite := by
  rintro ⟨A, B, ordA, ordB, hbic⟩
  let A₀ : Set (Fin 7) := {0, 4, 5, 6}
  let B₀ : Set (Fin 7) := {1, 2, 3}
  have memA₀ (x : Fin 7) : x ∈ A₀ ↔ x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by simp [A₀]
  have memB₀ (x : Fin 7) : x ∈ B₀ ↔ x = 1 ∨ x = 2 ∨ x = 3 := by simp [B₀]
  have hbip₀ : subdividedClaw.IsBipartiteWith A₀ B₀ :=
    { disjoint := Set.disjoint_left.mpr fun x hxA hxB ↦ by
        rw [memA₀] at hxA; rw [memB₀] at hxB; revert x hxA hxB; decide
      mem_of_adj := fun u v hadj ↦ by
        simp only [memA₀, memB₀]; revert u v hadj; decide }
  have huniv₀ : A₀ ∪ B₀ = Set.univ := by
    ext x; simp only [Set.mem_union, memA₀, memB₀, Set.mem_univ, iff_true]; revert x; decide
  suffices hfalse : ∀ (ordA₀ : LinearOrder A₀) (ordB₀ : LinearOrder B₀),
      ¬ @IsBiconvexOrdering (Fin 7) subdividedClaw A₀ B₀ ordA₀ ordB₀ by
    rcases isTree_subdividedClaw.connected.isBipartiteWith_eq_or_eq_swap
        hbic.1 hbic.2.1 hbip₀ huniv₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfalse ordA ordB hbic
    · exact hfalse ordB ordA hbic.symm
  intro ordA₀ ordB₀ hbic₀
  let a₀ : A₀ := ⟨0, by simp [A₀]⟩
  let leaf : Fin 3 → A₀ := fun
    | 0 => ⟨4, by simp [A₀]⟩
    | 1 => ⟨5, by simp [A₀]⟩
    | 2 => ⟨6, by simp [A₀]⟩
  let stem : Fin 3 → Fin 7 := fun | 0 => 1 | 1 => 2 | 2 => 3
  have hne₀ (i : Fin 3) : leaf i ≠ a₀ := by fin_cases i <;> decide
  have hinj : Function.Injective leaf := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [leaf]
  have hN (i : Fin 3) (x : A₀) : subdividedClaw.Adj x.val (stem i) ↔ x = a₀ ∨ x = leaf i := by
    rcases x with ⟨x, hx⟩
    have hx' : x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 := (memA₀ x).mp hx
    simp only [Subtype.ext_iff, a₀]
    clear hx
    fin_cases i <;> (dsimp only [leaf, stem]; revert x hx'; decide)
  have no_same_side (i j : Fin 3) (hij : i ≠ j)
      (hside : (@LT.lt A₀ ordA₀.toLT (leaf i) a₀ ∧ @LT.lt A₀ ordA₀.toLT (leaf j) a₀) ∨
        (@LT.lt A₀ ordA₀.toLT a₀ (leaf i) ∧ @LT.lt A₀ ordA₀.toLT a₀ (leaf j))) : False := by
    have hlj_ne_li : leaf j ≠ leaf i := hinj.ne hij.symm
    have hli_ne_lj : leaf i ≠ leaf j := hinj.ne hij
    rcases hside with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩
    · rcases @lt_trichotomy A₀ ordA₀ (leaf i) (leaf j) with hij_lt | heq | hji_lt
      · have hmem := @IsBiconvexOrdering.adj_of_lt_of_lt_left _ _ A₀ B₀ ordA₀ ordB₀ hbic₀
          _ _ _ _ hij_lt hj0 ((hN i (leaf i)).mpr (.inr rfl)) ((hN i a₀).mpr (.inl rfl))
        exact ((hN i (leaf j)).mp hmem).elim (hne₀ j) hlj_ne_li
      · exact hli_ne_lj heq
      · have hmem := @IsBiconvexOrdering.adj_of_lt_of_lt_left _ _ A₀ B₀ ordA₀ ordB₀ hbic₀
          _ _ _ _ hji_lt hi0 ((hN j (leaf j)).mpr (.inr rfl)) ((hN j a₀).mpr (.inl rfl))
        exact ((hN j (leaf i)).mp hmem).elim (hne₀ i) hli_ne_lj
    · rcases @lt_trichotomy A₀ ordA₀ (leaf i) (leaf j) with hij_lt | heq | hji_lt
      · have hmem := @IsBiconvexOrdering.adj_of_lt_of_lt_left _ _ A₀ B₀ ordA₀ ordB₀ hbic₀
          _ _ _ _ hi0 hij_lt ((hN j a₀).mpr (.inl rfl)) ((hN j (leaf j)).mpr (.inr rfl))
        exact ((hN j (leaf i)).mp hmem).elim (hne₀ i) hli_ne_lj
      · exact hli_ne_lj heq
      · have hmem := @IsBiconvexOrdering.adj_of_lt_of_lt_left _ _ A₀ B₀ ordA₀ ordB₀ hbic₀
          _ _ _ _ hj0 hji_lt ((hN i a₀).mpr (.inl rfl)) ((hN i (leaf i)).mpr (.inr rfl))
        exact ((hN i (leaf j)).mp hmem).elim (hne₀ j) hlj_ne_li
  have tri (i : Fin 3) :
      @LT.lt A₀ ordA₀.toLT (leaf i) a₀ ∨ @LT.lt A₀ ordA₀.toLT a₀ (leaf i) :=
    (@lt_trichotomy A₀ ordA₀ (leaf i) a₀).elim Or.inl fun h ↦
      h.elim (fun heq ↦ False.elim (hne₀ i heq)) Or.inr
  rcases tri 0 with h0 | h0 <;> rcases tri 1 with h1 | h1 <;> rcases tri 2 with h2 | h2
  exacts [no_same_side 0 1 (by decide) (.inl ⟨h0, h1⟩),
    no_same_side 0 1 (by decide) (.inl ⟨h0, h1⟩),
    no_same_side 0 2 (by decide) (.inl ⟨h0, h2⟩),
    no_same_side 1 2 (by decide) (.inr ⟨h1, h2⟩),
    no_same_side 1 2 (by decide) (.inl ⟨h1, h2⟩),
    no_same_side 0 2 (by decide) (.inr ⟨h0, h2⟩),
    no_same_side 0 1 (by decide) (.inr ⟨h0, h1⟩),
    no_same_side 0 1 (by decide) (.inr ⟨h0, h1⟩)]

end SubdividedClaw

end SimpleGraph

end
