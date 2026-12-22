module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# $H$-Partitions, BFS-Layering, Layered Width, and Five-Type Edge Classification

This module develops the graph-theoretic framework of $H$-partitions, breadth-first search (BFS)
layering, layered width, and the five-type edge classification underlying the planar graph product
structure theorem and bounded queue-number theory of Dujmović, Joret, Micek, Morin, Ueckerdt, and
Wood (2020). All definitions and theorems are universe-polymorphic, assume no finiteness on the
vertex sets unless explicitly stated (for `Finset`-valued bag-layer intersections), and rely solely
on standard Lean axioms.

## Main definitions

* `SimpleGraph.HPartition`: an $H$-partition of a simple graph `G` indexed by a simple graph `H`,
  assigning each vertex `v` of `G` to a bag `part v` so that every edge of `G` is either intra-bag
  or connects adjacent bags of `H`.
* `SimpleGraph.HPartition.bag`, `SimpleGraph.HPartition.IsIntraBag`,
  `SimpleGraph.HPartition.IsInterBag`: bags and the intra-bag / inter-bag endpoint relations.
* `SimpleGraph.bfsLayer`, `SimpleGraph.IsIntraLayer`, `SimpleGraph.IsInterLayer`: BFS layer index
  `G.dist root v` and the intra-layer / inter-layer endpoint relations from a root vertex `root`.
* `SimpleGraph.HPartition.bagLayerSet`, `SimpleGraph.HPartition.HasLayeredWidth`,
  `SimpleGraph.HPartition.bagLayer`: intersections of bags with BFS layers and layered width
  (defined via `Set.Finite` and `Set.ncard` in full generality, with a `Finset` API under
  `[Finite V]`).
* `SimpleGraph.HPartition.IsIntraLayerIntraBag`, `SimpleGraph.HPartition.IsIntraLayerInterBag`,
  `SimpleGraph.HPartition.IsInterLayerIntraBag`,
  `SimpleGraph.HPartition.IsInterLayerInterBagAligned`,
  `SimpleGraph.HPartition.IsInterLayerInterBagCrossing`: the five DJMMUW edge classes with respect
  to an $H$-partition, root vertex, and bag ordering `π`.

## Main results

* `SimpleGraph.HPartition.isIntraBag_or_isInterBag_of_adj`: every edge of `G` is intra-bag or
  inter-bag.
* `SimpleGraph.isIntraLayer_or_isInterLayer_of_adj`: every edge of `G` is intra-layer or
  inter-layer with respect to any root vertex.
* `SimpleGraph.HPartition.hasLayeredWidth_iff_card_le`: equivalence between `HasLayeredWidth` and
  the `Finset.card` bound on `bagLayer` for finite graphs.
* `SimpleGraph.HPartition.five_type_edge_classification`: with respect to an injective bag ordering
  `π : W → α` into a linear order `α`, every edge of `G` falls into one of the five DJMMUW edge
  classes, which are pairwise disjoint.
* `SimpleGraph.HPartition.hasLayeredWidth_one_id`,
  `SimpleGraph.HPartition.completeFourTwoPartition_hasLayeredWidth_two`,
  `SimpleGraph.HPartition.not_completeFourTwoPartition_hasLayeredWidth_one`,
  `SimpleGraph.HPartition.completeFourTwoPartition_five_edge_classes_nonempty`: general and
  concrete non-vacuity witnesses for `HPartition`, exact layered width, and all five edge classes.

## References

* V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt, and D. R. Wood (2020),
  *Planar graphs have bounded queue-number*, Journal of the ACM 67(4), Article 22.
* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ## $H$-Partitions, Bags, and Intra- and Inter-Bag Relations -/

/-- An $H$-partition of a simple graph `G` indexed by a simple graph `H`: a map `part : V → W`
sending every edge of `G` either within a single bag or between adjacent bags of `H`. -/
@[ext]
structure HPartition (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The bag index assigned to each vertex of `G`. -/
  part : V → W
  /-- Endpoints of any edge of `G` lie in the same bag or in adjacent bags of `H`. -/
  adj_part : ∀ {u v : V}, G.Adj u v → part u = part v ∨ H.Adj (part u) (part v)

namespace HPartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The bag `A_x = {v ∈ V(G) | P.part v = x}` associated with a vertex `x ∈ V(H)`. -/
def bag (P : G.HPartition H) (x : W) : Set V := {v | P.part v = x}

/-- Membership characterization for `HPartition.bag`. -/
@[simp]
theorem mem_bag_iff (P : G.HPartition H) {x : W} {v : V} : v ∈ P.bag x ↔ P.part v = x :=
  Iff.rfl

/-- The bags of an $H$-partition cover the vertex set of `G`. -/
theorem iUnion_bag (P : G.HPartition H) : (⋃ x : W, P.bag x) = Set.univ := by
  ext v
  simp

/-- Distinct bags of an $H$-partition are disjoint. -/
theorem disjoint_bag (P : G.HPartition H) {x y : W} (hxy : x ≠ y) :
    Disjoint (P.bag x) (P.bag y) := by
  rw [Set.disjoint_iff]
  rintro v ⟨hvx, hvy⟩
  exact hxy (hvx.symm.trans hvy)

/-- Two vertices `u, v` are *intra-bag* in `P` if they belong to the same bag
(`P.part u = P.part v`). -/
def IsIntraBag (P : G.HPartition H) (u v : V) : Prop :=
  P.part u = P.part v

/-- Definitional characterization of `HPartition.IsIntraBag`. -/
@[simp]
theorem isIntraBag_def (P : G.HPartition H) (u v : V) :
    P.IsIntraBag u v ↔ P.part u = P.part v :=
  Iff.rfl

/-- `HPartition.IsIntraBag` is reflexive. -/
theorem IsIntraBag.refl (P : G.HPartition H) (u : V) : P.IsIntraBag u u :=
  rfl

/-- `HPartition.IsIntraBag` is symmetric. -/
theorem IsIntraBag.symm {P : G.HPartition H} {u v : V} (h : P.IsIntraBag u v) :
    P.IsIntraBag v u :=
  Eq.symm h

/-- `HPartition.IsIntraBag` is transitive. -/
theorem IsIntraBag.trans {P : G.HPartition H} {u v w : V}
    (huv : P.IsIntraBag u v) (hvw : P.IsIntraBag v w) : P.IsIntraBag u w :=
  Eq.trans huv hvw

/-- Two vertices `u, v` are *inter-bag* in `P` if their bags are adjacent in `H`. -/
def IsInterBag (P : G.HPartition H) (u v : V) : Prop :=
  H.Adj (P.part u) (P.part v)

/-- Definitional characterization of `HPartition.IsInterBag`. -/
@[simp]
theorem isInterBag_def (P : G.HPartition H) (u v : V) :
    P.IsInterBag u v ↔ H.Adj (P.part u) (P.part v) :=
  Iff.rfl

/-- `HPartition.IsInterBag` is symmetric. -/
theorem IsInterBag.symm {P : G.HPartition H} {u v : V} (h : P.IsInterBag u v) :
    P.IsInterBag v u :=
  SimpleGraph.Adj.symm h

/-- Inter-bag vertices lie in distinct bags. -/
theorem IsInterBag.ne_part {P : G.HPartition H} {u v : V} (h : P.IsInterBag u v) :
    P.part u ≠ P.part v :=
  H.ne_of_adj h

/-- Inter-bag and intra-bag relations are mutually exclusive. -/
theorem IsInterBag.not_isIntraBag {P : G.HPartition H} {u v : V} (h : P.IsInterBag u v) :
    ¬ P.IsIntraBag u v :=
  h.ne_part

/-- Every edge of `G` is either intra-bag or inter-bag in `P`. -/
theorem isIntraBag_or_isInterBag_of_adj (P : G.HPartition H) {u v : V} (hadj : G.Adj u v) :
    P.IsIntraBag u v ∨ P.IsInterBag u v :=
  P.adj_part hadj

/-- The discrete identity $G$-partition placing each vertex of `G` in its own singleton bag. -/
def id (G : SimpleGraph V) : G.HPartition G where
  part := _root_.id
  adj_part hadj := Or.inr hadj

/-- Every graph homomorphism `f : G →g H` induces an $H$-partition of `G`. -/
def ofHom (f : G →g H) : G.HPartition H where
  part := f
  adj_part hadj := Or.inr (f.map_rel hadj)

/-- The trivial single-bag partition of `G` into the edgeless one-vertex graph. -/
def trivial (G : SimpleGraph V) : G.HPartition (⊥ : SimpleGraph PUnit) where
  part _ := PUnit.unit
  adj_part _ := Or.inl rfl

end HPartition

/-! ## BFS Layering and Intra- and Inter-Layer Relations -/

/-- The BFS layer index of `v` from `root` in `G`, defined as the graph distance `G.dist root v`.
For vertices reachable from `root` (in particular, when `G` is connected), this equals the true
shortest-path distance from `root`. -/
noncomputable def bfsLayer (G : SimpleGraph V) (root v : V) : ℕ :=
  G.dist root v

/-- Definitional characterization of `SimpleGraph.bfsLayer`. -/
@[simp]
theorem bfsLayer_def (G : SimpleGraph V) (root v : V) : G.bfsLayer root v = G.dist root v :=
  rfl

/-- The root lies in BFS layer `0`. -/
theorem bfsLayer_self (G : SimpleGraph V) (root : V) : G.bfsLayer root root = 0 :=
  G.dist_self

/-- Among vertices reachable from `root`, `root` is the unique vertex in BFS layer `0`. -/
theorem bfsLayer_eq_zero_iff {G : SimpleGraph V} {root v : V} (hr : G.Reachable root v) :
    G.bfsLayer root v = 0 ↔ v = root := by
  rw [bfsLayer_def, hr.dist_eq_zero_iff, eq_comm]

/-- Two vertices `u, v` are *intra-layer* from `root` if they lie in the same BFS layer. -/
def IsIntraLayer (G : SimpleGraph V) (root u v : V) : Prop :=
  G.dist root u = G.dist root v

/-- Definitional characterization of `SimpleGraph.IsIntraLayer`. -/
@[simp]
theorem isIntraLayer_def (G : SimpleGraph V) (root u v : V) :
    G.IsIntraLayer root u v ↔ G.dist root u = G.dist root v :=
  Iff.rfl

/-- `SimpleGraph.IsIntraLayer` is reflexive. -/
theorem IsIntraLayer.refl (G : SimpleGraph V) (root u : V) : G.IsIntraLayer root u u :=
  rfl

/-- `SimpleGraph.IsIntraLayer` is symmetric. -/
theorem IsIntraLayer.symm {G : SimpleGraph V} {root u v : V} (h : G.IsIntraLayer root u v) :
    G.IsIntraLayer root v u :=
  Eq.symm h

/-- `SimpleGraph.IsIntraLayer` is transitive. -/
theorem IsIntraLayer.trans {G : SimpleGraph V} {root u v w : V}
    (huv : G.IsIntraLayer root u v) (hvw : G.IsIntraLayer root v w) :
    G.IsIntraLayer root u w :=
  Eq.trans huv hvw

/-- Two vertices `u, v` are *inter-layer* from `root` if their BFS layers differ by exactly `1`. -/
def IsInterLayer (G : SimpleGraph V) (root u v : V) : Prop :=
  G.dist root u + 1 = G.dist root v ∨ G.dist root v + 1 = G.dist root u

/-- Definitional characterization of `SimpleGraph.IsInterLayer`. -/
@[simp]
theorem isInterLayer_def (G : SimpleGraph V) (root u v : V) :
    G.IsInterLayer root u v ↔
      G.dist root u + 1 = G.dist root v ∨ G.dist root v + 1 = G.dist root u :=
  Iff.rfl

/-- `SimpleGraph.IsInterLayer` is symmetric. -/
theorem IsInterLayer.symm {G : SimpleGraph V} {root u v : V} (h : G.IsInterLayer root u v) :
    G.IsInterLayer root v u :=
  Or.symm h

/-- Inter-layer and intra-layer relations are mutually exclusive. -/
theorem IsInterLayer.not_isIntraLayer {G : SimpleGraph V} {root u v : V}
    (h : G.IsInterLayer root u v) : ¬ G.IsIntraLayer root u v := by
  rw [isInterLayer_def] at h
  rw [isIntraLayer_def]
  omega

/-- Every edge of `G` is either intra-layer or inter-layer with respect to any root vertex
`root`. -/
theorem isIntraLayer_or_isInterLayer_of_adj (G : SimpleGraph V) (root : V) {u v : V}
    (hadj : G.Adj u v) : G.IsIntraLayer root u v ∨ G.IsInterLayer root u v := by
  rw [isIntraLayer_def, isInterLayer_def]
  rcases hadj.diff_dist_adj (u := root) with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · by_cases h0 : G.dist root u = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))

/-! ## Bag-Layer Intersections and Layered Width -/

namespace HPartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The intersection `A_x ∩ V_d` of bag `x` with BFS layer `d` from `root`. -/
def bagLayerSet (P : G.HPartition H) (root : V) (x : W) (d : ℕ) : Set V :=
  {v | P.part v = x ∧ G.dist root v = d}

/-- Membership characterization for `HPartition.bagLayerSet`. -/
@[simp]
theorem mem_bagLayerSet_iff (P : G.HPartition H) (root : V) {x : W} {d : ℕ} {v : V} :
    v ∈ P.bagLayerSet root x d ↔ P.part v = x ∧ G.dist root v = d :=
  Iff.rfl

/-- Each bag-layer intersection is contained in the corresponding bag. -/
theorem bagLayerSet_subset_bag (P : G.HPartition H) (root : V) (x : W) (d : ℕ) :
    P.bagLayerSet root x d ⊆ P.bag x :=
  fun _ hv => hv.1

/-- An $H$-partition `P` has *layered width* at most `w` from `root` if every bag-layer
intersection `A_x ∩ V_d` is finite and has cardinality at most `w`. -/
def HasLayeredWidth (P : G.HPartition H) (root : V) (w : ℕ) : Prop :=
  ∀ (x : W) (d : ℕ), (P.bagLayerSet root x d).Finite ∧ (P.bagLayerSet root x d).ncard ≤ w

/-- Definitional characterization of `HPartition.HasLayeredWidth`. -/
@[simp]
theorem hasLayeredWidth_def (P : G.HPartition H) (root : V) (w : ℕ) :
    P.HasLayeredWidth root w ↔
      ∀ (x : W) (d : ℕ), (P.bagLayerSet root x d).Finite ∧ (P.bagLayerSet root x d).ncard ≤ w :=
  Iff.rfl

/-- Layered width is monotone in the width bound `w`. -/
theorem HasLayeredWidth.mono {P : G.HPartition H} {root : V} {w₁ w₂ : ℕ}
    (h : P.HasLayeredWidth root w₁) (hle : w₁ ≤ w₂) : P.HasLayeredWidth root w₂ :=
  fun x d => ⟨(h x d).1, (h x d).2.trans hle⟩

/-- The discrete identity $G$-partition has layered width `1` from every root. -/
theorem hasLayeredWidth_one_id (G : SimpleGraph V) (root : V) :
    (HPartition.id G).HasLayeredWidth root 1 := by
  intro x d
  have hsub : (HPartition.id G).bagLayerSet root x d ⊆ {x} := fun v hv => hv.1
  have hfin : ((HPartition.id G).bagLayerSet root x d).Finite :=
    (Set.finite_singleton x).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    ((HPartition.id G).bagLayerSet root x d).ncard ≤ ({x} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_singleton x)
    _ = 1 := Set.ncard_singleton x

/-- For a finite vertex type `V`, the bag-layer intersection `A_x ∩ V_d` as a `Finset`. -/
noncomputable def bagLayer [Finite V] (P : G.HPartition H) (root : V) (x : W) (d : ℕ) :
    Finset V :=
  (Set.toFinite (P.bagLayerSet root x d)).toFinset

/-- Membership characterization for `HPartition.bagLayer`. -/
@[simp]
theorem mem_bagLayer_iff [Finite V] (P : G.HPartition H) (root : V) {x : W} {d : ℕ} {v : V} :
    v ∈ P.bagLayer root x d ↔ P.part v = x ∧ G.dist root v = d := by
  simp [bagLayer]

/-- Coercion of `HPartition.bagLayer` to `Set V` recovers `HPartition.bagLayerSet`. -/
@[simp]
theorem coe_bagLayer [Finite V] (P : G.HPartition H) (root : V) (x : W) (d : ℕ) :
    (P.bagLayer root x d : Set V) = P.bagLayerSet root x d :=
  Set.Finite.coe_toFinset _

/-- The `Finset.card` of `HPartition.bagLayer` equals the `Set.ncard` of `bagLayerSet`. -/
theorem card_bagLayer_eq_ncard [Finite V] (P : G.HPartition H) (root : V) (x : W) (d : ℕ) :
    (P.bagLayer root x d).card = (P.bagLayerSet root x d).ncard := by
  rw [← P.coe_bagLayer root x d, Set.ncard_coe_finset]

/-- For finite vertex types, `HasLayeredWidth` is equivalent to the `Finset.card` bound on every
`bagLayer`. -/
theorem hasLayeredWidth_iff_card_le [Finite V] (P : G.HPartition H) (root : V) (w : ℕ) :
    P.HasLayeredWidth root w ↔ ∀ (x : W) (d : ℕ), (P.bagLayer root x d).card ≤ w := by
  constructor
  · intro h x d
    rw [P.card_bagLayer_eq_ncard]
    exact (h x d).2
  · intro h x d
    refine ⟨Set.toFinite _, ?_⟩
    rw [← P.card_bagLayer_eq_ncard]
    exact h x d

/-! ## The Five DJMMUW Edge Classes -/

/-- Class 1: intra-layer, intra-bag pair (`G.IsIntraLayer root u v ∧ P.IsIntraBag u v`). -/
def IsIntraLayerIntraBag (P : G.HPartition H) (root u v : V) : Prop :=
  G.IsIntraLayer root u v ∧ P.IsIntraBag u v

/-- Definitional characterization of `HPartition.IsIntraLayerIntraBag`. -/
@[simp]
theorem isIntraLayerIntraBag_def (P : G.HPartition H) (root u v : V) :
    P.IsIntraLayerIntraBag root u v ↔ G.IsIntraLayer root u v ∧ P.IsIntraBag u v :=
  Iff.rfl

/-- `HPartition.IsIntraLayerIntraBag` is symmetric. -/
theorem IsIntraLayerIntraBag.symm {P : G.HPartition H} {root u v : V}
    (h : P.IsIntraLayerIntraBag root u v) : P.IsIntraLayerIntraBag root v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Class 2: intra-layer, inter-bag pair (`G.IsIntraLayer root u v ∧ P.IsInterBag u v`). -/
def IsIntraLayerInterBag (P : G.HPartition H) (root u v : V) : Prop :=
  G.IsIntraLayer root u v ∧ P.IsInterBag u v

/-- Definitional characterization of `HPartition.IsIntraLayerInterBag`. -/
@[simp]
theorem isIntraLayerInterBag_def (P : G.HPartition H) (root u v : V) :
    P.IsIntraLayerInterBag root u v ↔ G.IsIntraLayer root u v ∧ P.IsInterBag u v :=
  Iff.rfl

/-- `HPartition.IsIntraLayerInterBag` is symmetric. -/
theorem IsIntraLayerInterBag.symm {P : G.HPartition H} {root u v : V}
    (h : P.IsIntraLayerInterBag root u v) : P.IsIntraLayerInterBag root v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Class 3: inter-layer, intra-bag pair (`G.IsInterLayer root u v ∧ P.IsIntraBag u v`). -/
def IsInterLayerIntraBag (P : G.HPartition H) (root u v : V) : Prop :=
  G.IsInterLayer root u v ∧ P.IsIntraBag u v

/-- Definitional characterization of `HPartition.IsInterLayerIntraBag`. -/
@[simp]
theorem isInterLayerIntraBag_def (P : G.HPartition H) (root u v : V) :
    P.IsInterLayerIntraBag root u v ↔ G.IsInterLayer root u v ∧ P.IsIntraBag u v :=
  Iff.rfl

/-- `HPartition.IsInterLayerIntraBag` is symmetric. -/
theorem IsInterLayerIntraBag.symm {P : G.HPartition H} {root u v : V}
    (h : P.IsInterLayerIntraBag root u v) : P.IsInterLayerIntraBag root v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Class 4: inter-layer, inter-bag *aligned* (forward) pair with respect to a bag ordering
`π : W → α`, meaning the endpoint at smaller BFS distance also lies in the smaller bag under `π`. -/
def IsInterLayerInterBagAligned {α : Type*} [LT α] (P : G.HPartition H) (root : V)
    (π : W → α) (u v : V) : Prop :=
  P.IsInterBag u v ∧
    ((G.dist root u + 1 = G.dist root v ∧ π (P.part u) < π (P.part v)) ∨
      (G.dist root v + 1 = G.dist root u ∧ π (P.part v) < π (P.part u)))

/-- Definitional characterization of `HPartition.IsInterLayerInterBagAligned`. -/
@[simp]
theorem isInterLayerInterBagAligned_def {α : Type*} [LT α] (P : G.HPartition H) (root : V)
    (π : W → α) (u v : V) :
    P.IsInterLayerInterBagAligned root π u v ↔
      P.IsInterBag u v ∧
        ((G.dist root u + 1 = G.dist root v ∧ π (P.part u) < π (P.part v)) ∨
          (G.dist root v + 1 = G.dist root u ∧ π (P.part v) < π (P.part u))) :=
  Iff.rfl

/-- `HPartition.IsInterLayerInterBagAligned` is symmetric. -/
theorem IsInterLayerInterBagAligned.symm {α : Type*} [LT α] {P : G.HPartition H} {root : V}
    {π : W → α} {u v : V} (h : P.IsInterLayerInterBagAligned root π u v) :
    P.IsInterLayerInterBagAligned root π v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- An aligned inter-layer inter-bag pair is inter-layer. -/
theorem IsInterLayerInterBagAligned.isInterLayer {α : Type*} [LT α] {P : G.HPartition H}
    {root : V} {π : W → α} {u v : V} (h : P.IsInterLayerInterBagAligned root π u v) :
    G.IsInterLayer root u v := by
  rcases h.2 with ⟨hd, _⟩ | ⟨hd, _⟩
  · exact Or.inl hd
  · exact Or.inr hd

/-- An aligned inter-layer inter-bag pair is inter-bag. -/
theorem IsInterLayerInterBagAligned.isInterBag {α : Type*} [LT α] {P : G.HPartition H}
    {root : V} {π : W → α} {u v : V} (h : P.IsInterLayerInterBagAligned root π u v) :
    P.IsInterBag u v :=
  h.1

/-- Class 5: inter-layer, inter-bag *crossing* (backward) pair with respect to a bag ordering
`π : W → α`, meaning the endpoint at smaller BFS distance lies in the larger bag under `π`. -/
def IsInterLayerInterBagCrossing {α : Type*} [LT α] (P : G.HPartition H) (root : V)
    (π : W → α) (u v : V) : Prop :=
  P.IsInterBag u v ∧
    ((G.dist root u + 1 = G.dist root v ∧ π (P.part v) < π (P.part u)) ∨
      (G.dist root v + 1 = G.dist root u ∧ π (P.part u) < π (P.part v)))

/-- Definitional characterization of `HPartition.IsInterLayerInterBagCrossing`. -/
@[simp]
theorem isInterLayerInterBagCrossing_def {α : Type*} [LT α] (P : G.HPartition H) (root : V)
    (π : W → α) (u v : V) :
    P.IsInterLayerInterBagCrossing root π u v ↔
      P.IsInterBag u v ∧
        ((G.dist root u + 1 = G.dist root v ∧ π (P.part v) < π (P.part u)) ∨
          (G.dist root v + 1 = G.dist root u ∧ π (P.part u) < π (P.part v))) :=
  Iff.rfl

/-- `HPartition.IsInterLayerInterBagCrossing` is symmetric. -/
theorem IsInterLayerInterBagCrossing.symm {α : Type*} [LT α] {P : G.HPartition H} {root : V}
    {π : W → α} {u v : V} (h : P.IsInterLayerInterBagCrossing root π u v) :
    P.IsInterLayerInterBagCrossing root π v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- A crossing inter-layer inter-bag pair is inter-layer. -/
theorem IsInterLayerInterBagCrossing.isInterLayer {α : Type*} [LT α] {P : G.HPartition H}
    {root : V} {π : W → α} {u v : V} (h : P.IsInterLayerInterBagCrossing root π u v) :
    G.IsInterLayer root u v := by
  rcases h.2 with ⟨hd, _⟩ | ⟨hd, _⟩
  · exact Or.inl hd
  · exact Or.inr hd

/-- A crossing inter-layer inter-bag pair is inter-bag. -/
theorem IsInterLayerInterBagCrossing.isInterBag {α : Type*} [LT α] {P : G.HPartition H}
    {root : V} {π : W → α} {u v : V} (h : P.IsInterLayerInterBagCrossing root π u v) :
    P.IsInterBag u v :=
  h.1

/-- The aligned and crossing inter-layer inter-bag classes are mutually exclusive. -/
theorem IsInterLayerInterBagAligned.not_crossing {α : Type*} [Preorder α] {P : G.HPartition H}
    {root : V} {π : W → α} {u v : V} (h : P.IsInterLayerInterBagAligned root π u v) :
    ¬ P.IsInterLayerInterBagCrossing root π u v := by
  intro hc
  rcases h.2 with ⟨hduv, hlt⟩ | ⟨hdvu, hlt⟩ <;>
    rcases hc.2 with ⟨hduv', hlt'⟩ | ⟨hdvu', hlt'⟩
  · exact lt_asymm hlt hlt'
  · omega
  · omega
  · exact lt_asymm hlt hlt'

/-- **Five-Type Edge Classification (DJMMUW)**: with respect to an $H$-partition `P`, root vertex
`root`, and injective bag ordering `π : W → α` into a linear order `α`, every edge `G.Adj u v`
falls into one of the five mutually exclusive DJMMUW edge classes. -/
theorem five_type_edge_classification {α : Type*} [LinearOrder α] (P : G.HPartition H)
    (root : V) {π : W → α} (hπ : Function.Injective π) {u v : V} (hadj : G.Adj u v) :
    P.IsIntraLayerIntraBag root u v ∨
    P.IsIntraLayerInterBag root u v ∨
    P.IsInterLayerIntraBag root u v ∨
    P.IsInterLayerInterBagAligned root π u v ∨
    P.IsInterLayerInterBagCrossing root π u v := by
  rcases P.isIntraBag_or_isInterBag_of_adj hadj with hbag | hbag
  · rcases G.isIntraLayer_or_isInterLayer_of_adj root hadj with hlay | hlay
    · exact Or.inl ⟨hlay, hbag⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hlay, hbag⟩))
  · rcases G.isIntraLayer_or_isInterLayer_of_adj root hadj with hlay | hlay
    · exact Or.inr (Or.inl ⟨hlay, hbag⟩)
    · have hne : π (P.part u) ≠ π (P.part v) := fun h => hbag.ne_part (hπ h)
      rcases hlay with hduv | hdvu
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbag, Or.inl ⟨hduv, hlt⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbag, Or.inl ⟨hduv, hgt⟩⟩)))
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbag, Or.inr ⟨hdvu, hlt⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbag, Or.inr ⟨hdvu, hgt⟩⟩)))

/-! ## Non-Degenerate Witness -/

/-- A concrete nontrivial $K_2$-partition of $K_4$ grouping `{0, 1}` into bag `0` and `{2, 3}`
into bag `1`. -/
def completeFourTwoPartition :
    (completeGraph (Fin 4)).HPartition (completeGraph (Fin 2)) where
  part i := ⟨i.val / 2, by omega⟩
  adj_part {u v} _ := by
    by_cases h : u.val / 2 = v.val / 2
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (fun heq => h (congrArg Fin.val heq))

/-- `completeFourTwoPartition` has layered width at most `2` from root `0`. -/
theorem completeFourTwoPartition_hasLayeredWidth_two :
    completeFourTwoPartition.HasLayeredWidth 0 2 := by
  rw [hasLayeredWidth_iff_card_le]
  intro x d
  have hsub : completeFourTwoPartition.bagLayer 0 x d ⊆
      ({⟨2 * x.val, by omega⟩, ⟨2 * x.val + 1, by omega⟩} : Finset (Fin 4)) := by
    intro v hv
    rw [mem_bagLayer_iff] at hv
    have hdiv : v.val / 2 = x.val := congrArg Fin.val hv.1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases he : v.val = 2 * x.val
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (Fin.ext (by dsimp; omega))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- `completeFourTwoPartition` does not have layered width `1` from root `0` (bag `1` meets BFS
layer `1` in `{2, 3}`). -/
theorem not_completeFourTwoPartition_hasLayeredWidth_one :
    ¬ completeFourTwoPartition.HasLayeredWidth 0 1 := by
  rw [hasLayeredWidth_iff_card_le]
  push Not
  refine ⟨1, 1, ?_⟩
  have hsub : ({(2 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ⊆
      completeFourTwoPartition.bagLayer 0 1 1 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_bagLayer_iff]
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      exact SimpleGraph.dist_top_of_ne (by decide)
    · refine ⟨rfl, ?_⟩
      exact SimpleGraph.dist_top_of_ne (by decide)
  have hcard : ({(2 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).card = 2 := by decide
  have hle := Finset.card_le_card hsub
  omega

/-- All five DJMMUW edge classes are inhabited by genuine edges of $K_4$ under
`completeFourTwoPartition` rooted at `0`. -/
theorem completeFourTwoPartition_five_edge_classes_nonempty :
    ((completeGraph (Fin 4)).Adj 2 3 ∧
      completeFourTwoPartition.IsIntraLayerIntraBag 0 2 3) ∧
    ((completeGraph (Fin 4)).Adj 1 2 ∧
      completeFourTwoPartition.IsIntraLayerInterBag 0 1 2) ∧
    ((completeGraph (Fin 4)).Adj 0 1 ∧
      completeFourTwoPartition.IsInterLayerIntraBag 0 0 1) ∧
    ((completeGraph (Fin 4)).Adj 0 2 ∧
      completeFourTwoPartition.IsInterLayerInterBagAligned 0 (fun x : Fin 2 => x.val) 0 2) ∧
    ((completeGraph (Fin 4)).Adj 0 2 ∧
      completeFourTwoPartition.IsInterLayerInterBagCrossing 0 (fun x : Fin 2 => 1 -
        x.val) 0 2) := by
  have hd0 : (completeGraph (Fin 4)).dist 0 0 = 0 := SimpleGraph.dist_self
  have hd1 : (completeGraph (Fin 4)).dist 0 1 = 1 := SimpleGraph.dist_top_of_ne (by decide)
  have hd2 : (completeGraph (Fin 4)).dist 0 2 = 1 := SimpleGraph.dist_top_of_ne (by decide)
  have hd3 : (completeGraph (Fin 4)).dist 0 3 = 1 := SimpleGraph.dist_top_of_ne (by decide)
  refine ⟨⟨by decide, ?_, rfl⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, rfl⟩,
    ⟨by decide, ?_, Or.inl ⟨?_, by decide⟩⟩,
    ⟨by decide, ?_, Or.inl ⟨?_, by decide⟩⟩⟩
  · rw [isIntraLayer_def, hd2, hd3]
  · rw [isIntraLayer_def, hd1, hd2]
  · rw [isInterBag_def]; decide
  · rw [isInterLayer_def, hd0, hd1]; exact Or.inl rfl
  · rw [isInterBag_def]; decide
  · rw [hd0, hd2]
  · rw [isInterBag_def]; decide
  · rw [hd0, hd2]

end HPartition

end SimpleGraph
