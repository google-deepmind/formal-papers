module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Foundations of Ordered Simple Graphs

Foundational theory of ordered simple graphs on canonical Mathlib `SimpleGraph` carriers
equipped with order structures (`Preorder`, `PartialOrder`, `LinearOrder`, and `Fin n`):

1. **Ordered copies, containment, and avoidance**: `OrderedCopy`, `IsOrderedContained` (`F ⊑ₒ G`),
   `OrderedFree`, functoriality, forgetful bridges to `Copy`/`⊑`/`Free`, and order-iso invariance.
2. **Order reversal on `Fin n`**: `reverseOrderedGraph`, `reverseOrderedGraphIso`, edge-count
   preservation, and reversal invariance of ordered containment and avoidance.
3. **Left/right neighborhoods, extremal neighbors, and `Fin` spacing**: `leftNeighborFinset`,
   `rightNeighborFinset`, `leftDegree`, `rightDegree`, degree-sum identities, `IsLeftmostNeighbor`,
   `IsRightmostNeighbor`, farthest/closest left/right neighbor predicates, uniqueness, existence,
   strictness and span bounds, order-reversal duality, and `Fin` strict-monotone spacing.
4. **Ordered properties of `pathGraph`**: monotone-path containment characterization, left/right
   neighborhoods and degrees, reversal self-duality, and exact edge count `n - 1`.

## Main declarations

- `SimpleGraph.OrderedCopy`, `OrderedCopy.{mk',ofStrictMono,id,comp,ofLE,induce,mapOrderIso}`,
  `SimpleGraph.IsOrderedContained`, `SimpleGraph.OrderedFree`, `IsOrderedContained.isContained`,
  `Free.orderedFree`, `isOrderedContained_map_orderIso_iff`, `orderedFree_bot`
- `SimpleGraph.reverseOrderedGraph`, `reverseOrderedGraphIso`, `OrderedCopy.reverse`,
  `card_edgeFinset_reverseOrderedGraph`, `isOrderedContained_reverseOrderedGraph_iff`
- `SimpleGraph.leftNeighborFinset`, `rightNeighborFinset`, `leftDegree`, `rightDegree`,
  `leftDegree_add_rightDegree`, `sum_leftDegree_eq_card_edgeFinset`,
  `sum_rightDegree_eq_card_edgeFinset`, `IsLeftmostNeighbor`, `IsRightmostNeighbor`,
  `IsFarthestLeftNeighbor`, `IsClosestLeftNeighbor`, `IsClosestRightNeighbor`,
  `IsFarthestRightNeighbor`, `isLeftmostNeighbor_lt_isRightmostNeighbor_iff`,
  `degree_sub_one_le_sub_of_isLeftmostNeighbor_isRightmostNeighbor`,
  `leftNeighborFinset_reverseOrderedGraph`, `isLeftmostNeighbor_reverseOrderedGraph_iff`,
  `strictMono_fin_add_sub_le`
- `SimpleGraph.pathGraph_adj_succ`, `pathGraph_isOrderedContained_of_le`,
  `isOrderedContained_pathGraph_iff`, `reverseOrderedGraph_pathGraph`, `leftDegree_pathGraph`,
  `rightDegree_pathGraph`, `edgeFinset_pathGraph`, `card_edgeFinset_pathGraph`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Ordered copies -/

section OrderedCopy

variable {W V X : Type*} [Preorder W] [Preorder V] [Preorder X]
  {F F' : SimpleGraph W} {G G' : SimpleGraph V} {H : SimpleGraph X}

/-- An order-preserving copy of an ordered simple graph `F` in an ordered simple graph `G`:
an injective, strictly monotone graph homomorphism from `F` to `G`. -/
structure OrderedCopy (F : SimpleGraph W) (G : SimpleGraph V) extends F.Copy G where
  /-- The underlying vertex map is strictly monotone. -/
  strictMono' : StrictMono toCopy

namespace OrderedCopy

/-- Coerce an `OrderedCopy F G` to its underlying vertex map `W → V`. -/
instance : FunLike (OrderedCopy F G) W V where
  coe f := DFunLike.coe f.toCopy
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Two ordered copies are equal iff they agree on every vertex. -/
@[ext]
theorem ext {f g : OrderedCopy F G} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

theorem coe_toCopy (f : OrderedCopy F G) : ⇑f.toCopy = f := rfl

@[simp]
theorem toCopy_apply (f : OrderedCopy F G) (a : W) : f.toCopy a = f a := rfl

theorem toHom_apply (f : OrderedCopy F G) (a : W) : f.toHom a = f a := rfl

@[simp]
theorem coe_mk (f : F.Copy G) (hf : StrictMono f) : ⇑(OrderedCopy.mk f hf) = f := rfl

/-- The underlying vertex map of an ordered copy is strictly monotone. -/
theorem strictMono (f : OrderedCopy F G) : StrictMono f := f.strictMono'

/-- The underlying vertex map of an ordered copy is injective. -/
theorem injective (f : OrderedCopy F G) : Function.Injective f := f.toCopy.injective

/-- An ordered copy preserves adjacency. -/
theorem map_adj (f : OrderedCopy F G) {u v : W} (h : F.Adj u v) : G.Adj (f u) (f v) :=
  f.toHom.map_adj h

/-- An ordered copy preserves strict order between vertices. -/
theorem map_lt (f : OrderedCopy F G) {u v : W} (h : u < v) : f u < f v :=
  f.strictMono h

/-- Construct an ordered copy from a strictly monotone, injective, adjacency-preserving function. -/
def mk' (f : W → V) (hmono : StrictMono f) (hadj : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v))
    (hinj : Function.Injective f) : OrderedCopy F G where
  toHom := ⟨f, hadj⟩
  injective' := hinj
  strictMono' := hmono

@[simp]
theorem mk'_apply (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v)) (hinj : Function.Injective f) (a : W) :
    mk' f hmono hadj hinj a = f a := rfl

/-- The identity ordered copy from an ordered simple graph to itself. -/
@[refl]
def id (G : SimpleGraph V) : OrderedCopy G G where
  toCopy := Copy.id G
  strictMono' := strictMono_id

@[simp]
theorem id_apply (G : SimpleGraph V) (a : V) : id G a = a := rfl

/-- Composition of ordered copies. -/
def comp (g : OrderedCopy G H) (f : OrderedCopy F G) : OrderedCopy F H where
  toCopy := g.toCopy.comp f.toCopy
  strictMono' := g.strictMono.comp f.strictMono

@[simp]
theorem comp_apply (g : OrderedCopy G H) (f : OrderedCopy F G) (a : W) :
    g.comp f a = g (f a) := rfl

/-- The canonical ordered copy from a subgraph into a supergraph on the same ordered vertex set. -/
def ofLE (G₁ G₂ : SimpleGraph V) (h : G₁ ≤ G₂) : OrderedCopy G₁ G₂ where
  toCopy := Copy.ofLE G₁ G₂ h
  strictMono' := strictMono_id

@[simp]
theorem ofLE_apply (G₁ G₂ : SimpleGraph V) (h : G₁ ≤ G₂) (a : V) :
    ofLE G₁ G₂ h a = a := rfl

/-- The canonical ordered copy from an induced subgraph into the ambient ordered graph. -/
def induce (G : SimpleGraph V) (s : Set V) : OrderedCopy (G.induce s) G where
  toCopy := Copy.induce G s
  strictMono' := fun _ _ h ↦ h

@[simp]
theorem induce_apply (G : SimpleGraph V) (s : Set V) (a : s) :
    induce G s a = a.val := rfl

/-- The canonical ordered copy from `G` to `G.map e.toEquiv` induced by an order isomorphism `e`. -/
def mapOrderIso {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V') :
    OrderedCopy G (G.map e.toEquiv) where
  toCopy := (Iso.map e.toEquiv G).toCopy
  strictMono' := e.strictMono

@[simp]
theorem mapOrderIso_apply {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V') (a : V) :
    mapOrderIso G e a = e a := rfl

/-- The inverse ordered copy from `G.map e.toEquiv` back to `G` induced by an order
isomorphism `e`. -/
def mapOrderIsoSymm {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V') :
    OrderedCopy (G.map e.toEquiv) G where
  toCopy := (Iso.map e.toEquiv G).symm.toCopy
  strictMono' := e.symm.strictMono

@[simp]
theorem mapOrderIsoSymm_apply {V' : Type*} [Preorder V'] (G : SimpleGraph V) (e : V ≃o V')
    (a : V') : mapOrderIsoSymm G e a = e.symm a := rfl

end OrderedCopy

end OrderedCopy

section OrderedCopyPartial

variable {W V : Type*} [PartialOrder W] [Preorder V] {F : SimpleGraph W} {G : SimpleGraph V}

/-- On a partially ordered domain, the underlying vertex map of an ordered copy is monotone. -/
theorem OrderedCopy.monotone (f : OrderedCopy F G) : Monotone f :=
  f.strictMono.monotone

end OrderedCopyPartial

section OrderedCopyLinear

variable {W V : Type*} [LinearOrder W] [Preorder V] {F : SimpleGraph W} {G : SimpleGraph V}

/-- Construct an ordered copy from a strictly monotone, adjacency-preserving function out of a
linearly ordered vertex type (injectivity follows automatically from strict monotonicity). -/
def OrderedCopy.ofStrictMono (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v)) : OrderedCopy F G :=
  OrderedCopy.mk' f hmono hadj hmono.injective

@[simp]
theorem OrderedCopy.ofStrictMono_apply (f : W → V) (hmono : StrictMono f)
    (hadj : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v)) (a : W) :
    OrderedCopy.ofStrictMono f hmono hadj a = f a := rfl

end OrderedCopyLinear

/-! ### Ordered containment and ordered avoidance -/

section OrderedContainment

variable {W W₁ W₂ V V' X : Type*} [Preorder W] [Preorder W₁] [Preorder W₂]
  [Preorder V] [Preorder V'] [Preorder X]
  {F F' : SimpleGraph W} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph X}

/-- `IsOrderedContained F G` (denoted `F ⊑ₒ G`) holds when `G` contains an order-preserving copy
of `F`. -/
def IsOrderedContained (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (OrderedCopy F G)

@[inherit_doc] scoped infix:50 " ⊑ₒ " => SimpleGraph.IsOrderedContained

/-- Definitional expansion of `SimpleGraph.IsOrderedContained`. -/
theorem isOrderedContained_def (F : SimpleGraph W) (G : SimpleGraph V) :
    (F ⊑ₒ G) = Nonempty (OrderedCopy F G) := rfl

@[simp, grind =]
theorem isOrderedContained_iff : F ⊑ₒ G ↔ Nonempty (OrderedCopy F G) := Iff.rfl

/-- `F.OrderedFree G` means that `G` contains no order-preserving copy of `F`. -/
def OrderedFree (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ (F ⊑ₒ G)

/-- Definitional expansion of `SimpleGraph.OrderedFree`. -/
theorem orderedFree_def (F : SimpleGraph W) (G : SimpleGraph V) :
    F.OrderedFree G = ¬ (F ⊑ₒ G) := rfl

@[simp, grind =]
theorem orderedFree_iff : F.OrderedFree G ↔ ¬ (F ⊑ₒ G) := Iff.rfl

/-- Negated ordered avoidance is equivalent to ordered containment. -/
theorem not_orderedFree : ¬ F.OrderedFree G ↔ F ⊑ₒ G := not_not

/-- Ordered avoidance is equivalent to emptiness of the type of ordered copies. -/
theorem orderedFree_iff_isEmpty : F.OrderedFree G ↔ IsEmpty (OrderedCopy F G) :=
  not_nonempty_iff

/-- Forgetting the vertex order turns ordered containment into ordinary subgraph containment. -/
theorem IsOrderedContained.isContained (h : F ⊑ₒ G) : F ⊑ G :=
  let ⟨f⟩ := h
  ⟨f.toCopy⟩

/-- Unordered `F`-freeness implies ordered `F`-freeness. -/
theorem Free.orderedFree (h : F.Free G) : F.OrderedFree G :=
  fun hc ↦ h hc.isContained

/-- Every ordered simple graph contains an ordered copy of itself. -/
@[refl]
protected theorem IsOrderedContained.refl (G : SimpleGraph V) : G ⊑ₒ G :=
  ⟨OrderedCopy.id G⟩

/-- Reflexivity of ordered containment with implicit graph argument. -/
protected theorem IsOrderedContained.rfl : G ⊑ₒ G :=
  IsOrderedContained.refl G

/-- Every subgraph on the same ordered vertex type is ordered-contained in its supergraph. -/
theorem IsOrderedContained.of_le (h : G₁ ≤ G₂) : G₁ ⊑ₒ G₂ :=
  ⟨OrderedCopy.ofLE G₁ G₂ h⟩

/-- Transitivity of ordered containment. -/
theorem IsOrderedContained.trans : F ⊑ₒ G → G ⊑ₒ H → F ⊑ₒ H :=
  fun ⟨f⟩ ⟨g⟩ ↦ ⟨g.comp f⟩

/-- Right monotonicity of ordered containment with respect to the subgraph order. -/
@[gcongr]
theorem IsOrderedContained.mono_right (h : F ⊑ₒ G₁) (hle : G₁ ≤ G₂) : F ⊑ₒ G₂ :=
  h.trans (.of_le hle)

/-- Left antimonotonicity of ordered containment with respect to the subgraph order. -/
@[gcongr]
theorem IsOrderedContained.mono_left (hle : F ≤ F') (h : F' ⊑ₒ G) : F ⊑ₒ G :=
  (IsOrderedContained.of_le hle).trans h

/-- Every induced subgraph of an ordered simple graph is ordered-contained in it. -/
theorem IsOrderedContained.induce (G : SimpleGraph V) (s : Set V) : G.induce s ⊑ₒ G :=
  ⟨OrderedCopy.induce G s⟩

/-- Pushing an ordered host graph forward along an order isomorphism preserves ordered
containment. -/
theorem isOrderedContained_map_orderIso_iff (e : V ≃o V') :
    F ⊑ₒ G.map e.toEquiv ↔ F ⊑ₒ G :=
  ⟨fun h ↦ h.trans ⟨OrderedCopy.mapOrderIsoSymm G e⟩,
    fun h ↦ h.trans ⟨OrderedCopy.mapOrderIso G e⟩⟩

/-- Passing to a subgraph on the same ordered vertex type preserves ordered avoidance. -/
theorem OrderedFree.mono (h : F.OrderedFree G₂) (hle : G₁ ≤ G₂) : F.OrderedFree G₁ :=
  fun hc ↦ h (hc.mono_right hle)

/-- If `F₁` is ordered-contained in `F₂` and `G` is ordered `F₁`-free, then `G` is ordered
`F₂`-free. -/
theorem IsOrderedContained.orderedFree {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (h₁₂ : F₁ ⊑ₒ F₂) (hfree : F₁.OrderedFree G) : F₂.OrderedFree G :=
  fun h₂ ↦ hfree (h₁₂.trans h₂)

/-- Pushing an ordered host graph forward along an order isomorphism preserves ordered avoidance. -/
theorem orderedFree_map_orderIso_iff (e : V ≃o V') :
    F.OrderedFree (G.map e.toEquiv) ↔ F.OrderedFree G :=
  (isOrderedContained_map_orderIso_iff e).not

/-- The edgeless graph `⊥` is ordered `F`-free whenever `F` has at least one edge. -/
theorem orderedFree_bot (h : F ≠ ⊥) : F.OrderedFree (⊥ : SimpleGraph V) :=
  (free_bot h).orderedFree

/-- Non-vacuity witness: the complete graph on `Fin 2` is ordered-contained in itself. -/
theorem isOrderedContained_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)) ⊑ₒ (⊤ : SimpleGraph (Fin 2)) :=
  IsOrderedContained.refl _

/-- Non-tautology witness: the complete graph on `Fin 2` is not ordered-contained in `⊥`. -/
theorem not_isOrderedContained_top_bot_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊑ₒ (⊥ : SimpleGraph (Fin 2))) :=
  orderedFree_bot fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj

/-- Non-vacuity witness: the edgeless graph on `Fin 2` is ordered `K₂`-free. -/
theorem orderedFree_top_bot_fin_two :
    (⊤ : SimpleGraph (Fin 2)).OrderedFree (⊥ : SimpleGraph (Fin 2)) :=
  not_isOrderedContained_top_bot_fin_two

/-- Non-tautology witness: the complete graph on `Fin 2` is not ordered `K₂`-free. -/
theorem not_orderedFree_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).OrderedFree (⊤ : SimpleGraph (Fin 2)) :=
  fun h ↦ h isOrderedContained_top_fin_two

end OrderedContainment

/-! ### Order reversal on `Fin n` -/

section ReverseOrderedGraph

/-- Reverse the vertex ordering of a simple graph on `Fin n` by conjugating adjacency with
`Fin.rev`. -/
def reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u.rev v.rev
  symm.symm _ _ h := G.symm.symm _ _ h
  loopless.irrefl _ h := G.loopless.irrefl _ h

/-- Adjacency in `reverseOrderedGraph G` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelReverseOrderedGraphAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel (reverseOrderedGraph G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.rev v.rev))

/-- Definitional expansion of `SimpleGraph.reverseOrderedGraph`. -/
theorem reverseOrderedGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    reverseOrderedGraph G =
      SimpleGraph.mk (fun u v ↦ G.Adj u.rev v.rev)
        ⟨fun _ _ h ↦ G.symm.symm _ _ h⟩ ⟨fun _ h ↦ G.loopless.irrefl _ h⟩ := rfl

@[simp, grind =]
theorem reverseOrderedGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} :
    (reverseOrderedGraph G).Adj u v ↔ G.Adj u.rev v.rev := Iff.rfl

@[simp]
theorem reverseOrderedGraph_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    reverseOrderedGraph (reverseOrderedGraph G) = G := by ext u v; simp

@[simp]
theorem reverseOrderedGraph_top (n : ℕ) :
    reverseOrderedGraph (⊤ : SimpleGraph (Fin n)) = ⊤ := by ext u v; simp [Fin.rev_inj]

@[simp]
theorem reverseOrderedGraph_bot (n : ℕ) :
    reverseOrderedGraph (⊥ : SimpleGraph (Fin n)) = ⊥ := by ext u v; simp

/-- Order reversal commutes with graph complementation. -/
@[simp]
theorem reverseOrderedGraph_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    reverseOrderedGraph Gᶜ = (reverseOrderedGraph G)ᶜ := by ext u v; simp [Fin.rev_inj]

/-- Order reversal is an order-preserving involution on the subgraph lattice of `Fin n`. -/
@[simp]
theorem reverseOrderedGraph_le_iff {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} :
    reverseOrderedGraph G₁ ≤ reverseOrderedGraph G₂ ↔ G₁ ≤ G₂ :=
  ⟨fun h u v huv ↦ by simpa using h (show (reverseOrderedGraph G₁).Adj u.rev v.rev by simpa),
    fun h _ _ huv ↦ h huv⟩

/-- The canonical graph isomorphism `reverseOrderedGraph G ≃g G` given by `Fin.revPerm`. -/
def reverseOrderedGraphIso {n : ℕ} (G : SimpleGraph (Fin n)) : reverseOrderedGraph G ≃g G where
  toEquiv := Fin.revPerm
  map_rel_iff' := Iff.rfl

@[simp]
theorem reverseOrderedGraphIso_apply {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    reverseOrderedGraphIso G u = u.rev := rfl

@[simp]
theorem reverseOrderedGraphIso_symm_apply {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (reverseOrderedGraphIso G).symm u = u.rev := rfl

/-- Order reversal preserves the number of edges of a graph on `Fin n`. -/
theorem card_edgeFinset_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype (reverseOrderedGraph G).edgeSet] [Fintype G.edgeSet] :
    #(reverseOrderedGraph G).edgeFinset = #G.edgeFinset :=
  (reverseOrderedGraphIso G).card_edgeFinset_eq

/-- Conjugating an ordered copy on `Fin` by `Fin.rev` yields an ordered copy between the reversed
ordered graphs. -/
def OrderedCopy.reverse {m n : ℕ} {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : OrderedCopy F G) : OrderedCopy (reverseOrderedGraph F) (reverseOrderedGraph G) :=
  OrderedCopy.ofStrictMono (fun u ↦ (f u.rev).rev)
    (fun _ _ huv ↦ Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr huv)))
    (fun {_ _} huv ↦ by simpa using f.map_adj huv)

@[simp]
theorem OrderedCopy.reverse_apply {m n : ℕ} {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : OrderedCopy F G) (u : Fin m) : f.reverse u = (f u.rev).rev := rfl

/-- Ordered containment on `Fin` is preserved under simultaneous order reversal. -/
theorem isOrderedContained_reverseOrderedGraph_iff {m n : ℕ}
    {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} :
    reverseOrderedGraph F ⊑ₒ reverseOrderedGraph G ↔ F ⊑ₒ G :=
  ⟨fun ⟨f⟩ ↦ ⟨by simpa only [reverseOrderedGraph_reverseOrderedGraph] using f.reverse⟩,
    fun ⟨f⟩ ↦ ⟨f.reverse⟩⟩

/-- Ordered avoidance on `Fin` is preserved under simultaneous order reversal. -/
theorem orderedFree_reverseOrderedGraph_iff {m n : ℕ}
    {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} :
    (reverseOrderedGraph F).OrderedFree (reverseOrderedGraph G) ↔ F.OrderedFree G :=
  isOrderedContained_reverseOrderedGraph_iff.not

end ReverseOrderedGraph

/-! ### Leftmost and rightmost neighbors and `Fin` spacing -/

section ExtremalNeighbors

section LeftRightPreorder

variable {V : Type*} [Fintype V] [Preorder V] (H : SimpleGraph V)
  [DecidableRel H.Adj] [DecidableRel ((· < ·) : V → V → Prop)]

/-- The finset of neighbors of `v` strictly to its left in `H`. -/
def leftNeighborFinset (v : V) : Finset V := (H.neighborFinset v).filter (· < v)

/-- The finset of neighbors of `v` strictly to its right in `H`. -/
def rightNeighborFinset (v : V) : Finset V := (H.neighborFinset v).filter (v < ·)

/-- The left degree of `v` in `H`, i.e. the number of neighbors strictly to its left. -/
def leftDegree (v : V) : ℕ := #(H.leftNeighborFinset v)

/-- The right degree of `v` in `H`, i.e. the number of neighbors strictly to its right. -/
def rightDegree (v : V) : ℕ := #(H.rightNeighborFinset v)

theorem leftNeighborFinset_def (v : V) :
    H.leftNeighborFinset v = (H.neighborFinset v).filter (· < v) := rfl

theorem rightNeighborFinset_def (v : V) :
    H.rightNeighborFinset v = (H.neighborFinset v).filter (v < ·) := rfl

theorem leftDegree_def (v : V) : H.leftDegree v = #(H.leftNeighborFinset v) := rfl

theorem rightDegree_def (v : V) : H.rightDegree v = #(H.rightNeighborFinset v) := rfl

@[simp, grind =]
theorem mem_leftNeighborFinset {u v : V} : u ∈ H.leftNeighborFinset v ↔ H.Adj u v ∧ u < v := by
  simp [leftNeighborFinset, adj_comm]

@[simp, grind =]
theorem mem_rightNeighborFinset {v w : V} : w ∈ H.rightNeighborFinset v ↔ H.Adj v w ∧ v < w := by
  simp [rightNeighborFinset]

/-- The left and right neighborhoods of a vertex are disjoint. -/
theorem disjoint_leftNeighborFinset_rightNeighborFinset (v : V) :
    Disjoint (H.leftNeighborFinset v) (H.rightNeighborFinset v) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (H.mem_leftNeighborFinset.mp h₁).2 (H.mem_rightNeighborFinset.mp h₂).2

end LeftRightPreorder

section LeftRightLinear

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- On a linear order, the neighborhood of `v` is the union of its left and right neighborhoods. -/
theorem leftNeighborFinset_union_rightNeighborFinset (v : V) :
    H.leftNeighborFinset v ∪ H.rightNeighborFinset v = H.neighborFinset v := by
  ext u
  simp only [Finset.mem_union, mem_leftNeighborFinset, mem_rightNeighborFinset, mem_neighborFinset]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.1.symm) (fun h ↦ h.1),
    fun h ↦ (lt_or_gt_of_ne (H.ne_of_adj h).symm).elim (fun h' ↦ Or.inl ⟨h.symm, h'⟩)
      (fun h' ↦ Or.inr ⟨h, h'⟩)⟩

/-- On a linear order, left degree plus right degree equals degree. -/
theorem leftDegree_add_rightDegree (v : V) : H.leftDegree v + H.rightDegree v = H.degree v := by
  rw [leftDegree_def, rightDegree_def, ← Finset.card_union_of_disjoint
    (H.disjoint_leftNeighborFinset_rightNeighborFinset v),
    H.leftNeighborFinset_union_rightNeighborFinset v, card_neighborFinset_eq_degree]

private lemma sum_leftDegree_eq_sum_rightDegree :
    ∑ v : V, H.leftDegree v = ∑ v : V, H.rightDegree v := by
  have hL : ∀ v, H.leftDegree v = ∑ u : V, if H.Adj u v ∧ u < v then 1 else 0 := fun v ↦ by
    rw [leftDegree_def, ← Finset.card_filter]; congr 1; ext u; simp
  have hR : ∀ u, H.rightDegree u = ∑ v : V, if H.Adj u v ∧ u < v then 1 else 0 := fun u ↦ by
    rw [rightDegree_def, ← Finset.card_filter]; congr 1; ext v; simp
  simp_rw [hL, hR]; exact Finset.sum_comm

/-- The sum of left degrees across all vertices equals the number of edges. -/
theorem sum_leftDegree_eq_card_edgeFinset : ∑ v : V, H.leftDegree v = #H.edgeFinset := by
  have hsum : ∑ v : V, H.leftDegree v + ∑ v : V, H.rightDegree v = 2 * #H.edgeFinset := by
    rw [← Finset.sum_add_distrib]; simp_rw [H.leftDegree_add_rightDegree]
    exact H.sum_degrees_eq_twice_card_edges
  have := H.sum_leftDegree_eq_sum_rightDegree; omega

/-- The sum of right degrees across all vertices equals the number of edges. -/
theorem sum_rightDegree_eq_card_edgeFinset : ∑ v : V, H.rightDegree v = #H.edgeFinset := by
  rw [← H.sum_leftDegree_eq_sum_rightDegree, H.sum_leftDegree_eq_card_edgeFinset]

end LeftRightLinear

section Preorder

variable {V : Type*} [Preorder V] (H : SimpleGraph V)

/-- `H.IsLeftmostNeighbor v u` states that `u` is a neighbor of `v` in `H` that lies to the left
of (is `≤`) every neighbor of `v`. -/
def IsLeftmostNeighbor (v u : V) : Prop := H.Adj u v ∧ ∀ w : V, H.Adj w v → u ≤ w

/-- `H.IsRightmostNeighbor u v` states that `v` is a neighbor of `u` in `H` that lies to the right
of (is `≥`) every neighbor of `u`. -/
def IsRightmostNeighbor (u v : V) : Prop := H.Adj u v ∧ ∀ w : V, H.Adj u w → w ≤ v

/-- `H.IsFarthestLeftNeighbor v u` states that `u` is the minimum left neighbor of `v` in `H`. -/
def IsFarthestLeftNeighbor (v u : V) : Prop := H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → u ≤ w

/-- `H.IsClosestLeftNeighbor v u` states that `u` is the maximum left neighbor of `v` in `H`. -/
def IsClosestLeftNeighbor (v u : V) : Prop := H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → w ≤ u

/-- `H.IsClosestRightNeighbor v u` states that `u` is the minimum right neighbor of `v` in `H`. -/
def IsClosestRightNeighbor (v u : V) : Prop := H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → u ≤ w

/-- `H.IsFarthestRightNeighbor v u` states that `u` is the maximum right neighbor of `v` in `H`. -/
def IsFarthestRightNeighbor (v u : V) : Prop := H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → w ≤ u

/-- Definitional expansion of `SimpleGraph.IsLeftmostNeighbor`. -/
theorem isLeftmostNeighbor_def (v u : V) :
    H.IsLeftmostNeighbor v u = (H.Adj u v ∧ ∀ w : V, H.Adj w v → u ≤ w) := rfl

/-- Definitional expansion of `SimpleGraph.IsRightmostNeighbor`. -/
theorem isRightmostNeighbor_def (u v : V) :
    H.IsRightmostNeighbor u v = (H.Adj u v ∧ ∀ w : V, H.Adj u w → w ≤ v) := rfl

theorem isFarthestLeftNeighbor_def (v u : V) :
    H.IsFarthestLeftNeighbor v u = (H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → u ≤ w) := rfl

theorem isClosestLeftNeighbor_def (v u : V) :
    H.IsClosestLeftNeighbor v u = (H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → w ≤ u) := rfl

theorem isClosestRightNeighbor_def (v u : V) :
    H.IsClosestRightNeighbor v u = (H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → u ≤ w) := rfl

theorem isFarthestRightNeighbor_def (v u : V) :
    H.IsFarthestRightNeighbor v u = (H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → w ≤ u) := rfl

@[simp, grind =]
theorem isLeftmostNeighbor_iff {v u : V} :
    H.IsLeftmostNeighbor v u ↔ H.Adj u v ∧ ∀ w : V, H.Adj w v → u ≤ w := Iff.rfl

@[simp, grind =]
theorem isRightmostNeighbor_iff {u v : V} :
    H.IsRightmostNeighbor u v ↔ H.Adj u v ∧ ∀ w : V, H.Adj u w → w ≤ v := Iff.rfl

@[simp, grind =]
theorem isFarthestLeftNeighbor_iff {v u : V} :
    H.IsFarthestLeftNeighbor v u ↔ H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → u ≤ w := Iff.rfl

@[simp, grind =]
theorem isClosestLeftNeighbor_iff {v u : V} :
    H.IsClosestLeftNeighbor v u ↔ H.Adj u v ∧ u < v ∧ ∀ w, H.Adj w v → w < v → w ≤ u := Iff.rfl

@[simp, grind =]
theorem isClosestRightNeighbor_iff {v u : V} :
    H.IsClosestRightNeighbor v u ↔ H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → u ≤ w := Iff.rfl

@[simp, grind =]
theorem isFarthestRightNeighbor_iff {v u : V} :
    H.IsFarthestRightNeighbor v u ↔ H.Adj v u ∧ v < u ∧ ∀ w, H.Adj v w → v < w → w ≤ u := Iff.rfl

end Preorder

section PartialOrder

variable {V : Type*} [PartialOrder V] {H : SimpleGraph V}

/-- On a partially ordered vertex set, a vertex has at most one leftmost neighbor. -/
theorem IsLeftmostNeighbor.unique {v u₁ u₂ : V}
    (h₁ : H.IsLeftmostNeighbor v u₁) (h₂ : H.IsLeftmostNeighbor v u₂) : u₁ = u₂ :=
  le_antisymm (h₁.2 u₂ h₂.1) (h₂.2 u₁ h₁.1)

/-- On a partially ordered vertex set, a vertex has at most one rightmost neighbor. -/
theorem IsRightmostNeighbor.unique {u v₁ v₂ : V}
    (h₁ : H.IsRightmostNeighbor u v₁) (h₂ : H.IsRightmostNeighbor u v₂) : v₁ = v₂ :=
  le_antisymm (h₂.2 v₁ h₁.1) (h₁.2 v₂ h₂.1)

/-- On a partially ordered vertex set, a vertex has at most one farthest left neighbor. -/
theorem IsFarthestLeftNeighbor.unique {v u₁ u₂ : V}
    (h₁ : H.IsFarthestLeftNeighbor v u₁) (h₂ : H.IsFarthestLeftNeighbor v u₂) : u₁ = u₂ :=
  le_antisymm (h₁.2.2 u₂ h₂.1 h₂.2.1) (h₂.2.2 u₁ h₁.1 h₁.2.1)

/-- On a partially ordered vertex set, a vertex has at most one closest left neighbor. -/
theorem IsClosestLeftNeighbor.unique {v u₁ u₂ : V}
    (h₁ : H.IsClosestLeftNeighbor v u₁) (h₂ : H.IsClosestLeftNeighbor v u₂) : u₁ = u₂ :=
  le_antisymm (h₂.2.2 u₁ h₁.1 h₁.2.1) (h₁.2.2 u₂ h₂.1 h₂.2.1)

/-- On a partially ordered vertex set, a vertex has at most one closest right neighbor. -/
theorem IsClosestRightNeighbor.unique {v u₁ u₂ : V}
    (h₁ : H.IsClosestRightNeighbor v u₁) (h₂ : H.IsClosestRightNeighbor v u₂) : u₁ = u₂ :=
  le_antisymm (h₁.2.2 u₂ h₂.1 h₂.2.1) (h₂.2.2 u₁ h₁.1 h₁.2.1)

/-- On a partially ordered vertex set, a vertex has at most one farthest right neighbor. -/
theorem IsFarthestRightNeighbor.unique {v u₁ u₂ : V}
    (h₁ : H.IsFarthestRightNeighbor v u₁) (h₂ : H.IsFarthestRightNeighbor v u₂) : u₁ = u₂ :=
  le_antisymm (h₂.2.2 u₁ h₁.1 h₁.2.1) (h₁.2.2 u₂ h₂.1 h₂.2.1)

end PartialOrder

section LinearOrderBridges

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}

/-- On a linear order, `u` is the farthest left neighbor of `v` iff it is leftmost and `u < v`. -/
theorem isFarthestLeftNeighbor_iff_isLeftmostNeighbor_and_lt {v u : V} :
    H.IsFarthestLeftNeighbor v u ↔ H.IsLeftmostNeighbor v u ∧ u < v :=
  ⟨fun ⟨hadj, hlt, hmin⟩ ↦ ⟨⟨hadj, fun w hw ↦ (lt_or_gt_of_ne (H.ne_of_adj hw)).elim
    (hmin w hw) fun hgt ↦ le_of_lt (hlt.trans hgt)⟩, hlt⟩,
    fun ⟨⟨hadj, hmin⟩, hlt⟩ ↦ ⟨hadj, hlt, fun w hw _ ↦ hmin w hw⟩⟩

/-- On a linear order, `u` is the farthest right neighbor of `v` iff it is rightmost and `v < u`. -/
theorem isFarthestRightNeighbor_iff_isRightmostNeighbor_and_lt {v u : V} :
    H.IsFarthestRightNeighbor v u ↔ H.IsRightmostNeighbor v u ∧ v < u :=
  ⟨fun ⟨hadj, hlt, hmax⟩ ↦ ⟨⟨hadj, fun w hw ↦ (lt_or_gt_of_ne (H.ne_of_adj hw).symm).elim
    (fun hlt' ↦ le_of_lt (hlt'.trans hlt)) (hmax w hw)⟩, hlt⟩,
    fun ⟨⟨hadj, hmax⟩, hlt⟩ ↦ ⟨hadj, hlt, fun w hw _ ↦ hmax w hw⟩⟩

end LinearOrderBridges

section FiniteLinearOrderDecidable

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V)

/-- `IsLeftmostNeighbor` is decidable on a finite linear order with decidable adjacency. -/
instance instDecidableRelIsLeftmostNeighbor [DecidableRel H.Adj] :
    DecidableRel H.IsLeftmostNeighbor :=
  fun v u ↦ inferInstanceAs (Decidable (H.Adj u v ∧ ∀ w : V, H.Adj w v → u ≤ w))

/-- `IsRightmostNeighbor` is decidable on a finite linear order with decidable adjacency. -/
instance instDecidableRelIsRightmostNeighbor [DecidableRel H.Adj] :
    DecidableRel H.IsRightmostNeighbor :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj u v ∧ ∀ w : V, H.Adj u w → w ≤ v))

end FiniteLinearOrderDecidable

/-- Leftmost neighbor `l` is strictly less than rightmost neighbor `r` iff `2 ≤ H.degree v`. -/
theorem isLeftmostNeighbor_lt_isRightmostNeighbor_iff {V : Type*} [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {v l r : V}
    (hl : H.IsLeftmostNeighbor v l) (hr : H.IsRightmostNeighbor v r) :
    l < r ↔ 2 ≤ H.degree v := by
  rw [← card_neighborFinset_eq_degree,
    show (2 : ℕ) ≤ #(H.neighborFinset v) ↔ 1 < #(H.neighborFinset v) by omega, Finset.one_lt_card]
  refine ⟨fun hlt ↦ ⟨l, (H.mem_neighborFinset v l).mpr hl.1.symm, r,
    (H.mem_neighborFinset v r).mpr hr.1, ne_of_lt hlt⟩, fun ⟨x, hx, y, hy, hne⟩ ↦ ?_⟩
  have hx' := (H.mem_neighborFinset v x).mp hx; have hy' := (H.mem_neighborFinset v y).mp hy
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ (hl.2 x hx'.symm).trans_lt (h.trans_le (hr.2 y hy')))
    fun h ↦ (hl.2 y hy'.symm).trans_lt (h.trans_le (hr.2 x hx'))

section FiniteLinearOrder

variable {V : Type*} [Finite V] [LinearOrder V] {H : SimpleGraph V}

/-- Every non-isolated vertex in a finite linearly ordered graph has a leftmost neighbor. -/
theorem exists_isLeftmostNeighbor_of_adj {u v : V} (h : H.Adj u v) :
    ∃ u₀ : V, H.IsLeftmostNeighbor v u₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun w ↦ H.Adj w v)
  have hs : s.Nonempty := ⟨u, by simp [s, h]⟩
  exact ⟨s.min' hs, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2,
    fun w hw ↦ Finset.min'_le s w (by simp [s, hw])⟩

/-- Every non-isolated vertex in a finite linearly ordered graph has a rightmost neighbor. -/
theorem exists_isRightmostNeighbor_of_adj {u v : V} (h : H.Adj u v) :
    ∃ v₀ : V, H.IsRightmostNeighbor u v₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun w ↦ H.Adj u w)
  have hs : s.Nonempty := ⟨v, by simp [s, h]⟩
  exact ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2,
    fun w hw ↦ Finset.le_max' s w (by simp [s, hw])⟩

end FiniteLinearOrder

/-- Non-vacuity witness: in `⊤` on `Fin 3`, `1` is the leftmost neighbor of `0`. -/
theorem isLeftmostNeighbor_top_zero_one :
    (⊤ : SimpleGraph (Fin 3)).IsLeftmostNeighbor 0 1 := by decide

/-- Non-tautology witness: in `⊤` on `Fin 3`, `2` is not the leftmost neighbor of `0`. -/
theorem not_isLeftmostNeighbor_top_zero_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsLeftmostNeighbor 0 2 := by decide

/-- Non-vacuity witness: in `⊤` on `Fin 3`, `1` is the rightmost neighbor of `2`. -/
theorem isRightmostNeighbor_top_two_one :
    (⊤ : SimpleGraph (Fin 3)).IsRightmostNeighbor 2 1 := by decide

/-- Non-tautology witness: in `⊤` on `Fin 3`, `0` is not the rightmost neighbor of `2`. -/
theorem not_isRightmostNeighbor_top_two_zero :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsRightmostNeighbor 2 0 := by decide

/-- A strictly monotone map `Fin n → Fin N` expands gaps by at least the index difference. -/
theorem strictMono_fin_add_sub_le {n N : ℕ} {f : Fin n → Fin N} (hf : StrictMono f)
    {x y : Fin n} (hxy : x ≤ y) : (f x : ℕ) + ((y : ℕ) - (x : ℕ)) ≤ (f y : ℕ) := by
  suffices h : ∀ d : ℕ, ∀ y : Fin n, (y : ℕ) = (x : ℕ) + d → (f x : ℕ) + d ≤ (f y : ℕ) from
    h ((y : ℕ) - (x : ℕ)) y (by omega)
  intro d
  induction d with
  | zero => intro y hy; have hEq : y = x := Fin.ext (by omega); subst hEq; omega
  | succ d ih =>
    intro y hy
    let y' : Fin n := ⟨(x : ℕ) + d, by omega⟩
    have hstep : (f y' : ℕ) < (f y : ℕ) := hf (show (y' : ℕ) < y by dsimp [y']; omega)
    have hih := ih y' rfl; omega

/-- Every strictly monotone map `Fin n → Fin N` satisfies `x ≤ f x` in `ℕ`. -/
theorem val_le_of_strictMono_fin {n N : ℕ} {f : Fin n → Fin N} (hf : StrictMono f)
    (x : Fin n) : (x : ℕ) ≤ (f x : ℕ) := by
  have hx := x.isLt
  let z : Fin n := ⟨0, by omega⟩
  have h := strictMono_fin_add_sub_le hf (x := z) (y := x) (by change 0 ≤ (x : ℕ); omega)
  change (f z : ℕ) + ((x : ℕ) - 0) ≤ (f x : ℕ) at h; omega

/-- Every strictly monotone map `Fin n → Fin N` leaves at least `n - x` tail room above `f x`. -/
theorem sub_le_sub_of_strictMono_fin {n N : ℕ} {f : Fin n → Fin N} (hf : StrictMono f)
    (x : Fin n) : n - (x : ℕ) ≤ N - (f x : ℕ) := by
  have hx := x.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  have h := strictMono_fin_add_sub_le hf (x := x) (y := last) (by change (x : ℕ) ≤ n - 1; omega)
  have hlt := (f last).isLt; change (f x : ℕ) + (n - 1 - (x : ℕ)) ≤ (f last : ℕ) at h; omega

private lemma card_sub_one_le_sub_of_subset_Icc {n : ℕ} {s : Finset (Fin n)} {l r : Fin n}
    (hlr : l ≤ r) (hs : ∀ w ∈ s, l ≤ w ∧ w ≤ r) : #s - 1 ≤ (r : ℕ) - (l : ℕ) := by
  have hsub : s.map Fin.valEmbedding ⊆ Finset.Icc (l : ℕ) (r : ℕ) := fun _ hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨w, hw, rfl⟩; exact Finset.mem_Icc.mpr (hs w hw)
  have hcard : #s ≤ (r : ℕ) + 1 - (l : ℕ) := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have : (l : ℕ) ≤ (r : ℕ) := hlr; omega

/-- On `Fin n`, leftmost and rightmost neighbors of `v` span at least `G.degree v - 1`. -/
theorem degree_sub_one_le_sub_of_isLeftmostNeighbor_isRightmostNeighbor {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v l r : Fin n}
    (hl : G.IsLeftmostNeighbor v l) (hr : G.IsRightmostNeighbor v r) :
    G.degree v - 1 ≤ (r : ℕ) - (l : ℕ) := by
  rw [← card_neighborFinset_eq_degree]
  exact card_sub_one_le_sub_of_subset_Icc (hl.2 r hr.1.symm) fun w hw ↦
    ⟨hl.2 w ((G.mem_neighborFinset v w).mp hw).symm, hr.2 w ((G.mem_neighborFinset v w).mp hw)⟩

/-- On `Fin n`, farthest and closest left neighbors of `v` span at least `G.leftDegree v - 1`. -/
theorem leftDegree_sub_one_le_sub_of_isFarthestLeftNeighbor_isClosestLeftNeighbor {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v f c : Fin n}
    (hf : G.IsFarthestLeftNeighbor v f) (hc : G.IsClosestLeftNeighbor v c) :
    G.leftDegree v - 1 ≤ (c : ℕ) - (f : ℕ) :=
  card_sub_one_le_sub_of_subset_Icc (hf.2.2 c hc.1 hc.2.1) fun w hw ↦
    let ⟨h₁, h₂⟩ := G.mem_leftNeighborFinset.mp hw; ⟨hf.2.2 w h₁ h₂, hc.2.2 w h₁ h₂⟩

/-- On `Fin n`, closest and farthest right neighbors of `v` span at least `G.rightDegree v - 1`. -/
theorem rightDegree_sub_one_le_sub_of_isClosestRightNeighbor_isFarthestRightNeighbor {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v c f : Fin n}
    (hc : G.IsClosestRightNeighbor v c) (hf : G.IsFarthestRightNeighbor v f) :
    G.rightDegree v - 1 ≤ (f : ℕ) - (c : ℕ) :=
  card_sub_one_le_sub_of_subset_Icc (hc.2.2 f hf.1 hf.2.1) fun w hw ↦
    let ⟨h₁, h₂⟩ := G.mem_rightNeighborFinset.mp hw; ⟨hc.2.2 w h₁ h₂, hf.2.2 w h₁ h₂⟩

/-- Order reversal maps the neighborhood of `v` to the neighborhood of `v.rev`. -/
theorem neighborFinset_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (reverseOrderedGraph G).neighborFinset v.rev =
      (G.neighborFinset v).map Fin.revPerm.toEmbedding := by ext u; simp

/-- Order reversal sends the right neighborhood of `v` to the left neighborhood of `v.rev`. -/
theorem leftNeighborFinset_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : (reverseOrderedGraph G).leftNeighborFinset v.rev =
      (G.rightNeighborFinset v).map Fin.revPerm.toEmbedding := by
  ext u; simp [Fin.lt_rev_iff, adj_comm]

/-- Order reversal sends the left neighborhood of `v` to the right neighborhood of `v.rev`. -/
theorem rightNeighborFinset_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : (reverseOrderedGraph G).rightNeighborFinset v.rev =
      (G.leftNeighborFinset v).map Fin.revPerm.toEmbedding := by
  ext u; simp [Fin.rev_lt_iff, adj_comm]

/-- Order reversal exchanges right degree with left degree. -/
theorem leftDegree_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (reverseOrderedGraph G).leftDegree v.rev = G.rightDegree v := by
  rw [leftDegree_def, leftNeighborFinset_reverseOrderedGraph, Finset.card_map, rightDegree_def]

/-- Order reversal exchanges left degree with right degree. -/
theorem rightDegree_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (reverseOrderedGraph G).rightDegree v.rev = G.leftDegree v := by
  rw [rightDegree_def, rightNeighborFinset_reverseOrderedGraph, Finset.card_map, leftDegree_def]

/-- Order reversal dualizes `IsLeftmostNeighbor` to `IsRightmostNeighbor`. -/
theorem isLeftmostNeighbor_reverseOrderedGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} :
    (reverseOrderedGraph G).IsLeftmostNeighbor v.rev u.rev ↔ G.IsRightmostNeighbor v u := by
  simp only [isLeftmostNeighbor_iff, isRightmostNeighbor_iff, reverseOrderedGraph_adj,
    Fin.rev_rev, adj_comm]
  refine ⟨fun ⟨h, hmin⟩ ↦ ⟨h, fun w hw ↦ Fin.rev_le_rev.mp (hmin w.rev (by simpa using hw))⟩,
    fun ⟨h, hmax⟩ ↦ ⟨h, fun w hw ↦ by simpa using Fin.rev_le_rev.mpr (hmax w.rev hw)⟩⟩

/-- Order reversal dualizes `IsRightmostNeighbor` to `IsLeftmostNeighbor`. -/
theorem isRightmostNeighbor_reverseOrderedGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} :
    (reverseOrderedGraph G).IsRightmostNeighbor v.rev u.rev ↔ G.IsLeftmostNeighbor v u := by
  simpa using (isLeftmostNeighbor_reverseOrderedGraph_iff (reverseOrderedGraph G)
    (v := v.rev) (u := u.rev)).symm

end ExtremalNeighbors

/-! ### Ordered properties of `SimpleGraph.pathGraph` -/

section MonotonePath

/-- Consecutive vertices `i` and `i + 1` are adjacent in `pathGraph n`. -/
theorem pathGraph_adj_succ {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    (pathGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
  pathGraph_adj.mpr (Or.inl rfl)

/-- For `m ≤ n`, `pathGraph m` is ordered-contained in `pathGraph n` via `Fin.castLE`. -/
theorem pathGraph_isOrderedContained_of_le {m n : ℕ} (h : m ≤ n) :
    pathGraph m ⊑ₒ pathGraph n :=
  ⟨OrderedCopy.ofStrictMono (Fin.castLE h) (Fin.strictMono_castLE h) fun huv ↦ by
    simpa [pathGraph_adj] using huv⟩

/-- The monotone path graph `pathGraph n` is self-dual under vertex-order reversal. -/
theorem reverseOrderedGraph_pathGraph (n : ℕ) :
    reverseOrderedGraph (pathGraph n) = pathGraph n := by
  ext u v; simp only [reverseOrderedGraph_adj, pathGraph_adj, Fin.val_rev]; omega

/-- Explicit embedding of `Fin (n - 1)` onto the edges of `pathGraph n`, sending `i` to
`{i, i + 1}`. -/
def pathGraphEdgeEmb (n : ℕ) : Fin (n - 1) ↪ Sym2 (Fin n) where
  toFun i := s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  inj' i j hij := by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h₁)
    · have := congrArg Fin.val h₁; have := congrArg Fin.val h₂; dsimp at *; omega

@[simp]
theorem pathGraphEdgeEmb_apply (n : ℕ) (i : Fin (n - 1)) :
    pathGraphEdgeEmb n i = s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := rfl

/-- The edge finset of `pathGraph n` is the image of `Fin (n - 1)` under `pathGraphEdgeEmb n`. -/
theorem edgeFinset_pathGraph (n : ℕ) :
    (pathGraph n).edgeFinset = Finset.univ.map (pathGraphEdgeEmb n) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_map, Finset.mem_univ,
      true_and, pathGraphEdgeEmb_apply, Sym2.eq_iff, Fin.ext_iff]
    refine ⟨fun h ↦ h.elim (fun h ↦ ⟨⟨u.val, by omega⟩, Or.inl ⟨rfl, h⟩⟩)
      (fun h ↦ ⟨⟨v.val, by omega⟩, Or.inr ⟨rfl, h⟩⟩), fun ⟨_, hi⟩ ↦ ?_⟩
    rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- The path graph `pathGraph n` has exactly `n - 1` edges. -/
theorem card_edgeFinset_pathGraph (n : ℕ) : #(pathGraph n).edgeFinset = n - 1 := by
  rw [edgeFinset_pathGraph, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Ordered containment of `pathGraph k` in `G` is equivalent to a strictly increasing sequence
of `k` vertices in `G` with consecutive vertices adjacent. -/
theorem isOrderedContained_pathGraph_iff {V : Type*} [Preorder V] {k : ℕ} {G : SimpleGraph V} :
    pathGraph k ⊑ₒ G ↔
      ∃ f : Fin k → V, StrictMono f ∧
        ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨φ, φ.strictMono, fun i hi ↦ φ.map_adj (pathGraph_adj_succ i hi)⟩,
    fun ⟨f, hf, hadj⟩ ↦ ⟨OrderedCopy.ofStrictMono f hf fun {u v} huv ↦ ?_⟩⟩
  rcases pathGraph_adj.mp huv with h | h
  · rw [show v = ⟨u.val + 1, by omega⟩ from Fin.ext h.symm]; exact hadj u.val (by omega)
  · rw [show u = ⟨v.val + 1, by omega⟩ from Fin.ext h.symm]; exact (hadj v.val (by omega)).symm

/-- The left neighborhood of `i` in `pathGraph k` is `∅` when `i = 0` and `{i - 1}` otherwise. -/
theorem leftNeighborFinset_pathGraph {k : ℕ} (i : Fin k) :
    (pathGraph k).leftNeighborFinset i =
      if h : (i : ℕ) = 0 then ∅ else {⟨(i : ℕ) - 1, by omega⟩} := by
  split_ifs with h <;> ext u
  · simp only [mem_leftNeighborFinset, Finset.notMem_empty, iff_false, not_and, Fin.lt_def]; omega
  · simp only [mem_leftNeighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def]; omega

/-- The right neighborhood of `i` in `pathGraph k` is `{i + 1}` if `i + 1 < k` and `∅` else. -/
theorem rightNeighborFinset_pathGraph {k : ℕ} (i : Fin k) :
    (pathGraph k).rightNeighborFinset i =
      if h : (i : ℕ) + 1 < k then {⟨(i : ℕ) + 1, h⟩} else ∅ := by
  split_ifs with h <;> ext u
  · simp only [mem_rightNeighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def]; omega
  · simp only [mem_rightNeighborFinset, pathGraph_adj, Finset.notMem_empty, iff_false, not_and,
      Fin.lt_def]; omega

/-- The left degree of `i` in `pathGraph k` is `0` when `i = 0` and `1` otherwise. -/
theorem leftDegree_pathGraph {k : ℕ} (i : Fin k) :
    (pathGraph k).leftDegree i = if (i : ℕ) = 0 then 0 else 1 := by
  rw [leftDegree_def, leftNeighborFinset_pathGraph]; split_ifs <;> simp

/-- The right degree of `i` in `pathGraph k` is `0` when `i + 1 = k` and `1` otherwise. -/
theorem rightDegree_pathGraph {k : ℕ} (i : Fin k) :
    (pathGraph k).rightDegree i = if (i : ℕ) + 1 = k then 0 else 1 := by
  rw [rightDegree_def, rightNeighborFinset_pathGraph]; split_ifs <;> simp <;> omega

end MonotonePath

end SimpleGraph
