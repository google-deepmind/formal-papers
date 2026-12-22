/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Maps
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Restriction
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism
public import TauCeti.Combinatorics.Graph.Orientation.Indegree

/-!
# Multigraph Morphisms, Valency, Orientation Splitting, and Handshaking

This module introduces homomorphisms between multigraphs (`Graph.Hom`), establishes their category
laws, canonical constructors (identity, composition, isomorphism forgetful map, subgraph inclusion,
and vertex quotient), and pushforward of edge-labelled walks (`Graph.Hom.mapWalk`), develops both
`ℕ∞`-valued extended valency (`Graph.eDegree`) and `ℕ`-valued valency (`Graph.degree`) on arbitrary
and locally finite multigraphs, proves that valency splits additively into indegree and outdegree
under every edge orientation (counting loops twice), and establishes the subset degree--cut
identity, Euler's handshaking theorem, the odd-degree cut-parity law, and walk--edge-cut crossing
parity (cycle--cut orthogonality) on arbitrary multigraphs.

## Main declarations

* `Graph.Hom`, `Graph.Hom.id`, `Graph.Hom.comp`, `Graph.Iso.toHom`, `Graph.Hom.ofLE`,
  `Graph.Hom.ofMap`: bundled multigraph homomorphisms and canonical constructors.
* `Graph.Hom.mapWalk`, `Graph.Hom.mapWalkSubtype`: functorial pushforward of multigraph walks.
* `Graph.eDegree`, `Graph.degree`: extended (`ℕ∞`-valued) and natural-number (`ℕ`-valued) vertex
  valency counting each nonloop incident edge once and each loop twice.
* `Graph.Orientation.indegree_add_outdegree_eq_degree`: under any orientation of a multigraph with
  finitely many edges, `o.indegree v + o.outdegree v = G.degree v`.
* `Graph.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut`,
  `Graph.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut`: subset degree--cut
  identity `∑ x ∈ S, G.degree x = 2 * E(G.induce S).ncard + (G.edgeCut S).ncard`.
* `Graph.sum_degree_eq_two_mul_ncard_edgeSet`, `Graph.sum_degree_eq_two_mul_card_edgeSet`,
  `Graph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet`: Euler's handshaking theorem
  `∑ x ∈ V(G), G.degree x = 2 * |E(G)|`.
* `Graph.ncard_odd_degree_modEq_ncard_edgeCut`, `Graph.even_ncard_odd_degree`: odd-degree
  cut-parity law and evenness of the number of odd-degree vertices.
* `Graph.Walk.even_countP_edges_mem_edgeCut_iff`,
  `Graph.Walk.IsTrail.even_ncard_setOf_mem_edges_inter_edgeCut_iff`,
  `Graph.Walk.IsTrail.even_ncard_setOf_mem_edges_inter_edgeCut`,
  `Graph.Walk.IsCycle.even_ncard_setOf_mem_edges_inter_edgeCut`,
  `Graph.Walk.IsCycle.ncard_setOf_mem_edges_inter_edgeCut_ne_one`: walk--edge-cut crossing parity
  and cycle--cut orthogonality on arbitrary multigraphs.

## References

* Per Austrin, Kilian Risse, *Perfect Matching in Random Graphs is as Hard as Tseitin*,
  arXiv:2201.10835 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph Sym2

universe u v u' v' u'' v'' u''' v'''

namespace Graph

/-! ### Morphisms of Multigraphs and Walk Pushforward -/

section Hom

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {α'' : Type u''} {β'' : Type v''} {α''' : Type u'''} {β''' : Type v'''}
variable {G G' : Graph α β} {H : Graph α' β'} {K : Graph α'' β''} {L : Graph α''' β'''}

/-- A homomorphism of multigraphs `G → H` consists of maps between actual vertices `V(G) → V(H)`
and actual edges `E(G) → E(H)` preserving the binary link relation. -/
@[ext]
structure Hom (G : Graph α β) (H : Graph α' β') where
  /-- The map on actual vertices. -/
  vertexFun : V(G) → V(H)
  /-- The map on actual edge identities. -/
  edgeFun : E(G) → E(H)
  /-- Every link of `G` maps to a link of `H` between the corresponding endpoint images. -/
  map_isLink : ∀ ⦃e x y⦄ (h : G.IsLink e x y),
    H.IsLink (edgeFun ⟨e, h.edge_mem⟩) (vertexFun ⟨x, h.left_mem⟩) (vertexFun ⟨y, h.right_mem⟩)

namespace Hom

/-- Subtype-indexed form of link preservation along a multigraph homomorphism. -/
theorem map_isLink_coe (φ : G.Hom H) {e : E(G)} {x y : V(G)} (h : G.IsLink e.val x.val y.val) :
    H.IsLink (φ.edgeFun e) (φ.vertexFun x) (φ.vertexFun y) := by
  simpa only [Subtype.coe_eta] using φ.map_isLink h

/-- The identity homomorphism of a multigraph. -/
def id (G : Graph α β) : G.Hom G where
  vertexFun x := x
  edgeFun e := e
  map_isLink _ _ _ h := h

/-- The identity homomorphism acts as the identity on actual vertices. -/
@[simp, grind =]
theorem id_vertexFun (G : Graph α β) (x : V(G)) : (Hom.id G).vertexFun x = x := (rfl)

/-- The identity homomorphism acts as the identity on actual edges. -/
@[simp, grind =] theorem id_edgeFun (G : Graph α β) (e : E(G)) : (Hom.id G).edgeFun e = e := (rfl)

/-- Composition of multigraph homomorphisms `G → H` and `H → K`. -/
def comp (ψ : H.Hom K) (φ : G.Hom H) : G.Hom K where
  vertexFun x := ψ.vertexFun (φ.vertexFun x)
  edgeFun e := ψ.edgeFun (φ.edgeFun e)
  map_isLink _ _ _ h := ψ.map_isLink_coe (φ.map_isLink h)

/-- Vertex map of a composite multigraph homomorphism `ψ.comp φ`. -/
@[simp, grind =] theorem comp_vertexFun (ψ : H.Hom K) (φ : G.Hom H) (x : V(G)) :
    (ψ.comp φ).vertexFun x = ψ.vertexFun (φ.vertexFun x) := (rfl)

/-- Edge map of a composite multigraph homomorphism `ψ.comp φ`. -/
@[simp, grind =] theorem comp_edgeFun (ψ : H.Hom K) (φ : G.Hom H) (e : E(G)) :
    (ψ.comp φ).edgeFun e = ψ.edgeFun (φ.edgeFun e) := (rfl)

/-- Left identity law for multigraph homomorphism composition. -/
@[simp]
theorem id_comp (φ : G.Hom H) : (Hom.id H).comp φ = φ := by ext <;> simp

/-- Right identity law for multigraph homomorphism composition. -/
@[simp]
theorem comp_id (φ : G.Hom H) : φ.comp (Hom.id G) = φ := by ext <;> simp

/-- Associativity of multigraph homomorphism composition. -/
theorem comp_assoc (χ : K.Hom L) (ψ : H.Hom K) (φ : G.Hom H) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> simp

/-- The canonical inclusion homomorphism associated to a subgraph `G ≤ G'`. -/
def ofLE (h : G ≤ G') : G.Hom G' where
  vertexFun x := ⟨x.val, h.vertexSet_mono x.property⟩
  edgeFun e := ⟨e.val, h.edgeSet_mono e.property⟩
  map_isLink _ _ _ he := he.mono h

/-- The subgraph inclusion homomorphism `Hom.ofLE h` acts as the inclusion on vertices. -/
@[simp, grind =]
theorem ofLE_vertexFun (h : G ≤ G') (x : V(G)) : ((ofLE h).vertexFun x : α) = x := (rfl)

/-- The subgraph inclusion homomorphism `Hom.ofLE h` acts as the inclusion on edges. -/
@[simp, grind =]
theorem ofLE_edgeFun (h : G ≤ G') (e : E(G)) : ((ofLE h).edgeFun e : β) = e := (rfl)

/-- The subgraph inclusion associated to `le_refl G` is the identity homomorphism `Hom.id G`. -/
@[simp] theorem ofLE_rfl (G : Graph α β) : ofLE (le_refl G) = Hom.id G := by ext <;> simp

/-- Composition of subgraph inclusion homomorphisms is the inclusion for the transitive bound. -/
@[simp]
theorem ofLE_comp_ofLE {G₁ G₂ G₃ : Graph α β} (h₁₂ : G₁ ≤ G₂) (h₂₃ : G₂ ≤ G₃) :
    (ofLE h₂₃).comp (ofLE h₁₂) = ofLE (h₁₂.trans h₂₃) := by ext <;> simp

/-- The canonical vertex-quotient homomorphism `G → G.map f` induced by `f : α → α'`. -/
def ofMap (G : Graph α β) (f : α → α') : G.Hom (G.map f) where
  vertexFun x := ⟨f x.val, mem_image_of_mem f x.property⟩
  edgeFun e := ⟨e.val, e.property⟩
  map_isLink _ _ _ he := he.map f

/-- The vertex-quotient homomorphism `Hom.ofMap G f` applies `f` on underlying vertices. -/
@[simp, grind =] theorem ofMap_vertexFun (G : Graph α β) (f : α → α') (x : V(G)) :
    ((ofMap G f).vertexFun x : α') = f x := (rfl)

/-- The vertex-quotient homomorphism `Hom.ofMap G f` preserves underlying edge labels. -/
@[simp, grind =] theorem ofMap_edgeFun (G : Graph α β) (f : α → α') (e : E(G)) :
    ((ofMap G f).edgeFun e : β) = e := (rfl)

/-- A multigraph homomorphism preserves unary edge-vertex incidence. -/
theorem map_inc (φ : G.Hom H) {e : β} {x : α} (h : G.Inc e x) :
    H.Inc (φ.edgeFun ⟨e, h.edge_mem⟩) (φ.vertexFun ⟨x, h.vertex_mem⟩) :=
  let ⟨_, hy⟩ := h; (φ.map_isLink hy).inc_left

/-- Subtype-indexed form of incidence preservation along a multigraph homomorphism. -/
theorem map_inc_coe (φ : G.Hom H) {e : E(G)} {x : V(G)} (h : G.Inc e.val x.val) :
    H.Inc (φ.edgeFun e) (φ.vertexFun x) := by
  simpa only [Subtype.coe_eta] using φ.map_inc h

/-- A multigraph homomorphism maps loops at `x` to loops at `φ.vertexFun x`. -/
theorem map_isLoopAt (φ : G.Hom H) {e : β} {x : α} (h : G.IsLoopAt e x) :
    H.IsLoopAt (φ.edgeFun ⟨e, h.edge_mem⟩) (φ.vertexFun ⟨x, h.vertex_mem⟩) :=
  φ.map_isLink h

/-- Subtype-indexed form of loop preservation along a multigraph homomorphism. -/
theorem map_isLoopAt_coe (φ : G.Hom H) {e : E(G)} {x : V(G)} (h : G.IsLoopAt e.val x.val) :
    H.IsLoopAt (φ.edgeFun e) (φ.vertexFun x) := by
  simpa only [Subtype.coe_eta] using φ.map_isLoopAt h

/-- A multigraph homomorphism preserves adjacency between actual vertices. -/
theorem map_adj (φ : G.Hom H) {x y : α} (h : G.Adj x y) :
    H.Adj (φ.vertexFun ⟨x, h.left_mem⟩) (φ.vertexFun ⟨y, h.right_mem⟩) :=
  let ⟨_, he⟩ := h; (φ.map_isLink he).adj

/-- Subtype-indexed form of adjacency preservation along a multigraph homomorphism. -/
theorem map_adj_coe (φ : G.Hom H) {x y : V(G)} (h : G.Adj x.val y.val) :
    H.Adj (φ.vertexFun x) (φ.vertexFun y) := by
  simpa only [Subtype.coe_eta] using φ.map_adj h

end Hom

namespace Iso

/-- Underlying multigraph homomorphism of a multigraph isomorphism. -/
def toHom (Φ : G.Iso H) : G.Hom H where
  vertexFun := Φ.vertexEquiv
  edgeFun := Φ.edgeEquiv
  map_isLink _ _ _ h := Φ.map_isLink h

/-- The vertex map of `Φ.toHom` is `Φ.vertexEquiv`. -/
@[simp, grind =]
theorem toHom_vertexFun (Φ : G.Iso H) (x : V(G)) : Φ.toHom.vertexFun x = Φ.vertexEquiv x := (rfl)

/-- The edge map of `Φ.toHom` is `Φ.edgeEquiv`. -/
@[simp, grind =]
theorem toHom_edgeFun (Φ : G.Iso H) (e : E(G)) : Φ.toHom.edgeFun e = Φ.edgeEquiv e := (rfl)

/-- The homomorphism underlying `Iso.refl G` is the identity homomorphism `Hom.id G`. -/
@[simp] theorem refl_toHom (G : Graph α β) : (Iso.refl G).toHom = Hom.id G := by ext <;> simp

/-- Converting a composite isomorphism `Φ.trans Ψ` to a homomorphism yields
`Ψ.toHom.comp Φ.toHom`. -/
@[simp]
theorem trans_toHom (Φ : G.Iso H) (Ψ : H.Iso K) :
    (Φ.trans Ψ).toHom = Ψ.toHom.comp Φ.toHom := by ext <;> simp

/-- Right-inverse law for the homomorphism induced by an isomorphism and its inverse. -/
@[simp]
theorem toHom_comp_symm (Φ : G.Iso H) : Φ.toHom.comp Φ.symm.toHom = Hom.id H := by
  rw [← trans_toHom, symm_trans_self, refl_toHom]

/-- Left-inverse law for the homomorphism induced by an isomorphism and its inverse. -/
@[simp]
theorem symm_toHom_comp (Φ : G.Iso H) : Φ.symm.toHom.comp Φ.toHom = Hom.id G := by
  rw [← trans_toHom, self_trans_symm, refl_toHom]

end Iso

namespace Hom

/-- Push forward an edge-labelled walk in `G` starting at `x ∈ V(G)` along a multigraph
homomorphism `φ : G.Hom H`. -/
def mapWalk (φ : G.Hom H) :
    {x y : α} → (p : G.Walk x y) → (hx : x ∈ V(G)) →
      H.Walk (φ.vertexFun ⟨x, hx⟩) (φ.vertexFun ⟨y, p.end_mem_vertexSet hx⟩)
  | _, _, .nil, _ => .nil
  | _, _, .cons e h p, _ =>
      .cons (φ.edgeFun ⟨e, h.edge_mem⟩) (φ.map_isLink h) (φ.mapWalk p h.right_mem)

/-- Push forward a walk between subtype-indexed actual vertices along `φ : G.Hom H`. -/
def mapWalkSubtype (φ : G.Hom H) {x y : V(G)} (p : G.Walk x y) :
    H.Walk (φ.vertexFun x) (φ.vertexFun y) :=
  φ.mapWalk p x.property

/-- `Hom.mapWalkSubtype` evaluates via `Hom.mapWalk` using `x.2`. -/
@[simp]
theorem mapWalkSubtype_eq_mapWalk (φ : G.Hom H) {x y : V(G)} (p : G.Walk x y) :
    φ.mapWalkSubtype p = φ.mapWalk p x.property := (rfl)

/-- Pushing forward the trivial nil walk along a multigraph homomorphism yields the nil walk. -/
@[simp, grind =] theorem mapWalk_nil (φ : G.Hom H) {x : α} (hx : x ∈ V(G)) :
    φ.mapWalk (.nil : G.Walk x x) hx = .nil := (rfl)

/-- Pushing forward a `Walk.cons` step maps the leading edge and recurses on the tail walk. -/
@[simp, grind =] theorem mapWalk_cons (φ : G.Hom H) {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) (hx : x ∈ V(G)) :
    φ.mapWalk (.cons e h p) hx =
      .cons (φ.edgeFun ⟨e, h.edge_mem⟩) (φ.map_isLink h) (φ.mapWalk p h.right_mem) := (rfl)

/-- Pushing forward a single-edge walk `h.toWalk` produces `(φ.map_isLink h).toWalk`. -/
@[simp]
theorem mapWalk_toWalk (φ : G.Hom H) {e : β} {x y : α} (h : G.IsLink e x y) (hx : x ∈ V(G)) :
    φ.mapWalk h.toWalk hx = (φ.map_isLink h).toWalk := by
  rw [IsLink.toWalk_eq_cons, mapWalk_cons, mapWalk_nil, IsLink.toWalk_eq_cons]

/-- Pushing forward a walk along a multigraph homomorphism preserves its length. -/
@[simp, grind =] theorem length_mapWalk (φ : G.Hom H) {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    (φ.mapWalk p hx).length = p.length := by
  induction p <;> simp [*]

/-- Pushing forward a walk maps its vertex support by `φ.vertexFun`. -/
@[simp]
theorem support_mapWalk (φ : G.Hom H) {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    (φ.mapWalk p hx).support =
      (p.support.attachWith (· ∈ V(G)) (p.support_subset_vertexSet hx)).map
        fun z ↦ (φ.vertexFun z : α') := by
  induction p <;> simp [*]

/-- Pushing forward a walk maps its traversed edge list by `φ.edgeFun`. -/
@[simp]
theorem edges_mapWalk (φ : G.Hom H) {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    (φ.mapWalk p hx).edges = p.edgesAttach.map fun e ↦ (φ.edgeFun e : β') := by
  induction p <;> simp [Walk.edgesAttach_cons, *]

/-- Walk pushforward commutes with walk concatenation. -/
@[simp]
theorem mapWalk_append (φ : G.Hom H) {x y z : α} (p : G.Walk x y) (q : G.Walk y z)
    (hx : x ∈ V(G)) :
    φ.mapWalk (p.append q) hx =
      (φ.mapWalk p hx).append (φ.mapWalk q (p.end_mem_vertexSet hx)) := by
  induction p with
  | nil => rw [Walk.nil_append, mapWalk_nil, Walk.nil_append]
  | cons _ h p ih =>
    rw [Walk.cons_append, mapWalk_cons, mapWalk_cons, Walk.cons_append, ih q h.right_mem]

/-- Walk pushforward commutes with walk reversal. -/
@[simp]
theorem mapWalk_reverse (φ : G.Hom H) {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    φ.mapWalk p.reverse (p.end_mem_vertexSet hx) = (φ.mapWalk p hx).reverse := by
  induction p with
  | nil => rw [Walk.reverse_nil, mapWalk_nil, Walk.reverse_nil]
  | cons _ h p ih =>
    rw [Walk.reverse_cons, mapWalk_append, ih h.right_mem, mapWalk_cons, Walk.reverse_cons,
      mapWalk_toWalk]

/-- Pushing forward a walk along the identity homomorphism acts as the identity. -/
@[simp]
theorem mapWalk_id {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    ((Hom.id G).mapWalk p hx).copy
      (congrArg Subtype.val (id_vertexFun G ⟨x, hx⟩))
      (congrArg Subtype.val (id_vertexFun G ⟨y, p.end_mem_vertexSet hx⟩)) = p := by
  induction p with
  | nil => simp
  | cons e h p ih => rw [mapWalk_cons, Walk.copy_cons]; exact congrArg (Walk.cons e h) (ih _)

/-- Walk pushforward is functorial under homomorphism composition. -/
@[simp]
theorem mapWalk_comp (ψ : H.Hom K) (φ : G.Hom H) {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    ((ψ.comp φ).mapWalk p hx).copy
      (congrArg Subtype.val (comp_vertexFun ψ φ ⟨x, hx⟩))
      (congrArg Subtype.val (comp_vertexFun ψ φ ⟨y, p.end_mem_vertexSet hx⟩)) =
        ψ.mapWalk (φ.mapWalk p hx) (φ.vertexFun ⟨x, hx⟩).property := by
  induction p with
  | nil => rw [mapWalk_nil, mapWalk_nil, mapWalk_nil, Walk.copy_nil]
  | cons _ h p ih => rw [mapWalk_cons, Walk.copy_cons, mapWalk_cons, mapWalk_cons, ← ih _]; rfl

/-- Pushing forward a walk along `Hom.ofLE h` agrees with `Walk.mapLe h`. -/
@[simp]
theorem mapWalk_ofLE (h : G ≤ G') {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    ((ofLE h).mapWalk p hx).copy
      (ofLE_vertexFun h ⟨x, hx⟩)
      (ofLE_vertexFun h ⟨y, p.end_mem_vertexSet hx⟩) = p.mapLe h := by
  induction p with
  | nil => simp
  | cons e he p ih =>
    rw [mapWalk_cons, Walk.copy_cons, Walk.mapLe_cons]
    exact congrArg (Walk.cons e (he.mono h)) (ih he.right_mem)

private theorem toHom_mapWalk_aux (Φ : G.Iso H) {x y : α} (p : G.Walk x y)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (Φ.toHom.mapWalk p hx).copy
      (congrArg Subtype.val (Iso.toHom_vertexFun Φ ⟨x, hx⟩))
      (congrArg Subtype.val (Iso.toHom_vertexFun Φ ⟨y, hy⟩)) =
        Φ.mapWalk (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) p := by
  induction p with
  | nil => simp
  | @cons x w z e he p ih =>
    have hc := Iso.mapWalk_cons Φ (x := ⟨x, hx⟩) (y := ⟨w, he.right_mem⟩) (z := ⟨z, hy⟩) e he p
    rw [mapWalk_cons, Walk.copy_cons, hc, ← ih he.right_mem hy]
    rfl

/-- Pushing forward a walk along `Φ.toHom` agrees with `Iso.mapWalk Φ`. -/
@[simp]
theorem _root_.Graph.Iso.toHom_mapWalk (Φ : G.Iso H) {x y : V(G)} (p : G.Walk x y) :
    (Φ.toHom.mapWalk p x.property).copy
      (congrArg Subtype.val (Iso.toHom_vertexFun Φ x))
      (congrArg Subtype.val (Iso.toHom_vertexFun Φ y)) = Φ.mapWalk p :=
  toHom_mapWalk_aux Φ p x.property y.property

/-- Multigraph homomorphisms preserve reachability from actual vertices. -/
theorem map_reachable (φ : G.Hom H) {x y : α} (hxy : G.Reachable x y) :
    H.Reachable (φ.vertexFun ⟨x, hxy.left_mem⟩) (φ.vertexFun ⟨y, hxy.right_mem⟩) :=
  let ⟨hx, ⟨p⟩⟩ := reachable_def.mp hxy
  (φ.mapWalk p hx).reachable (φ.vertexFun ⟨x, hx⟩).property

/-- Multigraph homomorphisms preserve reachability with explicit initial vertex membership. -/
theorem map_reachable_of_mem (φ : G.Hom H) {x y : α} (hxy : G.Reachable x y) (hx : x ∈ V(G)) :
    H.Reachable (φ.vertexFun ⟨x, hx⟩) (φ.vertexFun ⟨y, hxy.right_mem⟩) :=
  φ.map_reachable hxy

/-- Subtype-indexed form of reachability preservation along a multigraph homomorphism. -/
theorem map_reachable_coe (φ : G.Hom H) {x y : V(G)} (hxy : G.Reachable x y) :
    H.Reachable (φ.vertexFun x) (φ.vertexFun y) := by
  simpa only [Subtype.coe_eta] using φ.map_reachable hxy

end Hom

end Hom

/-! ### Extended Valency, Natural-Number Degree, and Orientation Splitting -/

section Degree

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable (G : Graph α β) {H : Graph α' β'}

/-- Extended valency `(G.incidenceSet x).encard + (G.loopSet x).encard : ℕ∞` of `x` in `G`,
counting nonloop incident edges once and loops twice. -/
noncomputable def eDegree (x : α) : ℕ∞ :=
  (G.incidenceSet x).encard + (G.loopSet x).encard

/-- Natural-number valency `(G.eDegree x).toNat` of `x` in `G`, equal to
`(G.incidenceSet x).ncard + (G.loopSet x).ncard` when `(G.incidenceSet x).Finite`. -/
noncomputable def degree (x : α) : ℕ :=
  (G.eDegree x).toNat

/-- Unfolding characterization of `Graph.eDegree`. -/
theorem eDegree_def (x : α) :
    G.eDegree x = (G.incidenceSet x).encard + (G.loopSet x).encard := (rfl)

/-- Unfolding characterization of `Graph.degree`. -/
theorem degree_def (x : α) : G.degree x = (G.eDegree x).toNat := (rfl)

/-- Extended valency splits into nonloop incident edges counted once and loops counted twice. -/
theorem eDegree_eq_encard_sdiff_add_two_mul (x : α) :
    G.eDegree x = (G.incidenceSet x \ G.loopSet x).encard + 2 * (G.loopSet x).encard := by
  rw [eDegree_def, ← Set.encard_sdiff_add_encard_of_subset (G.loopSet_subset_incidenceSet x),
    add_assoc, two_mul]

variable {G}

/-- Under `(G.incidenceSet x).Finite`, `G.degree x = |I_G(x)| + |L_G(x)|`. -/
theorem degree_eq_ncard_add_ncard {x : α} (hfin : (G.incidenceSet x).Finite) :
    G.degree x = (G.incidenceSet x).ncard + (G.loopSet x).ncard := by
  have hloop : (G.loopSet x).Finite := hfin.subset (G.loopSet_subset_incidenceSet x)
  rw [degree_def, eDegree_def, ← hfin.cast_ncard_eq, ← hloop.cast_ncard_eq, ← Nat.cast_add,
    ENat.toNat_natCast]

/-- For `(G.incidenceSet x).Finite`, `G.degree x = G.incidenceCount x + (G.loopSet x).ncard`. -/
theorem degree_eq_incidenceCount_add_ncard_loopSet {x : α} (hfin : (G.incidenceSet x).Finite) :
    G.degree x = G.incidenceCount x + (G.loopSet x).ncard := by
  rw [G.degree_eq_ncard_add_ncard hfin, G.incidenceCount_def]

/-- For `(G.incidenceSet x).Finite`, `G.degree x = G.nonloopIncidenceCount x + 2 * |L_G(x)|`. -/
theorem degree_eq_nonloopIncidenceCount_add_two_mul {x : α} (hfin : (G.incidenceSet x).Finite) :
    G.degree x = G.nonloopIncidenceCount x + 2 * (G.loopSet x).ncard := by
  rw [G.degree_eq_incidenceCount_add_ncard_loopSet hfin,
    ← G.nonloopIncidenceCount_add_ncard_loopSet x hfin, add_assoc, two_mul]

/-- Coercing `G.degree x` to `ℕ∞` recovers `G.eDegree x` whenever `(G.incidenceSet x).Finite`. -/
theorem cast_degree_eq {x : α} (hfin : (G.incidenceSet x).Finite) :
    (G.degree x : ℕ∞) = G.eDegree x := by
  have hloop : (G.loopSet x).Finite := hfin.subset (G.loopSet_subset_incidenceSet x)
  rw [G.degree_eq_ncard_add_ncard hfin, Nat.cast_add, hfin.cast_ncard_eq, hloop.cast_ncard_eq,
    eDegree_def]

/-- Under `[Finite E(G)]`, `G.degree x` equals `(G.incidenceSet x).ncard + (G.loopSet x).ncard`. -/
theorem degree_eq_ncard_add_ncard_of_finite [Finite E(G)] (x : α) :
    G.degree x = (G.incidenceSet x).ncard + (G.loopSet x).ncard :=
  G.degree_eq_ncard_add_ncard (G.finite_incidenceSet x)

/-- Under `[Finite E(G)]`, `G.degree x` equals `G.incidenceCount x + (G.loopSet x).ncard`. -/
theorem degree_eq_incidenceCount_add_ncard_loopSet_of_finite [Finite E(G)] (x : α) :
    G.degree x = G.incidenceCount x + (G.loopSet x).ncard :=
  G.degree_eq_incidenceCount_add_ncard_loopSet (G.finite_incidenceSet x)

/-- An ambient point outside `V(G)` has empty incidence set. -/
theorem incidenceSet_eq_empty_of_notMem {x : α} (hx : x ∉ V(G)) : G.incidenceSet x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ hx h.vertex_mem

/-- An ambient point outside `V(G)` has empty loop set. -/
theorem loopSet_eq_empty_of_notMem {x : α} (hx : x ∉ V(G)) : G.loopSet x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ hx h.vertex_mem

/-- An ambient point outside `V(G)` has extended degree `0`. -/
theorem eDegree_eq_zero_of_notMem {x : α} (hx : x ∉ V(G)) : G.eDegree x = 0 := by
  rw [eDegree_def, G.incidenceSet_eq_empty_of_notMem hx, G.loopSet_eq_empty_of_notMem hx,
    encard_empty, add_zero]

/-- An ambient point outside `V(G)` has degree `0`. -/
theorem degree_eq_zero_of_notMem {x : α} (hx : x ∉ V(G)) : G.degree x = 0 := by
  rw [degree_def, G.eDegree_eq_zero_of_notMem hx, ENat.toNat_zero]

/-- The incidence set of `x` is finite if and only if `G.eDegree x < ⊤`. -/
theorem finite_incidenceSet_iff_eDegree_lt_top (G : Graph α β) (x : α) :
    (G.incidenceSet x).Finite ↔ G.eDegree x < ⊤ := by
  rw [eDegree_def, ENat.add_lt_top, encard_lt_top_iff, encard_lt_top_iff]
  exact ⟨fun h ↦ ⟨h, h.subset (G.loopSet_subset_incidenceSet x)⟩, And.left⟩

/-- The incidence set of `x` is finite if and only if `G.eDegree x ≠ ⊤`. -/
theorem finite_incidenceSet_iff_eDegree_ne_top (G : Graph α β) (x : α) :
    (G.incidenceSet x).Finite ↔ G.eDegree x ≠ ⊤ := by
  rw [G.finite_incidenceSet_iff_eDegree_lt_top, lt_top_iff_ne_top]

/-- An infinite incidence set has extended degree `⊤`. -/
theorem eDegree_eq_top_of_infinite {x : α} (hinf : (G.incidenceSet x).Infinite) :
    G.eDegree x = ⊤ := by
  rwa [← not_ne_iff, ← G.finite_incidenceSet_iff_eDegree_ne_top]

/-- Extended degree is `0` if and only if the incidence set is empty. -/
@[simp, grind =] theorem eDegree_eq_zero_iff (G : Graph α β) (x : α) :
    G.eDegree x = 0 ↔ G.incidenceSet x = ∅ := by
  rw [eDegree_def, add_eq_zero, encard_eq_zero, encard_eq_zero]
  exact ⟨And.left, fun h ↦ ⟨h, eq_empty_of_subset (G.loopSet_subset_incidenceSet x) h⟩⟩

/-- Under finite incidence, `G.degree x = 0` if and only if `G.incidenceSet x = ∅`. -/
theorem degree_eq_zero_iff {x : α} (hfin : (G.incidenceSet x).Finite) :
    G.degree x = 0 ↔ G.incidenceSet x = ∅ := by
  rw [← Nat.cast_inj (R := ℕ∞), G.cast_degree_eq hfin, Nat.cast_zero, G.eDegree_eq_zero_iff]

/-- Every vertex of an edgeless multigraph has empty loop set. -/
theorem loopSet_noEdge (X : Set α) (x : α) : (Graph.noEdge X β).loopSet x = ∅ := by ext; simp

/-- Every vertex of an edgeless multigraph has extended degree `0`. -/
@[grind =] theorem eDegree_noEdge (X : Set α) (x : α) : (Graph.noEdge X β).eDegree x = 0 := by
  simp [eDegree_def]

/-- Every vertex of an edgeless multigraph has degree `0`. -/
@[grind =] theorem degree_noEdge (X : Set α) (x : α) : (Graph.noEdge X β).degree x = 0 := by
  simp [degree_def]

/-- Every vertex of the empty multigraph `⊥` has extended degree `0`. -/
@[grind =] theorem eDegree_bot (x : α) : (⊥ : Graph α β).eDegree x = 0 := by
  rw [← noEdge_empty, eDegree_noEdge]

/-- Every vertex of the empty multigraph `⊥` has degree `0`. -/
@[grind =] theorem degree_bot (x : α) : (⊥ : Graph α β).degree x = 0 := by
  rw [← noEdge_empty, degree_noEdge]

/-- On `Graph.bouquet v F`, the extended degree of `v` is `2 * F.encard`. -/
theorem eDegree_bouquet (v : α) (F : Set β) :
    (Graph.bouquet v F).eDegree v = 2 * F.encard := by
  rw [eDegree_def, incidenceSet_bouquet, loopSet_bouquet, two_mul]

/-- On `Graph.bouquet v F` with `F.Finite`, the degree of `v` is `2 * F.ncard`. -/
theorem degree_bouquet (v : α) {F : Set β} (hF : F.Finite) :
    (Graph.bouquet v F).degree v = 2 * F.ncard := by
  have hfin : ((Graph.bouquet v F).incidenceSet v).Finite := by rwa [incidenceSet_bouquet]
  rw [(Graph.bouquet v F).degree_eq_ncard_add_ncard hfin, incidenceSet_bouquet, loopSet_bouquet,
    two_mul]

/-- The incidence set of the right endpoint `w` of `Graph.banana u w F` is `F`. -/
@[simp]
theorem incidenceSet_banana_right (u w : α) (F : Set β) :
    (Graph.banana u w F).incidenceSet w = F := by
  rw [banana_comm, incidenceSet_banana_left]

/-- When `u ≠ w`, the right endpoint `w` of `Graph.banana u w F` has empty loop set. -/
@[simp]
theorem loopSet_banana_right (u w : α) (F : Set β) (huw : u ≠ w) :
    (Graph.banana u w F).loopSet w = ∅ := by
  rw [banana_comm, loopSet_banana_left w u F huw.symm]

/-- On `Graph.banana u w F` with `u ≠ w`, the left endpoint `u` has extended degree `F.encard`. -/
@[simp]
theorem eDegree_banana_left {u w : α} (F : Set β) (huw : u ≠ w) :
    (Graph.banana u w F).eDegree u = F.encard := by
  rw [eDegree_def, incidenceSet_banana_left, loopSet_banana_left u w F huw, encard_empty, add_zero]

/-- On `Graph.banana u w F` with `u ≠ w`, the right endpoint `w` has extended degree `F.encard`. -/
@[simp]
theorem eDegree_banana_right {u w : α} (F : Set β) (huw : u ≠ w) :
    (Graph.banana u w F).eDegree w = F.encard := by
  rw [banana_comm, eDegree_banana_left F huw.symm]

/-- On the banana multigraph joining `u ≠ w` by a finite edge set `F`, `degree u = F.ncard`. -/
@[simp]
theorem degree_banana_left {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Finite) :
    (Graph.banana u w F).degree u = F.ncard := by
  have hfin : ((Graph.banana u w F).incidenceSet u).Finite := by rwa [incidenceSet_banana_left]
  rw [(Graph.banana u w F).degree_eq_ncard_add_ncard hfin, incidenceSet_banana_left,
    loopSet_banana_left u w F huw, ncard_empty, add_zero]

/-- On the banana multigraph joining `u ≠ w` by a finite edge set `F`, `degree w = F.ncard`. -/
@[simp]
theorem degree_banana_right {u w : α} {F : Set β} (huw : u ≠ w) (hF : F.Finite) :
    (Graph.banana u w F).degree w = F.ncard := by
  rw [banana_comm, degree_banana_left huw.symm hF]

/-- On a loopless multigraph, `G.eDegree x = (G.incidenceSet x).encard`. -/
@[simp]
theorem eDegree_eq_encard_incidenceSet [G.Loopless] (x : α) :
    G.eDegree x = (G.incidenceSet x).encard := by
  rw [eDegree_def, G.loopSet_eq_empty x, encard_empty, add_zero]

/-- On a loopless multigraph, natural-number degree coincides with `G.incidenceCount`. -/
@[simp]
theorem degree_eq_incidenceCount [G.Loopless] (x : α) :
    G.degree x = G.incidenceCount x := by
  rw [degree_def, G.eDegree_eq_encard_incidenceSet, G.incidenceCount_def, Set.ncard_def]

/-- On `Graph.ofSimpleGraph H`, multigraph degree coincides with `H.degree x`. -/
theorem degree_ofSimpleGraph (H : SimpleGraph α) (x : α) [Fintype (H.neighborSet x)] :
    (Graph.ofSimpleGraph H).degree x = H.degree x := by
  rw [degree_eq_incidenceCount, incidenceCount_ofSimpleGraph]

/-- Multigraph isomorphisms preserve and reflect loops at corresponding actual vertices. -/
@[simp]
theorem Iso.map_isLoopAt_iff_degree (Φ : G.Iso H) (e : E(G)) (x : V(G)) :
    H.IsLoopAt (Φ.edgeEquiv e) (Φ.vertexEquiv x) ↔ G.IsLoopAt e x := by
  rw [← isLink_self_iff, Φ.map_isLink_iff, isLink_self_iff]

/-- Equivalence between incidence sets of corresponding actual vertices under `Φ : G.Iso H`. -/
def Iso.incidenceSetEquiv (Φ : G.Iso H) (x : V(G)) :
    G.incidenceSet x ≃ H.incidenceSet (Φ.vertexEquiv x) where
  toFun e := ⟨Φ.edgeEquiv ⟨e.val, G.incidenceSet_subset_edgeSet x e.property⟩,
    (Φ.map_inc_iff ⟨e.val, G.incidenceSet_subset_edgeSet x e.property⟩ x).mpr e.property⟩
  invFun e :=
    have heE : e.val ∈ E(H) := H.incidenceSet_subset_edgeSet _ e.property
    ⟨Φ.edgeEquiv.symm ⟨e.val, heE⟩, by
      have h1 := Φ.symm.map_inc_iff ⟨e.val, heE⟩ (Φ.vertexEquiv x)
      rw [Φ.symm_edgeEquiv, Φ.symm_vertexEquiv_apply_vertexEquiv] at h1
      exact h1.mpr e.property⟩
  left_inv e := by ext; simp
  right_inv e := by ext; simp

/-- Equivalence between loop sets of corresponding actual vertices under `Φ : G.Iso H`. -/
def Iso.loopSetEquiv (Φ : G.Iso H) (x : V(G)) :
    G.loopSet x ≃ H.loopSet (Φ.vertexEquiv x) where
  toFun e :=
    have heE : e.val ∈ E(G) :=
      G.incidenceSet_subset_edgeSet x (G.loopSet_subset_incidenceSet x e.property)
    ⟨Φ.edgeEquiv ⟨e.val, heE⟩, (Φ.map_isLoopAt_iff_degree ⟨e.val, heE⟩ x).mpr e.property⟩
  invFun e :=
    have heE : e.val ∈ E(H) :=
      H.incidenceSet_subset_edgeSet _ (H.loopSet_subset_incidenceSet _ e.property)
    ⟨Φ.edgeEquiv.symm ⟨e.val, heE⟩, by
      have h1 := Φ.symm.map_isLoopAt_iff_degree ⟨e.val, heE⟩ (Φ.vertexEquiv x)
      rw [Φ.symm_edgeEquiv, Φ.symm_vertexEquiv_apply_vertexEquiv] at h1
      exact h1.mpr e.property⟩
  left_inv e := by ext; simp
  right_inv e := by ext; simp

/-- Multigraph isomorphisms preserve the extended cardinality of vertex incidence sets. -/
@[simp]
theorem Iso.encard_incidenceSet_eq (Φ : G.Iso H) (x : V(G)) :
    (H.incidenceSet (Φ.vertexEquiv x)).encard = (G.incidenceSet x).encard :=
  Set.encard_congr (Φ.incidenceSetEquiv x).symm

/-- Multigraph isomorphisms preserve the extended cardinality of vertex loop sets. -/
@[simp]
theorem Iso.encard_loopSet_eq (Φ : G.Iso H) (x : V(G)) :
    (H.loopSet (Φ.vertexEquiv x)).encard = (G.loopSet x).encard :=
  Set.encard_congr (Φ.loopSetEquiv x).symm

/-- Multigraph isomorphisms preserve extended valency on actual vertices. -/
@[simp]
theorem Iso.eDegree_eq (Φ : G.Iso H) (x : V(G)) :
    H.eDegree (Φ.vertexEquiv x) = G.eDegree x := by
  rw [eDegree_def, eDegree_def, Φ.encard_incidenceSet_eq, Φ.encard_loopSet_eq]

/-- Multigraph isomorphisms preserve natural-number degree on actual vertices. -/
@[simp]
theorem Iso.degree_eq (Φ : G.Iso H) (x : V(G)) :
    H.degree (Φ.vertexEquiv x) = G.degree x := by
  rw [degree_def, degree_def, Φ.eDegree_eq]

/-- Deleting an edge set `F` splits the finite loop count at `x` into remaining and deleted
loops. -/
theorem ncard_loopSet_deleteEdges_add_ncard_inter (G : Graph α β) (F : Set β) {x : α}
    (hfin : (G.incidenceSet x).Finite) :
    ((G.deleteEdges F).loopSet x).ncard + (G.loopSet x ∩ F).ncard = (G.loopSet x).ncard := by
  rw [G.loopSet_deleteEdges F x, add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.loopSet x) F
    (hfin.subset (G.loopSet_subset_incidenceSet x))

/-- Edge deletion reduces finite vertex degree by deleted incidences plus deleted loops. -/
theorem degree_deleteEdges_add_ncard_inter (G : Graph α β) (F : Set β) {x : α}
    (hfin : (G.incidenceSet x).Finite) :
    (G.deleteEdges F).degree x + (G.incidenceSet x ∩ F).ncard + (G.loopSet x ∩ F).ncard =
      G.degree x := by
  have hfin_del : ((G.deleteEdges F).incidenceSet x).Finite :=
    G.incidenceSet_deleteEdges F x ▸ hfin.sdiff
  have hinc := G.incidenceCount_deleteEdges_add_ncard_inter F x hfin
  rw [incidenceCount_def, incidenceCount_def] at hinc
  have hloop := G.ncard_loopSet_deleteEdges_add_ncard_inter F hfin
  rw [(G.deleteEdges F).degree_eq_ncard_add_ncard hfin_del, G.degree_eq_ncard_add_ncard hfin]
  omega

/-- For any orientation of a finite-edge multigraph, `o.indegree v + o.outdegree v = G.degree v`. -/
theorem Orientation.indegree_add_outdegree_eq_degree [Fintype E(G)] (o : G.Orientation)
    (v : V(G)) :
    o.indegree v + o.outdegree v = G.degree v := by
  classical
  rw [o.indegree_def, o.outdegree_def, ← Finset.card_union_add_card_inter]
  have hunion :
      (Finset.univ.filter (fun e : E(G) ↦ o.head e = v)) ∪
        (Finset.univ.filter (fun e : E(G) ↦ o.tail e = v)) = G.incidentEdges {v} := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_incidentEdges, Finset.mem_singleton, exists_eq_left]
    refine ⟨?_, fun hinc ↦ ?_⟩
    · rintro (rfl | rfl); exacts [o.head_inc e, o.tail_inc e]
    · rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
      exacts [.inr (Subtype.ext h.symm), .inl (Subtype.ext h.symm)]
  have hinter :
      (Finset.univ.filter (fun e : E(G) ↦ o.head e = v)) ∩
        (Finset.univ.filter (fun e : E(G) ↦ o.tail e = v)) = G.internalEdges {v} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_internalEdges, Finset.mem_singleton, exists_eq_left]
    refine ⟨fun ⟨hh, ht⟩ ↦ by have hl := o.isLink e; rwa [ht, hh] at hl, fun hlink ↦ ?_⟩
    exact ⟨(o.head_inc e).eq_or_eq_of_isLink hlink |>.elim Subtype.ext Subtype.ext,
      (o.tail_inc e).eq_or_eq_of_isLink hlink |>.elim Subtype.ext Subtype.ext⟩
  rw [hunion, hinter, G.card_incidentEdges_singleton v, G.card_internalEdges_singleton v,
    G.degree_eq_incidenceCount_add_ncard_loopSet (G.finite_incidenceSet v.val)]

end Degree

/-! ### Subset Degree--Cut Formula, Euler's Handshaking Theorem, and Cut-Parity Law -/

section Handshaking

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Summing outdegrees over a vertex subset `S` counts oriented edges whose tail lies in `S`. -/
theorem Orientation.sum_outdegree_eq_card_filter [Fintype E(G)] [DecidableEq V(G)]
    (o : G.Orientation) (S : Finset V(G)) :
    ∑ v ∈ S, o.outdegree v = Finset.card (Finset.univ.filter fun e ↦ o.tail e ∈ S) := by
  simpa only [o.indegree_reverse, o.reverse_head] using o.reverse.sum_indegree_eq_card_filter S

/-- The number of internal edges in `S.subtype (· ∈ V(G))` equals the edge count of `G.induce S`. -/
theorem card_internalEdges_subtype_eq_ncard_induce [Fintype E(G)]
    [DecidablePred (· ∈ V(G))] (S : Finset α) :
    (G.internalEdges (S.subtype (· ∈ V(G)))).card = E(G.induce (S : Set α)).ncard := by
  rw [← Set.ncard_coe_finset]
  calc
    (↑(G.internalEdges (S.subtype (· ∈ V(G)))) : Set E(G)).ncard =
        {e : E(G) | e.val ∈ E(G.induce (S : Set α))}.ncard := by
      refine congrArg Set.ncard ?_; ext e
      simp only [Finset.mem_coe, mem_internalEdges, Finset.mem_subtype, Set.mem_ofPred_eq,
        edgeSet_induce, Subtype.exists]
      exact ⟨fun ⟨x, _, hxS, y, _, hyS, hxy⟩ ↦ ⟨x, y, hxy, hxS, hyS⟩,
        fun ⟨x, y, hxy, hxS, hyS⟩ ↦ ⟨x, hxy.left_mem, hxS, y, hxy.right_mem, hyS, hxy⟩⟩
    _ = (E(G.induce (S : Set α)) ∩ E(G)).ncard :=
      Set.ncard_subtype (· ∈ E(G)) E(G.induce (S : Set α))
    _ = E(G.induce (S : Set α)).ncard :=
      congrArg Set.ncard (inter_eq_left.mpr fun _ ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem)

private theorem card_cut_filter_eq_ncard_edgeCut [Fintype E(G)] [DecidableEq V(G)]
    [DecidablePred (· ∈ V(G))] (o : G.Orientation) (S : Finset α) :
    ((Finset.univ.filter fun e : E(G) ↦
        (o.head e ∈ S.subtype (· ∈ V(G)) ∧ o.tail e ∉ S.subtype (· ∈ V(G))) ∨
          (o.tail e ∈ S.subtype (· ∈ V(G)) ∧ o.head e ∉ S.subtype (· ∈ V(G))))).card =
      (G.edgeCut (S : Set α)).ncard := by
  rw [← Set.ncard_coe_finset]
  calc
    (↑(Finset.univ.filter fun e : E(G) ↦
        (o.head e ∈ S.subtype (· ∈ V(G)) ∧ o.tail e ∉ S.subtype (· ∈ V(G))) ∨
          (o.tail e ∈ S.subtype (· ∈ V(G)) ∧ o.head e ∉ S.subtype (· ∈ V(G)))) : Set E(G)).ncard =
        {e : E(G) | e.val ∈ G.edgeCut (S : Set α)}.ncard := by
      refine congrArg Set.ncard ?_; ext e
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_subtype, Set.mem_ofPred_eq, (o.isLink e).mem_edgeCut_iff]
      exact or_comm
    _ = (G.edgeCut (S : Set α) ∩ E(G)).ncard :=
      Set.ncard_subtype (· ∈ E(G)) (G.edgeCut (S : Set α))
    _ = (G.edgeCut (S : Set α)).ncard := by rw [inter_eq_left.mpr G.edgeCut_subset_edgeSet]

/-- **Subset Degree--Cut Identity (`Finset` form)**: for `[Finite E(G)]` and `(S : Set α) ⊆ V(G)`,
`∑ x ∈ S, G.degree x = 2 * E(G.induce (S : Set α)).ncard + (G.edgeCut (S : Set α)).ncard`. -/
theorem sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut [Finite E(G)] {S : Finset α}
    (hS : (S : Set α) ⊆ V(G)) :
    ∑ x ∈ S, G.degree x =
      2 * E(G.induce (S : Set α)).ncard + (G.edgeCut (S : Set α)).ncard := by
  classical
  cases nonempty_fintype E(G)
  let S' : Finset V(G) := S.subtype (· ∈ V(G))
  have hsum : ∑ x ∈ S, G.degree x = ∑ v ∈ S', G.degree v.val := by
    rw [Finset.sum_subtype_of_mem G.degree (fun x hx ↦ hS hx)]
  let o := Orientation.ofEdgeEnds G
  have hdeg : ∀ v ∈ S', G.degree v.val = o.indegree v + o.outdegree v :=
    fun v _ ↦ (o.indegree_add_outdegree_eq_degree v).symm
  rw [hsum, Finset.sum_congr rfl hdeg, Finset.sum_add_distrib,
    o.sum_indegree_eq_card_filter S', o.sum_outdegree_eq_card_filter S',
    ← Finset.card_union_add_card_inter]
  let Hset : Finset E(G) := Finset.univ.filter fun e ↦ o.head e ∈ S'
  let Tset : Finset E(G) := Finset.univ.filter fun e ↦ o.tail e ∈ S'
  let Iset : Finset E(G) := Hset ∩ Tset
  let Cset : Finset E(G) := Finset.univ.filter fun e : E(G) ↦
    (o.head e ∈ S' ∧ o.tail e ∉ S') ∨ (o.tail e ∈ S' ∧ o.head e ∉ S')
  have hI : Iset = G.internalEdges S' := by
    ext e
    simp only [Iset, Hset, Tset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_internalEdges]
    refine ⟨fun ⟨hh, ht⟩ ↦ ⟨o.tail e, ht, o.head e, hh, o.isLink e⟩, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    rcases (o.isLink e).eq_and_eq_or_eq_and_eq hxy with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
    exacts [⟨Subtype.ext hhy ▸ hy, Subtype.ext htx ▸ hx⟩,
      ⟨Subtype.ext hhx ▸ hx, Subtype.ext hty ▸ hy⟩]
  have hU : Hset ∪ Tset = Iset ∪ Cset := by
    ext e
    simp only [Iset, Cset, Hset, Tset, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint Iset Cset := by
    rw [Finset.disjoint_left]
    intro e heI heC
    simp only [Iset, Cset, Hset, Tset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at heI heC
    tauto
  have hcardU : (Hset ∪ Tset).card = Iset.card + Cset.card := by
    rw [hU, Finset.card_union_of_disjoint hdisj]
  change (Hset ∪ Tset).card + Iset.card = _
  rw [hcardU, hI, G.card_internalEdges_subtype_eq_ncard_induce S,
    card_cut_filter_eq_ncard_edgeCut o S]
  omega

/-- **Subset Degree--Cut Identity (`Set.Finite` form)**: for `[Finite E(G)]` and finite `S ⊆ V(G)`,
`∑ x ∈ hS.toFinset, G.degree x = 2 * E(G.induce S).ncard + (G.edgeCut S).ncard`. -/
theorem sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut [Finite E(G)] {S : Set α}
    (hSV : S ⊆ V(G)) (hS : S.Finite) :
    ∑ x ∈ hS.toFinset, G.degree x = 2 * E(G.induce S).ncard + (G.edgeCut S).ncard := by
  have hcoe : (hS.toFinset : Set α) = S := Set.Finite.coe_toFinset hS
  have hSV' : (hS.toFinset : Set α) ⊆ V(G) := by rw [hcoe]; exact hSV
  have h := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSV'
  rwa [hcoe] at h

private theorem edgeCut_inter_vertexSet (G : Graph α β) (S : Set α) :
    G.edgeCut (S ∩ V(G)) = G.edgeCut S := by
  ext e
  simp only [mem_edgeCut_iff]
  refine ⟨fun ⟨u, v, huv, ⟨huS, _⟩, hv⟩ ↦ ⟨u, v, huv, huS, fun hvS ↦ hv ⟨hvS, huv.right_mem⟩⟩,
    fun ⟨u, v, huv, huS, hvS⟩ ↦ ⟨u, v, huv, ⟨huS, huv.left_mem⟩, fun ⟨hv, _⟩ ↦ hvS hv⟩⟩

/-- Ambient `Finset` degree--cut identity (vertices outside `V(G)` contribute `0`). -/
theorem sum_degree_eq_two_mul_ncard_induce_inter_add_ncard_edgeCut [Finite E(G)] (S : Finset α) :
    ∑ x ∈ S, G.degree x =
      2 * E(G.induce ((S : Set α) ∩ V(G))).ncard + (G.edgeCut (S : Set α)).ncard := by
  classical
  let S₀ : Finset α := S.filter (· ∈ V(G))
  have hsum : ∑ x ∈ S, G.degree x = ∑ x ∈ S₀, G.degree x :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun x hxS hxS₀ ↦
      G.degree_eq_zero_of_notMem ((not_and.mp (Finset.mem_filter.not.mp hxS₀)) hxS)).symm
  have hcoe : (S₀ : Set α) = (S : Set α) ∩ V(G) := by ext x; simp [S₀]
  have hS₀ : (S₀ : Set α) ⊆ V(G) := hcoe ▸ inter_subset_right
  rw [hsum, G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hS₀, hcoe,
    G.edgeCut_inter_vertexSet]

/-- The edge cut of the empty vertex subset is empty. -/
@[simp] theorem edgeCut_empty (G : Graph α β) : G.edgeCut ∅ = ∅ := by ext; simp [mem_edgeCut_iff]

/-- The edge cut of the full vertex set `V(G)` is empty. -/
@[simp] theorem edgeCut_vertexSet (G : Graph α β) : G.edgeCut V(G) = ∅ := by
  rw [← G.edgeCut_vertexSet_diff, sdiff_self, G.edgeCut_empty]

/-- **Euler's Handshaking Theorem (`Set.Finite` form)**: `∑ x ∈ V(G), G.degree x = 2 * |E(G)|`. -/
theorem sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet [Finite V(G)] [Finite E(G)] :
    ∑ x ∈ (toFinite V(G)).toFinset, G.degree x = 2 * E(G).ncard := by
  rw [G.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut Subset.rfl
    (toFinite V(G)), G.induce_vertexSet, G.edgeCut_vertexSet, ncard_empty, add_zero]

/-- **Euler's Handshaking Theorem (`Set.ncard` form)**: `∑ x : V(G), G.degree x = 2 * |E(G)|`. -/
theorem sum_degree_eq_two_mul_ncard_edgeSet [Fintype V(G)] [Finite E(G)] :
    ∑ x : V(G), G.degree x = 2 * E(G).ncard := by
  classical
  rw [← G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet]
  refine Finset.sum_bij (fun (x : V(G)) _ ↦ x.val) (fun x _ ↦ by simp [x.property])
    (fun _ _ _ _ hxy ↦ Subtype.ext hxy)
    (fun x hx ↦ ⟨⟨x, by simpa using hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- **Euler's Handshaking Theorem (`Fintype` form)**: `∑ x : V(G), G.degree x = 2 * card E(G)`. -/
theorem sum_degree_eq_two_mul_card_edgeSet [Fintype V(G)] [Fintype E(G)] :
    ∑ x : V(G), G.degree x = 2 * Fintype.card E(G) := by
  rw [G.sum_degree_eq_two_mul_ncard_edgeSet, Set.fintypeCard_eq_ncard]

private theorem sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) % 2 = (s.filter (fun x ↦ Odd (f x))).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.add_mod, ih, Nat.odd_iff.mp hodd]
      omega
    · rw [Nat.add_mod, ih, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd), zero_add, Nat.mod_mod]

/-- **Odd-Degree Cut-Parity Law (`Finset` form)**: for `[Finite E(G)]` and `(S : Set α) ⊆ V(G)`,
the count of odd-degree vertices in `S` is congruent modulo `2` to `(G.edgeCut S).ncard`. -/
theorem card_filter_odd_degree_modEq_ncard_edgeCut [Finite E(G)] {S : Finset α}
    (hS : (S : Set α) ⊆ V(G)) :
    (S.filter (fun x ↦ Odd (G.degree x))).card ≡ (G.edgeCut (S : Set α)).ncard [MOD 2] := by
  have hmod : (∑ x ∈ S, G.degree x) ≡ (G.edgeCut (S : Set α)).ncard [MOD 2] := by
    rw [G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hS, Nat.ModEq, Nat.mul_add_mod]
  exact (Nat.ModEq.symm (sum_mod_two_eq_card_filter_odd S G.degree)).trans hmod

/-- **Odd-Degree Cut-Parity Law (`Set.Finite` form)**: for `[Finite E(G)]` and finite `S ⊆ V(G)`,
`{x ∈ S | Odd (G.degree x)}.ncard ≡ (G.edgeCut S).ncard [MOD 2]`. -/
theorem ncard_odd_degree_modEq_ncard_edgeCut [Finite E(G)] {S : Set α}
    (hSV : S ⊆ V(G)) (hS : S.Finite) :
    {x ∈ S | Odd (G.degree x)}.ncard ≡ (G.edgeCut S).ncard [MOD 2] := by
  classical
  have hcoe : (hS.toFinset : Set α) = S := Set.Finite.coe_toFinset hS
  have hSV' : (hS.toFinset : Set α) ⊆ V(G) := by rw [hcoe]; exact hSV
  have hmod := G.card_filter_odd_degree_modEq_ncard_edgeCut hSV'
  rw [hcoe] at hmod
  have hset : ((hS.toFinset.filter (fun x ↦ Odd (G.degree x)) : Finset α) : Set α) =
      {x ∈ S | Odd (G.degree x)} :=
    Set.ext fun _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rwa [← Set.ncard_coe_finset, hset] at hmod

/-- **Odd-Degree Cut-Parity Law (Ambient `Set` form)**: on a finite multigraph `G`,
`{x ∈ S ∩ V(G) | Odd (G.degree x)}.ncard ≡ (G.edgeCut S).ncard [MOD 2]` for every `S : Set α`. -/
theorem ncard_inter_vertexSet_odd_degree_modEq_ncard_edgeCut [Finite V(G)] [Finite E(G)]
    (S : Set α) :
    {x ∈ S ∩ V(G) | Odd (G.degree x)}.ncard ≡ (G.edgeCut S).ncard [MOD 2] := by
  rw [← G.edgeCut_inter_vertexSet S]
  exact G.ncard_odd_degree_modEq_ncard_edgeCut inter_subset_right
    ((Set.toFinite V(G)).subset inter_subset_right)

/-- **Even Number of Odd-Degree Vertices (`Set.ncard` form)**: on a finite multigraph `G`,
`{x ∈ V(G) | Odd (G.degree x)}.ncard` is even. -/
theorem even_ncard_odd_degree [Finite V(G)] [Finite E(G)] :
    Even {x ∈ V(G) | Odd (G.degree x)}.ncard := by
  have hmod := G.ncard_odd_degree_modEq_ncard_edgeCut Subset.rfl (Set.toFinite V(G))
  rw [G.edgeCut_vertexSet, ncard_empty] at hmod
  exact Nat.even_iff.mpr hmod

/-- **Even Number of Odd-Degree Vertices (`Finset` form)**: for `[Fintype V(G)] [Finite E(G)]`,
the number of odd-degree actual vertices of `G` is even. -/
theorem even_card_odd_degree [Fintype V(G)] [Finite E(G)] :
    Even (Finset.univ.filter fun x : V(G) ↦ Odd (G.degree x.val)).card := by
  classical
  have hsum := G.sum_degree_eq_two_mul_ncard_edgeSet
  have hmod := sum_mod_two_eq_card_filter_odd (Finset.univ : Finset V(G))
    (fun x : V(G) ↦ G.degree x.val)
  rw [hsum, Nat.mul_mod_right] at hmod
  exact Nat.even_iff.mpr hmod.symm

end Handshaking

/-! ### Walk--EdgeCut Parity and Cycle--Cut Orthogonality -/

section WalkEdgeCutParity

variable {α : Type u} {β : Type v} {G : Graph α β} {x y u : α}

/-- Along any walk `q : G.Walk x y` and vertex subset `S : Set α`, the number of traversed steps
belonging to the edge cut `G.edgeCut S` is even if and only if `x` and `y` lie on the same side of
`S`. -/
theorem Walk.even_countP_edges_mem_edgeCut_iff (q : G.Walk x y) (S : Set α)
    [DecidablePred (· ∈ G.edgeCut S)] :
    Even (q.edges.countP (· ∈ G.edgeCut S)) ↔ (x ∈ S ↔ y ∈ S) := by
  induction q with
  | nil => simp
  | @cons x z y e h p ih =>
    have hcut := h.mem_edgeCut_iff (S := S)
    rw [Walk.edges_cons, List.countP_cons]
    by_cases he : e ∈ G.edgeCut S
    · simp only [he, decide_true, ↓reduceIte, Nat.even_add_one, ih]
      tauto
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      tauto

/-- For any walk `p` in `G` and vertex subset `S : Set α`, the intersection
`{e | e ∈ p.edges} ∩ G.edgeCut S` is finite. -/
theorem Walk.finite_setOf_mem_edges_inter_edgeCut (p : G.Walk x y) (S : Set α) :
    ({e | e ∈ p.edges} ∩ G.edgeCut S).Finite := by
  classical
  exact p.edges.toFinset.finite_toSet.subset fun _ he ↦ List.mem_toFinset.mpr he.1

/-- Along any trail `q : G.Walk x y`, the cardinality of `{e | e ∈ q.edges} ∩ G.edgeCut S` is even
if and only if `x ∈ S ↔ y ∈ S`. -/
theorem Walk.IsTrail.even_ncard_setOf_mem_edges_inter_edgeCut_iff {q : G.Walk x y}
    (hq : q.IsTrail) (S : Set α) :
    Even ({e | e ∈ q.edges} ∩ G.edgeCut S).ncard ↔ (x ∈ S ↔ y ∈ S) := by
  classical
  have hnodup : (q.edges.filter (· ∈ G.edgeCut S)).Nodup :=
    ((Walk.isTrail_def q).mp hq).filter _
  have hset : ({e | e ∈ q.edges} ∩ G.edgeCut S) =
      ((q.edges.filter (· ∈ G.edgeCut S)).toFinset : Set β) := by
    ext e; simp
  rw [hset, ncard_coe_finset, List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter]
  exact q.even_countP_edges_mem_edgeCut_iff S

/-- **Cycle--Cut Orthogonality (Closed Trails)**: every closed trail `p` in `G` intersects every
edge cut `G.edgeCut S` in an even number of edges. -/
theorem Walk.IsTrail.even_ncard_setOf_mem_edges_inter_edgeCut {p : G.Walk u u} (hp : p.IsTrail)
    (S : Set α) : Even ({e | e ∈ p.edges} ∩ G.edgeCut S).ncard :=
  (hp.even_ncard_setOf_mem_edges_inter_edgeCut_iff S).mpr Iff.rfl

/-- No closed trail in `G` can meet an edge cut `G.edgeCut S` in a single edge. -/
theorem Walk.IsTrail.ncard_setOf_mem_edges_inter_edgeCut_ne_one {p : G.Walk u u} (hp : p.IsTrail)
    (S : Set α) : ({e | e ∈ p.edges} ∩ G.edgeCut S).ncard ≠ 1 := by
  intro h1
  obtain ⟨k, hk⟩ := hp.even_ncard_setOf_mem_edges_inter_edgeCut S
  omega

/-- **Cycle--Cut Orthogonality (Cycles)**: every cycle `p` in `G` intersects every edge cut
`G.edgeCut S` in an even number of edges. -/
theorem Walk.IsCycle.even_ncard_setOf_mem_edges_inter_edgeCut {p : G.Walk u u} (hp : p.IsCycle)
    (S : Set α) : Even ({e | e ∈ p.edges} ∩ G.edgeCut S).ncard :=
  hp.isTrail.even_ncard_setOf_mem_edges_inter_edgeCut S

/-- No cycle edge set and edge cut of `G` can intersect in a singleton. -/
theorem Walk.IsCycle.ncard_setOf_mem_edges_inter_edgeCut_ne_one {p : G.Walk u u} (hp : p.IsCycle)
    (S : Set α) : ({e | e ∈ p.edges} ∩ G.edgeCut S).ncard ≠ 1 :=
  hp.isTrail.ncard_setOf_mem_edges_inter_edgeCut_ne_one S

end WalkEdgeCutParity

/-! ### Boundary Cases and Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the single-loop bouquet at `0 : Fin 2` has
`incidenceCount = 1` and `degree = 2 = 2 * |E(G)|`. -/
theorem exists_bouquet_incidenceCount_eq_one_and_degree_eq_two :
    ∃ G : Graph (Fin 2) (Fin 1),
      G.incidenceCount 0 = 1 ∧ G.degree 0 = 2 ∧
        ∑ x ∈ ({0} : Finset (Fin 2)), G.degree x = 2 * E(G).ncard := by
  refine ⟨Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 1)), ?_, ?_, ?_⟩
  · rw [incidenceCount_bouquet, ncard_singleton]
  · rw [degree_bouquet 0 (finite_singleton 0), ncard_singleton]
  · rw [Finset.sum_singleton, degree_bouquet 0 (finite_singleton 0), edgeSet_banana]

/-- Positive non-vacuity witness on `ℕ`: the infinite bouquet at `0 : ℕ` with edge set `Set.univ`
has infinite incidence set and extended degree `⊤ : ℕ∞`. -/
theorem eDegree_bouquet_univ_eq_top :
    (Graph.bouquet (0 : ℕ) (Set.univ : Set ℕ)).eDegree 0 = ⊤ :=
  eDegree_eq_top_of_infinite ((incidenceSet_bouquet 0 Set.univ).symm ▸ Set.infinite_univ)

/-- Non-vacuity witness on `Fin 2`: `Graph.banana 0 1 (Set.univ : Set (Fin 3))` has odd degree `3`
at both vertices, edge cut of size `3` along `{0}`, and degree sum `6 = 2 * 3`. -/
theorem banana_fin_two_three_degree_and_cut :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    G.degree 0 = 3 ∧ G.degree 1 = 3 ∧ Odd (G.degree 0) ∧
      (G.edgeCut {0}).ncard = 3 ∧ ∑ x ∈ ({0, 1} : Finset (Fin 2)), G.degree x = 6 := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hcard : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  have hdeg0 : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).degree 0 = 3 := by
    rw [degree_banana_left h01 Set.finite_univ, hcard]
  have hdeg1 : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).degree 1 = 3 := by
    rw [degree_banana_right h01 Set.finite_univ, hcard]
  refine ⟨hdeg0, hdeg1, by rw [hdeg0]; decide, ?_, ?_⟩
  · rw [edgeCut_banana_singleton h01, hcard]
  · rw [Finset.sum_pair h01, hdeg0, hdeg1]

end Witnesses

end Graph

