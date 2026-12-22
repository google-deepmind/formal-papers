module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases

/-!
# Undirected Graphs with Loops Allowed, Homomorphisms, Bipartiteness, and MNP

Develops undirected simple graphs with self-loops allowed (`PaperLib.LoopGraph V`), canonical
bridges to `_root_.SimpleGraph V` and Mathlib's multigraph `Graph V (Sym2 V)`, graph homomorphisms
(`PaperLib.LoopGraph.Hom`), bipartiteness (`PaperLib.LoopGraph.IsBipartite`) and walk-length
parity, walks and connectedness, the monochromatic neighborhood property
(`PaperLib.LoopGraph.HasMonochromaticNeighborhood`) with its forbidden-subgraph characterizations
($C_4$, $K_3$ with one loop, $K_2$ with two loops), bitstring encoding
(`PaperLib.LoopGraph.FinGraph`, `PaperLib.LoopGraph.encodeFinGraph`), and concrete witnesses.

## Main definitions

- `PaperLib.LoopGraph`, `PaperLib.SimpleGraph.toLoopGraph`, `PaperLib.LoopGraph.toSimpleGraph`,
  `PaperLib.LoopGraph.toGraph`: loops-allowed undirected graphs and bridges to `SimpleGraph` and
  `Graph`.
- `PaperLib.LoopGraph.neighborSet`, `PaperLib.LoopGraph.HasLoopAt`,
  `PaperLib.LoopGraph.IsLoopless`, `PaperLib.LoopGraph.HasEdge`: neighborhoods, self-loops,
  looplessness, and edge nonemptiness.
- `PaperLib.LoopGraph.Hom`, `PaperLib.LoopGraph.Hom.id`, `PaperLib.LoopGraph.Hom.comp`,
  `PaperLib.SimpleGraph.toLoopHom`: graph homomorphisms.
- `PaperLib.LoopGraph.Walk`, `PaperLib.LoopGraph.Walk.append`, `PaperLib.LoopGraph.Walk.reverse`,
  `PaperLib.LoopGraph.Walk.map`, `PaperLib.LoopGraph.Walk.snd`,
  `PaperLib.LoopGraph.Walk.penultimate`, `PaperLib.LoopGraph.Reachable`,
  `PaperLib.LoopGraph.Connected`: walks, reversal, homomorphism image, and connectedness.
- `PaperLib.LoopGraph.IsBipartite`, `PaperLib.LoopGraph.HasMonochromaticNeighborhood`,
  `PaperLib.LoopGraph.HasC4Subgraph`, `PaperLib.LoopGraph.HasK3LoopSubgraph`,
  `PaperLib.LoopGraph.HasK2TwoLoopsSubgraph`, `PaperLib.LoopGraph.FinGraph`,
  `PaperLib.LoopGraph.encodeFinGraph`, `PaperLib.LoopGraph.k2TwoLoops`,
  `PaperLib.LoopGraph.k2OneLoop`, `PaperLib.LoopGraph.cycleFour`,
  `PaperLib.LoopGraph.completeThree`.

## Main results

- `PaperLib.LoopGraph.isBipartite_iff_forall_closed_even`,
  `PaperLib.LoopGraph.Connected.exists_even_walk_iff`: bipartiteness, König walk-parity
  characterization, and existence of even walks in connected graphs.
- `PaperLib.LoopGraph.hasMonochromaticNeighborhood_iff_not_forbidden`,
  `PaperLib.LoopGraph.IsLoopless.hasMonochromaticNeighborhood_iff_not_c4`: MNP and forbidden
  subgraphs.
- `PaperLib.LoopGraph.encodeFinGraph_injective`: injectivity of finite graph encoding.

## References

- J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae **71** (1983), 551–565,
  doi:10.1007/bf02095993.
- I. Kapovich and A. Myasnikov, *Stallings Foldings and Subgroups of Free Groups*, Journal of
  Algebra **248** (2002), 608–668, doi:10.1006/jabr.2001.9033.
- J.-P. Serre, *Trees*, Springer, 1980, doi:10.1007/978-3-642-61856-7.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007, doi:10.1007/978-1-84628-970-5.
* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- An undirected graph on vertex type `V` with self-loops allowed (`Adj u u` permitted) and
at most one edge per unordered pair `{u, v}`. -/
abbrev LoopGraph (V : Type*) := PaperLib.SimpleGraph.LoopedGraph V

namespace LoopGraph

section Basic

variable {V : Type*}

/-- Constructor for `LoopGraph V` from a symmetric set of adjacent vertex pairs. -/
abbrev mk (edgePairs : Set (V × V))
    (symm : Std.Symm (fun u v ↦ (u, v) ∈ edgePairs)) : LoopGraph V :=
  SimpleGraph.LoopedGraph.mk edgePairs symm

/-- The symmetric set of adjacent ordered vertex pairs; `(v, v) ∈ edgePairs` is a self-loop. -/
abbrev edgePairs (H : LoopGraph V) : Set (V × V) :=
  SimpleGraph.LoopedGraph.edgePairs H

/-- Symmetry of adjacency. -/
theorem symm (self : LoopGraph V) : Std.Symm (fun u v ↦ (u, v) ∈ self.edgePairs) :=
  SimpleGraph.LoopedGraph.symm self

/-- Extensionality for `LoopGraph` via `edgePairs` equality. -/
theorem ext {x y : LoopGraph V} (h : x.edgePairs = y.edgePairs) : x = y :=
  SimpleGraph.LoopedGraph.ext fun u v => Set.ext_iff.mp h (u, v)

/-- Extensionality characterization for `LoopGraph` via `edgePairs` equality. -/
theorem ext_iff {x y : LoopGraph V} : x = y ↔ x.edgePairs = y.edgePairs :=
  ⟨fun h => h ▸ rfl, ext⟩

variable (H : LoopGraph V)

/-- Adjacency predicate on `V`: `H.Adj u v` holds iff `(u, v) ∈ H.edgePairs`. -/
abbrev Adj (u v : V) : Prop := SimpleGraph.LoopedGraph.Adj H u v

theorem adj_def (u v : V) : H.Adj u v = ((u, v) ∈ H.edgePairs) := rfl

@[simp]
theorem adj_mk (E : Set (V × V)) (hsym : Std.Symm (fun u v ↦ (u, v) ∈ E)) (u v : V) :
    (LoopGraph.mk E hsym).Adj u v ↔ (u, v) ∈ E := Iff.rfl

/-- Adjacency symmetry as a dot-notation lemma. -/
theorem adj_symm {u v : V} (h : H.Adj u v) : H.Adj v u :=
  SimpleGraph.LoopedGraph.adj_symm H h

/-- Adjacency commutativity characterization. -/
theorem adj_comm (u v : V) : H.Adj u v ↔ H.Adj v u :=
  SimpleGraph.LoopedGraph.adj_comm H u v

/-- The neighborhood `N_H(a) = {b | H.Adj a b}` of a vertex `a` in `H`. -/
@[expose] def neighborSet (a : V) : Set V := {b | H.Adj a b}

theorem neighborSet_def (a : V) : H.neighborSet a = {b | H.Adj a b} := rfl

@[simp, grind =]
theorem mem_neighborSet {a b : V} : b ∈ H.neighborSet a ↔ H.Adj a b := Iff.rfl

/-- `H` has a self-loop at `a` iff `H.Adj a a`. -/
@[expose] def HasLoopAt (a : V) : Prop := H.Adj a a

theorem hasLoopAt_def (a : V) : H.HasLoopAt a = H.Adj a a := rfl

@[simp, grind =]
theorem hasLoopAt_iff (a : V) : H.HasLoopAt a ↔ H.Adj a a := Iff.rfl

theorem self_mem_neighborSet_iff (a : V) : a ∈ H.neighborSet a ↔ H.HasLoopAt a := Iff.rfl

/-- `H` is loopless if no vertex is adjacent to itself. -/
@[expose] def IsLoopless : Prop := ∀ a : V, ¬H.Adj a a

theorem isLoopless_def : H.IsLoopless = (∀ a : V, ¬H.Adj a a) := rfl

theorem isLoopless_iff : H.IsLoopless ↔ ∀ a : V, ¬H.Adj a a := Iff.rfl

/-- A `LoopGraph` has at least one edge if `∃ u v, H.Adj u v`. -/
@[expose] def HasEdge : Prop := ∃ u v : V, H.Adj u v

theorem hasEdge_def : H.HasEdge = (∃ u v : V, H.Adj u v) := rfl

theorem hasEdge_iff : H.HasEdge ↔ ∃ u v : V, H.Adj u v := Iff.rfl

/-- Conversion from a loopless `LoopGraph V` to a `SimpleGraph V`. -/
@[expose] def toSimpleGraph (hl : H.IsLoopless) : _root_.SimpleGraph V where
  Adj := H.Adj
  symm := H.symm
  loopless := ⟨hl⟩

@[simp, grind =]
theorem toSimpleGraph_adj (hl : H.IsLoopless) (u v : V) :
    (H.toSimpleGraph hl).Adj u v ↔ H.Adj u v := Iff.rfl

/-- Canonical embedding of `LoopGraph V` into Mathlib's multigraph `Graph V (Sym2 V)`. -/
@[expose] def toGraph : Graph V (Sym2 V) where
  vertexSet := Set.univ
  IsLink e x y := H.Adj x y ∧ s(x, y) = e
  isLink_symm _ _ := ⟨fun x y ⟨h, he⟩ ↦ ⟨H.adj_symm h, by rw [Sym2.eq_swap]; exact he⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    have hsy : s(_, _) = s(_, _) := h1.2.trans h2.2.symm
    rcases Sym2.eq_iff.mp hsy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem toGraph_isLink (e : Sym2 V) (x y : V) :
    H.toGraph.IsLink e x y ↔ H.Adj x y ∧ s(x, y) = e := Iff.rfl

@[simp, grind =]
theorem toGraph_adj_iff (x y : V) : H.toGraph.Adj x y ↔ H.Adj x y :=
  ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨s(x, y), h, rfl⟩⟩

@[simp, grind =]
theorem toGraph_isLoopAt_iff (x : V) : H.toGraph.IsLoopAt s(x, x) x ↔ H.Adj x x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

end Basic

end LoopGraph

namespace SimpleGraph

/-- Embed any `SimpleGraph V` canonically as a loopless `LoopGraph V`. -/
@[expose] def toLoopGraph {V : Type*} (G : _root_.SimpleGraph V) : LoopGraph V :=
  PaperLib.SimpleGraph.toLoopedGraph G

@[simp, grind =]
theorem toLoopGraph_adj {V : Type*} (G : _root_.SimpleGraph V) (u v : V) :
    (toLoopGraph G).Adj u v ↔ G.Adj u v :=
  PaperLib.SimpleGraph.toLoopedGraph_adj G u v

theorem toLoopGraph_isLoopless {V : Type*} (G : _root_.SimpleGraph V) :
    (toLoopGraph G).IsLoopless :=
  fun _ h ↦ G.irrefl ((toLoopGraph_adj G _ _).mp h)

theorem toLoopGraph_hasEdge_iff {V : Type*} (G : _root_.SimpleGraph V) :
    (toLoopGraph G).HasEdge ↔ ∃ u v : V, G.Adj u v := by
  simp [LoopGraph.HasEdge]

end SimpleGraph

namespace LoopGraph

section Hom

/-- A graph homomorphism `G →ₗg H` between loops-allowed graphs preserves adjacency. -/
structure Hom {V W : Type*} (G : LoopGraph V) (H : LoopGraph W) where
  /-- Underlying vertex map. -/
  toFun : V → W
  /-- Adjacency preservation property. -/
  map_rel' : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (toFun u) (toFun v)

/-- Scoped notation for homomorphisms between loops-allowed graphs. -/
scoped infixr:25 " →ₗg " => LoopGraph.Hom

/-- Coercion to functions via `DFunLike`. -/
instance instFunLikeHom {V W : Type*} (G : LoopGraph V) (H : LoopGraph W) :
    FunLike (G →ₗg H) V W where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem Hom.ext {V W : Type*} {G : LoopGraph V} {H : LoopGraph W} {f g : G →ₗg H}
    (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

/-- Homomorphisms map adjacent vertices to adjacent vertices. -/
theorem Hom.map_adj {V W : Type*} {G : LoopGraph V} {H : LoopGraph W} (f : G →ₗg H)
    {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) := f.map_rel' h

@[simp]
theorem Hom.coe_mk {V W : Type*} {G : LoopGraph V} {H : LoopGraph W} (f : V → W)
    (hf : ∀ ⦃u v⦄, G.Adj u v → H.Adj (f u) (f v)) :
    ⇑(⟨f, hf⟩ : G →ₗg H) = f := rfl

/-- The identity homomorphism on `G`. -/
@[expose] def Hom.id {V : Type*} (G : LoopGraph V) : G →ₗg G := ⟨_root_.id, fun _ _ h ↦ h⟩

@[simp]
theorem Hom.id_apply {V : Type*} (G : LoopGraph V) (v : V) : Hom.id G v = v := rfl

/-- Composition of loop-graph homomorphisms. -/
@[expose] def Hom.comp {U V W : Type*} {G : LoopGraph U} {H : LoopGraph V} {K : LoopGraph W}
    (g : H →ₗg K) (f : G →ₗg H) : G →ₗg K :=
  ⟨fun u ↦ g (f u), fun _ _ h ↦ g.map_adj (f.map_adj h)⟩

@[simp]
theorem Hom.comp_apply {U V W : Type*} {G : LoopGraph U} {H : LoopGraph V} {K : LoopGraph W}
    (g : H →ₗg K) (f : G →ₗg H) (u : U) : (g.comp f) u = g (f u) := rfl

/-- Convert a `SimpleGraph.Hom` into a `LoopGraph.Hom`. -/
@[expose] def Hom.ofSimple {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (f : G →g H) : SimpleGraph.toLoopGraph G →ₗg SimpleGraph.toLoopGraph H :=
  ⟨f, fun _ _ h ↦ (SimpleGraph.toLoopGraph_adj H _ _).mpr
    (f.map_adj ((SimpleGraph.toLoopGraph_adj G _ _).mp h))⟩

@[simp]
theorem Hom.ofSimple_apply {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (f : G →g H) (v : V) : Hom.ofSimple f v = f v := rfl

end Hom

end LoopGraph

namespace SimpleGraph

/-- Homomorphism from a simple graph `G` into a loops-allowed graph `H`. -/
abbrev toLoopHom {V W : Type*} (G : _root_.SimpleGraph V) (H : LoopGraph W) :=
  LoopGraph.Hom (toLoopGraph G) H

end SimpleGraph

namespace LoopGraph

section Walk

variable {V : Type*}

/-- A walk from `u` to `v` in `H : LoopGraph V`: a sequence of vertices linked by `H.Adj`. -/
inductive Walk (H : LoopGraph V) : V → V → Type _
  | nil {u : V} : Walk H u u
  | cons {u v w : V} (h : H.Adj u v) (p : Walk H v w) : Walk H u w

/-- The number of edge steps in a walk. -/
@[expose] def Walk.length {H : LoopGraph V} {u v : V} : H.Walk u v → ℕ
  | .nil => 0
  | .cons _ p => p.length + 1

@[simp, grind =] theorem Walk.length_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).length = 0 := rfl

@[simp, grind =] theorem Walk.length_cons {H : LoopGraph V} {u v w : V} (h : H.Adj u v)
    (p : H.Walk v w) : (Walk.cons h p).length = p.length + 1 := rfl

/-- Whether a walk is empty (`Walk.nil`). -/
@[expose] def Walk.Nil {H : LoopGraph V} {u v : V} : H.Walk u v → Prop
  | .nil => True
  | .cons _ _ => False

@[simp] theorem Walk.nil_nil {H : LoopGraph V} (u : V) : (Walk.nil : H.Walk u u).Nil := trivial

@[simp] theorem Walk.not_nil_cons {H : LoopGraph V} {u v w : V} (h : H.Adj u v)
    (p : H.Walk v w) : ¬(Walk.cons h p).Nil := id

/-- Equality with `Walk.nil` iff length is zero. -/
theorem Walk.length_eq_zero_iff {H : LoopGraph V} {u : V} :
    ∀ {p : H.Walk u u}, p.length = 0 ↔ p = .nil
  | .nil => by simp
  | .cons _ _ => by simp

/-- Concatenation of walks `p : u ↝ v` and `q : v ↝ w`. -/
@[expose] def Walk.append {H : LoopGraph V} {u v w : V} : H.Walk u v → H.Walk v w → H.Walk u w
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

@[simp, grind =] theorem Walk.nil_append {H : LoopGraph V} {u v : V} (q : H.Walk u v) :
    Walk.append .nil q = q := rfl

@[simp, grind =] theorem Walk.cons_append {H : LoopGraph V} {u x v w : V} (h : H.Adj u x)
    (p : H.Walk x v) (q : H.Walk v w) : (Walk.cons h p).append q = .cons h (p.append q) := rfl

@[simp, grind =] theorem Walk.append_nil {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v), p.append .nil = p
  | .nil => rfl
  | .cons h p => by rw [Walk.cons_append, Walk.append_nil p]

theorem Walk.append_assoc {H : LoopGraph V} {u v w z : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w) (r : H.Walk w z),
      (p.append q).append r = p.append (q.append r)
  | .nil, _, _ => rfl
  | .cons _ p, q, r => by simp [Walk.append_assoc p q r]

@[simp, grind =] theorem Walk.length_append {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w), (p.append q).length = p.length + q.length
  | .nil, _ => by simp
  | .cons _ p, q => by simp [Walk.length_append p q]; omega

/-- Appending one edge step at the right end of a walk. -/
@[expose] def Walk.concat {H : LoopGraph V} {u v w : V} (p : H.Walk u v) (h : H.Adj v w) :
    H.Walk u w :=
  p.append (.cons h .nil)

@[simp, grind =] theorem Walk.concat_nil {H : LoopGraph V} {v w : V} (h : H.Adj v w) :
    (Walk.nil : H.Walk v v).concat h = .cons h .nil := rfl

theorem Walk.concat_eq_append {H : LoopGraph V} {u v w : V} (p : H.Walk u v) (h : H.Adj v w) :
    p.concat h = p.append (.cons h .nil) := rfl

@[simp, grind =] theorem Walk.concat_cons {H : LoopGraph V} {u x v w : V} (h₁ : H.Adj u x)
    (p : H.Walk x v) (h₂ : H.Adj v w) : (Walk.cons h₁ p).concat h₂ = .cons h₁ (p.concat h₂) := rfl

@[simp, grind =] theorem Walk.length_concat {H : LoopGraph V} {u v w : V} (p : H.Walk u v)
    (h : H.Adj v w) : (p.concat h).length = p.length + 1 := by simp [Walk.concat_eq_append]

/-- Every non-nil walk decomposes from the right as `p.concat h`. -/
theorem Walk.exists_cons_eq_concat {H : LoopGraph V} {u x v : V} (h₁ : H.Adj u x) :
    ∀ (p : H.Walk x v), ∃ (y : V) (m : H.Walk u y) (h₂ : H.Adj y v),
      Walk.cons h₁ p = m.concat h₂
  | .nil => ⟨u, .nil, h₁, rfl⟩
  | .cons h₂ q => by
    obtain ⟨y, m, hlast, hm⟩ := Walk.exists_cons_eq_concat h₂ q
    exact ⟨y, .cons h₁ m, hlast, by rw [Walk.concat_cons, hm]⟩

/-- Walk reversal `W⁻¹`. -/
@[expose] def Walk.reverse {H : LoopGraph V} {u v : V} : H.Walk u v → H.Walk v u
  | .nil => .nil
  | .cons h p => p.reverse.concat (H.adj_symm h)

@[simp, grind =] theorem Walk.reverse_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).reverse = .nil := rfl

@[simp, grind =] theorem Walk.reverse_cons {H : LoopGraph V} {u x v : V} (h : H.Adj u x)
    (p : H.Walk x v) : (Walk.cons h p).reverse = p.reverse.concat (H.adj_symm h) := rfl

@[simp, grind =] theorem Walk.reverse_append {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w), (p.append q).reverse = q.reverse.append p.reverse
  | .nil, q => by simp
  | .cons _ p, q => by simp [Walk.reverse_append p q, Walk.concat_eq_append, Walk.append_assoc]

@[simp, grind =] theorem Walk.reverse_concat {H : LoopGraph V} {u v w : V} (p : H.Walk u v)
    (h : H.Adj v w) : (p.concat h).reverse = .cons (H.adj_symm h) p.reverse := by
  simp [Walk.concat_eq_append]

@[simp, grind =] theorem Walk.reverse_reverse {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v), p.reverse.reverse = p
  | .nil => rfl
  | .cons _ p => by simp [Walk.reverse_reverse p]

/-- Walk reversal is injective. -/
theorem Walk.reverse_injective {H : LoopGraph V} {u v : V} :
    Function.Injective (Walk.reverse : H.Walk u v → H.Walk v u) := by
  intro p q h; simpa using congrArg Walk.reverse h

@[simp, grind =] theorem Walk.length_reverse {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.reverse.length = p.length := by induction p with | nil => rfl | cons _ _ ih => simp [ih]

/-- The list of vertices visited along a walk `p : H.Walk u v` (nonempty, length `p.length + 1`). -/
@[expose] def Walk.support {H : LoopGraph V} : ∀ {u v : V}, H.Walk u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp, grind =] theorem Walk.support_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).support = [u] := rfl

@[simp, grind =] theorem Walk.support_cons {H : LoopGraph V} {u x v : V} (h : H.Adj u x)
    (p : H.Walk x v) : (Walk.cons h p).support = u :: p.support := rfl

@[simp, grind =] theorem Walk.head_support {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v), p.support.head? = some u
  | .nil => rfl
  | .cons _ _ => rfl

@[simp] theorem Walk.mem_support_self {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    u ∈ p.support := by cases p <;> simp

@[simp] theorem Walk.mem_support_end {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v), v ∈ p.support
  | .nil => by simp
  | .cons _ p => List.mem_cons_of_mem _ (Walk.mem_support_end p)

theorem Walk.mem_support_append_iff {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w) {z : V},
      z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support
  | .nil, q, _ => ⟨Or.inr, fun h ↦ h.elim (fun hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ q.mem_support_self) id⟩
  | .cons _ p, q, z => by simp [Walk.mem_support_append_iff p q, or_assoc]

/-- The second vertex along a walk (or `u` if the walk is `nil`). -/
@[expose] def Walk.snd {H : LoopGraph V} : ∀ {u v : V}, H.Walk u v → V
  | u, _, .nil => u
  | _, _, .cons (v := x) _ _ => x

@[simp, grind =] theorem Walk.snd_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).snd = u := rfl

@[simp, grind =] theorem Walk.snd_cons {H : LoopGraph V} {u x v : V} (h : H.Adj u x)
    (p : H.Walk x v) : (Walk.cons h p).snd = x := rfl

/-- The penultimate vertex along a walk (or `v` if the walk is `nil`). -/
@[expose] def Walk.penultimate {H : LoopGraph V} {u v : V} (p : H.Walk u v) : V := p.reverse.snd

@[simp, grind =] theorem Walk.penultimate_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).penultimate = u := rfl

@[simp, grind =] theorem Walk.penultimate_concat {H : LoopGraph V} {u v w : V} (p : H.Walk u v)
    (h : H.Adj v w) : (p.concat h).penultimate = v := by simp [Walk.penultimate]

@[simp, grind =] theorem Walk.snd_reverse {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.reverse.snd = p.penultimate := rfl

@[simp, grind =] theorem Walk.penultimate_reverse {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.reverse.penultimate = p.snd := by simp [Walk.penultimate]

/-- The list of oriented edge pairs `(x, y)` traversed along `p`. -/
@[expose] def Walk.darts {H : LoopGraph V} {u v : V} : H.Walk u v → List (V × V)
  | .nil => []
  | .cons (u := x) (v := y) _ p => (x, y) :: p.darts

@[simp, grind =] theorem Walk.darts_nil {H : LoopGraph V} (u : V) :
    (Walk.nil : H.Walk u u).darts = [] := rfl

@[simp, grind =] theorem Walk.darts_cons {H : LoopGraph V} {u x v : V} (h : H.Adj u x)
    (p : H.Walk x v) : (Walk.cons h p).darts = (u, x) :: p.darts := rfl

@[simp, grind =] theorem Walk.length_darts {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v), p.darts.length = p.length
  | .nil => rfl
  | .cons _ p => by simp [Walk.length_darts p]

@[simp, grind =] theorem Walk.darts_append {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w), (p.append q).darts = p.darts ++ q.darts
  | .nil, _ => rfl
  | .cons _ p, q => by simp [Walk.darts_append p q]

/-- Map a walk in `G` along a homomorphism `f : G →ₗg H` to a walk in `H`. -/
@[expose] def Walk.map {W : Type*} {G : LoopGraph V} {H : LoopGraph W} (f : G →ₗg H) :
    ∀ {u v : V}, G.Walk u v → H.Walk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (f.map_adj h) (Walk.map f p)

@[simp, grind =] theorem Walk.map_nil {W : Type*} {G : LoopGraph V} {H : LoopGraph W} (f : G →ₗg H)
    (u : V) : (Walk.nil : G.Walk u u).map f = .nil := rfl

@[simp, grind =] theorem Walk.map_cons {W : Type*} {G : LoopGraph V} {H : LoopGraph W}
    (f : G →ₗg H) {u x v : V} (h : G.Adj u x) (p : G.Walk x v) :
    (Walk.cons h p).map f = .cons (f.map_adj h) (p.map f) := rfl

@[simp, grind =] theorem Walk.length_map {W : Type*} {G : LoopGraph V} {H : LoopGraph W}
    (f : G →ₗg H) {u v : V} (p : G.Walk u v) : (p.map f).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem Walk.map_append {W : Type*} {G : LoopGraph V} {H : LoopGraph W}
    (f : G →ₗg H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).map f = (p.map f).append (q.map f) := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem Walk.map_concat {W : Type*} {G : LoopGraph V} {H : LoopGraph W}
    (f : G →ₗg H) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).map f = (p.map f).concat (f.map_adj h) := by simp [Walk.concat_eq_append]

@[simp, grind =] theorem Walk.map_reverse {W : Type*} {G : LoopGraph V} {H : LoopGraph W}
    (f : G →ₗg H) {u v : V} (p : G.Walk u v) : (p.reverse).map f = (p.map f).reverse := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem Walk.map_id {G : LoopGraph V} {u v : V} (p : G.Walk u v) :
    p.map (Hom.id G) = p := by induction p with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] theorem Walk.map_comp {W U : Type*} {G : LoopGraph V} {H : LoopGraph W}
    {K : LoopGraph U} (g : H →ₗg K) (f : G →ₗg H) {u v : V} (p : G.Walk u v) :
    p.map (g.comp f) = (p.map f).map g := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

/-- Reachability between `u` and `v` in `H : LoopGraph V`. -/
@[expose] def Reachable (H : LoopGraph V) (u v : V) : Prop := Nonempty (H.Walk u v)

@[refl, simp] theorem Reachable.refl (H : LoopGraph V) (u : V) : H.Reachable u u := ⟨.nil⟩

theorem Reachable.rfl {H : LoopGraph V} {u : V} : H.Reachable u u := ⟨.nil⟩

theorem Adj.reachable {H : LoopGraph V} {u v : V} (h : H.Adj u v) : H.Reachable u v :=
  ⟨.cons h .nil⟩

theorem Reachable.symm {H : LoopGraph V} {u v : V} (h : H.Reachable u v) : H.Reachable v u :=
  h.elim fun p ↦ ⟨p.reverse⟩

theorem Reachable.trans {H : LoopGraph V} {u v w : V} (h₁ : H.Reachable u v)
    (h₂ : H.Reachable v w) : H.Reachable u w :=
  h₁.elim fun p ↦ h₂.elim fun q ↦ ⟨p.append q⟩

/-- Connectedness of `H : LoopGraph V`: `V` is nonempty and every pair of vertices is joined by a
walk. -/
@[expose] def Connected (H : LoopGraph V) : Prop := Nonempty V ∧ ∀ u v : V, H.Reachable u v

theorem connected_iff {H : LoopGraph V} :
    H.Connected ↔ Nonempty V ∧ ∀ u v : V, H.Reachable u v := Iff.rfl

theorem Connected.nonempty {H : LoopGraph V} (h : H.Connected) : Nonempty V := h.1

theorem Connected.reachable {H : LoopGraph V} (h : H.Connected) (u v : V) : H.Reachable u v :=
  h.2 u v

/-- A connected loops-allowed graph with at least one edge has a neighbor for every vertex. -/
theorem Connected.exists_adj {H : LoopGraph V} (hconn : H.Connected) (hedge : H.HasEdge) (v : V) :
    ∃ w : V, H.Adj v w := by
  obtain ⟨x, y, hxy⟩ := hedge
  obtain ⟨p⟩ := hconn.reachable v x
  cases p with | nil => exact ⟨y, hxy⟩ | cons h _ => exact ⟨_, h⟩

end Walk

end LoopGraph

namespace SimpleGraph

/-- Convert a `SimpleGraph.Walk u v` into a `(SimpleGraph.toLoopGraph G).Walk u v`. -/
@[expose] def Walk.toLoopGraph {V : Type*} {G : _root_.SimpleGraph V} {u v : V} :
    G.Walk u v → (SimpleGraph.toLoopGraph G).Walk u v
  | .nil => .nil
  | .cons h p => .cons ((SimpleGraph.toLoopGraph_adj G _ _).mpr h) (Walk.toLoopGraph p)

@[simp, grind =] theorem Walk.toLoopGraph_nil {V : Type*} {G : _root_.SimpleGraph V} (u : V) :
    Walk.toLoopGraph (_root_.SimpleGraph.Walk.nil : G.Walk u u) = .nil := rfl

@[simp, grind =] theorem Walk.toLoopGraph_cons {V : Type*} {G : _root_.SimpleGraph V} {u x v : V}
    (h : G.Adj u x) (p : G.Walk x v) :
    Walk.toLoopGraph (.cons h p) =
      .cons ((SimpleGraph.toLoopGraph_adj G _ _).mpr h) (Walk.toLoopGraph p) := rfl

@[simp, grind =] theorem Walk.length_toLoopGraph {V : Type*} {G : _root_.SimpleGraph V}
    {u v : V} (p : G.Walk u v) : (Walk.toLoopGraph p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    rw [Walk.toLoopGraph_cons, LoopGraph.Walk.length_cons, ih, _root_.SimpleGraph.Walk.length_cons]

@[simp, grind =] theorem Walk.toLoopGraph_append {V : Type*} {G : _root_.SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Walk.toLoopGraph (p.append q) = (Walk.toLoopGraph p).append (Walk.toLoopGraph q) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [_root_.SimpleGraph.Walk.cons_append, Walk.toLoopGraph_cons, Walk.toLoopGraph_cons,
      LoopGraph.Walk.cons_append, ih]

@[simp, grind =] theorem Walk.toLoopGraph_reverse {V : Type*} {G : _root_.SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    Walk.toLoopGraph p.reverse = (Walk.toLoopGraph p).reverse := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.toLoopGraph_cons, LoopGraph.Walk.reverse_cons, LoopGraph.Walk.concat_eq_append,
      _root_.SimpleGraph.Walk.reverse_cons, Walk.toLoopGraph_append, Walk.toLoopGraph_cons,
      Walk.toLoopGraph_nil, ih]

/-- Convert a `(SimpleGraph.toLoopGraph G).Walk u v` back to `G.Walk u v`. -/
@[expose] def Walk.ofLoopGraph {V : Type*} {G : _root_.SimpleGraph V} {u v : V} :
    (SimpleGraph.toLoopGraph G).Walk u v → G.Walk u v
  | .nil => .nil
  | .cons h p => .cons ((SimpleGraph.toLoopGraph_adj G _ _).mp h) (Walk.ofLoopGraph p)

@[simp, grind =] theorem Walk.ofLoopGraph_toLoopGraph {V : Type*} {G : _root_.SimpleGraph V}
    {u v : V} (p : G.Walk u v) : Walk.ofLoopGraph (Walk.toLoopGraph p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [Walk.toLoopGraph_cons, Walk.ofLoopGraph, ih]

@[simp, grind =] theorem Walk.toLoopGraph_ofLoopGraph {V : Type*} {G : _root_.SimpleGraph V}
    {u v : V} (p : (SimpleGraph.toLoopGraph G).Walk u v) :
    Walk.toLoopGraph (Walk.ofLoopGraph p) = p := by
  induction p with
  | nil => rfl
  | cons h q ih => rw [Walk.ofLoopGraph, Walk.toLoopGraph_cons, ih]

/-- Connectedness equivalence between `G : SimpleGraph V` and `SimpleGraph.toLoopGraph G`. -/
theorem connected_toLoopGraph_iff {V : Type*} {G : _root_.SimpleGraph V} :
    (SimpleGraph.toLoopGraph G).Connected ↔ G.Connected := by
  refine ⟨fun ⟨hne, hr⟩ ↦ { preconnected := fun u v ↦ ?_, nonempty := hne },
    fun h ↦ ⟨h.nonempty, fun u v ↦ ?_⟩⟩
  · obtain ⟨p⟩ := hr u v; exact ⟨Walk.ofLoopGraph p⟩
  · obtain ⟨p⟩ := h u v; exact ⟨Walk.toLoopGraph p⟩

/-- Every vertex in a connected `SimpleGraph` with at least one edge has a distinct neighbor. -/
theorem Connected.exists_adj_ne {V : Type*} {G : _root_.SimpleGraph V} (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) (v : V) : ∃ w : V, w ≠ v ∧ G.Adj v w := by
  obtain ⟨w, hw⟩ :=
    (connected_toLoopGraph_iff.mpr hconn).exists_adj
      ((SimpleGraph.toLoopGraph_hasEdge_iff G).mpr hedge) v
  have hw' := (SimpleGraph.toLoopGraph_adj G _ _).mp hw
  exact ⟨w, (G.ne_of_adj hw').symm, hw'⟩

end SimpleGraph

namespace LoopGraph

section Bipartite

variable {V : Type*}

/-- A loops-allowed graph `H` is *bipartite* if it admits a proper `Bool`-coloring `c : V → Bool`
with `H.Adj u v → c u ≠ c v`. In particular, any bipartite graph is loopless. -/
@[expose] def IsBipartite (H : LoopGraph V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v

theorem isBipartite_def (H : LoopGraph V) :
    H.IsBipartite = (∃ c : V → Bool, ∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v) := rfl

theorem isBipartite_iff {H : LoopGraph V} :
    H.IsBipartite ↔ ∃ c : V → Bool, ∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v := Iff.rfl

/-- Every bipartite loops-allowed graph is loopless. -/
theorem IsBipartite.isLoopless {H : LoopGraph V} (h : H.IsBipartite) : H.IsLoopless := by
  obtain ⟨c, hc⟩ := h
  exact fun a ha ↦ hc ha rfl

/-- Parity invariance along walks under a proper `Bool`-coloring. -/
theorem Walk.even_length_iff_of_bipartite {H : LoopGraph V} {c : V → Bool}
    (hc : ∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v) {u v : V} (p : H.Walk u v) :
    Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons a x b h q ih =>
    have hax : c a ≠ c x := hc h
    rw [Walk.length_cons, Nat.even_add_one, ih]
    rcases Bool.eq_false_or_eq_true (c a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (c x) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (c b) with hb | hb <;>
      simp_all

/-- A bipartite `LoopGraph` has only even-length closed walks. -/
theorem IsBipartite.even_closed_walk {H : LoopGraph V} (hb : H.IsBipartite) {u : V}
    (p : H.Walk u u) : Even p.length := by
  obtain ⟨c, hc⟩ := hb
  exact (p.even_length_iff_of_bipartite hc).mpr rfl

private lemma even_closed_of_append {H : LoopGraph V}
    (heven : ∀ ⦃x : V⦄ (w : H.Walk x x), Even w.length) {r u v : V}
    (p₁ : H.Walk r u) (p₂ : H.Walk r v) (hadj : H.Adj u v) :
    ¬Even p₁.length ↔ Even p₂.length := by
  have hc := heven ((p₁.append (.cons hadj .nil)).append p₂.reverse)
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, Walk.length_reverse] at hc
  rw [Nat.even_add, Nat.even_add_one] at hc
  exact hc

private lemma adj_walk_parity {H : LoopGraph V}
    (heven : ∀ ⦃x : V⦄ (w : H.Walk x x), Even w.length) {r₁ r₂ u v : V}
    (hr : r₁ = r₂) (p₁ : H.Walk r₁ u) (p₂ : H.Walk r₂ v) (hadj : H.Adj u v) :
    ¬Even p₁.length ↔ Even p₂.length := by
  subst hr; exact even_closed_of_append heven p₁ p₂ hadj

/-- König's odd-cycle characterization for `LoopGraph`: `H` is bipartite iff every closed walk
in `H` has even length. -/
theorem isBipartite_iff_forall_closed_even {H : LoopGraph V} :
    H.IsBipartite ↔ ∀ ⦃v : V⦄ (p : H.Walk v v), Even p.length := by
  constructor
  · intro hb _ p; exact hb.even_closed_walk p
  · intro heven
    classical
    let S : Setoid V :=
      ⟨H.Reachable, ⟨fun x ↦ ⟨.nil⟩, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
    let root : V → V := fun v ↦ Quotient.out (Quotient.mk S v)
    have hrel : ∀ v, H.Reachable (root v) v := fun v ↦
      Quotient.exact (Quotient.out_eq (Quotient.mk S v))
    have hroot_eq : ∀ {u v : V}, H.Adj u v → root u = root v := fun {u v} hadj ↦ by
      have hq : Quotient.mk S u = Quotient.mk S v := Quotient.sound hadj.reachable
      simp [root, hq]
    let col : V → Bool := fun v ↦ decide (¬Even (Classical.choice (hrel v)).length)
    refine ⟨col, fun {u v} hadj ↦ ?_⟩
    have heqv := adj_walk_parity heven (hroot_eq hadj)
      (Classical.choice (hrel u)) (Classical.choice (hrel v)) hadj
    simp only [col, ne_eq, decide_eq_decide]
    tauto

/-- In a connected `LoopGraph`, an even walk from `a` to `b` exists iff either `H` is not
bipartite or `H` admits an even-length walk (i.e. `a` and `b` lie on the same side of any
bipartition). -/
theorem Connected.exists_even_walk_iff {H : LoopGraph V} (hconn : H.Connected) (a b : V) :
    (∃ w : H.Walk a b, Even w.length) ↔
      ¬H.IsBipartite ∨ ∀ w : H.Walk a b, Even w.length := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases hb : H.IsBipartite
    · right
      obtain ⟨c, hc⟩ := hb
      have hca : c a = c b := (w.even_length_iff_of_bipartite hc).mp hw
      intro w'
      exact (w'.even_length_iff_of_bipartite hc).mpr hca
    · exact Or.inl hb
  · rintro (hnb | hall)
    · rw [isBipartite_iff_forall_closed_even] at hnb
      push Not at hnb
      obtain ⟨v, c, hc_odd⟩ := hnb
      obtain ⟨p⟩ := hconn.reachable a b
      by_cases hp : Even p.length
      · exact ⟨p, hp⟩
      · obtain ⟨q⟩ := hconn.reachable a v
        refine ⟨q.append (c.append (q.reverse.append p)), ?_⟩
        simp only [Walk.length_append, Walk.length_reverse]
        rw [Nat.not_even_iff_odd] at hp
        obtain ⟨k, hk⟩ := hp
        obtain ⟨m, hm⟩ := hc_odd
        refine ⟨q.length + m + k + 1, ?_⟩
        omega
    · obtain ⟨p⟩ := hconn.reachable a b
      exact ⟨p, hall p⟩

/-- In a connected `LoopGraph`, an even walk from `a` to `b` does not exist iff `H` is bipartite
and `a, b` lie on opposite sides of a bipartition. -/
theorem Connected.not_exists_even_walk_iff {H : LoopGraph V} (hconn : H.Connected) (a b : V) :
    (¬∃ w : H.Walk a b, Even w.length) ↔
      ∃ c : V → Bool, (∀ ⦃u v : V⦄, H.Adj u v → c u ≠ c v) ∧ c a ≠ c b := by
  constructor
  · intro hno
    have hnot := (hconn.exists_even_walk_iff a b).not.mp hno
    rw [not_or, not_not, not_forall] at hnot
    obtain ⟨⟨c, hc⟩, w, hw⟩ := hnot
    exact ⟨c, hc, fun heq ↦ hw ((w.even_length_iff_of_bipartite hc).mpr heq)⟩
  · rintro ⟨c, hc, hcab⟩ ⟨w, hw⟩
    exact hcab ((w.even_length_iff_of_bipartite hc).mp hw)

end Bipartite

section MNP

variable {V : Type*}

/-- A loops-allowed graph `H` has the *monochromatic neighborhood property* (MNP) if for any two
distinct vertices `a ≠ b`, `N_H(a) ∩ N_H(b)` has cardinality at most `1`. -/
@[expose] def HasMonochromaticNeighborhood (H : LoopGraph V) : Prop :=
  ∀ ⦃a b : V⦄, a ≠ b → (H.neighborSet a ∩ H.neighborSet b).Subsingleton

theorem hasMonochromaticNeighborhood_def (H : LoopGraph V) :
    H.HasMonochromaticNeighborhood =
      (∀ ⦃a b : V⦄, a ≠ b → (H.neighborSet a ∩ H.neighborSet b).Subsingleton) := rfl

theorem hasMonochromaticNeighborhood_iff {H : LoopGraph V} :
    H.HasMonochromaticNeighborhood ↔
      ∀ ⦃a b c d : V⦄, a ≠ b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d → c = d := by
  refine ⟨fun h a b c d hab hac hbc had hbd ↦ h hab ⟨hac, hbc⟩ ⟨had, hbd⟩,
    fun h a b hab c hc d hd ↦ h hab hc.1 hc.2 hd.1 hd.2⟩

/-- Under MNP, if `a ≠ b` and `h` is adjacent to both `a` and `b`, then every common neighbor of
`a` and `b` equals `h`. -/
theorem HasMonochromaticNeighborhood.eq_of_adj {H : LoopGraph V}
    (hmnp : H.HasMonochromaticNeighborhood) {a b h w : V} (hab : a ≠ b)
    (hah : H.Adj a h) (hbh : H.Adj b h) (haw : H.Adj a w) (hbw : H.Adj b w) : w = h :=
  hmnp hab ⟨haw, hbw⟩ ⟨hah, hbh⟩

/-- `H` contains a `C_4` subgraph (four pairwise distinct vertices `a, c, b, d` with
`a - c - b - d - a`). -/
@[expose] def HasC4Subgraph (H : LoopGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      H.Adj a c ∧ H.Adj c b ∧ H.Adj b d ∧ H.Adj d a

/-- `H` contains a `K_3` subgraph with one loop (three distinct vertices `a, b, d` forming a
triangle with `H.Adj a a`). -/
@[expose] def HasK3LoopSubgraph (H : LoopGraph V) : Prop :=
  ∃ a b d : V,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ H.Adj a a ∧ H.Adj a b ∧ H.Adj b d ∧ H.Adj d a

/-- `H` contains a `K_2` subgraph with both loops (`a ≠ b`, `H.Adj a b`, `H.Adj a a`, `H.Adj b b`).
-/
@[expose] def HasK2TwoLoopsSubgraph (H : LoopGraph V) : Prop :=
  ∃ a b : V, a ≠ b ∧ H.Adj a b ∧ H.Adj a a ∧ H.Adj b b

/-- Forbidden-subgraph characterization of MNP for graphs with loops allowed: `H` has MNP iff it
contains none of `C_4`, `K_3` with a loop, or `K_2` with two loops. -/
theorem hasMonochromaticNeighborhood_iff_not_forbidden {H : LoopGraph V} :
    H.HasMonochromaticNeighborhood ↔
      ¬H.HasC4Subgraph ∧ ¬H.HasK3LoopSubgraph ∧ ¬H.HasK2TwoLoopsSubgraph := by
  constructor
  · intro hmnp
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d, hab, _, _, _, _, hcd, hac, hcb, hbd, hda⟩
      exact hcd (hmnp hab ⟨hac, H.adj_symm hcb⟩ ⟨H.adj_symm hda, hbd⟩)
    · rintro ⟨a, b, d, hab, had, _, haa, hab_e, hbd, hda⟩
      exact had (hmnp hab ⟨haa, H.adj_symm hab_e⟩ ⟨H.adj_symm hda, hbd⟩)
    · rintro ⟨a, b, hab, hab_e, haa, hbb⟩
      exact hab (hmnp hab ⟨haa, H.adj_symm hab_e⟩ ⟨hab_e, hbb⟩)
  · rintro ⟨hc4, hk3, hk2⟩
    rw [hasMonochromaticNeighborhood_iff]
    intro a b c d hab hac hbc had hbd
    by_contra hcd
    by_cases hc : c = a ∨ c = b
    · by_cases hd : d = a ∨ d = b
      · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact hcd rfl
        · exact hk2 ⟨c, d, hab, had, hac, hbd⟩
        · exact hk2 ⟨d, c, hab, H.adj_symm hbd, had, hbc⟩
        · exact hcd rfl
      · push Not at hd
        rcases hc with rfl | rfl
        · exact hk3 ⟨c, b, d, hab, hd.1.symm, hd.2.symm, hac,
            H.adj_symm hbc, hbd, H.adj_symm had⟩
        · exact hk3 ⟨c, a, d, hab.symm, hd.2.symm, hd.1.symm, hbc,
            H.adj_symm hac, had, H.adj_symm hbd⟩
    · push Not at hc
      by_cases hd : d = a ∨ d = b
      · rcases hd with rfl | rfl
        · exact hk3 ⟨d, b, c, hab, hc.1.symm, hc.2.symm, had,
            H.adj_symm hbd, hbc, H.adj_symm hac⟩
        · exact hk3 ⟨d, a, c, hab.symm, hc.2.symm, hc.1.symm, hbd,
            H.adj_symm had, hac, H.adj_symm hbc⟩
      · push Not at hd
        exact hc4 ⟨a, b, c, d, hab, hc.1.symm, hd.1.symm, hc.2.symm, hd.2.symm, hcd,
          hac, H.adj_symm hbc, hbd, H.adj_symm had⟩

/-- For a loopless graph `H`, MNP holds iff `H` contains no `C_4` subgraph. -/
theorem IsLoopless.hasMonochromaticNeighborhood_iff_not_c4 {H : LoopGraph V}
    (hl : H.IsLoopless) : H.HasMonochromaticNeighborhood ↔ ¬H.HasC4Subgraph := by
  rw [hasMonochromaticNeighborhood_iff_not_forbidden]
  have nk3 : ¬H.HasK3LoopSubgraph := fun ⟨a, _, _, _, _, _, haa, _⟩ ↦ hl a haa
  have nk2 : ¬H.HasK2TwoLoopsSubgraph := fun ⟨a, _, _, _, haa, _⟩ ↦ hl a haa
  simp [nk3, nk2]

end MNP

section FinGraphEncoding

/-- Canonical carrier of finite loops-allowed graphs on vertex set `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, LoopGraph (Fin n)

/-- Canonical row-major `n × n` adjacency-matrix bit-string encoding of `I = ⟨n, H⟩ : FinGraph`. -/
@[expose] noncomputable def encodeFinGraph (I : FinGraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

lemma encodeFinGraph_def (I : FinGraph) :
    encodeFinGraph I =
      (let _ := Classical.decRel I.2.Adj
       (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) :=
  rfl

@[simp, grind =]
lemma length_encodeFinGraph (I : FinGraph) : (encodeFinGraph I).length = I.1 * I.1 := by
  simp [encodeFinGraph, List.length_flatMap, List.sum_replicate]

/-- Entry `(i, j)` of `encodeFinGraph I` equals `decide (I.2.Adj i j)`. -/
lemma encodeFinGraph_getElem (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I)[i.val * I.1 + j.val]'(by
      have hi : i.val + 1 ≤ I.1 := i.isLt
      have hmul : (i.val + 1) * I.1 ≤ I.1 * I.1 := Nat.mul_le_mul_right I.1 hi
      rw [Nat.add_one_mul] at hmul; rw [length_encodeFinGraph]; omega) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.val]'(by
          have hk' : k + 1 ≤ L.length := hk
          have hmul : (k + 1) * I.1 ≤ L.length * I.1 := Nat.mul_le_mul_right I.1 hk'
          rw [Nat.add_one_mul] at hmul
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; omega) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * I.1 + j.val - (f a).length = k * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [encodeFinGraph, f] using haux (List.finRange I.1) i.val (by simp)

/-- Bit lookup characterization for `encodeFinGraph I`. -/
lemma getD_encodeFinGraph_eq (I : FinGraph) {k : ℕ} (hk : k < I.1 * I.1) :
    (encodeFinGraph I).getD k false = true ↔
      I.2.Adj ⟨k / I.1, Nat.div_lt_of_lt_mul hk⟩
        ⟨k % I.1, Nat.mod_lt k (Nat.pos_of_ne_zero (by rintro h; simp [h] at hk))⟩ := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk
  let i : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk⟩
  let j : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : i.val * I.1 + j.val = k := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hklen : k < (encodeFinGraph I).length := by rw [length_encodeFinGraph]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  have hg := encodeFinGraph_getElem I i j
  simp only [hmul] at hg
  rw [hg]; simp only [decide_eq_true_eq]; dsimp only [i, j]; exact Iff.rfl

private lemma eq_of_mul_self_eq {n m : ℕ} (h : n * n = m * m) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h; omega
  · exact heq
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h; omega

/-- The bit-string encoding `encodeFinGraph` is injective on `LoopGraph.FinGraph`. -/
theorem encodeFinGraph_injective : Function.Injective encodeFinGraph := by
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  have hlen : n * n = m * m := by simpa [length_encodeFinGraph] using congrArg List.length h
  have hnm : n = m := eq_of_mul_self_eq hlen
  subst hnm
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  have hidx : i.val * n + j.val < (encodeFinGraph ⟨n, G⟩).length := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_one_mul] at hmul; rw [length_encodeFinGraph]; dsimp only; omega
  have hget : (encodeFinGraph ⟨n, G⟩)[i.val * n + j.val]'hidx =
      (encodeFinGraph ⟨n, H⟩)[i.val * n + j.val]'(h ▸ hidx) := by simp [h]
  rw [encodeFinGraph_getElem ⟨n, G⟩ i j, encodeFinGraph_getElem ⟨n, H⟩ i j] at hget
  classical
  have h1 := congrArg (· = true) hget
  simpa [decide_eq_true_eq] using iff_of_eq h1

end FinGraphEncoding

section Witnesses

/-- $K_3$ as a loopless `LoopGraph (Fin 3)` (MNP and non-bipartite). -/
@[expose] def completeThree : LoopGraph (Fin 3) :=
  SimpleGraph.toLoopGraph (⊤ : _root_.SimpleGraph (Fin 3))

/-- $C_4$ as a loopless `LoopGraph (Fin 4)` (fails MNP). -/
@[expose] def cycleFour : LoopGraph (Fin 4) where
  edgePairs := {p | (p.1.val + 1) % 4 = p.2.val ∨ (p.2.val + 1) % 4 = p.1.val}
  symm := ⟨fun _ _ h ↦ h.symm⟩

/-- $K_2$ with loops at both vertices (fails MNP). -/
@[expose] def k2TwoLoops : LoopGraph (Fin 2) where
  edgePairs := Set.univ
  symm := ⟨fun _ _ h ↦ h⟩

/-- $K_2$ with a single loop at `0` (connected, has edge and loop, satisfies MNP). -/
@[expose] def k2OneLoop : LoopGraph (Fin 2) where
  edgePairs := {p | p.1 = 0 ∨ p.2 = 0}
  symm := ⟨fun _ _ h ↦ h.symm⟩

/-- Positive witness: `completeThree` is connected, non-bipartite, and satisfies MNP. -/
example :
    completeThree.Connected ∧ ¬completeThree.IsBipartite ∧
      completeThree.HasMonochromaticNeighborhood := by
  refine ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨.nil⟩
    · exact ⟨.cons ((SimpleGraph.toLoopGraph_adj _ _ _).mpr huv) .nil⟩
  · rw [isBipartite_iff_forall_closed_even]; push Not
    have h01 : completeThree.Adj 0 1 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    have h12 : completeThree.Adj 1 2 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    have h20 : completeThree.Adj 2 0 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    have hodd : Odd (Walk.cons h01 (.cons h12 (.cons h20 .nil))).length := by
      rw [Walk.length_cons, Walk.length_cons, Walk.length_cons, Walk.length_nil]; decide
    exact ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), hodd⟩
  · rw [hasMonochromaticNeighborhood_iff]; intro a b c d hab hac hbc had hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [completeThree, LoopGraph.Adj, SimpleGraph.toLoopGraph]

/-- Positive MNP witness with self-loop: `k2OneLoop` is connected, not loopless, non-bipartite,
and satisfies MNP. -/
example :
    k2OneLoop.Connected ∧ ¬k2OneLoop.IsLoopless ∧ ¬k2OneLoop.IsBipartite ∧
      k2OneLoop.HasMonochromaticNeighborhood := by
  refine ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, fun hl ↦ hl 0 (Or.inl rfl), ?_, ?_⟩
  · fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons (Or.inl rfl) .nil⟩
    · exact ⟨.cons (Or.inr rfl) .nil⟩
    · exact ⟨.cons (Or.inr rfl) (.cons (Or.inl rfl) .nil)⟩
  · intro hb; exact hb.isLoopless 0 (Or.inl rfl)
  · rw [hasMonochromaticNeighborhood_iff]; intro a b c d hab hac hbc had hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [k2OneLoop, LoopGraph.Adj]

/-- Negative MNP witnesses: neither `cycleFour` nor `k2TwoLoops` satisfies MNP. -/
example :
    ¬cycleFour.HasMonochromaticNeighborhood ∧ ¬k2TwoLoops.HasMonochromaticNeighborhood := by
  constructor
  · intro hmnp
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    exact h02 (hmnp h13 ⟨by simp [cycleFour, LoopGraph.Adj], by simp [cycleFour, LoopGraph.Adj]⟩
      ⟨by simp [cycleFour, LoopGraph.Adj], by simp [cycleFour, LoopGraph.Adj]⟩)
  · intro hmnp
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (hmnp h01 ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)

end Witnesses

end LoopGraph

end PaperLib

end

