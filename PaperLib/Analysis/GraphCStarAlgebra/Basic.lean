module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Basic.Finite.Prod

/-!
# Directed Graphs, Finite Paths, Additive Edge Weights, and Boundary Path Spaces

This module develops the combinatorial and path-algebraic foundations of directed graphs following
Raeburn's convention for graph $C^*$-algebras. A directed graph `E = (E⁰, E¹, r, s)`
(`DirectedGraph`) consists of vertex and edge types together with range and source maps
`range, source : E.Edge → E.Vertex`. Finite paths $e_1 \cdots e_n \in E^*$ (`DirectedGraph.Path`)
compose when $s(e_i) = r(e_{i+1})$, with range $r(e_1)$ and source $s(e_n)$, matching operator
composition $S_{e_1 \cdots e_n} = S_{e_1} \cdots S_{e_n}$ of Cuntz–Krieger partial isometries.

Beyond finite path concatenation, cancellation, prefix comparison, source-ending prefix rigidity,
finiteness criteria for bounded-length finite graphs, and additive integer-valued edge weights
$\tilde{f} : E^* \to \mathbb{Z}$, we construct the boundary path space $\partial E^*$
(`DirectedGraph.BoundaryPath`) combining source-ending finite paths with one-sided infinite paths
(`DirectedGraph.InfinitePath`) and prove that every vertex $v \in E^0$ is the range of at least
one boundary path. Concrete benchmark graphs (`DirectedGraph.singleVertexGraph`,
`DirectedGraph.singleLoopGraph`, and `DirectedGraph.twoVertexEdgelessGraph`) provide finite
acyclic, cyclic, and disconnected witnesses.

## Main declarations

- `DirectedGraph`, `DirectedGraph.inEdges`, `DirectedGraph.outEdges`, `DirectedGraph.IsSource`,
  `DirectedGraph.IsSink`, `DirectedGraph.IsRowFinite`, `DirectedGraph.IsCountable`,
  `DirectedGraph.inFinset`: directed graphs, incoming/outgoing fibers, sources, sinks,
  row-finiteness, countability, and incoming edge `Finset`s.
- `DirectedGraph.RawPath`, `DirectedGraph.Path`, `DirectedGraph.Path.vertex`,
  `DirectedGraph.Path.cons`, `DirectedGraph.Path.single`, `DirectedGraph.Path.length`,
  `DirectedGraph.Path.append`, `DirectedGraph.Path.snoc`: endpoint-indexed raw paths and bundled
  finite paths with concatenation and head/tail edge decompositions.
- `DirectedGraph.Path.append_right_inj`, `DirectedGraph.Path.append_left_inj`,
  `DirectedGraph.Path.IsPrefix`, `DirectedGraph.Path.isPrefix_or_isPrefix_or_not_exists_common_ext`,
  `DirectedGraph.Path.eq_of_isPrefix_of_length_eq`,
  `DirectedGraph.Path.eq_of_isPrefix_of_isSource`,
  `DirectedGraph.Path.finite_path_of_length_le`: cancellation, prefix partial order and dichotomy,
  equal-length and source-ending prefix rigidity, and finiteness of bounded-length path spaces.
- `DirectedGraph.Path.weight`: additive extension $\tilde{f} : E^* \to \mathbb{Z}$ of integer edge
  weights $f : E^1 \to \mathbb{Z}$.
- `DirectedGraph.InfinitePath`, `DirectedGraph.BoundaryPath`, `DirectedGraph.BoundaryPath.range`,
  `DirectedGraph.BoundaryPath.prepend`, `DirectedGraph.BoundaryPath.prepend_injective`,
  `DirectedGraph.BoundaryPath.eq_of_prepend_eq_prepend`,
  `DirectedGraph.BoundaryPath.exists_prepend_of_not_isSource`,
  `DirectedGraph.exists_boundaryPath_range`: infinite paths, boundary path space $\partial E^*$,
  bijective edge prepending at non-sources, and nonemptiness of every vertex range fiber.
- `DirectedGraph.singleVertexGraph`, `DirectedGraph.singleLoopGraph`,
  `DirectedGraph.twoVertexEdgelessGraph`: canonical benchmark graphs.

## References

* Kevin Aguyar Brix, Pete Gautam, *On strong shift equivalence for row-finite graphs and
  C*-algebras*, arXiv:2212.05481 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A directed graph `E = (E⁰, E¹, r, s)` following Raeburn's operator-algebraic convention,
consisting of a vertex type `Vertex`, an edge type `Edge`, a range map `range : Edge → Vertex`,
and a source map `source : Edge → Vertex`. -/
structure DirectedGraph.{u} : Type (u + 1) where
  /-- The type `E⁰` of vertices of the directed graph. -/
  Vertex : Type u
  /-- The type `E¹` of directed edges of the directed graph. -/
  Edge : Type u
  /-- The range map `r : E¹ → E⁰` sending each edge to its range vertex. -/
  range : Edge → Vertex
  /-- The source map `s : E¹ → E⁰` sending each edge to its source vertex. -/
  source : Edge → Vertex

namespace DirectedGraph

universe u

/-! ### Incoming and Outgoing Fibers, Sources, Sinks, and Row-Finiteness -/

section Fibers

variable (E : DirectedGraph.{u})

/-- The incoming edge fiber `r⁻¹({v})` at a vertex `v`. -/
def inEdges (v : E.Vertex) : Set E.Edge := E.range ⁻¹' {v}

lemma inEdges_def (v : E.Vertex) : E.inEdges v = E.range ⁻¹' {v} := rfl

@[simp, grind =] lemma mem_inEdges_iff {E : DirectedGraph.{u}} {v : E.Vertex} {e : E.Edge} :
    e ∈ E.inEdges v ↔ E.range e = v := Iff.rfl

/-- The outgoing edge fiber `s⁻¹({v})` at a vertex `v`. -/
def outEdges (v : E.Vertex) : Set E.Edge := E.source ⁻¹' {v}

lemma outEdges_def (v : E.Vertex) : E.outEdges v = E.source ⁻¹' {v} := rfl

@[simp, grind =] lemma mem_outEdges_iff {E : DirectedGraph.{u}} {v : E.Vertex} {e : E.Edge} :
    e ∈ E.outEdges v ↔ E.source e = v := Iff.rfl

/-- A vertex `v` is a source in `E` if its incoming fiber `r⁻¹({v})` is empty. -/
def IsSource (v : E.Vertex) : Prop := E.range ⁻¹' {v} = ∅

lemma isSource_def (v : E.Vertex) : E.IsSource v ↔ E.range ⁻¹' {v} = ∅ := Iff.rfl

@[simp, grind =] lemma isSource_iff {E : DirectedGraph.{u}} {v : E.Vertex} :
    E.IsSource v ↔ ∀ e, E.range e ≠ v := by
  rw [isSource_def, Set.eq_empty_iff_forall_notMem]
  rfl

/-- A vertex `v` is not a source in `E` if and only if it receives at least one incoming edge. -/
lemma not_isSource_iff {E : DirectedGraph.{u}} {v : E.Vertex} :
    ¬ E.IsSource v ↔ ∃ e, E.range e = v := by
  rw [isSource_iff]
  push Not
  rfl

/-- A vertex `v` is a sink in `E` if its outgoing fiber `s⁻¹({v})` is empty. -/
def IsSink (v : E.Vertex) : Prop := E.source ⁻¹' {v} = ∅

lemma isSink_def (v : E.Vertex) : E.IsSink v ↔ E.source ⁻¹' {v} = ∅ := Iff.rfl

@[simp, grind =] lemma isSink_iff {E : DirectedGraph.{u}} {v : E.Vertex} :
    E.IsSink v ↔ ∀ e, E.source e ≠ v := by
  rw [isSink_def, Set.eq_empty_iff_forall_notMem]
  rfl

/-- A vertex `v` is not a sink in `E` if and only if at least one edge originates at `v`. -/
lemma not_isSink_iff {E : DirectedGraph.{u}} {v : E.Vertex} :
    ¬ E.IsSink v ↔ ∃ e, E.source e = v := by
  rw [isSink_iff]
  push Not
  rfl

/-- A directed graph `E` is row-finite if every vertex receives only finitely many edges. -/
def IsRowFinite : Prop := ∀ v : E.Vertex, (E.range ⁻¹' {v}).Finite

lemma isRowFinite_def : E.IsRowFinite ↔ ∀ v : E.Vertex, (E.range ⁻¹' {v}).Finite := Iff.rfl

/-- Any directed graph with finitely many edges is automatically row-finite. -/
theorem isRowFinite_of_finite {E : DirectedGraph.{u}} [Finite E.Edge] : E.IsRowFinite :=
  fun _ ↦ Set.toFinite _

/-- A directed graph `E` is countable if both its vertex type and edge type are countable. -/
def IsCountable : Prop := Countable E.Vertex ∧ Countable E.Edge

lemma isCountable_def : E.IsCountable ↔ Countable E.Vertex ∧ Countable E.Edge := Iff.rfl

/-- The finite set of incoming edges `r⁻¹({v})` at `v` in a row-finite directed graph. -/
noncomputable def inFinset {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (v : E.Vertex) :
    Finset E.Edge :=
  (hE v).toFinset

lemma inFinset_def {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (v : E.Vertex) :
    E.inFinset hE v = (hE v).toFinset := rfl

@[simp, grind =]
lemma mem_inFinset_iff {E : DirectedGraph.{u}} {hE : E.IsRowFinite} {v : E.Vertex} {e : E.Edge} :
    e ∈ E.inFinset hE v ↔ E.range e = v := by
  rw [inFinset_def, Set.Finite.mem_toFinset]
  rfl

/-- The incoming edge `Finset` at `v` is empty if and only if `v` is a source. -/
lemma inFinset_eq_empty_iff {E : DirectedGraph.{u}} {hE : E.IsRowFinite} {v : E.Vertex} :
    E.inFinset hE v = ∅ ↔ E.IsSource v := by
  rw [Finset.eq_empty_iff_forall_notMem, isSource_iff]
  exact forall_congr' fun _ ↦ mem_inFinset_iff.not

/-- The incoming edge `Finset` at `v` is nonempty if and only if `v` is not a source. -/
lemma inFinset_nonempty_iff {E : DirectedGraph.{u}} {hE : E.IsRowFinite} {v : E.Vertex} :
    (E.inFinset hE v).Nonempty ↔ ¬ E.IsSource v := by
  rw [← Finset.ne_empty_iff_nonempty, not_iff_not, inFinset_eq_empty_iff]

end Fibers

/-! ### Endpoint-Indexed Raw Paths and Bundled Finite Paths -/

/-- Endpoint-indexed composable edge paths on `E` following Raeburn's convention: `vertex v` is
the trivial path at `v`, and `cons e μ` prepends `e` to a path `μ` with range `E.source e` and
source `u`, producing a path with range `E.range e` and source `u`. -/
inductive RawPath (E : DirectedGraph.{u}) : E.Vertex → E.Vertex → Type u
  /-- The length-zero vertex path at `v`. -/
  | vertex (v : E.Vertex) : E.RawPath v v
  /-- Prepending an edge `e` to a composable raw path `μ` with range `E.source e`. -/
  | cons {u : E.Vertex} (e : E.Edge) (μ : E.RawPath (E.source e) u) : E.RawPath (E.range e) u

namespace RawPath

variable {E : DirectedGraph.{u}}

/-- Number of edges in an endpoint-indexed raw path. -/
def length {r s : E.Vertex} : E.RawPath r s → ℕ
  | .vertex _ => 0
  | .cons _ μ => μ.length + 1

/-- Concatenation of composable endpoint-indexed raw paths. -/
def append {r m s : E.Vertex} : E.RawPath r m → E.RawPath m s → E.RawPath r s
  | .vertex _, ν => ν
  | .cons e μ, ν => .cons e (μ.append ν)

/-- Underlying ordered list of edges of an endpoint-indexed raw path. -/
def toList {r s : E.Vertex} : E.RawPath r s → List E.Edge
  | .vertex _ => []
  | .cons e μ => e :: μ.toList

/-- Additive extension of an integer-valued edge weight to an endpoint-indexed raw path. -/
def weight (f : E.Edge → ℤ) {r s : E.Vertex} : E.RawPath r s → ℤ
  | .vertex _ => 0
  | .cons e μ => f e + μ.weight f

private lemma append_vertex {r s : E.Vertex} (p : E.RawPath r s) : p.append (.vertex s) = p := by
  induction p with
  | vertex _ => rfl
  | cons e _ ih => exact congrArg (RawPath.cons e) ih

private lemma append_assoc {r m₁ m₂ s : E.Vertex}
    (p : E.RawPath r m₁) (q : E.RawPath m₁ m₂) (t : E.RawPath m₂ s) :
    (p.append q).append t = p.append (q.append t) := by
  induction p with
  | vertex _ => rfl
  | cons e _ ih => exact congrArg (RawPath.cons e) (ih q)

end RawPath

/-- A finite path `μ ∈ E*` on a directed graph `E`, bundling its range vertex, source vertex, and
underlying composable edge sequence. -/
structure Path (E : DirectedGraph.{u}) : Type u where
  /-- Range vertex `r(μ)` of the finite path. -/
  range : E.Vertex
  /-- Source vertex `s(μ)` of the finite path. -/
  source : E.Vertex
  /-- Underlying endpoint-indexed raw path from `source` to `range`. -/
  raw : E.RawPath range source

namespace Path

variable {E : DirectedGraph.{u}}

/-- The length-zero trivial path `v ∈ E⁰` with range `v` and source `v`. -/
def vertex (v : E.Vertex) : E.Path := ⟨v, v, .vertex v⟩

@[simp, grind =] lemma range_vertex (v : E.Vertex) : (vertex v).range = v := rfl

@[simp, grind =] lemma source_vertex (v : E.Vertex) : (vertex v).source = v := rfl

/-- Prepending an edge `e` to a finite path `μ` when `E.source e = μ.range`. -/
def cons (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) : E.Path :=
  ⟨E.range e, μ.source, .cons e (h.symm ▸ μ.raw)⟩

@[simp, grind =] lemma range_cons (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    (cons e μ h).range = E.range e := rfl

@[simp, grind =] lemma source_cons (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    (cons e μ h).source = μ.source := rfl

/-- A single edge `e ∈ E¹` viewed as a finite path of length `1`. -/
def single (e : E.Edge) : E.Path :=
  cons e (vertex (E.source e)) (range_vertex (E.source e)).symm

@[simp, grind =] lemma range_single (e : E.Edge) : (single e).range = E.range e := rfl

@[simp, grind =] lemma source_single (e : E.Edge) : (single e).source = E.source e := rfl

/-- Length `|μ| ∈ ℕ` of a finite path `μ`. -/
def length (μ : E.Path) : ℕ := μ.raw.length

/-- Concatenation `μ ν` of two finite paths `μ, ν ∈ E*` satisfying `μ.source = ν.range`. -/
def append (μ ν : E.Path) (h : μ.source = ν.range) : E.Path :=
  ⟨μ.range, ν.source, μ.raw.append (h.symm ▸ ν.raw)⟩

@[simp, grind =] lemma range_append (μ ν : E.Path) (h : μ.source = ν.range) :
    (μ.append ν h).range = μ.range := rfl

@[simp, grind =] lemma source_append (μ ν : E.Path) (h : μ.source = ν.range) :
    (μ.append ν h).source = ν.source := rfl

/-- Appending a single edge `e` at the source end of a finite path `μ` when
`μ.source = E.range e`. -/
def snoc (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) : E.Path :=
  μ.append (single e) (h.trans (range_single e).symm)

lemma snoc_def (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) :
    μ.snoc e h = μ.append (single e) (h.trans (range_single e).symm) := rfl

/-- Structural induction on finite paths: every path in `E` is either a vertex path `vertex v`
or a composite path `cons e μ h`. -/
theorem inductionOn {motive : E.Path → Prop} (μ : E.Path)
    (vertex : ∀ v : E.Vertex, motive (Path.vertex v))
    (cons : ∀ (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range),
      motive μ → motive (Path.cons e μ h)) :
    motive μ := by
  rcases μ with ⟨r, s, raw⟩
  induction raw with
  | vertex v => exact vertex v
  | cons e q ih => exact cons e ⟨E.source e, _, q⟩ rfl ih

/-- Underlying ordered list of edges of a finite path `μ`. -/
def toList (μ : E.Path) : List E.Edge := μ.raw.toList

@[simp, grind =] lemma toList_vertex (v : E.Vertex) : (vertex v : E.Path).toList = [] := rfl

@[simp, grind =] lemma toList_cons (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    (cons e μ h).toList = e :: μ.toList := by
  rcases μ with ⟨_, _, _⟩
  cases h
  rfl

/-- Two finite paths are equal if and only if they have the same range vertex and the same
ordered list of edges. -/
theorem eq_iff_range_eq_and_toList_eq {μ₁ μ₂ : E.Path} :
    μ₁ = μ₂ ↔ μ₁.range = μ₂.range ∧ μ₁.toList = μ₂.toList := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, ?_⟩
  induction μ₁ using Path.inductionOn generalizing μ₂ with
  | vertex v₁ =>
    induction μ₂ using Path.inductionOn with
    | vertex v₂ =>
      rintro ⟨h, _⟩
      exact congrArg vertex (by simpa using h)
    | cons _ _ _ _ =>
      rintro ⟨_, hlist⟩
      simp at hlist
  | cons e₁ ν₁ h₁ ih =>
    induction μ₂ using Path.inductionOn with
    | vertex _ =>
      rintro ⟨_, hlist⟩
      simp at hlist
    | cons e₂ ν₂ h₂ _ =>
      rintro ⟨_, hlist⟩
      simp only [toList_cons, List.cons.injEq] at hlist
      rcases hlist with ⟨rfl, htail⟩
      have hν : ν₁ = ν₂ := ih ⟨h₁.symm.trans h₂, htail⟩
      subst hν
      rfl

/-- Equality of finite paths is decidable whenever vertex and edge equalities are decidable. -/
instance instDecidableEq [DecidableEq E.Vertex] [DecidableEq E.Edge] : DecidableEq E.Path :=
  fun μ₁ μ₂ ↦ decidable_of_iff (μ₁.range = μ₂.range ∧ μ₁.toList = μ₂.toList)
    eq_iff_range_eq_and_toList_eq.symm

@[simp, grind =] lemma length_vertex (v : E.Vertex) : (vertex v).length = 0 := rfl

@[simp, grind =] lemma length_cons (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    (cons e μ h).length = μ.length + 1 := by
  rcases μ with ⟨_, _, _⟩
  cases h
  rfl

@[simp, grind =] lemma length_single (e : E.Edge) : (single e).length = 1 := rfl

@[simp, grind =]
lemma cons_vertex (e : E.Edge) (v : E.Vertex) (h : E.source e = (vertex v).range) :
    cons e (vertex v) h = single e := by
  have hv : E.source e = v := h
  subst hv
  rfl

@[simp, grind =] lemma range_snoc (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) :
    (μ.snoc e h).range = μ.range := rfl

@[simp, grind =] lemma source_snoc (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) :
    (μ.snoc e h).source = E.source e := rfl

@[simp, grind =]
lemma vertex_append (v : E.Vertex) (ν : E.Path) (h : (vertex v).source = ν.range) :
    (vertex v).append ν h = ν := by
  rcases ν with ⟨r, _, _⟩
  have hv : v = r := h
  subst hv
  rfl

@[simp, grind =]
lemma append_vertex (μ : E.Path) (v : E.Vertex) (h : μ.source = (vertex v).range) :
    μ.append (vertex v) h = μ := by
  rcases μ with ⟨r, s, raw⟩
  have hs : s = v := h
  subst hs
  exact congrArg (Path.mk r s) (RawPath.append_vertex raw)

@[simp, grind =]
lemma cons_append (e : E.Edge) (μ ν : E.Path) (h₁ : E.source e = μ.range)
    (h₂ : (cons e μ h₁).source = ν.range) :
    (cons e μ h₁).append ν h₂ =
      cons e (μ.append ν ((source_cons e μ h₁).symm.trans h₂))
        (h₁.trans (range_append μ ν ((source_cons e μ h₁).symm.trans h₂)).symm) := by
  rcases μ with ⟨r₁, s₁, _⟩
  rcases ν with ⟨r₂, _, _⟩
  have hs : E.source e = r₁ := h₁
  have hr : s₁ = r₂ := h₂
  subst hs hr
  rfl

@[simp, grind =]
lemma single_append (e : E.Edge) (ν : E.Path) (h : (single e).source = ν.range) :
    (single e).append ν h = cons e ν ((source_single e).symm.trans h) := by
  rcases ν with ⟨r, _, _⟩
  have hr : E.source e = r := h
  subst hr
  rfl

@[simp, grind =]
lemma length_append (μ ν : E.Path) (h : μ.source = ν.range) :
    (μ.append ν h).length = μ.length + ν.length := by
  induction μ using Path.inductionOn with
  | vertex v => rw [vertex_append, length_vertex, Nat.zero_add]
  | cons e μ' h₁ ih => rw [cons_append, length_cons, length_cons, ih, Nat.succ_add]

@[simp, grind =]
lemma length_snoc (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) :
    (μ.snoc e h).length = μ.length + 1 := by
  rw [snoc_def, length_append, length_single]

/-- Path concatenation is associative whenever intermediate sources and ranges agree. -/
@[simp, grind =]
theorem append_assoc (μ ν η : E.Path) (h₁ : μ.source = ν.range)
    (h₂ : (μ.append ν h₁).source = η.range) :
    (μ.append ν h₁).append η h₂ =
      μ.append (ν.append η ((source_append μ ν h₁).symm.trans h₂))
        (h₁.trans (range_append ν η ((source_append μ ν h₁).symm.trans h₂)).symm) := by
  rcases μ with ⟨r₁, s₁, p⟩
  rcases ν with ⟨r₂, s₂, q⟩
  rcases η with ⟨r₃, s₃, t⟩
  have hs₁ : s₁ = r₂ := h₁
  have hs₂ : s₂ = r₃ := h₂
  subst hs₁ hs₂
  exact congrArg (Path.mk r₁ s₃) (RawPath.append_assoc p q t)

/-- The vertex-path constructor `Path.vertex` is injective. -/
theorem vertex_injective : Function.Injective (vertex (E := E)) :=
  fun _ _ h ↦ congrArg Path.range h

@[simp, grind =] lemma vertex_inj {u v : E.Vertex} : (vertex u : E.Path) = vertex v ↔ u = v :=
  vertex_injective.eq_iff

/-- Prepending an edge via `Path.cons` uniquely determines both the head edge and the tail path. -/
@[simp, grind =]
theorem cons_eq_cons_iff {e₁ e₂ : E.Edge} {μ₁ μ₂ : E.Path}
    {h₁ : E.source e₁ = μ₁.range} {h₂ : E.source e₂ = μ₂.range} :
    cons e₁ μ₁ h₁ = cons e₂ μ₂ h₂ ↔ e₁ = e₂ ∧ μ₁ = μ₂ := by
  constructor
  · intro h
    have hlist : (cons e₁ μ₁ h₁).toList = (cons e₂ μ₂ h₂).toList := congrArg toList h
    simp only [toList_cons, List.cons.injEq] at hlist
    rcases hlist with ⟨rfl, htail⟩
    exact ⟨rfl, eq_iff_range_eq_and_toList_eq.mpr ⟨h₁.symm.trans h₂, htail⟩⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The single-edge path constructor `Path.single` is injective. -/
theorem single_injective : Function.Injective (single (E := E)) :=
  fun _ _ h ↦ (cons_eq_cons_iff.mp h).1

@[simp, grind =] lemma single_inj {e₁ e₂ : E.Edge} : (single e₁ : E.Path) = single e₂ ↔ e₁ = e₂ :=
  single_injective.eq_iff

@[simp]
lemma vertex_ne_cons (v : E.Vertex) (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    vertex v ≠ cons e μ h := by
  intro heq
  have hlen := congrArg length heq
  simp at hlen

@[simp]
lemma cons_ne_vertex (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) (v : E.Vertex) :
    cons e μ h ≠ vertex v :=
  (vertex_ne_cons v e μ h).symm

/-- A finite path has length `0` if and only if it is the vertex path at its range. -/
@[simp, grind =]
theorem length_eq_zero_iff {μ : E.Path} : μ.length = 0 ↔ μ = vertex μ.range := by
  induction μ using Path.inductionOn with
  | vertex _ => simp
  | cons _ _ _ _ => simp

/-- Any finite path of length `0` is equal to `vertex v` for some vertex `v`. -/
lemma exists_eq_vertex_of_length_eq_zero {μ : E.Path} (hμ : μ.length = 0) :
    ∃ v : E.Vertex, μ = vertex v :=
  ⟨μ.range, length_eq_zero_iff.mp hμ⟩

/-- Every finite path of nonzero length decomposes into a head edge followed by a tail path. -/
theorem exists_cons_of_length_ne_zero {μ : E.Path} (hμ : μ.length ≠ 0) :
    ∃ (e : E.Edge) (μ' : E.Path) (h : E.source e = μ'.range), μ = cons e μ' h := by
  induction μ using Path.inductionOn with
  | vertex v => exact absurd (length_vertex v) hμ
  | cons e μ' h _ => exact ⟨e, μ', h, rfl⟩

/-- Every finite path of nonzero length decomposes into an initial prefix followed by a final
single-edge step. -/
theorem exists_append_single_of_length_ne_zero {μ : E.Path} (hμ : μ.length ≠ 0) :
    ∃ (μ' : E.Path) (e : E.Edge) (h : μ'.source = (single e).range),
      μ = μ'.append (single e) h ∧ μ'.length + 1 = μ.length := by
  induction μ using Path.inductionOn with
  | vertex v => exact absurd (length_vertex v) hμ
  | cons e₁ ν h₁ ih =>
    by_cases hν : ν.length = 0
    · obtain ⟨v, rfl⟩ := exists_eq_vertex_of_length_eq_zero hν
      refine ⟨vertex (E.range e₁), e₁, (source_vertex _).trans (range_single e₁).symm, ?_, by simp⟩
      rw [vertex_append, cons_vertex]
    · obtain ⟨μ'', e, h', rfl, hlen⟩ := ih hν
      have h₁' : E.source e₁ = μ''.range := h₁
      have h'' : (cons e₁ μ'' h₁').source = (single e).range := h'
      refine ⟨cons e₁ μ'' h₁', e, h'', ?_, ?_⟩
      · exact (cons_append e₁ μ'' (single e) h₁' h'').symm
      · rw [length_cons, hlen, length_cons]

/-- `Path.snoc` form of the tail-edge decomposition for finite paths of nonzero length. -/
theorem exists_snoc_of_length_ne_zero {μ : E.Path} (hμ : μ.length ≠ 0) :
    ∃ (μ' : E.Path) (e : E.Edge) (h : μ'.source = E.range e),
      μ = μ'.snoc e h ∧ μ'.length + 1 = μ.length := by
  obtain ⟨μ', e, h, hμ_eq, hlen⟩ := exists_append_single_of_length_ne_zero hμ
  exact ⟨μ', e, h.trans (range_single e), hμ_eq, hlen⟩

/-! ### Cancellation, Prefix Partial Order, Rigidity, and Bounded-Length Finiteness -/

/-- Left cancellation for path concatenation: `μ α = μ β ↔ α = β`. -/
@[simp, grind =]
theorem append_right_inj {μ α β : E.Path} {h₁ : μ.source = α.range} {h₂ : μ.source = β.range} :
    μ.append α h₁ = μ.append β h₂ ↔ α = β := by
  constructor
  · induction μ using Path.inductionOn with
    | vertex v =>
      rw [vertex_append, vertex_append]
      exact id
    | cons e μ' hμ ih =>
      rw [cons_append, cons_append, cons_eq_cons_iff]
      exact fun h ↦ ih h.2
  · rintro rfl
    rfl

/-- Right cancellation for path concatenation: `α μ = β μ ↔ α = β`. -/
@[simp, grind =]
theorem append_left_inj {α β μ : E.Path} {h₁ : α.source = μ.range} {h₂ : β.source = μ.range} :
    α.append μ h₁ = β.append μ h₂ ↔ α = β := by
  constructor
  · intro h
    have hlen : α.length = β.length := by
      have htot := congrArg length h
      rw [length_append, length_append] at htot
      exact Nat.add_right_cancel htot
    induction α using Path.inductionOn generalizing β with
    | vertex u =>
      rw [length_vertex] at hlen
      obtain ⟨v, rfl⟩ := exists_eq_vertex_of_length_eq_zero hlen.symm
      exact congrArg vertex (congrArg Path.range h)
    | cons e₁ α' hα₁ ih =>
      have hβ_ne : β.length ≠ 0 := by
        rw [← hlen, length_cons]
        exact Nat.succ_ne_zero _
      obtain ⟨e₂, β', hβ₂, rfl⟩ := exists_cons_of_length_ne_zero hβ_ne
      rw [cons_append, cons_append, cons_eq_cons_iff] at h
      rcases h with ⟨rfl, htail⟩
      rw [length_cons, length_cons] at hlen
      have hαβ : α' = β' := ih htail (Nat.succ.inj hlen)
      subst hαβ
      rfl
  · rintro rfl
    rfl

/-- A finite path `μ` is a prefix of `ν` if `ν = μ α` for some composable suffix `α ∈ E*`. -/
def IsPrefix (μ ν : E.Path) : Prop :=
  ∃ (α : E.Path) (h : μ.source = α.range), ν = μ.append α h

lemma isPrefix_def (μ ν : E.Path) :
    μ.IsPrefix ν ↔ ∃ (α : E.Path) (h : μ.source = α.range), ν = μ.append α h := Iff.rfl

/-- Every finite path is a prefix of itself. -/
@[refl]
theorem IsPrefix.refl (μ : E.Path) : μ.IsPrefix μ :=
  ⟨vertex μ.source, (range_vertex μ.source).symm,
    (append_vertex μ μ.source (range_vertex μ.source).symm).symm⟩

/-- The prefix relation on finite paths is transitive. -/
theorem IsPrefix.trans {μ ν η : E.Path} (h₁ : μ.IsPrefix ν) (h₂ : ν.IsPrefix η) :
    μ.IsPrefix η := by
  rcases h₁ with ⟨α, hα, rfl⟩
  rcases h₂ with ⟨β, hβ, rfl⟩
  exact ⟨α.append β hβ, hα.trans (range_append α β hβ).symm, append_assoc μ α β hα hβ⟩

/-- Any prefix of `ν` has the same range vertex as `ν`. -/
theorem IsPrefix.range_eq {μ ν : E.Path} (h : μ.IsPrefix ν) : μ.range = ν.range := by
  rcases h with ⟨_, _, rfl⟩
  rfl

/-- Any prefix of `ν` has length at most `ν.length`. -/
theorem IsPrefix.length_le {μ ν : E.Path} (h : μ.IsPrefix ν) : μ.length ≤ ν.length := by
  rcases h with ⟨α, hα, rfl⟩
  rw [length_append]
  exact Nat.le_add_right _ _

/-- Equal-length prefix rigidity: if `μ` is a prefix of `ν` and `μ.length = ν.length`,
then `μ = ν`. -/
theorem eq_of_isPrefix_of_length_eq {μ ν : E.Path} (h : μ.IsPrefix ν)
    (hlen : μ.length = ν.length) : μ = ν := by
  rcases h with ⟨α, hα, rfl⟩
  rw [length_append] at hlen
  have hα0 : α.length = 0 := by omega
  obtain ⟨v, rfl⟩ := exists_eq_vertex_of_length_eq_zero hα0
  exact (append_vertex μ v hα).symm

/-- Antisymmetry of the prefix partial order on finite paths. -/
theorem IsPrefix.antisymm {μ ν : E.Path} (h₁ : μ.IsPrefix ν) (h₂ : ν.IsPrefix μ) : μ = ν :=
  eq_of_isPrefix_of_length_eq h₁ (Nat.le_antisymm h₁.length_le h₂.length_le)

/-- Every path `μ` is a prefix of any concatenation `μ.append ν h`. -/
theorem isPrefix_append (μ ν : E.Path) (h : μ.source = ν.range) :
    μ.IsPrefix (μ.append ν h) :=
  ⟨ν, h, rfl⟩

@[simp, grind =]
lemma vertex_isPrefix_iff {v : E.Vertex} {ν : E.Path} :
    (vertex v).IsPrefix ν ↔ v = ν.range :=
  ⟨fun h ↦ (range_vertex v).symm.trans h.range_eq,
   fun h ↦ ⟨ν, (source_vertex v).trans h, (vertex_append v ν ((source_vertex v).trans h)).symm⟩⟩

@[simp, grind =]
lemma isPrefix_vertex_iff {μ : E.Path} {v : E.Vertex} :
    μ.IsPrefix (vertex v) ↔ μ = vertex v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsPrefix.refl _⟩
  have hlen : μ.length = 0 := Nat.le_zero.mp (h.length_le.trans_eq (length_vertex v))
  obtain ⟨u, rfl⟩ := exists_eq_vertex_of_length_eq_zero hlen
  exact congrArg vertex h.range_eq

@[simp, grind =]
lemma cons_isPrefix_cons_iff {e₁ e₂ : E.Edge} {μ₁ μ₂ : E.Path}
    {h₁ : E.source e₁ = μ₁.range} {h₂ : E.source e₂ = μ₂.range} :
    (cons e₁ μ₁ h₁).IsPrefix (cons e₂ μ₂ h₂) ↔ e₁ = e₂ ∧ μ₁.IsPrefix μ₂ := by
  constructor
  · rintro ⟨α, hα, heq⟩
    rw [cons_append, cons_eq_cons_iff] at heq
    exact ⟨heq.1.symm, α, (source_cons e₁ μ₁ h₁).symm.trans hα, heq.2⟩
  · rintro ⟨rfl, α, hα, rfl⟩
    exact ⟨α, (source_cons e₁ μ₁ h₁).trans hα, (cons_append e₁ μ₁ α h₁ _).symm⟩

@[simp, grind =]
lemma append_isPrefix_append_iff {μ α β : E.Path}
    {h₁ : μ.source = α.range} {h₂ : μ.source = β.range} :
    (μ.append α h₁).IsPrefix (μ.append β h₂) ↔ α.IsPrefix β := by
  constructor
  · rintro ⟨γ, hγ, heq⟩
    rw [append_assoc, append_right_inj] at heq
    exact ⟨γ, (source_append μ α h₁).symm.trans hγ, heq⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, (source_append μ α h₁).trans hγ, (append_assoc μ α γ h₁ _).symm⟩

private lemma cons_isPrefix_iff {e : E.Edge} {μ ξ : E.Path} {h : E.source e = μ.range} :
    (cons e μ h).IsPrefix ξ ↔
      ∃ (ξ' : E.Path) (hξ : E.source e = ξ'.range), ξ = cons e ξ' hξ ∧ μ.IsPrefix ξ' := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨μ.append α ((source_cons e μ h).symm.trans hα),
      h.trans (range_append μ α _).symm, cons_append e μ α h hα, α, _, rfl⟩
  · rintro ⟨ξ', hξ, rfl, hpre⟩
    exact cons_isPrefix_cons_iff.mpr ⟨rfl, hpre⟩

/-- Prefix comparison dichotomy: for any two finite paths `μ, ν ∈ E*`, either `μ` is a prefix of
`ν`, `ν` is a prefix of `μ`, or no finite path in `E*` has both `μ` and `ν` as prefixes. -/
theorem isPrefix_or_isPrefix_or_not_exists_common_ext (μ ν : E.Path) :
    μ.IsPrefix ν ∨ ν.IsPrefix μ ∨ ¬ ∃ ξ : E.Path, μ.IsPrefix ξ ∧ ν.IsPrefix ξ := by
  induction μ using Path.inductionOn generalizing ν with
  | vertex u =>
    by_cases hu : u = ν.range
    · exact Or.inl (vertex_isPrefix_iff.mpr hu)
    · refine Or.inr (Or.inr ?_)
      rintro ⟨ξ, h₁, h₂⟩
      exact hu (h₁.range_eq.trans h₂.range_eq.symm)
  | cons e₁ μ' h₁ ih =>
    induction ν using Path.inductionOn with
    | vertex v =>
      by_cases hv : v = E.range e₁
      · exact Or.inr (Or.inl (vertex_isPrefix_iff.mpr hv))
      · refine Or.inr (Or.inr ?_)
        rintro ⟨ξ, hμξ, hνξ⟩
        exact hv (hνξ.range_eq.trans hμξ.range_eq.symm)
    | cons e₂ ν' h₂ _ =>
      by_cases he : e₁ = e₂
      · subst he
        rcases ih ν' with hpre | hpre | hdisj
        · exact Or.inl (cons_isPrefix_cons_iff.mpr ⟨rfl, hpre⟩)
        · exact Or.inr (Or.inl (cons_isPrefix_cons_iff.mpr ⟨rfl, hpre⟩))
        · refine Or.inr (Or.inr ?_)
          rintro ⟨ξ, hμξ, hνξ⟩
          obtain ⟨ξ', hξ', rfl, hμ'⟩ := cons_isPrefix_iff.mp hμξ
          exact hdisj ⟨ξ', hμ', (cons_isPrefix_cons_iff.mp hνξ).2⟩
      · refine Or.inr (Or.inr ?_)
        rintro ⟨ξ, hμξ, hνξ⟩
        obtain ⟨ξ₁, hξ₁, rfl, _⟩ := cons_isPrefix_iff.mp hμξ
        exact he (cons_isPrefix_cons_iff.mp hνξ).1.symm

@[simp, grind =]
lemma snoc_eq_snoc_iff {μ₁ μ₂ : E.Path} {e₁ e₂ : E.Edge}
    {h₁ : μ₁.source = E.range e₁} {h₂ : μ₂.source = E.range e₂} :
    μ₁.snoc e₁ h₁ = μ₂.snoc e₂ h₂ ↔ μ₁ = μ₂ ∧ e₁ = e₂ := by
  constructor
  · intro h
    have hlen : μ₁.length = μ₂.length := by simpa using congrArg length h
    have hp₁ : μ₁.IsPrefix (μ₁.snoc e₁ h₁) :=
      isPrefix_append μ₁ (single e₁) (h₁.trans (range_single e₁).symm)
    have hp₂ : μ₂.IsPrefix (μ₁.snoc e₁ h₁) :=
      h ▸ isPrefix_append μ₂ (single e₂) (h₂.trans (range_single e₂).symm)
    have hμ : μ₁ = μ₂ := by
      rcases isPrefix_or_isPrefix_or_not_exists_common_ext μ₁ μ₂ with hp | hp | hno
      · exact eq_of_isPrefix_of_length_eq hp hlen
      · exact (eq_of_isPrefix_of_length_eq hp hlen.symm).symm
      · exact absurd ⟨μ₁.snoc e₁ h₁, hp₁, hp₂⟩ hno
    subst hμ
    rw [snoc_def, snoc_def, append_right_inj, single_inj] at h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Source-ending prefix rigidity: if `μ.source` is a source in `E` and `μ` is a prefix of `ν`,
then `μ = ν`. -/
theorem eq_of_isPrefix_of_isSource {μ ν : E.Path} (hsrc : E.IsSource μ.source)
    (hpre : μ.IsPrefix ν) : μ = ν := by
  rcases hpre with ⟨α, hα, rfl⟩
  by_cases hlen : α.length = 0
  · obtain ⟨v, rfl⟩ := exists_eq_vertex_of_length_eq_zero hlen
    exact (append_vertex μ v hα).symm
  · obtain ⟨e, α', he, hα_eq⟩ := exists_cons_of_length_ne_zero hlen
    have hrange : E.range e = μ.source := by rw [hα, hα_eq, range_cons]
    exact absurd hrange (isSource_iff.mp hsrc e)

/-- If `E` has finitely many vertices and edges and every finite path in `E` has length bounded
by `N`, then `E.Path` is finite. -/
theorem finite_path_of_length_le {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (N : ℕ) (hN : ∀ μ : E.Path, μ.length ≤ N) : Finite E.Path := by
  have hS : ∀ n : ℕ, {μ : E.Path | μ.length ≤ n}.Finite := by
    classical
    intro n
    induction n with
    | zero =>
      refine ((Set.toFinite (Set.univ : Set E.Vertex)).image (vertex (E := E))).subset ?_
      intro μ hμ
      obtain ⟨v, rfl⟩ := exists_eq_vertex_of_length_eq_zero (Nat.le_zero.mp hμ)
      exact ⟨v, trivial, rfl⟩
    | succ n ih =>
      let step : E.Edge × E.Path → E.Path := fun p ↦
        if h : E.source p.1 = p.2.range then cons p.1 p.2 h else vertex (E.range p.1)
      have hprod : ((Set.univ : Set E.Edge) ×ˢ {μ : E.Path | μ.length ≤ n}).Finite :=
        Set.Finite.prod (Set.toFinite (Set.univ : Set E.Edge)) ih
      refine (ih.union (hprod.image step)).subset ?_
      intro μ hμ
      by_cases h0 : μ.length = 0
      · exact Or.inl (show μ.length ≤ n by omega)
      · obtain ⟨e, μ', he, rfl⟩ := exists_cons_of_length_ne_zero h0
        have hle : μ'.length ≤ n := by
          change (cons e μ' he).length ≤ n + 1 at hμ
          rw [length_cons] at hμ
          omega
        exact Or.inr ⟨(e, μ'), ⟨trivial, hle⟩, by simp [step, he]⟩
  exact Set.finite_univ_iff.mp ((hS N).subset fun μ _ ↦ hN μ)

/-! ### Additive Edge Weights on Finite Paths -/

/-- Additive extension `f̃ : E* → ℤ` of an integer-valued edge weight `f : E¹ → ℤ`, assigning `0`
to vertex paths and summing `f` along the edges of composite paths. -/
def weight (f : E.Edge → ℤ) (μ : E.Path) : ℤ := μ.raw.weight f

@[simp, grind =] lemma weight_vertex (f : E.Edge → ℤ) (v : E.Vertex) :
    (vertex v).weight f = 0 := rfl

@[simp, grind =]
lemma weight_cons (f : E.Edge → ℤ) (e : E.Edge) (μ : E.Path) (h : E.source e = μ.range) :
    (cons e μ h).weight f = f e + μ.weight f := by
  rcases μ with ⟨_, _, _⟩
  cases h
  rfl

@[simp, grind =] lemma weight_single (f : E.Edge → ℤ) (e : E.Edge) :
    (single e).weight f = f e := by
  change (cons e (vertex (E.source e)) (range_vertex (E.source e)).symm).weight f = f e
  rw [weight_cons, weight_vertex, Int.add_zero]

@[simp, grind =]
lemma weight_append (f : E.Edge → ℤ) (μ ν : E.Path) (h : μ.source = ν.range) :
    (μ.append ν h).weight f = μ.weight f + ν.weight f := by
  induction μ using Path.inductionOn with
  | vertex v => rw [vertex_append, weight_vertex, Int.zero_add]
  | cons e μ' h₁ ih => rw [cons_append, weight_cons, weight_cons, ih, Int.add_assoc]

@[simp, grind =]
lemma weight_snoc (f : E.Edge → ℤ) (μ : E.Path) (e : E.Edge) (h : μ.source = E.range e) :
    (μ.snoc e h).weight f = μ.weight f + f e := by
  rw [snoc_def, weight_append, weight_single]

@[simp, grind =] lemma weight_zero (μ : E.Path) : μ.weight (0 : E.Edge → ℤ) = 0 := by
  induction μ using Path.inductionOn with
  | vertex _ => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] lemma weight_add (f g : E.Edge → ℤ) (μ : E.Path) :
    μ.weight (f + g) = μ.weight f + μ.weight g := by
  induction μ using Path.inductionOn with
  | vertex _ => simp
  | cons _ _ _ ih =>
    rw [weight_cons, weight_cons, weight_cons, Pi.add_apply, ih]
    omega

@[simp, grind =] lemma weight_const_one (μ : E.Path) :
    μ.weight (fun _ ↦ (1 : ℤ)) = (μ.length : ℤ) := by
  induction μ using Path.inductionOn with
  | vertex _ => rfl
  | cons _ _ _ ih =>
    rw [weight_cons, length_cons, ih]
    omega

end Path

/-! ### One-Sided Infinite Paths and the Boundary Path Space $\partial E^*$ -/

/-- One-sided infinite composable edge paths `ω = e₀ e₁ e₂ ⋯` on `E` satisfying
`E.source (ω n) = E.range (ω (n + 1))` for all `n : ℕ`. -/
def InfinitePath (E : DirectedGraph.{u}) : Type u :=
  {ω : ℕ → E.Edge // ∀ n, E.source (ω n) = E.range (ω (n + 1))}

namespace InfinitePath

variable {E : DirectedGraph.{u}}

/-- Two infinite paths are equal if and only if they have the same edge at every index. -/
@[ext]
theorem ext {ω₁ ω₂ : E.InfinitePath} (h : ∀ n, ω₁.val n = ω₂.val n) : ω₁ = ω₂ :=
  Subtype.ext (funext h)

/-- Range vertex `r(ω) = r(ω₀)` of a one-sided infinite path `ω`. -/
def range (ω : E.InfinitePath) : E.Vertex := E.range (ω.val 0)

lemma range_def (ω : E.InfinitePath) : ω.range = E.range (ω.val 0) := rfl

/-- Prepending an edge `e` to an infinite path `ω` when `E.source e = ω.range`. -/
def prepend (e : E.Edge) (ω : E.InfinitePath) (h : E.source e = ω.range) : E.InfinitePath :=
  ⟨fun n ↦ match n with | 0 => e | m + 1 => ω.val m,
   fun n ↦ match n with | 0 => h | m + 1 => ω.property m⟩

/-- Shifting an infinite path `e₀ e₁ e₂ ⋯` to its tail `e₁ e₂ ⋯`. -/
def tail (ω : E.InfinitePath) : E.InfinitePath :=
  ⟨fun n ↦ ω.val (n + 1), fun n ↦ ω.property (n + 1)⟩

@[simp, grind =]
lemma range_prepend (e : E.Edge) (ω : E.InfinitePath) (h : E.source e = ω.range) :
    (prepend e ω h).range = E.range e := rfl

@[simp, grind =]
lemma tail_prepend (e : E.Edge) (ω : E.InfinitePath) (h : E.source e = ω.range) :
    (prepend e ω h).tail = ω :=
  ext fun _ ↦ rfl

@[simp, grind =] lemma range_tail (ω : E.InfinitePath) : ω.tail.range = E.source (ω.val 0) :=
  (ω.property 0).symm

@[simp, grind =]
lemma prepend_eq_prepend_iff {e₁ e₂ : E.Edge} {ω₁ ω₂ : E.InfinitePath}
    {h₁ : E.source e₁ = ω₁.range} {h₂ : E.source e₂ = ω₂.range} :
    prepend e₁ ω₁ h₁ = prepend e₂ ω₂ h₂ ↔ e₁ = e₂ ∧ ω₁ = ω₂ := by
  refine ⟨fun h ↦ ⟨congrArg (fun η : E.InfinitePath ↦ η.val 0) h, ?_⟩, ?_⟩
  · simpa using congrArg tail h
  · rintro ⟨rfl, rfl⟩
    rfl

end InfinitePath

/-- The boundary path space `∂E*` of a directed graph `E`, defined as the disjoint union of all
finite paths whose source is a source vertex in `E` and all one-sided infinite paths in `E`. -/
def BoundaryPath (E : DirectedGraph.{u}) : Type u :=
  {μ : E.Path // E.IsSource μ.source} ⊕ E.InfinitePath

namespace BoundaryPath

variable {E : DirectedGraph.{u}}

/-- Range vertex `r(ω) ∈ E⁰` of a boundary path `ω ∈ ∂E*`. -/
def range : E.BoundaryPath → E.Vertex
  | .inl μ => μ.val.range
  | .inr ω => ω.range

@[simp, grind =] lemma range_inl (μ : {μ : E.Path // E.IsSource μ.source}) :
    BoundaryPath.range (.inl μ : E.BoundaryPath) = μ.val.range := rfl

@[simp, grind =] lemma range_inr (ω : E.InfinitePath) :
    BoundaryPath.range (.inr ω : E.BoundaryPath) = ω.range := rfl

/-- Prepending an edge `e ∈ E¹` to a boundary path `ω ∈ ∂E*` satisfying `E.source e = ω.range`. -/
def prepend (e : E.Edge) : (ω : E.BoundaryPath) → E.source e = ω.range → E.BoundaryPath
  | .inl μ, h => .inl ⟨Path.cons e μ.val h, μ.property⟩
  | .inr ω, h => .inr (InfinitePath.prepend e ω h)

@[simp, grind =]
lemma range_prepend (e : E.Edge) (ω : E.BoundaryPath) (h : E.source e = ω.range) :
    (prepend e ω h).range = E.range e := by
  cases ω <;> rfl

/-- Prepending edges to boundary paths uniquely determines both the head edge and the tail
boundary path. -/
@[simp, grind =]
theorem prepend_eq_prepend_iff {e₁ e₂ : E.Edge} {ω₁ ω₂ : E.BoundaryPath}
    {h₁ : E.source e₁ = ω₁.range} {h₂ : E.source e₂ = ω₂.range} :
    prepend e₁ ω₁ h₁ = prepend e₂ ω₂ h₂ ↔ e₁ = e₂ ∧ ω₁ = ω₂ := by
  cases ω₁ with
  | inl μ₁ =>
    cases ω₂ with
    | inl μ₂ =>
      constructor
      · intro h
        injection h with hsub
        injection hsub with hcons
        obtain ⟨rfl, hμ⟩ := Path.cons_eq_cons_iff.mp hcons
        exact ⟨rfl, congrArg Sum.inl (Subtype.ext hμ)⟩
      · rintro ⟨rfl, h⟩
        injection h with hμ
        subst hμ
        rfl
    | inr _ => simp [prepend]
  | inr η₁ =>
    cases ω₂ with
    | inl _ => simp [prepend]
    | inr η₂ =>
      constructor
      · intro h
        injection h with hprep
        obtain ⟨rfl, hη⟩ := InfinitePath.prepend_eq_prepend_iff.mp hprep
        exact ⟨rfl, congrArg Sum.inr hη⟩
      · rintro ⟨rfl, h⟩
        injection h with hη
        subst hη
        rfl

/-- For a fixed edge `e`, prepending `e` to boundary paths is injective in the tail boundary
path `ω`. -/
theorem prepend_injective {e : E.Edge} {ω₁ ω₂ : E.BoundaryPath}
    {h₁ : E.source e = ω₁.range} {h₂ : E.source e = ω₂.range}
    (h : prepend e ω₁ h₁ = prepend e ω₂ h₂) : ω₁ = ω₂ :=
  (prepend_eq_prepend_iff.mp h).2

/-- Equality of prepended boundary paths forces equality of their head edges. -/
theorem eq_of_prepend_eq_prepend {e₁ e₂ : E.Edge} {ω₁ ω₂ : E.BoundaryPath}
    {h₁ : E.source e₁ = ω₁.range} {h₂ : E.source e₂ = ω₂.range}
    (h : prepend e₁ ω₁ h₁ = prepend e₂ ω₂ h₂) : e₁ = e₂ :=
  (prepend_eq_prepend_iff.mp h).1

/-- Every boundary path whose range vertex is not a source in `E` decomposes as `prepend e ω' h`
for a head edge `e` with `E.range e = ω.range`. -/
theorem exists_prepend_of_not_isSource {ω : E.BoundaryPath} (h : ¬ E.IsSource ω.range) :
    ∃ (e : E.Edge) (ω' : E.BoundaryPath) (he : E.source e = ω'.range),
      E.range e = ω.range ∧ ω = prepend e ω' he := by
  cases ω with
  | inl μ =>
    rcases μ with ⟨μ, hsrc⟩
    have hlen : μ.length ≠ 0 := by
      intro h0
      obtain ⟨v, rfl⟩ := Path.exists_eq_vertex_of_length_eq_zero h0
      exact h hsrc
    obtain ⟨e, μ', he, rfl⟩ := Path.exists_cons_of_length_ne_zero hlen
    exact ⟨e, .inl ⟨μ', hsrc⟩, he, rfl, rfl⟩
  | inr η =>
    refine ⟨η.val 0, .inr η.tail, η.property 0, rfl, ?_⟩
    apply congrArg Sum.inr
    ext n
    cases n <;> rfl

end BoundaryPath

/-- Every vertex `v` of a directed graph `E` is the range of at least one boundary path in
`E.BoundaryPath`. -/
theorem exists_boundaryPath_range {E : DirectedGraph.{u}} (v : E.Vertex) :
    ∃ ω : E.BoundaryPath, ω.range = v := by
  classical
  by_cases hfin : ∃ μ : E.Path, μ.range = v ∧ E.IsSource μ.source
  · obtain ⟨μ, hr, hsrc⟩ := hfin
    exact ⟨.inl ⟨μ, hsrc⟩, hr⟩
  · let Reach : E.Vertex → Prop := fun u ↦ ∃ μ : E.Path, μ.range = v ∧ μ.source = u
    have hnot_src : ∀ x : {u : E.Vertex // Reach u}, ∃ e : E.Edge, E.range e = x.val := by
      rintro ⟨u, μ, hr, rfl⟩
      rw [← not_isSource_iff]
      exact fun hsrc ↦ hfin ⟨μ, hr, hsrc⟩
    let nextEdge : {u : E.Vertex // Reach u} → E.Edge :=
      fun x ↦ Classical.choose (hnot_src x)
    have nextEdge_range : ∀ x : {u : E.Vertex // Reach u}, E.range (nextEdge x) = x.val :=
      fun x ↦ Classical.choose_spec (hnot_src x)
    let step : {u : E.Vertex // Reach u} → {u : E.Vertex // Reach u} :=
      fun x ↦ ⟨E.source (nextEdge x), by
        obtain ⟨μ, hr, hs⟩ := x.property
        exact ⟨μ.snoc (nextEdge x) (hs.trans (nextEdge_range x).symm), hr, rfl⟩⟩
    let xSeq : ℕ → {u : E.Vertex // Reach u} :=
      fun n ↦ Nat.rec ⟨v, Path.vertex v, rfl, rfl⟩ (fun _ y ↦ step y) n
    let ω : E.InfinitePath :=
      ⟨fun n ↦ nextEdge (xSeq n), fun n ↦ (nextEdge_range (xSeq (n + 1))).symm⟩
    exact ⟨.inr ω, nextEdge_range (xSeq 0)⟩

/-! ### Concrete Benchmark Directed Graphs -/

/-- The single-vertex edgeless directed graph `({•}, ∅)`, whose universal graph $C^*$-algebra is
isomorphic to `ℂ`. -/
def singleVertexGraph : DirectedGraph.{0} where
  Vertex := Unit
  Edge := Empty
  range := Empty.elim
  source := Empty.elim

/-- `singleVertexGraph` has a unique vertex. -/
instance instUniqueSingleVertexGraphVertex : Unique singleVertexGraph.Vertex :=
  inferInstanceAs (Unique Unit)

/-- Finite-type instance on the vertex type of `singleVertexGraph`. -/
instance instFintypeSingleVertexGraphVertex : Fintype singleVertexGraph.Vertex :=
  inferInstanceAs (Fintype Unit)

/-- Decidable equality on the vertex type of `singleVertexGraph`. -/
instance instDecidableEqSingleVertexGraphVertex : DecidableEq singleVertexGraph.Vertex :=
  inferInstanceAs (DecidableEq Unit)

/-- `singleVertexGraph` has no edges. -/
instance instIsEmptySingleVertexGraphEdge : IsEmpty singleVertexGraph.Edge :=
  inferInstanceAs (IsEmpty Empty)

/-- Finite-type instance on the edge type of `singleVertexGraph`. -/
instance instFintypeSingleVertexGraphEdge : Fintype singleVertexGraph.Edge :=
  inferInstanceAs (Fintype Empty)

/-- Decidable equality on the edge type of `singleVertexGraph`. -/
instance instDecidableEqSingleVertexGraphEdge : DecidableEq singleVertexGraph.Edge :=
  inferInstanceAs (DecidableEq Empty)

@[simp, grind =]
lemma singleVertexGraph_inEdges (v : singleVertexGraph.Vertex) :
    singleVertexGraph.inEdges v = ∅ := by
  ext e; exact e.elim

@[simp, grind =]
lemma singleVertexGraph_outEdges (v : singleVertexGraph.Vertex) :
    singleVertexGraph.outEdges v = ∅ := by
  ext e; exact e.elim

@[simp, grind =]
lemma singleVertexGraph_path_length (μ : singleVertexGraph.Path) : μ.length = 0 := by
  induction μ using Path.inductionOn with
  | vertex _ => rfl
  | cons e _ _ _ => exact e.elim

/-- Every vertex of `singleVertexGraph` is a source. -/
theorem singleVertexGraph_isSource (v : singleVertexGraph.Vertex) :
    singleVertexGraph.IsSource v := by simp

/-- Every vertex of `singleVertexGraph` is a sink. -/
theorem singleVertexGraph_isSink (v : singleVertexGraph.Vertex) :
    singleVertexGraph.IsSink v := by simp

/-- `singleVertexGraph` is row-finite. -/
theorem singleVertexGraph_isRowFinite : singleVertexGraph.IsRowFinite := isRowFinite_of_finite

/-- `singleVertexGraph` is countable. -/
theorem singleVertexGraph_isCountable : singleVertexGraph.IsCountable :=
  ⟨inferInstanceAs (Countable Unit), inferInstanceAs (Countable Empty)⟩

/-- The single-loop directed graph `({•}, {e}, r(e) = •, s(e) = •)`, whose universal graph
$C^*$-algebra is isomorphic to $C(\mathbb{T})$. -/
def singleLoopGraph : DirectedGraph.{0} where
  Vertex := Unit
  Edge := Unit
  range _ := ()
  source _ := ()

/-- `singleLoopGraph` has a unique vertex. -/
instance instUniqueSingleLoopGraphVertex : Unique singleLoopGraph.Vertex :=
  inferInstanceAs (Unique Unit)

/-- Finite-type instance on the vertex type of `singleLoopGraph`. -/
instance instFintypeSingleLoopGraphVertex : Fintype singleLoopGraph.Vertex :=
  inferInstanceAs (Fintype Unit)

/-- Decidable equality on the vertex type of `singleLoopGraph`. -/
instance instDecidableEqSingleLoopGraphVertex : DecidableEq singleLoopGraph.Vertex :=
  inferInstanceAs (DecidableEq Unit)

/-- `singleLoopGraph` has a unique loop edge. -/
instance instUniqueSingleLoopGraphEdge : Unique singleLoopGraph.Edge :=
  inferInstanceAs (Unique Unit)

/-- Finite-type instance on the edge type of `singleLoopGraph`. -/
instance instFintypeSingleLoopGraphEdge : Fintype singleLoopGraph.Edge :=
  inferInstanceAs (Fintype Unit)

/-- Decidable equality on the edge type of `singleLoopGraph`. -/
instance instDecidableEqSingleLoopGraphEdge : DecidableEq singleLoopGraph.Edge :=
  inferInstanceAs (DecidableEq Unit)

@[simp, grind =]
lemma singleLoopGraph_range (e : singleLoopGraph.Edge) : singleLoopGraph.range e = () := rfl

@[simp, grind =]
lemma singleLoopGraph_source (e : singleLoopGraph.Edge) : singleLoopGraph.source e = () := rfl

@[simp, grind =]
lemma singleLoopGraph_inEdges (v : singleLoopGraph.Vertex) :
    singleLoopGraph.inEdges v = Set.univ := by
  ext _; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩

@[simp, grind =]
lemma singleLoopGraph_outEdges (v : singleLoopGraph.Vertex) :
    singleLoopGraph.outEdges v = Set.univ := by
  ext _; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩

/-- The unique vertex of `singleLoopGraph` is not a source. -/
theorem singleLoopGraph_not_isSource (v : singleLoopGraph.Vertex) :
    ¬ singleLoopGraph.IsSource v :=
  not_isSource_iff.mpr ⟨(), Subsingleton.elim _ _⟩

/-- The unique vertex of `singleLoopGraph` is not a sink. -/
theorem singleLoopGraph_not_isSink (v : singleLoopGraph.Vertex) :
    ¬ singleLoopGraph.IsSink v :=
  not_isSink_iff.mpr ⟨(), Subsingleton.elim _ _⟩

/-- `singleLoopGraph` is row-finite. -/
theorem singleLoopGraph_isRowFinite : singleLoopGraph.IsRowFinite := isRowFinite_of_finite

/-- `singleLoopGraph` is countable. -/
theorem singleLoopGraph_isCountable : singleLoopGraph.IsCountable :=
  ⟨inferInstanceAs (Countable Unit), inferInstanceAs (Countable Unit)⟩

/-- The `n`-fold loop path on `singleLoopGraph`. -/
def singleLoopPath : ℕ → singleLoopGraph.Path
  | 0 => Path.vertex (() : singleLoopGraph.Vertex)
  | n + 1 => Path.cons (() : singleLoopGraph.Edge) (singleLoopPath n) (Subsingleton.elim _ _)

@[simp, grind =]
lemma singleLoopPath_length (n : ℕ) : (singleLoopPath n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (singleLoopPath n).length + 1 = n + 1
    rw [ih]

/-- Although `singleLoopGraph` has finitely many vertices and edges, its path space is infinite
(witnessing sharpness of the bounded-length hypothesis in `Path.finite_path_of_length_le`). -/
theorem not_finite_singleLoopGraph_path : ¬ Finite singleLoopGraph.Path := by
  intro hfin
  have hinj : Function.Injective singleLoopPath :=
    fun _ _ h ↦ by simpa using congrArg Path.length h
  have : Finite ℕ := @Finite.of_injective _ _ hfin singleLoopPath hinj
  exact not_finite ℕ

/-- The two-vertex edgeless directed graph `({false, true}, ∅)`, whose universal graph
$C^*$-algebra is isomorphic to `ℂ × ℂ`. -/
def twoVertexEdgelessGraph : DirectedGraph.{0} where
  Vertex := Bool
  Edge := Empty
  range := Empty.elim
  source := Empty.elim

/-- Finite-type instance on the vertex type of `twoVertexEdgelessGraph`. -/
instance instFintypeTwoVertexEdgelessGraphVertex : Fintype twoVertexEdgelessGraph.Vertex :=
  inferInstanceAs (Fintype Bool)

/-- `twoVertexEdgelessGraph` has at least two distinct vertices. -/
instance instNontrivialTwoVertexEdgelessGraphVertex : Nontrivial twoVertexEdgelessGraph.Vertex :=
  inferInstanceAs (Nontrivial Bool)

/-- Decidable equality on the vertex type of `twoVertexEdgelessGraph`. -/
instance instDecidableEqTwoVertexEdgelessGraphVertex : DecidableEq twoVertexEdgelessGraph.Vertex :=
  inferInstanceAs (DecidableEq Bool)

/-- `twoVertexEdgelessGraph` has no edges. -/
instance instIsEmptyTwoVertexEdgelessGraphEdge : IsEmpty twoVertexEdgelessGraph.Edge :=
  inferInstanceAs (IsEmpty Empty)

/-- Finite-type instance on the edge type of `twoVertexEdgelessGraph`. -/
instance instFintypeTwoVertexEdgelessGraphEdge : Fintype twoVertexEdgelessGraph.Edge :=
  inferInstanceAs (Fintype Empty)

/-- Decidable equality on the edge type of `twoVertexEdgelessGraph`. -/
instance instDecidableEqTwoVertexEdgelessGraphEdge : DecidableEq twoVertexEdgelessGraph.Edge :=
  inferInstanceAs (DecidableEq Empty)

@[simp, grind =]
lemma twoVertexEdgelessGraph_inEdges (v : twoVertexEdgelessGraph.Vertex) :
    twoVertexEdgelessGraph.inEdges v = ∅ := by
  ext e; exact e.elim

@[simp, grind =]
lemma twoVertexEdgelessGraph_outEdges (v : twoVertexEdgelessGraph.Vertex) :
    twoVertexEdgelessGraph.outEdges v = ∅ := by
  ext e; exact e.elim

@[simp, grind =]
lemma twoVertexEdgelessGraph_path_length (μ : twoVertexEdgelessGraph.Path) : μ.length = 0 := by
  induction μ using Path.inductionOn with
  | vertex _ => rfl
  | cons e _ _ _ => exact e.elim

/-- Every vertex of `twoVertexEdgelessGraph` is a source. -/
theorem twoVertexEdgelessGraph_isSource (v : twoVertexEdgelessGraph.Vertex) :
    twoVertexEdgelessGraph.IsSource v := by simp

/-- Every vertex of `twoVertexEdgelessGraph` is a sink. -/
theorem twoVertexEdgelessGraph_isSink (v : twoVertexEdgelessGraph.Vertex) :
    twoVertexEdgelessGraph.IsSink v := by simp

/-- `twoVertexEdgelessGraph` is row-finite. -/
theorem twoVertexEdgelessGraph_isRowFinite : twoVertexEdgelessGraph.IsRowFinite :=
  isRowFinite_of_finite

/-- `twoVertexEdgelessGraph` is countable. -/
theorem twoVertexEdgelessGraph_isCountable : twoVertexEdgelessGraph.IsCountable :=
  ⟨inferInstanceAs (Countable Bool), inferInstanceAs (Countable Empty)⟩

end DirectedGraph
