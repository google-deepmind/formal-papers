module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Vertex- and Edge-Colored Graphs, Color-Preserving Isomorphisms, and Anchored Cutsets

Vertex- and edge-colored simple graphs, color-preserving graph isomorphisms, color-preserving
automorphism groups under standard Lean axioms, and anchored vertex cutsets with core-avoiding
walk reachability.

## Main declarations
- `SimpleGraph.ColoredGraph`, `SimpleGraph.ColoredGraph.edgeColor_congr`.
- `SimpleGraph.ColoredIso`, `SimpleGraph.ColoredIso.toGraphIso`,
  `SimpleGraph.ColoredIso.refl`, `SimpleGraph.ColoredIso.symm`, `SimpleGraph.ColoredIso.trans`.
- `SimpleGraph.ColoredAut`, `SimpleGraph.instGroupColoredAut`.
- `SimpleGraph.ColoredGraph.IsAnchoredAt`,
  `SimpleGraph.ColoredGraph.IsAnchoredAt.exists_walk_avoiding_core`.

## References

* Christopher Hojny, Cédric Roy, *A Framework for Handling and Exploiting Symmetry in Benders
  Decomposition*, arXiv:2511.22251 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Colored graphs, color-preserving isomorphisms, and automorphism groups -/

/-- A simple graph on vertex type `V` equipped with vertex colors in `α` and orientation-symmetric
edge colors in `β`. -/
@[ext]
structure ColoredGraph (V α β : Type*) where
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- The vertex-coloring map `V → α`. -/
  vertexColor : V → α
  /-- The edge-coloring map on ordered adjacent pairs of vertices. -/
  edgeColor : ∀ ⦃u v : V⦄, graph.Adj u v → β
  /-- Edge colors are invariant under reversing the endpoints of an undirected edge. -/
  edgeColor_symm : ∀ ⦃u v : V⦄ (h : graph.Adj u v), edgeColor h.symm = edgeColor h

/-- Congruence of `ColoredGraph.edgeColor` along equalities of endpoints. -/
theorem ColoredGraph.edgeColor_congr {V α β : Type*} (G : ColoredGraph V α β)
    {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : G.graph.Adj u₁ v₁) (h₂ : G.graph.Adj u₂ v₂) :
    G.edgeColor h₁ = G.edgeColor h₂ := by
  subst hu hv; rfl

/-- A color-preserving isomorphism between two vertex- and edge-colored simple graphs. -/
@[ext]
structure ColoredIso {V₁ V₂ α β : Type*} (G₁ : ColoredGraph V₁ α β)
    (G₂ : ColoredGraph V₂ α β) where
  /-- The underlying bijection on vertices. -/
  toEquiv : V₁ ≃ V₂
  /-- The vertex bijection preserves and reflects adjacency. -/
  map_adj_iff : ∀ {u v : V₁}, G₂.graph.Adj (toEquiv u) (toEquiv v) ↔ G₁.graph.Adj u v
  /-- The vertex bijection preserves vertex colors. -/
  map_vertexColor : ∀ v : V₁, G₂.vertexColor (toEquiv v) = G₁.vertexColor v
  /-- The vertex bijection preserves edge colors on adjacent pairs. -/
  map_edgeColor : ∀ {u v : V₁} (h : G₁.graph.Adj u v),
    G₂.edgeColor (map_adj_iff.mpr h) = G₁.edgeColor h

namespace ColoredIso

section Basic

variable {V V₁ V₂ V₃ α β : Type*}
  {G₁ : ColoredGraph V₁ α β} {G₂ : ColoredGraph V₂ α β} {G₃ : ColoredGraph V₃ α β}

/-- `ColoredIso G₁ G₂` coerces to functions `V₁ → V₂`. -/
instance instFunLike : FunLike (ColoredIso G₁ G₂) V₁ V₂ where
  coe φ := φ.toEquiv
  coe_injective _ _ h := ColoredIso.ext (Equiv.coe_fn_injective h)

/-- `ColoredIso G₁ G₂` is a bundled equivalence class between `V₁` and `V₂`. -/
instance instEquivLike : EquivLike (ColoredIso G₁ G₂) V₁ V₂ where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' _ _ h _ := DFunLike.coe_injective h

@[ext] theorem ext_apply {φ ψ : ColoredIso G₁ G₂} (h : ∀ v : V₁, φ v = ψ v) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =] theorem coe_toEquiv (φ : ColoredIso G₁ G₂) : ⇑φ.toEquiv = φ := rfl

@[simp, grind =] theorem mk_apply (e : V₁ ≃ V₂)
    (ha : ∀ {u v : V₁}, G₂.graph.Adj (e u) (e v) ↔ G₁.graph.Adj u v)
    (hv : ∀ v : V₁, G₂.vertexColor (e v) = G₁.vertexColor v)
    (he : ∀ {u v : V₁} (h : G₁.graph.Adj u v), G₂.edgeColor (ha.mpr h) = G₁.edgeColor h)
    (v : V₁) : (ColoredIso.mk e ha hv he) v = e v := rfl

/-- Forget vertex and edge colors to obtain an isomorphism of underlying simple graphs. -/
def toGraphIso (φ : ColoredIso G₁ G₂) : G₁.graph ≃g G₂.graph where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_adj_iff

@[simp, grind =] theorem coe_toGraphIso (φ : ColoredIso G₁ G₂) : ⇑φ.toGraphIso = φ := rfl

@[simp, grind =] theorem adj_apply_iff (φ : ColoredIso G₁ G₂) {u v : V₁} :
    G₂.graph.Adj (φ u) (φ v) ↔ G₁.graph.Adj u v := φ.map_adj_iff

@[simp, grind =] theorem vertexColor_apply (φ : ColoredIso G₁ G₂) (v : V₁) :
    G₂.vertexColor (φ v) = G₁.vertexColor v := φ.map_vertexColor v

@[simp, grind =] theorem edgeColor_apply (φ : ColoredIso G₁ G₂) {u v : V₁}
    (h : G₂.graph.Adj (φ u) (φ v)) : G₂.edgeColor h = G₁.edgeColor (φ.map_adj_iff.mp h) :=
  φ.map_edgeColor (φ.map_adj_iff.mp h)

/-- Identity color-preserving isomorphism on `G`. -/
def refl (G : ColoredGraph V α β) : ColoredIso G G where
  toEquiv := Equiv.refl V
  map_adj_iff := Iff.rfl
  map_vertexColor _ := rfl
  map_edgeColor _ := rfl

@[simp, grind =] theorem refl_apply (G : ColoredGraph V α β) (v : V) :
    ColoredIso.refl G v = v := rfl

@[simp, grind =] theorem refl_toEquiv (G : ColoredGraph V α β) :
    (ColoredIso.refl G).toEquiv = Equiv.refl V := rfl

/-- Inverse of a color-preserving graph isomorphism. -/
def symm (φ : ColoredIso G₁ G₂) : ColoredIso G₂ G₁ where
  toEquiv := φ.toEquiv.symm
  map_adj_iff {u v} := by rw [← φ.map_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_vertexColor v := by rw [← φ.map_vertexColor, Equiv.apply_symm_apply]
  map_edgeColor {u v} h := by
    have hadj : G₁.graph.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) := by
      rwa [← φ.map_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (φ.map_edgeColor hadj).symm.trans
      (G₂.edgeColor_congr (φ.toEquiv.apply_symm_apply u) (φ.toEquiv.apply_symm_apply v) _ h)

@[simp, grind =] theorem symm_toEquiv (φ : ColoredIso G₁ G₂) :
    φ.symm.toEquiv = φ.toEquiv.symm := rfl

@[simp, grind =] theorem symm_symm (φ : ColoredIso G₁ G₂) : φ.symm.symm = φ := by
  ext v; rfl

@[simp, grind =] theorem apply_symm_apply (φ : ColoredIso G₁ G₂) (v : V₂) :
    φ (φ.symm v) = v := φ.toEquiv.apply_symm_apply v

@[simp, grind =] theorem symm_apply_apply (φ : ColoredIso G₁ G₂) (v : V₁) :
    φ.symm (φ v) = v := φ.toEquiv.symm_apply_apply v

/-- Composition of color-preserving graph isomorphisms in diagram order (`φ` followed by `ψ`). -/
def trans (φ : ColoredIso G₁ G₂) (ψ : ColoredIso G₂ G₃) : ColoredIso G₁ G₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_adj_iff := ψ.map_adj_iff.trans φ.map_adj_iff
  map_vertexColor v := (ψ.map_vertexColor (φ v)).trans (φ.map_vertexColor v)
  map_edgeColor h := (ψ.map_edgeColor (φ.map_adj_iff.mpr h)).trans (φ.map_edgeColor h)

@[simp, grind =] theorem trans_apply (φ : ColoredIso G₁ G₂) (ψ : ColoredIso G₂ G₃) (v : V₁) :
    (φ.trans ψ) v = ψ (φ v) := rfl

@[simp, grind =] theorem trans_toEquiv (φ : ColoredIso G₁ G₂) (ψ : ColoredIso G₂ G₃) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := rfl

end Basic

end ColoredIso

/-- The group of color-preserving automorphisms of a colored graph `G`. -/
abbrev ColoredAut {V α β : Type*} (G : ColoredGraph V α β) := ColoredIso G G

/-- Group structure on `ColoredAut G` with multiplication as composition `(φ * ψ) v = φ (ψ v)`. -/
instance instGroupColoredAut {V α β : Type*} (G : ColoredGraph V α β) : Group (ColoredAut G) where
  one := .refl G
  mul φ ψ := ψ.trans φ
  inv φ := φ.symm
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel φ := ColoredIso.ext_apply φ.symm_apply_apply

namespace ColoredAut

variable {V α β : Type*} {G : ColoredGraph V α β}

@[simp, grind =] theorem one_apply (v : V) : (1 : ColoredAut G) v = v := rfl

@[simp, grind =] theorem mul_apply (φ ψ : ColoredAut G) (v : V) : (φ * ψ) v = φ (ψ v) := rfl

@[simp, grind =] theorem inv_apply (φ : ColoredAut G) (v : V) : (φ⁻¹ : ColoredAut G) v = φ.symm v :=
  rfl

end ColoredAut

/-! ### Anchored colored graphs -/

namespace ColoredGraph

section Anchored

variable {V α β : Type*}

/-- A colored graph `G` is anchored at `a` relative to `core` if `a ∉ core` and every vertex
`v` is reachable from `a` by a walk whose strictly interior vertices `p.support.tail.dropLast`
avoid `core`. -/
def IsAnchoredAt (G : ColoredGraph V α β) (core : Set V) (a : V) : Prop :=
  a ∉ core ∧ ∀ v : V, ∃ p : G.graph.Walk a v, ∀ w ∈ p.support.tail.dropLast, w ∉ core

theorem isAnchoredAt_def (G : ColoredGraph V α β) (core : Set V) (a : V) :
    G.IsAnchoredAt core a =
      (a ∉ core ∧ ∀ v : V, ∃ p : G.graph.Walk a v, ∀ w ∈ p.support.tail.dropLast, w ∉ core) :=
  rfl

@[simp, grind =] theorem isAnchoredAt_iff {G : ColoredGraph V α β} {core : Set V} {a : V} :
    G.IsAnchoredAt core a ↔
      a ∉ core ∧ ∀ v : V, ∃ p : G.graph.Walk a v, ∀ w ∈ p.support.tail.dropLast, w ∉ core :=
  Iff.rfl

private lemma mem_support_iff_eq_or_mem_interior {G : SimpleGraph V} {a v w : V}
    (p : G.Walk a v) : w ∈ p.support ↔ w = a ∨ w = v ∨ w ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp
  | cons _ q =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    have hq : q.support.dropLast ++ [v] = q.support := by
      simpa only [q.getLast_support] using List.dropLast_append_getLast q.support_ne_nil
    nth_rw 1 [← hq]
    rw [List.mem_append, List.mem_singleton]
    tauto

/-- In a graph anchored at `a` relative to `core`, every non-core vertex `v ∉ core` is
reachable from `a` by a walk whose entire support avoids `core`. -/
theorem IsAnchoredAt.exists_walk_avoiding_core {G : ColoredGraph V α β} {core : Set V} {a v : V}
    (h : G.IsAnchoredAt core a) (hv : v ∉ core) :
    ∃ p : G.graph.Walk a v, ∀ w ∈ p.support, w ∉ core := by
  obtain ⟨ha, hwalk⟩ := h
  obtain ⟨p, hp⟩ := hwalk v
  refine ⟨p, fun w hw ↦ ?_⟩
  rcases (mem_support_iff_eq_or_mem_interior p).mp hw with rfl | rfl | hint
  · exact ha
  · exact hv
  · exact hp w hint

end Anchored

end ColoredGraph

end SimpleGraph
