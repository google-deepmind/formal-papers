module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Order.Zorn

/-!
# Scwols, Edge Paths, and Maximal Trees

This module formalizes Bridson--Haefliger *small categories without loops* (scwols),
their non-degenerate morphisms, the scwol associated to a partially ordered set or
directed graph, oriented edge paths with backtracking reduction, circuits, and maximal
trees with unique reduced tree paths.

## Main declarations

- `GeometricGroupTheory.IsScwol`: typeclass characterizing categories without non-identity
  endomorphisms or directed cycles.
- `GeometricGroupTheory.TrivialScwol`: the one-object trivial scwol.
- `GeometricGroupTheory.PosetScwol`: scwol structure on a partially ordered set.
- `GeometricGroupTheory.Digraph`, `GeometricGroupTheory.DigraphBarycentric`: barycentric-
  subdivision scwol of a directed graph.
- `GeometricGroupTheory.IsNonDegenerateScwolFunctor`: non-degenerate morphisms of scwols.
- `GeometricGroupTheory.OrientedEdge`, `GeometricGroupTheory.EdgePath`: oriented edges and
  edge paths with reduction (`EdgePath.reduce`, `EdgePath.IsReduced`, `EdgePath.IsLoop`,
  `EdgePath.IsCircuit`).
- `GeometricGroupTheory.ScwolTree`, `GeometricGroupTheory.ScwolTree.IsMaximal`,
  `GeometricGroupTheory.ScwolTree.uniqueTreePath`,
  `GeometricGroupTheory.ScwolTree.exists_maximalTree`: trees, maximal trees on connected scwols,
  and unique reduced tree paths.

## References

* Joshua L. Faber, *Sheaves over complexes of groups and developability*, arXiv:2202.05899
  (2022) (source licensed under CC BY 4.0).
-/

universe u v w

open CategoryTheory

namespace GeometricGroupTheory

public section

/-- A small category without loops (scwol) in the sense of Bridson--Haefliger: every
endomorphism is the identity, and the composition of two non-identity composable arrows
cannot form a loop. -/
class IsScwol (X : Type u) [Category.{v} X] : Prop where
  /-- Every endomorphism in a scwol is the identity morphism. -/
  eq_id_of_eq : ∀ {σ : X} (a : σ ⟶ σ), a = 𝟙 σ
  /-- Composing two non-identity composable arrows does not produce an endomorphism. -/
  ne_of_comp_ne : ∀ {σ τ ρ : X} (_a : τ ⟶ ρ) (_b : σ ⟶ τ), τ ≠ ρ → σ ≠ τ → σ ≠ ρ

namespace IsScwol

variable {X : Type u} [Category.{v} X] [IsScwol X]

/-- Every endomorphism in a scwol equals the identity morphism. -/
theorem hom_self_eq_id {σ : X} (a : σ ⟶ σ) : a = 𝟙 σ :=
  IsScwol.eq_id_of_eq a

/-- In a scwol, there are no directed two-cycles between distinct objects. -/
theorem no_two_cycle {σ τ : X} (a : τ ⟶ σ) (b : σ ⟶ τ) : σ = τ := by
  by_contra hne
  exact IsScwol.ne_of_comp_ne a b (Ne.symm hne) hne rfl

/-- If `a : σ ⟶ τ` is an isomorphism in a scwol, then `σ = τ`. -/
theorem eq_of_iso {σ τ : X} (e : σ ≅ τ) : σ = τ :=
  no_two_cycle e.inv e.hom

/-- Every endomorphism hom-set in a scwol is a subsingleton. -/
theorem subsingleton_end (σ : X) : Subsingleton (σ ⟶ σ) :=
  ⟨fun a b => by rw [hom_self_eq_id a, hom_self_eq_id b]⟩

/-- The type of `k`-tuples of composable arrows `E^(k)(X)` in a scwol `X`, realized via
`CategoryTheory.ComposableArrows`. -/
abbrev ComposableSeq (X : Type u) [Category.{v} X] (k : ℕ) : Type (max u v) :=
  ComposableArrows X k

end IsScwol

/-! ### Trivial scwol, poset scwols, and digraph barycentric scwols -/

/-- The trivial scwol with a single object and only the identity arrow. -/
abbrev TrivialScwol : Type u := Discrete PUnit.{u + 1}

/-- The unique object of the trivial scwol. -/
def TrivialScwol.pt : TrivialScwol.{u} := Discrete.mk PUnit.unit

/-- Every object of the trivial scwol equals `TrivialScwol.pt`. -/
theorem TrivialScwol.eq_pt (σ : TrivialScwol.{u}) : σ = TrivialScwol.pt := by
  cases σ with
  | mk u => cases u; rfl

instance instIsScwolTrivialScwol : IsScwol TrivialScwol.{u} where
  eq_id_of_eq {σ} a := Subsingleton.elim a (𝟙 σ)
  ne_of_comp_ne {_ _ _} _ _ _ hb := absurd (Subsingleton.elim _ _) hb

/-- Wrapper endowing any partially ordered set with its face-poset scwol structure. -/
structure PosetScwol (P : Type u) where
  /-- The underlying element of the partially ordered set. -/
  val : P

namespace PosetScwol

variable {P : Type u} [PartialOrder P]

instance instCategory : Category.{0} (PosetScwol P) where
  Hom x y := PLift (x.val ≤ y.val)
  id x := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- Construct an arrow in `PosetScwol P` from an order relation `x.val ≤ y.val`. -/
@[expose]
def homOfLE {x y : PosetScwol P} (h : x.val ≤ y.val) : x ⟶ y := ⟨h⟩

/-- Extract the underlying order relation from an arrow in `PosetScwol P`. -/
theorem leOfHom {x y : PosetScwol P} (a : x ⟶ y) : x.val ≤ y.val := a.down

/-- Any two arrows with the same endpoints in `PosetScwol P` are equal. -/
theorem hom_ext {x y : PosetScwol P} (a b : x ⟶ y) : a = b := by
  cases a; cases b; rfl

instance instIsScwol : IsScwol (PosetScwol P) where
  eq_id_of_eq {_} a := by cases a; rfl
  ne_of_comp_ne {σ τ ρ} a b _ hb hEq := by
    subst hEq
    have hle : σ.val = τ.val := le_antisymm b.down a.down
    apply hb
    cases σ; cases τ; simp_all

end PosetScwol

/-- A directed graph packaged with vertex set `V`, edge set `E`, tail map `src`, and head map
`tgt`. -/
structure Digraph (V : Type u) (E : Type v) where
  /-- Tail (source) vertex of each edge. -/
  src : E → V
  /-- Head (target) vertex of each edge. -/
  tgt : E → V

/-- Objects of the barycentric-subdivision scwol of a directed graph `Γ`. -/
inductive DigraphBarycentric {V : Type u} {E : Type v} (Γ : Digraph V E) where
  /-- A vertex of the directed graph. -/
  | vertex (v : V)
  /-- An edge of the directed graph (its barycenter). -/
  | edge (e : E)

/-- Arrows in the barycentric-subdivision scwol of a directed graph `Γ`: identities plus the
two attaching arrows from each edge `e` to `Γ.src e` and `Γ.tgt e`. -/
inductive DigraphBarycentricHom {V : Type u} {E : Type v} (Γ : Digraph V E) :
    DigraphBarycentric Γ → DigraphBarycentric Γ → Type (max u v) where
  /-- Identity arrow at an object. -/
  | id (x : DigraphBarycentric Γ) : DigraphBarycentricHom Γ x x
  /-- Attaching arrow from edge `e` to its source vertex `Γ.src e`. -/
  | toSrc (e : E) : DigraphBarycentricHom Γ (.edge e) (.vertex (Γ.src e))
  /-- Attaching arrow from edge `e` to its target vertex `Γ.tgt e`. -/
  | toTgt (e : E) : DigraphBarycentricHom Γ (.edge e) (.vertex (Γ.tgt e))

namespace DigraphBarycentric

variable {V : Type u} {E : Type v} {Γ : Digraph V E}

/-- Composition of arrows in the barycentric-subdivision scwol of a directed graph. -/
@[expose]
def compHom : {x y z : DigraphBarycentric Γ} →
    DigraphBarycentricHom Γ x y → DigraphBarycentricHom Γ y z →
    DigraphBarycentricHom Γ x z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f

instance instCategory : Category.{max u v} (DigraphBarycentric Γ) where
  Hom x y := DigraphBarycentricHom Γ x y
  id x := .id x
  comp f g := compHom f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

instance instIsScwol : IsScwol (DigraphBarycentric Γ) where
  eq_id_of_eq {_} a := by cases a; rfl
  ne_of_comp_ne {_ _ _} a b ha hb := by
    cases b with
    | id _ => exact absurd rfl hb
    | toSrc _ => cases a with | id _ => exact absurd rfl ha
    | toTgt _ => cases a with | id _ => exact absurd rfl ha

end DigraphBarycentric

/-! ### Non-degenerate morphisms of scwols -/

/-- A functor `f : X ⥤ Y` between categories (in particular, scwols) is non-degenerate if for
every object `v : X`, the induced map on arrows starting at `v` is a bijection onto arrows
starting at `f.obj v`. -/
def IsNonDegenerateScwolFunctor {X : Type u} {Y : Type w}
    [Category.{v} X] [Category.{v} Y] (f : X ⥤ Y) : Prop :=
  ∀ v : X, Function.Bijective (fun p : Σ w : X, v ⟶ w =>
    (⟨f.obj p.1, f.map p.2⟩ : Σ w' : Y, f.obj v ⟶ w'))

theorem isNonDegenerateScwolFunctor_def {X : Type u} {Y : Type w}
    [Category.{v} X] [Category.{v} Y] (f : X ⥤ Y) :
    IsNonDegenerateScwolFunctor f ↔
      ∀ v : X, Function.Bijective (fun p : Σ w : X, v ⟶ w =>
        (⟨f.obj p.1, f.map p.2⟩ : Σ w' : Y, f.obj v ⟶ w')) :=
  Iff.rfl

/-- The identity functor on a category (in particular, a scwol) is non-degenerate. -/
theorem isNonDegenerateScwolFunctor_id (X : Type u) [Category.{v} X] :
    IsNonDegenerateScwolFunctor (𝟭 X) :=
  fun _ => Function.bijective_id

/-! ### Oriented edges, edge paths, reduction, loops, and circuits -/

/-- An oriented edge from `v` to `w` in a scwol `X`: either a forward traversal of an arrow
`a : v ⟶ w` or a backward traversal of an arrow `a : w ⟶ v`. -/
inductive OrientedEdge (X : Type u) [Category.{v} X] : X → X → Type (max u v) where
  /-- Forward traversal of an arrow `a : v ⟶ w` from `v` to `w`. -/
  | fwd {v w : X} (a : v ⟶ w) : OrientedEdge X v w
  /-- Backward traversal of an arrow `a : w ⟶ v` from `v` to `w`. -/
  | bwd {v w : X} (a : w ⟶ v) : OrientedEdge X v w

namespace OrientedEdge

variable {X : Type u} [Category.{v} X]

/-- Reverse the orientation of an oriented edge. -/
def rev : {v w : X} → OrientedEdge X v w → OrientedEdge X w v
  | _, _, .fwd a => .bwd a
  | _, _, .bwd a => .fwd a

@[simp]
theorem rev_fwd {v w : X} (a : v ⟶ w) : (OrientedEdge.fwd a).rev = .bwd a := by
  simp [rev]

@[simp]
theorem rev_bwd {v w : X} (a : w ⟶ v) : (OrientedEdge.bwd a).rev = .fwd a := by
  simp [rev]

@[simp]
theorem rev_rev {v w : X} (e : OrientedEdge X v w) : e.rev.rev = e := by
  cases e <;> simp

/-- Check whether two consecutive oriented edges `e₁ : v → u` and `e₂ : u → w` cancel by
backtracking (i.e. `v = w` and `e₂` is the reverse of `e₁`). -/
def IsCancel {v u w : X} (e₁ : OrientedEdge X v u) (e₂ : OrientedEdge X u w) : Prop :=
  ∃ h : v = w, e₂ = h ▸ e₁.rev

theorem isCancel_iff {v u w : X} (e₁ : OrientedEdge X v u) (e₂ : OrientedEdge X u w) :
    IsCancel e₁ e₂ ↔ ∃ h : v = w, e₂ = h ▸ e₁.rev :=
  Iff.rfl

@[simp]
theorem isCancel_rev {v u : X} (e : OrientedEdge X v u) : IsCancel e e.rev :=
  ⟨rfl, rfl⟩

/-- Whether an oriented edge uses an arrow belonging to a family of arrow sets `A`. -/
def InArrowSet (A : ∀ σ τ : X, Set (σ ⟶ τ)) : {v w : X} → OrientedEdge X v w → Prop
  | _, _, .fwd (v := v) (w := w) a => a ∈ A v w
  | _, _, .bwd (v := v) (w := w) a => a ∈ A w v

@[simp]
theorem inArrowSet_fwd (A : ∀ σ τ : X, Set (σ ⟶ τ)) {v w : X} (a : v ⟶ w) :
    (OrientedEdge.fwd a).InArrowSet A ↔ a ∈ A v w := by
  simp [InArrowSet]

@[simp]
theorem inArrowSet_bwd (A : ∀ σ τ : X, Set (σ ⟶ τ)) {v w : X} (a : w ⟶ v) :
    (OrientedEdge.bwd a).InArrowSet A ↔ a ∈ A w v := by
  simp [InArrowSet]

@[simp]
theorem inArrowSet_rev (A : ∀ σ τ : X, Set (σ ⟶ τ)) {v w : X} (e : OrientedEdge X v w) :
    e.rev.InArrowSet A ↔ e.InArrowSet A := by
  cases e <;> simp

end OrientedEdge

/-- An edge path in a scwol `X` from `v` to `w` is a finite sequence of composable oriented
edges. The empty sequence `nil` is the constant path at `v`. -/
inductive EdgePath (X : Type u) [Category.{v} X] : X → X → Type (max u v) where
  /-- The constant (empty) edge path at a vertex `v`. -/
  | nil (v : X) : EdgePath X v v
  /-- Prepend an oriented edge `e : v → u` to a path from `u` to `w`. -/
  | cons {v u w : X} (e : OrientedEdge X v u) (p : EdgePath X u w) : EdgePath X v w

namespace EdgePath

variable {X : Type u} [Category.{v} X]

/-- Length (number of oriented edges) of an edge path. -/
def length : {v w : X} → EdgePath X v w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
theorem length_nil (v : X) : (EdgePath.nil v).length = 0 := by simp [length]

@[simp]
theorem length_cons {v u w : X} (e : OrientedEdge X v u) (p : EdgePath X u w) :
    (EdgePath.cons e p).length = p.length + 1 := by simp [length]

/-- Concatenation of edge paths. -/
def append : {v u w : X} → EdgePath X v u → EdgePath X u w → EdgePath X v w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e p, q => .cons e (p.append q)

@[simp]
theorem nil_append {v w : X} (q : EdgePath X v w) : (EdgePath.nil v).append q = q := by
  simp [append]

@[simp]
theorem cons_append {v u₁ u₂ w : X} (e : OrientedEdge X v u₁) (p : EdgePath X u₁ u₂)
    (q : EdgePath X u₂ w) : (EdgePath.cons e p).append q = .cons e (p.append q) := by
  simp [append]

@[simp]
theorem append_nil {v w : X} (p : EdgePath X v w) : p.append (.nil w) = p := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih]

theorem append_assoc {v u₁ u₂ w : X} (p : EdgePath X v u₁) (q : EdgePath X u₁ u₂)
    (r : EdgePath X u₂ w) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih]

@[simp]
theorem length_append {v u w : X} (p : EdgePath X v u) (q : EdgePath X u w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih, Nat.add_right_comm]

/-- Reverse an edge path. -/
def reverse : {v w : X} → EdgePath X v w → EdgePath X w v
  | _, _, .nil v => .nil v
  | _, _, .cons e p => p.reverse.append (.cons e.rev (.nil _))

@[simp]
theorem reverse_nil (v : X) : (EdgePath.nil v).reverse = .nil v := by simp [reverse]

@[simp]
theorem reverse_cons {v u w : X} (e : OrientedEdge X v u) (p : EdgePath X u w) :
    (EdgePath.cons e p).reverse = p.reverse.append (.cons e.rev (.nil v)) := by simp [reverse]

@[simp]
theorem reverse_append {v u w : X} (p : EdgePath X v u) (q : EdgePath X u w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih, append_assoc]

@[simp]
theorem reverse_reverse {v w : X} (p : EdgePath X v w) : p.reverse.reverse = p := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih]

@[simp]
theorem length_reverse {v w : X} (p : EdgePath X v w) : p.reverse.length = p.length := by
  induction p with
  | nil _ => simp
  | cons e p ih => simp [ih]

/-- List of vertices visited by an edge path (including both endpoints). -/
def vertices : {v w : X} → EdgePath X v w → List X
  | _, _, .nil v => [v]
  | _, _, .cons (v := v) _ p => v :: p.vertices

@[simp]
theorem vertices_nil (v : X) : (EdgePath.nil v).vertices = [v] := by simp [vertices]

@[simp]
theorem vertices_cons {v u w : X} (e : OrientedEdge X v u) (p : EdgePath X u w) :
    (EdgePath.cons e p).vertices = v :: p.vertices := by simp [vertices]

/-- An edge path is fully reduced if it contains no backtracking (no adjacent mutually
inverse oriented edges). -/
def IsReduced : {v w : X} → EdgePath X v w → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ (.nil _) => True
  | _, _, .cons e₁ (.cons e₂ p) => ¬ OrientedEdge.IsCancel e₁ e₂ ∧ (EdgePath.cons e₂ p).IsReduced

@[simp]
theorem isReduced_nil (v : X) : (EdgePath.nil v).IsReduced := by simp [IsReduced]

@[simp]
theorem isReduced_singleton {v w : X} (e : OrientedEdge X v w) :
    (EdgePath.cons e (.nil w)).IsReduced := by simp [IsReduced]

theorem isReduced_cons_cons {v u₁ u₂ w : X} (e₁ : OrientedEdge X v u₁)
    (e₂ : OrientedEdge X u₁ u₂) (p : EdgePath X u₂ w) :
    (EdgePath.cons e₁ (.cons e₂ p)).IsReduced ↔
      ¬ OrientedEdge.IsCancel e₁ e₂ ∧ (EdgePath.cons e₂ p).IsReduced := by
  simp [IsReduced]

/-- Whether an edge path exhibits backtracking. -/
def HasBacktracking {v w : X} (p : EdgePath X v w) : Prop := ¬ p.IsReduced

theorem hasBacktracking_iff {v w : X} (p : EdgePath X v w) :
    p.HasBacktracking ↔ ¬ p.IsReduced := Iff.rfl

/-- A loop is an edge path with equal initial and terminal vertices. -/
def IsLoop {v w : X} (_p : EdgePath X v w) : Prop := v = w

/-- A circuit is a nonempty reduced loop whose internal vertices are pairwise distinct. -/
def IsCircuit {v : X} (p : EdgePath X v v) : Prop :=
  0 < p.length ∧ p.IsReduced ∧ p.vertices.tail.Nodup

/-- Every edge of `p` lies in the arrow family `A` and every vertex lies in `V`. -/
def InSubgraph (V : Set X) (A : ∀ σ τ : X, Set (σ ⟶ τ)) :
    {v w : X} → EdgePath X v w → Prop
  | _, _, .nil v => v ∈ V
  | _, _, .cons (v := v) e p => v ∈ V ∧ e.InArrowSet A ∧ p.InSubgraph V A

@[simp]
theorem inSubgraph_nil (V : Set X) (A : ∀ σ τ : X, Set (σ ⟶ τ)) (v : X) :
    (EdgePath.nil v).InSubgraph V A ↔ v ∈ V := by simp [InSubgraph]

@[simp]
theorem inSubgraph_cons (V : Set X) (A : ∀ σ τ : X, Set (σ ⟶ τ))
    {v u w : X} (e : OrientedEdge X v u) (p : EdgePath X u w) :
    (EdgePath.cons e p).InSubgraph V A ↔ v ∈ V ∧ e.InArrowSet A ∧ p.InSubgraph V A := by
  simp [InSubgraph]

theorem inSubgraph_end {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v w : X} {p : EdgePath X v w} (hp : p.InSubgraph V A) : w ∈ V := by
  induction p with
  | nil _ => exact (inSubgraph_nil V A _).mp hp
  | cons _ _ ih => exact ih ((inSubgraph_cons V A _ _).mp hp).2.2

theorem inSubgraph_start {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v w : X} {p : EdgePath X v w} (hp : p.InSubgraph V A) : v ∈ V := by
  cases p with
  | nil _ => exact (inSubgraph_nil V A _).mp hp
  | cons _ _ => exact ((inSubgraph_cons V A _ _).mp hp).1

theorem inSubgraph_append {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v u w : X} {p : EdgePath X v u} {q : EdgePath X u w}
    (hp : p.InSubgraph V A) (hq : q.InSubgraph V A) : (p.append q).InSubgraph V A := by
  induction p with
  | nil _ => simpa using hq
  | cons e p ih =>
    rcases (inSubgraph_cons V A e p).mp hp with ⟨hv, he, hp'⟩
    exact (inSubgraph_cons V A e _).mpr ⟨hv, he, ih hp' hq⟩

theorem inSubgraph_reverse {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v w : X} {p : EdgePath X v w} (hp : p.InSubgraph V A) : p.reverse.InSubgraph V A := by
  induction p with
  | nil _ => simpa using hp
  | cons e p ih =>
    rcases (inSubgraph_cons V A e p).mp hp with ⟨hv, he, hp'⟩
    rw [reverse_cons]
    refine inSubgraph_append (ih hp') ?_
    exact (inSubgraph_cons V A e.rev (.nil _)).mpr
      ⟨inSubgraph_start hp', (OrientedEdge.inArrowSet_rev A e).mpr he,
        (inSubgraph_nil V A _).mpr hv⟩

theorem isReduced_tail {v u w : X} {e : OrientedEdge X v u} {p : EdgePath X u w}
    (h : (EdgePath.cons e p).IsReduced) : p.IsReduced := by
  cases p with
  | nil _ => simp
  | cons e' p' => exact ((isReduced_cons_cons e e' p').mp h).2

/-- Prepend an oriented edge to a reduced edge path, cancelling backtracking if it occurs. -/
noncomputable def consReduce {v u w : X} (e : OrientedEdge X v u) :
    EdgePath X u w → EdgePath X v w
  | .nil _ => .cons e (.nil _)
  | .cons e' p =>
    let _ := Classical.dec (OrientedEdge.IsCancel e e')
    if h : OrientedEdge.IsCancel e e' then
      (Classical.choose h) ▸ p
    else
      .cons e (.cons e' p)

/-- Fully reduce an edge path by iteratively cancelling adjacent backtracking pairs. -/
noncomputable def reduce : {v w : X} → EdgePath X v w → EdgePath X v w
  | _, _, .nil v => .nil v
  | _, _, .cons e p => consReduce e p.reduce

@[simp]
theorem reduce_nil (v : X) : (EdgePath.nil v).reduce = .nil v := by simp [reduce]

private theorem consReduce_nil {v u : X} (e : OrientedEdge X v u) :
    consReduce e (.nil u) = .cons e (.nil u) := by
  simp [consReduce]

private theorem consReduce_cons_cancel {v u w : X} (e : OrientedEdge X v u)
    (p : EdgePath X v w) : consReduce e (.cons e.rev p) = p := by
  simp only [consReduce]
  have h : OrientedEdge.IsCancel e e.rev := ⟨rfl, rfl⟩
  rw [dite_eq_left h]

private theorem consReduce_cons_of_not_cancel {v u u' w : X} (e : OrientedEdge X v u)
    (e' : OrientedEdge X u u') (p : EdgePath X u' w) (h : ¬ OrientedEdge.IsCancel e e') :
    consReduce e (.cons e' p) = .cons e (.cons e' p) := by
  simp only [consReduce]
  rw [dite_eq_right h]

private theorem consReduce_isReduced {v u w : X} (e : OrientedEdge X v u) {p : EdgePath X u w}
    (hp : p.IsReduced) : (consReduce e p).IsReduced := by
  cases p with
  | nil _ =>
    rw [consReduce_nil]
    simp
  | cons e' p' =>
    by_cases h : OrientedEdge.IsCancel e e'
    · rcases h with ⟨rfl, rfl⟩
      rw [consReduce_cons_cancel]
      exact isReduced_tail hp
    · rw [consReduce_cons_of_not_cancel e e' p' h]
      exact (isReduced_cons_cons e e' p').mpr ⟨h, hp⟩

/-- The reduced path `p.reduce` has no backtracking. -/
theorem reduce_isReduced {v w : X} (p : EdgePath X v w) : p.reduce.IsReduced := by
  induction p with
  | nil _ => simp
  | cons e _ ih =>
    simp only [reduce]
    exact consReduce_isReduced e ih

private theorem consReduce_of_isReduced {v u w : X} (e : OrientedEdge X v u) {p : EdgePath X u w}
    (h : (EdgePath.cons e p).IsReduced) : consReduce e p = .cons e p := by
  cases p with
  | nil _ => exact consReduce_nil e
  | cons e' p' =>
    exact consReduce_cons_of_not_cancel e e' p' ((isReduced_cons_cons e e' p').mp h).1

/-- Reduction is the identity on already-reduced edge paths. -/
theorem reduce_eq_self {v w : X} {p : EdgePath X v w} (hp : p.IsReduced) : p.reduce = p := by
  induction p with
  | nil _ => simp
  | cons e p ih =>
    simp only [reduce, ih (isReduced_tail hp)]
    exact consReduce_of_isReduced e hp

private theorem consReduce_inSubgraph {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v u w : X} {e : OrientedEdge X v u} {p : EdgePath X u w}
    (hv : v ∈ V) (he : e.InArrowSet A) (hp : p.InSubgraph V A) :
    (consReduce e p).InSubgraph V A := by
  cases p with
  | nil _ =>
    rw [consReduce_nil]
    exact (inSubgraph_cons V A e (.nil _)).mpr ⟨hv, he, hp⟩
  | cons e' p' =>
    by_cases h : OrientedEdge.IsCancel e e'
    · rcases h with ⟨rfl, rfl⟩
      rw [consReduce_cons_cancel]
      exact ((inSubgraph_cons V A e.rev p').mp hp).2.2
    · rw [consReduce_cons_of_not_cancel e e' p' h]
      exact (inSubgraph_cons V A e _).mpr ⟨hv, he, hp⟩

/-- Reduction preserves membership in any subgraph `(V, A)`. -/
theorem reduce_inSubgraph {V : Set X} {A : ∀ σ τ : X, Set (σ ⟶ τ)}
    {v w : X} {p : EdgePath X v w} (hp : p.InSubgraph V A) :
    p.reduce.InSubgraph V A := by
  induction p with
  | nil _ => simpa using hp
  | cons e p ih =>
    rcases (inSubgraph_cons V A e p).mp hp with ⟨hv, he, hp'⟩
    simp only [reduce]
    exact consReduce_inSubgraph hv he (ih hp')

private theorem consReduce_rev_cancel {v u w : X} (e : OrientedEdge X v u) {p : EdgePath X u w}
    (hp : p.IsReduced) : consReduce e.rev (consReduce e p) = p := by
  cases p with
  | nil _ =>
    rw [consReduce_nil]
    simpa [OrientedEdge.rev_rev] using consReduce_cons_cancel e.rev (.nil u)
  | cons e' p' =>
    by_cases h : OrientedEdge.IsCancel e e'
    · rcases h with ⟨rfl, rfl⟩
      rw [consReduce_cons_cancel]
      exact consReduce_of_isReduced e.rev hp
    · rw [consReduce_cons_of_not_cancel e e' p' h]
      simpa [OrientedEdge.rev_rev] using consReduce_cons_cancel e.rev (.cons e' p')

/-- Reduction of `p.append q` equals reducing `p` against `q.reduce`. -/
theorem reduce_append_right {v u w : X} (p : EdgePath X v u) (q : EdgePath X u w) :
    (p.append q).reduce = (p.append q.reduce).reduce := by
  induction p with
  | nil _ => simp [reduce_eq_self (reduce_isReduced q)]
  | cons e p ih =>
    simp only [cons_append, reduce]
    rw [ih]

private theorem reduce_consReduce_append {v u w z : X} (e : OrientedEdge X v u)
    (p : EdgePath X u w) (r : EdgePath X w z) :
    ((consReduce e p).append r).reduce = consReduce e (p.append r).reduce := by
  cases p with
  | nil _ =>
    rw [consReduce_nil]
    simp [reduce]
  | cons e' p' =>
    by_cases h : OrientedEdge.IsCancel e e'
    · rcases h with ⟨rfl, rfl⟩
      rw [consReduce_cons_cancel]
      simp only [cons_append, reduce]
      have h' := consReduce_rev_cancel e.rev (reduce_isReduced (p'.append r))
      simpa [OrientedEdge.rev_rev] using h'.symm
    · rw [consReduce_cons_of_not_cancel e e' p' h]
      simp [reduce]

/-- Reduction of `p.append q` equals reducing `p.reduce` against `q`. -/
theorem reduce_append_left {v u w : X} (p : EdgePath X v u) (q : EdgePath X u w) :
    (p.append q).reduce = (p.reduce.append q).reduce := by
  induction p with
  | nil _ => simp
  | cons e p ih =>
    simp only [cons_append, reduce]
    rw [reduce_consReduce_append, ← ih]

/-- Cancelling a path against its own reverse reduces to the constant path. -/
theorem reduce_reverse_append {v w : X} (p : EdgePath X v w) :
    (p.reverse.append p).reduce = .nil w := by
  induction p with
  | nil _ => simp
  | cons e p ih =>
    rw [reverse_cons, append_assoc, reduce_append_right]
    simp only [cons_append, nil_append, reduce]
    rw [consReduce_rev_cancel e (reduce_isReduced p), ← reduce_append_right, ih]

/-- If `p` and `q` are reduced edge paths with the same endpoints and `(p.append q.reverse).reduce`
is the constant path, then `p = q`. -/
theorem eq_of_reduce_append_reverse_eq_nil {v w : X} {p q : EdgePath X v w}
    (hp : p.IsReduced) (hq : q.IsReduced)
    (h : (p.append q.reverse).reduce = .nil v) : p = q := by
  calc
    p = p.reduce := (reduce_eq_self hp).symm
    _ = (p.append (.nil w)).reduce := by rw [append_nil]
    _ = (p.append (q.reverse.append q).reduce).reduce := by rw [reduce_reverse_append]
    _ = (p.append (q.reverse.append q)).reduce := by rw [← reduce_append_right]
    _ = ((p.append q.reverse).append q).reduce := by rw [append_assoc]
    _ = ((p.append q.reverse).reduce.append q).reduce := by rw [reduce_append_left]
    _ = ((EdgePath.nil v).append q).reduce := by rw [h]
    _ = q.reduce := by rw [nil_append]
    _ = q := reduce_eq_self hq

end EdgePath

/-! ### Connected scwols, trees, maximal trees, and unique tree paths -/

/-- A scwol `X` is connected if every pair of objects is joined by an edge path. -/
def ScwolConnected (X : Type u) [Category.{v} X] : Prop :=
  ∀ v w : X, Nonempty (EdgePath X v w)

/-- A tree in a scwol `X` is a subset of objects `verts` and a subset of non-identity arrows
`arrows` whose endpoints lie in `verts`, which is connected by edge paths in `(verts, arrows)`
and contains no nontrivial reduced loops (equivalently, no circuits). -/
structure ScwolTree (X : Type u) [Category.{v} X] where
  /-- The subset of objects of the tree. -/
  verts : Set X
  /-- The subset of arrows of the tree. -/
  arrows : ∀ σ τ : X, Set (σ ⟶ τ)
  /-- Every arrow in the tree has its initial vertex in `verts`. -/
  src_mem : ∀ ⦃σ τ : X⦄ {a : σ ⟶ τ}, a ∈ arrows σ τ → σ ∈ verts
  /-- Every arrow in the tree has its terminal vertex in `verts`. -/
  tgt_mem : ∀ ⦃σ τ : X⦄ {a : σ ⟶ τ}, a ∈ arrows σ τ → τ ∈ verts
  /-- No arrow in the tree is an endomorphism `σ ⟶ σ`. -/
  no_self_arrow : ∀ ⦃σ : X⦄ (a : σ ⟶ σ), a ∉ arrows σ σ
  /-- Any two vertices in the tree are joined by an edge path inside the tree. -/
  connected : ∀ ⦃v w : X⦄, v ∈ verts → w ∈ verts →
    ∃ p : EdgePath X v w, p.InSubgraph verts arrows
  /-- The tree contains no nontrivial reduced loops (hence no circuits). -/
  acyclic : ∀ ⦃v : X⦄ (p : EdgePath X v v),
    p.InSubgraph verts arrows → p.IsReduced → p = .nil v

namespace ScwolTree

variable {X : Type u} [Category.{v} X]

/-- A tree `T` in a scwol `X` is a maximal (spanning) tree if `T.verts = Set.univ`. -/
def IsMaximal (T : ScwolTree X) : Prop :=
  T.verts = Set.univ

theorem isMaximal_iff (T : ScwolTree X) : T.IsMaximal ↔ ∀ σ : X, σ ∈ T.verts := by
  simp [IsMaximal, Set.eq_univ_iff_forall]

/-- Every object of `X` belongs to a maximal tree. -/
theorem mem_of_isMaximal {T : ScwolTree X} (hT : T.IsMaximal) (σ : X) : σ ∈ T.verts :=
  T.isMaximal_iff.mp hT σ

/-- Every pair of vertices in a tree `T` is joined by a unique reduced edge path inside `T`. -/
theorem existsUnique_reduced_path (T : ScwolTree X) {v w : X}
    (hv : v ∈ T.verts) (hw : w ∈ T.verts) :
    ∃! p : EdgePath X v w, p.InSubgraph T.verts T.arrows ∧ p.IsReduced := by
  obtain ⟨p₀, hp₀⟩ := T.connected hv hw
  refine ⟨p₀.reduce, ⟨p₀.reduce_inSubgraph hp₀, p₀.reduce_isReduced⟩, ?_⟩
  intro q ⟨hq_sub, hq_red⟩
  have hloop_sub : (q.append p₀.reduce.reverse).InSubgraph T.verts T.arrows :=
    EdgePath.inSubgraph_append hq_sub (EdgePath.inSubgraph_reverse (p₀.reduce_inSubgraph hp₀))
  have hnil : (q.append p₀.reduce.reverse).reduce = .nil v :=
    T.acyclic _ (EdgePath.reduce_inSubgraph hloop_sub) (EdgePath.reduce_isReduced _)
  exact EdgePath.eq_of_reduce_append_reverse_eq_nil hq_red p₀.reduce_isReduced hnil

/-- The unique reduced edge path `p_T(v, w)` in a tree `T` from `v` to `w`. -/
noncomputable def uniqueTreePath (T : ScwolTree X) {v w : X}
    (hv : v ∈ T.verts) (hw : w ∈ T.verts) : EdgePath X v w :=
  (T.existsUnique_reduced_path hv hw).choose

/-- `uniqueTreePath T hv hw` lies in `T`. -/
theorem uniqueTreePath_inSubgraph (T : ScwolTree X) {v w : X}
    (hv : v ∈ T.verts) (hw : w ∈ T.verts) :
    (T.uniqueTreePath hv hw).InSubgraph T.verts T.arrows :=
  (T.existsUnique_reduced_path hv hw).choose_spec.1.1

/-- `uniqueTreePath T hv hw` is fully reduced. -/
theorem uniqueTreePath_isReduced (T : ScwolTree X) {v w : X}
    (hv : v ∈ T.verts) (hw : w ∈ T.verts) :
    (T.uniqueTreePath hv hw).IsReduced :=
  (T.existsUnique_reduced_path hv hw).choose_spec.1.2

/-- Characterization of `uniqueTreePath T hv hw`: any reduced edge path in `T` from `v` to `w`
equals `uniqueTreePath T hv hw`. -/
theorem eq_uniqueTreePath (T : ScwolTree X) {v w : X}
    (hv : v ∈ T.verts) (hw : w ∈ T.verts) {p : EdgePath X v w}
    (hsub : p.InSubgraph T.verts T.arrows) (hred : p.IsReduced) :
    p = T.uniqueTreePath hv hw :=
  (T.existsUnique_reduced_path hv hw).choose_spec.2 p ⟨hsub, hred⟩

/-- The unique tree path from a vertex to itself is the constant path. -/
@[simp]
theorem uniqueTreePath_self (T : ScwolTree X) {v : X} (hv : v ∈ T.verts) :
    T.uniqueTreePath hv hv = .nil v :=
  (T.eq_uniqueTreePath hv hv (by simp [hv]) (by simp)).symm

/-- Appending an edge `e` of `T` to `p_T(v, σ)` and reducing yields `p_T(v, τ)`. -/
theorem uniqueTreePath_append_edge (T : ScwolTree X) {v σ τ : X}
    (hv : v ∈ T.verts) (hσ : σ ∈ T.verts) (hτ : τ ∈ T.verts)
    (e : OrientedEdge X σ τ) (he : e.InArrowSet T.arrows) :
    ((T.uniqueTreePath hv hσ).append (.cons e (.nil τ))).reduce =
      T.uniqueTreePath hv hτ := by
  apply T.eq_uniqueTreePath hv hτ
  · apply EdgePath.reduce_inSubgraph
    exact EdgePath.inSubgraph_append (T.uniqueTreePath_inSubgraph hv hσ)
      ((EdgePath.inSubgraph_cons T.verts T.arrows e (.nil τ)).mpr ⟨hσ, he, by simp [hτ]⟩)
  · exact EdgePath.reduce_isReduced _

private theorem length_reduce_append_singleton_lt {X : Type u} [Category.{v} X]
    {x y z : X} (p : EdgePath X x y) (e : OrientedEdge X y z)
    (hp : p.IsReduced) (hnr : ¬ (p.append (.cons e (.nil z))).IsReduced) :
    (p.append (.cons e (.nil z))).reduce.length < p.length := by
  induction p with
  | nil _ => exfalso; exact hnr (by simp)
  | cons e₁ p₁ ih =>
    cases p₁ with
    | nil _ =>
      simp only [EdgePath.cons_append, EdgePath.nil_append] at hnr ⊢
      have hc : OrientedEdge.IsCancel e₁ e := by
        by_contra hnc
        exact hnr ((EdgePath.isReduced_cons_cons e₁ e (.nil z)).mpr ⟨hnc, by simp⟩)
      rcases hc with ⟨rfl, rfl⟩
      simp only [EdgePath.reduce]
      rw [EdgePath.consReduce_nil, EdgePath.consReduce_cons_cancel]
      simp
    | cons e₂ p₂ =>
      have hp_tail := EdgePath.isReduced_tail hp
      have hnc₁₂ : ¬ OrientedEdge.IsCancel e₁ e₂ :=
        ((EdgePath.isReduced_cons_cons e₁ e₂ p₂).mp hp).1
      have hnr_tail : ¬ ((EdgePath.cons e₂ p₂).append (.cons e (.nil z))).IsReduced := by
        intro hred_tail
        apply hnr
        simp only [EdgePath.cons_append]
        exact (EdgePath.isReduced_cons_cons e₁ e₂ _).mpr ⟨hnc₁₂, hred_tail⟩
      have ih_lt := ih e hp_tail hnr_tail
      change (EdgePath.consReduce e₁
        ((EdgePath.cons e₂ p₂).append (.cons e (.nil z))).reduce).length <
        (EdgePath.cons e₁ (.cons e₂ p₂)).length
      generalize hq : ((EdgePath.cons e₂ p₂).append (.cons e (.nil z))).reduce = q
      rw [hq] at ih_lt
      cases q with
      | nil _ =>
        rw [EdgePath.consReduce_nil]
        simp only [EdgePath.length_cons, EdgePath.length_nil] at ih_lt ⊢
        omega
      | cons e' q' =>
        by_cases hc : OrientedEdge.IsCancel e₁ e'
        · rcases hc with ⟨rfl, rfl⟩
          rw [EdgePath.consReduce_cons_cancel]
          simp only [EdgePath.length_cons] at ih_lt ⊢
          omega
        · rw [EdgePath.consReduce_cons_of_not_cancel e₁ e' q' hc]
          simp only [EdgePath.length_cons] at ih_lt ⊢
          omega

/-- For any arrow `a : σ ⟶ τ` in a tree `T`, either `p_T(v, τ) = p_T(v, σ) ++ [fwd a]`
or `p_T(v, σ) = p_T(v, τ) ++ [bwd a]`. -/
theorem uniqueTreePath_edge_cases (T : ScwolTree X) {v σ τ : X}
    (hv : v ∈ T.verts) {a : σ ⟶ τ} (ha : a ∈ T.arrows σ τ) :
    T.uniqueTreePath hv (T.tgt_mem ha) =
      (T.uniqueTreePath hv (T.src_mem ha)).append (.cons (.fwd a) (.nil τ)) ∨
    T.uniqueTreePath hv (T.src_mem ha) =
      (T.uniqueTreePath hv (T.tgt_mem ha)).append (.cons (.bwd a) (.nil σ)) := by
  have hσ := T.src_mem ha
  have hτ := T.tgt_mem ha
  by_cases hred : ((T.uniqueTreePath hv hσ).append (.cons (.fwd a) (.nil τ))).IsReduced
  · left
    have h1 := T.uniqueTreePath_append_edge hv hσ hτ (.fwd a)
      ((OrientedEdge.inArrowSet_fwd T.arrows a).mpr ha)
    rw [EdgePath.reduce_eq_self hred] at h1
    exact h1.symm
  · right
    have hrev_eq := T.uniqueTreePath_append_edge hv hσ hτ (.fwd a)
      ((OrientedEdge.inArrowSet_fwd T.arrows a).mpr ha)
    have hlen_lt : (T.uniqueTreePath hv hτ).length < (T.uniqueTreePath hv hσ).length := by
      rw [← hrev_eq]
      exact length_reduce_append_singleton_lt (T.uniqueTreePath hv hσ) (.fwd a)
        (T.uniqueTreePath_isReduced hv hσ) hred
    have hback : ((T.uniqueTreePath hv hτ).append (.cons (.bwd a) (.nil σ))).IsReduced := by
      by_contra hnr2
      have hback_eq := T.uniqueTreePath_append_edge hv hτ hσ (.bwd a)
        ((OrientedEdge.inArrowSet_bwd T.arrows a).mpr ha)
      have hlen_lt2 : (T.uniqueTreePath hv hσ).length < (T.uniqueTreePath hv hτ).length := by
        rw [← hback_eq]
        exact length_reduce_append_singleton_lt (T.uniqueTreePath hv hτ) (.bwd a)
          (T.uniqueTreePath_isReduced hv hτ) hnr2
      omega
    have h2 := T.uniqueTreePath_append_edge hv hτ hσ (.bwd a)
      ((OrientedEdge.inArrowSet_bwd T.arrows a).mpr ha)
    rw [EdgePath.reduce_eq_self hback] at h2
    exact h2.symm

/-- Singleton tree on a single vertex `v₀` with no arrows. -/
def singleton (v₀ : X) : ScwolTree X where
  verts := {v₀}
  arrows _ _ := ∅
  src_mem := by intro _ _ _ h; exact False.elim h
  tgt_mem := by intro _ _ _ h; exact False.elim h
  no_self_arrow := by intro _ _ h; exact h
  connected := by
    intro v w hv hw
    rw [Set.mem_singleton_iff] at hv hw
    cases hv; cases hw
    exact ⟨.nil v₀, by simp⟩
  acyclic := by
    intro v p hp _
    cases p with
    | nil _ => rfl
    | cons e _ =>
      have he := ((EdgePath.inSubgraph_cons _ _ _ _).mp hp).2.1
      cases e <;> exact False.elim he

private def leTree (T₁ T₂ : ScwolTree X) : Prop :=
  T₁.verts ⊆ T₂.verts ∧ ∀ σ τ : X, T₁.arrows σ τ ⊆ T₂.arrows σ τ

private theorem leTree_refl (T : ScwolTree X) : leTree T T :=
  ⟨Set.Subset.rfl, fun _ _ => Set.Subset.rfl⟩

private theorem leTree_trans {T₁ T₂ T₃ : ScwolTree X}
    (h₁₂ : leTree T₁ T₂) (h₂₃ : leTree T₂ T₃) : leTree T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun σ τ => (h₁₂.2 σ τ).trans (h₂₃.2 σ τ)⟩

private theorem chain_total_leTree {C : Set (ScwolTree X)} (hC : IsChain leTree C)
    {T₁ T₂ : ScwolTree X} (h₁ : T₁ ∈ C) (h₂ : T₂ ∈ C) :
    leTree T₁ T₂ ∨ leTree T₂ T₁ := by
  by_cases hEq : T₁ = T₂
  · subst hEq; exact Or.inl (leTree_refl T₁)
  · exact hC h₁ h₂ hEq

private theorem exists_tree_mem_of_path_in_union {C : Set (ScwolTree X)}
    (hC : IsChain leTree C) {v w : X} (p : EdgePath X v w)
    (hp : p.InSubgraph (⋃ T ∈ C, T.verts) (fun σ τ => ⋃ T ∈ C, T.arrows σ τ)) :
    ∃ T ∈ C, p.InSubgraph T.verts T.arrows := by
  induction p with
  | nil v =>
    have hv : v ∈ ⋃ T ∈ C, T.verts := (EdgePath.inSubgraph_nil _ _ v).mp hp
    rcases Set.mem_iUnion₂.mp hv with ⟨T, hTC, hvT⟩
    exact ⟨T, hTC, (EdgePath.inSubgraph_nil _ _ v).mpr hvT⟩
  | cons e p ih =>
    rcases (EdgePath.inSubgraph_cons _ _ e p).mp hp with ⟨_, he, hp'⟩
    obtain ⟨T₁, hT₁C, hp₁⟩ := ih hp'
    have ⟨T₂, hT₂C, he₂⟩ : ∃ T ∈ C, e.InArrowSet T.arrows := by
      cases e with
      | fwd a =>
        rcases Set.mem_iUnion₂.mp ((OrientedEdge.inArrowSet_fwd _ a).mp he) with ⟨T, hTC, ha⟩
        exact ⟨T, hTC, (OrientedEdge.inArrowSet_fwd _ a).mpr ha⟩
      | bwd a =>
        rcases Set.mem_iUnion₂.mp ((OrientedEdge.inArrowSet_bwd _ a).mp he) with ⟨T, hTC, ha⟩
        exact ⟨T, hTC, (OrientedEdge.inArrowSet_bwd _ a).mpr ha⟩
    have hsub : ∀ {A B : ScwolTree X}, leTree A B →
        ∀ {x y : X} {q : EdgePath X x y},
        q.InSubgraph A.verts A.arrows → q.InSubgraph B.verts B.arrows := by
      intro A B hAB x y q hq
      induction q with
      | nil _ =>
        exact (EdgePath.inSubgraph_nil _ _ _).mpr
          (hAB.1 ((EdgePath.inSubgraph_nil _ _ _).mp hq))
      | cons e' q' ihq =>
        rcases (EdgePath.inSubgraph_cons _ _ e' q').mp hq with ⟨hx, he', hq'⟩
        refine (EdgePath.inSubgraph_cons _ _ e' q').mpr ⟨hAB.1 hx, ?_, ihq hq'⟩
        cases e' with
        | fwd a' => exact hAB.2 _ _ he'
        | bwd a' => exact hAB.2 _ _ he'
    have hT_src : ∀ {T : ScwolTree X} {x y : X} {e' : OrientedEdge X x y},
        e'.InArrowSet T.arrows → x ∈ T.verts := by
      intro T x y e' he'
      cases e' with
      | fwd a' => exact T.src_mem he'
      | bwd a' => exact T.tgt_mem he'
    rcases chain_total_leTree hC hT₁C hT₂C with h₁₂ | h₂₁
    · exact ⟨T₂, hT₂C, (EdgePath.inSubgraph_cons _ _ e p).mpr ⟨hT_src he₂, he₂, hsub h₁₂ hp₁⟩⟩
    · refine ⟨T₁, hT₁C, (EdgePath.inSubgraph_cons _ _ e p).mpr ⟨?_, ?_, hp₁⟩⟩
      · exact h₂₁.1 (hT_src he₂)
      · cases e with
        | fwd a => exact h₂₁.2 _ _ he₂
        | bwd a => exact h₂₁.2 _ _ he₂

private theorem add_leaf_acyclic (T : ScwolTree X) {σ τ : X}
    (hσ : σ ∈ T.verts) (hτ : τ ∉ T.verts) (e₀ : OrientedEdge X σ τ)
    (A' : ∀ x y : X, Set (x ⟶ y))
    (hA'_eq : ∀ {x y : X} (e : OrientedEdge X x y),
      e.InArrowSet A' ↔ e.InArrowSet T.arrows ∨
        (∃ (hx : x = σ) (hy : y = τ), e = hx ▸ hy ▸ e₀) ∨
        (∃ (hx : x = τ) (hy : y = σ), e = hx ▸ hy ▸ e₀.rev))
    {v : X} (p : EdgePath X v v)
    (hp : p.InSubgraph (insert τ T.verts) A') (hred : p.IsReduced) : p = .nil v := by
  have hno_cross : ∀ {x y : X} (q : EdgePath X x y),
      q.InSubgraph (insert τ T.verts) A' → q.IsReduced →
      x ∈ T.verts → y ∈ T.verts → q.InSubgraph T.verts T.arrows := by
    intro x y q hq hqred hx hy
    induction q with
    | nil _ => exact (EdgePath.inSubgraph_nil _ _ _).mpr hx
    | cons e q ih =>
      rename_i v' u' w'
      rcases (EdgePath.inSubgraph_cons _ _ e q).mp hq with ⟨_, he, hq'⟩
      rcases (hA'_eq e).mp he with heT | ⟨hxσ, huτ, heEq⟩ | ⟨hxτ, _, _⟩
      · have huT : u' ∈ T.verts := by
          cases e with
          | fwd a => exact T.tgt_mem heT
          | bwd a => exact T.src_mem heT
        exact (EdgePath.inSubgraph_cons _ _ e q).mpr
          ⟨hx, heT, ih hq' (EdgePath.isReduced_tail hqred) huT hy⟩
      · cases hxσ; cases huτ; cases heEq
        cases q with
        | nil _ => exact absurd hy hτ
        | cons e₂ q₂ =>
          have hnc : ¬ OrientedEdge.IsCancel e₀ e₂ :=
            ((EdgePath.isReduced_cons_cons e₀ e₂ q₂).mp hqred).1
          have he₂ := ((EdgePath.inSubgraph_cons _ _ e₂ q₂).mp hq').2.1
          rcases (hA'_eq e₂).mp he₂ with he₂T | ⟨hEq, _, _⟩ | ⟨_, hyσ, he₂Eq⟩
          · have hτT : τ ∈ T.verts := by
              cases e₂ with
              | fwd a => exact T.src_mem he₂T
              | bwd a => exact T.tgt_mem he₂T
            exact absurd hτT hτ
          · exact absurd (hEq ▸ hσ) hτ
          · cases hyσ; cases he₂Eq
            exact absurd (OrientedEdge.isCancel_rev e₀) hnc
      · exact absurd (hxτ ▸ hx) hτ
  by_cases hv : v ∈ T.verts
  · exact T.acyclic p (hno_cross p hp hred hv hv) hred
  · have hvτ : v = τ := by
      have hv_ins := EdgePath.inSubgraph_start hp
      rcases Set.mem_insert_iff.mp hv_ins with h | h
      · exact h
      · exact absurd h hv
    cases hvτ
    cases p with
    | nil _ => rfl
    | cons e q =>
      rcases (EdgePath.inSubgraph_cons _ _ e q).mp hp with ⟨_, he, hq⟩
      rcases (hA'_eq e).mp he with heT | ⟨hEq, _, _⟩ | ⟨_, huσ, heEq⟩
      · have hτT : τ ∈ T.verts := by
          cases e with
          | fwd a => exact T.src_mem heT
          | bwd a => exact T.tgt_mem heT
        exact absurd hτT hτ
      · exact absurd (hEq ▸ hσ) hτ
      · cases huσ; cases heEq
        suffices ∀ {x y : X} (r : EdgePath X x y) (hy : y = τ),
            r.InSubgraph (insert τ T.verts) A' → r.IsReduced → x ∈ T.verts →
            ∃ (r₁ : EdgePath X x σ) (r₂ : EdgePath X τ τ),
              r = hy.symm ▸ (r₁.append (.cons e₀ r₂)) ∧
                r₁.InSubgraph T.verts T.arrows by
          obtain ⟨r₁, r₂, hr_eq, hr₁_sub⟩ :=
            this q rfl hq (EdgePath.isReduced_tail hred) hσ
          have hr_eq' : q = r₁.append (.cons e₀ r₂) := hr_eq
          have hisred_left : ∀ {a b c : X} (p₁ : EdgePath X a b) (p₂ : EdgePath X b c),
              (p₁.append p₂).IsReduced → p₁.IsReduced := by
            intro a b c p₁ p₂ hp₁₂
            induction p₁ with
            | nil _ => simp
            | cons e' r' ihr =>
              cases r' with
              | nil _ => simp
              | cons e'' r'' =>
                simp only [EdgePath.cons_append] at hp₁₂
                exact (EdgePath.isReduced_cons_cons e' e'' r'').mpr
                  ⟨((EdgePath.isReduced_cons_cons _ _ _).mp hp₁₂).1,
                    ihr p₂ (EdgePath.isReduced_tail hp₁₂)⟩
          have hr₁_red : r₁.IsReduced :=
            hisred_left r₁ (.cons e₀ r₂) (hr_eq' ▸ EdgePath.isReduced_tail hred)
          have hr₁_nil : r₁ = .nil σ := T.acyclic r₁ hr₁_sub hr₁_red
          subst hr₁_nil
          rw [EdgePath.nil_append] at hr_eq'
          subst hr_eq'
          have hnc : ¬ OrientedEdge.IsCancel e₀.rev e₀ :=
            ((EdgePath.isReduced_cons_cons e₀.rev e₀ r₂).mp hred).1
          exact absurd (by simpa [OrientedEdge.rev_rev] using OrientedEdge.isCancel_rev e₀.rev) hnc
        intro x y r hy hr hrred hx
        induction r with
        | nil _ =>
          subst hy
          exact absurd hx hτ
        | @cons x' u' w' e' r' ihr =>
          subst hy
          rcases (EdgePath.inSubgraph_cons _ _ e' r').mp hr with ⟨_, he', hr'⟩
          rcases (hA'_eq e').mp he' with he'T | ⟨hxσ, huτ, he'Eq⟩ | ⟨hxτ, _, _⟩
          · have huT : u' ∈ T.verts := by
              cases e' with
              | fwd a => exact T.tgt_mem he'T
              | bwd a => exact T.src_mem he'T
            obtain ⟨r₁, r₂, hEq, hr₁⟩ := ihr rfl hr' (EdgePath.isReduced_tail hrred) huT
            exact ⟨.cons e' r₁, r₂,
              by rw [EdgePath.cons_append]; exact congrArg (EdgePath.cons e') hEq,
              (EdgePath.inSubgraph_cons _ _ e' r₁).mpr ⟨hx, he'T, hr₁⟩⟩
          · cases hxσ; cases huτ; cases he'Eq
            exact ⟨.nil σ, r', by simp, (EdgePath.inSubgraph_nil _ _ σ).mpr hx⟩
          · exact absurd (hxτ ▸ hx) hτ

/-- Every connected nonempty scwol admits a maximal (spanning) tree. -/
theorem exists_maximalTree {X : Type u} [Category.{v} X]
    (hconn : ScwolConnected X) [Nonempty X] :
    ∃ T : ScwolTree X, T.IsMaximal := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty X›
  have hchain : ∀ C : Set (ScwolTree X), IsChain leTree C →
      ∃ ub : ScwolTree X, ∀ T ∈ C, leTree T ub := by
    intro C hC
    by_cases hne : C.Nonempty
    · refine ⟨{
        verts := ⋃ T ∈ C, T.verts
        arrows := fun σ τ => ⋃ T ∈ C, T.arrows σ τ
        src_mem := by
          intro σ τ a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨T, hTC, haT⟩
          exact Set.mem_iUnion₂.mpr ⟨T, hTC, T.src_mem haT⟩
        tgt_mem := by
          intro σ τ a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨T, hTC, haT⟩
          exact Set.mem_iUnion₂.mpr ⟨T, hTC, T.tgt_mem haT⟩
        no_self_arrow := by
          intro σ a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨T, _, haT⟩
          exact T.no_self_arrow a haT
        connected := by
          intro v w hv hw
          rcases Set.mem_iUnion₂.mp hv with ⟨T₁, hT₁, hv₁⟩
          rcases Set.mem_iUnion₂.mp hw with ⟨T₂, hT₂, hw₂⟩
          have hlift : ∀ {T : ScwolTree X}, T ∈ C → ∀ {x y : X} {p : EdgePath X x y},
              p.InSubgraph T.verts T.arrows →
              p.InSubgraph (⋃ S ∈ C, S.verts) (fun σ τ => ⋃ S ∈ C, S.arrows σ τ) := by
            intro T hTC x y p hp
            induction p with
            | nil _ =>
              exact (EdgePath.inSubgraph_nil _ _ _).mpr
                (Set.mem_iUnion₂.mpr ⟨T, hTC, (EdgePath.inSubgraph_nil _ _ _).mp hp⟩)
            | cons e p ih =>
              rcases (EdgePath.inSubgraph_cons _ _ e p).mp hp with ⟨hx, he, hp'⟩
              refine (EdgePath.inSubgraph_cons _ _ e p).mpr
                ⟨Set.mem_iUnion₂.mpr ⟨T, hTC, hx⟩, ?_, ih hp'⟩
              cases e with
              | fwd a => exact Set.mem_iUnion₂.mpr ⟨T, hTC, he⟩
              | bwd a => exact Set.mem_iUnion₂.mpr ⟨T, hTC, he⟩
          rcases chain_total_leTree hC hT₁ hT₂ with h₁₂ | h₂₁
          · obtain ⟨p, hp⟩ := T₂.connected (h₁₂.1 hv₁) hw₂
            exact ⟨p, hlift hT₂ hp⟩
          · obtain ⟨p, hp⟩ := T₁.connected hv₁ (h₂₁.1 hw₂)
            exact ⟨p, hlift hT₁ hp⟩
        acyclic := by
          intro v p hp hred
          obtain ⟨T, _, hpT⟩ := exists_tree_mem_of_path_in_union hC p hp
          exact T.acyclic p hpT hred
      }, fun T hTC => ⟨Set.subset_biUnion_of_mem (u := fun S : ScwolTree X => S.verts) hTC,
        fun σ τ => Set.subset_biUnion_of_mem (u := fun S : ScwolTree X => S.arrows σ τ) hTC⟩⟩
    · exact ⟨ScwolTree.singleton v₀, fun T hTC => absurd ⟨T, hTC⟩ hne⟩
  let _instPreorder : Preorder (ScwolTree X) := {
    le := leTree
    le_refl := leTree_refl
    le_trans := fun _ _ _ => leTree_trans
  }
  obtain ⟨T, hle₀, hmax⟩ := zorn_le_nonempty_Ici₀ (ScwolTree.singleton v₀)
    (fun C hIci hC T₁ hT₁ => by
      obtain ⟨ub, hub⟩ := hchain C hC
      exact ⟨ub, hub⟩)
    (ScwolTree.singleton v₀) le_rfl
  refine ⟨T, (T.isMaximal_iff).mpr ?_⟩
  intro w
  by_contra hw
  have hv₀ : v₀ ∈ T.verts := hle₀.1 (Set.mem_singleton v₀)
  obtain ⟨p⟩ := hconn v₀ w
  have hex : ∀ {x y : X} (q : EdgePath X x y), x ∈ T.verts → y ∉ T.verts →
      ∃ (σ τ : X), σ ∈ T.verts ∧ τ ∉ T.verts ∧ Nonempty (OrientedEdge X σ τ) := by
    intro x y q hx hy
    induction q with
    | nil _ => exact absurd hx hy
    | cons e q ih =>
      rename_i u _
      by_cases hu : u ∈ T.verts
      · exact ih hu hy
      · exact ⟨_, u, hx, hu, ⟨e⟩⟩
  obtain ⟨σ, τ, hσ, hτ, ⟨e₀⟩⟩ := hex p hv₀ hw
  have hστ : σ ≠ τ := fun h => hτ (h ▸ hσ)
  let A' : ∀ x y : X, Set (x ⟶ y) := fun x y =>
    {b : x ⟶ y | b ∈ T.arrows x y ∨
      match e₀ with
      | .fwd a => ∃ (hx : x = σ) (hy : y = τ), b = hx ▸ hy ▸ a
      | .bwd a => ∃ (hx : x = τ) (hy : y = σ), b = hx ▸ hy ▸ a}
  have hA'_eq : ∀ {x y : X} (e : OrientedEdge X x y),
      e.InArrowSet A' ↔ e.InArrowSet T.arrows ∨
        (∃ (hx : x = σ) (hy : y = τ), e = hx ▸ hy ▸ e₀) ∨
        (∃ (hx : x = τ) (hy : y = σ), e = hx ▸ hy ▸ e₀.rev) := by
    intro x y e
    cases e₀ with
    | fwd a =>
      cases e with
      | fwd b =>
        constructor
        · rintro (hb | ⟨rfl, rfl, rfl⟩)
          · exact Or.inl hb
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · rintro (hb | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
          · exact Or.inl hb
          · cases h; exact Or.inr ⟨rfl, rfl, rfl⟩
          · cases h
      | bwd b =>
        constructor
        · rintro (hb | ⟨rfl, rfl, rfl⟩)
          · exact Or.inl hb
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · rintro (hb | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
          · exact Or.inl hb
          · cases h
          · cases h; exact Or.inr ⟨rfl, rfl, rfl⟩
    | bwd a =>
      cases e with
      | fwd b =>
        constructor
        · rintro (hb | ⟨rfl, rfl, rfl⟩)
          · exact Or.inl hb
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · rintro (hb | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
          · exact Or.inl hb
          · cases h
          · cases h; exact Or.inr ⟨rfl, rfl, rfl⟩
      | bwd b =>
        constructor
        · rintro (hb | ⟨rfl, rfl, rfl⟩)
          · exact Or.inl hb
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · rintro (hb | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
          · exact Or.inl hb
          · cases h; exact Or.inr ⟨rfl, rfl, rfl⟩
          · cases h
  have hsub_lift : ∀ {x y : X} {q : EdgePath X x y},
      q.InSubgraph T.verts T.arrows → q.InSubgraph (insert τ T.verts) A' := by
    intro x y q hq
    induction q with
    | nil _ =>
      exact (EdgePath.inSubgraph_nil _ _ _).mpr
        (Set.mem_insert_of_mem τ ((EdgePath.inSubgraph_nil _ _ _).mp hq))
    | cons e q ih =>
      rcases (EdgePath.inSubgraph_cons _ _ e q).mp hq with ⟨hx, he, hq'⟩
      exact (EdgePath.inSubgraph_cons _ _ e q).mpr
        ⟨Set.mem_insert_of_mem τ hx, (hA'_eq e).mpr (Or.inl he), ih hq'⟩
  let T' : ScwolTree X := {
    verts := insert τ T.verts
    arrows := A'
    src_mem := by
      intro x y b hb
      rcases hb with hb | hb
      · exact Set.mem_insert_of_mem τ (T.src_mem hb)
      · cases e₀ with
        | fwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx; cases hy
          exact Set.mem_insert_of_mem τ hσ
        | bwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx; cases hy
          exact Set.mem_insert τ T.verts
    tgt_mem := by
      intro x y b hb
      rcases hb with hb | hb
      · exact Set.mem_insert_of_mem τ (T.tgt_mem hb)
      · cases e₀ with
        | fwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx; cases hy
          exact Set.mem_insert τ T.verts
        | bwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx; cases hy
          exact Set.mem_insert_of_mem τ hσ
    no_self_arrow := by
      intro x b hb
      rcases hb with hb | hb
      · exact T.no_self_arrow b hb
      · cases e₀ with
        | fwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx
          exact hστ hy
        | bwd a =>
          rcases hb with ⟨hx, hy, _⟩
          cases hx
          exact hστ hy.symm
    connected := by
      intro x y hx hy
      have he₀_mem : e₀.InArrowSet A' := (hA'_eq e₀).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have he₀_rev_mem : e₀.rev.InArrowSet A' :=
        (hA'_eq e₀.rev).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      rcases Set.mem_insert_iff.mp hx with hxτ | hxT <;>
        rcases Set.mem_insert_iff.mp hy with hyτ | hyT
      · cases hxτ; cases hyτ
        exact ⟨.nil τ, (EdgePath.inSubgraph_nil _ _ τ).mpr (Set.mem_insert τ T.verts)⟩
      · cases hxτ
        obtain ⟨q, hq⟩ := T.connected hσ hyT
        exact ⟨.cons e₀.rev q,
          (EdgePath.inSubgraph_cons _ _ _ _).mpr
            ⟨Set.mem_insert τ T.verts, he₀_rev_mem, hsub_lift hq⟩⟩
      · cases hyτ
        obtain ⟨q, hq⟩ := T.connected hxT hσ
        exact ⟨q.append (.cons e₀ (.nil τ)),
          EdgePath.inSubgraph_append (hsub_lift hq)
            ((EdgePath.inSubgraph_cons _ _ _ _).mpr
              ⟨Set.mem_insert_of_mem τ hσ, he₀_mem,
                (EdgePath.inSubgraph_nil _ _ τ).mpr (Set.mem_insert τ T.verts)⟩)⟩
      · obtain ⟨q, hq⟩ := T.connected hxT hyT
        exact ⟨q, hsub_lift hq⟩
    acyclic := fun {v} p hp hred => add_leaf_acyclic T hσ hτ e₀ A' hA'_eq p hp hred
  }
  have hTT' : T ≤ T' := ⟨Set.subset_insert τ T.verts, fun _ _ _ hb => Or.inl hb⟩
  have hT'T : T' ≤ T := hmax hTT'
  exact hτ (hT'T.1 (Set.mem_insert τ T.verts))

end ScwolTree

end

end GeometricGroupTheory
