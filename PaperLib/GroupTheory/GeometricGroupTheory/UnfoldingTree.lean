module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph

import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Max

/-!
# Directed Unfolding Trees, Half-Trees, Geometric Density, and Focal Unfolding Cycles

This module develops foundational combinatorial and group-theoretic structures for trees
arising as directed unfoldings of quivers, half-tree decompositions of trees, geometric density
of tree automorphism groups, and focal unfolding cycles:

1. **Directed unfolding tree of a quiver (`Quiver.UnfoldingVertex`, `Quiver.UnfoldingHom`,
   `Quiver.unfoldingRoot`, `Quiver.unfoldingUnderlyingGraph`)**: vertices are directed paths
   starting at a base vertex `R`, arrows are one-step path extensions, the underlying simple
   graph is a combinatorial tree (`Quiver.isTree_unfoldingUnderlyingGraph`), locally finite
   whenever the quiver has finitely many vertices and arrows
   (`Quiver.instLocallyFiniteUnfoldingUnderlyingGraph`), with root degree equal to
   `Fintype.card (Quiver.Star R)` (`Quiver.degree_unfoldingUnderlyingGraph_root`) and non-root
   degrees equal to `1 + Fintype.card (Quiver.Star v)`
   (`Quiver.degree_unfoldingUnderlyingGraph_cons`).
2. **Leaflessness, cocompactness, half-trees, and geometric density (`SimpleGraph.IsLeafless`,
   `SimpleGraph.IsCocompact`, `SimpleGraph.orientedHalfTree`, `SimpleGraph.IsGeometricallyDense`)**:
   degree-at-least-$2$ graphs, finiteness of vertex orbits under `G ≃g G`, connected components
   after deleting a single edge in a tree (`SimpleGraph.orientedHalfTree_disjoint_symm`,
   `SimpleGraph.orientedHalfTree_union_symm`, `SimpleGraph.orientedHalfTree_mono_step`,
   `SimpleGraph.orientedHalfTree_ssubset_step`, `SimpleGraph.Iso.image_orientedHalfTree`),
   strict nesting under geometric density
   (`SimpleGraph.IsGeometricallyDense.exists_ssubset_of_isLeafless`), and endpoint containment
   for nested half-trees (`SimpleGraph.orientedHalfTree_ssubset_parent_of_tree`).
3. **Focal unfolding cycles (`Quiver.FocalCycleVertex`, `Quiver.FocalCycleQuiver`,
   `SimpleGraph.focalCycleTree`)**: unfolding trees of periodic focal cycle quivers of period
   `N ≥ 1` with multiplicity function `k : Fin N → ℕ`, shown to be locally finite trees
   (`SimpleGraph.isTree_focalCycleTree`, `SimpleGraph.instLocallyFiniteFocalCycleTree`) that are
   leafless whenever `∀ i, 1 ≤ k i` (`SimpleGraph.isLeafless_focalCycleTree`).

## Main declarations

* `Quiver.UnfoldingVertex`, `Quiver.UnfoldingHom`, `Quiver.instQuiverUnfoldingVertex`,
  `Quiver.unfoldingRoot`, `Quiver.unfoldingUnderlyingGraph`,
  `Quiver.isTree_unfoldingUnderlyingGraph`, `Quiver.instLocallyFiniteUnfoldingUnderlyingGraph`,
  `Quiver.degree_unfoldingUnderlyingGraph_root`, `Quiver.degree_unfoldingUnderlyingGraph_cons`.
* `SimpleGraph.IsLeafless`, `SimpleGraph.isLeafless_def`, `SimpleGraph.isLeafless_iff`,
  `SimpleGraph.Iso.isLeafless_iff`.
* `SimpleGraph.IsCocompact`, `SimpleGraph.isCocompact_def`, `SimpleGraph.isCocompact_iff`,
  `SimpleGraph.isCocompact_of_isPretransitive`, `SimpleGraph.isCocompact_of_finite`,
  `SimpleGraph.Iso.isCocompact_iff`.
* `SimpleGraph.orientedHalfTree`, `SimpleGraph.orientedHalfTree_def`,
  `SimpleGraph.mem_orientedHalfTree_iff`,
  `SimpleGraph.self_mem_orientedHalfTree`, `SimpleGraph.fst_notMem_orientedHalfTree`,
  `SimpleGraph.orientedHalfTree_disjoint_symm`, `SimpleGraph.orientedHalfTree_union_symm`,
  `SimpleGraph.orientedHalfTree_mono_step`, `SimpleGraph.orientedHalfTree_ssubset_step`,
  `SimpleGraph.Iso.mem_orientedHalfTree_iff`, `SimpleGraph.Iso.image_orientedHalfTree`.
* `SimpleGraph.IsGeometricallyDense`, `SimpleGraph.isGeometricallyDense_def`,
  `SimpleGraph.isGeometricallyDense_iff`,
  `SimpleGraph.IsGeometricallyDense.exists_ssubset_of_isLeafless`,
  `SimpleGraph.orientedHalfTree_ssubset_parent_of_tree`.
* `Quiver.FocalCycleVertex`, `Quiver.FocalCycleQuiver`, `Quiver.FocalCycleHom`,
  `SimpleGraph.focalCycleTree`, `SimpleGraph.focalCycleTree_def`,
  `SimpleGraph.isTree_focalCycleTree`, `SimpleGraph.instLocallyFiniteFocalCycleTree`,
  `SimpleGraph.isLeafless_focalCycleTree`.

## Source notes

None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### 1. Directed Unfolding Tree of a Quiver -/

namespace Quiver

section UnfoldingTree

/-- A vertex in the directed unfolding tree of a quiver `V` rooted at `R`, consisting of a
target vertex in `V` together with a directed path from `R` to `target`. -/
@[ext]
structure UnfoldingVertex {V : Type u} [Quiver.{v} V] (R : V) where
  /-- Terminal vertex of the directed path in `V`. -/
  target : V
  /-- Directed path from the root `R` to `target`. -/
  path : Quiver.Path R target

/-- A directed arrow in the unfolding tree from `p` to `q`, given by a quiver arrow
`p.target ⟶ q.target` witnessing that `q.path` extends `p.path` by one step. -/
@[ext]
structure UnfoldingHom {V : Type u} [Quiver.{v} V] {R : V} (p q : UnfoldingVertex R) where
  /-- Underlying quiver arrow from `p.target` to `q.target`. -/
  arrow : p.target ⟶ q.target
  /-- Compatibility showing `q.path` is obtained by appending `arrow` to `p.path`. -/
  eq_cons : q.path = p.path.cons arrow

/-- Between any two vertices `p` and `q` in the unfolding tree, there is at most one
`UnfoldingHom p q`. -/
instance instSubsingletonUnfoldingHom {V : Type u} [Quiver.{v} V] {R : V}
    (p q : UnfoldingVertex R) : Subsingleton (UnfoldingHom p q) where
  allEq e₁ e₂ := by
    have hcons : p.path.cons e₁.arrow = p.path.cons e₂.arrow :=
      e₁.eq_cons.symm.trans e₂.eq_cons
    exact UnfoldingHom.ext (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons hcons))

/-- Quiver structure on `UnfoldingVertex R` with arrows in `Type (max u v)`. -/
instance instQuiverUnfoldingVertex {V : Type u} [Quiver.{v} V] (R : V) :
    Quiver.{max u v} (UnfoldingVertex R) where
  Hom p q := ULift.{u} (UnfoldingHom p q)

/-- Between any two vertices `p` and `q` in `UnfoldingVertex R`, there is at most one
arrow `p ⟶ q`. -/
instance instSubsingletonUnfoldingVertexHom {V : Type u} [Quiver.{v} V] {R : V}
    (p q : UnfoldingVertex R) : Subsingleton (p ⟶ q) :=
  Equiv.ulift.subsingleton

/-- The root vertex `⟨R, Quiver.Path.nil⟩` of the unfolding tree rooted at `R`. -/
def unfoldingRoot {V : Type u} [Quiver.{v} V] (R : V) : UnfoldingVertex R :=
  ⟨R, Quiver.Path.nil⟩

@[simp]
theorem unfoldingRoot_target {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingRoot R).target = R :=
  rfl

@[simp]
theorem unfoldingRoot_path {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingRoot R).path = Quiver.Path.nil :=
  rfl

/-- Canonical `Inhabited` instance on `UnfoldingVertex R` given by `unfoldingRoot R`. -/
instance instInhabitedUnfoldingVertex {V : Type u} [Quiver.{v} V] (R : V) :
    Inhabited (UnfoldingVertex R) :=
  ⟨unfoldingRoot R⟩

/-- The underlying undirected simple graph of the directed unfolding tree rooted at `R`. -/
def unfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V] (R : V) :
    SimpleGraph (UnfoldingVertex R) :=
  TauCeti.Quiver.underlyingGraph (UnfoldingVertex R)

/-- Definitional unfolding of `Quiver.unfoldingUnderlyingGraph`. -/
theorem unfoldingUnderlyingGraph_def {V : Type u} [Quiver.{v} V] (R : V) :
    unfoldingUnderlyingGraph R = TauCeti.Quiver.underlyingGraph (UnfoldingVertex R) :=
  rfl

/-- Two vertices in `unfoldingUnderlyingGraph R` are adjacent iff a directed unfolding arrow
joins them in one direction or the other. -/
@[simp]
theorem unfoldingUnderlyingGraph_adj {V : Type u} [Quiver.{v} V] {R : V}
    {p q : UnfoldingVertex R} :
    (unfoldingUnderlyingGraph R).Adj p q ↔ Nonempty (p ⟶ q) ∨ Nonempty (q ⟶ p) := by
  rw [unfoldingUnderlyingGraph_def, TauCeti.Quiver.underlyingGraph_adj, and_iff_right_iff_imp]
  rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;> rintro rfl
  · have hlen := congrArg Quiver.Path.length e.down.eq_cons
    rw [Quiver.Path.length_cons] at hlen
    omega
  · have hlen := congrArg Quiver.Path.length e.down.eq_cons
    rw [Quiver.Path.length_cons] at hlen
    omega

private lemma unfoldingHom_left_injective {V : Type u} [Quiver.{v} V] {R : V}
    {p₁ p₂ q : UnfoldingVertex R} (e₁ : p₁ ⟶ q) (e₂ : p₂ ⟶ q) : p₁ = p₂ := by
  have hcons : p₁.path.cons e₁.down.arrow = p₂.path.cons e₂.down.arrow :=
    e₁.down.eq_cons.symm.trans e₂.down.eq_cons
  exact UnfoldingVertex.ext
    (Quiver.Path.obj_eq_of_cons_eq_cons hcons)
    (Quiver.Path.heq_of_cons_eq_cons hcons)

private lemma nonempty_hom_of_adj_of_length_le {V : Type u} [Quiver.{v} V] {R : V}
    {p q : UnfoldingVertex R} (hadj : (unfoldingUnderlyingGraph R).Adj p q)
    (hlen : q.path.length ≤ p.path.length) : Nonempty (q ⟶ p) := by
  rcases unfoldingUnderlyingGraph_adj.mp hadj with ⟨⟨e⟩⟩ | hqp
  · have hlen' := congrArg Quiver.Path.length e.down.eq_cons
    rw [Quiver.Path.length_cons] at hlen'
    omega
  · exact hqp

private lemma reachable_unfoldingRoot {V : Type u} [Quiver.{v} V] {R : V}
    (p : UnfoldingVertex R) :
    (unfoldingUnderlyingGraph R).Reachable (unfoldingRoot R) p := by
  rcases p with ⟨v, path⟩
  induction path with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons b c path arrow ih =>
    have hadj : (unfoldingUnderlyingGraph R).Adj ⟨b, path⟩ ⟨c, path.cons arrow⟩ :=
      unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨arrow, rfl⟩⟩)
    exact ih.trans hadj.reachable

/-- The underlying graph `unfoldingUnderlyingGraph R` is connected for any quiver `V` and root
`R : V`. -/
theorem connected_unfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingUnderlyingGraph R).Connected :=
  ⟨fun p q ↦ (reachable_unfoldingRoot p).symm.trans (reachable_unfoldingRoot q)⟩

/-- The underlying graph `unfoldingUnderlyingGraph R` is acyclic for any quiver `V` and root
`R : V`. -/
theorem isAcyclic_unfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingUnderlyingGraph R).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨w, hw_mem, hmax⟩ := Finset.exists_max_image c.support.toFinset
    (fun x : UnfoldingVertex R ↦ x.path.length) ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hnil := hc'.not_nil
  have hadj₁ : (unfoldingUnderlyingGraph R).Adj w c'.snd := c'.adj_snd hnil
  have hadj₂ : (unfoldingUnderlyingGraph R).Adj w c'.penultimate :=
    (c'.adj_penultimate hnil).symm
  have hsnd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support (c'.length - 1))
  obtain ⟨e₁⟩ := nonempty_hom_of_adj_of_length_le hadj₁
    (hmax c'.snd (List.mem_toFinset.mpr hsnd_mem))
  obtain ⟨e₂⟩ := nonempty_hom_of_adj_of_length_le hadj₂
    (hmax c'.penultimate (List.mem_toFinset.mpr hpen_mem))
  exact hc'.snd_ne_penultimate (unfoldingHom_left_injective e₁ e₂)

/-- The underlying simple graph `unfoldingUnderlyingGraph R` of the directed unfolding tree of any
quiver `V` rooted at `R : V` is a combinatorial tree. -/
theorem isTree_unfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingUnderlyingGraph R).IsTree where
  connected := connected_unfoldingUnderlyingGraph R
  isAcyclic := isAcyclic_unfoldingUnderlyingGraph R

/-- Equivalence between neighbors of `unfoldingRoot R` in `unfoldingUnderlyingGraph R` and the
outgoing star `Quiver.Star R`. -/
def unfoldingNeighborSetRootEquiv {V : Type u} [Quiver.{v} V] (R : V) :
    (unfoldingUnderlyingGraph R).neighborSet (unfoldingRoot R) ≃ Quiver.Star R where
  toFun
    | ⟨⟨_, .nil⟩, hq⟩ => False.elim (hq.ne rfl)
    | ⟨⟨v, .cons (b := b) p₀ a⟩, hq⟩ =>
      have hp₀ : p₀.length = 0 := by
        rcases unfoldingUnderlyingGraph_adj.mp hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
        · have hlen := congrArg Quiver.Path.length e.down.eq_cons
          dsimp only [unfoldingRoot] at hlen
          simp only [Quiver.Path.length_cons, Quiver.Path.length_nil] at hlen
          omega
      have hb : b = R := (Quiver.Path.eq_of_length_zero p₀ hp₀).symm
      ⟨v, hb ▸ a⟩
  invFun s :=
    ⟨⟨s.1, Quiver.Path.nil.cons s.2⟩,
      unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨s.2, rfl⟩⟩)⟩
  left_inv := by
    rintro ⟨⟨v, path⟩, hq⟩
    cases path with
    | nil => exact False.elim (hq.ne rfl)
    | @cons b _ p₀ a =>
      have hp₀ : p₀.length = 0 := by
        rcases unfoldingUnderlyingGraph_adj.mp hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
        · have hlen := congrArg Quiver.Path.length e.down.eq_cons
          dsimp only [unfoldingRoot] at hlen
          simp only [Quiver.Path.length_cons, Quiver.Path.length_nil] at hlen
          omega
      have hb : b = R := (Quiver.Path.eq_of_length_zero p₀ hp₀).symm
      subst hb
      have hp₀_nil : p₀ = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero p₀ hp₀
      subst hp₀_nil
      rfl
  right_inv := by
    rintro ⟨v, a⟩
    rfl

/-- Equivalence between neighbors of a non-root vertex `⟨v, p.path.cons a⟩` in
`unfoldingUnderlyingGraph R` and `Unit ⊕ Quiver.Star v` (parent plus outgoing star). -/
def unfoldingNeighborSetConsEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (p : UnfoldingVertex R) {v : V} (a : p.target ⟶ v) :
    (unfoldingUnderlyingGraph R).neighborSet ⟨v, p.path.cons a⟩ ≃ Unit ⊕ Quiver.Star v where
  toFun
    | ⟨⟨u, path⟩, hq⟩ =>
      if hlen : path.length ≤ p.path.length then
        Sum.inl ()
      else
        match path with
        | .nil => False.elim (hlen (Nat.zero_le _))
        | .cons (b := b) p₀ a' =>
          have hb : b = v := by
            rcases unfoldingUnderlyingGraph_adj.mp hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
            · exact Quiver.Path.obj_eq_of_cons_eq_cons e.down.eq_cons
            · change ¬ p₀.length + 1 ≤ p.path.length at hlen
              have hlen' : p.path.length + 1 = (p₀.length + 1) + 1 :=
                congrArg Quiver.Path.length e.down.eq_cons
              omega
          Sum.inr ⟨u, hb ▸ a'⟩
  invFun
    | Sum.inl () =>
      ⟨p, unfoldingUnderlyingGraph_adj.mpr (Or.inr ⟨ULift.up ⟨a, rfl⟩⟩)⟩
    | Sum.inr ⟨u, a'⟩ =>
      ⟨⟨u, (p.path.cons a).cons a'⟩,
        unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨a', rfl⟩⟩)⟩
  left_inv := by
    rintro ⟨⟨u, path⟩, hq⟩
    dsimp only
    split_ifs with hlen
    · rcases unfoldingUnderlyingGraph_adj.mp hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · have hlen' : path.length = (p.path.length + 1) + 1 :=
          congrArg Quiver.Path.length e.down.eq_cons
        omega
      · have hp_eq : p = (⟨u, path⟩ : UnfoldingVertex R) :=
          unfoldingHom_left_injective (ULift.up ⟨a, rfl⟩) e
        exact Subtype.ext hp_eq
    · cases path with
      | nil => exact False.elim (hlen (Nat.zero_le _))
      | @cons b _ p₀ a' =>
        rcases unfoldingUnderlyingGraph_adj.mp hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
        · have hb : b = v := Quiver.Path.obj_eq_of_cons_eq_cons e.down.eq_cons
          have hp₀ : p₀ ≍ p.path.cons a := Quiver.Path.heq_of_cons_eq_cons e.down.eq_cons
          subst hb
          have hp₀' : p₀ = p.path.cons a := eq_of_heq hp₀
          subst hp₀'
          rfl
        · change ¬ p₀.length + 1 ≤ p.path.length at hlen
          have hlen' : p.path.length + 1 = (p₀.length + 1) + 1 :=
            congrArg Quiver.Path.length e.down.eq_cons
          omega
  right_inv := by
    rintro (⟨⟩ | ⟨u, a'⟩)
    · dsimp only
      split_ifs with hlen
      · rfl
      · exact absurd le_rfl hlen
    · dsimp only
      split_ifs with hlen
      · change (p.path.length + 1) + 1 ≤ p.path.length at hlen
        omega
      · rfl

/-- When `V` and all arrow types `a ⟶ b` are finite, `unfoldingUnderlyingGraph R` is locally
finite. -/
noncomputable instance instLocallyFiniteUnfoldingUnderlyingGraph {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] (R : V) :
    (unfoldingUnderlyingGraph R).LocallyFinite := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  rintro ⟨v, path⟩
  cases path with
  | nil => exact Fintype.ofEquiv _ (unfoldingNeighborSetRootEquiv R).symm
  | @cons b _ path₀ a =>
    exact Fintype.ofEquiv _ (unfoldingNeighborSetConsEquiv ⟨b, path₀⟩ a).symm

/-- In `unfoldingUnderlyingGraph R`, the degree of the root vertex `unfoldingRoot R` equals
`Fintype.card (Quiver.Star R)`. -/
theorem degree_unfoldingUnderlyingGraph_root {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (R : V) :
    (unfoldingUnderlyingGraph R).degree (unfoldingRoot R) =
      Fintype.card (Quiver.Star R) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (unfoldingNeighborSetRootEquiv R)

/-- In `unfoldingUnderlyingGraph R`, the degree of any non-root vertex `q = ⟨v, p.path.cons a⟩`
equals `1 + Fintype.card (Quiver.Star q.target)`. -/
theorem degree_unfoldingUnderlyingGraph_cons {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {R : V}
    (p : UnfoldingVertex R) {v : V} (a : p.target ⟶ v) :
    (unfoldingUnderlyingGraph R).degree ⟨v, p.path.cons a⟩ =
      1 + Fintype.card (Quiver.Star (⟨v, p.path.cons a⟩ : UnfoldingVertex R).target) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (unfoldingNeighborSetConsEquiv p a), Fintype.card_sum,
    Fintype.card_unit]

end UnfoldingTree

end Quiver

/-! ### 2. Leaflessness, Cocompactness, Half-Trees, and Geometric Density -/

namespace SimpleGraph

section LeaflessAndCocompact

/-- A locally finite simple graph is **leafless** if every vertex has degree at least `2`. -/
def IsLeafless {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ v : V, 2 ≤ G.degree v

/-- Definitional unfolding of `SimpleGraph.IsLeafless`. -/
theorem isLeafless_def {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsLeafless = ∀ v : V, 2 ≤ G.degree v :=
  rfl

/-- Characterization of `SimpleGraph.IsLeafless`. -/
@[simp, grind =]
theorem isLeafless_iff {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsLeafless ↔ ∀ v : V, 2 ≤ G.degree v :=
  Iff.rfl

/-- Leaflessness is invariant under graph isomorphisms. -/
theorem Iso.isLeafless_iff {V : Type u} {W : Type w} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (f : G ≃g G') :
    G.IsLeafless ↔ G'.IsLeafless := by
  simp only [SimpleGraph.isLeafless_iff]
  constructor
  · intro h w
    simpa [f.degree_eq (f.symm w)] using h (f.symm w)
  · intro h v
    rw [← f.degree_eq v]
    exact h (f v)

/-- A simple graph `G` is **cocompact** if its automorphism group `G ≃g G` acts on the vertex
type with finitely many orbits. -/
def IsCocompact {V : Type u} (G : SimpleGraph V) : Prop :=
  Finite (MulAction.orbitRel.Quotient (G ≃g G) V)

/-- Definitional unfolding of `SimpleGraph.IsCocompact`. -/
theorem isCocompact_def {V : Type u} (G : SimpleGraph V) :
    G.IsCocompact = Finite (MulAction.orbitRel.Quotient (G ≃g G) V) :=
  rfl

/-- Characterization of `SimpleGraph.IsCocompact`. -/
@[simp, grind =]
theorem isCocompact_iff {V : Type u} (G : SimpleGraph V) :
    G.IsCocompact ↔ Finite (MulAction.orbitRel.Quotient (G ≃g G) V) :=
  Iff.rfl

/-- Any vertex-transitive simple graph is cocompact. -/
theorem isCocompact_of_isPretransitive {V : Type u} (G : SimpleGraph V)
    [MulAction.IsPretransitive (G ≃g G) V] : G.IsCocompact := by
  rw [isCocompact_iff]
  have : Subsingleton (MulAction.orbitRel.Quotient (G ≃g G) V) :=
    (MulAction.pretransitive_iff_subsingleton_quotient (G ≃g G) V).mp inferInstance
  exact Finite.of_subsingleton

/-- Any finite simple graph is cocompact. -/
theorem isCocompact_of_finite {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.IsCocompact := by
  rw [isCocompact_iff]
  exact Quotient.finite (MulAction.orbitRel (G ≃g G) V)

private def orbitQuotientEquivOfIso {V : Type u} {W : Type w}
    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    MulAction.orbitRel.Quotient (G ≃g G) V ≃
      MulAction.orbitRel.Quotient (G' ≃g G') W where
  toFun := Quotient.map f fun u v ⟨g, hgu⟩ ↦
    ⟨(f.symm.trans g).trans f, by simp [← hgu]⟩
  invFun := Quotient.map f.symm fun u v ⟨g, hgu⟩ ↦
    ⟨(f.trans g).trans f.symm, by simp [← hgu]⟩
  left_inv q := Quotient.inductionOn q fun v ↦ congrArg Quotient.mk'' (f.symm_apply_apply v)
  right_inv q := Quotient.inductionOn q fun w ↦ congrArg Quotient.mk'' (f.apply_symm_apply w)

/-- Cocompactness is invariant under graph isomorphisms. -/
theorem Iso.isCocompact_iff {V : Type u} {W : Type w}
    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    G.IsCocompact ↔ G'.IsCocompact :=
  Equiv.finite_iff (orbitQuotientEquivOfIso f)

end LeaflessAndCocompact

section HalfTreeAndGeometricDensity

/-- The **half-tree** (or branch) `orientedHalfTree T u v` determined by an oriented pair `(u, v)`,
defined as the connected component of `v` in `T` after deleting the edge `s(u, v)`. -/
def orientedHalfTree {V : Type u} (T : SimpleGraph V) (u v : V) : Set V :=
  {x : V | (T.deleteEdges {s(u, v)}).Reachable v x}

/-- Definitional unfolding of `SimpleGraph.orientedHalfTree`. -/
theorem orientedHalfTree_def {V : Type u} (T : SimpleGraph V) (u v : V) :
    orientedHalfTree T u v = {x : V | (T.deleteEdges {s(u, v)}).Reachable v x} :=
  rfl

/-- Membership characterization for `SimpleGraph.orientedHalfTree`. -/
@[simp, grind =]
theorem mem_orientedHalfTree_iff {V : Type u} (T : SimpleGraph V) (u v x : V) :
    x ∈ orientedHalfTree T u v ↔ (T.deleteEdges {s(u, v)}).Reachable v x :=
  Iff.rfl

/-- The target vertex `v` always belongs to `orientedHalfTree T u v`. -/
theorem self_mem_orientedHalfTree {V : Type u} (T : SimpleGraph V) (u v : V) :
    v ∈ orientedHalfTree T u v :=
  Reachable.rfl

/-- In a tree `T`, if `u` and `v` are adjacent, then `u ∉ orientedHalfTree T u v`. -/
theorem fst_notMem_orientedHalfTree {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : u ∉ orientedHalfTree T u v := by
  have hbridge : T.IsBridge s(u, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  rw [mem_orientedHalfTree_iff, reachable_comm]
  exact isBridge_iff.mp hbridge

/-- In a tree `T`, the opposite half-trees `orientedHalfTree T u v` and `orientedHalfTree T v u`
of an edge
`T.Adj u v` are disjoint. -/
theorem orientedHalfTree_disjoint_symm {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : Disjoint (orientedHalfTree T u v) (orientedHalfTree T v u) := by
  rw [Set.disjoint_left]
  intro x hxv hxu
  rw [mem_orientedHalfTree_iff] at hxv hxu
  rw [Sym2.eq_swap] at hxu
  exact fst_notMem_orientedHalfTree hT huv (hxv.trans hxu.symm)

/-- In a tree `T`, the opposite half-trees `orientedHalfTree T u v` and `orientedHalfTree T v u`
of an edge
`T.Adj u v` cover the entire vertex set `Set.univ`. -/
theorem orientedHalfTree_union_symm {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : orientedHalfTree T u v ∪ orientedHalfTree T v u = Set.univ := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hx : x ∈ orientedHalfTree T u v
  · exact Or.inl hx
  · rw [mem_orientedHalfTree_iff] at hx
    obtain ⟨p, hp⟩ := (hT.connected v x).exists_isPath
    have he : s(u, v) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hx
    cases p with
    | nil => simp at he
    | @cons _ w _ hvw q =>
      have hv_notMem : v ∉ q.support := (Walk.cons_isPath_iff hvw q).mp hp |>.2
      have he_notMem : s(u, v) ∉ q.edges :=
        fun hmem ↦ hv_notMem (q.snd_mem_support_of_mem_edges hmem)
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | heq
      · cases Sym2.eq_iff.mp heq with
        | inl h => exact absurd h.1 huv.ne
        | inr h =>
          obtain ⟨rfl, _⟩ := h
          exact Or.inr (reachable_deleteEdges_iff_exists_walk.mpr
            ⟨q, by rwa [Sym2.eq_swap]⟩)
      · exact absurd heq he_notMem

/-- In a tree `T`, advancing along an edge `T.Adj v w` with `w ≠ u` nests `orientedHalfTree T v w`
inside `orientedHalfTree T u v`. -/
theorem orientedHalfTree_mono_step {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    orientedHalfTree T v w ⊆ orientedHalfTree T u v := by
  classical
  intro x hx
  rw [mem_orientedHalfTree_iff] at hx ⊢
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hx
  have hv_notMem : v ∉ p.support := fun hv ↦ fst_notMem_orientedHalfTree hT hvw
    (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p.takeUntil v hv, fun hmem ↦ hp (p.edges_takeUntil_subset_edges hv hmem)⟩)
  have hwx : (T.deleteEdges {s(u, v)}).Reachable w x :=
    reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p, fun hmem ↦ hv_notMem (p.snd_mem_support_of_mem_edges hmem)⟩
  have hne_edge : s(v, w) ≠ s(u, v) := fun heq ↦ by
    cases Sym2.eq_iff.mp heq with
    | inl h => exact huv.ne h.1.symm
    | inr h => exact hwu h.2
  exact (deleteEdges_adj.mpr ⟨hvw, hne_edge⟩).reachable.trans hwx

/-- In a tree `T`, advancing along an edge `T.Adj v w` with `w ≠ u` strictly nests
`orientedHalfTree T v w` inside `orientedHalfTree T u v`. -/
theorem orientedHalfTree_ssubset_step {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    orientedHalfTree T v w ⊂ orientedHalfTree T u v :=
  (Set.ssubset_iff_of_subset (orientedHalfTree_mono_step hT huv hvw hwu)).mpr
    ⟨v, self_mem_orientedHalfTree T u v, fst_notMem_orientedHalfTree hT hvw⟩

private def deleteEdgesSingletonIso {V : Type u} {W : Type w}
    {T : SimpleGraph V} {T' : SimpleGraph W} (f : T ≃g T') (u v : V) :
    T.deleteEdges {s(u, v)} ≃g T'.deleteEdges {s(f u, f v)} where
  toEquiv := f.toEquiv
  map_rel_iff' {a b} := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv, f.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    simp only [Sym2.eq_iff, f.injective.eq_iff]

/-- Graph isomorphisms preserve membership in half-trees. -/
theorem Iso.mem_orientedHalfTree_iff {V : Type u} {W : Type w}
    {T : SimpleGraph V} {T' : SimpleGraph W} (f : T ≃g T') (u v x : V) :
    f x ∈ orientedHalfTree T' (f u) (f v) ↔ x ∈ orientedHalfTree T u v :=
  (deleteEdgesSingletonIso f u v).reachable_iff

/-- Graph isomorphisms map half-trees to half-trees. -/
@[simp]
theorem Iso.image_orientedHalfTree {V : Type u} {W : Type w}
    {T : SimpleGraph V} {T' : SimpleGraph W} (f : T ≃g T') (u v : V) :
    f '' orientedHalfTree T u v = orientedHalfTree T' (f u) (f v) := by
  ext y
  rw [Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (f.mem_orientedHalfTree_iff u v x).mpr hx,
    fun hy ↦ ⟨f.symm y, (f.mem_orientedHalfTree_iff u v (f.symm y)).mp (by simpa using hy),
      f.apply_symm_apply y⟩⟩

/-- A simple graph `T` is **geometrically dense** if every half-tree `orientedHalfTree T u₁ v₁`
associated with an edge `T.Adj u₁ v₁` can be mapped into any half-tree `orientedHalfTree T u₂ v₂`
associated with an edge `T.Adj u₂ v₂` by an automorphism `g : T ≃g T`. -/
def IsGeometricallyDense {V : Type u} (T : SimpleGraph V) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, T.Adj u₁ v₁ → T.Adj u₂ v₂ →
    ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊆ orientedHalfTree T u₂ v₂

/-- Definitional unfolding of `SimpleGraph.IsGeometricallyDense`. -/
theorem isGeometricallyDense_def {V : Type u} (T : SimpleGraph V) :
    T.IsGeometricallyDense =
      ∀ u₁ v₁ u₂ v₂ : V, T.Adj u₁ v₁ → T.Adj u₂ v₂ →
        ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊆ orientedHalfTree T u₂ v₂ :=
  rfl

/-- Characterization of `SimpleGraph.IsGeometricallyDense`. -/
@[simp, grind =]
theorem isGeometricallyDense_iff {V : Type u} (T : SimpleGraph V) :
    T.IsGeometricallyDense ↔
      ∀ u₁ v₁ u₂ v₂ : V, T.Adj u₁ v₁ → T.Adj u₂ v₂ →
        ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊆ orientedHalfTree T u₂ v₂ :=
  Iff.rfl

/-- In a locally finite leafless geometrically dense tree `T`, every half-tree
`orientedHalfTree T u₁ v₁` can be mapped into a **proper** subset of any half-tree
`orientedHalfTree T u₂ v₂`
by an automorphism `g : T ≃g T`. -/
theorem IsGeometricallyDense.exists_ssubset_of_isLeafless {V : Type u} {T : SimpleGraph V}
    [T.LocallyFinite] (hdense : T.IsGeometricallyDense) (hT : T.IsTree)
    (hleaf : T.IsLeafless) {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂) :
    ∃ g : T ≃g T, g '' orientedHalfTree T u₁ v₁ ⊂ orientedHalfTree T u₂ v₂ := by
  have hcard : 1 < (T.neighborFinset v₂).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le Nat.one_lt_two (hleaf v₂)
  obtain ⟨w₂, hw₂, hw₂u₂⟩ := Finset.exists_mem_ne hcard u₂
  rw [mem_neighborFinset] at hw₂
  obtain ⟨g, hg⟩ := hdense u₁ v₁ v₂ w₂ h₁ hw₂
  exact ⟨g, Set.ssubset_of_subset_of_ssubset hg (orientedHalfTree_ssubset_step hT h₂ hw₂ hw₂u₂)⟩

/-- In a tree `T`, if `orientedHalfTree T x y` is strictly contained in
`orientedHalfTree T u v` for edges
`T.Adj u v` and `T.Adj x y`, then both endpoints `x` and `y` belong to `orientedHalfTree T u v`. -/
theorem orientedHalfTree_ssubset_parent_of_tree {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : T.Adj u v) (hxy : T.Adj x y)
    (hsub : orientedHalfTree T x y ⊂ orientedHalfTree T u v) :
    x ∈ orientedHalfTree T u v ∧ y ∈ orientedHalfTree T u v := by
  have hy_uv : y ∈ orientedHalfTree T u v := hsub.subset (self_mem_orientedHalfTree T x y)
  refine ⟨?_, hy_uv⟩
  by_contra hx_not
  have hunion : x ∈ orientedHalfTree T u v ∪ orientedHalfTree T v u := by
    rw [orientedHalfTree_union_symm hT huv]
    trivial
  have hx_vu : x ∈ orientedHalfTree T v u := hunion.resolve_left hx_not
  rw [mem_orientedHalfTree_iff, Sym2.eq_swap] at hx_vu
  have hne_edge : s(x, y) ≠ s(u, v) := fun heq ↦ by
    cases Sym2.eq_iff.mp heq with
    | inl h => obtain ⟨rfl, rfl⟩ := h; exact (ssubset_irrefl _) hsub
    | inr h => obtain ⟨rfl, rfl⟩ := h; exact hx_not (self_mem_orientedHalfTree T _ _)
  have hy_vu : y ∈ orientedHalfTree T v u := by
    rw [mem_orientedHalfTree_iff, Sym2.eq_swap]
    exact hx_vu.trans (deleteEdges_adj.mpr ⟨hxy, hne_edge⟩).reachable
  exact Set.disjoint_left.mp (orientedHalfTree_disjoint_symm hT huv) hy_uv hy_vu

end HalfTreeAndGeometricDensity

end SimpleGraph

/-! ### 3. Focal Unfolding Cycles -/

namespace Quiver

section FocalCycle

/-- Vertices of the focal cycle quiver of period `N`, consisting of a root vertex `.root`,
an inner cycle `.inner i` (`i : Fin N`), and an outer cycle `.outer i` (`i : Fin N`). -/
inductive FocalCycleVertex (N : ℕ) : Type
  | root : FocalCycleVertex N
  | inner : Fin N → FocalCycleVertex N
  | outer : Fin N → FocalCycleVertex N
  deriving DecidableEq

/-- Equivalence between `FocalCycleVertex N` and `Unit ⊕ Fin N ⊕ Fin N`. -/
def focalCycleVertexEquiv (N : ℕ) : FocalCycleVertex N ≃ Unit ⊕ Fin N ⊕ Fin N where
  toFun
    | .root => Sum.inl ()
    | .inner i => Sum.inr (Sum.inl i)
    | .outer i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .inner i
    | Sum.inr (Sum.inr i) => .outer i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- `Fintype` instance on `FocalCycleVertex N`. -/
instance instFintypeFocalCycleVertex (N : ℕ) : Fintype (FocalCycleVertex N) :=
  Fintype.ofEquiv _ (focalCycleVertexEquiv N).symm

/-- Type synonym for `FocalCycleVertex N` carrying the focal cycle quiver structure for
period `N ≥ 1` and multiplicity function `k : Fin N → ℕ`. -/
def FocalCycleQuiver {N : ℕ} (_hN : 1 ≤ N) (_k : Fin N → ℕ) : Type :=
  FocalCycleVertex N

/-- Root vertex of `FocalCycleQuiver hN k`. -/
def FocalCycleQuiver.root {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} : FocalCycleQuiver hN k :=
  FocalCycleVertex.root

/-- Inner-cycle vertex `i : Fin N` of `FocalCycleQuiver hN k`. -/
def FocalCycleQuiver.inner {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleQuiver hN k :=
  FocalCycleVertex.inner i

/-- Outer-cycle vertex `i : Fin N` of `FocalCycleQuiver hN k`. -/
def FocalCycleQuiver.outer {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleQuiver hN k :=
  FocalCycleVertex.outer i

private abbrev focalCycleRoot {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} : FocalCycleQuiver hN k :=
  FocalCycleQuiver.root

private abbrev focalCycleInner {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleQuiver hN k :=
  FocalCycleQuiver.inner i

private abbrev focalCycleOuter {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleQuiver hN k :=
  FocalCycleQuiver.outer i

/-- Canonical equivalence between `FocalCycleQuiver hN k` and `FocalCycleVertex N`. -/
def FocalCycleQuiver.equivVertex {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    FocalCycleQuiver hN k ≃ FocalCycleVertex N :=
  Equiv.refl _

@[simp]
theorem FocalCycleQuiver.equivVertex_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    FocalCycleQuiver.equivVertex hN k FocalCycleQuiver.root = .root :=
  rfl

@[simp]
theorem FocalCycleQuiver.equivVertex_inner {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    FocalCycleQuiver.equivVertex hN k (FocalCycleQuiver.inner i) = .inner i :=
  rfl

@[simp]
theorem FocalCycleQuiver.equivVertex_outer {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    FocalCycleQuiver.equivVertex hN k (FocalCycleQuiver.outer i) = .outer i :=
  rfl

@[simp]
theorem FocalCycleQuiver.equivVertex_symm_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    (FocalCycleQuiver.equivVertex hN k).symm .root = FocalCycleQuiver.root :=
  rfl

@[simp]
theorem FocalCycleQuiver.equivVertex_symm_inner {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    (FocalCycleQuiver.equivVertex hN k).symm (.inner i) = FocalCycleQuiver.inner i :=
  rfl

@[simp]
theorem FocalCycleQuiver.equivVertex_symm_outer {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    (FocalCycleQuiver.equivVertex hN k).symm (.outer i) = FocalCycleQuiver.outer i :=
  rfl

/-- Case-analysis principle for `FocalCycleQuiver hN k` into `Sort*`. -/
@[elab_as_elim]
def FocalCycleQuiver.casesOn' {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    {motive : FocalCycleQuiver hN k → Sort*}
    (v : FocalCycleQuiver hN k)
    (root : motive FocalCycleQuiver.root)
    (inner : ∀ i : Fin N, motive (FocalCycleQuiver.inner i))
    (outer : ∀ i : Fin N, motive (FocalCycleQuiver.outer i)) : motive v :=
  FocalCycleVertex.casesOn v root inner outer

@[simp]
theorem FocalCycleQuiver.casesOn'_root {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    {motive : FocalCycleQuiver hN k → Sort*}
    (root : motive FocalCycleQuiver.root)
    (inner : ∀ i : Fin N, motive (FocalCycleQuiver.inner i))
    (outer : ∀ i : Fin N, motive (FocalCycleQuiver.outer i)) :
    FocalCycleQuiver.casesOn' FocalCycleQuiver.root root inner outer = root :=
  rfl

@[simp]
theorem FocalCycleQuiver.casesOn'_inner {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    {motive : FocalCycleQuiver hN k → Sort*} (i : Fin N)
    (root : motive FocalCycleQuiver.root)
    (inner : ∀ i : Fin N, motive (FocalCycleQuiver.inner i))
    (outer : ∀ i : Fin N, motive (FocalCycleQuiver.outer i)) :
    FocalCycleQuiver.casesOn' (FocalCycleQuiver.inner i) root inner outer = inner i :=
  rfl

@[simp]
theorem FocalCycleQuiver.casesOn'_outer {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    {motive : FocalCycleQuiver hN k → Sort*} (i : Fin N)
    (root : motive FocalCycleQuiver.root)
    (inner : ∀ i : Fin N, motive (FocalCycleQuiver.inner i))
    (outer : ∀ i : Fin N, motive (FocalCycleQuiver.outer i)) :
    FocalCycleQuiver.casesOn' (FocalCycleQuiver.outer i) root inner outer = outer i :=
  rfl

/-- `DecidableEq` instance on `FocalCycleQuiver hN k`. -/
instance instDecidableEqFocalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    DecidableEq (FocalCycleQuiver hN k) :=
  inferInstanceAs (DecidableEq (FocalCycleVertex N))

/-- `Fintype` instance on `FocalCycleQuiver hN k`. -/
instance instFintypeFocalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    Fintype (FocalCycleQuiver hN k) :=
  inferInstanceAs (Fintype (FocalCycleVertex N))

/-- Arrow type family for `FocalCycleQuiver hN k`. -/
def FocalCycleHom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : FocalCycleVertex N) : Type :=
  have : NeZero N := ⟨by omega⟩
  match a, b with
  | .inner i, .inner j => if j = i + 1 then Fin (k i) else _root_.Empty
  | .outer i, .inner j => if j = i + 1 then Fin (k i - 1) else _root_.Empty
  | .outer i, .outer j => if j = i - 1 then Unit else _root_.Empty
  | .root, .inner j => if j = Fin.ofNat N 1 then Fin (k (Fin.ofNat N 0)) else _root_.Empty
  | .root, .outer j => if j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ then Unit else _root_.Empty
  | _, _ => _root_.Empty

/-- `Fintype` instance on `FocalCycleHom hN k a b`. -/
instance instFintypeFocalCycleHom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : FocalCycleVertex N) : Fintype (FocalCycleHom hN k a b) := by
  cases a <;> cases b <;> dsimp [FocalCycleHom] <;> (try split_ifs) <;> infer_instance

/-- Quiver instance on `FocalCycleQuiver hN k`. -/
instance instQuiverFocalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    Quiver (FocalCycleQuiver hN k) where
  Hom := FocalCycleHom hN k

/-- Definitional identification of arrows `a ⟶ b` in `FocalCycleQuiver hN k` with
`FocalCycleHom hN k`. -/
theorem FocalCycleQuiver.hom_def {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : FocalCycleQuiver hN k) :
    (a ⟶ b) = FocalCycleHom hN k (FocalCycleQuiver.equivVertex hN k a)
      (FocalCycleQuiver.equivVertex hN k b) :=
  rfl

/-- `Fintype` instance on arrow types `a ⟶ b` of `FocalCycleQuiver hN k`. -/
instance instFintypeFocalCycleQuiverHom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : FocalCycleQuiver hN k) : Fintype (a ⟶ b) :=
  instFintypeFocalCycleHom hN k a b

private def starSigmaEquiv {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ}
    (v : FocalCycleQuiver hN k) :
    Quiver.Star v ≃
      (v ⟶ focalCycleRoot) ⊕
        (Σ j : Fin N, v ⟶ focalCycleInner j) ⊕
        (Σ j : Fin N, v ⟶ focalCycleOuter j) where
  toFun
    | ⟨.root, x⟩ => Sum.inl x
    | ⟨.inner j, x⟩ => Sum.inr (Sum.inl ⟨j, x⟩)
    | ⟨.outer j, x⟩ => Sum.inr (Sum.inr ⟨j, x⟩)
  invFun
    | Sum.inl x => ⟨focalCycleRoot, x⟩
    | Sum.inr (Sum.inl ⟨j, x⟩) => ⟨focalCycleInner j, x⟩
    | Sum.inr (Sum.inr ⟨j, x⟩) => ⟨focalCycleOuter j, x⟩
  left_inv := by rintro ⟨_ | j | j, x⟩ <;> rfl
  right_inv := by rintro (x | ⟨j, x⟩ | ⟨j, x⟩) <;> rfl

private def sigmaUniqueEquiv {N : ℕ} (a : Fin N) (β : Fin N → Type)
    (hzero : ∀ j, j ≠ a → IsEmpty (β j)) :
    (Σ j : Fin N, β j) ≃ β a where
  toFun p :=
    if h : p.1 = a then h ▸ p.2
    else (hzero p.1 h).elim p.2
  invFun x := ⟨a, x⟩
  left_inv := by
    rintro ⟨j, x⟩
    by_cases h : j = a
    · subst h
      simp
    · exact (hzero j h).elim x
  right_inv x := by simp

private def sigmaEmptyEquiv {N : ℕ} : (Σ _ : Fin N, _root_.Empty) ≃ _root_.Empty where
  toFun p := p.2
  invFun e := e.elim
  left_inv p := p.2.elim
  right_inv e := e.elim

private lemma card_sigma_focalCycle_ite {N : ℕ} (β : Fin N → Type) [∀ j, Fintype (β j)]
    (a : Fin N) (α : Type) [Fintype α]
    (hβ : ∀ j, β j = if j = a then α else _root_.Empty) :
    Fintype.card (Σ j : Fin N, β j) = Fintype.card α := by
  let e₁ := sigmaUniqueEquiv a β fun j hj ↦ by
    rw [hβ j]
    split_ifs with h
    · exact absurd h hj
    · infer_instance
  rw [Fintype.card_congr e₁]
  have ha : β a = α := by
    rw [hβ a]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  exact Fintype.card_congr (Equiv.cast ha)

private lemma card_star_focalCycleQuiver_eq {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (v : FocalCycleQuiver hN k) (n₁ n₂ : ℕ)
    (h₁ : Fintype.card (Σ j : Fin N, v ⟶ focalCycleInner j) = n₁)
    (h₂ : Fintype.card (Σ j : Fin N, v ⟶ focalCycleOuter j) = n₂) :
    Fintype.card (Quiver.Star v) = n₁ + n₂ := by
  have hEmpty : IsEmpty (v ⟶ focalCycleRoot) := by
    rcases v with _ | i | i <;> exact inferInstanceAs (IsEmpty _root_.Empty)
  rw [Fintype.card_congr (starSigmaEquiv v), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_eq_zero, h₁, h₂, zero_add]

private lemma card_star_focalCycleQuiver_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    have : NeZero N := ⟨by omega⟩
    Fintype.card (Quiver.Star (focalCycleRoot (hN := hN) (k := k))) =
      k (Fin.ofNat N 0) + 1 := by
  have : NeZero N := ⟨by omega⟩
  refine card_star_focalCycleQuiver_eq hN k _ _ _ ?_ ?_
  · rw [card_sigma_focalCycle_ite
      (fun j ↦ (focalCycleRoot (hN := hN) (k := k)) ⟶ focalCycleInner j)
      (Fin.ofNat N 1) (Fin (k (Fin.ofNat N 0))) (fun _ ↦ rfl), Fintype.card_fin]
  · rw [card_sigma_focalCycle_ite
      (fun j ↦ (focalCycleRoot (hN := hN) (k := k)) ⟶ focalCycleOuter j)
      ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ Unit (fun _ ↦ rfl), Fintype.card_unit]

private lemma card_star_focalCycleQuiver_inner {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (i : Fin N) :
    Fintype.card (Quiver.Star (focalCycleInner (hN := hN) (k := k) i)) = k i := by
  have : NeZero N := ⟨by omega⟩
  refine (card_star_focalCycleQuiver_eq hN k _ (k i) 0 ?_ ?_).trans (add_zero _)
  · rw [card_sigma_focalCycle_ite
      (fun j ↦ (focalCycleInner (hN := hN) (k := k) i) ⟶ focalCycleInner j)
      (i + 1) (Fin (k i)) (fun _ ↦ rfl), Fintype.card_fin]
  · let e₂ : (Σ j : Fin N,
        (focalCycleInner (hN := hN) (k := k) i) ⟶ focalCycleOuter j) ≃ _root_.Empty :=
      sigmaEmptyEquiv
    rw [Fintype.card_congr e₂, Fintype.card_empty]

private lemma card_star_focalCycleQuiver_outer {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (i : Fin N) :
    Fintype.card (Quiver.Star (focalCycleOuter (hN := hN) (k := k) i)) =
      (k i - 1) + 1 := by
  have : NeZero N := ⟨by omega⟩
  refine card_star_focalCycleQuiver_eq hN k _ _ _ ?_ ?_
  · rw [card_sigma_focalCycle_ite
      (fun j ↦ (focalCycleOuter (hN := hN) (k := k) i) ⟶ focalCycleInner j)
      (i + 1) (Fin (k i - 1)) (fun _ ↦ rfl), Fintype.card_fin]
  · rw [card_sigma_focalCycle_ite
      (fun j ↦ (focalCycleOuter (hN := hN) (k := k) i) ⟶ focalCycleOuter j)
      (i - 1) Unit (fun _ ↦ rfl), Fintype.card_unit]

end FocalCycle

end Quiver

namespace SimpleGraph

section FocalCycleTree

open Quiver (FocalCycleQuiver)

/-- The **focal unfolding cycle tree** `focalCycleTree hN k`, defined as the underlying simple
graph of the directed unfolding tree of `Quiver.FocalCycleQuiver hN k` rooted at
`Quiver.FocalCycleQuiver.root`. -/
def focalCycleTree {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    SimpleGraph (Quiver.UnfoldingVertex (FocalCycleQuiver.root (hN := hN) (k := k))) :=
  Quiver.unfoldingUnderlyingGraph (FocalCycleQuiver.root (hN := hN) (k := k))

/-- Definitional unfolding of `SimpleGraph.focalCycleTree`. -/
theorem focalCycleTree_def {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    focalCycleTree hN k =
      Quiver.unfoldingUnderlyingGraph (FocalCycleQuiver.root (hN := hN) (k := k)) :=
  rfl

/-- The focal unfolding cycle graph `focalCycleTree hN k` is a combinatorial tree for any
`N ≥ 1` and `k : Fin N → ℕ`. -/
theorem isTree_focalCycleTree {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    (focalCycleTree hN k).IsTree :=
  Quiver.isTree_unfoldingUnderlyingGraph (V := FocalCycleQuiver hN k) .root

/-- The focal unfolding cycle tree `focalCycleTree hN k` is locally finite. -/
noncomputable instance instLocallyFiniteFocalCycleTree {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    (focalCycleTree hN k).LocallyFinite :=
  Quiver.instLocallyFiniteUnfoldingUnderlyingGraph (V := FocalCycleQuiver hN k) .root

/-- Whenever every multiplicity satisfies `1 ≤ k i`, the focal unfolding cycle tree
`focalCycleTree hN k` is leafless (every vertex has degree at least `2`). -/
theorem isLeafless_focalCycleTree {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) :
    (focalCycleTree hN k).IsLeafless := by
  have : NeZero N := ⟨by omega⟩
  rw [isLeafless_iff]
  rintro ⟨v, path⟩
  cases path with
  | nil =>
    have hdeg : (focalCycleTree hN k).degree ⟨.root, Quiver.Path.nil⟩ =
        k (Fin.ofNat N 0) + 1 :=
      (Quiver.degree_unfoldingUnderlyingGraph_root
        (Quiver.focalCycleRoot (hN := hN) (k := k))).trans
        (Quiver.card_star_focalCycleQuiver_root hN k)
    have h0 := hk (Fin.ofNat N 0)
    omega
  | @cons b _ path₀ a =>
    have hdeg := Quiver.degree_unfoldingUnderlyingGraph_cons
      (⟨b, path₀⟩ : Quiver.UnfoldingVertex (Quiver.focalCycleRoot (hN := hN) (k := k))) a
    dsimp only at hdeg
    rcases v with _ | i | i
    · have hdeg' : (focalCycleTree hN k).degree ⟨FocalCycleQuiver.root, path₀.cons a⟩ =
          1 + (k (Fin.ofNat N 0) + 1) :=
        hdeg.trans (congrArg (1 + ·) (Quiver.card_star_focalCycleQuiver_root hN k))
      change 2 ≤ (focalCycleTree hN k).degree ⟨FocalCycleQuiver.root, path₀.cons a⟩
      rw [hdeg']
      omega
    · have hdeg' : (focalCycleTree hN k).degree ⟨FocalCycleQuiver.inner i, path₀.cons a⟩ =
          1 + k i :=
        hdeg.trans (congrArg (1 + ·) (Quiver.card_star_focalCycleQuiver_inner hN k i))
      have hi := hk i
      change 2 ≤ (focalCycleTree hN k).degree ⟨FocalCycleQuiver.inner i, path₀.cons a⟩
      rw [hdeg']
      omega
    · have hdeg' : (focalCycleTree hN k).degree ⟨FocalCycleQuiver.outer i, path₀.cons a⟩ =
          1 + ((k i - 1) + 1) :=
        hdeg.trans (congrArg (1 + ·) (Quiver.card_star_focalCycleQuiver_outer hN k i))
      change 2 ≤ (focalCycleTree hN k).degree ⟨FocalCycleQuiver.outer i, path₀.cons a⟩
      rw [hdeg']
      omega

/-- Positive and boundary benchmark witness: on period $N = 2$ with constant multiplicity $2$,
`focalCycleTree` is a locally finite leafless tree, while `(⊥ : SimpleGraph (Fin 2))` is
cocompact and fails to be leafless. -/
theorem exists_focalCycleTree_and_boundary_witness :
    let hN : 1 ≤ 2 := by omega
    let k : Fin 2 → ℕ := fun _ ↦ 2
    (focalCycleTree hN k).IsTree ∧ (focalCycleTree hN k).IsLeafless ∧
      (⊥ : SimpleGraph (Fin 2)).IsCocompact ∧ ¬ (⊥ : SimpleGraph (Fin 2)).IsLeafless := by
  refine ⟨isTree_focalCycleTree (by omega) _,
    isLeafless_focalCycleTree (by omega) _ (fun _ ↦ by omega),
    isCocompact_of_finite _, ?_⟩
  rw [isLeafless_iff]
  push Not
  exact ⟨0, by simp⟩

end FocalCycleTree

end SimpleGraph
