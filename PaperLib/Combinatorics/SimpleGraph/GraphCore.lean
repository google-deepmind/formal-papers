module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Finite.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.OrderOfElement

/-!
# Graph Homomorphism Cores and Direct (Tensor) Products

This module provides basic textbook definitions and properties of graph homomorphism cores
(endomorphism-rigid graphs) and the direct (tensor / categorical) product of simple graphs
under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsEndoAut`: predicate that a graph endomorphism `f : G →g G` is induced
  by a graph automorphism `φ : G ≃g G`.
* `PaperLib.SimpleGraph.IsGraphCore`: predicate that every endomorphism of `G` is induced by an
  automorphism (i.e. `G` is a core graph).
* `PaperLib.SimpleGraph.tensorProd`: the direct (tensor / categorical) product `G × H` of simple
  graphs, re-exporting `_root_.SimpleGraph.tensorProd` from
  `PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley`.

## Main results

* `PaperLib.SimpleGraph.isGraphCore_iff_forall_bijective`,
  `PaperLib.SimpleGraph.isGraphCore_iff_forall_injective`,
  `PaperLib.SimpleGraph.isGraphCore_iff_forall_surjective`: on a finite vertex set, a simple graph
  is a core iff every endomorphism is bijective (equivalently injective, or surjective).
* `PaperLib.SimpleGraph.isGraphCore_top`: every finite complete graph is a core.
* `PaperLib.SimpleGraph.isGraphCore_iff_of_iso`: being a core is invariant under graph isomorphism.

## References

* P. Hell and J. Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in Mathematics and
  Its Applications, Vol. 28, Oxford University Press (2004).
* Ambroise Baril, Miguel Couceiro, Victor Lagerkvist, *The Fine-Grained Complexity of Graph
  Homomorphism Problems: Towards the Okrasa and Rzążewski Conjecture*, arXiv:2404.09798 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

variable {V W : Type*}

/-- An endomorphism `f : G →g G` is induced by an automorphism when there exists `φ : G ≃g G`
agreeing with `f` pointwise. -/
@[expose] def IsEndoAut {G : _root_.SimpleGraph V} (f : G →g G) : Prop :=
  ∃ φ : G ≃g G, ∀ x : V, f x = φ x

/-- A simple graph `G` is a **core** (homomorphism core) when every endomorphism `f : G →g G`
is induced by an automorphism. -/
@[expose] def IsGraphCore (G : _root_.SimpleGraph V) : Prop :=
  ∀ f : G →g G, IsEndoAut f

/-- Every endomorphism induced by an automorphism is bijective. -/
theorem IsEndoAut.bijective {G : _root_.SimpleGraph V} {f : G →g G} (hf : IsEndoAut f) :
    Function.Bijective f := by
  rcases hf with ⟨φ, hφ⟩
  have hEq : (f : V → V) = (φ : V → V) := funext hφ
  rw [hEq]
  exact φ.bijective

private theorem iterate_map_rel {G : _root_.SimpleGraph V} (f : G →g G) :
    ∀ (k : ℕ) {u v : V}, G.Adj u v → G.Adj (f^[k] u) (f^[k] v)
  | 0, _, _, h => h
  | k + 1, _, _, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact f.map_rel (iterate_map_rel f k h)

/-- On a finite vertex set, every bijective graph endomorphism is induced by an automorphism. -/
theorem isEndoAut_of_bijective [Finite V] {G : _root_.SimpleGraph V} {f : G →g G}
    (hbij : Function.Bijective f) : IsEndoAut f := by
  have : Fintype V := Fintype.ofFinite V
  let e : Equiv.Perm V := Equiv.ofBijective f hbij
  have he_apply : ∀ x : V, (e : V → V) x = f x := fun _ => rfl
  have hpow : ∀ (k : ℕ) (x : V), ((e ^ k : Equiv.Perm V) : V → V) x = f^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, he_apply, Function.iterate_succ_apply', ih]
  have hpos : 0 < orderOf e := orderOf_pos e
  have hinv : e ^ (orderOf e - 1) * e = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} => ?_ }, fun _ => rfl⟩
  refine ⟨fun h => ?_, fun h => f.map_rel h⟩
  have hstep := iterate_map_rel f (orderOf e - 1) h
  have hu : f^[orderOf e - 1] (f u) = u := by
    rw [← hpow (orderOf e - 1) (f u), ← he_apply u, ← Equiv.Perm.mul_apply, hinv]
    rfl
  have hv : f^[orderOf e - 1] (f v) = v := by
    rw [← hpow (orderOf e - 1) (f v), ← he_apply v, ← Equiv.Perm.mul_apply, hinv]
    rfl
  rwa [he_apply, he_apply, hu, hv] at hstep

/-- On a finite vertex set, `G` is a core iff every endomorphism of `G` is bijective. -/
theorem isGraphCore_iff_forall_bijective [Finite V] {G : _root_.SimpleGraph V} :
    IsGraphCore G ↔ ∀ f : G →g G, Function.Bijective f :=
  ⟨fun h f => (h f).bijective, fun h f => isEndoAut_of_bijective (h f)⟩

/-- On a finite vertex set, `G` is a core iff every endomorphism of `G` is injective. -/
theorem isGraphCore_iff_forall_injective [Finite V] {G : _root_.SimpleGraph V} :
    IsGraphCore G ↔ ∀ f : G →g G, Function.Injective f := by
  rw [isGraphCore_iff_forall_bijective]
  exact ⟨fun h f => (h f).1, fun h f => Finite.injective_iff_bijective.mp (h f)⟩

/-- On a finite vertex set, `G` is a core iff every endomorphism of `G` is surjective. -/
theorem isGraphCore_iff_forall_surjective [Finite V] {G : _root_.SimpleGraph V} :
    IsGraphCore G ↔ ∀ f : G →g G, Function.Surjective f := by
  rw [isGraphCore_iff_forall_bijective]
  exact ⟨fun h f => (h f).2, fun h f => Finite.surjective_iff_bijective.mp (h f)⟩

/-- Every finite complete graph is a core. -/
theorem isGraphCore_top [Finite V] : IsGraphCore (⊤ : _root_.SimpleGraph V) := by
  rw [isGraphCore_iff_forall_injective]
  intro f u v huv
  by_contra hne
  have hadj : (⊤ : _root_.SimpleGraph V).Adj (f u) (f v) := f.map_rel hne
  rw [huv] at hadj
  exact (⊤ : _root_.SimpleGraph V).loopless.irrefl (f v) hadj

/-- Being a core is preserved by graph isomorphism. -/
theorem isGraphCore_iff_of_iso {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) : IsGraphCore G ↔ IsGraphCore H := by
  constructor
  · intro hG f
    let g : G →g G := (e.symm.toHom.comp f).comp e.toHom
    rcases hG g with ⟨φ, hφ⟩
    refine ⟨(e.symm.trans φ).trans e, fun y => ?_⟩
    have h1 : e.symm (f (e (e.symm y))) = φ (e.symm y) := hφ (e.symm y)
    rw [e.apply_symm_apply] at h1
    have h2 := congrArg e h1
    simpa [e.apply_symm_apply] using h2
  · intro hH f
    let g : H →g H := (e.toHom.comp f).comp e.symm.toHom
    rcases hH g with ⟨φ, hφ⟩
    refine ⟨(e.trans φ).trans e.symm, fun x => ?_⟩
    have h1 : e (f (e.symm (e x))) = φ (e x) := hφ (e x)
    rw [e.symm_apply_apply] at h1
    have h2 := congrArg e.symm h1
    simpa [e.symm_apply_apply] using h2

/-- The direct (tensor / categorical) product `G × H` of simple graphs: `(u₁, v₁)` is adjacent
to `(u₂, v₂)` iff `G.Adj u₁ u₂` and `H.Adj v₁ v₂`.
Re-exports `_root_.SimpleGraph.tensorProd`. -/
@[expose] def tensorProd (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    _root_.SimpleGraph (V × W) :=
  _root_.SimpleGraph.tensorProd G H

/-- Adjacency in the direct (tensor) product of simple graphs. -/
@[simp] theorem tensorProd_adj (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (p q : V × W) : (tensorProd G H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 :=
  _root_.SimpleGraph.tensorProd_adj (G := G) (H := H) (x := p) (y := q)

end SimpleGraph

end PaperLib
