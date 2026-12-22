/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.SimpleGraph.PairStability.SymmGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-!
# Symmetric Graph Homomorphisms, Cores, Direct Products, and Twin Quotients

This module develops homomorphisms, walks, connectedness, bipartiteness, induced subgraphs, cores,
Hell–Nešetřil triviality characterizations, indexed direct products, and twin-class quotients for
symmetric graphs possibly with self-loops (`PaperLib.SimpleGraph.SymmGraph`) under standard Lean
axioms.

## Main definitions

* `PaperLib.SimpleGraph.SymmHom`: homomorphisms of symmetric graphs possibly with loops.
* `PaperLib.SimpleGraph.IsSymmLoopless`, `PaperLib.SimpleGraph.IsSymmConnected`,
  `PaperLib.SimpleGraph.IsSymmBipartite`, `PaperLib.SimpleGraph.symmInduce`,
  `PaperLib.SimpleGraph.IsSymmCore`, `PaperLib.SimpleGraph.IsTrivialSymmGraph`: structural
  predicates on symmetric graphs, together with `PaperLib.SimpleGraph.IsCoreSubgraph` and
  `PaperLib.SimpleGraph.IsTrivialGraph` on `SimpleGraph`.
* `PaperLib.SimpleGraph.symmPiTensorProd`, `PaperLib.SimpleGraph.symmPiProj`: indexed direct
  product $\prod_{i} G_i$ and coordinate projections.
* `PaperLib.SimpleGraph.symmTwinQuot`, `PaperLib.SimpleGraph.symmBlowup`: twin-class quotient
  $G / R$ and vertex-multiplicity blowup on symmetric graphs.

## Main results

* `PaperLib.SimpleGraph.isTrivialSymmGraph_iff`, `PaperLib.SimpleGraph.isTrivialGraph_iff`:
  Hell–Nešetřil characterization of trivial graphs (core of order at most $2$) as graphs that are
  bipartite or contain a self-loop.
* `PaperLib.SimpleGraph.nonempty_symmHom_piTensorProd_iff`: universal property
  $(\exists f \colon G \to \prod_i H_i) \iff \forall i, \exists f_i \colon G \to H_i$.
* `PaperLib.SimpleGraph.symmPiSignatureNumber_eq_prod`: multiplicativity
  $s(\prod_i G_i) = \prod_i s(G_i)$ of the signature number across finite indexed direct products.
* `PaperLib.SimpleGraph.symmTensorProd_connected_not_bipartite_iff`: Weichsel–McAndrew
  characterization of connected non-bipartite direct products.

## References

* P. Hell, J. Nešetřil, *On the complexity of $H$-coloring*, Journal of Combinatorial Theory,
  Series B 48(1) (1990), 92–110, doi:10.1016/0095-8956(90)90132-J.
* R. Hammack, W. Imrich, S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  ISBN 978-1-4398-1304-1.
* Robert Ganian, Thekla Hamm, Viktoriia Korchemna, Karolina Okrasa, Kirill Simonov, *The
  Fine-Grained Complexity of Graph Homomorphism Parameterized by Clique-Width*, arXiv:2210.06845
  (2022) (source licensed under CC BY 4.0).

## Tags

direct product, tensor product, symmetric graph, core graph, twin quotient, graph homomorphism
-/

public section

open Function Set

namespace PaperLib.SimpleGraph

universe u

/-! ### 1. Homomorphisms, Connectedness, Bipartiteness, Cores, and Triviality -/

section SymmStructure

variable {U V W : Type*}

/-- Homomorphism `f : G → H` between symmetric graphs possibly with loops. -/
@[ext]
structure SymmHom (G : SymmGraph V) (H : SymmGraph W) where
  /-- Underlying vertex map. -/
  toFun : V → W
  /-- Adjacency preservation (including self-loops). -/
  map_adj' : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (toFun u) (toFun v)

instance instFunLikeSymmHom {G : SymmGraph V} {H : SymmGraph W} :
    FunLike (SymmHom G H) V W where
  coe := SymmHom.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace SymmHom

/-- A symmetric-graph homomorphism preserves adjacency. -/
theorem map_adj {G : SymmGraph V} {H : SymmGraph W} (f : SymmHom G H) {u v : V}
    (h : G.Adj u v) : H.Adj (f u) (f v) :=
  f.map_adj' h

@[simp]
theorem coe_mk {G : SymmGraph V} {H : SymmGraph W} (f : V → W)
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (f v)) :
    ⇑(SymmHom.mk f hf) = f :=
  rfl

/-- Identity homomorphism on `G`. -/
def id (G : SymmGraph V) : SymmHom G G where
  toFun x := x
  map_adj' _ _ h := h

@[simp]
theorem id_apply (G : SymmGraph V) (v : V) : SymmHom.id G v = v := by
  simp [id]

/-- Composition of symmetric-graph homomorphisms. -/
def comp {G : SymmGraph U} {H : SymmGraph V} {K : SymmGraph W}
    (g : SymmHom H K) (f : SymmHom G H) : SymmHom G K where
  toFun x := g (f x)
  map_adj' _ _ h := g.map_adj (f.map_adj h)

@[simp]
theorem comp_apply {G : SymmGraph U} {H : SymmGraph V} {K : SymmGraph W}
    (g : SymmHom H K) (f : SymmHom G H) (x : U) : g.comp f x = g (f x) := by
  simp [comp]

/-- Homomorphism underlying a symmetric-graph isomorphism. -/
def ofIso {G : SymmGraph V} {H : SymmGraph W} (e : SymmGraph.Iso G H) : SymmHom G H where
  toFun := e
  map_adj' _ _ h := e.map_rel_iff.mpr h

@[simp]
theorem ofIso_apply {G : SymmGraph V} {H : SymmGraph W} (e : SymmGraph.Iso G H) (v : V) :
    ofIso e v = e v := by
  simp [ofIso]

/-- Lift a simple-graph homomorphism `f : G →g H` to `SymmHom`. -/
def ofSimpleGraphHom {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (f : G →g H) :
    SymmHom (ofSimpleGraph G) (ofSimpleGraph H) where
  toFun := f
  map_adj' _ _ h := (ofSimpleGraph_adj H _ _).mpr (f.map_adj ((ofSimpleGraph_adj G _ _).mp h))

end SymmHom

/-- Canonical equivalence `SymmHom (ofSimpleGraph G) (ofSimpleGraph H) ≃ (G →g H)`. -/
def symmHomEquivSimpleGraphHom {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} :
    SymmHom (ofSimpleGraph G) (ofSimpleGraph H) ≃ (G →g H) where
  toFun f := ⟨f, fun h ↦ (ofSimpleGraph_adj H _ _).mp (f.map_adj ((ofSimpleGraph_adj G _ _).mpr h))⟩
  invFun f := SymmHom.ofSimpleGraphHom f
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- A symmetric graph `G` is **loopless** if `¬ G.Adj v v` for every vertex `v`. -/
@[expose]
def IsSymmLoopless (G : SymmGraph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

/-- Convert a loopless symmetric graph `G` into a `SimpleGraph V`. -/
def toSimpleGraphOfLoopless {G : SymmGraph V} (hG : IsSymmLoopless G) : _root_.SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h ↦ G.symm h⟩
  loopless := ⟨hG⟩

@[simp]
theorem toSimpleGraphOfLoopless_adj {G : SymmGraph V} (hG : IsSymmLoopless G) (u v : V) :
    (toSimpleGraphOfLoopless hG).Adj u v ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem ofSimpleGraph_toSimpleGraphOfLoopless {G : SymmGraph V} (hG : IsSymmLoopless G) :
    ofSimpleGraph (toSimpleGraphOfLoopless hG) = G := by
  ext u v; simp

/-- Walk in a symmetric graph `G` (self-loop steps allowed). -/
inductive SymmWalk (G : SymmGraph V) : V → V → Type _
  | nil {u : V} : SymmWalk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : SymmWalk G v w) : SymmWalk G u w

namespace SymmWalk

/-- Length (number of steps) of a `SymmWalk`. -/
@[expose]
def length {G : SymmGraph V} : ∀ {u v : V}, SymmWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
theorem length_nil {G : SymmGraph V} {u : V} : (.nil : SymmWalk G u u).length = 0 :=
  rfl

@[simp]
theorem length_cons {G : SymmGraph V} {u v w : V} (h : G.Adj u v) (p : SymmWalk G v w) :
    (SymmWalk.cons h p).length = p.length + 1 :=
  rfl

/-- Concatenation of two walks in `G`. -/
def append {G : SymmGraph V} : ∀ {u v w : V}, SymmWalk G u v → SymmWalk G v w → SymmWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp]
theorem length_append {G : SymmGraph V} :
    ∀ {u v w : V} (p : SymmWalk G u v) (q : SymmWalk G v w),
      (p.append q).length = p.length + q.length
  | _, _, _, .nil, _ => by simp [append, length]
  | _, _, _, .cons _ p, q => by simp [append, length, length_append p q]; omega

/-- Reversal of a walk in `G`. -/
def reverse {G : SymmGraph V} : ∀ {u v : V}, SymmWalk G u v → SymmWalk G v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.cons (G.symm h) .nil)

@[simp]
theorem length_reverse {G : SymmGraph V} :
    ∀ {u v : V} (p : SymmWalk G u v), p.reverse.length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp [reverse, length, length_reverse p]

/-- Push a walk forward along a homomorphism `f : SymmHom G H`. -/
def map {G : SymmGraph V} {H : SymmGraph W} (f : SymmHom G H) :
    ∀ {u v : V}, SymmWalk G u v → SymmWalk H (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (f.map_adj h) (p.map f)

@[simp]
theorem length_map {G : SymmGraph V} {H : SymmGraph W} (f : SymmHom G H) :
    ∀ {u v : V} (p : SymmWalk G u v), (p.map f).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => congrArg Nat.succ (length_map f p)

end SymmWalk

/-- A symmetric graph `G` is **connected** if `V` is nonempty and every pair of vertices is joined
by a `SymmWalk`. -/
def IsSymmConnected (G : SymmGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Nonempty (SymmWalk G u v)

/-- Every connected symmetric graph has a nonempty vertex type. -/
theorem IsSymmConnected.nonempty {G : SymmGraph V} (h : IsSymmConnected G) : Nonempty V :=
  h.1

/-- Any two vertices of a connected symmetric graph are joined by a walk. -/
theorem IsSymmConnected.walk {G : SymmGraph V} (h : IsSymmConnected G) (u v : V) :
    Nonempty (SymmWalk G u v) :=
  h.2 u v

/-- Compatibility of `IsSymmConnected` with `SimpleGraph.Connected`. -/
theorem isSymmConnected_ofSimpleGraph_iff {G : _root_.SimpleGraph V} :
    IsSymmConnected (ofSimpleGraph G) ↔ G.Connected := by
  constructor
  · rintro ⟨hne, hwalk⟩
    refine @SimpleGraph.Connected.mk V G (fun u v ↦ ?_) hne
    obtain ⟨p⟩ := hwalk u v
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (SimpleGraph.Adj.reachable ((ofSimpleGraph_adj G _ _).mp h)).trans ih
  · intro hG
    refine ⟨hG.nonempty, fun u v ↦ ?_⟩
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact ⟨.nil⟩
    | cons h _ ih =>
        obtain ⟨q⟩ := ih
        exact ⟨.cons ((ofSimpleGraph_adj G _ _).mpr h) q⟩

/-- Connectedness is preserved under symmetric-graph isomorphisms. -/
theorem IsSymmConnected.of_iso {G : SymmGraph V} {H : SymmGraph W} (e : SymmGraph.Iso G H)
    (hG : IsSymmConnected G) : IsSymmConnected H := by
  obtain ⟨⟨v₀⟩, hwalk⟩ := hG
  refine ⟨⟨e v₀⟩, fun w₁ w₂ ↦ ?_⟩
  obtain ⟨p⟩ := hwalk (e.symm w₁) (e.symm w₂)
  have hp := p.map (SymmHom.ofIso e)
  have h1 : SymmHom.ofIso e (e.symm w₁) = w₁ := by simp
  have h2 : SymmHom.ofIso e (e.symm w₂) = w₂ := by simp
  exact ⟨h1 ▸ h2 ▸ hp⟩

/-- Connectedness pushes forward along any surjective homomorphism. -/
theorem IsSymmConnected.of_surjective {G : SymmGraph V} {H : SymmGraph W} (f : SymmHom G H)
    (hf : Surjective f) (hG : IsSymmConnected G) : IsSymmConnected H := by
  obtain ⟨⟨v₀⟩, hwalk⟩ := hG
  refine ⟨⟨f v₀⟩, fun w₁ w₂ ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := hf w₁
  obtain ⟨u₂, rfl⟩ := hf w₂
  obtain ⟨p⟩ := hwalk u₁ u₂
  exact ⟨p.map f⟩

/-- A symmetric graph `G` is **bipartite** if it admits a proper $2$-coloring `V → Bool`. -/
def IsSymmBipartite (G : SymmGraph V) : Prop :=
  ∃ f : V → Bool, ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v

/-- Any graph containing a self-loop is non-bipartite. -/
theorem not_isSymmBipartite_of_loop {G : SymmGraph V} {v : V} (hv : G.Adj v v) :
    ¬ IsSymmBipartite G :=
  fun ⟨_, hf⟩ ↦ hf hv rfl

/-- Bipartiteness pulls back along any symmetric-graph homomorphism. -/
theorem IsSymmBipartite.pullback {G : SymmGraph V} {H : SymmGraph W} (g : SymmHom G H)
    (hH : IsSymmBipartite H) : IsSymmBipartite G := by
  obtain ⟨f, hf⟩ := hH
  exact ⟨f ∘ g, fun _ _ huv ↦ hf (g.map_adj huv)⟩

/-- Compatibility of `IsSymmBipartite` with `SimpleGraph.Colorable 2`. -/
theorem isSymmBipartite_ofSimpleGraph_iff {G : _root_.SimpleGraph V} :
    IsSymmBipartite (ofSimpleGraph G) ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ if f v then (1 : Fin 2) else 0) fun {u v} huv ↦ by
      have hne := hf ((ofSimpleGraph_adj G u v).mpr huv)
      cases hfu : f u <;> cases hfv : f v <;> simp_all⟩
  · rintro ⟨c⟩
    exact ⟨fun v ↦ decide (c v = 1), fun u v huv ↦ by
      have hne : c u ≠ c v := c.valid ((ofSimpleGraph_adj G u v).mp huv)
      rcases h1 : c u with ⟨_ | _ | n, hn⟩ <;> rcases h2 : c v with ⟨_ | _ | m, hm⟩ <;>
        simp_all <;> omega⟩

/-- Induced symmetric subgraph on a vertex subset `S : Set V`. -/
def symmInduce (G : SymmGraph V) (S : Set V) : SymmGraph S :=
  SymmGraph.mkOfAdj (fun u v ↦ G.Adj u.val v.val) (fun _ _ h ↦ G.symm h)

@[simp]
theorem symmInduce_adj (G : SymmGraph V) (S : Set V) (u v : S) :
    (symmInduce G S).Adj u v ↔ G.Adj u.val v.val :=
  Iff.rfl

/-- A symmetric graph `G` is a **core** if every endomorphism `f : SymmHom G G` is induced by an
automorphism `φ : SymmGraph.Iso G G`. -/
def IsSymmCore (G : SymmGraph V) : Prop :=
  ∀ f : SymmHom G G, ∃ φ : SymmGraph.Iso G G, (φ : V → V) = f

/-- On a finite vertex type, `IsSymmCore G` holds iff every endomorphism of `G` is injective. -/
theorem isSymmCore_iff_forall_injective [Finite V] {G : SymmGraph V} :
    IsSymmCore G ↔ ∀ f : SymmHom G G, Injective f := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro hG f
    obtain ⟨φ, hφ⟩ := hG f
    rw [← hφ]
    exact φ.injective
  · intro hG f
    have hinj : Injective f := hG f
    have hbij : Bijective f := ⟨hinj, Finite.surjective_of_injective hinj⟩
    let eqV : V ≃ V := Equiv.ofBijective f hbij
    let adjPairs : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
    let pMap : adjPairs → adjPairs := fun p ↦
      ⟨(f p.val.1, f p.val.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, f.map_adj (Finset.mem_filter.mp p.property).2⟩⟩
    have hpInj : Injective pMap := by
      rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq
      have hprod := Subtype.ext_iff.mp heq
      exact Subtype.ext (Prod.ext (hinj (Prod.ext_iff.mp hprod).1) (hinj (Prod.ext_iff.mp hprod).2))
    have hpSurj : Surjective pMap := Finite.surjective_of_injective hpInj
    refine ⟨⟨eqV, fun {u v} ↦ ⟨fun huv ↦ ?_, fun huv ↦ f.map_adj huv⟩⟩, rfl⟩
    obtain ⟨⟨⟨u', v'⟩, hp'⟩, heq⟩ :=
      hpSurj ⟨(f u, f v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    have hprod := Subtype.ext_iff.mp heq
    have hu : u' = u := hinj (Prod.ext_iff.mp hprod).1
    have hv : v' = v := hinj (Prod.ext_iff.mp hprod).2
    subst hu hv
    exact (Finset.mem_filter.mp hp').2

/-- Compatibility of `IsSymmCore` with `PaperLib.SimpleGraph.IsGraphCore`. -/
@[simp]
theorem isSymmCore_ofSimpleGraph_iff [Finite V] {G : _root_.SimpleGraph V} :
    IsSymmCore (ofSimpleGraph G) ↔ IsGraphCore G := by
  rw [isSymmCore_iff_forall_injective, isGraphCore_iff_forall_injective]
  exact ⟨fun h f ↦ h (SymmHom.ofSimpleGraphHom f),
    fun h f ↦ h (symmHomEquivSimpleGraphHom f)⟩

/-- Isomorphisms preserve `IsSymmCore`. -/
theorem IsSymmCore.of_iso {G : SymmGraph V} {H : SymmGraph W} (e : SymmGraph.Iso G H)
    (hG : IsSymmCore G) : IsSymmCore H := by
  intro f
  let g : SymmHom G G := (SymmHom.ofIso e.symm).comp (f.comp (SymmHom.ofIso e))
  obtain ⟨φ, hφ⟩ := hG g
  refine ⟨e.symm.trans (φ.trans e), ?_⟩
  ext w
  have hw := congrFun hφ (e.symm w)
  simpa [g, SymmHom.comp_apply, SymmHom.ofIso_apply] using congrArg e hw

/-- Every finite symmetric graph admits an induced core subgraph to which it maps
homomorphically. -/
theorem exists_symmCore_retract [Finite V] (G : SymmGraph V) :
    ∃ S : Set V, IsSymmCore (symmInduce G S) ∧ Nonempty (SymmHom G (symmInduce G S)) ∧
      (Nonempty V → S.Nonempty) := by
  classical
  cases nonempty_fintype V
  let P : ℕ → Prop := fun k ↦ ∃ S : Set V, Nat.card S = k ∧ Nonempty (SymmHom G (symmInduce G S))
  have hex : ∃ k, P k :=
    ⟨Nat.card (Set.univ : Set V), Set.univ, rfl,
      ⟨⟨fun v ↦ ⟨v, trivial⟩, fun _ _ h ↦ h⟩⟩⟩
  let k₀ := Nat.find hex
  obtain ⟨S, hcard, ⟨r⟩⟩ := Nat.find_spec hex
  have hmin : ∀ k < k₀, ¬ P k := fun k hk ↦ Nat.find_min hex hk
  refine ⟨S, isSymmCore_iff_forall_injective.mpr fun f ↦ ?_, ⟨r⟩, fun ⟨v₀⟩ ↦ ⟨(r v₀).val,
      (r v₀).property⟩⟩
  by_contra hnot_inj
  have hnot_surj : ¬ Surjective f := fun hsurj ↦
    hnot_inj (Fintype.bijective_iff_surjective_and_card f |>.mpr ⟨hsurj, rfl⟩).1
  obtain ⟨y₀, hy₀⟩ := not_forall.mp hnot_surj
  let S' : Set V := Subtype.val '' Set.range f
  have hsub : S' ⊂ S := ⟨by rintro _ ⟨⟨s, hs⟩, _, rfl⟩; exact hs,
    fun h ↦ hy₀ (by
      obtain ⟨s, hs, hval⟩ := h y₀.property
      obtain ⟨x, rfl⟩ := hs
      exact ⟨x, Subtype.ext hval⟩)⟩
  have hlt : Nat.card S' < k₀ := by
    change Nat.card S' < Nat.find hex
    rw [← hcard]
    exact Set.ncard_lt_ncard hsub (Set.toFinite S)
  let r' : SymmHom G (symmInduce G S') :=
    { toFun := fun v ↦ ⟨(f (r v)).val, ⟨f (r v), mem_range_self _, rfl⟩⟩
      map_adj' := fun _ _ huv ↦ f.map_adj (r.map_adj huv) }
  exact hmin (Nat.card S') hlt ⟨S', rfl, ⟨r'⟩⟩

/-- Any two induced core retracts of a symmetric graph `G` are isomorphic (`≃`). -/
theorem symmCore_retract_unique {G : SymmGraph V} {S₁ S₂ : Set V}
    (hC₁ : IsSymmCore (symmInduce G S₁)) (hC₂ : IsSymmCore (symmInduce G S₂))
    (r₁ : SymmHom G (symmInduce G S₁)) (r₂ : SymmHom G (symmInduce G S₂)) :
    Nonempty (SymmGraph.Iso (symmInduce G S₁) (symmInduce G S₂)) := by
  let ι₁ : SymmHom (symmInduce G S₁) G := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let ι₂ : SymmHom (symmInduce G S₂) G := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let f₁₂ : SymmHom (symmInduce G S₁) (symmInduce G S₂) := r₂.comp ι₁
  let f₂₁ : SymmHom (symmInduce G S₂) (symmInduce G S₁) := r₁.comp ι₂
  obtain ⟨φ₁, hφ₁⟩ := hC₁ (f₂₁.comp f₁₂)
  obtain ⟨φ₂, hφ₂⟩ := hC₂ (f₁₂.comp f₂₁)
  have hsurj₁₂ : Surjective f₁₂ := by
    intro y
    refine ⟨f₂₁ (φ₂.symm y), ?_⟩
    have := congrFun hφ₂ (φ₂.symm y)
    simpa [SymmHom.comp_apply] using this.symm
  have hinj₁₂ : Injective f₁₂ := by
    intro x y hxy
    have hcomp : (f₂₁.comp f₁₂) x = (f₂₁.comp f₁₂) y := congrArg f₂₁ hxy
    rw [← hφ₁] at hcomp
    exact φ₁.injective hcomp
  refine ⟨⟨Equiv.ofBijective f₁₂ ⟨hinj₁₂, hsurj₁₂⟩, fun {x y} ↦ ⟨fun h ↦ ?_, f₁₂.map_adj⟩⟩⟩
  have hcomp : (symmInduce G S₁).Adj (f₂₁ (f₁₂ x)) (f₂₁ (f₁₂ y)) := f₂₁.map_adj h
  change (symmInduce G S₁).Adj ((f₂₁.comp f₁₂) x) ((f₂₁.comp f₁₂) y) at hcomp
  rw [← hφ₁] at hcomp
  exact φ₁.map_rel_iff.mp hcomp

/-- A symmetric graph `H` is **trivial** if it admits an induced core retract of cardinality at
most `2`. -/
def IsTrivialSymmGraph (H : SymmGraph V) : Prop :=
  ∃ S : Set V, Nat.card S ≤ 2 ∧ IsSymmCore (symmInduce H S) ∧
    Nonempty (SymmHom H (symmInduce H S))

/-- **Hell–Nešetřil triviality characterization**: a finite nonempty symmetric graph `H` is trivial
if and only if it is bipartite or contains a self-loop. -/
theorem isTrivialSymmGraph_iff [Finite V] [Nonempty V] {H : SymmGraph V} :
    IsTrivialSymmGraph H ↔ IsSymmBipartite H ∨ ∃ v : V, H.Adj v v := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨S, hcard, _, ⟨g⟩⟩
    by_cases hloop : ∃ s : S, H.Adj s.val s.val
    · obtain ⟨s, hs⟩ := hloop
      exact Or.inr ⟨s.val, hs⟩
    · push Not at hloop
      have hcard_fin : Fintype.card S ≤ Fintype.card Bool := by
        rw [Fintype.card_bool, ← Nat.card_eq_fintype_card]
        exact hcard
      obtain ⟨ι, hι⟩ := Function.Embedding.nonempty_of_card_le hcard_fin
      refine Or.inl ⟨ι ∘ g, fun u v huv ↦ ?_⟩
      have hadj : (symmInduce H S).Adj (g u) (g v) := g.map_adj huv
      have hne : g u ≠ g v := fun heq ↦ hloop (g u) (heq ▸ hadj)
      exact hι.ne hne
  · rintro (⟨f, hf⟩ | ⟨v₀, hv₀⟩)
    · by_cases hedge : ∃ a b : V, H.Adj a b
      · obtain ⟨a, b, hab⟩ := hedge
        have hfab : f a ≠ f b := hf hab
        let S : Set V := {a, b}
        have hcard : Nat.card S ≤ 2 := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          have hsub : S.toFinset ⊆ {a, b} := by
            intro x hx
            simpa [S] using hx
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le a {b}).trans (by simp))
        have hcore : IsSymmCore (symmInduce H S) := by
          rw [isSymmCore_iff_forall_injective]
          intro φ x y hxy
          by_contra hne
          have hloop_x : ∀ z : S, ¬ (symmInduce H S).Adj z z := fun z hz ↦ hf hz rfl
          have hadj_xy : (symmInduce H S).Adj x y := by
            rcases x with ⟨x, rfl | rfl⟩ <;> rcases y with ⟨y, rfl | rfl⟩
            · exact absurd rfl hne
            · exact hab
            · exact H.symm hab
            · exact absurd rfl hne
          have hadj_xx : (symmInduce H S).Adj (φ x) (φ x) := by
            simpa [hxy] using φ.map_adj hadj_xy
          exact hloop_x (φ x) hadj_xx
        let g : SymmHom H (symmInduce H S) :=
          { toFun := fun v ↦ if f v = f a then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
            map_adj' := fun u v huv ↦ by
              have hne_uv : f u ≠ f v := hf huv
              by_cases hu : f u = f a
              · have hv : f v ≠ f a := fun h ↦ hne_uv (hu.trans h.symm)
                simp only [hu, hv, ↓reduceIte]
                exact hab
              · have hv : f v = f a := by
                  cases hfu : f u <;> cases hfv : f v <;> cases hfa : f a <;> simp_all
                simp only [hu, hv, ↓reduceIte]
                exact H.symm hab }
        exact ⟨S, hcard, hcore, ⟨g⟩⟩
      · push Not at hedge
        obtain ⟨v₀⟩ := ‹Nonempty V›
        let S : Set V := {v₀}
        have hcard : Nat.card S ≤ 2 := by simp [S]
        have hcore : IsSymmCore (symmInduce H S) := by
          rw [isSymmCore_iff_forall_injective]
          intro φ ⟨x, hx⟩ ⟨y, hy⟩ _
          rw [mem_singleton_iff] at hx hy
          exact Subtype.ext (hx.trans hy.symm)
        exact ⟨S, hcard, hcore, ⟨⟨fun _ ↦ ⟨v₀, rfl⟩, fun u v huv ↦ (hedge u v huv).elim⟩⟩⟩
    · let S : Set V := {v₀}
      have hcard : Nat.card S ≤ 2 := by simp [S]
      have hcore : IsSymmCore (symmInduce H S) := by
        rw [isSymmCore_iff_forall_injective]
        intro φ ⟨x, hx⟩ ⟨y, hy⟩ _
        rw [mem_singleton_iff] at hx hy
        exact Subtype.ext (hx.trans hy.symm)
      exact ⟨S, hcard, hcore, ⟨⟨fun _ ↦ ⟨v₀, rfl⟩, fun _ _ _ ↦ hv₀⟩⟩⟩

/-- `C` is a **core of `H`** (`IsCoreSubgraph C H`) if `C` is a homomorphism core, embeds as an
induced subgraph into `H`, and receives a homomorphism from `H`. -/
@[expose]
def IsCoreSubgraph {V W : Type*} (C : _root_.SimpleGraph W) (H : _root_.SimpleGraph V) : Prop :=
  IsGraphCore C ∧ Nonempty (H →g C) ∧ Nonempty (C ↪g H)

/-- Every finite simple graph `H` admits an induced core subgraph. -/
theorem exists_isCoreSubgraph [Finite V] (H : _root_.SimpleGraph V) :
    ∃ S : Set V, IsCoreSubgraph (H.induce S) H := by
  obtain ⟨S, hcore, ⟨r⟩, _⟩ := exists_symmCore_retract (ofSimpleGraph H)
  have heq : symmInduce (ofSimpleGraph H) S = ofSimpleGraph (H.induce S) := by
    ext u v; simp
  rw [heq, isSymmCore_ofSimpleGraph_iff] at hcore
  exact ⟨S, hcore, ⟨symmHomEquivSimpleGraphHom (heq ▸ r)⟩, ⟨SimpleGraph.Embedding.induce S⟩⟩

/-- Any two cores of a finite simple graph `H` are isomorphic (`≃g`). -/
theorem IsCoreSubgraph.nonempty_iso {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {C₁ : _root_.SimpleGraph W₁} {C₂ : _root_.SimpleGraph W₂} {H : _root_.SimpleGraph V}
    (h₁ : IsCoreSubgraph C₁ H) (h₂ : IsCoreSubgraph C₂ H) :
    Nonempty (C₁ ≃g C₂) := by
  obtain ⟨hC₁, ⟨r₁⟩, ⟨e₁⟩⟩ := h₁
  obtain ⟨hC₂, ⟨r₂⟩, ⟨e₂⟩⟩ := h₂
  let f₁₂ : C₁ →g C₂ := r₂.comp e₁.toHom
  let f₂₁ : C₂ →g C₁ := r₁.comp e₂.toHom
  have hinj₁ : Injective (f₂₁.comp f₁₂) :=
    (isGraphCore_iff_forall_injective.mp hC₁) (f₂₁.comp f₁₂)
  have hinj₂ : Injective (f₁₂.comp f₂₁) :=
    (isGraphCore_iff_forall_injective.mp hC₂) (f₁₂.comp f₂₁)
  have hsurj₂ : Surjective (f₁₂.comp f₂₁) := Finite.surjective_of_injective hinj₂
  have hinj₁₂ : Injective f₁₂ := fun _ _ hxy ↦ hinj₁ (congrArg f₂₁ hxy)
  have hsurj₁₂ : Surjective f₁₂ := fun y ↦ by
    obtain ⟨z, hz⟩ := hsurj₂ y
    exact ⟨f₂₁ z, hz⟩
  let eMap : C₁.edgeSet → C₁.edgeSet := fun e ↦
    ⟨Sym2.map (f₂₁.comp f₁₂) e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact (f₂₁.comp f₁₂).map_adj he⟩
  have heInj : Injective eMap := fun ⟨_, _⟩ ⟨_, _⟩ heq ↦
    Subtype.ext (Sym2.map.injective hinj₁ (Subtype.ext_iff.mp heq))
  have heSurj : Surjective eMap := Finite.surjective_of_injective heInj
  refine ⟨⟨Equiv.ofBijective f₁₂ ⟨hinj₁₂, hsurj₁₂⟩, fun {x y} ↦ ⟨fun h ↦ ?_, f₁₂.map_adj⟩⟩⟩
  have hcomp : C₁.Adj ((f₂₁.comp f₁₂) x) ((f₂₁.comp f₁₂) y) := f₂₁.map_adj h
  obtain ⟨⟨e, he⟩, hmap⟩ := heSurj ⟨s((f₂₁.comp f₁₂) x, (f₂₁.comp f₁₂) y), hcomp⟩
  have he_eq : e = s(x, y) := Sym2.map.injective hinj₁ (Subtype.ext_iff.mp hmap)
  rwa [he_eq] at he

/-- A loopless simple graph `H` is **trivial** if its core has at most two vertices. -/
def IsTrivialGraph (H : _root_.SimpleGraph V) : Prop :=
  ∃ S : Set V, Nat.card S ≤ 2 ∧ IsCoreSubgraph (H.induce S) H

/-- On a finite nonempty loopless simple graph `H`, `IsTrivialGraph H` holds iff `H` is bipartite
(`H.Colorable 2`). -/
theorem isTrivialGraph_iff [Finite V] [Nonempty V] {H : _root_.SimpleGraph V} :
    IsTrivialGraph H ↔ H.Colorable 2 := by
  rw [← isSymmBipartite_ofSimpleGraph_iff]
  have hloop : ¬ ∃ v : V, (ofSimpleGraph H).Adj v v :=
    fun ⟨v, hv⟩ ↦ H.loopless.irrefl v ((ofSimpleGraph_adj H v v).mp hv)
  have hor : (IsSymmBipartite (ofSimpleGraph H) ∨ ∃ v : V, (ofSimpleGraph H).Adj v v) ↔
      IsSymmBipartite (ofSimpleGraph H) := or_iff_left hloop
  rw [← hor, ← isTrivialSymmGraph_iff]
  have heq : ∀ S : Set V, symmInduce (ofSimpleGraph H) S = ofSimpleGraph (H.induce S) :=
    fun _ ↦ by ext u v; simp
  constructor
  · rintro ⟨S, hcard, hC, ⟨r⟩, _⟩
    refine ⟨S, hcard, ?_, ?_⟩
    · rw [heq S]
      exact isSymmCore_ofSimpleGraph_iff.mpr hC
    · exact ⟨heq S ▸ symmHomEquivSimpleGraphHom.symm r⟩
  · rintro ⟨S, hcard, hC, ⟨r⟩⟩
    rw [heq S] at hC r
    exact ⟨S, hcard, isSymmCore_ofSimpleGraph_iff.mp hC,
      ⟨symmHomEquivSimpleGraphHom r⟩, ⟨SimpleGraph.Embedding.induce S⟩⟩

end SymmStructure

/-! ### 2. Indexed Direct Products and Universal Property -/

section IndexedProducts

/-- Indexed direct product $\prod_{i : \iota} G_i$ of a family of symmetric graphs. -/
def symmPiTensorProd {ι : Type*} {F : ι → Type*} (G : ∀ i, SymmGraph (F i)) :
    SymmGraph (∀ i, F i) :=
  SymmGraph.mkOfAdj (fun x y ↦ ∀ i, (G i).Adj (x i) (y i)) (fun _ _ h i ↦ (G i).symm (h i))

@[simp]
theorem symmPiTensorProd_adj {ι : Type*} {F : ι → Type*} (G : ∀ i, SymmGraph (F i))
    (x y : ∀ i, F i) :
    (symmPiTensorProd G).Adj x y ↔ ∀ i, (G i).Adj (x i) (y i) :=
  Iff.rfl

/-- Coordinate projection $\pi_i \colon \prod_j G_j \to G_i$. -/
def symmPiProj {ι : Type*} {F : ι → Type*} (G : ∀ i, SymmGraph (F i)) (i : ι) :
    SymmHom (symmPiTensorProd G) (G i) where
  toFun x := x i
  map_adj' _ _ h := h i

@[simp]
theorem symmPiProj_apply {ι : Type*} {F : ι → Type*} (G : ∀ i, SymmGraph (F i)) (i : ι)
    (x : ∀ j, F j) : symmPiProj G i x = x i := by
  simp [symmPiProj]

/-- **Universal property of direct products**: a symmetric graph `H` maps homomorphically into
$\prod_i G_i$ if and only if `H` maps homomorphically into each factor `G_i`. -/
theorem nonempty_symmHom_piTensorProd_iff {V ι : Type*} {F : ι → Type*}
    {H : SymmGraph V} {G : ∀ i, SymmGraph (F i)} :
    Nonempty (SymmHom H (symmPiTensorProd G)) ↔ ∀ i, Nonempty (SymmHom H (G i)) := by
  constructor
  · rintro ⟨f⟩ i
    exact ⟨(symmPiProj G i).comp f⟩
  · intro h
    exact ⟨⟨fun v i ↦ Classical.choice (h i) v,
      fun _ _ huv i ↦ (Classical.choice (h i)).map_adj huv⟩⟩

/-- Canonical isomorphism isolating factor `i` from an indexed direct product:
$\prod_j G_j \simeq G_i \times \prod_{j \neq i} G_j$. -/
def symmPiSplitIso {ι : Type*} [DecidableEq ι] {F : ι → Type*} (G : ∀ i, SymmGraph (F i))
    (i : ι) :
    SymmGraph.Iso (symmPiTensorProd G)
      ((G i).tensorProd (symmPiTensorProd fun j : {j : ι // j ≠ i} ↦ G j.val)) where
  toEquiv :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.val)
      invFun := fun p j ↦ if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun x ↦ by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, f⟩ ↦ by
        ext
        · simp
        · rename_i j
          simp [j.property] }
  map_rel_iff' := by
    intro x y
    simp only [SymmGraph.tensorProd_adj, symmPiTensorProd_adj]
    exact ⟨fun ⟨hi, hrest⟩ j ↦ if h : j = i then h ▸ hi else hrest ⟨j, h⟩,
      fun hall ↦ ⟨hall i, fun j ↦ hall j.val⟩⟩

/-- Multiplicativity of the signature number across finite indexed direct products:
$s(\prod_{i} G_i) = \prod_i s(G_i)$. -/
theorem symmPiSignatureNumber_eq_prod {ι : Type*} [Fintype ι] {F : ι → Type*}
    (G : ∀ i, SymmGraph (F i)) :
    symmSignatureNumber (symmPiTensorProd G) = ∏ i, symmSignatureNumber (G i) := by
  classical
  have hfinset : ∀ s : Finset ι,
      symmSignatureNumber (symmPiTensorProd fun j : {x : ι // x ∈ s} ↦ G j.val) =
        ∏ i ∈ s, symmSignatureNumber (G i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have eUnit : SymmGraph.Iso
            (symmPiTensorProd fun j : {x : ι // x ∈ (∅ : Finset ι)} ↦ G j.val)
            SymmGraph.unitLoop :=
          RelIso.mk
            { toFun := fun _ ↦ ()
              invFun := fun _ j ↦ isEmptyElim j
              left_inv := fun f ↦ funext fun j ↦ isEmptyElim j
              right_inv := fun _ ↦ rfl }
            (fun {x y} ↦ by
              simp only [SymmGraph.unitLoop_adj, symmPiTensorProd_adj]
              exact ⟨fun _ j ↦ isEmptyElim j, fun _ ↦ trivial⟩)
        rw [symmSignatureNumber_eq_of_iso eUnit, symmSignatureNumber_unitLoop, Finset.prod_empty]
    | @insert a s ha ih =>
        let eIns : SymmGraph.Iso
            (symmPiTensorProd fun j : {x : ι // x ∈ insert a s} ↦ G j.val)
            ((G a).tensorProd (symmPiTensorProd fun j : {x : ι // x ∈ s} ↦ G j.val)) :=
          RelIso.mk
            { toFun := fun f ↦
                (f ⟨a, Finset.mem_insert_self a s⟩,
                  fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
              invFun := fun p ⟨j, hj⟩ ↦
                if h : j = a then h ▸ p.1
                else p.2 ⟨j, Finset.mem_of_mem_insert_of_ne hj h⟩
              left_inv := fun f ↦ by
                funext ⟨j, hj⟩
                by_cases h : j = a
                · subst h; simp
                · simp [h]
              right_inv := fun ⟨u, g⟩ ↦ by
                ext
                · simp
                · rename_i j
                  have hne : j.val ≠ a := fun h ↦ ha (h ▸ j.property)
                  simp [hne] }
            (fun {x y} ↦ by
              simp only [SymmGraph.tensorProd_adj, symmPiTensorProd_adj]
              refine ⟨fun ⟨ha_adj, hs_adj⟩ ⟨j, hj⟩ ↦ ?_,
                fun hall ↦ ⟨hall ⟨a, Finset.mem_insert_self a s⟩,
                  fun j ↦ hall ⟨j.val, Finset.mem_insert_of_mem j.property⟩⟩⟩
              by_cases h : j = a
              · subst h; exact ha_adj
              · exact hs_adj ⟨j, Finset.mem_of_mem_insert_of_ne hj h⟩)
        rw [symmSignatureNumber_eq_of_iso eIns, symmSignatureNumber_tensorProd, ih,
          Finset.prod_insert ha]
  let eUniv : SymmGraph.Iso (symmPiTensorProd G)
      (symmPiTensorProd fun j : {x : ι // x ∈ (Finset.univ : Finset ι)} ↦ G j.val) :=
    RelIso.mk
      { toFun := fun f j ↦ f j.val
        invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      (fun {x y} ↦ by
        simp only [symmPiTensorProd_adj]
        exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h j ↦ h j.val⟩)
  rw [symmSignatureNumber_eq_of_iso eUniv, hfinset Finset.univ]

/-- $\ell$-th direct power $G^\ell$ of a symmetric graph `G`. -/
def symmTensorPow {V : Type*} (G : SymmGraph V) (ℓ : ℕ) : SymmGraph (Fin ℓ → V) :=
  symmPiTensorProd fun _ : Fin ℓ ↦ G

@[simp]
theorem symmTensorPow_adj {V : Type*} (G : SymmGraph V) (ℓ : ℕ) (u v : Fin ℓ → V) :
    (symmTensorPow G ℓ).Adj u v ↔ ∀ q : Fin ℓ, G.Adj (u q) (v q) := by
  rfl

end IndexedProducts

/-! ### 3. Odd Closed Walks, Connected Direct Products, and Twin Quotients -/

section TwinQuotients

/-- Connected non-bipartite symmetric graphs admit odd-length closed walks at every vertex. -/
theorem IsSymmConnected.exists_odd_closed_walk {V : Type*} {G : SymmGraph V}
    (hconn : IsSymmConnected G) (hnb : ¬ IsSymmBipartite G) (x₀ : V) :
    ∃ c : SymmWalk G x₀ x₀, Odd c.length := by
  classical
  by_contra hno
  push Not at hno
  let color : V → Bool := fun v ↦ decide (∃ p : SymmWalk G x₀ v, Even p.length)
  apply hnb ⟨color, fun u v huv hcol ↦ ?_⟩
  obtain ⟨pu⟩ := hconn.2 x₀ u
  by_cases hcu : ∃ p : SymmWalk G x₀ u, Even p.length
  · have hcv : ∃ p : SymmWalk G x₀ v, Even p.length := by
      have : color u = true := decide_eq_true hcu
      exact of_decide_eq_true (this ▸ hcol.symm)
    obtain ⟨eu, heu⟩ := hcu
    obtain ⟨ev, hev⟩ := hcv
    let closed : SymmWalk G x₀ x₀ := eu.append (.cons huv ev.reverse)
    have hlen : Odd closed.length := by
      simp only [closed, SymmWalk.length_append, SymmWalk.length, SymmWalk.length_reverse]
      obtain ⟨k₁, hk₁⟩ := heu
      obtain ⟨k₂, hk₂⟩ := hev
      exact ⟨k₁ + k₂, by omega⟩
    exact Nat.not_even_iff_odd.mpr hlen (hno closed)
  · have hncv : ¬ ∃ p : SymmWalk G x₀ v, Even p.length := by
      have : color u = false := decide_eq_false hcu
      intro hv
      exact Bool.false_ne_true (this ▸ hcol.trans (decide_eq_true hv))
    have hpu_odd : Odd pu.length := Nat.not_even_iff_odd.mp fun he ↦ hcu ⟨pu, he⟩
    refine hncv ⟨pu.append (.cons huv .nil), ?_⟩
    simp only [SymmWalk.length_append, SymmWalk.length]
    exact hpu_odd.add_odd odd_one

/-- Every vertex of a connected non-bipartite symmetric graph has a nonempty open neighborhood. -/
theorem IsSymmConnected.symmNeighborSet_nonempty_of_not_bipartite {V : Type*} {G : SymmGraph V}
    (hconn : IsSymmConnected G) (hnb : ¬ IsSymmBipartite G) (v : V) :
    (symmNeighborSet G v).Nonempty := by
  obtain ⟨c, hc⟩ := hconn.exists_odd_closed_walk hnb v
  cases c with
  | nil => simp [SymmWalk.length] at hc
  | @cons _ w _ hvw _ => exact ⟨w, mem_symmNeighborSet.mpr hvw⟩

/-- A connected non-bipartite symmetric graph on a subsingleton vertex type is isomorphic to
`SymmGraph.unitLoop`. -/
theorem subsingleton_connected_not_bipartite_iso_unitLoop {V : Type u} [Subsingleton V]
    {G : SymmGraph V} (hconn : IsSymmConnected G) (hnb : ¬ IsSymmBipartite G) :
    Nonempty (SymmGraph.Iso G SymmGraph.unitLoop) := by
  obtain ⟨v₀⟩ := hconn.1
  obtain ⟨w₀, hvw⟩ := hconn.symmNeighborSet_nonempty_of_not_bipartite hnb v₀
  have hw : w₀ = v₀ := Subsingleton.elim w₀ v₀
  subst hw
  have hloop : G.Adj w₀ w₀ := mem_symmNeighborSet.mp hvw
  exact ⟨RelIso.mk
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ w₀
      left_inv := fun v ↦ Subsingleton.elim w₀ v
      right_inv := fun _ ↦ rfl }
    (fun {u v} ↦ by
      simp only [SymmGraph.unitLoop_adj]
      exact ⟨fun _ ↦ by rw [Subsingleton.elim u w₀, Subsingleton.elim v w₀]; exact hloop,
        fun _ ↦ trivial⟩)⟩

/-- Direct product of symmetric graphs preserves connectedness and non-bipartiteness in both
directions: $G_1 \times G_2$ is connected and non-bipartite iff both $G_1$ and $G_2$ are connected
and non-bipartite. -/
theorem symmTensorProd_connected_not_bipartite_iff {V₁ V₂ : Type*}
    {G₁ : SymmGraph V₁} {G₂ : SymmGraph V₂} :
    (IsSymmConnected (G₁.tensorProd G₂) ∧ ¬ IsSymmBipartite (G₁.tensorProd G₂)) ↔
      (IsSymmConnected G₁ ∧ ¬ IsSymmBipartite G₁) ∧
        (IsSymmConnected G₂ ∧ ¬ IsSymmBipartite G₂) := by
  constructor
  · rintro ⟨hconn, hnb⟩
    have hV₁ : Nonempty V₁ := ⟨(Classical.choice hconn.1).1⟩
    have hV₂ : Nonempty V₂ := ⟨(Classical.choice hconn.1).2⟩
    let π₁ : SymmHom (G₁.tensorProd G₂) G₁ :=
      ⟨Prod.fst, fun _ _ h ↦ ((SymmGraph.tensorProd_adj _ _ _ _).mp h).1⟩
    let π₂ : SymmHom (G₁.tensorProd G₂) G₂ :=
      ⟨Prod.snd, fun _ _ h ↦ ((SymmGraph.tensorProd_adj _ _ _ _).mp h).2⟩
    have hsurj₁ : Surjective π₁ := fun u ↦ ⟨(u, Classical.choice hV₂), rfl⟩
    have hsurj₂ : Surjective π₂ := fun w ↦ ⟨(Classical.choice hV₁, w), rfl⟩
    exact ⟨⟨hconn.of_surjective π₁ hsurj₁, fun hb₁ ↦ hnb (hb₁.pullback π₁)⟩,
      ⟨hconn.of_surjective π₂ hsurj₂, fun hb₂ ↦ hnb (hb₂.pullback π₂)⟩⟩
  · rintro ⟨⟨hconn₁, hnb₁⟩, ⟨hconn₂, hnb₂⟩⟩
    obtain ⟨u₀⟩ := hconn₁.1
    obtain ⟨w₀⟩ := hconn₂.1
    have hpad₁ : ∀ (u v : V₁) (p : SymmWalk G₁ u v) (k : ℕ),
        ∃ q : SymmWalk G₁ u v, q.length = p.length + 2 * k := by
      intro u v p k
      induction k with
      | zero => exact ⟨p, by simp⟩
      | succ k ih =>
          obtain ⟨q, hq⟩ := ih
          obtain ⟨z, hvz⟩ := hconn₁.symmNeighborSet_nonempty_of_not_bipartite hnb₁ v
          have hvz' := mem_symmNeighborSet.mp hvz
          refine ⟨q.append (.cons hvz' (.cons (G₁.symm hvz') .nil)), ?_⟩
          simp [SymmWalk.length_append, SymmWalk.length, hq]
          omega
    have hpad₂ : ∀ (u v : V₂) (p : SymmWalk G₂ u v) (k : ℕ),
        ∃ q : SymmWalk G₂ u v, q.length = p.length + 2 * k := by
      intro u v p k
      induction k with
      | zero => exact ⟨p, by simp⟩
      | succ k ih =>
          obtain ⟨q, hq⟩ := ih
          obtain ⟨z, hvz⟩ := hconn₂.symmNeighborSet_nonempty_of_not_bipartite hnb₂ v
          have hvz' := mem_symmNeighborSet.mp hvz
          refine ⟨q.append (.cons hvz' (.cons (G₂.symm hvz') .nil)), ?_⟩
          simp [SymmWalk.length_append, SymmWalk.length, hq]
          omega
    have hzip : ∀ {n : ℕ} {u u' : V₁} {w w' : V₂} (p : SymmWalk G₁ u u')
        (q : SymmWalk G₂ w w'), p.length = n → q.length = n →
        ∃ r : SymmWalk (G₁.tensorProd G₂) (u, w) (u', w'), r.length = n := by
      intro n
      induction n with
      | zero =>
          intro u u' w w' p q hp hq
          cases p with
          | nil =>
              cases q with
              | nil => exact ⟨.nil, rfl⟩
              | cons _ _ => simp [SymmWalk.length] at hq
          | cons _ _ => simp [SymmWalk.length] at hp
      | succ n ih =>
          intro u u' w w' p q hp hq
          cases p with
          | nil => simp [SymmWalk.length] at hp
          | cons h₁ p' =>
              cases q with
              | nil => simp [SymmWalk.length] at hq
              | cons h₂ q' =>
                  obtain ⟨r', hr'⟩ := ih p' q' (by simpa [SymmWalk.length] using hp)
                    (by simpa [SymmWalk.length] using hq)
                  exact ⟨.cons ((SymmGraph.tensorProd_adj _ _ _ _).mpr ⟨h₁, h₂⟩) r',
                    by simp [SymmWalk.length, hr']⟩
    refine ⟨⟨⟨(u₀, w₀)⟩, fun ⟨u, w⟩ ⟨u', w'⟩ ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
    · obtain ⟨p₀⟩ := hconn₁.2 u u'
      obtain ⟨q₀⟩ := hconn₂.2 w w'
      obtain ⟨c₁, hc₁⟩ := hconn₁.exists_odd_closed_walk hnb₁ u
      let p₁ : SymmWalk G₁ u u' :=
        if p₀.length % 2 = q₀.length % 2 then p₀ else c₁.append p₀
      have hpar : p₁.length % 2 = q₀.length % 2 := by
        dsimp [p₁]
        split_ifs with h
        · exact h
        · rw [SymmWalk.length_append]
          obtain ⟨m, hm⟩ := hc₁
          omega
      by_cases hle : p₁.length ≤ q₀.length
      · obtain ⟨p₂, hp₂⟩ := hpad₁ u u' p₁ ((q₀.length - p₁.length) / 2)
        obtain ⟨r, _⟩ := hzip p₂ q₀ (by omega) rfl
        exact ⟨r⟩
      · obtain ⟨q₂, hq₂⟩ := hpad₂ w w' q₀ ((p₁.length - q₀.length) / 2)
        obtain ⟨r, _⟩ := hzip p₁ q₂ rfl (by omega)
        exact ⟨r⟩
    · have heven_eq : ∀ (k : ℕ) {x y : V₁ × V₂} (w : SymmWalk (G₁.tensorProd G₂) x y),
          w.length = 2 * k → f x = f y := by
        intro k
        induction k with
        | zero =>
            intro x y w hw
            cases w with
            | nil => rfl
            | cons _ _ => simp [SymmWalk.length] at hw
        | succ k ih =>
            intro x y w hw
            cases w with
            | nil => simp [SymmWalk.length] at hw
            | @cons _ b₁ _ h1 r1 =>
                cases r1 with
                | nil => exfalso; simp [SymmWalk.length] at hw; omega
                | @cons _ b₂ _ h2 r2 =>
                    have n1 : f x ≠ f b₁ := hf h1
                    have n2 : f b₁ ≠ f b₂ := hf h2
                    have heq12 : f x = f b₂ := by
                      cases hfx : f x <;> cases hfb1 : f b₁ <;> cases hfb2 : f b₂ <;> simp_all
                    exact heq12.trans (ih r2 (by simp [SymmWalk.length] at hw; omega))
      have hcol : ∀ {x y : V₁ × V₂} (w : SymmWalk (G₁.tensorProd G₂) x y),
          w.length % 2 = 1 → f x ≠ f y := by
        intro x y w hmod
        cases w with
        | nil => simp [SymmWalk.length] at hmod
        | @cons _ b _ hab rest =>
            have hfab : f x ≠ f b := hf hab
            have hbd : f b = f y :=
              heven_eq (rest.length / 2) rest (by simp [SymmWalk.length] at hmod; omega)
            exact hbd ▸ hfab
      obtain ⟨c₁, hc₁⟩ := hconn₁.exists_odd_closed_walk hnb₁ u₀
      obtain ⟨c₂, hc₂⟩ := hconn₂.exists_odd_closed_walk hnb₂ w₀
      have hpar : c₁.length % 2 = c₂.length % 2 := by
        obtain ⟨a, ha⟩ := hc₁; obtain ⟨b, hb⟩ := hc₂; omega
      by_cases hle : c₁.length ≤ c₂.length
      · obtain ⟨c₁', hc₁'⟩ := hpad₁ u₀ u₀ c₁ ((c₂.length - c₁.length) / 2)
        obtain ⟨r, hr⟩ := hzip c₁' c₂ (by omega) rfl
        exact hcol r (by obtain ⟨b, hb⟩ := hc₂; omega) rfl
      · obtain ⟨c₂', hc₂'⟩ := hpad₂ w₀ w₀ c₂ ((c₁.length - c₂.length) / 2)
        obtain ⟨r, hr⟩ := hzip c₁ c₂' rfl (by omega)
        exact hcol r (by obtain ⟨a, ha⟩ := hc₁; omega) rfl

/-- Twin equivalence relation `u ≈ v ↔ N_G(u) = N_G(v)` on a symmetric graph `G`. -/
def symmTwinSetoid {V : Type*} (G : SymmGraph V) : Setoid V where
  r u v := symmNeighborSet G u = symmNeighborSet G v
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem symmTwinSetoid_rel {V : Type*} (G : SymmGraph V) (u v : V) :
    (symmTwinSetoid G) u v ↔ symmNeighborSet G u = symmNeighborSet G v :=
  Iff.rfl

/-- Twin-class quotient graph `G / R` on `Quotient (symmTwinSetoid G)`. -/
def symmTwinQuot {V : Type*} (G : SymmGraph V) : SymmGraph (Quotient (symmTwinSetoid G)) :=
  SymmGraph.mkOfAdj
    (Quotient.lift₂ G.Adj fun u₁ v₁ u₂ v₂ hu hv ↦ propext ⟨fun h ↦ by
        have hv₁ : v₁ ∈ symmNeighborSet G u₂ := hu ▸ mem_symmNeighborSet.mpr h
        have hu₂ : u₂ ∈ symmNeighborSet G v₂ :=
          hv ▸ mem_symmNeighborSet.mpr (G.symm (mem_symmNeighborSet.mp hv₁))
        exact G.symm (mem_symmNeighborSet.mp hu₂),
      fun h ↦ by
        have hv₂ : v₂ ∈ symmNeighborSet G u₁ := hu.symm ▸ mem_symmNeighborSet.mpr h
        have hu₁ : u₁ ∈ symmNeighborSet G v₁ :=
          hv.symm ▸ mem_symmNeighborSet.mpr (G.symm (mem_symmNeighborSet.mp hv₂))
        exact G.symm (mem_symmNeighborSet.mp hu₁)⟩)
    (Quotient.ind₂ fun _ _ h ↦ G.symm h)

@[simp]
theorem symmTwinQuot_adj {V : Type*} (G : SymmGraph V) (u v : V) :
    (symmTwinQuot G).Adj (Quotient.mk (symmTwinSetoid G) u)
      (Quotient.mk (symmTwinSetoid G) v) ↔ G.Adj u v :=
  Iff.rfl

/-- Quotient homomorphism `G → G / R`. -/
def symmTwinQuotHom {V : Type*} (G : SymmGraph V) : SymmHom G (symmTwinQuot G) where
  toFun := Quotient.mk (symmTwinSetoid G)
  map_adj' _ _ h := h

/-- Twin-class multiplicity `m_G(q) = |{v : V | ⟦v⟧ = q}|`. -/
noncomputable def symmTwinMult {V : Type*} (G : SymmGraph V)
    (q : Quotient (symmTwinSetoid G)) : ℕ :=
  Nat.card {v : V // Quotient.mk (symmTwinSetoid G) v = q}

theorem symmTwinMult_eq {V : Type*} (G : SymmGraph V) (q : Quotient (symmTwinSetoid G)) :
    symmTwinMult G q = Nat.card {v : V // Quotient.mk (symmTwinSetoid G) v = q} := by
  rfl

theorem symmTwinMult_pos {V : Type*} [Finite V] (G : SymmGraph V)
    (q : Quotient (symmTwinSetoid G)) : 0 < symmTwinMult G q := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  have : Nonempty {x : V // Quotient.mk (symmTwinSetoid G) x = Quotient.mk (symmTwinSetoid G) v} :=
    ⟨⟨v, rfl⟩⟩
  exact Nat.card_pos

/-- Blowup of a symmetric graph `Q` replacing each vertex `x` by `mult x` twins. -/
def symmBlowup {X : Type*} (Q : SymmGraph X) (mult : X → ℕ) :
    SymmGraph (Σ x : X, Fin (mult x)) :=
  SymmGraph.mkOfAdj (fun a b ↦ Q.Adj a.1 b.1) (fun _ _ h ↦ Q.symm h)

@[simp]
theorem symmBlowup_adj {X : Type*} (Q : SymmGraph X) (mult : X → ℕ)
    (a b : Σ x : X, Fin (mult x)) :
    (symmBlowup Q mult).Adj a b ↔ Q.Adj a.1 b.1 :=
  Iff.rfl

/-- Every finite symmetric graph `G` is canonically isomorphic to the twin-multiplicity blowup of
its twin quotient `symmTwinQuot G`. -/
noncomputable def symmIsoTwinBlowup {V : Type*} [Finite V] (G : SymmGraph V) :
    SymmGraph.Iso G (symmBlowup (symmTwinQuot G) (symmTwinMult G)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have eqFiber : ∀ q : Quotient (symmTwinSetoid G),
      {v : V // Quotient.mk (symmTwinSetoid G) v = q} ≃ Fin (symmTwinMult G q) :=
    fun q ↦ Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  refine
    { toEquiv :=
        { toFun := fun v ↦
            ⟨Quotient.mk (symmTwinSetoid G) v, eqFiber _ ⟨v, rfl⟩⟩
          invFun := fun p ↦ ((eqFiber p.1).symm p.2).val
          left_inv := fun v ↦ by simp
          right_inv := fun ⟨q, idx⟩ ↦ by
            rcases heq : (eqFiber q).symm idx with ⟨v, hv⟩
            subst hv
            have happ : eqFiber (Quotient.mk (symmTwinSetoid G) v) ⟨v, rfl⟩ = idx := by
              rw [← heq, Equiv.apply_symm_apply]
            dsimp
            rw [heq, happ] }
      map_rel_iff' := fun {u v} ↦ Iff.rfl }

/-- Congruence of `symmBlowup` under an isomorphism preserving vertex multiplicities. -/
def symmBlowupIsoOfIso {X Y : Type*} {Q₁ : SymmGraph X} {Q₂ : SymmGraph Y}
    {m₁ : X → ℕ} {m₂ : Y → ℕ} (e : SymmGraph.Iso Q₁ Q₂) (hm : ∀ x, m₁ x = m₂ (e x)) :
    SymmGraph.Iso (symmBlowup Q₁ m₁) (symmBlowup Q₂ m₂) where
  toEquiv :=
    { toFun := fun ⟨x, i⟩ ↦ ⟨e x, Fin.cast (hm x) i⟩
      invFun := fun ⟨y, j⟩ ↦ ⟨e.symm y, Fin.cast (by rw [hm, e.apply_symm_apply]) j⟩
      left_inv := fun ⟨x, i⟩ ↦ by
        refine Sigma.ext (e.symm_apply_apply x) ?_
        rw [Fin.heq_ext_iff (congrArg m₁ (e.symm_apply_apply x))]
        simp
      right_inv := fun ⟨y, j⟩ ↦ by
        refine Sigma.ext (e.apply_symm_apply y) ?_
        rw [Fin.heq_ext_iff (congrArg m₂ (e.apply_symm_apply y))]
        simp }
  map_rel_iff' := e.map_rel_iff

/-- A symmetric graph `Q` is **twin-free** if `N_Q(x) = N_Q(y) → x = y`. -/
def IsSymmTwinFree {X : Type*} (Q : SymmGraph X) : Prop :=
  ∀ ⦃x y : X⦄, symmNeighborSet Q x = symmNeighborSet Q y → x = y

/-- In a twin-free symmetric graph, equal open neighborhoods imply vertex equality. -/
theorem IsSymmTwinFree.eq {X : Type*} {Q : SymmGraph X} (hQ : IsSymmTwinFree Q) {x y : X}
    (h : symmNeighborSet Q x = symmNeighborSet Q y) : x = y :=
  hQ h

/-- `symmTwinQuot G` is always twin-free. -/
theorem isSymmTwinFree_symmTwinQuot {V : Type*} (G : SymmGraph V) :
    IsSymmTwinFree (symmTwinQuot G) := by
  refine Quotient.ind₂ fun u v huv ↦ Quotient.sound ?_
  ext w
  simpa using Set.ext_iff.mp huv (Quotient.mk (symmTwinSetoid G) w)

end TwinQuotients

end PaperLib.SimpleGraph
