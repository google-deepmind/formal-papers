/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.Branching

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Converse Arc Duality, Tail-Sets, and In-Arborescences

This module develops converse arrow-family duality (`Combinatorics.Network.ReverseHom`,
`Combinatorics.Network.reverseArc`, `Combinatorics.Network.reverseArcs`), vertex tail-sets
(`Combinatorics.Network.tailSet`), walk reversal (`Combinatorics.Network.reverseRestrictedWalk`,
`Combinatorics.Network.reverseRestrictedWalkEquiv`), underlying-multigraph isomorphism under arc
reversal (`Combinatorics.Network.underlyingMultigraphReverseIso`), and directed in-branchings
and in-arborescences (`Combinatorics.Network.IsInBranching`,
`Combinatorics.Network.IsInArborescence`, `Combinatorics.Network.IsRootedInArborescence`) for
finite arrow subsets `B : Finset (Σ u v, Q u v)` of an explicit arrow family `Q : V → V → Type v`.

Every arrow subset `B : Finset (Σ u v, Q u v)` reverses cleanly into
`reverseArcs B : Finset (Σ u v, ReverseHom Q u v)` via `Finset.map` without any `DecidableEq`
assumption on `V` or `Q`. Reversing directed walks gives a length-preserving equivalence between
restricted walks along `B` and along `reverseArcs B`, identifying in-branchings, in-arborescences,
and rooted in-arborescences with branchings, arborescences, and rooted arborescences in
`ReverseHom Q`.

## Main declarations

* `Combinatorics.Network.ReverseHom`, `Combinatorics.Network.reverseArc`,
  `Combinatorics.Network.reverseArcs`, `Combinatorics.Network.tailSet`: converse arrow family,
  involutive arc reversal, finite subset reversal without `[DecidableEq]`, and vertex tail-sets.
* `Combinatorics.Network.inDegree_reverseArcs_eq_outDegree`,
  `Combinatorics.Network.outDegree_reverseArcs_eq_inDegree`,
  `Combinatorics.Network.headSet_reverseArcs`, `Combinatorics.Network.tailSet_reverseArcs`:
  reversal laws swapping in-degrees with out-degrees and head-sets with tail-sets.
* `Combinatorics.Network.reverseRestrictedWalk`,
  `Combinatorics.Network.unreverseRestrictedWalk`,
  `Combinatorics.Network.reverseRestrictedWalkEquiv`,
  `Combinatorics.Network.directedReachable_iff_nonempty_restrictWalk`,
  `Combinatorics.Network.directedReachable_reverseArcs_iff`: length-preserving walk reversal and
  directed reachability duality.
* `Combinatorics.Network.underlyingMultigraphReverseIso`,
  `Combinatorics.Network.isForest_underlyingMultigraph_reverseArcs_iff`,
  `Combinatorics.Network.connected_underlyingMultigraph_reverseArcs_iff`,
  `Combinatorics.Network.isTree_underlyingMultigraph_reverseArcs_iff`,
  `Combinatorics.Network.isTree_underlyingMultigraph_of_isArborescence`: multigraph
  isomorphism under arc reversal, forest/connectedness/tree invariance, and tree property of
  arborescences.
* `Combinatorics.Network.IsInBranching`, `Combinatorics.Network.IsInArborescence`,
  `Combinatorics.Network.IsRootedInArborescence`,
  `Combinatorics.Network.isRootedInArborescence_iff_outDegree_and_reachable`: in-branching,
  in-arborescence, and rooted in-arborescence predicates with converse equivalences and out-degree
  characterizations.
* `Combinatorics.Network.exists_nontrivial_inArborescence_witness`: concrete `[Nontrivial]`
  positive and negative witnesses on `Fin 3` with parallel arcs (`Fin 2`).

## References

* Uri Mendlovic, Yossi Matias, *Existence of Deadlock-Free Routing for Arbitrary Networks*,
  arXiv:2503.04583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Network

open Set Finset TauCeti
open scoped Graph

universe u v

/-! ### 1. Converse Arrow Families, Arc Reversal, and Walk Reversal -/

section ConverseArcs

variable {V : Type u} {Q : V → V → Type v}

/-- The converse arrow family `Qᵒᵖ` on `V`, reversing source and target:
`ReverseHom Q u v = Q v u`. -/
abbrev ReverseHom (Q : V → V → Type v) (u v : V) : Type v := Q v u

/-- The involutive arc-reversal equivalence `(Σ u v, Q u v) ≃ (Σ u v, ReverseHom Q u v)` sending
`⟨u, v, e⟩` to `⟨v, u, e⟩`. -/
def reverseArc {Q : V → V → Type v} :
    (Σ u v, Q u v) ≃ (Σ u v, ReverseHom Q u v) where
  toFun a := ⟨a.2.1, a.1, a.2.2⟩
  invFun a := ⟨a.2.1, a.1, a.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

@[simp]
theorem reverseArc_apply {u v : V} (e : Q u v) :
    (reverseArc : (Σ x y, Q x y) ≃ (Σ x y, ReverseHom Q x y)) ⟨u, v, e⟩ = ⟨v, u, e⟩ := rfl

@[simp]
theorem reverseArc_symm_apply {u v : V} (e : ReverseHom Q u v) :
    (reverseArc : (Σ x y, Q x y) ≃ (Σ x y, ReverseHom Q x y)).symm ⟨u, v, e⟩ = ⟨v, u, e⟩ := rfl

@[simp]
theorem reverseArc_reverseArc (a : Σ u v, Q u v) : reverseArc (reverseArc a) = a := by
  rcases a with ⟨u, v, e⟩; rfl

/-- The converse arrow subset `Bᵒᵖ` obtained by reversing every arrow in `B` via `Finset.map`
(requiring no `DecidableEq` instance on `V` or `Q`). -/
def reverseArcs {Q : V → V → Type v} (B : Finset (Σ u v, Q u v)) :
    Finset (Σ u v, ReverseHom Q u v) :=
  B.map reverseArc.toEmbedding

/-- Definitional unfolding of `reverseArcs`. -/
theorem reverseArcs_def (B : Finset (Σ u v, Q u v)) :
    reverseArcs B = B.map reverseArc.toEmbedding := rfl

@[simp, grind =]
theorem mem_reverseArcs {B : Finset (Σ u v, Q u v)} {a : Σ u v, ReverseHom Q u v} :
    a ∈ reverseArcs B ↔ reverseArc a ∈ B := by
  simp only [reverseArcs_def, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ by subst hba; simpa using hb,
    fun h ↦ ⟨reverseArc a, h, reverseArc_reverseArc a⟩⟩

/-- Arc reversal preserves the cardinality of any finite arrow subset. -/
@[simp]
theorem card_reverseArcs (B : Finset (Σ u v, Q u v)) : (reverseArcs B).card = B.card :=
  Finset.card_map _

@[simp]
theorem reverseArcs_empty :
    reverseArcs (∅ : Finset (Σ u v, Q u v)) = ∅ := by
  simp [reverseArcs_def]

/-- Reversing all arrows of `B` twice returns `B`. -/
@[simp]
theorem reverseArcs_reverseArcs (B : Finset (Σ u v, Q u v)) :
    reverseArcs (reverseArcs B) = B := by
  ext ⟨u, v, e⟩
  simp

/-- Arc reversal preserves arrow-subset inclusion. -/
theorem reverseArcs_subset_iff {B₁ B₂ : Finset (Σ u v, Q u v)} :
    reverseArcs B₁ ⊆ reverseArcs B₂ ↔ B₁ ⊆ B₂ := by
  simp only [Finset.subset_iff, mem_reverseArcs]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ h ha⟩
  rcases a with ⟨u, v, e⟩
  exact @h ⟨v, u, e⟩ ha

/-- Arc reversal preserves disjointness of finite arrow subsets. -/
theorem disjoint_reverseArcs_iff {B₁ B₂ : Finset (Σ u v, Q u v)} :
    Disjoint (reverseArcs B₁) (reverseArcs B₂) ↔ Disjoint B₁ B₂ := by
  simp only [Finset.disjoint_left, mem_reverseArcs]
  refine ⟨fun h a ha₁ ha₂ ↦ ?_, fun h a ha₁ ha₂ ↦ h ha₁ ha₂⟩
  rcases a with ⟨u, v, e⟩
  exact @h ⟨v, u, e⟩ ha₁ ha₂

section TailSet

variable [DecidableEq V]

/-- The tail-set of a finite arrow subset `B`: the set of vertices left by at least one arrow of
`B`. For an in-branching, these are precisely the vertices of out-degree `1`. -/
def tailSet (B : Finset (Σ u v, Q u v)) : Finset V := B.image fun a ↦ a.1

/-- Definitional unfolding of `tailSet`. -/
theorem tailSet_def (B : Finset (Σ u v, Q u v)) :
    tailSet B = B.image fun a ↦ a.1 := by rw [tailSet]

/-- A vertex `u` belongs to `tailSet B` if and only if some arrow of `B` has source `u`. -/
@[simp, grind =]
theorem mem_tailSet {B : Finset (Σ u v, Q u v)} {u : V} :
    u ∈ tailSet B ↔ ∃ a ∈ B, a.1 = u := by simp [tailSet]

/-- The tail-set of the empty arrow subset is empty. -/
@[simp, grind =]
theorem tailSet_empty : tailSet (∅ : Finset (Σ u v, Q u v)) = ∅ := by
  simp [tailSet]

/-- Inserting an arrow `e` into `B` inserts its source `e.1` into `tailSet B`. -/
@[simp]
theorem tailSet_insert [DecidableEq (Σ u v, Q u v)] (e : Σ u v, Q u v)
    (B : Finset (Σ u v, Q u v)) : tailSet (insert e B) = insert e.1 (tailSet B) := by
  simp [tailSet]

/-- A vertex `u` belongs to `tailSet B` if and only if its out-degree in `B` is positive. -/
theorem mem_tailSet_iff_outDegree_pos {B : Finset (Σ u v, Q u v)} {u : V} :
    u ∈ tailSet B ↔ 0 < ArrowSubgraph.outDegree B u := by
  simp [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def, Finset.card_pos, Finset.Nonempty]

/-- A vertex `u` does not belong to `tailSet B` if and only if its out-degree in `B` is zero. -/
theorem notMem_tailSet_iff_outDegree_eq_zero {B : Finset (Σ u v, Q u v)} {u : V} :
    u ∉ tailSet B ↔ ArrowSubgraph.outDegree B u = 0 := by
  rw [mem_tailSet_iff_outDegree_pos, Nat.pos_iff_ne_zero, not_not]

/-- The in-degree of `u` in `reverseArcs B` equals the out-degree of `u` in `B`. -/
@[simp]
theorem inDegree_reverseArcs_eq_outDegree (B : Finset (Σ u v, Q u v)) (u : V) :
    ArrowSubgraph.inDegree (reverseArcs B) u = ArrowSubgraph.outDegree B u := by
  rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, ArrowSubgraph.outDegree_def,
    ArrowSubgraph.outArcs_def]
  refine Finset.card_bij (fun a _ ↦ reverseArc a) ?_ ?_ ?_
  · intro ⟨x, y, e⟩ ha
    simp only [Finset.mem_filter, mem_reverseArcs, reverseArc_apply] at ha ⊢
    exact ⟨ha.1, ha.2⟩
  · intro a₁ _ a₂ _ h
    have := congrArg reverseArc h
    simpa using this
  · intro ⟨x, y, e⟩ ha
    simp only [Finset.mem_filter] at ha
    exact ⟨⟨y, x, e⟩, Finset.mem_filter.mpr ⟨by simpa using ha.1, ha.2⟩, rfl⟩

/-- The out-degree of `u` in `reverseArcs B` equals the in-degree of `u` in `B`. -/
@[simp]
theorem outDegree_reverseArcs_eq_inDegree (B : Finset (Σ u v, Q u v)) (u : V) :
    ArrowSubgraph.outDegree (reverseArcs B) u = ArrowSubgraph.inDegree B u := by
  rw [← inDegree_reverseArcs_eq_outDegree, reverseArcs_reverseArcs]

/-- The head-set of `reverseArcs B` equals the tail-set of `B`. -/
@[simp]
theorem headSet_reverseArcs (B : Finset (Σ u v, Q u v)) :
    headSet (reverseArcs B) = tailSet B := by
  ext u
  simp only [mem_headSet, mem_reverseArcs, mem_tailSet]
  exact ⟨fun ⟨⟨x, y, e⟩, ha, hy⟩ ↦ ⟨⟨y, x, e⟩, ha, hy⟩,
    fun ⟨⟨x, y, e⟩, ha, hx⟩ ↦ ⟨⟨y, x, e⟩, ha, hx⟩⟩

/-- The tail-set of `reverseArcs B` equals the head-set of `B`. -/
@[simp]
theorem tailSet_reverseArcs (B : Finset (Σ u v, Q u v)) :
    tailSet (reverseArcs B) = headSet B := by
  rw [← headSet_reverseArcs, reverseArcs_reverseArcs]

end TailSet

/-- Reversing a directed walk step-by-step from `B` to `reverseArcs B`. -/
def reverseRestrictedWalk {B : Finset (Σ u v, Q u v)} {s : V} :
    ∀ {t : V}, ArrowWalk (ArrowSubgraph.restrictHom B) s t →
      ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s
  | _, @Quiver.Path.nil _ .(_) _ =>
    @Quiver.Path.nil V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ _ _ _
      (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ _ _
        ⟨e.val, mem_reverseArcs.mpr e.property⟩)
      (reverseRestrictedWalk p)

/-- Reversing a directed walk step-by-step from `reverseArcs B` back to `B`. -/
def unreverseRestrictedWalk {B : Finset (Σ u v, Q u v)} {t : V} :
    ∀ {s : V}, ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s →
      ArrowWalk (ArrowSubgraph.restrictHom B) s t
  | _, @Quiver.Path.nil _ .(_) _ =>
    @Quiver.Path.nil V ⟨ArrowSubgraph.restrictHom B⟩ t
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ _ _ _
      (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom B⟩ _ _
        ⟨e.val, mem_reverseArcs.mp e.property⟩)
      (unreverseRestrictedWalk p)

private theorem length_reverseRestrictedWalk {B : Finset (Σ u v, Q u v)} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t) :
    ArrowWalk.length (Q := ArrowSubgraph.restrictHom (reverseArcs B)) (reverseRestrictedWalk p) =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom B) p := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    change @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z s
      (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y s
        (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y
          ⟨e.val, mem_reverseArcs.mpr e.property⟩)
        (reverseRestrictedWalk p)) =
      @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom B⟩ s y p + 1
    rw [@Quiver.Path.length_comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩,
      @Quiver.Path.length_toPath V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩]
    change 1 + ArrowWalk.length (Q := ArrowSubgraph.restrictHom (reverseArcs B))
      (reverseRestrictedWalk p) =
      @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom B⟩ s y p + 1
    rw [ih]
    change 1 + @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom B⟩ s y p =
      @Quiver.Path.length V ⟨ArrowSubgraph.restrictHom B⟩ s y p + 1
    omega

private theorem reverseRestrictedWalk_comp {B : Finset (Σ u v, Q u v)} {s t x : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t)
    (q : ArrowWalk (ArrowSubgraph.restrictHom B) t x) :
    reverseRestrictedWalk (ArrowWalk.comp (Q := ArrowSubgraph.restrictHom B) p q) =
      ArrowWalk.comp (Q := ArrowSubgraph.restrictHom (reverseArcs B))
        (reverseRestrictedWalk q) (reverseRestrictedWalk p) := by
  induction q with
  | nil =>
    change reverseRestrictedWalk p =
      @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ t t s
        (@Quiver.Path.nil V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ t)
        (reverseRestrictedWalk p)
    rw [@Quiver.Path.nil_comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩]
  | @cons y z q e ih =>
    change reverseRestrictedWalk
        (@Quiver.Path.cons V ⟨ArrowSubgraph.restrictHom B⟩ s y z
          (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ s t y p q) e) =
      @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z t s
        (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y t
          (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y
            ⟨e.val, mem_reverseArcs.mpr e.property⟩)
          (reverseRestrictedWalk q))
        (reverseRestrictedWalk p)
    rw [reverseRestrictedWalk, ih,
      @Quiver.Path.comp_assoc V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩]

private theorem unreverseRestrictedWalk_comp {B : Finset (Σ u v, Q u v)} {t s x : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s)
    (q : ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) s x) :
    unreverseRestrictedWalk
        (ArrowWalk.comp (Q := ArrowSubgraph.restrictHom (reverseArcs B)) p q) =
      ArrowWalk.comp (Q := ArrowSubgraph.restrictHom B)
        (unreverseRestrictedWalk q) (unreverseRestrictedWalk p) := by
  induction q with
  | nil =>
    change unreverseRestrictedWalk p =
      @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ s s t
        (@Quiver.Path.nil V ⟨ArrowSubgraph.restrictHom B⟩ s)
        (unreverseRestrictedWalk p)
    rw [@Quiver.Path.nil_comp V ⟨ArrowSubgraph.restrictHom B⟩]
  | @cons y z q e ih =>
    change unreverseRestrictedWalk
        (@Quiver.Path.cons V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ t y z
          (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ t s y p q) e) =
      @Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ z s t
        (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ z y s
          (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom B⟩ z y
            ⟨e.val, mem_reverseArcs.mp e.property⟩)
          (unreverseRestrictedWalk q))
        (unreverseRestrictedWalk p)
    rw [unreverseRestrictedWalk, ih,
      @Quiver.Path.comp_assoc V ⟨ArrowSubgraph.restrictHom B⟩]

/-- Reversing a restricted directed walk twice returns the original walk. -/
@[simp]
theorem unreverseRestrictedWalk_reverseRestrictedWalk {B : Finset (Σ u v, Q u v)} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t) :
    unreverseRestrictedWalk (reverseRestrictedWalk p) = p := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    change unreverseRestrictedWalk
      (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y s
        (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ z y
          ⟨e.val, mem_reverseArcs.mpr e.property⟩)
        (reverseRestrictedWalk p)) =
      @Quiver.Path.cons V ⟨ArrowSubgraph.restrictHom B⟩ s y z p e
    rw [unreverseRestrictedWalk_comp, ih]
    rfl

/-- Unreversing and then reversing a restricted directed walk on `reverseArcs B` returns the
original walk. -/
@[simp]
theorem reverseRestrictedWalk_unreverseRestrictedWalk {B : Finset (Σ u v, Q u v)} {t s : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s) :
    reverseRestrictedWalk (unreverseRestrictedWalk p) = p := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    change reverseRestrictedWalk
      (@Quiver.Path.comp V ⟨ArrowSubgraph.restrictHom B⟩ z y t
        (@Quiver.Hom.toPath V ⟨ArrowSubgraph.restrictHom B⟩ z y
          ⟨e.val, mem_reverseArcs.mp e.property⟩)
        (unreverseRestrictedWalk p)) =
      @Quiver.Path.cons V ⟨ArrowSubgraph.restrictHom (reverseArcs B)⟩ t y z p e
    rw [reverseRestrictedWalk_comp, ih]
    rfl

/-- Step-by-step reversal equivalence between directed walks in `restrictHom B` from `s` to `t`
and directed walks in `restrictHom (reverseArcs B)` from `t` to `s`. -/
def reverseRestrictedWalkEquiv {B : Finset (Σ u v, Q u v)} {s t : V} :
    ArrowWalk (ArrowSubgraph.restrictHom B) s t ≃
      ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s where
  toFun := reverseRestrictedWalk
  invFun := unreverseRestrictedWalk
  left_inv := unreverseRestrictedWalk_reverseRestrictedWalk
  right_inv := reverseRestrictedWalk_unreverseRestrictedWalk

@[simp]
theorem length_reverseRestrictedWalkEquiv {B : Finset (Σ u v, Q u v)} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom B) s t) :
    ArrowWalk.length (Q := ArrowSubgraph.restrictHom (reverseArcs B))
      (reverseRestrictedWalkEquiv p) =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom B) p :=
  length_reverseRestrictedWalk p

@[simp]
theorem length_reverseRestrictedWalkEquiv_symm {B : Finset (Σ u v, Q u v)} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (reverseArcs B)) t s) :
    ArrowWalk.length (Q := ArrowSubgraph.restrictHom B)
      (reverseRestrictedWalkEquiv.symm p) =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom (reverseArcs B)) p := by
  rw [← length_reverseRestrictedWalkEquiv, Equiv.apply_symm_apply]

/-- `t` is directed-reachable from `s` along `B` if and only if there exists a directed walk from
`s` to `t` in `ArrowSubgraph.restrictHom B`. -/
theorem directedReachable_iff_nonempty_restrictWalk {B : Finset (Σ u v, Q u v)} {s t : V} :
    DirectedReachable B s t ↔ Nonempty (ArrowWalk (ArrowSubgraph.restrictHom B) s t) := by
  change ReachableWithout (Q := Q) (B : Set (Σ u v, Q u v))ᶜ s t ↔ _
  rw [reachableWithout_iff_nonempty_arrowWalk]
  let φ : @Prefunctor V ⟨WithoutHom (B : Set (Σ u v, Q u v))ᶜ⟩ V
      ⟨ArrowSubgraph.restrictHom B⟩ :=
    @Prefunctor.mk V ⟨WithoutHom (B : Set (Σ u v, Q u v))ᶜ⟩ V ⟨ArrowSubgraph.restrictHom B⟩
      id fun e ↦ ⟨e.val, by simpa using e.property⟩
  let ψ : @Prefunctor V ⟨ArrowSubgraph.restrictHom B⟩ V
      ⟨WithoutHom (B : Set (Σ u v, Q u v))ᶜ⟩ :=
    @Prefunctor.mk V ⟨ArrowSubgraph.restrictHom B⟩ V ⟨WithoutHom (B : Set (Σ u v, Q u v))ᶜ⟩
      id fun e ↦ ⟨e.val, by simpa using e.property⟩
  exact ⟨fun ⟨p⟩ ↦ ⟨@Prefunctor.mapPath V ⟨WithoutHom _⟩ V ⟨ArrowSubgraph.restrictHom B⟩ φ s t p⟩,
    fun ⟨p⟩ ↦ ⟨@Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom B⟩ V ⟨WithoutHom _⟩ ψ s t p⟩⟩

/-- Converse reachability duality: `t` is directed-reachable from `s` along `reverseArcs B` if and
only if `s` is directed-reachable from `t` along `B`. -/
@[simp]
theorem directedReachable_reverseArcs_iff {B : Finset (Σ u v, Q u v)} {s t : V} :
    DirectedReachable (reverseArcs B) s t ↔ DirectedReachable B t s := by
  rw [directedReachable_iff_nonempty_restrictWalk, directedReachable_iff_nonempty_restrictWalk]
  exact reverseRestrictedWalkEquiv.symm.nonempty_congr

/-- Multigraph isomorphism between `underlyingMultigraph B` and
`underlyingMultigraph (reverseArcs B)`, acting as the identity on vertices and as `reverseArc` on
edges. -/
def underlyingMultigraphReverseIso (B : Finset (Σ u v, Q u v)) :
    Graph.Iso (underlyingMultigraph B) (underlyingMultigraph (reverseArcs B)) where
  vertexEquiv :=
    { toFun := fun ⟨x, _⟩ ↦ ⟨x, by simp⟩
      invFun := fun ⟨x, _⟩ ↦ ⟨x, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  edgeEquiv :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨reverseArc a, by
        rw [underlyingMultigraph_edgeSet] at ha ⊢
        simpa using ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨reverseArc a, by
        rw [underlyingMultigraph_edgeSet] at ha ⊢
        exact mem_reverseArcs.mp ha⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (reverseArc_reverseArc a)
      right_inv := fun ⟨⟨u, v, e⟩, _⟩ ↦ Subtype.ext rfl }
  map_isLink_iff := fun ⟨a, ha⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    simp only [underlyingMultigraph_isLink, Equiv.coe_fn_mk, mem_reverseArcs, reverseArc_reverseArc]
    rcases a with ⟨u, v, e⟩
    simp only [reverseArc_apply]
    tauto

/-- Reversing all arrows of `B` preserves the forest property of `underlyingMultigraph B`. -/
@[simp]
theorem isForest_underlyingMultigraph_reverseArcs_iff (B : Finset (Σ u v, Q u v)) :
    (underlyingMultigraph (reverseArcs B)).IsForest ↔ (underlyingMultigraph B).IsForest :=
  (underlyingMultigraphReverseIso B).isForest_iff

/-- Reversing all arrows of `B` preserves connectedness of `underlyingMultigraph B`. -/
@[simp]
theorem connected_underlyingMultigraph_reverseArcs_iff (B : Finset (Σ u v, Q u v)) :
    (underlyingMultigraph (reverseArcs B)).Connected ↔ (underlyingMultigraph B).Connected :=
  (underlyingMultigraphReverseIso B).connected_iff

/-- Reversing all arrows of `B` preserves the tree property of `underlyingMultigraph B`. -/
@[simp]
theorem isTree_underlyingMultigraph_reverseArcs_iff (B : Finset (Σ u v, Q u v)) :
    (underlyingMultigraph (reverseArcs B)).IsTree ↔ (underlyingMultigraph B).IsTree :=
  (underlyingMultigraphReverseIso B).isTree_iff.symm

/-- The underlying multigraph of any arborescence is a tree. -/
theorem isTree_underlyingMultigraph_of_isArborescence {B : Finset (Σ u v, Q u v)}
    (hB : IsArborescence B) : (underlyingMultigraph B).IsTree := by
  have h := (isArborescence_iff B).mp hB
  exact (Graph.isTree_def _).mpr ⟨h.2, h.1.isForest⟩

end ConverseArcs

/-! ### 2. In-Branchings, In-Arborescences, and Converse Equivalence -/

section InArborescenceDefs

variable {V : Type u} {Q : V → V → Type v}

/-- A finite arrow subset `B : Finset (Σ u v, Q u v)` is an *in-branching* if its underlying
undirected multigraph `underlyingMultigraph B` is a forest and every vertex has out-degree at most
`1` in `B` (any two arrows of `B` with the same source are equal). -/
def IsInBranching (B : Finset (Σ u v, Q u v)) : Prop :=
  (underlyingMultigraph B).IsForest ∧
    ∀ u : V, ∀ ⦃a b : Σ x y, Q x y⦄, a ∈ B → b ∈ B → a.1 = u → b.1 = u → a = b

/-- Definitional unfolding of `IsInBranching`. -/
theorem isInBranching_def (B : Finset (Σ u v, Q u v)) :
    IsInBranching B =
      ((underlyingMultigraph B).IsForest ∧
        ∀ u : V, ∀ ⦃a b : Σ x y, Q x y⦄, a ∈ B → b ∈ B → a.1 = u → b.1 = u → a = b) := rfl

@[grind =]
theorem isInBranching_iff (B : Finset (Σ u v, Q u v)) :
    IsInBranching B ↔
      (underlyingMultigraph B).IsForest ∧
        ∀ u : V, ∀ ⦃a b : Σ x y, Q x y⦄, a ∈ B → b ∈ B → a.1 = u → b.1 = u → a = b := Iff.rfl

/-- `reverseArcs B` is a branching in `ReverseHom Q` iff `B` is an in-branching in `Q`. -/
@[simp]
theorem isBranching_reverseArcs_iff (B : Finset (Σ u v, Q u v)) :
    IsBranching (reverseArcs B) ↔ IsInBranching B := by
  rw [isBranching_iff, isInBranching_iff, isForest_underlyingMultigraph_reverseArcs_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  constructor
  · intro h ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ ha hb hau hbu
    have heq := h (a := ⟨y₁, x₁, e₁⟩) (b := ⟨y₂, x₂, e₂⟩)
      (by simpa using ha) (by simpa using hb) hau hbu
    have := congrArg reverseArc heq
    simpa using this
  · intro h ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ ha hb hau hbu
    rw [mem_reverseArcs, reverseArc_apply] at ha hb
    have heq := h ha hb hau hbu
    have := congrArg reverseArc heq
    simpa using this

/-- `B` is an in-branching in `Q` iff `reverseArcs B` is a branching in `ReverseHom Q`. -/
theorem isInBranching_iff_reverseArcs (B : Finset (Σ u v, Q u v)) :
    IsInBranching B ↔ IsBranching (reverseArcs B) :=
  (isBranching_reverseArcs_iff B).symm

/-- The empty arrow subset is an in-branching. -/
@[simp]
theorem isInBranching_empty : IsInBranching (∅ : Finset (Σ u v, Q u v)) := by
  rw [isInBranching_iff_reverseArcs, reverseArcs_empty]
  exact isBranching_empty

/-- Every subset of an in-branching is an in-branching. -/
theorem IsInBranching.subset {B' B : Finset (Σ u v, Q u v)} (hB : IsInBranching B)
    (hsub : B' ⊆ B) : IsInBranching B' :=
  ((isBranching_reverseArcs_iff B').mp
    (((isBranching_reverseArcs_iff B).mpr hB).subset (reverseArcs_subset_iff.mpr hsub)))

/-- Every arrow in an in-branching has distinct endpoints (no self-loops). -/
theorem IsInBranching.ne_endpoints {B : Finset (Σ u v, Q u v)} (hB : IsInBranching B)
    {a : Σ u v, Q u v} (ha : a ∈ B) : a.1 ≠ a.2.1 := by
  have hbr : IsBranching (reverseArcs B) := (isBranching_reverseArcs_iff B).mpr hB
  have hne := hbr.ne_endpoints (a := reverseArc a) (by simpa using ha)
  rcases a with ⟨u, v, e⟩
  exact Ne.symm hne

/-- A finite arrow subset `B` is an in-branching if and only if its underlying multigraph is a
forest and every vertex has out-degree at most `1` in `B`. -/
theorem isInBranching_iff_outDegree_le_one [DecidableEq V] (B : Finset (Σ u v, Q u v)) :
    IsInBranching B ↔
      (underlyingMultigraph B).IsForest ∧ ∀ u : V, ArrowSubgraph.outDegree B u ≤ 1 := by
  rw [isInBranching_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def, Finset.card_le_one]
  simp only [Finset.mem_filter, and_imp]
  exact ⟨fun h a haB hau b hbB hbu ↦ h haB hbB hau hbu,
    fun h a b haB hbB hau hbu ↦ h a haB hau b hbB hbu⟩

/-- A finite arrow subset `B` is an *in-arborescence* if it is an in-branching whose underlying
multigraph is connected. -/
def IsInArborescence (B : Finset (Σ u v, Q u v)) : Prop :=
  IsInBranching B ∧ (underlyingMultigraph B).Connected

/-- Definitional unfolding of `IsInArborescence`. -/
theorem isInArborescence_def (B : Finset (Σ u v, Q u v)) :
    IsInArborescence B = (IsInBranching B ∧ (underlyingMultigraph B).Connected) := rfl

@[grind =]
theorem isInArborescence_iff (B : Finset (Σ u v, Q u v)) :
    IsInArborescence B ↔ IsInBranching B ∧ (underlyingMultigraph B).Connected := Iff.rfl

/-- `reverseArcs B` is an arborescence in `ReverseHom Q` iff `B` is an in-arborescence in `Q`. -/
@[simp]
theorem isArborescence_reverseArcs_iff (B : Finset (Σ u v, Q u v)) :
    IsArborescence (reverseArcs B) ↔ IsInArborescence B := by
  rw [isArborescence_iff, isInArborescence_iff, isBranching_reverseArcs_iff,
    connected_underlyingMultigraph_reverseArcs_iff]

/-- `B` is an in-arborescence in `Q` iff `reverseArcs B` is an arborescence in `ReverseHom Q`. -/
theorem isInArborescence_iff_reverseArcs (B : Finset (Σ u v, Q u v)) :
    IsInArborescence B ↔ IsArborescence (reverseArcs B) :=
  (isArborescence_reverseArcs_iff B).symm

/-- The underlying multigraph of any in-arborescence is a tree. -/
theorem IsInArborescence.isTree {B : Finset (Σ u v, Q u v)} (hB : IsInArborescence B) :
    (underlyingMultigraph B).IsTree :=
  (Graph.isTree_def _).mpr ⟨hB.2, hB.1.1⟩

/-- A finite arrow subset `B` is an *in-arborescence rooted at `r`* if it is an in-arborescence and
no arrow of `B` leaves `r`. -/
def IsRootedInArborescence (r : V) (B : Finset (Σ u v, Q u v)) : Prop :=
  IsInArborescence B ∧ ∀ a ∈ B, a.1 ≠ r

/-- Definitional unfolding of `IsRootedInArborescence`. -/
theorem isRootedInArborescence_def (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedInArborescence r B = (IsInArborescence B ∧ ∀ a ∈ B, a.1 ≠ r) := rfl

@[grind =]
theorem isRootedInArborescence_iff (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedInArborescence r B ↔ IsInArborescence B ∧ ∀ a ∈ B, a.1 ≠ r := Iff.rfl

/-- A finite arrow subset `B` is an in-arborescence rooted at `r` if and only if `B` is an
in-arborescence and `r` has out-degree `0` in `B`. -/
theorem isRootedInArborescence_iff_outDegree_eq_zero [DecidableEq V] (r : V)
    (B : Finset (Σ u v, Q u v)) :
    IsRootedInArborescence r B ↔ IsInArborescence B ∧ ArrowSubgraph.outDegree B r = 0 := by
  rw [isRootedInArborescence_iff, ← notMem_tailSet_iff_outDegree_eq_zero, mem_tailSet]
  refine and_congr_right fun _ ↦ ?_
  push Not; exact Iff.rfl

/-- `reverseArcs B` is an arborescence rooted at `r` in `ReverseHom Q` iff `B` is an
in-arborescence rooted at `r` in `Q`. -/
@[simp]
theorem isRootedArborescence_reverseArcs_iff (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r (reverseArcs B) ↔ IsRootedInArborescence r B := by
  rw [isRootedArborescence_iff, isRootedInArborescence_iff, isArborescence_reverseArcs_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h a ha
    have := h (reverseArc a) (by simpa using ha)
    rcases a with ⟨u, v, e⟩
    exact this
  · intro h a ha
    rw [mem_reverseArcs] at ha
    have := h (reverseArc a) ha
    rcases a with ⟨u, v, e⟩
    exact this

/-- `B` is an in-arborescence rooted at `r` in `Q` iff `reverseArcs B` is an arborescence rooted at
`r` in `ReverseHom Q`. -/
theorem isRootedInArborescence_iff_reverseArcs (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedInArborescence r B ↔ IsRootedArborescence r (reverseArcs B) :=
  (isRootedArborescence_reverseArcs_iff r B).symm

/-- In an in-arborescence `B` rooted at `r`, the root `r` is directed-reachable from every vertex
`v` along `B`. -/
theorem IsRootedInArborescence.reachable {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) (v : V) : DirectedReachable B v r := by
  rw [← directedReachable_reverseArcs_iff]
  exact ((isRootedArborescence_reverseArcs_iff r B).mpr hB).reachable v

/-- On a finite vertex type `V`, a finite arrow subset `B` is an in-arborescence rooted at `r` if
and only if `ArrowSubgraph.outDegree B r = 0`, every `v ≠ r` has `ArrowSubgraph.outDegree B v = 1`,
and `r` is directed-reachable from every vertex along `B`. -/
theorem isRootedInArborescence_iff_outDegree_and_reachable [Finite V] [DecidableEq V] (r : V)
    (B : Finset (Σ u v, Q u v)) :
    IsRootedInArborescence r B ↔
      ArrowSubgraph.outDegree B r = 0 ∧ (∀ v ≠ r, ArrowSubgraph.outDegree B v = 1) ∧
        ∀ v : V, DirectedReachable B v r := by
  rw [isRootedInArborescence_iff_reverseArcs, isRootedArborescence_iff_inDegree_and_reachable]
  simp only [inDegree_reverseArcs_eq_outDegree, directedReachable_reverseArcs_iff]

end InArborescenceDefs

/-! ### 3. Non-Vacuity and Hypothesis-Sharpness Witness -/

section Witness

private def inArbDualityWitnessHom : Fin 3 → Fin 3 → Type
  | 1, 0 => Fin 2
  | 0, 2 => Unit
  | 2, 1 => Unit
  | _, _ => Empty

/-- Concrete `[Nontrivial]` positive and negative witness on `Fin 3` with parallel arcs (`Fin 2`
from `1` to `0`): `T` is an in-arborescence rooted at `0`, `reverseArcs T` is an arborescence
rooted at `0`, `underlyingMultigraph T` is a tree, whereas parallel arcs `B_bad` fail
`IsInBranching` and `T_wrong` (having an arc leaving `0`) fails `IsRootedInArborescence 0`. -/
theorem exists_nontrivial_inArborescence_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (Q : V → V → Type) (F T B_bad T_wrong : Finset (Σ u v, Q u v)) (r : V),
      T ⊆ F ∧ B_bad ⊆ F ∧ T.card < F.card ∧
      IsRootedInArborescence r T ∧ IsRootedArborescence r (reverseArcs T) ∧
      (underlyingMultigraph T).IsTree ∧
      ¬ IsInBranching B_bad ∧ ¬ IsRootedInArborescence r T_wrong := by
  classical
  let a10 : Σ u v, inArbDualityWitnessHom u v := ⟨1, 0, (0 : Fin 2)⟩
  let a10' : Σ u v, inArbDualityWitnessHom u v := ⟨1, 0, (1 : Fin 2)⟩
  let a02 : Σ u v, inArbDualityWitnessHom u v := ⟨0, 2, ()⟩
  let a21 : Σ u v, inArbDualityWitnessHom u v := ⟨2, 1, ()⟩
  let F : Finset (Σ u v, inArbDualityWitnessHom u v) := {a10, a10', a02, a21}
  let T : Finset (Σ u v, inArbDualityWitnessHom u v) := {a10, a21}
  let B_bad : Finset (Σ u v, inArbDualityWitnessHom u v) := {a10, a10'}
  let T_wrong : Finset (Σ u v, inArbDualityWitnessHom u v) := {a10, a02}
  have hTF : T ⊆ F := fun x hx ↦ by
    simp only [T, F, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hbadF : B_bad ⊆ F := fun x hx ↦ by
    simp only [B_bad, F, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have ha10_ne_a10' : a10 ≠ a10' := fun h ↦ by
    have hval : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2)
    omega
  have ha10'_ne_21 : a10' ≠ a21 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
  have hcard_lt : T.card < F.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hTF, fun h ↦ by
      have hmem : a10' ∈ T := h ▸ by simp [F]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h1 ↦ ha10_ne_a10' h1.symm) ha10'_ne_21⟩)
  have hT_root : IsRootedInArborescence (0 : Fin 3) T := by
    rw [isRootedInArborescence_iff_outDegree_and_reachable]
    refine ⟨by simp [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def, T, a10, a21],
      fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · simp [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def, T,
          Finset.filter_insert, Finset.filter_singleton, a10, a21]
      · simp [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def, T,
          Finset.filter_insert, Finset.filter_singleton, a10, a21]
    · have h10 : DirectedReachable T (1 : Fin 3) 0 :=
        (ReachableWithout.refl _ (1 : Fin 3)).tail (0 : Fin 2) (by simp [T, a10])
      have h21 : DirectedReachable T (2 : Fin 3) 1 :=
        (ReachableWithout.refl _ (2 : Fin 3)).tail () (by simp [T, a21])
      fin_cases v; exacts [ReachableWithout.refl _ 0, h10, h21.trans h10]
  have hbad : ¬ IsInBranching B_bad := fun h ↦
    ha10_ne_a10' (h.2 1 (by simp [B_bad]) (by simp [B_bad]) rfl rfl)
  have hwrong : ¬ IsRootedInArborescence (0 : Fin 3) T_wrong := fun h ↦
    h.2 a02 (by simp [T_wrong]) rfl
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance, inArbDualityWitnessHom, F, T, B_bad,
    T_wrong, 0, hTF, hbadF, hcard_lt, hT_root,
    (isRootedArborescence_reverseArcs_iff 0 T).mpr hT_root, hT_root.1.isTree, hbad, hwrong⟩

end Witness

end Combinatorics.Network
