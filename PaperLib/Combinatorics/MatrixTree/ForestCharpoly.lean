/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Spanning k-Component Forests and Weighted Laplacian Characteristic Polynomial

Over an arbitrary commutative ring `R` and finite vertex type `V`, this module defines bundled
spanning `k`-component forests `SimpleGraph.SpanningForest G k`, their component-size product
`SimpleGraph.SpanningForest.componentSizeProd`, and proves the all-minors /
characteristic-polynomial expansion for `SimpleGraph.weightedLapMatrix G w`
(`charpoly_weightedLapMatrix_eq`, `coeff_charpoly_weightedLapMatrix`,
`coeff_one_charpoly_weightedLapMatrix`) by specializing Kirchhoff's rooted-forest Matrix-Tree
Theorem (`det_groundedLapMatrix_eq_sum_spanningTree`) over `R[X]` and constructing the explicit
bijection between cone-graph spanning trees with base forest `H` and choices of one root per
connected component of `H`.

## Main declarations

- `SimpleGraph.SpanningForest` (`instFintypeSpanningForest`, `spanningForestOneEquivSpanningTree`,
  `spanningForestOneEquivSpanningTree_apply`, `spanningForestOneEquivSpanningTree_symm_apply`,
  `spanningForest_zero_isEmpty`, `spanningForest_isEmpty_of_card_lt`)
- `SimpleGraph.SpanningForest.componentSizeProd` (`_def`, `_one`, `_card`)
- `SimpleGraph.extendByRoots` (`_def`, `_adj_none_none`, `_adj_none_some`, `_adj_some_none`,
  `_adj_some_some`, `extendByRoots_le_coneGraph`, `connected_extendByRoots`,
  `ncard_edgeSet_extendByRoots`, `isTree_extendByRoots`)
- `SimpleGraph.coneRootsEquivConnectedComponent`,
  `SimpleGraph.card_coneRoots_eq_card_connectedComponent`,
  `SimpleGraph.coneForestEquivChoiceRoots`
- `SimpleGraph.charpoly_weightedLapMatrix_eq`, `SimpleGraph.coeff_charpoly_weightedLapMatrix`,
  `SimpleGraph.coeff_one_charpoly_weightedLapMatrix`,
  `SimpleGraph.coeff_zero_charpoly_weightedLapMatrix`
- Concrete non-vacuity witnesses on `Fin 2` (`witness_charpoly_weightedLapMatrix_fin_two`) and
  `Fin 3` (`witness_charpoly_weightedLapMatrix_fin_three_path`)

## References

* Zhuang Xiong, *The nullity of the net Laplacian matrix of a signed graph*, arXiv:2310.12784
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix Polynomial

namespace SimpleGraph

/-! ### Spanning k-Component Forests and Component-Size Product -/

section SpanningForest

variable {V : Type*}

/-- A spanning `k`-component forest of `G : SimpleGraph V`: an acyclic spanning subgraph
`toSimpleGraph ≤ G` with exactly `k` connected components. -/
@[ext]
structure SpanningForest (G : SimpleGraph V) (k : ℕ) where
  /-- The underlying acyclic simple graph. -/
  toSimpleGraph : SimpleGraph V
  /-- Containment in `G`. -/
  le : toSimpleGraph ≤ G
  /-- The forest is acyclic. -/
  isAcyclic : toSimpleGraph.IsAcyclic
  /-- The number of connected components equals `k`. -/
  card_connectedComponent : Nat.card toSimpleGraph.ConnectedComponent = k

/-- The type of spanning `k`-component forests of `G` on a finite vertex type is finite. -/
noncomputable instance instFintypeSpanningForest [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype (G.SpanningForest k) := by
  classical
  have hfin : Finite (G.SpanningForest k) := Finite.of_injective
    (fun F : G.SpanningForest k ↦ F.toSimpleGraph.edgeSet)
    fun _ _ h ↦ SpanningForest.ext (edgeSet_injective h)
  exact Fintype.ofFinite (G.SpanningForest k)

/-- Canonical bijection between spanning `1`-component forests and spanning trees of `G`. -/
def spanningForestOneEquivSpanningTree (G : SimpleGraph V) [Nonempty V] :
    G.SpanningForest 1 ≃ G.SpanningTree where
  toFun F :=
    { toSimpleGraph := F.toSimpleGraph
      le := F.le
      isTree := (isTree_iff F.toSimpleGraph).mpr
        ⟨{ preconnected := (card_connectedComponent_eq_one_iff.mp
               F.card_connectedComponent).preconnected
           nonempty := ‹Nonempty V› },
          F.isAcyclic⟩ }
  invFun T :=
    { toSimpleGraph := T.toSimpleGraph
      le := T.le
      isAcyclic := T.isTree.isAcyclic
      card_connectedComponent := card_connectedComponent_eq_one_iff.mpr T.isTree.connected }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `spanningForestOneEquivSpanningTree` preserves `toSimpleGraph`. -/
@[simp] theorem spanningForestOneEquivSpanningTree_apply (G : SimpleGraph V) [Nonempty V]
    (F : G.SpanningForest 1) :
    (spanningForestOneEquivSpanningTree G F).toSimpleGraph = F.toSimpleGraph := rfl

/-- Evaluation of `(spanningForestOneEquivSpanningTree G).symm` preserves `toSimpleGraph`. -/
@[simp] theorem spanningForestOneEquivSpanningTree_symm_apply (G : SimpleGraph V) [Nonempty V]
    (T : G.SpanningTree) :
    ((spanningForestOneEquivSpanningTree G).symm T).toSimpleGraph = T.toSimpleGraph := rfl

namespace SpanningForest

/-- Product of the vertex cardinalities of the connected components of a spanning `k`-component
forest `F`. -/
noncomputable def componentSizeProd [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (F : G.SpanningForest k) : ℕ :=
  let _ : Fintype F.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  ∏ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard

/-- Definitional expansion of `SimpleGraph.SpanningForest.componentSizeProd` for any `Fintype`
instance on `F.toSimpleGraph.ConnectedComponent`. -/
theorem componentSizeProd_def [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (F : G.SpanningForest k) [Fintype F.toSimpleGraph.ConnectedComponent] :
    F.componentSizeProd = ∏ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard := by
  dsimp only [componentSizeProd]
  exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

/-- For a spanning `1`-component forest `F` on a nonempty finite vertex type, `F.componentSizeProd`
equals `Fintype.card V`. -/
theorem componentSizeProd_one [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (F : G.SpanningForest 1) : F.componentSizeProd = Fintype.card V := by
  let _ : Fintype F.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  have hconn : F.toSimpleGraph.Connected :=
    { preconnected := (card_connectedComponent_eq_one_iff.mp
        F.card_connectedComponent).preconnected
      nonempty := ‹Nonempty V› }
  have hsub : Subsingleton F.toSimpleGraph.ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have hne : Nonempty F.toSimpleGraph.ConnectedComponent :=
    nonempty_connectedComponent_iff.mpr ‹Nonempty V›
  let _ : Unique F.toSimpleGraph.ConnectedComponent :=
    ⟨{ default := hne.some }, fun _ ↦ Subsingleton.elim _ _⟩
  have hsum : ∑ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard = Fintype.card V := by
    rw [sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  calc F.componentSizeProd
      = ∏ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard := componentSizeProd_def F
    _ = (default : F.toSimpleGraph.ConnectedComponent).supp.ncard := Fintype.prod_unique _
    _ = ∑ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard :=
      (Fintype.sum_unique (fun c : F.toSimpleGraph.ConnectedComponent ↦ c.supp.ncard)).symm
    _ = Fintype.card V := hsum

/-- For a spanning `|V|`-component forest `F` on a finite vertex type, every component is a
singleton and `F.componentSizeProd = 1`. -/
theorem componentSizeProd_card [Fintype V] (G : SimpleGraph V)
    (F : G.SpanningForest (Fintype.card V)) : F.componentSizeProd = 1 := by
  let _ : Fintype F.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard =
      Fintype.card F.toSimpleGraph.ConnectedComponent := by
    rw [sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card (α := V),
      ← Nat.card_eq_fintype_card (α := F.toSimpleGraph.ConnectedComponent),
      F.card_connectedComponent]
  have hpos : ∀ c : F.toSimpleGraph.ConnectedComponent, 1 ≤ c.supp.ncard := fun c ↦
    (Set.ncard_pos (Set.toFinite c.supp)).mpr c.nonempty_supp
  have hdiff : ∑ c : F.toSimpleGraph.ConnectedComponent, (c.supp.ncard - 1) = 0 := by
    have hadd : (∑ c : F.toSimpleGraph.ConnectedComponent, (c.supp.ncard - 1)) +
        Fintype.card F.toSimpleGraph.ConnectedComponent =
        ∑ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard := by
      calc (∑ c : F.toSimpleGraph.ConnectedComponent, (c.supp.ncard - 1)) +
            Fintype.card F.toSimpleGraph.ConnectedComponent
          = (∑ c : F.toSimpleGraph.ConnectedComponent, (c.supp.ncard - 1)) +
              ∑ _c : F.toSimpleGraph.ConnectedComponent, 1 := by simp
        _ = ∑ c : F.toSimpleGraph.ConnectedComponent, ((c.supp.ncard - 1) + 1) := by
          rw [← Finset.sum_add_distrib]
        _ = ∑ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard :=
          Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hpos c)
    omega
  have hall : ∀ c : F.toSimpleGraph.ConnectedComponent, c.supp.ncard = 1 := fun c ↦ by
    have hc0 : c.supp.ncard - 1 = 0 :=
      Finset.sum_eq_zero_iff.mp hdiff c (Finset.mem_univ c)
    have hpc := hpos c
    omega
  rw [componentSizeProd_def]
  exact Finset.prod_eq_one fun c _ ↦ hall c

end SpanningForest

/-- No spanning `0`-component forest exists on a nonempty finite vertex type. -/
theorem spanningForest_zero_isEmpty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsEmpty (G.SpanningForest 0) := ⟨fun F ↦ by
  have hne : Nonempty F.toSimpleGraph.ConnectedComponent :=
    nonempty_connectedComponent_iff.mpr ‹Nonempty V›
  have hpos : 0 < Nat.card F.toSimpleGraph.ConnectedComponent := Nat.card_pos
  have hcard := F.card_connectedComponent
  omega⟩

/-- No spanning `k`-component forest exists when `Fintype.card V < k`. -/
theorem spanningForest_isEmpty_of_card_lt [Fintype V] {k : ℕ}
    (hk : Fintype.card V < k) (G : SimpleGraph V) : IsEmpty (G.SpanningForest k) := ⟨fun F ↦ by
  have hle : Nat.card F.toSimpleGraph.ConnectedComponent ≤ Nat.card V :=
    Nat.card_le_card_of_surjective _ Quot.mk_surjective
  have hcard := F.card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := V)] at hle
  omega⟩

end SpanningForest

/-! ### Component-Root Extension and Cone-Forest Bijection -/

section RootExtension

variable {V : Type*}

/-- Extend a base graph `H : SimpleGraph V` to `Option V` by joining `none` to the chosen root
`(r c).1` of each connected component `c` of `H`. -/
def extendByRoots (H : SimpleGraph V) (r : ∀ c : H.ConnectedComponent, c.supp) :
    SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, none => False
    | none, some y => (r (H.connectedComponentMk y)).val = y
    | some y, none => (r (H.connectedComponentMk y)).val = y
    | some a, some b => H.Adj a b
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u ↦ by cases u with | none => exact id | some a => exact H.loopless.irrefl a⟩

/-- Definitional expansion of `SimpleGraph.extendByRoots`. -/
theorem extendByRoots_def (H : SimpleGraph V) (r : ∀ c : H.ConnectedComponent, c.supp)
    (u v : Option V) :
    (extendByRoots H r).Adj u v = match u, v with
      | none, none => False
      | none, some y => (r (H.connectedComponentMk y)).val = y
      | some y, none => (r (H.connectedComponentMk y)).val = y
      | some a, some b => H.Adj a b := rfl

/-- The apex `none` is not self-adjacent in `extendByRoots H r`. -/
theorem extendByRoots_adj_none_none (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) : ¬(extendByRoots H r).Adj none none := id

/-- Adjacency between `none` and `some y` in `extendByRoots H r`. -/
@[simp, grind =]
theorem extendByRoots_adj_none_some (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) (y : V) :
    (extendByRoots H r).Adj none (some y) ↔ (r (H.connectedComponentMk y)).val = y := Iff.rfl

/-- Adjacency between `some y` and `none` in `extendByRoots H r`. -/
@[simp, grind =]
theorem extendByRoots_adj_some_none (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) (y : V) :
    (extendByRoots H r).Adj (some y) none ↔ (r (H.connectedComponentMk y)).val = y := Iff.rfl

/-- Adjacency between `some a` and `some b` in `extendByRoots H r` coincides with `H.Adj a b`. -/
@[simp, grind =]
theorem extendByRoots_adj_some_some (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) (a b : V) :
    (extendByRoots H r).Adj (some a) (some b) ↔ H.Adj a b := Iff.rfl

/-- If `H ≤ G`, then `extendByRoots H r ≤ coneGraph G`. -/
theorem extendByRoots_le_coneGraph {G H : SimpleGraph V} (hHG : H ≤ G)
    (r : ∀ c : H.ConnectedComponent, c.supp) : extendByRoots H r ≤ coneGraph G := by
  intro u v huv
  cases u <;> cases v
  · exact huv
  · exact coneGraph_adj_none_some G _
  · exact coneGraph_adj_some_none G _
  · exact (coneGraph_adj_some_some G _ _).mpr (hHG ((extendByRoots_adj_some_some H r _ _).mp huv))

/-- For any base graph `H` and component root choice `r`, `extendByRoots H r` is connected. -/
theorem connected_extendByRoots (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) : (extendByRoots H r).Connected := by
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨fun u v ↦ ?_⟩
  let fHom : H →g extendByRoots H r := ⟨Option.some, fun h ↦ h⟩
  have hto : ∀ w : Option V, (extendByRoots H r).Reachable none w := fun w ↦ by
    cases w with
    | none => exact Reachable.rfl
    | some y =>
      let c : H.ConnectedComponent := H.connectedComponentMk y
      let x : V := (r c).val
      have hxc : H.connectedComponentMk x = c := (c.mem_supp_iff x).mp (r c).property
      have hnx : (extendByRoots H r).Adj none (some x) :=
        (extendByRoots_adj_none_some H r x).mpr (by rw [hxc])
      have hxy : H.Reachable x y := ConnectedComponent.exact hxc
      exact hnx.reachable.trans (hxy.map fHom)
  exact (hto u).symm.trans (hto v)

private lemma map_some_ne_apex_pair (e : Sym2 V) (x : V) :
    Sym2.map Option.some e ≠ s(some x, (none : Option V)) := by
  induction e using Sym2.ind with | _ a b =>
    intro h
    simp at h

private lemma map_some_ne_none_pair (e : Sym2 V) (x : V) :
    Sym2.map Option.some e ≠ s((none : Option V), some x) := by
  rw [Sym2.eq_swap]; exact map_some_ne_apex_pair e x

/-- On a finite vertex type, `extendByRoots H r` has
`H.edgeSet.ncard + Nat.card H.ConnectedComponent` edges. -/
theorem ncard_edgeSet_extendByRoots [Finite V] (H : SimpleGraph V)
    (r : ∀ c : H.ConnectedComponent, c.supp) :
    (extendByRoots H r).edgeSet.ncard = H.edgeSet.ncard + Nat.card H.ConnectedComponent := by
  let K := extendByRoots H r
  let baseEdges : Set (Sym2 (Option V)) := Sym2.map Option.some '' H.edgeSet
  let apexEdges : Set (Sym2 (Option V)) :=
    (fun c : H.ConnectedComponent ↦ s(some (r c).val, (none : Option V))) '' Set.univ
  have hpart : K.edgeSet = baseEdges ∪ apexEdges := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_univ, true_and,
        baseEdges, apexEdges]
      cases u <;> cases v
      · simp only [K, extendByRoots_adj_none_none, false_iff, not_or, not_exists, not_and]
        refine ⟨fun e' _ heq ↦ ?_, fun c heq ↦ ?_⟩
        · induction e' using Sym2.ind with | _ a b => simp at heq
        · simp at heq
      · rename_i y
        simp only [K, extendByRoots_adj_none_some]
        constructor
        · intro hy
          exact Or.inr ⟨H.connectedComponentMk y, by rw [hy, Sym2.eq_swap]⟩
        · rintro (⟨e', _, heq⟩ | ⟨c, heq⟩)
          · exact absurd heq (map_some_ne_none_pair e' y)
          · have hy : (r c).val = y := by simpa using heq
            have hcmk : H.connectedComponentMk y = c := by
              rw [← hy]; exact (c.mem_supp_iff _).mp (r c).property
            rw [hcmk, hy]
      · rename_i x
        simp only [K, extendByRoots_adj_some_none]
        constructor
        · intro hx
          exact Or.inr ⟨H.connectedComponentMk x, by rw [hx]⟩
        · rintro (⟨e', _, heq⟩ | ⟨c, heq⟩)
          · exact absurd heq (map_some_ne_apex_pair e' x)
          · have hx : (r c).val = x := by simpa using heq
            have hcmk : H.connectedComponentMk x = c := by
              rw [← hx]; exact (c.mem_supp_iff _).mp (r c).property
            rw [hcmk, hx]
      · rename_i a b
        simp only [K, extendByRoots_adj_some_some]
        constructor
        · intro hab
          exact Or.inl ⟨s(a, b), hab, rfl⟩
        · rintro (⟨e', he', heq⟩ | ⟨c, heq⟩)
          · induction e' using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · simp at heq
  have hdisj : Disjoint baseEdges apexEdges := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', _, rfl⟩ ⟨c, _, heq⟩
    exact map_some_ne_apex_pair e' (r c).val heq.symm
  have hbase : baseEdges.ncard = H.edgeSet.ncard :=
    Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective (Option.some_injective V))
  have hinj : Function.Injective
      (fun c : H.ConnectedComponent ↦ s(some (r c).val, (none : Option V))) :=
    fun c₁ c₂ heq ↦ by
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ConnectedComponent.eq_of_common_vertex (r c₁).property (Option.some.inj h1 ▸
          (r c₂).property)
      · exact absurd h1 (Option.some_ne_none _)
  have hapex : apexEdges.ncard = Nat.card H.ConnectedComponent := by
    rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ]
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hbase, hapex]

/-- When `H` is acyclic on a finite vertex type, `extendByRoots H r` is a tree on `Option V`. -/
theorem isTree_extendByRoots [Finite V] {H : SimpleGraph V} (hH : H.IsAcyclic)
    (r : ∀ c : H.ConnectedComponent, c.supp) : (extendByRoots H r).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_extendByRoots H r, ?_⟩
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_coe_set_eq, ncard_edgeSet_extendByRoots,
    hH.ncard_edgeSet_add_card_connectedComponent, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

/-- Bijection between the root finset `coneRoots T` and the connected components of `coneForest T`
for any spanning tree `T` of `coneGraph G`. -/
noncomputable def coneRootsEquivConnectedComponent [Fintype V] {G : SimpleGraph V}
    (T : (coneGraph G).SpanningTree) :
    coneRoots T ≃ (coneForest T).ConnectedComponent where
  toFun r := (coneForest T).connectedComponentMk r.val
  invFun := ConnectedComponent.lift (fun x ↦ ⟨coneRoot T x, coneRoot_mem_coneRoots T x⟩)
    fun x y p _ ↦ Subtype.ext ((isForestConnected_iff_same_coneRoot T x y).mp p.reachable)
  left_inv r := Subtype.ext (coneRoot_eq_self_of_mem ((mem_coneRoots T r.val).mp r.property))
  right_inv c := ConnectedComponent.ind (fun x ↦
    ConnectedComponent.eq.mpr (reachable_coneRoot T x).symm) c

/-- The number of roots `(coneRoots T).card` equals
`Nat.card (coneForest T).ConnectedComponent`. -/
theorem card_coneRoots_eq_card_connectedComponent [Fintype V] {G : SimpleGraph V}
    (T : (coneGraph G).SpanningTree) :
    (coneRoots T).card = Nat.card (coneForest T).ConnectedComponent := by
  rw [← Fintype.card_coe (coneRoots T), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (coneRootsEquivConnectedComponent T)

/-- For any acyclic subgraph `H ≤ G` on a finite vertex type `V`, spanning trees of `coneGraph G`
with base forest `H` are in canonical bijection with component-wise root choices in `H`. -/
noncomputable def coneForestEquivChoiceRoots [Finite V] {G H : SimpleGraph V}
    (hHG : H ≤ G) (hH : H.IsAcyclic) :
    {T : (coneGraph G).SpanningTree // coneForest T = H} ≃
      (∀ c : H.ConnectedComponent, c.supp) where
  toFun T c := ⟨coneRoot T.val c.out, by
    have hreach : (coneForest T.val).Reachable c.out (coneRoot T.val c.out) :=
      reachable_coneRoot T.val c.out
    rw [T.property] at hreach
    have hmk : H.connectedComponentMk c.out = c := (c.mem_supp_iff c.out).mp c.out_eq
    exact (c.mem_supp_iff _).mpr ((ConnectedComponent.sound hreach).symm.trans hmk)⟩
  invFun r :=
    ⟨{ toSimpleGraph := extendByRoots H r
       le := extendByRoots_le_coneGraph hHG r
       isTree := isTree_extendByRoots hH r }, by ext a b; rfl⟩
  left_inv T := by
    apply Subtype.ext
    apply SpanningTree.ext
    ext u v
    cases u <;> cases v
    · exact iff_of_false id (T.val.toSimpleGraph.loopless.irrefl none)
    · rename_i y
      have hreach : (coneForest T.val).Reachable y (H.connectedComponentMk y).out := by
        rw [T.property]
        exact (H.connectedComponentMk y).reachable_of_mem_supp rfl
          (H.connectedComponentMk y).out_eq
      have hroot : coneRoot T.val (H.connectedComponentMk y).out = coneRoot T.val y :=
        ((isForestConnected_iff_same_coneRoot T.val y _).mp hreach).symm
      change coneRoot T.val (H.connectedComponentMk y).out = y ↔
          T.val.toSimpleGraph.Adj none (some y)
      rw [hroot, T.val.toSimpleGraph.adj_comm, ← mem_coneRootSet]
      exact ⟨fun h ↦ h ▸ coneRoot_mem_coneRootSet T.val y, coneRoot_eq_self_of_mem⟩
    · rename_i y
      have hreach : (coneForest T.val).Reachable y (H.connectedComponentMk y).out := by
        rw [T.property]
        exact (H.connectedComponentMk y).reachable_of_mem_supp rfl
          (H.connectedComponentMk y).out_eq
      have hroot : coneRoot T.val (H.connectedComponentMk y).out = coneRoot T.val y :=
        ((isForestConnected_iff_same_coneRoot T.val y _).mp hreach).symm
      change coneRoot T.val (H.connectedComponentMk y).out = y ↔
          T.val.toSimpleGraph.Adj (some y) none
      rw [hroot, ← mem_coneRootSet]
      exact ⟨fun h ↦ h ▸ coneRoot_mem_coneRootSet T.val y, coneRoot_eq_self_of_mem⟩
    · rename_i a b
      rw [extendByRoots_adj_some_some]
      conv_lhs => rw [← T.property]
      exact (coneForest_adj T.val a b).symm
  right_inv r := by
    funext c
    apply Subtype.ext
    let T : (coneGraph G).SpanningTree :=
      { toSimpleGraph := extendByRoots H r
        le := extendByRoots_le_coneGraph hHG r
        isTree := isTree_extendByRoots hH r }
    change coneRoot T c.out = (r c).val
    rw [coneRoot_eq_iff T]
    refine ⟨?_, ?_⟩
    · rw [mem_coneRootSet]
      change (r (H.connectedComponentMk (r c).val)).val = (r c).val
      rw [(c.mem_supp_iff (r c).val).mp (r c).property]
    · have hF : coneForest T = H := by ext a b; rfl
      rw [hF]
      exact c.reachable_of_mem_supp c.out_eq (r c).property

end RootExtension

/-! ### Characteristic Polynomial of `weightedLapMatrix` -/

section Charpoly

private lemma neg_one_pow_mul_neg_one_pow_sub {S : Type*} [CommRing S] {n c : ℕ} (hcn : c ≤ n) :
    (-1 : S) ^ n * (-1 : S) ^ c = (-1 : S) ^ (n - c) := by
  calc (-1 : S) ^ n * (-1 : S) ^ c
      = (-1 : S) ^ ((n - c) + c) * (-1 : S) ^ c := by rw [Nat.sub_add_cancel hcn]
    _ = (-1 : S) ^ (n - c) * ((-1 : S) ^ c * (-1 : S) ^ c) := by rw [pow_add, mul_assoc]
    _ = (-1 : S) ^ (n - c) * ((-1 : S) * (-1 : S)) ^ c := by rw [mul_pow]
    _ = (-1 : S) ^ (n - c) := by simp

private lemma card_fiber_coneForest_eq_componentSizeProd {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (F : G.SpanningForest k) :
    Nat.card {T : (coneGraph G).SpanningTree // coneForest T = F.toSimpleGraph} =
      F.componentSizeProd := by
  classical
  let _ : Fintype F.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_congr (coneForestEquivChoiceRoots F.le F.isAcyclic), Nat.card_eq_fintype_card,
    Fintype.card_pi, F.componentSizeProd_def]
  exact Finset.prod_congr rfl fun c _ ↦ by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma sum_coneTree_filter_card_eq_sum_spanningForest {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) (w : V → V → R) (k : ℕ) :
    (∑ T ∈ Finset.univ.filter (fun T : (coneGraph G).SpanningTree ↦ (coneRoots T).card = k),
        ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) =
      ∑ F : G.SpanningForest k,
        (F.componentSizeProd : R) *
          ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := by
  classical
  let TreeK := {T : (coneGraph G).SpanningTree // (coneRoots T).card = k}
  let toForest : TreeK → G.SpanningForest k := fun T ↦
    { toSimpleGraph := coneForest T.val
      le := coneForest_le T.val
      isAcyclic := isAcyclic_coneForest T.val
      card_connectedComponent :=
          (card_coneRoots_eq_card_connectedComponent T.val).symm.trans T.property }
  have hsub :
      (∑ T ∈ Finset.univ.filter (fun T : (coneGraph G).SpanningTree ↦ (coneRoots T).card = k),
          ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) =
        ∑ T : TreeK, ∏ e ∈ (coneForest T.val).edgeFinsetClassical, sym2Weight w e := by
    symm
    refine Finset.sum_bij (fun T _ ↦ T.val)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun T hT ↦ ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, ← Finset.sum_fiberwise (Finset.univ : Finset TreeK) toForest]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hterm : ∀ T ∈ Finset.univ.filter (fun T : TreeK ↦ toForest T = F),
      ∏ e ∈ (coneForest T.val).edgeFinsetClassical, sym2Weight w e =
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := fun T hT ↦ by
    have hEq : coneForest T.val = F.toSimpleGraph :=
      congrArg SpanningForest.toSimpleGraph (Finset.mem_filter.mp hT).2
    rw [hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib : (Finset.univ.filter (fun T : TreeK ↦ toForest T = F)).card =
      Nat.card {T : (coneGraph G).SpanningTree // coneForest T = F.toSimpleGraph} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun T ↦ ⟨T.val.val, congrArg SpanningForest.toSimpleGraph T.property⟩
        invFun := fun T ↦
          ⟨⟨T.val, by rw [card_coneRoots_eq_card_connectedComponent, T.property,
              F.card_connectedComponent]⟩,
            SpanningForest.ext T.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfib, card_fiber_coneForest_eq_componentSizeProd F]

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

private lemma charmatrix_weightedLapMatrix_eq_neg_groundedLapMatrix
    (G : SimpleGraph V) (w : V → V → R) :
    (weightedLapMatrix G w).charmatrix =
      -groundedLapMatrix G (fun u v ↦ Polynomial.C (w u v)) (fun _ ↦ -Polynomial.X) := by
  classical
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Matrix.neg_apply, groundedLapMatrix_apply_same,
      weightedLapMatrix_apply_same, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    refine congrArg ((Polynomial.X : R[X]) - ·) ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.neg_apply, groundedLapMatrix_apply_of_ne,
      weightedLapMatrix_apply_of_ne G _ hij, weightedLapMatrix_apply_of_ne G _ hij]
    · by_cases hadj : G.Adj i j <;> simp [hadj]
    · exact hij

/-- **All-Minors / Forest Expansion of Laplacian Characteristic Polynomial**: over any commutative
ring `R`, `(weightedLapMatrix G w).charpoly` is a signed generating function over spanning
`k`-component forests `F` weighted by `F.componentSizeProd` times the product of edge weights. -/
theorem charpoly_weightedLapMatrix_eq (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) :
    (weightedLapMatrix G w).charpoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        ((-1 : R[X]) ^ (Fintype.card V - k) *
          Polynomial.C (∑ F : G.SpanningForest k,
            (F.componentSizeProd : R) *
              ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e)) *
          Polynomial.X ^ k := by
  classical
  have hwC : ∀ i j, Polynomial.C (w i j) = Polynomial.C (w j i) := fun i j ↦
    congrArg Polynomial.C (hw i j)
  rw [Matrix.charpoly, charmatrix_weightedLapMatrix_eq_neg_groundedLapMatrix, Matrix.det_neg,
    det_groundedLapMatrix_eq_sum_spanningTree G hwC (fun _ ↦ -Polynomial.X), Finset.mul_sum]
  have hmaps : ∀ T ∈ (Finset.univ : Finset (coneGraph G).SpanningTree),
      (coneRoots T).card ∈ Finset.range (Fintype.card V + 1) := fun T _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have htree : ∀ T ∈ Finset.univ.filter (fun T : (coneGraph G).SpanningTree ↦
      (coneRoots T).card = k),
      (-1 : R[X]) ^ Fintype.card V *
        ((∏ e ∈ (coneForest T).edgeFinsetClassical,
            sym2Weight (fun u v ↦ Polynomial.C (w u v)) e) *
          ∏ i ∈ coneRoots T, (-Polynomial.X : R[X])) =
        ((-1 : R[X]) ^ (Fintype.card V - k) *
          Polynomial.C (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e)) *
          Polynomial.X ^ k := fun T hT ↦ by
    have hcard : (coneRoots T).card = k := (Finset.mem_filter.mp hT).2
    have hprod_w : (∏ e ∈ (coneForest T).edgeFinsetClassical,
        sym2Weight (fun u v ↦ Polynomial.C (w u v)) e) =
        Polynomial.C (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [sym2Weight_def, sym2Weight_def]
    have hprod_x : (∏ i ∈ coneRoots T, (-Polynomial.X : R[X])) =
        (-1 : R[X]) ^ k * Polynomial.X ^ k := by
      rw [Finset.prod_const, hcard, show (-Polynomial.X : R[X]) = (-1 : R[X]) * Polynomial.X by
        ring, mul_pow]
    rw [hprod_w, hprod_x]
    calc (-1 : R[X]) ^ Fintype.card V *
          (Polynomial.C (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) *
            ((-1 : R[X]) ^ k * Polynomial.X ^ k))
        = ((-1 : R[X]) ^ Fintype.card V * (-1 : R[X]) ^ k) *
            Polynomial.C (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) *
            Polynomial.X ^ k := by ring
      _ = ((-1 : R[X]) ^ (Fintype.card V - k) *
            Polynomial.C (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e)) *
            Polynomial.X ^ k := by rw [neg_one_pow_mul_neg_one_pow_sub hk_le]
  rw [Finset.sum_congr rfl htree, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    sum_coneTree_filter_card_eq_sum_spanningForest G w k]

/-- The `k`-th coefficient of `(weightedLapMatrix G w).charpoly` equals `(-1)^(|V| - k)` times
the sum over spanning `k`-component forests `F` of `F.componentSizeProd` times the edge-weight
product. -/
theorem coeff_charpoly_weightedLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (k : ℕ) :
    (weightedLapMatrix G w).charpoly.coeff k =
      (-1 : R) ^ (Fintype.card V - k) *
        ∑ F : G.SpanningForest k,
          (F.componentSizeProd : R) *
            ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := by
  rw [charpoly_weightedLapMatrix_eq G hw, Polynomial.finsetSum_coeff]
  have hcoeff : ∀ j ∈ Finset.range (Fintype.card V + 1),
      (((-1 : R[X]) ^ (Fintype.card V - j) *
        Polynomial.C (∑ F : G.SpanningForest j,
          (F.componentSizeProd : R) *
            ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e)) *
        Polynomial.X ^ j).coeff k =
      if j = k then
        (-1 : R) ^ (Fintype.card V - j) *
          ∑ F : G.SpanningForest j,
            (F.componentSizeProd : R) *
              ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e
      else 0 := fun j _ ↦ by
    rw [show (-1 : R[X]) ^ (Fintype.card V - j) = Polynomial.C ((-1 : R) ^ (Fintype.card V - j)) by
        simp, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hcoeff]
  by_cases hk : k ∈ Finset.range (Fintype.card V + 1)
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun hjk ↦ absurd hjk hj)
      (fun h ↦ absurd hk h), ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  · have hlt : Fintype.card V < k := by rw [Finset.mem_range] at hk; omega
    have hempty : IsEmpty (G.SpanningForest k) := spanningForest_isEmpty_of_card_lt hlt G
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun heq ↦ hk (heq ▸ hj)],
      Fintype.sum_empty, mul_zero]

/-- On a nonempty finite vertex type, the constant term of `(weightedLapMatrix G w).charpoly` is
`0`. -/
theorem coeff_zero_charpoly_weightedLapMatrix [Nonempty V] (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) : (weightedLapMatrix G w).charpoly.coeff 0 = 0 := by
  rw [coeff_charpoly_weightedLapMatrix G hw 0]
  have hempty : IsEmpty (G.SpanningForest 0) := spanningForest_zero_isEmpty G
  simp

/-- On a nonempty finite vertex type, the linear coefficient (`coeff 1`) of
`(weightedLapMatrix G w).charpoly` equals `(-1)^(|V| - 1) * |V|` times the spanning-tree
generating function of `G`. -/
theorem coeff_one_charpoly_weightedLapMatrix [Nonempty V] (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) :
    (weightedLapMatrix G w).charpoly.coeff 1 =
      (-1 : R) ^ (Fintype.card V - 1) * (Fintype.card V : R) *
        ∑ T : G.SpanningTree, ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := by
  rw [coeff_charpoly_weightedLapMatrix G hw 1]
  have hsum : (∑ F : G.SpanningForest 1,
      (F.componentSizeProd : R) *
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) =
      (Fintype.card V : R) *
        ∑ T : G.SpanningTree, ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (spanningForestOneEquivSpanningTree G) _ _ fun F ↦ ?_
    rw [SpanningForest.componentSizeProd_one F, spanningForestOneEquivSpanningTree_apply]
  rw [hsum, mul_assoc]

end Charpoly

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` complete-graph (`⊤`) witness over any commutative ring `R` with arbitrary
symmetric weights `w`: verifies `coeff 0`, `coeff 1`, `coeff 2`, and agreement with the
forest-component expansion. -/
theorem witness_charpoly_weightedLapMatrix_fin_two {R : Type*} [CommRing R]
    (w : Fin 2 → Fin 2 → R) (hw : ∀ i j, w i j = w j i) :
    let L := weightedLapMatrix (⊤ : SimpleGraph (Fin 2)) w
    L.charpoly.coeff 0 = 0 ∧
    L.charpoly.coeff 1 = -(2 * w 0 1) ∧
    L.charpoly.coeff 2 = 1 ∧
    (∑ T : (⊤ : SimpleGraph (Fin 2)).SpanningTree,
      ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = w 0 1 := by
  intro L
  have hL : ∀ i j : Fin 2, L i j = if i = j then w 0 1 else -w 0 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [L, weightedLapMatrix_def, Fin.sum_univ_two, hw 1 0]
  have hchar : L.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * w 0 1) * Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, hL, ↓reduceIte, map_neg]
    have hC2 : Polynomial.C (2 * w 0 1) = 2 * Polynomial.C (w 0 1) := by
      simp only [map_mul, map_ofNat]
    rw [hC2]
    ring
  have hc0 : L.charpoly.coeff 0 = 0 := coeff_zero_charpoly_weightedLapMatrix _ hw
  have hc1 : L.charpoly.coeff 1 = -(2 * w 0 1) := by
    rw [hchar, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    simp
  have hc2 : L.charpoly.coeff 2 = 1 := by
    rw [hchar, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    simp
  let T₀ : (⊤ : SimpleGraph (Fin 2)).SpanningTree := ⟨⊤, le_rfl, isTree_top_fin_two⟩
  have hT_uniq : ∀ T : (⊤ : SimpleGraph (Fin 2)).SpanningTree, T = T₀ := fun T ↦ by
    apply SpanningTree.ext
    ext u v
    have hsub : T.toSimpleGraph ≤ ⊤ := T.le
    have h01 : T.toSimpleGraph.Adj 0 1 := by
      obtain ⟨p, _⟩ := T.isTree.existsUnique_path 0 1
      have hp : ¬p.Nil := p.not_nil_of_ne (by decide)
      have hne : (0 : Fin 2) ≠ p.snd := (p.adj_snd hp).ne
      have hs : p.snd = 1 := Fin.ext (by
        have hlt := p.snd.isLt
        have hnz : p.snd.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0.symm)
        omega)
      rw [← hs]
      exact p.adj_snd hp
    fin_cases u <;> fin_cases v
    · simp [T₀]
    · exact ⟨fun h ↦ hsub h, fun _ ↦ h01⟩
    · exact ⟨fun h ↦ hsub h, fun _ ↦ h01.symm⟩
    · simp [T₀]
  have hsum : (∑ T : (⊤ : SimpleGraph (Fin 2)).SpanningTree,
      ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = w 0 1 := by
    rw [Finset.sum_eq_single T₀
      (fun T _ hne ↦ absurd (hT_uniq T) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hedge : T₀.toSimpleGraph.edgeFinsetClassical = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinsetClassical, Finset.mem_singleton]
        change (⊤ : SimpleGraph (Fin 2)).Adj a b ↔ s(a, b) = s(0, 1)
        fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
    rw [hedge, Finset.prod_singleton, sym2Weight_mk_of_symm hw]
  exact ⟨hc0, hc1, hc2, hsum⟩

/-- Concrete `Fin 3` path-graph (`pathGraph 3`, `0 — 1 — 2`) witness over any commutative ring `R`
with edge weights `a, b : R`: verifies `coeff 1 = 3 * (a * b)`, `coeff 2 = -(2 * (a + b))`, the
spanning-tree sum `a * b`, and the `2`-component spanning-forest sum `2 * (a + b)`. -/
theorem witness_charpoly_weightedLapMatrix_fin_three_path {R : Type*} [CommRing R] (a b : R) :
    let w : Fin 3 → Fin 3 → R := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b else 0
    let L := weightedLapMatrix (pathGraph 3) w
    L.charpoly.coeff 1 = 3 * (a * b) ∧
    L.charpoly.coeff 2 = -(2 * (a + b)) ∧
    (∑ T : (pathGraph 3).SpanningTree,
      ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = a * b ∧
    (∑ F : (pathGraph 3).SpanningForest 2,
      (F.componentSizeProd : R) *
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = 2 * (a + b) := by
  intro w L
  have hw : ∀ i j, w i j = w j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [w]
  have hL : ∀ i j : Fin 3, L i j =
      if i = 0 ∧ j = 0 then a else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -a
      else if i = 1 ∧ j = 1 then a + b
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -b
      else if i = 2 ∧ j = 2 then b else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [L, weightedLapMatrix_def, pathGraph_adj, w, Fin.sum_univ_three, add_comm]
  have hchar : L.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (2 * (a + b)) * Polynomial.X ^ 2 +
        Polynomial.C (3 * (a * b)) * Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, hL, ite_true, ite_false, and_self, and_true,
      and_false, or_self, or_false, or_true, map_add, map_neg, map_zero, neg_zero,
      sub_zero, mul_zero, zero_mul, add_zero]
    have h2 : Polynomial.C (2 * (a + b)) = 2 * (Polynomial.C a + Polynomial.C b) := by
      simp only [map_mul, map_add, map_ofNat]
    have h3 : Polynomial.C (3 * (a * b)) = 3 * (Polynomial.C a * Polynomial.C b) := by
      simp only [map_mul, map_ofNat]
    rw [h2, h3]
    ring
  have hc1 : L.charpoly.coeff 1 = 3 * (a * b) := by
    rw [hchar, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    simp
  have hc2 : L.charpoly.coeff 2 = -(2 * (a + b)) := by
    rw [hchar, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    simp
  let T₀ : (pathGraph 3).SpanningTree := ⟨pathGraph 3, le_rfl, isTree_pathGraph_add_one 2⟩
  have hT_uniq : ∀ T : (pathGraph 3).SpanningTree, T = T₀ := fun T ↦ by
    classical
    apply SpanningTree.ext
    have hsub : T.toSimpleGraph.edgeFinset ⊆ (pathGraph 3).edgeFinset :=
      edgeFinset_subset_edgeFinset.mpr T.le
    have hcard : (pathGraph 3).edgeFinset.card ≤ T.toSimpleGraph.edgeFinset.card := by
      have h1 : T.toSimpleGraph.edgeFinset.card + 1 = 3 := by
        simpa using T.isTree.card_edgeFinset
      have h2 : (pathGraph 3).edgeFinset.card + 1 = 3 := by
        simpa using (isTree_pathGraph_add_one 2).card_edgeFinset
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    exact edgeSet_injective (by
      simpa [← coe_edgeFinset] using
        congrArg (fun s : Finset (Sym2 (Fin 3)) ↦ (s : Set (Sym2 (Fin 3)))) heq)
  have hsum1 : (∑ T : (pathGraph 3).SpanningTree,
      ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = a * b := by
    rw [Finset.sum_eq_single T₀
      (fun T _ hne ↦ absurd (hT_uniq T) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hedge : T₀.toSimpleGraph.edgeFinsetClassical = {s(0, 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | _ i j =>
        rw [mem_edgeFinsetClassical, Finset.mem_insert, Finset.mem_singleton]
        change (pathGraph 3).Adj i j ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2)
        fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, Sym2.eq_swap]
    rw [hedge, Finset.prod_pair (by decide), sym2Weight_mk_of_symm hw, sym2Weight_mk_of_symm hw]
    simp [w]
  let G₀₁ : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1)}
  let G₁₂ : SimpleGraph (Fin 3) := fromEdgeSet {s(1, 2)}
  have hle01 : G₀₁ ≤ pathGraph 3 := fun u v huv ↦ by
    have hs : s(u, v) = s(0, 1) := huv.1
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]
  have hle12 : G₁₂ ≤ pathGraph 3 := fun u v huv ↦ by
    have hs : s(u, v) = s(1, 2) := huv.1
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]
  let hcc01 : G₀₁.ConnectedComponent ≃ Fin 2 :=
    { toFun := ConnectedComponent.lift (fun i ↦ if i = 2 then 1 else 0) fun u v p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          have hs : s(x, y) = s(0, 1) := hxy.1
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using ih
      invFun := fun b ↦ if b = 0 then G₀₁.connectedComponentMk 0 else G₀₁.connectedComponentMk 2
      left_inv := ConnectedComponent.ind fun i ↦ by
        fin_cases i
        · rfl
        · exact ConnectedComponent.sound (Adj.reachable ⟨rfl, by decide⟩)
        · rfl
      right_inv := fun b ↦ by fin_cases b <;> rfl }
  let hcc12 : G₁₂.ConnectedComponent ≃ Fin 2 :=
    { toFun := ConnectedComponent.lift (fun i ↦ if i = 0 then 0 else 1) fun u v p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          have hs : s(x, y) = s(1, 2) := hxy.1
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using ih
      invFun := fun b ↦ if b = 0 then G₁₂.connectedComponentMk 0 else G₁₂.connectedComponentMk 1
      left_inv := ConnectedComponent.ind fun i ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact ConnectedComponent.sound (Adj.reachable ⟨rfl, by decide⟩)
      right_inv := fun b ↦ by fin_cases b <;> rfl }
  let F₀₁ : (pathGraph 3).SpanningForest 2 :=
    { toSimpleGraph := G₀₁
      le := hle01
      isAcyclic := (isAcyclic_pathGraph 3).anti hle01
      card_connectedComponent := by rw [Nat.card_congr hcc01, Nat.card_fin] }
  let F₁₂ : (pathGraph 3).SpanningForest 2 :=
    { toSimpleGraph := G₁₂
      le := hle12
      isAcyclic := (isAcyclic_pathGraph 3).anti hle12
      card_connectedComponent := by rw [Nat.card_congr hcc12, Nat.card_fin] }
  have hF_cases : ∀ F : (pathGraph 3).SpanningForest 2, F = F₀₁ ∨ F = F₁₂ := fun F ↦ by
    classical
    have hnc := F.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    rw [F.card_connectedComponent, Nat.card_eq_fintype_card, Fintype.card_fin] at hnc
    have hcard : F.toSimpleGraph.edgeFinsetClassical.card = 1 := by
      rw [← Set.ncard_coe_finset, coe_edgeFinsetClassical]
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    have heG : e ∈ (pathGraph 3).edgeSet := edgeSet_mono F.le
      ((mem_edgeFinsetClassical _ _).mp (he ▸ Finset.mem_singleton_self e))
    have hset : F.toSimpleGraph.edgeSet = {e} := by
      rw [← coe_edgeFinsetClassical, he, Finset.coe_singleton]
    induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, pathGraph_adj] at heG
      have hpair : s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) := by
        fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
      rcases hpair with hp | hp
      · left
        apply SpanningForest.ext
        rw [← fromEdgeSet_edgeSet F.toSimpleGraph, hset, hp]
      · right
        apply SpanningForest.ext
        rw [← fromEdgeSet_edgeSet F.toSimpleGraph, hset, hp]
  have hFne : F₀₁ ≠ F₁₂ := fun h ↦ by
    have hadj : G₀₁.Adj 0 1 := ⟨rfl, by decide⟩
    have hadj' : G₁₂.Adj 0 1 := congrArg (fun F : (pathGraph 3).SpanningForest 2 ↦
      F.toSimpleGraph.Adj 0 1) h ▸ hadj
    have hs : s((0 : Fin 3), 1) = s(1, 2) := hadj'.1
    revert hs; decide
  have hprod01 : F₀₁.componentSizeProd = 2 := by
    classical
    let _ : Fintype G₀₁.ConnectedComponent := Fintype.ofFinite _
    rw [F₀₁.componentSizeProd_def, ← Fintype.prod_equiv hcc01.symm
      (fun b ↦ (hcc01.symm b).supp.ncard) _ (fun _ ↦ rfl), Fin.prod_univ_two]
    have hs0 : (hcc01.symm 0).supp = {0, 1} := by
      ext x
      rw [ConnectedComponent.mem_supp_iff, Equiv.eq_symm_apply]
      change (if x = 2 then (1 : Fin 2) else 0) = 0 ↔ x ∈ ({0, 1} : Set (Fin 3))
      fin_cases x <;> simp
    have hs1 : (hcc01.symm 1).supp = {2} := by
      ext x
      rw [ConnectedComponent.mem_supp_iff, Equiv.eq_symm_apply]
      change (if x = 2 then (1 : Fin 2) else 0) = 1 ↔ x ∈ ({2} : Set (Fin 3))
      fin_cases x <;> simp
    rw [hs0, hs1, Set.ncard_pair (by decide), Set.ncard_singleton]
    rfl
  have hprod12 : F₁₂.componentSizeProd = 2 := by
    classical
    let _ : Fintype G₁₂.ConnectedComponent := Fintype.ofFinite _
    rw [F₁₂.componentSizeProd_def, ← Fintype.prod_equiv hcc12.symm
      (fun b ↦ (hcc12.symm b).supp.ncard) _ (fun _ ↦ rfl), Fin.prod_univ_two]
    have hs0 : (hcc12.symm 0).supp = {0} := by
      ext x
      rw [ConnectedComponent.mem_supp_iff, Equiv.eq_symm_apply]
      change (if x = 0 then (0 : Fin 2) else 1) = 0 ↔ x ∈ ({0} : Set (Fin 3))
      fin_cases x <;> simp
    have hs1 : (hcc12.symm 1).supp = {1, 2} := by
      ext x
      rw [ConnectedComponent.mem_supp_iff, Equiv.eq_symm_apply]
      change (if x = 0 then (0 : Fin 2) else 1) = 1 ↔ x ∈ ({1, 2} : Set (Fin 3))
      fin_cases x <;> simp
    rw [hs0, hs1, Set.ncard_singleton, Set.ncard_pair (by decide)]
    rfl
  have hedge01 : G₀₁.edgeFinsetClassical = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with | _ i j =>
      rw [mem_edgeFinsetClassical, mem_edgeSet, fromEdgeSet_adj, Finset.mem_singleton,
        Set.mem_singleton_iff]
      fin_cases i <;> fin_cases j <;> simp
  have hedge12 : G₁₂.edgeFinsetClassical = {s(1, 2)} := by
    ext e
    induction e using Sym2.ind with | _ i j =>
      rw [mem_edgeFinsetClassical, mem_edgeSet, fromEdgeSet_adj, Finset.mem_singleton,
        Set.mem_singleton_iff]
      fin_cases i <;> fin_cases j <;> simp
  have hsum2 : (∑ F : (pathGraph 3).SpanningForest 2,
      (F.componentSizeProd : R) *
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e) = 2 * (a + b) := by
    classical
    have huniv : (Finset.univ : Finset ((pathGraph 3).SpanningForest 2)) = {F₀₁, F₁₂} := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hF_cases F
    rw [huniv, Finset.sum_pair hFne]
    change (F₀₁.componentSizeProd : R) * (∏ e ∈ G₀₁.edgeFinsetClassical, sym2Weight w e) +
      (F₁₂.componentSizeProd : R) * (∏ e ∈ G₁₂.edgeFinsetClassical, sym2Weight w e) = 2 * (a + b)
    rw [hprod01, hprod12, hedge01, hedge12, Finset.prod_singleton, Finset.prod_singleton,
      sym2Weight_mk_of_symm hw, sym2Weight_mk_of_symm hw]
    simp only [w]
    norm_num
    ring
  exact ⟨hc1, hc2, hsum1, hsum2⟩

end Witnesses

end SimpleGraph
