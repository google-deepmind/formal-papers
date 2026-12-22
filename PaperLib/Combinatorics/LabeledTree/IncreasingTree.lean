module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Increasing Trees, Parent-Map Enumeration, and Induced Sector Subtrees

This module develops reusable combinatorics of increasing (heap-ordered) trees on `SimpleGraph V`
for a linearly ordered vertex type `[LinearOrder V]`, proved under standard Lean axioms:

1. **Increasing trees and structural characterizations** (`SimpleGraph.IsOrderIncreasingTree`,
   `SimpleGraph.isOrderIncreasingTree_tfae`): parent-decreasing trees rooted at a global minimum
   `r`, strictly increasing root-path supports, and (for finite `V`) unique smaller neighbors.
2. **Bundled increasing trees, order transport, and enumeration** (`SimpleGraph.IncreasingTree`,
   `SimpleGraph.IncreasingTree.congrOrderIso`, `SimpleGraph.minVertex`,
   `SimpleGraph.increasingTreeEquivParentMap`, `SimpleGraph.increasingTreeFinSuccEquiv`,
   `SimpleGraph.fintypeCard_increasingTree`, `SimpleGraph.fintypeCard_increasingTree_Icc`).
3. **Descendant sectors and induced subtree decomposition**
   (`SimpleGraph.IsTree.adj_of_mem_sector_of_mem_compl_sector_iff`,
   `SimpleGraph.IsOrderIncreasingTree.induce_sector`,
   `SimpleGraph.IsOrderIncreasingTree.induce_compl_sector`,
   `SimpleGraph.IncreasingTree.induceSector`, `SimpleGraph.IncreasingTree.induceComplSector`).
4. **Small-order and separation witnesses** on `Fin 2`, `Fin 3`, and `ℤ` (`hasse ℤ`).

## Main declarations

- `SimpleGraph.IsOrderIncreasingTree`, `SimpleGraph.isOrderIncreasingTree_def`,
  `SimpleGraph.isOrderIncreasingTree_iff`,
  `SimpleGraph.isOrderIncreasingTree_iff_uniquePath_isChain`,
  `SimpleGraph.isOrderIncreasingTree_tfae`,
  `SimpleGraph.isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj`
- `SimpleGraph.IncreasingTree`, `SimpleGraph.IncreasingTree.instFintype`,
  `SimpleGraph.IncreasingTree.congrOrderIso`, `SimpleGraph.minVertex`,
  `SimpleGraph.increasingTreeEquivParentMap`, `SimpleGraph.increasingTreeFinSuccEquiv`,
  `SimpleGraph.orderIsoFinOfCardEq`, `SimpleGraph.fintypeCard_increasingTree`,
  `SimpleGraph.fintypeCard_increasingTree_Icc`
- `SimpleGraph.IsTree.root_mem_compl_sector`, `SimpleGraph.IsTree.rootParent_mem_compl_sector`,
  `SimpleGraph.IsTree.adj_of_mem_sector_of_mem_compl_sector_iff`,
  `SimpleGraph.IsOrderIncreasingTree.le_of_isAncestor`,
  `SimpleGraph.IsOrderIncreasingTree.lt_of_isAncestor_ne`,
  `SimpleGraph.IsOrderIncreasingTree.le_of_mem_sector`,
  `SimpleGraph.IsOrderIncreasingTree.induce_sector`,
  `SimpleGraph.IsOrderIncreasingTree.induce_compl_sector`,
  `SimpleGraph.IncreasingTree.induceSector`, `SimpleGraph.IncreasingTree.induceComplSector`
- `SimpleGraph.fintypeCard_increasingTree_fin_two`,
  `SimpleGraph.isOrderIncreasingTree_top_fin_two`,
  `SimpleGraph.fintypeCard_increasingTree_fin_three`,
  `SimpleGraph.not_isOrderIncreasingTree_top_fin_three`,
  `SimpleGraph.isTree_and_not_isOrderIncreasingTree_star_two_fin_three`,
  `SimpleGraph.hasse_int_unique_lt_adj_and_not_isOrderIncreasingTree`,
  `SimpleGraph.isOrderIncreasingTree_starGraph_fin_three`,
  `SimpleGraph.isOrderIncreasingTree_pathGraph_three`

## References

* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Increasing Trees and Equivalent Characterizations -/

section Helpers

variable {V : Type*}

private lemma uniquePath_rootParent_concat {T : SimpleGraph V} (hT : T.IsTree) {r v : V}
    (hv : v ≠ r) :
    hT.uniquePath r v =
      (hT.uniquePath r (hT.rootParent r v)).concat (hT.adj_rootParent_of_ne hv).symm := by
  have hdist : T.dist r v = T.dist r (hT.rootParent r v) + 1 := by
    rw [dist_comm (u := r) (v := v), dist_comm (u := r) (v := hT.rootParent r v),
      hT.dist_rootParent_add_one hv]
  have hchild : hT.IsChild r (hT.rootParent r v) v :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨(hT.adj_rootParent_of_ne hv).symm, hdist⟩
  exact hT.isAcyclic.path_concat (hT.uniquePath_isPath r (hT.rootParent r v))
    (hT.uniquePath_isPath r v) hchild.adj hchild.isAncestor

private lemma support_uniquePath_getLast? {T : SimpleGraph V} (hT : T.IsTree) (r w : V) :
    (hT.uniquePath r w).support.getLast? = some w := by
  rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]

private lemma support_induce_map_val {G : SimpleGraph V} {s : Set V} {u v : V}
    (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).support.map Subtype.val = w.support := by
  induction w with
  | nil => simp
  | cons _ _ _ => simp [Walk.induce_cons]

private lemma isPath_induce {G : SimpleGraph V} {s : Set V} {u v : V}
    {w : G.Walk u v} (hp : w.IsPath) (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).IsPath := by
  rw [Walk.isPath_def] at hp ⊢
  exact List.Nodup.of_map Subtype.val (by rwa [support_induce_map_val])

private lemma support_append_eq_dropLast_append {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  have hp : p.support.dropLast ++ [v] = p.support := by
    have hlast := List.dropLast_append_getLast (Walk.support_ne_nil p)
    rwa [Walk.getLast_support] at hlast
  have hq : v :: q.support.tail = q.support := by cases q <;> rfl
  conv_lhs => rw [Walk.support_append, ← hp, List.append_assoc, List.singleton_append, hq]

end Helpers

section IncreasingTreeDef

variable {V : Type*} [LinearOrder V]

/-- A simple graph `T` on a linearly ordered vertex type `V` is an *increasing tree* if `T` is
a tree rooted at a global minimum element `r : V` such that every non-root vertex `v ≠ r` has
parent `hT.rootParent r v < v`. -/
def IsOrderIncreasingTree (T : SimpleGraph V) : Prop :=
  ∃ (hT : T.IsTree) (r : V), (∀ x : V, r ≤ x) ∧ ∀ v : V, v ≠ r → hT.rootParent r v < v

/-- Definitional characterization of `SimpleGraph.IsOrderIncreasingTree`. -/
theorem isOrderIncreasingTree_def (T : SimpleGraph V) :
    T.IsOrderIncreasingTree ↔
      ∃ (hT : T.IsTree) (r : V), (∀ x : V, r ≤ x) ∧ ∀ v : V, v ≠ r → hT.rootParent r v < v := by
  rfl

@[simp, grind =]
theorem isOrderIncreasingTree_iff (T : SimpleGraph V) :
    T.IsOrderIncreasingTree ↔
      ∃ (hT : T.IsTree) (r : V), (∀ x : V, r ≤ x) ∧ ∀ v : V, v ≠ r → hT.rootParent r v < v := by
  rfl

/-- An increasing tree is a tree. -/
theorem IsOrderIncreasingTree.isTree {T : SimpleGraph V} (h : T.IsOrderIncreasingTree) : T.IsTree :=
  let ⟨hT, _⟩ := h; hT

/-- The vertex type of an increasing tree is nonempty. -/
theorem IsOrderIncreasingTree.nonempty {T : SimpleGraph V} (h : T.IsOrderIncreasingTree) :
    Nonempty V :=
  h.isTree.connected.nonempty

/-- In an increasing tree `T` with global minimum `r`, every vertex `v ≠ r` satisfies
`hT.rootParent r v < v`. -/
theorem IsOrderIncreasingTree.rootParent_lt_of_ne {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r v : V} (hr : ∀ x : V, r ≤ x) (hv : v ≠ r) :
    hT.rootParent r v < v := by
  obtain ⟨_, r', hr', hlt⟩ := h
  have hrr' : r = r' := le_antisymm (hr r') (hr' r)
  subst hrr'; exact hlt v hv

/-- In an increasing tree `T` with global minimum `r`, any adjacent pair `u < v` has
`hT.rootParent r v = u`. -/
theorem IsOrderIncreasingTree.rootParent_eq_of_adj_of_lt {T : SimpleGraph V}
    (h : T.IsOrderIncreasingTree) (hT : T.IsTree) {r u v : V} (hr : ∀ x : V, r ≤ x)
    (huv : u < v) (hadj : T.Adj u v) :
    hT.rootParent r v = u := by
  rcases (hT.adj_iff_rootParent r u v).mp hadj with ⟨_, hpu | hpv⟩
  · exfalso
    rcases eq_or_ne u r with rfl | hur
    · rw [hT.rootParent_self] at hpu; exact huv.ne hpu
    · exact lt_asymm huv (hpu ▸ h.rootParent_lt_of_ne hT hr hur)
  · exact hpv

private lemma isOrderIncreasingTree_of_uniquePath_isChain {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (hchain : ∀ v : V, (hT.uniquePath r v).support.IsChain (· < ·)) :
    (∀ x : V, r ≤ x) ∧ ∀ v : V, v ≠ r → hT.rootParent r v < v := by
  refine ⟨fun x ↦ ?_, fun v hv ↦ ?_⟩
  · rcases eq_or_ne x r with rfl | hxr
    · exact le_rfl
    · cases hp : hT.uniquePath r x with
      | nil => exact (hxr rfl).elim
      | cons _ tail =>
        have hsupp : (hT.uniquePath r x).support = r :: tail.support := by
          rw [hp, Walk.support_cons]
        have hc : (r :: tail.support).IsChain (· < ·) := hsupp ▸ hchain x
        have hx_mem : x ∈ (hT.uniquePath r x).support := (hT.uniquePath r x).end_mem_support
        rw [hsupp, List.mem_cons] at hx_mem
        exact le_of_lt (hc.rel_cons (hx_mem.resolve_left hxr))
  · have hsupp : (hT.uniquePath r v).support =
        (hT.uniquePath r (hT.rootParent r v)).support ++ [v] := by
      rw [uniquePath_rootParent_concat hT hv, Walk.support_concat]
    have hc := hchain v
    rw [hsupp, List.isChain_append] at hc
    exact hc.2.2 (hT.rootParent r v) (support_uniquePath_getLast? hT r _) v rfl

/-- A simple graph `T` on a linearly ordered type `V` is an increasing tree iff there exists a
root `r` such that every unique path from `r` has strictly increasing vertex support. -/
theorem isOrderIncreasingTree_iff_uniquePath_isChain (T : SimpleGraph V) :
    T.IsOrderIncreasingTree ↔
      ∃ (hT : T.IsTree) (r : V), ∀ v : V, (hT.uniquePath r v).support.IsChain (· < ·) := by
  constructor
  · rintro ⟨hT, r, _, hlt⟩
    refine ⟨hT, r, ?_⟩
    suffices hdist : ∀ n : ℕ, ∀ v : V, T.dist v r = n →
        (hT.uniquePath r v).support.IsChain (· < ·) from
      fun v ↦ hdist (T.dist v r) v rfl
    intro n
    induction n with
    | zero =>
      intro v hv
      have hvr : v = r := hT.connected.dist_eq_zero_iff.mp hv
      subst hvr; simp
    | succ n ih =>
      intro v hv
      have hne : v ≠ r := by rintro rfl; rw [dist_self] at hv; omega
      have hstep := hT.dist_rootParent_add_one hne
      have hw_chain := ih (hT.rootParent r v) (by omega)
      have hsupp : (hT.uniquePath r v).support =
          (hT.uniquePath r (hT.rootParent r v)).support ++ [v] := by
        rw [uniquePath_rootParent_concat hT hne, Walk.support_concat]
      rw [hsupp]
      refine hw_chain.append (List.isChain_singleton v) fun x hx y hy ↦ ?_
      rw [support_uniquePath_getLast?] at hx
      cases hx; cases hy; exact hlt v hne
  · rintro ⟨hT, r, hchain⟩
    have hres := isOrderIncreasingTree_of_uniquePath_isChain hT r hchain
    exact ⟨hT, r, hres.1, hres.2⟩

/-- In an increasing tree `T` with global minimum `r`, the unique path from `r` to every vertex
`v` has strictly increasing vertex support. -/
theorem IsOrderIncreasingTree.uniquePath_isChain {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r : V} (hr : ∀ x : V, r ≤ x) (v : V) :
    (hT.uniquePath r v).support.IsChain (· < ·) := by
  obtain ⟨hT', r', hchain⟩ := (isOrderIncreasingTree_iff_uniquePath_isChain T).mp h
  have hr' : ∀ x : V, r' ≤ x := (isOrderIncreasingTree_of_uniquePath_isChain hT' r' hchain).1
  have hrr' : r = r' := le_antisymm (hr r') (hr' r)
  subst hrr'; exact hchain v

private lemma uniquePath_isChain_of_existsUnique_lt_adj {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (hr : ∀ x : V, r ≤ x)
    (huniq : ∀ v : V, (∃ u : V, u < v) → ∃! u : V, u < v ∧ T.Adj u v) :
    ∀ v : V, (hT.uniquePath r v).support.IsChain (· < ·) := by
  suffices hdist : ∀ n : ℕ, ∀ v : V, T.dist v r ≤ n →
      (hT.uniquePath r v).support.IsChain (· < ·) from fun v ↦ hdist (T.dist v r) v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hvr : v = r := hT.connected.dist_eq_zero_iff.mp (Nat.le_zero.mp hv)
    subst hvr; simp
  | succ n ih =>
    intro v hv
    rcases eq_or_ne v r with rfl | hne
    · simp
    · let w := hT.rootParent r v
      have hstep_w : T.dist w r + 1 = T.dist v r := hT.dist_rootParent_add_one hne
      have hw_chain : (hT.uniquePath r w).support.IsChain (· < ·) := ih w (by omega)
      have hwv_lt : w < v := by
        rcases eq_or_ne w r with hwr | hwr
        · exact hwr ▸ lt_of_le_of_ne (hr v) (Ne.symm hne)
        · let w' := hT.rootParent r w
          have hsupp_w : (hT.uniquePath r w).support = (hT.uniquePath r w').support ++ [w] := by
            rw [uniquePath_rootParent_concat hT hwr, Walk.support_concat]
          have hw'w_lt : w' < w := by
            have hc := hw_chain
            rw [hsupp_w, List.isChain_append] at hc
            exact hc.2.2 w' (support_uniquePath_getLast? hT r w') w rfl
          have hstep_w' : T.dist w' r + 1 = T.dist w r := hT.dist_rootParent_add_one hwr
          have hv_ne_w' : v ≠ w' := fun hvw' ↦ by rw [hvw'] at hstep_w; omega
          have hv_not_lt_w : ¬ v < w := by
            intro hlt
            obtain ⟨u₀, _, h_only⟩ := huniq w ⟨w', hw'w_lt⟩
            exact hv_ne_w' ((h_only v ⟨hlt, hT.adj_rootParent_of_ne hne⟩).trans
              (h_only w' ⟨hw'w_lt, (hT.adj_rootParent_of_ne hwr).symm⟩).symm)
          exact lt_of_le_of_ne (le_of_not_gt hv_not_lt_w) (hT.adj_rootParent_of_ne hne).ne.symm
      have hsupp : (hT.uniquePath r v).support = (hT.uniquePath r w).support ++ [v] := by
        rw [uniquePath_rootParent_concat hT hne, Walk.support_concat]
      rw [hsupp]
      refine hw_chain.append (List.isChain_singleton v) fun x hx y hy ↦ ?_
      rw [support_uniquePath_getLast?] at hx
      cases hx; cases hy; exact hwv_lt

/-- On a finite linearly ordered vertex type `V`, the three standard characterizations of an
increasing tree are equivalent: parent-decreasing from a global minimum, strictly increasing
unique root paths, and being a tree where every non-minimum vertex has a unique smaller
neighbor. -/
theorem isOrderIncreasingTree_tfae [Finite V] (T : SimpleGraph V) :
    List.TFAE
      [ T.IsOrderIncreasingTree,
        ∃ (hT : T.IsTree) (r : V), ∀ v : V, (hT.uniquePath r v).support.IsChain (· < ·),
        T.IsTree ∧ ∀ v : V, (∃ u : V, u < v) → ∃! u : V, u < v ∧ T.Adj u v ] := by
  tfae_have 1 ↔ 2 := isOrderIncreasingTree_iff_uniquePath_isChain T
  tfae_have 1 → 3 := by
    rintro ⟨hT, r, hr, hlt⟩
    refine ⟨hT, fun v ⟨u₀, hu₀⟩ ↦ ?_⟩
    have hv : v ≠ r := ne_of_gt (lt_of_le_of_lt (hr u₀) hu₀)
    refine ⟨hT.rootParent r v, ⟨hlt v hv, (hT.adj_rootParent_of_ne hv).symm⟩,
      fun u ⟨huv, hadj⟩ ↦ ?_⟩
    exact (IsOrderIncreasingTree.rootParent_eq_of_adj_of_lt ⟨hT, r, hr, hlt⟩ hT hr huv hadj).symm
  tfae_have 3 → 2 := by
    rintro ⟨hT, huniq⟩
    have hfin : Fintype V := Fintype.ofFinite V
    have hne : Nonempty V := hT.connected.nonempty
    let r : V := Finset.univ.min' Finset.univ_nonempty
    have hr : ∀ x : V, r ≤ x := fun x ↦ Finset.min'_le _ x (Finset.mem_univ x)
    exact ⟨hT, r, uniquePath_isChain_of_existsUnique_lt_adj hT r hr huniq⟩
  tfae_finish

/-- On a finite linearly ordered vertex type `V`, `T.IsOrderIncreasingTree` holds iff `T` is a tree
in which every non-minimum vertex has a unique smaller neighbor. -/
theorem isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj [Finite V] (T : SimpleGraph V) :
    T.IsOrderIncreasingTree ↔
      T.IsTree ∧ ∀ v : V, (∃ u : V, u < v) → ∃! u : V, u < v ∧ T.Adj u v :=
  (isOrderIncreasingTree_tfae T).out 1 3

end IncreasingTreeDef

/-! ### 2. Bundled Increasing Trees, Order Isomorphisms, and Enumeration -/

section IncreasingTreeType

/-- The subtype of increasing trees on a linearly ordered vertex type `V`. -/
abbrev IncreasingTree (V : Type*) [LinearOrder V] :=
  {T : SimpleGraph V // T.IsOrderIncreasingTree}

/-- Every finite linearly ordered vertex type admits finitely many increasing trees. -/
noncomputable instance IncreasingTree.instFintype {V : Type*} [Finite V] [LinearOrder V] :
    Fintype (IncreasingTree V) :=
  Fintype.ofFinite _

/-- Pulling back a graph along an order isomorphism preserves and reflects
`IsOrderIncreasingTree`. -/
theorem isOrderIncreasingTree_comap_iff {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (e : V₁ ≃o V₂) (T : SimpleGraph V₂) :
    (T.comap e).IsOrderIncreasingTree ↔ T.IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_uniquePath_isChain, isOrderIncreasingTree_iff_uniquePath_isChain]
  let φ : T.comap e ≃g T := Iso.comap e.toEquiv T
  have mk_supp : ∀ (h₁ : (T.comap e).IsTree) (h₂ : T.IsTree) (r₁ v₁ : V₁),
      (h₂.uniquePath (e r₁) (e v₁)).support = (h₁.uniquePath r₁ v₁).support.map e := by
    intro h₁ h₂ r₁ v₁
    have hpath : h₂.uniquePath (e r₁) (e v₁) = (h₁.uniquePath r₁ v₁).map φ.toHom :=
      (h₂.uniquePath_eq_of_isPath
        ((h₁.uniquePath_isPath r₁ v₁).map (f := φ.toHom) φ.injective)).symm
    exact (congrArg Walk.support hpath).trans (Walk.support_map φ.toHom _)
  constructor
  · rintro ⟨h₁, r₁, hchain⟩
    refine ⟨φ.isTree_iff.mp h₁, e r₁, fun v₂ ↦ ?_⟩
    obtain ⟨v₁, rfl⟩ := e.surjective v₂
    rw [mk_supp h₁ (φ.isTree_iff.mp h₁) r₁ v₁]
    exact List.isChain_map_of_isChain e (fun _ _ h ↦ e.lt_iff_lt.mpr h) (hchain v₁)
  · rintro ⟨h₂, r₂, hchain⟩
    obtain ⟨r₁, rfl⟩ := e.surjective r₂
    refine ⟨φ.isTree_iff.mpr h₂, r₁, fun v₁ ↦ ?_⟩
    have hc := hchain (e v₁)
    rw [mk_supp (φ.isTree_iff.mpr h₂) h₂ r₁ v₁] at hc
    exact List.isChain_of_isChain_map e (fun _ _ h ↦ e.lt_iff_lt.mp h) hc

/-- Transport of increasing trees along an order isomorphism `e : V₁ ≃o V₂`. -/
def IncreasingTree.congrOrderIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (e : V₁ ≃o V₂) : IncreasingTree V₁ ≃ IncreasingTree V₂ where
  toFun T := ⟨T.val.comap e.symm, (isOrderIncreasingTree_comap_iff e.symm T.val).mpr T.property⟩
  invFun T' := ⟨T'.val.comap e, (isOrderIncreasingTree_comap_iff e T'.val).mpr T'.property⟩
  left_inv T := Subtype.ext <| by ext u v; simp
  right_inv T' := Subtype.ext <| by ext u v; simp

@[simp, grind =]
theorem IncreasingTree.congrOrderIso_apply {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (e : V₁ ≃o V₂) (T : IncreasingTree V₁) :
    (IncreasingTree.congrOrderIso e T).val = T.val.comap e.symm := by rfl

@[simp, grind =]
theorem IncreasingTree.congrOrderIso_symm_apply {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (e : V₁ ≃o V₂) (T' : IncreasingTree V₂) :
    ((IncreasingTree.congrOrderIso e).symm T').val = T'.val.comap e := by rfl

/-- The unique minimum vertex of a finite nonempty linearly ordered vertex type `V`. -/
def minVertex (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] : V :=
  Finset.univ.min' Finset.univ_nonempty

section FiniteOrder

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- Definitional characterization of `SimpleGraph.minVertex`. -/
theorem minVertex_def : minVertex V = Finset.univ.min' Finset.univ_nonempty := by rfl

@[simp]
theorem minVertex_le (v : V) : minVertex V ≤ v :=
  Finset.min'_le _ v (Finset.mem_univ v)

/-- Any global minimum element of `V` equals `minVertex V`. -/
theorem eq_minVertex_of_forall_le {r : V} (hr : ∀ x : V, r ≤ x) : r = minVertex V :=
  le_antisymm (hr (minVertex V)) (minVertex_le r)

/-- Order isomorphisms preserve `minVertex`. -/
theorem minVertex_orderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁] [Nonempty V₁]
    [Fintype V₂] [LinearOrder V₂] [Nonempty V₂] (e : V₁ ≃o V₂) :
    e (minVertex V₁) = minVertex V₂ := by
  refine le_antisymm ?_ (minVertex_le (e (minVertex V₁)))
  rw [minVertex_def]
  refine Finset.le_min' _ _ _ fun y _ ↦ ?_
  rw [← e.apply_symm_apply y, e.le_iff_le]
  exact minVertex_le (e.symm y)

@[simp]
theorem minVertex_fin (n : ℕ) : minVertex (Fin (n + 1)) = 0 :=
  (eq_minVertex_of_forall_le (Fin.zero_le ·)).symm

/-- Any strictly decreasing parent map on a finite nonempty linear order `V` reaches `minVertex V`
in finitely many iterates. -/
theorem exists_iterate_eq_minVertex_of_lt (p : V → V)
    (hp_lt : ∀ v : V, v ≠ minVertex V → p v < v) (v : V) :
    ∃ k : ℕ, p^[k] v = minVertex V := by
  classical
  let rank : V → ℕ := fun x ↦ (Finset.univ.filter (· < x)).card
  suffices h : ∀ n : ℕ, ∀ x : V, rank x ≤ n → ∃ k : ℕ, p^[k] x = minVertex V from
    h (rank v) v le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨0, by_contra fun hne ↦ ?_⟩
    have hpos : 0 < rank x := Finset.card_pos.mpr ⟨minVertex V,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (minVertex_le x) (Ne.symm hne)⟩⟩
    omega
  | succ n ih =>
    intro x hx
    by_cases hxmin : x = minVertex V
    · exact ⟨0, hxmin⟩
    · have hlt : p x < x := hp_lt x hxmin
      have hssub : Finset.univ.filter (· < p x) ⊂ Finset.univ.filter (· < x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ _, lt_trans hy.2 hlt⟩
      have hcard : rank (p x) < rank x := Finset.card_lt_card hssub
      obtain ⟨k, hk⟩ := ih (p x) (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Explicit bijection between increasing trees on `V` and sub-diagonal parent maps sending every
non-minimum vertex `v ≠ minVertex V` to some `u < v`. -/
noncomputable def increasingTreeEquivParentMap :
    IncreasingTree V ≃ ∀ v : {v : V // v ≠ minVertex V}, {u : V // u < v.val} where
  toFun T v := ⟨T.property.isTree.rootParent (minVertex V) v.val,
    T.property.rootParent_lt_of_ne T.property.isTree minVertex_le v.property⟩
  invFun f := by
    classical
    let p : V → V := fun v ↦ if hv : v = minVertex V then minVertex V else (f ⟨v, hv⟩).val
    have hp_root : p (minVertex V) = minVertex V := by simp [p]
    have hp_lt : ∀ v : V, v ≠ minVertex V → p v < v := fun v hv ↦ by
      simp only [p, hv, ↓reduceDIte]; exact (f ⟨v, hv⟩).property
    let T0 := (rootedTreeEquivParentMap (minVertex V)).symm
      ⟨p, hp_root, exists_iterate_eq_minVertex_of_lt p hp_lt⟩
    have hroot : T0.property.rootParent (minVertex V) = p := congrArg Subtype.val <|
      Equiv.apply_symm_apply (rootedTreeEquivParentMap (minVertex V))
        ⟨p, hp_root, exists_iterate_eq_minVertex_of_lt p hp_lt⟩
    exact ⟨T0.val, ⟨T0.property, minVertex V, minVertex_le, fun v hv ↦ hroot ▸ hp_lt v hv⟩⟩
  left_inv T := by
    classical
    refine Subtype.ext ?_
    dsimp only
    let p : V → V := fun v ↦
      if hv : v = minVertex V then minVertex V else T.property.isTree.rootParent (minVertex V) v
    have hpeq : p = T.property.isTree.rootParent (minVertex V) := by
      ext v; by_cases hv : v = minVertex V <;> simp [p, hv]
    have hsub :
        (⟨p, by simp [p], exists_iterate_eq_minVertex_of_lt p (fun v hv ↦ by
          simp only [p, hv, ↓reduceDIte]
          exact T.property.rootParent_lt_of_ne T.property.isTree minVertex_le hv)⟩ :
            {p : V → V // p (minVertex V) = minVertex V ∧ ∀ v, ∃ k, p^[k] v = minVertex V}) =
          rootedTreeEquivParentMap (minVertex V) ⟨T.val, T.property.isTree⟩ :=
      Subtype.ext <| (rootedTreeEquivParentMap_apply
          (minVertex V) ⟨T.val, T.property.isTree⟩).symm ▸ hpeq
    have hsymm := Equiv.symm_apply_apply (rootedTreeEquivParentMap
        (minVertex V)) ⟨T.val, T.property.isTree⟩
    exact congrArg Subtype.val
      ((congrArg (rootedTreeEquivParentMap (minVertex V)).symm hsub).trans hsymm)
  right_inv f := by
    classical
    ext v; dsimp only
    let p : V → V := fun w ↦ if hw : w = minVertex V then minVertex V else (f ⟨w, hw⟩).val
    have hp_root : p (minVertex V) = minVertex V := by simp [p]
    have hp_lt : ∀ w : V, w ≠ minVertex V → p w < w := fun w hw ↦ by
      simp only [p, hw, ↓reduceDIte]; exact (f ⟨w, hw⟩).property
    have hval := congrFun (congrArg Subtype.val (Equiv.apply_symm_apply
      (rootedTreeEquivParentMap (minVertex V))
      ⟨p, hp_root, exists_iterate_eq_minVertex_of_lt p hp_lt⟩)) v.val
    rw [rootedTreeEquivParentMap_apply] at hval
    change (((rootedTreeEquivParentMap (minVertex V)).symm
      ⟨p, hp_root, exists_iterate_eq_minVertex_of_lt p hp_lt⟩).property.rootParent
        (minVertex V)) v.val = (f v).val
    rw [hval]; simp [p, v.property]

@[simp, grind =]
theorem increasingTreeEquivParentMap_apply (T : IncreasingTree V)
    (v : {v : V // v ≠ minVertex V}) :
    (increasingTreeEquivParentMap T v).val = T.property.isTree.rootParent (minVertex V) v.val :=
        by rfl

/-- Evaluating `rootParent` on the inverse image of a sub-diagonal parent map `f` recovers `f`. -/
theorem increasingTreeEquivParentMap_symm_apply_rootParent
    (f : ∀ v : {v : V // v ≠ minVertex V}, {u : V // u < v.val})
    (v : {v : V // v ≠ minVertex V}) :
    ((increasingTreeEquivParentMap (V :=
        V)).symm f).property.isTree.rootParent (minVertex V) v.val =
      (f v).val :=
  congrArg Subtype.val
    (congrFun (Equiv.apply_symm_apply (increasingTreeEquivParentMap (V := V)) f) v)

@[simp, grind =]
theorem increasingTreeEquivParentMap_symm_apply
    (f : ∀ v : {v : V // v ≠ minVertex V}, {u : V // u < v.val}) (u v : V) :
    ((increasingTreeEquivParentMap (V := V)).symm f).val.Adj u v ↔
      (∃ hu : u ≠ minVertex V, (f ⟨u, hu⟩).val = v) ∨
        (∃ hv : v ≠ minVertex V, (f ⟨v, hv⟩).val = u) := by
  let T := (increasingTreeEquivParentMap (V := V)).symm f
  change T.val.Adj u v ↔ _
  rw [T.property.isTree.adj_iff_rootParent (minVertex V) u v]
  constructor
  · rintro ⟨hne, hpu | hpv⟩
    · have hu : u ≠ minVertex V := by
        rintro rfl; rw [T.property.isTree.rootParent_self] at hpu; exact hne hpu
      exact Or.inl ⟨hu, (increasingTreeEquivParentMap_symm_apply_rootParent f ⟨u, hu⟩).symm.trans
        hpu⟩
    · have hv : v ≠ minVertex V := by
        rintro rfl; rw [T.property.isTree.rootParent_self] at hpv; exact hne hpv.symm
      exact Or.inr ⟨hv, (increasingTreeEquivParentMap_symm_apply_rootParent f ⟨v, hv⟩).symm.trans
        hpv⟩
  · rintro (⟨hu, hfu⟩ | ⟨hv, hfv⟩)
    · exact ⟨ne_of_gt (hfu ▸ (f ⟨u, hu⟩).property), Or.inl <|
        (increasingTreeEquivParentMap_symm_apply_rootParent f ⟨u, hu⟩).trans hfu⟩
    · exact ⟨ne_of_lt (hfv ▸ (f ⟨v, hv⟩).property), Or.inr <|
        (increasingTreeEquivParentMap_symm_apply_rootParent f ⟨v, hv⟩).trans hfv⟩

end FiniteOrder

/-- Canonical order isomorphism `Fin k ≃o V` for a finite linear order `V` of cardinality `k`. -/
noncomputable def orderIsoFinOfCardEq {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (hk : Fintype.card V = k) : Fin k ≃o V :=
  (Finset.univ.orderIsoOfFin (Finset.card_univ.trans hk)).trans
    ⟨⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Explicit bijection between increasing trees on `Fin (n + 1)` and sub-diagonal parent sequences
`∀ i : Fin n, Fin (i.1 + 1)`, sending `i` to the parent of `i.succ`. -/
noncomputable def increasingTreeFinSuccEquiv (n : ℕ) :
    IncreasingTree (Fin (n + 1)) ≃ ∀ i : Fin n, Fin (i.val + 1) where
  toFun T i := ⟨((increasingTreeEquivParentMap T) ⟨i.succ, by simp⟩).val.val,
    ((increasingTreeEquivParentMap T) ⟨i.succ, by simp⟩).property⟩
  invFun f := (increasingTreeEquivParentMap (V := Fin (n + 1))).symm fun v ↦
    let i := v.val.pred (by simpa [minVertex_fin] using v.property)
    ⟨⟨(f i).val, by omega⟩, by
      change (f i).val < v.val.val
      have hv0 : v.val ≠ 0 := by simpa [minVertex_fin] using v.property
      have hlt : (f i).val < i.val + 1 := (f i).isLt
      have hval : i.val + 1 = v.val.val := by rw [← Fin.val_succ, Fin.succ_pred v.val hv0]
      omega⟩
  left_inv T := by
    apply increasingTreeEquivParentMap.injective
    rw [Equiv.apply_symm_apply]
    ext ⟨v, hv⟩
    have hv0 : v ≠ 0 := by simpa [minVertex_fin] using hv
    simp only [increasingTreeEquivParentMap_apply, Fin.succ_pred v hv0]
  right_inv f := by
    ext i; dsimp only; rw [Equiv.apply_symm_apply]; dsimp only; rw [Fin.pred_succ]

@[simp, grind =]
theorem increasingTreeFinSuccEquiv_apply_val (n : ℕ)
    (T : IncreasingTree (Fin (n + 1))) (i : Fin n) :
    (increasingTreeFinSuccEquiv n T i).val =
      (T.property.isTree.rootParent (minVertex (Fin (n + 1))) i.succ).val := by rfl

/-- The number of increasing trees on a finite nonempty linearly ordered vertex type `V` is
`(Fintype.card V - 1)!`. -/
theorem fintypeCard_increasingTree (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] :
    Fintype.card (IncreasingTree V) = (Fintype.card V - 1)! := by
  let n := Fintype.card V - 1
  have hcard : Fintype.card V = n + 1 := (Nat.sub_add_cancel (@Fintype.card_pos V _ _)).symm
  have heqv : IncreasingTree V ≃ ∀ i : Fin n, Fin (i.val + 1) :=
    (IncreasingTree.congrOrderIso (orderIsoFinOfCardEq hcard).symm).trans
      (increasingTreeFinSuccEquiv n)
  rw [Fintype.card_congr heqv, Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ k + 1) n, Finset.prod_range_add_one_eq_factorial]

/-- On the integer interval `Set.Icc 1 n` with `1 ≤ n`, there are `(n - 1)!` increasing trees. -/
theorem fintypeCard_increasingTree_Icc (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (IncreasingTree (Set.Icc 1 n)) = (n - 1)! := by
  have hne : Nonempty (Set.Icc 1 n) := ⟨⟨1, Set.left_mem_Icc.mpr hn⟩⟩
  rw [fintypeCard_increasingTree (Set.Icc 1 n), Fintype.card_Icc, Nat.card_Icc]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]

end IncreasingTreeType

/-! ### 3. Descendant Sectors and Induced Subtree Decomposition -/

section SectorSubtrees

section TreeSector

variable {V : Type*} {T : SimpleGraph V}

/-- Every descendant sector `hT.sector r v` of a tree is nonempty since it contains `v`. -/
theorem IsTree.nonempty_sector (hT : T.IsTree) (r v : V) : Nonempty ↥(hT.sector r v) :=
  ⟨⟨v, hT.self_mem_sector r v⟩⟩

private lemma mem_sector_of_mem_uniquePath_support (hT : T.IsTree) {r v w u : V}
    (hw : w ∈ hT.sector r v) (hu : u ∈ (hT.uniquePath v w).support) :
    u ∈ hT.sector r v := by
  rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq] at hw ⊢
  have hvuw := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
  have h1 : T.dist r u ≤ T.dist r v + T.dist v u := hT.connected.dist_triangle
  have h2 : T.dist r w ≤ T.dist r u + T.dist u w := hT.connected.dist_triangle
  omega

private lemma isTree_induce_sector_aux (hT : T.IsTree) (r v : V) :
    (T.induce (hT.sector r v)).IsTree := by
  have hne : Nonempty ↥(hT.sector r v) := hT.nonempty_sector r v
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have rx : (T.induce (hT.sector r v)).Reachable ⟨v, hT.self_mem_sector r v⟩ x :=
    ((hT.uniquePath v x.val).induce (hT.sector r v)
      fun u hu ↦ mem_sector_of_mem_uniquePath_support hT x.property hu).reachable
  have ry : (T.induce (hT.sector r v)).Reachable ⟨v, hT.self_mem_sector r v⟩ y :=
    ((hT.uniquePath v y.val).induce (hT.sector r v)
      fun u hu ↦ mem_sector_of_mem_uniquePath_support hT y.property hu).reachable
  exact rx.symm.trans ry

/-- When `v ≠ r`, the root `r` lies in the complement `(hT.sector r v)ᶜ`. -/
theorem IsTree.root_mem_compl_sector (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    r ∈ (hT.sector r v)ᶜ := by
  simp [hT.mem_sector_iff, hT.isAncestor_root_iff, hv]

/-- When `v ≠ r`, the complement `(hT.sector r v)ᶜ` is nonempty since it contains `r`. -/
theorem IsTree.nonempty_compl_sector (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    Nonempty ↥(hT.sector r v)ᶜ :=
  ⟨⟨r, hT.root_mem_compl_sector hv⟩⟩

/-- When `v ≠ r`, the parent `hT.rootParent r v` lies in `(hT.sector r v)ᶜ`. -/
theorem IsTree.rootParent_mem_compl_sector (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    hT.rootParent r v ∈ (hT.sector r v)ᶜ := by
  have hdist : T.dist r v = T.dist r (hT.rootParent r v) + 1 := by
    rw [dist_comm (u := r) (v := v), dist_comm (u := r) (v := hT.rootParent r v),
      hT.dist_rootParent_add_one hv]
  exact hT.notMem_sector_of_isChild
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨(hT.adj_rootParent_of_ne hv).symm, hdist⟩)

private lemma mem_compl_sector_of_mem_uniquePath_support (hT : T.IsTree) {r v w u : V}
    (hw : w ∈ (hT.sector r v)ᶜ) (hu : u ∈ (hT.uniquePath r w).support) :
    u ∈ (hT.sector r v)ᶜ :=
  fun huv ↦ hw <| hT.mem_sector_iff.mpr <|
    hT.isAncestor_trans (hT.mem_sector_iff.mp huv) ((hT.isAncestor_def r u w).mpr hu)

private lemma isTree_induce_compl_sector_aux (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    (T.induce (hT.sector r v)ᶜ).IsTree := by
  have hne : Nonempty ↥(hT.sector r v)ᶜ := hT.nonempty_compl_sector hv
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have rx : (T.induce (hT.sector r v)ᶜ).Reachable ⟨r, hT.root_mem_compl_sector hv⟩ x :=
    ((hT.uniquePath r x.val).induce (hT.sector r v)ᶜ
      fun u hu ↦ mem_compl_sector_of_mem_uniquePath_support hT x.property hu).reachable
  have ry : (T.induce (hT.sector r v)ᶜ).Reachable ⟨r, hT.root_mem_compl_sector hv⟩ y :=
    ((hT.uniquePath r y.val).induce (hT.sector r v)ᶜ
      fun u hu ↦ mem_compl_sector_of_mem_uniquePath_support hT y.property hu).reachable
  exact rx.symm.trans ry

/-- When `v ≠ r`, the unique edge of `T` crossing between `hT.sector r v` and `(hT.sector r v)ᶜ`
is the edge joining `v` to `hT.rootParent r v`. -/
theorem IsTree.adj_of_mem_sector_of_mem_compl_sector_iff (hT : T.IsTree) {r v a b : V}
    (hv : v ≠ r) (ha : a ∈ hT.sector r v) (hb : b ∈ (hT.sector r v)ᶜ) :
    T.Adj a b ↔ a = v ∧ b = hT.rootParent r v := by
  constructor
  · intro hadj
    rcases (hT.adj_iff_rootParent r a b).mp hadj with ⟨_, hpa | hpb⟩
    · have har : a ≠ r := fun h ↦ hT.root_mem_compl_sector hv (h ▸ ha)
      have hav : a = v := by
        by_contra hne
        have hsupp : (hT.uniquePath r a).support = (hT.uniquePath r b).support ++ [a] := by
          rw [← hpa, uniquePath_rootParent_concat hT har, Walk.support_concat]
        have hva := (hT.isAncestor_def r v a).mp (hT.mem_sector_iff.mp ha)
        rw [hsupp, List.mem_append, List.mem_singleton] at hva
        exact hva.elim (fun hvb ↦ hb (hT.mem_sector_iff.mpr ((hT.isAncestor_def r v b).mpr hvb)))
          (fun hv_eq ↦ hne hv_eq.symm)
      exact ⟨hav, hav ▸ hpa.symm⟩
    · exfalso
      rcases eq_or_ne b r with rfl | hbr
      · rw [hT.rootParent_self] at hpb; exact hT.root_mem_compl_sector hv (hpb ▸ ha)
      · have hdist : T.dist r b = T.dist r a + 1 := by
          rw [← hpb, dist_comm (u := r) (v := b), dist_comm (u := r),
            hT.dist_rootParent_add_one hbr]
        have hchild : hT.IsChild r a b := hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist⟩
        exact hb (hT.mem_sector_iff.mpr
          (hT.isAncestor_trans (hT.mem_sector_iff.mp ha) hchild.isAncestor))
  · rintro ⟨rfl, rfl⟩
    exact hT.adj_rootParent_of_ne hv

end TreeSector

section IncreasingSector

variable {V : Type*} [LinearOrder V]

private lemma uniquePath_isChain_of_isAncestor {T : SimpleGraph V}
    (h : T.IsOrderIncreasingTree) (hT : T.IsTree) {r u w : V} (hr : ∀ x : V, r ≤ x)
    (huw : hT.IsAncestor r u w) :
    (hT.uniquePath u w).support.IsChain (· < ·) := by
  have happ := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def r u w).mp huw)
  have hc : ((hT.uniquePath r u).support.dropLast ++
      (hT.uniquePath u w).support).IsChain (· < ·) := by
    rw [← support_append_eq_dropLast_append, happ]
    exact h.uniquePath_isChain hT hr w
  exact (List.isChain_append.mp hc).2.1

/-- In an increasing tree `T` with global minimum `r`, any strict ancestor `u ≠ w` of `w`
satisfies `u < w`. -/
theorem IsOrderIncreasingTree.lt_of_isAncestor_ne {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r u w : V} (hr : ∀ x : V, r ≤ x) (huw : hT.IsAncestor r u w)
    (hne : u ≠ w) : u < w := by
  have hc := uniquePath_isChain_of_isAncestor h hT hr huw
  cases hp : hT.uniquePath u w with
  | nil => exact (hne rfl).elim
  | cons _ tail =>
    have hsupp : (hT.uniquePath u w).support = u :: tail.support := by rw [hp, Walk.support_cons]
    have hc' : (u :: tail.support).IsChain (· < ·) := hsupp ▸ hc
    have hw_mem : w ∈ (hT.uniquePath u w).support := (hT.uniquePath u w).end_mem_support
    rw [hsupp, List.mem_cons] at hw_mem
    exact hc'.rel_cons (hw_mem.resolve_left hne.symm)

/-- In an increasing tree `T` with global minimum `r`, any ancestor `u` of `w` satisfies
`u ≤ w`. -/
theorem IsOrderIncreasingTree.le_of_isAncestor {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r u w : V} (hr : ∀ x : V, r ≤ x) (huw : hT.IsAncestor r u w) : u ≤ w :=
  (eq_or_ne u w).elim (fun h_eq ↦ h_eq ▸ le_rfl) (fun hne ↦
    le_of_lt (h.lt_of_isAncestor_ne hT hr huw hne))

/-- Every vertex `w` in the descendant sector `hT.sector r v` of an increasing tree satisfies
`v ≤ w`, so `v` is the minimum element of `hT.sector r v`. -/
theorem IsOrderIncreasingTree.le_of_mem_sector {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r v w : V} (hr : ∀ x : V, r ≤ x) (hw : w ∈ hT.sector r v) : v ≤ w :=
  h.le_of_isAncestor hT hr (hT.mem_sector_iff.mp hw)

/-- In an increasing tree `T` with global minimum `r`, the subgraph induced on any descendant
sector `hT.sector r v` is an increasing tree (rooted at `v`). -/
theorem IsOrderIncreasingTree.induce_sector {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r : V} (hr : ∀ x : V, r ≤ x) (v : V) :
    (T.induce (hT.sector r v)).IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_uniquePath_isChain]
  have hTS : (T.induce (hT.sector r v)).IsTree := isTree_induce_sector_aux hT r v
  refine ⟨hTS, ⟨v, hT.self_mem_sector r v⟩, fun w ↦ ?_⟩
  have hmem : ∀ u ∈ (hT.uniquePath v w.val).support, u ∈ hT.sector r v :=
    fun u hu ↦ mem_sector_of_mem_uniquePath_support hT w.property hu
  have hp_eq : (hT.uniquePath v w.val).induce (hT.sector r v) hmem =
      hTS.uniquePath ⟨v, hT.self_mem_sector r v⟩ w :=
    hTS.uniquePath_eq_of_isPath (isPath_induce (hT.uniquePath_isPath v w.val) hmem)
  have hc : ((hTS.uniquePath ⟨v, hT.self_mem_sector r v⟩ w).support.map Subtype.val).IsChain
      (· < ·) := by
    rw [← hp_eq, support_induce_map_val]
    exact uniquePath_isChain_of_isAncestor h hT hr (hT.mem_sector_iff.mp w.property)
  exact List.isChain_of_isChain_map Subtype.val (fun _ _ hlt ↦ hlt) hc

/-- In an increasing tree `T` with global minimum `r`, for any non-root vertex `v ≠ r`, the
subgraph induced on the complement `(hT.sector r v)ᶜ` is an increasing tree (rooted at `r`). -/
theorem IsOrderIncreasingTree.induce_compl_sector {T : SimpleGraph V} (h : T.IsOrderIncreasingTree)
    (hT : T.IsTree) {r v : V} (hr : ∀ x : V, r ≤ x) (hv : v ≠ r) :
    (T.induce (hT.sector r v)ᶜ).IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_uniquePath_isChain]
  have hTSc : (T.induce (hT.sector r v)ᶜ).IsTree := isTree_induce_compl_sector_aux hT hv
  refine ⟨hTSc, ⟨r, hT.root_mem_compl_sector hv⟩, fun w ↦ ?_⟩
  have hmem : ∀ u ∈ (hT.uniquePath r w.val).support, u ∈ (hT.sector r v)ᶜ :=
    fun u hu ↦ mem_compl_sector_of_mem_uniquePath_support hT w.property hu
  have hp_eq : (hT.uniquePath r w.val).induce (hT.sector r v)ᶜ hmem =
      hTSc.uniquePath ⟨r, hT.root_mem_compl_sector hv⟩ w :=
    hTSc.uniquePath_eq_of_isPath (isPath_induce (hT.uniquePath_isPath r w.val) hmem)
  have hc : ((hTSc.uniquePath ⟨r, hT.root_mem_compl_sector hv⟩ w).support.map Subtype.val).IsChain
      (· < ·) := by
    rw [← hp_eq, support_induce_map_val]
    exact h.uniquePath_isChain hT hr w.val
  exact List.isChain_of_isChain_map Subtype.val (fun _ _ hlt ↦ hlt) hc

end IncreasingSector

section BundledIncreasingSector

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- For `T : IncreasingTree V` and `v : V`, `v` is the minimum element of its descendant sector
`T.2.isTree.sector (minVertex V) v`. -/
theorem IncreasingTree.le_of_mem_sector (T : IncreasingTree V) {v w : V}
    (hw : w ∈ T.property.isTree.sector (minVertex V) v) : v ≤ w :=
  T.property.le_of_mem_sector T.property.isTree minVertex_le hw

/-- For `T : IncreasingTree V` and `v : V`, the induced subgraph on
`T.2.isTree.sector (minVertex V) v` is an increasing tree. -/
theorem IncreasingTree.isOrderIncreasingTree_induce_sector (T : IncreasingTree V) (v : V) :
    (T.val.induce (T.property.isTree.sector (minVertex V) v)).IsOrderIncreasingTree :=
  T.property.induce_sector T.property.isTree minVertex_le v

/-- Bundled descendant subtree of `T : IncreasingTree V` rooted at `v : V`. -/
def IncreasingTree.induceSector (T : IncreasingTree V) (v : V) :
    IncreasingTree ↥(T.property.isTree.sector (minVertex V) v) :=
  ⟨T.val.induce (T.property.isTree.sector (minVertex V) v), T.isOrderIncreasingTree_induce_sector v⟩

@[simp, grind =]
theorem IncreasingTree.induceSector_val (T : IncreasingTree V) (v : V) :
    (T.induceSector v).val = T.val.induce (T.property.isTree.sector (minVertex V) v) := by rfl

/-- For `T : IncreasingTree V` and `v ≠ minVertex V`, `minVertex V` belongs to the complement
`(T.2.isTree.sector (minVertex V) v)ᶜ` and is its minimum element. -/
theorem IncreasingTree.minVertex_mem_compl_sector (T : IncreasingTree V) {v : V}
    (hv : v ≠ minVertex V) :
    minVertex V ∈ (T.property.isTree.sector (minVertex V) v)ᶜ :=
  T.property.isTree.root_mem_compl_sector hv

/-- For `T : IncreasingTree V` and `v ≠ minVertex V`, the induced subgraph on the complement
`(T.2.isTree.sector (minVertex V) v)ᶜ` is an increasing tree. -/
theorem IncreasingTree.isOrderIncreasingTree_induce_compl_sector (T : IncreasingTree V) {v : V}
    (hv : v ≠ minVertex V) :
    (T.val.induce (T.property.isTree.sector (minVertex V) v)ᶜ).IsOrderIncreasingTree :=
  T.property.induce_compl_sector T.property.isTree minVertex_le hv

/-- Bundled complement subtree of `T : IncreasingTree V` after excising the sector at
`v ≠ minVertex V`. -/
def IncreasingTree.induceComplSector (T : IncreasingTree V) {v : V} (hv : v ≠ minVertex V) :
    IncreasingTree ↥(T.property.isTree.sector (minVertex V) v)ᶜ :=
  ⟨T.val.induce (T.property.isTree.sector
      (minVertex V) v)ᶜ, T.isOrderIncreasingTree_induce_compl_sector hv⟩

@[simp, grind =]
theorem IncreasingTree.induceComplSector_val (T : IncreasingTree V) {v : V}
    (hv : v ≠ minVertex V) :
    (T.induceComplSector hv).val = T.val.induce (T.property.isTree.sector (minVertex V) v)ᶜ := by
        rfl

end BundledIncreasingSector

end SectorSubtrees

/-! ### 4. Small-Order and Separation Witnesses -/

section Witnesses

/-- On `Fin 2`, there is `(2 - 1)! = 1` increasing tree (`K₂`). -/
theorem fintypeCard_increasingTree_fin_two :
    Fintype.card (IncreasingTree (Fin 2)) = 1 := by
  rw [fintypeCard_increasingTree, Fintype.card_fin]; rfl

/-- On `Fin 2`, the unique tree `⊤` (`K₂`) is an increasing tree. -/
theorem isOrderIncreasingTree_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj]
  refine ⟨⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩, fun v ⟨u, hu⟩ ↦ ?_⟩
  fin_cases v
  · exact absurd hu (Fin.not_lt_zero u)
  · refine ⟨0, by simp [top_adj], fun w ⟨hw, _⟩ ↦ ?_⟩
    fin_cases w <;> simp_all

/-- On `Fin 3`, there are `(3 - 1)! = 2` increasing trees. -/
theorem fintypeCard_increasingTree_fin_three :
    Fintype.card (IncreasingTree (Fin 3)) = 2 := by
  rw [fintypeCard_increasingTree, Fintype.card_fin]; rfl

/-- Negative witness on `Fin 3`: the complete graph `⊤` (`K₃`) is not an increasing tree since
it is not a tree. -/
theorem not_isOrderIncreasingTree_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsOrderIncreasingTree := by
  intro h
  have hcard := h.isTree.card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard
  norm_num at hcard

/-- Non-increasing tree witness on `Fin 3`: the star centered at `2` (`0 - 2 - 1`) is a tree on
`Fin 3`, yet fails to be an increasing tree (`2` has two smaller neighbors `0` and `1`). -/
theorem isTree_and_not_isOrderIncreasingTree_star_two_fin_three :
    (starGraph (2 : Fin 3)).IsTree ∧ ¬ (starGraph (2 : Fin 3)).IsOrderIncreasingTree := by
  refine ⟨isTree_starGraph 2, fun h ↦ ?_⟩
  rw [isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj] at h
  obtain ⟨u, _, hu⟩ := h.2 2 ⟨0, by simp⟩
  have h0 : (0 : Fin 3) = u := hu 0 ⟨by simp, by simp⟩
  have h1 : (1 : Fin 3) = u := hu 1 ⟨by simp, by simp⟩
  exact absurd (h0.trans h1.symm) (by decide)

/-- Sharpness witness for `[Finite V]` in `isOrderIncreasingTree_tfae`: on the infinite linear order
`ℤ`, `SimpleGraph.hasse ℤ` is a tree satisfying the unique-smaller-neighbor condition, yet is not
an increasing tree since `ℤ` has no minimum vertex. -/
theorem hasse_int_unique_lt_adj_and_not_isOrderIncreasingTree :
    (hasse ℤ).IsTree ∧
      (∀ v : ℤ, (∃ u : ℤ, u < v) → ∃! u : ℤ, u < v ∧ (hasse ℤ).Adj u v) ∧
      ¬ (hasse ℤ).IsOrderIncreasingTree := by
  refine ⟨isTree_hasse_int, fun v _ ↦ ?_, ?_⟩
  · refine ⟨v - 1, ⟨by omega, hasse_int_adj_iff.mpr (Or.inl (by omega))⟩, fun u ⟨hlt, hadj⟩ ↦ ?_⟩
    rw [hasse_int_adj_iff] at hadj; omega
  · rintro ⟨_, r, hr, _⟩
    have hlt := hr (r - 1); omega

/-- Positive witness on `Fin 3`: the star centered at `0` (`starGraph 0`) is an increasing
tree. -/
theorem isOrderIncreasingTree_starGraph_fin_three :
    (starGraph (0 : Fin 3)).IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj]
  refine ⟨isTree_starGraph 0, fun v ⟨u, hu⟩ ↦ ?_⟩
  fin_cases v
  · exact absurd hu (Fin.not_lt_zero u)
  · refine ⟨0, by simp, fun w ⟨hwlt, hwadj⟩ ↦ ?_⟩
    fin_cases w <;> simp_all
  · refine ⟨0, by simp, fun w ⟨hwlt, hwadj⟩ ↦ ?_⟩
    fin_cases w <;> simp_all

/-- Positive witness on `Fin 3`: the increasing path `0 - 1 - 2` (`pathGraph 3`) is an
increasing tree. -/
theorem isOrderIncreasingTree_pathGraph_three :
    (pathGraph 3).IsOrderIncreasingTree := by
  rw [isOrderIncreasingTree_iff_isTree_and_existsUnique_lt_adj]
  refine ⟨isTree_pathGraph_add_one 2, fun v ⟨u, hu⟩ ↦ ?_⟩
  fin_cases v
  · exact absurd hu (Fin.not_lt_zero u)
  · refine ⟨0, by simp [pathGraph_adj], fun w ⟨hwlt, hwadj⟩ ↦ ?_⟩
    fin_cases w <;> simp_all [pathGraph_adj]
  · refine ⟨1, by simp [pathGraph_adj], fun w ⟨hwlt, hwadj⟩ ↦ ?_⟩
    fin_cases w <;> simp_all [pathGraph_adj]

end Witnesses

end SimpleGraph
