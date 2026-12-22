module

public import PaperLib.Combinatorics.LabeledTree.ForestHook
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rising-Factorial Hook-Length Formula for Rooted Forests and Labeled Trees

This module develops the finite carrier `SimpleGraph.RootedForest V` of rooted forests on a vertex
type `V`, its component-counting invariant `SimpleGraph.RootedForest.numComponents`, vertex-type
transport and disjoint-sum operations on rooted forests, and proves the tree hook-product identity
together with the rising-factorial hook-length formula for rooted forests over any characteristic
zero field (both in evaluation form and as a polynomial identity in `K[X]`).

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.RootedForest`, `SimpleGraph.instFintypeRootedForest`,
  `SimpleGraph.card_rootedForest`:
  finite subtype of rooted forests `(F, roots)` on `V`, with cardinality `(|V| + 1) ^ (|V| - 1)`.
* `SimpleGraph.IsRootedForest.rootsEquivConnectedComponent`,
  `SimpleGraph.RootedForest.numComponents`,
  `SimpleGraph.RootedForest.numComponents_eq_card_connectedComponent`:
  component count of a finite rooted forest and its equality with the number of connected
  components.
* `SimpleGraph.RootedForest.equivCongr`, `SimpleGraph.RootedForest.numComponents_equivCongr`,
  `SimpleGraph.RootedForest.hookLength_equivCongr`, `SimpleGraph.IsRootedForest.sum`,
  `SimpleGraph.RootedForest.sum`, `SimpleGraph.IsRootedForest.hookLength_sum_inl`,
  `SimpleGraph.IsRootedForest.hookLength_sum_inr`, `SimpleGraph.RootedForest.numComponents_sum`:
  bijective transport and disjoint sum of rooted forests and compatibility with hook lengths and
  component counts.
* `SimpleGraph.sum_isTree_prod_inv_hookLength_root`,
  `SimpleGraph.sum_isTree_prod_inv_hookLength`:
  labeled-tree inverse hook-product identities summing to `|V|⁻¹ * (|V| - 1)!` at a fixed root and
  `(|V| - 1)!` across all roots.
* `SimpleGraph.sum_rootedForest_pow_numComponents_prod_inv_hookLength`,
  `SimpleGraph.sum_rootedForest_prod_inv_hookLength`,
  `SimpleGraph.sum_rootedForest_C_prod_inv_hookLength_mul_X_pow`:
  rising-factorial hook-length identity `∑ F, z ^ comp(F) * ∏ v, h_F(v)⁻¹ = ∏ j < |V|, (z + j)`,
  its `z = 1` specialization `|V|!`, and the corresponding identity in `Polynomial K`.

## References

* John Irving, Amarpreet Rattan, *$k$-Factorizations of the full cycle and generalized Mahonian
  statistics on $k$-forests*, arXiv:2110.13906 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v

/-! ### 1. Finite Rooted Forests, Component Count, Transport, and Disjoint Sum -/

section CarrierAndSum

/-- The type of rooted forests `(F, roots)` on vertex type `V`, packaged as the subtype of pairs
`p : SimpleGraph V × Set V` satisfying `p.1.IsRootedForest p.2`. -/
abbrev RootedForest (V : Type*) : Type _ :=
  {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2}

/-- Finite type instance on `SimpleGraph.RootedForest V` for any finite vertex type `V`. -/
noncomputable instance instFintypeRootedForest {V : Type*} [Fintype V] :
    Fintype (RootedForest V) := by
  classical
  let toPred : RootedForest V → (V → V → Bool) × (V → Bool) :=
    fun F ↦ (fun x y ↦ decide (F.val.1.Adj x y), fun x ↦ decide (x ∈ F.val.2))
  have hinj : Function.Injective toPred := by
    intro F₁ F₂ h
    apply Subtype.ext
    apply Prod.ext
    · ext x y
      simpa [toPred] using congrFun (congrFun (congrArg Prod.fst h) x) y
    · ext x
      simpa [toPred] using congrFun (congrArg Prod.snd h) x
  exact Fintype.ofInjective toPred hinj

/-- Canonical bijection between the root set `roots` of a rooted forest `(F, roots)` and its
connected components `F.ConnectedComponent`. -/
noncomputable def IsRootedForest.rootsEquivConnectedComponent {V : Type*} {F : SimpleGraph V}
    {roots : Set V} (hF : F.IsRootedForest roots) :
    roots ≃ F.ConnectedComponent where
  toFun r := F.connectedComponentMk r.val
  invFun c := ⟨(hF.existsUnique_root c).choose, (hF.existsUnique_root c).choose_spec.1.1⟩
  left_inv r := Subtype.ext
    ((hF.existsUnique_root
        (F.connectedComponentMk r.val)).choose_spec.2 r.val ⟨r.property, rfl⟩).symm
  right_inv c := (hF.existsUnique_root c).choose_spec.1.2

/-- The number of connected components (equivalently, chosen roots) of a finite rooted forest
`F : RootedForest V`. -/
noncomputable def RootedForest.numComponents {V : Type*} [Fintype V]
    (F : RootedForest V) : ℕ := by
  classical
  exact (Finset.univ.filter (· ∈ F.val.2)).card

/-- Definitional characterization of `SimpleGraph.RootedForest.numComponents`. -/
theorem RootedForest.numComponents_def {V : Type*} [Fintype V] (F : RootedForest V)
    [DecidablePred (· ∈ F.val.2)] :
    F.numComponents = (Finset.univ.filter (· ∈ F.val.2)).card := by
  unfold RootedForest.numComponents
  congr 1
  ext x
  simp

/-- The component count `F.numComponents` equals `Fintype.card F.1.1.ConnectedComponent`. -/
theorem RootedForest.numComponents_eq_card_connectedComponent {V : Type*} [Fintype V]
    (F : RootedForest V) [Fintype F.val.1.ConnectedComponent] :
    F.numComponents = Fintype.card F.val.1.ConnectedComponent := by
  classical
  rw [F.numComponents_def, ← Fintype.card_coe]
  let eRoots : {x : V // x ∈ Finset.univ.filter (· ∈ F.val.2)} ≃ F.val.2 :=
    Equiv.subtypeEquivRight (by simp)
  exact Fintype.card_congr (eRoots.trans F.property.rootsEquivConnectedComponent)

private def comapEquivIso {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂) (G : SimpleGraph V₁) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp

/-- Transport `SimpleGraph.RootedForest` along an equivalence of vertex types `e : V₁ ≃ V₂`. -/
def RootedForest.equivCongr {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂) :
    RootedForest V₁ ≃ RootedForest V₂ where
  toFun F := ⟨(F.val.1.comap e.symm, {w : V₂ | e.symm w ∈ F.val.2}),
    F.property.map_iso (comapEquivIso e F.val.1) (by
      ext w
      simp [comapEquivIso])⟩
  invFun F := ⟨(F.val.1.comap e, {u : V₁ | e u ∈ F.val.2}),
    F.property.map_iso (comapEquivIso e.symm F.val.1) (by
      ext u
      simp [comapEquivIso])⟩
  left_inv F := by
    apply Subtype.ext
    apply Prod.ext
    · ext a b
      simp
    · ext a
      simp
  right_inv F := by
    apply Subtype.ext
    apply Prod.ext
    · ext a b
      simp
    · ext a
      simp

@[simp]
theorem RootedForest.equivCongr_graph {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂)
    (F : RootedForest V₁) :
    (RootedForest.equivCongr e F).val.1 = F.val.1.comap e.symm := by
  unfold RootedForest.equivCongr
  rfl

@[simp]
theorem RootedForest.mem_equivCongr_roots {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂)
    (F : RootedForest V₁) (w : V₂) :
    w ∈ (RootedForest.equivCongr e F).val.2 ↔ e.symm w ∈ F.val.2 := by
  unfold RootedForest.equivCongr
  rfl

private lemma reachable_equivCongr {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂)
    (F : RootedForest V₁) (x y : V₂) :
    (RootedForest.equivCongr e F).val.1.Reachable x y ↔
        F.val.1.Reachable (e.symm x) (e.symm y) := by
  rw [RootedForest.equivCongr_graph]
  constructor
  · intro h
    exact h.map ⟨e.symm, fun hab ↦ hab⟩
  · intro h
    have h1 := h.map (comapEquivIso e F.val.1).toHom
    change (F.val.1.comap e.symm).Reachable (e (e.symm x)) (e (e.symm y)) at h1
    simpa only [Equiv.apply_symm_apply] using h1

/-- `RootedForest.equivCongr` preserves `RootedForest.numComponents`. -/
theorem RootedForest.numComponents_equivCongr {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂) (F : RootedForest V₁) :
    (RootedForest.equivCongr e F).numComponents = F.numComponents := by
  classical
  rw [RootedForest.numComponents_def, RootedForest.numComponents_def]
  refine Finset.card_equiv e.symm fun w ↦ ?_
  simp

/-- `RootedForest.equivCongr` preserves hook lengths. -/
theorem RootedForest.hookLength_equivCongr {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂) (F : RootedForest V₁) (u : V₁) :
    (RootedForest.equivCongr e F).property.hookLength (e u) = F.property.hookLength u :=
  F.property.hookLength_iso (RootedForest.equivCongr e F).property
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [RootedForest.equivCongr_graph]
        simp }
    (fun v ↦ by simp) u

private def walkSumInl {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    ∀ {a b : V}, (G₁ ⊕g G₂).Walk (.inl a) (.inl b) → G₁.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons (v := .inl _) h rest => .cons h (walkSumInl rest)
  | _, _, .cons (v := .inr _) h _ => nomatch h

private lemma map_walkSumInl {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    ∀ {a b : V} (p : (G₁ ⊕g G₂).Walk (.inl a) (.inl b)),
      (walkSumInl p).map (Embedding.sumInl (G := G₁) (H := G₂)).toHom = p
  | _, _, .nil => by
    unfold walkSumInl
    rfl
  | _, _, .cons (v := .inl _) h rest => by
    unfold walkSumInl
    exact congrArg (Walk.cons h) (map_walkSumInl rest)
  | _, _, .cons (v := .inr _) h _ => nomatch h

private def walkSumInr {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    ∀ {a b : W}, (G₁ ⊕g G₂).Walk (.inr a) (.inr b) → G₂.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons (v := .inr _) h rest => .cons h (walkSumInr rest)
  | _, _, .cons (v := .inl _) h _ => nomatch h

private lemma map_walkSumInr {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} :
    ∀ {a b : W} (p : (G₁ ⊕g G₂).Walk (.inr a) (.inr b)),
      (walkSumInr p).map (Embedding.sumInr (G := G₁) (H := G₂)).toHom = p
  | _, _, .nil => by
    unfold walkSumInr
    rfl
  | _, _, .cons (v := .inr _) h rest => by
    unfold walkSumInr
    exact congrArg (Walk.cons h) (map_walkSumInr rest)
  | _, _, .cons (v := .inl _) h _ => nomatch h

private lemma reachable_sum_inl_iff {V : Type u} {W : Type v} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (a b : V) :
    (G₁ ⊕g G₂).Reachable (.inl a) (.inl b) ↔ G₁.Reachable a b :=
  ⟨fun ⟨p⟩ ↦ ⟨walkSumInl p⟩, fun h ↦ h.map Embedding.sumInl.toHom⟩

private lemma reachable_sum_inr_iff {V : Type u} {W : Type v} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (a b : W) :
    (G₁ ⊕g G₂).Reachable (.inr a) (.inr b) ↔ G₂.Reachable a b :=
  ⟨fun ⟨p⟩ ↦ ⟨walkSumInr p⟩, fun h ↦ h.map Embedding.sumInr.toHom⟩

private lemma dist_sum_inl_of_reachable {V : Type u} {W : Type v} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {a b : V} (hr : G₁.Reachable a b) :
    (G₁ ⊕g G₂).dist (.inl a) (.inl b) = G₁.dist a b := by
  obtain ⟨p, _, hp⟩ := hr.exists_path_of_dist
  obtain ⟨q, _, hq⟩ := (hr.map (Embedding.sumInl (G := G₁) (H := G₂)).toHom).exists_path_of_dist
  apply le_antisymm
  · calc
      (G₁ ⊕g G₂).dist (.inl a) (.inl b) ≤ (p.map Embedding.sumInl.toHom).length :=
        dist_le (p.map Embedding.sumInl.toHom)
      _ = G₁.dist a b := by rw [Walk.length_map, hp]
  · calc
      G₁.dist a b ≤ (walkSumInl q).length := dist_le (walkSumInl q)
      _ = (G₁ ⊕g G₂).dist (.inl a) (.inl b) := by
        have hlen := congrArg Walk.length (map_walkSumInl q)
        rw [Walk.length_map] at hlen
        exact hlen.trans hq

/-- The disjoint sum `G₁ ⊕g G₂` of two rooted forests `(G₁, R₁)` and `(G₂, R₂)` is a rooted forest
with root set `Sum.inl '' R₁ ∪ Sum.inr '' R₂`. -/
theorem IsRootedForest.sum {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {R₁ : Set V} {R₂ : Set W} (h₁ : G₁.IsRootedForest R₁) (h₂ : G₂.IsRootedForest R₂) :
    (G₁ ⊕g G₂).IsRootedForest (Sum.inl '' R₁ ∪ Sum.inr '' R₂) := by
  refine ⟨?_, fun c ↦ ?_⟩
  · rintro (a | b) p hp
    · have hp' : ((walkSumInl p).map (Embedding.sumInl (G := G₁) (H := G₂)).toHom).IsCycle := by
        rwa [map_walkSumInl p]
      exact h₁.isAcyclic (walkSumInl p)
        ((Walk.isCycle_map_iff_of_injective
          (Embedding.sumInl (G := G₁) (H := G₂)).injective).mp hp')
    · have hp' : ((walkSumInr p).map (Embedding.sumInr (G := G₁) (H := G₂)).toHom).IsCycle := by
        rwa [map_walkSumInr p]
      exact h₂.isAcyclic (walkSumInr p)
        ((Walk.isCycle_map_iff_of_injective
          (Embedding.sumInr (G := G₁) (H := G₂)).injective).mp hp')
  · obtain ⟨a | b, rfl⟩ := Quot.exists_rep c
    · obtain ⟨r₁, ⟨hr₁, hcc₁⟩, huniq₁⟩ := h₁.existsUnique_root (G₁.connectedComponentMk a)
      have hreach₁ : G₁.Reachable r₁ a := ConnectedComponent.exact hcc₁
      refine ⟨.inl r₁, ⟨Or.inl ⟨r₁, hr₁, rfl⟩,
        ConnectedComponent.sound ((reachable_sum_inl_iff r₁ a).mpr hreach₁)⟩, ?_⟩
      rintro (y₁ | y₂) ⟨hy_mem, hy_cc⟩
      · have hy₁ : y₁ ∈ R₁ := by simpa using hy_mem
        have hy_r : G₁.Reachable y₁ a :=
          (reachable_sum_inl_iff y₁ a).mp (ConnectedComponent.exact hy_cc)
        exact congrArg Sum.inl (huniq₁ y₁ ⟨hy₁, ConnectedComponent.sound hy_r⟩)
      · exact (not_reachable_sum_inl_inr a y₂ (ConnectedComponent.exact hy_cc).symm).elim
    · obtain ⟨r₂, ⟨hr₂, hcc₂⟩, huniq₂⟩ := h₂.existsUnique_root (G₂.connectedComponentMk b)
      have hreach₂ : G₂.Reachable r₂ b := ConnectedComponent.exact hcc₂
      refine ⟨.inr r₂, ⟨Or.inr ⟨r₂, hr₂, rfl⟩,
        ConnectedComponent.sound ((reachable_sum_inr_iff r₂ b).mpr hreach₂)⟩, ?_⟩
      rintro (y₁ | y₂) ⟨hy_mem, hy_cc⟩
      · exact (not_reachable_sum_inl_inr y₁ b (ConnectedComponent.exact hy_cc)).elim
      · have hy₂ : y₂ ∈ R₂ := by simpa using hy_mem
        have hy_r : G₂.Reachable y₂ b :=
          (reachable_sum_inr_iff y₂ b).mp (ConnectedComponent.exact hy_cc)
        exact congrArg Sum.inr (huniq₂ y₂ ⟨hy₂, ConnectedComponent.sound hy_r⟩)

/-- Disjoint sum of two rooted forests `F₁ : RootedForest V` and `F₂ : RootedForest W` on
`V ⊕ W`. -/
def RootedForest.sum {V : Type u} {W : Type v} (F₁ : RootedForest V) (F₂ : RootedForest W) :
    RootedForest (V ⊕ W) :=
  ⟨(F₁.val.1 ⊕g F₂.val.1, Sum.inl '' F₁.val.2 ∪ Sum.inr '' F₂.val.2), F₁.property.sum F₂.property⟩

private lemma forestParent_sum_inl {V : Type u} {W : Type v} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {R₁ : Set V} {R₂ : Set W}
    (h₁ : G₁.IsRootedForest R₁) (h₂ : G₂.IsRootedForest R₂) (a : V) :
    (h₁.sum h₂).forestParent (.inl a) = .inl (h₁.forestParent a) := by
  let hS := h₁.sum h₂
  have hroot : hS.rootOf (.inl a) = .inl (h₁.rootOf a) := by
    have hmem : (.inl (h₁.rootOf a) : V ⊕ W) ∈ Sum.inl '' R₁ ∪ Sum.inr '' R₂ :=
      Or.inl ⟨h₁.rootOf a, h₁.rootOf_mem_roots a, rfl⟩
    have hreach : (G₁ ⊕g G₂).Reachable (.inl (h₁.rootOf a)) (.inl a) :=
      (reachable_sum_inl_iff _ _).mpr (h₁.reachable_rootOf a).symm
    exact ((hS.existsUnique_root ((G₁ ⊕g G₂).connectedComponentMk (.inl a))).choose_spec.2
      (.inl (h₁.rootOf a)) ⟨hmem, ConnectedComponent.sound hreach⟩).symm
  by_cases ha : a ∈ R₁
  · have haS : (.inl a : V ⊕ W) ∈ Sum.inl '' R₁ ∪ Sum.inr '' R₂ := Or.inl ⟨a, ha, rfl⟩
    rw [hS.forestParent_of_mem_roots haS, h₁.forestParent_of_mem_roots ha]
  · have haS : (.inl a : V ⊕ W) ∉ Sum.inl '' R₁ ∪ Sum.inr '' R₂ := by simp [ha]
    have hne : (.inl a : V ⊕ W) ≠ hS.rootOf (.inl a) :=
      fun h ↦ haS (h ▸ hS.rootOf_mem_roots (.inl a))
    refine (hS.forestParent_eq_iff (.inl a) (.inl (h₁.forestParent a))).mpr
      (Or.inr ⟨hne, sum_adj_inl.mpr (h₁.adj_forestParent_of_notMem_roots ha), ?_⟩)
    have hr_p : G₁.Reachable (h₁.forestParent a) (h₁.rootOf a) :=
      (h₁.adj_forestParent_of_notMem_roots ha).symm.reachable.trans (h₁.reachable_rootOf a)
    rw [hroot, dist_sum_inl_of_reachable hr_p,
      dist_sum_inl_of_reachable (h₁.reachable_rootOf a)]
    have := h₁.dist_forestParent_add_one ha
    omega

/-- Hook lengths on the left summand of `h₁.sum h₂` agree with hook lengths in `h₁`. -/
theorem IsRootedForest.hookLength_sum_inl {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {R₁ : Set V} {R₂ : Set W}
    (h₁ : G₁.IsRootedForest R₁) (h₂ : G₂.IsRootedForest R₂) (a : V) :
    (h₁.sum h₂).hookLength (.inl a) = h₁.hookLength a := by
  let hS := h₁.sum h₂
  have hiter_inl : ∀ (k : ℕ) (x : V),
      (hS.forestParent)^[k] (.inl x) = .inl ((h₁.forestParent)^[k] x) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        forestParent_sum_inl h₁ h₂]
  have hpar_inr : ∀ y : W, ∃ y' : W, hS.forestParent (.inr y) = .inr y' := fun y ↦ by
    by_cases hy : (.inr y : V ⊕ W) ∈ Sum.inl '' R₁ ∪ Sum.inr '' R₂
    · exact ⟨y, hS.forestParent_of_mem_roots hy⟩
    · have hadj := hS.adj_forestParent_of_notMem_roots hy
      rcases h : hS.forestParent (.inr y) with x' | y'
      · rw [h] at hadj; exact (not_adj_sum_inl_inr x' y hadj.symm).elim
      · exact ⟨y', rfl⟩
  have hiter_inr : ∀ (k : ℕ) (y : W), ∃ y' : W, (hS.forestParent)^[k] (.inr y) = .inr y' := by
    intro k y
    induction k with
    | zero => exact ⟨y, rfl⟩
    | succ k ih =>
      obtain ⟨y₁, hy₁⟩ := ih
      rw [Function.iterate_succ_apply', hy₁]
      exact hpar_inr y₁
  rw [hookLength_def, hookLength_def]
  refine (Finset.card_bij (fun x _ ↦ (.inl x : V ⊕ W)) ?_ ?_ ?_).symm
  · intro x hx
    rw [mem_hook, isAncestor_iff] at hx ⊢
    rcases hx with ⟨k, rfl⟩
    exact ⟨k, hiter_inl k x⟩
  · intro _ _ _ _ h
    exact Sum.inl.inj h
  · rintro (x | y) hx
    · rw [mem_hook, isAncestor_iff] at hx
      rcases hx with ⟨k, hk⟩
      rw [hiter_inl k x] at hk
      exact ⟨x, (h₁.mem_hook a x).mpr ((h₁.isAncestor_iff a x).mpr ⟨k, Sum.inl.inj hk⟩), rfl⟩
    · rw [mem_hook, isAncestor_iff] at hx
      rcases hx with ⟨k, hk⟩
      obtain ⟨y', hy'⟩ := hiter_inr k y
      rw [hy'] at hk
      cases hk

/-- Hook lengths on the right summand of `h₁.sum h₂` agree with hook lengths in `h₂`. -/
theorem IsRootedForest.hookLength_sum_inr {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {R₁ : Set V} {R₂ : Set W}
    (h₁ : G₁.IsRootedForest R₁) (h₂ : G₂.IsRootedForest R₂) (b : W) :
    (h₁.sum h₂).hookLength (.inr b) = h₂.hookLength b := by
  have hcomm : (h₁.sum h₂).hookLength (.inr b) = (h₂.sum h₁).hookLength (.inl b) :=
    (h₂.sum h₁).hookLength_iso (h₁.sum h₂) Iso.sumComm
      (by rintro (x | y) <;> simp) (.inl b)
  exact hcomm.trans (h₂.hookLength_sum_inl h₁ b)

/-- `RootedForest.numComponents` is additive under `RootedForest.sum`. -/
@[simp]
theorem RootedForest.numComponents_sum {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (F₁ : RootedForest V) (F₂ : RootedForest W) :
    (F₁.sum F₂).numComponents = F₁.numComponents + F₂.numComponents := by
  classical
  rw [RootedForest.numComponents_def, RootedForest.numComponents_def,
    RootedForest.numComponents_def]
  have hmap :
      (Finset.univ : Finset (V ⊕ W)).filter (· ∈ (F₁.sum F₂).val.2) =
        ((Finset.univ.filter (· ∈ F₁.val.2)).map Function.Embedding.inl) ∪
          ((Finset.univ.filter (· ∈ F₂.val.2)).map Function.Embedding.inr) := by
    ext (a | b) <;> simp [RootedForest.sum]
  have hdisj :
      Disjoint ((Finset.univ.filter (· ∈ F₁.val.2)).map Function.Embedding.inl)
        ((Finset.univ.filter (· ∈ F₂.val.2)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_map.mp hz₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hz₂ with ⟨b, _, hb⟩
    cases hb
  rw [hmap, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- The number of rooted forests on a finite vertex type `V` of cardinality `n = Fintype.card V`
equals `(n + 1) ^ (n - 1)`. -/
theorem card_rootedForest (V : Type*) [Fintype V] :
    Fintype.card (RootedForest V) = (Fintype.card V + 1) ^ (Fintype.card V - 1) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr rootedForestEquivTreeOption,
    natCard_isTree (Option V), Nat.card_eq_fintype_card, Fintype.card_option]
  rfl

end CarrierAndSum

/-! ### 2. Tree Reduction and Component Decomposition of Rooted Forests -/

section Decompositions

private def optComplEquiv {V : Type u} [DecidableEq V] (r : V) :
    Option {v : V // v ≠ r} ≃ V where
  toFun
    | none => r
    | some v => v.val
  invFun u := if h : u = r then none else some ⟨u, h⟩
  left_inv
    | none => by simp
    | some ⟨v, hv⟩ => by simp [hv]
  right_inv u := by
    by_cases h : u = r
    · subst h; simp
    · simp [h]

private lemma isTree_comap_equiv {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂)
    {T : SimpleGraph V₁} (hT : T.IsTree) : (T.comap e.symm).IsTree := by
  let φ := comapEquivIso e T
  obtain ⟨v₁⟩ := hT.connected.nonempty
  have _ : Nonempty V₂ := ⟨e v₁⟩
  refine ⟨⟨fun x y ↦ ?_⟩, fun x c hc ↦ ?_⟩
  · have hr := hT.connected (e.symm x) (e.symm y)
    simpa [φ, comapEquivIso] using hr.map φ.toHom
  · exact hT.isAcyclic (c.map φ.symm.toHom) (hc.map φ.symm.injective)

private noncomputable def rootedForestComplEquivTree {V : Type u} [DecidableEq V] (r : V) :
    RootedForest {v : V // v ≠ r} ≃ {T : SimpleGraph V // T.IsTree} :=
  rootedForestEquivTreeOption.trans
    { toFun := fun T ↦
        ⟨T.val.comap (optComplEquiv r).symm, isTree_comap_equiv (optComplEquiv r) T.property⟩
      invFun := fun T ↦
        ⟨T.val.comap (optComplEquiv r), isTree_comap_equiv (optComplEquiv r).symm T.property⟩
      left_inv := fun T ↦ Subtype.ext (by ext a b; simp)
      right_inv := fun T ↦ Subtype.ext (by ext a b; simp) }

private lemma sum_isTree_prod_inv_hookLength_root_eq {V : Type u} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [Fintype {T : SimpleGraph V // T.IsTree}] (r : V) :
    ∑ T : {T : SimpleGraph V // T.IsTree},
      ∏ v : V, ((T.property.isRootedForest_singleton r).hookLength v : K)⁻¹ =
    (Fintype.card V : K)⁻¹ *
      ∑ F' : RootedForest {v : V // v ≠ r},
        ∏ x : {v : V // v ≠ r}, (F'.property.hookLength x : K)⁻¹ := by
  rw [← (rootedForestComplEquivTree r).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  let T₀ := rootedForestEquivTreeOption F'
  let T := rootedForestComplEquivTree r F'
  let φ : T₀.val ≃g T.val := comapEquivIso (optComplEquiv r) T₀.val
  have hroots : ∀ z : Option {v : V // v ≠ r},
      φ z ∈ ({r} : Set V) ↔ z ∈ ({none} : Set (Option {v : V // v ≠ r})) := by
    rintro (_ | ⟨v, hv⟩)
    · have h1 : φ none = r := rfl
      simp [h1]
    · have h1 : φ (some ⟨v, hv⟩) = v := rfl
      simp [h1, hv]
  rw [← (optComplEquiv r).prod_comp, Fintype.prod_option]
  have hnone :
      (T.property.isRootedForest_singleton r).hookLength (optComplEquiv r none) = Fintype.card V :=
    T.property.hookLength_singleton_root r
  have hsome : ∀ x : {v : V // v ≠ r},
      (T.property.isRootedForest_singleton r).hookLength (optComplEquiv r (some x)) =
        F'.property.hookLength x := fun x ↦ by
    have hiso := (T₀.property.isRootedForest_singleton none).hookLength_iso
      (T.property.isRootedForest_singleton r) φ hroots (some x)
    exact hiso.trans (F'.property.hookLength_optionTree_some x)
  rw [hnone]
  congr 1
  exact Finset.prod_congr rfl fun x _ ↦ by rw [hsome x]

private lemma walk_sum_no_cross {A B : Type u} {G : SimpleGraph (A ⊕ B)}
    (hcross : ∀ (a : A) (b : B), ¬ G.Adj (.inl a) (.inr b)) :
    ∀ {x y : A ⊕ B}, G.Walk x y →
      (∃ a₁ a₂ : A, x = .inl a₁ ∧ y = .inl a₂ ∧ (G.comap Sum.inl).Reachable a₁ a₂) ∨
        (∃ b₁ b₂ : B, x = .inr b₁ ∧ y = .inr b₂ ∧ (G.comap Sum.inr).Reachable b₁ b₂)
  | .inl a, _, .nil => Or.inl ⟨a, a, rfl, rfl, Reachable.refl a⟩
  | .inr b, _, .nil => Or.inr ⟨b, b, rfl, rfl, Reachable.refl b⟩
  | .inl a₁, _, .cons (v := .inl a₂) huv rest => by
    rcases walk_sum_no_cross hcross rest with ⟨_, a₃, h1, rfl, hr⟩ | ⟨_, _, h1, _⟩
    · cases h1
      exact Or.inl ⟨a₁, a₃, rfl, rfl, (Adj.reachable (G := G.comap Sum.inl) huv).trans hr⟩
    · cases h1
  | .inl a₁, _, .cons (v := .inr b₂) huv _ => (hcross a₁ b₂ huv).elim
  | .inr b₁, _, .cons (v := .inl a₂) huv _ => (hcross a₂ b₁ huv.symm).elim
  | .inr b₁, _, .cons (v := .inr b₂) huv rest => by
    rcases walk_sum_no_cross hcross rest with ⟨_, _, h1, _⟩ | ⟨_, b₃, h1, rfl, hr⟩
    · cases h1
    · cases h1
      exact Or.inr ⟨b₁, b₃, rfl, rfl, (Adj.reachable (G := G.comap Sum.inr) huv).trans hr⟩

private lemma reachable_sum_no_cross {A B : Type u} {G : SimpleGraph (A ⊕ B)}
    (hcross : ∀ (a : A) (b : B), ¬ G.Adj (.inl a) (.inr b))
    {x y : A ⊕ B} (h : G.Reachable x y) :
    (∃ a₁ a₂ : A, x = .inl a₁ ∧ y = .inl a₂ ∧ (G.comap Sum.inl).Reachable a₁ a₂) ∨
      (∃ b₁ b₂ : B, x = .inr b₁ ∧ y = .inr b₂ ∧ (G.comap Sum.inr).Reachable b₁ b₂) := by
  rcases h with ⟨w⟩
  exact walk_sum_no_cross hcross w

private noncomputable def sumCompInlEquiv {A B : Type u} (u₀ : A) :
    {F : RootedForest (A ⊕ B) //
      ∀ z : A ⊕ B, F.val.1.Reachable (.inl u₀) z ↔ ∃ a : A, z = .inl a} ≃
    ({T : SimpleGraph A // T.IsTree} × A) × RootedForest B where
  toFun := fun ⟨F, hcomp⟩ ↦
    have hcross : ∀ (a : A) (b : B), ¬ F.val.1.Adj (.inl a) (.inr b) := fun a b hadj ↦ by
      have hr : F.val.1.Reachable (.inl u₀) (.inr b) :=
        ((hcomp (.inl a)).mpr ⟨a, rfl⟩).trans hadj.reachable
      obtain ⟨a', ha'⟩ := (hcomp (.inr b)).mp hr
      cases ha'
    have hT : (F.val.1.comap Sum.inl).IsTree := by
      have _ : Nonempty A := ⟨u₀⟩
      refine ⟨⟨fun a₁ a₂ ↦ ?_⟩, F.property.isAcyclic.of_comap ⟨Sum.inl, Sum.inl_injective⟩⟩
      have hr : F.val.1.Reachable (.inl a₁) (.inl a₂) :=
        ((hcomp (.inl a₁)).mpr ⟨a₁, rfl⟩).symm.trans ((hcomp (.inl a₂)).mpr ⟨a₂, rfl⟩)
      rcases reachable_sum_no_cross hcross hr with ⟨_, _, h1, h2, hrA⟩ | ⟨_, _, h1, _⟩
      · cases h1; cases h2; exact hrA
      · cases h1
    have hrA_ex : ∃ r : A, F.property.rootOf (.inl u₀) = .inl r := by
      obtain ⟨r, hr⟩ :=
          (hcomp (F.property.rootOf (.inl u₀))).mp (F.property.reachable_rootOf (.inl u₀))
      exact ⟨r, hr⟩
    have hFB : (F.val.1.comap Sum.inr).IsRootedForest {b : B | .inr b ∈ F.val.2} := by
      refine ⟨F.property.isAcyclic.of_comap ⟨Sum.inr, Sum.inr_injective⟩, fun c ↦ ?_⟩
      obtain ⟨b, rfl⟩ := Quot.exists_rep c
      obtain ⟨r, ⟨hr_mem, hr_cc⟩, hr_uniq⟩ :=
        F.property.existsUnique_root (F.val.1.connectedComponentMk (.inr b))
      rcases r with a | rB
      · exfalso
        rcases reachable_sum_no_cross hcross (ConnectedComponent.exact hr_cc) with
          ⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _⟩
        · cases h2
        · cases h1
      · rcases reachable_sum_no_cross hcross (ConnectedComponent.exact hr_cc) with
          ⟨_, _, h1, _⟩ | ⟨_, _, h1, h2, hrB⟩
        · cases h1
        · cases h1; cases h2
          refine ⟨rB, ⟨hr_mem, ConnectedComponent.sound hrB⟩, fun y ⟨hy_mem, hy_cc⟩ ↦ ?_⟩
          have hyF : F.val.1.Reachable (.inr y) (.inr b) :=
            (ConnectedComponent.exact hy_cc).map ⟨Sum.inr, fun h ↦ h⟩
          exact Sum.inr.inj (hr_uniq (.inr y) ⟨hy_mem, ConnectedComponent.sound hyF⟩)
    ((⟨F.val.1.comap Sum.inl, hT⟩, hrA_ex.choose),
      ⟨(F.val.1.comap Sum.inr, {b : B | .inr b ∈ F.val.2}), hFB⟩)
  invFun := fun ⟨⟨T, rA⟩, FB⟩ ↦
    ⟨RootedForest.sum ⟨(T.val, {rA}), T.property.isRootedForest_singleton rA⟩ FB, fun z ↦ by
      rcases z with a | b
      · refine ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ?_⟩
        exact (reachable_sum_inl_iff u₀ a).mpr (T.property.connected u₀ a)
      · refine ⟨fun hr ↦ (not_reachable_sum_inl_inr u₀ b hr).elim, ?_⟩
        rintro ⟨a, ha⟩
        cases ha⟩
  left_inv := fun ⟨F, hcomp⟩ ↦ by
    have hcross : ∀ (a : A) (b : B), ¬ F.val.1.Adj (.inl a) (.inr b) := fun a b hadj ↦ by
      obtain ⟨a', ha'⟩ :=
        (hcomp (.inr b)).mp (((hcomp (.inl a)).mpr ⟨a, rfl⟩).trans hadj.reachable)
      cases ha'
    have hrA_ex : ∃ r : A, F.property.rootOf (.inl u₀) = .inl r :=
      (hcomp (F.property.rootOf (.inl u₀))).mp (F.property.reachable_rootOf (.inl u₀))
    have hrA_spec : F.property.rootOf (.inl u₀) = .inl hrA_ex.choose := hrA_ex.choose_spec
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · ext (a₁ | b₁) (a₂ | b₂)
      · rfl
      · exact iff_of_false (not_adj_sum_inl_inr a₁ b₂) (hcross a₁ b₂)
      · exact iff_of_false
          (fun h ↦ not_adj_sum_inl_inr a₂ b₁ h.symm) (fun h ↦ hcross a₂ b₁ h.symm)
      · rfl
    · ext (a | b)
      · simp only [RootedForest.sum, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
          Sum.inl.injEq, exists_eq_left, reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · rintro rfl
          exact hrA_spec ▸ F.property.rootOf_mem_roots (.inl u₀)
        · intro ha_mem
          have hr_a : F.val.1.Reachable (.inl a) (.inl u₀) :=
            ((hcomp (.inl a)).mpr ⟨a, rfl⟩).symm
          have h1 := (F.property.existsUnique_root (F.val.1.connectedComponentMk
              (.inl u₀))).choose_spec.2
            (.inl a) ⟨ha_mem, ConnectedComponent.sound hr_a⟩
          exact (Sum.inl.inj (h1.trans hrA_spec)).symm
      · simp [RootedForest.sum]
  right_inv := fun ⟨⟨T, rA⟩, FB⟩ ↦ by
    ext : 1
    · ext : 1
      · apply Subtype.ext
        ext a₁ a₂
        simp [RootedForest.sum]
      · let hS := (T.property.isRootedForest_singleton rA).sum FB.property
        have hr_eq : hS.rootOf (.inl u₀) = .inl rA := by
          have hmem : (.inl rA : A ⊕ B) ∈ Sum.inl '' ({rA} : Set A) ∪ Sum.inr '' FB.val.2 :=
            Or.inl ⟨rA, rfl, rfl⟩
          have hreach : (T.val ⊕g FB.val.1).Reachable (.inl rA) (.inl u₀) :=
            (reachable_sum_inl_iff rA u₀).mpr (T.property.connected rA u₀)
          let cc := (T.val ⊕g FB.val.1).connectedComponentMk (.inl u₀)
          exact ((hS.existsUnique_root cc).choose_spec.2
            (.inl rA) ⟨hmem, ConnectedComponent.sound hreach⟩).symm
        have hex : ∃ r : A, hS.rootOf (.inl u₀) = .inl r := ⟨rA, hr_eq⟩
        exact Sum.inl.inj (hex.choose_spec.symm.trans hr_eq)
    · apply Subtype.ext
      apply Prod.ext
      · ext b₁ b₂
        simp [RootedForest.sum]
      · ext b
        simp [RootedForest.sum]

private lemma rising_factorial_telescope {K : Type*} [Field K] [CharZero K] (z : K) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1),
      (z * ∏ j ∈ Finset.range k, (z + (j : K))) / (k.factorial : K) =
    (∏ j ∈ Finset.range (r + 1), (z + (j : K))) / (r.factorial : K) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ _ (r + 1), Nat.factorial_succ]
    have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    push_cast
    field_simp
    ring

private lemma forest_step_of_ih {K : Type*} [Field K] [CharZero K]
    {V : Type u} [Fintype V] [DecidableEq V] (v₀ : V) (z : K)
    (htree : ∀ (S : Finset V), v₀ ∈ S →
      ∀ [Fintype {T : SimpleGraph {x : V // x ∈ S} // T.IsTree}],
      ∑ T : {T : SimpleGraph {x : V // x ∈ S} // T.IsTree}, ∑ r : {x : V // x ∈ S},
        ∏ x : {x : V // x ∈ S}, ((T.property.isRootedForest_singleton r).hookLength x : K)⁻¹ =
      ((S.card - 1).factorial : K))
    (hforest : ∀ (S : Finset V), v₀ ∈ S →
      ∑ F' : RootedForest {y : V // y ∉ S},
        z ^ F'.numComponents * ∏ y : {y : V // y ∉ S}, (F'.property.hookLength y : K)⁻¹ =
      ∏ j ∈ Finset.range (Fintype.card {y : V // y ∉ S}), (z + (j : K))) :
    ∑ F : RootedForest V, z ^ F.numComponents * ∏ v : V, (F.property.hookLength v : K)⁻¹ =
      ∏ j ∈ Finset.range (Fintype.card V), (z + (j : K)) := by
  classical
  let compOf : RootedForest V → {S : Finset V // v₀ ∈ S} :=
    fun F ↦ ⟨Finset.univ.filter (F.val.1.Reachable v₀), by simp⟩
  let weight : RootedForest V → K :=
    fun F ↦ z ^ F.numComponents * ∏ v : V, (F.property.hookLength v : K)⁻¹
  change ∑ F : RootedForest V, weight F = _
  rw [← (Equiv.sigmaFiberEquiv compOf).sum_comp, Fintype.sum_sigma]
  have hfiber : ∀ S : {S : Finset V // v₀ ∈ S},
      ∑ F : {F : RootedForest V // compOf F = S}, weight F.val =
        z * ((S.val.card - 1).factorial : K) *
          ∏ j ∈ Finset.range (Fintype.card V - S.val.card), (z + (j : K)) := by
    intro ⟨S, hv₀⟩
    let A := {x : V // x ∈ S}
    let B := {y : V // y ∉ S}
    let eS : A ⊕ B ≃ V := Equiv.sumCompl (· ∈ S)
    let u₀ : A := ⟨v₀, hv₀⟩
    let fibEquiv1 : {F : RootedForest V // compOf F = ⟨S, hv₀⟩} ≃
        {F' : RootedForest (A ⊕ B) //
          ∀ z' : A ⊕ B, F'.val.1.Reachable (.inl u₀) z' ↔ ∃ a : A, z' = .inl a} :=
      { toFun := fun ⟨F, hF⟩ ↦ ⟨RootedForest.equivCongr eS.symm F, by
          have hmem : ∀ w : V, F.val.1.Reachable v₀ w ↔ w ∈ S := fun w ↦ by
            have h1 := Finset.ext_iff.mp (congrArg Subtype.val hF) w
            dsimp only [compOf] at h1
            rwa [Finset.mem_filter, and_iff_right (Finset.mem_univ w)] at h1
          rintro (a | b)
          · refine ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ?_⟩
            rw [reachable_equivCongr]
            exact (hmem a.val).mpr a.property
          · refine ⟨fun hr ↦ ?_, fun ⟨a, ha⟩ ↦ by cases ha⟩
            rw [reachable_equivCongr] at hr
            exact (b.property ((hmem b.val).mp hr)).elim⟩
        invFun := fun ⟨F', hF'⟩ ↦ ⟨RootedForest.equivCongr eS F', by
          apply Subtype.ext
          ext w
          dsimp only [compOf]
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ w), reachable_equivCongr]
          have hu : eS.symm v₀ = .inl u₀ := eS.symm_apply_apply (.inl u₀)
          rw [hu, hF']
          constructor
          · rintro ⟨a, ha⟩
            have hw : w = eS (.inl a) := by rw [← ha, eS.apply_symm_apply]
            rw [hw]
            exact a.property
          · intro hw
            exact ⟨⟨w, hw⟩, eS.symm_apply_apply (.inl ⟨w, hw⟩)⟩⟩
        left_inv := fun ⟨F, _⟩ ↦ Subtype.ext ((RootedForest.equivCongr eS).right_inv F)
        right_inv := fun ⟨F', _⟩ ↦ Subtype.ext ((RootedForest.equivCongr eS).left_inv F') }
    let fibEquiv := fibEquiv1.trans (sumCompInlEquiv u₀)
    rw [← fibEquiv.symm.sum_comp]
    have hterm : ∀ x : ({T : SimpleGraph A // T.IsTree} × A) × RootedForest B,
        weight (fibEquiv.symm x).val =
          (∏ a : A, ((x.1.1.property.isRootedForest_singleton x.1.2).hookLength a : K)⁻¹) *
            (z * (z ^ x.2.numComponents * ∏ b : B, (x.2.property.hookLength b : K)⁻¹)) := by
      rintro ⟨⟨T, rA⟩, FB⟩
      let FT : RootedForest A := ⟨(T.val, {rA}), T.property.isRootedForest_singleton rA⟩
      let FS : RootedForest (A ⊕ B) := FT.sum FB
      have hsymm : (fibEquiv.symm ((T, rA), FB)).val = RootedForest.equivCongr eS FS := rfl
      dsimp only [weight]
      rw [hsymm, RootedForest.numComponents_equivCongr, RootedForest.numComponents_sum]
      have hFT_comp : FT.numComponents = 1 := by
        rw [FT.numComponents_def]
        have hf : (Finset.univ : Finset A).filter (· ∈ FT.val.2) = {rA} := by
          ext a
          dsimp only [FT]
          simp
        rw [hf, Finset.card_singleton]
      rw [hFT_comp, pow_add, pow_one, ← eS.prod_comp, Fintype.prod_sum_type]
      have hl : ∀ a : A,
          ((RootedForest.equivCongr eS FS).property.hookLength (eS (.inl a)) : K) =
            (FT.property.hookLength a : K) := fun a ↦ by
        rw [RootedForest.hookLength_equivCongr eS FS (.inl a)]
        exact congrArg Nat.cast (FT.property.hookLength_sum_inl FB.property a)
      have hr : ∀ b : B,
          ((RootedForest.equivCongr eS FS).property.hookLength (eS (.inr b)) : K) =
            (FB.property.hookLength b : K) := fun b ↦ by
        rw [RootedForest.hookLength_equivCongr eS FS (.inr b)]
        exact congrArg Nat.cast (FT.property.hookLength_sum_inr FB.property b)
      simp_rw [hl, hr]
      ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hpull :
        (∑ x : {T : SimpleGraph A // T.IsTree}, ∑ y : A,
            ∏ a : A, ((x.property.isRootedForest_singleton y).hookLength a : K)⁻¹) *
          (∑ x : RootedForest B,
            z * (z ^ x.numComponents * ∏ b : B, (x.property.hookLength b : K)⁻¹)) =
        ∑ x : {T : SimpleGraph A // T.IsTree},
          ∑ y : A, ∑ x_1 : RootedForest B,
            (∏ a : A, ((x.property.isRootedForest_singleton y).hookLength a : K)⁻¹) *
              (z * (z ^ x_1.numComponents * ∏ b : B, (x_1.property.hookLength b : K)⁻¹)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact Finset.mul_sum _ _ _
    rw [← hpull, ← Finset.mul_sum]
    have hcardA : Fintype.card A = S.card := Fintype.card_coe S
    have hcardB : Fintype.card B = Fintype.card V - S.card := by
      have := Fintype.card_sum (α := A) (β := B)
      rw [Fintype.card_congr eS, hcardA] at this
      omega
    rw [htree S hv₀, hforest S hv₀, hcardB]
    ring
  refine (Finset.sum_congr rfl fun S _ ↦ hfiber S).trans ?_
  let n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let U₀ : Finset V := Finset.univ.erase v₀
  have hU₀_card : U₀.card = n - 1 := Finset.card_erase_of_mem (Finset.mem_univ v₀)
  let complEquiv : {U : Finset V // U ∈ U₀.powerset} ≃ {S : Finset V // v₀ ∈ S} :=
    { toFun := fun ⟨U, hU⟩ ↦ ⟨Finset.univ \ U, by
        have hv : v₀ ∉ U := fun hv ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hU hv)).1 rfl
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨Finset.univ \ S, by
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_erase.mpr ⟨fun hxv ↦ hx.2 (hxv ▸ hS), Finset.mem_univ x⟩⟩
      left_inv := fun ⟨U, _⟩ ↦ Subtype.ext (sdiff_sdiff_eq_self (Finset.subset_univ U))
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (sdiff_sdiff_eq_self (Finset.subset_univ S)) }
  rw [← complEquiv.sum_comp]
  have hpow :
      ∑ U : {U : Finset V // U ∈ U₀.powerset},
        z * ((((complEquiv U).val.card - 1).factorial : K)) *
          (∏ j ∈ Finset.range (n - (complEquiv U).val.card), (z + (j : K))) =
      ∑ U ∈ U₀.powerset,
        z * (((n - U.card - 1).factorial : K)) *
          (∏ j ∈ Finset.range U.card, (z + (j : K))) := by
    rw [← Finset.sum_coe_sort U₀.powerset
      (fun U ↦ z * (((n - U.card - 1).factorial : K)) *
        (∏ j ∈ Finset.range U.card, (z + (j : K))))]
    refine Finset.sum_congr rfl fun ⟨U, hU⟩ _ ↦ ?_
    have hcard_sdiff : (Finset.univ \ U).card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
    have hsub : n - (n - U.card) = U.card := by
      have hle : U.card ≤ n := Finset.card_le_univ U
      omega
    have hval : (complEquiv ⟨U, hU⟩).val = Finset.univ \ U := rfl
    rw [hval, hcard_sdiff, hsub]
  have hpart : U₀.powerset = (Finset.range (U₀.card + 1)).biUnion (Finset.powersetCard · U₀) := by
    ext U
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Nat.lt_succ_iff]
    exact ⟨fun hU ↦ ⟨U.card, Finset.card_le_card hU, hU, rfl⟩, fun ⟨_, _, hU, _⟩ ↦ hU⟩
  rw [hpow, hpart,
    Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.pairwise_disjoint_powersetCard U₀ hij)]
  have hinner : ∀ k ∈ Finset.range (U₀.card + 1),
      ∑ U ∈ U₀.powersetCard k,
        z * (((n - U.card - 1).factorial : K)) * (∏ j ∈ Finset.range U.card, (z + (j : K))) =
      (((n - 1).factorial : K)) *
        ((z * ∏ j ∈ Finset.range k, (z + (j : K))) / (k.factorial : K)) := by
    intro k hk
    have hk_le : k ≤ n - 1 := by
      rw [hU₀_card] at hk
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcongr :
        ∑ U ∈ U₀.powersetCard k,
          z * (((n - U.card - 1).factorial : K)) * (∏ j ∈ Finset.range U.card, (z + (j : K))) =
        ∑ _U ∈ U₀.powersetCard k,
          z * (((n - 1 - k).factorial : K)) * (∏ j ∈ Finset.range k, (z + (j : K))) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [(Finset.mem_powersetCard.mp hU).2]
      have hnk : n - k - 1 = n - 1 - k := by omega
      rw [hnk]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, hU₀_card, nsmul_eq_mul]
    have hchoose_nat := Nat.choose_mul_factorial_mul_factorial hk_le
    have hchoose_cast :
        (((n - 1).choose k : K) * (k.factorial : K) * ((n - 1 - k).factorial : K)) =
          ((n - 1).factorial : K) := by
      exact_mod_cast hchoose_nat
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← hchoose_cast]
    field_simp
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hU₀_card]
  have hn1 : n - 1 + 1 = n := by omega
  rw [rising_factorial_telescope z (n - 1), hn1]
  have hnf : ((n - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  field_simp
  rfl

end Decompositions

/-! ### 3. Main Hook-Length Formulas and Specializations -/

section MainTheorems

private lemma prod_range_one_add_eq_factorial {K : Type*} [CommSemiring K] (n : ℕ) :
    ∏ j ∈ Finset.range n, ((1 : K) + (j : K)) = (n.factorial : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem sum_rootedForest_strong_ind {K : Type*} [Field K] [CharZero K] :
    ∀ (n : ℕ) {V : Type u} [Fintype V], Fintype.card V = n → ∀ (z : K),
      ∑ F : RootedForest V, z ^ F.numComponents * ∏ v : V, (F.property.hookLength v : K)⁻¹ =
        ∏ j ∈ Finset.range n, (z + (j : K)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ hn z
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · classical
      have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      let F₀ : RootedForest V := ⟨(⊥, ∅), isRootedForest_empty⟩
      have huniv : (Finset.univ : Finset (RootedForest V)) = {F₀} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨Finset.mem_univ F₀, fun F _ ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
        · ext u; exact (hEmpty.false u).elim
        · ext u; exact (hEmpty.false u).elim
      have hcomp0 : F₀.numComponents = 0 := by
        rw [F₀.numComponents_def]
        have hf : (Finset.univ : Finset V).filter (· ∈ F₀.val.2) = ∅ := by
          ext u; exact (hEmpty.false u).elim
        rw [hf, Finset.card_empty]
      have hprod1 : (∏ v : V, (F₀.property.hookLength v : K)⁻¹) = 1 := by
        have hu : (Finset.univ : Finset V) = ∅ := by ext u; exact (hEmpty.false u).elim
        rw [hu, Finset.prod_empty]
      rw [huniv, Finset.sum_singleton, hcomp0, hprod1]
      simp
    · classical
      have hne : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨v₀⟩ := hne
      rw [← hn]
      refine forest_step_of_ih v₀ z (fun S hv₀ ↦ ?_) (fun S hv₀ ↦ ?_)
      · intro _
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
        have hS_le : S.card ≤ n := hn ▸ Finset.card_le_univ S
        have hcardA : Fintype.card {x : V // x ∈ S} = S.card := Fintype.card_coe S
        rw [Finset.sum_comm]
        have hr_sum : ∀ r : {x : V // x ∈ S},
            ∑ T : {T : SimpleGraph {x : V // x ∈ S} // T.IsTree},
              ∏ x : {x : V // x ∈ S},
                ((T.property.isRootedForest_singleton r).hookLength x : K)⁻¹ =
            (S.card : K)⁻¹ * ((S.card - 1).factorial : K) := fun r ↦ by
          rw [sum_isTree_prod_inv_hookLength_root_eq r, hcardA]
          congr 1
          have hcard_compl : Fintype.card {x : {x : V // x ∈ S} // x ≠ r} = S.card - 1 := by
            rw [Fintype.card_subtype_compl, hcardA, Fintype.card_subtype_eq]
          have hih1 := ih (S.card - 1) (by omega) hcard_compl (1 : K)
          simp only [one_pow, one_mul] at hih1
          exact hih1.trans (prod_range_one_add_eq_factorial (S.card - 1))
        simp_rw [hr_sum]
        rw [Finset.sum_const, Finset.card_univ, hcardA, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      · have hcardB : Fintype.card {y : V // y ∉ S} < n := by
          have h1 : Fintype.card {x : V // x ∈ S} + Fintype.card {y : V // y ∉ S} = n := by
            rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ S)), hn]
          have h2 : 1 ≤ Fintype.card {x : V // x ∈ S} := by
            rw [Fintype.card_coe]; exact Finset.card_pos.mpr ⟨v₀, hv₀⟩
          omega
        exact ih (Fintype.card {y : V // y ∉ S}) hcardB rfl z

/-- **Rising-factorial hook-length formula for rooted forests.** Over any field `K` of
characteristic zero and any finite vertex type `V`, summing `z ^ F.numComponents * ∏ v, h_F(v)⁻¹`
over all rooted forests `F : RootedForest V` yields the rising factorial
`∏ j ∈ Finset.range (Fintype.card V), (z + j)`. -/
theorem sum_rootedForest_pow_numComponents_prod_inv_hookLength
    {V : Type*} [Fintype V] {K : Type*} [Field K] [CharZero K] (z : K) :
    ∑ F : RootedForest V,
      z ^ F.numComponents * ∏ v : V, (F.property.hookLength v : K)⁻¹ =
    ∏ j ∈ Finset.range (Fintype.card V), (z + (j : K)) :=
  sum_rootedForest_strong_ind (Fintype.card V) rfl z

/-- **Rooted forest hook-length identity (`z = 1`).** Summing `∏ v, h_F(v)⁻¹` over all rooted
forests `F : RootedForest V` yields `(Fintype.card V)!`. -/
theorem sum_rootedForest_prod_inv_hookLength
    {V : Type*} [Fintype V] {K : Type*} [Field K] [CharZero K] :
    ∑ F : RootedForest V, ∏ v : V, (F.property.hookLength v : K)⁻¹ =
      ((Fintype.card V).factorial : K) := by
  have h := sum_rootedForest_pow_numComponents_prod_inv_hookLength (V := V) (1 : K)
  simp only [one_pow, one_mul] at h
  exact h.trans (prod_range_one_add_eq_factorial (Fintype.card V))

/-- **Fixed-root labeled-tree hook-length identity.** For a fixed root `r : V` on a finite vertex
type `V`, summing `∏ v, h_{(T, r)}(v)⁻¹` over all trees `T` on `V` gives
`(|V|)⁻¹ * (|V| - 1)!`. -/
theorem sum_isTree_prod_inv_hookLength_root {V : Type*} [Fintype V]
    {K : Type*} [Field K] [CharZero K] [Fintype {T : SimpleGraph V // T.IsTree}] (r : V) :
    ∑ T : {T : SimpleGraph V // T.IsTree},
      ∏ v : V, ((T.property.isRootedForest_singleton r).hookLength v : K)⁻¹ =
    (Fintype.card V : K)⁻¹ * ((Fintype.card V - 1).factorial : K) := by
  classical
  rw [sum_isTree_prod_inv_hookLength_root_eq r, sum_rootedForest_prod_inv_hookLength]
  have hcard : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard]

/-- **Labeled-tree hook-product identity.** On a finite nonempty vertex type `V`, summing
`∏ v, h_{(T, r)}(v)⁻¹` over all labeled trees `T` on `V` and all root choices `r : V` yields
`(|V| - 1)!`. -/
theorem sum_isTree_prod_inv_hookLength {V : Type*} [Fintype V] [Nonempty V]
    {K : Type*} [Field K] [CharZero K] [Fintype {T : SimpleGraph V // T.IsTree}] :
    ∑ T : {T : SimpleGraph V // T.IsTree}, ∑ r : V,
      ∏ v : V, ((T.property.isRootedForest_singleton r).hookLength v : K)⁻¹ =
    ((Fintype.card V - 1).factorial : K) := by
  rw [Finset.sum_comm]
  simp_rw [sum_isTree_prod_inv_hookLength_root]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Polynomial rising-factorial hook-length identity.** In `Polynomial K` over any field `K` of
characteristic zero, the component generating polynomial of inverse hook products over
`RootedForest V` equals `∏ j ∈ Finset.range (Fintype.card V), (X + C j)`. -/
theorem sum_rootedForest_C_prod_inv_hookLength_mul_X_pow
    {V : Type*} [Fintype V] {K : Type*} [Field K] [CharZero K] :
    ∑ F : RootedForest V,
      Polynomial.C (∏ v : V, (F.property.hookLength v : K)⁻¹) * Polynomial.X ^ F.numComponents =
    ∏ j ∈ Finset.range (Fintype.card V), (Polynomial.X + Polynomial.C (j : K)) := by
  have _ : Infinite K := Infinite.of_injective (fun n : ℕ ↦ (n : K)) Nat.cast_injective
  apply Polynomial.funext
  intro z
  change Polynomial.evalRingHom z _ = Polynomial.evalRingHom z _
  rw [map_sum, map_prod]
  simp only [map_mul, map_add, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, mul_comm _ (z ^ _)]
  exact sum_rootedForest_pow_numComponents_prod_inv_hookLength z

end MainTheorems

/-! ### 4. Concrete Low-Order Evaluations -/

section Examples

/-- On `Fin 2`, there are `3 ^ 1 = 3` rooted forests. -/
theorem card_rootedForest_fin_two : Fintype.card (RootedForest (Fin 2)) = 3 := by
  rw [card_rootedForest, Fintype.card_fin]
  decide

/-- On `Fin 3`, there are `4 ^ 2 = 16` rooted forests. -/
theorem card_rootedForest_fin_three : Fintype.card (RootedForest (Fin 3)) = 16 := by
  rw [card_rootedForest, Fintype.card_fin]
  decide

/-- Concrete check of the rising-factorial hook-length formula on `Fin 2`:
`∑ F : RootedForest (Fin 2), z ^ F.numComponents * ∏ v, h_F(v)⁻¹ = z * (z + 1)`. -/
theorem sum_rootedForest_pow_numComponents_prod_inv_hookLength_fin_two
    {K : Type*} [Field K] [CharZero K] (z : K) :
    ∑ F : RootedForest (Fin 2),
      z ^ F.numComponents * ∏ v : Fin 2, (F.property.hookLength v : K)⁻¹ =
    z * (z + 1) := by
  rw [sum_rootedForest_pow_numComponents_prod_inv_hookLength z, Fintype.card_fin,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp

/-- Concrete check of the rising-factorial hook-length formula on `Fin 3`:
`∑ F : RootedForest (Fin 3), z ^ F.numComponents * ∏ v, h_F(v)⁻¹ = z * (z + 1) * (z + 2)`. -/
theorem sum_rootedForest_pow_numComponents_prod_inv_hookLength_fin_three
    {K : Type*} [Field K] [CharZero K] (z : K) :
    ∑ F : RootedForest (Fin 3),
      z ^ F.numComponents * ∏ v : Fin 3, (F.property.hookLength v : K)⁻¹ =
    z * (z + 1) * (z + 2) := by
  rw [sum_rootedForest_pow_numComponents_prod_inv_hookLength z, Fintype.card_fin,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  push_cast
  ring

end Examples

end SimpleGraph
