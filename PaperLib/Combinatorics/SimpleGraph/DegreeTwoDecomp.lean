/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Finite.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Cycle-and-Path Component Decomposition for Maximum-Degree-Two Graphs

This module develops disjoint-union carriers for lists of cycles
(`PaperLib.SimpleGraph.cycleListGraph`) and lists of paths (`PaperLib.SimpleGraph.pathListGraph`),
establishes permutation invariance and isolated-vertex-free closure properties, and proves under
standard Lean axioms the structural decomposition theorem that every finite isolate-free simple
graph of maximum degree at most `2` is isomorphic to a disjoint union of cycles of order `≥ 3` and
paths of order `≥ 2`.

## Main definitions

- `PaperLib.SimpleGraph.CycleListVert`, `PaperLib.SimpleGraph.cycleListGraph`,
  `PaperLib.SimpleGraph.cycleListGraphSingletonIso`, `PaperLib.SimpleGraph.cycleListGraphAppendIso`.
- `PaperLib.SimpleGraph.PathListVert`, `PaperLib.SimpleGraph.pathListGraph`,
  `PaperLib.SimpleGraph.pathListGraphSingletonIso`, `PaperLib.SimpleGraph.pathListGraphAppendIso`.

## Main results

- `PaperLib.SimpleGraph.hasNoIsolatedVertices_sum`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_pathGraph`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_cycleGraph`.
- `PaperLib.SimpleGraph.hasNoIsolatedVertices_cycleListGraph`,
  `PaperLib.SimpleGraph.cycleListGraph_iso_of_perm`,
  `PaperLib.SimpleGraph.isRegularOfDegree_two_cycleListGraph`.
- `PaperLib.SimpleGraph.hasNoIsolatedVertices_pathListGraph`,
  `PaperLib.SimpleGraph.pathListGraph_iso_of_perm`.
- `PaperLib.SimpleGraph.exists_iso_cycleListGraph_sum_pathListGraph`.

## References

- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2017,
  doi:10.1007/978-3-662-53622-3.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, 2008, doi:10.1007/978-1-84628-970-5.
* Henning Fernau, Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*, arXiv:2301.02178
  (2023) (source licensed under CC BY 4.0).

## Tags

simple graph, maximum degree two, cycle decomposition, path decomposition, disjoint union
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Isolated-Vertex-Free Closure Helpers -/

section NoIsolates

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A disjoint union of two graphs without isolated vertices has no isolated vertices. -/
theorem hasNoIsolatedVertices_sum (hG : G.HasNoIsolatedVertices) (hH : H.HasNoIsolatedVertices) :
    (G ⊕g H).HasNoIsolatedVertices := by
  rintro (v | w)
  · obtain ⟨v', hv'⟩ := hG v
    exact ⟨.inl v', sum_adj_inl.mpr hv'⟩
  · obtain ⟨w', hw'⟩ := hH w
    exact ⟨.inr w', sum_adj_inr.mpr hw'⟩

/-- Every path graph `pathGraph k` of order `k ≥ 2` has no isolated vertices. -/
theorem hasNoIsolatedVertices_pathGraph {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph k).HasNoIsolatedVertices := by
  intro v
  rcases Nat.eq_zero_or_pos v.val with hv | hv
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [pathGraph_adj]
    simp [hv]
  · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
    rw [pathGraph_adj]
    right
    dsimp only
    omega

/-- Every cycle graph `cycleGraph n` of order `n ≥ 3` has no isolated vertices. -/
theorem hasNoIsolatedVertices_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).HasNoIsolatedVertices := by
  intro v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨v + 1, TauCeti.cycleGraph_adj_add_one hn v⟩

end NoIsolates

/-! ### 2. Disjoint Unions of Cycles -/

section CycleList

/-- Vertex type for a finite disjoint union of cycle graphs given by a list of lengths. -/
@[expose]
def CycleListVert : List ℕ → Type
  | [] => Empty
  | n :: cs => Fin n ⊕ CycleListVert cs

/-- `Fintype` instance on `CycleListVert cs`. -/
instance instFintypeCycleListVert : (cs : List ℕ) → Fintype (CycleListVert cs)
  | [] => inferInstanceAs (Fintype Empty)
  | n :: cs =>
    let _ := instFintypeCycleListVert cs
    inferInstanceAs (Fintype (Fin n ⊕ CycleListVert cs))

/-- Decidable equality instance on `CycleListVert cs`. -/
instance instDecidableEqCycleListVert : (cs : List ℕ) → DecidableEq (CycleListVert cs)
  | [] => inferInstanceAs (DecidableEq Empty)
  | n :: cs =>
    let _ := instDecidableEqCycleListVert cs
    inferInstanceAs (DecidableEq (Fin n ⊕ CycleListVert cs))

/-- Disjoint union of cycle graphs of lengths listed in `cs`. -/
@[expose]
def cycleListGraph : (cs : List ℕ) → SimpleGraph (CycleListVert cs)
  | [] => ⊥
  | n :: cs => cycleGraph n ⊕g cycleListGraph cs

/-- Decidable adjacency instance on `(cycleListGraph cs).Adj`. -/
instance instDecidableRelCycleListGraphAdj : (cs : List ℕ) → DecidableRel (cycleListGraph cs).Adj
  | [], e, _ => e.elim
  | n :: _, .inl u, .inl v => decidable_of_iff' ((cycleGraph n).Adj u v) sum_adj_inl
  | _ :: cs, .inr u, .inr v =>
    @decidable_of_iff' _ _ sum_adj_inr (instDecidableRelCycleListGraphAdj cs u v)
  | _ :: _, .inl _, .inr _ => isFalse (by simp [cycleListGraph])
  | _ :: _, .inr _, .inl _ => isFalse (by simp [cycleListGraph])

@[simp]
theorem cycleListGraph_cons_adj {n : ℕ} {cs : List ℕ} (u v : Fin n ⊕ CycleListVert cs) :
    (cycleListGraph (n :: cs)).Adj u v ↔ (cycleGraph n ⊕g cycleListGraph cs).Adj u v := Iff.rfl

/-- Every disjoint union of cycles of length at least `3` has no isolated vertices. -/
theorem hasNoIsolatedVertices_cycleListGraph :
    ∀ {cs : List ℕ}, (∀ n ∈ cs, 3 ≤ n) → (cycleListGraph cs).HasNoIsolatedVertices
  | [], _, v => v.elim
  | n :: cs, hcs, v =>
    hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (hcs n (by simp)))
      (hasNoIsolatedVertices_cycleListGraph fun m hm ↦ hcs m (by simp [hm])) v

/-- Isomorphism `cycleListGraph [n] ≃g cycleGraph n`. -/
@[expose]
def cycleListGraphSingletonIso (n : ℕ) : cycleListGraph [n] ≃g cycleGraph n where
  toEquiv := Equiv.sumEmpty (Fin n) Empty
  map_rel_iff' := by
    rintro (u | e) (v | e')
    · exact @sum_adj_inl (Fin n) Empty (cycleGraph n) (⊥ : SimpleGraph Empty) u v
    · exact e'.elim
    · exact e.elim
    · exact e.elim

@[simp]
theorem cycleListGraphSingletonIso_inl {n : ℕ} (u : Fin n) :
    cycleListGraphSingletonIso n (.inl u) = u := rfl

@[simp]
theorem cycleListGraphSingletonIso_symm {n : ℕ} (u : Fin n) :
    (cycleListGraphSingletonIso n).symm u = .inl u := rfl

/-- Isomorphism `cycleListGraph (cs₁ ++ cs₂) ≃g cycleListGraph cs₁ ⊕g cycleListGraph cs₂`. -/
@[expose]
def cycleListGraphAppendIso :
    (cs₁ cs₂ : List ℕ) → cycleListGraph (cs₁ ++ cs₂) ≃g cycleListGraph cs₁ ⊕g cycleListGraph cs₂
  | [], cs₂ =>
    { toEquiv := (Equiv.emptySum Empty (CycleListVert cs₂)).symm
      map_rel_iff' := fun {u v} ↦ by
        change (cycleListGraph cs₂).Adj u v ↔
          (cycleListGraph [] ⊕g cycleListGraph cs₂).Adj (.inr u) (.inr v)
        exact sum_adj_inr.symm }
  | n :: cs₁, cs₂ =>
    (Iso.sumCongr Iso.refl (cycleListGraphAppendIso cs₁ cs₂)).trans Iso.sumAssoc.symm

theorem cycleListGraphAppendIso_cons_inl {n : ℕ} {cs₁ cs₂ : List ℕ} (u : Fin n) :
    cycleListGraphAppendIso (n :: cs₁) cs₂ (.inl u) = .inl (.inl u) := rfl

/-- Permutation of cycle lengths induces a graph isomorphism of `cycleListGraph`. -/
theorem cycleListGraph_iso_of_perm {cs₁ cs₂ : List ℕ} (h : cs₁.Perm cs₂) :
    Nonempty (cycleListGraph cs₁ ≃g cycleListGraph cs₂) := by
  induction h with
  | nil => exact ⟨Iso.refl⟩
  | cons _ _ ih => exact ih.map (Iso.sumCongr Iso.refl)
  | swap _ _ _ =>
    exact ⟨Iso.sumAssoc.symm.trans ((Iso.sumCongr Iso.sumComm Iso.refl).trans Iso.sumAssoc)⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.elim fun e₁ ↦ ih₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

private lemma ncard_neighborSet_cycleListGraph :
    ∀ {cs : List ℕ}, (∀ n ∈ cs, 3 ≤ n) → ∀ v : CycleListVert cs,
      ((cycleListGraph cs).neighborSet v).ncard = 2
  | [], _, v => v.elim
  | n :: cs, hcs, .inl v => by
    change ((cycleGraph n ⊕g cycleListGraph cs).neighborSet (.inl v)).ncard = 2
    rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := hcs n (by simp); omega⟩
    rw [ncard_neighborSet]
    exact cycleGraph_degree_three_le
  | n :: cs, hcs, .inr w => by
    change ((cycleGraph n ⊕g cycleListGraph cs).neighborSet (.inr w)).ncard = 2
    rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
    exact ncard_neighborSet_cycleListGraph (fun m hm ↦ hcs m (by simp [hm])) w

/-- Every disjoint union of cycles of length at least `3` is `2`-regular. -/
theorem isRegularOfDegree_two_cycleListGraph {cs : List ℕ} (hcs : ∀ n ∈ cs, 3 ≤ n) :
    (cycleListGraph cs).IsRegularOfDegree 2 := fun v ↦ by
  rw [← ncard_neighborSet]
  exact ncard_neighborSet_cycleListGraph hcs v

end CycleList

/-! ### 3. Disjoint Unions of Paths -/

section PathList

/-- Vertex type for a finite disjoint union of path graphs given by a list of lengths. -/
@[expose]
def PathListVert : List ℕ → Type
  | [] => Empty
  | k :: ps => Fin k ⊕ PathListVert ps

/-- `Fintype` instance on `PathListVert ps`. -/
instance instFintypePathListVert : (ps : List ℕ) → Fintype (PathListVert ps)
  | [] => inferInstanceAs (Fintype Empty)
  | k :: ps =>
    let _ := instFintypePathListVert ps
    inferInstanceAs (Fintype (Fin k ⊕ PathListVert ps))

/-- Decidable equality instance on `PathListVert ps`. -/
instance instDecidableEqPathListVert : (ps : List ℕ) → DecidableEq (PathListVert ps)
  | [] => inferInstanceAs (DecidableEq Empty)
  | k :: ps =>
    let _ := instDecidableEqPathListVert ps
    inferInstanceAs (DecidableEq (Fin k ⊕ PathListVert ps))

/-- Disjoint union of path graphs of orders listed in `ps`. -/
@[expose]
def pathListGraph : (ps : List ℕ) → SimpleGraph (PathListVert ps)
  | [] => ⊥
  | k :: ps => pathGraph k ⊕g pathListGraph ps

/-- Decidable adjacency instance on `(pathListGraph ps).Adj`. -/
instance instDecidableRelPathListGraphAdj : (ps : List ℕ) → DecidableRel (pathListGraph ps).Adj
  | [], e, _ => e.elim
  | k :: _, .inl u, .inl v => decidable_of_iff' ((pathGraph k).Adj u v) sum_adj_inl
  | _ :: ps, .inr u, .inr v =>
    @decidable_of_iff' _ _ sum_adj_inr (instDecidableRelPathListGraphAdj ps u v)
  | _ :: _, .inl _, .inr _ => isFalse (by simp [pathListGraph])
  | _ :: _, .inr _, .inl _ => isFalse (by simp [pathListGraph])

@[simp]
theorem pathListGraph_cons_adj {k : ℕ} {ps : List ℕ} (u v : Fin k ⊕ PathListVert ps) :
    (pathListGraph (k :: ps)).Adj u v ↔ (pathGraph k ⊕g pathListGraph ps).Adj u v := Iff.rfl

/-- Every disjoint union of paths of order at least `2` has no isolated vertices. -/
theorem hasNoIsolatedVertices_pathListGraph :
    ∀ {ps : List ℕ}, (∀ k ∈ ps, 2 ≤ k) → (pathListGraph ps).HasNoIsolatedVertices
  | [], _, v => v.elim
  | k :: ps, hps, v =>
    hasNoIsolatedVertices_sum (hasNoIsolatedVertices_pathGraph (hps k (by simp)))
      (hasNoIsolatedVertices_pathListGraph fun m hm ↦ hps m (by simp [hm])) v

/-- Isomorphism `pathListGraph [k] ≃g pathGraph k`. -/
@[expose]
def pathListGraphSingletonIso (k : ℕ) : pathListGraph [k] ≃g pathGraph k where
  toEquiv := Equiv.sumEmpty (Fin k) Empty
  map_rel_iff' := by
    rintro (u | e) (v | e')
    · exact @sum_adj_inl (Fin k) Empty (pathGraph k) (⊥ : SimpleGraph Empty) u v
    · exact e'.elim
    · exact e.elim
    · exact e.elim

@[simp]
theorem pathListGraphSingletonIso_inl {k : ℕ} (u : Fin k) :
    pathListGraphSingletonIso k (.inl u) = u := rfl

@[simp]
theorem pathListGraphSingletonIso_symm {k : ℕ} (u : Fin k) :
    (pathListGraphSingletonIso k).symm u = .inl u := rfl

/-- Isomorphism `pathListGraph (ps₁ ++ ps₂) ≃g pathListGraph ps₁ ⊕g pathListGraph ps₂`. -/
@[expose]
def pathListGraphAppendIso :
    (ps₁ ps₂ : List ℕ) → pathListGraph (ps₁ ++ ps₂) ≃g pathListGraph ps₁ ⊕g pathListGraph ps₂
  | [], ps₂ =>
    { toEquiv := (Equiv.emptySum Empty (PathListVert ps₂)).symm
      map_rel_iff' := fun {u v} ↦ by
        change (pathListGraph ps₂).Adj u v ↔
          (pathListGraph [] ⊕g pathListGraph ps₂).Adj (.inr u) (.inr v)
        exact sum_adj_inr.symm }
  | k :: ps₁, ps₂ =>
    (Iso.sumCongr Iso.refl (pathListGraphAppendIso ps₁ ps₂)).trans Iso.sumAssoc.symm

/-- Permutation of path lengths induces a graph isomorphism of `pathListGraph`. -/
theorem pathListGraph_iso_of_perm {ps₁ ps₂ : List ℕ} (h : ps₁.Perm ps₂) :
    Nonempty (pathListGraph ps₁ ≃g pathListGraph ps₂) := by
  induction h with
  | nil => exact ⟨Iso.refl⟩
  | cons _ _ ih => exact ih.map (Iso.sumCongr Iso.refl)
  | swap _ _ _ =>
    exact ⟨Iso.sumAssoc.symm.trans ((Iso.sumCongr Iso.sumComm Iso.refl).trans Iso.sumAssoc)⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.elim fun e₁ ↦ ih₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

end PathList

/-! ### 4. Connected-Component Decomposition for Maximum Degree Two -/

section Decomposition

variable {V : Type*}

private lemma induce_isCompClosed_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (hS : G.IsCompClosed S) (v : S) :
    (G.induce S).degree v = G.degree v.val := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro u hu
    rw [mem_neighborFinset] at hu
    refine ⟨⟨u, hS v.property hu⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hu

private lemma induce_biUnion_component_iso {G : SimpleGraph V} (hnoiso : G.HasNoIsolatedVertices)
    [Fintype V] [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    (s : Finset G.ConnectedComponent) :
    ∃ (cs ps : List ℕ), (∀ n ∈ cs, 3 ≤ n) ∧ (∀ k ∈ ps, 2 ≤ k) ∧
      Nonempty (G.induce (⋃ c ∈ s, c.supp) ≃g (cycleListGraph cs ⊕g pathListGraph ps)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have heq : (⋃ c ∈ (∅ : Finset G.ConnectedComponent), c.supp) = ∅ := by simp
    refine ⟨[], [], by simp, by simp, ⟨?_⟩⟩
    exact
      { toEquiv :=
          { toFun := fun v ↦ False.elim (by simpa [heq] using v.property)
            invFun := fun x ↦ by rcases x with e | e <;> exact e.elim
            left_inv := fun v ↦ False.elim (by simpa [heq] using v.property)
            right_inv := fun x ↦ by rcases x with e | e <;> exact e.elim }
        map_rel_iff' := fun {a _} ↦ False.elim (by simpa [heq] using a.property) }
  | @insert c s hcs ih =>
    obtain ⟨cs, ps, hcs_ge, hps_ge, ⟨ih_iso⟩⟩ := ih
    set U : Set V := ⋃ c' ∈ insert c s, c'.supp
    set U' : Set V := ⋃ c' ∈ s, c'.supp
    have hsub_c : c.supp ⊆ U := fun _ hv ↦ Set.mem_biUnion (Finset.mem_insert_self c s) hv
    have hsub_s : U' ⊆ U := fun _ hv ↦ by
      rcases Set.mem_iUnion₂.mp hv with ⟨c', hc', hvc'⟩
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hc') hvc'
    have hA : (G.induce U).IsCompClosed (Subtype.val ⁻¹' c.supp) :=
      fun _ _ hu hadj ↦ c.mem_supp_of_adj_mem_supp hu hadj
    have hcompl : (Subtype.val ⁻¹' c.supp : Set U)ᶜ = Subtype.val ⁻¹' U' := by
      ext ⟨v, hv⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage]
      refine ⟨fun hvc ↦ ?_, fun hvU' hvc ↦ ?_⟩
      · rcases Set.mem_iUnion₂.mp hv with ⟨c', hc', hvc'⟩
        rcases Finset.mem_insert.mp hc' with rfl | hc's
        · exact absurd hvc' hvc
        · exact Set.mem_biUnion hc's hvc'
      · rcases Set.mem_iUnion₂.mp hvU' with ⟨c', hc's, hvc'⟩
        have hne : c ≠ c' := fun h ↦ hcs (h ▸ hc's)
        exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne) hvc hvc'
    have hcut : ∀ u ∈ (Subtype.val ⁻¹' c.supp : Set U),
        ∀ w ∈ (Subtype.val ⁻¹' c.supp : Set U)ᶜ, ¬ (G.induce U).Adj u w :=
      fun _ hu _ hw hadj ↦ hw (hA hu hadj)
    let isoSplit : G.induce U ≃g
        ((G.induce U).induce (Subtype.val ⁻¹' c.supp) ⊕g
          (G.induce U).induce (Subtype.val ⁻¹' c.supp)ᶜ) :=
      ((G.induce U).induceComplSumIso (Subtype.val ⁻¹' c.supp)
        (fun _ _ hu hw hadj ↦ hcut _ hu _ hw hadj)).symm
    let isoLeft : (G.induce U).induce (Subtype.val ⁻¹' c.supp) ≃g G.induce c.supp :=
      ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun x ↦ ⟨⟨x.val, hsub_c x.property⟩, x.property⟩, fun _ ↦
          rfl, fun _ ↦ rfl⟩,
        Iff.rfl⟩
    let isoRight : (G.induce U).induce (Subtype.val ⁻¹' c.supp)ᶜ ≃g G.induce U' :=
      ⟨⟨fun x ↦ ⟨x.val.val, (Set.ext_iff.mp hcompl x.val).mp x.property⟩,
        fun x ↦ ⟨⟨x.val, hsub_s x.property⟩,
            (Set.ext_iff.mp hcompl ⟨x.val, hsub_s x.property⟩).mpr x.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let isoU : G.induce U ≃g (G.induce c.supp ⊕g G.induce U') :=
      isoSplit.trans (Iso.sumCongr isoLeft isoRight)
    have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
    have hdeg_c : ∀ u : c.supp, (G.induce c.supp).degree u ≤ 2 := fun u ↦ by
      rw [induce_isCompClosed_degree (isCompClosed_supp c) u]
      exact hdeg u.val
    have hcard_c : 2 ≤ Fintype.card c.supp := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      obtain ⟨w, hvw⟩ := hnoiso v
      have hw : w ∈ c.supp := c.mem_supp_of_adj_mem_supp hv hvw
      have hne : (⟨v, hv⟩ : c.supp) ≠ ⟨w, hw⟩ := fun h ↦ hvw.ne (congrArg Subtype.val h)
      exact Fintype.one_lt_card_iff.mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, hne⟩
    cases Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hconn hdeg_c with
    | inl hP =>
      obtain ⟨isoP⟩ := hP
      refine ⟨cs, Fintype.card c.supp :: ps, hcs_ge, ?_, ⟨?_⟩⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hcard_c
        · exact hps_ge m hm'
      · exact isoU.trans ((Iso.sumCongr isoP ih_iso).trans
          (Iso.sumAssoc.symm.trans ((Iso.sumCongr Iso.sumComm Iso.refl).trans Iso.sumAssoc)))
    | inr hC =>
      obtain ⟨hn3, ⟨isoC⟩⟩ := hC
      refine ⟨Fintype.card c.supp :: cs, ps, ?_, hps_ge, ⟨?_⟩⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hn3
        · exact hcs_ge m hm'
      · exact isoU.trans ((Iso.sumCongr isoC ih_iso).trans Iso.sumAssoc.symm)

/-- **Component decomposition for maximum degree at most two**: every finite isolate-free simple
graph `G` with `∀ v, G.degree v ≤ 2` is isomorphic to a disjoint union of cycles (`n ≥ 3`) and
paths (`k ≥ 2`). -/
theorem exists_iso_cycleListGraph_sum_pathListGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ (cs ps : List ℕ), (∀ n ∈ cs, 3 ≤ n) ∧ (∀ k ∈ ps, 2 ≤ k) ∧
      Nonempty (G ≃g (cycleListGraph cs ⊕g pathListGraph ps)) := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨cs, ps, hcs, hps, ⟨isoU⟩⟩ := induce_biUnion_component_iso hnoiso hdeg Finset.univ
  have huniv : (⋃ c ∈ (Finset.univ : Finset G.ConnectedComponent), c.supp) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact ⟨G.connectedComponentMk v, Finset.mem_univ _, rfl⟩
  let isoUniv : G ≃g G.induce (⋃ c ∈ (Finset.univ : Finset G.ConnectedComponent), c.supp) :=
    ⟨{ toFun := fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩
       invFun := Subtype.val
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl }, Iff.rfl⟩
  exact ⟨cs, ps, hcs, hps, ⟨isoUniv.trans isoU⟩⟩

end Decomposition

end PaperLib.SimpleGraph
