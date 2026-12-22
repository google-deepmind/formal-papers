/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite Directed Trees, Vogel's Defect Count, and Tree Surgery

This module develops the combinatorial theory of finite directed trees underlying Vogel's
algorithm for transforming closed Seifert circle graphs into closed braids:

1. **Finite directed trees (`PaperLib.KnotTheory.Braid.FiniteDirectedTree`)**: a finite connected
   directed multigraph `(V, E, src, tgt)` satisfying `|V| = |E| + 1`.
2. **Edge removal and two-sided partition**: removing any edge `e` disconnects the tree into two
   disjoint nonempty components, the source side `inLeftSide e` and the target side
   `inRightSide e`.
3. **Incoherent pairs and defect count**: two distinct edges `e₁, e₂` are incoherent
   (`IsIncoherent`) when they point toward each other or away from each other across the unique
   path connecting them; `defectCount` counts ordered incoherent pairs.
4. **Directed-path characterization**: a finite directed tree has `defectCount = 0` if and only if
   it is a directed path (`exists_directedPath_of_defectCount_eq_zero`), and whenever
   `0 < defectCount` it admits either a shared-target or shared-source fork
   (`exists_fork_of_defectCount_pos`).
5. **Vogel tree surgery**: merging the distinct endpoints of a shared-target or shared-source fork
   and attaching a pendant leaf edge decreases `defectCount` by exactly `2`
   (`defectCount_add_two_of_vogelSurgery_tgt`, `defectCount_add_two_of_vogelSurgery_src`).
6. **Topological sorting**: every finite acyclic relation on `Fin n` admits an order-preserving
   enumeration (`exists_topological_order`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Braid.FiniteDirectedTree`
* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.IsIncoherent`
* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.defectCount`

## Main results

* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.exists_directedPath_of_defectCount_eq_zero`
* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.exists_fork_of_defectCount_pos`
* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.defectCount_add_two_of_vogelSurgery_tgt`
* `PaperLib.KnotTheory.Braid.FiniteDirectedTree.defectCount_add_two_of_vogelSurgery_src`
* `PaperLib.KnotTheory.Braid.exists_topological_order`

## References

* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
-/

public section

namespace PaperLib.KnotTheory.Braid

/-- A finite directed tree: a finite connected directed multigraph on vertex set `V` and edge set
`E` satisfying the tree Euler relation `|V| = |E| + 1`. -/
structure FiniteDirectedTree (V E : Type*) [Fintype V] [Fintype E] where
  /-- Source endpoint of each directed edge. -/
  src : E → V
  /-- Target endpoint of each directed edge. -/
  tgt : E → V
  /-- The underlying undirected multigraph is connected. -/
  connected : ∀ u v : V, Relation.ReflTransGen
    (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v
  /-- The tree relation between vertex and edge cardinalities. -/
  card_eq : Fintype.card V = Fintype.card E + 1

namespace FiniteDirectedTree

section SubgraphReach

private def AdjIn {V E : Type*} (src tgt : E → V) (S : Finset E) (a b : V) : Prop :=
  ∃ e ∈ S, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)

private def ReachIn {V E : Type*} (src tgt : E → V) (S : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (AdjIn src tgt S)

private lemma adjIn_symm {V E : Type*} {src tgt : E → V} {S : Finset E} {a b : V}
    (h : AdjIn src tgt S a b) : AdjIn src tgt S b a := by
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

private lemma reachIn_symm {V E : Type*} {src tgt : E → V} {S : Finset E} {a b : V}
    (h : ReachIn src tgt S a b) : ReachIn src tgt S b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .trans (.single (adjIn_symm step)) ih

private lemma reachIn_equivalence {V E : Type*} (src tgt : E → V) (S : Finset E) :
    Equivalence (ReachIn src tgt S) where
  refl _ := .refl
  symm h := reachIn_symm h
  trans h₁ h₂ := .trans h₁ h₂

private def reachSetoid {V E : Type*} (src tgt : E → V) (S : Finset E) : Setoid V :=
  ⟨ReachIn src tgt S, reachIn_equivalence src tgt S⟩

private lemma reachIn_mono {V E : Type*} {src tgt : E → V} {S₁ S₂ : Finset E}
    (hsub : S₁ ⊆ S₂) {a b : V} (h : ReachIn src tgt S₁ a b) : ReachIn src tgt S₂ a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ ↦ ⟨e, hsub he, h'⟩) a b h

private lemma reachIn_insert {V E : Type*} [DecidableEq E] {src tgt : E → V}
    {S : Finset E} {e : E} {u v : V} (h : ReachIn src tgt (insert e S) u v) :
    ReachIn src tgt S u v ∨
      ((ReachIn src tgt S u (src e) ∨ ReachIn src tgt S u (tgt e)) ∧
       (ReachIn src tgt S v (src e) ∨ ReachIn src tgt S v (tgt e))) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail w z _ step ih =>
    rcases step with ⟨e', he', hst⟩
    rw [Finset.mem_insert] at he'
    rcases he' with rfl | heS
    · right
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ih.elim Or.inl And.left, Or.inr .refl⟩
      · exact ⟨ih.elim Or.inr And.left, Or.inl .refl⟩
    · have hwz : ReachIn src tgt S w z := .single ⟨e', heS, hst⟩
      rcases ih with hS | ⟨hu', hw'⟩
      · exact Or.inl (hS.trans hwz)
      · exact Or.inr ⟨hu', hw'.imp (reachIn_symm hwz).trans (reachIn_symm hwz).trans⟩

private lemma card_le_add_components {V E : Type*} [Fintype V]
    (src tgt : E → V) (S : Finset E) :
    let _ : DecidableRel (reachSetoid src tgt S).r := Classical.decRel _
    Fintype.card V ≤ S.card + Fintype.card (Quotient (reachSetoid src tgt S)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hiff : ∀ u v : V, ReachIn src tgt ∅ u v ↔ u = v := fun u v ↦
      ⟨fun h ↦ by
        induction h with
        | refl => rfl
        | tail _ step _ => rcases step with ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e),
       fun h ↦ h ▸ .refl⟩
    have heq : Fintype.card (Quotient (reachSetoid src tgt ∅)) = Fintype.card V := by
      refine Fintype.card_congr (Equiv.ofBijective
        (Quotient.lift id (fun a b hab ↦ (hiff a b).mp hab)) ⟨?_, fun v ↦ ⟨⟦v⟧, rfl⟩⟩)
      intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b => exact Quotient.sound ((hiff a b).mpr hxy)
    have hcard : Fintype.card (Quotient (reachSetoid src tgt ∅)) = Fintype.card V := by
      convert heq
    simp [hcard]
  | @insert e S he ih =>
    let sS := reachSetoid src tgt S
    let sI := reachSetoid src tgt (insert e S)
    let q : Quotient sS → Quotient sI :=
      Quotient.lift (Quotient.mk sI)
        (fun _ _ h ↦ Quotient.sound (reachIn_mono (Finset.subset_insert e S) h))
    let b0 : Quotient sS := Quotient.mk sS (tgt e)
    have hinj : Function.Injective (fun x : {x : Quotient sS // x ≠ b0} ↦ q x.val) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      induction x using Quotient.inductionOn with
      | h u =>
        induction y using Quotient.inductionOn with
        | h v =>
          rcases reachIn_insert (Quotient.exact hxy) with hS | ⟨hu, hv⟩
          · exact Quotient.sound hS
          · have hua : ReachIn src tgt S u (src e) :=
            hu.resolve_right (fun h ↦ hx (Quotient.sound h))
            have hva : ReachIn src tgt S v (src e) :=
              hv.resolve_right (fun h ↦ hy (Quotient.sound h))
            exact Quotient.sound (hua.trans (reachIn_symm hva))
    have hcard_sub : Fintype.card {x : Quotient sS // x ≠ b0} ≤ Fintype.card (Quotient sI) :=
      Fintype.card_le_of_injective _ hinj
    have h1 : Fintype.card {x : Quotient sS // x = b0} = 1 := Fintype.card_unique
    have hsub_eq : Fintype.card {x : Quotient sS // x ≠ b0} + 1 = Fintype.card (Quotient sS) := by
      have hc := Fintype.card_subtype_compl (fun x : Quotient sS ↦ x = b0)
      have hpos : 0 < Fintype.card (Quotient sS) := Fintype.card_pos_iff.mpr ⟨b0⟩
      change Fintype.card {x : Quotient sS // ¬ x = b0} + 1 = Fintype.card (Quotient sS)
      omega
    have hih : Fintype.card V ≤ S.card + Fintype.card (Quotient sS) := by convert ih
    have hgoal : Fintype.card V ≤ (insert e S).card + Fintype.card (Quotient sI) := by
      rw [Finset.card_insert_of_notMem he]; omega
    convert hgoal

end SubgraphReach

section Basic

variable {V E : Type*} [Fintype V] [Fintype E] (T : FiniteDirectedTree V E)

/-- Undirected adjacency in `T` after deleting edge `e`. -/
def AdjWithout (e : E) (a b : V) : Prop :=
  ∃ e' : E, e' ≠ e ∧ ((T.src e' = a ∧ T.tgt e' = b) ∨ (T.src e' = b ∧ T.tgt e' = a))

/-- Undirected reachability in `T` after deleting edge `e`. -/
def ReachWithout (e : E) : V → V → Prop :=
  Relation.ReflTransGen (T.AdjWithout e)

theorem adjWithout_iff (e : E) (a b : V) :
    T.AdjWithout e a b ↔
      ∃ e' : E, e' ≠ e ∧ ((T.src e' = a ∧ T.tgt e' = b) ∨ (T.src e' = b ∧ T.tgt e' = a)) :=
  Iff.rfl

theorem reachWithout_def (e : E) :
    T.ReachWithout e = Relation.ReflTransGen (T.AdjWithout e) := by
  rfl

theorem adjWithout_symm {e : E} {a b : V} (h : T.AdjWithout e a b) :
    T.AdjWithout e b a := by
  rcases h with ⟨e', hne, h | h⟩
  · exact ⟨e', hne, Or.inr h⟩
  · exact ⟨e', hne, Or.inl h⟩

theorem reachWithout_refl (e : E) (v : V) : T.ReachWithout e v v :=
  Relation.ReflTransGen.refl

theorem reachWithout_symm {e : E} {a b : V} (h : T.ReachWithout e a b) :
    T.ReachWithout e b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .trans (.single (T.adjWithout_symm step)) ih

theorem reachWithout_trans {e : E} {a b c : V}
    (h₁ : T.ReachWithout e a b) (h₂ : T.ReachWithout e b c) :
    T.ReachWithout e a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reachWithout_equivalence (e : E) : Equivalence (T.ReachWithout e) where
  refl := T.reachWithout_refl e
  symm h := T.reachWithout_symm h
  trans h₁ h₂ := T.reachWithout_trans h₁ h₂

private lemma reachWithout_iff_reachIn_erase [DecidableEq E] (e : E) (u v : V) :
    T.ReachWithout e u v ↔ ReachIn T.src T.tgt (Finset.univ.erase e) u v := by
  have hadj : ∀ a b, T.AdjWithout e a b ↔ AdjIn T.src T.tgt (Finset.univ.erase e) a b := by
    intro a b; simp [AdjWithout, AdjIn, Finset.mem_erase]
  exact ⟨Relation.ReflTransGen.mono (fun a b h ↦ (hadj a b).mp h) u v,
    Relation.ReflTransGen.mono (fun a b h ↦ (hadj a b).mpr h) u v⟩

/-- Deleting any edge `e` disconnects its source from its target. -/
theorem not_reachWithout_src_tgt (e : E) : ¬ T.ReachWithout e (T.src e) (T.tgt e) := by
  classical
  intro hst
  have hall : ∀ u v : V, T.ReachWithout e u v := fun u v ↦ by
    induction T.connected u v with
    | refl => exact .refl
    | tail _ step ih =>
      refine ih.trans ?_
      rcases step with ⟨e', h'⟩
      by_cases he : e' = e
      · subst he
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hst
        · exact T.reachWithout_symm hst
      · exact .single ⟨e', he, h'⟩
  let S := Finset.univ.erase e
  have hle := card_le_add_components T.src T.tgt S
  have hsub : Subsingleton (Quotient (reachSetoid T.src T.tgt S)) := ⟨fun x y ↦ by
    induction x using Quotient.inductionOn with
    | h u =>
      induction y using Quotient.inductionOn with
      | h v => exact Quotient.sound ((T.reachWithout_iff_reachIn_erase e u v).mp (hall u v))⟩
  have hq : Fintype.card (Quotient (reachSetoid T.src T.tgt S)) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hle' : Fintype.card V ≤ S.card + Fintype.card (Quotient (reachSetoid T.src T.tgt S)) := by
    convert hle
  have hScard : S.card = Fintype.card E - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ e)]
  have hEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have hVcard := T.card_eq
  omega

/-- No edge in a finite directed tree is a self-loop. -/
theorem src_ne_tgt (e : E) : T.src e ≠ T.tgt e :=
  fun h ↦ T.not_reachWithout_src_tgt e (h ▸ T.reachWithout_refl e (T.src e))

/-- Every vertex is reachable without `e` from either `T.src e` or `T.tgt e`. -/
theorem reachWithout_src_or_tgt (e : E) (v : V) :
    T.ReachWithout e (T.src e) v ∨ T.ReachWithout e (T.tgt e) v := by
  classical
  have hconn : ReachIn T.src T.tgt (insert e (Finset.univ.erase e)) (T.src e) v := by
    rw [Finset.insert_erase (Finset.mem_univ e)]
    exact Relation.ReflTransGen.mono (fun _ _ ⟨e', h'⟩ ↦ ⟨e', Finset.mem_univ e', h'⟩)
      _ _ (T.connected (T.src e) v)
  rcases reachIn_insert hconn with hS | ⟨_, hv⟩
  · exact Or.inl ((T.reachWithout_iff_reachIn_erase e _ _).mpr hS)
  · exact hv.imp (fun h ↦ (T.reachWithout_iff_reachIn_erase e _ _).mpr (reachIn_symm h))
      (fun h ↦ (T.reachWithout_iff_reachIn_erase e _ _).mpr (reachIn_symm h))

/-- The vertex `v` lies on the source (left) side of edge `e`. -/
def inLeftSide (e : E) (v : V) : Prop :=
  T.ReachWithout e (T.src e) v

/-- The vertex `v` lies on the target (right) side of edge `e`. -/
def inRightSide (e : E) (v : V) : Prop :=
  T.ReachWithout e (T.tgt e) v

theorem inLeftSide_iff (e : E) (v : V) :
    T.inLeftSide e v ↔ T.ReachWithout e (T.src e) v :=
  Iff.rfl

theorem inRightSide_iff (e : E) (v : V) :
    T.inRightSide e v ↔ T.ReachWithout e (T.tgt e) v :=
  Iff.rfl

theorem inLeftSide_or_inRightSide (e : E) (v : V) :
    T.inLeftSide e v ∨ T.inRightSide e v :=
  T.reachWithout_src_or_tgt e v

theorem not_inLeftSide_and_inRightSide (e : E) (v : V) :
    ¬ (T.inLeftSide e v ∧ T.inRightSide e v) :=
  fun ⟨hL, hR⟩ ↦ T.not_reachWithout_src_tgt e (T.reachWithout_trans hL (T.reachWithout_symm hR))

theorem inLeftSide_iff_not_inRightSide (e : E) (v : V) :
    T.inLeftSide e v ↔ ¬ T.inRightSide e v :=
  ⟨fun hL hR ↦ T.not_inLeftSide_and_inRightSide e v ⟨hL, hR⟩,
   fun hnR ↦ (T.inLeftSide_or_inRightSide e v).resolve_right hnR⟩

theorem inRightSide_iff_not_inLeftSide (e : E) (v : V) :
    T.inRightSide e v ↔ ¬ T.inLeftSide e v :=
  ⟨fun hR hL ↦ T.not_inLeftSide_and_inRightSide e v ⟨hL, hR⟩,
   fun hnL ↦ (T.inLeftSide_or_inRightSide e v).resolve_left hnL⟩

@[simp]
theorem inLeftSide_src (e : E) : T.inLeftSide e (T.src e) :=
  T.reachWithout_refl e (T.src e)

@[simp]
theorem inRightSide_tgt (e : E) : T.inRightSide e (T.tgt e) :=
  T.reachWithout_refl e (T.tgt e)

@[simp]
theorem not_inLeftSide_tgt (e : E) : ¬ T.inLeftSide e (T.tgt e) :=
  T.not_reachWithout_src_tgt e

@[simp]
theorem not_inRightSide_src (e : E) : ¬ T.inRightSide e (T.src e) :=
  fun h ↦ T.not_reachWithout_src_tgt e (T.reachWithout_symm h)

theorem inLeftSide_src_iff_tgt {e e' : E} (hne : e' ≠ e) :
    T.inLeftSide e (T.src e') ↔ T.inLeftSide e (T.tgt e') :=
  have step : T.AdjWithout e (T.src e') (T.tgt e') := ⟨e', hne, Or.inl ⟨rfl, rfl⟩⟩
  ⟨fun h ↦ T.reachWithout_trans h (.single step),
   fun h ↦ T.reachWithout_trans h (.single (T.adjWithout_symm step))⟩

theorem inRightSide_src_iff_tgt {e e' : E} (hne : e' ≠ e) :
    T.inRightSide e (T.src e') ↔ T.inRightSide e (T.tgt e') :=
  have step : T.AdjWithout e (T.src e') (T.tgt e') := ⟨e', hne, Or.inl ⟨rfl, rfl⟩⟩
  ⟨fun h ↦ T.reachWithout_trans h (.single step),
   fun h ↦ T.reachWithout_trans h (.single (T.adjWithout_symm step))⟩

/-- Reverse all edge orientations in a finite directed tree. -/
def reverse (T : FiniteDirectedTree V E) : FiniteDirectedTree V E where
  src := T.tgt
  tgt := T.src
  connected u v := Relation.ReflTransGen.mono
    (fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm.imp And.symm And.symm⟩) u v (T.connected u v)
  card_eq := T.card_eq

@[simp]
theorem reverse_src (e : E) : T.reverse.src e = T.tgt e := by rfl

@[simp]
theorem reverse_tgt (e : E) : T.reverse.tgt e = T.src e := by rfl

@[simp]
theorem reverse_reverse : T.reverse.reverse = T := by cases T; rfl

theorem adjWithout_reverse (e : E) (a b : V) :
    T.reverse.AdjWithout e a b ↔ T.AdjWithout e a b := by
  constructor <;> rintro ⟨e', hne, h⟩ <;> exact ⟨e', hne, h.symm.imp And.symm And.symm⟩

theorem reachWithout_reverse (e : E) (a b : V) :
    T.reverse.ReachWithout e a b ↔ T.ReachWithout e a b :=
  ⟨Relation.ReflTransGen.mono (fun _ _ h ↦ (T.adjWithout_reverse e _ _).mp h) a b,
   Relation.ReflTransGen.mono (fun _ _ h ↦ (T.adjWithout_reverse e _ _).mpr h) a b⟩

@[simp]
theorem inLeftSide_reverse (e : E) (v : V) :
    T.reverse.inLeftSide e v ↔ T.inRightSide e v :=
  T.reachWithout_reverse e (T.tgt e) v

@[simp]
theorem inRightSide_reverse (e : E) (v : V) :
    T.reverse.inRightSide e v ↔ T.inLeftSide e v :=
  T.reachWithout_reverse e (T.src e) v

end Basic

section Defect

variable {V E : Type*} [Fintype V] [Fintype E] (T : FiniteDirectedTree V E)

/-- Two distinct edges are incoherent in Vogel's sense when they are oriented either both toward
each other or both away from each other along the unique tree path between them. -/
def IsIncoherent (e₁ e₂ : E) : Prop :=
  e₁ ≠ e₂ ∧
    ((T.inRightSide e₁ (T.src e₂) ∧ T.inRightSide e₂ (T.src e₁)) ∨
     (T.inLeftSide e₁ (T.src e₂) ∧ T.inLeftSide e₂ (T.src e₁)))

theorem isIncoherent_iff (e₁ e₂ : E) :
    T.IsIncoherent e₁ e₂ ↔
      e₁ ≠ e₂ ∧
        ((T.inRightSide e₁ (T.src e₂) ∧ T.inRightSide e₂ (T.src e₁)) ∨
         (T.inLeftSide e₁ (T.src e₂) ∧ T.inLeftSide e₂ (T.src e₁))) :=
  Iff.rfl

theorem isIncoherent_symm {e₁ e₂ : E} (h : T.IsIncoherent e₁ e₂) :
    T.IsIncoherent e₂ e₁ := by
  rcases h with ⟨hne, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact ⟨hne.symm, Or.inl ⟨h₂, h₁⟩⟩
  · exact ⟨hne.symm, Or.inr ⟨h₂, h₁⟩⟩

theorem isIncoherent_irrefl (e : E) : ¬ T.IsIncoherent e e :=
  fun h ↦ h.1 rfl

@[simp]
theorem isIncoherent_reverse (e₁ e₂ : E) :
    T.reverse.IsIncoherent e₁ e₂ ↔ T.IsIncoherent e₁ e₂ := by
  simp only [IsIncoherent, inRightSide_reverse, inLeftSide_reverse, reverse_src]
  refine and_congr_right fun hne ↦ ?_
  rw [T.inLeftSide_src_iff_tgt hne.symm, T.inLeftSide_src_iff_tgt hne,
      T.inRightSide_src_iff_tgt hne.symm, T.inRightSide_src_iff_tgt hne, or_comm]

theorem isIncoherent_of_tgt_eq {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂) :
    T.IsIncoherent e₁ e₂ := by
  refine ⟨hne, Or.inl ⟨?_, ?_⟩⟩
  · rw [T.inRightSide_src_iff_tgt hne.symm, ← htgt]; exact T.inRightSide_tgt e₁
  · rw [T.inRightSide_src_iff_tgt hne, htgt]; exact T.inRightSide_tgt e₂

theorem isIncoherent_of_src_eq {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hsrc : T.src e₁ = T.src e₂) :
    T.IsIncoherent e₁ e₂ := by
  refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
  · rw [← hsrc]; exact T.inLeftSide_src e₁
  · rw [hsrc]; exact T.inLeftSide_src e₂

/-- The number of ordered incoherent edge pairs in `T`. -/
noncomputable def defectCount : ℕ :=
  let _ : DecidablePred (fun p : E × E ↦ T.IsIncoherent p.1 p.2) := Classical.decPred _
  (Finset.univ.filter (fun p : E × E ↦ T.IsIncoherent p.1 p.2)).card

theorem defectCount_eq_card :
    T.defectCount =
      @Finset.card (E × E)
        (@Finset.filter (E × E) (fun p ↦ T.IsIncoherent p.1 p.2) (Classical.decPred _)
          Finset.univ) := by
  rfl

theorem defectCount_eq_zero_iff :
    T.defectCount = 0 ↔ ∀ e₁ e₂ : E, ¬ T.IsIncoherent e₁ e₂ := by
  classical
  simp only [defectCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_true_left, Prod.forall]

theorem defectCount_pos_iff :
    0 < T.defectCount ↔ ∃ e₁ e₂ : E, T.IsIncoherent e₁ e₂ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, T.defectCount_eq_zero_iff]
  push Not
  rfl

@[simp]
theorem defectCount_reverse : T.reverse.defectCount = T.defectCount := by
  classical
  simp only [defectCount]
  congr 1
  ext ⟨e₁, e₂⟩
  simp [T.isIncoherent_reverse]

end Defect

section DirectedPath

variable {V E : Type*} [Fintype V] [Fintype E] (T : FiniteDirectedTree V E)

private lemma chain_injective {n : ℕ}
    (htgt : Function.Injective T.tgt) {v₀ : V} (hv₀ : ∀ e : E, T.tgt e ≠ v₀)
    {v : Fin (n + 1) → V} {e : Fin n → E} (h0 : v 0 = v₀)
    (hstep : ∀ i : Fin n, T.src (e i) = v i.castSucc ∧ T.tgt (e i) = v i.succ) :
    Function.Injective v := by
  have hlt : ∀ (i j : Fin (n + 1)), i < j → v i ≠ v j := by
    intro i
    induction hi : i.val generalizing i with
    | zero =>
      intro j hj heq
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hjsucc : j'.succ = j := Fin.ext (by simp [j']; omega)
      have h1 : T.tgt (e j') = v j := by rw [← hjsucc]; exact (hstep j').2
      rw [show i = 0 from Fin.ext hi, h0] at heq
      exact hv₀ (e j') (h1.trans heq.symm)
    | succ k ih =>
      intro j hj heq
      let i' : Fin n := ⟨k, by omega⟩
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hisucc : i'.succ = i := Fin.ext (by simp [i', hi])
      have hjsucc : j'.succ = j := Fin.ext (by simp [j']; omega)
      have hee : e i' = e j' := htgt (by
        rw [← hisucc, ← hjsucc] at heq; exact (hstep i').2.trans (heq.trans (hstep j').2.symm))
      have hsv : v i'.castSucc = v j'.castSucc := by rw [← (hstep i').1, ← (hstep j').1, hee]
      exact ih i'.castSucc rfl j'.castSucc (by simp [Fin.lt_def, i', j']; omega) hsv
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hlt i j h)
  · exact h
  · exact absurd hij.symm (hlt j i h)

private lemma exists_directed_chain
    (hsrc : Function.Injective T.src) (htgt : Function.Injective T.tgt)
    {v₀ : V} (hv₀ : ∀ e : E, T.tgt e ≠ v₀) :
    ∀ k : ℕ, k ≤ Fintype.card E →
      ∃ (v : Fin (k + 1) → V) (e : Fin k → E),
        v 0 = v₀ ∧ ∀ i : Fin k, T.src (e i) = v i.castSucc ∧ T.tgt (e i) = v i.succ := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨fun _ ↦ v₀, Fin.elim0, rfl, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨v, e, h0, hstep⟩
    have hex : ∃ eNext : E, T.src eNext = v (Fin.last k) := by
      by_contra hno
      push Not at hno
      have hclosed : ∀ u : V, u ∈ Set.range v := fun u ↦ by
        induction T.connected v₀ u with
        | refl => exact ⟨0, h0⟩
        | @tail a b _ step ihu =>
          rcases ihu with ⟨j, rfl⟩
          rcases step with ⟨e', ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
          · have hjlt : j.val < k := by
              by_contra hge
              have hlast : j = Fin.last k := Fin.ext (by simp; omega)
              exact hno e' (hlast ▸ hs)
            let j' : Fin k := ⟨j.val, hjlt⟩
            have he' : e' = e j' := hsrc (hs.trans (by
              rw [show j = j'.castSucc from Fin.ext rfl]; exact (hstep j').1.symm))
            exact ⟨j'.succ, by rw [← (hstep j').2, ← he', ht]⟩
          · have hjpos : 0 < j.val := by
              by_contra h0j
              have hjz : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
              exact hv₀ e' (by rw [← h0, ← hjz]; exact ht)
            let j' : Fin k := ⟨j.val - 1, by omega⟩
            have hjsucc : j'.succ = j := Fin.ext (by simp [j']; omega)
            have he' : e' = e j' := htgt (ht.trans (by rw [← hjsucc]; exact (hstep j').2.symm))
            exact ⟨j'.castSucc, by rw [← (hstep j').1, ← he', hs]⟩
      have hcard := Fintype.card_le_of_surjective v hclosed
      simp only [Fintype.card_fin] at hcard
      have hV := T.card_eq
      omega
    rcases hex with ⟨eNext, heNext⟩
    refine ⟨Fin.snoc v (T.tgt eNext), Fin.snoc e eNext, by simp [Fin.snoc, h0], fun i ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, Fin.snoc_castSucc, heNext]
    · intro j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
        show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
      exact hstep j

/-- A finite directed tree with injective source and target maps is a directed path. -/
theorem exists_directedPath_of_injective
    (hsrc : Function.Injective T.src) (htgt : Function.Injective T.tgt) :
    ∃ (vEquiv : Fin (Fintype.card E + 1) ≃ V) (eEquiv : Fin (Fintype.card E) ≃ E),
      ∀ i : Fin (Fintype.card E),
        T.src (eEquiv i) = vEquiv i.castSucc ∧ T.tgt (eEquiv i) = vEquiv i.succ := by
  have hex₀ : ∃ v₀ : V, ∀ e : E, T.tgt e ≠ v₀ := by
    by_contra hno
    push Not at hno
    have hle := Fintype.card_le_of_surjective T.tgt hno
    have hV := T.card_eq
    omega
  rcases hex₀ with ⟨v₀, hv₀⟩
  rcases T.exists_directed_chain hsrc htgt hv₀ (Fintype.card E) le_rfl with ⟨v, e, h0, hstep⟩
  have hvinj : Function.Injective v := T.chain_injective htgt hv₀ h0 hstep
  have hvbij : Function.Bijective v :=
    (Fintype.bijective_iff_injective_and_card v).mpr ⟨hvinj, by simp [T.card_eq]⟩
  have heinj : Function.Injective e := fun i j hij ↦
    Fin.castSucc_injective _ (hvinj (by rw [← (hstep i).1, ← (hstep j).1, hij]))
  have hebij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨heinj, by simp⟩
  exact ⟨Equiv.ofBijective v hvbij, Equiv.ofBijective e hebij, hstep⟩

private lemma defectCount_eq_zero_of_directedPath
    (vEquiv : Fin (Fintype.card E + 1) ≃ V) (eEquiv : Fin (Fintype.card E) ≃ E)
    (hpath : ∀ i : Fin (Fintype.card E),
      T.src (eEquiv i) = vEquiv i.castSucc ∧ T.tgt (eEquiv i) = vEquiv i.succ) :
    T.defectCount = 0 := by
  have hleft : ∀ (i : Fin (Fintype.card E)) (j : Fin (Fintype.card E + 1)),
      j.val ≤ i.val → T.inLeftSide (eEquiv i) (vEquiv j) := by
    intro i j hle
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val + d = i.val := ⟨i.val - j.val, by omega⟩
    induction d generalizing j with
    | zero =>
      rw [show j = i.castSucc from Fin.ext (by simp; omega), ← (hpath i).1]
      exact T.inLeftSide_src (eEquiv i)
    | succ d ih =>
      let j' : Fin (Fintype.card E) := ⟨j.val, by omega⟩
      have hne : eEquiv j' ≠ eEquiv i := fun h ↦ by
        have : j'.val = i.val := congrArg Fin.val (eEquiv.injective h)
        simp [j'] at this; omega
      have hstep : T.AdjWithout (eEquiv i) (vEquiv j'.succ) (vEquiv j) := by
        rw [show j = j'.castSucc from Fin.ext rfl, ← (hpath j').1, ← (hpath j').2]
        exact ⟨eEquiv j', hne, Or.inr ⟨rfl, rfl⟩⟩
      exact T.reachWithout_trans (ih j'.succ (by simp [j']; omega) (by simp [j']; omega))
        (.single hstep)
  have hright : ∀ (i : Fin (Fintype.card E)) (j : Fin (Fintype.card E + 1)),
      i.val < j.val → T.inRightSide (eEquiv i) (vEquiv j) := by
    intro i j hlt
    obtain ⟨d, hd⟩ : ∃ d : ℕ, i.val + 1 + d = j.val := ⟨j.val - (i.val + 1), by omega⟩
    induction d generalizing j with
    | zero =>
      rw [show j = i.succ from Fin.ext (by simp; omega), ← (hpath i).2]
      exact T.inRightSide_tgt (eEquiv i)
    | succ d ih =>
      let j' : Fin (Fintype.card E) := ⟨j.val - 1, by omega⟩
      have hne : eEquiv j' ≠ eEquiv i := fun h ↦ by
        have : j'.val = i.val := congrArg Fin.val (eEquiv.injective h)
        simp [j'] at this; omega
      have hstep : T.AdjWithout (eEquiv i) (vEquiv j'.castSucc) (vEquiv j) := by
        rw [show j = j'.succ from Fin.ext (by simp [j']; omega), ← (hpath j').1, ← (hpath j').2]
        exact ⟨eEquiv j', hne, Or.inl ⟨rfl, rfl⟩⟩
      exact T.reachWithout_trans (ih j'.castSucc (by simp [j']; omega) (by simp [j']; omega))
        (.single hstep)
  rw [T.defectCount_eq_zero_iff]
  intro e₁ e₂ hinc
  obtain ⟨i, rfl⟩ := eEquiv.surjective e₁
  obtain ⟨j, rfl⟩ := eEquiv.surjective e₂
  have hlt_case : ∀ a b : Fin (Fintype.card E), a.val < b.val →
      ¬ T.IsIncoherent (eEquiv a) (eEquiv b) := fun a b hab h ↦ by
    have hR : T.inRightSide (eEquiv a) (T.src (eEquiv b)) :=
      (hpath b).1 ▸ hright a b.castSucc hab
    have hL : T.inLeftSide (eEquiv b) (T.src (eEquiv a)) :=
      (hpath a).1 ▸ hleft b a.castSucc (Nat.le_of_lt hab)
    rcases h.2 with ⟨_, hRb⟩ | ⟨hLa, _⟩
    · exact T.not_inLeftSide_and_inRightSide (eEquiv b) (T.src (eEquiv a)) ⟨hL, hRb⟩
    · exact T.not_inLeftSide_and_inRightSide (eEquiv a) (T.src (eEquiv b)) ⟨hLa, hR⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact hlt_case i j hij hinc
  · exact hinc.1 (congrArg eEquiv (Fin.ext hij))
  · exact hlt_case j i hij (T.isIncoherent_symm hinc)

/-- A finite directed tree with zero defect count is a directed path. -/
theorem exists_directedPath_of_defectCount_eq_zero (h0 : T.defectCount = 0) :
    ∃ (vEquiv : Fin (Fintype.card E + 1) ≃ V) (eEquiv : Fin (Fintype.card E) ≃ E),
      ∀ i : Fin (Fintype.card E),
        T.src (eEquiv i) = vEquiv i.castSucc ∧ T.tgt (eEquiv i) = vEquiv i.succ := by
  have hno := T.defectCount_eq_zero_iff.mp h0
  exact T.exists_directedPath_of_injective
    (fun e₁ e₂ h ↦ by_contra fun hne ↦ hno e₁ e₂ (T.isIncoherent_of_src_eq hne h))
    (fun e₁ e₂ h ↦ by_contra fun hne ↦ hno e₁ e₂ (T.isIncoherent_of_tgt_eq hne h))

/-- Every finite directed tree with positive defect count has either two distinct edges sharing a
target or two distinct edges sharing a source. -/
theorem exists_fork_of_defectCount_pos (hpos : 0 < T.defectCount) :
    (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ T.tgt e₁ = T.tgt e₂) ∨
      (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ T.src e₁ = T.src e₂) := by
  by_contra hno
  push Not at hno
  rcases T.exists_directedPath_of_injective
    (fun e₁ e₂ h ↦ by_contra fun hne ↦ hno.2 e₁ e₂ hne h)
    (fun e₁ e₂ h ↦ by_contra fun hne ↦ hno.1 e₁ e₂ hne h) with ⟨vEquiv, eEquiv, hpath⟩
  have h0 := T.defectCount_eq_zero_of_directedPath vEquiv eEquiv hpath
  omega

end DirectedPath

section VogelSurgery

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

private lemma reachIn_erase₂_of_inLeftSide [DecidableEq E]
    (T : FiniteDirectedTree V E) {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂)
    {v : V} (hv : T.inLeftSide e₁ v) :
    ReachIn T.src T.tgt ((Finset.univ.erase e₁).erase e₂) (T.src e₁) v := by
  have hR₂_src : T.inRightSide e₁ (T.src e₂) := by
    rw [T.inRightSide_src_iff_tgt hne.symm, ← htgt]; exact T.inRightSide_tgt e₁
  have hR₂_tgt : T.inRightSide e₁ (T.tgt e₂) := htgt ▸ T.inRightSide_tgt e₁
  have haux : ∀ u : V, T.ReachWithout e₁ (T.src e₁) u →
      ReachIn T.src T.tgt ((Finset.univ.erase e₁).erase e₂) (T.src e₁) u := fun u hu ↦ by
    induction hu with
    | refl => exact .refl
    | @tail a b hab step ih =>
      rcases step with ⟨e', he'1, hst⟩
      have he'2 : e' ≠ e₂ := by
        rintro rfl
        rcases hst with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact T.not_inLeftSide_and_inRightSide e₁ _ ⟨hab, hR₂_src⟩
        · exact T.not_inLeftSide_and_inRightSide e₁ _ ⟨hab, hR₂_tgt⟩
      exact ih.trans (.single ⟨e', by simp [Finset.mem_erase, he'2, he'1], hst⟩)
  exact haux v hv

private lemma reachIn_erase₂_of_inRightSide_both [DecidableEq E]
    (T : FiniteDirectedTree V E) {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂)
    {v : V} (hR₁ : T.inRightSide e₁ v) (hR₂ : T.inRightSide e₂ v) :
    ReachIn T.src T.tgt ((Finset.univ.erase e₁).erase e₂) (T.tgt e₁) v := by
  have h1 : ReachIn T.src T.tgt (insert e₂ ((Finset.univ.erase e₁).erase e₂)) (T.tgt e₁) v := by
    rw [Finset.insert_erase (by simp [Finset.mem_erase, hne.symm])]
    exact (T.reachWithout_iff_reachIn_erase e₁ (T.tgt e₁) v).mp hR₁
  rcases reachIn_insert h1 with hS | ⟨_, hvs | hvt⟩
  · exact hS
  · exfalso
    have hL₂ : T.inLeftSide e₂ v := by
      rw [T.inLeftSide_iff, T.reachWithout_iff_reachIn_erase]
      refine reachIn_mono (fun x hx ↦ ?_) (reachIn_symm hvs)
      simp only [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_univ x⟩
    exact T.not_inLeftSide_and_inRightSide e₂ v ⟨hL₂, hR₂⟩
  · exact reachIn_symm (htgt ▸ hvt)

private lemma inRightSide_of_inLeftSide_fork
    (T : FiniteDirectedTree V E) {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂)
    {v : V} (hv : T.inLeftSide e₁ v) : T.inRightSide e₂ v := by
  classical
  have h2 : T.ReachWithout e₂ (T.src e₁) v := by
    rw [T.reachWithout_iff_reachIn_erase]
    refine reachIn_mono (fun x hx ↦ ?_) (reachIn_erase₂_of_inLeftSide T hne htgt hv)
    simp only [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, Finset.mem_univ x⟩
  have h3 : T.inRightSide e₂ (T.src e₁) := by
    rw [T.inRightSide_src_iff_tgt hne, htgt]; exact T.inRightSide_tgt e₂
  exact T.reachWithout_trans h3 h2

/-- Vogel surgery at a shared-target fork decreases the defect count by exactly `2`. -/
theorem defectCount_add_two_of_vogelSurgery_tgt
    (T : FiniteDirectedTree V E) (T' : FiniteDirectedTree V' E')
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂)
    (eEquiv : E ≃ E') (q : V → V') (vNew : V')
    (hq_merge : q (T.src e₁) = q (T.src e₂))
    (hvNew : ∀ v, q v ≠ vNew)
    (hsrc₁ : T'.src (eEquiv e₁) = q (T.src e₁))
    (htgt₁ : T'.tgt (eEquiv e₁) = q (T.tgt e₁))
    (hsrc₂ : T'.src (eEquiv e₂) = vNew)
    (htgt₂ : T'.tgt (eEquiv e₂) = q (T.src e₁))
    (hother : ∀ e, e ≠ e₁ → e ≠ e₂ →
      T'.src (eEquiv e) = q (T.src e) ∧ T'.tgt (eEquiv e) = q (T.tgt e)) :
    T'.defectCount + 2 = T.defectCount := by
  classical
  have hR'_e2 : ∀ v : V, T'.inRightSide (eEquiv e₂) (q v) := fun v ↦ by
    rw [T'.inRightSide_iff_not_inLeftSide]
    intro hL
    have haux : ∀ x : V', T'.ReachWithout (eEquiv e₂) (T'.src (eEquiv e₂)) x →
        T'.src (eEquiv e₂) = x := fun x hx ↦ by
      induction hx with
      | refl => rfl
      | tail _ step ih =>
        rcases step with ⟨e', he', hst⟩
        obtain ⟨e0, rfl⟩ := eEquiv.surjective e'
        have he02 : e0 ≠ e₂ := fun h ↦ he' (congrArg eEquiv h)
        have hsrc_in : ∃ u, T'.src (eEquiv e0) = q u :=
          if h1 : e0 = e₁ then ⟨T.src e₁, h1 ▸ hsrc₁⟩ else ⟨T.src e0, (hother e0 h1 he02).1⟩
        have htgt_in : ∃ u, T'.tgt (eEquiv e0) = q u :=
          if h1 : e0 = e₁ then ⟨T.tgt e₁, h1 ▸ htgt₁⟩ else ⟨T.tgt e0, (hother e0 h1 he02).2⟩
        rw [← ih, hsrc₂] at hst
        rcases hst with ⟨hs, _⟩ | ⟨_, ht⟩
        · rcases hsrc_in with ⟨u, hu⟩; exact absurd (hu.symm.trans hs) (hvNew u)
        · rcases htgt_in with ⟨u, hu⟩; exact absurd (hu.symm.trans ht) (hvNew u)
    exact hvNew v ((haux (q v) hL).symm.trans hsrc₂)
  have hmap_erase₂ : ∀ {u v : V},
      ReachIn T.src T.tgt ((Finset.univ.erase e₁).erase e₂) u v →
      T'.ReachWithout (eEquiv e₁) (q u) (q v) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with ⟨e0, he0, hst⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he0
      have ho := hother e0 he0.2 he0.1
      refine ih.trans (.single ⟨eEquiv e0, fun h ↦ he0.2 (eEquiv.injective h), ?_⟩)
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ho.1, ho.2⟩
      · exact Or.inr ⟨ho.1, ho.2⟩
  have hL'_e1_iff : ∀ v : V,
      T'.inLeftSide (eEquiv e₁) (q v) ↔ T.inLeftSide e₁ v ∨ T.inLeftSide e₂ v := fun v ↦ by
    refine ⟨fun hL' ↦ by_contra fun hno ↦ ?_, ?_⟩
    · push Not at hno
      have hR' : T'.inRightSide (eEquiv e₁) (q v) := by
        rw [T'.inRightSide_iff, htgt₁]
        exact hmap_erase₂ (reachIn_erase₂_of_inRightSide_both T hne htgt
          ((T.inRightSide_iff_not_inLeftSide e₁ v).mpr hno.1)
          ((T.inRightSide_iff_not_inLeftSide e₂ v).mpr hno.2))
      exact T'.not_inLeftSide_and_inRightSide (eEquiv e₁) (q v) ⟨hL', hR'⟩
    · rintro (h1 | h2)
      · rw [T'.inLeftSide_iff, hsrc₁]
        exact hmap_erase₂ (reachIn_erase₂_of_inLeftSide T hne htgt h1)
      · rw [T'.inLeftSide_iff, hsrc₁, hq_merge]
        have h2' := reachIn_erase₂_of_inLeftSide T hne.symm htgt.symm h2
        rw [show (Finset.univ.erase e₂).erase e₁ = (Finset.univ.erase e₁).erase e₂ by
          ext x; simp [Finset.mem_erase, and_comm]] at h2'
        exact hmap_erase₂ h2'
  have hmap_other : ∀ {e : E}, e ≠ e₁ → e ≠ e₂ → ∀ {u v : V},
      T.ReachWithout e u v → T'.ReachWithout (eEquiv e) (q u) (q v) := by
    intro e he1 he2 u v huv
    induction huv with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with ⟨e0, he0, hst⟩
      refine ih.trans (.single ?_)
      by_cases h01 : e0 = e₁
      · rw [h01] at hst
        refine ⟨eEquiv e₁, fun h ↦ he1 (eEquiv.injective h).symm, ?_⟩
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hsrc₁, htgt₁⟩
        · exact Or.inr ⟨hsrc₁, htgt₁⟩
      · by_cases h02 : e0 = e₂
        · rw [h02] at hst
          refine ⟨eEquiv e₁, fun h ↦ he1 (eEquiv.injective h).symm, ?_⟩
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hsrc₁.trans hq_merge, htgt₁.trans (congrArg q htgt)⟩
          · exact Or.inr ⟨hsrc₁.trans hq_merge, htgt₁.trans (congrArg q htgt)⟩
        · have ho := hother e0 h01 h02
          refine ⟨eEquiv e0, fun h ↦ he0 (eEquiv.injective h), ?_⟩
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨ho.1, ho.2⟩
          · exact Or.inr ⟨ho.1, ho.2⟩
  have hL'_other_iff : ∀ {e : E}, e ≠ e₁ → e ≠ e₂ → ∀ v : V,
      T'.inLeftSide (eEquiv e) (q v) ↔ T.inLeftSide e v := by
    intro e he1 he2 v
    have ho := hother e he1 he2
    refine ⟨fun hL' ↦ by_contra fun hnL ↦ ?_, fun hL ↦ ?_⟩
    · have hR' : T'.inRightSide (eEquiv e) (q v) := by
        rw [T'.inRightSide_iff, ho.2]
        exact hmap_other he1 he2 ((T.inRightSide_iff_not_inLeftSide e v).mpr hnL)
      exact T'.not_inLeftSide_and_inRightSide (eEquiv e) (q v) ⟨hL', hR'⟩
    · rw [T'.inLeftSide_iff, ho.1]; exact hmap_other he1 he2 hL
  have hR'_other_iff : ∀ {e : E}, e ≠ e₁ → e ≠ e₂ → ∀ v : V,
      T'.inRightSide (eEquiv e) (q v) ↔ T.inRightSide e v := fun he1 he2 v ↦ by
    rw [T'.inRightSide_iff_not_inLeftSide, T.inRightSide_iff_not_inLeftSide,
        hL'_other_iff he1 he2 v]
  have hnot_inc'_12 : ¬ T'.IsIncoherent (eEquiv e₁) (eEquiv e₂) := fun h ↦ by
    have hL1 : T'.inLeftSide (eEquiv e₁) (T'.src (eEquiv e₂)) := by
      rw [T'.inLeftSide_src_iff_tgt (fun h' ↦ hne.symm (eEquiv.injective h')), htgt₂, ← hsrc₁]
      exact T'.inLeftSide_src (eEquiv e₁)
    have hR2 : T'.inRightSide (eEquiv e₂) (T'.src (eEquiv e₁)) := hsrc₁ ▸ hR'_e2 (T.src e₁)
    rcases h.2 with ⟨hR1, _⟩ | ⟨_, hL2⟩
    · exact T'.not_inLeftSide_and_inRightSide _ _ ⟨hL1, hR1⟩
    · exact T'.not_inLeftSide_and_inRightSide _ _ ⟨hL2, hR2⟩
  have hside_a_12 : ∀ (a : E), a ≠ e₁ → a ≠ e₂ →
      (T.inRightSide a (T.src e₂) ↔ T.inRightSide a (T.src e₁)) := fun a ha1 ha2 ↦ by
    rw [T.inRightSide_src_iff_tgt ha2.symm, ← htgt, ← T.inRightSide_src_iff_tgt ha1.symm]
  have hside_a'_2 : ∀ (a : E), a ≠ e₁ → a ≠ e₂ →
      (T'.inRightSide (eEquiv a) (T'.src (eEquiv e₂)) ↔ T.inRightSide a (T.src e₁)) :=
    fun a ha1 ha2 ↦ by
      rw [T'.inRightSide_src_iff_tgt (fun h ↦ ha2.symm (eEquiv.injective h)), htgt₂,
          hR'_other_iff ha1 ha2]
  let isB : E → Prop := fun a ↦ a ≠ e₁ ∧ a ≠ e₂ ∧ T.inLeftSide e₂ (T.src a)
  let swap12 : E → E := fun b ↦ if b = e₁ then e₂ else if b = e₂ then e₁ else b
  have hswap_invol : ∀ b, swap12 (swap12 b) = b := fun b ↦ by
    by_cases h1 : b = e₁
    · rw [h1]; simp [swap12, hne.symm]
    · by_cases h2 : b = e₂
      · rw [h2]; simp [swap12]
      · simp [swap12, h1, h2]
  let φfun : E × E → E × E := fun p ↦
    if isB p.1 then (p.1, swap12 p.2) else if isB p.2 then (swap12 p.1, p.2) else p
  have hφ_invol : Function.Involutive φfun := fun ⟨a, b⟩ ↦ by
    by_cases ha : isB a
    · simp [φfun, ha, hswap_invol]
    · by_cases hb : isB b
      · have hnot : ¬ isB (swap12 a) := fun h ↦ by
          by_cases h1 : a = e₁
          · rw [h1] at h; simp [swap12, isB] at h
          · by_cases h2 : a = e₂
            · rw [h2] at h; simp [swap12, hne.symm, isB] at h
            · simp only [swap12, h1, h2, ↓reduceIte] at h; exact ha h
        simp [φfun, ha, hb, hnot, hswap_invol]
      · simp [φfun, ha, hb]
  let φ : E × E ≃ E × E := hφ_invol.toPerm φfun
  have hmatch_1 : ∀ (a : E), a ≠ e₁ → a ≠ e₂ →
      (T'.IsIncoherent (eEquiv a) (eEquiv (if isB a then e₂ else e₁)) ↔ T.IsIncoherent a e₁) := by
    intro a ha1 ha2
    have hsrca : T'.src (eEquiv a) = q (T.src a) := (hother a ha1 ha2).1
    by_cases hB : isB a
    · have hRa'_2 := hside_a'_2 a ha1 ha2
      have hLa'_2 : T'.inLeftSide (eEquiv a) (T'.src (eEquiv e₂)) ↔ T.inLeftSide a (T.src e₁) := by
        rw [T'.inLeftSide_iff_not_inRightSide, T.inLeftSide_iff_not_inRightSide, hRa'_2]
      have hR2' : T'.inRightSide (eEquiv e₂) (T'.src (eEquiv a)) := hsrca ▸ hR'_e2 (T.src a)
      have hL2' : ¬ T'.inLeftSide (eEquiv e₂) (T'.src (eEquiv a)) :=
        fun h ↦ T'.not_inLeftSide_and_inRightSide _ _ ⟨h, hR2'⟩
      have hR1 : T.inRightSide e₁ (T.src a) :=
        inRightSide_of_inLeftSide_fork T hne.symm htgt.symm hB.2.2
      have hL1 : ¬ T.inLeftSide e₁ (T.src a) :=
        fun h ↦ T.not_inLeftSide_and_inRightSide _ _ ⟨h, hR1⟩
      simp [hB, IsIncoherent, eEquiv.injective.ne_iff, ha1, ha2, hRa'_2, hLa'_2, hR2', hL2',
        hR1, hL1]
    · have hRa' : T'.inRightSide (eEquiv a) (T'.src (eEquiv e₁)) ↔ T.inRightSide a (T.src e₁) := by
        rw [hsrc₁, hR'_other_iff ha1 ha2]
      have hLa' : T'.inLeftSide (eEquiv a) (T'.src (eEquiv e₁)) ↔ T.inLeftSide a (T.src e₁) := by
        rw [hsrc₁, hL'_other_iff ha1 ha2]
      have hnL2 : ¬ T.inLeftSide e₂ (T.src a) := fun h ↦ hB ⟨ha1, ha2, h⟩
      have hL1' : T'.inLeftSide (eEquiv e₁) (T'.src (eEquiv a)) ↔ T.inLeftSide e₁ (T.src a) := by
        rw [hsrca, hL'_e1_iff]; simp [hnL2]
      have hR1' : T'.inRightSide (eEquiv e₁) (T'.src (eEquiv a)) ↔ T.inRightSide e₁ (T.src a) := by
        rw [T'.inRightSide_iff_not_inLeftSide, T.inRightSide_iff_not_inLeftSide, hL1']
      simp [hB, IsIncoherent, eEquiv.injective.ne_iff, ha1, hRa', hLa', hL1', hR1']
  have hmatch_2 : ∀ (a : E), a ≠ e₁ → a ≠ e₂ →
      (T'.IsIncoherent (eEquiv a) (eEquiv (if isB a then e₁ else e₂)) ↔ T.IsIncoherent a e₂) := by
    intro a ha1 ha2
    have hsrca : T'.src (eEquiv a) = q (T.src a) := (hother a ha1 ha2).1
    have hRa12 := hside_a_12 a ha1 ha2
    have hLa12 : T.inLeftSide a (T.src e₂) ↔ T.inLeftSide a (T.src e₁) := by
      rw [T.inLeftSide_iff_not_inRightSide, T.inLeftSide_iff_not_inRightSide, hRa12]
    by_cases hB : isB a
    · have hRa' : T'.inRightSide (eEquiv a) (T'.src (eEquiv e₁)) ↔ T.inRightSide a (T.src e₁) := by
        rw [hsrc₁, hR'_other_iff ha1 ha2]
      have hLa' : T'.inLeftSide (eEquiv a) (T'.src (eEquiv e₁)) ↔ T.inLeftSide a (T.src e₁) := by
        rw [hsrc₁, hL'_other_iff ha1 ha2]
      have hL1' : T'.inLeftSide (eEquiv e₁) (T'.src (eEquiv a)) := by
        rw [hsrca, hL'_e1_iff]; exact Or.inr hB.2.2
      have hR1' : ¬ T'.inRightSide (eEquiv e₁) (T'.src (eEquiv a)) :=
        fun h ↦ T'.not_inLeftSide_and_inRightSide _ _ ⟨hL1', h⟩
      have hR2 : ¬ T.inRightSide e₂ (T.src a) :=
        fun h ↦ T.not_inLeftSide_and_inRightSide _ _ ⟨hB.2.2, h⟩
      simp [hB, IsIncoherent, eEquiv.injective.ne_iff, ha1, ha2, hRa', hLa', hRa12, hLa12, hL1',
        hR1', hB.2.2, hR2]
    · have hRa'_2 := hside_a'_2 a ha1 ha2
      have hLa'_2 : T'.inLeftSide (eEquiv a) (T'.src (eEquiv e₂)) ↔ T.inLeftSide a (T.src e₁) := by
        rw [T'.inLeftSide_iff_not_inRightSide, T.inLeftSide_iff_not_inRightSide, hRa'_2]
      have hR2' : T'.inRightSide (eEquiv e₂) (T'.src (eEquiv a)) := hsrca ▸ hR'_e2 (T.src a)
      have hL2' : ¬ T'.inLeftSide (eEquiv e₂) (T'.src (eEquiv a)) :=
        fun h ↦ T'.not_inLeftSide_and_inRightSide _ _ ⟨h, hR2'⟩
      have hnL2 : ¬ T.inLeftSide e₂ (T.src a) := fun h ↦ hB ⟨ha1, ha2, h⟩
      have hR2 : T.inRightSide e₂ (T.src a) := (T.inRightSide_iff_not_inLeftSide _ _).mpr hnL2
      simp [hB, IsIncoherent, eEquiv.injective.ne_iff, ha2, hRa'_2, hLa'_2, hRa12, hLa12, hR2',
        hL2', hnL2, hR2]
  have hnotB1 : ¬ isB e₁ := fun h ↦ h.1 rfl
  have hnotB2 : ¬ isB e₂ := fun h ↦ h.2.1 rfl
  have hmatch : ∀ p : E × E, p ≠ (e₁, e₂) → p ≠ (e₂, e₁) →
      (T'.IsIncoherent (eEquiv (φ p).1) (eEquiv (φ p).2) ↔ T.IsIncoherent p.1 p.2) := by
    intro ⟨a, b⟩ h12 h21
    by_cases ha1 : a = e₁
    · rw [ha1] at h12 ⊢
      by_cases hb1 : b = e₁
      · rw [hb1]; simp [φ, φfun, hnotB1, T.isIncoherent_irrefl, T'.isIncoherent_irrefl]
      · have hb2 : b ≠ e₂ := fun h ↦ h12 (by rw [h])
        have hφab : φ (e₁, b) = (if isB b then e₂ else e₁, b) := by
          by_cases hBb : isB b <;> simp [φ, φfun, hnotB1, hBb, swap12]
        rw [hφab]
        exact ⟨fun h ↦ T.isIncoherent_symm ((hmatch_1 b hb1 hb2).mp (T'.isIncoherent_symm h)),
          fun h ↦ T'.isIncoherent_symm ((hmatch_1 b hb1 hb2).mpr (T.isIncoherent_symm h))⟩
    · by_cases ha2 : a = e₂
      · rw [ha2] at h21 ⊢
        by_cases hb2 : b = e₂
        · rw [hb2]; simp [φ, φfun, hnotB2, T.isIncoherent_irrefl, T'.isIncoherent_irrefl]
        · have hb1 : b ≠ e₁ := fun h ↦ h21 (by rw [h])
          have hφab : φ (e₂, b) = (if isB b then e₁ else e₂, b) := by
            by_cases hBb : isB b <;> simp [φ, φfun, hnotB2, hBb, swap12, hne.symm]
          rw [hφab]
          exact ⟨fun h ↦ T.isIncoherent_symm ((hmatch_2 b hb1 hb2).mp (T'.isIncoherent_symm h)),
            fun h ↦ T'.isIncoherent_symm ((hmatch_2 b hb1 hb2).mpr (T.isIncoherent_symm h))⟩
      · by_cases hb1 : b = e₁
        · rw [hb1]
          have hφab : φ (a, e₁) = (a, if isB a then e₂ else e₁) := by
            by_cases hBa : isB a <;> simp [φ, φfun, hBa, hnotB1, swap12]
          rw [hφab]; exact hmatch_1 a ha1 ha2
        · by_cases hb2 : b = e₂
          · rw [hb2]
            have hφab : φ (a, e₂) = (a, if isB a then e₁ else e₂) := by
              by_cases hBa : isB a <;> simp [φ, φfun, hBa, hnotB2, swap12, hne.symm]
            rw [hφab]; exact hmatch_2 a ha1 ha2
          · have hφab : φ (a, b) = (a, b) := by
              by_cases hBa : isB a
              · simp [φ, φfun, hBa, swap12, hb1, hb2]
              · by_cases hBb : isB b
                · simp [φ, φfun, hBa, hBb, swap12, ha1, ha2]
                · simp [φ, φfun, hBa, hBb]
            rw [hφab]
            simp only [IsIncoherent, (hother a ha1 ha2).1, (hother b hb1 hb2).1,
              hR'_other_iff ha1 ha2, hR'_other_iff hb1 hb2,
              hL'_other_iff ha1 ha2, hL'_other_iff hb1 hb2, ne_eq, eEquiv.injective.eq_iff]
  let ψ : E × E ≃ E' × E' := φ.trans (eEquiv.prodCongr eEquiv)
  let S := Finset.univ.filter (fun p : E × E ↦ T.IsIncoherent p.1 p.2)
  let S' := Finset.univ.filter (fun p : E' × E' ↦ T'.IsIncoherent p.1 p.2)
  have hφ12 : φ (e₁, e₂) = (e₁, e₂) := by simp [φ, φfun, hnotB1, hnotB2]
  have hφ21 : φ (e₂, e₁) = (e₂, e₁) := by simp [φ, φfun, hnotB1, hnotB2]
  have hcard_bij : ((S.erase (e₁, e₂)).erase (e₂, e₁)).card = S'.card := by
    refine Finset.card_bij (fun p _ ↦ ψ p) ?_ (fun _ _ _ _ h ↦ ψ.injective h) ?_
    · intro p hp
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', ψ, Equiv.trans_apply,
        Equiv.prodCongr_apply]
      exact (hmatch p hp.2.1 hp.1).mpr hp.2.2
    · intro p' hp'
      refine ⟨ψ.symm p', ?_, ψ.apply_symm_apply p'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S'] at hp'
      have hne12 : ψ.symm p' ≠ (e₁, e₂) := fun heq ↦ by
        have hp'eq : p' = (eEquiv e₁, eEquiv e₂) := by
          rw [← ψ.apply_symm_apply p', heq]; simp [ψ, hφ12]
        rw [hp'eq] at hp'
        exact hnot_inc'_12 hp'
      have hne21 : ψ.symm p' ≠ (e₂, e₁) := fun heq ↦ by
        have hp'eq : p' = (eEquiv e₂, eEquiv e₁) := by
          rw [← ψ.apply_symm_apply p', heq]; simp [ψ, hφ21]
        rw [hp'eq] at hp'
        exact hnot_inc'_12 (T'.isIncoherent_symm hp')
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine ⟨hne21, hne12, (hmatch (ψ.symm p') hne12 hne21).mp ?_⟩
      simpa [ψ] using hp'
  have hmem12 : (e₁, e₂) ∈ S := by simp [S, T.isIncoherent_of_tgt_eq hne htgt]
  have hmem21 : (e₂, e₁) ∈ S.erase (e₁, e₂) := by
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ hne.symm (congrArg Prod.fst h), T.isIncoherent_of_tgt_eq hne.symm htgt.symm⟩
  have hcard_erase : ((S.erase (e₁, e₂)).erase (e₂, e₁)).card + 2 = S.card := by
    rw [Finset.card_erase_of_mem hmem21, Finset.card_erase_of_mem hmem12]
    have hsub : ({(e₁, e₂), (e₂, e₁)} : Finset (E × E)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem12
      · exact Finset.mem_of_mem_erase hmem21
    have hpair : ({(e₁, e₂), (e₂, e₁)} : Finset (E × E)).card = 2 :=
      Finset.card_pair fun h ↦ hne (congrArg Prod.fst h)
    have h2le : 2 ≤ S.card := hpair ▸ Finset.card_le_card hsub
    omega
  change S'.card + 2 = S.card
  rw [← hcard_bij, hcard_erase]

/-- Vogel surgery at a shared-target fork strictly decreases the defect count. -/
theorem defectCount_lt_of_vogelSurgery_tgt
    (T : FiniteDirectedTree V E) (T' : FiniteDirectedTree V' E')
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (htgt : T.tgt e₁ = T.tgt e₂)
    (eEquiv : E ≃ E') (q : V → V') (vNew : V')
    (hq_merge : q (T.src e₁) = q (T.src e₂))
    (hvNew : ∀ v, q v ≠ vNew)
    (hsrc₁ : T'.src (eEquiv e₁) = q (T.src e₁))
    (htgt₁ : T'.tgt (eEquiv e₁) = q (T.tgt e₁))
    (hsrc₂ : T'.src (eEquiv e₂) = vNew)
    (htgt₂ : T'.tgt (eEquiv e₂) = q (T.src e₁))
    (hother : ∀ e, e ≠ e₁ → e ≠ e₂ →
      T'.src (eEquiv e) = q (T.src e) ∧ T'.tgt (eEquiv e) = q (T.tgt e)) :
    T'.defectCount < T.defectCount := by
  have h := defectCount_add_two_of_vogelSurgery_tgt T T' hne htgt eEquiv q vNew
    hq_merge hvNew hsrc₁ htgt₁ hsrc₂ htgt₂ hother
  omega

/-- Vogel surgery at a shared-source fork decreases the defect count by exactly `2`. -/
theorem defectCount_add_two_of_vogelSurgery_src
    (T : FiniteDirectedTree V E) (T' : FiniteDirectedTree V' E')
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hsrc : T.src e₁ = T.src e₂)
    (eEquiv : E ≃ E') (q : V → V') (vNew : V')
    (hq_merge : q (T.tgt e₁) = q (T.tgt e₂))
    (hvNew : ∀ v, q v ≠ vNew)
    (hsrc₁ : T'.src (eEquiv e₁) = q (T.src e₁))
    (htgt₁ : T'.tgt (eEquiv e₁) = q (T.tgt e₁))
    (hsrc₂ : T'.src (eEquiv e₂) = q (T.tgt e₁))
    (htgt₂ : T'.tgt (eEquiv e₂) = vNew)
    (hother : ∀ e, e ≠ e₁ → e ≠ e₂ →
      T'.src (eEquiv e) = q (T.src e) ∧ T'.tgt (eEquiv e) = q (T.tgt e)) :
    T'.defectCount + 2 = T.defectCount := by
  have h := defectCount_add_two_of_vogelSurgery_tgt T.reverse T'.reverse hne
    (by simp [hsrc]) eEquiv q vNew (by simp [hq_merge]) hvNew (by simp [htgt₁])
    (by simp [hsrc₁]) (by simp [htgt₂]) (by simp [hsrc₂])
    (fun e h1 h2 ↦ by simp [(hother e h1 h2).1, (hother e h1 h2).2])
  simpa [defectCount_reverse] using h

/-- Vogel surgery at a shared-source fork strictly decreases the defect count. -/
theorem defectCount_lt_of_vogelSurgery_src
    (T : FiniteDirectedTree V E) (T' : FiniteDirectedTree V' E')
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hsrc : T.src e₁ = T.src e₂)
    (eEquiv : E ≃ E') (q : V → V') (vNew : V')
    (hq_merge : q (T.tgt e₁) = q (T.tgt e₂))
    (hvNew : ∀ v, q v ≠ vNew)
    (hsrc₁ : T'.src (eEquiv e₁) = q (T.src e₁))
    (htgt₁ : T'.tgt (eEquiv e₁) = q (T.tgt e₁))
    (hsrc₂ : T'.src (eEquiv e₂) = q (T.tgt e₁))
    (htgt₂ : T'.tgt (eEquiv e₂) = vNew)
    (hother : ∀ e, e ≠ e₁ → e ≠ e₂ →
      T'.src (eEquiv e) = q (T.src e) ∧ T'.tgt (eEquiv e) = q (T.tgt e)) :
    T'.defectCount < T.defectCount := by
  have h := defectCount_add_two_of_vogelSurgery_src T T' hne hsrc eEquiv q vNew
    hq_merge hvNew hsrc₁ htgt₁ hsrc₂ htgt₂ hother
  omega

end VogelSurgery

end FiniteDirectedTree

section TopologicalSort

private lemma exists_minimal_of_irrefl_trans {α : Type*}
    (S : α → α → Prop)
    (hirrefl : ∀ x, ¬ S x x) (htrans : ∀ {x y z}, S x y → S y z → S x z)
    (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ S x m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · rcases ih hse with ⟨m, hm, hmin⟩
      by_cases ham : S a m
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hirrefl x hxa
        · exact hmin x hxs (htrans hxa ham)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ham hxm
        · exact hmin x hxs hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact hirrefl a⟩

/-- Every finite acyclic relation on `Fin n` admits a topological ordering. -/
theorem exists_topological_order {n : ℕ} (R : Fin n → Fin n → Prop)
    (hirrefl : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ ord : Fin n ≃ Fin n, ∀ a b, R a b → ord a < ord b := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun a ↦ Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨m, _, hmin⟩ := exists_minimal_of_irrefl_trans (Relation.TransGen R)
      hirrefl (fun h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂) Finset.univ
      ⟨0, Finset.mem_univ 0⟩
    let R' : Fin n → Fin n → Prop := fun i j ↦ R (m.succAbove i) (m.succAbove j)
    have hirrefl' : ∀ i, ¬ Relation.TransGen R' i i := fun i hi ↦
      hirrefl (m.succAbove i) (Relation.TransGen.lift m.succAbove (fun _ _ h ↦ h) i i hi)
    rcases ih R' hirrefl' with ⟨ord', hord'⟩
    let ord : Fin (n + 1) ≃ Fin (n + 1) :=
      (finSuccEquiv' m).trans ((Equiv.optionCongr ord').trans (finSuccEquiv n).symm)
    refine ⟨ord, fun a b hab ↦ ?_⟩
    have hbm : b ≠ m := fun h ↦ hmin a (Finset.mem_univ a) (h ▸ Relation.TransGen.single hab)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hbm
    have hord_b : ord (m.succAbove j) = (ord' j).succ := by
      simp [ord, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]
    by_cases ham : a = m
    · rw [ham, hord_b, show ord m = 0 by simp [ord, finSuccEquiv'_at, finSuccEquiv_symm_none]]
      exact Fin.succ_pos _
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ham
      have hord_a : ord (m.succAbove i) = (ord' i).succ := by
        simp [ord, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]
      rw [hord_a, hord_b]
      exact Fin.succ_lt_succ_iff.mpr (hord' i j hab)

end TopologicalSort

end PaperLib.KnotTheory.Braid
