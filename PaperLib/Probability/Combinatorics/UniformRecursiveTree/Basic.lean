/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Real
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Uniform Random Recursive Trees and Increasing Trees

This module constructs attachment parent sequences, increasing trees, and the uniform random
recursive tree probability measure `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure` on `Fin n`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Attachment sequences and increasing trees (`PaperLib.SimpleGraph.AttachmentSeq`,
   `PaperLib.SimpleGraph.recursiveTreeOfParent`, `PaperLib.SimpleGraph.IsIncreasingTree`,
   `PaperLib.SimpleGraph.attachmentSeqEquivIncreasingTree`)**: parent attachment sequences on
   `Fin n`, cardinality `(n - 1)!`, tree structure and strict label monotonicity along root
   geodesics, and the canonical bijection with increasing trees.
2. **Uniform random recursive tree measure (`PaperLib.SimpleGraph.uniformRecursiveTreeMeasure`)**:
   point masses, almost-sure increasing-tree support, prefix restriction consistency along
   `Fin.castLE`, geodesic distance invariance under prefix restriction, exact single-edge marginals
   `1 / max u v`, and mutual independence of edges with distinct larger endpoints.
3. **Root-height tail bounds
   (`PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_le`,
   `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le`,
   `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_shift_le`)**:
   factorial first-moment bound `H_{n - 1}^h / h!` and Drmota's exponential tail bounds at
   `e log n + e log (e / δ)` and `e (log n + 1 + t)`.

Descendant subtree decompositions, Pólya-urn moments, and uniform random recursive `ℓ`-dags live in
`PaperLib.Probability.Combinatorics.UniformRecursiveTree.SubtreeMoments` and
`PaperLib.Probability.Combinatorics.UniformRecursiveTree.RecursiveDag`.

## Main declarations

- `PaperLib.SimpleGraph.AttachmentSeq`, `PaperLib.SimpleGraph.card_attachmentSeq`,
  `PaperLib.SimpleGraph.recursiveTreeOfParent`, `PaperLib.SimpleGraph.IsIncreasingTree`,
  `PaperLib.SimpleGraph.attachmentSeqEquivIncreasingTree`,
  `PaperLib.SimpleGraph.card_increasingTree`
- `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure`,
  `PaperLib.SimpleGraph.map_comap_castLE_uniformRecursiveTreeMeasure`,
  `PaperLib.SimpleGraph.IsIncreasingTree.dist_comap_castLE`,
  `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_adj`,
  `PaperLib.SimpleGraph.iIndepSet_adj_uniformRecursiveTreeMeasure`
- `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_le`,
  `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le`,
  `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_shift_le`

## References

* M. Drmota, *Random Trees*, Springer, 2009, `doi:10.1007/978-3-211-75357-6`.
* H. Mahmoud, *Polya Urn Models*, Chapman and Hall/CRC, 2008, `doi:10.1201/9781420059847`.
* A. Meir and J. W. Moon, "Cutting down recursive trees", *Mathematical Biosciences* **21**
  (1974), no. 3–4, 173–181, `doi:10.1016/0025-5564(74)90013-3`.
* J. W. Moon, "The distance between nodes in recursive trees", in *Combinatorics*, Cambridge
  University Press, 1974, pp. 125–132, `doi:10.1017/cbo9780511662072.019`.
* B. Pittel, "Note on the heights of random recursive trees and random m-ary search trees",
  *Random Structures & Algorithms* **5** (1994), no. 2, 337–347,
  `doi:10.1002/rsa.3240050207`.
* S. Janson, "Asymptotic degree distribution in random recursive trees",
  *Random Structures & Algorithms* **26** (2004), no. 1–2, 69–83, `doi:10.1002/rsa.20046`.
* Simon Briend, Francisco Calvillo, Gábor Lugosi, *Archaeology of random recursive dags and
  Cooper-Frieze random networks*, arXiv:2207.14601 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset

/-! ### 1. Attachment sequences and increasing trees on `Fin n` -/

section IncreasingTrees

/-- An attachment parent sequence of order `n`, assigning to each positive vertex
`i ∈ {1, ..., n - 1}` a parent label in `Fin i`. -/
abbrev AttachmentSeq (n : ℕ) : Type := ∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.AttachmentSeq`. -/
theorem attachmentSeq_def (n : ℕ) :
    AttachmentSeq n = ∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ) := rfl

private def posFinEquiv (n : ℕ) : Fin (n - 1) ≃ {i : Fin n // 0 < (i : ℕ)} where
  toFun j := ⟨⟨(j : ℕ) + 1, by omega⟩, Nat.succ_pos _⟩
  invFun i := ⟨(i.val : ℕ) - 1, by have := i.val.isLt; have := i.property; omega⟩
  left_inv j := by ext; simp
  right_inv i := by apply Subtype.ext; ext; have := i.property; dsimp; omega

/-- There are `(n - 1)!` attachment sequences of order `n`. -/
theorem card_attachmentSeq (n : ℕ) : Fintype.card (AttachmentSeq n) = (n - 1).factorial := by
  change Fintype.card (∀ i : {i : Fin n // 0 < (i : ℕ)}, Fin (i : ℕ)) = (n - 1).factorial
  rw [Fintype.card_pi, ← Equiv.prod_comp (posFinEquiv n)]
  have hprod : ∀ m : ℕ, (∏ j : Fin m, ((j : ℕ) + 1)) = m.factorial := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
      rw [ih, Nat.factorial_succ, mul_comm]
  exact (Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_fin]; rfl).trans (hprod (n - 1))

/-- The recursive tree on `Fin n` generated by an attachment parent sequence `π`. -/
def recursiveTreeOfParent {n : ℕ} (π : AttachmentSeq n) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ hv : 0 < (v : ℕ), (π ⟨v, hv⟩ : ℕ) = (u : ℕ)) ∨
      (∃ hu : 0 < (u : ℕ), (π ⟨u, hu⟩ : ℕ) = (v : ℕ))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (Nat.ne_of_lt (π ⟨u, hu⟩).isLt) heq⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.recursiveTreeOfParent`. -/
theorem recursiveTreeOfParent_def {n : ℕ} (π : AttachmentSeq n) :
    recursiveTreeOfParent π =
      { Adj := fun u v ↦
          (∃ hv : 0 < (v : ℕ), (π ⟨v, hv⟩ : ℕ) = (u : ℕ)) ∨
            (∃ hu : 0 < (u : ℕ), (π ⟨u, hu⟩ : ℕ) = (v : ℕ))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
            exact (Nat.ne_of_lt (π ⟨u, hu⟩).isLt) heq⟩ } := by rfl

@[simp, grind =]
theorem recursiveTreeOfParent_adj {n : ℕ} (π : AttachmentSeq n) (u v : Fin n) :
    (recursiveTreeOfParent π).Adj u v ↔
      (∃ hv : 0 < (v : ℕ), (π ⟨v, hv⟩ : ℕ) = (u : ℕ)) ∨
        (∃ hu : 0 < (u : ℕ), (π ⟨u, hu⟩ : ℕ) = (v : ℕ)) := Iff.rfl

/-- For `u < v` in `Fin n`, `u` and `v` are adjacent in `recursiveTreeOfParent π` iff `π` sends
`v` to `u`. -/
theorem recursiveTreeOfParent_adj_of_lt {n : ℕ} (π : AttachmentSeq n) {u v : Fin n} (huv : u < v) :
    (recursiveTreeOfParent π).Adj u v ↔
      π ⟨v, Nat.lt_of_le_of_lt (Nat.zero_le _) huv⟩ = ⟨(u : ℕ), huv⟩ := by
  rw [recursiveTreeOfParent_adj]
  refine ⟨?_, fun heq ↦ Or.inl ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) huv, congrArg Fin.val heq⟩⟩
  rintro (⟨_, heq⟩ | ⟨hu, heq⟩)
  · exact Fin.ext heq
  · exact absurd heq (Nat.ne_of_lt (Nat.lt_trans (π ⟨u, hu⟩).isLt huv))

/-- A simple graph `G` on `Fin n` is an *increasing tree* if every positive vertex `v > 0` has a
unique neighbor `u < v` in `G`. -/
def IsIncreasingTree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, 0 < (v : ℕ) → ∃! u : Fin n, u < v ∧ G.Adj u v

/-- Definitional equivalence for `PaperLib.SimpleGraph.IsIncreasingTree`. -/
theorem isIncreasingTree_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsIncreasingTree G ↔ ∀ v : Fin n, 0 < (v : ℕ) → ∃! u : Fin n, u < v ∧ G.Adj u v := Iff.rfl

/-- Every graph `recursiveTreeOfParent π` is an increasing tree. -/
@[simp]
theorem isIncreasingTree_recursiveTreeOfParent {n : ℕ} (π : AttachmentSeq n) :
    IsIncreasingTree (recursiveTreeOfParent π) := by
  intro v hv; let p := π ⟨v, hv⟩
  refine ⟨⟨(p : ℕ), Nat.lt_trans p.isLt v.isLt⟩,
    ⟨p.isLt, (recursiveTreeOfParent_adj_of_lt π p.isLt).mpr (Fin.ext rfl)⟩, fun w ⟨hwv, hadj⟩ ↦ ?_⟩
  exact Fin.ext (congrArg Fin.val ((recursiveTreeOfParent_adj_of_lt π hwv).mp hadj)).symm

/-- Every increasing tree on `Fin n` is acyclic. -/
theorem IsIncreasingTree.isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsIncreasingTree G) :
    G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset id hne
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' : G.Walk w w := c.rotate w hw_supp
  have hc' : c'.IsCycle := hc.rotate hw_supp
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_le : ∀ z ∈ c'.support, z ≤ w := fun z hz ↦
    hw_max z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw_supp).mp hz))
  have hnodup : c'.edges.Nodup := hc'.isCircuit.isTrail.edges_nodup
  cases hc'_eq : c' with
  | nil => rw [hc'_eq] at hlen; simp at hlen
  | cons hadj₁ p₁ =>
    rename_i x
    have hx_lt : x < w := by
      have hx_mem : x ∈ c'.support := by
        rw [hc'_eq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support p₁)
      exact lt_of_le_of_ne (hsupp_le x hx_mem) (G.ne_of_adj hadj₁).symm
    have hp₁_pos : 0 < p₁.length := by
      rw [hc'_eq] at hlen; simp only [Walk.length_cons] at hlen; omega
    have hp₁_edges_ne : p₁.edges ≠ [] := by
      cases p₁ with
      | nil => simp at hp₁_pos
      | cons _ _ => simp
    cases hrev_eq : c'.reverse with
    | nil =>
      have hrl : c'.reverse.length = c'.length := c'.length_reverse
      rw [hrev_eq] at hrl; simp only [Walk.length_nil] at hrl; omega
    | cons hadj₂ p₂ =>
      rename_i y
      have hy_lt : y < w := by
        have hy_mem : y ∈ c'.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hrev_eq]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support p₂)
        exact lt_of_le_of_ne (hsupp_le y hy_mem) (G.ne_of_adj hadj₂).symm
      have hw_pos : 0 < (w : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hx_lt
      obtain ⟨_, _, hz⟩ := hG w hw_pos
      have hxy : x = y := (hz x ⟨hx_lt, hadj₁.symm⟩).trans (hz y ⟨hy_lt, hadj₂.symm⟩).symm
      have hrev_edges : c'.reverse.edges = c'.edges.reverse := c'.edges_reverse
      rw [hrev_eq, hc'_eq] at hrev_edges
      simp only [Walk.edges_cons, List.reverse_cons] at hrev_edges
      obtain ⟨e₀, es, he_rev⟩ := List.exists_cons_of_ne_nil
        (List.reverse_ne_nil_iff.mpr hp₁_edges_ne)
      rw [he_rev, List.cons_append] at hrev_edges
      have he₀_eq : s(w, y) = e₀ := Option.some.inj (congrArg List.head? hrev_edges)
      have he₀_mem : e₀ ∈ p₁.edges.reverse := by rw [he_rev]; exact List.mem_cons_self
      have hy_mem_p₁ : s(w, y) ∈ p₁.edges := by
        rw [he₀_eq]; exact List.mem_reverse.mp he₀_mem
      rw [← hxy] at hy_mem_p₁
      rw [hc'_eq] at hnodup
      exact (List.nodup_cons.mp hnodup).1 hy_mem_p₁

/-- For `0 < n`, every increasing tree on `Fin n` is connected. -/
theorem IsIncreasingTree.connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsIncreasingTree G)
    (hn : 0 < n) : G.Connected := by
  have hreach : ∀ k : ℕ, ∀ hk : k < n, G.Reachable ⟨0, hn⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Reachable.refl _
      · obtain ⟨u, ⟨huv, hadj⟩, _⟩ := hG ⟨k, hk⟩ hkpos
        exact (ih (u : ℕ) huv u.isLt).trans hadj.reachable
  exact Connected.mk (V := Fin n) (nonempty := ⟨⟨0, hn⟩⟩) fun u v ↦
    (hreach (u : ℕ) u.isLt).symm.trans (hreach (v : ℕ) v.isLt)

/-- For `0 < n`, every increasing tree on `Fin n` is a tree (`SimpleGraph.IsTree`). -/
theorem IsIncreasingTree.isTree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsIncreasingTree G)
    (hn : 0 < n) : G.IsTree := ⟨hG.connected hn, hG.isAcyclic⟩

/-- Along any simple path starting at `⟨0, hn⟩` in an increasing tree, consecutive vertex labels
strictly increase. -/
theorem IsIncreasingTree.getVert_lt_succ_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) (hn : 0 < n) {v : Fin n} {p : G.Walk ⟨0, hn⟩ v} (hp : p.IsPath)
    {i : ℕ} (hi : i < p.length) : p.getVert i < p.getVert (i + 1) := by
  induction i with
  | zero =>
    have h0 : p.getVert 0 = ⟨0, hn⟩ := Walk.getVert_zero p
    have hne : p.getVert 0 ≠ p.getVert 1 :=
      fun h ↦ absurd (hp.getVert_injOn (Nat.zero_le _) hi h) (by omega)
    rw [h0] at hne ⊢
    exact Fin.mk_lt_of_lt_val (Nat.pos_of_ne_zero fun h1 ↦ hne (Fin.ext h1.symm))
  | succ i ih =>
    have hi' : i < p.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'; have hadj₁ := p.adj_getVert_succ hi'; have hadj₂ := p.adj_getVert_succ hi
    by_contra hnot
    have hlt₂ : p.getVert (i + 2) < p.getVert (i + 1) :=
      lt_of_le_of_ne (not_lt.mp hnot) (G.ne_of_adj hadj₂).symm
    obtain ⟨_, _, hz⟩ := hG (p.getVert (i + 1)) (Nat.lt_of_le_of_lt (Nat.zero_le _) hprev)
    have heq := (hz _ ⟨hprev, hadj₁⟩).trans (hz _ ⟨hlt₂, hadj₂.symm⟩).symm
    have hinj := hp.getVert_injOn (by omega : i ≤ p.length) (by omega : i + 2 ≤ p.length) heq
    omega

/-- Along any simple path starting at `⟨0, hn⟩` in an increasing tree, vertex labels are strictly
monotone in the step index. -/
theorem IsIncreasingTree.getVert_lt_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) (hn : 0 < n) {v : Fin n} {p : G.Walk ⟨0, hn⟩ v} (hp : p.IsPath)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) : p.getVert i < p.getVert j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => simpa using hG.getVert_lt_succ_of_isPath hn hp (by omega)
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega)) (hG.getVert_lt_succ_of_isPath hn hp (by omega))

/-- Every simple path starting at `⟨0, hn⟩` in an increasing tree has strictly increasing support
(`List.IsChain (· < ·)`). -/
theorem IsIncreasingTree.support_isChain_lt_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) (hn : 0 < n) {v : Fin n} {p : G.Walk ⟨0, hn⟩ v} (hp : p.IsPath) :
    p.support.IsChain (· < ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < p.length := by have := Walk.length_support p; omega
  simpa [Walk.getVert_eq_support_getElem, Nat.le_of_lt hi', Nat.succ_le_of_lt hi'] using
    hG.getVert_lt_succ_of_isPath hn hp hi'

/-- The attachment parent sequence extracted from an increasing tree `G` on `Fin n`. -/
noncomputable def IsIncreasingTree.toAttachmentSeq {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) : AttachmentSeq n :=
  fun i ↦
    ⟨(@Classical.choose (Fin n) (fun u ↦ u < i.val ∧ G.Adj u i.val)
        (hG i.val i.property).exists : ℕ),
      (@Classical.choose_spec (Fin n) (fun u ↦ u < i.val ∧ G.Adj u i.val)
        (hG i.val i.property).exists).1⟩

/-- The parent chosen by `toAttachmentSeq` is adjacent to the vertex in `G`. -/
theorem IsIncreasingTree.toAttachmentSeq_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) (i : {i : Fin n // 0 < (i : ℕ)}) :
    G.Adj ⟨(hG.toAttachmentSeq i : ℕ),
      Nat.lt_trans (hG.toAttachmentSeq i).isLt i.val.isLt⟩ i.val :=
  (@Classical.choose_spec (Fin n) (fun u ↦ u < i.val ∧ G.Adj u i.val)
    (hG i.val i.property).exists).2

@[simp]
theorem recursiveTreeOfParent_toAttachmentSeq {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) : recursiveTreeOfParent hG.toAttachmentSeq = G := by
  ext u v
  wlog huv : u ≤ v generalizing u v
  · rw [adj_comm, @adj_comm _ G]; exact this v u (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · rw [recursiveTreeOfParent_adj_of_lt _ hlt]
    let i : {i : Fin n // 0 < (i : ℕ)} := ⟨v, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt⟩
    refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
    · have hadj := hG.toAttachmentSeq_spec i
      have hcast : (⟨(hG.toAttachmentSeq i : ℕ),
          Nat.lt_trans (hG.toAttachmentSeq i).isLt v.isLt⟩ : Fin n) = u :=
        Fin.ext (congrArg (fun x : Fin (v : ℕ) ↦ (x : ℕ)) heq)
      rwa [hcast] at hadj
    · obtain ⟨_, _, hz⟩ := hG v i.property
      have h1 := hz ⟨(hG.toAttachmentSeq i : ℕ),
        Nat.lt_trans (hG.toAttachmentSeq i).isLt v.isLt⟩
        ⟨(hG.toAttachmentSeq i).isLt, hG.toAttachmentSeq_spec i⟩
      have h2 := hz u ⟨hlt, hadj⟩
      exact Fin.ext (congrArg Fin.val (h1.trans h2.symm) : (hG.toAttachmentSeq i : ℕ) = (u : ℕ))

@[simp]
theorem toAttachmentSeq_recursiveTreeOfParent {n : ℕ} (π : AttachmentSeq n) :
    (isIncreasingTree_recursiveTreeOfParent π).toAttachmentSeq = π := by
  funext i
  exact ((recursiveTreeOfParent_adj_of_lt π
    ((isIncreasingTree_recursiveTreeOfParent π).toAttachmentSeq i).isLt).mp
    ((isIncreasingTree_recursiveTreeOfParent π).toAttachmentSeq_spec i)).symm

/-- Canonical bijection between attachment parent sequences of order `n` and increasing trees on
`Fin n`. -/
noncomputable def attachmentSeqEquivIncreasingTree (n : ℕ) :
    AttachmentSeq n ≃ {G : SimpleGraph (Fin n) // IsIncreasingTree G} where
  toFun π := ⟨recursiveTreeOfParent π, isIncreasingTree_recursiveTreeOfParent π⟩
  invFun G := G.property.toAttachmentSeq
  left_inv := toAttachmentSeq_recursiveTreeOfParent
  right_inv G := Subtype.ext (recursiveTreeOfParent_toAttachmentSeq G.property)

@[simp]
theorem attachmentSeqEquivIncreasingTree_apply (n : ℕ) (π : AttachmentSeq n) :
    attachmentSeqEquivIncreasingTree n π =
      ⟨recursiveTreeOfParent π, isIncreasingTree_recursiveTreeOfParent π⟩ := by rfl

@[simp]
theorem attachmentSeqEquivIncreasingTree_symm_apply (n : ℕ)
    (G : {G : SimpleGraph (Fin n) // IsIncreasingTree G}) :
    (attachmentSeqEquivIncreasingTree n).symm G = G.property.toAttachmentSeq := by rfl

noncomputable instance instFintypeIncreasingTree (n : ℕ) :
    Fintype {G : SimpleGraph (Fin n) // IsIncreasingTree G} :=
  Fintype.ofEquiv (AttachmentSeq n) (attachmentSeqEquivIncreasingTree n)

/-- There are `(n - 1)!` increasing trees on `Fin n`. -/
@[simp]
theorem card_increasingTree (n : ℕ) :
    Fintype.card {G : SimpleGraph (Fin n) // IsIncreasingTree G} = (n - 1).factorial := by
  rw [← Fintype.card_congr (attachmentSeqEquivIncreasingTree n), card_attachmentSeq]

end IncreasingTrees

/-! ### 2. Uniform random recursive tree measure, prefix consistency, and edge marginals -/

section UniformRecursiveTreeMeasure

private instance instMeasurableSingletonClassSimpleGraph (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ (u : Fin n) (v : Fin n), (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ SimpleGraph.ext (funext fun u ↦ funext fun v ↦ h u v)⟩
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      (measurable_iff_adj.mp measurable_id u v) (measurableSet_singleton _)

/-- `recursiveTreeOfParent` is measurable. -/
@[fun_prop]
theorem measurable_recursiveTreeOfParent {n : ℕ} : Measurable (recursiveTreeOfParent (n := n)) :=
  measurable_iff_adj.mpr fun _ _ ↦ measurable_of_countable _

private noncomputable abbrev attachmentSeqMeasure (n : ℕ) : Measure (AttachmentSeq n) :=
  Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))

private lemma isProbabilityMeasure_factor (n : ℕ) (i : {i : Fin n // 0 < (i : ℕ)}) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) :=
  let _ : Nonempty (Fin (i : ℕ)) := ⟨⟨0, i.property⟩⟩; inferInstance

private instance instIsProbabilityMeasureAttachmentSeqMeasure (n : ℕ) :
    IsProbabilityMeasure (attachmentSeqMeasure n) := by
  have := isProbabilityMeasure_factor n
  exact Measure.pi.instIsProbabilityMeasure (μ := fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ))))

private lemma attachmentSeqMeasure_singleton {n : ℕ} (π : AttachmentSeq n) :
    attachmentSeqMeasure n {π} = 1 / ((n - 1).factorial : ℝ≥0∞) := by
  have := isProbabilityMeasure_factor n
  have hpi := Measure.pi_singleton (μ := fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) π
  rw [show attachmentSeqMeasure n {π} = (Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) {π} from rfl, hpi]
  have hfac : ∀ i : {i : Fin n // 0 < (i : ℕ)},
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ))) {π i} =
        ((i.val : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i; rw [ProbabilityTheory.uniformOn_univ]; simp
  simp_rw [hfac, ← Equiv.prod_comp (posFinEquiv n)]
  have hprod : ∀ m : ℕ, (∏ j : Fin m, (((j : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹) = (m.factorial : ℝ≥0∞)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
      rw [ih, Nat.factorial_succ, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  have hrew : (∏ x : Fin (n - 1), (((posFinEquiv n x).val : ℕ) : ℝ≥0∞)⁻¹) =
      ∏ j : Fin (n - 1), (((j : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hrew, hprod (n - 1), one_div]

/-- The uniform random recursive tree probability measure on `SimpleGraph (Fin n)`, defined as the
pushforward of the product uniform attachment measure under `recursiveTreeOfParent`. -/
noncomputable def uniformRecursiveTreeMeasure (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  Measure.map recursiveTreeOfParent
    (Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ))))

/-- Definitional unfolding of `PaperLib.SimpleGraph.uniformRecursiveTreeMeasure`. -/
theorem uniformRecursiveTreeMeasure_def (n : ℕ) :
    uniformRecursiveTreeMeasure n =
      Measure.map recursiveTreeOfParent
        (Measure.pi fun i : {i : Fin n // 0 < (i : ℕ)} ↦
          ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) := by rfl

/-- `uniformRecursiveTreeMeasure n` is a probability measure for all `n : ℕ`. -/
instance instIsProbabilityMeasureUniformRecursiveTreeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformRecursiveTreeMeasure n) := by
  rw [uniformRecursiveTreeMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_recursiveTreeOfParent MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Singleton `ℝ≥0∞` mass of an increasing tree under `uniformRecursiveTreeMeasure n`. -/
theorem uniformRecursiveTreeMeasure_singleton_of_isIncreasingTree {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : IsIncreasingTree G) :
    uniformRecursiveTreeMeasure n {G} = 1 / ((n - 1).factorial : ℝ≥0∞) := by
  rw [uniformRecursiveTreeMeasure_def,
    Measure.map_apply measurable_recursiveTreeOfParent (measurableSet_singleton G)]
  let π₀ : AttachmentSeq n := hG.toAttachmentSeq
  have hpre : recursiveTreeOfParent ⁻¹' ({G} : Set (SimpleGraph (Fin n))) = {π₀} := by
    ext π; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (toAttachmentSeq_recursiveTreeOfParent π).symm.trans (by subst h; rfl)
    · rw [h]; exact recursiveTreeOfParent_toAttachmentSeq hG
  rw [hpre]
  exact attachmentSeqMeasure_singleton π₀

/-- Singleton `ℝ≥0∞` mass of a non-increasing graph under `uniformRecursiveTreeMeasure n` is `0`. -/
theorem uniformRecursiveTreeMeasure_singleton_of_not_isIncreasingTree {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : ¬ IsIncreasingTree G) :
    uniformRecursiveTreeMeasure n {G} = 0 := by
  rw [uniformRecursiveTreeMeasure_def,
    Measure.map_apply measurable_recursiveTreeOfParent (measurableSet_singleton G)]
  have hpre : recursiveTreeOfParent ⁻¹' ({G} : Set (SimpleGraph (Fin n))) = ∅ := by
    ext π; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl; exact hG (isIncreasingTree_recursiveTreeOfParent π)
  simp [hpre]

/-- Exact singleton `ℝ≥0∞` mass formula for `uniformRecursiveTreeMeasure n`. -/
theorem uniformRecursiveTreeMeasure_singleton {n : ℕ} (G : SimpleGraph (Fin n))
    [Decidable (IsIncreasingTree G)] :
    uniformRecursiveTreeMeasure n {G} =
      if IsIncreasingTree G then 1 / ((n - 1).factorial : ℝ≥0∞) else 0 := by
  split_ifs with hG
  · exact uniformRecursiveTreeMeasure_singleton_of_isIncreasingTree hG
  · exact uniformRecursiveTreeMeasure_singleton_of_not_isIncreasingTree hG

/-- Exact singleton real mass formula for `uniformRecursiveTreeMeasure n`. -/
theorem uniformRecursiveTreeMeasure_real_singleton {n : ℕ} (G : SimpleGraph (Fin n))
    [Decidable (IsIncreasingTree G)] :
    (uniformRecursiveTreeMeasure n).real {G} =
      if IsIncreasingTree G then 1 / ((n - 1).factorial : ℝ) else 0 := by
  rw [measureReal_def, uniformRecursiveTreeMeasure_singleton]; split_ifs <;> simp

/-- Almost every graph under `uniformRecursiveTreeMeasure n` is an increasing tree. -/
theorem ae_isIncreasingTree_uniformRecursiveTreeMeasure (n : ℕ) :
    ∀ᵐ G ∂(uniformRecursiveTreeMeasure n), IsIncreasingTree G := by
  rw [uniformRecursiveTreeMeasure_def,
    ae_map_iff measurable_recursiveTreeOfParent.aemeasurable (Set.toFinite _).measurableSet]
  exact Filter.Eventually.of_forall fun π ↦ isIncreasingTree_recursiveTreeOfParent π

/-- Restrict an attachment sequence from `Fin n` to a prefix `Fin k` (`k ≤ n`). -/
def attachmentSeqRestrict {k n : ℕ} (hkn : k ≤ n) (π : AttachmentSeq n) : AttachmentSeq k :=
  fun i ↦ π ⟨Fin.castLE hkn i.val, i.property⟩

/-- Definitional evaluation of `PaperLib.SimpleGraph.attachmentSeqRestrict`. -/
@[simp, grind =]
theorem attachmentSeqRestrict_apply {k n : ℕ} (hkn : k ≤ n) (π : AttachmentSeq n)
    (i : {i : Fin k // 0 < (i : ℕ)}) :
    attachmentSeqRestrict hkn π i = π ⟨Fin.castLE hkn i.val, i.property⟩ := by rfl

/-- Pulling back `recursiveTreeOfParent π` along `Fin.castLE hkn` equals restricting `π`. -/
theorem comap_castLE_recursiveTreeOfParent {k n : ℕ} (hkn : k ≤ n) (π : AttachmentSeq n) :
    (recursiveTreeOfParent π).comap (Fin.castLE hkn) =
      recursiveTreeOfParent (attachmentSeqRestrict hkn π) := by ext u v; rfl

private lemma map_attachmentSeqRestrict_attachmentSeqMeasure {k n : ℕ} (hkn : k ≤ n) :
    (attachmentSeqMeasure n).map (attachmentSeqRestrict hkn) = attachmentSeqMeasure k := by
  have := isProbabilityMeasure_factor n
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.univ_pi hs)]
  let t : ∀ j : {j : Fin n // 0 < (j : ℕ)}, Set (Fin (j.val : ℕ)) := fun j ↦
    if h : (j.val : ℕ) < k then
      show Set (Fin (j.val : ℕ)) from s ⟨⟨(j.val : ℕ), h⟩, j.property⟩
    else Set.univ
  have hpre : attachmentSeqRestrict hkn ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext π; simp only [Set.mem_preimage, Set.mem_univ_pi, attachmentSeqRestrict, t]
    exact ⟨fun h j ↦ by
        split_ifs with hjk
        exacts [h ⟨⟨(j.val : ℕ), hjk⟩, j.property⟩, Set.mem_univ _],
      fun h i ↦ by simpa [i.val.isLt] using h ⟨Fin.castLE hkn i.val, i.property⟩⟩
  rw [hpre, Measure.pi_pi]
  let emb : {i : Fin k // 0 < (i : ℕ)} ↪ {j : Fin n // 0 < (j : ℕ)} :=
    ⟨fun i ↦ ⟨Fin.castLE hkn i.val, i.property⟩, fun _ _ heq ↦
      Subtype.ext (Fin.castLE_injective hkn (congrArg Subtype.val heq))⟩
  let g : {j : Fin n // 0 < (j : ℕ)} → ℝ≥0∞ :=
    fun j ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin (j.val : ℕ))) (t j)
  change ∏ i : {j : Fin n // 0 < (j : ℕ)}, g i =
    ∏ i : {i : Fin k // 0 < (i : ℕ)},
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i.val : ℕ))) (s i)
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb)) (f := g) fun j _ hj ↦ ?_,
    Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hik : ((emb i).val : ℕ) < k := i.val.isLt
    change ProbabilityTheory.uniformOn (Set.univ : Set (Fin ((emb i).val : ℕ))) (t (emb i)) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i.val : ℕ))) (s i)
    have hsub :
        (⟨⟨((emb i).val : ℕ), hik⟩, (emb i).property⟩ : {i : Fin k // 0 < (i : ℕ)}) = i :=
      Subtype.ext (Fin.ext rfl)
    have hteq : t (emb i) = s ⟨⟨((emb i).val : ℕ), hik⟩, (emb i).property⟩ := by
      dsimp [t]; split_ifs; rfl
    rw [hteq]
    cases hsub; rfl
  · have hnot : ¬ (j.val : ℕ) < k := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨⟨(j.val : ℕ), hlt⟩, j.property⟩, Finset.mem_univ _, by
        apply Subtype.ext; ext; rfl⟩)
    simp [g, t, hnot]

/-- **Prefix restriction consistency**: pulling back along `Fin.castLE hkn` pushes
`uniformRecursiveTreeMeasure n` forward to `uniformRecursiveTreeMeasure k`. -/
theorem map_comap_castLE_uniformRecursiveTreeMeasure {k n : ℕ} (hkn : k ≤ n) :
    (uniformRecursiveTreeMeasure n).map (_root_.SimpleGraph.comap (Fin.castLE hkn)) =
      uniformRecursiveTreeMeasure k := by
  have hm_comap : Measurable (_root_.SimpleGraph.comap (Fin.castLE hkn)) :=
    measurable_iff_adj.mpr fun _ _ ↦ measurable_iff_adj.mp measurable_id _ _
  rw [uniformRecursiveTreeMeasure_def n, uniformRecursiveTreeMeasure_def k]
  change ((attachmentSeqMeasure n).map recursiveTreeOfParent).map
      (_root_.SimpleGraph.comap (Fin.castLE hkn)) =
    (attachmentSeqMeasure k).map recursiveTreeOfParent
  rw [Measure.map_map hm_comap measurable_recursiveTreeOfParent,
    show _root_.SimpleGraph.comap (Fin.castLE hkn) ∘ recursiveTreeOfParent =
      recursiveTreeOfParent ∘ attachmentSeqRestrict hkn from
      funext (comap_castLE_recursiveTreeOfParent hkn),
    ← Measure.map_map measurable_recursiveTreeOfParent (measurable_of_countable _),
    map_attachmentSeqRestrict_attachmentSeqMeasure hkn]

private def liftWalkCastLE {k n : ℕ} {G : SimpleGraph (Fin n)} (hkn : k ≤ n) :
    ∀ {u v : Fin n} (p : G.Walk u v), (∀ z ∈ p.support, (z : ℕ) < k) →
      ∀ (hu : (u : ℕ) < k) (hv : (v : ℕ) < k),
        {q : (G.comap (Fin.castLE hkn)).Walk ⟨(u : ℕ), hu⟩ ⟨(v : ℕ), hv⟩ // q.length = p.length}
  | _, _, .nil, _, hu, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj p, hsupp, hu, hv => by
    have hw : (_ : ℕ) < k := hsupp _ (List.mem_cons_of_mem _ (Walk.start_mem_support p))
    have hp := liftWalkCastLE hkn p (fun z hz ↦ hsupp z (List.mem_cons_of_mem _ hz)) hw hv
    exact ⟨.cons (by simpa [comap_adj] using hadj) hp.val, congrArg (· + 1) hp.property⟩

/-- In any increasing tree `G` on `Fin n`, restricting to the prefix `Fin k` (`0 < k ≤ n`)
preserves all root distances from `0`. -/
theorem IsIncreasingTree.dist_comap_castLE {k n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIncreasingTree G) (hkn : k ≤ n) (hk : 0 < k) (v : Fin k) :
    (G.comap (Fin.castLE hkn)).dist ⟨0, hk⟩ v = G.dist ⟨0, by omega⟩ (Fin.castLE hkn v) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
  have hT : G.IsTree := hG.isTree hn
  let o : Fin n := ⟨0, hn⟩; let v' : Fin n := Fin.castLE hkn v
  let p : G.Walk o v' := hT.uniquePath o v'
  have hp_path : p.IsPath := hT.uniquePath_isPath o v'
  have hsupp : ∀ z ∈ p.support, (z : ℕ) < k := fun z hz ↦ by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp [v']
    · have hlt_v := hG.getVert_lt_of_isPath hn hp_path hlt le_rfl
      rw [Walk.getVert_length] at hlt_v; exact Nat.lt_trans hlt_v v.isLt
  obtain ⟨q, hq_len⟩ := liftWalkCastLE hkn p hsupp hk v.isLt
  have hle₁ : (G.comap (Fin.castLE hkn)).dist ⟨0, hk⟩ v ≤ G.dist o v' := by
    have hq' := _root_.SimpleGraph.dist_le q
    change (G.comap (Fin.castLE hkn)).dist ⟨0, hk⟩ ⟨(v' : ℕ), v.isLt⟩ ≤ q.length at hq'
    rwa [hq_len, hT.uniquePath_length_eq_dist o v'] at hq'
  have hreach : (G.comap (Fin.castLE hkn)).Reachable ⟨0, hk⟩ v := by simpa [v'] using q.reachable
  obtain ⟨r, hr_len⟩ := hreach.exists_walk_length_eq_dist
  let f : G.comap (Fin.castLE hkn) →g G := ⟨Fin.castLE hkn, fun {_ _} h ↦ h⟩
  exact le_antisymm hle₁
    ((_root_.SimpleGraph.dist_le (r.map f)).trans_eq ((r.length_map f).trans hr_len))

/-- Exact `ℝ≥0∞` probability of a single off-diagonal edge `{u, v}` (`u ≠ v`) under
`uniformRecursiveTreeMeasure n`. -/
theorem uniformRecursiveTreeMeasure_adj {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    uniformRecursiveTreeMeasure n {G | G.Adj u v} =
      1 / ((max (u : ℕ) (v : ℕ) : ℕ) : ℝ≥0∞) := by
  wlog hlt : u < v generalizing u v
  · have hvlt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
    have hset : {G : SimpleGraph (Fin n) | G.Adj u v} = {G | G.Adj v u} :=
      Set.ext fun G ↦ adj_comm G u v
    rw [hset, this huv.symm hvlt, Nat.max_comm]
  have hv : 0 < (v : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have := isProbabilityMeasure_factor n
  rw [uniformRecursiveTreeMeasure_def,
    Measure.map_apply measurable_recursiveTreeOfParent (Set.toFinite _).measurableSet]
  let idx : {i : Fin n // 0 < (i : ℕ)} := ⟨v, hv⟩
  let tgt : Fin (v : ℕ) := ⟨(u : ℕ), hlt⟩
  have hpre : recursiveTreeOfParent ⁻¹' {G : SimpleGraph (Fin n) | G.Adj u v} =
      (fun π : AttachmentSeq n ↦ π idx) ⁻¹' {tgt} :=
    Set.ext fun π ↦ recursiveTreeOfParent_adj_of_lt π hlt
  rw [hpre, (MeasureTheory.measurePreserving_eval
      (fun i : {i : Fin n // 0 < (i : ℕ)} ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) idx).measure_preimage
      (MeasurableSet.singleton tgt).nullMeasurableSet,
    ProbabilityTheory.uniformOn_univ, Nat.max_eq_right (le_of_lt hlt)]
  simp [idx, one_div]

/-- Exact real probability of a single off-diagonal edge `{u, v}` (`u ≠ v`) under
`uniformRecursiveTreeMeasure n`. -/
theorem uniformRecursiveTreeMeasure_real_adj {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (uniformRecursiveTreeMeasure n).real {G | G.Adj u v} = 1 / (max (u : ℕ) (v : ℕ) : ℝ) := by
  rw [measureReal_def, uniformRecursiveTreeMeasure_adj huv, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, Nat.cast_max]

/-- Edge events `{G | G.Adj (u j) (v j)}` with `u j < v j` and distinct larger endpoints `v j` are
mutually independent under `uniformRecursiveTreeMeasure n`. -/
theorem iIndepSet_adj_uniformRecursiveTreeMeasure {n : ℕ} {ι : Type*}
    {u v : ι → Fin n} (huv : ∀ j, u j < v j) (hv : Function.Injective v) :
    ProbabilityTheory.iIndepSet
      (fun j ↦ {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)})
      (uniformRecursiveTreeMeasure n) := by
  have hm : ∀ j : ι, MeasurableSet {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hm]
  intro s; have := isProbabilityMeasure_factor n
  let idx : ι → {i : Fin n // 0 < (i : ℕ)} :=
    fun j ↦ ⟨v j, Nat.lt_of_le_of_lt (Nat.zero_le _) (huv j)⟩
  have hidx : Function.Injective idx := fun _ _ h ↦ hv (congrArg Subtype.val h)
  have hindep :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun i : {i : Fin n // 0 < (i : ℕ)} ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (i : ℕ)))) fun _ ↦ aemeasurable_id).precomp
      hidx
  rw [uniformRecursiveTreeMeasure_def]
  have hmap_lhs : ((attachmentSeqMeasure n).map recursiveTreeOfParent)
      (⋂ j ∈ s, {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)}) =
      (attachmentSeqMeasure n)
        (recursiveTreeOfParent ⁻¹' ⋂ j ∈ s, {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)}) :=
    Measure.map_apply measurable_recursiveTreeOfParent
      (MeasurableSet.biInter s.countable_toSet fun j _ ↦ hm j)
  change ((attachmentSeqMeasure n).map recursiveTreeOfParent)
      (⋂ j ∈ s, {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)}) =
    ∏ j ∈ s, ((attachmentSeqMeasure n).map recursiveTreeOfParent) {G | G.Adj (u j) (v j)}
  rw [hmap_lhs, Set.preimage_iInter₂]
  have hpre : ∀ j : ι,
      recursiveTreeOfParent ⁻¹' {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)} =
        (fun π : AttachmentSeq n ↦ π (idx j)) ⁻¹' {⟨(u j : ℕ), huv j⟩} :=
    fun j ↦ Set.ext fun π ↦ recursiveTreeOfParent_adj_of_lt π (huv j)
  simp_rw [hpre]
  have hmeas : ∀ j ∈ s, MeasurableSet[(MeasurableSpace.comap
      (fun π : AttachmentSeq n ↦ id (π (idx j))) inferInstance)]
      ((fun π : AttachmentSeq n ↦ id (π (idx j))) ⁻¹' {⟨(u j : ℕ), huv j⟩}) :=
    fun j _ ↦ ⟨{⟨(u j : ℕ), huv j⟩}, measurableSet_singleton _, rfl⟩
  have heq_set : (⋂ j ∈ s, (fun π : AttachmentSeq n ↦ π (idx j)) ⁻¹' {⟨(u j : ℕ), huv j⟩}) =
      ⋂ j ∈ s, (fun π : AttachmentSeq n ↦ id (π (idx j))) ⁻¹' {⟨(u j : ℕ), huv j⟩} := rfl
  rw [heq_set, hindep.meas_biInter hmeas]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Measure.map_apply measurable_recursiveTreeOfParent (hm j), hpre j]; rfl

/-- Finite-intersection real probability formula for edges with `u j < v j` and injective larger
endpoints `v`. -/
theorem uniformRecursiveTreeMeasure_real_biInter_adj {n : ℕ} {ι : Type*}
    {u v : ι → Fin n} (huv : ∀ j, u j < v j) (hv : Function.Injective v) (s : Finset ι) :
    (uniformRecursiveTreeMeasure n).real
        (⋂ j ∈ s, {G : SimpleGraph (Fin n) | G.Adj (u j) (v j)}) =
      ∏ j ∈ s, (1 / ((v j : ℕ) : ℝ)) := by
  rw [measureReal_def, (iIndepSet_adj_uniformRecursiveTreeMeasure huv hv).meas_biInter s,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, uniformRecursiveTreeMeasure_real_adj (ne_of_lt (huv j)),
    max_eq_right (Nat.cast_le.mpr (le_of_lt (huv j)))]

end UniformRecursiveTreeMeasure

/-! ### 3. Root-height factorial and Drmota exponential tail bounds -/

section RootHeightTail

private lemma factorial_mul_sum_powersetCard_prod_le {α : Type*}
    (I : Finset α) (f : α → ℝ) (hf : ∀ x ∈ I, 0 ≤ f x) (h : ℕ) :
    (h.factorial : ℝ) * (∑ S ∈ I.powersetCard h, ∏ x ∈ S, f x) ≤ (∑ x ∈ I, f x) ^ h := by
  classical
  induction I using Finset.induction generalizing h with
  | empty =>
    cases h with
    | zero => simp
    | succ h =>
      have hempty : (∅ : Finset α).powersetCard (h + 1) = ∅ := by
        ext S; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; simp
      simp [hempty]
  | insert a I ha ih =>
    have hfI : ∀ x ∈ I, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a I)
    have hsum_nn : 0 ≤ ∑ x ∈ I, f x := Finset.sum_nonneg hfI
    cases h with
    | zero => simp
    | succ h =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
        Finset.sum_insert ha, mul_add]
      · have hprod_ins : ∀ T ∈ I.powersetCard h,
            ∏ x ∈ insert a T, f x = f a * ∏ x ∈ T, f x := fun T hT ↦
          Finset.prod_insert fun haT ↦ ha ((Finset.mem_powersetCard.mp hT).1 haT)
        rw [Finset.sum_congr rfl hprod_ins, ← Finset.mul_sum]
        have h1 := ih hfI (h + 1)
        have h2 : ((h + 1).factorial : ℝ) * (f a * ∑ T ∈ I.powersetCard h, ∏ x ∈ T, f x) ≤
            ((h + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ h := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          calc ((h + 1 : ℕ) : ℝ) * (h.factorial : ℝ) * (f a * ∑ T ∈ I.powersetCard h, ∏ x ∈ T, f x)
              = ((h + 1 : ℕ) : ℝ) * f a *
                  ((h.factorial : ℝ) * ∑ T ∈ I.powersetCard h, ∏ x ∈ T, f x) := by ring
            _ ≤ ((h + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ h := by gcongr; exact ih hfI h
        have hbinom : ∀ m : ℕ, (∑ x ∈ I, f x) ^ (m + 1) +
            ((m + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ m ≤ (f a + ∑ x ∈ I, f x) ^ (m + 1) := by
          intro m; induction m with
          | zero =>
            simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one]
            linarith
          | succ m ihm =>
            rw [pow_succ' (f a + ∑ x ∈ I, f x) (m + 1)]
            have hstep := mul_le_mul_of_nonneg_left ihm (add_nonneg hfa hsum_nn)
            have hnn1 : 0 ≤ f a * ((m + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ m := by positivity
            have hrhs : (f a + ∑ x ∈ I, f x) * ((∑ x ∈ I, f x) ^ (m + 1) +
                ((m + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ m) =
                (∑ x ∈ I, f x) ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ (m + 1) +
                  f a * ((m + 1 : ℕ) : ℝ) * f a * (∑ x ∈ I, f x) ^ m := by
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ' (∑ x ∈ I, f x) (m + 1)]
              push_cast; ring
            linarith
        linarith [hbinom h]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha₂ : a ∉ T₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun S ↦ S.erase a) heq
      · rw [Finset.disjoint_left]
        intro S hS₁ hS₂; obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
        exact ha ((Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_insert_self a T))

/-- **First-moment factorial root-height tail bound**: for `0 < n` and `1 ≤ h`, the probability
under `uniformRecursiveTreeMeasure n` that some vertex lies at graph distance at least `h` from
the root `0` is at most `H_{n - 1}^h / h!`. -/
theorem uniformRecursiveTreeMeasure_real_exists_dist_ge_le {n h : ℕ} (hn : 0 < n) (hh : 1 ≤ h) :
    (uniformRecursiveTreeMeasure n).real {G | ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} ≤
      (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / m) ^ h / (h.factorial : ℝ) := by
  classical
  let posVerts : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ 0 < (v : ℕ))
  let chainEvent : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦
    if hS : S.card = h then
      ⋂ j ∈ (Finset.univ : Finset (Fin h)),
        {G : SimpleGraph (Fin n) |
          G.Adj (if hj : (j : ℕ) = 0 then ⟨0, hn⟩
            else S.orderEmbOfFin hS ⟨(j : ℕ) - 1, by omega⟩) (S.orderEmbOfFin hS j)}
    else ∅
  have hsub : {G : SimpleGraph (Fin n) | IsIncreasingTree G ∧ ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} ⊆
      ⋃ S ∈ posVerts.powersetCard h, chainEvent S := by
    rintro G ⟨hG, v, hv⟩; have hT := hG.isTree hn; let p := hT.uniquePath ⟨0, hn⟩ v
    have hp_path : p.IsPath := hT.uniquePath_isPath ⟨0, hn⟩ v
    have hp_len : h ≤ p.length := by rwa [hT.uniquePath_length_eq_dist]
    let f : Fin h → Fin n := fun j ↦ p.getVert ((j : ℕ) + 1)
    have hf_mono : StrictMono f := fun i j hij ↦
      hG.getVert_lt_of_isPath hn hp_path (Nat.add_lt_add_right hij 1) (by omega)
    have hf_pos : ∀ j : Fin h, 0 < (f j : ℕ) := fun j ↦ by
      have h0 : p.getVert 0 < f j := hG.getVert_lt_of_isPath hn hp_path (Nat.succ_pos j) (by omega)
      rw [Walk.getVert_zero] at h0; exact Fin.lt_def.mp h0
    let S : Finset (Fin n) := Finset.univ.image f
    have hScard : S.card = h := by
      rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hSmem : S ∈ posVerts.powersetCard h :=
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_pos j⟩, hScard⟩
    have hfeq : f = S.orderEmbOfFin hScard :=
      Finset.orderEmbOfFin_unique hScard (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))
        hf_mono
    refine Set.mem_iUnion₂.mpr ⟨S, hSmem, ?_⟩
    simp only [chainEvent, hScard, ↓reduceDIte, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, ← hfeq]
    intro j; split_ifs with hj0
    · simpa [f, hj0, Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
    · simpa [f, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using
        p.adj_getVert_succ (by omega : (j : ℕ) < p.length)
  have hae : (uniformRecursiveTreeMeasure n).real {G | ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} =
      (uniformRecursiveTreeMeasure n).real
        {G | IsIncreasingTree G ∧ ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} := by
    have hset : {G : SimpleGraph (Fin n) | IsIncreasingTree G ∧ ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} =
        {G | IsIncreasingTree G} ∩ {G | ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} := rfl
    have hae_mem : ∀ᵐ G ∂(uniformRecursiveTreeMeasure n),
        G ∈ {G : SimpleGraph (Fin n) | IsIncreasingTree G} :=
      ae_isIncreasingTree_uniformRecursiveTreeMeasure n
    have hinter := Measure.measure_inter_eq_of_ae (s := {G : SimpleGraph (Fin n) |
        ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v}) hae_mem
    rw [measureReal_def, measureReal_def, hset, hinter]
  rw [hae]
  have hmeas_union : (uniformRecursiveTreeMeasure n).real
      {G | IsIncreasingTree G ∧ ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} ≤
      ∑ S ∈ posVerts.powersetCard h, (uniformRecursiveTreeMeasure n).real (chainEvent S) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ S ∈ posVerts.powersetCard h,
      (uniformRecursiveTreeMeasure n).real (chainEvent S) = ∏ x ∈ S, (1 : ℝ) / (x : ℕ) := by
    intro S hSmem; obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSmem
    have hSpos : ∀ x ∈ S, 0 < (x : ℕ) := fun x hx ↦ (Finset.mem_filter.mp (hSsub hx)).2
    simp only [chainEvent, hScard, ↓reduceDIte]
    let vMap : Fin h → Fin n := S.orderEmbOfFin hScard
    let uMap : Fin h → Fin n := fun j ↦
      if hj : (j : ℕ) = 0 then ⟨0, hn⟩ else vMap ⟨(j : ℕ) - 1, by omega⟩
    have huv : ∀ j : Fin h, uMap j < vMap j := fun j ↦ by
      simp only [uMap]; split_ifs with hj0
      · exact Fin.mk_lt_of_lt_val (hSpos _ (Finset.orderEmbOfFin_mem S hScard j))
      · exact (S.orderEmbOfFin hScard).strictMono (by simp [Fin.lt_def]; omega)
    rw [uniformRecursiveTreeMeasure_real_biInter_adj huv (S.orderEmbOfFin hScard).injective,
      ← Finset.image_orderEmbOfFin_univ S hScard,
      Finset.prod_image fun _ _ _ _ heq ↦ (S.orderEmbOfFin hScard).injective heq]
  rw [Finset.sum_congr rfl hterm] at hmeas_union
  have hsum_eq : ∑ x ∈ posVerts, (1 : ℝ) / (x : ℕ) = ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / m := by
    refine Finset.sum_bij (fun x _ ↦ (x : ℕ))
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2, by have := x.isLt; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
  have hfac := factorial_mul_sum_powersetCard_prod_le posVerts (fun x : Fin n ↦ (1 : ℝ) / (x : ℕ))
    (fun _ _ ↦ by positivity) h
  rw [hsum_eq] at hfac
  exact hmeas_union.trans ((le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos h))).mpr hfac)

private lemma harmonic_le_one_add_log {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / m) ≤ 1 + Real.log n := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · simp
  · have hstep : ∀ m : ℕ, 2 ≤ m → (1 : ℝ) / m ≤ Real.log m - Real.log ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hexp : (((m - 1 : ℕ) : ℝ) / m) ≤ Real.exp (-(1 / (m : ℝ))) := by
        have h1 : ((m - 1 : ℕ) : ℝ) / m = -(1 / (m : ℝ)) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp; ring
        rw [h1]; exact Real.add_one_le_exp _
      have hlog := (Real.log_le_iff_le_exp (div_pos hm1_pos hm_pos)).mpr hexp
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog; linarith
    have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htele : ∑ m ∈ Finset.Icc 2 (n - 1), (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        Real.log ((n - 1 : ℕ) : ℝ) := by
      obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
      rw [hk]; clear hn2 hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        rw [show k + 2 - 1 = k + 1 by omega]; ring
    have hsum_le : ∑ m ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / m ≤ Real.log ((n - 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1).trans_eq htele
    have hlog_mono : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
        (by exact_mod_cast (by omega : n - 1 ≤ n))
    norm_num at hsum_le ⊢; linarith

private lemma exp_mul_div_exp_pow_le_factorial {h : ℕ} (hh : 1 ≤ h) :
    Real.exp 1 * ((h : ℝ) / Real.exp 1) ^ h ≤ (h.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction k with
  | zero => simp [(Real.exp_pos 1).ne']
  | succ k ih =>
    have hm : (0 : ℝ) < (1 + k : ℕ) := by positivity
    have h1 : (((1 + (k + 1) : ℕ) : ℝ) / ((1 + k : ℕ) : ℝ)) ^ (1 + k) ≤ Real.exp 1 := by
      have heq : (((1 + (k + 1) : ℕ) : ℝ) / ((1 + k : ℕ) : ℝ)) =
          1 / ((1 + k : ℕ) : ℝ) + 1 := by push_cast; field_simp; ring
      rw [heq]
      calc (1 / ((1 + k : ℕ) : ℝ) + 1) ^ (1 + k)
          ≤ (Real.exp (1 / ((1 + k : ℕ) : ℝ))) ^ (1 + k) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp [hm.ne']
    have hpow : (((1 + (k + 1) : ℕ) : ℝ)) ^ (1 + k) ≤
        Real.exp 1 * (((1 + k : ℕ) : ℝ)) ^ (1 + k) := by
      rwa [div_pow, div_le_iff₀ (pow_pos hm _)] at h1
    have hstep : Real.exp 1 * (((1 + (k + 1) : ℕ) : ℝ) / Real.exp 1) ^ (1 + (k + 1)) ≤
        ((1 + (k + 1) : ℕ) : ℝ) *
          (Real.exp 1 * (((1 + k : ℕ) : ℝ) / Real.exp 1) ^ (1 + k)) := by
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hlhs : Real.exp 1 * (((1 + (k + 1) : ℕ) : ℝ) / Real.exp 1) ^ (1 + (k + 1)) =
          ((1 + (k + 1) : ℕ) : ℝ) *
            (((1 + (k + 1) : ℕ) : ℝ) ^ (1 + k) / Real.exp 1 ^ (1 + k)) := by
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ, div_pow]
        field_simp [hexp_pos.ne']
      have hrhs : ((1 + (k + 1) : ℕ) : ℝ) *
          (Real.exp 1 * (((1 + k : ℕ) : ℝ) / Real.exp 1) ^ (1 + k)) =
          ((1 + (k + 1) : ℕ) : ℝ) *
            ((Real.exp 1 * ((1 + k : ℕ) : ℝ) ^ (1 + k)) / Real.exp 1 ^ (1 + k)) := by
        rw [div_pow]; ring
      rw [hlhs, hrhs]; gcongr
    calc Real.exp 1 * (((1 + (k + 1) : ℕ) : ℝ) / Real.exp 1) ^ (1 + (k + 1))
        ≤ ((1 + (k + 1) : ℕ) : ℝ) *
            (Real.exp 1 * (((1 + k : ℕ) : ℝ) / Real.exp 1) ^ (1 + k)) := hstep
      _ ≤ ((1 + (k + 1) : ℕ) : ℝ) * ((1 + k).factorial : ℝ) := by gcongr; exact ih (by omega)
      _ = ((1 + (k + 1)).factorial : ℝ) := by
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]

private lemma div_pow_le_exp_sub {A : ℝ} (hA : 0 ≤ A) {h : ℕ} (hh : 1 ≤ h) :
    (A / (h : ℝ)) ^ h ≤ Real.exp (A - h) := by
  have hh_pos : (0 : ℝ) < h := by positivity
  calc (A / (h : ℝ)) ^ h
      = ((A / (h : ℝ) - 1) + 1) ^ h := by ring
    _ ≤ (Real.exp (A / (h : ℝ) - 1)) ^ h :=
        pow_le_pow_left₀ (by linarith [div_nonneg hA hh_pos.le]) (Real.add_one_le_exp _) h
    _ = Real.exp (A - h) := by rw [← Real.exp_natCast_mul]; congr 1; field_simp [hh_pos.ne']

private lemma uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le_of_le_one
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (uniformRecursiveTreeMeasure n).real
        {G | ∃ v : Fin n,
          Real.exp 1 * Real.log n + Real.exp 1 * Real.log (Real.exp 1 / δ) ≤
            (G.dist ⟨0, hn⟩ v : ℝ)} ≤
      δ := by
  let t : ℝ := Real.exp 1 * Real.log n + Real.exp 1 * Real.log (Real.exp 1 / δ)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_ge_one : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1δ : 0 < 1 / δ := div_pos one_pos hδ₀
  have hlog_δ : Real.log (Real.exp 1 / δ) = Real.log (1 / δ) + 1 := by
    rw [show Real.exp 1 / δ = (1 / δ) * Real.exp 1 by ring,
      Real.log_mul h1δ.ne' hexp_pos.ne', Real.log_exp]
  have hlog_1δ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁)
  have ht_ge_one : 1 ≤ t := by dsimp [t]; rw [hlog_δ]; nlinarith
  let h : ℕ := Nat.ceil t
  have hh_ge_one : 1 ≤ h := by
    have hlt : t ≤ (h : ℝ) := Nat.le_ceil t
    have : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (by linarith) hlt
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  have hevent : {G : SimpleGraph (Fin n) | ∃ v : Fin n, t ≤ (G.dist ⟨0, hn⟩ v : ℝ)} =
      {G | ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v} := by
    ext G; simp only [Set.mem_ofPred_eq, h, Nat.ceil_le]
  change (uniformRecursiveTreeMeasure n).real {G | ∃ v : Fin n, t ≤ (G.dist ⟨0, hn⟩ v : ℝ)} ≤ δ
  rw [hevent]
  have hH_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / m :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  let A : ℝ := Real.exp 1 * (1 + Real.log n)
  have hA_nn : 0 ≤ A := by positivity
  have hh_pos : (0 : ℝ) < h := by positivity
  calc (uniformRecursiveTreeMeasure n).real {G | ∃ v : Fin n, h ≤ G.dist ⟨0, hn⟩ v}
      ≤ (∑ m ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / m) ^ h / (h.factorial : ℝ) :=
        uniformRecursiveTreeMeasure_real_exists_dist_ge_le hn hh_ge_one
    _ ≤ (1 + Real.log n) ^ h / (Real.exp 1 * ((h : ℝ) / Real.exp 1) ^ h) := by
        gcongr
        · exact harmonic_le_one_add_log hn
        · exact exp_mul_div_exp_pow_le_factorial hh_ge_one
    _ = (1 / Real.exp 1) * (A / (h : ℝ)) ^ h := by
        dsimp [A]; rw [div_pow, div_pow, mul_pow]; field_simp [hexp_pos.ne', hh_pos.ne']
    _ ≤ 1 * Real.exp (A - h) := by
        gcongr
        · exact div_le_one_of_le₀ hexp_ge_one hexp_pos.le
        · exact div_pow_le_exp_sub hA_nn hh_ge_one
    _ ≤ Real.exp (Real.log δ) := by
        rw [one_mul]; apply Real.exp_le_exp.mpr
        have hsub : A - (h : ℝ) ≤ A - t := by linarith [Nat.le_ceil t]
        have hAt : A - t = Real.exp 1 * Real.log δ := by
          dsimp [A, t]
          rw [hlog_δ, show Real.log (1 / δ) = -Real.log δ by rw [← Real.log_inv, one_div]]
          ring
        have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ₀.le hδ₁
        nlinarith
    _ = δ := Real.exp_log hδ₀

/-- **Drmota's exponential root-height tail bound**: for `0 < n` and `0 < δ`, the probability
under `uniformRecursiveTreeMeasure n` that some vertex has distance at least
`e log n + e log (e / δ)` from `0` is at most `δ`. -/
theorem uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) :
    (uniformRecursiveTreeMeasure n).real
        {G | ∃ v : Fin n,
          Real.exp 1 * Real.log n + Real.exp 1 * Real.log (Real.exp 1 / δ) ≤
            (G.dist ⟨0, hn⟩ v : ℝ)} ≤
      δ := by
  rcases le_or_gt 1 δ with hδ₁ | hδ₁
  · exact measureReal_le_one.trans hδ₁
  · exact uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le_of_le_one hn hδ hδ₁.le

/-- **Shifted Drmota exponential root-height tail bound**: for `0 < n` and `0 ≤ t`, the
probability under `uniformRecursiveTreeMeasure n` that some vertex has distance at least
`e (log n + 1 + t)` from `0` is at most `exp (-t)`. -/
theorem uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_shift_le {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformRecursiveTreeMeasure n).real
        {G | ∃ v : Fin n, Real.exp 1 * (Real.log n + 1 + t) ≤ (G.dist ⟨0, hn⟩ v : ℝ)} ≤
      Real.exp (-t) := by
  have hlog : Real.log (Real.exp 1 / Real.exp (-t)) = 1 + t := by
    rw [← Real.exp_sub, Real.log_exp]; ring
  have htail := uniformRecursiveTreeMeasure_real_exists_dist_ge_exp_tail_le_of_le_one hn
    (Real.exp_pos (-t)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  simpa only [hlog, mul_add, mul_one, add_assoc] using htail

end RootHeightTail

end PaperLib.SimpleGraph
