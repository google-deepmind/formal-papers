/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.StrategyTree

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# BFS Exactification Construction and Exactness Lemma

This module develops the breadth-first exactification sequence for strategy trees of
$\mathrm{CR}^k_q(G^\circ)$ on the self-loop closure $G^\circ$ of a simple graph $G$, following
Adler and Fluck (2024), formalized over universe-polymorphic carrier types under standard Lean
axioms:

1. **Breadth-first orderings and growing subtrees**: `SimpleGraph.PlacementCopRobber.BfsOrder`
   and `SimpleGraph.PlacementCopRobber.bfsSubtreeVerts` enumerate finite rooted trees by root
   distance and define the growing subtrees $T_m$ for $0 \le m \le n_T$.
2. **Optimal extensions and exactification sequence**:
   `SimpleGraph.PlacementCopRobber.IsStepChoice`,
   `SimpleGraph.PlacementCopRobber.optStepChoice`,
   `SimpleGraph.PlacementCopRobber.exactStepCones`, `SimpleGraph.PlacementCopRobber.exactStepBags`,
   `SimpleGraph.PlacementCopRobber.exactSeqCones`, and
   `SimpleGraph.PlacementCopRobber.exactSeqBags` construct $(T, r, \beta_m, \gamma_m)$.
3. **Invariance and exactness**: `SimpleGraph.PlacementCopRobber.exactSeqCones_outside_eq_initial`,
   `SimpleGraph.PlacementCopRobber.exactSeqCones_subset_initial_of_lt`,
   `SimpleGraph.PlacementCopRobber.isPreTreeDecomp_exactSeq`,
   `SimpleGraph.PlacementCopRobber.isExactEdge_exactSeq`, and
   `SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_exactSeq_final` establish pre-tree
   decomposition preservation, root-edge invariance, exactness on $E(T_m)$ with
   $\beta_m(t) = \delta(\pi^m_t)$ on $V(T_m)$, and full exactness at step $n_T$.

## Main declarations

* `SimpleGraph.PlacementCopRobber.BfsOrder`, `SimpleGraph.PlacementCopRobber.BfsOrder.ofFinite`,
  `SimpleGraph.PlacementCopRobber.bfsSubtreeVerts`,
  `SimpleGraph.PlacementCopRobber.bfsSubtreeVerts_eq_visited_union_neighbors`,
  `SimpleGraph.PlacementCopRobber.mem_uniquePath_bfsSubtreeVerts`.
* `SimpleGraph.PlacementCopRobber.IsStepChoice`,
  `SimpleGraph.PlacementCopRobber.stepUnion`, `SimpleGraph.PlacementCopRobber.stepComplement`,
  `SimpleGraph.PlacementCopRobber.candConesAt`,
  `SimpleGraph.PlacementCopRobber.candBoundaryCard`,
  `SimpleGraph.PlacementCopRobber.optStepChoice`,
  `SimpleGraph.PlacementCopRobber.exactStepCones`, `SimpleGraph.PlacementCopRobber.exactStepBags`,
  `SimpleGraph.PlacementCopRobber.exactSeqState`, `SimpleGraph.PlacementCopRobber.exactSeqCones`,
  `SimpleGraph.PlacementCopRobber.exactSeqBags`.
* `SimpleGraph.PlacementCopRobber.exactSeqCones_outside_eq_initial`,
  `SimpleGraph.PlacementCopRobber.exactSeqCones_subset_initial_of_lt`,
  `SimpleGraph.PlacementCopRobber.isPreTreeDecomp_exactSeq`,
  `SimpleGraph.PlacementCopRobber.isExactEdge_exactSeq`,
  `SimpleGraph.PlacementCopRobber.exactSeqBags_eq_nodePartBoundary`,
  `SimpleGraph.PlacementCopRobber.exactSeqCones_root_eq`,
  `SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_exactSeq_final`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Breadth-First Orderings and Growing Subtrees $T_i$ -/

/-- A breadth-first ordering of a finite rooted tree $(T, r)$: an enumeration `Fin n ≃ I` that is
monotone with respect to root distance `T.vertexLength r`. -/
structure BfsOrder {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) where
  /-- Number of tree vertices $n_T$. -/
  n : ℕ
  /-- Bijection enumerating the vertices of $T$. -/
  equiv : Fin n ≃ I
  /-- Non-decreasing root distance along the enumeration. -/
  mono_depth : ∀ ⦃i j : Fin n⦄, i ≤ j → T.vertexLength r (equiv i) ≤ T.vertexLength r (equiv j)

private noncomputable def sortedByDepth {I : Type*} (T : SimpleGraph I) (r : I)
    (A : Finset I) :
    { L : List I // L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ A) ∧
      L.Pairwise (fun x y ↦ T.vertexLength r x ≤ T.vertexLength r y) } := by
  classical
  by_cases hne : A.Nonempty
  · let hmin := A.exists_min_image (T.vertexLength r) hne
    let m := Classical.choose hmin
    have hmA : m ∈ A := (Classical.choose_spec hmin).1
    have hm_le : ∀ y ∈ A, T.vertexLength r m ≤ T.vertexLength r y :=
      (Classical.choose_spec hmin).2
    have _hcard : (A.erase m).card < A.card := Finset.card_erase_lt_of_mem hmA
    let rest := sortedByDepth T r (A.erase m)
    refine ⟨m :: rest.val, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr
        ⟨fun hm ↦ Finset.notMem_erase m A ((rest.property.2.1 m).mp hm), rest.property.1⟩
    · intro x
      rw [List.mem_cons, rest.property.2.1, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun hxm ↦ hxm ▸ hmA) And.right,
        fun hxA ↦ if hxm : x = m then Or.inl hxm else Or.inr ⟨hxm, hxA⟩⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, rest.property.2.2⟩
      exact hm_le y (Finset.mem_erase.mp ((rest.property.2.1 y).mp hy)).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨[], List.nodup_nil, fun x ↦ by simp, List.Pairwise.nil⟩
termination_by A.card

/-- Canonical `BfsOrder` on any finite rooted tree $(T, r)$. -/
noncomputable def BfsOrder.ofFinite {I : Type*} [Finite I] {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) : BfsOrder hT r := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let L := sortedByDepth T r Finset.univ
  have hinj : Function.Injective (fun i : Fin L.val.length ↦ L.val[i.val]) :=
    fun _ _ hij ↦ List.nodup_iff_injective_getElem.mp L.property.1 hij
  have hsurj : Function.Surjective (fun i : Fin L.val.length ↦ L.val[i.val]) := fun x ↦ by
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp ((L.property.2.1 x).mpr (Finset.mem_univ x))
    exact ⟨⟨i, hi⟩, hxi⟩
  refine ⟨L.val.length, Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp L.property.2.2 i.val j.val i.isLt j.isLt hlt

namespace BfsOrder

/-- Every `BfsOrder` on a rooted tree has strictly positive vertex count. -/
theorem pos {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) :
    0 < bfs.n :=
  Fin.pos (bfs.equiv.symm r)

/-- Index `0` in a `BfsOrder` enumerates the root $r$. -/
theorem zero_eq_root {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfs.equiv ⟨0, bfs.pos⟩ = r := by
  have h0 : (⟨0, bfs.pos⟩ : Fin bfs.n) ≤ bfs.equiv.symm r := Nat.zero_le _
  have hle := bfs.mono_depth h0
  rw [bfs.equiv.apply_symm_apply, vertexLength_self, Nat.le_zero] at hle
  exact hT.vertexLength_eq_zero_iff.mp hle

/-- The inverse BFS index of the root $r$ has value `0`. -/
theorem symm_root_val {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : (bfs.equiv.symm r).val = 0 := by
  have h := congrArg bfs.equiv.symm bfs.zero_eq_root
  rw [bfs.equiv.symm_apply_apply] at h
  exact (congrArg Fin.val h).symm

/-- Every parent precedes each of its children in a `BfsOrder`. -/
theorem idx_lt_of_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r p c : I}
    (bfs : BfsOrder hT r) (hpc : hT.IsChild r p c) : bfs.equiv.symm p < bfs.equiv.symm c := by
  by_contra hnot
  have hd := bfs.mono_depth (le_of_not_gt hnot)
  rw [bfs.equiv.apply_symm_apply, bfs.equiv.apply_symm_apply] at hd
  have hc := hpc.vertexLength_eq
  omega

/-- Every proper ancestor precedes its descendant in a `BfsOrder`. -/
theorem idx_lt_of_isAncestor_ne {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s t : I}
    (bfs : BfsOrder hT r) (hst : hT.IsAncestor r s t) (hne : s ≠ t) :
    bfs.equiv.symm s < bfs.equiv.symm t := by
  by_contra hnot
  have hd := bfs.mono_depth (le_of_not_gt hnot)
  rw [bfs.equiv.apply_symm_apply, bfs.equiv.apply_symm_apply] at hd
  have hlt := hT.vertexLength_lt_of_isAncestor_ne hst hne
  omega

end BfsOrder

/-- Vertex set $V(T_m)$ of the modified subtree after $m$ BFS steps ($0 \le m \le n_T$). -/
def bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) : Set I :=
  {t : I | t = r ∨ ∃ j : Fin bfs.n, j.val < m ∧ hT.IsChild r (bfs.equiv j) t}

/-- Definitional equality for `bfsSubtreeVerts`. -/
theorem bfsSubtreeVerts_def {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) :
    bfsSubtreeVerts bfs m =
      {t : I | t = r ∨ ∃ j : Fin bfs.n, j.val < m ∧ hT.IsChild r (bfs.equiv j) t} := by rfl

/-- Membership characterization for `bfsSubtreeVerts`. -/
@[simp, grind =]
theorem mem_bfsSubtreeVerts_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {bfs : BfsOrder hT r} {m : ℕ} {t : I} :
    t ∈ bfsSubtreeVerts bfs m ↔
      t = r ∨ ∃ j : Fin bfs.n, j.val < m ∧ hT.IsChild r (bfs.equiv j) t := by rfl

/-- At step `0`, the BFS subtree consists solely of the root $r$. -/
@[simp]
theorem bfsSubtreeVerts_zero {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfsSubtreeVerts bfs 0 = {r} := by
  ext t; simp

/-- The root $r$ belongs to `bfsSubtreeVerts bfs m` for every $m$. -/
theorem root_mem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (m : ℕ) : r ∈ bfsSubtreeVerts bfs m := Or.inl rfl

/-- Monotonicity of `bfsSubtreeVerts` with respect to the step count $m$. -/
theorem bfsSubtreeVerts_mono {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    bfsSubtreeVerts bfs m₁ ⊆ bfsSubtreeVerts bfs m₂ := by
  rintro t (rfl | ⟨j, hj, hch⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨j, lt_of_lt_of_le hj hle, hch⟩

/-- Equivalence of `bfsSubtreeVerts` for $m \ge 1$ with
$\{s_1, \dots, s_m\} \cup N_T(\{s_1, \dots, s_m\})$. -/
theorem bfsSubtreeVerts_eq_visited_union_neighbors {I : Type*} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) {m : ℕ} (hm : 1 ≤ m) :
    bfsSubtreeVerts bfs m =
      {t : I | ∃ j : Fin bfs.n, j.val < m ∧ bfs.equiv j = t} ∪
        {t : I | ∃ j : Fin bfs.n, j.val < m ∧ T.Adj (bfs.equiv j) t} := by
  ext t; simp only [mem_bfsSubtreeVerts_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨j, hj, hch⟩)
    · exact Or.inl ⟨⟨0, bfs.pos⟩, lt_of_lt_of_le Nat.zero_lt_one hm, bfs.zero_eq_root⟩
    · exact Or.inr ⟨j, hj, hch.adj⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hadj⟩)
    · by_cases htr : bfs.equiv j = r
      · exact Or.inl htr
      · have hpc := hT.isChild_treeParent htr
        have hlt := bfs.idx_lt_of_isChild hpc
        rw [bfs.equiv.symm_apply_apply] at hlt
        exact Or.inr ⟨bfs.equiv.symm (hT.treeParent r (bfs.equiv j)),
          lt_trans hlt hj, by rwa [bfs.equiv.apply_symm_apply]⟩
    · rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hch | hpar
      · exact Or.inr ⟨j, hj, hch⟩
      · by_cases htr : t = r
        · exact Or.inl htr
        · have hpc := hT.isChild_treeParent htr
          have hlt1 := bfs.idx_lt_of_isChild hpc
          have hlt2 := bfs.idx_lt_of_isChild hpar
          rw [bfs.equiv.symm_apply_apply] at hlt2
          exact Or.inr ⟨bfs.equiv.symm (hT.treeParent r t),
            lt_trans hlt1 (lt_trans hlt2 hj), by rwa [bfs.equiv.apply_symm_apply]⟩

/-- If $j \le m$, then `bfs.equiv j` belongs to `bfsSubtreeVerts bfs m`. -/
theorem mem_bfsSubtreeVerts_of_lt {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {j : Fin bfs.n} {m : ℕ} (hjm : j.val ≤ m) :
    bfs.equiv j ∈ bfsSubtreeVerts bfs m := by
  by_cases hjr : bfs.equiv j = r
  · exact Or.inl hjr
  · have hpc := hT.isChild_treeParent hjr
    have hlt := bfs.idx_lt_of_isChild hpc
    rw [bfs.equiv.symm_apply_apply] at hlt
    exact Or.inr ⟨bfs.equiv.symm (hT.treeParent r (bfs.equiv j)),
      lt_of_lt_of_le hlt hjm, by rwa [bfs.equiv.apply_symm_apply]⟩

/-- At step $i$, the visited node `bfs.equiv i` belongs to `bfsSubtreeVerts bfs i.1`. -/
theorem s_mem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (i : Fin bfs.n) : bfs.equiv i ∈ bfsSubtreeVerts bfs i.val :=
  mem_bfsSubtreeVerts_of_lt bfs le_rfl

/-- A child of `bfs.equiv i` is outside `bfsSubtreeVerts bfs m` whenever $m \le i$. -/
theorem child_notMem_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {i : Fin bfs.n} {m : ℕ} (hmi : m ≤ i.val) {c : I}
    (hc : hT.IsChild r (bfs.equiv i) c) : c ∉ bfsSubtreeVerts bfs m := by
  rintro (rfl | ⟨j, hjm, hjc⟩)
  · exact hc.ne_root rfl
  · have hji : j = i := bfs.equiv.injective (hjc.unique_parent hc)
    subst hji; omega

/-- Step recurrence adding the children of `bfs.equiv i` to `bfsSubtreeVerts`. -/
theorem bfsSubtreeVerts_succ {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) (i : Fin bfs.n) :
    bfsSubtreeVerts bfs (i.val + 1) = bfsSubtreeVerts bfs i.val ∪ hT.children r (bfs.equiv i) := by
  ext t; simp only [mem_bfsSubtreeVerts_iff, mem_union, hT.mem_children_iff]
  constructor
  · rintro (rfl | ⟨j, hj, hch⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl (Or.inr ⟨j, hlt, hch⟩)
      · have hji : j = i := Fin.ext heq
        subst hji; exact Or.inr hch
  · rintro ((rfl | ⟨j, hj, hch⟩) | hch)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hch⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self i.val, hch⟩

/-- Every `bfsSubtreeVerts bfs m` is downward-closed under tree ancestry. -/
theorem bfsSubtreeVerts_downward_closed {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) {m : ℕ} {s t : I} (ht : t ∈ bfsSubtreeVerts bfs m)
    (hanc : hT.IsAncestor r s t) : s ∈ bfsSubtreeVerts bfs m := by
  have hpar : ∀ ⦃x : I⦄, x ∈ bfsSubtreeVerts bfs m → x ≠ r →
      hT.treeParent r x ∈ bfsSubtreeVerts bfs m := by
    intro x hx hxr
    rcases hx with rfl | ⟨j, hj, hch⟩
    · exact (hxr rfl).elim
    · rw [hT.isAncestor_treeParent_of_isChild hch]
      exact mem_bfsSubtreeVerts_of_lt bfs (le_of_lt hj)
  suffices ∀ d : ℕ, ∀ x : I, T.vertexLength r x = d → x ∈ bfsSubtreeVerts bfs m →
      hT.IsAncestor r s x → s ∈ bfsSubtreeVerts bfs m from
    this (T.vertexLength r t) t rfl ht hanc
  intro d; induction d with
  | zero =>
    intro x hx hxS hsx
    have hxr : x = r := hT.vertexLength_eq_zero_iff.mp hx
    subst hxr; rwa [hT.isAncestor_root_iff.mp hsx]
  | succ d ih =>
    intro x hx hxS hsx
    have hxr : x ≠ r := fun h ↦ by simp [h] at hx
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hsx with rfl | hsp
    · exact hxS
    · have hlen := hT.vertexLength_treeParent_add_one hxr
      exact ih (hT.treeParent r x) (by omega) (hpar hxS hxr) hsp

/-- After all $n_T$ steps, `bfsSubtreeVerts bfs bfs.n` covers the whole tree. -/
theorem bfsSubtreeVerts_full {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    (bfs : BfsOrder hT r) : bfsSubtreeVerts bfs bfs.n = Set.univ := by
  ext t; simp only [mem_bfsSubtreeVerts_iff, mem_univ, iff_true]
  by_cases htr : t = r
  · exact Or.inl htr
  · exact Or.inr ⟨bfs.equiv.symm (hT.treeParent r t), (bfs.equiv.symm _).isLt,
      by rw [bfs.equiv.apply_symm_apply]; exact hT.isChild_treeParent htr⟩

/-- Geodesic convexity of `bfsSubtreeVerts bfs m`. -/
theorem mem_uniquePath_bfsSubtreeVerts {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r : I} (bfs : BfsOrder hT r) {m : ℕ} {x y z : I}
    (hx : x ∈ bfsSubtreeVerts bfs m) (hy : y ∈ bfsSubtreeVerts bfs m)
    (hz : z ∈ (hT.uniquePath x y).support) : z ∈ bfsSubtreeVerts bfs m := by
  classical
  let w : T.Walk x y := (hT.uniquePath r x).reverse.append (hT.uniquePath r y)
  have hp_eq : w.toPath.val = hT.uniquePath x y := hT.uniquePath_eq_of_isPath w.toPath.property
  have hw : z ∈ w.support := Walk.support_toPath_subset_support w (hp_eq ▸ hz)
  rw [Walk.support_append] at hw
  rcases List.mem_append.mp hw with hzx | hzy
  · rw [Walk.support_reverse, List.mem_reverse] at hzx
    exact bfsSubtreeVerts_downward_closed bfs hx ((hT.isAncestor_def r z x).mpr hzx)
  · exact bfsSubtreeVerts_downward_closed bfs hy
      ((hT.isAncestor_def r z y).mpr (List.mem_of_mem_tail hzy))

/-! ### 2. Optimal Extension Choice and Stepwise Modification -/

/-- Pairwise-disjoint edge-extension family $(F_c)_{c \in \mathrm{children}(s)}$ at node $s$
for cone map $\gamma$ on $G^\circ$. -/
def IsStepChoice {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) : Prop :=
  (∀ c : I, ¬ hT.IsChild r s c → F_fam c = ∅) ∧
    (∀ c : I, hT.IsChild r s c → F_fam c ⊆ E(loopClosure G) \ (γ c s ∪ γ s c)) ∧
    (hT.children r s).PairwiseDisjoint F_fam

/-- Definitional equality for `IsStepChoice`. -/
theorem isStepChoice_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) :
    IsStepChoice G hT r γ s F_fam =
      ((∀ c : I, ¬ hT.IsChild r s c → F_fam c = ∅) ∧
        (∀ c : I, hT.IsChild r s c → F_fam c ⊆ E(loopClosure G) \ (γ c s ∪ γ s c)) ∧
        (hT.children r s).PairwiseDisjoint F_fam) := by rfl

/-- Equivalence characterization for `IsStepChoice`. -/
theorem isStepChoice_iff {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set (Sym2 V)} {s : I} {F_fam : I → Set (Sym2 V)} :
    IsStepChoice G hT r γ s F_fam ↔
      (∀ c : I, ¬ hT.IsChild r s c → F_fam c = ∅) ∧
        (∀ c : I, hT.IsChild r s c → F_fam c ⊆ E(loopClosure G) \ (γ c s ∪ γ s c)) ∧
        (hT.children r s).PairwiseDisjoint F_fam := by rfl

/-- The everywhere-empty edge-extension family is a step choice. -/
theorem isStepChoice_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) :
    IsStepChoice G hT r γ s (fun _ ↦ ∅) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ empty_subset _, fun _ _ _ _ _ ↦ empty_disjoint _⟩

/-- Combined edge set $F^i = \bigcup_{c \in \mathrm{children}(s)} F_c$. -/
def stepUnion {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (F_fam : I → Set (Sym2 V)) : Set (Sym2 V) :=
  ⋃ c ∈ hT.children r s, F_fam c

/-- Definitional equality for `stepUnion`. -/
theorem stepUnion_def {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (F_fam : I → Set (Sym2 V)) :
    stepUnion hT r s F_fam = ⋃ c ∈ hT.children r s, F_fam c := by rfl

/-- The union of the everywhere-empty step choice is empty. -/
@[simp]
theorem stepUnion_empty {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I) :
    stepUnion hT r s (fun _ ↦ (∅ : Set (Sym2 V))) = ∅ := by
  simp [stepUnion]

/-- For any child $c$ of $s$, `F_fam c` is a subset of `stepUnion hT r s F_fam`. -/
theorem subset_stepUnion_of_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s c : I}
    (hc : hT.IsChild r s c) (F_fam : I → Set (Sym2 V)) :
    F_fam c ⊆ stepUnion hT r s F_fam :=
  subset_biUnion_of_mem (hT.mem_children_iff.mpr hc)

/-- The combined extension set of a step choice lies in $E(G^\circ)$. -/
theorem IsStepChoice.stepUnion_subset_edgeSet {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r s : I} {γ : I → I → Set (Sym2 V)}
    {F_fam : I → Set (Sym2 V)} (hv : IsStepChoice G hT r γ s F_fam) :
    stepUnion hT r s F_fam ⊆ E(loopClosure G) :=
  iUnion₂_subset fun c hc ↦ (hv.2.1 c (hT.mem_children_iff.mp hc)).trans sdiff_subset

/-- Complementary child-extension set
$F^{*i}_c = ((E(G^\circ) \setminus (\gamma(c, s) \cup \gamma(s, c))) \cup F^i) \setminus F_c$. -/
def stepComplement {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) (c : I) :
    Set (Sym2 V) :=
  ((E(loopClosure G) \ (γ c s ∪ γ s c)) ∪ stepUnion hT r s F_fam) \ F_fam c

/-- Definitional equality for `stepComplement`. -/
theorem stepComplement_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) (c : I) :
    stepComplement G hT r γ s F_fam c =
      ((E(loopClosure G) \ (γ c s ∪ γ s c)) ∪ stepUnion hT r s F_fam) \ F_fam c := by rfl

/-- Candidate outgoing cones at node $s$ after applying $(F_c)_c$. -/
def candConesAt {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) (u : I) : Set (Sym2 V) :=
  {e : Sym2 V | (hT.IsChild r s u ∧ e ∈ (γ s u \ stepUnion hT r s F_fam) ∪ F_fam u) ∨
    (¬ hT.IsChild r s u ∧ e ∈ γ s u \ stepUnion hT r s F_fam)}

/-- Simplification of `candConesAt` when $u$ is a child of $s$. -/
theorem candConesAt_of_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s u : I}
    (hu : hT.IsChild r s u) (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) :
    candConesAt hT r s γ F_fam u = (γ s u \ stepUnion hT r s F_fam) ∪ F_fam u := by
  ext e; simp [candConesAt, hu]

/-- Simplification of `candConesAt` when $u$ is not a child of $s$. -/
theorem candConesAt_of_not_isChild {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r s u : I}
    (hu : ¬ hT.IsChild r s u) (γ : I → I → Set (Sym2 V)) (F_fam : I → Set (Sym2 V)) :
    candConesAt hT r s γ F_fam u = γ s u \ stepUnion hT r s F_fam := by
  ext e; simp [candConesAt, hu]

/-- Applying the empty step choice leaves outgoing cones at $s$ unchanged. -/
@[simp]
theorem candConesAt_empty {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r s : I)
    (γ : I → I → Set (Sym2 V)) (u : I) :
    candConesAt hT r s γ (fun _ ↦ ∅) u = γ s u := by
  by_cases hu : hT.IsChild r s u
  · rw [candConesAt_of_isChild hu]; simp
  · rw [candConesAt_of_not_isChild hu]; simp

/-- Resulting partition boundary size $|\delta_{G^\circ}(\pi^*)|$ at node $s$. -/
noncomputable def candBoundaryCard {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) : ℕ :=
  (⋃ u ∈ T.neighborSet s, edgeBoundary (loopClosure G) (candConesAt hT r s γ F_fam u)).ncard

/-- Definitional equality for `candBoundaryCard`. -/
theorem candBoundaryCard_def {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) :
    candBoundaryCard G hT r γ s F_fam =
      (⋃ u ∈ T.neighborSet s,
        edgeBoundary (loopClosure G) (candConesAt hT r s γ F_fam u)).ncard := by rfl

private noncomputable def stepScore {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) (F_fam : I → Set (Sym2 V)) : ℕ :=
  candBoundaryCard G hT r γ s F_fam * (Nat.card (Sym2 V) + 1) + (stepUnion hT r s F_fam).ncard

private theorem exists_stepChoice_score {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) :
    ∃ sc : ℕ, ∃ F_fam : I → Set (Sym2 V),
      IsStepChoice G hT r γ s F_fam ∧ stepScore G hT r γ s F_fam = sc :=
  ⟨stepScore G hT r γ s (fun _ ↦ ∅), fun _ ↦ ∅, isStepChoice_empty G hT r γ s, rfl⟩

/-- Optimal family $(F^i_c)_c$ at node $s$ minimizing $|\delta(\pi^*)|$ first and $|F^i|$ second.
-/
noncomputable def optStepChoice {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) : I → Set (Sym2 V) := by
  classical
  exact Classical.choose (Nat.find_spec (exists_stepChoice_score G hT r γ s))

/-- The optimal step choice `optStepChoice` satisfies `IsStepChoice`. -/
theorem optStepChoice_valid {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set (Sym2 V)) (s : I) :
    IsStepChoice G hT r γ s (optStepChoice G hT r γ s) := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (exists_stepChoice_score G hT r γ s))).1

private theorem optStepChoice_score_le {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) {F_fam : I → Set (Sym2 V)}
    (hvalid : IsStepChoice G hT r γ s F_fam) :
    stepScore G hT r γ s (optStepChoice G hT r γ s) ≤ stepScore G hT r γ s F_fam := by
  classical
  have hspec := Classical.choose_spec (Nat.find_spec (exists_stepChoice_score G hT r γ s))
  unfold optStepChoice
  rw [hspec.2]
  exact Nat.find_min' (exists_stepChoice_score G hT r γ s) ⟨F_fam, hvalid, rfl⟩

/-- `optStepChoice` minimizes the candidate partition boundary size over step choices. -/
theorem optStepChoice_boundary_le {V I : Type*} [Finite V] (G : SimpleGraph V) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I) {F_fam : I → Set (Sym2 V)}
    (hvalid : IsStepChoice G hT r γ s F_fam) :
    candBoundaryCard G hT r γ s (optStepChoice G hT r γ s) ≤
      candBoundaryCard G hT r γ s F_fam := by
  have hle := optStepChoice_score_le G hT r γ s hvalid
  unfold stepScore at hle
  have hcard : (stepUnion hT r s F_fam).ncard < Nat.card (Sym2 V) + 1 := by
    have h1 : (stepUnion hT r s F_fam).ncard ≤ (Set.univ : Set (Sym2 V)).ncard :=
      ncard_le_ncard (subset_univ _) Set.finite_univ
    rw [ncard_univ] at h1; omega
  by_contra hgt
  have hge : candBoundaryCard G hT r γ s F_fam + 1 ≤
      candBoundaryCard G hT r γ s (optStepChoice G hT r γ s) := by omega
  have hmul := Nat.mul_le_mul_right (Nat.card (Sym2 V) + 1) hge
  rw [Nat.add_one_mul] at hmul; omega

/-- Among boundary-minimizing step choices, `optStepChoice` minimizes $|F^i|$. -/
theorem optStepChoice_union_le_of_boundary_eq {V I : Type*} (G : SimpleGraph V)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set (Sym2 V)) (s : I)
    {F_fam : I → Set (Sym2 V)} (hvalid : IsStepChoice G hT r γ s F_fam)
    (heq : candBoundaryCard G hT r γ s (optStepChoice G hT r γ s) =
      candBoundaryCard G hT r γ s F_fam) :
    (stepUnion hT r s (optStepChoice G hT r γ s)).ncard ≤ (stepUnion hT r s F_fam).ncard := by
  have hle := optStepChoice_score_le G hT r γ s hvalid
  unfold stepScore at hle; rw [heq] at hle; omega

/-- Updated cones $\gamma_i$ after considering node $s = s_i$ at step $i$. -/
noncomputable def exactStepCones {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (γ : I → I → Set (Sym2 V)) (u v : I) : Set (Sym2 V) := by
  classical
  let s := bfs.equiv i
  exact if hT.children r s = ∅ then γ u v
    else if ¬ T.Adj u v then γ u v
    else
      let F_fam := optStepChoice G hT r γ s
      let F := stepUnion hT r s F_fam
      if u = s then candConesAt hT r s γ F_fam v
      else if hT.IsChild r s u then
        if v = s then γ u s ∪ stepComplement G hT r γ s F_fam u
        else γ u v \ stepComplement G hT r γ s F_fam u
      else if u ∈ bfsSubtreeVerts bfs i.val then
        if v = hT.treeParent s u then γ u v ∪ F else γ u v \ F
      else γ u v

/-- Updated bags $\beta_i$ after considering node $s_i$ at step $i$. -/
noncomputable def exactStepBags {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (β_bag : I → Set V) (γ_next : I → I → Set (Sym2 V)) (t : I) : Set V := by
  classical
  exact if hT.children r (bfs.equiv i) = ∅ then β_bag t
    else if t ∈ bfsSubtreeVerts bfs (i.val + 1) then
      nodePartBoundary (loopClosure G) hT r γ_next t
    else β_bag t

/-- Iterated cone and bag sequence $(\beta_m, \gamma_m)$ for $0 \le m \le n_T$. -/
noncomputable def exactSeqState {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    ℕ → (S.I → Set V) × (S.I → S.I → Set (Sym2 V))
  | 0 => (S.bag, S.γ)
  | m + 1 =>
    let prev := exactSeqState S bfs m
    if hm : m < bfs.n then
      let γ' := exactStepCones G bfs ⟨m, hm⟩ prev.2
      (exactStepBags G bfs ⟨m, hm⟩ prev.1 γ', γ')
    else prev

/-- Cone map $\gamma_m$ after $m$ BFS steps. -/
noncomputable def exactSeqCones {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (m : ℕ) :
    S.I → S.I → Set (Sym2 V) :=
  (exactSeqState S bfs m).2

/-- Bag map $\beta_m$ after $m$ BFS steps. -/
noncomputable def exactSeqBags {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (m : ℕ) : S.I → Set V :=
  (exactSeqState S bfs m).1

/-- At step `0`, `exactSeqCones` equals the initial cone map `S.γ`. -/
@[simp]
theorem exactSeqCones_zero {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    exactSeqCones S bfs 0 = S.γ := by rfl

/-- At step `0`, `exactSeqBags` equals the initial bag map `S.bag`. -/
@[simp]
theorem exactSeqBags_zero {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    exactSeqBags S bfs 0 = S.bag := by rfl

/-- Step recurrence relating `exactSeqCones` at $i + 1$ to `exactStepCones`. -/
theorem exactSeqCones_succ {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) :
    exactSeqCones S bfs (i.val + 1) = exactStepCones G bfs i (exactSeqCones S bfs i.val) := by
  simp [exactSeqCones, exactSeqState, i.isLt]

/-- Step recurrence relating `exactSeqBags` at $i + 1$ to `exactStepBags`. -/
theorem exactSeqBags_succ {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) :
    exactSeqBags S bfs (i.val + 1) =
      exactStepBags G bfs i (exactSeqBags S bfs i.val) (exactSeqCones S bfs (i.val + 1)) := by
  simp [exactSeqBags, exactSeqCones, exactSeqState, i.isLt]

/-! ### 3. Stepwise Simplifications, Outside Invariance, and Pre-Visit Restriction -/

/-- If $s_i$ has no children, `exactStepCones` leaves the cone map unchanged. -/
theorem exactStepCones_of_children_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) = ∅) (γ : I → I → Set (Sym2 V)) :
    exactStepCones G bfs i γ = γ := by
  ext u v; unfold exactStepCones; simp [hch]

/-- If $s_i$ has no children, `exactStepBags` leaves the bag map unchanged. -/
theorem exactStepBags_of_children_empty {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) = ∅) (β_bag : I → Set V)
    (γ_next : I → I → Set (Sym2 V)) :
    exactStepBags G bfs i β_bag γ_next = β_bag := by
  ext t; unfold exactStepBags; simp [hch]

/-- At a non-leaf step, `exactStepBags` sets $\beta_{i+1}(t)$ to the node boundary on
$V(T_{i+1})$. -/
theorem exactStepBags_of_mem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (β_bag : I → Set V)
    (γ_next : I → I → Set (Sym2 V)) {t : I} (ht : t ∈ bfsSubtreeVerts bfs (i.val + 1)) :
    exactStepBags G bfs i β_bag γ_next t =
      nodePartBoundary (loopClosure G) hT r γ_next t := by
  unfold exactStepBags; simp [hch, ht]

/-- Nodes outside $V(T_{i+1})$ retain their previous bags under `exactStepBags`. -/
theorem exactStepBags_of_notMem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (β_bag : I → Set V) (γ_next : I → I → Set (Sym2 V))
    {t : I} (ht : t ∉ bfsSubtreeVerts bfs (i.val + 1)) :
    exactStepBags G bfs i β_bag γ_next t = β_bag t := by
  unfold exactStepBags; simp [ht]

/-- At a non-leaf step, outgoing cones from $s_i$ equal `candConesAt` for `optStepChoice`. -/
theorem exactStepCones_s {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u : I} (hadj : T.Adj (bfs.equiv i) u) :
    exactStepCones G bfs i γ (bfs.equiv i) u =
      candConesAt hT r (bfs.equiv i) γ (optStepChoice G hT r γ (bfs.equiv i)) u := by
  unfold exactStepCones; simp [hch, hadj]

/-- At a non-leaf step, $\gamma_{i+1}(c, s_i)$ augments $\gamma_i(c, s_i)$ by `stepComplement`.
-/
theorem exactStepCones_child_par {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {c : I} (hsc : hT.IsChild r (bfs.equiv i) c) :
    exactStepCones G bfs i γ c (bfs.equiv i) =
      γ c (bfs.equiv i) ∪
        stepComplement G hT r γ (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) c := by
  unfold exactStepCones; simp [hch, hsc.adj.symm, hsc.ne.symm, hsc]

/-- At a non-leaf step, cones from a child $c$ of $s_i$ to other neighbors lose `stepComplement`.
-/
theorem exactStepCones_child_other {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {c w : I} (hsc : hT.IsChild r (bfs.equiv i) c) (hadj : T.Adj c w) (hws : w ≠ bfs.equiv i) :
    exactStepCones G bfs i γ c w =
      γ c w \
        stepComplement G hT r γ (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) c := by
  unfold exactStepCones; simp [hch, hadj, hsc.ne.symm, hsc, hws]

/-- At a non-leaf step, cones from $u \in V(T_i) \setminus \{s_i\}$ toward $s_i$ gain $F^i$. -/
theorem exactStepCones_prev_par {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u : I} (hu : u ∈ bfsSubtreeVerts bfs i.val) (hus : u ≠ bfs.equiv i) :
    exactStepCones G bfs i γ u (hT.treeParent (bfs.equiv i) u) =
      γ u (hT.treeParent (bfs.equiv i) u) ∪
        stepUnion hT r (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) := by
  have hnc : ¬ hT.IsChild r (bfs.equiv i) u :=
    fun hc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hc hu
  have hadj : T.Adj u (hT.treeParent (bfs.equiv i) u) := (hT.adj_treeParent hus).symm
  unfold exactStepCones; simp [hch, hadj, hus, hnc, hu]

/-- At a non-leaf step, other cones from $u \in V(T_i) \setminus \{s_i\}$ lose $F^i$. -/
theorem exactStepCones_prev_other {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (hch : hT.children r (bfs.equiv i) ≠ ∅) (γ : I → I → Set (Sym2 V))
    {u w : I} (hu : u ∈ bfsSubtreeVerts bfs i.val) (hus : u ≠ bfs.equiv i) (hadj : T.Adj u w)
    (hw : w ≠ hT.treeParent (bfs.equiv i) u) :
    exactStepCones G bfs i γ u w =
      γ u w \ stepUnion hT r (bfs.equiv i) (optStepChoice G hT r γ (bfs.equiv i)) := by
  have hnc : ¬ hT.IsChild r (bfs.equiv i) u :=
    fun hc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hc hu
  unfold exactStepCones; simp [hch, hadj, hus, hnc, hu, hw]

/-- Nodes outside $V(T_{i+1})$ have untouched outgoing cones under `exactStepCones`. -/
theorem exactStepCones_of_notMem_succ {V I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} (bfs : BfsOrder hT r) (i : Fin bfs.n)
    (γ : I → I → Set (Sym2 V)) {u : I} (hu : u ∉ bfsSubtreeVerts bfs (i.val + 1)) (v : I) :
    exactStepCones G bfs i γ u v = γ u v := by
  have hus : u ≠ bfs.equiv i := fun h ↦ hu (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
    (h ▸ s_mem_bfsSubtreeVerts bfs i))
  have hnc : ¬ hT.IsChild r (bfs.equiv i) u := fun hc ↦
    hu ((bfsSubtreeVerts_succ bfs i).symm ▸ Or.inr (hT.mem_children_iff.mpr hc))
  have hnp : u ∉ bfsSubtreeVerts bfs i.val :=
    fun hp ↦ hu (bfsSubtreeVerts_mono bfs (Nat.le_succ _) hp)
  unfold exactStepCones; simp [hus, hnc, hnp]

/-- Nodes outside $V(T_m)$ retain their initial outgoing cones and bags after $m$ BFS steps. -/
theorem exactSeqCones_outside_eq_initial {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} {u : S.I}
    (hu : u ∉ bfsSubtreeVerts bfs m) (v : S.I) :
    exactSeqCones S bfs m u v = S.γ u v ∧ exactSeqBags S bfs m u = S.bag u := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hu_prev : u ∉ bfsSubtreeVerts bfs m :=
      fun hp ↦ hu (bfsSubtreeVerts_mono bfs (Nat.le_succ m) hp)
    obtain ⟨hγ_prev, hβ_prev⟩ := ih hu_prev
    by_cases hm : m < bfs.n
    · rw [exactSeqCones_succ S bfs ⟨m, hm⟩, exactSeqBags_succ S bfs ⟨m, hm⟩,
        exactStepCones_of_notMem_succ G bfs ⟨m, hm⟩ _ hu v,
        exactStepBags_of_notMem_succ G bfs ⟨m, hm⟩ _ _ hu]
      exact ⟨hγ_prev, hβ_prev⟩
    · dsimp only [exactSeqCones, exactSeqBags, exactSeqState]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm]; exact ⟨hγ_prev, hβ_prev⟩

/-- If $s_i$ is the parent of $c$, then before step $i$ is executed ($\alpha \le i$), outgoing
cones from $s_i$ to $c$ only lose edges ($\gamma_\alpha(s_i, c) \subseteq \gamma(s_i, c)$), while
$\gamma_\alpha(c, s_i) = \gamma(c, s_i)$. -/
theorem exactSeqCones_subset_initial_of_lt {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {i : Fin bfs.n} {c : S.I}
    (hc : S.hT.IsChild S.r (bfs.equiv i) c) {α : ℕ} (hα : α ≤ i.val) :
    exactSeqCones S bfs α (bfs.equiv i) c ⊆ S.γ (bfs.equiv i) c ∧
      exactSeqCones S bfs α c (bfs.equiv i) = S.γ c (bfs.equiv i) := by
  refine ⟨?_, (exactSeqCones_outside_eq_initial S bfs
    (child_notMem_bfsSubtreeVerts bfs hα hc) (bfs.equiv i)).1⟩
  induction α with
  | zero => exact Subset.rfl
  | succ m ih =>
    have hm_lt : m < i.val := Nat.lt_of_succ_le hα
    have hm_n : m < bfs.n := lt_trans hm_lt i.isLt
    have hsub_prev := ih (le_of_lt hm_lt)
    let j : Fin bfs.n := ⟨m, hm_n⟩
    rw [show m + 1 = j.val + 1 from rfl, exactSeqCones_succ S bfs j]
    suffices exactStepCones G bfs j (exactSeqCones S bfs m) (bfs.equiv i) c ⊆
        exactSeqCones S bfs m (bfs.equiv i) c from this.trans hsub_prev
    classical
    by_cases hch : S.hT.children S.r (bfs.equiv j) = ∅
    · rw [exactStepCones_of_children_empty G bfs j hch]
    · have hne_s : bfs.equiv i ≠ bfs.equiv j := fun h ↦ by
        have hij := bfs.equiv.injective h
        have hv : i.val = m := congrArg Fin.val hij; omega
      by_cases hchild : S.hT.IsChild S.r (bfs.equiv j) (bfs.equiv i)
      · have hcw : c ≠ bfs.equiv j := fun hcj ↦ by
          have h1 := hc.vertexLength_eq; have h2 := hchild.vertexLength_eq
          rw [hcj] at h1; omega
        rw [exactStepCones_child_other G bfs j hch _ hchild hc.adj hcw]
        exact sdiff_subset
      · by_cases hprev : bfs.equiv i ∈ bfsSubtreeVerts bfs j.val
        · have hnot_par : c ≠ S.hT.treeParent (bfs.equiv j) (bfs.equiv i) := by
            intro hcp
            have hjc : S.hT.IsChild (bfs.equiv j) c (bfs.equiv i) :=
              hcp ▸ S.hT.isChild_treeParent hne_s
            have hmem_c : c ∈ bfsSubtreeVerts bfs j.val :=
              mem_uniquePath_bfsSubtreeVerts bfs (s_mem_bfsSubtreeVerts bfs j) hprev
                hjc.isAncestor
            exact child_notMem_bfsSubtreeVerts bfs (le_of_lt hm_lt) hc hmem_c
          rw [exactStepCones_prev_other G bfs j hch _ hprev hne_s hc.adj hnot_par]
          exact sdiff_subset
        · have hnot_succ : bfs.equiv i ∉ bfsSubtreeVerts bfs (j.val + 1) := by
            rw [bfsSubtreeVerts_succ]; rintro (h | h)
            · exact hprev h
            · exact hchild (S.hT.mem_children_iff.mp h)
          rw [exactStepCones_of_notMem_succ G bfs j _ hnot_succ c]

/-! ### 4. Exactness Invariant and Final Exact Pre-Tree Decomposition -/

private theorem root_sector_cone_subset {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {c₀ : S.I} (hc₀ : S.hT.IsChild S.r S.r c₀) :
    (∀ {e : Sym2 V} {X : Set V}, e ∈ S.γ S.r c₀ →
      edgeComponent (loopClosure G) X e ⊆ S.γ S.r c₀) ∧
    (∀ u : S.I, S.hT.IsAncestor S.r c₀ u → S.γ (S.hT.treeParent S.r u) u ⊆ S.γ S.r c₀) ∧
    (∀ t : S.I, S.hT.IsAncestor S.r c₀ t →
      E(loopClosure G) \ S.γ t (S.hT.treeParent S.r t) ⊆ S.γ S.r c₀) := by
  obtain ⟨e₀, _, hcomp₀⟩ := S.child_cone_is_component S.r c₀
    (not_isNonRootLeaf_root S.hT S.r) hc₀
  rw [S.preTD.bag_root] at hcomp₀
  have hcomp_closed : ∀ {e : Sym2 V} {X : Set V}, e ∈ S.γ S.r c₀ →
      edgeComponent (loopClosure G) X e ⊆ S.γ S.r c₀ := fun {e X} he ↦ by
    have heH : e ∈ E(loopClosure G) := S.preTD.cone_subset_edgeSet hc₀.adj he
    have hsub := edgeComponent_mono_of_subset (empty_subset X) heH
    have heq := edgeComponent_eq_of_mem (hcomp₀ ▸ he)
    rwa [heq, ← hcomp₀] at hsub
  have hanc_sub : ∀ d : ℕ, ∀ u : S.I, S.T.vertexLength S.r u = d →
      S.hT.IsAncestor S.r c₀ u → S.γ (S.hT.treeParent S.r u) u ⊆ S.γ S.r c₀ := by
    intro d; induction d with
    | zero =>
      intro u hu hanc
      have hur : u = S.r := S.hT.vertexLength_eq_zero_iff.mp hu
      subst hur; exact (hc₀.ne_root (S.hT.isAncestor_root_iff.mp hanc)).elim
    | succ d ih =>
      intro u hu hanc
      by_cases huc : u = c₀
      · subst huc; rw [S.hT.isAncestor_treeParent_of_isChild hc₀]
      · have hur : u ≠ S.r := fun h ↦ by simp [h] at hu
        have hcp : S.hT.IsAncestor S.r c₀ (S.hT.treeParent S.r u) :=
          ((S.hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hanc).resolve_left
            (Ne.symm huc)
        have hpu : S.hT.IsChild S.r (S.hT.treeParent S.r u) u := S.hT.isChild_treeParent hur
        have hpr : S.hT.treeParent S.r u ≠ S.r :=
          fun h ↦ hc₀.ne_root (S.hT.isAncestor_root_iff.mp (by rwa [h] at hcp))
        have hp_nl : ¬ IsNonRootLeaf S.hT S.r (S.hT.treeParent S.r u) :=
          fun hl ↦ hl.not_isChild hpu
        have hlen := S.hT.vertexLength_treeParent_add_one hur
        have hp_ih := ih (S.hT.treeParent S.r u) (by omega) hcp
        refine (subset_biUnion_of_mem (S.hT.mem_children_iff.mpr hpu)).trans ?_
        rw [S.internal_children_union (S.hT.treeParent S.r (S.hT.treeParent S.r u))
          (S.hT.treeParent S.r u) (S.hT.isChild_treeParent hpr) hp_nl]
        exact iUnion₂_subset fun e he ↦ hcomp_closed (hp_ih he)
  refine ⟨hcomp_closed, fun u ↦ hanc_sub (S.T.vertexLength S.r u) u rfl, fun t hanc ↦ ?_⟩
  by_cases hleaf : IsNonRootLeaf S.hT S.r t
  · have hex := isExactEdge_iff.mp (S.leaf_exact t hleaf)
    intro e ⟨heH, hnot⟩
    have heU : e ∈ S.γ (S.hT.treeParent S.r t) t ∪ S.γ t (S.hT.treeParent S.r t) := hex ▸ heH
    exact hanc_sub _ t rfl hanc (heU.resolve_right hnot)
  · have htr : t ≠ S.r := fun h ↦ hc₀.ne_root (S.hT.isAncestor_root_iff.mp (by rwa [h] at hanc))
    have hunion := (S.preTD.node_partition t).biUnion_eq_of_not_isNonRootLeaf hleaf
    rw [neighborSet_eq_insert_treeParent S.hT htr, biUnion_insert] at hunion
    intro e ⟨heH, hnot⟩
    rw [← hunion] at heH
    have he_ch := heH.resolve_left hnot
    rw [S.internal_children_union (S.hT.treeParent S.r t) t (S.hT.isChild_treeParent htr)
      hleaf] at he_ch
    rcases mem_iUnion₂.mp he_ch with ⟨e', he', he_comp⟩
    exact hcomp_closed (hanc_sub _ t rfl hanc he') he_comp

private theorem child_edge_partition_algebra {α : Type*} {E A B F Fc : Set α}
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hAB : Disjoint A B)
    (hFc_gap : Fc ⊆ E \ (B ∪ A)) (hFc_F : Fc ⊆ F) (hFE : F ⊆ E) :
    let Fstar := ((E \ (B ∪ A)) ∪ F) \ Fc
    let X := (A \ F) ∪ Fc
    let Y' := B ∪ Fstar
    Disjoint X Y' ∧ X ∪ Y' = E ∧ Y' = E \ X := by
  intro Fstar X Y'
  have hY'_eq : Y' = E \ X := by
    ext e; simp only [Y', Fstar, X, mem_union, mem_sdiff]
    constructor
    · rintro (heB | ⟨⟨heE, hnBA⟩ | heF, hnFc⟩)
      · refine ⟨hBE heB, fun hx ↦ ?_⟩
        rcases hx with ⟨heA, _⟩ | heFc
        · exact Set.disjoint_left.mp hAB heA heB
        · exact (hFc_gap heFc).2 (Or.inl heB)
      · exact ⟨heE, fun hx ↦ hx.elim (fun h ↦ hnBA (Or.inr h.1)) hnFc⟩
      · exact ⟨hFE heF, fun hx ↦ hx.elim (fun h ↦ h.2 heF) hnFc⟩
    · rintro ⟨heE, hnX⟩
      have hnFc : e ∉ Fc := fun h ↦ hnX (Or.inr h)
      by_cases heB : e ∈ B
      · exact Or.inl heB
      · refine Or.inr ⟨?_, hnFc⟩
        by_cases heF : e ∈ F
        · exact Or.inr heF
        · exact Or.inl ⟨heE, fun h ↦ h.elim heB fun heA ↦ hnX (Or.inl ⟨heA, heF⟩)⟩
  refine ⟨?_, ?_, hY'_eq⟩
  · rw [hY'_eq]; exact disjoint_sdiff_self_right
  · rw [hY'_eq]; exact Set.union_sdiff_cancel (union_subset (sdiff_subset.trans hAE)
      (hFc_F.trans hFE))

private theorem nodeConePartition_extend_at {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ γ' : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) {F : Set β} (hFE : F ⊆ E(H))
    (hu : γ' t u = γ t u ∪ F) (hne : ∀ w, T.Adj t w → w ≠ u → γ' t w = γ t w \ F) :
    IsNodeConePartition H hT r γ' t := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · rw [isNodeConePartition_of_isNonRootLeaf hleaf]
    have hu_eq : u = hT.treeParent r t := by
      have hm : u ∈ T.neighborSet t := hadj
      rwa [hleaf.neighborSet_eq_singleton, mem_singleton_iff] at hm
    subst hu_eq
    rw [hu]; exact union_subset (hp.cone_subset_edgeSet hadj) hFE
  · rw [isNodeConePartition_of_not_isNonRootLeaf hleaf]
    have hp' := (isNodeConePartition_of_not_isNonRootLeaf hleaf).mp hp
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ h₁₂ ↦ ?_, ?_⟩
    · by_cases hwu : w = u
      · subst hwu; rw [hu]; exact union_subset (hp'.1 w hw) hFE
      · rw [hne w hw hwu]; exact sdiff_subset.trans (hp'.1 w hw)
    · change Disjoint (γ' t w₁) (γ' t w₂)
      by_cases hw₁u : w₁ = u
      · subst hw₁u
        rw [hu, hne w₂ hw₂ (Ne.symm h₁₂), Set.disjoint_left]
        rintro e (he₁ | heF) ⟨he₂, hnF⟩
        · exact Set.disjoint_left.mp (hp'.2.1 hw₁ hw₂ h₁₂) he₁ he₂
        · exact hnF heF
      · by_cases hw₂u : w₂ = u
        · subst hw₂u
          rw [hne w₁ hw₁ hw₁u, hu, Set.disjoint_left]
          rintro e ⟨he₁, hnF⟩ (he₂ | heF)
          · exact Set.disjoint_left.mp (hp'.2.1 hw₁ hw₂ h₁₂) he₁ he₂
          · exact hnF heF
        · rw [hne w₁ hw₁ hw₁u, hne w₂ hw₂ hw₂u]
          exact (hp'.2.1 hw₁ hw₂ h₁₂).mono sdiff_subset sdiff_subset
    · refine Subset.antisymm (iUnion₂_subset fun w hw ↦ ?_) fun e heE ↦ ?_
      · by_cases hwu : w = u
        · subst hwu; rw [hu]; exact union_subset (hp'.1 w hw) hFE
        · rw [hne w hw hwu]; exact sdiff_subset.trans (hp'.1 w hw)
      · by_cases heF : e ∈ F
        · exact mem_biUnion hadj (hu.symm ▸ Or.inr heF)
        · rw [← hp'.2.2] at heE
          rcases mem_iUnion₂.mp heE with ⟨w, hw, hew⟩
          by_cases hwu : w = u
          · subst hwu; exact mem_biUnion hw (hu.symm ▸ Or.inl hew)
          · exact mem_biUnion hw ((hne w hw hwu).symm ▸ ⟨hew, heF⟩)

private theorem nodeConePartition_candConesAt {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r s : I} {γ γ' : I → I → Set (Sym2 V)}
    (hp : IsNodeConePartition (loopClosure G) hT r γ s)
    (hch_ne : hT.children r s ≠ ∅) {F_fam : I → Set (Sym2 V)}
    (hvalid : IsStepChoice G hT r γ s F_fam)
    (hγ' : ∀ u, T.Adj s u → γ' s u = candConesAt hT r s γ F_fam u) :
    IsNodeConePartition (loopClosure G) hT r γ' s := by
  have hnl : ¬ IsNonRootLeaf hT r s := fun hl ↦ hch_ne (isNonRootLeaf_iff.mp hl).2
  rw [isNodeConePartition_of_not_isNonRootLeaf hnl]
  have hp' := (isNodeConePartition_of_not_isNonRootLeaf hnl).mp hp
  refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ h₁₂ ↦ ?_, ?_⟩
  · rw [hγ' u hu]
    by_cases hcu : hT.IsChild r s u
    · rw [candConesAt_of_isChild hcu]
      exact union_subset (sdiff_subset.trans (hp'.1 u hu)) ((hvalid.2.1 u hcu).trans sdiff_subset)
    · rw [candConesAt_of_not_isChild hcu]; exact sdiff_subset.trans (hp'.1 u hu)
  · change Disjoint (γ' s u₁) (γ' s u₂)
    rw [hγ' u₁ hu₁, hγ' u₂ hu₂]
    by_cases hc₁ : hT.IsChild r s u₁ <;> by_cases hc₂ : hT.IsChild r s u₂
    · rw [candConesAt_of_isChild hc₁, candConesAt_of_isChild hc₂, Set.disjoint_left]
      rintro e (⟨he₁, hnF⟩ | heF₁) (⟨he₂, hnF'⟩ | heF₂)
      · exact Set.disjoint_left.mp (hp'.2.1 hu₁ hu₂ h₁₂) he₁ he₂
      · exact hnF (subset_stepUnion_of_isChild hc₂ F_fam heF₂)
      · exact hnF' (subset_stepUnion_of_isChild hc₁ F_fam heF₁)
      · exact Set.disjoint_left.mp (hvalid.2.2 (hT.mem_children_iff.mpr hc₁)
          (hT.mem_children_iff.mpr hc₂) h₁₂) heF₁ heF₂
    · rw [candConesAt_of_isChild hc₁, candConesAt_of_not_isChild hc₂, Set.disjoint_left]
      rintro e (⟨he₁, _⟩ | heF₁) ⟨he₂, hnF⟩
      · exact Set.disjoint_left.mp (hp'.2.1 hu₁ hu₂ h₁₂) he₁ he₂
      · exact hnF (subset_stepUnion_of_isChild hc₁ F_fam heF₁)
    · rw [candConesAt_of_not_isChild hc₁, candConesAt_of_isChild hc₂, Set.disjoint_left]
      rintro e ⟨he₁, hnF⟩ (⟨he₂, _⟩ | heF₂)
      · exact Set.disjoint_left.mp (hp'.2.1 hu₁ hu₂ h₁₂) he₁ he₂
      · exact hnF (subset_stepUnion_of_isChild hc₂ F_fam heF₂)
    · rw [candConesAt_of_not_isChild hc₁, candConesAt_of_not_isChild hc₂]
      exact (hp'.2.1 hu₁ hu₂ h₁₂).mono sdiff_subset sdiff_subset
  · refine Subset.antisymm (iUnion₂_subset fun u hu ↦ ?_) fun e heE ↦ ?_
    · rw [hγ' u hu]
      by_cases hcu : hT.IsChild r s u
      · rw [candConesAt_of_isChild hcu]
        exact union_subset (sdiff_subset.trans (hp'.1 u hu))
          ((hvalid.2.1 u hcu).trans sdiff_subset)
      · rw [candConesAt_of_not_isChild hcu]; exact sdiff_subset.trans (hp'.1 u hu)
    · by_cases heF : e ∈ stepUnion hT r s F_fam
      · rcases mem_iUnion₂.mp heF with ⟨c, hc, heFc⟩
        have hsc := hT.mem_children_iff.mp hc
        exact mem_biUnion hsc.adj
          ((hγ' c hsc.adj).symm ▸ (candConesAt_of_isChild hsc γ F_fam).symm ▸ Or.inr heFc)
      · rw [← hp'.2.2] at heE
        rcases mem_iUnion₂.mp heE with ⟨u, hu, heu⟩
        refine mem_biUnion hu ?_
        rw [hγ' u hu]
        by_cases hcu : hT.IsChild r s u
        · rw [candConesAt_of_isChild hcu]; exact Or.inl ⟨heu, heF⟩
        · rw [candConesAt_of_not_isChild hcu]; exact ⟨heu, heF⟩

private theorem exactSeq_step_invariant {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    ∀ m ≤ bfs.n,
      IsPreTreeDecomp (loopClosure G) S.hT S.r (exactSeqBags S bfs m) (exactSeqCones S bfs m) ∧
      (∀ u ∈ bfsSubtreeVerts bfs m, ∀ v ∈ bfsSubtreeVerts bfs m, S.T.Adj u v →
        IsExactEdge (loopClosure G) (exactSeqCones S bfs m) u v) ∧
      (∀ t ∈ bfsSubtreeVerts bfs m,
        exactSeqBags S bfs m t =
          nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) t) ∧
      (∀ c : S.I, S.hT.IsChild S.r S.r c →
        exactSeqCones S bfs m S.r c = S.γ S.r c ∧
          exactSeqCones S bfs m c S.r = S.γ c S.r) := by
  intro m; induction m with
  | zero =>
    intro _
    refine ⟨S.preTD, fun u hu v hv hadj ↦ ?_, fun t ht ↦ ?_, fun c _ ↦ ⟨rfl, rfl⟩⟩
    · rw [bfsSubtreeVerts_zero, mem_singleton_iff] at hu hv
      subst hu hv; exact (S.T.loopless.irrefl _ hadj).elim
    · rw [bfsSubtreeVerts_zero, mem_singleton_iff] at ht; subst ht
      exact S.preTD.bag_root.trans S.preTD.nodePartBoundary_root_eq_empty.symm
  | succ m ih =>
    intro hm_le
    have hm_lt : m < bfs.n := Nat.lt_of_succ_le hm_le
    let i : Fin bfs.n := ⟨m, hm_lt⟩
    obtain ⟨hPre, hex_prev, hbag_prev, hroot_prev⟩ := ih (le_of_lt hm_lt)
    by_cases hch_emp : S.hT.children S.r (bfs.equiv i) = ∅
    · have hγ_id : exactSeqCones S bfs (i.val + 1) = exactSeqCones S bfs m := by
        rw [exactSeqCones_succ S bfs i, exactStepCones_of_children_empty G bfs i hch_emp]
      have hβ_id : exactSeqBags S bfs (i.val + 1) = exactSeqBags S bfs m := by
        rw [exactSeqBags_succ S bfs i, exactStepBags_of_children_empty G bfs i hch_emp]
      have hV_eq : bfsSubtreeVerts bfs (i.val + 1) = bfsSubtreeVerts bfs i.val := by
        rw [bfsSubtreeVerts_succ, hch_emp, union_empty]
      change IsPreTreeDecomp (loopClosure G) S.hT S.r
          (exactSeqBags S bfs (i.val + 1)) (exactSeqCones S bfs (i.val + 1)) ∧ _
      rw [hγ_id, hβ_id, hV_eq]
      exact ⟨hPre, hex_prev, hbag_prev, hroot_prev⟩
    · classical
      let F_fam := optStepChoice G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i)
      have hvalid : IsStepChoice G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i) F_fam :=
        optStepChoice_valid G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i)
      let F := stepUnion S.hT S.r (bfs.equiv i) F_fam
      have hFE : F ⊆ E(loopClosure G) := hvalid.stepUnion_subset_edgeSet
      have hγ₁_s : ∀ u, S.T.Adj (bfs.equiv i) u →
          exactSeqCones S bfs (i.val + 1) (bfs.equiv i) u =
            candConesAt S.hT S.r (bfs.equiv i) (exactSeqCones S bfs m) F_fam u :=
        fun u hadj ↦ by
          rw [exactSeqCones_succ S bfs i]; exact exactStepCones_s G bfs i hch_emp _ hadj
      have hγ₁_child_par : ∀ c, S.hT.IsChild S.r (bfs.equiv i) c →
          exactSeqCones S bfs (i.val + 1) c (bfs.equiv i) =
            exactSeqCones S bfs m c (bfs.equiv i) ∪
              stepComplement G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i) F_fam c :=
        fun c hsc ↦ by
          rw [exactSeqCones_succ S bfs i]; exact exactStepCones_child_par G bfs i hch_emp _ hsc
      have hγ₁_child_other : ∀ c, S.hT.IsChild S.r (bfs.equiv i) c →
          ∀ w, S.T.Adj c w → w ≠ bfs.equiv i →
          exactSeqCones S bfs (i.val + 1) c w =
            exactSeqCones S bfs m c w \
              stepComplement G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i) F_fam c :=
        fun c hsc w hadj hws ↦ by
          rw [exactSeqCones_succ S bfs i]
          exact exactStepCones_child_other G bfs i hch_emp _ hsc hadj hws
      have hγ₁_prev_par : ∀ u ∈ bfsSubtreeVerts bfs i.val, u ≠ bfs.equiv i →
          exactSeqCones S bfs (i.val + 1) u (S.hT.treeParent (bfs.equiv i) u) =
            exactSeqCones S bfs m u (S.hT.treeParent (bfs.equiv i) u) ∪ F :=
        fun u hu hus ↦ by
          rw [exactSeqCones_succ S bfs i]; exact exactStepCones_prev_par G bfs i hch_emp _ hu hus
      have hγ₁_prev_other : ∀ u ∈ bfsSubtreeVerts bfs i.val, u ≠ bfs.equiv i →
          ∀ w, S.T.Adj u w → w ≠ S.hT.treeParent (bfs.equiv i) u →
          exactSeqCones S bfs (i.val + 1) u w = exactSeqCones S bfs m u w \ F :=
        fun u hu hus w hadj hw ↦ by
          rw [exactSeqCones_succ S bfs i]
          exact exactStepCones_prev_other G bfs i hch_emp _ hu hus hadj hw
      have hγ₁_outside : ∀ {u : S.I}, u ∉ bfsSubtreeVerts bfs (i.val + 1) → ∀ v : S.I,
          exactSeqCones S bfs (i.val + 1) u v = exactSeqCones S bfs m u v :=
        fun {u} hu v ↦ by
          rw [exactSeqCones_succ S bfs i]; exact exactStepCones_of_notMem_succ G bfs i _ hu v
      have hFstar_sub : ∀ c, S.hT.IsChild S.r (bfs.equiv i) c →
          stepComplement G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i) F_fam c ⊆
            E(loopClosure G) :=
        fun _ _ ↦ sdiff_subset.trans (union_subset sdiff_subset hFE)
      have hpart₁ : ∀ t : S.I,
          IsNodeConePartition (loopClosure G) S.hT S.r (exactSeqCones S bfs (i.val + 1)) t := by
        intro t
        by_cases hts : t = bfs.equiv i
        · subst hts
          exact nodeConePartition_candConesAt (hPre.node_partition (bfs.equiv i)) hch_emp hvalid
            hγ₁_s
        · by_cases hsc : S.hT.IsChild S.r (bfs.equiv i) t
          · exact nodeConePartition_extend_at (hPre.node_partition t) hsc.adj.symm
              (hFstar_sub t hsc) (hγ₁_child_par t hsc) (hγ₁_child_other t hsc)
          · by_cases ht_prev : t ∈ bfsSubtreeVerts bfs i.val
            · exact nodeConePartition_extend_at (hPre.node_partition t)
                (S.hT.adj_treeParent hts).symm hFE (hγ₁_prev_par t ht_prev hts)
                (hγ₁_prev_other t ht_prev hts)
            · have ht_not_curr : t ∉ bfsSubtreeVerts bfs (i.val + 1) := by
                rw [bfsSubtreeVerts_succ]; rintro (h | h)
                · exact ht_prev h
                · exact hsc (S.hT.mem_children_iff.mp h)
              have htr : t ≠ S.r := fun htr_eq ↦
                ht_prev (by rw [htr_eq]; exact root_mem_bfsSubtreeVerts bfs i.val)
              exact nodeConePartition_extend_at (F := ∅) (hPre.node_partition t)
                (S.hT.adj_treeParent htr).symm (empty_subset _)
                (by rw [hγ₁_outside ht_not_curr, union_empty])
                (fun w _ _ ↦ by rw [hγ₁_outside ht_not_curr, sdiff_empty])
      have hroot₁ : ∀ c : S.I, S.hT.IsChild S.r S.r c →
          exactSeqCones S bfs (i.val + 1) S.r c = S.γ S.r c ∧
            exactSeqCones S bfs (i.val + 1) c S.r = S.γ c S.r := by
        by_cases hsr : bfs.equiv i = S.r
        · intro c hc
          have hsc : S.hT.IsChild S.r (bfs.equiv i) c := by rwa [hsr]
          have hF_emp : F = ∅ := by
            refine Set.eq_empty_of_subset (iUnion₂_subset fun c' hc' ↦ ?_) rfl
            have hsc' : S.hT.IsChild S.r (bfs.equiv i) c' := S.hT.mem_children_iff.mp hc'
            have hrc' : S.hT.IsChild S.r S.r c' := by rwa [hsr] at hsc'
            have hex' : exactSeqCones S bfs m c' (bfs.equiv i) ∪
                exactSeqCones S bfs m (bfs.equiv i) c' = E(loopClosure G) := by
              rw [hsr, (hroot_prev c' hrc').1, (hroot_prev c' hrc').2, union_comm]
              exact isExactEdge_iff.mp (S.root_edges_exact hrc')
            exact (hvalid.2.1 c' hsc').trans (by rw [hex', Set.sdiff_self])
          have hFc_emp : F_fam c = ∅ :=
            Set.eq_empty_of_subset (subset_stepUnion_of_isChild hsc F_fam) hF_emp
          have hFstar_emp :
              stepComplement G S.hT S.r (exactSeqCones S bfs m) (bfs.equiv i) F_fam c = ∅ := by
            rw [stepComplement_def, hFc_emp]
            have hex_c : exactSeqCones S bfs m c (bfs.equiv i) ∪
                exactSeqCones S bfs m (bfs.equiv i) c = E(loopClosure G) := by
              rw [hsr, (hroot_prev c hc).1, (hroot_prev c hc).2, union_comm]
              exact isExactEdge_iff.mp (S.root_edges_exact hc)
            rw [hex_c, Set.sdiff_self]
            simp [show stepUnion S.hT S.r (bfs.equiv i) F_fam = ∅ from hF_emp]
          refine ⟨?_, ?_⟩
          · have h1 := hγ₁_s c hsc.adj
            rw [candConesAt_of_isChild hsc] at h1
            change exactSeqCones S bfs (i.val + 1) (bfs.equiv i) c =
              (exactSeqCones S bfs m (bfs.equiv i) c \ F) ∪ F_fam c at h1
            rw [hF_emp, hFc_emp, sdiff_empty, union_empty, hsr] at h1
            exact h1.trans (hroot_prev c hc).1
          · have h2 := hγ₁_child_par c hsc
            rw [hFstar_emp, union_empty, hsr] at h2
            exact h2.trans (hroot_prev c hc).2
        · obtain ⟨c₀, ⟨hrc₀, hsc₀⟩, _⟩ := S.hT.mem_sector_ne_iff_existsUnique_child.mp
            ⟨S.hT.isAncestor_root S.r (bfs.equiv i), hsr⟩
          have hF_sub_c₀ : F ⊆ S.γ S.r c₀ := by
            refine iUnion₂_subset fun c hc ↦ ?_
            have hsc := S.hT.mem_children_iff.mp hc
            have hγ₀_cs : exactSeqCones S bfs m c (bfs.equiv i) = S.γ c (bfs.equiv i) :=
              (exactSeqCones_subset_initial_of_lt S bfs hsc le_rfl).2
            have hc_anc : S.hT.IsAncestor S.r c₀ c :=
              S.hT.isAncestor_trans hsc₀ hsc.isAncestor
            have hs_par : bfs.equiv i = S.hT.treeParent S.r c :=
              (S.hT.isAncestor_treeParent_of_isChild hsc).symm
            intro e he
            have hgap := hvalid.2.1 c hsc he
            exact (root_sector_cone_subset S hrc₀).2.2 c hc_anc
              ⟨hgap.1, fun hcs ↦ hgap.2 (Or.inl (by rwa [← hs_par, ← hγ₀_cs] at hcs))⟩
          have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun hi0 ↦
            hsr ((show i = ⟨0, bfs.pos⟩ from Fin.ext hi0) ▸ bfs.zero_eq_root)
          have hr_prev : S.r ∈ bfsSubtreeVerts bfs i.val := root_mem_bfsSubtreeVerts bfs i.val
          have hr_par_s : S.hT.treeParent (bfs.equiv i) S.r = c₀ := by
            have hpath : S.hT.uniquePath S.r (bfs.equiv i) =
                (Walk.cons hrc₀.adj .nil).append (S.hT.uniquePath c₀ (bfs.equiv i)) := by
              have hrc_eq : S.hT.uniquePath S.r c₀ = Walk.cons hrc₀.adj .nil :=
                (S.hT.uniquePath_eq_of_isPath
                  (Walk.IsPath.cons Walk.IsPath.nil (by simp [hrc₀.ne]))).symm
              rw [← hrc_eq, S.hT.uniquePath_append_of_mem_support hsc₀]
            have hsc₀_par : S.hT.IsChild (bfs.equiv i) c₀ S.r := by
              refine ⟨hrc₀.adj.symm, ?_⟩
              rw [S.hT.isAncestor_def, ← S.hT.uniquePath_reverse S.r (bfs.equiv i),
                Walk.support_reverse, List.mem_reverse, hpath]
              exact (Walk.mem_support_append_iff _ _).mpr
                (Or.inl (Walk.end_mem_support _))
            exact S.hT.isAncestor_treeParent_of_isChild hsc₀_par
          intro c hc
          have hc_prev : c ∈ bfsSubtreeVerts bfs i.val :=
            Or.inr ⟨⟨0, bfs.pos⟩, hi_pos, by rwa [bfs.zero_eq_root]⟩
          have hdisj_c : Disjoint (exactSeqCones S bfs m S.r c) (exactSeqCones S bfs m c S.r) :=
            hPre.edge_disjoint S.r c hc.adj
          by_cases hcc₀ : c = c₀
          · subst hcc₀
            have h1 : exactSeqCones S bfs (i.val + 1) S.r c = S.γ S.r c := by
              have hp := hγ₁_prev_par S.r hr_prev (Ne.symm hsr)
              rw [hr_par_s, (hroot_prev c hc).1, union_eq_left.mpr hF_sub_c₀] at hp
              exact hp
            refine ⟨h1, ?_⟩
            have hF_disj : Disjoint (exactSeqCones S bfs m c S.r) F := by
              rw [← (hroot_prev c hc).1] at hF_sub_c₀
              exact hdisj_c.symm.mono_right hF_sub_c₀
            by_cases hcs : c = bfs.equiv i
            · have hs := hγ₁_s S.r (hcs ▸ hc.adj.symm)
              have hnc : ¬ S.hT.IsChild S.r (bfs.equiv i) S.r := fun h ↦ h.ne_root rfl
              rw [candConesAt_of_not_isChild hnc] at hs
              change exactSeqCones S bfs (i.val + 1) (bfs.equiv i) S.r =
                exactSeqCones S bfs m (bfs.equiv i) S.r \ F at hs
              rw [← hcs, sdiff_eq_left.mpr hF_disj] at hs
              exact hs.trans (hroot_prev c hc).2
            · have hnpar : S.r ≠ S.hT.treeParent (bfs.equiv i) c := by
                intro heq
                have h1' := (S.hT.isChild_treeParent hcs).vertexLength_eq
                have h2' : S.T.vertexLength (bfs.equiv i) S.r =
                    S.T.vertexLength (bfs.equiv i) c + 1 := by
                  have hrc_s : S.hT.IsChild (bfs.equiv i) c S.r :=
                    hr_par_s ▸ S.hT.isChild_treeParent (Ne.symm hsr)
                  exact hrc_s.vertexLength_eq
                rw [← heq] at h1'; omega
              have ho := hγ₁_prev_other c hc_prev hcs S.r hc.adj.symm hnpar
              rw [sdiff_eq_left.mpr hF_disj] at ho
              exact ho.trans (hroot_prev c hc).2
          · have hF_disj_rc : Disjoint (S.γ S.r c) F :=
              ((S.preTD.node_partition S.r).disjoint_of_adj_ne hc.adj hrc₀.adj hcc₀).mono_right
                hF_sub_c₀
            have hF_sub_cr : F ⊆ S.γ c S.r := by
              intro e he
              have heE : e ∈ E(loopClosure G) := hFE he
              have heU : e ∈ S.γ S.r c ∪ S.γ c S.r :=
                (isExactEdge_iff.mp (S.root_edges_exact hc)) ▸ heE
              exact heU.resolve_left (Set.disjoint_right.mp hF_disj_rc he)
            have hcs : c ≠ bfs.equiv i := fun h ↦ hcc₀ <| by
              by_contra hne
              exact Set.disjoint_left.mp
                (S.hT.disjoint_sector_of_isChild_ne hc hrc₀ hne)
                (h ▸ S.hT.isAncestor_refl S.r c) hsc₀
            have hc_par_s : S.hT.treeParent (bfs.equiv i) c = S.r := by
              have hc_not_supp : c ∉ (S.hT.uniquePath S.r (bfs.equiv i)).support := fun hc_mem ↦
                Set.disjoint_left.mp (S.hT.disjoint_sector_of_isChild_ne hc hrc₀ hcc₀)
                  hc_mem hsc₀
              let w : S.T.Walk (bfs.equiv i) c :=
                (S.hT.uniquePath S.r (bfs.equiv i)).reverse.append (Walk.cons hc.adj .nil)
              have hw_path : w.IsPath := by
                rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil,
                  List.tail_cons, Walk.support_reverse, List.nodup_append]
                refine ⟨List.nodup_reverse.mpr
                    (S.hT.uniquePath_isPath S.r (bfs.equiv i)).support_nodup,
                  List.nodup_singleton c, ?_⟩
                intro x hx y hy hxy
                subst hxy
                rw [List.mem_singleton] at hy
                subst hy
                exact hc_not_supp (List.mem_reverse.mp hx)
              have hw_eq : S.hT.uniquePath (bfs.equiv i) c = w :=
                (S.hT.uniquePath_eq_of_isPath hw_path).symm
              exact S.hT.isAncestor_treeParent_of_isChild ⟨hc.adj, by
                rw [S.hT.isAncestor_def, hw_eq]
                exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (by simp))⟩
            have h1 : exactSeqCones S bfs (i.val + 1) S.r c = S.γ S.r c := by
              have ho := hγ₁_prev_other S.r hr_prev (Ne.symm hsr) c hc.adj
                (by rw [hr_par_s]; exact hcc₀)
              rw [(hroot_prev c hc).1, sdiff_eq_left.mpr hF_disj_rc] at ho
              exact ho
            have h2 : exactSeqCones S bfs (i.val + 1) c S.r = S.γ c S.r := by
              have hp := hγ₁_prev_par c hc_prev hcs
              rw [hc_par_s, (hroot_prev c hc).2, union_eq_left.mpr hF_sub_cr] at hp
              exact hp
            exact ⟨h1, h2⟩
      have hroot_bd₁ :
          nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs (i.val + 1)) S.r = ∅ := by
        rw [nodePartBoundary_eq_biUnion, neighborSet_root_eq_children S.hT S.r]
        have hEq :
            (⋃ u ∈ S.hT.children S.r S.r,
              edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) S.r u)) =
            ⋃ u ∈ S.hT.children S.r S.r, edgeBoundary (loopClosure G) (S.γ S.r u) :=
          Set.iUnion₂_congr fun c hc ↦ by rw [(hroot₁ c (S.hT.mem_children_iff.mp hc)).1]
        rw [hEq, ← neighborSet_root_eq_children S.hT S.r, ← nodePartBoundary_eq_biUnion]
        exact S.preTD.nodePartBoundary_root_eq_empty
      have hβ₁_root : exactSeqBags S bfs (i.val + 1) S.r = ∅ := by
        rw [exactSeqBags_succ S bfs i,
          exactStepBags_of_mem_succ G bfs i hch_emp _ _ (root_mem_bfsSubtreeVerts bfs (i.val + 1))]
        exact hroot_bd₁
      have hedge_step : ∀ u v : S.I, S.T.Adj u v →
          Disjoint (exactSeqCones S bfs (i.val + 1) u v) (exactSeqCones S bfs (i.val + 1) v u) ∧
            (u ∈ bfsSubtreeVerts bfs (i.val + 1) → v ∈ bfsSubtreeVerts bfs (i.val + 1) →
              IsExactEdge (loopClosure G) (exactSeqCones S bfs (i.val + 1)) u v) := by
        have sym_aux : ∀ p c : S.I, S.hT.IsChild S.r p c →
            Disjoint (exactSeqCones S bfs (i.val + 1) p c) (exactSeqCones S bfs (i.val + 1) c p) ∧
              (p ∈ bfsSubtreeVerts bfs (i.val + 1) → c ∈ bfsSubtreeVerts bfs (i.val + 1) →
                IsExactEdge (loopClosure G) (exactSeqCones S bfs (i.val + 1)) p c) := by
          intro p c hpc
          by_cases hps : p = bfs.equiv i
          · subst hps
            have h1 := hγ₁_s c hpc.adj
            rw [candConesAt_of_isChild hpc] at h1
            have h2 := hγ₁_child_par c hpc
            have halg := child_edge_partition_algebra
              (hPre.cone_subset_edgeSet hpc.adj) (hPre.cone_subset_edgeSet hpc.adj.symm)
              (hPre.edge_disjoint _ c hpc.adj) (hvalid.2.1 c hpc)
              (subset_stepUnion_of_isChild hpc F_fam) hFE
            refine ⟨by rw [h1, h2]; exact halg.1,
              fun _ _ ↦ isExactEdge_iff.mpr (by rw [h1, h2]; exact halg.2.1)⟩
          · by_cases hsp : S.hT.IsChild S.r (bfs.equiv i) p
            · have hc_not : c ∉ bfsSubtreeVerts bfs (i.val + 1) := by
                rw [bfsSubtreeVerts_succ]; rintro (hc_prev | hc_ch)
                · exact child_notMem_bfsSubtreeVerts bfs le_rfl hsp
                    (bfsSubtreeVerts_downward_closed bfs hc_prev hpc.isAncestor)
                · exact hps (hpc.unique_parent (S.hT.mem_children_iff.mp hc_ch))
              have h1 := hγ₁_child_other p hsp c hpc.adj (fun hcs ↦ by
                have h1' := hsp.vertexLength_eq; have h2' := hpc.vertexLength_eq
                rw [hcs] at h2'; omega)
              have h2 := hγ₁_outside hc_not p
              rw [h1, h2]
              exact ⟨(hPre.edge_disjoint p c hpc.adj).mono_left sdiff_subset,
                fun _ hc_in ↦ (hc_not hc_in).elim⟩
            · by_cases hp_prev : p ∈ bfsSubtreeVerts bfs i.val
              · by_cases hc_prev : c ∈ bfsSubtreeVerts bfs i.val
                · have hex₀ : exactSeqCones S bfs m p c ∪ exactSeqCones S bfs m c p =
                      E(loopClosure G) :=
                    isExactEdge_iff.mp (hex_prev p hp_prev c hc_prev hpc.adj)
                  have hdisj₀ : Disjoint (exactSeqCones S bfs m p c)
                      (exactSeqCones S bfs m c p) := hPre.edge_disjoint p c hpc.adj
                  rcases (S.hT.adj_iff_isChild_or_isChild (o := bfs.equiv i)).mp hpc.adj with
                    hspc | hscp
                  · have hc_par : S.hT.treeParent (bfs.equiv i) c = p :=
                      S.hT.isAncestor_treeParent_of_isChild hspc
                    have hcs : c ≠ bfs.equiv i := hspc.ne_root
                    have hp_npar : c ≠ S.hT.treeParent (bfs.equiv i) p :=
                      fun h ↦ treeParent_notMem_children S.hT hps
                        (h ▸ S.hT.mem_children_iff.mpr hspc)
                    have h1 := hγ₁_prev_other p hp_prev hps c hpc.adj hp_npar
                    have h2 := hγ₁_prev_par c hc_prev hcs
                    rw [hc_par] at h2
                    refine ⟨?_, fun _ _ ↦ isExactEdge_iff.mpr ?_⟩
                    · rw [h1, h2, Set.disjoint_left]
                      rintro e ⟨hep, hnF⟩ (hec | heF)
                      · exact Set.disjoint_left.mp hdisj₀ hep hec
                      · exact hnF heF
                    · rw [h1, h2]
                      refine Subset.antisymm (union_subset (sdiff_subset.trans
                        (hPre.cone_subset_edgeSet hpc.adj))
                        (union_subset (hPre.cone_subset_edgeSet hpc.adj.symm) hFE)) fun e heE ↦ ?_
                      by_cases heF : e ∈ F
                      · exact Or.inr (Or.inr heF)
                      · rcases (hex₀ ▸ heE :
                            e ∈ exactSeqCones S bfs m p c ∪ exactSeqCones S bfs m c p) with
                          hep | hec
                        · exact Or.inl ⟨hep, heF⟩
                        · exact Or.inr (Or.inl hec)
                  · have hp_par : S.hT.treeParent (bfs.equiv i) p = c :=
                      S.hT.isAncestor_treeParent_of_isChild hscp
                    have h1 := hγ₁_prev_par p hp_prev hps
                    rw [hp_par] at h1
                    have h2 : exactSeqCones S bfs (i.val + 1) c p =
                        exactSeqCones S bfs m c p \ F := by
                      by_cases hcs : c = bfs.equiv i
                      · subst hcs
                        have hs := hγ₁_s p hpc.adj.symm
                        have hnc : ¬ S.hT.IsChild S.r (bfs.equiv i) p := fun hcp ↦ by
                          have h1' := hpc.vertexLength_eq; have h2' := hcp.vertexLength_eq; omega
                        rwa [candConesAt_of_not_isChild hnc] at hs
                      · exact hγ₁_prev_other c hc_prev hcs p hpc.adj.symm
                          (fun hpeq ↦ treeParent_notMem_children S.hT hcs
                            (hpeq ▸ S.hT.mem_children_iff.mpr hscp))
                    refine ⟨?_, fun _ _ ↦ isExactEdge_iff.mpr ?_⟩
                    · rw [h1, h2, Set.disjoint_left]
                      rintro e (hep | heF) ⟨hec, hnF⟩
                      · exact Set.disjoint_left.mp hdisj₀ hep hec
                      · exact hnF heF
                    · rw [h1, h2]
                      refine Subset.antisymm (union_subset
                        (union_subset (hPre.cone_subset_edgeSet hpc.adj) hFE)
                        (sdiff_subset.trans (hPre.cone_subset_edgeSet hpc.adj.symm))) fun e heE ↦ ?_
                      by_cases heF : e ∈ F
                      · exact Or.inl (Or.inr heF)
                      · rcases (hex₀ ▸ heE :
                            e ∈ exactSeqCones S bfs m p c ∪ exactSeqCones S bfs m c p) with
                          hep | hec
                        · exact Or.inl (Or.inl hep)
                        · exact Or.inr ⟨hec, heF⟩
                · have hc_not_curr : c ∉ bfsSubtreeVerts bfs (i.val + 1) := by
                    rw [bfsSubtreeVerts_succ]; rintro (h | h)
                    · exact hc_prev h
                    · exact hps (hpc.unique_parent (S.hT.mem_children_iff.mp h))
                  have hne_par : c ≠ S.hT.treeParent (bfs.equiv i) p := by
                    intro hcp
                    have hscp : S.hT.IsChild (bfs.equiv i) c p :=
                      hcp ▸ S.hT.isChild_treeParent hps
                    exact hc_prev (mem_uniquePath_bfsSubtreeVerts bfs
                      (s_mem_bfsSubtreeVerts bfs i) hp_prev hscp.isAncestor)
                  rw [hγ₁_prev_other p hp_prev hps c hpc.adj hne_par, hγ₁_outside hc_not_curr p]
                  exact ⟨(hPre.edge_disjoint p c hpc.adj).mono_left sdiff_subset,
                    fun _ hc_in ↦ (hc_not_curr hc_in).elim⟩
              · have hp_not_curr : p ∉ bfsSubtreeVerts bfs (i.val + 1) := by
                  rw [bfsSubtreeVerts_succ]; rintro (h | h)
                  · exact hp_prev h
                  · exact hsp (S.hT.mem_children_iff.mp h)
                have hc_not_curr : c ∉ bfsSubtreeVerts bfs (i.val + 1) :=
                  fun hc_in ↦ hp_not_curr
                    (bfsSubtreeVerts_downward_closed bfs hc_in hpc.isAncestor)
                rw [hγ₁_outside hp_not_curr c, hγ₁_outside hc_not_curr p]
                exact ⟨hPre.edge_disjoint p c hpc.adj, fun hp_in _ ↦ (hp_not_curr hp_in).elim⟩
        intro u v hadj
        rcases (S.hT.adj_iff_isChild_or_isChild (o := S.r)).mp hadj with huv | hvu
        · exact sym_aux u v huv
        · obtain ⟨hd, hex⟩ := sym_aux v u hvu
          exact ⟨hd.symm, fun hu hv ↦ (hex hv hu).symm⟩
      have hleaf₁ : ∀ ℓ : S.I, IsNonRootLeaf S.hT S.r ℓ →
          (exactSeqCones S bfs (i.val + 1) (S.hT.treeParent S.r ℓ) ℓ).ncard ≤ 1 ∧
            (exactSeqCones S bfs (i.val + 1) (S.hT.treeParent S.r ℓ) ℓ).Finite := by
        intro ℓ hℓ
        have hpℓ : S.hT.IsChild S.r (S.hT.treeParent S.r ℓ) ℓ :=
          S.hT.isChild_treeParent (isNonRootLeaf_iff.mp hℓ).1
        by_cases hps : S.hT.treeParent S.r ℓ = bfs.equiv i
        · have hpℓ_i : S.hT.IsChild S.r (bfs.equiv i) ℓ := hps ▸ hpℓ
          have hobs := exactSeqCones_subset_initial_of_lt S bfs hpℓ_i le_rfl
          have hex_init : S.γ (bfs.equiv i) ℓ ∪ S.γ ℓ (bfs.equiv i) = E(loopClosure G) := by
            rw [← hps]; exact isExactEdge_iff.mp (S.leaf_exact ℓ hℓ)
          have hFℓ_sub : F_fam ℓ ⊆ S.γ (bfs.equiv i) ℓ := by
            intro e he
            have hgap : e ∈ E(loopClosure G) \
                (exactSeqCones S bfs i.val ℓ (bfs.equiv i) ∪
                  exactSeqCones S bfs i.val (bfs.equiv i) ℓ) :=
              hvalid.2.1 ℓ hpℓ_i he
            rw [hobs.2] at hgap
            have heU : e ∈ S.γ (bfs.equiv i) ℓ ∪ S.γ ℓ (bfs.equiv i) := hex_init ▸ hgap.1
            exact heU.resolve_right fun hlp ↦ hgap.2 (Or.inl hlp)
          have hsub_init : exactSeqCones S bfs (i.val + 1) (S.hT.treeParent S.r ℓ) ℓ ⊆
              S.γ (S.hT.treeParent S.r ℓ) ℓ := by
            rw [hps, hγ₁_s ℓ hpℓ_i.adj, candConesAt_of_isChild hpℓ_i]
            exact union_subset (sdiff_subset.trans hobs.1) hFℓ_sub
          obtain ⟨hc_le, hfin⟩ := S.preTD.leaf_cone_le_one ℓ hℓ
          exact ⟨(ncard_le_ncard hsub_init hfin).trans hc_le, hfin.subset hsub_init⟩
        · have hsub₀ : exactSeqCones S bfs (i.val + 1) (S.hT.treeParent S.r ℓ) ℓ ⊆
              exactSeqCones S bfs m (S.hT.treeParent S.r ℓ) ℓ := by
            by_cases hsp : S.hT.IsChild S.r (bfs.equiv i) (S.hT.treeParent S.r ℓ)
            · rw [hγ₁_child_other _ hsp ℓ hpℓ.adj (fun hℓs ↦ hch_emp
                (hℓs ▸ (isNonRootLeaf_iff.mp hℓ).2))]
              exact sdiff_subset
            · by_cases hp_prev : S.hT.treeParent S.r ℓ ∈ bfsSubtreeVerts bfs i.val
              · have hℓ_npar : ℓ ≠ S.hT.treeParent (bfs.equiv i) (S.hT.treeParent S.r ℓ) := by
                  intro hℓ_eq
                  have hsℓp := S.hT.isChild_treeParent hps
                  rw [← hℓ_eq] at hsℓp
                  have hℓ_ne_s : ℓ ≠ bfs.equiv i :=
                    fun hℓs ↦ hch_emp (hℓs ▸ (isNonRootLeaf_iff.mp hℓ).2)
                  let q' := S.hT.treeParent (bfs.equiv i) ℓ
                  have hqℓ : S.hT.IsChild (bfs.equiv i) q' ℓ :=
                    S.hT.isChild_treeParent hℓ_ne_s
                  have hqp : q' ≠ S.hT.treeParent S.r ℓ := fun hqp ↦ by
                    have h1' := hsℓp.vertexLength_eq; have h2' := hqℓ.vertexLength_eq
                    rw [hqp] at h2'; omega
                  have hq_mem : q' ∈ S.T.neighborSet ℓ := hqℓ.adj.symm
                  rw [hℓ.neighborSet_eq_singleton, mem_singleton_iff] at hq_mem
                  exact hqp hq_mem
                rw [hγ₁_prev_other _ hp_prev hps ℓ hpℓ.adj hℓ_npar]; exact sdiff_subset
              · have hp_not_curr : S.hT.treeParent S.r ℓ ∉ bfsSubtreeVerts bfs (i.val + 1) := by
                  rw [bfsSubtreeVerts_succ]; rintro (h | h)
                  · exact hp_prev h
                  · exact hsp (S.hT.mem_children_iff.mp h)
                rw [hγ₁_outside hp_not_curr ℓ]
          obtain ⟨hc_le, hfin⟩ := hPre.leaf_cone_le_one ℓ hℓ
          exact ⟨(ncard_le_ncard hsub₀ hfin).trans hc_le, hfin.subset hsub₀⟩
      have hbag_step : ∀ t ∈ bfsSubtreeVerts bfs (i.val + 1),
          exactSeqBags S bfs (i.val + 1) t =
            nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs (i.val + 1)) t :=
        fun t ht ↦ by
          rw [exactSeqBags_succ S bfs i, exactStepBags_of_mem_succ G bfs i hch_emp _ _ ht]
      have hbd₁ : ∀ t : S.I,
          nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs (i.val + 1)) t ⊆
            exactSeqBags S bfs (i.val + 1) t := by
        intro t
        by_cases ht_curr : t ∈ bfsSubtreeVerts bfs (i.val + 1)
        · rw [hbag_step t ht_curr]
        · rw [exactSeqBags_succ S bfs i, exactStepBags_of_notMem_succ G bfs i _ _ ht_curr]
          have hbd_eq :
              nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs (i.val + 1)) t =
                nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) t := by
            rw [nodePartBoundary_eq_biUnion, nodePartBoundary_eq_biUnion]
            exact Set.iUnion₂_congr fun u _ ↦ by rw [hγ₁_outside ht_curr u]
          rw [hbd_eq]; exact hPre.boundary_subset t
      have hroot_comp₁ : ∀ C : (loopClosure G).ConnectedComponent,
          ∃ c : S.I, S.hT.IsChild S.r S.r c ∧ exactSeqCones S bfs (i.val + 1) S.r c = E(C.val) :=
        fun C ↦ by
          obtain ⟨c, hc, hγc⟩ := S.preTD.root_comp C; exact ⟨c, hc, (hroot₁ c hc).1.trans hγc⟩
      exact ⟨⟨hβ₁_root, hroot_comp₁, hleaf₁, hpart₁, hbd₁,
          fun u v hadj ↦ (hedge_step u v hadj).1⟩,
        fun u hu v hv hadj ↦ (hedge_step u v hadj).2 hu hv,
        hbag_step, hroot₁⟩

/-- At every BFS step $m \le n_T$, $(T, r, \beta_m, \gamma_m)$ is a pre-tree decomposition of
$G^\circ$. -/
theorem isPreTreeDecomp_exactSeq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    IsPreTreeDecomp (loopClosure G) S.hT S.r (exactSeqBags S bfs m) (exactSeqCones S bfs m) :=
  (exactSeq_step_invariant S bfs m hm).1

/-- At every BFS step $m \le n_T$, all edges in $E(T_m)$ are exact in $\gamma_m$. -/
theorem isExactEdge_exactSeq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {u v : S.I} (hu : u ∈ bfsSubtreeVerts bfs m) (hv : v ∈ bfsSubtreeVerts bfs m)
    (hadj : S.T.Adj u v) :
    IsExactEdge (loopClosure G) (exactSeqCones S bfs m) u v :=
  (exactSeq_step_invariant S bfs m hm).2.1 u hu v hv hadj

/-- At every BFS step $m \le n_T$ and every $t \in V(T_m)$, $\beta_m(t) = \delta(\pi^m_t)$. -/
theorem exactSeqBags_eq_nodePartBoundary {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {t : S.I} (ht : t ∈ bfsSubtreeVerts bfs m) :
    exactSeqBags S bfs m t =
      nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) t :=
  (exactSeq_step_invariant S bfs m hm).2.2.1 t ht

/-- Root-edge invariance: for every BFS step $m \le n_T$ and every child $c$ of $r$,
$\gamma_m(r, c) = \gamma(r, c)$ and $\gamma_m(c, r) = \gamma(c, r)$. -/
theorem exactSeqCones_root_eq {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {c : S.I} (hc : S.hT.IsChild S.r S.r c) :
    exactSeqCones S bfs m S.r c = S.γ S.r c ∧
      exactSeqCones S bfs m c S.r = S.γ c S.r :=
  (exactSeq_step_invariant S bfs m hm).2.2.2 c hc

/-- At step $n_T$, $(T, r, \beta_{n_T}, \gamma_{n_T})$ is an exact pre-tree decomposition of
$G^\circ$. -/
theorem isExactPreTreeDecomp_exactSeq_final {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    IsExactPreTreeDecomp (loopClosure G) S.hT S.r
      (exactSeqBags S bfs bfs.n) (exactSeqCones S bfs bfs.n) := by
  have hfull := bfsSubtreeVerts_full bfs
  refine isExactPreTreeDecomp_iff.mpr ⟨isPreTreeDecomp_exactSeq S bfs le_rfl,
    fun u v hadj ↦ isExactEdge_exactSeq S bfs le_rfl (hfull ▸ mem_univ u) (hfull ▸ mem_univ v)
      hadj,
    fun t ↦ exactSeqBags_eq_nodePartBoundary S bfs le_rfl (hfull ▸ mem_univ t)⟩

end SimpleGraph.PlacementCopRobber
