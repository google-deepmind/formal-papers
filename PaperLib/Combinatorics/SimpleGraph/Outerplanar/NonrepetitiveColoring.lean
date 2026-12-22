module

public import PaperLib.Combinatorics.SimpleGraph.NonrepetitiveColoring
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import PaperLib.Combinatorics.GraphMinor.Treewidth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Nonrepetitive 12-Coloring of Outerplanar Graphs (Kündgen–Pelsmajer Theorem)

This module proves Kündgen and Pelsmajer's theorem (2008) on arbitrary vertex types `V` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): every outerplanar simple
graph `G : SimpleGraph V` admits a nonrepetitive (square-free) `12`-coloring
(`SimpleGraph.IsOuterplanar.hasSquareFreeColoring_twelve`).

## Proof architecture (`sec:op_nonrep`)

1. **Level shadow graphs (`SimpleGraph.levelShadowGraph`)**: given a connected graph `G`, a root
   vertex `r : V`, and a distance level `k : ℕ`, `G.levelShadowGraph r k` is the simple graph on the
   layer `{v : V // G.dist r v = k}` joining distinct vertices `u ≠ w` whenever they are joined in
   `G` by a walk whose internal vertices all lie strictly deeper than `k` (`k < G.dist r x`). In
   particular, adjacent vertices in layer `k` (direct edges with zero internal vertices) remain
   adjacent in `G.levelShadowGraph r k`.
2. **Structure of shadow graphs on finite connected outerplanar graphs (`lem:op_nonrep_shadow`)**:
   when `[Fintype V]`, `G.Connected`, and `G.IsOuterplanar`:
   - Every connected component `C` of `G.induce {v | k < G.dist r v}` has neighbors to at most two
     vertices in layer `k` (three distinct neighbors together with the connected strict lower
     levels `{v | G.dist r v < k}` and `C` would yield a $K_{2,3}$-minor in `G`).
   - Contracting each upper component `C` onto a chosen neighbor in layer `k` (or arbitrary vertex
     in layer `k` if its shadow is empty) and contracting `{v | G.dist r v < k}` to the apex
     exhibits a minor `M` of `G` (hence outerplanar by `SimpleGraph.IsMinor.isOuterplanar`)
     containing `SimpleGraph.apexCone (G.levelShadowGraph r k)` as a spanning subgraph, so
     `SimpleGraph.apexCone (G.levelShadowGraph r k)` is outerplanar.
   - Excluding $K_{2,3}$ as a subgraph copy in `apexCone (G.levelShadowGraph r k)` bounds the
     degree of every vertex in `G.levelShadowGraph r k` by `2`, and excluding $K_4$ as a minor in
     `apexCone (G.levelShadowGraph r k)` yields
     `¬ IsMinor (completeGraph (Fin 3)) (G.levelShadowGraph r k)` via `IsMinor.apexCone`, hence
     `(G.levelShadowGraph r k).IsAcyclic` via
     `SimpleGraph.isAcyclic_iff_not_isMinor_completeGraph_fin3`.
3. **Kündgen–Pelsmajer `12`-coloring (`thm:op_nonrep_twelve`)**:
   - By `SimpleGraph.IsAcyclic.hasSquareFreeColoring_three_of_degree_le_two`, each shadow graph
     `G.levelShadowGraph r k` admits a square-free `3`-coloring `g k`. Pairing Kündgen–Pelsmajer's
     quaternary sequence `InfiniteWord.kpQuaternary (G.dist r v)` with `g (G.dist r v) ⟨v, rfl⟩`
     via `finProdFinEquiv : Fin 4 × Fin 3 ≃ Fin 12` yields a square-free `12`-coloring of any
     finite connected outerplanar graph.
   - Extracting the minimum distance level `k₀` along any hypothetical repeated-square subpath and
     invoking walk rigidity (`InfiniteWord.walk_eq_of_isSquareFreeOneSided_of_ne_add_two`) forces
     the level-`k₀` vertices of the subpath to form a nontrivial simple path in
     `G.levelShadowGraph r k₀` whose `g k₀`-word is a nonempty square, a contradiction.
   - Connected-component decomposition
     (`SimpleGraph.HasSquareFreeColoring.of_forall_connectedComponent`) and De Bruijn–Erdős
     compactness (`SimpleGraph.hasSquareFreeColoring_of_forall_finite_induce`) extend the
     `12`-coloring from finite connected outerplanar graphs to arbitrary outerplanar graphs
     (`SimpleGraph.IsOuterplanar.hasSquareFreeColoring_twelve`).

## Main declarations

* `SimpleGraph.levelShadowGraph`, `SimpleGraph.levelShadowGraph_def`,
  `SimpleGraph.levelShadowGraph_adj`.
* `SimpleGraph.IsOuterplanar.hasSquareFreeColoring_twelve_of_finite`,
  `SimpleGraph.IsOuterplanar.hasSquareFreeColoring_twelve`.

## Formalization notes

None.

## References

* Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree
  words*, arXiv:2209.08507 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section OuterplanarNonrepetitive

variable {V : Type*}

private lemma mem_tail_dropLast_reverse {α : Type*} {l : List α} {x : α}
    (hx : x ∈ l.reverse.tail.dropLast) : x ∈ l.tail.dropLast := by
  rw [List.mem_iff_getElem] at hx ⊢
  obtain ⟨m, hm_len, hm_eq⟩ := hx
  have hlen1 : l.reverse.tail.dropLast.length = l.length - 2 := by
    rw [List.length_dropLast, List.length_tail, List.length_reverse]
    omega
  have hlen2 : l.tail.dropLast.length = l.length - 2 := by
    rw [List.length_dropLast, List.length_tail]
    omega
  have hm_lt : m < l.length - 2 := hlen1 ▸ hm_len
  refine ⟨l.length - 3 - m, by omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  rw [List.getElem_dropLast, List.getElem_tail, List.getElem_reverse] at hm_eq
  rw [← hm_eq]
  congr 1
  omega

/-- Given `G : SimpleGraph V`, a root `r : V`, and a distance level `k : ℕ`, the **shadow
graph** `G.levelShadowGraph r k` has vertex set `{v : V // G.dist r v = k}` and joins distinct
vertices `u ≠ w` whenever `G` admits a walk from `u.1` to `w.1` whose internal vertices all
satisfy `k < G.dist r x`. Direct edges of `G` inside layer `k` have zero internal vertices and
therefore belong to `G.levelShadowGraph r k`. -/
def levelShadowGraph (G : SimpleGraph V) (r : V) (k : ℕ) :
    SimpleGraph {v : V // G.dist r v = k} where
  Adj u w := u ≠ w ∧ ∃ q : G.Walk u.val w.val,
    ∀ x ∈ q.support.tail.dropLast, k < G.dist r x
  symm := ⟨fun u w ⟨hne, q, hq⟩ ↦ by
    refine ⟨hne.symm, q.reverse, fun x hx ↦ hq x ?_⟩
    rw [Walk.support_reverse] at hx
    exact mem_tail_dropLast_reverse hx⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional expansion of `SimpleGraph.levelShadowGraph`. -/
theorem levelShadowGraph_def (G : SimpleGraph V) (r : V) (k : ℕ)
    (u w : {v : V // G.dist r v = k}) :
    (G.levelShadowGraph r k).Adj u w =
      (u ≠ w ∧ ∃ q : G.Walk u.val w.val, ∀ x ∈ q.support.tail.dropLast, k < G.dist r x) := by
  rfl

/-- Adjacency characterization for `SimpleGraph.levelShadowGraph`. -/
@[simp, grind =]
theorem levelShadowGraph_adj {G : SimpleGraph V} {r : V} {k : ℕ}
    {u w : {v : V // G.dist r v = k}} :
    (G.levelShadowGraph r k).Adj u w ↔
      u ≠ w ∧ ∃ q : G.Walk u.val w.val, ∀ x ∈ q.support.tail.dropLast, k < G.dist r x := by
  rfl

private lemma levelShadowGraph_adj_of_adj {G : SimpleGraph V} {r : V} {k : ℕ}
    {u w : {v : V // G.dist r v = k}} (hadj : G.Adj u.val w.val) :
    (G.levelShadowGraph r k).Adj u w := by
  refine ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), Walk.cons hadj Walk.nil, fun x hx ↦ ?_⟩
  simp at hx

private lemma connected_induce_dist_lt {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {k : ℕ} (hk : 1 ≤ k) :
    (G.induce {v : V | G.dist r v < k}).Connected := by
  rw [connected_iff]
  have hr_mem : r ∈ {v : V | G.dist r v < k} := by
    rw [Set.mem_ofPred_eq, dist_self]
    exact hk
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨r, hr_mem⟩⟩⟩
  have hreach_to_root : ∀ (x : V) (hx : x ∈ {v : V | G.dist r v < k}),
      (G.induce {v : V | G.dist r v < k}).Reachable ⟨r, hr_mem⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist r x
    have hmem : ∀ z ∈ p.support, z ∈ {v : V | G.dist r v < k} := by
      intro z hz
      obtain ⟨t, ht_eq, ht_le⟩ := (Walk.mem_support_iff_exists_getVert).mp hz
      have hdz : G.dist r z ≤ t := by
        have hle := dist_le (p.take t)
        rw [Walk.take_length, min_eq_left ht_le] at hle
        rwa [← ht_eq]
      rw [Set.mem_ofPred_eq]
      exact lt_of_le_of_lt (hdz.trans ht_le) (hp_len.symm ▸ hx)
    exact ⟨(p.induce {v : V | G.dist r v < k} hmem).copy rfl rfl⟩
  exact (hreach_to_root a ha).symm.trans (hreach_to_root b hb)

private lemma exists_adj_lt_of_dist_eq {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {k : ℕ} (hk : 1 ≤ k) {u : V} (hu : G.dist r u = k) :
    ∃ x : V, G.dist r x < k ∧ G.Adj x u := by
  obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist r u
  have hp_pos : 0 < p.length := by omega
  let x := p.getVert (p.length - 1)
  have hadj : G.Adj x u := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h
    exact h
  have hdx : G.dist r x < k := by
    have hle := dist_le (p.take (p.length - 1))
    rw [Walk.take_length, min_eq_left (by omega)] at hle
    exact lt_of_le_of_lt hle (by omega)
  exact ⟨x, hdx, hadj⟩

private lemma exists_component_of_shadow_walk_aux {G : SimpleGraph V} {r : V} {k : ℕ}
    {a b : V} (hne : a ≠ b) (q : G.Walk a b)
    (hq : ∀ x ∈ q.support.tail.dropLast, k < G.dist r x) :
    G.Adj a b ∨
      ∃ C : (G.induce {v : V | k < G.dist r v}).ConnectedComponent,
        (∃ z ∈ C.supp, G.Adj a z.val) ∧ (∃ z ∈ C.supp, G.Adj b z.val) := by
  rcases q with _ | ⟨hadj1, q1⟩
  · exact (hne rfl).elim
  · rcases q1 with _ | ⟨hadj2, q2⟩
    · exact Or.inl hadj1
    · right
      rename_i m m2
      let Ggt := G.induce {v : V | k < G.dist r v}
      have hsupp : (Walk.cons hadj1 (Walk.cons hadj2 q2)).support =
          a :: m :: (Walk.cons hadj2 q2).support.tail := rfl
      have hm_gt : k < G.dist r m := by
        apply hq m
        rw [hsupp, List.tail_cons]
        simp [List.dropLast_cons_of_ne_nil]
      let C : Ggt.ConnectedComponent := Ggt.connectedComponentMk ⟨m, hm_gt⟩
      have hdrop : ∀ {x₀ y₀ : V} (w' : G.Walk x₀ y₀) (hx : k < G.dist r x₀),
          (¬ w'.Nil) →
          (∀ z ∈ w'.support.dropLast, k < G.dist r z) →
          Ggt.Reachable ⟨m, hm_gt⟩ ⟨x₀, hx⟩ →
          ∃ z ∈ C.supp, G.Adj y₀ z.val := by
        intro x₀ y₀ w'
        induction w' with
        | nil => intro _ hne_w _ _; exact (hne_w Walk.Nil.nil).elim
        | @cons x y z hxy w'' ih =>
          intro hx _ hw' hr
          cases w'' with
          | nil => exact ⟨⟨x, hx⟩, ConnectedComponent.sound hr.symm, hxy.symm⟩
          | @cons _ y2 _ hy2 w3 =>
            have hy_gt : k < G.dist r y := by
              apply hw' y
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
              refine List.mem_cons_of_mem x ?_
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
              exact List.mem_cons_self
            have hreach_y : Ggt.Reachable ⟨m, hm_gt⟩ ⟨y, hy_gt⟩ :=
              hr.trans (show Ggt.Adj ⟨x, hx⟩ ⟨y, hy_gt⟩ from hxy).reachable
            have hw'' : ∀ z' ∈ (Walk.cons hy2 w3).support.dropLast, k < G.dist r z' := by
              intro z' hz'
              apply hw' z'
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (by simp)]
              exact List.mem_cons_of_mem x hz'
            exact ih hy_gt (by simp) hw'' hreach_y
      have hq1_prop : ∀ z ∈ (Walk.cons hadj2 q2).support.dropLast, k < G.dist r z := by
        intro z hz
        apply hq z
        rw [hsupp, List.tail_cons]
        exact hz
      refine ⟨C, ⟨⟨m, hm_gt⟩, rfl, hadj1⟩, ?_⟩
      exact hdrop (Walk.cons hadj2 q2) hm_gt (by simp) hq1_prop Reachable.rfl

private lemma exists_component_of_shadow_walk {G : SimpleGraph V} {r : V} {k : ℕ}
    {u w : {v : V // G.dist r v = k}} (hne : u ≠ w) (q : G.Walk u.val w.val)
    (hq : ∀ x ∈ q.support.tail.dropLast, k < G.dist r x) :
    G.Adj u.val w.val ∨
      ∃ C : (G.induce {v : V | k < G.dist r v}).ConnectedComponent,
        (∃ z ∈ C.supp, G.Adj u.val z.val) ∧ (∃ z ∈ C.supp, G.Adj w.val z.val) :=
  exists_component_of_shadow_walk_aux (Subtype.val_injective.ne hne) q hq

private lemma shadow_card_le_two_of_isOuterplanar {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hconn : G.Connected) (r : V) {k : ℕ} (hk : 1 ≤ k)
    (C : (G.induce {v : V | k < G.dist r v}).ConnectedComponent)
    {u₀ u₁ u₂ : {v : V // G.dist r v = k}}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (ha₀ : ∃ z ∈ C.supp, G.Adj u₀.val z.val)
    (ha₁ : ∃ z ∈ C.supp, G.Adj u₁.val z.val)
    (ha₂ : ∃ z ∈ C.supp, G.Adj u₂.val z.val) : False := by
  classical
  let A : Set V := {v : V | G.dist r v < k}
  let BC : Set V := Subtype.val '' C.supp
  let B : Fin 2 ⊕ Fin 3 → Set V
    | .inl 0 => A
    | .inl 1 => BC
    | .inr 0 => {u₀.val}
    | .inr 1 => {u₁.val}
    | .inr 2 => {u₂.val}
  have hB_conn_C : (G.induce BC).Connected := by
    let e : C.toSimpleGraph ≃g G.induce BC :=
      { toEquiv :=
          (Equiv.Set.imageOfInjOn Subtype.val C.supp Subtype.coe_injective.injOn).symm.symm
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          exact Iff.rfl }
    exact e.connected_iff.mp C.connected_toSimpleGraph
  have hB : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) G B := by
    refine (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro (a | b)
      · fin_cases a
        · exact ⟨r, by rw [Set.mem_ofPred_eq, dist_self]; exact hk⟩
        · obtain ⟨z, hz, _⟩ := ha₀
          exact ⟨z.val, z, hz, rfl⟩
      · fin_cases b
        · exact Set.singleton_nonempty u₀.val
        · exact Set.singleton_nonempty u₁.val
        · exact Set.singleton_nonempty u₂.val
    · rintro (a | b)
      · fin_cases a
        · exact connected_induce_dist_lt hconn r hk
        · exact hB_conn_C
      · fin_cases b <;> exact
          (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨_, Set.mem_singleton _⟩⟩⟩
    · have hdisj_AB : Disjoint A BC := by
        rw [Set.disjoint_left]
        rintro x hxA ⟨y, _, rfl⟩
        have hxA' : G.dist r y.val < k := hxA
        have hy_gt : k < G.dist r y.val := y.property
        omega
      have hdisj_Au : ∀ u : {v : V // G.dist r v = k}, Disjoint A {u.val} := fun u ↦
        Set.disjoint_singleton_right.mpr fun h ↦ by
          have hlt : G.dist r u.val < k := h
          have heq : G.dist r u.val = k := u.property
          omega
      have hdisj_BCu : ∀ u : {v : V // G.dist r v = k}, Disjoint BC {u.val} := fun u ↦
        Set.disjoint_singleton_right.mpr fun ⟨y, _, hy_eq⟩ ↦ by
          have hy_gt : k < G.dist r y.val := y.property
          rw [hy_eq, u.property] at hy_gt
          omega
      rintro (a₁ | b₁) (a₂ | b₂) hne
      · fin_cases a₁ <;> fin_cases a₂
        · exact (hne rfl).elim
        · exact hdisj_AB
        · exact hdisj_AB.symm
        · exact (hne rfl).elim
      · fin_cases a₁ <;> fin_cases b₂
        · exact hdisj_Au u₀
        · exact hdisj_Au u₁
        · exact hdisj_Au u₂
        · exact hdisj_BCu u₀
        · exact hdisj_BCu u₁
        · exact hdisj_BCu u₂
      · fin_cases b₁ <;> fin_cases a₂
        · exact (hdisj_Au u₀).symm
        · exact (hdisj_BCu u₀).symm
        · exact (hdisj_Au u₁).symm
        · exact (hdisj_BCu u₁).symm
        · exact (hdisj_Au u₂).symm
        · exact (hdisj_BCu u₂).symm
      · fin_cases b₁ <;> fin_cases b₂
        · exact (hne rfl).elim
        · exact Set.disjoint_singleton.mpr fun h ↦ h01 (Subtype.ext h)
        · exact Set.disjoint_singleton.mpr fun h ↦ h02 (Subtype.ext h)
        · exact Set.disjoint_singleton.mpr fun h ↦ h01 (Subtype.ext h.symm)
        · exact (hne rfl).elim
        · exact Set.disjoint_singleton.mpr fun h ↦ h12 (Subtype.ext h)
        · exact Set.disjoint_singleton.mpr fun h ↦ h02 (Subtype.ext h.symm)
        · exact Set.disjoint_singleton.mpr fun h ↦ h12 (Subtype.ext h.symm)
        · exact (hne rfl).elim
    · have hadj_A : ∀ u : {v : V // G.dist r v = k}, ∃ x ∈ A, ∃ y ∈ ({u.val} : Set V), G.Adj x y :=
        fun u ↦
          let ⟨x, hdx, hadj⟩ := exists_adj_lt_of_dist_eq hconn r hk u.property
          ⟨x, hdx, u.val, rfl, hadj⟩
      have hadj_BC : ∀ u : {v : V // G.dist r v = k},
          (∃ z ∈ C.supp, G.Adj u.val z.val) → ∃ x ∈ BC, ∃ y ∈ ({u.val} : Set V), G.Adj x y :=
        fun u ⟨z, hz, hadj⟩ ↦ ⟨z.val, ⟨z, hz, rfl⟩, u.val, rfl, hadj.symm⟩
      rintro (a | b) (a' | b') huv
      · simp [completeBipartiteGraph] at huv
      · fin_cases a <;> fin_cases b'
        · exact hadj_A u₀
        · exact hadj_A u₁
        · exact hadj_A u₂
        · exact hadj_BC u₀ ha₀
        · exact hadj_BC u₁ ha₁
        · exact hadj_BC u₂ ha₂
      · fin_cases b <;> fin_cases a'
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_A u₀; exact ⟨y, hy, x, hx, h.symm⟩
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_BC u₀ ha₀; exact ⟨y, hy, x, hx, h.symm⟩
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_A u₁; exact ⟨y, hy, x, hx, h.symm⟩
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_BC u₁ ha₁; exact ⟨y, hy, x, hx, h.symm⟩
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_A u₂; exact ⟨y, hy, x, hx, h.symm⟩
        · obtain ⟨x, hx, y, hy, h⟩ := hadj_BC u₂ ha₂; exact ⟨y, hy, x, hx, h.symm⟩
      · simp [completeBipartiteGraph] at huv
  exact hG.not_isMinor_completeBipartiteGraph_fin2_fin3 ⟨B, hB⟩

private lemma isOuterplanar_apexCone_levelShadowGraph {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hconn : G.Connected) (r : V) (k : ℕ) :
    (apexCone (G.levelShadowGraph r k)).IsOuterplanar := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Subsingleton {v : V // G.dist r v = 0} := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
      rw [dist_comm] at ha
      rw [dist_comm] at hb
      exact ((hconn.dist_eq_zero_iff).mp ha).trans ((hconn.dist_eq_zero_iff).mp hb).symm
    have hK2 : IsMinor (apexCone (G.levelShadowGraph r 0)) (completeGraph (Fin 2)) := by
      let f : Option {v : V // G.dist r v = 0} → Fin 2
        | none => 0
        | some _ => 1
      refine IsMinor.of_injective_of_adj (f := f) ?_ ?_
      · rintro (_ | a) (_ | b) h
        · rfl
        · simp [f] at h
        · simp [f] at h
        · exact congrArg some (Subsingleton.elim a b)
      · rintro (_ | a) (_ | b) hab
        · exact (hab : False).elim
        · simp [f]
        · simp [f]
        · exact ((G.levelShadowGraph r 0).ne_of_adj hab (Subsingleton.elim a b)).elim
    have hk2_outer : (completeGraph (Fin 2)).IsOuterplanar :=
      isOuterplanar_of_card_le_three _ (by decide)
    exact hk2_outer.of_isMinor hK2
  · by_cases hlayer_ne : Nonempty {v : V // G.dist r v = k}
    · let Ggt := G.induce {v : V | k < G.dist r v}
      let HasAdj (C : Ggt.ConnectedComponent) (u : {v : V // G.dist r v = k}) : Prop :=
        ∃ z ∈ C.supp, G.Adj u.val z.val
      let chosen : Ggt.ConnectedComponent → Option {v : V // G.dist r v = k} := fun C ↦
        if h : ∃ u, HasAdj C u then some h.choose else none
      have hchosen_adj : ∀ C u, chosen C = some u → HasAdj C u := by
        intro C u hcu
        dsimp [chosen] at hcu
        split_ifs at hcu with hex
        · obtain rfl := Option.some_injective _ hcu
          exact hex.choose_spec
      have hchosen_other : ∀ C u, HasAdj C u →
          ∃ w, chosen C = some w ∧ HasAdj C w := by
        intro C u hu
        have hex : ∃ x, HasAdj C x := ⟨u, hu⟩
        refine ⟨hex.choose, ?_, hex.choose_spec⟩
        dsimp [chosen]
        simp [hex]
      let A : Set V := {v : V | G.dist r v < k}
      let B : Option {v : V // G.dist r v = k} → Set V
        | none => A
        | some u => {u.val} ∪ ⋃ (C : Ggt.ConnectedComponent) (_ : chosen C = some u),
            Subtype.val '' C.supp
      have hB_conn_some : ∀ u : {v : V // G.dist r v = k},
          (G.induce (B (some u))).Connected := by
        intro u
        rw [connected_iff]
        have hu_mem : u.val ∈ B (some u) := Or.inl rfl
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u.val, hu_mem⟩⟩⟩
        have hreach_u : ∀ x (hx : x ∈ B (some u)),
            (G.induce (B (some u))).Reachable ⟨u.val, hu_mem⟩ ⟨x, hx⟩ := by
          intro x hx
          rcases hx with rfl | hxC
          · exact Reachable.rfl
          · rw [Set.mem_iUnion₂] at hxC
            obtain ⟨C, hCu, z, hzC, rfl⟩ := hxC
            obtain ⟨z₀, hz₀C, hadj_uz₀⟩ := hchosen_adj C u hCu
            have hz₀_mem : z₀.val ∈ B (some u) :=
              Or.inr (Set.mem_iUnion₂.mpr ⟨C, hCu, z₀, hz₀C, rfl⟩)
            have hadj_ind : (G.induce (B (some u))).Adj ⟨u.val, hu_mem⟩ ⟨z₀.val, hz₀_mem⟩ :=
              hadj_uz₀
            obtain ⟨p⟩ := C.connected_toSimpleGraph ⟨z₀, hz₀C⟩ ⟨z, hzC⟩
            let φ : C.toSimpleGraph →g G.induce (B (some u)) :=
              { toFun := fun y ↦
                  ⟨y.val.val, Or.inr (Set.mem_iUnion₂.mpr ⟨C, hCu, y.val, y.property, rfl⟩)⟩
                map_rel' := fun h ↦ h }
            have hreach_z : (G.induce (B (some u))).Reachable ⟨z₀.val, hz₀_mem⟩
                ⟨z.val, Or.inr (Set.mem_iUnion₂.mpr ⟨C, hCu, z, hzC, rfl⟩)⟩ :=
              ⟨(p.map φ).copy rfl rfl⟩
            exact hadj_ind.reachable.trans hreach_z
        exact (hreach_u a ha).symm.trans (hreach_u b hb)
      have hB : IsMinorModel (apexCone (G.levelShadowGraph r k)) G B := by
        refine (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
        · rintro (_ | u)
          · exact ⟨r, by rw [Set.mem_ofPred_eq, dist_self]; exact hk⟩
          · exact ⟨u.val, Or.inl rfl⟩
        · rintro (_ | u)
          · exact connected_induce_dist_lt hconn r hk
          · exact hB_conn_some u
        · rintro (_ | u₁) (_ | u₂) hne
          · exact (hne rfl).elim
          · rw [Set.disjoint_left]
            intro x hxA hxB
            have hxlt : G.dist r x < k := hxA
            rcases hxB with rfl | hxC
            · have heq := u₂.property; omega
            · rw [Set.mem_iUnion₂] at hxC
              obtain ⟨C, _, z, _, rfl⟩ := hxC
              have hzgt : k < G.dist r z.val := z.property
              omega
          · rw [Set.disjoint_left]
            intro x hxB hxA
            have hxlt : G.dist r x < k := hxA
            rcases hxB with rfl | hxC
            · have heq := u₁.property; omega
            · rw [Set.mem_iUnion₂] at hxC
              obtain ⟨C, _, z, _, rfl⟩ := hxC
              have hzgt : k < G.dist r z.val := z.property
              omega
          · have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg some h)
            rw [Set.disjoint_left]
            intro x hx1 hx2
            rcases hx1 with hx1_eq | hx1C <;> rcases hx2 with hx2_eq | hx2C
            · rw [Set.mem_singleton_iff] at hx1_eq hx2_eq
              exact hne' (Subtype.ext (hx1_eq.symm.trans hx2_eq))
            · rw [Set.mem_singleton_iff] at hx1_eq
              rw [Set.mem_iUnion₂] at hx2C
              obtain ⟨C, _, z, _, heq⟩ := hx2C
              have hzgt : k < G.dist r z.val := z.property
              rw [heq, hx1_eq, u₁.property] at hzgt
              omega
            · rw [Set.mem_singleton_iff] at hx2_eq
              rw [Set.mem_iUnion₂] at hx1C
              obtain ⟨C, _, z, _, heq⟩ := hx1C
              have hzgt : k < G.dist r z.val := z.property
              rw [heq, hx2_eq, u₂.property] at hzgt
              omega
            · rw [Set.mem_iUnion₂] at hx1C hx2C
              obtain ⟨C₁, hC₁, z₁, hz₁C, rfl⟩ := hx1C
              obtain ⟨C₂, hC₂, z₂, hz₂C, hz_eq⟩ := hx2C
              have hz_sub : z₁ = z₂ := Subtype.ext hz_eq.symm
              subst hz_sub
              have hC_eq : C₁ = C₂ := by
                have h1 : Ggt.connectedComponentMk z₁ = C₁ := hz₁C
                have h2 : Ggt.connectedComponentMk z₁ = C₂ := hz₂C
                exact h1.symm.trans h2
              subst hC_eq
              rw [hC₁] at hC₂
              exact hne' (Option.some_injective _ hC₂)
        · rintro (_ | u) (_ | w) hadj
          · exact (hadj : False).elim
          · obtain ⟨x, hdx, hadjx⟩ := exists_adj_lt_of_dist_eq hconn r hk w.property
            exact ⟨x, hdx, w.val, Or.inl rfl, hadjx⟩
          · obtain ⟨x, hdx, hadjx⟩ := exists_adj_lt_of_dist_eq hconn r hk u.property
            exact ⟨u.val, Or.inl rfl, x, hdx, hadjx.symm⟩
          · obtain ⟨hne, q, hq⟩ := levelShadowGraph_adj.mp hadj
            rcases exists_component_of_shadow_walk hne q hq with hadj_uw | ⟨C, ha_u, ha_w⟩
            · exact ⟨u.val, Or.inl rfl, w.val, Or.inl rfl, hadj_uw⟩
            · obtain ⟨c, hc_eq, ha_c⟩ := hchosen_other C u ha_u
              by_cases hcu : c = u
              · rw [hcu] at hc_eq
                obtain ⟨z, hzC, hadj_wz⟩ := ha_w
                exact ⟨z.val, Or.inr (Set.mem_iUnion₂.mpr ⟨C, hc_eq, z, hzC, rfl⟩),
                  w.val, Or.inl rfl, hadj_wz.symm⟩
              · by_cases hcw : c = w
                · rw [hcw] at hc_eq
                  obtain ⟨z, hzC, hadj_uz⟩ := ha_u
                  exact ⟨u.val, Or.inl rfl, z.val,
                    Or.inr (Set.mem_iUnion₂.mpr ⟨C, hc_eq, z, hzC, rfl⟩), hadj_uz⟩
                · exfalso
                  exact shadow_card_le_two_of_isOuterplanar hG hconn r hk C
                    hne (Ne.symm hcu) (Ne.symm hcw) ha_u ha_w ha_c
      exact hG.of_isMinor ⟨B, hB⟩
    · have hsub : Subsingleton (Option {v : V // G.dist r v = k}) := by
        refine ⟨fun a b ↦ ?_⟩
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some x => exact (hlayer_ne ⟨x⟩).elim
        | some x => exact (hlayer_ne ⟨x⟩).elim
      have hbot : apexCone (G.levelShadowGraph r k) = ⊥ := by
        ext a b
        simp [Subsingleton.elim a b]
      have hK1 : IsMinor (apexCone (G.levelShadowGraph r k)) (completeGraph (Fin 1)) := by
        refine IsMinor.of_injective_of_adj (f := fun _ ↦ (0 : Fin 1))
          (fun a b _ ↦ Subsingleton.elim a b) fun u v huv ↦ ?_
        rw [hbot] at huv
        exact False.elim huv
      have hk1_outer : (completeGraph (Fin 1)).IsOuterplanar :=
        isOuterplanar_of_card_le_three _ (by decide)
      exact hk1_outer.of_isMinor hK1

private lemma isMinor_apexCone {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : IsMinor (apexCone H) (apexCone G) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨hne, hconn, hdisj, hadj⟩ := (isMinorModel_iff H G B).mp hB
  let B' : Option W → Set (Option V)
    | none => {none}
    | some w => some '' (B w)
  refine ⟨B', (isMinorModel_iff (apexCone H) (apexCone G) B').mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | w)
    · exact ⟨none, rfl⟩
    · obtain ⟨v, hv⟩ := hne w
      exact ⟨some v, v, hv, rfl⟩
  · rintro (_ | w)
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨none, rfl⟩⟩⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact Reachable.rfl
    · rw [connected_iff]
      obtain ⟨v₀, hv₀⟩ := hne w
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨some v₀, v₀, hv₀, rfl⟩⟩⟩
      let φ : G.induce (B w) →g (apexCone G).induce (B' (some w)) :=
        { toFun := fun x ↦ ⟨some x.val, x.val, x.property, rfl⟩
          map_rel' := fun h ↦ h }
      obtain ⟨va, hva, rfl⟩ := ha
      obtain ⟨vb, hvb, rfl⟩ := hb
      obtain ⟨p⟩ := (hconn w) ⟨va, hva⟩ ⟨vb, hvb⟩
      exact ⟨(p.map φ).copy rfl rfl⟩
  · rintro (_ | w₁) (_ | w₂) hne_w
    · exact (hne_w rfl).elim
    · rw [Set.disjoint_left]
      rintro _ rfl ⟨v, _, h⟩
      simp at h
    · rw [Set.disjoint_left]
      rintro _ ⟨v, _, h⟩ rfl
      simp at h
    · rw [Set.disjoint_left]
      rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, heq⟩
      obtain rfl := Option.some_injective _ heq
      exact Set.disjoint_left.mp (hdisj (fun h ↦ hne_w (congrArg some h))) hv₁ hv₂
  · rintro (_ | w₁) (_ | w₂) h
    · exact (h : False).elim
    · obtain ⟨v, hv⟩ := hne w₂
      exact ⟨none, rfl, some v, ⟨v, hv, rfl⟩, trivial⟩
    · obtain ⟨v, hv⟩ := hne w₁
      exact ⟨some v, ⟨v, hv, rfl⟩, none, rfl, trivial⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj h
      exact ⟨some x, ⟨x, hx, rfl⟩, some y, ⟨y, hy, rfl⟩, hxy⟩

private lemma levelShadowGraph_isAcyclic_and_degree_le_two {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hconn : G.Connected) (r : V) (k : ℕ)
    [∀ u, Fintype ((G.levelShadowGraph r k).neighborSet u)] :
    (G.levelShadowGraph r k).IsAcyclic ∧
      ∀ u : {v : V // G.dist r v = k}, (G.levelShadowGraph r k).degree u ≤ 2 := by
  classical
  have hcone_outer : (apexCone (G.levelShadowGraph r k)).IsOuterplanar :=
    isOuterplanar_apexCone_levelShadowGraph hG hconn r k
  refine ⟨?_, ?_⟩
  · rw [isAcyclic_iff_not_isMinor_completeGraph_fin3]
    intro hK3
    have hK4 : IsMinor (completeGraph (Fin 4)) (apexCone (G.levelShadowGraph r k)) := by
      let e : completeGraph (Fin 4) ≃g apexCone (completeGraph (Fin 3)) :=
        { toEquiv := (finSuccEquiv 3).trans (Equiv.optionCongr (Equiv.refl _))
          map_rel_iff' := by
            intro a b
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => simp
              | succ b' => simp [Ne.symm (Fin.succ_ne_zero b')]
            | succ a' =>
              cases b using Fin.cases with
              | zero => simp [Fin.succ_ne_zero a']
              | succ b' => simp }
      exact e.toCopy.isMinor.trans (isMinor_apexCone hK3)
    exact hcone_outer.not_isMinor_completeGraph_fin4 hK4
  · intro u
    by_contra! hgt
    have hcard : 3 ≤ ((G.levelShadowGraph r k).neighborFinset u).card := hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    let l := s.toList
    have hl_len : l.length = 3 := by simp [l, hs_card]
    have hl_nodup : l.Nodup := Finset.nodup_toList s
    have hw_mem : ∀ j : Fin 3, (G.levelShadowGraph r k).Adj u (l[j.val]'(by omega)) := fun j ↦ by
      have hmem_s : l[j.val]'(by omega) ∈ s := Finset.mem_toList.mp (List.getElem_mem _)
      exact (G.levelShadowGraph r k).mem_neighborFinset _ _ |>.mp (hs_sub hmem_s)
    have hw_inj : Function.Injective (fun j : Fin 3 ↦ l[j.val]'(by omega)) := by
      intro a b hab
      have hidx := (List.nodup_iff_injective_getElem.mp hl_nodup)
        (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    have hcopy : Copy (completeBipartiteGraph (Fin 2) (Fin 3))
        (apexCone (G.levelShadowGraph r k)) :=
      { toHom :=
          { toFun := fun
              | .inl 0 => none
              | .inl 1 => some u
              | .inr j => some (l[j.val]'(by omega))
            map_rel' := by
              rintro (a | a) (b | b) hab
              · simp [completeBipartiteGraph] at hab
              · fin_cases a
                · trivial
                · exact hw_mem b
              · fin_cases b
                · trivial
                · exact (hw_mem a).symm
              · simp [completeBipartiteGraph] at hab }
        injective' := by
          rintro (a | a) (b | b) hab
          · fin_cases a <;> fin_cases b <;> simp_all
          · fin_cases a
            · simp at hab
            · have hadj := hw_mem b
              have heq := Option.some_injective _ hab
              exact ((G.levelShadowGraph r k).ne_of_adj hadj heq).elim
          · fin_cases b
            · simp at hab
            · have hadj := hw_mem a
              have heq := Option.some_injective _ hab
              exact ((G.levelShadowGraph r k).ne_of_adj hadj heq.symm).elim
          · exact congrArg Sum.inr (hw_inj (Option.some_injective _ hab)) }
    exact not_isOuterplanar_completeBipartiteGraph_fin2_fin3
      (Copy.isOuterplanar hcopy.toHom hcopy.injective hcone_outer)

private lemma levelShadowGraph_adj_of_path_gap {G : SimpleGraph V} {r : V} {k₀ : ℕ}
    {u v : V} {p : G.Walk u v} {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hi_eq : G.dist r (p.getVert i) = k₀) (hj_eq : G.dist r (p.getVert j) = k₀)
    (hne : p.getVert i ≠ p.getVert j)
    (hgap : ∀ t, i < t → t < j → k₀ < G.dist r (p.getVert t)) :
    (G.levelShadowGraph r k₀).Adj ⟨p.getVert i, hi_eq⟩ ⟨p.getVert j, hj_eq⟩ := by
  refine levelShadowGraph_adj.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
  let q₁ := p.drop i
  let q : G.Walk (p.getVert i) (q₁.getVert (j - i)) := q₁.take (j - i)
  have hq_end : q₁.getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, show i + (j - i) = j by omega]
  let q' : G.Walk (p.getVert i) (p.getVert j) := q.copy rfl hq_end
  refine ⟨q', fun x hx ↦ ?_⟩
  rw [Walk.support_copy] at hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨m, hm_len, hm_eq⟩ := hx
  have hq_len : q.length = j - i := by rw [Walk.take_length, Walk.drop_length]; omega
  have hsupp_len : q.support.length = q.length + 1 := Walk.length_support q
  have hget_tail : (q.support.tail.dropLast)[m]'hm_len =
      q.support[m + 1]'(by
        have h1 : m < q.support.tail.dropLast.length := hm_len
        rw [List.length_dropLast, List.length_tail, hsupp_len] at h1
        omega) := by
    rw [List.getElem_dropLast, List.getElem_tail]
  have hm_lt : m + 1 < j - i := by
    have h1 : m < q.support.tail.dropLast.length := hm_len
    rw [List.length_dropLast, List.length_tail, hsupp_len, hq_len] at h1
    omega
  have hqm : q.support[m + 1]'(by rw [hsupp_len, hq_len]; omega) = q.getVert (m + 1) :=
    (Walk.getVert_eq_support_getElem q (by rw [hq_len]; omega)).symm
  have hq_get : q.getVert (m + 1) = p.getVert (i + (m + 1)) := by
    rw [Walk.take_getVert, min_eq_right (by omega), Walk.drop_getVert]
  rw [← hm_eq, hget_tail, hqm, hq_get]
  exact hgap (i + (m + 1)) (by omega) (by omega)

private lemma exists_list_adj_chain {W : Type*} {H : SimpleGraph W} :
    ∀ (l : List W) (hne : l ≠ []),
      (∀ (j : ℕ) (hj : j + 1 < l.length), H.Adj (l[j]'(by omega)) (l[j + 1]'hj)) →
      ∃ p : H.Walk (l[0]'(List.length_pos_of_ne_nil hne))
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)),
        p.support = l
  | [], hne, _ => (hne rfl).elim
  | [x], _, _ => ⟨Walk.nil, rfl⟩
  | x :: y :: rest, _, hadj => by
    have hadj0 : H.Adj x y := hadj 0 (by simp)
    have hadj' : ∀ (j : ℕ) (hj : j + 1 < (y :: rest).length),
        H.Adj ((y :: rest)[j]'(by omega)) ((y :: rest)[j + 1]'hj) := fun j hj ↦
      hadj (j + 1) (by simpa using hj)
    obtain ⟨p', hp'⟩ := exists_list_adj_chain (y :: rest) (List.cons_ne_nil _ _) hadj'
    refine ⟨Walk.cons hadj0 (p'.copy rfl ?_), ?_⟩
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rfl
    · simp [Walk.support_cons, hp']

private lemma hasSquareFreeColoring_twelve_of_finite_connected [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hconn : G.Connected) :
    G.HasSquareFreeColoring 12 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r⟩ := hconn.nonempty
  have hshadow : ∀ k : ℕ, ∃ g : {v : V // G.dist r v = k} → Fin 3,
      (G.levelShadowGraph r k).IsSquareFreeColoring g := fun k ↦ by
    obtain ⟨hacyc, hdeg⟩ := levelShadowGraph_isAcyclic_and_degree_le_two hG hconn r k
    exact hasSquareFreeColoring_iff.mp (hacyc.hasSquareFreeColoring_three_of_degree_le_two hdeg)
  let g : ∀ k : ℕ, {v : V // G.dist r v = k} → Fin 3 := fun k ↦ (hshadow k).choose
  let col : V → Fin 12 := fun v ↦
    finProdFinEquiv (InfiniteWord.kpQuaternary (G.dist r v), g (G.dist r v) ⟨v, rfl⟩)
  refine hasSquareFreeColoring_iff.mpr ⟨col, isSquareFreeColoring_iff.mpr fun u v p hp ↦ ?_⟩
  rw [List.isSquareFree_iff_forall_slice]
  intro off m hm hbound heq
  rw [List.length_map, Walk.length_support] at hbound
  let d : ℕ → ℕ := fun k ↦ G.dist r (p.getVert (off + k))
  have hstep : ∀ j, j + 1 < 2 * m →
      d j = d (j + 1) ∨ d j = d (j + 1) + 1 ∨ d (j + 1) = d j + 1 := fun j hj ↦ by
    have hadj : G.Adj (p.getVert (off + j)) (p.getVert (off + (j + 1))) := by
      rw [← Nat.add_assoc]
      exact p.adj_getVert_succ (by omega)
    rcases hadj.diff_dist_adj (u := r) with h | h | h <;> dsimp [d] <;> omega
  have hw_pair : ∀ i, i < m →
      col (p.getVert (off + i)) = col (p.getVert (off + (m + i))) := fun i hi ↦ by
    have hidx := congrArg (fun l ↦ l[i]?) heq
    have hi1 : i < ((p.support.map col).drop off |>.take m).length := by
      simp [Walk.length_support]; omega
    have hi2 : i < ((p.support.map col).drop (off + m) |>.take m).length := by
      simp [Walk.length_support]; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hidx
    have hidx' := Option.some.inj hidx
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map] at hidx'
    have hs1 : p.support[off + i]'(by rw [Walk.length_support]; omega) = p.getVert (off + i) :=
      (Walk.getVert_eq_support_getElem p (by omega)).symm
    have hs2 : p.support[off + m + i]'(by rw [Walk.length_support]; omega) =
        p.getVert (off + (m + i)) := by
      have hidx_eq : p.support[off + m + i]'(by rw [Walk.length_support]; omega) =
          p.support[off + (m + i)]'(by rw [Walk.length_support]; omega) := by
        congr 1; omega
      rw [hidx_eq]
      exact (Walk.getVert_eq_support_getElem p (by omega)).symm
    rwa [hs1, hs2] at hidx'
  have hw_kp : ∀ i, i < m → InfiniteWord.kpQuaternary (d i) =
      InfiniteWord.kpQuaternary (d (m + i)) := fun i hi ↦
    (Prod.mk.inj (finProdFinEquiv.injective (hw_pair i hi))).1
  have hd_eq := InfiniteWord.walk_eq_of_isSquareFreeOneSided_of_ne_add_two
    InfiniteWord.isSquareFreeOneSided_kpQuaternary InfiniteWord.kpQuaternary_ne_add_two
    hm hstep hw_kp
  let T : Finset ℕ := Finset.range m
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := T.exists_min_image d hT_ne
  let k₀ := d i₀
  have hk₀_min : ∀ t, t < 2 * m → k₀ ≤ d t := by
    intro t ht
    by_cases htm : t < m
    · exact hi₀_min t (Finset.mem_range.mpr htm)
    · have ht' : t - m < m := by omega
      have heq_t := hd_eq (t - m) ht'
      rw [show m + (t - m) = t by omega] at heq_t
      rw [← heq_t]
      exact hi₀_min (t - m) (Finset.mem_range.mpr ht')
  let idx1 : List ℕ := (List.range m).filter (fun i ↦ decide (d i = k₀))
  let idx2 : List ℕ := idx1.map (fun i ↦ m + i)
  let idxs : List ℕ := idx1 ++ idx2
  have hidx1_ne : idx1 ≠ [] := by
    have hmem : i₀ ∈ idx1 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Finset.mem_range.mp hi₀_mem), decide_eq_true rfl⟩
    exact List.ne_nil_of_mem hmem
  have hidx1_sorted : idx1.Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hidx2_sorted : idx2.Pairwise (· < ·) :=
    hidx1_sorted.map _ fun a b hab ↦ by omega
  have hidxs_sorted : idxs.Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨hidx1_sorted, hidx2_sorted, fun a ha b hb ↦ ?_⟩
    rw [List.mem_map] at hb
    obtain ⟨j, _, rfl⟩ := hb
    have ha_lt : a < m := List.mem_range.mp (List.mem_filter.mp ha).1
    omega
  have hidxs_bound : ∀ t ∈ idxs, t < 2 * m ∧ d t = k₀ := by
    intro t ht
    rw [List.mem_append] at ht
    rcases ht with ht1 | ht2
    · rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht1
      exact ⟨by omega, ht1.2⟩
    · rw [List.mem_map] at ht2
      obtain ⟨i, hi, rfl⟩ := ht2
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
      exact ⟨by omega, (hd_eq i hi.1).symm.trans hi.2⟩
  have hidxs_gap : ∀ t, ∀ (j : ℕ) (hj : j + 1 < idxs.length),
      idxs[j]'(by omega) < t → t < idxs[j + 1]'hj → k₀ < d t := by
    intro t j hj hlt1 hlt2
    have ht_lt : t < 2 * m := by
      have hb := (hidxs_bound (idxs[j + 1]'hj) (List.getElem_mem hj)).1
      omega
    have hk_le : k₀ ≤ d t := hk₀_min t ht_lt
    by_contra hnot
    have hdt_eq : d t = k₀ := by omega
    have ht_mem : t ∈ idxs := by
      rw [List.mem_append]
      by_cases htm : t < m
      · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr htm, decide_eq_true hdt_eq⟩)
      · refine Or.inr (List.mem_map.mpr ⟨t - m, ?_, by omega⟩)
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
        rw [hd_eq (t - m) (by omega), show m + (t - m) = t by omega]
        exact hdt_eq
    rw [List.mem_iff_getElem] at ht_mem
    obtain ⟨r_idx, hr_len, hr_eq⟩ := ht_mem
    have hlt_left : j < r_idx := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · omega
      · have hpw := List.pairwise_iff_getElem.mp hidxs_sorted r_idx j hr_len (by omega) hgt
        omega
    have hlt_right : r_idx < j + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
      · omega
      · have hpw := List.pairwise_iff_getElem.mp hidxs_sorted (j + 1) r_idx (by omega) hr_len hgt
        omega
    omega
  let verts : List {v : V // G.dist r v = k₀} :=
    idxs.attach.map fun ⟨t, ht⟩ ↦ ⟨p.getVert (off + t), (hidxs_bound t ht).2⟩
  have hverts_ne : verts ≠ [] := by
    simp [verts, idxs, hidx1_ne]
  have hverts_nodup : verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha' : a.val < idxs.length := by simpa [verts] using a.isLt
    have hb' : b.val < idxs.length := by simpa [verts] using b.isLt
    simp only [verts, List.getElem_map, List.getElem_attach, Subtype.mk.injEq] at hab
    have ha_bd := (hidxs_bound (idxs[a.val]'ha') (List.getElem_mem ha')).1
    have hb_bd := (hidxs_bound (idxs[b.val]'hb') (List.getElem_mem hb')).1
    have hsupp_eq : p.support[off + idxs[a.val]'ha']'(by rw [Walk.length_support]; omega) =
        p.support[off + idxs[b.val]'hb']'(by rw [Walk.length_support]; omega) := by
      rw [← Walk.getVert_eq_support_getElem p (by omega),
        ← Walk.getVert_eq_support_getElem p (by omega), hab]
    have hinj := (List.nodup_iff_injective_getElem.mp hp.support_nodup)
      (a₁ := ⟨off + idxs[a.val]'ha', by rw [Walk.length_support]; omega⟩)
      (a₂ := ⟨off + idxs[b.val]'hb', by rw [Walk.length_support]; omega⟩)
      hsupp_eq
    have heq_idx : idxs[a.val]'ha' = idxs[b.val]'hb' := by
      have := congrArg Fin.val hinj
      dsimp at this
      omega
    have hnodup_idxs : idxs.Nodup := hidxs_sorted.imp ne_of_lt
    have heq_ab := (List.nodup_iff_injective_getElem.mp hnodup_idxs)
      (a₁ := ⟨a.val, ha'⟩) (a₂ := ⟨b.val, hb'⟩) heq_idx
    exact Fin.ext (by simpa using congrArg Fin.val heq_ab)
  have hverts_adj : ∀ (j : ℕ) (hj : j + 1 < verts.length),
      (G.levelShadowGraph r k₀).Adj (verts[j]'(by omega)) (verts[j + 1]'hj) := by
    intro j hj
    have hj' : j + 1 < idxs.length := by simpa [verts] using hj
    have hlt_ij : idxs[j]'(by omega) < idxs[j + 1]'hj' :=
      List.pairwise_iff_getElem.mp hidxs_sorted j (j + 1) (by omega) hj' (Nat.lt_succ_self j)
    have hbd1 := (hidxs_bound (idxs[j]'(by omega)) (List.getElem_mem (by omega))).1
    have hbd2 := (hidxs_bound (idxs[j + 1]'hj') (List.getElem_mem hj')).1
    have hne_verts : p.getVert (off + idxs[j]'(by omega)) ≠ p.getVert (off + idxs[j + 1]'hj') :=
      fun heq_v ↦ by
        have hnodup_v := hverts_nodup
        have hget := (List.nodup_iff_injective_getElem.mp hnodup_v)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (Subtype.ext (by
            simpa [verts] using heq_v))
        have := congrArg Fin.val hget
        dsimp at this
        omega
    simp only [verts, List.getElem_map, List.getElem_attach]
    refine levelShadowGraph_adj_of_path_gap (p := p) (i := off + idxs[j]'(by omega))
      (j := off + idxs[j + 1]'hj') (by omega) (by omega)
      (hidxs_bound _ (List.getElem_mem (by omega))).2
      (hidxs_bound _ (List.getElem_mem hj')).2 hne_verts fun t ht1 ht2 ↦ ?_
    have ht_mem_gap := hidxs_gap (t - off) j hj' (by omega) (by omega)
    simpa [d, show off + (t - off) = t by omega] using ht_mem_gap
  obtain ⟨sp, hsp_supp⟩ := exists_list_adj_chain verts hverts_ne hverts_adj
  have hsp_path : sp.IsPath := by rw [Walk.isPath_def, hsp_supp]; exact hverts_nodup
  have hsf_sp := isSquareFreeColoring_iff.mp (hshadow k₀).choose_spec sp hsp_path
  rw [hsp_supp] at hsf_sp
  let half1 : List {v : V // G.dist r v = k₀} :=
    idx1.attach.map fun ⟨i, hi⟩ ↦
      ⟨p.getVert (off + i), (hidxs_bound i (List.mem_append_left _ hi)).2⟩
  let half2 : List {v : V // G.dist r v = k₀} :=
    idx2.attach.map fun ⟨i, hi⟩ ↦
      ⟨p.getVert (off + i), (hidxs_bound i (List.mem_append_right _ hi)).2⟩
  have hverts_split : verts = half1 ++ half2 := by
    refine List.ext_getElem (by simp [verts, half1, half2, idxs]) fun j hj1 hj2 ↦ ?_
    simp only [verts, half1, half2, idxs]
    by_cases hj_lt : j < idx1.length
    · rw [List.getElem_append_left (by simpa using hj_lt)]
      simp only [List.getElem_map, List.getElem_attach, Subtype.mk.injEq]
      rw [List.getElem_append_left hj_lt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_attach, Subtype.mk.injEq]
      rw [List.getElem_append_right (by omega)]
      simp [List.length_map, List.length_attach]
  have hword_half : half1.map (g k₀) = half2.map (g k₀) := by
    refine List.ext_getElem (by simp [half1, half2, idx2]) fun r_i hr1 hr2 ↦ ?_
    have hr1' : r_i < idx1.length := by simpa [half1] using hr1
    simp only [half1, half2, idx2, List.getElem_map, List.getElem_attach]
    have hmem1 : idx1[r_i]'hr1' ∈ idx1 := List.getElem_mem hr1'
    have hlt_m : idx1[r_i]'hr1' < m := List.mem_range.mp (List.mem_filter.mp hmem1).1
    have hpair := (Prod.mk.inj (finProdFinEquiv.injective (hw_pair (idx1[r_i]'hr1') hlt_m))).2
    have hdk : G.dist r (p.getVert (off + idx1[r_i]'hr1')) = k₀ :=
      (List.mem_filter.mp hmem1).2 |> of_decide_eq_true
    have hdk' : G.dist r (p.getVert (off + (m + idx1[r_i]'hr1'))) = k₀ :=
      (hd_eq (idx1[r_i]'hr1') hlt_m).symm.trans hdk
    have hpi : ∀ {k₁ k₂ : ℕ} (h₁ : G.dist r (p.getVert (off + idx1[r_i]'hr1')) = k₁)
        (h₂ : G.dist r (p.getVert (off + (m + idx1[r_i]'hr1'))) = k₂)
        (hk₁ : k₁ = k₀) (hk₂ : k₂ = k₀),
        g k₁ ⟨p.getVert (off + idx1[r_i]'hr1'), h₁⟩ =
        g k₂ ⟨p.getVert (off + (m + idx1[r_i]'hr1')), h₂⟩ →
        g k₀ ⟨p.getVert (off + idx1[r_i]'hr1'), hdk⟩ =
        g k₀ ⟨p.getVert (off + (m + idx1[r_i]'hr1')), hdk'⟩ := by
      intro k₁ k₂ h₁ h₂ hk₁ hk₂ heq_g
      subst hk₁ hk₂
      exact heq_g
    exact hpi rfl rfl hdk hdk' hpair
  have hsq : (half1.map (g k₀) ++ half1.map (g k₀)) <:+: verts.map (g k₀) := by
    rw [hverts_split, List.map_append, hword_half]
  exact hsf_sp (half1.map (g k₀)) (by simp [half1, hidx1_ne]) hsq

/-- **Kündgen–Pelsmajer theorem (finite case)**: every finite outerplanar simple graph
`G : SimpleGraph V` admits a square-free `12`-coloring. -/
theorem IsOuterplanar.hasSquareFreeColoring_twelve_of_finite [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) : G.HasSquareFreeColoring 12 := by
  let _ : Fintype V := Fintype.ofFinite V
  refine HasSquareFreeColoring.of_forall_connectedComponent fun C ↦ ?_
  have hC_outer : C.toSimpleGraph.IsOuterplanar :=
    Copy.isOuterplanar C.toSimpleGraph_hom Subtype.coe_injective hG
  have : Finite C := Subtype.finite
  exact hasSquareFreeColoring_twelve_of_finite_connected hC_outer C.connected_toSimpleGraph

/-- **Kündgen–Pelsmajer theorem (arbitrary vertex types)**: every outerplanar simple graph
`G : SimpleGraph V` admits a square-free `12`-coloring, proved via De Bruijn–Erdős compactness
from the finite case under standard Lean axioms. -/
theorem IsOuterplanar.hasSquareFreeColoring_twelve {G : SimpleGraph V} (hG : G.IsOuterplanar) :
    G.HasSquareFreeColoring 12 :=
  hasSquareFreeColoring_of_forall_finite_induce fun S ↦
    (hG.induce (S : Set V)).hasSquareFreeColoring_twelve_of_finite

end OuterplanarNonrepetitive

end SimpleGraph
