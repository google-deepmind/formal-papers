module

public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.PrescribedCycle
import TauCeti.Combinatorics.SimpleGraph.NeighborChoice
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Longest-Cycle Successors, the Chvátal–Erdős Theorem, and Toughness Witnesses

This module develops the longest-cycle attachment successor infrastructure on `SimpleGraph.Walk`,
proves the Chvátal–Erdős Hamiltonicity theorem (1972) in both numerical (`α(G) ≤ κ(G)`) and
`IndepSetFree` forms under standard Lean axioms, and evaluates exact toughness and connectivity on
canonical separating witnesses (`cycleGraph`, unbalanced complete bipartite graphs `K_{m, m + 1}`,
`pathGraph 3`, and Chvátal's seven-vertex `1`-tough non-Hamiltonian graph).

## Main declarations

* `SimpleGraph.exists_isCycle_forall_isCycle_length_le`, `SimpleGraph.Walk.cycleAttachSet`,
  `SimpleGraph.Walk.componentVerts`, `SimpleGraph.Walk.IsCycle.cycleSucc_notMem_cycleAttachSet`,
  `SimpleGraph.Walk.IsCycle.isIndepSet_image_cycleSucc_cycleAttachSet`,
  `SimpleGraph.Walk.IsCycle.isIndepSet_insert_image_cycleSucc_cycleAttachSet`,
  `SimpleGraph.Walk.not_reachable_induce_compl_cycleAttachSet_componentVerts`: longest-cycle
  attachment successor independence and separation.
* `SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity`,
  `SimpleGraph.isHamiltonian_of_isVertexConnected_of_indepSetFree`: the Chvátal–Erdős theorem
  (1972).
* `SimpleGraph.isTough_one_cycleGraph`, `SimpleGraph.toughness_cycleGraph`,
  `SimpleGraph.isVertexConnected_completeBipartiteGraph_succ`,
  `SimpleGraph.isTough_div_completeBipartiteGraph_succ`,
  `SimpleGraph.toughness_completeBipartiteGraph_succ`,
  `SimpleGraph.not_isTough_one_completeBipartiteGraph_succ`,
  `SimpleGraph.not_isHamiltonian_completeBipartiteGraph_succ`,
  `SimpleGraph.isTough_half_pathGraph_three`, `SimpleGraph.toughness_pathGraph_three`,
  `SimpleGraph.not_isVertexConnected_two_pathGraph_three`, `SimpleGraph.chvatalSevenGraph`,
  `SimpleGraph.isTough_one_chvatalSevenGraph`, `SimpleGraph.toughness_chvatalSevenGraph`,
  `SimpleGraph.not_isHamiltonian_chvatalSevenGraph`: exact toughness evaluations and separating
  witnesses.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

private lemma isIndepSet_pair {V : Type*} {G : SimpleGraph V} {u v : V} (hnot : ¬ G.Adj u v) :
    G.IsIndepSet ({u, v} : Set V) := by
  rintro x (rfl | rfl) y (rfl | rfl) hxy
  · exact (hxy rfl).elim
  · exact hnot
  · exact fun h ↦ hnot h.symm
  · exact (hxy rfl).elim

private lemma natCard_connectedComponent_le_ncard {V : Type*} [Finite V] (G : SimpleGraph V)
    (T : Set V) : Nat.card (G.induce T).ConnectedComponent ≤ T.ncard := by
  rw [← Nat.card_coe_set_eq T]
  exact Nat.card_le_card_of_surjective (G.induce T).connectedComponentMk Quot.mk_surjective

private def induceComplEmptyIso {V : Type*} (G : SimpleGraph V) :
    G.induce (∅ : Set V)ᶜ ≃g G where
  toEquiv := ⟨fun x ↦ x.val, fun x ↦ ⟨x, Set.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

/-! ### 1. Longest-Cycle Attachment Successors and the Chvátal–Erdős Theorem -/

section LongestCycleAndChvatalErdos

/-- Every finite simple graph containing at least one cycle contains a cycle of maximum length. -/
theorem exists_isCycle_forall_isCycle_length_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length := by
  cases nonempty_fintype V
  let L : Set ℕ := {n : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n}
  have hfin : L.Finite := (Set.finite_Iic (Fintype.card V)).subset fun n ⟨_, c, hc, hn⟩ ↦ by
    rw [Set.mem_Iic]
    have hlt := hc.isPath_dropLast.length_lt
    have := hc.three_le_length; rw [Walk.length_dropLast] at hlt; omega
  obtain ⟨u₀, c₀, hc₀⟩ := hex
  obtain ⟨m, ⟨u, c, hc, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨c₀.length, u₀, c₀, hc₀, rfl⟩
  refine ⟨u, c, hc, fun v c' hc' ↦ ?_⟩
  rcases le_total c'.length c.length with hle | hge
  · exact hle
  · exact hmax ⟨v, c', hc', rfl⟩ hge

namespace Walk

/-- The attachment set `N_C(U)` of a vertex set `U ⊆ V` on a closed walk `c`: the vertices on `c`
adjacent in `G` to at least one vertex of `U`. -/
def cycleAttachSet {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) (U : Set V) :
    Set V :=
  {x | x ∈ c.support ∧ ∃ w ∈ U, G.Adj x w}

/-- Definitional expansion of `SimpleGraph.Walk.cycleAttachSet`. -/
theorem cycleAttachSet_def {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) (U : Set V) :
    c.cycleAttachSet U = {x | x ∈ c.support ∧ ∃ w ∈ U, G.Adj x w} := by rfl

/-- Membership in `SimpleGraph.Walk.cycleAttachSet`. -/
@[simp, grind =]
theorem mem_cycleAttachSet_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {U : Set V} {x : V} :
    x ∈ c.cycleAttachSet U ↔ x ∈ c.support ∧ ∃ w ∈ U, G.Adj x w := by rfl

/-- Every attachment vertex of `U` on `c` belongs to `c.support`. -/
theorem cycleAttachSet_subset_support {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (U : Set V) : c.cycleAttachSet U ⊆ {x | x ∈ c.support} := fun _ hx ↦ hx.1

/-- The underlying vertex set in `V` of a connected component `K` of `G - V(c)`. -/
def componentVerts {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' (K.supp : Set ↑({x | x ∈ c.support}ᶜ))

/-- Definitional expansion of `SimpleGraph.Walk.componentVerts`. -/
theorem componentVerts_def {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) :
    c.componentVerts K = Subtype.val '' (K.supp : Set ↑({x | x ∈ c.support}ᶜ)) := by rfl

/-- Membership characterization for `SimpleGraph.Walk.componentVerts`. -/
@[simp, grind =]
theorem mem_componentVerts_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent} {w : V} :
    w ∈ c.componentVerts K ↔
      ∃ hw : w ∉ c.support, (G.induce {x | x ∈ c.support}ᶜ).connectedComponentMk ⟨w, hw⟩ = K := by
  simp [componentVerts_def]

/-- The vertex set of any component of `G - V(c)` is disjoint from `V(c)`. -/
theorem disjoint_componentVerts_support {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) :
    Disjoint (c.componentVerts K) {x | x ∈ c.support} := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨_, hw⟩, -, rfl⟩ hmem; exact hw hmem

/-- Every connected component of `G - V(c)` has a nonempty vertex set in `V`. -/
theorem nonempty_componentVerts {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) :
    (c.componentVerts K).Nonempty :=
  K.nonempty_supp.image Subtype.val

/-- The subgraph of `G` induced on `c.componentVerts K` is preconnected. -/
theorem preconnected_induce_componentVerts {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) :
    (G.induce (c.componentVerts K)).Preconnected := by
  rintro ⟨_, ⟨a, haK, rfl⟩⟩ ⟨_, ⟨b, hbK, rfl⟩⟩
  obtain ⟨p⟩ := K.reachable_of_mem_supp haK hbK
  let f : G.induce {x | x ∈ c.support}ᶜ →g G := (Embedding.induce _).toHom
  have hsupp : ∀ z ∈ (p.map f).support, z ∈ c.componentVerts K := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    refine ⟨q, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← haK]
    exact ConnectedComponent.sound (p.reachable_of_mem_support p.start_mem_support hq).symm
  exact ⟨(p.map f).induce (c.componentVerts K) hsupp⟩

private lemma exists_path_in_disjoint_preconnected {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hpre : (G.induce U).Preconnected) {w₁ w₂ : V} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ ∀ z ∈ Q.support, z ∈ U := by
  obtain ⟨q, hq⟩ := (hpre ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩).exists_isPath
  let emb : G.induce U ↪g G := Embedding.induce U
  have hsupp : ∀ z ∈ (q.map emb.toHom).support, z ∈ U := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨y, _, rfl⟩ := hz; exact y.property
  exact ⟨q.map emb.toHom, hq.map emb.injective, hsupp⟩

section LongestCycleLemmas
variable {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}

/-- **Longest-cycle attachment successor lemma (1)**: if `c` is a longest cycle in `G` and `U` is a
preconnected vertex subset disjoint from `V(c)`, no two attachment vertices of `U` on `c` are
consecutive along `c`. -/
theorem IsCycle.cycleSucc_notMem_cycleAttachSet (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ c.support}) (hpre : (G.induce U).Preconnected) {x : V}
    (hx : x ∈ c.cycleAttachSet U) : c.cycleSucc x ∉ c.cycleAttachSet U := by
  rintro ⟨_, w₂, hw₂U, hsucc_w₂⟩
  have hlen := hc.three_le_length
  obtain ⟨hx_supp, w₁, hw₁U, hxw₁⟩ := hx
  obtain ⟨a, ha, rfl⟩ := hc.exists_getVert_eq hx_supp
  rw [hc.cycleSucc_getVert ha] at hsucc_w₂
  obtain ⟨Q, hQ, hQU⟩ := exists_path_in_disjoint_preconnected hpre hw₁U hw₂U
  let A := (hc.arc (a + 1) (c.length - 1)).copy rfl (by
    rw [show a + 1 + (c.length - 1) = a + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha])
  have hP_path : A.reverse.IsPath :=
    ((Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + 1) (c.length - 1) (by omega))).reverse
  have hPQ : A.reverse.support.Disjoint Q.support := fun z hzP hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzP
    obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hzP
    exact Set.disjoint_left.mp hdisj (hQU _ hzQ) (c.getVert_mem_support _)
  have hne_edge : s(c.getVert a, w₁) ≠ s(w₂, c.getVert ((a + 1) % c.length)) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨h1, -⟩
    · exact Set.disjoint_left.mp hdisj hw₂U (c.getVert_mem_support a)
    · exact absurd h1 (by simpa [Nat.mod_eq_of_lt ha] using (hc.adj_getVert_mod a).ne)
  let C' := Walk.cons hxw₁ (Q.append (Walk.cons hsucc_w₂.symm A.reverse.reverse))
  have hlen_le := hmax _ C'
    (hP_path.isCycle_cons_append_cons_reverse hQ hPQ hxw₁ hsucc_w₂.symm hne_edge)
  simp only [C', A, Walk.length_cons, Walk.length_append, Walk.length_reverse, Walk.length_copy,
    hc.arc_length] at hlen_le
  omega

/-- Under the hypotheses of the longest-cycle attachment successor lemma, `c` has at least one
vertex outside `c.cycleAttachSet U`. -/
theorem IsCycle.exists_mem_support_notMem_cycleAttachSet (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ c.support}) (hpre : (G.induce U).Preconnected) :
    ∃ y ∈ c.support, y ∉ c.cycleAttachSet U := by
  by_cases hu : u ∈ c.cycleAttachSet U
  · exact ⟨c.cycleSucc u, (hc.mem_support_cycleSucc_iff).mpr c.start_mem_support,
      hc.cycleSucc_notMem_cycleAttachSet hmax hdisj hpre hu⟩
  · exact ⟨u, c.start_mem_support, hu⟩

/-- **Longest-cycle attachment successor lemma (2a)**: for a longest cycle `c` and a preconnected
subset `U` disjoint from `V(c)`, the successor set `c.cycleSucc '' c.cycleAttachSet U` is an
independent set in `G`. -/
theorem IsCycle.isIndepSet_image_cycleSucc_cycleAttachSet (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ c.support}) (hpre : (G.induce U).Preconnected) :
    G.IsIndepSet (c.cycleSucc '' c.cycleAttachSet U) := by
  rintro _ ⟨xa, hxa, rfl⟩ _ ⟨xb, hxb, rfl⟩ hne hadj
  have hlen := hc.three_le_length
  obtain ⟨a, ha, rfl⟩ := hc.exists_getVert_eq hxa.1
  obtain ⟨b, hb, rfl⟩ := hc.exists_getVert_eq hxb.1
  obtain ⟨_, w₁, hw₁U, hxa_w₁⟩ := hxa
  obtain ⟨_, w₂, hw₂U, hxb_w₂⟩ := hxb
  have hxa' : c.getVert a ∈ c.cycleAttachSet U := ⟨c.getVert_mem_support a, w₁, hw₁U, hxa_w₁⟩
  have hxb' : c.getVert b ∈ c.cycleAttachSet U := ⟨c.getVert_mem_support b, w₂, hw₂U, hxb_w₂⟩
  let d := (b + c.length - a) % c.length
  have hd_lt : d < c.length := Nat.mod_lt _ (by omega)
  have hab_mod : (a + d) % c.length = b := by
    have h1 : (a + (b + c.length - a)) % c.length = b := by
      rw [show a + (b + c.length - a) = b + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb]
    simpa [d, Nat.add_mod] using h1
  have hd_ne0 : d ≠ 0 := fun hd0 ↦ by
    rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hab_mod; subst hab_mod; exact hne rfl
  have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
    have hsucc_eq : c.cycleSucc (c.getVert a) = c.getVert b := by
      rw [hc.cycleSucc_getVert ha, ← hab_mod, hd1]
    exact hc.cycleSucc_notMem_cycleAttachSet hmax hdisj hpre hxa' (hsucc_eq.symm ▸ hxb')
  have hd_ne_pred : d ≠ c.length - 1 := fun hdp ↦ by
    have hsucc_eq : c.cycleSucc (c.getVert b) = c.getVert a := by
      rw [hc.cycleSucc_getVert hb, ← hab_mod, hdp, Nat.mod_add_mod,
        show a + (c.length - 1) + 1 = a + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha]
    exact hc.cycleSucc_notMem_cycleAttachSet hmax hdisj hpre hxb' (hsucc_eq.symm ▸ hxa')
  let A₁ := (hc.arc (a + 1) (d - 1)).copy rfl
    (by rw [show a + 1 + (d - 1) = a + d by omega, hab_mod])
  let A₂ := (hc.arc (a + d + 1) (c.length - 1 - d)).copy rfl
    (by rw [show a + d + 1 + (c.length - 1 - d) = a + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha])
  have hA₁_path : A₁.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + 1) (d - 1) (by omega))
  have hA₂_path : A₂.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + d + 1) (c.length - 1 - d) (by omega))
  have hchord : G.Adj (c.getVert ((a + 1) % c.length)) (c.getVert ((a + d + 1) % c.length)) := by
    rw [hc.cycleSucc_getVert ha, hc.cycleSucc_getVert hb] at hadj
    rwa [← hab_mod, Nat.mod_add_mod] at hadj
  have hA_disj : A₁.support.Disjoint A₂.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    obtain ⟨j₁, hj₁, rfl⟩ := hc.mem_arc_support.mp hz₁
    obtain ⟨j₂, hj₂, heq⟩ := hc.mem_arc_support.mp hz₂
    have hmod_lt : ∀ k, k % c.length < c.length :=
      fun k ↦ Nat.mod_lt k (by omega)
    have hdvd : c.length ∣ ((a + d + 1 + j₂) - (a + 1 + j₁)) :=
      (Nat.modEq_iff_dvd' (by omega)).mp (hc.getVert_injOn' (hmod_lt _) (hmod_lt _) heq)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let R := Walk.cons hchord A₂
  have hR_path : R.IsPath :=
    (Walk.cons_isPath_iff hchord A₂).mpr ⟨hA₂_path, fun hmem ↦ hA_disj A₁.start_mem_support hmem⟩
  let P := A₁.reverse.append R
  have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hA₁_path.reverse, hR_path.tail, fun z hz₁ hz₂ ↦
      hA_disj (by simpa using hz₁) (by simpa [R] using hz₂)⟩
  obtain ⟨Q, hQ, hQU⟩ := exists_path_in_disjoint_preconnected hpre hw₁U hw₂U
  have hPQ : P.support.Disjoint Q.reverse.support := fun z hzP hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hzQ
    have hz_supp : z ∈ c.support := by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzP
      rcases hzP with hz₁ | hz₂
      · rw [Walk.support_copy] at hz₁
        obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₁; exact c.getVert_mem_support _
      · simp only [R, Walk.support_cons, List.mem_cons] at hz₂
        rcases hz₂ with rfl | hz₂
        · exact c.getVert_mem_support _
        · rw [Walk.support_copy] at hz₂
          obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₂; exact c.getVert_mem_support _
    exact Set.disjoint_left.mp hdisj (hQU _ hzQ) hz_supp
  have hne_edge : s(c.getVert b, w₂) ≠ s(w₁, c.getVert a) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hba, -⟩
    · exact Set.disjoint_left.mp hdisj hw₁U (c.getVert_mem_support b)
    · exact hne (congrArg c.cycleSucc hba.symm)
  let C' := Walk.cons hxb_w₂ (Q.reverse.append (Walk.cons hxa_w₁.symm P.reverse))
  have hlen_le := hmax _ C'
    (hP_path.isCycle_cons_append_cons_reverse hQ.reverse hPQ hxb_w₂ hxa_w₁.symm hne_edge)
  simp only [C', P, R, A₁, A₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
    Walk.length_copy, hc.arc_length] at hlen_le
  omega

/-- **Longest-cycle attachment successor lemma (2b)**: `|N_C(U)^+| = |N_C(U)|`. -/
theorem IsCycle.ncard_image_cycleSucc_cycleAttachSet (hc : c.IsCycle) (U : Set V) :
    (c.cycleSucc '' c.cycleAttachSet U).ncard = (c.cycleAttachSet U).ncard :=
  Set.ncard_image_of_injective _ hc.cycleSucc_injective

/-- **Longest-cycle attachment successor lemma (3a)**: no vertex `u₀ ∈ U` is adjacent in `G` to any
element of `c.cycleSucc '' c.cycleAttachSet U`. -/
theorem IsCycle.not_adj_mem_image_cycleSucc_cycleAttachSet (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ c.support}) (hpre : (G.induce U).Preconnected) {u₀ : V}
    (hu₀ : u₀ ∈ U) {y : V} (hy : y ∈ c.cycleSucc '' c.cycleAttachSet U) : ¬ G.Adj u₀ y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact fun hadj ↦ hc.cycleSucc_notMem_cycleAttachSet hmax hdisj hpre hx
    ⟨(hc.mem_support_cycleSucc_iff).mpr hx.1, u₀, hu₀, hadj.symm⟩

/-- **Longest-cycle attachment successor lemma (3b)**: for every `u₀ ∈ U`,
`insert u₀ (c.cycleSucc '' c.cycleAttachSet U)` is an independent set in `G`. -/
theorem IsCycle.isIndepSet_insert_image_cycleSucc_cycleAttachSet (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) {U : Set V}
    (hdisj : Disjoint U {x | x ∈ c.support}) (hpre : (G.induce U).Preconnected) {u₀ : V}
    (hu₀ : u₀ ∈ U) : G.IsIndepSet (insert u₀ (c.cycleSucc '' c.cycleAttachSet U)) := by
  rintro a (rfl | ha) b (rfl | hb) hab
  · exact (hab rfl).elim
  · exact hc.not_adj_mem_image_cycleSucc_cycleAttachSet hmax hdisj hpre hu₀ hb
  · exact fun h ↦ hc.not_adj_mem_image_cycleSucc_cycleAttachSet hmax hdisj hpre hu₀ ha h.symm
  · exact hc.isIndepSet_image_cycleSucc_cycleAttachSet hmax hdisj hpre ha hb hab

/-- **Longest-cycle attachment successor lemma (3c)**: for every `u₀ ∈ U` on a finite vertex type,
`insert u₀ (c.cycleSucc '' c.cycleAttachSet U)` has cardinality `(c.cycleAttachSet U).ncard + 1`. -/
theorem IsCycle.ncard_insert_image_cycleSucc_cycleAttachSet [Finite V] (hc : c.IsCycle)
    {U : Set V} (hdisj : Disjoint U {x | x ∈ c.support}) {u₀ : V} (hu₀ : u₀ ∈ U) :
    (insert u₀ (c.cycleSucc '' c.cycleAttachSet U)).ncard = (c.cycleAttachSet U).ncard + 1 := by
  have hu₀_not : u₀ ∉ c.cycleSucc '' c.cycleAttachSet U := fun ⟨x, hx, heq⟩ ↦
    Set.disjoint_left.mp hdisj hu₀ (heq ▸ (hc.mem_support_cycleSucc_iff).mpr hx.1)
  rw [Set.ncard_insert_of_notMem hu₀_not (Set.toFinite _), hc.ncard_image_cycleSucc_cycleAttachSet]

end LongestCycleLemmas

/-- Deleting the attachment set `X = c.cycleAttachSet (c.componentVerts K)` separates every vertex
`w₀ ∈ c.componentVerts K` from every cycle vertex `y ∈ V(c) \ X`. -/
theorem not_reachable_induce_compl_cycleAttachSet_componentVerts {V : Type*} {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) {w₀ y : V}
    (hw₀ : w₀ ∈ c.componentVerts K) (hy : y ∈ c.support)
    (hyX : y ∉ c.cycleAttachSet (c.componentVerts K))
    (hw₀X : w₀ ∉ c.cycleAttachSet (c.componentVerts K)) :
    ¬ (G.induce (c.cycleAttachSet (c.componentVerts K))ᶜ).Reachable ⟨w₀, hw₀X⟩ ⟨y, hyX⟩ := by
  rintro ⟨p⟩
  let emb : G.induce (c.cycleAttachSet (c.componentVerts K))ᶜ ↪g G := Embedding.induce _
  have hq_not_X : ∀ z ∈ (p.map emb.toHom).support, z ∉ c.cycleAttachSet (c.componentVerts K) := by
    intro z hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨x, _, rfl⟩ := hz; exact x.property
  let q : G.Walk w₀ y := p.map emb.toHom
  have hy_not_U : y ∉ c.componentVerts K :=
    Set.disjoint_right.mp (c.disjoint_componentVerts_support K) hy
  obtain ⟨d, hd, haU, hbU⟩ := q.exists_boundary_dart (c.componentVerts K) hw₀ hy_not_U
  have hb_not_X : d.snd ∉ c.cycleAttachSet (c.componentVerts K) :=
    hq_not_X d.snd (q.dart_snd_mem_support_of_mem_darts hd)
  by_cases hb_c : d.snd ∈ c.support
  · exact hb_not_X ⟨hb_c, d.fst, haU, d.adj.symm⟩
  · obtain ⟨ha_c, haK⟩ := mem_componentVerts_iff.mp haU
    have hadj_ind : (G.induce {x | x ∈ c.support}ᶜ).Adj ⟨d.fst, ha_c⟩ ⟨d.snd, hb_c⟩ := d.adj
    have hbK : (G.induce {x | x ∈ c.support}ᶜ).connectedComponentMk ⟨d.snd, hb_c⟩ = K :=
      haK ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_ind).symm
    exact hbU (mem_componentVerts_iff.mpr ⟨hb_c, hbK⟩)

end Walk

/-- **Chvátal–Erdős Theorem** (numerical form, 1972): every finite simple graph `G` on at least
three vertices satisfying `(G.indepNum : ℕ∞) ≤ G.vertexConnectivity` is Hamiltonian. -/
theorem isHamiltonian_of_indepNum_le_vertexConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : (G.indepNum : ℕ∞) ≤ G.vertexConnectivity) : G.IsHamiltonian := by
  classical
  by_cases htop : G = ⊤
  · exact htop ▸ isHamiltonian_top hn
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    have hconn : G.IsVertexConnected k :=
      (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.le
    have hα : G.indepNum ≤ k := by rwa [← hk_eq, Nat.cast_le] at h
    obtain ⟨a₀, b₀, hab₀, hnot₀⟩ := ne_top_iff_exists_not_adj.mp htop
    have h2_indep : G.IsIndepSet (({a₀, b₀} : Finset V) : Set V) := by
      simpa using isIndepSet_pair hnot₀
    have h2_le : 2 ≤ G.indepNum := by
      simpa [Finset.card_pair hab₀] using h2_indep.card_le_indepNum
    have hk2 : 2 ≤ k := h2_le.trans hα
    have hconn2 : G.IsVertexConnected 2 := hconn.anti (by exact_mod_cast hk2)
    obtain ⟨u₀, c₀, hc₀, -⟩ :=
      hconn2.exists_isCycle_forall_mem_support (by omega : 2 ≤ 2) (S := ∅) (by simp)
    obtain ⟨u, c, hc, hmax⟩ := exists_isCycle_forall_isCycle_length_le ⟨u₀, c₀, hc₀⟩
    by_contra hnotH
    have hex_off : ∃ w₀ : V, w₀ ∉ c.support := by
      by_contra! hall
      exact hnotH (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hall⟩
        |>.isHamiltonian)
    obtain ⟨w₀, hw₀⟩ := hex_off
    let K := (G.induce {x | x ∈ c.support}ᶜ).connectedComponentMk ⟨w₀, hw₀⟩
    let U := c.componentVerts K
    let X := c.cycleAttachSet U
    have hw₀U : w₀ ∈ U := Walk.mem_componentVerts_iff.mpr ⟨hw₀, rfl⟩
    have hdisj := c.disjoint_componentVerts_support K
    have hpre := c.preconnected_induce_componentVerts K
    obtain ⟨y, hy_supp, hyX⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj hpre
    have hw₀X : w₀ ∉ X := fun hX ↦ hw₀ hX.1
    have hnot_reach :=
      c.not_reachable_induce_compl_cycleAttachSet_componentVerts K hw₀U hy_supp hyX hw₀X
    have hk_le_X : k ≤ X.ncard := by
      by_contra! hlt
      have henc : X.encard < (k : ℕ∞) := by rw [← Set.coe_ncard_eq_encard]; exact_mod_cast hlt
      exact hnot_reach ((isVertexConnected_iff.mp hconn).2 henc ⟨w₀, hw₀X⟩ ⟨y, hyX⟩)
    let I : Set V := insert w₀ (c.cycleSucc '' X)
    have hI_indep : G.IsIndepSet (I.toFinset : Set V) := by
      simpa using hc.isIndepSet_insert_image_cycleSucc_cycleAttachSet hmax hdisj hpre hw₀U
    have hI_card : I.ncard = X.ncard + 1 :=
      hc.ncard_insert_image_cycleSucc_cycleAttachSet hdisj hw₀U
    have hle_α : I.toFinset.card ≤ G.indepNum := hI_indep.card_le_indepNum
    have hcard_eq : I.toFinset.card = I.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega

/-- **Chvátal–Erdős Theorem** (`IndepSetFree` form): for every integer `k ≥ 1`, if `G` is a finite
simple graph on at least three vertices that is `(max 2 k)`-vertex-connected and `(k + 1)`-indep-set
free, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_isVertexConnected_of_indepSetFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected (max 2 k)) (hfree : G.IndepSetFree (k + 1)) :
    G.IsHamiltonian := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have htop : G = ⊤ := eq_top_iff_forall_ne_adj.mpr fun u v huv ↦ by_contra fun hnot ↦
      hfree {u, v} ⟨by simpa using isIndepSet_pair hnot, Finset.card_pair huv⟩
    exact htop ▸ isHamiltonian_top hn
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmax : max (2 : ℕ∞) (k : ℕ∞) = (k : ℕ∞) :=
      max_eq_right (by exact_mod_cast (by omega : 2 ≤ k))
    rw [hmax] at hconn
    have hk_le : (k : ℕ∞) ≤ G.vertexConnectivity :=
      (isVertexConnected_iff_le_vertexConnectivity k).mp hconn
    have hα_le : G.indepNum ≤ k := by_contra fun hnot ↦ by
      obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨t, hts, htcard⟩ :=
        Finset.exists_subset_card_eq (s := s) (n := k + 1) (by rw [hs.card_eq]; omega)
      exact hfree t ⟨hs.isIndepSet.mono (Finset.coe_subset.mpr hts), htcard⟩
    exact isHamiltonian_of_indepNum_le_vertexConnectivity hn
      ((Nat.cast_le.mpr hα_le).trans hk_le)

end LongestCycleAndChvatalErdos

/-! ### 2. Concrete Evaluations and Separating Witnesses -/

section ConcreteWitnesses

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is `1`-tough. -/
theorem isTough_one_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsTough 1 :=
  (isHamiltonian_cycleGraph hn).isTough_one

/-- Every cycle graph `cycleGraph n` on `4 ≤ n` vertices has toughness equal to `1`. -/
theorem toughness_cycleGraph {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).toughness = 1 := by
  refine le_antisymm ?_ (coe_le_toughness_iff.mpr (isTough_one_cycleGraph (by omega)))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let v₀ : Fin (m + 4) := ⟨0, by omega⟩
  let v₁ : Fin (m + 4) := ⟨1, by omega⟩
  let v₂ : Fin (m + 4) := ⟨2, by omega⟩
  let v₃ : Fin (m + 4) := ⟨3, by omega⟩
  let S : Set (Fin (m + 4)) := {v₀, v₂}
  have hv₀₂ : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have hS_card : S.ncard = 2 := Set.ncard_pair hv₀₂
  have hv₁S : v₁ ∈ Sᶜ := by simp [S, v₀, v₁, v₂, Fin.ext_iff]
  have hv₃S : v₃ ∈ Sᶜ := by simp [S, v₀, v₂, v₃, Fin.ext_iff]
  have hiso : ((cycleGraph (m + 4)).induce Sᶜ).neighborSet ⟨v₁, hv₁S⟩ = ∅ := by
    ext ⟨w, hwS⟩
    simp only [mem_neighborSet, comap_adj, Embedding.subtype_apply, Set.mem_empty_iff_false,
      iff_false]
    intro hadj
    have hmem : w ∈ (cycleGraph (m + 2 + 2)).neighborSet v₁ := hadj
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hwS (Set.mem_insert_iff.mpr (.inl (Fin.ext (by simp [v₁, v₀]))))
    · exact hwS (Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr (Fin.ext (by
        simp [v₁, v₂, Fin.val_add_eq_ite])))))
  have hnot_reach : ¬ ((cycleGraph (m + 4)).induce Sᶜ).Reachable ⟨v₁, hv₁S⟩ ⟨v₃, hv₃S⟩ :=
    not_reachable_of_neighborSet_left_eq_empty (by simp [v₁, v₃, Fin.ext_iff]) hiso
  have hc2 : 2 ≤ Nat.card ((cycleGraph (m + 4)).induce Sᶜ).ConnectedComponent := by
    have : Nontrivial ((cycleGraph (m + 4)).induce Sᶜ).ConnectedComponent :=
      ⟨_, _, mt ConnectedComponent.exact hnot_reach⟩
    exact Finite.one_lt_card
  refine toughness_le_of_cut hc2 ?_
  rw [hS_card, one_mul]; exact_mod_cast hc2

/-- The unbalanced complete bipartite graph `K_{m, m + 1}` is `m`-vertex-connected for every
`m : ℕ`. -/
theorem isVertexConnected_completeBipartiteGraph_succ (m : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsVertexConnected m := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (show m + 1 ≤ m + (m + 1) by omega)
  · rw [← Set.coe_ncard_eq_encard, Nat.cast_lt] at hs
    have hL : (Sum.inl ⁻¹' s).ncard < Nat.card (Fin m) := by
      have hle := Set.ncard_le_ncard_of_injOn Sum.inl (Set.mapsTo_preimage _ _)
        Sum.inl_injective.injOn (Set.toFinite s)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    have hR : (Sum.inr ⁻¹' s).ncard < Nat.card (Fin (m + 1)) := by
      have hle := Set.ncard_le_ncard_of_injOn Sum.inr (Set.mapsTo_preimage _ _)
        Sum.inr_injective.injOn (Set.toFinite s)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    obtain ⟨a₀, ha₀⟩ : (Sum.inl ⁻¹' s)ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have hsum := Set.ncard_add_ncard_compl (Sum.inl ⁻¹' s); rw [hemp, Set.ncard_empty] at hsum
      omega
    obtain ⟨b₀, hb₀⟩ : (Sum.inr ⁻¹' s)ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have hsum := Set.ncard_add_ncard_compl (Sum.inr ⁻¹' s); rw [hemp, Set.ncard_empty] at hsum
      omega
    have hadj₀ : ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce sᶜ).Adj
        ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := by simp
    have hreach₀ : ∀ x : ↑sᶜ,
        ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce sᶜ).Reachable
          ⟨Sum.inl a₀, ha₀⟩ x := by
      rintro ⟨x | y, hxs⟩
      · exact hadj₀.reachable.trans (Adj.reachable (by simp))
      · exact Adj.reachable (by simp)
    exact fun x y ↦ (hreach₀ x).symm.trans (hreach₀ y)

/-- For every `m : ℕ`, the unbalanced complete bipartite graph `K_{m, m + 1}` is
`(m / (m + 1))`-tough. -/
theorem isTough_div_completeBipartiteGraph_succ (m : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsTough ((m : ℝ) / ((m : ℝ) + 1)) := by
  rw [isTough_iff]; intro S hc
  by_cases hL : ((Sum.inl ⁻¹' S)ᶜ : Set (Fin m)).Nonempty
  · by_cases hR : ((Sum.inr ⁻¹' S)ᶜ : Set (Fin (m + 1))).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hL
      obtain ⟨b₀, hb₀⟩ := hR
      have hadj₀ : ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).Adj
          ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := by simp
      have hreach₀ : ∀ x : ↑Sᶜ,
          ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).Reachable
            ⟨Sum.inl a₀, ha₀⟩ x := by
        rintro ⟨x | y, _⟩
        · exact hadj₀.reachable.trans (Adj.reachable (by simp))
        · exact Adj.reachable (by simp)
      have hpre : ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).Preconnected :=
        fun x y ↦ (hreach₀ x).symm.trans (hreach₀ y)
      have hle1 := Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
      omega
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hR
      have hR_sub : Set.range (Sum.inr : Fin (m + 1) → Fin m ⊕ Fin (m + 1)) ⊆ S := by
        rintro _ ⟨j, rfl⟩; exact Set.eq_univ_iff_forall.mp hR j
      have hS_ge : m + 1 ≤ S.ncard := by
        have hcard : (Set.range (Sum.inr : Fin (m + 1) → Fin m ⊕ Fin (m + 1))).ncard = m + 1 := by
          rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        exact hcard.symm.le.trans (Set.ncard_le_ncard hR_sub (Set.toFinite S))
      have hSc_sub : Sᶜ ⊆ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin (m + 1)) := by
        rintro (i | j) hx
        · exact ⟨i, rfl⟩
        · exact (hx (Set.eq_univ_iff_forall.mp hR j)).elim
      have hc_le : Nat.card
          ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).ConnectedComponent ≤ m := by
        have hcard : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin (m + 1))).ncard = m := by
          rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        exact (natCard_connectedComponent_le_ncard _ Sᶜ).trans
          ((Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans hcard.le)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
      have hc_real : (Nat.card
          ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).ConnectedComponent : ℝ) ≤ m :=
        by exact_mod_cast hc_le
      have hS_real : ((m : ℝ) + 1) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge
      nlinarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hL
    have hL_sub : Set.range (Sum.inl : Fin m → Fin m ⊕ Fin (m + 1)) ⊆ S := by
      rintro _ ⟨i, rfl⟩; exact Set.eq_univ_iff_forall.mp hL i
    have hS_ge : m ≤ S.ncard := by
      have hcard : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin (m + 1))).ncard = m := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact hcard.symm.le.trans (Set.ncard_le_ncard hL_sub (Set.toFinite S))
    have hSc_sub : Sᶜ ⊆ Set.range (Sum.inr : Fin (m + 1) → Fin m ⊕ Fin (m + 1)) := by
      rintro (i | j) hx
      · exact (hx (Set.eq_univ_iff_forall.mp hL i)).elim
      · exact ⟨j, rfl⟩
    have hc_le : Nat.card
        ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).ConnectedComponent ≤ m + 1 := by
      have hcard : (Set.range (Sum.inr : Fin (m + 1) → Fin m ⊕ Fin (m + 1))).ncard = m + 1 := by
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact (natCard_connectedComponent_le_ncard _ Sᶜ).trans
        ((Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans hcard.le)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
    have hc_real : (Nat.card
        ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Sᶜ).ConnectedComponent : ℝ) ≤
          (m : ℝ) + 1 := by exact_mod_cast hc_le
    have hS_real : (m : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge
    nlinarith

/-- For every `1 ≤ m`, `K_{m, m + 1}` has exact toughness `m / (m + 1)`. -/
theorem toughness_completeBipartiteGraph_succ {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin (m + 1))).toughness =
      (((m : ℝ) / ((m : ℝ) + 1) : ℝ) : EReal) := by
  refine le_antisymm ?_ (coe_le_toughness_iff.mpr (isTough_div_completeBipartiteGraph_succ m))
  let I : Set (Fin m ⊕ Fin (m + 1)) := Set.range Sum.inr
  have hI : (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsIndepSet I := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; simp
  have hI_card : I.ncard = m + 1 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc :
      Nat.card ((completeBipartiteGraph (Fin m) (Fin (m + 1))).induce Iᶜᶜ).ConnectedComponent =
        m + 1 := by
    rw [compl_compl, natCard_connectedComponent_induce_of_isIndepSet hI, hI_card]
  have hIc_card : Iᶜ.ncard = m := by
    have hsum := Set.ncard_add_ncard_compl I
    rw [hI_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at hsum
    omega
  refine toughness_le_of_cut (S := Iᶜ) (by omega) ?_
  rw [hc, hIc_card]
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  linarith [div_mul_cancel₀ (m : ℝ) hm1_ne]

/-- For `1 ≤ m`, `K_{m, m + 1}` is not `1`-tough. -/
theorem not_isTough_one_completeBipartiteGraph_succ {m : ℕ} (hm : 1 ≤ m) :
    ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsTough 1 := by
  intro ht
  let I : Set (Fin m ⊕ Fin (m + 1)) := Set.range Sum.inr
  have hI : (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsIndepSet I := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; simp
  have hI_card : I.ncard = m + 1 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle := ht.mul_ncard_le_natCard_of_isIndepSet hI (by omega)
  rw [hI_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hle
  push_cast at hle; linarith

/-- For `1 ≤ m`, `K_{m, m + 1}` is not Hamiltonian. (When `m = 0`, `K_{0, 1}` has a single vertex
and is Hamiltonian under `SimpleGraph.IsHamiltonian.of_card_eq_one`.) -/
theorem not_isHamiltonian_completeBipartiteGraph_succ {m : ℕ} (hm : 1 ≤ m) :
    ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).IsHamiltonian :=
  fun hH ↦ not_isTough_one_completeBipartiteGraph_succ hm hH.isTough_one

/-- The three-vertex path `pathGraph 3` is `(1 / 2)`-tough. -/
theorem isTough_half_pathGraph_three : (pathGraph 3).IsTough (1 / 2) := by
  rw [isTough_iff]; intro S hS
  have hle_compl := natCard_connectedComponent_le_ncard (pathGraph 3) Sᶜ
  have hsum : S.ncard + Sᶜ.ncard = 3 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.ncard_add_ncard_compl S
  have hS_ne : S ≠ ∅ := by
    rintro rfl
    have hconn : ((pathGraph 3).induce (∅ : Set (Fin 3))ᶜ).Connected :=
      (induceComplEmptyIso (pathGraph 3)).symm.connected_iff.mp (connected_pathGraph_add_one 2)
    have h1 := card_connectedComponent_eq_one_iff.mpr hconn; omega
  have hS_pos : 1 ≤ S.ncard := Nat.pos_of_ne_zero (mt (Set.ncard_eq_zero (s := S)).mp hS_ne)
  have hc_eq : Nat.card ((pathGraph 3).induce Sᶜ).ConnectedComponent = 2 := by omega
  have hSc_eq : S.ncard = 1 := by omega
  rw [hc_eq, hSc_eq]; norm_num

/-- The three-vertex path `pathGraph 3` is not complete. -/
theorem pathGraph_three_ne_top : pathGraph 3 ≠ ⊤ := by
  refine ne_top_iff_exists_not_adj.mpr ⟨0, 2, by decide, ?_⟩; rw [pathGraph_adj]; decide

/-- The three-vertex path `pathGraph 3` has toughness `1 / 2`. -/
theorem toughness_pathGraph_three : (pathGraph 3).toughness = (1 / 2 : ℝ) := by
  refine le_antisymm ?_ (coe_le_toughness_iff.mpr isTough_half_pathGraph_three)
  let I : Set (Fin 3) := {0, 2}
  have hI : (pathGraph 3).IsIndepSet I := isIndepSet_pair (by rw [pathGraph_adj]; decide)
  have hI_card : I.ncard = 2 := Set.ncard_pair (by decide)
  have hc : Nat.card ((pathGraph 3).induce Iᶜᶜ).ConnectedComponent = 2 := by
    rw [compl_compl, natCard_connectedComponent_induce_of_isIndepSet hI, hI_card]
  have hIc_card : Iᶜ.ncard = 1 := by
    have hsum := Set.ncard_add_ncard_compl I
    rw [hI_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum; omega
  refine toughness_le_of_cut (S := Iᶜ) (by omega) ?_
  rw [hc, hIc_card]; norm_num

/-- The three-vertex path `pathGraph 3` is `1`-vertex-connected. -/
theorem isVertexConnected_one_pathGraph_three : (pathGraph 3).IsVertexConnected 1 :=
  isVertexConnected_one.mpr ⟨connected_pathGraph_add_one 2, inferInstance⟩

/-- The three-vertex path `pathGraph 3` is not `2`-vertex-connected, showing that `⌈2 * t⌉₊` in
`IsTough.isVertexConnected_ceil_two_mul` cannot be strengthened to `2 * ⌈t⌉₊` for `t = 1 / 2`. -/
theorem not_isVertexConnected_two_pathGraph_three : ¬ (pathGraph 3).IsVertexConnected 2 := by
  intro hconn
  have hs : ({1} : Set (Fin 3)).encard < 2 := by simp
  have hpre := (isVertexConnected_iff.mp hconn).2 hs
  have hu : (0 : Fin 3) ∈ ({1} : Set (Fin 3))ᶜ := by decide
  have hv : (2 : Fin 3) ∈ ({1} : Set (Fin 3))ᶜ := by decide
  have hiso : ((pathGraph 3).induce ({1} : Set (Fin 3))ᶜ).neighborSet ⟨0, hu⟩ = ∅ := by
    ext ⟨w, hw⟩
    simp only [mem_neighborSet, comap_adj, Embedding.subtype_apply, pathGraph_adj,
      Set.mem_empty_iff_false, iff_false]
    intro hadj; exact hw (by simp [show w = 1 by omega])
  have hne02 : (⟨0, hu⟩ : ↑(({1} : Set (Fin 3))ᶜ)) ≠ ⟨2, hv⟩ := by simp
  exact not_reachable_of_neighborSet_left_eq_empty hne02 hiso (hpre ⟨0, hu⟩ ⟨2, hv⟩)

/-- **Chvátal's seven-vertex graph** on `Fin 7`: consists of the triangle `{0, 1, 2}`, the apex
vertex `6` joined to `{0, 1, 2, 3, 4, 5}`, and the matching `{0, 3}, {1, 4}, {2, 5}`. -/
def chvatalSevenGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u = 6 ∨ v = 6 ∨
      (u.val < 3 ∧ v.val = u.val + 3) ∨ (v.val < 3 ∧ u.val = v.val + 3))
  symm.symm _ _ h :=
    ⟨h.1.symm, by
      rcases h.2 with ⟨hu, hv⟩ | rfl | rfl | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact .inl ⟨hv, hu⟩
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (.inr ⟨hu, hv⟩)))
      · exact .inr (.inr (.inr (.inl ⟨hv, hu⟩)))⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `SimpleGraph.chvatalSevenGraph`. -/
theorem chvatalSevenGraph_def : chvatalSevenGraph = SimpleGraph.mk
    (fun u v : Fin 7 ↦ u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u = 6 ∨ v = 6 ∨
      (u.val < 3 ∧ v.val = u.val + 3) ∨ (v.val < 3 ∧ u.val = v.val + 3)))
    ⟨fun _ _ h ↦ ⟨h.1.symm, by
      rcases h.2 with ⟨hu, hv⟩ | rfl | rfl | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact .inl ⟨hv, hu⟩
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (.inr ⟨hu, hv⟩)))
      · exact .inr (.inr (.inr (.inl ⟨hv, hu⟩)))⟩⟩
    ⟨fun _ h ↦ h.1 rfl⟩ := by rfl

/-- Adjacency characterization in `SimpleGraph.chvatalSevenGraph`. -/
@[simp, grind =]
theorem chvatalSevenGraph_adj {u v : Fin 7} :
    chvatalSevenGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u = 6 ∨ v = 6 ∨
        (u.val < 3 ∧ v.val = u.val + 3) ∨ (v.val < 3 ∧ u.val = v.val + 3)) := by rfl

/-- Decidable adjacency relation on `SimpleGraph.chvatalSevenGraph`. -/
instance instDecidableRelChvatalSevenGraph : DecidableRel chvatalSevenGraph.Adj := fun u v ↦ by
  rw [chvatalSevenGraph_adj]; exact inferInstance

/-- Chvátal's seven-vertex graph is not complete. -/
theorem chvatalSevenGraph_ne_top : chvatalSevenGraph ≠ ⊤ := by
  refine ne_top_iff_exists_not_adj.mpr ⟨3, 4, by decide, ?_⟩; simp

/-- Chvátal's seven-vertex graph is `1`-tough. -/
theorem isTough_one_chvatalSevenGraph : chvatalSevenGraph.IsTough 1 := by
  classical
  rw [isTough_iff]; intro S hc; rw [one_mul]
  have h6 : (6 : Fin 7) ∈ S := by_contra fun h6 ↦ by
    have hreach6 : ∀ x : ↑Sᶜ, (chvatalSevenGraph.induce Sᶜ).Reachable ⟨6, h6⟩ x := fun x ↦
      if hx6 : x.val = 6 then (Subtype.ext hx6.symm : (⟨6, h6⟩ : ↑Sᶜ) = x) ▸ Reachable.rfl
      else Adj.reachable (chvatalSevenGraph_adj.mpr ⟨Ne.symm hx6, .inr (.inl rfl)⟩)
    have hpre : (chvatalSevenGraph.induce Sᶜ).Preconnected :=
      fun x y ↦ (hreach6 x).symm.trans (hreach6 y)
    have hle := Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
    omega
  let T : Finset (Fin 7) := {0, 1, 2}
  let A : Finset (Fin 7) := S.toFinset ∩ T
  have h6_not_A : (6 : Fin 7) ∉ A := by simp [A, T]
  have hsub_S : insert (6 : Fin 7) A ⊆ S.toFinset := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hxA
    · exact Set.mem_toFinset.mpr h6
    · exact (mem_inter.mp hxA).1
  have hA_card_S : A.card + 1 ≤ S.ncard := by
    have hle := Finset.card_le_card hsub_S
    have hS_eq : S.toFinset.card = S.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [card_insert_of_notMem h6_not_A, hS_eq] at hle; exact hle
  have hT_card : T.card = 3 := by decide
  have hA_le3 : A.card ≤ 3 := (Finset.card_le_card inter_subset_right).trans hT_card.le
  by_cases hA3 : A.card = 3
  · have hT_sub : T ⊆ S.toFinset := by
      have heq : A = T := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
      exact heq ▸ inter_subset_left
    let L : Finset (Fin 7) := {3, 4, 5}
    have hSc_sub : Sᶜ ⊆ (L : Set (Fin 7)) := fun x hxS ↦ by
      have hx_not_T : x ∉ T := fun hxT ↦ hxS (Set.mem_toFinset.mp (hT_sub hxT))
      fin_cases x <;> simp_all [T, L]
    have hL_ncard : (L : Set (Fin 7)).ncard = 3 := by rw [Set.ncard_coe_finset]; decide
    have hc_le : Nat.card (chvatalSevenGraph.induce Sᶜ).ConnectedComponent ≤ 3 :=
      (natCard_connectedComponent_le_ncard chvatalSevenGraph Sᶜ).trans
        ((Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans hL_ncard.le)
    exact_mod_cast (show Nat.card (chvatalSevenGraph.induce Sᶜ).ConnectedComponent ≤ S.ncard by
      omega)
  · have hT_diff : (T \ A).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have h3 := Finset.card_le_card (sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨t₀, ht₀_mem⟩ := hT_diff
    obtain ⟨ht₀T, ht₀_notA⟩ := mem_sdiff.mp ht₀_mem
    have ht₀S : t₀ ∈ Sᶜ := fun h_in ↦ ht₀_notA (mem_inter.mpr ⟨Set.mem_toFinset.mpr h_in, ht₀T⟩)
    have ht₀_lt : t₀.val < 3 := by
      simp only [T, mem_insert, mem_singleton] at ht₀T
      rcases ht₀T with rfl | rfl | rfl <;> decide
    let K₀ := (chvatalSevenGraph.induce Sᶜ).connectedComponentMk ⟨t₀, ht₀S⟩
    let leafOf : ↑A → Fin 7 := fun u ↦ ⟨u.val.val + 3, by
      have huT := (mem_inter.mp u.property).2
      simp only [T, mem_insert, mem_singleton] at huT
      rcases huT with h | h | h <;> simp [h]⟩
    let φ : Option ↑A → (chvatalSevenGraph.induce Sᶜ).ConnectedComponent
      | none => K₀
      | some u => if h : leafOf u ∈ Sᶜ then
          (chvatalSevenGraph.induce Sᶜ).connectedComponentMk ⟨leafOf u, h⟩ else K₀
    have hsurj : Function.Surjective φ := ConnectedComponent.ind fun ⟨v, hvS⟩ ↦ by
      have hv6 : v ≠ 6 := fun hv6 ↦ hvS (hv6 ▸ h6)
      by_cases hv_lt : v.val < 3
      · refine ⟨none, ?_⟩; dsimp [φ, K₀]
        by_cases hvt : v = t₀
        · subst hvt; rfl
        · exact ConnectedComponent.connectedComponentMk_eq_of_adj
            (chvatalSevenGraph_adj.mpr ⟨Ne.symm hvt, .inl ⟨ht₀_lt, hv_lt⟩⟩)
      · have hv_range : 3 ≤ v.val ∧ v.val < 6 := by fin_cases v <;> simp_all
        let u₀ : Fin 7 := ⟨v.val - 3, by omega⟩
        have hu₀T : u₀ ∈ T := by fin_cases v <;> simp_all [u₀, T]
        have hadj_uv : chvatalSevenGraph.Adj u₀ v := chvatalSevenGraph_adj.mpr
          ⟨by simp [u₀, Fin.ext_iff]; omega,
            .inr (.inr (.inr (.inl ⟨by dsimp [u₀]; omega, by dsimp [u₀]; omega⟩)))⟩
        by_cases hu₀S : u₀ ∈ S
        · have hu₀A : u₀ ∈ A := mem_inter.mpr ⟨Set.mem_toFinset.mpr hu₀S, hu₀T⟩
          have hleaf : leafOf ⟨u₀, hu₀A⟩ = v := Fin.ext (by dsimp [leafOf, u₀]; omega)
          refine ⟨some ⟨u₀, hu₀A⟩, ?_⟩
          dsimp [φ]; split_ifs with h
          · exact congrArg _ (Subtype.ext hleaf)
          · exact (h (hleaf ▸ hvS)).elim
        · refine ⟨none, ?_⟩; dsimp [φ, K₀]
          have h1 : (chvatalSevenGraph.induce Sᶜ).Reachable ⟨t₀, ht₀S⟩ ⟨u₀, hu₀S⟩ :=
            if htu : t₀ = u₀ then
              (Subtype.ext htu : (⟨t₀, ht₀S⟩ : ↑Sᶜ) = ⟨u₀, hu₀S⟩) ▸ Reachable.rfl
            else
              Adj.reachable
                (chvatalSevenGraph_adj.mpr ⟨htu, .inl ⟨ht₀_lt, by dsimp [u₀]; omega⟩⟩)
          exact ConnectedComponent.sound (h1.trans (Adj.reachable hadj_uv))
    have hc_le : Nat.card (chvatalSevenGraph.induce Sᶜ).ConnectedComponent ≤ A.card + 1 := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective φ hsurj
    exact_mod_cast hc_le.trans hA_card_S

/-- Chvátal's seven-vertex graph has toughness equal to `1`. -/
theorem toughness_chvatalSevenGraph : chvatalSevenGraph.toughness = 1 := by
  refine le_antisymm ?_ (coe_le_toughness_iff.mpr isTough_one_chvatalSevenGraph)
  let S₀ : Finset (Fin 7) := {0, 1, 6}
  let S : Set (Fin 7) := (S₀ : Set (Fin 7))
  have hS_card : S.ncard = 3 := by rw [Set.ncard_coe_finset]; decide
  have h2S : (2 : Fin 7) ∈ Sᶜ := by simp [S, S₀]
  have h3S : (3 : Fin 7) ∈ Sᶜ := by simp [S, S₀]
  have h4S : (4 : Fin 7) ∈ Sᶜ := by simp [S, S₀]
  have hiso3 : (chvatalSevenGraph.induce Sᶜ).neighborSet ⟨3, h3S⟩ = ∅ := by
    ext ⟨w, hw⟩; simp only [mem_neighborSet, comap_adj, Embedding.subtype_apply,
      Set.mem_empty_iff_false, iff_false]
    intro hadj; fin_cases w <;> simp_all [S, S₀]
  have hiso4 : (chvatalSevenGraph.induce Sᶜ).neighborSet ⟨4, h4S⟩ = ∅ := by
    ext ⟨w, hw⟩; simp only [mem_neighborSet, comap_adj, Embedding.subtype_apply,
      Set.mem_empty_iff_false, iff_false]
    intro hadj; fin_cases w <;> simp_all [S, S₀]
  let f : Fin 3 → (chvatalSevenGraph.induce Sᶜ).ConnectedComponent
    | 0 => (chvatalSevenGraph.induce Sᶜ).connectedComponentMk ⟨2, h2S⟩
    | 1 => (chvatalSevenGraph.induce Sᶜ).connectedComponentMk ⟨3, h3S⟩
    | 2 => (chvatalSevenGraph.induce Sᶜ).connectedComponentMk ⟨4, h4S⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hnot23 := not_reachable_of_neighborSet_left_eq_empty (v := ⟨2, h2S⟩) (by simp) hiso3
    have hnot34 := not_reachable_of_neighborSet_left_eq_empty (v := ⟨4, h4S⟩) (by simp) hiso3
    have hnot42 := not_reachable_of_neighborSet_left_eq_empty (v := ⟨2, h2S⟩) (by simp) hiso4
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hnot23 (ConnectedComponent.exact hij).symm).elim
    · exact (hnot42 (ConnectedComponent.exact hij).symm).elim
    · exact (hnot23 (ConnectedComponent.exact hij)).elim
    · rfl
    · exact (hnot34 (ConnectedComponent.exact hij)).elim
    · exact (hnot42 (ConnectedComponent.exact hij)).elim
    · exact (hnot34 (ConnectedComponent.exact hij).symm).elim
    · rfl
  have hc3 : 3 ≤ Nat.card (chvatalSevenGraph.induce Sᶜ).ConnectedComponent := by
    simpa using Nat.card_le_card_of_injective f hinj
  refine toughness_le_of_cut (S := S) (by omega) ?_
  rw [hS_card, one_mul]; exact_mod_cast hc3

/-- Chvátal's seven-vertex graph is `2`-vertex-connected. -/
theorem isVertexConnected_two_chvatalSevenGraph : chvatalSevenGraph.IsVertexConnected 2 := by
  simpa using (show chvatalSevenGraph.IsTough (1 : ℕ) from by
    simpa using isTough_one_chvatalSevenGraph).isVertexConnected_two_mul chvatalSevenGraph_ne_top

/-- Chvátal's seven-vertex graph is not Hamiltonian, demonstrating that `1`-toughness does not
imply Hamiltonicity. -/
theorem not_isHamiltonian_chvatalSevenGraph : ¬ chvatalSevenGraph.IsHamiltonian := by
  intro hH
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle 6
  have hlen : c.length = 7 := by simpa using hc.length_eq
  have hidx : ∀ v : Fin 7, 3 ≤ v.val → v.val < 6 →
      ∃ i, (i = 1 ∨ i = 6) ∧ c.getVert i = v := fun v hv3 hv6 ↦ by
    obtain ⟨i, hi, rfl⟩ := hc.isCycle.exists_getVert_eq (hc.mem_support v)
    have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; simp at hv6
    have hadj1 : chvatalSevenGraph.Adj (c.getVert i) (c.getVert (i - 1)) := by
      simpa [show i - 1 + 1 = i by omega] using
        (c.adj_getVert_succ (by omega : i - 1 < c.length)).symm
    have hadj2 : chvatalSevenGraph.Adj (c.getVert i) (c.getVert (i + 1)) := c.adj_getVert_succ hi
    have hne := hc.isCycle.getVert_sub_one_ne_getVert_add_one hi.le
    have hnb : ∀ w : Fin 7, chvatalSevenGraph.Adj (c.getVert i) w →
        w.val = (c.getVert i).val - 3 ∨ w = 6 := fun w hadj ↦ by
      rw [chvatalSevenGraph_adj] at hadj
      rcases hadj.2 with ⟨h1, _⟩ | h1 | h2 | ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact absurd (congrArg Fin.val h1) (by dsimp; omega)
      · exact .inr h2
      · omega
      · exact .inl (by omega)
    have h6_or : c.getVert (i - 1) = 6 ∨ c.getVert (i + 1) = 6 := by
      rcases hnb _ hadj1 with h1 | h1
      · rcases hnb _ hadj2 with h2 | h2
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · exact .inr h2
      · exact .inl h1
    refine ⟨i, ?_, rfl⟩
    rcases h6_or with h6_prev | h6_next
    · have := (hc.isCycle.getVert_endpoint_iff (by omega : i - 1 ≤ c.length)).mp h6_prev
      omega
    · have := (hc.isCycle.getVert_endpoint_iff (by omega : i + 1 ≤ c.length)).mp h6_next
      omega
  obtain ⟨i₃, hi₃, h₃⟩ := hidx 3 (by decide) (by decide)
  obtain ⟨i₄, hi₄, h₄⟩ := hidx 4 (by decide) (by decide)
  obtain ⟨i₅, hi₅, h₅⟩ := hidx 5 (by decide) (by decide)
  have hne34 : i₃ ≠ i₄ := fun h ↦ absurd (h₃.symm.trans (h ▸ h₄)) (by decide)
  have hne35 : i₃ ≠ i₅ := fun h ↦ absurd (h₃.symm.trans (h ▸ h₅)) (by decide)
  have hne45 : i₄ ≠ i₅ := fun h ↦ absurd (h₄.symm.trans (h ▸ h₅)) (by decide)
  omega

end ConcreteWitnesses

end SimpleGraph
