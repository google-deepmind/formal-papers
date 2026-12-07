/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterDef

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar

/-!
# Uniqueness and Effective-Attachment Monotonicity for Maximal-Span Clusters

This module proves the planar theta-curve uniqueness theorem, induced-block connectivity transfer,
and effective-attachment monotonicity for maximal-span outer clusters in a circuit graph:

* `eq_compOf_of_attach_path_in_cluster`: via `IsPlanarDrawing.isThetaTriad_of_paths` and
  `IsThetaTriad.crosscut_trichotomy`, at most one component of `InCluster G L₁ S₀ lo hi` outside
  `intervalSet L₁ lo hi` attaches to the block path `p'`.
* `isVertexConnected_two_induce_image_of_isBlock`: transfers `2`-vertex-connectivity from a block
  `B` of `G.induce U` to `G.induce (Subtype.val '' B)` via graph isomorphism invariance.
* `effectiveAttach_index_le_of_mem_path`: via `exists_mem_support_of_alternating`, when `w`
  precedes `z` along `p'`, effective `z`-attachments on `pBot` never exceed effective
  `w`-attachments.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti
open scoped unitInterval

namespace PaperLib.PlanarHamiltonian

/-! ### 1. Theta-Curve Uniqueness of Path-Attaching Cluster Components -/

section ClusterUniqueness

variable {V : Type*}

private lemma both_endpoints_attach_of_attach_path_in_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {t : V} (ht_notS : t ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (htK : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t)
    (hA2 : ∃ b ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t, b ∈ p'.support) :
    L₁[lo]'hM.lo_lt ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t ∧
    L₁[hi]'hM.hi_lt ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp only [hC_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero hL2]
  have hxy : L₁[lo]'hM.lo_lt ≠ L₁[hi]'hM.hi_lt := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := hM.lt; omega
  obtain ⟨b, hb_att, hbp'⟩ := hA2
  obtain ⟨-, y0, hy0, hby0⟩ := (mem_attachOf_iff).mp hb_att
  obtain ⟨wStar, -, hloStar, hhiStar⟩ := hM.exists_comp
  by_cases hsame : t ∈ compOf G S₀ wStar
  · rw [attachOf_eq_of_mem_compOf hsame]; exact ⟨hloStar, hhiStar⟩
  · have ht_notI : t ∉ intervalSet L₁ lo hi := fun hm ↦ by
      obtain ⟨r, _, _, hr, hrt⟩ := (mem_intervalSet_iff).mp hm
      exact ht_notS (Or.inl (hrt ▸ List.getElem_mem hr))
    obtain ⟨-, hcond⟩ := ((inCluster_iff).mp htK).resolve_left ht_notI
    rcases hcond with ⟨a, ha_att, ha_int⟩ | ⟨_, _, h1, h2⟩
    · exfalso
      obtain ⟨r, hlr, hrh, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
      obtain ⟨-, z0, hz0, haz0⟩ := (mem_attachOf_iff).mp ha_att
      obtain ⟨Rstar, -, -, hRstar_int, -⟩ := exists_path_through_comp hloStar hhiStar hxy
      obtain ⟨q_zy, hq_zy⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hz0) hy0)
      let W : G.Walk (L₁[r]'hr) (L₂.head hL2) :=
        Walk.cons haz0 ((q_zy.concat hby0.symm).append (p'.takeUntil b hbp').reverse)
      obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
        (i := lo) (j := r) (k := hi) (l := L₁.length) hlr hrh hM.hi_lt (by omega)
        (Rstar.copy (hC_L1 lo hM.lo_lt).symm (hC_L1 hi hM.hi_lt).symm)
        (W.copy (hC_L1 r hr).symm hCv1.symm)
      simp only [Walk.support_copy] at hz1 hz2
      have hzW : z = L₁[r]'hr ∨ z ∈ compOf G S₀ t ∨ z ∈ p'.support := by
        simp only [W, Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | h2
        · exact Or.inl rfl
        · rcases (Walk.mem_support_append_iff _ _).mp h2 with h3 | h4
          · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h3
            rcases h3 with hq | rfl
            · exact Or.inr (Or.inl (mem_compOf_trans hz0 ((mem_compOf_iff).mpr
                ⟨q_zy.takeUntil z hq, fun s hs ↦
                  hq_zy s (q_zy.support_takeUntil_subset_support hq hs)⟩)))
            · exact Or.inr (Or.inr hbp')
          · rw [Walk.support_reverse, List.mem_reverse] at h4
            exact Or.inr (Or.inr (p'.support_takeUntil_subset_support hbp' h4))
      rcases hzW with rfl | hzt | hzp'
      · have h1 : L₁[r]'hr = L₁[lo]'hM.lo_lt ∨ L₁[r]'hr = L₁[hi]'hM.hi_lt := by
          by_contra hne; push Not at hne
          exact (notMem_of_mem_compOf (hRstar_int _ hz1 hne.left hne.right)).right
            (Or.inl (List.getElem_mem hr))
        rcases h1 with h1 | h1 <;>
          (have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp h1; omega)
      · have hz_ne : z ≠ L₁[lo]'hM.lo_lt ∧ z ≠ L₁[hi]'hM.hi_lt :=
          ⟨fun h ↦ (notMem_of_mem_compOf hzt).right (h ▸ Or.inl (List.getElem_mem _)),
           fun h ↦ (notMem_of_mem_compOf hzt).right (h ▸ Or.inl (List.getElem_mem _))⟩
        exact hsame (mem_compOf_trans (hRstar_int z hz1 hz_ne.left hz_ne.right)
          (mem_compOf_symm hzt))
      · have h1 : z = L₁[lo]'hM.lo_lt ∨ z = L₁[hi]'hM.hi_lt := by
          by_contra hne; push Not at hne
          exact (notMem_of_mem_compOf (hRstar_int z hz1 hne.left hne.right)).right (Or.inr hzp')
        rcases h1 with rfl | rfl <;> exact hp'_disj_L1 _ hzp' (List.getElem_mem _)
    · exact ⟨h1, h2⟩

private lemma cluster_subchain_walk {G : SimpleGraph V} {C L₁ L₂ : List V}
    (hC : IsSimpleCycle G C) (hC_eq : C = L₁ ++ L₂) {lo hi : ℕ} (hlo : lo < hi)
    (hhi : hi < L₁.length) :
    ∃ P₁ : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi),
      P₁.IsPath ∧ (∀ z ∈ P₁.support, z ∈ L₁) ∧ (∀ e ∈ P₁.edges, e ∈ cycleEdgeSet C) := by
  obtain ⟨hC_nd, -, hadjC⟩ := hC
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  let L_I : List V := (L₁.drop lo).take (hi - lo + 1)
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have hLI_ne : L_I ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hLI_get : ∀ (k : ℕ) (hk : k < L_I.length), L_I[k]'hk = L₁[lo + k]'(by omega) :=
    fun k hk ↦ by simp only [L_I, List.getElem_take, List.getElem_drop]
  have hLI_nd : L_I.Nodup :=
    (hL1_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hLI_chain : IsAdjChain G L_I := fun k hk ↦ by
    rw [hLI_get k (by omega), hLI_get (k + 1) hk]
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)] using
      hadjC (lo + k) (by omega)
  have hLI_head : L_I.head hLI_ne = L₁[lo]'(hlo.trans hhi) := by
    rw [List.head_eq_getElem_zero, hLI_get 0 (by omega)]; simp only [add_zero]
  have hLI_last : L_I.getLast hLI_ne = L₁[hi]'hhi := by
    rw [List.getLast_eq_getElem, hLI_get (L_I.length - 1) (by omega)]; congr 1; omega
  refine ⟨(walkOfAdjChain L_I hLI_ne hLI_chain).copy hLI_head hLI_last,
    by rw [Walk.isPath_def, Walk.support_copy, walkOfAdjChain_support]; exact hLI_nd,
    fun z hz ↦ by
      rw [Walk.support_copy, walkOfAdjChain_support] at hz
      exact List.mem_of_mem_drop (List.mem_of_mem_take hz),
    fun e he ↦ by
      rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff] at he
      obtain ⟨k, hk, he_eq⟩ := he
      refine ⟨lo + k, by omega, ?_⟩
      have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [he_eq, hLI_get k (by omega), hLI_get (k + 1) hk]
      simp only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)]⟩

private lemma notMem_edges_endpoints_of_two_le_length {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hab : a ≠ b) (hp : p.IsPath) (h2 : 2 ≤ p.length) : s(a, b) ∉ p.edges := by
  intro hmem
  cases p with
  | nil => simp only [Walk.length_nil] at h2; omega
  | @cons _ w0 _ _ q0 =>
    cases q0 with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at h2; omega
    | @cons _ _ _ _ q1 =>
      have hnd := hp.support_nodup
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hEq | hmem'
      · rcases Sym2.eq_iff.mp hEq with ⟨_, hw0b⟩ | ⟨_, hba⟩
        · rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
          obtain ⟨-, hnw0, -⟩ := hnd
          exact hnw0 (hw0b ▸ q1.end_mem_support)
        · exact hab hba.symm
      · rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.left (Walk.fst_mem_support_of_mem_edges _ hmem')

private lemma edge_disjoint_of_inter_endpoints {G : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hV : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y)
    (hnot : s(x, y) ∉ p.edges ∨ s(x, y) ∉ q.edges) : ∀ e ∈ p.edges, e ∉ q.edges := fun e h1 h2 ↦
  Sym2.ind (fun a b h1 h2 ↦ by
    have ha := hV a (p.fst_mem_support_of_mem_edges h1) (q.fst_mem_support_of_mem_edges h2)
    have hb := hV b (p.snd_mem_support_of_mem_edges h1) (q.snd_mem_support_of_mem_edges h2)
    have hab : a ≠ b := (p.adj_of_mem_edges h1).ne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hnot.elim (· h1) (· h2)
    · exact hnot.elim (fun h ↦ h (by rwa [Sym2.eq_swap])) (fun h ↦ h (by rwa [Sym2.eq_swap]))
    · exact hab rfl) e h1 h2

private lemma theta_branch_jordan_contra {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {x y : V} (hxL1 : x ∈ L₁) (hyL1 : y ∈ L₁) (hxy : x ≠ y)
    {t₁ t₂ : V} (hdisj : ∀ z ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁,
      z ∉ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₂)
    {P₁ Pa Pb : G.Walk x y} (hP₁_path : P₁.IsPath) (hPb_path : Pb.IsPath)
    (hP₁_sub : ∀ z ∈ P₁.support, z ∈ L₁)
    (hPb_int : ∀ z ∈ Pb.support, z ≠ x → z ≠ y →
      z ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₂)
    (hV1b : ∀ z ∈ P₁.support, z ∈ Pb.support → z = x ∨ z = y)
    (hE1b : ∀ e ∈ P₁.edges, e ∉ Pb.edges)
    {m : V} (hm_supp : m ∈ Pa.support) (hmx : m ≠ x) (hmy : m ≠ y)
    (hm_comp : m ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁)
    (hA2 : ∃ b ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁, b ∈ p'.support)
    (hin : walkPath γ Pa '' Ioo (0 : I) 1 ⊆
      filledHull (range (walkPath γ P₁) ∪ range (walkPath γ Pb)) \
        (range (walkPath γ P₁) ∪ range (walkPath γ Pb))) : False := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨-, -, hdisj12⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  obtain ⟨C₁b, hC₁b, hC₁b_V, hC₁b_E⟩ := IsSimpleCycle.of_two_paths hxy hP₁_path hPb_path hV1b hE1b
  have hcurve : cycleCurve ν γ C₁b = range (walkPath γ P₁) ∪ range (walkPath γ Pb) :=
    cycleCurve_eq_range_union hCG.outer.drawing hxy hC₁b_E
  have hm_Ioo : ν m ∈ walkPath γ Pa '' Ioo (0 : I) 1 := by
    obtain ⟨s, hs⟩ := vertex_mem_range_walkPath hCG.outer.drawing Pa hm_supp
    refine ⟨s, ?_, hs⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.property with
        rfl | rfl | hsIoo
    · rw [(walkPath γ Pa).source] at hs
      exact (hmx (hCG.outer.drawing.injective_vertex hs.symm)).elim
    · rw [(walkPath γ Pa).target] at hs
      exact (hmy (hCG.outer.drawing.injective_vertex hs.symm)).elim
    · exact hsIoo
  have hm_in : ν m ∈ jordanInside (cycleCurve ν γ C₁b) := by
    rw [hcurve]; exact mem_jordanInside_iff.mpr (hin hm_Ioo)
  obtain ⟨b₁, hb₁_att, hb₁p'⟩ := hA2
  obtain ⟨-, y₁, hy₁, hb₁y₁⟩ := (mem_attachOf_iff).mp hb₁_att
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hy₁) hm_comp)
  let W : G.Walk (L₂.head hL2) m := (p'.takeUntil b₁ hb₁p').append (Walk.cons hb₁y₁ q)
  have hv1_notC : L₂.head hL2 ∉ C₁b := fun hm ↦ by
    rcases (hC₁b_V _).mp hm with h1 | h3
    · exact hdisj12 _ (hP₁_sub _ h1) _ (List.head_mem hL2) rfl
    · have hne : L₂.head hL2 ≠ x ∧ L₂.head hL2 ≠ y :=
        ⟨fun h ↦ hdisj12 _ hxL1 _ (List.head_mem hL2) h.symm,
         fun h ↦ hdisj12 _ hyL1 _ (List.head_mem hL2) h.symm⟩
      exact (notMem_of_mem_compOf (hPb_int _ h3 hne.left hne.right)).right
        (Or.inr p'.start_mem_support)
  have hv1_out : ν (L₂.head hL2) ∈ jordanOutside (cycleCurve ν γ C₁b) :=
    hCG.outer.mem_jordanOutside_of_mem_parentCycle_of_notMem hC₁b
      (hC_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)) hv1_notC
  have hm_out : ν m ∈ jordanOutside (cycleCurve ν γ C₁b) := by
    refine IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding hCG.outer.drawing hC₁b W hv1_out
      fun z hz hzC ↦ ?_
    have hz_or : z ∈ p'.support ∨ z ∈ compOf G S₀ t₁ := by
      rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
      · exact Or.inl (p'.support_takeUntil_subset_support hb₁p' h1)
      · rcases List.mem_cons.mp h2 with rfl | hq'
        · exact Or.inl hb₁p'
        · exact Or.inr (mem_compOf_trans hy₁ ((mem_compOf_iff).mpr ⟨q.takeUntil z hq', fun s hs ↦
            hq s (q.support_takeUntil_subset_support hq' hs)⟩))
    rcases (hC₁b_V z).mp hzC with hz1 | hz3
    · exact hz_or.elim (fun hzp' ↦ hp'_disj_L1 z hzp' (hP₁_sub z hz1))
        (fun hzc ↦ (notMem_of_mem_compOf hzc).right (Or.inl (hP₁_sub z hz1)))
    · rcases hz_or with hzp' | hzc
      · have hne : z ≠ x ∧ z ≠ y :=
          ⟨fun h ↦ hp'_disj_L1 z hzp' (h ▸ hxL1), fun h ↦ hp'_disj_L1 z hzp' (h ▸ hyL1)⟩
        exact (notMem_of_mem_compOf (hPb_int z hz3 hne.left hne.right)).right (Or.inr hzp')
      · have hne : z ≠ x ∧ z ≠ y :=
          ⟨fun h ↦ (notMem_of_mem_compOf hzc).right (h ▸ Or.inl hxL1),
           fun h ↦ (notMem_of_mem_compOf hzc).right (h ▸ Or.inl hyL1)⟩
        exact hdisj z hzc (hPb_int z hz3 hne.left hne.right)
  exact mem_jordanOutside_iff.mp hm_out (jordanInside_subset_filledHull _ hm_in)

/-- At most one component of `InCluster G L₁ S₀ lo hi` outside `intervalSet L₁ lo hi` has an
attachment on the block path `p'`. Proved via `IsPlanarDrawing.isThetaTriad_of_paths` and
`IsThetaTriad.crosscut_trichotomy`. -/
theorem eq_compOf_of_attach_path_in_cluster {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {t₁ t₂ : V}
    (ht₁_notS : t₁ ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (ht₂_notS : t₂ ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (ht₁K : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t₁)
    (ht₂K : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t₂)
    (hA2₁ : ∃ b₁ ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁, b₁ ∈ p'.support)
    (hA2₂ : ∃ b₂ ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₂, b₂ ∈ p'.support) :
    t₂ ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) t₁ := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  let x : V := L₁[lo]'hM.lo_lt
  let y : V := L₁[hi]'hM.hi_lt
  have hxy : x ≠ y := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := hM.lt; omega
  by_contra hne_comp
  have hdisj12 : ∀ z ∈ compOf G S₀ t₁, z ∉ compOf G S₀ t₂ := fun z hz1 hz2 ↦
    hne_comp (mem_compOf_trans hz1 (mem_compOf_symm hz2))
  obtain ⟨hx1, hy1⟩ :=
    both_endpoints_attach_of_attach_path_in_cluster hCG hL2 hC_eq hp'_disj_L1 hM ht₁_notS ht₁K hA2₁
  obtain ⟨hx2, hy2⟩ :=
    both_endpoints_attach_of_attach_path_in_cluster hCG hL2 hC_eq hp'_disj_L1 hM ht₂_notS ht₂K hA2₂
  obtain ⟨P₂, hP₂_path, hP₂_len, hP₂_int, ⟨m₁, hm₁_supp, hm₁x, hm₁y, hm₁_comp⟩⟩ :=
    exists_path_through_comp hx1 hy1 hxy
  obtain ⟨P₃, hP₃_path, hP₃_len, hP₃_int, ⟨m₂, hm₂_supp, hm₂x, hm₂y, hm₂_comp⟩⟩ :=
    exists_path_through_comp hx2 hy2 hxy
  obtain ⟨P₁, hP₁_path, hP₁_sub_L1, hP₁_edges_C⟩ :=
    cluster_subchain_walk hCG.outer.cycle hC_eq hM.lt hM.hi_lt
  have hV12 : ∀ z ∈ P₁.support, z ∈ P₂.support → z = x ∨ z = y := fun z h1 h2 ↦ by
    by_contra hne; push Not at hne
    exact (notMem_of_mem_compOf (hP₂_int z h2 hne.left hne.right)).right (Or.inl (hP₁_sub_L1 z h1))
  have hV13 : ∀ z ∈ P₁.support, z ∈ P₃.support → z = x ∨ z = y := fun z h1 h3 ↦ by
    by_contra hne; push Not at hne
    exact (notMem_of_mem_compOf (hP₃_int z h3 hne.left hne.right)).right (Or.inl (hP₁_sub_L1 z h1))
  have hV23 : ∀ z ∈ P₂.support, z ∈ P₃.support → z = x ∨ z = y := fun z h2 h3 ↦ by
    by_contra hne; push Not at hne
    exact hdisj12 z (hP₂_int z h2 hne.left hne.right) (hP₃_int z h3 hne.left hne.right)
  have hE12 := edge_disjoint_of_inter_endpoints hV12
    (Or.inr (notMem_edges_endpoints_of_two_le_length hxy hP₂_path hP₂_len))
  have hE13 := edge_disjoint_of_inter_endpoints hV13
    (Or.inr (notMem_edges_endpoints_of_two_le_length hxy hP₃_path hP₃_len))
  have hE23 := edge_disjoint_of_inter_endpoints hV23
    (Or.inl (notMem_edges_endpoints_of_two_le_length hxy hP₂_path hP₂_len))
  have htriad := IsPlanarDrawing.isThetaTriad_of_paths hCG.outer.drawing hxy hP₁_path hP₂_path
    hP₃_path hV12 hV23 hV13 hE12 hE23 hE13
  rcases htriad.crosscut_trichotomy with h2_in | h3_in | h1_in
  · exact theta_branch_jordan_contra hCG hL2 hC_eq hp'_disj_L1 (List.getElem_mem hM.lo_lt)
      (List.getElem_mem hM.hi_lt) hxy hdisj12 hP₁_path hP₃_path hP₁_sub_L1 hP₃_int hV13 hE13
      hm₁_supp hm₁x hm₁y hm₁_comp hA2₁ h2_in
  · exact theta_branch_jordan_contra hCG hL2 hC_eq hp'_disj_L1 (List.getElem_mem hM.lo_lt)
      (List.getElem_mem hM.hi_lt) hxy (fun z h2 h1 ↦ hdisj12 z h1 h2) hP₁_path hP₂_path
      hP₁_sub_L1 hP₂_int hV12 hE12 hm₂_supp hm₂x hm₂y hm₂_comp hA2₂ h3_in
  · obtain ⟨C₂₃, hC₂₃, -, hC₂₃_E⟩ := IsSimpleCycle.of_two_paths hxy hP₂_path hP₃_path hV23 hE23
    have hcurve : cycleCurve ν γ C₂₃ = range (walkPath γ P₂) ∪ range (walkPath γ P₃) :=
      cycleCurve_eq_range_union hCG.outer.drawing hxy hC₂₃_E
    let mid : I := ⟨1 / 2, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
    have hmid_in : walkPath γ P₁ mid ∈ jordanInside (cycleCurve ν γ C₂₃) := by
      rw [hcurve]; exact mem_jordanInside_iff.mpr (h1_in ⟨mid, hmid, rfl⟩)
    have hmid_C : walkPath γ P₁ mid ∈ cycleCurve ν γ C := by
      have hm_rng : walkPath γ P₁ mid ∈ range (walkPath γ P₁) := mem_range_self mid
      rw [mem_range_walkPath_iff_edges hCG.outer.drawing] at hm_rng
      rcases hm_rng with hEq | ⟨a, b, hab, he, hz⟩
      · rw [hEq]
        exact hCG.outer.cycle.vertex_mem_cycleCurve
          (hC_eq ▸ List.mem_append_left L₂ (List.getElem_mem hM.lo_lt))
      · exact edge_range_subset_cycleCurve hab (hP₁_edges_C s(a, b) he) hz
    exact disjoint_left.mp (hCG.outer.disjoint_jordanInside_parentCycle hC₂₃) hmid_in hmid_C

end ClusterUniqueness

/-! ### 2. Induced-Block Connectivity and Effective-Attachment Monotonicity -/

section ClusterReroute

variable {V : Type*}

/-- Transfer `2`-vertex-connectivity from a block `B` of `G.induce U` to
`G.induce (Subtype.val '' B)`. -/
theorem isVertexConnected_two_induce_image_of_isBlock [Finite V] {G : SimpleGraph V} {U : Set V}
    {B : Set U} (hB : (G.induce U).IsBlock B) (h3 : 3 ≤ Nat.card (Subtype.val '' B : Set V)) :
    (G.induce (Subtype.val '' B : Set V)).IsVertexConnected 2 := by
  let D : Set V := Subtype.val '' B
  let f : B → D := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : D → V) h)), fun y ↦ ?_⟩
    obtain ⟨u, huB, huy⟩ := y.property
    exact ⟨⟨u, huB⟩, Subtype.ext huy⟩
  let e : B ≃ D := Equiv.ofBijective f hf_bij
  let iso : ((G.induce U).induce B) ≃g (G.induce D) := ⟨e, fun {_ _} ↦ Iff.rfl⟩
  have h3B : 3 ≤ Nat.card B := by rwa [Nat.card_congr e]
  exact iso.isVertexConnected_iff.mpr (IsBlock.isVertexConnected_two_of_natCard hB h3B)

private lemma idxOf_le_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    {q : G.Walk a b} (hq : q.IsPath) (hc : c ∈ q.support) (hd : d ∈ (q.takeUntil c hc).support) :
    q.support.idxOf d ≤ q.support.idxOf c := by
  have hq_eq : q.support = (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
    rw [← Walk.support_append, q.take_spec hc]
  have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
    List.length_pos_of_ne_nil (Walk.support_ne_nil _)
  have hget : (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by omega) = c := by
    rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), Walk.getLast_support]
  have hc_idx : q.support.idxOf c = (q.takeUntil c hc).support.length - 1 := by
    rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
    have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
      ((q.takeUntil c hc).support.length - 1) (by omega)
    rwa [hget] at h1
  have hd_idx : q.support.idxOf d = (q.takeUntil c hc).support.idxOf d := by
    rw [hq_eq, List.idxOf_append_of_mem hd]
  rw [hd_idx, hc_idx]
  have := List.idxOf_lt_length_of_mem hd
  omega

private lemma le_idxOf_of_mem_dropUntil [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    {q : G.Walk a b} (hq : q.IsPath) (hc : c ∈ q.support) (hd : d ∈ (q.dropUntil c hc).support) :
    q.support.idxOf c ≤ q.support.idxOf d := by
  by_contra hlt'
  have hd_ne_c : d ≠ c := fun h ↦ by subst h; omega
  have hq_eq : q.support = (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
    rw [← Walk.support_append, q.take_spec hc]
  have hd_not_take : d ∉ (q.takeUntil c hc).support := fun hd_t ↦
    notMem_dropUntil_of_mem_takeUntil hq hc hd_ne_c hd_t hd
  have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
    List.length_pos_of_ne_nil (Walk.support_ne_nil _)
  have hget : (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by omega) = c := by
    rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), Walk.getLast_support]
  have hc_idx : q.support.idxOf c = (q.takeUntil c hc).support.length - 1 := by
    rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
    have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
      ((q.takeUntil c hc).support.length - 1) (by omega)
    rwa [hget] at h1
  have hd_idx : q.support.idxOf d =
      (q.takeUntil c hc).support.length + (q.dropUntil c hc).support.tail.idxOf d := by
    rw [hq_eq, List.idxOf_append_of_notMem hd_not_take]
  omega

private lemma effectiveAttach_block_contra {G : SimpleGraph V} {K K' : Set V}
    {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    {rw0 rz0 w z t : V} (hrw_ne_rz : rw0 ≠ rz0) (hrwK' : rw0 ∈ K') (hrzK' : rz0 ∈ K')
    (htw : t ≠ w) (htz : t ≠ z) {qw : G.Walk rw0 w} {qz : G.Walk rz0 z}
    (hqw_path : qw.IsPath) (hqz_path : qz.IsPath)
    (hqw_int : ∀ s ∈ qw.support, s ≠ rw0 → s ≠ w → s ∈ K ∧ s ∉ K')
    (hqz_int : ∀ s ∈ qz.support, s ≠ rz0 → s ≠ z → s ∈ K ∧ s ∉ K')
    (h1q : t ∈ qw.support) (h2q : t ∈ qz.support) : False := by
  classical
  have hK'_sub_K : ∀ s ∈ K', s ∈ K := fun s hs ↦ by
    rw [hK'_eq] at hs; obtain ⟨u0, -, rfl⟩ := hs; exact u0.property
  have hw_not_take : w ∉ (qw.takeUntil t h1q).support := fun hmem ↦
    notMem_dropUntil_of_mem_takeUntil hqw_path h1q htw.symm hmem
      (qw.dropUntil t h1q).end_mem_support
  have hz_not_take : z ∉ (qz.takeUntil t h2q).support := fun hmem ↦
    notMem_dropUntil_of_mem_takeUntil hqz_path h2q htz.symm hmem
      (qz.dropUntil t h2q).end_mem_support
  let full : G.Walk rw0 rz0 := (qw.takeUntil t h1q).append (qz.takeUntil t h2q).reverse
  have hfull_int : ∀ s ∈ full.support, s ≠ rw0 → s ≠ rz0 → s ∈ K ∧ s ∉ K' := fun s hs h1 h2 ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hs with ha | hb
    · exact hqw_int s (qw.support_takeUntil_subset_support h1q ha) h1
        (fun hEq ↦ hw_not_take (hEq ▸ ha))
    · rw [Walk.support_reverse, List.mem_reverse] at hb
      exact hqz_int s (qz.support_takeUntil_subset_support h2q hb) h2
        (fun hEq ↦ hz_not_take (hEq ▸ hb))
  have hfull_K : ∀ s ∈ full.support, s ∈ K := fun s hs ↦ by
    by_cases h1 : s = rw0
    · exact h1 ▸ hK'_sub_K rw0 hrwK'
    · by_cases h2 : s = rz0
      · exact h2 ▸ hK'_sub_K rz0 hrzK'
      · exact (hfull_int s hs h1 h2).left
  let rwK : K := ⟨rw0, hK'_sub_K rw0 hrwK'⟩
  let rzK : K := ⟨rz0, hK'_sub_K rz0 hrzK'⟩
  have hrwB : rwK ∈ B_K := by
    rw [hK'_eq] at hrwK'; obtain ⟨u0, hu0B, hu0eq⟩ := hrwK'
    have hEq : rwK = u0 := Subtype.ext hu0eq.symm; exact hEq ▸ hu0B
  have hrzB : rzK ∈ B_K := by
    rw [hK'_eq] at hrzK'; obtain ⟨u0, hu0B, hu0eq⟩ := hrzK'
    have hEq : rzK = u0 := Subtype.ext hu0eq.symm; exact hEq ▸ hu0B
  let fullK : (G.induce K).Walk rwK rzK := full.induce K hfull_K
  let pK : (G.induce K).Walk rwK rzK := fullK.bypass
  have hfullK_sup : fullK.support.map Subtype.val = full.support :=
    (Walk.support_map (Embedding.induce K).toHom fullK).symm.trans
      (congrArg Walk.support (Walk.map_induce full hfull_K))
  have hfullK_edges : fullK.edges.map (Sym2.map Subtype.val) = full.edges :=
    (Walk.edges_map (Embedding.induce K).toHom fullK).symm.trans
      (congrArg Walk.edges (Walk.map_induce full hfull_K))
  have hpK_int : ∀ s ∈ pK.support, s ≠ rwK → s ≠ rzK → s ∉ B_K := fun s hs h1 h2 hsB ↦ by
    have hs_full : s.val ∈ full.support :=
      hfullK_sup ▸ List.mem_map_of_mem (fullK.support_bypass_subset_support hs)
    exact (hfull_int s.val hs_full (fun h ↦ h1 (Subtype.ext h))
      (fun h ↦ h2 (Subtype.ext h))).right (hK'_eq ▸ ⟨s, hsB, rfl⟩)
  have hpK_len2 : 2 ≤ pK.length := by
    have hlen_aux : ∀ {a b : K} (g : (G.induce K).Walk a b),
        a = rwK → b = rzK → (∀ e ∈ g.edges, e ∈ fullK.edges) → 2 ≤ g.length := by
      intro a b g ha hb hedges
      cases g with
      | nil => exact (hrw_ne_rz (congrArg Subtype.val (ha.symm.trans hb))).elim
      | @cons _ c _ _ r =>
        cases r with
        | nil =>
          subst ha; subst hb
          have he_mem : s(rwK, rzK) ∈ fullK.edges := hedges _ List.mem_cons_self
          have hpair : Sym2.map Subtype.val s(rwK, rzK) = s(rw0, rz0) := rfl
          have he_G : s(rw0, rz0) ∈ full.edges :=
            hfullK_edges ▸ hpair ▸ List.mem_map_of_mem he_mem
          rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he_G
          rcases he_G with h1 | h2
          · have hrz_in := Walk.snd_mem_support_of_mem_edges _ h1
            exact ((hqw_int rz0 (qw.support_takeUntil_subset_support h1q hrz_in) hrw_ne_rz.symm
              (fun hEq ↦ hw_not_take (hEq ▸ hrz_in))).right hrzK').elim
          · have hrw_in := Walk.fst_mem_support_of_mem_edges _ h2
            exact ((hqz_int rw0 (qz.support_takeUntil_subset_support h2q hrw_in) hrw_ne_rz
              (fun hEq ↦ hz_not_take (hEq ▸ hrw_in))).right hrwK').elim
        | cons _ _ => simp only [Walk.length_cons]; omega
    exact hlen_aux pK rfl rfl (fun _ he ↦ fullK.edges_bypass_subset_edges he)
  exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB_K hrwB hrzB pK fullK.bypass_isPath
    hpK_len2 hpK_int

/-- Effective attachments on `pBot` are antitone with respect to vertex order along `p'`: if `w`
precedes `z` on the simple path `p' : G.Walk v₁ u`, then any effective attachment `r_w` of `w`
(at index `i` on `pBot`) and any effective attachment `r_z` of `z` (at index `j` on `pBot`)
satisfy `j ≤ i`. -/
lemma effectiveAttach_index_le_of_mem_path [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K K' : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K) (hK_disj_p' : ∀ t ∈ K, t ∉ p'.support)
    {pBot : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi)}
    (hpBot_path : pBot.IsPath) (hpBot_sub : ∀ t ∈ pBot.support, t ∈ K')
    {w z : V} (hw : w ∈ p'.support) (hz : z ∈ p'.support)
    (hwz_ord : p'.support.idxOf w < p'.support.idxOf z)
    {i j : ℕ} (hi_lt : i < pBot.support.length) (hj_lt : j < pBot.support.length)
    (hqw : ∃ q : G.Walk (pBot.support[i]'hi_lt) w,
      ∀ t ∈ q.support, t ≠ pBot.support[i]'hi_lt → t ≠ w → t ∈ K ∧ t ∉ K')
    (hqz : ∃ q : G.Walk (pBot.support[j]'hj_lt) z,
      ∀ t ∈ q.support, t ≠ pBot.support[j]'hj_lt → t ≠ z → t ∈ K ∧ t ∉ K') :
    j ≤ i := by
  by_contra hij
  obtain ⟨qw0, hqw0_int⟩ := hqw; obtain ⟨qz0, hqz0_int⟩ := hqz
  let qw := qw0.bypass; let qz := qz0.bypass
  have hqw_int : ∀ t ∈ qw.support, t ≠ pBot.support[i]'hi_lt → t ≠ w → t ∈ K ∧ t ∉ K' :=
    fun t ht h1 h2 ↦ hqw0_int t (qw0.support_bypass_subset_support ht) h1 h2
  have hqz_int : ∀ t ∈ qz.support, t ≠ pBot.support[j]'hj_lt → t ≠ z → t ∈ K ∧ t ∉ K' :=
    fun t ht h1 h2 ↦ hqz0_int t (qz0.support_bypass_subset_support ht) h1 h2
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp only [hC_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero hL2]
  obtain ⟨idx_u, hidx_u_lt, hu_eq⟩ := List.mem_iff_getElem.mp huL2
  have hidx_u_pos : 0 < idx_u := by
    by_contra h0; have hz0 : idx_u = 0 := by omega
    subst idx_u; exact hu_ne_v1 (hu_eq.symm.trans (List.head_eq_getElem_zero hL2).symm)
  have hCu : C[L₁.length + idx_u]'(by omega) = u := by
    simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      hu_eq]
  let rw0 := pBot.support[i]'hi_lt; let rz0 := pBot.support[j]'hj_lt
  have hrw_mem : rw0 ∈ pBot.support := List.getElem_mem hi_lt
  have hrz_mem : rz0 ∈ pBot.support := List.getElem_mem hj_lt
  have hrw_ne_rz : rw0 ≠ rz0 := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hpBot_path.support_nodup).mp hEq; omega
  let W₁ := ((pBot.takeUntil rw0 hrw_mem).append qw).append (p'.takeUntil w hw).reverse
  let W₂ := (((pBot.dropUntil rz0 hrz_mem).reverse).append qz).append (p'.dropUntil z hz)
  obtain ⟨t, ht1, ht2⟩ := hCG.outer.exists_mem_support_of_alternating
    (i := lo) (j := hi) (k := L₁.length) (l := L₁.length + idx_u) hlo hhi (by omega) (by omega)
    (W₁.copy (hC_L1 lo (hlo.trans hhi)).symm hCv1.symm) (W₂.copy (hC_L1 hi hhi).symm hCu.symm)
  simp only [Walk.support_copy] at ht1 ht2
  have hK'_sub_K : ∀ s ∈ K', s ∈ K := fun s hs ↦ by
    rw [hK'_eq] at hs; obtain ⟨u0, -, rfl⟩ := hs; exact u0.property
  have hsplit1 : t ∈ (pBot.takeUntil rw0 hrw_mem).support ∨
      (t ∈ qw.support ∧ t ∈ K ∧ t ∉ K') ∨ t ∈ (p'.takeUntil w hw).support := by
    rcases (Walk.mem_support_append_iff _ _).mp ht1 with h12 | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12 with h1 | h2
      · exact Or.inl h1
      · by_cases htrw : t = rw0
        · exact Or.inl (htrw ▸ (pBot.takeUntil rw0 hrw_mem).end_mem_support)
        · by_cases htw : t = w
          · exact Or.inr (Or.inr (htw ▸ (p'.takeUntil w hw).end_mem_support))
          · exact Or.inr (Or.inl ⟨h2, hqw_int t h2 htrw htw⟩)
    · rw [Walk.support_reverse, List.mem_reverse] at h3; exact Or.inr (Or.inr h3)
  have hsplit2 : t ∈ (pBot.dropUntil rz0 hrz_mem).support ∨
      (t ∈ qz.support ∧ t ∈ K ∧ t ∉ K') ∨ t ∈ (p'.dropUntil z hz).support := by
    rcases (Walk.mem_support_append_iff _ _).mp ht2 with h12 | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12 with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact Or.inl h1
      · by_cases htrz : t = rz0
        · exact Or.inl (htrz ▸ (pBot.dropUntil rz0 hrz_mem).start_mem_support)
        · by_cases htz : t = z
          · exact Or.inr (Or.inr (htz ▸ (p'.dropUntil z hz).start_mem_support))
          · exact Or.inr (Or.inl ⟨h2, hqz_int t h2 htrz htz⟩)
    · exact Or.inr (Or.inr h3)
  rcases hsplit1 with h1K' | ⟨h1q, h1K, h1notK'⟩ | h1p' <;>
    rcases hsplit2 with h2K' | ⟨h2q, h2K, h2notK'⟩ | h2p'
  · have hi1 := idxOf_le_of_mem_takeUntil hpBot_path hrw_mem h1K'
    have hj2 := le_idxOf_of_mem_dropUntil hpBot_path hrz_mem h2K'
    have hirw : pBot.support.idxOf rw0 = i :=
      List.Nodup.idxOf_getElem hpBot_path.support_nodup i hi_lt
    have hjrz : pBot.support.idxOf rz0 = j :=
      List.Nodup.idxOf_getElem hpBot_path.support_nodup j hj_lt
    omega
  · exact h2notK' (hpBot_sub t (pBot.support_takeUntil_subset_support hrw_mem h1K'))
  · exact hK_disj_p' t (hK'_sub_K t (hpBot_sub t (pBot.support_takeUntil_subset_support hrw_mem
      h1K'))) (p'.support_dropUntil_subset_support hz h2p')
  · exact h1notK' (hpBot_sub t (pBot.support_dropUntil_subset_support hrz_mem h2K'))
  · exact effectiveAttach_block_contra hB_K hK'_eq hrw_ne_rz (hpBot_sub rw0 hrw_mem)
      (hpBot_sub rz0 hrz_mem) (fun (h : t = w) ↦ hK_disj_p' t h1K (h ▸ hw))
      (fun (h : t = z) ↦ hK_disj_p' t h1K (h ▸ hz)) qw0.bypass_isPath qz0.bypass_isPath hqw_int
      hqz_int h1q h2q
  · exact hK_disj_p' t h1K (p'.support_dropUntil_subset_support hz h2p')
  · exact hK_disj_p' t (hK'_sub_K t (hpBot_sub t (pBot.support_dropUntil_subset_support hrz_mem
      h2K'))) (p'.support_takeUntil_subset_support hw h1p')
  · exact hK_disj_p' t h2K (p'.support_takeUntil_subset_support hw h1p')
  · have hi1 := idxOf_le_of_mem_takeUntil hp'_path hw h1p'
    have hj2 := le_idxOf_of_mem_dropUntil hp'_path hz h2p'
    omega

end ClusterReroute

end PaperLib.PlanarHamiltonian
