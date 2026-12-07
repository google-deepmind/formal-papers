/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterDef

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockComponents
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterReroute

/-!
# Block Decomposition and Planar Boundary Structure of a Maximal-Span Cluster

Given a maximal `L₁`-span `[lo, hi]` (`IsMaxSpan G L₁ S₀ lo hi`) in a circuit graph
`(G, ν, γ, C)` with canonical outer split `C = L₁ ++ L₂`, this module extracts the geometric
structure of the unique block `B_K` of `G.induce K` containing the outer subchain `L₁[lo..hi]`:

* `exists_first_exit_walk`: extracts the first exit edge of any walk leaving a subset `D`.
* `exists_walk_in_block_avoiding`: transfers walks inside `K` avoiding `S` into a walk inside
  the induced block subgraph `G.induce K'`.
* `subsingleton_attach_block_induce`: every component of `(G.induce K) - B_K` has at most one
  attachment in `B_K`.
* `exists_cluster_block_decomp`: extracts the induced circuit graph `(K', C_K)`, its subchain
  split `(C_bot, pTopK', pBotK', pBot)` along `L₁[lo..hi]`, the planar no-reentry property on
  `pBot`, and the unique pendant cut-vertex property for every vertex of `K \ K'`.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

section ClusterBlock

variable {V : Type*}

/-- First exit of a walk from a vertex subset `D`: if `g : G.Walk u b` starts inside `D` and ends
outside `D`, there is a prefix `g₁ : G.Walk u x₀` staying inside `D` with `x₀` adjacent to some
`y₀ ∉ D` (and every vertex of `g₁` lies in `g.support` and differs from `b`). -/
lemma exists_first_exit_walk {G : SimpleGraph V} (D : Set V) {u b : V}
    (g : G.Walk u b) (hu : u ∈ D) (hb : b ∉ D) :
    ∃ (x₀ y₀ : V) (g₁ : G.Walk u x₀),
      x₀ ∈ D ∧ y₀ ∉ D ∧ G.Adj x₀ y₀ ∧
      (∀ t ∈ g₁.support, t ∈ D ∧ t ∈ g.support ∧ t ≠ b) := by
  classical
  induction g with
  | nil => exact (hb hu).elim
  | @cons u1 u2 b1 h12 g' ih =>
    by_cases hu2 : u2 ∈ D
    · obtain ⟨x₀, y₀, g₁, hx₀, hy₀, hadj, hg₁⟩ := ih hu2 hb
      refine ⟨x₀, y₀, Walk.cons h12 g₁, hx₀, hy₀, hadj, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hu, List.mem_cons_self, fun hEq ↦ hb (hEq ▸ hu)⟩
      · obtain ⟨htD, htg', htb1⟩ := hg₁ t ht'
        exact ⟨htD, List.mem_cons_of_mem u1 htg', htb1⟩
    · refine ⟨u1, u2, Walk.nil, hu, hu2, h12, fun t ht ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at ht
      exact ⟨ht ▸ hu, ht ▸ List.mem_cons_self, fun hEq ↦ hb (hEq ▸ ht ▸ hu)⟩

/-- If `B_K` is a block of `G.induce K`, any walk in `G` between two vertices of `K' = val '' B_K`
that stays inside `K` and avoids a set `S` can be replaced by a walk in `G.induce K'` avoiding
`Subtype.val ⁻¹' S`. -/
lemma exists_walk_in_block_avoiding {G : SimpleGraph V} {K K' S : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    {a b : V} (haK' : a ∈ K') (hbK' : b ∈ K') (q : G.Walk a b)
    (hqK : ∀ t ∈ q.support, t ∈ K) (hqS : ∀ t ∈ q.support, t ∉ S) :
    ∃ r : (G.induce K').Walk ⟨a, haK'⟩ ⟨b, hbK'⟩, ∀ t ∈ r.support, t.val ∉ S := by
  have ha_BK : (⟨a, hqK a q.start_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at haK'; obtain ⟨u, huB, hua⟩ := haK'
    have hEq : (⟨a, hqK a q.start_mem_support⟩ : K) = u := Subtype.ext hua.symm
    exact hEq ▸ huB
  have hb_BK : (⟨b, hqK b q.end_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at hbK'; obtain ⟨u, huB, hub⟩ := hbK'
    have hEq : (⟨b, hqK b q.end_mem_support⟩ : K) = u := Subtype.ext hub.symm
    exact hEq ▸ huB
  obtain ⟨rK, hrK⟩ := IsBlock.exists_walk_inside_of_walk hB_K ha_BK hb_BK (q.induce K hqK)
  have hqK_sup : (q.induce K hqK).support.map Subtype.val = q.support :=
    (Walk.support_map (Embedding.induce K).toHom (q.induce K hqK)).symm.trans
      (congrArg Walk.support (Walk.map_induce q hqK))
  let rG : G.Walk a b := rK.map (Embedding.induce K).toHom
  have hrG_sup : rG.support = rK.support.map Subtype.val :=
    Walk.support_map (Embedding.induce K).toHom rK
  have hrG_in : ∀ t ∈ rG.support, t ∈ K' := fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hrG_sup ▸ ht)
    exact hK'_eq ▸ ⟨u, (hrK u hu).left, rfl⟩
  let r : (G.induce K').Walk ⟨a, haK'⟩ ⟨b, hbK'⟩ :=
    (rG.induce K' hrG_in).copy (Subtype.ext rfl) (Subtype.ext rfl)
  have hr_sup : (rG.induce K' hrG_in).support.map Subtype.val = rK.support.map Subtype.val :=
    ((Walk.support_map (Embedding.induce K').toHom (rG.induce K' hrG_in)).symm.trans
      (congrArg Walk.support (Walk.map_induce rG hrG_in))).trans hrG_sup
  refine ⟨r, fun t ht ↦ ?_⟩
  rw [Walk.support_copy] at ht
  obtain ⟨u, hu, hut⟩ := List.mem_map.mp (hr_sup ▸ List.mem_map_of_mem ht)
  exact hut ▸ hqS u.val (hqK_sup ▸ List.mem_map_of_mem (hrK u hu).right)

private lemma bypass_length_ge_two_of_induce_comp [DecidableEq V] {G : SimpleGraph V} {K : Set V}
    {B_K : Set K} {w a b y₁ y₂ : K} (haB : a ∈ B_K) (hbB : b ∈ B_K) (hab : a ≠ b)
    (hy₁ : y₁ ∈ compOf (G.induce K) B_K w) (hy₂ : y₂ ∈ compOf (G.induce K) B_K w)
    (hay₁ : (G.induce K).Adj a y₁) (hby₂ : (G.induce K).Adj b y₂)
    (q : (G.induce K).Walk y₁ y₂) (hq : ∀ z ∈ q.support, z ∉ B_K) :
    2 ≤ (Walk.cons hay₁ (q.concat hby₂.symm)).bypass.length := by
  let full : (G.induce K).Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  have haux : ∀ {u v : K} (g : (G.induce K).Walk u v),
      u = a → v = b → (∀ e ∈ g.edges, e ∈ full.edges) → 2 ≤ g.length := by
    intro u v g hu hv hedges
    cases g with
    | nil => exact (hab (hu.symm.trans hv)).elim
    | @cons _ c _ _ r =>
      cases r with
      | nil =>
        subst u; subst v
        have he_mem : s(a, b) ∈ full.edges := hedges _ List.mem_cons_self
        simp only [full, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with hEq | hmem_q | hEq
        · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact ((notMem_of_mem_compOf hy₁).right (h2 ▸ hbB)).elim
          · exact ((notMem_of_mem_compOf hy₁).right (h1 ▸ haB)).elim
        · exact (hq a (q.fst_mem_support_of_mem_edges hmem_q) haB).elim
        · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact ((notMem_of_mem_compOf hy₂).right (h1 ▸ haB)).elim
          · exact ((notMem_of_mem_compOf hy₂).right (h2 ▸ hbB)).elim
      | cons _ _ => simp only [Walk.length_cons]; omega
  exact haux full.bypass rfl rfl (fun _ he ↦ full.edges_bypass_subset_edges he)

/-- A component of `(G.induce K) - B_K` has at most one attachment in `B_K` (by
`no_external_path_of_isBlock`). -/
lemma subsingleton_attach_block_induce {G : SimpleGraph V} {K : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) {w : K} :
    (attachOf (G.induce K) B_K w).Subsingleton := by
  classical
  intro a ha b hb
  by_contra hab
  obtain ⟨haB, y₁, hy₁, hay₁⟩ := (mem_attachOf_iff).mp ha
  obtain ⟨hbB, y₂, hy₂, hby₂⟩ := (mem_attachOf_iff).mp hb
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hy₁) hy₂)
  let full : (G.induce K).Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  have hp_int : ∀ z ∈ full.bypass.support, z ≠ a → z ≠ b → z ∉ B_K := fun z hz hza hzb ↦ by
    have hz_full := full.support_bypass_subset_support hz
    simp only [full, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hz_full
    rcases hz_full with rfl | hzq | rfl
    · exact (hza rfl).elim
    · exact hq z hzq
    · exact (hzb rfl).elim
  exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB_K haB hbB full.bypass
    full.bypass_isPath (bypass_length_ge_two_of_induce_comp haB hbB hab hy₁ hy₂ hay₁ hby₂ q hq)
    hp_int

private lemma notMem_edges_endpoints_of_ge_two {G : SimpleGraph V} {a b : V} {g : G.Walk a b}
    (hab : a ≠ b) (hg : g.IsPath) (h2 : 2 ≤ g.length) : s(a, b) ∉ g.edges := by
  intro hmem
  cases g with
  | nil => simp only [Walk.length_nil] at h2; omega
  | @cons _ w0 _ _ q0 =>
    cases q0 with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at h2; omega
    | @cons _ _ _ _ q1 =>
      have hnd := hg.support_nodup
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hEq | hmem'
      · rcases Sym2.eq_iff.mp hEq with ⟨_, hw0v⟩ | ⟨_, hvu⟩
        · rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
          obtain ⟨-, hnw0, -⟩ := hnd
          exact hnw0 (hw0v ▸ q1.end_mem_support)
        · exact hab hvu.symm
      · rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.left (Walk.fst_mem_support_of_mem_edges _ hmem')

/-- Build the outer-arc subpath `p_I : G.Walk L₁[lo] L₁[hi]` along
`(L₁.drop lo).take (hi - lo + 1)`, recording its simplicity, vertex set `intervalSet L₁ lo hi`,
and first edge `s(L₁[lo], L₁[lo + 1])`. -/
private lemma cluster_interval_path {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi < L₁.length) :
    let L_I : List V := (L₁.drop lo).take (hi - lo + 1)
    ∃ p_I : G.Walk (L₁[lo]'(lt_trans hlo hhi)) (L₁[hi]'hhi),
      p_I.support = L_I ∧ p_I.IsPath ∧
      (∀ z, z ∈ L_I ↔ z ∈ intervalSet L₁ lo hi) ∧
      G.Adj (L₁[lo]'(lt_trans hlo hhi)) (L₁[lo + 1]'(by omega)) ∧
      s(L₁[lo]'(lt_trans hlo hhi), L₁[lo + 1]'(by omega)) ∈ p_I.edges := by
  intro L_I
  obtain ⟨hC_nd, -, hadjC⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have hLI_ne : L_I ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hLI_get : ∀ (k : ℕ) (hk : k < L_I.length), L_I[k]'hk = L₁[lo + k]'(by omega) :=
    fun k hk ↦ by simp only [L_I, List.getElem_take, List.getElem_drop]
  have hLI_chain : IsAdjChain G L_I := fun k hk ↦ by
    rw [hLI_get k (by omega), hLI_get (k + 1) hk]
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)] using
      hadjC (lo + k) (by omega)
  have hLI_head : L_I.head hLI_ne = L₁[lo]'(lt_trans hlo hhi) := by
    rw [List.head_eq_getElem_zero, hLI_get 0 (by omega)]; simp only [add_zero]
  have hLI_last : L_I.getLast hLI_ne = L₁[hi]'hhi := by
    rw [List.getLast_eq_getElem, hLI_get (L_I.length - 1) (by omega)]; congr 1; omega
  let p_I : G.Walk (L₁[lo]'(lt_trans hlo hhi)) (L₁[hi]'hhi) :=
    (walkOfAdjChain L_I hLI_ne hLI_chain).copy hLI_head hLI_last
  have hpI_supp : p_I.support = L_I := by rw [Walk.support_copy, walkOfAdjChain_support]
  refine ⟨p_I, hpI_supp, by
    rw [Walk.isPath_def, hpI_supp]
    exact (hL1_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
    fun z ↦ ⟨fun hz ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      exact (mem_intervalSet_iff).mpr ⟨lo + k, by omega, by omega, by omega, (hLI_get k hk).symm⟩,
    fun hz ↦ by
      obtain ⟨j, hlj, hjh, _, rfl⟩ := (mem_intervalSet_iff).mp hz
      refine List.mem_iff_getElem.mpr ⟨j - lo, by omega, ?_⟩
      rw [hLI_get (j - lo) (by omega)]; congr 1; omega⟩, ?_, ?_⟩
  · have h := hLI_chain 0 (by omega); rwa [hLI_get 0 (by omega), hLI_get 1 (by omega)] at h
  · rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
    refine ⟨0, by omega, ?_⟩
    rw [hLI_get 0 (by omega), hLI_get 1 (by omega)]; simp only [add_zero]

private lemma cluster_cycle_in_block {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {S₀ : Set V}
    (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi : ℕ} (hM : IsMaxSpan G L₁ S₀ lo hi) :
    let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
    ∃ (B_K : Set K) (mStar : V),
      (G.induce K).IsBlock B_K ∧
      (∀ z ∈ intervalSet L₁ lo hi, z ∈ Subtype.val '' B_K) ∧
      mStar ∈ Subtype.val '' B_K ∧
      mStar ≠ L₁[lo]'hM.lo_lt ∧ mStar ≠ L₁[hi]'hM.hi_lt := by
  classical
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  let x := L₁[lo]'hM.lo_lt; let y := L₁[hi]'hM.hi_lt
  have hlo := hM.lt; have hhi := hM.hi_lt
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hxy : x ≠ y := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
  obtain ⟨p_I, hpI_supp, hpI_path, hLI_iff, hadj01_G, he01_pI⟩ :=
    cluster_interval_path hCG hC_eq hlo hhi
  obtain ⟨wStar, -, hloStar, hhiStar⟩ := hM.exists_comp
  obtain ⟨Rstar, hRstar_path, hRstar_len, hRstar_int, ⟨mStar, hmStar_supp, hmStar_x, hmStar_y,
      -⟩⟩ := exists_path_through_comp hloStar hhiStar hxy
  have hpI_K : ∀ t ∈ p_I.support, t ∈ K := fun t ht ↦
    mem_inCluster_of_mem_intervalSet ((hLI_iff t).mp (hpI_supp ▸ ht))
  have hRstar_K : ∀ t ∈ Rstar.support, t ∈ K := fun t ht ↦ by
    by_cases htx : t = x
    · exact mem_inCluster_of_mem_intervalSet (htx ▸ getElem_mem_intervalSet le_rfl (le_of_lt hlo) _)
    · by_cases hty : t = y
      · exact mem_inCluster_of_mem_intervalSet (hty ▸ getElem_mem_intervalSet (le_of_lt hlo)
          le_rfl _)
      · have htc := hRstar_int t ht htx hty
        have hatt := attachOf_eq_of_mem_compOf htc
        exact (inCluster_iff).mpr (Or.inr ⟨(notMem_of_mem_compOf htc).right,
          Or.inr ⟨hM.lo_lt, hhi, hatt ▸ hloStar, hatt ▸ hhiStar⟩⟩)
  have hxK : x ∈ K := hpI_K x p_I.start_mem_support
  have h1K : L₁[lo + 1]'(by omega) ∈ K :=
    mem_inCluster_of_mem_intervalSet (getElem_mem_intervalSet (by omega) (by omega) _)
  have hadj01 : (G.induce K).Adj ⟨x, hxK⟩ ⟨L₁[lo + 1]'(by omega), h1K⟩ := hadj01_G
  obtain ⟨B_K, ⟨hB_K, h01B⟩, -⟩ := hadj01.existsUnique_isBlock_superset_pair
  let pIK := p_I.induce K hpI_K; let RstarK := Rstar.induce K hRstar_K
  have hpIK_sup : pIK.support.map Subtype.val = p_I.support :=
    (Walk.support_map (Embedding.induce K).toHom pIK).symm.trans
      (congrArg Walk.support (Walk.map_induce p_I hpI_K))
  have hRstarK_sup : RstarK.support.map Subtype.val = Rstar.support :=
    (Walk.support_map (Embedding.induce K).toHom RstarK).symm.trans
      (congrArg Walk.support (Walk.map_induce Rstar hRstar_K))
  have hpIK_edges : pIK.edges.map (Sym2.map Subtype.val) = p_I.edges :=
    (Walk.edges_map (Embedding.induce K).toHom pIK).symm.trans
      (congrArg Walk.edges (Walk.map_induce p_I hpI_K))
  have hRstarK_edges : RstarK.edges.map (Sym2.map Subtype.val) = Rstar.edges :=
    (Walk.edges_map (Embedding.induce K).toHom RstarK).symm.trans
      (congrArg Walk.edges (Walk.map_induce Rstar hRstar_K))
  have hVdisj : ∀ z ∈ pIK.support, z ∈ RstarK.support →
      z = ⟨x, hxK⟩ ∨ z = ⟨y, hpI_K y p_I.end_mem_support⟩ := fun z h1 h2 ↦ by
    by_contra hne; push Not at hne
    obtain ⟨j, _, _, hj, hzj⟩ := (mem_intervalSet_iff).mp
      ((hLI_iff z.val).mp (hpI_supp ▸ hpIK_sup ▸ List.mem_map_of_mem h1))
    exact (notMem_of_mem_compOf (hRstar_int z.val (hRstarK_sup ▸ List.mem_map_of_mem h2)
      (fun h ↦ hne.left (Subtype.ext h)) (fun h ↦ hne.right (Subtype.ext h)))).right
      (hL1_sub z.val (hzj ▸ List.getElem_mem hj))
  have hEdisj : ∀ e ∈ pIK.edges, e ∉ RstarK.edges := fun e h1 h2 ↦
    Sym2.ind (fun a b h1 h2 ↦ by
      have ha := hVdisj a (pIK.fst_mem_support_of_mem_edges h1)
        (RstarK.fst_mem_support_of_mem_edges h2)
      have hb := hVdisj b (pIK.snd_mem_support_of_mem_edges h1)
        (RstarK.snd_mem_support_of_mem_edges h2)
      have hpair : Sym2.map Subtype.val s(a, b) = s(a.val, b.val) := rfl
      have he_R : s(a.val, b.val) ∈ Rstar.edges :=
        hRstarK_edges ▸ hpair ▸ List.mem_map_of_mem h2
      have hnot_xy := notMem_edges_endpoints_of_ge_two hxy hRstar_path hRstar_len
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (pIK.adj_of_mem_edges h1).ne rfl
      · exact hnot_xy he_R
      · exact hnot_xy (by rwa [Sym2.eq_swap])
      · exact (pIK.adj_of_mem_edges h1).ne rfl) e h1 h2
  have hpIK_path : pIK.IsPath := by
    rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val (hpIK_sup ▸ hpI_path.support_nodup)
  have hRstarK_path : RstarK.IsPath := by
    rw [Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val (hRstarK_sup ▸ hRstar_path.support_nodup)
  obtain ⟨C_star, hC_star, hCstar_V, hCstar_E⟩ :=
    IsSimpleCycle.of_two_paths (fun h ↦ hxy (congrArg Subtype.val h)) hpIK_path hRstarK_path
      hVdisj hEdisj
  have he01_in : s(⟨x, hxK⟩, ⟨L₁[lo + 1]'(by omega), h1K⟩) ∈ cycleEdgeSet C_star := by
    refine (hCstar_E _).mpr (Or.inl ?_)
    obtain ⟨eK, heK, heK_eq⟩ := List.mem_map.mp (hpIK_edges.symm ▸ he01_pI)
    have hEq : eK = s(⟨x, hxK⟩, ⟨L₁[lo + 1]'(by omega), h1K⟩) :=
      Sym2.map.injective Subtype.val_injective heK_eq
    exact hEq ▸ heK
  have hall_BK := IsSimpleCycle.subset_isBlock_of_mem_edge hB_K hC_star (h01B (Or.inl rfl))
    (h01B (Or.inr rfl)) he01_in
  refine ⟨B_K, mStar, hB_K, fun z hzI ↦ ?_, ?_, hmStar_x, hmStar_y⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hpIK_sup.symm ▸ hpI_supp ▸ (hLI_iff z).mpr hzI)
    exact ⟨u, hall_BK u ((hCstar_V u).mpr (Or.inl hu)), rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hRstarK_sup.symm ▸ hmStar_supp)
    exact ⟨u, hall_BK u ((hCstar_V u).mpr (Or.inr hu)), rfl⟩

private lemma cluster_block_exterior_reach {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {B_K : Set ({t | InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t} : Set V)}
    (hB_K : (G.induce
      {t | InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t}).IsBlock B_K)
    (hxK' : L₁[lo]'hM.lo_lt ∈ Subtype.val '' B_K) :
    ∀ z : V, z ∉ Subtype.val '' B_K →
      ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support, t ∉ Subtype.val '' B_K := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  let K' : Set V := Subtype.val '' B_K
  have hK'_sub_K : ∀ t ∈ K', t ∈ K := fun t ⟨u0, _, hut⟩ ↦ hut ▸ u0.property
  have hK_disj_p' : ∀ t ∈ K, t ∉ p'.support := fun t htK htp' ↦ by
    rcases (inCluster_iff).mp htK with hI | ⟨ht_notS, -⟩
    · obtain ⟨j, _, _, hj, rfl⟩ := (mem_intervalSet_iff).mp hI
      exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  have hv1_notK : L₂.head hL2 ∉ K := fun h ↦ hK_disj_p' _ h p'.start_mem_support
  have hreach_K := reach_compl_cluster hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM
  intro z hzK'
  by_cases hzK : z ∈ K
  · let zK : K := ⟨z, hzK⟩
    have hz_notBK : zK ∉ B_K := fun h ↦ hzK' ⟨zK, h, rfl⟩
    have hss_att := subsingleton_attach_block_induce hB_K (w := zK)
    have hex_out : ∃ t ∈ compOf (G.induce K) B_K zK, ∃ b : V, b ∉ K ∧ G.Adj t.val b := by
      by_contra hno; push Not at hno
      have hex_c : ∃ c : V, c ≠ z ∧ c ≠ L₂.head hL2 ∧
          ∀ a ∈ attachOf (G.induce K) B_K zK, a.val = c := by
        by_cases hne : (attachOf (G.induce K) B_K zK).Nonempty
        · obtain ⟨a0, ha0⟩ := hne
          exact ⟨a0.val, fun hEq ↦ hzK' (hEq ▸ ⟨a0, ((mem_attachOf_iff).mp ha0).left, rfl⟩),
            fun hEq ↦ hv1_notK (hEq ▸ a0.property),
            fun a ha ↦ congrArg Subtype.val (hss_att ha ha0)⟩
        · exact ⟨L₁[lo]'hM.lo_lt, fun hEq ↦ hzK' (hEq ▸ hxK'),
            fun hEq ↦ hv1_notK (hEq ▸ hK'_sub_K _ hxK'), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
      obtain ⟨c, hcz, hcv1, hall_c⟩ := hex_c
      obtain ⟨q, hqc⟩ := hCG.exists_walk_notMem hcz.symm hcv1.symm
      let Q_V : Set V := Subtype.val '' compOf (G.induce K) B_K zK
      have hzQ : z ∈ Q_V := ⟨zK, self_mem_compOf hz_notBK, rfl⟩
      have hv1_notQ : L₂.head hL2 ∉ Q_V := fun ⟨t, _, ht⟩ ↦ hv1_notK (ht ▸ t.property)
      obtain ⟨b1, hb1_att, hb1q⟩ := exists_mem_attachOf_of_walk (S := Q_Vᶜ) (fun h ↦ h hzQ)
        hv1_notQ q
      obtain ⟨hb1Q, y1, hy1_comp, hb1y1⟩ := (mem_attachOf_iff).mp hb1_att
      obtain ⟨y1K, hy1K_Q, rfl⟩ : y1 ∈ Q_V := of_not_not (notMem_of_mem_compOf hy1_comp).right
      have hb1K : b1 ∈ K := by
        by_contra hb1_notK; exact hno y1K hy1K_Q b1 hb1_notK hb1y1.symm
      have hb1_BK : (⟨b1, hb1K⟩ : K) ∈ B_K := by
        by_contra hb1_notBK
        exact hb1Q ⟨⟨b1, hb1K⟩, mem_compOf_of_adj hy1K_Q hb1y1.symm hb1_notBK, rfl⟩
      have hb1_attK : (⟨b1, hb1K⟩ : K) ∈ attachOf (G.induce K) B_K zK :=
        (mem_attachOf_iff).mpr ⟨hb1_BK, y1K, hy1K_Q, hb1y1⟩
      exact hqc (hall_c ⟨b1, hb1K⟩ hb1_attK ▸ hb1q)
    obtain ⟨t, htQ, b, hb_notK, htb⟩ := hex_out
    obtain ⟨q_v1b, hq_v1b⟩ := hreach_K b hb_notK
    obtain ⟨q_tz, hq_tz⟩ := (mem_compOf_iff).mp (mem_compOf_symm htQ)
    let q_tzG : G.Walk t.val z := q_tz.map (Embedding.induce K).toHom
    have hqtz_sup : q_tzG.support = q_tz.support.map Subtype.val :=
      Walk.support_map (Embedding.induce K).toHom q_tz
    refine ⟨q_v1b.append (Walk.cons htb.symm q_tzG), fun s hs ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp hs with h1 | h2
    · exact fun hsK' ↦ hq_v1b s h1 (hK'_sub_K s hsK')
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact fun hsK' ↦ hb_notK (hK'_sub_K _ hsK')
      · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp (hqtz_sup ▸ h3)
        exact fun ⟨u1, hu1B, hu1eq⟩ ↦ by
          have hEq : u0 = u1 := Subtype.ext hu1eq.symm; exact hq_tz u0 hu0 (hEq ▸ hu1B)
  · obtain ⟨q, hq⟩ := hreach_K z hzK
    exact ⟨q, fun t ht htK' ↦ hq t ht (hK'_sub_K t htK')⟩

private lemma cluster_rotate_split_and_edges {G : SimpleGraph V} {C L₁ L₂ : List V}
    (hC_eq : C = L₁ ++ L₂) {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K' : Set V} {C_K : List K'} {x y : V} {pTop pBot : G.Walk x y}
    {aK bK : K'} {pTopK' pBotK' : (G.induce K').Walk aK bK}
    (hhead : (Embedding.induce (G := G) K').toHom aK = x)
    (hlast : (Embedding.induce (G := G) K').toHom bK = y)
    (hpTop_eq : pTop = (pTopK'.map (Embedding.induce K').toHom).copy hhead hlast)
    (hpBot_eq : pBot = (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast)
    (hCK_covE : ∀ e, e ∈ cycleEdgeSet C_K ↔ e ∈ pTopK'.edges ∨ e ∈ pBotK'.edges) :
    let L_I := (L₁.drop lo).take (hi - lo + 1)
    let C_out := C.drop (hi + 1) ++ C.take lo
    C.rotate (hi + 1) = C_out ++ L_I ∧
    (∀ e : Sym2 V, e ∈ cycleEdgeSet (C_K.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges) := by
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  let L_I := (L₁.drop lo).take (hi - lo + 1)
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have htake : C.take (hi + 1) = C.take lo ++ L_I := by
    rw [hC_eq, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    refine List.ext_getElem (by
      simp only [List.length_take, List.length_append, hLI_len]; omega) fun i hi1 _ ↦ ?_
    rw [List.length_take] at hi1
    have hlen_t : (L₁.take lo).length = lo := List.length_take_of_le (by omega)
    by_cases hilt : i < lo
    · rw [List.getElem_take, List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_take, List.getElem_append_right (by omega)]
      simp only [hlen_t, L_I, List.getElem_take, List.getElem_drop]; congr 1; omega
  have hrot : C.rotate (hi + 1) = (C.drop (hi + 1) ++ C.take lo) ++ L_I := by
    simp only [List.rotate_eq_drop_append_take (by omega : hi + 1 ≤ C.length), htake,
      List.append_assoc]
  refine ⟨hrot, fun e ↦ ?_⟩
  have hmap_CE : cycleEdgeSet (C_K.map Subtype.val) = Sym2.map Subtype.val '' cycleEdgeSet C_K := by
    ext e0; constructor
    · rintro ⟨i, hi', rfl⟩; rw [List.length_map] at hi'
      refine ⟨s(C_K[i]'hi', C_K[(i + 1) % C_K.length]'(Nat.mod_lt _ (by omega))), ⟨i, hi', rfl⟩, ?_⟩
      simp only [List.getElem_map, List.length_map]; rfl
    · rintro ⟨eK, ⟨i, hi', rfl⟩, rfl⟩
      refine ⟨i, by rw [List.length_map]; exact hi', ?_⟩
      simp only [List.getElem_map, List.length_map]; rfl
  rw [hmap_CE]
  constructor
  · rintro ⟨eK, heK, rfl⟩
    rcases (hCK_covE eK).mp heK with h1 | h2
    · left; rw [hpTop_eq, Walk.edges_copy, Walk.edges_map]; exact List.mem_map.mpr ⟨eK, h1, rfl⟩
    · right; rw [hpBot_eq, Walk.edges_copy, Walk.edges_map]; exact List.mem_map.mpr ⟨eK, h2, rfl⟩
  · rintro (h1 | h2)
    · rw [hpTop_eq, Walk.edges_copy, Walk.edges_map, List.mem_map] at h1
      obtain ⟨eK, heK, rfl⟩ := h1; exact ⟨eK, (hCK_covE eK).mpr (Or.inl heK), rfl⟩
    · rw [hpBot_eq, Walk.edges_copy, Walk.edges_map, List.mem_map] at h2
      obtain ⟨eK, heK, rfl⟩ := h2; exact ⟨eK, (hCK_covE eK).mpr (Or.inr heK), rfl⟩

private lemma cluster_block_no_reentry {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {K' : Set V}
    (hK'_sub_K : ∀ t ∈ K', InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t)
    (hv1_notK' : L₂.head hL2 ∉ K')
    (hreach_K' : ∀ z : V, z ∉ K' → ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support, t ∉ K')
    {C_K : List K'} (hCG_K' : IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_K)
    (hCK_out : ∀ z : V, z ∉ K' → ν z ∈ jordanOutside (cycleCurve ν γ (C_K.map Subtype.val)))
    {aK bK : K'} {pTopK' pBotK' : (G.induce K').Walk aK bK}
    (hhead : (Embedding.induce (G := G) K').toHom aK = L₁[lo]'hM.lo_lt)
    (hlast : (Embedding.induce (G := G) K').toHom bK = L₁[hi]'hM.hi_lt)
    (hpTop_supp : ((pTopK'.map (Embedding.induce K').toHom).copy hhead hlast).support =
      (L₁.drop lo).take (hi - lo + 1))
    (hK'_inter : ∀ x, x ∈ pTopK'.support → x ∈ pBotK'.support → x = aK ∨ x = bK)
    (hCK_covE : ∀ e, e ∈ cycleEdgeSet C_K ↔ e ∈ pTopK'.edges ∨ e ∈ pBotK'.edges) :
    ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r →
      r ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support := by
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let L_I := (L₁.drop lo).take (hi - lo + 1)
  let C_out := C.drop (hi + 1) ++ C.take lo
  let pTop := (pTopK'.map (Embedding.induce K').toHom).copy hhead hlast
  let pBot := (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast
  have hlo := hM.lt; have hhi := hM.hi_lt
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  obtain ⟨hCrot_eq, hCB_edges⟩ :=
    cluster_rotate_split_and_edges hC_eq hlo hhi hhead hlast rfl rfl hCK_covE
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have hLI_ne : L_I ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hLI_head : L_I.head hLI_ne = L₁[lo]'hM.lo_lt := by
    rw [List.head_eq_getElem_zero]; simp only [L_I, List.getElem_take, List.getElem_drop, add_zero]
  have hLI_last : L_I.getLast hLI_ne = L₁[hi]'hhi := by
    rw [List.getLast_eq_getElem]; simp only [L_I, List.getElem_take, List.getElem_drop, hLI_len]
    congr 1; omega
  have hCout_ne : C_out ≠ [] := List.ne_nil_of_length_pos (by
    simp only [C_out, List.length_append, List.length_drop, List.length_take]; omega)
  have hCout_out : ∀ z ∈ C_out, z ∉ K' := fun z hz hzK' ↦ by
    have hzC : z ∈ C := (List.mem_append.mp hz).elim List.mem_of_mem_drop List.mem_of_mem_take
    rcases (inCluster_iff).mp (hK'_sub_K z hzK') with hI | ⟨hz_notS, hcond⟩
    · obtain ⟨j, hlj, hjh, hj, rfl⟩ := (mem_intervalSet_iff).mp hI
      have hLI_mem : L₁[j]'hj ∈ L_I := by
        refine List.mem_iff_getElem.mpr ⟨j - lo, by omega, ?_⟩
        simp only [L_I, List.getElem_take, List.getElem_drop]; congr 1; omega
      have hnd_rot : (C.rotate (hi + 1)).Nodup := List.nodup_rotate.mpr hC_nd
      rw [hCrot_eq, List.nodup_append] at hnd_rot
      exact hnd_rot.right.right _ hz _ hLI_mem rfl
    · have hA1 : ∃ a ∈ attachOf G S₀ z, a ∈ L₁ := by
        rcases hcond with ⟨a, ha, ha_int⟩ | ⟨hlo', _, hlo_a, _⟩
        · obtain ⟨r, _, _, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
          exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
        · exact ⟨L₁[lo]'hlo', hlo_a, List.getElem_mem hlo'⟩
      exact disjoint_cycle_of_attach_outerArc hCG hL2 hC_eq hp'_disj_L1 hv2_mem hA1
        z (self_mem_compOf hz_notS) hzC
  have hconn_out : (G.induce (K'ᶜ : Set V)).Connected := by
    have : Nonempty (K'ᶜ : Set V) := ⟨⟨L₂.head hL2, hv1_notK'⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    obtain ⟨qa, hqa⟩ := hreach_K' a.val a.property
    obtain ⟨qb, hqb⟩ := hreach_K' b.val b.property
    exact ⟨(qa.reverse.induce (K'ᶜ : Set V) fun t ht ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at ht; exact hqa t ht).append
      (qb.induce (K'ᶜ : Set V) hqb)⟩
  have hpBot_sub : ∀ t ∈ pBot.support, t ∈ K' := fun t ht ↦ by
    simp only [pBot, Walk.support_copy, Walk.support_map, List.mem_map] at ht
    obtain ⟨a, -, rfl⟩ := ht; exact a.property
  exact (hCG.rotate (hi + 1)).outer.planar_no_reentry hCG_K'.outer hCK_out hCrot_eq hCout_ne hLI_ne
    hCout_out hLI_head hLI_last hpTop_supp hpBot_sub (fun t h1 h2 ↦ by
      simp only [Walk.support_copy, Walk.support_map, List.mem_map] at h1 h2
      obtain ⟨a1, ha1, rfl⟩ := h1; obtain ⟨a2, ha2, ha12⟩ := h2
      have hEq : a1 = a2 := Subtype.ext ha12.symm
      rcases hK'_inter a1 ha1 (hEq ▸ ha2) with rfl | rfl
      · exact Or.inl hhead
      · exact Or.inr hlast) hCB_edges hconn_out

private lemma cluster_pendant_cut_ne_endpoint {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    (hL1_nd : L₁.Nodup) {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {B_K : Set ({t | InCluster G L₁ S₀ lo hi t} : Set V)}
    (hB_K : (G.induce {t | InCluster G L₁ S₀ lo hi t}).IsBlock B_K)
    (hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ Subtype.val '' B_K)
    {t : V} (htK : InCluster G L₁ S₀ lo hi t) (ht_notK' : t ∉ Subtype.val '' B_K)
    (ht_cond : (∃ a ∈ attachOf G S₀ t, a ∈ intervalIntSet L₁ lo hi) ∨
      (∃ (hlo' : lo < L₁.length) (hhi' : hi < L₁.length),
        L₁[lo]'hlo' ∈ attachOf G S₀ t ∧ L₁[hi]'hhi' ∈ attachOf G S₀ t))
    {rK : ({z | InCluster G L₁ S₀ lo hi z} : Set V)}
    (hrK : rK ∈ attachOf (G.induce {z | InCluster G L₁ S₀ lo hi z}) B_K ⟨t, htK⟩)
    {c : V} (hcS : c ∈ S₀) (hc_xy : c = L₁[lo]'(hlo.trans hhi) ∨ c = L₁[hi]'hhi) :
    rK.val ≠ c := by
  classical
  let K : Set V := {z | InCluster G L₁ S₀ lo hi z}
  let tK : K := ⟨t, htK⟩
  have ht_notBK : tK ∉ B_K := fun h ↦ ht_notK' ⟨tK, h, rfl⟩
  have hss := subsingleton_attach_block_induce hB_K (w := tK)
  intro hEq
  have hcomp_in_Q : ∀ z ∈ compOf G S₀ t, z ∈ Subtype.val '' compOf (G.induce K) B_K tK := by
    intro z hz
    obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hz
    have hq_K : ∀ s ∈ q.support, s ∈ K := fun s hs ↦ by
      have hs_c : s ∈ compOf G S₀ t := (mem_compOf_iff).mpr
        ⟨q.takeUntil s hs, fun w hw ↦ hq w (q.support_takeUntil_subset_support hs hw)⟩
      have hatt := attachOf_eq_of_mem_compOf hs_c
      exact (inCluster_iff).mpr (Or.inr ⟨(notMem_of_mem_compOf hs_c).right, by rwa [hatt]⟩)
    have hqK_sup : (q.induce K hq_K).support.map Subtype.val = q.support :=
      (Walk.support_map (Embedding.induce K).toHom (q.induce K hq_K)).symm.trans
        (congrArg Walk.support (Walk.map_induce q hq_K))
    refine ⟨⟨z, hq_K z q.end_mem_support⟩, (mem_compOf_iff).mpr
      ⟨q.induce K hq_K, fun s hs hsB ↦ ?_⟩, rfl⟩
    obtain ⟨aK, haK, haK_q⟩ := exists_mem_attachOf_of_walk ht_notBK hsB
      ((q.induce K hq_K).takeUntil s hs)
    have ha_supp : aK.val ∈ q.support :=
      hqK_sup ▸ List.mem_map_of_mem ((q.induce K hq_K).support_takeUntil_subset_support hs haK_q)
    exact hq aK.val ha_supp (hss haK hrK ▸ hEq ▸ hcS)
  have hall_eq_c : ∀ a ∈ attachOf G S₀ t, a ∈ intervalSet L₁ lo hi → a = c := fun a ha haI ↦ by
    obtain ⟨-, y1, hy1, hay1⟩ := (mem_attachOf_iff).mp ha
    obtain ⟨y1K, hy1K_Q, rfl⟩ := hcomp_in_Q y1 hy1
    have haK : a ∈ K := mem_inCluster_of_mem_intervalSet haI
    have haBK : (⟨a, haK⟩ : K) ∈ B_K := by
      obtain ⟨u, huB, hua⟩ := hI_sub_K' a haI
      have hEq' : (⟨a, haK⟩ : K) = u := Subtype.ext hua.symm; exact hEq' ▸ huB
    have ha_att : (⟨a, haK⟩ : K) ∈ attachOf (G.induce K) B_K tK :=
      (mem_attachOf_iff).mpr ⟨haBK, y1K, hy1K_Q, hay1⟩
    exact (congrArg Subtype.val (hss ha_att hrK)).trans hEq
  rcases ht_cond with ⟨a, ha, ha_int⟩ | ⟨_, _, hlo_a, hhi_a⟩
  · obtain ⟨r, hlr, hrh, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
    have ha_eq := hall_eq_c (L₁[r]'hr) ha (getElem_mem_intervalSet (le_of_lt hlr) (le_of_lt hrh) hr)
    rcases hc_xy with rfl | rfl <;>
      (have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp ha_eq; omega)
  · have hx_eq := hall_eq_c _ hlo_a (getElem_mem_intervalSet le_rfl (le_of_lt hlo) (hlo.trans hhi))
    have hy_eq := hall_eq_c _ hhi_a (getElem_mem_intervalSet (le_of_lt hlo) le_rfl hhi)
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp (hx_eq.trans hy_eq.symm); omega

private lemma cluster_pendant_unique_cut {G : SimpleGraph V} {L₁ : List V} {S₀ : Set V}
    (hL1_nd : L₁.Nodup) (hL1_sub : ∀ z ∈ L₁, z ∈ S₀) {lo hi : ℕ} (hlo : lo < hi)
    (hhi : hi < L₁.length) {B_K : Set ({t | InCluster G L₁ S₀ lo hi t} : Set V)}
    (hB_K : (G.induce {t | InCluster G L₁ S₀ lo hi t}).IsBlock B_K)
    (hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ Subtype.val '' B_K)
    {pBot : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi)}
    (hno_reentry : ∀ b : V, b ∉ Subtype.val '' B_K → ∀ r ∈ Subtype.val '' B_K,
      G.Adj b r → r ∈ pBot.support)
    {t : V} (htK : InCluster G L₁ S₀ lo hi t) (ht_notK' : t ∉ Subtype.val '' B_K) :
    ∃ r : V, r ∈ pBot.support ∧ r ≠ L₁[lo]'(hlo.trans hhi) ∧ r ≠ L₁[hi]'hhi ∧
      (∀ a ∈ attachOf (G.induce {z | InCluster G L₁ S₀ lo hi z}) B_K ⟨t, htK⟩, a.val = r) ∧
      ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r →
        InCluster G L₁ S₀ lo hi s ∧ s ∉ Subtype.val '' B_K := by
  classical
  let K : Set V := {z | InCluster G L₁ S₀ lo hi z}
  let K' : Set V := Subtype.val '' B_K
  let tK : K := ⟨t, htK⟩
  have ht_notBK : tK ∉ B_K := fun h ↦ ht_notK' ⟨tK, h, rfl⟩
  have ht_notI : t ∉ intervalSet L₁ lo hi := fun h ↦ ht_notK' (hI_sub_K' t h)
  obtain ⟨ht_notS, ht_cond⟩ := ((inCluster_iff).mp htK).resolve_left ht_notI
  have hss := subsingleton_attach_block_induce hB_K (w := tK)
  have hex_att : (attachOf (G.induce K) B_K tK).Nonempty := by
    have hex_aI : ∃ a ∈ attachOf G S₀ t, a ∈ intervalSet L₁ lo hi := by
      rcases ht_cond with ⟨a, ha, ha_int⟩ | ⟨_, _, hlo_a, _⟩
      · exact ⟨a, ha, intervalIntSet_subset_intervalSet ha_int⟩
      · exact ⟨L₁[lo]'(hlo.trans hhi), hlo_a, getElem_mem_intervalSet le_rfl (le_of_lt hlo) _⟩
    obtain ⟨a, ha_att, haI⟩ := hex_aI
    obtain ⟨-, y0, hy0, hay0⟩ := (mem_attachOf_iff).mp ha_att
    obtain ⟨q0, hq0⟩ := (mem_compOf_iff).mp hy0
    let q_ta : G.Walk t a := q0.concat hay0.symm
    have hq_K : ∀ s ∈ q_ta.support, s ∈ K := fun s hs ↦ by
      simp only [q_ta, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
      rcases hs with hsq | rfl
      · have hs_comp : s ∈ compOf G S₀ t := (mem_compOf_iff).mpr
          ⟨q0.takeUntil s hsq, fun z hz ↦ hq0 z (q0.support_takeUntil_subset_support hsq hz)⟩
        exact inCluster_of_mem_compOf hL1_sub hs_comp htK
      · exact mem_inCluster_of_mem_intervalSet haI
    have ha_BK : (⟨a, hq_K a q_ta.end_mem_support⟩ : K) ∈ B_K := by
      obtain ⟨u, huB, hua⟩ := hI_sub_K' a haI
      have hEq : (⟨a, hq_K a q_ta.end_mem_support⟩ : K) = u := Subtype.ext hua.symm
      exact hEq ▸ huB
    obtain ⟨rK, hrK, -⟩ := exists_mem_attachOf_of_walk ht_notBK ha_BK (q_ta.induce K hq_K)
    exact ⟨rK, hrK⟩
  obtain ⟨rK, hrK⟩ := hex_att
  obtain ⟨hrK_B, yK, hyK_comp, hrKyK⟩ := (mem_attachOf_iff).mp hrK
  have hyK_notK' : yK.val ∉ K' := fun ⟨u, huB, huy⟩ ↦ by
    have hEq : yK = u := Subtype.ext huy.symm
    exact (notMem_of_mem_compOf hyK_comp).right (hEq ▸ huB)
  have hr_pBot := hno_reentry yK.val hyK_notK' rK.val ⟨rK, hrK_B, rfl⟩ hrKyK.symm
  have hr_ne_x := cluster_pendant_cut_ne_endpoint hL1_nd hlo hhi hB_K hI_sub_K' htK ht_notK'
    ht_cond hrK (hL1_sub _ (List.getElem_mem _)) (Or.inl rfl)
  have hr_ne_y := cluster_pendant_cut_ne_endpoint hL1_nd hlo hhi hB_K hI_sub_K' htK ht_notK'
    ht_cond hrK (hL1_sub _ (List.getElem_mem _)) (Or.inr rfl)
  obtain ⟨q_yt, hq_yt⟩ := (mem_compOf_iff).mp (mem_compOf_symm hyK_comp)
  let q_rtG : G.Walk yK.val t := q_yt.map (Embedding.induce K).toHom
  have hqrt_sup : q_rtG.support = q_yt.support.map Subtype.val :=
    Walk.support_map (Embedding.induce K).toHom q_yt
  refine ⟨rK.val, hr_pBot, hr_ne_x, hr_ne_y, fun a ha ↦ congrArg Subtype.val (hss ha hrK),
    Walk.cons hrKyK q_rtG, fun s hs hsr ↦ ?_⟩
  rcases List.mem_cons.mp hs with h1 | h2
  · exact (hsr h1).elim
  · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp (hqrt_sup ▸ h2)
    exact ⟨u0.property, fun ⟨u1, hu1B, hu1eq⟩ ↦ by
      have hEq : u0 = u1 := Subtype.ext hu1eq.symm; exact hq_yt u0 hu0 (hEq ▸ hu1B)⟩

/-- Lift the interval sub-list `(L₁.drop lo).take (hi - lo + 1)` into `K'` as a simple subchain
of `C_K`, recording its vertex inclusion, edge inclusion, and endpoint values. -/
private lemma cluster_lift_interval_subchain {C L₁ L₂ : List V}
    (hC_nd : C.Nodup) (hC_eq : C = L₁ ++ L₂) {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K' : Set V} (hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ K') {C_K : List K'}
    (hCK_vert : ∀ z : K', z.val ∈ C → z ∈ C_K)
    (hCK_edge : ∀ a b : K', s(a.val, b.val) ∈ cycleEdgeSet C → s(a, b) ∈ cycleEdgeSet C_K) :
    let L_I := (L₁.drop lo).take (hi - lo + 1)
    ∃ (A_K' : List K') (hAK'_ne : A_K' ≠ []),
      A_K'.map Subtype.val = L_I ∧ 2 ≤ A_K'.length ∧ A_K'.Nodup ∧
      (∀ a ∈ A_K', a ∈ C_K) ∧
      (∀ (k : ℕ) (hk : k + 1 < A_K'.length),
        s(A_K'[k]'(by omega), A_K'[k + 1]'hk) ∈ cycleEdgeSet C_K) ∧
      (A_K'.head hAK'_ne).val = L₁[lo]'(lt_trans hlo hhi) ∧
      (A_K'.getLast hAK'_ne).val = L₁[hi]'hhi := by
  intro L_I
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp only [hC_eq, List.getElem_append_left hr]
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have hLI_get : ∀ (k : ℕ) (hk : k < L_I.length), L_I[k]'hk = L₁[lo + k]'(by omega) :=
    fun k hk ↦ by simp only [L_I, List.getElem_take, List.getElem_drop]
  have hLI_in_I : ∀ z ∈ L_I, z ∈ intervalSet L₁ lo hi := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    exact (mem_intervalSet_iff).mpr ⟨lo + k, by omega, by omega, by omega, (hLI_get k hk).symm⟩
  let A_K' : List K' := L_I.pmap (fun a ha ↦ ⟨a, hI_sub_K' a (hLI_in_I a ha)⟩) (fun _ h ↦ h)
  have hAK'_map : A_K'.map Subtype.val = L_I := by
    simp only [A_K', List.map_pmap, List.pmap_eq_map, List.map_id']
  have hAK'_len : A_K'.length = L_I.length := by
    have := congrArg List.length hAK'_map; simpa only [List.length_map] using this
  have hAK'_ne : A_K' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAK'_get : ∀ (k : ℕ) (hk : k < A_K'.length), (A_K'[k]'hk).val = L_I[k]'(hAK'_len ▸ hk) :=
    fun k hk ↦ by
      have h1 := congrArg (fun M ↦ M[k]?) hAK'_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (hAK'_len ▸ hk), Option.map_some, Option.some.injEq] at h1
      exact h1
  refine ⟨A_K', hAK'_ne, hAK'_map, by omega,
    List.Nodup.of_map Subtype.val
      (hAK'_map ▸ (hL1_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)),
    fun a ha ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
  · obtain ⟨j, _, _, hj, haj⟩ := (mem_intervalSet_iff).mp
      (hLI_in_I a.val (hAK'_map ▸ List.mem_map.mpr ⟨a, ha, rfl⟩))
    exact hCK_vert a (hC_eq ▸ List.mem_append_left L₂ (haj ▸ List.getElem_mem hj))
  · refine hCK_edge _ _ ⟨lo + k, by omega, ?_⟩
    rw [hAK'_get k (by omega), hAK'_get (k + 1) hk, hLI_get k (by omega),
      hLI_get (k + 1) (by omega)]
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)]
  · rw [List.head_eq_getElem_zero, hAK'_get 0 (by omega), hLI_get 0 (by omega)]
    simp only [add_zero]
  · rw [List.getLast_eq_getElem, hAK'_get (A_K'.length - 1) (by omega),
      hLI_get (A_K'.length - 1) (by omega)]; congr 1; omega

/-- Geometric block decomposition of a maximal-span cluster `K = InCluster G L₁ S₀ lo hi`:
extracts the block `B_K` of `G.induce K`, the strictly smaller induced circuit graph `(K', C_K)`,
its subchain split `(C_bot, pTopK', pBotK')` along `L₁[lo..hi]`, the planar no-reentry property on
`pBot`, and the unique pendant cut-vertex property for every vertex of `K \ K'`. -/
theorem exists_cluster_block_decomp [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
    ∃ (B_K : Set K),
      let K' : Set V := Subtype.val '' B_K
      (G.induce K).IsBlock B_K ∧
      (∀ z ∈ intervalSet L₁ lo hi, z ∈ K') ∧
      Nat.card K' < Nat.card V ∧
      ∃ (C_K C_bot : List K') (aK bK : K')
        (pBotK' : (G.induce K').Walk aK bK)
        (hhead : (Embedding.induce (G := G) K').toHom aK = L₁[lo]'hM.lo_lt)
        (hlast : (Embedding.induce (G := G) K').toHom bK = L₁[hi]'hM.hi_lt),
        IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_K ∧
        IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_bot ∧
        (∀ z : K', z.val ∈ C → z ∈ C_K) ∧
        (∀ x : K', ∀ y : V, G.Adj x.val y → y ∉ K' → x ∈ C_K) ∧
        aK ∈ C_K ∧ bK ∈ C_K ∧
        pBotK'.IsPath ∧
        (∀ e ∈ pBotK'.edges, e ∈ cycleEdgeSet C_K) ∧
        (∃ hle : pBotK'.support.length ≤ C_bot.length,
          ∀ (i : ℕ) (hi' : i < pBotK'.support.length),
            C_bot[i]'(lt_of_lt_of_le hi' hle) = pBotK'.support[i]'hi') ∧
        (let pBot : G.Walk (L₁[lo]'hM.lo_lt) (L₁[hi]'hM.hi_lt) :=
            (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast
         (∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r → r ∈ pBot.support) ∧
         (∀ (t : V) (htK : t ∈ K), t ∉ K' →
           ∃ r : V, r ∈ pBot.support ∧ r ≠ L₁[lo]'hM.lo_lt ∧ r ≠ L₁[hi]'hM.hi_lt ∧
             (∀ a ∈ attachOf (G.induce K) B_K ⟨t, htK⟩, a.val = r) ∧
             ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r → s ∈ K ∧ s ∉ K')) := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  have hlo := hM.lt; have hhi := hM.hi_lt
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hxy : L₁[lo]'hM.lo_lt ≠ L₁[hi]'hhi := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; omega
  obtain ⟨B_K, mStar, hB_K, hI_sub_K', hmStar_K', hmStar_x, hmStar_y⟩ :=
    cluster_cycle_in_block hCG hC_eq (fun _ h ↦ Or.inl h) hM
  let K' : Set V := Subtype.val '' B_K
  have hK'_sub_K : ∀ t ∈ K', t ∈ K := fun t ⟨u0, _, hut⟩ ↦ hut ▸ u0.property
  have hxK' : L₁[lo]'hM.lo_lt ∈ K' := hI_sub_K' _ (getElem_mem_intervalSet le_rfl (le_of_lt hlo) _)
  have hyK' : L₁[hi]'hhi ∈ K' := hI_sub_K' _ (getElem_mem_intervalSet (le_of_lt hlo) le_rfl hhi)
  have hv1_notK' : L₂.head hL2 ∉ K' := fun h ↦ by
    rcases (inCluster_iff).mp (hK'_sub_K _ h) with hI | ⟨hnotS, -⟩
    · obtain ⟨j, _, _, hj, hEq⟩ := (mem_intervalSet_iff).mp hI
      exact hp'_disj_L1 _ p'.start_mem_support (hEq ▸ List.getElem_mem hj)
    · exact hnotS (Or.inr p'.start_mem_support)
  have hcard_K'_ge3 : 3 ≤ Nat.card K' := by
    rw [Nat.card_coe_set_eq]
    have hsub : ({L₁[lo]'hM.lo_lt, L₁[hi]'hhi, mStar} : Set V) ⊆ K' := by
      rintro t (rfl | rfl | rfl); exacts [hxK', hyK', hmStar_K']
    have hnc : ({L₁[lo]'hM.lo_lt, L₁[hi]'hhi, mStar} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hxy, hmStar_x.symm⟩) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; exact hmStar_y.symm)
          (Set.toFinite _), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _); rwa [hnc] at hle
  have hcard_K'_lt : Nat.card K' < Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦
      hv1_notK' (hEq ▸ Set.mem_univ _)) (Set.toFinite _)
  have hreach_K' := cluster_block_exterior_reach hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM hB_K hxK'
  obtain ⟨C_K, hCG_K', hCK_vert, hCK_edge, hCK_out, hCK_bdry⟩ :=
    hCG.of_outerDeleted_block (hC_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)) hv1_notK'
      (isVertexConnected_two_induce_image_of_isBlock hB_K hcard_K'_ge3) hreach_K'
  obtain ⟨A_K', hAK'_ne, hAK'_map, hAK'_len2, hAK'_nd, hAK'_sub_CK, hAK'_edges, hhead_val,
      hlast_val⟩ :=
    cluster_lift_interval_subchain hC_nd hC_eq hlo hhi hI_sub_K' hCK_vert hCK_edge
  obtain ⟨C_bot, pTopK', pBotK', hCG_bot, -, -, -, hpBotK'_path, hpTopK'_supp, hK'_inter, -,
      hCK_covE, -, hbot_le, hCbot_match⟩ :=
    IsCircuitGraph.split_along_subchain hCG_K' hAK'_ne hAK'_len2 hAK'_nd hAK'_sub_CK hAK'_edges
  have hhead : (Embedding.induce (G := G) K').toHom (A_K'.head hAK'_ne) = L₁[lo]'hM.lo_lt :=
    hhead_val
  have hlast : (Embedding.induce (G := G) K').toHom (A_K'.getLast hAK'_ne) = L₁[hi]'hhi :=
    hlast_val
  have hpTop_supp : ((pTopK'.map (Embedding.induce K').toHom).copy hhead hlast).support =
      (L₁.drop lo).take (hi - lo + 1) := by
    rw [Walk.support_copy, Walk.support_map, hpTopK'_supp]; exact hAK'_map
  have hno_reentry := cluster_block_no_reentry hCG hL2 hC_eq hp'_disj_L1 hv2_mem hM hK'_sub_K
    hv1_notK' hreach_K' hCG_K' hCK_out hhead hlast hpTop_supp hK'_inter hCK_covE
  exact ⟨B_K, hB_K, hI_sub_K', hcard_K'_lt, C_K, C_bot, A_K'.head hAK'_ne, A_K'.getLast hAK'_ne,
    pBotK', hhead, hlast, hCG_K', hCG_bot, hCK_vert, hCK_bdry,
    hAK'_sub_CK _ (List.head_mem hAK'_ne), hAK'_sub_CK _ (List.getLast_mem hAK'_ne), hpBotK'_path,
    fun e he ↦ (hCK_covE e).mpr (Or.inr he), ⟨hbot_le, hCbot_match⟩, hno_reentry,
    fun t htK ht_notK' ↦ cluster_pendant_unique_cut hL1_nd (fun _ h ↦ Or.inl h) hlo hhi hB_K
      hI_sub_K' hno_reentry htK ht_notK'⟩

end ClusterBlock

end PaperLib.PlanarHamiltonian
