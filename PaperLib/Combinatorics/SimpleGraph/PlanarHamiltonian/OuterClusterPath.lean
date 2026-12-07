/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterDef

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockDecomp
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterBlockComponents
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterReroute
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterBlock

/-!
# Single-Cluster Tutte Rerouting Along an Outer Arc

This module proves `exists_cluster_reroute_path`: given a maximal `L₁`-span `[lo, hi]`
(`IsMaxSpan G L₁ S₀ lo hi`) in a circuit graph `(G, ν, γ, C)` with canonical outer split
`C = L₁ ++ L₂` and a Tutte `v₁`--`u` path `p'` in the outer block `B` of `G - L₁`, the induction
hypothesis on strictly smaller circuit graphs produces a simple path `P_K` inside the maximal-span
cluster `InCluster G L₁ S₀ lo hi` from `L₁[lo]` to `L₁[hi]` such that every vertex of
`K \ P_K.support` satisfies both Tutte attachment bounds with respect to any superset path support
`S_all` agreeing with `P_K` on `K` and containing `p'`.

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

universe u

section SingleClusterReroute

variable {V : Type*}

private lemma cluster_external_attach_ncard_le_two [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.val ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.val y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d).ncard ≤ 2)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
    ({b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧
      G.Adj t b} : Set V).ncard ≤ 2 := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  let B_att : Set V :=
    {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧ G.Adj t b}
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub z hzp'; exact b.property (hbz ▸ hzL1)
  have hK_disj_p' : ∀ t ∈ K, t ∉ p'.support := fun t htK htp' ↦ by
    rcases (inCluster_iff).mp htK with hI | ⟨ht_notS, -⟩
    · obtain ⟨j, _, _, hj, rfl⟩ := (mem_intervalSet_iff).mp hI
      exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  by_cases hne : B_att.Nonempty
  · obtain ⟨b0, hb0p', t0, ht0K, ht0x, ht0y, ht0b0⟩ := hne
    have hb0_notK : b0 ∉ K := fun h ↦ hK_disj_p' b0 h hb0p'
    have ht0_notS : t0 ∉ S₀ :=
      (adj_compl_cluster_mem_path hCG hL2 hC_eq hp'_disj_L1 hM ht0K ht0x ht0y hb0_notK ht0b0).left
    have hBatt_sub : B_att ⊆ attachOf G S₀ t0 ∩ {z : V | z ∈ p'.support} := by
      rintro b ⟨hbp', t, htK, htx, hty, htb⟩
      have hb_notK : b ∉ K := fun h ↦ hK_disj_p' b h hbp'
      have ht_notS : t ∉ S₀ :=
        (adj_compl_cluster_mem_path hCG hL2 hC_eq hp'_disj_L1 hM htK htx hty hb_notK htb).left
      have hA2_0 : ∃ b' ∈ attachOf G S₀ t0, b' ∈ p'.support :=
        ⟨b0, (mem_attachOf_iff).mpr ⟨Or.inr hb0p', t0, self_mem_compOf ht0_notS, ht0b0.symm⟩, hb0p'⟩
      have hA2_t : ∃ b' ∈ attachOf G S₀ t, b' ∈ p'.support :=
        ⟨b, (mem_attachOf_iff).mpr ⟨Or.inr hbp', t, self_mem_compOf ht_notS, htb.symm⟩, hbp'⟩
      have hsame := eq_compOf_of_attach_path_in_cluster hCG hL2 hC_eq hp'_disj_L1 hM ht0_notS
        ht_notS ht0K htK hA2_0 hA2_t
      exact ⟨(mem_attachOf_iff).mpr ⟨Or.inr hbp', t, hsame, htb.symm⟩, hbp'⟩
    have hA1_0 : ∃ a ∈ attachOf G S₀ t0, a ∈ L₁ := by
      have ht0_notI : t0 ∉ intervalSet L₁ lo hi := fun hm ↦ by
        obtain ⟨r, _, _, hr, htr⟩ := (mem_intervalSet_iff).mp hm
        exact ht0_notS (Or.inl (htr ▸ List.getElem_mem hr))
      obtain ⟨-, hcond⟩ := ((inCluster_iff).mp ht0K).resolve_left ht0_notI
      rcases hcond with ⟨a, ha, ha_int⟩ | ⟨hlo', _, hlo_a, _⟩
      · obtain ⟨r, _, _, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
        exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
      · exact ⟨L₁[lo]'hlo', hlo_a, List.getElem_mem hlo'⟩
    exact (Set.ncard_le_ncard hBatt_sub (Set.toFinite _)).trans
      (ncard_attach_path_le_two_of_attach_outerArc hB hp'_sub hB_tutte hA1_0)
  · dsimp only
    have hEq : ({b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧
        G.Adj t b} : Set V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hEq, Set.ncard_empty]; omega

private lemma exists_effectiveAttach_index_of_mem_Batt {G : SimpleGraph V} {K K' : Set V}
    {x y z0 : V} {pBot : G.Walk x y} (hz0_notK' : z0 ∉ K')
    (hno_reentry : ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r → r ∈ pBot.support)
    (hpend_cut : ∀ t ∈ K, t ∉ K' →
      ∃ r : V, r ∈ pBot.support ∧ r ≠ x ∧ r ≠ y ∧
        ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r → s ∈ K ∧ s ∉ K')
    {tz : V} (htzK : tz ∈ K) (htzx : tz ≠ x) (htzy : tz ≠ y) (htzz0 : G.Adj tz z0) :
    ∃ (j : Fin pBot.support.length), 0 < j.val ∧ j.val < pBot.support.length - 1 ∧
      ∃ qz : G.Walk (pBot.support[j.val]'j.isLt) z0,
        ∀ s ∈ qz.support, s ≠ pBot.support[j.val]'j.isLt → s ≠ z0 → s ∈ K ∧ s ∉ K' := by
  classical
  have hbounds : ∀ {r : V} (hr_pBot : r ∈ pBot.support), r ≠ x → r ≠ y →
      ∃ (j : Fin pBot.support.length), 0 < j.val ∧ j.val < pBot.support.length - 1 ∧
        pBot.support[j.val]'j.isLt = r := fun {r} hr_pBot hrx hry ↦ by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hr_pBot
    refine ⟨⟨j, hj⟩, ?_, ?_, hj_eq⟩
    · dsimp only
      by_contra h0; have hj0 : j = 0 := by omega
      subst j; rw [← List.head_eq_getElem_zero (Walk.support_ne_nil pBot),
        Walk.head_support] at hj_eq; exact hrx hj_eq.symm
    · dsimp only
      by_contra h1; have hjl : j = pBot.support.length - 1 := by omega
      subst j; rw [← List.getLast_eq_getElem (Walk.support_ne_nil pBot),
        Walk.getLast_support] at hj_eq; exact hry hj_eq.symm
  by_cases htzK' : tz ∈ K'
  · obtain ⟨j, hj_pos, hj_lt, hj_eq⟩ :=
      hbounds (hno_reentry z0 hz0_notK' tz htzK' htzz0.symm) htzx htzy
    refine ⟨j, hj_pos, hj_lt, Walk.cons (hj_eq.symm ▸ htzz0) Walk.nil, fun s hs h1 h2 ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    exact (hs.elim h1 h2).elim
  · obtain ⟨rz, hrz_pBot, hrzx, hrzy, q_rt, hq_rt⟩ := hpend_cut tz htzK htzK'
    obtain ⟨j, hj_pos, hj_lt, hj_eq⟩ := hbounds hrz_pBot hrzx hrzy
    refine ⟨j, hj_pos, hj_lt, (q_rt.concat htzz0).copy hj_eq.symm rfl, fun s hs h1 h2 ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
    exact hq_rt s (hs.resolve_right h2) (hj_eq ▸ h1)

private lemma cluster_block_tuttePath_separates_pair [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K K' : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K) (hK_disj_p' : ∀ t ∈ K, t ∉ p'.support)
    {C_bot : List K'}
    (hCG_bot : IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_bot)
    {aK bK : K'} {pBotK' : (G.induce K').Walk aK bK}
    (hhead : (Embedding.induce (G := G) K').toHom aK = L₁[lo]'(hlo.trans hhi))
    (hlast : (Embedding.induce (G := G) K').toHom bK = L₁[hi]'hhi)
    (hpBotK'_path : pBotK'.IsPath)
    (hbot_le : pBotK'.support.length ≤ C_bot.length)
    (hCbot_match : ∀ (i : ℕ) (hi' : i < pBotK'.support.length),
      C_bot[i]'(lt_of_lt_of_le hi' hbot_le) = pBotK'.support[i]'hi')
    {w0 z0 : V} (hw0_p' : w0 ∈ p'.support) (hz0_p' : z0 ∈ p'.support)
    (hwz_ord : p'.support.idxOf w0 < p'.support.idxOf z0)
    {ks : ℕ} (hks_ltK' : ks < pBotK'.support.length)
    (hks_max : ∀ (j : ℕ) (hj : j < pBotK'.support.length),
      0 < j → j < pBotK'.support.length - 1 →
      (∃ qz : G.Walk (pBotK'.support[j]'hj).val z0,
        ∀ s ∈ qz.support, s ≠ (pBotK'.support[j]'hj).val → s ≠ z0 → s ∈ K ∧ s ∉ K') → j ≤ ks)
    (hks_qz : ∃ qz : G.Walk (pBotK'.support[ks]'hks_ltK').val z0,
      ∀ s ∈ qz.support, s ≠ (pBotK'.support[ks]'hks_ltK').val → s ≠ z0 → s ∈ K ∧ s ∉ K')
    {qK' : (G.induce K').Walk aK bK} (hsK'_mem : pBotK'.support[ks]'hks_ltK' ∈ qK'.support)
    {d₀ : K'} {rw_v rz_v : K'}
    (hrw_comp : rw_v ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀)
    (hrz_comp : rz_v ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀)
    (hrw_pBot : rw_v.val ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support)
    (hrz_pBot : rz_v.val ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support)
    (hqw : ∃ qw : G.Walk rw_v.val w0, ∀ s ∈ qw.support, s ≠ rw_v.val → s ≠ w0 → s ∈ K ∧ s ∉ K')
    (hqz : ∃ qz : G.Walk rz_v.val z0, ∀ s ∈ qz.support, s ≠ rz_v.val → s ≠ z0 → s ∈ K ∧ s ∉ K') :
    False := by
  let pBot : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi) :=
    (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast
  have hpBot_map : pBot.support = pBotK'.support.map Subtype.val := by
    simp only [pBot, Walk.support_copy, Walk.support_map]; rfl
  have hpBot_len : pBot.support.length = pBotK'.support.length := by
    rw [hpBot_map, List.length_map]
  have hpBot_path : pBot.IsPath := by
    rw [Walk.isPath_def, hpBot_map]; exact hpBotK'_path.support_nodup.map Subtype.val_injective
  have hpBot_sub : ∀ t ∈ pBot.support, t ∈ K' := fun t ht ↦ by
    rw [hpBot_map, List.mem_map] at ht; obtain ⟨a, -, rfl⟩ := ht; exact a.property
  have hpBot_get : ∀ (i : ℕ) (hi' : i < pBot.support.length),
      pBot.support[i]'hi' = (pBotK'.support[i]'(hpBot_len ▸ hi')).val := fun i hi' ↦ by
    simp only [hpBot_map, List.getElem_map]
  let sK' := pBotK'.support[ks]'hks_ltK'
  obtain ⟨iw, hiw_lt, hiw_eq⟩ := List.mem_iff_getElem.mp hrw_pBot
  obtain ⟨jz, hjz_lt, hjz_eq⟩ := List.mem_iff_getElem.mp hrz_pBot
  have hrw_not_qK' : rw_v ∉ qK'.support := (notMem_of_mem_compOf hrw_comp).right
  have hrz_not_qK' : rz_v ∉ qK'.support := (notMem_of_mem_compOf hrz_comp).right
  have hrz_ne_x : rz_v.val ≠ L₁[lo]'(hlo.trans hhi) := fun hEq ↦ by
    have hEq' : rz_v = aK := Subtype.ext (hEq.trans hhead.symm)
    exact hrz_not_qK' (hEq' ▸ qK'.start_mem_support)
  have hrz_ne_y : rz_v.val ≠ L₁[hi]'hhi := fun hEq ↦ by
    have hEq' : rz_v = bK := Subtype.ext (hEq.trans hlast.symm)
    exact hrz_not_qK' (hEq' ▸ qK'.end_mem_support)
  have hjz_pos : 0 < jz := by
    by_contra h0; have h1 : jz = 0 := by omega
    subst jz; rw [← List.head_eq_getElem_zero (Walk.support_ne_nil pBot),
      Walk.head_support] at hjz_eq; exact hrz_ne_x hjz_eq.symm
  have hjz_lt1' : jz < pBotK'.support.length - 1 := by
    rw [← hpBot_len]
    by_contra h0
    have h1 : jz = pBot.support.length - 1 := by
      have : jz < pBot.support.length := hjz_lt; omega
    subst jz; rw [← List.getLast_eq_getElem (Walk.support_ne_nil pBot),
      Walk.getLast_support] at hjz_eq; exact hrz_ne_y hjz_eq.symm
  have hjz_le_ks : jz ≤ ks := by
    refine hks_max jz (hpBot_len ▸ hjz_lt) hjz_pos hjz_lt1' ?_
    obtain ⟨qz, hqz⟩ := hqz
    have hEq : (pBotK'.support[jz]'(hpBot_len ▸ hjz_lt)).val = rz_v.val := by
      rw [← hpBot_get jz hjz_lt, hjz_eq]
    exact ⟨qz.copy hEq.symm rfl, fun s hs h1 h2 ↦ by
      rw [Walk.support_copy] at hs; exact hqz s hs (hEq ▸ h1) h2⟩
  have hjz_lt_ks : jz < ks := by
    by_contra hnot; have hEq : jz = ks := by omega
    refine hrz_not_qK' ((Subtype.ext ?_ : rz_v = sK') ▸ hsK'_mem)
    rw [← hjz_eq, hpBot_get jz hjz_lt]; dsimp only [sK']; congr 1; congr 1
  have hks_le_iw : ks ≤ iw := by
    refine effectiveAttach_index_le_of_mem_path hCG hL2 hC_eq huL2 hu_ne_v1 hp'_path hlo hhi
      hB_K hK'_eq hK_disj_p' hpBot_path hpBot_sub hw0_p' hz0_p' hwz_ord hiw_lt (hpBot_len.symm ▸
        hks_ltK') ?_ ?_
    · obtain ⟨qw, hqw⟩ := hqw
      exact ⟨qw.copy hiw_eq.symm rfl, fun s hs h1 h2 ↦ by
        rw [Walk.support_copy] at hs; exact hqw s hs (hiw_eq ▸ h1) h2⟩
    · obtain ⟨qz, hqz⟩ := hks_qz
      have hEq := (hpBot_get ks (hpBot_len.symm ▸ hks_ltK')).symm
      exact ⟨qz.copy hEq rfl, fun s hs h1 h2 ↦ by
        rw [Walk.support_copy] at hs; exact hqz s hs (hEq.symm ▸ h1) h2⟩
  have hks_lt_iw : ks < iw := by
    by_contra hnot; have hEq : iw = ks := by omega
    refine hrw_not_qK' ((Subtype.ext ?_ : rw_v = sK') ▸ hsK'_mem)
    rw [← hiw_eq, hpBot_get iw hiw_lt]; dsimp only [sK']; congr 1; congr 1
  obtain ⟨q_zw, hq_zw⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hrz_comp) hrw_comp)
  have hCbot0 : C_bot[0]'(by omega) = aK := by
    rw [hCbot_match 0 (by omega), ← List.head_eq_getElem_zero (Walk.support_ne_nil pBotK'),
      Walk.head_support]
  have hCbot_jz : C_bot[jz]'(lt_of_lt_of_le (hpBot_len ▸ hjz_lt) hbot_le) = rz_v := by
    rw [hCbot_match jz (hpBot_len ▸ hjz_lt)]; apply Subtype.ext; rw [← hpBot_get jz hjz_lt, hjz_eq]
  have hCbot_iw : C_bot[iw]'(lt_of_lt_of_le (hpBot_len ▸ hiw_lt) hbot_le) = rw_v := by
    rw [hCbot_match iw (hpBot_len ▸ hiw_lt)]; apply Subtype.ext; rw [← hpBot_get iw hiw_lt, hiw_eq]
  obtain ⟨t, ht1, ht2⟩ := hCG_bot.outer.exists_mem_support_of_alternating
    (i := 0) (j := jz) (k := ks) (l := iw) hjz_pos hjz_lt_ks hks_lt_iw
    (lt_of_lt_of_le (hpBot_len ▸ hiw_lt) hbot_le)
    ((qK'.takeUntil sK' hsK'_mem).copy hCbot0.symm (hCbot_match ks hks_ltK').symm)
    (q_zw.copy hCbot_jz.symm hCbot_iw.symm)
  simp only [Walk.support_copy] at ht1 ht2
  exact hq_zw t ht2 (qK'.support_takeUntil_subset_support hsK'_mem ht1)

/-- Choose the maximal interior index `ks` along `pBotK'` admitting an effective-attachment walk to
`z0`, returning the witness walk, its maximality property, and the incident edge
`s(pBotK'[ks - 1], pBotK'[ks]) ∈ pBotK'.edges`. -/
private lemma exists_max_effectiveAttach_index {G : SimpleGraph V} {L₁ : List V}
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K K' : Set V} {aK bK : K'}
    (hhead : (Embedding.induce (G := G) K').toHom aK = L₁[lo]'(hlo.trans hhi))
    (hlast : (Embedding.induce (G := G) K').toHom bK = L₁[hi]'hhi)
    {pBotK' : (G.induce K').Walk aK bK}
    (hno_reentry : ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r →
      r ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support)
    (hpend_cut : ∀ t ∈ K, t ∉ K' →
      ∃ r : V, r ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support ∧
        r ≠ L₁[lo]'(hlo.trans hhi) ∧ r ≠ L₁[hi]'hhi ∧
        ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r → s ∈ K ∧ s ∉ K')
    {z0 tz : V} (hz0_notK' : z0 ∉ K') (htzK : tz ∈ K)
    (htzx : tz ≠ L₁[lo]'(hlo.trans hhi)) (htzy : tz ≠ L₁[hi]'hhi) (htzz0 : G.Adj tz z0) :
    ∃ (ks : ℕ) (hks_pos : 0 < ks) (hks_ltK' : ks < pBotK'.support.length),
      s(pBotK'.support[ks - 1]'(by omega), pBotK'.support[ks]'hks_ltK') ∈ pBotK'.edges ∧
      (∃ qz : G.Walk (pBotK'.support[ks]'hks_ltK').val z0,
        ∀ s ∈ qz.support, s ≠ (pBotK'.support[ks]'hks_ltK').val → s ≠ z0 → s ∈ K ∧ s ∉ K') ∧
      (∀ (j : ℕ) (hj : j < pBotK'.support.length), 0 < j → j < pBotK'.support.length - 1 →
        (∃ qz : G.Walk (pBotK'.support[j]'hj).val z0,
          ∀ s ∈ qz.support, s ≠ (pBotK'.support[j]'hj).val → s ≠ z0 → s ∈ K ∧ s ∉ K') →
        j ≤ ks) := by
  classical
  let pBot : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi) :=
    (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast
  have hpBot_map : pBot.support = pBotK'.support.map Subtype.val := by
    simp only [pBot, Walk.support_copy, Walk.support_map]; rfl
  have hpBot_len : pBot.support.length = pBotK'.support.length := by rw [hpBot_map, List.length_map]
  let Pz : Fin pBot.support.length → Prop := fun j ↦
    0 < j.val ∧ j.val < pBot.support.length - 1 ∧
    ∃ qz : G.Walk (pBot.support[j.val]'j.isLt) z0,
      ∀ s ∈ qz.support, s ≠ pBot.support[j.val]'j.isLt → s ≠ z0 → s ∈ K ∧ s ∉ K'
  let Iz : Finset ℕ := (Finset.univ.filter Pz).image Fin.val
  have hIz_ne : Iz.Nonempty := by
    obtain ⟨j, hj_pos, hj_lt, qz, hqz⟩ :=
      exists_effectiveAttach_index_of_mem_Batt hz0_notK' hno_reentry hpend_cut htzK htzx htzy
        htzz0
    exact ⟨j.val, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj_pos, hj_lt, qz, hqz⟩, rfl⟩⟩
  let ks : ℕ := Iz.max' hIz_ne
  obtain ⟨j_ks, hj_ks_f, hj_ks_eq⟩ := Finset.mem_image.mp (Finset.max'_mem Iz hIz_ne)
  obtain ⟨hks_pos0, hks_lt10, qz0, hqz0⟩ := (Finset.mem_filter.mp hj_ks_f).right
  have hks_pos : 0 < ks := by omega
  have hks_lt : ks < pBot.support.length := by have := j_ks.isLt; omega
  have hks_ltK' : ks < pBotK'.support.length := hpBot_len ▸ hks_lt
  refine ⟨ks, hks_pos, hks_ltK', ?_, ?_, ?_⟩
  · rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem]
    refine ⟨ks - 1, by simp only [List.length_zipWith, List.length_tail]; omega, ?_⟩
    simp only [List.getElem_zipWith, List.getElem_tail]
    have h1 : ks - 1 + 1 = ks := by omega
    simp only [h1]
  · have hEq : pBot.support[j_ks.val]'j_ks.isLt = (pBotK'.support[ks]'hks_ltK').val := by
      simp only [hpBot_map, List.getElem_map]; congr 1; congr 1
    exact ⟨qz0.copy hEq rfl, fun s hs h1 h2 ↦ by
      rw [Walk.support_copy] at hs; exact hqz0 s hs (hEq.symm ▸ h1) h2⟩
  · intro j hj hj0 hj1 ⟨qz, hqz⟩
    refine Finset.le_max' Iz j (Finset.mem_image.mpr ⟨⟨j, hpBot_len.symm ▸ hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, by dsimp only; omega, ?_⟩, rfl⟩)
    have hEq : (pBotK'.support[j]'hj).val = pBot.support[j]'(hpBot_len.symm ▸ hj) := by
      simp only [hpBot_map, List.getElem_map]
    exact ⟨qz.copy hEq rfl, fun s hs h1 h2 ↦ by
      rw [Walk.support_copy] at hs; exact hqz s hs (hEq.symm ▸ h1) h2⟩

private lemma exists_cluster_block_tuttePath {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length) (hxy : L₁[lo]'(hlo.trans hhi) ≠ L₁[hi]'hhi)
    {K K' : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K) (hK_disj_p' : ∀ t ∈ K, t ∉ p'.support)
    (hcard_K'_lt : Nat.card K' < Nat.card V)
    {C_K C_bot : List K'}
    (hCG_K' : IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_K)
    (hCG_bot : IsCircuitGraph (G.induce K') (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) C_bot)
    {aK bK : K'} (haK_CK : aK ∈ C_K) (hbK_CK : bK ∈ C_K)
    (hhead : (Embedding.induce (G := G) K').toHom aK = L₁[lo]'(hlo.trans hhi))
    (hlast : (Embedding.induce (G := G) K').toHom bK = L₁[hi]'hhi)
    {pBotK' : (G.induce K').Walk aK bK} (hpBotK'_path : pBotK'.IsPath)
    (hpBotK'_edges : ∀ e ∈ pBotK'.edges, e ∈ cycleEdgeSet C_K)
    (hbot_le : pBotK'.support.length ≤ C_bot.length)
    (hCbot_match : ∀ (i : ℕ) (hi' : i < pBotK'.support.length),
      C_bot[i]'(lt_of_lt_of_le hi' hbot_le) = pBotK'.support[i]'hi')
    (hno_reentry : ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r →
      r ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support)
    (hpend_cut : ∀ t ∈ K, t ∉ K' →
      ∃ r : V, r ∈ ((pBotK'.map (Embedding.induce K').toHom).copy hhead hlast).support ∧
        r ≠ L₁[lo]'(hlo.trans hhi) ∧ r ≠ L₁[hi]'hhi ∧
        ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r → s ∈ K ∧ s ∉ K')
    (hBatt_le2 : ({b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'(hlo.trans hhi) ∧
      t ≠ L₁[hi]'hhi ∧ G.Adj t b} : Set V).ncard ≤ 2)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    let B_att : Set V :=
      {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'(hlo.trans hhi) ∧ t ≠ L₁[hi]'hhi ∧ G.Adj t b}
    let pBot : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi) :=
      (pBotK'.map (Embedding.induce K').toHom).copy hhead hlast
    ∃ qK' : (G.induce K').Walk aK bK, IsTuttePath (G.induce K') C_K qK' ∧
      ∀ (d₀ : K'), d₀ ∉ qK'.support → ∀ (w z : V), w ∈ B_att → z ∈ B_att →
        (∃ rw0 : K', rw0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧ rw0.val ∈ pBot.support ∧
          ∃ qw : G.Walk rw0.val w, ∀ s ∈ qw.support, s ≠ rw0.val → s ≠ w → s ∈ K ∧ s ∉ K') →
        (∃ rz0 : K', rz0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧ rz0.val ∈ pBot.support ∧
          ∃ qz : G.Walk rz0.val z, ∀ s ∈ qz.support, s ≠ rz0.val → s ≠ z → s ∈ K ∧ s ∉ K') →
        w = z := by
  classical
  let B_att : Set V :=
    {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'(hlo.trans hhi) ∧ t ≠ L₁[hi]'hhi ∧ G.Adj t b}
  have habK : aK ≠ bK := fun hEq ↦ hxy (hhead.symm.trans ((congrArg Subtype.val hEq).trans hlast))
  by_cases hle1 : B_att.ncard ≤ 1
  · have hpBot_edges_ne : pBotK'.edges ≠ [] := fun h0 ↦
      habK (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, h0]; rfl))
    obtain ⟨qK', hqK'_tutte, -⟩ := ih hcard_K'_lt hCG_K' haK_CK hbK_CK habK
      (hpBotK'_edges _ (List.head_mem hpBot_edges_ne))
    exact ⟨qK', hqK'_tutte, fun _ _ _ _ hw hz _ _ ↦
      (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 hw hz⟩
  · have hBatt_le2' : B_att.ncard ≤ 2 := hBatt_le2
    obtain ⟨a0, b0, hab0, hBatt_eq⟩ := Set.ncard_eq_two.mp (by omega : B_att.ncard = 2)
    have ha0_p' : a0 ∈ p'.support := (hBatt_eq ▸ Set.mem_insert a0 {b0} : a0 ∈ B_att).left
    have hb0_p' : b0 ∈ p'.support :=
      (hBatt_eq ▸ Set.mem_insert_of_mem a0 (Set.mem_singleton b0) : b0 ∈ B_att).left
    have hidx_ne : p'.support.idxOf a0 ≠ p'.support.idxOf b0 := fun hEq ↦ by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha0_p')
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb0_p')
      have h3 : p'.support[p'.support.idxOf a0]'(List.idxOf_lt_length_of_mem ha0_p') =
          p'.support[p'.support.idxOf b0]'(List.idxOf_lt_length_of_mem hb0_p') := by congr 1
      exact hab0 (h1.symm.trans (h3.trans h2))
    have hex_ord : ∃ w0 z0 : V, w0 ≠ z0 ∧ B_att = {w0, z0} ∧ w0 ∈ p'.support ∧ z0 ∈ p'.support ∧
        p'.support.idxOf w0 < p'.support.idxOf z0 := by
      by_cases hlt : p'.support.idxOf a0 < p'.support.idxOf b0
      · exact ⟨a0, b0, hab0, hBatt_eq, ha0_p', hb0_p', hlt⟩
      · exact ⟨b0, a0, hab0.symm, by rw [hBatt_eq, Set.pair_comm], hb0_p', ha0_p', by omega⟩
    obtain ⟨w0, z0, -, hBatt_wz, hw0_p', hz0_p', hwz_ord⟩ := hex_ord
    obtain ⟨-, tz, htzK, htzx, htzy, htzz0⟩ : z0 ∈ B_att :=
      hBatt_wz ▸ Set.mem_insert_of_mem w0 (Set.mem_singleton z0)
    have hz0_notK' : z0 ∉ K' := fun h ↦ by
      rw [hK'_eq] at h; obtain ⟨u0, -, rfl⟩ := h; exact hK_disj_p' _ u0.property hz0_p'
    obtain ⟨ks, _, hks_ltK', heK_pBot, hks_qz, hks_max⟩ :=
      exists_max_effectiveAttach_index hlo hhi hhead hlast hno_reentry hpend_cut hz0_notK' htzK
        htzx htzy htzz0
    obtain ⟨qK', hqK'_tutte, heK_qK'⟩ := ih hcard_K'_lt hCG_K' haK_CK hbK_CK habK
      (hpBotK'_edges _ heK_pBot)
    refine ⟨qK', hqK'_tutte, fun d₀ _ w z hwB hzB hrw hrz ↦ ?_⟩
    by_contra hwz
    have hwB' : w ∈ B_att := hwB; have hzB' : z ∈ B_att := hzB
    have hw_wz : w = w0 ∨ w = z0 := by
      rwa [hBatt_wz, Set.mem_insert_iff, Set.mem_singleton_iff] at hwB'
    have hz_wz : z = w0 ∨ z = z0 := by
      rwa [hBatt_wz, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB'
    rcases hw_wz with rfl | rfl <;> rcases hz_wz with rfl | rfl
    · exact hwz rfl
    · obtain ⟨rw_v, hrw_c, hrw_p, hqw⟩ := hrw; obtain ⟨rz_v, hrz_c, hrz_p, hqz⟩ := hrz
      exact cluster_block_tuttePath_separates_pair hCG hL2 hC_eq huL2 hu_ne_v1 hp'_path hlo hhi
        hB_K hK'_eq hK_disj_p' hCG_bot hhead hlast hpBotK'_path hbot_le hCbot_match hw0_p' hz0_p'
        hwz_ord hks_ltK' hks_max hks_qz (qK'.snd_mem_support_of_mem_edges heK_qK') hrw_c hrz_c
        hrw_p hrz_p hqw hqz
    · obtain ⟨rw_v, hrw_c, hrw_p, hqw⟩ := hrz; obtain ⟨rz_v, hrz_c, hrz_p, hqz⟩ := hrw
      exact cluster_block_tuttePath_separates_pair hCG hL2 hC_eq huL2 hu_ne_v1 hp'_path hlo hhi
        hB_K hK'_eq hK_disj_p' hCG_bot hhead hlast hpBotK'_path hbot_le hCbot_match hw0_p' hz0_p'
        hwz_ord hks_ltK' hks_max hks_qz (qK'.snd_mem_support_of_mem_edges heK_qK') hrw_c hrz_c
        hrw_p hrz_p hqw hqz
    · exact hwz rfl

private lemma cluster_comp_closed_and_attach_split {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u} (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    {P_K : G.Walk (L₁[lo]'hM.lo_lt) (L₁[hi]'hM.hi_lt)}
    {S_all : Set V} (hPK_S : ∀ t ∈ P_K.support, t ∈ S_all) (hp'_S : ∀ t ∈ p'.support, t ∈ S_all)
    (hS_interK : ∀ t, InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi t →
      t ∈ S_all → t ∈ P_K.support)
    {d : V} (hdK : InCluster G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi d) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
    let B_att : Set V :=
      {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧ G.Adj t b}
    compOf G S_all d ⊆ K ∧
    (∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi) ∧
    attachOf G S_all d ⊆
      (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att) := by
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  let B_att : Set V :=
    {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧ G.Adj t b}
  have hcomp_sub_K : compOf G S_all d ⊆ K := by
    intro z hz
    obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hz
    have haux : ∀ {a b : V} (g : G.Walk a b), a ∈ K → (∀ s ∈ g.support, s ∉ S_all) → b ∈ K := by
      intro a b g; induction g with
      | nil => intro ha _; exact ha
      | @cons a1 a2 _ h12 g' ihg =>
        intro ha1 hnot
        have ha2K : a2 ∈ K := by
          by_contra ha2_notK
          have ha1x : a1 ≠ L₁[lo]'hM.lo_lt := fun h ↦
            hnot a1 List.mem_cons_self (h ▸ hPK_S _ P_K.start_mem_support)
          have ha1y : a1 ≠ L₁[hi]'hM.hi_lt := fun h ↦
            hnot a1 List.mem_cons_self (h ▸ hPK_S _ P_K.end_mem_support)
          have ha2p' := (adj_compl_cluster_mem_path hCG hL2 hC_eq hp'_disj_L1 hM ha1 ha1x ha1y
            ha2_notK h12).right
          exact hnot a2 (List.mem_cons_of_mem a1 g'.start_mem_support) (hp'_S a2 ha2p')
        exact ihg ha2K (fun s hs ↦ hnot s (List.mem_cons_of_mem a1 hs))
    exact haux q hdK hq
  have hKC_in_I : ∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi := fun c hcK hcC ↦ by
    by_contra hc_notI
    obtain ⟨hc_notS, hc_cond⟩ := ((inCluster_iff).mp hcK).resolve_left hc_notI
    have hA1 : ∃ a ∈ attachOf G S₀ c, a ∈ L₁ := by
      rcases hc_cond with ⟨a, ha, ha_int⟩ | ⟨hlo', _, hlo_a, _⟩
      · obtain ⟨r, _, _, hr, rfl⟩ := (mem_intervalIntSet_iff).mp ha_int
        exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
      · exact ⟨L₁[lo]'hlo', hlo_a, List.getElem_mem hlo'⟩
    exact disjoint_cycle_of_attach_outerArc hCG hL2 hC_eq hp'_disj_L1 hv2_mem hA1
      c (self_mem_compOf hc_notS) hcC
  refine ⟨hcomp_sub_K, hKC_in_I, fun a ha ↦ ?_⟩
  by_cases haK : a ∈ K
  · exact Or.inl ⟨ha, hS_interK a haK ((mem_attachOf_iff).mp ha).left⟩
  · right
    obtain ⟨_, t, ht_comp, hat⟩ := (mem_attachOf_iff).mp ha
    have htK : t ∈ K := hcomp_sub_K ht_comp
    have ht_notS : t ∉ S_all := (notMem_of_mem_compOf ht_comp).right
    have htx : t ≠ L₁[lo]'hM.lo_lt := fun h ↦ ht_notS (h ▸ hPK_S _ P_K.start_mem_support)
    have hty : t ≠ L₁[hi]'hM.hi_lt := fun h ↦ ht_notS (h ▸ hPK_S _ P_K.end_mem_support)
    have hap' :=
      (adj_compl_cluster_mem_path hCG hL2 hC_eq hp'_disj_L1 hM htK htx hty haK hat.symm).right
    exact ⟨ha, hap', t, htK, htx, hty, hat.symm⟩

private lemma cluster_attach_PK_subset_block {G : SimpleGraph V} {K K' S_all : Set V}
    {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    {x y : V} {aK bK : K'} {P_K : G.Walk x y} {qK' : (G.induce K').Walk aK bK}
    (hPK_supp : P_K.support = qK'.support.map Subtype.val)
    (hPK_S : ∀ t ∈ P_K.support, t ∈ S_all)
    {d d₀ : V} (hcomp_sub_K : compOf G S_all d ⊆ K)
    (hd₀_comp : d₀ ∈ compOf G S_all d) (hd₀K' : d₀ ∈ K') :
    attachOf G S_all d ∩ {t : V | t ∈ P_K.support} ⊆
      Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩ := by
  classical
  have hK'_sub_K : ∀ t ∈ K', t ∈ K := fun t ht ↦ by
    rw [hK'_eq] at ht; obtain ⟨u0, -, rfl⟩ := ht; exact u0.property
  have hPK_sub_K' : ∀ t ∈ P_K.support, t ∈ K' := fun t ht ↦ by
    rw [hPK_supp, List.mem_map] at ht; obtain ⟨u0, -, rfl⟩ := ht; exact u0.property
  have hd₀'_not : (⟨d₀, hd₀K'⟩ : K') ∉ qK'.support := fun h ↦
    (notMem_of_mem_compOf hd₀_comp).right (hPK_S d₀ (hPK_supp ▸ List.mem_map.mpr ⟨_, h, rfl⟩))
  rintro a ⟨ha_att, haPK⟩
  obtain ⟨-, t, ht_comp, hat⟩ := (mem_attachOf_iff).mp ha_att
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hd₀_comp) ht_comp)
  let q_da : G.Walk d₀ a := q.concat hat.symm
  have hq_K : ∀ s ∈ q_da.support, s ∈ K := fun s hs ↦ by
    simp only [q_da, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
    rcases hs with hsq | rfl
    · exact hcomp_sub_K (mem_compOf_trans hd₀_comp ((mem_compOf_iff).mpr
        ⟨q.takeUntil s hsq, fun z hz ↦ hq z (q.support_takeUntil_subset_support hsq hz)⟩))
    · exact hK'_sub_K s (hPK_sub_K' s haPK)
  have hd₀_BK : (⟨d₀, hq_K d₀ q_da.start_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at hd₀K'; obtain ⟨u, huB, hu⟩ := hd₀K'
    have hEq : (⟨d₀, hq_K d₀ q_da.start_mem_support⟩ : K) = u := Subtype.ext hu.symm
    exact hEq ▸ huB
  have haK' : a ∈ K' := hPK_sub_K' a haPK
  have ha_BK : (⟨a, hq_K a q_da.end_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at haK'; obtain ⟨u, huB, hu⟩ := haK'
    have hEq : (⟨a, hq_K a q_da.end_mem_support⟩ : K) = u := Subtype.ext hu.symm; exact hEq ▸ huB
  obtain ⟨rK, hrK⟩ := IsBlock.exists_walk_inside_of_walk hB_K hd₀_BK ha_BK (q_da.induce K hq_K)
  have hqda_sup : (q_da.induce K hq_K).support.map Subtype.val = q_da.support :=
    (Walk.support_map (Embedding.induce K).toHom (q_da.induce K hq_K)).symm.trans
      (congrArg Walk.support (Walk.map_induce q_da hq_K))
  let rG : G.Walk d₀ a := rK.map (Embedding.induce K).toHom
  have hrG_sup : rG.support = rK.support.map Subtype.val :=
    Walk.support_map (Embedding.induce K).toHom rK
  have hrG_in : ∀ s ∈ rG.support, s ∈ K' := fun s hs ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hrG_sup ▸ hs); exact hK'_eq ▸ ⟨u, (hrK u hu).left, rfl⟩
  let rK' := (rG.induce K' hrG_in).copy (Subtype.ext rfl) (Subtype.ext rfl)
  have hrK'_sup : (rG.induce K' hrG_in).support.map Subtype.val = rK.support.map Subtype.val :=
    ((Walk.support_map (Embedding.induce K').toHom (rG.induce K' hrG_in)).symm.trans
      (congrArg Walk.support (Walk.map_induce rG hrG_in))).trans hrG_sup
  have ha_qK' : (⟨a, haK'⟩ : K') ∈ qK'.support := by
    obtain ⟨u, hu, hua⟩ := List.mem_map.mp (hPK_supp ▸ haPK)
    have hEq : (⟨a, haK'⟩ : K') = u := Subtype.ext hua.symm; exact hEq ▸ hu
  obtain ⟨att, hatt, hatt_r⟩ := exists_mem_attachOf_of_walk (S := {t : K' | t ∈ qK'.support})
    (w := ⟨d₀, hd₀K'⟩) (z := ⟨a, haK'⟩) hd₀'_not ha_qK' rK'
  rw [Walk.support_copy] at hatt_r
  obtain ⟨s, hs_rK, hsa⟩ := List.mem_map.mp (hrK'_sup ▸ List.mem_map_of_mem hatt_r)
  have hatt_eq : att.val = a := by
    by_contra hne
    have hs_qda : s.val ∈ q_da.support := hqda_sup ▸ List.mem_map_of_mem (hrK s hs_rK).right
    simp only [q_da, Walk.support_concat, List.mem_append, List.mem_singleton] at hs_qda
    exact hq s.val (hs_qda.resolve_right (hsa.symm ▸ hne))
      (hPK_S s.val (hsa ▸ hPK_supp ▸
        List.mem_map.mpr ⟨att, ((mem_attachOf_iff).mp hatt).left, rfl⟩))
  exact ⟨att, hatt, hatt_eq⟩

private lemma cluster_bounds_of_hit_block_external [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < L₁.length)
    {K K' S_all : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K) (hK_disj_p' : ∀ t ∈ K, t ∉ p'.support)
    {C_K : List K'} (hCK_bdry : ∀ x : K', ∀ y : V, G.Adj x.val y → y ∉ K' → x ∈ C_K)
    {aK bK : K'} {P_K : G.Walk (L₁[lo]'(hlo.trans hhi)) (L₁[hi]'hhi)}
    {qK' : (G.induce K').Walk aK bK} (hqK'_tutte : IsTuttePath (G.induce K') C_K qK')
    (hPK_supp : P_K.support = qK'.support.map Subtype.val)
    (hPK_S : ∀ t ∈ P_K.support, t ∈ S_all) (hPK_sub_K : ∀ t ∈ P_K.support, t ∈ K)
    {d d₀ : V} (hcomp_sub_K : compOf G S_all d ⊆ K)
    (hKC_in_I : ∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi)
    (hd₀_comp : d₀ ∈ compOf G S_all d) (hd₀K' : d₀ ∈ K')
    {B_att : Set V} (hBatt_sub_p' : ∀ b ∈ B_att, b ∈ p'.support)
    (hatt_split : attachOf G S_all d ⊆
      (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att))
    (hBd_le1 : (attachOf G S_all d ∩ B_att).ncard ≤ 1)
    (hBd_ne : (attachOf G S_all d ∩ B_att).Nonempty) :
    (attachOf G S_all d).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2) := by
  classical
  have hK'_sub_K : ∀ t ∈ K', t ∈ K := fun t ht ↦ by
    rw [hK'_eq] at ht; obtain ⟨u0, -, rfl⟩ := ht; exact u0.property
  have hatt_PK_sub := cluster_attach_PK_subset_block hB_K hK'_eq hPK_supp hPK_S hcomp_sub_K
    hd₀_comp hd₀K'
  obtain ⟨b, hb_att, hbB⟩ := hBd_ne
  obtain ⟨-, tb, htb_comp, hbtb⟩ := (mem_attachOf_iff).mp hb_att
  have hhit_CK : ∃ x₀ : K',
      x₀ ∈ compOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩ ∧ x₀ ∈ C_K := by
    obtain ⟨q_dt, hq_dt⟩ :=
      (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hd₀_comp) htb_comp)
    have hb_notK' : b ∉ K' := fun h ↦ hK_disj_p' b (hK'_sub_K b h) (hBatt_sub_p' b hbB)
    obtain ⟨x₀, y₀, g1, hx₀K', hy₀K', hx₀y₀, hg1⟩ :=
      exists_first_exit_walk K' (q_dt.concat hbtb.symm) hd₀K' hb_notK'
    have hg1_sup :
        (g1.induce K' fun s hs ↦ (hg1 s hs).left).support.map Subtype.val = g1.support :=
      (Walk.support_map (Embedding.induce K').toHom
        (g1.induce K' fun s hs ↦ (hg1 s hs).left)).symm.trans
          (congrArg Walk.support (Walk.map_induce g1 _))
    refine ⟨⟨x₀, hx₀K'⟩, (mem_compOf_iff).mpr
      ⟨g1.induce K' fun s hs ↦ (hg1 s hs).left, fun s hs hsq ↦ ?_⟩,
      hCK_bdry ⟨x₀, hx₀K'⟩ y₀ hx₀y₀ hy₀K'⟩
    obtain ⟨-, hs_qdb, hs_neb⟩ := hg1 s.val (hg1_sup ▸ List.mem_map_of_mem hs)
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hs_qdb
    exact hq_dt s.val (hs_qdb.resolve_right hs_neb)
      (hPK_S s.val (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩))
  obtain ⟨x₀, hx₀_comp, hx₀_CK⟩ := hhit_CK
  have hle2_K' := hqK'_tutte.attach_le_two_of_hit_cycle hx₀_comp hx₀_CK
  refine ⟨?_, fun ⟨c, hc_comp, hcC⟩ ↦ ?_⟩
  · calc (attachOf G S_all d).ncard
        ≤ ((attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att)).ncard :=
          Set.ncard_le_ncard hatt_split (Set.toFinite _)
      _ ≤ (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard +
            (attachOf G S_all d ∩ B_att).ncard := Set.ncard_union_le _ _
      _ ≤ (Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩).ncard + 1 :=
          add_le_add (Set.ncard_le_ncard hatt_PK_sub (Set.toFinite _)) hBd_le1
      _ = (attachOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩).ncard + 1 := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      _ ≤ 2 + 1 := Nat.add_le_add_right hle2_K' 1
  · exfalso
    obtain ⟨r, hlr, hrh, hr, rfl⟩ := (mem_intervalSet_iff).mp (hKC_in_I c (hcomp_sub_K hc_comp) hcC)
    have hc_notS : L₁[r]'hr ∉ S_all := (notMem_of_mem_compOf hc_comp).right
    have hlr' : lo < r := by
      by_contra h
      have hEq : L₁[r]'hr = L₁[lo]'(hlo.trans hhi) := by congr 1; omega
      exact hc_notS (hEq ▸ hPK_S _ P_K.start_mem_support)
    have hrh' : r < hi := by
      by_contra h
      have hEq : L₁[r]'hr = L₁[hi]'hhi := by congr 1; omega
      exact hc_notS (hEq ▸ hPK_S _ P_K.end_mem_support)
    obtain ⟨q_ct, hq_ct⟩ :=
      (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hc_comp) htb_comp)
    have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
    have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
    have hC_L1 : ∀ (k : ℕ) (hk : k < L₁.length), C[k]'(by omega) = L₁[k]'hk := fun k hk ↦ by
      simp only [hC_eq, List.getElem_append_left hk]
    have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
      simp only [hC_eq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.head_eq_getElem_zero hL2]
    let W : G.Walk (L₁[r]'hr) (L₂.head hL2) :=
      (q_ct.concat hbtb.symm).append (p'.takeUntil b (hBatt_sub_p' b hbB)).reverse
    obtain ⟨z, hz1, hz2⟩ := hCG.outer.exists_mem_support_of_alternating
      (i := lo) (j := r) (k := hi) (l := L₁.length) hlr' hrh' hhi (by omega)
      (P_K.copy (hC_L1 lo (hlo.trans hhi)).symm (hC_L1 hi hhi).symm)
      (W.copy (hC_L1 r hr).symm hCv1.symm)
    simp only [Walk.support_copy] at hz1 hz2
    rcases (Walk.mem_support_append_iff _ _).mp hz2 with h1 | h2
    · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h1
      rcases h1 with hzq | rfl
      · exact hq_ct z hzq (hPK_S z hz1)
      · exact hK_disj_p' z (hPK_sub_K z hz1) (hBatt_sub_p' z hbB)
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hK_disj_p' z (hPK_sub_K z hz1)
        (p'.support_takeUntil_subset_support (hBatt_sub_p' b hbB) h2)

private lemma cluster_bounds_of_disjoint_block [Finite V] {G : SimpleGraph V}
    {L₁ : List V} {lo hi : ℕ} {K K' S_all : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    (hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ K')
    {x y : V} {P_K : G.Walk x y} (hPK_sub_K' : ∀ t ∈ P_K.support, t ∈ K')
    {C : List V} {d : V} (hdK : d ∈ K) (hcomp_sub_K : compOf G S_all d ⊆ K)
    (hKC_in_I : ∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi)
    (hhitK' : ∀ t ∈ compOf G S_all d, t ∉ K')
    {B_att : Set V} (hBatt_le2 : B_att.ncard ≤ 2)
    (hatt_split : attachOf G S_all d ⊆
      (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att)) :
    (attachOf G S_all d).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2) := by
  classical
  have hcomp_in_Q : ∀ t ∈ compOf G S_all d,
      t ∈ Subtype.val '' compOf (G.induce K) B_K ⟨d, hdK⟩ := fun t ht ↦ by
    obtain ⟨q, hq⟩ := (mem_compOf_iff).mp ht
    have hqK : ∀ s ∈ q.support, s ∈ K := fun s hs ↦
      hcomp_sub_K ((mem_compOf_iff).mpr
        ⟨q.takeUntil s hs, fun u hu ↦ hq u (q.support_takeUntil_subset_support hs hu)⟩)
    have hqK_sup : (q.induce K hqK).support.map Subtype.val = q.support :=
      (Walk.support_map (Embedding.induce K).toHom (q.induce K hqK)).symm.trans
        (congrArg Walk.support (Walk.map_induce q hqK))
    refine ⟨⟨t, hqK t q.end_mem_support⟩, (mem_compOf_iff).mpr
      ⟨q.induce K hqK, fun s hs hsB ↦ ?_⟩, rfl⟩
    have hs_q : s.val ∈ q.support := hqK_sup ▸ List.mem_map_of_mem hs
    exact hhitK' s.val ((mem_compOf_iff).mpr
      ⟨q.takeUntil s.val hs_q, fun u hu ↦ hq u (q.support_takeUntil_subset_support hs_q hu)⟩)
      (hK'_eq ▸ ⟨s, hsB, rfl⟩)
  have hatt_PK_sub : attachOf G S_all d ∩ {t : V | t ∈ P_K.support} ⊆
      Subtype.val '' attachOf (G.induce K) B_K ⟨d, hdK⟩ := by
    rintro a ⟨ha_att, haPK⟩
    obtain ⟨-, t, ht_comp, hat⟩ := (mem_attachOf_iff).mp ha_att
    obtain ⟨tK, htK_Q, rfl⟩ := hcomp_in_Q t ht_comp
    have haK' : a ∈ K' := hPK_sub_K' a haPK
    rw [hK'_eq] at haK'; obtain ⟨aK, haK_B, rfl⟩ := haK'
    exact ⟨aK, (mem_attachOf_iff).mpr ⟨haK_B, tK, htK_Q, hat⟩, rfl⟩
  have hss := subsingleton_attach_block_induce hB_K (w := ⟨d, hdK⟩)
  have hle1_PK : (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard ≤ 1 := by
    calc (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard
        ≤ (Subtype.val '' attachOf (G.induce K) B_K ⟨d, hdK⟩).ncard :=
          Set.ncard_le_ncard hatt_PK_sub (Set.toFinite _)
      _ = (attachOf (G.induce K) B_K ⟨d, hdK⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ 1 := (Set.ncard_le_one_iff hss.finite).mpr fun ha hb ↦ hss ha hb
  refine ⟨?_, fun ⟨c, hc_comp, hcC⟩ ↦
    (hhitK' c hc_comp (hI_sub_K' c (hKC_in_I c (hcomp_sub_K hc_comp) hcC))).elim⟩
  calc (attachOf G S_all d).ncard
      ≤ ((attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att)).ncard :=
        Set.ncard_le_ncard hatt_split (Set.toFinite _)
    _ ≤ (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard +
          (attachOf G S_all d ∩ B_att).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + 2 := add_le_add hle1_PK
          ((Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hBatt_le2)

private lemma cluster_hit_block_external_le_one [Finite V] {G : SimpleGraph V}
    {K K' S_all : Set V} {B_K : Set K} (hB_K : (G.induce K).IsBlock B_K)
    (hK'_eq : K' = Subtype.val '' B_K) {x y : V} {aK bK : K'}
    {P_K : G.Walk x y} {pBot : G.Walk x y} {qK' : (G.induce K').Walk aK bK}
    (hPK_supp : P_K.support = qK'.support.map Subtype.val)
    (hPK_S : ∀ t ∈ P_K.support, t ∈ S_all)
    (hno_reentry : ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r → r ∈ pBot.support)
    {d d₀ : V} (hcomp_sub_K : compOf G S_all d ⊆ K)
    (hd₀_comp : d₀ ∈ compOf G S_all d) (hd₀K' : d₀ ∈ K')
    {B_att : Set V} (hBatt_notK' : ∀ b ∈ B_att, b ∉ K')
    (hno_both_wz : ∀ (d' : K'), d' ∉ qK'.support → ∀ (w z : V), w ∈ B_att → z ∈ B_att →
      (∃ rw0 : K', rw0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d' ∧ rw0.val ∈ pBot.support ∧
        ∃ qw : G.Walk rw0.val w, ∀ s ∈ qw.support, s ≠ rw0.val → s ≠ w → s ∈ K ∧ s ∉ K') →
      (∃ rz0 : K', rz0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d' ∧ rz0.val ∈ pBot.support ∧
        ∃ qz : G.Walk rz0.val z, ∀ s ∈ qz.support, s ≠ rz0.val → s ≠ z → s ∈ K ∧ s ∉ K') →
      w = z) :
    (attachOf G S_all d ∩ B_att).ncard ≤ 1 := by
  classical
  have hd₀'_not : (⟨d₀, hd₀K'⟩ : K') ∉ qK'.support := fun h ↦
    (notMem_of_mem_compOf hd₀_comp).right (hPK_S d₀ (hPK_supp ▸ List.mem_map.mpr ⟨_, h, rfl⟩))
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {w z} ⟨hwA, hwB⟩ ⟨hzA, hzB⟩ ↦ ?_
  have hbuild : ∀ b : V, b ∈ attachOf G S_all d → b ∈ B_att →
      ∃ r0 : K', r0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩ ∧
        r0.val ∈ pBot.support ∧
        ∃ qb : G.Walk r0.val b, ∀ s ∈ qb.support, s ≠ r0.val → s ≠ b → s ∈ K ∧ s ∉ K' := by
    intro b hbA hbB
    obtain ⟨-, tb, htb_comp, hbtb⟩ := (mem_attachOf_iff).mp hbA
    obtain ⟨q_dt, hq_dt⟩ :=
      (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hd₀_comp) htb_comp)
    have hq_dt_K : ∀ s ∈ q_dt.support, s ∈ K := fun s hs ↦
      hcomp_sub_K (mem_compOf_trans hd₀_comp ((mem_compOf_iff).mpr
        ⟨q_dt.takeUntil s hs, fun u hu ↦ hq_dt u (q_dt.support_takeUntil_subset_support hs hu)⟩))
    by_cases htbK' : tb ∈ K'
    · obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
        hB_K hK'_eq hd₀K' htbK' q_dt hq_dt_K (fun s hs hPK ↦ hq_dt s hs (hPK_S s hPK))
      refine ⟨⟨tb, htbK'⟩, (mem_compOf_iff).mpr ⟨rK', fun s hs hsq ↦
          hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩,
        hno_reentry b (hBatt_notK' b hbB) tb htbK' hbtb, Walk.cons hbtb.symm Walk.nil,
        fun s hs h1 h2 ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      exact (hs.elim h1 h2).elim
    · obtain ⟨r0, q', hr0K', hq'_sub, hq'_out, w1, hr0w1, _, _, hw1_notK'⟩ :=
        exists_last_mem_suffix K' q_dt hd₀K' htbK'
      have hr0_qdt : r0 ∈ q_dt.support := hq'_sub r0 q'.start_mem_support
      obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
        hB_K hK'_eq hd₀K' hr0K' (q_dt.takeUntil r0 hr0_qdt)
        (fun s hs ↦ hq_dt_K s (q_dt.support_takeUntil_subset_support hr0_qdt hs))
        (fun s hs hPK ↦ hq_dt s (q_dt.support_takeUntil_subset_support hr0_qdt hs) (hPK_S s hPK))
      refine ⟨⟨r0, hr0K'⟩, (mem_compOf_iff).mpr ⟨rK', fun s hs hsq ↦
          hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩,
        hno_reentry w1 hw1_notK' r0 hr0K' hr0w1.symm, q'.concat hbtb.symm, fun s hs h1 h2 ↦ ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hs
      have hsq' : s ∈ q'.support := hs.resolve_right h2
      exact ⟨hq_dt_K s (hq'_sub s hsq'), hq'_out s hsq' h1⟩
  exact hno_both_wz ⟨d₀, hd₀K'⟩ hd₀'_not w z hwB hzB (hbuild w hwA hwB) (hbuild z hzA hzB)

/-- Attachment bounds when `compOf G S_all d` meets `K'` but has no external `B_att` attachment. -/
private lemma cluster_bounds_of_hit_block_no_external [Finite V] {G : SimpleGraph V}
    {C L₁ : List V} {lo hi : ℕ} {K K' S_all B_att : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    (hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ K')
    {C_K : List K'} (hCK_vert : ∀ z : K', z.val ∈ C → z ∈ C_K)
    {aK bK : K'} {qK' : (G.induce K').Walk aK bK} (hqK'_tutte : IsTuttePath (G.induce K') C_K qK')
    {v0 v1 : V} {P_K : G.Walk v0 v1} (hPK_supp : P_K.support = qK'.support.map Subtype.val)
    (hPK_S : ∀ t ∈ P_K.support, t ∈ S_all) {d d₀ : V}
    (hcomp_sub_K : compOf G S_all d ⊆ K)
    (hKC_in_I : ∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi)
    (hd₀_comp : d₀ ∈ compOf G S_all d) (hd₀K' : d₀ ∈ K')
    (hatt_split : attachOf G S_all d ⊆
      (attachOf G S_all d ∩ {t | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att))
    (hBd_empty : attachOf G S_all d ∩ B_att = ∅) :
    (attachOf G S_all d).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2) := by
  classical
  have hatt_sub : attachOf G S_all d ⊆
      Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩ := fun a ha ↦ by
    have h1 := hatt_split ha; rw [hBd_empty, Set.union_empty] at h1
    exact cluster_attach_PK_subset_block hB_K hK'_eq hPK_supp hPK_S hcomp_sub_K hd₀_comp hd₀K' h1
  have hnc_le : (attachOf G S_all d).ncard ≤
      (attachOf (G.induce K') {t | t ∈ qK'.support} ⟨d₀, hd₀K'⟩).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hatt_sub (Set.toFinite _)
  have hd₀'_not : (⟨d₀, hd₀K'⟩ : K') ∉ qK'.support := fun h ↦
    (notMem_of_mem_compOf hd₀_comp).right (hPK_S d₀ (hPK_supp ▸ List.mem_map.mpr ⟨_, h, rfl⟩))
  refine ⟨hnc_le.trans (hqK'_tutte.attach_le_three ⟨d₀, hd₀K'⟩ hd₀'_not),
    fun ⟨c, hc_comp, hcC⟩ ↦ ?_⟩
  have hcK' : c ∈ K' := hI_sub_K' c (hKC_in_I c (hcomp_sub_K hc_comp) hcC)
  obtain ⟨q_dc, hq_dc⟩ :=
    (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hd₀_comp) hc_comp)
  obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
    hB_K hK'_eq hd₀K' hcK' q_dc
    (fun s hs ↦ hcomp_sub_K (mem_compOf_trans hd₀_comp ((mem_compOf_iff).mpr
      ⟨q_dc.takeUntil s hs, fun u hu ↦ hq_dc u (q_dc.support_takeUntil_subset_support hs hu)⟩)))
    (fun s hs hPK ↦ hq_dc s hs (hPK_S s hPK))
  exact hnc_le.trans (hqK'_tutte.attach_le_two_of_hit_cycle
    ((mem_compOf_iff).mpr ⟨rK', fun s hs hsq ↦
      hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩) (hCK_vert ⟨c, hcK'⟩ hcC))

/-- **Single-cluster rerouting theorem**: for a maximal `L₁`-span `[lo, hi]` in a circuit graph
`(G, ν, γ, C)` with outer split `C = L₁ ++ L₂` and outer-block Tutte path `p'`, there is a simple
path `P_K` from `L₁[lo]` to `L₁[hi]` inside the maximal-span cluster `InCluster G L₁ S₀ lo hi`
satisfying both Tutte attachment bounds for every vertex `d ∈ K \ P_K.support` relative to any
superset path support `S_all` containing `P_K` and `p'` and intersecting `K` only in `P_K`. -/
theorem exists_cluster_reroute_path {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.val ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.val y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.val ∈ p'.support} d).ncard ≤ 2)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
    ∃ P_K : G.Walk (L₁[lo]'hM.lo_lt) (L₁[hi]'hM.hi_lt),
      P_K.IsPath ∧ (∀ t ∈ P_K.support, t ∈ K) ∧
      (∀ (S_all : Set V),
        (∀ t ∈ P_K.support, t ∈ S_all) →
        (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t ∈ K, t ∈ S_all → t ∈ P_K.support) →
        ∀ d ∈ K, d ∉ P_K.support →
          compOf G S_all d ⊆ K ∧ (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2)) := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi t}
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hL1_nd, -, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub z hzp'; exact b.property (hbz ▸ hzL1)
  have hK_disj_p' : ∀ t ∈ K, t ∉ p'.support := fun t htK htp' ↦ by
    rcases (inCluster_iff).mp htK with hI | ⟨ht_notS, -⟩
    · obtain ⟨j, _, _, hj, rfl⟩ := (mem_intervalSet_iff).mp hI
      exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  have hxy : L₁[lo]'hM.lo_lt ≠ L₁[hi]'hM.hi_lt := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL1_nd).mp hEq; have := hM.lt; omega
  obtain ⟨B_K, hB_K, hI_sub_K', hcard_K'_lt, C_K, C_bot, aK, bK, pBotK', hhead, hlast, hCG_K',
      hCG_bot, hCK_vert, hCK_bdry, haK_CK, hbK_CK, hpBotK'_path, hpBotK'_edges, ⟨hbot_le,
      hCbot_match⟩, hno_reentry, hpend_cut⟩ :=
    exists_cluster_block_decomp hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM
  let K' : Set V := Subtype.val '' B_K
  have hBatt_le2 := cluster_external_attach_ncard_le_two hCG hL2 hC_eq hB hp'_sub hB_tutte hM
  obtain ⟨qK', hqK'_tutte, hno_both_wz⟩ := exists_cluster_block_tuttePath hCG hL2 hC_eq huL2
    hu_ne_v1 hp'_path hM.lt hM.hi_lt hxy hB_K rfl hK_disj_p' hcard_K'_lt hCG_K' hCG_bot haK_CK
    hbK_CK hhead hlast hpBotK'_path hpBotK'_edges hbot_le hCbot_match hno_reentry
    (fun t htK htK' ↦ by
      obtain ⟨r, h1, h2, h3, -, h4⟩ := hpend_cut t htK htK'; exact ⟨r, h1, h2, h3, h4⟩)
    hBatt_le2 ih
  let P_K : G.Walk (L₁[lo]'hM.lo_lt) (L₁[hi]'hM.hi_lt) :=
    (qK'.map (Embedding.induce K').toHom).copy hhead hlast
  have hPK_supp : P_K.support = qK'.support.map Subtype.val := by
    simp only [P_K, Walk.support_copy, Walk.support_map]; rfl
  have hPK_sub_K' : ∀ t ∈ P_K.support, t ∈ K' := fun t ht ↦ by
    rw [hPK_supp, List.mem_map] at ht; obtain ⟨a, -, rfl⟩ := ht; exact a.property
  have hPK_sub_K : ∀ t ∈ P_K.support, t ∈ K := fun t ht ↦ by
    obtain ⟨u0, -, rfl⟩ := hPK_sub_K' t ht; exact u0.property
  have hPK_path : P_K.IsPath := by
    rw [Walk.isPath_def, hPK_supp]
    exact hqK'_tutte.isPath.support_nodup.map Subtype.val_injective
  refine ⟨P_K, hPK_path, hPK_sub_K, fun S_all hPK_S hp'_S hS_interK d hdK _ ↦ ?_⟩
  obtain ⟨hcomp_sub_K, hKC_in_I, hatt_split⟩ :=
    cluster_comp_closed_and_attach_split hCG hL2 hC_eq hp'_disj_L1 hv2_mem hM hPK_S hp'_S
      hS_interK hdK
  refine ⟨hcomp_sub_K, ?_⟩
  by_cases hhitK' : ∃ d₀ ∈ compOf G S_all d, d₀ ∈ K'
  · obtain ⟨d₀, hd₀_comp, hd₀K'⟩ := hhitK'
    have hBd_le1 := cluster_hit_block_external_le_one hB_K rfl hPK_supp hPK_S hno_reentry
      hcomp_sub_K hd₀_comp hd₀K'
      (fun b hb hK' ↦ by obtain ⟨u0, -, rfl⟩ := hK'; exact hK_disj_p' _ u0.property hb.left)
      hno_both_wz
    by_cases hBd_ne : (attachOf G S_all d ∩ {b : V | b ∈ p'.support ∧ ∃ t ∈ K,
        t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧ G.Adj t b}).Nonempty
    · exact cluster_bounds_of_hit_block_external
        (B_att := {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ L₁[lo]'hM.lo_lt ∧ t ≠ L₁[hi]'hM.hi_lt ∧
          G.Adj t b})
        hCG hL2 hC_eq hM.lt hM.hi_lt hB_K rfl hK_disj_p' hCK_bdry hqK'_tutte hPK_supp hPK_S
        hPK_sub_K hcomp_sub_K hKC_in_I hd₀_comp hd₀K' (fun _ hb ↦ hb.left) hatt_split hBd_le1 hBd_ne
    · exact cluster_bounds_of_hit_block_no_external hB_K rfl hI_sub_K' hCK_vert hqK'_tutte hPK_supp
        hPK_S hcomp_sub_K hKC_in_I hd₀_comp hd₀K' hatt_split
        (Set.not_nonempty_iff_eq_empty.mp hBd_ne)
  · push Not at hhitK'
    exact cluster_bounds_of_disjoint_block hB_K rfl hI_sub_K' hPK_sub_K' hdK hcomp_sub_K hKC_in_I
      hhitK' hBatt_le2 hatt_split

end SingleClusterReroute

end PaperLib.PlanarHamiltonian
