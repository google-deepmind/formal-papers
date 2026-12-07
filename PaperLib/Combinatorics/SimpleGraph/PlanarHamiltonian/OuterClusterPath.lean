module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterClusterReroute

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Single-Cluster Tutte Rerouting for Part 2 of Thomassen's Proof

This module proves `exists_cluster_reroute_path`: given a maximal `L₁`-span `[lo, hi]`
(`IsMaxSpan G L₁ S₀ lo hi`) in a circuit graph `(G, ν, γ, C)` with canonical outer split
`C = L₁ ++ L₂` and a Tutte `v₁`--`u` path `P'` in the outer block `B` of `G - L₁`, the induction
hypothesis on strictly smaller circuit graphs produces a simple path `P_K` inside the Option-2
cluster `K(lo, hi)` from `L₁[lo]` to `L₁[hi]` such that every vertex of `K \ P_K.support`
satisfies the `(T1)` and `(T2)` Tutte bounds with respect to any superset path `S_all` agreeing
with `P_K` on `K` and containing `P'`.
-/

@[expose] public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

universe u

section SingleClusterReroute

variable {V : Type*}

/-- First exit of a walk from a vertex subset `D`: if `g : G.Walk u b` starts inside `D` and ends
outside `D`, there is a prefix `g₁ : G.Walk u x₀` staying inside `D` with `x₀` adjacent to some
`y₀ ∉ D` (and every vertex of `g₁` lies in `g.support` and differs from `b`). -/
private lemma exists_first_exit_walk {G : SimpleGraph V} (D : Set V) {u b : V}
    (g : G.Walk u b) (hu : u ∈ D) (hb : b ∉ D) :
    ∃ (x₀ y₀ : V) (g₁ : G.Walk u x₀),
      x₀ ∈ D ∧ y₀ ∉ D ∧ G.Adj x₀ y₀ ∧
      (∀ t ∈ g₁.support, t ∈ D ∧ t ∈ g.support ∧ t ≠ b) := by
  induction g with
  | nil => exact (hb hu).elim
  | @cons u1 u2 b1 h12 g' ih =>
    by_cases hu2 : u2 ∈ D
    · obtain ⟨x₀, y₀, g₁, hx₀, hy₀, hadj, hg₁⟩ := ih hu2 hb
      refine ⟨x₀, y₀, Walk.cons h12 g₁, hx₀, hy₀, hadj, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hu, List.mem_cons_self, fun hEq ↦ hb (hEq ▸ hu)⟩
      · exact ⟨(hg₁ t ht').1, List.mem_cons_of_mem u1 (hg₁ t ht').2.1, (hg₁ t ht').2.2⟩
    · exact ⟨u1, u2, Walk.nil, hu, hu2, h12, fun t ht ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at ht
        exact ⟨ht ▸ hu, ht ▸ List.mem_cons_self, fun hEq ↦ hb (hEq ▸ ht ▸ hu)⟩⟩

/-- Lift a walk in `G.induce U` whose vertices lie in `D ⊆ U` into `G.induce D`, preserving the
underlying vertex support. -/
private lemma lift_walk_induce_subset {G : SimpleGraph V} {U D : Set V} {a b : U}
    (g : (G.induce U).Walk a b) (hg : ∀ t ∈ g.support, t.1 ∈ D) :
    ∃ g' : (G.induce D).Walk ⟨a.1, hg a g.start_mem_support⟩ ⟨b.1, hg b g.end_mem_support⟩,
      g'.support.map Subtype.val = g.support.map Subtype.val := by
  induction g with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a1 a2 _ h12 g' ih =>
    obtain ⟨r0, hr0⟩ := ih (fun t ht ↦ hg t (List.mem_cons_of_mem a1 ht))
    exact ⟨Walk.cons (G := G.induce D)
      (u := ⟨a1.1, hg a1 (Walk.cons h12 g').start_mem_support⟩)
      (v := ⟨a2.1, hg a2 (List.mem_cons_of_mem a1 g'.start_mem_support)⟩) h12 r0,
      congrArg (a1.1 :: ·) hr0⟩

/-- If `B_K` is a block of `G.induce K`, any walk in `G` between two vertices of `K' = val '' B_K`
that stays inside `K` and avoids a set `S` can be replaced by a walk in `G.induce K'` avoiding
`Subtype.val ⁻¹' S`. -/
private lemma exists_walk_in_block_avoiding {G : SimpleGraph V} {K K' S : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) (hK'_eq : K' = Subtype.val '' B_K)
    {a b : V} (haK' : a ∈ K') (hbK' : b ∈ K') (q : G.Walk a b)
    (hqK : ∀ t ∈ q.support, t ∈ K) (hqS : ∀ t ∈ q.support, t ∉ S) :
    ∃ r : (G.induce K').Walk ⟨a, haK'⟩ ⟨b, hbK'⟩, ∀ t ∈ r.support, t.1 ∉ S := by
  have ha_BK : (⟨a, hqK a q.start_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at haK'; obtain ⟨u, huB, hua⟩ := haK'
    exact (show (⟨a, hqK a q.start_mem_support⟩ : K) = u from Subtype.ext hua.symm) ▸ huB
  have hb_BK : (⟨b, hqK b q.end_mem_support⟩ : K) ∈ B_K := by
    rw [hK'_eq] at hbK'; obtain ⟨u, huB, hub⟩ := hbK'
    exact (show (⟨b, hqK b q.end_mem_support⟩ : K) = u from Subtype.ext hub.symm) ▸ huB
  obtain ⟨rK, hrK⟩ := IsBlock.exists_walk_inside_of_walk hB_K ha_BK hb_BK (q.induce K hqK)
  have hrK_in : ∀ t ∈ rK.support, t.1 ∈ K' := fun t ht ↦ hK'_eq ▸ ⟨t, (hrK t ht).1, rfl⟩
  obtain ⟨r, hrs⟩ := lift_walk_induce_subset rK hrK_in
  refine ⟨r.copy (Subtype.ext rfl) (Subtype.ext rfl), fun t ht ↦ ?_⟩
  rw [Walk.support_copy] at ht
  have hm : t.1 ∈ rK.support.map Subtype.val := by
    rw [← hrs]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨u, hu, hut⟩ := List.mem_map.mp hm
  have hu_q : u.1 ∈ q.support := val_mem_support_of_induce (hrK u hu).2
  exact hut ▸ hqS u.1 hu_q

/-- A component of `(G.induce K) - B_K` has at most one attachment in `B_K` (by
`no_external_path_of_isBlock`). -/
private lemma subsingleton_attach_block_induce {G : SimpleGraph V} {K : Set V} {B_K : Set K}
    (hB_K : (G.induce K).IsBlock B_K) {w : K} :
    (attachOf (G.induce K) B_K w).Subsingleton := by
  classical
  intro a ha b hb
  by_contra hab
  obtain ⟨haB, y₁, hy₁, hay₁⟩ := ha
  obtain ⟨hbB, y₂, hy₂, hby₂⟩ := hb
  obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hy₁) hy₂
  let full : (G.induce K).Walk a b := Walk.cons hay₁ (q.concat hby₂.symm)
  let p : (G.induce K).Walk a b := full.bypass
  have hp_int : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∉ B_K := fun z hz hza hzb ↦ by
    have hz_full := full.support_bypass_subset_support hz
    simp only [full, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hz_full
    rcases hz_full with rfl | hzq | rfl
    · exact (hza rfl).elim
    · exact hq z hzq
    · exact (hzb rfl).elim
  have hp_len2 : 2 ≤ p.length := by
    have haux : ∀ {u v : K} (g : (G.induce K).Walk u v),
        u = a → v = b → (∀ e ∈ g.edges, e ∈ full.edges) → 2 ≤ g.length := by
      intro u v g hu hv hedges
      cases g with
      | nil => exact (hab (hu.symm.trans hv)).elim
      | @cons _ c _ hac r =>
        cases r with
        | nil =>
          have he_mem : s(a, b) ∈ full.edges := by subst hu; subst hv; exact hedges _ (by simp)
          simp only [full, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
            List.mem_append, List.not_mem_nil, or_false] at he_mem
          rcases he_mem with hEq | hmem_q | hEq
          · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact ((notMem_of_mem_compOf hy₁).2 (h2 ▸ hbB)).elim
            · exact ((notMem_of_mem_compOf hy₁).2 (h1 ▸ haB)).elim
          · exact (hq a (q.fst_mem_support_of_mem_edges hmem_q) haB).elim
          · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact ((notMem_of_mem_compOf hy₂).2 (h1 ▸ haB)).elim
            · exact ((notMem_of_mem_compOf hy₂).2 (h2 ▸ hbB)).elim
        | cons _ _ => simp
    exact haux p rfl rfl (fun _ he ↦ full.edges_bypass_subset_edges he)
  exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB_K haB hbB p full.bypass_isPath
    hp_len2 hp_int

/-- **Single-cluster rerouting theorem**: for a maximal `L₁`-span `[lo, hi]` in a circuit graph
`(G, ν, γ, C)` with outer split `C = L₁ ++ L₂` and outer-block Tutte path `p'`, there is a simple
path `P_K` from `L₁[lo]` to `L₁[hi]` inside the Option-2 cluster `K(lo, hi)` satisfying `(T1)` and
`(T2)` for every vertex `d ∈ K \ P_K.support` relative to any superset path support `S_all`
containing `P_K` and `p'` and intersecting `K` only in `P_K`. -/
theorem exists_cluster_reroute_path {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {u : V} (huL2 : u ∈ L₂) (hu_ne_v1 : u ≠ L₂.head hL2)
    {p' : G.Walk (L₂.head hL2) u} (hp'_path : p'.IsPath)
    (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.1 ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.1 ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.1 y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.1 ∈ p'.support} d).ncard ≤ 2)
    {lo hi : ℕ} (hM : IsMaxSpan G L₁ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) lo hi)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
    let K : Set V := {t | InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t}
    ∃ P_K : G.Walk (L₁[lo]'(by have := hM.hlo; have := hM.hhi; omega)) (L₁[hi]'hM.hhi),
      P_K.IsPath ∧
      (∀ t ∈ P_K.support, t ∈ K) ∧
      (∀ (S_all : Set V),
        (∀ t ∈ P_K.support, t ∈ S_all) →
        (∀ t ∈ p'.support, t ∈ S_all) →
        (∀ t ∈ K, t ∈ S_all → t ∈ P_K.support) →
        ∀ d ∈ K, d ∉ P_K.support →
          compOf G S_all d ⊆ K ∧
          (attachOf G S_all d).ncard ≤ 3 ∧
          ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2)) := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  let K : Set V := {t | InCluster G L₁ S₀ lo hi hM.hlo hM.hhi t}
  have hlo : lo < hi := hM.hlo
  have hhi : hi < L₁.length := hM.hhi
  let x : V := L₁[lo]'(by omega)
  let y : V := L₁[hi]'hhi
  change ∃ P_K : G.Walk x y,
    P_K.IsPath ∧ (∀ t ∈ P_K.support, t ∈ K) ∧
    (∀ (S_all : Set V), (∀ t ∈ P_K.support, t ∈ S_all) → (∀ t ∈ p'.support, t ∈ S_all) →
      (∀ t ∈ K, t ∈ S_all → t ∈ P_K.support) →
      ∀ d ∈ K, d ∉ P_K.support →
        compOf G S_all d ⊆ K ∧ (attachOf G S_all d).ncard ≤ 3 ∧
        ((∃ c ∈ compOf G S_all d, c ∈ C) → (attachOf G S_all d).ncard ≤ 2))
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL2_pos : 0 < L₂.length := List.length_pos_iff.mpr hL2
  have hC_L1 : ∀ (r : ℕ) (hr : r < L₁.length), C[r]'(by omega) = L₁[r]'hr := fun r hr ↦ by
    simp [hC_eq, List.getElem_append_left hr]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp [hC_eq, List.getElem_append_right le_rfl, List.head_eq_getElem_zero hL2]
  have hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁ := fun z hzp' hzL1 ↦ by
    obtain ⟨b, -, hbz⟩ := hp'_sub z hzp'
    exact b.2 (hbz ▸ hzL1)
  have hK_disj_p' : ∀ t ∈ K, t ∉ p'.support := fun t htK htp' ↦ by
    rcases htK with ⟨j, _, _, hj, rfl⟩ | ⟨ht_notS, -⟩
    · exact hp'_disj_L1 _ htp' (List.getElem_mem hj)
    · exact ht_notS (Or.inr htp')
  have hv1_notK : L₂.head hL2 ∉ K := fun h ↦ hK_disj_p' _ h p'.start_mem_support
  have hxy : x ≠ y := fun hEq ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
    have := congrArg Fin.val (hinj (a₁ := ⟨lo, by omega⟩) (a₂ := ⟨hi, hhi⟩) hEq)
    simp at this; omega
  -- Step 1: Build the subchain `L_I = L₁[lo..hi]` and cycle `C_star` in `G.induce K`, extracting
  -- the unique block `B_K` of `G.induce K` containing `L_I` and `mStar`.
  let L_I : List V := (L₁.drop lo).take (hi - lo + 1)
  have hLI_len : L_I.length = hi - lo + 1 := by
    simp only [L_I, List.length_take, List.length_drop]; omega
  have hLI_ne : L_I ≠ [] := by intro h; rw [h] at hLI_len; simp at hLI_len
  have hLI_get : ∀ (k : ℕ) (hk : k < L_I.length), L_I[k]'hk = L₁[lo + k]'(by omega) :=
    fun k hk ↦ by simp [L_I, List.getElem_take, List.getElem_drop]
  have hLI_nd : L_I.Nodup :=
    (hL12_nd.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hLI_chain : IsAdjChain G L_I := fun k hk ↦ by
    rw [hLI_get k (by omega), hLI_get (k + 1) hk]
    have hadj := hCG.outer.cycle.2.2 (lo + k) (by omega)
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)] using hadj
  have hLI_head : L_I.head hLI_ne = x := by
    rw [List.head_eq_getElem_zero, hLI_get 0 (by omega)]; simp [x]
  have hLI_last : L_I.getLast hLI_ne = y := by
    rw [List.getLast_eq_getElem, hLI_get (L_I.length - 1) (by omega)]
    dsimp only [y]; congr 1; omega
  have hLI_in_I : ∀ z ∈ L_I, z ∈ intervalSet L₁ lo hi := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨lo + k, by omega, by omega, by omega, (hLI_get k hk).symm⟩
  have hI_in_LI : ∀ z ∈ intervalSet L₁ lo hi, z ∈ L_I := by
    rintro z ⟨j, hlj, hjh, hj, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - lo, by omega, ?_⟩
    rw [hLI_get (j - lo) (by omega)]; congr 1; omega
  let p_I : G.Walk x y := (walkOfAdjChain L_I hLI_ne hLI_chain).copy hLI_head hLI_last
  have hpI_path : p_I.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, walkOfAdjChain_support]; exact hLI_nd
  have hpI_supp : p_I.support = L_I := by rw [Walk.support_copy, walkOfAdjChain_support]
  obtain ⟨wStar, hwStar_notS, hloStar, hhiStar⟩ := hM.hex
  obtain ⟨Rstar, hRstar_path, hRstar_len, hRstar_int, ⟨mStar, hmStar_supp, hmStar_x, hmStar_y,
      hmStar_comp⟩⟩ := exists_path_through_comp hloStar hhiStar hxy
  have hpI_K : ∀ t ∈ p_I.support, t ∈ K := fun t ht ↦ Or.inl (hLI_in_I t (hpI_supp ▸ ht))
  have hRstar_K : ∀ t ∈ Rstar.support, t ∈ K := fun t ht ↦ by
    by_cases htx : t = x
    · exact Or.inl ⟨lo, le_rfl, le_of_lt hlo, by omega, htx.symm⟩
    · by_cases hty : t = y
      · exact Or.inl ⟨hi, le_of_lt hlo, le_rfl, hhi, hty.symm⟩
      · have htc := hRstar_int t ht htx hty
        have ht_notS : t ∉ S₀ := (notMem_of_mem_compOf htc).2
        have hatt : attachOf G S₀ t = attachOf G S₀ wStar := attachOf_eq_of_mem_compOf htc
        exact Or.inr ⟨ht_notS, Or.inr ⟨hatt ▸ hloStar, hatt ▸ hhiStar⟩⟩
  have hxK : x ∈ K := hpI_K x p_I.start_mem_support
  have hyK : y ∈ K := hpI_K y p_I.end_mem_support
  have h1K : L₁[lo + 1]'(by omega) ∈ K := Or.inl ⟨lo + 1, by omega, by omega, by omega, rfl⟩
  have hadj01 : (G.induce K).Adj ⟨x, hxK⟩ ⟨L₁[lo + 1]'(by omega), h1K⟩ := by
    have h := hLI_chain 0 (by omega)
    rwa [hLI_get 0 (by omega), hLI_get 1 (by omega)] at h
  obtain ⟨B_K, ⟨hB_K, h01B⟩, -⟩ := hadj01.existsUnique_isBlock_superset_pair
  let K' : Set V := Subtype.val '' B_K
  have hK'_sub_K : ∀ t ∈ K', t ∈ K := fun t ⟨u, _, hut⟩ ↦ hut ▸ u.2
  have hCstar_in_BK : (∀ z ∈ intervalSet L₁ lo hi, z ∈ K') ∧ mStar ∈ K' := by
    let pIK : (G.induce K).Walk ⟨x, hxK⟩ ⟨y, hyK⟩ := p_I.induce K hpI_K
    let RstarK : (G.induce K).Walk ⟨x, hxK⟩ ⟨y, hyK⟩ := Rstar.induce K hRstar_K
    have hpIK_path : pIK.IsPath := by
      rw [Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val (by
        have hsup : ∀ {a b : V} (g : G.Walk a b) (hg : ∀ s ∈ g.support, s ∈ K),
            (g.induce K hg).support.map Subtype.val = g.support := by
          intro a b g
          induction g with
          | nil => intro _; rfl
          | cons _ _ ih => intro hg; simp
        rw [hsup p_I hpI_K]; exact hpI_path.support_nodup)
    have hRstarK_path : RstarK.IsPath := by
      rw [Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val (by
        have hsup : ∀ {a b : V} (g : G.Walk a b) (hg : ∀ s ∈ g.support, s ∈ K),
            (g.induce K hg).support.map Subtype.val = g.support := by
          intro a b g
          induction g with
          | nil => intro _; rfl
          | cons _ _ ih => intro hg; simp
        rw [hsup Rstar hRstar_K]; exact hRstar_path.support_nodup)
    have hVdisj : ∀ z ∈ pIK.support, z ∈ RstarK.support → z = ⟨x, hxK⟩ ∨ z = ⟨y, hyK⟩ := by
      intro z h1 h2
      by_contra hne; push Not at hne
      have hz1 : z.1 ∈ p_I.support := val_mem_support_of_induce h1
      have hz2 : z.1 ∈ Rstar.support := val_mem_support_of_induce h2
      have hne1 : z.1 ≠ x := fun h ↦ hne.1 (Subtype.ext h)
      have hne2 : z.1 ≠ y := fun h ↦ hne.2 (Subtype.ext h)
      obtain ⟨j, _, _, hj, hzj⟩ := hLI_in_I z.1 (hpI_supp ▸ hz1)
      exact (notMem_of_mem_compOf (hRstar_int z.1 hz2 hne1 hne2)).2
        (Or.inl (hzj ▸ List.getElem_mem hj))
    have hEdisj : ∀ e ∈ pIK.edges, e ∉ RstarK.edges := fun e h1 h2 ↦
      Sym2.ind (fun a b h1 h2 ↦ by
        have ha := hVdisj a (pIK.fst_mem_support_of_mem_edges h1)
          (RstarK.fst_mem_support_of_mem_edges h2)
        have hb := hVdisj b (pIK.snd_mem_support_of_mem_edges h1)
          (RstarK.snd_mem_support_of_mem_edges h2)
        have hab : a ≠ b := (pIK.adj_of_mem_edges h1).ne
        have he_R : s(a.1, b.1) ∈ Rstar.edges := by
          have hm : Sym2.map Subtype.val s(a, b) ∈ RstarK.edges.map (Sym2.map Subtype.val) :=
            List.mem_map.mpr ⟨s(a, b), h2, rfl⟩
          have hmap : ∀ {u0 v0 : V} (g0 : G.Walk u0 v0) (hg0 : ∀ s ∈ g0.support, s ∈ K),
              (g0.induce K hg0).edges.map (Sym2.map Subtype.val) = g0.edges := by
            intro u0 v0 g0
            induction g0 with
            | nil => intro _; rfl
            | cons _ _ ih => intro hg0; simp [ih]
          rwa [hmap Rstar hRstar_K] at hm
        have hnot_xy_R : s(x, y) ∉ Rstar.edges := by
          have haux : ∀ {u v : V} (g : G.Walk u v), u ≠ v → g.IsPath → 2 ≤ g.length →
              s(u, v) ∉ g.edges := by
            intro u v g huv hg h2 hmem
            cases g with
            | nil => simp at h2
            | @cons _ w0 _ huw0 q0 =>
              cases q0 with
              | nil => simp at h2
              | @cons _ w1 _ hw01 q1 =>
                have hnd := hg.support_nodup
                rw [Walk.edges_cons, List.mem_cons] at hmem
                rcases hmem with hEq | hmem'
                · rcases Sym2.eq_iff.mp hEq with ⟨_, hw0v⟩ | ⟨_, hvu⟩
                  · rw [Walk.support_cons, List.nodup_cons, Walk.support_cons,
                      List.nodup_cons] at hnd
                    exact hnd.2.1 (hw0v ▸ q1.end_mem_support)
                  · exact huv hvu.symm
                · rw [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 (Walk.fst_mem_support_of_mem_edges _ hmem')
          exact haux Rstar hxy hRstar_path hRstar_len
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hnot_xy_R he_R
        · exact hnot_xy_R (by rwa [Sym2.eq_swap])
        · exact hab rfl) e h1 h2
    obtain ⟨C_star, hC_star, hCstar_V, hCstar_E⟩ :=
      IsSimpleCycle.of_two_paths (fun h ↦ hxy (congrArg Subtype.val h)) hpIK_path hRstarK_path
        hVdisj hEdisj
    have he01_in : s(⟨x, hxK⟩, ⟨L₁[lo + 1]'(by omega), h1K⟩) ∈ cycleEdgeSet C_star := by
      refine (hCstar_E _).mpr (Or.inl ?_)
      have heG : s(x, L₁[lo + 1]'(by omega)) ∈ p_I.edges := by
        rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
        refine ⟨0, by omega, ?_⟩
        rw [hLI_get 0 (by omega), hLI_get 1 (by omega)]; simp [x]
      have hmap : ∀ {u0 v0 : V} (g0 : G.Walk u0 v0) (hg0 : ∀ s ∈ g0.support, s ∈ K),
          (g0.induce K hg0).edges.map (Sym2.map Subtype.val) = g0.edges := by
        intro u0 v0 g0
        induction g0 with
        | nil => intro _; rfl
        | cons _ _ ih => intro hg0; simp [ih]
      rw [← hmap p_I hpI_K, List.mem_map] at heG
      obtain ⟨eK, heK, heK_eq⟩ := heG
      have hEq : eK = s(⟨x, hxK⟩, ⟨L₁[lo + 1]'(by omega), h1K⟩) :=
        Sym2.map.injective Subtype.val_injective heK_eq
      exact hEq ▸ heK
    have hall_BK : ∀ z ∈ C_star, z ∈ B_K :=
      IsSimpleCycle.subset_isBlock_of_mem_edge hB_K hC_star (h01B (Or.inl rfl)) (h01B (Or.inr rfl))
        he01_in
    have hsup : ∀ {a b : V} (g : G.Walk a b) (hg : ∀ s ∈ g.support, s ∈ K),
        (g.induce K hg).support.map Subtype.val = g.support := by
      intro a b g
      induction g with
      | nil => intro _; rfl
      | cons _ _ ih => intro hg; simp
    refine ⟨fun z hzI ↦ ?_, ?_⟩
    · have hz_pI : z ∈ p_I.support := hpI_supp ▸ hI_in_LI z hzI
      rw [← hsup p_I hpI_K, List.mem_map] at hz_pI
      obtain ⟨u, hu, rfl⟩ := hz_pI
      exact ⟨u, hall_BK u ((hCstar_V u).mpr (Or.inl hu)), rfl⟩
    · have hm := hmStar_supp
      rw [← hsup Rstar hRstar_K, List.mem_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      exact ⟨u, hall_BK u ((hCstar_V u).mpr (Or.inr hu)), rfl⟩
  have hI_sub_K' : ∀ z ∈ intervalSet L₁ lo hi, z ∈ K' := hCstar_in_BK.1
  have hmStar_K' : mStar ∈ K' := hCstar_in_BK.2
  have hxK' : x ∈ K' := hI_sub_K' x ⟨lo, le_rfl, le_of_lt hlo, by omega, rfl⟩
  have hyK' : y ∈ K' := hI_sub_K' y ⟨hi, le_of_lt hlo, le_rfl, hhi, rfl⟩
  have hcard_K'_ge3 : 3 ≤ Nat.card K' := by
    rw [Nat.card_coe_set_eq]
    have hsub : ({x, y, mStar} : Set V) ⊆ K' := by
      rintro t (rfl | rfl | rfl)
      · exact hxK'
      · exact hyK'
      · exact hmStar_K'
    have hnc : ({x, y, mStar} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hxy, hmStar_x.symm, x]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hmStar_y.symm, y]) (Set.toFinite _),
        Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [hnc] at hle
  have hcard_K'_lt : Nat.card K' < Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    have hss : K' ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun hEq ↦
      hv1_notK (hK'_sub_K _ (hEq ▸ Set.mem_univ (L₂.head hL2)))
    exact Set.ncard_lt_ncard hss (Set.toFinite _)
  -- Step 2: Exterior reachability from `v₁ = L₂.head` for `V \ K'`.
  have hreach_K : ∀ z : V, z ∉ K → ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support, t ∉ K :=
    reach_compl_cluster hCG hL1 hL2 hC_eq hp'_disj_L1 hv2_mem hM
  have hreach_K' : ∀ z : V, z ∉ K' → ∃ q : G.Walk (L₂.head hL2) z, ∀ t ∈ q.support, t ∉ K' := by
    intro z hzK'
    by_cases hzK : z ∈ K
    · let zK : K := ⟨z, hzK⟩
      have hz_notBK : zK ∉ B_K := fun h ↦ hzK' ⟨zK, h, rfl⟩
      have hss_att := subsingleton_attach_block_induce hB_K (w := zK)
      -- Some vertex in `Q = compOf (G.induce K) B_K zK` must be adjacent in `G` to `V \ K`.
      have hex_out : ∃ t ∈ compOf (G.induce K) B_K zK, ∃ b : V, b ∉ K ∧ G.Adj t.1 b := by
        by_contra hno; push Not at hno
        have hex_c : ∃ c : V, c ≠ z ∧ c ≠ L₂.head hL2 ∧
            ∀ a ∈ attachOf (G.induce K) B_K zK, a.1 = c := by
          by_cases hne : (attachOf (G.induce K) B_K zK).Nonempty
          · obtain ⟨a0, ha0⟩ := hne
            refine ⟨a0.1, fun hEq ↦ hzK' (hEq ▸ ⟨a0, ha0.1, rfl⟩),
              fun hEq ↦ hv1_notK (hEq ▸ a0.2), fun a ha ↦ congrArg Subtype.val (hss_att ha ha0)⟩
          · refine ⟨x, fun hEq ↦ hzK' (hEq ▸ hxK'),
              fun hEq ↦ hv1_notK (hEq ▸ hxK), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
        obtain ⟨c, hcz, hcv1, hall_c⟩ := hex_c
        obtain ⟨q, hqc⟩ := hCG.exists_walk_notMem hcz.symm hcv1.symm
        let Q_V : Set V := Subtype.val '' compOf (G.induce K) B_K zK
        have hzQ : z ∈ Q_V := ⟨zK, self_mem_compOf hz_notBK, rfl⟩
        have hv1_notQ : L₂.head hL2 ∉ Q_V := fun ⟨t, _, ht⟩ ↦ hv1_notK (ht ▸ t.2)
        obtain ⟨t0, b0, g1, ⟨t0K, ht0Q, ht0_eq⟩, hb0Q, ht0b0, hg1⟩ :=
          exists_first_exit_walk Q_V q hzQ hv1_notQ
        have hb0K : b0 ∈ K := by
          by_contra hb0_notK
          exact hno t0K ht0Q b0 hb0_notK (ht0_eq ▸ ht0b0)
        have hb0_BK : (⟨b0, hb0K⟩ : K) ∈ B_K := by
          by_contra hb0_notBK
          have hadj_t0b0 : (G.induce K).Adj t0K ⟨b0, hb0K⟩ := by
            change G.Adj t0K.1 b0; rw [ht0_eq]; exact ht0b0
          have hb0_comp : (⟨b0, hb0K⟩ : K) ∈ compOf (G.induce K) B_K zK :=
            mem_compOf_of_adj ht0Q hadj_t0b0 hb0_notBK
          exact hb0Q ⟨⟨b0, hb0K⟩, hb0_comp, rfl⟩
        have hb0_att : (⟨b0, hb0K⟩ : K) ∈ attachOf (G.induce K) B_K zK :=
          ⟨hb0_BK, t0K, ht0Q, by change G.Adj b0 t0K.1; rw [ht0_eq]; exact ht0b0.symm⟩
        have hb0_eq_c : b0 = c := hall_c ⟨b0, hb0K⟩ hb0_att
        -- Show `b0 ∈ q.support`!
        have hb0_q : b0 ∈ q.support := by
          -- Wait: `exists_first_exit_walk` didn't explicitly return `b0 ∈ q.support`, so get it
          -- directly from `exists_mem_attachOf_of_walk` on `Q_Vᶜ`!
          exact (by
            have hQ_notS : z ∉ Q_Vᶜ := fun h ↦ h hzQ
            have hv1_S : L₂.head hL2 ∈ Q_Vᶜ := hv1_notQ
            obtain ⟨b1, ⟨hb1Q, y1, hy1_comp, hb1y1⟩, hb1q⟩ :=
              exists_mem_attachOf_of_walk hQ_notS hv1_S q
            have hy1Q : y1 ∈ Q_V := by
              have h1 := (notMem_of_mem_compOf hy1_comp).2
              exact of_not_not h1
            obtain ⟨y1K, hy1K_Q, rfl⟩ := hy1Q
            have hb1K : b1 ∈ K := by
              by_contra hb1_notK; exact hno y1K hy1K_Q b1 hb1_notK hb1y1.symm
            have hb1_BK : (⟨b1, hb1K⟩ : K) ∈ B_K := by
              by_contra hb1_notBK
              exact hb1Q ⟨⟨b1, hb1K⟩, mem_compOf_of_adj hy1K_Q hb1y1.symm hb1_notBK, rfl⟩
            have hb1_att : (⟨b1, hb1K⟩ : K) ∈ attachOf (G.induce K) B_K zK :=
              ⟨hb1_BK, y1K, hy1K_Q, hb1y1⟩
            exact (hqc ((hall_c ⟨b1, hb1K⟩ hb1_att) ▸ hb1q)).elim)
        exact hqc (hb0_eq_c ▸ hb0_q)
      obtain ⟨t, htQ, b, hb_notK, htb⟩ := hex_out
      obtain ⟨q_v1b, hq_v1b⟩ := hreach_K b hb_notK
      obtain ⟨q_tz, hq_tz⟩ := mem_compOf_symm htQ
      let q_tzG : G.Walk t.1 z := q_tz.map (Embedding.induce K).toHom
      refine ⟨q_v1b.append (Walk.cons htb.symm q_tzG), fun s hs ↦ ?_⟩
      rcases (Walk.mem_support_append_iff _ _).mp hs with h1 | h2
      · exact fun hsK' ↦ hq_v1b s h1 (hK'_sub_K s hsK')
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact fun hsK' ↦ hb_notK (hK'_sub_K _ hsK')
        · obtain ⟨u0, hu0, rfl⟩ := mem_support_map_induce q_tz h3
          exact fun ⟨u1, hu1B, hu1eq⟩ ↦
            hq_tz u0 hu0 ((show u0 = u1 from Subtype.ext hu1eq.symm) ▸ hu1B)
    · obtain ⟨q, hq⟩ := hreach_K z hzK
      exact ⟨q, fun t ht htK' ↦ hq t ht (hK'_sub_K t htK')⟩
  -- Step 3: Obtain circuit graph `(K', C_K)` via `hCG.of_outerDeleted_block` and split along `L_I`!
  have hK'_2conn : (G.induce K').IsVertexConnected 2 :=
    isVertexConnected_two_induce_image_of_isBlock hB_K hcard_K'_ge3
  have hv1_C : L₂.head hL2 ∈ C := hC_eq ▸ List.mem_append_right L₁ (List.head_mem hL2)
  have hv1_notK' : L₂.head hL2 ∉ K' := fun h ↦ hv1_notK (hK'_sub_K _ h)
  obtain ⟨C_K, hCG_K', hCK_vert, hCK_edge, hCK_out, hCK_bdry⟩ :=
    hCG.of_outerDeleted_block hv1_C hv1_notK' hK'_2conn hreach_K'
  -- Lift `L_I` to `A_K' : List K'` and split `C_K` into `pTop` (`L_I`) and `pBot` + `C_bot`!
  let A_K' : List K' := L_I.pmap (fun a ha ↦ ⟨a, hI_sub_K' a (hLI_in_I a ha)⟩) (fun _ h ↦ h)
  have hAK'_map : A_K'.map Subtype.val = L_I := by simp [A_K']
  have hAK'_len : A_K'.length = L_I.length := by
    have := congrArg List.length hAK'_map; simpa using this
  have hAK'_ne : A_K' ≠ [] := by intro h; rw [h] at hAK'_len; simp [hLI_len] at hAK'_len
  have hAK'_nd : A_K'.Nodup := List.Nodup.of_map Subtype.val (hAK'_map ▸ hLI_nd)
  have hAK'_get : ∀ (k : ℕ) (hk : k < A_K'.length), (A_K'[k]'hk).1 = L_I[k]'(hAK'_len ▸ hk) :=
    fun k hk ↦ by
      have h1 := congrArg (fun M ↦ M[k]?) hAK'_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (hAK'_len ▸ hk), Option.map_some, Option.some.injEq] at h1
      exact h1
  have hAK'_sub_CK : ∀ a ∈ A_K', a ∈ C_K := fun a ha ↦ by
    have haI : a.1 ∈ L_I := hAK'_map ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨j, _, _, hj, haj⟩ := hLI_in_I a.1 haI
    exact hCK_vert a (hC_eq ▸ List.mem_append_left L₂ (haj ▸ List.getElem_mem hj))
  have hAK'_edges : ∀ (k : ℕ) (hk : k + 1 < A_K'.length),
      s(A_K'[k]'(by omega), A_K'[k + 1]'hk) ∈ cycleEdgeSet C_K := fun k hk ↦ by
    refine hCK_edge _ _ ?_
    rw [hAK'_get k (by omega), hAK'_get (k + 1) hk, hLI_get k (by omega),
      hLI_get (k + 1) (by omega)]
    refine ⟨lo + k, by omega, ?_⟩
    have hm : (lo + k + 1) % C.length = lo + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, hC_L1 (lo + k) (by omega), hC_L1 (lo + (k + 1)) (by omega)]
  obtain ⟨C_bot, pTopK', pBotK', hCG_bot, hCbot_mem, hCbot_edges, hpTopK'_path, hpBotK'_path,
      hpTopK'_supp, hK'_inter, hCK_covV, hCK_covE, hK'_disjE, hbot_le, hCbot_match⟩ :=
    IsCircuitGraph.split_along_subchain hCG_K' hAK'_ne (by omega) hAK'_nd hAK'_sub_CK hAK'_edges
  have hAK'_head : (A_K'.head hAK'_ne).1 = x := by
    rw [List.head_eq_getElem_zero, hAK'_get 0 (by omega),
      ← List.head_eq_getElem_zero hLI_ne, hLI_head]
  have hAK'_last : (A_K'.getLast hAK'_ne).1 = y := by
    rw [List.getLast_eq_getElem, hAK'_get (A_K'.length - 1) (by omega)]
    have hidx : L_I[A_K'.length - 1]'(by omega) = L_I[L_I.length - 1]'(by omega) := by
      congr 1; omega
    rw [hidx, ← List.getLast_eq_getElem hLI_ne, hLI_last]
  have hAK'_head_hom : (Embedding.induce (G := G) K').toHom (A_K'.head hAK'_ne) = x := hAK'_head
  have hAK'_last_hom : (Embedding.induce (G := G) K').toHom (A_K'.getLast hAK'_ne) = y := hAK'_last
  let pTop : G.Walk x y :=
    (pTopK'.map (Embedding.induce K').toHom).copy hAK'_head_hom hAK'_last_hom
  let pBot : G.Walk x y :=
    (pBotK'.map (Embedding.induce K').toHom).copy hAK'_head_hom hAK'_last_hom
  have hpTop_supp : pTop.support = L_I := by
    dsimp only [pTop]; rw [Walk.support_copy, Walk.support_map, hpTopK'_supp]; exact hAK'_map
  have hpBot_supp_map : pBot.support = pBotK'.support.map Subtype.val := by
    dsimp only [pBot]; rw [Walk.support_copy, Walk.support_map]; rfl
  have hpBot_path : pBot.IsPath := by
    rw [Walk.isPath_def, hpBot_supp_map]
    exact hpBotK'_path.support_nodup.map Subtype.val_injective
  have hpBot_sub_K' : ∀ t ∈ pBot.support, t ∈ K' := fun t ht ↦ by
    rw [hpBot_supp_map, List.mem_map] at ht; obtain ⟨a, -, rfl⟩ := ht; exact a.2
  have hpBot_len : pBot.support.length = pBotK'.support.length := by
    rw [hpBot_supp_map, List.length_map]
  have hpBot_get : ∀ (i : ℕ) (hi : i < pBot.support.length),
      pBot.support[i]'hi = (pBotK'.support[i]'(hpBot_len ▸ hi)).1 := fun i hi ↦ by
    simp only [hpBot_supp_map, List.getElem_map]
  -- Step 4: Planar no-reentry on `(K', C_K)`: every neighbor in `K'` of `b ∉ K'` lies on `pBot`!
  have hno_reentry : ∀ b : V, b ∉ K' → ∀ r ∈ K', G.Adj b r → r ∈ pBot.support := by
    let C_rot : List V := C.rotate (hi + 1)
    let C_out : List V := C.drop (hi + 1) ++ C.take lo
    have hCrot_eq : C_rot = C_out ++ L_I := by
      have h1 : C.take (hi + 1) = C.take lo ++ L_I := by
        have htake_C : C.take (hi + 1) = L₁.take (hi + 1) := by
          rw [hC_eq, List.take_append_of_le_length (by omega)]
        have htake_lo : C.take lo = L₁.take lo := by
          rw [hC_eq, List.take_append_of_le_length (by omega)]
        rw [htake_C, htake_lo]
        refine List.ext_getElem (by simp [hLI_len]; omega) fun i hi1 hi2 ↦ ?_
        rw [List.length_take] at hi1
        by_cases hilt : i < lo
        · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
        · rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
          have hlen_t : (L₁.take lo).length = lo := List.length_take_of_le (by omega)
          simp only [hlen_t, hLI_get (i - lo) (by omega)]
          congr 1; omega
      simp only [C_rot, List.rotate_eq_drop_append_take (by omega : hi + 1 ≤ C.length), h1,
        C_out, List.append_assoc]
    have hCout_ne : C_out ≠ [] := by
      intro h0
      have hlen0 := congrArg List.length h0
      simp only [C_out, List.length_append, List.length_drop, List.length_take,
        List.length_nil] at hlen0
      omega
    have hCout_out : ∀ z ∈ C_out, z ∉ K' := fun z hz hzK' ↦ by
      have hzK : z ∈ K := hK'_sub_K z hzK'
      have hzC : z ∈ C := by
        rw [List.mem_append] at hz
        exact hz.elim List.mem_of_mem_drop List.mem_of_mem_take
      rcases hzK with ⟨j, hlj, hjh, hj, rfl⟩ | ⟨hz_notS, -⟩
      · have hLI_mem : L₁[j]'hj ∈ L_I := hI_in_LI _ ⟨j, hlj, hjh, hj, rfl⟩
        have hnd_rot : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
        rw [hCrot_eq, List.nodup_append] at hnd_rot
        exact hnd_rot.2.2 _ hz _ hLI_mem rfl
      · rcases List.mem_append.mp (hC_eq ▸ hzC) with hz1 | hz2
        · exact hz_notS (Or.inl hz1)
        · -- `L₂` vertices outside `S₀` cannot be in `K` (`disjoint_cycle_of_attachL1_nonempty`).
          have hz_notI : z ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, hzr⟩ ↦
            hz_notS (Or.inl (hzr ▸ List.getElem_mem hr))
          obtain ⟨-, hcond⟩ := (hK'_sub_K z hzK').resolve_left hz_notI
          have hA1 : ∃ a ∈ attachOf G S₀ z, a ∈ L₁ := by
            rcases hcond with ⟨a, ha, ⟨r, _, _, hr, rfl⟩⟩ | ⟨hlo_a, _⟩
            · exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
            · exact ⟨x, hlo_a, List.getElem_mem _⟩
          exact disjoint_cycle_of_attachL1_nonempty hCG hL2 hC_eq hp'_disj_L1 hv2_mem hA1
            z (self_mem_compOf hz_notS) hzC
    have hconn_out : (G.induce (K'ᶜ : Set V)).Connected := by
      have : Nonempty (K'ᶜ : Set V) := ⟨⟨L₂.head hL2, hv1_notK'⟩⟩
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      obtain ⟨qa, hqa⟩ := hreach_K' a.1 a.2
      obtain ⟨qb, hqb⟩ := hreach_K' b.1 b.2
      exact ⟨(qa.reverse.induce (K'ᶜ : Set V) (fun t ht ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at ht; exact hqa t ht)).append
        (qb.induce (K'ᶜ : Set V) hqb)⟩
    have hCB_edges : ∀ e : Sym2 V,
        e ∈ cycleEdgeSet (C_K.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges := fun e ↦ by
      have hmap_CE : cycleEdgeSet (C_K.map Subtype.val) =
          Sym2.map Subtype.val '' cycleEdgeSet C_K := by
        ext e0; constructor
        · rintro ⟨i, hi, rfl⟩
          rw [List.length_map] at hi
          refine ⟨s(C_K[i]'hi, C_K[(i + 1) % C_K.length]'(Nat.mod_lt _ (by omega))),
            ⟨i, hi, rfl⟩, ?_⟩
          simp
        · rintro ⟨eK, ⟨i, hi, rfl⟩, rfl⟩
          refine ⟨i, by rw [List.length_map]; exact hi, ?_⟩
          simp
      rw [hmap_CE]
      constructor
      · rintro ⟨eK, heK, rfl⟩
        rcases (hCK_covE eK).mp heK with h1 | h2
        · left; dsimp only [pTop]; rw [Walk.edges_copy, Walk.edges_map]
          exact List.mem_map.mpr ⟨eK, h1, rfl⟩
        · right; dsimp only [pBot]; rw [Walk.edges_copy, Walk.edges_map]
          exact List.mem_map.mpr ⟨eK, h2, rfl⟩
      · rintro (h1 | h2)
        · dsimp only [pTop] at h1; rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at h1
          obtain ⟨eK, heK, rfl⟩ := h1
          exact ⟨eK, (hCK_covE eK).mpr (Or.inl heK), rfl⟩
        · dsimp only [pBot] at h2; rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at h2
          obtain ⟨eK, heK, rfl⟩ := h2
          exact ⟨eK, (hCK_covE eK).mpr (Or.inr heK), rfl⟩
    exact (hCG.rotate (hi + 1)).outer.planar_no_reentry hCG_K'.outer hCK_out hCrot_eq hCout_ne
      hLI_ne hCout_out hLI_head hLI_last hpTop_supp hpBot_sub_K'
      (fun t h1 h2 ↦ by
        dsimp only [pTop] at h1; dsimp only [pBot] at h2
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at h1 h2
        obtain ⟨a1, ha1, rfl⟩ := h1
        obtain ⟨a2, ha2, ha12⟩ := h2
        have hEq : a1 = a2 := Subtype.ext ha12.symm
        rcases hK'_inter a1 ha1 (hEq ▸ ha2) with rfl | rfl
        · exact Or.inl hAK'_head
        · exact Or.inr hAK'_last)
      hCB_edges hconn_out
  -- Step 5: Pendant-component unique cut-vertex lemma (`hpend_cut`):
  -- every `t ∈ K \ K'` attaches to a UNIQUE `r ∈ pBot.support \ {x, y}` in `K'`, via a walk
  -- whose internal vertices lie in `K \ K'`.
  have hpend_cut : ∀ (t : V) (htK : t ∈ K), t ∉ K' →
      ∃ r : V, r ∈ pBot.support ∧ r ≠ x ∧ r ≠ y ∧
        (∀ a ∈ attachOf (G.induce K) B_K ⟨t, htK⟩, a.1 = r) ∧
        ∃ q : G.Walk r t, ∀ s ∈ q.support, s ≠ r → s ∈ K ∧ s ∉ K' := by
    intro t htK ht_notK'
    let tK : K := ⟨t, htK⟩
    have ht_notBK : tK ∉ B_K := fun h ↦ ht_notK' ⟨tK, h, rfl⟩
    have ht_notI : t ∉ intervalSet L₁ lo hi := fun h ↦ ht_notK' (hI_sub_K' t h)
    obtain ⟨ht_notS, ht_cond⟩ := htK.resolve_left ht_notI
    have hss := subsingleton_attach_block_induce hB_K (w := tK)
    -- `t` reaches some `a ∈ intervalSet ⊆ K'` inside `compOf G S₀ t ∪ {a} ⊆ K`, so `attachOf`
    -- in `(G.induce K, B_K)` is nonempty!
    have hex_att : (attachOf (G.induce K) B_K tK).Nonempty := by
      have hex_aI : ∃ a ∈ attachOf G S₀ t, a ∈ intervalSet L₁ lo hi := by
        rcases ht_cond with ⟨a, ha, ⟨r, hlr, hrh, hr, rfl⟩⟩ | ⟨hlo_a, _⟩
        · exact ⟨L₁[r]'hr, ha, ⟨r, le_of_lt hlr, le_of_lt hrh, hr, rfl⟩⟩
        · exact ⟨x, hlo_a, ⟨lo, le_rfl, le_of_lt hlo, by omega, rfl⟩⟩
      obtain ⟨a, ⟨-, y0, ⟨q0, hq0⟩, hay0⟩, haI⟩ := hex_aI
      let q_ta : G.Walk t a := q0.concat hay0.symm
      have hq_K : ∀ s ∈ q_ta.support, s ∈ K := fun s hs ↦ by
        simp only [q_ta, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
        rcases hs with hsq | rfl
        · have hs_comp : s ∈ compOf G S₀ t :=
            ⟨q0.takeUntil s hsq, fun z hz ↦ hq0 z (q0.support_takeUntil_subset_support hsq hz)⟩
          have hs_notS : s ∉ S₀ := (notMem_of_mem_compOf hs_comp).2
          have hatt : attachOf G S₀ s = attachOf G S₀ t := attachOf_eq_of_mem_compOf hs_comp
          exact Or.inr ⟨hs_notS, by rwa [hatt]⟩
        · exact Or.inl haI
      have ha_BK : (⟨a, hq_K a q_ta.end_mem_support⟩ : K) ∈ B_K := by
        obtain ⟨u, huB, hua⟩ := hI_sub_K' a haI
        exact (show (⟨a, _⟩ : K) = u from Subtype.ext hua.symm) ▸ huB
      obtain ⟨rK, hrK, -⟩ := exists_mem_attachOf_of_walk ht_notBK ha_BK (q_ta.induce K hq_K)
      exact ⟨rK, hrK⟩
    obtain ⟨rK, hrK⟩ := hex_att
    have ⟨hrK_B, yK, hyK_comp, hrKyK⟩ := hrK
    have hrK_K' : rK.1 ∈ K' := ⟨rK, hrK_B, rfl⟩
    have hyK_notK' : yK.1 ∉ K' := fun ⟨u, huB, huy⟩ ↦
      (notMem_of_mem_compOf hyK_comp).2 ((show yK = u from Subtype.ext huy.symm) ▸ huB)
    have hr_pBot : rK.1 ∈ pBot.support := hno_reentry yK.1 hyK_notK' rK.1 hrK_K' hrKyK.symm
    -- Show `rK.1 ≠ x` and `rK.1 ≠ y`!
    have hr_ne_xy : rK.1 ≠ x ∧ rK.1 ≠ y := by
      have hne_end : ∀ c : V, c ∈ S₀ → (c = x ∨ c = y) → rK.1 ≠ c := fun c hcS hc_xy hEq ↦ by
        -- Since `rK.1 = c ∈ S₀`, `compOf G S₀ t ⊆ val '' compOf (G.induce K) B_K tK`!
        have hcomp_in_Q : ∀ z ∈ compOf G S₀ t, z ∈ Subtype.val '' compOf (G.induce K) B_K tK := by
          intro z ⟨q, hq⟩
          have hq_K : ∀ s ∈ q.support, s ∈ K := fun s hs ↦ by
            have hs_c : s ∈ compOf G S₀ t :=
              ⟨q.takeUntil s hs, fun w hw ↦ hq w (q.support_takeUntil_subset_support hs hw)⟩
            have hatt : attachOf G S₀ s = attachOf G S₀ t := attachOf_eq_of_mem_compOf hs_c
            exact Or.inr ⟨(notMem_of_mem_compOf hs_c).2, by rwa [hatt]⟩
          refine ⟨⟨z, hq_K z q.end_mem_support⟩, ⟨q.induce K hq_K, fun s hs hsB ↦ ?_⟩, rfl⟩
          -- Walking along `q.induce K` to `s ∈ B_K` must hit `attachOf (G.induce K) B_K tK = {rK}`!
          obtain ⟨aK, haK, haK_q⟩ := exists_mem_attachOf_of_walk ht_notBK hsB
            ((q.induce K hq_K).takeUntil s hs)
          have haK_eq : aK = rK := hss haK hrK
          have ha_supp : aK.1 ∈ q.support :=
            val_mem_support_of_induce ((q.induce K hq_K).support_takeUntil_subset_support hs haK_q)
          exact hq aK.1 ha_supp (haK_eq ▸ hEq ▸ hcS)
        -- Then every `a ∈ attachOf G S₀ t ∩ intervalSet` must equal `rK.1 = c`!
        have hall_eq_c : ∀ a ∈ attachOf G S₀ t, a ∈ intervalSet L₁ lo hi → a = c := by
          rintro a ⟨-, y1, hy1, hay1⟩ haI
          obtain ⟨y1K, hy1K_Q, rfl⟩ := hcomp_in_Q y1 hy1
          have haK : a ∈ K := Or.inl haI
          have haBK : (⟨a, haK⟩ : K) ∈ B_K := by
            obtain ⟨u, huB, hua⟩ := hI_sub_K' a haI
            exact (show (⟨a, haK⟩ : K) = u from Subtype.ext hua.symm) ▸ huB
          have ha_att : (⟨a, haK⟩ : K) ∈ attachOf (G.induce K) B_K tK :=
            ⟨haBK, y1K, hy1K_Q, hay1⟩
          exact (congrArg Subtype.val (hss ha_att hrK)).trans hEq
        rcases ht_cond with ⟨a, ha, ⟨r, hlr, hrh, hr, rfl⟩⟩ | ⟨hlo_a, hhi_a⟩
        · have ha_eq := hall_eq_c (L₁[r]'hr) ha ⟨r, le_of_lt hlr, le_of_lt hrh, hr, rfl⟩
          have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.1
          rcases hc_xy with rfl | rfl
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨lo, by omega⟩) ha_eq)
            simp at this; omega
          · have := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨hi, hhi⟩) ha_eq)
            simp at this; omega
        · have hx_eq := hall_eq_c x hlo_a ⟨lo, le_rfl, le_of_lt hlo, by omega, rfl⟩
          have hy_eq := hall_eq_c y hhi_a ⟨hi, le_of_lt hlo, le_rfl, hhi, rfl⟩
          exact hxy (hx_eq.trans hy_eq.symm)
      exact ⟨hne_end x (Or.inl (List.getElem_mem _)) (Or.inl rfl),
        hne_end y (Or.inl (List.getElem_mem _)) (Or.inr rfl)⟩
    obtain ⟨q_yt, hq_yt⟩ := mem_compOf_symm hyK_comp
    let q_rt : G.Walk rK.1 t := Walk.cons hrKyK (q_yt.map (Embedding.induce K).toHom)
    refine ⟨rK.1, hr_pBot, hr_ne_xy.1, hr_ne_xy.2,
      fun a ha ↦ congrArg Subtype.val (hss ha hrK), q_rt, fun s hs hsr ↦ ?_⟩
    rcases List.mem_cons.mp hs with h1 | h2
    · exact (hsr h1).elim
    · obtain ⟨u0, hu0, rfl⟩ := mem_support_map_induce q_yt h2
      exact ⟨u0.2, fun ⟨u1, hu1B, hu1eq⟩ ↦
        hq_yt u0 hu0 ((show u0 = u1 from Subtype.ext hu1eq.symm) ▸ hu1B)⟩
  -- Step 6: Bound `B_att := {b ∈ p'.support | ∃ t ∈ K, t ≠ x ∧ t ≠ y ∧ G.Adj t b}` via Claim 1!
  let B_att : Set V := {b : V | b ∈ p'.support ∧ ∃ t ∈ K, t ≠ x ∧ t ≠ y ∧ G.Adj t b}
  have hBatt_le2 : B_att.ncard ≤ 2 := by
    by_cases hne : B_att.Nonempty
    · obtain ⟨b0, hb0p', t0, ht0K, ht0x, ht0y, ht0b0⟩ := hne
      have hb0_notK : b0 ∉ K := fun h ↦ hK_disj_p' b0 h hb0p'
      have ht0_notS : t0 ∉ S₀ :=
        (adj_compl_cluster_mem_p' hCG hL2 hC_eq hp'_disj_L1 hM ht0K ht0x ht0y hb0_notK ht0b0).1
      have hBatt_sub : B_att ⊆ attachOf G S₀ t0 ∩ {z : V | z ∈ p'.support} := by
        rintro b ⟨hbp', t, htK, htx, hty, htb⟩
        have hb_notK : b ∉ K := fun h ↦ hK_disj_p' b h hbp'
        have ht_notS : t ∉ S₀ :=
          (adj_compl_cluster_mem_p' hCG hL2 hC_eq hp'_disj_L1 hM htK htx hty hb_notK htb).1
        have hA2_0 : ∃ b' ∈ attachOf G S₀ t0, b' ∈ p'.support :=
          ⟨b0, ⟨Or.inr hb0p', t0, self_mem_compOf ht0_notS, ht0b0.symm⟩, hb0p'⟩
        have hA2_t : ∃ b' ∈ attachOf G S₀ t, b' ∈ p'.support :=
          ⟨b, ⟨Or.inr hbp', t, self_mem_compOf ht_notS, htb.symm⟩, hbp'⟩
        have hsame := eq_compOf_of_attachP'_in_cluster hCG hL2 hC_eq hp'_disj_L1 hM ht0_notS
          ht_notS ht0K htK hA2_0 hA2_t
        exact ⟨⟨Or.inr hbp', t, hsame, htb.symm⟩, hbp'⟩
      have hA1_0 : ∃ a ∈ attachOf G S₀ t0, a ∈ L₁ := by
        have ht0_notI : t0 ∉ intervalSet L₁ lo hi := fun ⟨r, _, _, hr, htr⟩ ↦
          ht0_notS (Or.inl (htr ▸ List.getElem_mem hr))
        obtain ⟨-, hcond⟩ := ht0K.resolve_left ht0_notI
        rcases hcond with ⟨a, ha, ⟨r, _, _, hr, rfl⟩⟩ | ⟨hlo_a, _⟩
        · exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
        · exact ⟨x, hlo_a, List.getElem_mem _⟩
      exact (Set.ncard_le_ncard hBatt_sub (Set.toFinite _)).trans
        (ncard_attachP'_le_two_of_attachL1_nonempty hB hp'_sub hB_tutte hA1_0)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
  -- Step 7: Choose the separating vertex / edge `e_K ∈ pBotK'.edges ⊆ cycleEdgeSet C_K` and call
  -- `ih`: no component of `(G.induce K') - qK'` has both a `w`- and `z`-effective attachment when
  -- `B_att = {w, z}` (`w ≠ z`).
  have hex_qK' : ∃ qK' : (G.induce K').Walk (A_K'.head hAK'_ne) (A_K'.getLast hAK'_ne),
      IsTuttePath (G.induce K') C_K qK' ∧
      (∀ (d₀ : K'), d₀ ∉ qK'.support →
        ∀ (w z : V), w ∈ B_att → z ∈ B_att →
        (∃ rw0 : K', rw0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧
          rw0.1 ∈ pBot.support ∧
          ∃ qw : G.Walk rw0.1 w, ∀ s ∈ qw.support, s ≠ rw0.1 → s ≠ w → s ∈ K ∧ s ∉ K') →
        (∃ rz0 : K', rz0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧
          rz0.1 ∈ pBot.support ∧
          ∃ qz : G.Walk rz0.1 z, ∀ s ∈ qz.support, s ≠ rz0.1 → s ≠ z → s ∈ K ∧ s ∉ K') →
        w = z) := by
    by_cases hle1 : B_att.ncard ≤ 1
    · -- Case A: `B_att.ncard ≤ 1`: pick ANY edge of `pBotK'`!
      have hpBot_edges_ne : pBotK'.edges ≠ [] := by
        intro h0
        have hlen0 : pBotK'.length = 0 := by
          have := Walk.length_edges pBotK'; rw [h0] at this; exact this.symm
        have hEq := Walk.eq_of_length_eq_zero hlen0
        exact hxy (hAK'_head.symm.trans ((congrArg Subtype.val hEq).trans hAK'_last))
      let eK : Sym2 K' := pBotK'.edges.head hpBot_edges_ne
      have heK_CK : eK ∈ cycleEdgeSet C_K :=
        (hCK_covE eK).mpr (Or.inr (List.head_mem hpBot_edges_ne))
      obtain ⟨qK', hqK'_tutte, -⟩ := ih hcard_K'_lt hCG_K'
        (hAK'_sub_CK _ (List.head_mem hAK'_ne)) (hAK'_sub_CK _ (List.getLast_mem hAK'_ne))
        (fun hEq ↦ hxy (hAK'_head.symm.trans ((congrArg Subtype.val hEq).trans hAK'_last)))
        heK_CK
      exact ⟨qK', hqK'_tutte, fun _ _ w z hw hz _ _ ↦
        (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 hw hz⟩
    · -- Case B: `B_att.ncard = 2`, say `B_att = {w0, z0}` with `idxOf w0 < idxOf z0` on `p'`!
      have hcard2 : B_att.ncard = 2 := by omega
      obtain ⟨a0, b0, hab0, hBatt_eq⟩ := Set.ncard_eq_two.mp hcard2
      have ha0_p' : a0 ∈ p'.support := (hBatt_eq ▸ Set.mem_insert a0 {b0} : a0 ∈ B_att).1
      have hb0_p' : b0 ∈ p'.support :=
        (hBatt_eq ▸ Set.mem_insert_of_mem a0 (Set.mem_singleton b0) : b0 ∈ B_att).1
      have hidx_ne : p'.support.idxOf a0 ≠ p'.support.idxOf b0 := fun hEq ↦ by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha0_p')
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb0_p')
        have h3 : p'.support[p'.support.idxOf a0]'(List.idxOf_lt_length_of_mem ha0_p') =
            p'.support[p'.support.idxOf b0]'(List.idxOf_lt_length_of_mem hb0_p') := by congr 1
        exact hab0 (h1.symm.trans (h3.trans h2))
      have hex_ord : ∃ w0 z0 : V, w0 ≠ z0 ∧ B_att = {w0, z0} ∧
          w0 ∈ p'.support ∧ z0 ∈ p'.support ∧ p'.support.idxOf w0 < p'.support.idxOf z0 := by
        by_cases hlt : p'.support.idxOf a0 < p'.support.idxOf b0
        · exact ⟨a0, b0, hab0, hBatt_eq, ha0_p', hb0_p', hlt⟩
        · exact ⟨b0, a0, hab0.symm, by rw [hBatt_eq, Set.pair_comm], hb0_p', ha0_p', by omega⟩
      obtain ⟨w0, z0, hw0z0, hBatt_wz, hw0_p', hz0_p', hwz_ord⟩ := hex_ord
      -- Effective attachments of `z0` on `pBot.support` (indices in `1 .. len - 2`).
      let Pz : Fin pBot.support.length → Prop := fun j ↦
        0 < j.1 ∧ j.1 < pBot.support.length - 1 ∧
        ∃ qz : G.Walk (pBot.support[j.1]'j.2) z0,
          ∀ s ∈ qz.support, s ≠ pBot.support[j.1]'j.2 → s ≠ z0 → s ∈ K ∧ s ∉ K'
      let Iz : Finset ℕ := (Finset.univ.filter Pz).image Fin.val
      have hIz_ne : Iz.Nonempty := by
        have hz0_B : z0 ∈ B_att := hBatt_wz ▸ Set.mem_insert_of_mem w0 (Set.mem_singleton z0)
        obtain ⟨-, tz, htzK, htzx, htzy, htzz0⟩ := hz0_B
        by_cases htzK' : tz ∈ K'
        · have htz_pBot : tz ∈ pBot.support :=
            hno_reentry z0 (fun h ↦ hK_disj_p' z0 (hK'_sub_K z0 h) hz0_p') tz htzK' htzz0.symm
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp htz_pBot
          have hj_pos : 0 < j := by
            by_contra h0; have hj0 : j = 0 := by omega
            subst hj0; rw [← List.head_eq_getElem_zero (Walk.support_ne_nil pBot),
              Walk.head_support] at hj_eq
            exact htzx hj_eq.symm
          have hj_lt : j < pBot.support.length - 1 := by
            by_contra h1; have hjl : j = pBot.support.length - 1 := by omega
            subst hjl; rw [← List.getLast_eq_getElem (Walk.support_ne_nil pBot),
              Walk.getLast_support] at hj_eq
            exact htzy hj_eq.symm
          refine ⟨j, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hj_pos, hj_lt, Walk.cons (hj_eq.symm ▸ htzz0) Walk.nil, fun s hs h1 h2 ↦ ?_⟩, rfl⟩⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          exact (hs.elim h1 h2).elim
        · obtain ⟨rz, hrz_pBot, hrzx, hrzy, -, q_rt, hq_rt⟩ := hpend_cut tz htzK htzK'
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hrz_pBot
          have hj_pos : 0 < j := by
            by_contra h0; have hj0 : j = 0 := by omega
            subst hj0; rw [← List.head_eq_getElem_zero (Walk.support_ne_nil pBot),
              Walk.head_support] at hj_eq
            exact hrzx hj_eq.symm
          have hj_lt : j < pBot.support.length - 1 := by
            by_contra h1; have hjl : j = pBot.support.length - 1 := by omega
            subst hjl; rw [← List.getLast_eq_getElem (Walk.support_ne_nil pBot),
              Walk.getLast_support] at hj_eq
            exact hrzy hj_eq.symm
          refine ⟨j, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hj_pos, hj_lt, (q_rt.concat htzz0).copy hj_eq.symm rfl, fun s hs h1 h2 ↦ ?_⟩, rfl⟩⟩
          rw [Walk.support_copy, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
          exact hq_rt s (hs.resolve_right h2) (hj_eq ▸ h1)
      let ks : ℕ := Iz.max' hIz_ne
      have hks_mem : ks ∈ Iz := Finset.max'_mem Iz hIz_ne
      obtain ⟨j_ks, hj_ks_f, hj_ks_eq⟩ := Finset.mem_image.mp hks_mem
      have hj_ks_spec : Pz j_ks := (Finset.mem_filter.mp hj_ks_f).2
      have hks_pos : 0 < ks := hj_ks_eq ▸ hj_ks_spec.1
      have hks_lt1 : ks < pBot.support.length - 1 := hj_ks_eq ▸ hj_ks_spec.2.1
      have hks_lt : ks < pBot.support.length := by omega
      have hks_qz : ∃ qz : G.Walk (pBot.support[ks]'hks_lt) z0,
          ∀ s ∈ qz.support, s ≠ pBot.support[ks]'hks_lt → s ≠ z0 → s ∈ K ∧ s ∉ K' := by
        obtain ⟨qz, hqz⟩ := hj_ks_spec.2.2
        have heq_ks : pBot.support[j_ks.1]'j_ks.2 = pBot.support[ks]'hks_lt := by congr 1
        exact ⟨qz.copy heq_ks rfl, fun s hs h1 h2 ↦ by
          rw [Walk.support_copy] at hs; exact hqz s hs (heq_ks.symm ▸ h1) h2⟩
      -- Pick the edge `e_K = s(pBotK'.support[ks - 1], pBotK'.support[ks]) ∈ pBotK'.edges`!
      have hks_ltK' : ks < pBotK'.support.length := hpBot_len ▸ hks_lt
      let sK' : K' := pBotK'.support[ks]'hks_ltK'
      let sPrevK' : K' := pBotK'.support[ks - 1]'(by omega)
      have heK_pBot : s(sPrevK', sK') ∈ pBotK'.edges := by
        rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem]
        refine ⟨ks - 1, by simp only [List.length_zipWith, List.length_tail]; omega, ?_⟩
        simp only [List.getElem_zipWith, List.getElem_tail]
        have h1 : ks - 1 + 1 = ks := by omega
        simp only [h1, sPrevK', sK']
      have heK_CK : s(sPrevK', sK') ∈ cycleEdgeSet C_K := (hCK_covE _).mpr (Or.inr heK_pBot)
      obtain ⟨qK', hqK'_tutte, heK_qK'⟩ := ih hcard_K'_lt hCG_K'
        (hAK'_sub_CK _ (List.head_mem hAK'_ne)) (hAK'_sub_CK _ (List.getLast_mem hAK'_ne))
        (fun hEq ↦ hxy (hAK'_head.symm.trans ((congrArg Subtype.val hEq).trans hAK'_last)))
        heK_CK
      have hsK'_mem : sK' ∈ qK'.support := qK'.snd_mem_support_of_mem_edges heK_qK'
      refine ⟨qK', hqK'_tutte, fun d₀ hd₀ w z hwB hzB hrw hrz ↦ ?_⟩
      -- Show `w = z` by alternating-crossing contradiction on `(K', C_bot)`!
      by_contra hwz
      have hw_wz : w = w0 ∨ w = z0 := by
        rwa [hBatt_wz, Set.mem_insert_iff, Set.mem_singleton_iff] at hwB
      have hz_wz : z = w0 ∨ z = z0 := by
        rwa [hBatt_wz, Set.mem_insert_iff, Set.mem_singleton_iff] at hzB
      -- Extract `rw_v` (effective attachment of `w0`) and `rz_v` (effective attachment of `z0`),
      -- both inside `compOf (G.induce K') qK'.support d₀`!
      have hpair :
          (∃ rw_v : K', rw_v ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧
            rw_v.1 ∈ pBot.support ∧
            ∃ qw : G.Walk rw_v.1 w0, ∀ s ∈ qw.support, s ≠ rw_v.1 → s ≠ w0 → s ∈ K ∧ s ∉ K') ∧
          (∃ rz_v : K', rz_v ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀ ∧
            rz_v.1 ∈ pBot.support ∧
            ∃ qz : G.Walk rz_v.1 z0, ∀ s ∈ qz.support, s ≠ rz_v.1 → s ≠ z0 → s ∈ K ∧ s ∉ K') := by
        rcases hw_wz with rfl | rfl <;> rcases hz_wz with rfl | rfl
        · exact (hwz rfl).elim
        · exact ⟨hrw, hrz⟩
        · exact ⟨hrz, hrw⟩
        · exact (hwz rfl).elim
      obtain ⟨⟨rw_v, hrw_comp, hrw_pBot, hqw⟩, ⟨rz_v, hrz_comp, hrz_pBot, hqz⟩⟩ := hpair
      obtain ⟨iw, hiw_lt, hiw_eq⟩ := List.mem_iff_getElem.mp hrw_pBot
      obtain ⟨jz, hjz_lt, hjz_eq⟩ := List.mem_iff_getElem.mp hrz_pBot
      have hrw_not_qK' : rw_v ∉ qK'.support := (notMem_of_mem_compOf hrw_comp).2
      have hrz_not_qK' : rz_v ∉ qK'.support := (notMem_of_mem_compOf hrz_comp).2
      have hrw_ne_x : rw_v.1 ≠ x := fun hEq ↦
        hrw_not_qK' ((show rw_v = A_K'.head hAK'_ne from Subtype.ext (hEq.trans hAK'_head.symm)) ▸
          qK'.start_mem_support)
      have hrw_ne_y : rw_v.1 ≠ y := fun hEq ↦
        hrw_not_qK' ((show rw_v = A_K'.getLast hAK'_ne from
          Subtype.ext (hEq.trans hAK'_last.symm)) ▸ qK'.end_mem_support)
      have hrz_ne_x : rz_v.1 ≠ x := fun hEq ↦
        hrz_not_qK' ((show rz_v = A_K'.head hAK'_ne from Subtype.ext (hEq.trans hAK'_head.symm)) ▸
          qK'.start_mem_support)
      have hrz_ne_y : rz_v.1 ≠ y := fun hEq ↦
        hrz_not_qK' ((show rz_v = A_K'.getLast hAK'_ne from
          Subtype.ext (hEq.trans hAK'_last.symm)) ▸ qK'.end_mem_support)
      have hrw_ne_s : rw_v ≠ sK' := fun hEq ↦ hrw_not_qK' (hEq ▸ hsK'_mem)
      have hrz_ne_s : rz_v ≠ sK' := fun hEq ↦ hrz_not_qK' (hEq ▸ hsK'_mem)
      have hjz_pos : 0 < jz := by
        by_contra h0; have h1 : jz = 0 := by omega
        subst h1; rw [← List.head_eq_getElem_zero (Walk.support_ne_nil pBot),
          Walk.head_support] at hjz_eq
        exact hrz_ne_x hjz_eq.symm
      have hjz_lt1 : jz < pBot.support.length - 1 := by
        by_contra h0; have h1 : jz = pBot.support.length - 1 := by omega
        subst h1; rw [← List.getLast_eq_getElem (Walk.support_ne_nil pBot),
          Walk.getLast_support] at hjz_eq
        exact hrz_ne_y hjz_eq.symm
      -- `jz ∈ Iz`, so `jz ≤ ks`, and since `rz_v ≠ sK'`, `jz < ks`!
      have hjz_in_Iz : jz ∈ Iz := by
        refine Finset.mem_image.mpr ⟨⟨jz, hjz_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hjz_pos, hjz_lt1, ?_⟩, rfl⟩
        obtain ⟨qz, hqz⟩ := hqz
        exact ⟨qz.copy hjz_eq.symm rfl, fun s hs h1 h2 ↦ by
          rw [Walk.support_copy] at hs; exact hqz s hs (hjz_eq ▸ h1) h2⟩
      have hjz_le_ks : jz ≤ ks := Finset.le_max' Iz jz hjz_in_Iz
      have hjz_lt_ks : jz < ks := by
        by_contra hnot
        have hEq : jz = ks := by omega
        apply hrz_ne_s; apply Subtype.ext
        rw [← hjz_eq, hpBot_get jz hjz_lt]
        dsimp only [sK']; congr 1; congr 1
      -- By Claim 2 (`effAtt_index_le_of_mem_p'`), `ks ≤ iw`, and since `rw_v ≠ sK'`, `ks < iw`!
      have hks_le_iw : ks ≤ iw := by
        refine effAtt_index_le_of_mem_p' hCG hL2 hC_eq huL2 hu_ne_v1 hp'_path hlo hhi hB_K rfl
          hK_disj_p' hpBot_path hpBot_sub_K' hw0_p' hz0_p' hwz_ord hiw_lt hks_lt ?_ hks_qz
        obtain ⟨qw, hqw⟩ := hqw
        exact ⟨qw.copy hiw_eq.symm rfl, fun s hs h1 h2 ↦ by
          rw [Walk.support_copy] at hs; exact hqw s hs (hiw_eq ▸ h1) h2⟩
      have hks_lt_iw : ks < iw := by
        by_contra hnot
        have hEq : iw = ks := by omega
        apply hrw_ne_s; apply Subtype.ext
        rw [← hiw_eq, hpBot_get iw hiw_lt]
        dsimp only [sK']; congr 1; congr 1
      -- Alternating crossing on `(K', C_bot)`: `0 < jz < ks < iw < pBotK'.support.length`.
      obtain ⟨q_zw, hq_zw⟩ := mem_compOf_trans (mem_compOf_symm hrz_comp) hrw_comp
      have hCbot0 : C_bot[0]'(by omega) = A_K'.head hAK'_ne := by
        rw [hCbot_match 0 (by omega), ← List.head_eq_getElem_zero (Walk.support_ne_nil pBotK'),
          Walk.head_support]
      have hCbot_jz : C_bot[jz]'(by omega) = rz_v := by
        rw [hCbot_match jz (hpBot_len ▸ hjz_lt)]
        apply Subtype.ext; rw [← hpBot_get jz hjz_lt, hjz_eq]
      have hCbot_ks : C_bot[ks]'(by omega) = sK' := hCbot_match ks hks_ltK'
      have hCbot_iw : C_bot[iw]'(by omega) = rw_v := by
        rw [hCbot_match iw (hpBot_len ▸ hiw_lt)]
        apply Subtype.ext; rw [← hpBot_get iw hiw_lt, hiw_eq]
      have hcross := hCG_bot.outer.exists_mem_support_of_alternating
        (i := 0) (j := jz) (k := ks) (l := iw) hjz_pos hjz_lt_ks hks_lt_iw
        (lt_of_lt_of_le (hpBot_len ▸ hiw_lt) hbot_le)
        ((qK'.takeUntil sK' hsK'_mem).copy hCbot0.symm hCbot_ks.symm)
        (q_zw.copy hCbot_jz.symm hCbot_iw.symm)
      obtain ⟨t, ht1, ht2⟩ := hcross
      simp only [Walk.support_copy] at ht1 ht2
      exact hq_zw t ht2 (qK'.support_takeUntil_subset_support hsK'_mem ht1)
  -- Step 8: Project `qK'` to `P_K : G.Walk x y` and verify the universal splicing postcondition!
  obtain ⟨qK', hqK'_tutte, hno_both_wz⟩ := hex_qK'
  let P_K : G.Walk x y := (qK'.map (Embedding.induce K').toHom).copy hAK'_head_hom hAK'_last_hom
  have hPK_supp : P_K.support = qK'.support.map Subtype.val := by
    dsimp only [P_K]; rw [Walk.support_copy, Walk.support_map]; rfl
  have hPK_path : P_K.IsPath := by
    rw [Walk.isPath_def, hPK_supp]; exact hqK'_tutte.isPath.support_nodup.map Subtype.val_injective
  have hPK_sub_K' : ∀ t ∈ P_K.support, t ∈ K' := fun t ht ↦ by
    rw [hPK_supp, List.mem_map] at ht; obtain ⟨a, -, rfl⟩ := ht; exact a.2
  have hPK_sub_K : ∀ t ∈ P_K.support, t ∈ K := fun t ht ↦ hK'_sub_K t (hPK_sub_K' t ht)
  refine ⟨P_K, hPK_path, hPK_sub_K, fun S_all hPK_S hp'_S hS_interK d hdK hd_notPK ↦ ?_⟩
  have hd_notS : d ∉ S_all := fun h ↦ hd_notPK (hS_interK d hdK h)
  -- 8a. Closedness: `compOf G S_all d ⊆ K`.
  have hcomp_sub_K : compOf G S_all d ⊆ K := by
    rintro z ⟨q, hq⟩
    have haux : ∀ {a b : V} (g : G.Walk a b), a ∈ K → (∀ s ∈ g.support, s ∉ S_all) → b ∈ K := by
      intro a b g
      induction g with
      | nil => intro ha _; exact ha
      | @cons a1 a2 _ h12 g' ihg =>
        intro ha1 hnot
        have ha2K : a2 ∈ K := by
          by_contra ha2_notK
          have ha1x : a1 ≠ x := fun h ↦
            hnot a1 List.mem_cons_self (h ▸ hPK_S x P_K.start_mem_support)
          have ha1y : a1 ≠ y := fun h ↦ hnot a1 List.mem_cons_self (h ▸ hPK_S y P_K.end_mem_support)
          have ha2p' :=
            (adj_compl_cluster_mem_p' hCG hL2 hC_eq hp'_disj_L1 hM ha1 ha1x ha1y ha2_notK h12).2
          exact hnot a2 (List.mem_cons_of_mem a1 g'.start_mem_support) (hp'_S a2 ha2p')
        exact ihg ha2K (fun s hs ↦ hnot s (List.mem_cons_of_mem a1 hs))
    exact haux q hdK hq
  -- Helper: any `c ∈ K` with `c ∈ C` lies in `intervalSet L₁ lo hi ⊆ K'`.
  have hKC_in_I : ∀ c ∈ K, c ∈ C → c ∈ intervalSet L₁ lo hi := fun c hcK hcC ↦ by
    by_contra hc_notI
    obtain ⟨hc_notS, hc_cond⟩ := hcK.resolve_left hc_notI
    have hA1 : ∃ a ∈ attachOf G S₀ c, a ∈ L₁ := by
      rcases hc_cond with ⟨a, ha, ⟨r, _, _, hr, rfl⟩⟩ | ⟨hlo_a, _⟩
      · exact ⟨L₁[r]'hr, ha, List.getElem_mem hr⟩
      · exact ⟨x, hlo_a, List.getElem_mem _⟩
    exact disjoint_cycle_of_attachL1_nonempty hCG hL2 hC_eq hp'_disj_L1 hv2_mem hA1
      c (self_mem_compOf hc_notS) hcC
  -- 8b. Decomposition of `attachOf G S_all d` into `P_K.support` and `B_att`.
  have hatt_split : attachOf G S_all d ⊆
      (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ (attachOf G S_all d ∩ B_att) := by
    intro a ha
    by_cases haK : a ∈ K
    · exact Or.inl ⟨ha, hS_interK a haK ha.1⟩
    · right
      have ⟨_, t, ht_comp, hat⟩ := ha
      have htK : t ∈ K := hcomp_sub_K ht_comp
      have ht_notS : t ∉ S_all := (notMem_of_mem_compOf ht_comp).2
      have htx : t ≠ x := fun h ↦ ht_notS (h ▸ hPK_S x P_K.start_mem_support)
      have hty : t ≠ y := fun h ↦ ht_notS (h ▸ hPK_S y P_K.end_mem_support)
      have hap' :=
        (adj_compl_cluster_mem_p' hCG hL2 hC_eq hp'_disj_L1 hM htK htx hty haK hat.symm).2
      exact ⟨ha, hap', t, htK, htx, hty, hat.symm⟩
  refine ⟨hcomp_sub_K, ?_⟩
  by_cases hhitK' : ∃ d₀ ∈ compOf G S_all d, d₀ ∈ K'
  · -- Subcase 2: `compOf G S_all d` intersects `K'` at `d₀`!
    obtain ⟨d₀, hd₀_comp, hd₀K'⟩ := hhitK'
    let d₀' : K' := ⟨d₀, hd₀K'⟩
    have hd₀_notS : d₀ ∉ S_all := (notMem_of_mem_compOf hd₀_comp).2
    have hd₀_notPK : d₀ ∉ P_K.support := fun h ↦ hd₀_notS (hPK_S d₀ h)
    have hd₀'_not : d₀' ∉ qK'.support := fun h ↦
      hd₀_notPK (hPK_supp ▸ List.mem_map.mpr ⟨d₀', h, rfl⟩)
    -- Step 8.1: `attachOf G S_all d ∩ P_K.support ⊆ val '' attachOf (G.induce K') qK'.support d₀'`.
    have hatt_PK_sub : attachOf G S_all d ∩ {t : V | t ∈ P_K.support} ⊆
        Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} d₀' := by
      rintro a ⟨⟨-, t, ht_comp, hat⟩, haPK⟩
      obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hd₀_comp) ht_comp
      let q_da : G.Walk d₀ a := q.concat hat.symm
      have hq_K : ∀ s ∈ q_da.support, s ∈ K := fun s hs ↦ by
        simp only [q_da, Walk.support_concat, List.mem_append, List.mem_singleton] at hs
        rcases hs with hsq | rfl
        · exact hcomp_sub_K (mem_compOf_trans hd₀_comp
            ⟨q.takeUntil s hsq, fun z hz ↦ hq z (q.support_takeUntil_subset_support hsq hz)⟩)
        · exact hPK_sub_K s haPK
      have hd₀_BK : (⟨d₀, hq_K d₀ q_da.start_mem_support⟩ : K) ∈ B_K := by
        obtain ⟨u, huB, hu⟩ := hd₀K'
        exact (show (⟨d₀, _⟩ : K) = u from Subtype.ext hu.symm) ▸ huB
      have haK' : a ∈ K' := hPK_sub_K' a haPK
      have ha_BK : (⟨a, hq_K a q_da.end_mem_support⟩ : K) ∈ B_K := by
        obtain ⟨u, huB, hu⟩ := haK'
        exact (show (⟨a, _⟩ : K) = u from Subtype.ext hu.symm) ▸ huB
      obtain ⟨rK, hrK⟩ := IsBlock.exists_walk_inside_of_walk hB_K hd₀_BK ha_BK (q_da.induce K hq_K)
      obtain ⟨rK', hrK's⟩ :=
        lift_walk_induce_subset (D := K') rK (fun s hs ↦ ⟨s, (hrK s hs).1, rfl⟩)
      have ha_qK' : (⟨a, haK'⟩ : K') ∈ qK'.support := by
        have haPK' : a ∈ P_K.support := haPK
        rw [hPK_supp, List.mem_map] at haPK'
        obtain ⟨u, hu, hua⟩ := haPK'
        exact (show (⟨a, haK'⟩ : K') = u from Subtype.ext hua.symm) ▸ hu
      obtain ⟨att, hatt, hatt_r⟩ := exists_mem_attachOf_of_walk (S := {t : K' | t ∈ qK'.support})
        (w := d₀') (z := ⟨a, haK'⟩) hd₀'_not ha_qK' (rK'.copy (Subtype.ext rfl) (Subtype.ext rfl))
      rw [Walk.support_copy] at hatt_r
      have hatt_in_rK : ∃ s ∈ rK.support, s.1 = att.1 := by
        have hm : att.1 ∈ rK'.support.map Subtype.val := List.mem_map.mpr ⟨att, hatt_r, rfl⟩
        rw [hrK's, List.mem_map] at hm; exact hm
      obtain ⟨s, hs_rK, hsa⟩ := hatt_in_rK
      have hatt_eq : att.1 = a := by
        by_contra hne
        have hs_qda : s.1 ∈ q_da.support := val_mem_support_of_induce (hrK s hs_rK).2
        simp only [q_da, Walk.support_concat, List.mem_append, List.mem_singleton] at hs_qda
        have hs_q : s.1 ∈ q.support := hs_qda.resolve_right (hsa.symm ▸ hne)
        exact hq s.1 hs_q (hPK_S s.1 (hsa ▸ (hPK_supp ▸ List.mem_map.mpr ⟨att, hatt.1, rfl⟩)))
      exact ⟨att, hatt, hatt_eq⟩
    -- Step 8.2: External attachments `B_d := attachOf G S_all d ∩ B_att` has `B_d.ncard ≤ 1`!
    let B_d : Set V := attachOf G S_all d ∩ B_att
    have hBd_le1 : B_d.ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {w z} ⟨hwA, hwB⟩ ⟨hzA, hzB⟩ ↦ ?_
      have hbuild : ∀ b : V, b ∈ attachOf G S_all d → b ∈ B_att →
          ∃ r0 : K', r0 ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀' ∧
            r0.1 ∈ pBot.support ∧
            ∃ qb : G.Walk r0.1 b, ∀ s ∈ qb.support, s ≠ r0.1 → s ≠ b → s ∈ K ∧ s ∉ K' := by
        rintro b ⟨-, tb, htb_comp, hbtb⟩ hbB
        obtain ⟨q_dt, hq_dt⟩ := mem_compOf_trans (mem_compOf_symm hd₀_comp) htb_comp
        have hq_dt_K : ∀ s ∈ q_dt.support, s ∈ K := fun s hs ↦
          hcomp_sub_K (mem_compOf_trans hd₀_comp
            ⟨q_dt.takeUntil s hs, fun u hu ↦ hq_dt u (q_dt.support_takeUntil_subset_support hs hu)⟩)
        have hb_notK' : b ∉ K' := fun h ↦ hK_disj_p' b (hK'_sub_K b h) hbB.1
        by_cases htbK' : tb ∈ K'
        · obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
            hB_K rfl hd₀K' htbK' q_dt hq_dt_K (fun s hs hPK ↦ hq_dt s hs (hPK_S s hPK))
          refine ⟨⟨tb, htbK'⟩, ⟨rK', fun s hs hsq ↦
              hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩,
            hno_reentry b hb_notK' tb htbK' hbtb, Walk.cons hbtb.symm Walk.nil, fun s hs h1 h2 ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          exact (hs.elim h1 h2).elim
        · obtain ⟨r0, q', hr0K', hq'_sub, hq'_out, w1, hr0w1, q'', hq'_eq, hw1_notK'⟩ :=
            exists_last_mem_suffix K' q_dt hd₀K' htbK'
          have hr0_qdt : r0 ∈ q_dt.support := hq'_sub r0 q'.start_mem_support
          obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
            hB_K rfl hd₀K' hr0K' (q_dt.takeUntil r0 hr0_qdt)
            (fun s hs ↦ hq_dt_K s (q_dt.support_takeUntil_subset_support hr0_qdt hs))
            (fun s hs hPK ↦
              hq_dt s (q_dt.support_takeUntil_subset_support hr0_qdt hs) (hPK_S s hPK))
          refine ⟨⟨r0, hr0K'⟩, ⟨rK', fun s hs hsq ↦
              hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩,
            hno_reentry w1 hw1_notK' r0 hr0K' hr0w1.symm, q'.concat hbtb.symm, fun s hs h1 h2 ↦ ?_⟩
          simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hs
          have hsq' : s ∈ q'.support := hs.resolve_right h2
          exact ⟨hq_dt_K s (hq'_sub s hsq'), hq'_out s hsq' h1⟩
      exact hno_both_wz d₀' hd₀'_not w z hwB hzB (hbuild w hwA hwB) (hbuild z hzA hzB)
    -- Step 8.3 vs 8.4: Case split on `B_d.Nonempty`.
    by_cases hBd_ne : B_d.Nonempty
    · obtain ⟨b, ⟨-, tb, htb_comp, hbtb⟩, hbB⟩ := hBd_ne
      -- Show `compOf (G.induce K') qK'.support d₀'` hits `C_K`, so `attachOf` has `ncard ≤ 2`.
      have hhit_CK : ∃ x₀ : K',
          x₀ ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀' ∧ x₀ ∈ C_K := by
        obtain ⟨q_dt, hq_dt⟩ := mem_compOf_trans (mem_compOf_symm hd₀_comp) htb_comp
        let q_db : G.Walk d₀ b := q_dt.concat hbtb.symm
        have hb_notK' : b ∉ K' := fun h ↦ hK_disj_p' b (hK'_sub_K b h) hbB.1
        obtain ⟨x₀, y₀, g1, hx₀K', hy₀K', hx₀y₀, hg1⟩ :=
          exists_first_exit_walk K' q_db hd₀K' hb_notK'
        refine ⟨⟨x₀, hx₀K'⟩, ?_, hCK_bdry ⟨x₀, hx₀K'⟩ y₀ hx₀y₀ hy₀K'⟩
        refine ⟨g1.induce K' (fun s hs ↦ (hg1 s hs).1), fun s hs hsq ↦ ?_⟩
        have hs_g1 := val_mem_support_of_induce hs
        have hs_qdb := (hg1 s.1 hs_g1).2.1
        have hs_neb := (hg1 s.1 hs_g1).2.2
        simp only [q_db, Walk.support_concat, List.mem_append, List.mem_singleton] at hs_qdb
        exact hq_dt s.1 (hs_qdb.resolve_right hs_neb)
          (hPK_S s.1 (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩))
      obtain ⟨x₀, hx₀_comp, hx₀_CK⟩ := hhit_CK
      have hle2_K' : (attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard ≤ 2 :=
        hqK'_tutte.attach_le_two_of_hit_cycle hx₀_comp hx₀_CK
      constructor
      · calc (attachOf G S_all d).ncard
            ≤ ((attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪ B_d).ncard :=
              Set.ncard_le_ncard hatt_split (Set.toFinite _)
          _ ≤ (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard + B_d.ncard :=
              Set.ncard_union_le _ _
          _ ≤ (Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard + 1 :=
              add_le_add (Set.ncard_le_ncard hatt_PK_sub (Set.toFinite _)) hBd_le1
          _ = (attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard + 1 := by
              rw [Set.ncard_image_of_injective _ Subtype.val_injective]
          _ ≤ 2 + 1 := Nat.add_le_add_right hle2_K' 1
      · -- `(T2)` holds vacuously: `compOf G S_all d` cannot hit `C` when `B_d.Nonempty`!
        rintro ⟨c, hc_comp, hcC⟩
        exfalso
        have hcI : c ∈ intervalSet L₁ lo hi := hKC_in_I c (hcomp_sub_K hc_comp) hcC
        obtain ⟨r, hlr, hrh, hr, rfl⟩ := hcI
        have hc_notS : L₁[r]'hr ∉ S_all := (notMem_of_mem_compOf hc_comp).2
        have hlr' : lo < r := by
          by_contra h; have hEq : r = lo := by omega
          subst hEq; exact hc_notS (hPK_S x P_K.start_mem_support)
        have hrh' : r < hi := by
          by_contra h; have hEq : r = hi := by omega
          subst hEq; exact hc_notS (hPK_S y P_K.end_mem_support)
        obtain ⟨q_ct, hq_ct⟩ := mem_compOf_trans (mem_compOf_symm hc_comp) htb_comp
        let W : G.Walk (L₁[r]'hr) (L₂.head hL2) :=
          (q_ct.concat hbtb.symm).append (p'.takeUntil b hbB.1).reverse
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := lo) (j := r) (k := hi) (l := L₁.length) hlr' hrh' hhi (by omega)
          (P_K.copy (hC_L1 lo (by omega)).symm (hC_L1 hi hhi).symm)
          (W.copy (hC_L1 r hr).symm hCv1.symm)
        obtain ⟨z, hz1, hz2⟩ := hcross
        simp only [Walk.support_copy] at hz1 hz2
        rcases (Walk.mem_support_append_iff _ _).mp hz2 with h1 | h2
        · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at h1
          rcases h1 with hzq | rfl
          · exact hq_ct z hzq (hPK_S z hz1)
          · exact hK_disj_p' z (hPK_sub_K z hz1) hbB.1
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          exact hK_disj_p' z (hPK_sub_K z hz1) (p'.support_takeUntil_subset_support hbB.1 h2)
    · -- `B_d = ∅`: every attachment lies in `P_K.support`!
      have hBd_empty : B_d = ∅ := Set.not_nonempty_iff_eq_empty.mp hBd_ne
      have hatt_sub : attachOf G S_all d ⊆
          Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} d₀' := by
        intro a ha
        have h1 := hatt_split ha
        rw [show attachOf G S_all d ∩ B_att = ∅ from hBd_empty, Set.union_empty] at h1
        exact hatt_PK_sub h1
      have hnc_le : (attachOf G S_all d).ncard ≤
          (attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard := by
        calc (attachOf G S_all d).ncard
            ≤ (Subtype.val '' attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard :=
              Set.ncard_le_ncard hatt_sub (Set.toFinite _)
          _ = (attachOf (G.induce K') {t | t ∈ qK'.support} d₀').ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
      refine ⟨hnc_le.trans (hqK'_tutte.attach_le_three d₀' hd₀'_not), fun ⟨c, hc_comp, hcC⟩ ↦ ?_⟩
      have hcK' : c ∈ K' := hI_sub_K' c (hKC_in_I c (hcomp_sub_K hc_comp) hcC)
      obtain ⟨q_dc, hq_dc⟩ := mem_compOf_trans (mem_compOf_symm hd₀_comp) hc_comp
      have hq_dc_K : ∀ s ∈ q_dc.support, s ∈ K := fun s hs ↦
        hcomp_sub_K (mem_compOf_trans hd₀_comp
          ⟨q_dc.takeUntil s hs, fun u hu ↦ hq_dc u (q_dc.support_takeUntil_subset_support hs hu)⟩)
      obtain ⟨rK', hrK'⟩ := exists_walk_in_block_avoiding (S := {z : V | z ∈ P_K.support})
        hB_K rfl hd₀K' hcK' q_dc hq_dc_K (fun s hs hPK ↦ hq_dc s hs (hPK_S s hPK))
      have hc'_comp : (⟨c, hcK'⟩ : K') ∈ compOf (G.induce K') {t | t ∈ qK'.support} d₀' :=
        ⟨rK', fun s hs hsq ↦ hrK' s hs (hPK_supp ▸ List.mem_map.mpr ⟨s, hsq, rfl⟩)⟩
      exact hnc_le.trans (hqK'_tutte.attach_le_two_of_hit_cycle hc'_comp (hCK_vert ⟨c, hcK'⟩ hcC))
  · -- Subcase 1: `compOf G S_all d` is disjoint from `K'`.
    push Not at hhitK'
    have hd_notK' : d ∉ K' := hhitK' d (self_mem_compOf hd_notS)
    have hcomp_in_Q : ∀ t ∈ compOf G S_all d,
        t ∈ Subtype.val '' compOf (G.induce K) B_K ⟨d, hdK⟩ := fun t ⟨q, hq⟩ ↦ by
      have hqK : ∀ s ∈ q.support, s ∈ K := fun s hs ↦
        hcomp_sub_K ⟨q.takeUntil s hs, fun u hu ↦ hq u (q.support_takeUntil_subset_support hs hu)⟩
      refine ⟨⟨t, hqK t q.end_mem_support⟩, ⟨q.induce K hqK, fun s hs hsB ↦ ?_⟩, rfl⟩
      have hs_q := val_mem_support_of_induce hs
      exact hhitK' s.1 ⟨q.takeUntil s.1 hs_q, fun u hu ↦
        hq u (q.support_takeUntil_subset_support hs_q hu)⟩ ⟨s, hsB, rfl⟩
    have hatt_PK_sub : attachOf G S_all d ∩ {t : V | t ∈ P_K.support} ⊆
        Subtype.val '' attachOf (G.induce K) B_K ⟨d, hdK⟩ := by
      rintro a ⟨⟨-, t, ht_comp, hat⟩, haPK⟩
      obtain ⟨tK, htK_Q, rfl⟩ := hcomp_in_Q t ht_comp
      have haK' : a ∈ K' := hPK_sub_K' a haPK
      obtain ⟨aK, haK_B, rfl⟩ := haK'
      exact ⟨aK, ⟨haK_B, tK, htK_Q, hat⟩, rfl⟩
    have hss := subsingleton_attach_block_induce hB_K (w := ⟨d, hdK⟩)
    have hle1_PK : (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard ≤ 1 := by
      calc (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard
          ≤ (Subtype.val '' attachOf (G.induce K) B_K ⟨d, hdK⟩).ncard :=
            Set.ncard_le_ncard hatt_PK_sub (Set.toFinite _)
        _ = (attachOf (G.induce K) B_K ⟨d, hdK⟩).ncard :=
            Set.ncard_image_of_injective _ Subtype.val_injective
        _ ≤ 1 := (Set.ncard_le_one_iff hss.finite).mpr fun ha hb ↦ hss ha hb
    constructor
    · calc (attachOf G S_all d).ncard
          ≤ ((attachOf G S_all d ∩ {t : V | t ∈ P_K.support}) ∪
              (attachOf G S_all d ∩ B_att)).ncard :=
            Set.ncard_le_ncard hatt_split (Set.toFinite _)
        _ ≤ (attachOf G S_all d ∩ {t : V | t ∈ P_K.support}).ncard +
              (attachOf G S_all d ∩ B_att).ncard := Set.ncard_union_le _ _
        _ ≤ 1 + 2 := add_le_add hle1_PK
            ((Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hBatt_le2)
    · rintro ⟨c, hc_comp, hcC⟩
      exact (hhitK' c hc_comp (hI_sub_K' c (hKC_in_I c (hcomp_sub_K hc_comp) hcC))).elim

end SingleClusterReroute

end PaperLib.PlanarHamiltonian
