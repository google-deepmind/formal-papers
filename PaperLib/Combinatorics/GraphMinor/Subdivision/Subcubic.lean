module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Subcubic Minor-Topological Equivalence and the Petersen Separation

This module establishes the equivalence between graph minors and topological minors for pattern
graphs of maximum degree at most `3`, specializes this equivalence to $K_4$ and all cycle graphs
$C_n$, and exhibits the sharpness of the degree bound at maximum degree `4` via the `3`-regular
Petersen graph:

1. **Subcubic minor-topological equivalence**: whenever every vertex of a pattern graph `H` has
   finite open neighborhood of cardinality at most `3`, `H` is a minor of `G` if and only if `H` is
   a topological minor of `G`
   (`SimpleGraph.isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three`,
   `SimpleGraph.isMinor_iff_isTopologicalMinor_of_forall_degree_le_three`), specialized to $K_4$
   (`SimpleGraph.isMinor_completeGraph_fin4_iff_isTopologicalMinor`) and all cycle graphs $C_n$
   (`SimpleGraph.isMinor_cycleGraph_iff_isTopologicalMinor`).
2. **Degree-`4` separation on the Petersen graph**: the `3`-regular Petersen graph
   (`SimpleGraph.petersenGraph`, `SimpleGraph.isRegularOfDegree_petersenGraph`) contains $K_5$ as a
   minor (`SimpleGraph.isMinor_completeGraph_fin5_petersenGraph`) but not as a topological minor
   (`SimpleGraph.not_isTopologicalMinor_completeGraph_fin5_petersenGraph`), contrasted with the
   positive topological minor self-embedding witnesses on $K_5$
   (`SimpleGraph.isTopologicalMinorModel_id_completeGraph_fin5`,
   `SimpleGraph.isTopologicalMinor_completeGraph_fin5_self`).

## Main declarations

* `SimpleGraph.isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three`,
  `SimpleGraph.isMinor_iff_isTopologicalMinor_of_forall_degree_le_three`,
  `SimpleGraph.isMinor_completeGraph_fin4_iff_isTopologicalMinor`,
  `SimpleGraph.isMinor_cycleGraph_iff_isTopologicalMinor`: subcubic equivalence of minors and
  topological minors and specializations to $K_4$ and $C_n$.
* `SimpleGraph.petersenGraph`, `SimpleGraph.petersenGraph_def`, `SimpleGraph.petersenGraph_adj`,
  `SimpleGraph.isRegularOfDegree_petersenGraph`,
  `SimpleGraph.isMinor_completeGraph_fin5_petersenGraph`,
  `SimpleGraph.not_isTopologicalMinor_completeGraph_fin5_petersenGraph`,
  `SimpleGraph.isTopologicalMinorModel_id_completeGraph_fin5`,
  `SimpleGraph.isTopologicalMinor_completeGraph_fin5_self`: the Petersen graph, its degree-`4`
  separation between minors and topological minors, and positive separation witnesses on $K_5$.

## References

* Daniel Cizma, Nati Linial, *Irreducible Non-Metrizable Path Systems in Graphs*,
  arXiv:2104.08770 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section SubcubicAndPetersen

variable {W V : Type*}

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private lemma exists_first_hit [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (P : V → Prop) (h : ∃ x ∈ p.support, P x) :
    ∃ (c : V) (hc : c ∈ p.support), P c ∧ ∀ y ∈ (p.takeUntil c hc).support, P y → y = c := by
  induction p with
  | @nil u =>
    rcases h with ⟨x, hx, hPx⟩
    rw [Walk.mem_support_nil_iff] at hx
    subst hx
    refine ⟨x, Walk.start_mem_support _, hPx, fun y hy _ ↦ ?_⟩
    simpa using hy
  | @cons u v w hadj q ih =>
    by_cases hPu : P u
    · refine ⟨u, Walk.start_mem_support _, hPu, fun y hy _ ↦ ?_⟩
      rw [Walk.takeUntil_first] at hy
      exact Walk.mem_support_nil_iff.mp hy
    · rcases h with ⟨x, hx, hPx⟩
      rw [Walk.support_cons, List.mem_cons] at hx
      have hxq : x ∈ q.support := hx.resolve_left fun hxu ↦ hPu (hxu ▸ hPx)
      obtain ⟨c, hc_q, hPc, hfirst⟩ := ih ⟨x, hxq, hPx⟩
      have huc : u ≠ c := fun huc ↦ hPu (huc ▸ hPc)
      have hc_p : c ∈ (Walk.cons hadj q).support := List.mem_of_mem_tail hc_q
      refine ⟨c, hc_p, hPc, fun y hy hPy ↦ ?_⟩
      rw [Walk.takeUntil_cons hc_q huc hadj, Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy_q
      · exact False.elim (hPu hPy)
      · exact hfirst y hy_q hPy

private lemma mem_support_map_induce {G : SimpleGraph V} {B : Set V}
    {a b : ↥B} (p : (G.induce B).Walk a b) {z : V}
    (hz : z ∈ (p.map (Embedding.induce B).toHom).support) :
    ∃ y : ↥B, y ∈ p.support ∧ y.val = z := by
  rw [Walk.support_map] at hz
  exact List.mem_map.mp hz

private lemma exists_center_paths_fin3 {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 3 → V) (hy : ∀ i, y i ∈ B) :
    ∃ (c : V), c ∈ B ∧ ∃ q : ∀ i : Fin 3, G.Walk c (y i),
      (∀ i, (q i).IsPath) ∧
      (∀ i z, z ∈ (q i).support → z ∈ B) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (q i).support → z ∈ (q j).support → z = c := by
  classical
  have hι_inj : Function.Injective (Embedding.induce B (G := G)).toHom := Subtype.val_injective
  obtain ⟨w₀₁⟩ := hconn.preconnected ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩
  let p₀₁ : (G.induce B).Walk ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩ := w₀₁.bypass
  have hp₀₁ : p₀₁.IsPath := w₀₁.bypass_isPath
  obtain ⟨w₂₀⟩ := hconn.preconnected ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩
  let p₂₀ : (G.induce B).Walk ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩ := w₂₀.bypass
  have hp₂₀ : p₂₀.IsPath := w₂₀.bypass_isPath
  obtain ⟨c₀, hc₀_p₂₀, hc₀_p₀₁, hfirst⟩ :=
    exists_first_hit p₂₀ (fun a ↦ a ∈ p₀₁.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, Walk.start_mem_support _⟩
  let r : ∀ i : Fin 3, (G.induce B).Walk c₀ ⟨y i, hy i⟩
    | 0 => (p₀₁.takeUntil c₀ hc₀_p₀₁).reverse
    | 1 => p₀₁.dropUntil c₀ hc₀_p₀₁
    | 2 => (p₂₀.takeUntil c₀ hc₀_p₂₀).reverse
  have hr_path : ∀ i : Fin 3, (r i).IsPath
    | 0 => (hp₀₁.takeUntil hc₀_p₀₁).reverse
    | 1 => hp₀₁.dropUntil hc₀_p₀₁
    | 2 => (hp₂₀.takeUntil hc₀_p₂₀).reverse
  have hd01 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 1).support → a = c₀ := by
    intro a ha₀ ha₁
    rw [Walk.support_reverse, List.mem_reverse] at ha₀
    by_contra hne
    have hp_app : ((p₀₁.takeUntil c₀ hc₀_p₀₁).append (p₀₁.dropUntil c₀ hc₀_p₀₁)).IsPath :=
      (p₀₁.take_spec hc₀_p₀₁).symm ▸ hp₀₁
    exact (hp_app.ne_of_mem_support_of_append hne ha₀ ha₁) rfl
  have hd02 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₀ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₀ ha₂
    exact hfirst a ha₂ (p₀₁.support_takeUntil_subset_support hc₀_p₀₁ ha₀)
  have hd12 : ∀ a : ↥B, a ∈ (r 1).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₁ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₂
    exact hfirst a ha₂ (p₀₁.support_dropUntil_subset_support hc₀_p₀₁ ha₁)
  refine ⟨(Embedding.induce B).toHom c₀, c₀.property,
    fun i ↦ (r i).map (Embedding.induce B).toHom,
    fun i ↦ (hr_path i).map hι_inj, ?_, ?_⟩
  · intro i z hz
    rcases mem_support_map_induce (r i) hz with ⟨a, _, rfl⟩
    exact a.property
  · intro i j hij z hzi hzj
    rcases mem_support_map_induce (r i) hzi with ⟨a₁, ha₁, rfl⟩
    rcases mem_support_map_induce (r j) hzj with ⟨a₂, ha₂, heq⟩
    have ha : a₂ = a₁ := Subtype.ext heq
    subst ha
    suffices a₂ = c₀ from congrArg Subtype.val this
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd01 a₂ ha₁ ha₂
    · exact hd02 a₂ ha₁ ha₂
    · exact hd01 a₂ ha₂ ha₁
    · exact absurd rfl hij
    · exact hd12 a₂ ha₁ ha₂
    · exact hd02 a₂ ha₂ ha₁
    · exact hd12 a₂ ha₂ ha₁
    · exact absurd rfl hij

private lemma exists_center_paths_of_ncard_le_three {G : SimpleGraph V} {B : Set V}
    (hB_nonempty : B.Nonempty) (hconn : (G.induce B).Connected)
    {N : Set W} (hfin : N.Finite) (hdeg : N.ncard ≤ 3) (x : N → V) (hx : ∀ u, x u ∈ B) :
    ∃ (c : V), c ∈ B ∧ ∃ q : ∀ u : N, G.Walk c (x u),
      (∀ u, (q u).IsPath) ∧
      (∀ u z, z ∈ (q u).support → z ∈ B) ∧
      ∀ u₁ u₂, u₁ ≠ u₂ → ∀ z, z ∈ (q u₁).support → z ∈ (q u₂).support → z = c := by
  classical
  by_cases hN : Nonempty N
  · obtain ⟨u₀⟩ := hN
    let ft : Fintype N := hfin.fintype
    have hn : Fintype.card N ≤ 3 := by
      rw [Set.fintypeCard_eq_ncard]
      exact hdeg
    let emb : N ↪ Fin 3 := (Fintype.equivFin N).toEmbedding.trans (Fin.castLEEmb hn)
    let y : Fin 3 → V := fun i ↦ if h : ∃ u : N, emb u = i then x h.choose else x u₀
    have hy : ∀ i : Fin 3, y i ∈ B := fun i ↦ by
      dsimp [y]
      split_ifs with h
      · exact hx h.choose
      · exact hx u₀
    have hy_emb : ∀ u : N, y (emb u) = x u := fun u ↦ by
      have hex : ∃ u' : N, emb u' = emb u := ⟨u, rfl⟩
      dsimp [y]
      rw [dite_eq_left hex, emb.injective hex.choose_spec]
    obtain ⟨c, hc, q₃, hq₃_path, hq₃_B, hq₃_disj⟩ := exists_center_paths_fin3 hconn y hy
    refine ⟨c, hc, fun u ↦ (q₃ (emb u)).copy rfl (hy_emb u),
      fun u ↦ by simpa using hq₃_path (emb u),
      fun u z hz ↦ hq₃_B (emb u) z (by simpa using hz),
      fun u₁ u₂ hne z hz₁ hz₂ ↦ hq₃_disj (emb u₁) (emb u₂) (emb.injective.ne hne) z
        (by simpa using hz₁) (by simpa using hz₂)⟩
  · rw [not_nonempty_iff] at hN
    obtain ⟨c, hc⟩ := hB_nonempty
    exact ⟨c, hc, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
      fun u ↦ isEmptyElim u, fun u₁ ↦ isEmptyElim u₁⟩

private lemma isPath_append_edge_reverse {G : SimpleGraph V} {B₁ B₂ : Set V}
    (hdisj : Disjoint B₁ B₂) {c₁ x₁ c₂ x₂ : V}
    {q₁ : G.Walk c₁ x₁} {q₂ : G.Walk c₂ x₂} (hadj : G.Adj x₁ x₂)
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hB₁ : ∀ z ∈ q₁.support, z ∈ B₁) (hB₂ : ∀ z ∈ q₂.support, z ∈ B₂) :
    (q₁.append (Walk.cons hadj q₂.reverse)).IsPath := by
  have hdisj_left := Set.disjoint_left.mp hdisj
  have hrhs_path : (Walk.cons hadj q₂.reverse).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hq₂.reverse, fun hx₁_mem ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx₁_mem
    exact hdisj_left (hB₁ x₁ q₁.end_mem_support) (hB₂ x₁ hx₁_mem)
  rw [Walk.isPath_append']
  refine ⟨hq₁.dropLast, hrhs_path, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨hz₁_supp, hz_ne_x₁⟩ := mem_dropLast_support_of_isPath hq₁ hz₁
  rw [Walk.support_cons, List.mem_cons] at hz₂
  rcases hz₂ with rfl | hz₂_rev
  · exact hz_ne_x₁ rfl
  · rw [Walk.support_reverse, List.mem_reverse] at hz₂_rev
    exact hdisj_left (hB₁ z hz₁_supp) (hB₂ z hz₂_rev)

private lemma exists_symmetric_witness_endpoints {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) :
    ∃ x : ∀ ⦃w u : W⦄, H.Adj w u → V,
      (∀ ⦃w u : W⦄ (h : H.Adj w u), x h ∈ B w) ∧
      ∀ ⦃u v : W⦄ (h : H.Adj u v), G.Adj (x h) (x h.symm) := by
  classical
  have hex_edge : ∀ e : H.edgeSet,
      ∃ x₁ ∈ B (Quot.out e.val).1, ∃ x₂ ∈ B (Quot.out e.val).2, G.Adj x₁ x₂ := by
    intro e
    have hmk : s((Quot.out e.val).1, (Quot.out e.val).2) = e.val := Quot.out_eq e.val
    have hadj : H.Adj (Quot.out e.val).1 (Quot.out e.val).2 := by
      rw [← mem_edgeSet, hmk]
      exact e.property
    exact hB.exists_adj hadj
  let x₁ : H.edgeSet → V := fun e ↦ (hex_edge e).choose
  let x₂ : H.edgeSet → V := fun e ↦ (hex_edge e).choose_spec.2.choose
  let x : ∀ ⦃w u : W⦄, H.Adj w u → V := fun w u h ↦
    if (Quot.out s(w, u)).1 = w then
      x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
    else
      x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
  refine ⟨x, ?_, ?_⟩
  · intro w u h
    dsimp [x]
    split_ifs with hw
    · have hm : x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B (Quot.out s(w, u)).1 :=
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.1
      rwa [hw] at hm
    · have hmk : s((Quot.out s(w, u)).1, (Quot.out s(w, u)).2) = s(w, u) := Quot.out_eq s(w, u)
      have hw₂ : (Quot.out s(w, u)).2 = w :=
        (Sym2.eq_iff.mp hmk).elim (fun h1 ↦ (hw h1.1).elim) And.right
      have hm : x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B (Quot.out s(w, u)).2 :=
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.1
      rwa [hw₂] at hm
  · intro u v h
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    have he_eq :
        (⟨s(v, u), H.mem_edgeSet.mpr h.symm⟩ : H.edgeSet) = ⟨s(u, v), H.mem_edgeSet.mpr h⟩ :=
      Subtype.ext hcomm
    have hadj₁₂ : G.Adj (x₁ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) (x₂ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) :=
      (hex_edge ⟨s(u, v), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.2
    dsimp [x]
    rw [he_eq]
    have hmk : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [ite_eq_left h1, ite_eq_right (by rw [hcomm, h1]; exact h.ne)]
      exact hadj₁₂
    · rw [ite_eq_right (by rw [h1]; exact h.ne.symm), ite_eq_left (by rw [hcomm]; exact h1)]
      exact hadj₁₂.symm

/-- **Subcubic Minor-Topological Minor Equivalence**: if $H$ is a simple graph on $W$ in which
every open neighborhood `H.neighborSet w` is finite of cardinality at most $3$, then $H$ is a minor
of $G$ if and only if $H$ is a topological minor of $G$. -/
theorem isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    {H : SimpleGraph W} {G : SimpleGraph V}
    (hfin : ∀ w : W, (H.neighborSet w).Finite)
    (hdeg : ∀ w : W, (H.neighborSet w).ncard ≤ 3) :
    IsMinor H G ↔ IsTopologicalMinor H G := by
  refine ⟨fun hmin ↦ ?_, IsTopologicalMinor.isMinor⟩
  rw [isMinor_iff] at hmin
  rcases hmin with ⟨B, hB⟩
  obtain ⟨x, hx_mem, hx_adj⟩ := exists_symmetric_witness_endpoints hB
  have hstar : ∀ w : W, ∃ (c : V), c ∈ B w ∧
      ∃ q : ∀ u : H.neighborSet w, G.Walk c (x u.property),
        (∀ u, (q u).IsPath) ∧
        (∀ u z, z ∈ (q u).support → z ∈ B w) ∧
        ∀ u₁ u₂, u₁ ≠ u₂ → ∀ z, z ∈ (q u₁).support → z ∈ (q u₂).support → z = c :=
    fun w ↦ exists_center_paths_of_ncard_le_three (hB.nonempty w) (hB.connected w)
      (hfin w) (hdeg w) (fun u ↦ x u.property) (fun u ↦ hx_mem u.property)
  let c : W → V := fun w ↦ (hstar w).choose
  have hc_mem : ∀ w : W, c w ∈ B w := fun w ↦ (hstar w).choose_spec.1
  let q : ∀ (w : W) (u : H.neighborSet w), G.Walk (c w) (x u.property) :=
    fun w ↦ (hstar w).choose_spec.2.choose
  have hq_path : ∀ (w : W) (u : H.neighborSet w), (q w u).IsPath :=
    fun w ↦ (hstar w).choose_spec.2.choose_spec.1
  have hq_B : ∀ (w : W) (u : H.neighborSet w) (z : V), z ∈ (q w u).support → z ∈ B w :=
    fun w ↦ (hstar w).choose_spec.2.choose_spec.2.1
  have hq_disj : ∀ (w : W) (u₁ u₂ : H.neighborSet w), u₁ ≠ u₂ →
      ∀ z : V, z ∈ (q w u₁).support → z ∈ (q w u₂).support → z = c w :=
    fun w ↦ (hstar w).choose_spec.2.choose_spec.2.2
  have hc_inj : Function.Injective c := by
    intro w₁ w₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem w₁) (heq ▸ hc_mem w₂)
  let P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (c u) (c v) :=
    fun u v h ↦ (q u ⟨v, h⟩).append (Walk.cons (hx_adj h) (q v ⟨u, h.symm⟩).reverse)
  have hP_sub : ∀ ⦃u v : W⦄ (h : H.Adj u v) {z : V},
      z ∈ (P h).support → (z ∈ (q u ⟨v, h⟩).support ∧ z ∈ B u) ∨
        (z ∈ (q v ⟨u, h.symm⟩).support ∧ z ∈ B v) := by
    intro u v h z hz
    dsimp [P] at hz
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hzu | rfl | hzv
    · exact Or.inl ⟨hzu, hq_B u ⟨v, h⟩ z hzu⟩
    · exact Or.inl ⟨(q u ⟨v, h⟩).end_mem_support, hx_mem h⟩
    · exact Or.inr ⟨hzv, hq_B v ⟨u, h.symm⟩ z hzv⟩
  refine ⟨c, IsTopologicalMinorModel.of_unsymmetrized hc_inj P ?_ ?_ ?_⟩
  · intro u v h
    exact isPath_append_edge_reverse (hB.disjoint h.ne) (hx_adj h)
      (hq_path u ⟨v, h⟩) (hq_path v ⟨u, h.symm⟩) (hq_B u ⟨v, h⟩) (hq_B v ⟨u, h.symm⟩)
  · intro u v h w hw
    rcases hP_sub h hw with ⟨_, hBu⟩ | ⟨_, hBv⟩
    · left
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem w) hBu
    · right
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem w) hBv
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hbranch_eq : ∀ {a b : W}, z ∈ B a → z ∈ B b → a = b := by
      intro a b ha hb
      by_contra hab
      exact Set.disjoint_left.mp (hB.disjoint hab) ha hb
    rcases hP_sub h₁ hz₁ with ⟨hzq₁, hzB₁⟩ | ⟨hzq₁, hzB₁⟩ <;>
    rcases hP_sub h₂ hz₂ with ⟨hzq₂, hzB₂⟩ | ⟨hzq₂, hzB₂⟩
    · have hu : u₁ = u₂ := hbranch_eq hzB₁ hzB₂
      subst hu
      have hv_ne : (⟨v₁, h₁⟩ : H.neighborSet u₁) ≠ ⟨v₂, h₂⟩ := fun hv ↦
        hne (by have hv' : v₁ = v₂ := congrArg Subtype.val hv; rw [hv'])
      have hzc : z = c u₁ := hq_disj u₁ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ hv_ne z hzq₁ hzq₂
      exact ⟨Or.inl hzc, Or.inl hzc⟩
    · have hu : u₁ = v₂ := hbranch_eq hzB₁ hzB₂
      subst hu
      have hv_ne : (⟨v₁, h₁⟩ : H.neighborSet u₁) ≠ ⟨u₂, h₂.symm⟩ := fun hv ↦
        hne (by have hv' : v₁ = u₂ := congrArg Subtype.val hv; rw [hv', Sym2.eq_swap])
      have hzc : z = c u₁ := hq_disj u₁ ⟨v₁, h₁⟩ ⟨u₂, h₂.symm⟩ hv_ne z hzq₁ hzq₂
      exact ⟨Or.inl hzc, Or.inr hzc⟩
    · have hv : v₁ = u₂ := hbranch_eq hzB₁ hzB₂
      subst hv
      have hu_ne : (⟨u₁, h₁.symm⟩ : H.neighborSet v₁) ≠ ⟨v₂, h₂⟩ := fun hu ↦
        hne (by have hu' : u₁ = v₂ := congrArg Subtype.val hu; rw [hu', Sym2.eq_swap])
      have hzc : z = c v₁ := hq_disj v₁ ⟨u₁, h₁.symm⟩ ⟨v₂, h₂⟩ hu_ne z hzq₁ hzq₂
      exact ⟨Or.inr hzc, Or.inl hzc⟩
    · have hv : v₁ = v₂ := hbranch_eq hzB₁ hzB₂
      subst hv
      have hu_ne : (⟨u₁, h₁.symm⟩ : H.neighborSet v₁) ≠ ⟨u₂, h₂.symm⟩ := fun hu ↦
        hne (by have hu' : u₁ = u₂ := congrArg Subtype.val hu; rw [hu'])
      have hzc : z = c v₁ := hq_disj v₁ ⟨u₁, h₁.symm⟩ ⟨u₂, h₂.symm⟩ hu_ne z hzq₁ hzq₂
      exact ⟨Or.inr hzc, Or.inr hzc⟩

/-- Locally finite specialization of the subcubic minor-topological minor equivalence: if $H$ is
locally finite and every vertex of $H$ has degree at most $3$, then $H$ is a minor of $G$ if and
only if $H$ is a topological minor of $G$. -/
theorem isMinor_iff_isTopologicalMinor_of_forall_degree_le_three
    {H : SimpleGraph W} [H.LocallyFinite] {G : SimpleGraph V}
    (hdeg : ∀ w : W, H.degree w ≤ 3) :
    IsMinor H G ↔ IsTopologicalMinor H G := by
  refine isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun w ↦ Set.toFinite (H.neighborSet w)) fun w ↦ ?_
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  exact hdeg w

/-- For the complete graph $K_4$ (`SimpleGraph.completeGraph (Fin 4)`), being a minor of $G$ is
equivalent to being a topological minor of $G$. -/
theorem isMinor_completeGraph_fin4_iff_isTopologicalMinor {G : SimpleGraph V} :
    IsMinor (completeGraph (Fin 4)) G ↔ IsTopologicalMinor (completeGraph (Fin 4)) G := by
  refine isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun w ↦ Set.toFinite _) fun v ↦ ?_
  have hsub : (completeGraph (Fin 4)).neighborSet v ⊆ Set.univ \ {v} := fun w hw ↦
    ⟨trivial, fun h ↦ hw (Set.mem_singleton_iff.mp h).symm⟩
  have h1 : (Set.univ \ {v} : Set (Fin 4)).ncard + 1 = (Set.univ : Set (Fin 4)).ncard :=
    Set.ncard_sdiff_singleton_add_one (Set.mem_univ v)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h2 := Set.ncard_le_ncard hsub
  omega

/-- For every cycle graph $C_n$ (`SimpleGraph.cycleGraph n`), being a minor of $G$ is equivalent to
being a topological minor of $G$. -/
theorem isMinor_cycleGraph_iff_isTopologicalMinor (n : ℕ) {G : SimpleGraph V} :
    IsMinor (cycleGraph n) G ↔ IsTopologicalMinor (cycleGraph n) G := by
  refine isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun w ↦ Set.toFinite _) fun v ↦ ?_
  by_contra! hgt
  have htwo : 2 < ((cycleGraph n).neighborSet v).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp htwo
  rw [Set.mem_toFinset, mem_neighborSet] at ha hb hc
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj ha hb hc with rfl | rfl | rfl
  · exact hab rfl
  · exact hbc rfl
  · exact hac.symm rfl

/-- The **Petersen graph** on `Fin 5 × Bool` ($10$ vertices), consisting of the outer $5$-cycle on
`(i, false)` ($j = i + 1 \lor i = j + 1$), the inner pentagram on `(i, true)`
($j = i + 2 \lor i = j + 2$), and the $5$ spoke edges joining `(i, false)` to `(i, true)`. -/
def petersenGraph : SimpleGraph (Fin 5 × Bool) where
  Adj x y :=
    match x.2, y.2 with
    | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
    | true, true => y.1 = x.1 + 2 ∨ x.1 = y.1 + 2
    | false, true => x.1 = y.1
    | true, false => x.1 = y.1
  symm.symm x y := by
    rcases x with ⟨i, b₁⟩
    rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · exact Or.symm
    · exact Eq.symm
    · exact Eq.symm
    · exact Or.symm
  loopless.irrefl x := by
    rcases x with ⟨i, b⟩
    cases b <;> fin_cases i <;> decide

/-- Decidable adjacency instance for `SimpleGraph.petersenGraph`. -/
instance instDecidableRelPetersenGraphAdj : DecidableRel petersenGraph.Adj := by
  intro x y
  rcases x with ⟨i, b₁⟩
  rcases y with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> dsimp [petersenGraph] <;> infer_instance

/-- Definitional characterization of adjacency in `SimpleGraph.petersenGraph`. -/
lemma petersenGraph_def (x y : Fin 5 × Bool) :
    petersenGraph.Adj x y =
      match x.2, y.2 with
      | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | true, true => y.1 = x.1 + 2 ∨ x.1 = y.1 + 2
      | false, true => x.1 = y.1
      | true, false => x.1 = y.1 := rfl

/-- Adjacency characterization of `SimpleGraph.petersenGraph`. -/
@[simp, grind =]
lemma petersenGraph_adj (x y : Fin 5 × Bool) :
    petersenGraph.Adj x y ↔
      match x.2, y.2 with
      | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | true, true => y.1 = x.1 + 2 ∨ x.1 = y.1 + 2
      | false, true => x.1 = y.1
      | true, false => x.1 = y.1 := Iff.rfl

/-- The Petersen graph is $3$-regular (`petersenGraph.IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_petersenGraph : petersenGraph.IsRegularOfDegree 3 := by
  intro x
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Contracting the $5$ spoke edges of `SimpleGraph.petersenGraph` exhibits $K_5$
(`SimpleGraph.completeGraph (Fin 5)`) as a minor of the Petersen graph. -/
theorem isMinor_completeGraph_fin5_petersenGraph :
    IsMinor (completeGraph (Fin 5)) petersenGraph := by
  rw [isMinor_iff]
  let B : Fin 5 → Set (Fin 5 × Bool) := fun i ↦ {(i, false), (i, true)}
  refine ⟨B, ?_⟩
  rw [isMinorModel_iff]
  refine ⟨fun i ↦ ⟨(i, false), by simp [B]⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨(i, false), by simp [B]⟩⟩⟩
    have hadj : (petersenGraph.induce (B i)).Adj
        ⟨(i, false), by simp [B]⟩ ⟨(i, true), by simp [B]⟩ := by simp
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact .refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact .refl _
  · change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h <;> simp_all
  · have hcases : (j = i + 1 ∨ i = j + 1) ∨ (j = i + 2 ∨ i = j + 2) := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rcases hcases with h1 | h2
    · exact ⟨(i, false), by simp [B], (j, false), by simp [B], h1⟩
    · exact ⟨(i, true), by simp [B], (j, true), by simp [B], h2⟩

/-- The Petersen graph does not contain $K_5$ (`SimpleGraph.completeGraph (Fin 5)`) as a
topological minor because every vertex of $K_5$ has degree $4$ while `petersenGraph` is
$3$-regular. -/
theorem not_isTopologicalMinor_completeGraph_fin5_petersenGraph :
    ¬ IsTopologicalMinor (completeGraph (Fin 5)) petersenGraph := by
  rintro ⟨f, hf⟩
  have hle := hf.degree_le (0 : Fin 5)
  have hdeg_pet : petersenGraph.degree (f 0) = 3 := isRegularOfDegree_petersenGraph (f 0)
  have hdeg_k5 : (completeGraph (Fin 5)).degree (0 : Fin 5) = 4 := by decide
  omega

/-- Positive separation witness on `Fin 5`: the complete graph $K_5$ contains itself as a
topological minor via the identity topological minor model (contrasting with
`not_isTopologicalMinor_completeGraph_fin5_petersenGraph`). -/
theorem isTopologicalMinorModel_id_completeGraph_fin5 :
    IsTopologicalMinorModel (completeGraph (Fin 5)) (completeGraph (Fin 5)) id :=
  (Copy.id (completeGraph (Fin 5))).isTopologicalMinorModel

/-- Positive separation witness on `Fin 5`: the complete graph $K_5$ is a topological minor of
itself. -/
theorem isTopologicalMinor_completeGraph_fin5_self :
    IsTopologicalMinor (completeGraph (Fin 5)) (completeGraph (Fin 5)) :=
  IsTopologicalMinor.refl (completeGraph (Fin 5))

end SubcubicAndPetersen

end SimpleGraph
