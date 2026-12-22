module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Diameter-Critical Simple Graphs, Critical Non-Edges, and Mantel Extremality

Reusable structural and extremal graph theory for diameter-critical simple graphs, critical and
noncritical non-edges, maximal matchings with guarded partner involutions, and the balanced
complete bipartite equality case of Mantel's theorem on `Mathlib` `SimpleGraph` carriers.

## Main declarations

* `ediam_le_two_iff_forall_exists_adj`, `two_lt_deleteEdges_singleton_ediam_iff`,
  `ConnectedComponent.degree_toSimpleGraph_eq`.
* `IsDiamCritical`, `isDiamCritical_def`, `IsDiamCritical.ediam_le`,
  `IsDiamCritical.lt_ediam_deleteEdges`, `isDiamCritical_iff_minimal`, `IsDiamCritical.map_iso`,
  `Iso.isDiamCritical_iff`, `IsDiamCritical.connected`, `IsDiamCritical.ediam_eq_two`,
  `IsDiamCritical.diam_eq_two`, `CliqueFree.isDiamCritical_two_of_ediam_le_two`,
  `isDiamCritical_two_starGraph`, `isDiamCritical_two_completeBipartiteGraph`,
  `isDiamCritical_two_turanGraph_two`, `IsMaximalTriangleFree.isDiamCritical_two`.
* `IsCriticalNonEdge`, `IsNoncriticalNonEdge`, `isCriticalNonEdge_def`, `isNoncriticalNonEdge_def`,
  `IsCriticalNonEdge.mem_compl_edgeSet`, `IsCriticalNonEdge.not_isDiag`,
  `IsNoncriticalNonEdge.mem_compl_edgeSet`, `IsNoncriticalNonEdge.not_isCriticalNonEdge`,
  `isCriticalNonEdge_mk_iff`, `isNoncriticalNonEdge_mk_iff_of_ediam_le_two`,
  `Iso.isCriticalNonEdge_map_iff`, `Iso.isNoncriticalNonEdge_map_iff`,
  `IsCriticalNonEdge.uniqueCommonNeighbor`, `IsCriticalNonEdge.adj_uniqueCommonNeighbor`,
  `IsCriticalNonEdge.uniqueCommonNeighbor_unique`, `IsCriticalNonEdge.uniqueCommonNeighbor_eq_iff`,
  `IsCriticalNonEdge.uniqueCommonNeighbor_notMem`,
  `IsDiamCritical.exists_isCriticalNonEdge_of_common_neighbor`.
* `IsMaximalMatchingSet`, `isMaximalMatchingSet_def`, `IsMaximalMatchingSet.isMatchingSet`,
  `isMaximalMatchingSet_iff`, `IsMaximalMatchingSet.not_adj_of_not_covered`,
  `Iso.isMaximalMatchingSet_image_iff`, `IsMatchingSet.exists_isMaximalMatchingSet`,
  `exists_finset_isMaximalMatchingSet`, `matchingPartner`, `matchingPartner_def`,
  `matchingPartner_eq_self_of_forall_notMem`, `matchingPartner_empty`,
  `IsMatchingSet.mk_matchingPartner_mem`, `IsMatchingSet.adj_matchingPartner`,
  `IsMatchingSet.matchingPartner_ne`, `IsMatchingSet.matchingPartner_eq_of_mem`,
  `IsMatchingSet.matchingPartner_eq_iff`, `IsMatchingSet.matchingPartner_involutive`,
  `IsMatchingSet.matchingPartner_covered`.
* `card_edgeFinset_add_card_compl_edgeFinset`, `turanGraphTwoIsoCompleteBipartite`,
  `turanGraphTwoIsoCompleteBipartite_apply`, `turanGraphTwoIsoCompleteBipartite_symm_inl`,
  `turanGraphTwoIsoCompleteBipartite_symm_inr`, `CliqueFree.card_edgeFinset_le_quarter_sq`,
  `CliqueFree.card_edgeFinset_eq_quarter_sq_iff_nonempty_iso_turanGraph`,
  `CliqueFree.card_edgeFinset_eq_quarter_sq_iff`.
* `isDiamCritical_starGraph_fin_three_witness`, `not_isDiamCritical_top_fin_three`,
  `isCriticalNonEdge_starGraph_fin_three_witness`,
  `not_isCriticalNonEdge_completeBipartite_fin_two`,
  `isNoncriticalNonEdge_completeBipartite_fin_two_witness`,
  `not_isNoncriticalNonEdge_starGraph_fin_three`,
  `isMaximalMatchingSet_starGraph_fin_three_witness`,
  `not_isMaximalMatchingSet_starGraph_fin_three_empty`.

## References

* Sanjana Das, Jacob Fox, *A proof of the Murty--Simon conjecture on diameter-$2$-critical
  graphs*, arXiv:2610.39032 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  exact (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (Or.inl ⟨hf h1, hf h2⟩))
    (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (Or.inr ⟨hf h1, hf h2⟩))

private lemma sym2_map_iso_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 W) : Sym2.map φ (Sym2.map φ.symm e) = e := by
  induction e using Sym2.ind with | _ a b =>
  simp [φ.apply_symm_apply]

/-! ### 1. Extended Diameter at Most `2` and Single-Edge Deletion -/

section EdiamTwo

variable {V W : Type*}

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.ediam = H.ediam :=
  le_antisymm (ediam_le_of_edist_le fun u v ↦ φ.edist_eq u v ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ φ.symm.edist_eq u v ▸ edist_le_ediam)

/-- A simple graph has extended diameter at most `2` if and only if every pair of distinct
non-adjacent vertices shares a common neighbor. -/
theorem ediam_le_two_iff_forall_exists_adj {G : SimpleGraph V} :
    G.ediam ≤ 2 ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  rw [ediam_le_iff]
  refine ⟨fun hd u v hne hnadj ↦ ?_, fun h u v ↦ ?_⟩
  · by_contra hno
    have hempty : G.commonNeighbors u v = ∅ := by
      ext w
      exact ⟨fun hw ↦ hno ⟨w, G.mem_commonNeighbors.mp hw⟩, False.elim⟩
    exact not_le_of_gt (two_lt_edist_iff.mpr ⟨hne, hnadj, hempty⟩) (hd u v)
  · by_contra hlt
    obtain ⟨hne, hnadj, hempty⟩ := two_lt_edist_iff.mp (not_le.mp hlt)
    obtain ⟨w, huw, hvw⟩ := h hne hnadj
    have hmem : w ∈ G.commonNeighbors u v := G.mem_commonNeighbors.mpr ⟨huw, hvw⟩
    rw [hempty] at hmem
    exact hmem

private lemma deleteEdges_singleton_critical_branch {G : SimpleGraph V}
    {x y v : V} (hxy : G.Adj x y) (hxv_ne : x ≠ v) (hxv_nadj : ¬ G.Adj x v)
    (hno' : ∀ w : V, ¬ ((G.deleteEdges {s(x, y)}).Adj x w ∧ (G.deleteEdges {s(x, y)}).Adj v w))
    (hvy : G.Adj v y) :
    ∃ z : V, x ≠ z ∧ ¬ G.Adj x z ∧ ∀ w : V, G.Adj x w ∧ G.Adj z w ↔ w = y := by
  refine ⟨v, hxv_ne, hxv_nadj, fun w ↦ ⟨fun ⟨hxw, hvw⟩ ↦ ?_, fun hwy ↦ hwy ▸ ⟨hxy, hvy⟩⟩⟩
  by_cases hxw_eq : s(x, w) = s(x, y)
  · exact (Sym2.eq_iff.mp hxw_eq).elim And.right fun ⟨rfl, _⟩ ↦ (hxy.ne rfl).elim
  · have hvw_eq : s(v, w) = s(x, y) := by
      by_contra hvw_ne
      exact hno' w ⟨deleteEdges_adj.mpr ⟨hxw, Set.notMem_singleton_iff.mpr hxw_eq⟩,
        deleteEdges_adj.mpr ⟨hvw, Set.notMem_singleton_iff.mpr hvw_ne⟩⟩
    exact (Sym2.eq_iff.mp hvw_eq).elim (fun ⟨rfl, _⟩ ↦ (hxv_ne rfl).elim)
      (fun ⟨rfl, _⟩ ↦ (hxv_nadj hxy).elim)

/-- For `G` with `G.ediam ≤ 2` and `hxy : G.Adj x y`, deleting `s(x, y)` raises extended diameter
above `2` iff `x` and `y` share no common neighbor in `G`, or `y` is the unique common neighbor of
`x` and some non-neighbor `z ≠ x`, or `x` is the unique common neighbor of `y` and some
non-neighbor `z ≠ y`. -/
theorem two_lt_deleteEdges_singleton_ediam_iff {G : SimpleGraph V} (hd : G.ediam ≤ 2)
    {x y : V} (hxy : G.Adj x y) :
    2 < (G.deleteEdges {s(x, y)}).ediam ↔
      (∀ w : V, ¬ (G.Adj x w ∧ G.Adj y w)) ∨
        (∃ z : V, x ≠ z ∧ ¬ G.Adj x z ∧ ∀ w : V, G.Adj x w ∧ G.Adj z w ↔ w = y) ∨
        (∃ z : V, y ≠ z ∧ ¬ G.Adj y z ∧ ∀ w : V, G.Adj y w ∧ G.Adj z w ↔ w = x) := by
  rw [← not_le, ediam_le_two_iff_forall_exists_adj]
  simp only [not_forall, not_exists]
  constructor
  · rintro ⟨u, v, huv_ne, huv_nadj', hno'⟩
    by_cases huv_eq : s(u, v) = s(x, y)
    · refine Or.inl fun w ⟨hxw, hyw⟩ ↦ ?_
      have hwx_ne : s(x, w) ≠ s(x, y) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hyw.ne h.2.symm) (fun h ↦ hxy.ne h.1)
      have hwy_ne : s(y, w) ≠ s(x, y) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hxy.ne h.1.symm) (fun h ↦ hxw.ne h.2.symm)
      have hdel_x : (G.deleteEdges {s(x, y)}).Adj x w :=
        deleteEdges_adj.mpr ⟨hxw, Set.notMem_singleton_iff.mpr hwx_ne⟩
      have hdel_y : (G.deleteEdges {s(x, y)}).Adj y w :=
        deleteEdges_adj.mpr ⟨hyw, Set.notMem_singleton_iff.mpr hwy_ne⟩
      rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno' w ⟨hdel_x, hdel_y⟩
      · exact hno' w ⟨hdel_y, hdel_x⟩
    · have huv_nadj : ¬ G.Adj u v := fun huv ↦
        huv_nadj' (deleteEdges_adj.mpr ⟨huv, Set.notMem_singleton_iff.mpr huv_eq⟩)
      have hvu_nadj : ¬ G.Adj v u := fun hvu ↦ huv_nadj hvu.symm
      obtain ⟨w₀, huw₀, hvw₀⟩ := ediam_le_two_iff_forall_exists_adj.mp hd huv_ne huv_nadj
      by_cases huw₀_eq : s(u, w₀) = s(x, y)
      · rcases Sym2.eq_iff.mp huw₀_eq with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · subst u; subst w₀
          exact Or.inr (Or.inl
            (deleteEdges_singleton_critical_branch hxy huv_ne huv_nadj hno' hvw₀))
        · subst u; subst w₀
          have hno_symm : ∀ w : V,
              ¬ ((G.deleteEdges {s(y, x)}).Adj y w ∧ (G.deleteEdges {s(y, x)}).Adj v w) := by
            simpa only [Sym2.eq_swap (a := y) (b := x)] using hno'
          exact Or.inr (Or.inr
            (deleteEdges_singleton_critical_branch hxy.symm huv_ne huv_nadj hno_symm hvw₀))
      · have hvw₀_eq : s(v, w₀) = s(x, y) := by
          by_contra hvw₀_ne
          exact hno' w₀ ⟨deleteEdges_adj.mpr ⟨huw₀, Set.notMem_singleton_iff.mpr huw₀_eq⟩,
            deleteEdges_adj.mpr ⟨hvw₀, Set.notMem_singleton_iff.mpr hvw₀_ne⟩⟩
        have hno_vu : ∀ w : V,
            ¬ ((G.deleteEdges {s(x, y)}).Adj v w ∧ (G.deleteEdges {s(x, y)}).Adj u w) :=
          fun w ⟨h1, h2⟩ ↦ hno' w ⟨h2, h1⟩
        rcases Sym2.eq_iff.mp hvw₀_eq with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · subst v; subst w₀
          exact Or.inr (Or.inl
            (deleteEdges_singleton_critical_branch hxy huv_ne.symm hvu_nadj hno_vu huw₀))
        · subst v; subst w₀
          have hno_vu_symm : ∀ w : V,
              ¬ ((G.deleteEdges {s(y, x)}).Adj y w ∧ (G.deleteEdges {s(y, x)}).Adj u w) := by
            simpa only [Sym2.eq_swap (a := y) (b := x)] using hno_vu
          exact Or.inr (Or.inr
            (deleteEdges_singleton_critical_branch hxy.symm huv_ne.symm hvu_nadj hno_vu_symm huw₀))
  · rintro (hno_tri | ⟨z, hxz_ne, hxz_nadj, huniq⟩ | ⟨z, hyz_ne, hyz_nadj, huniq⟩)
    · exact ⟨x, y, hxy.ne, by simp, fun w ⟨hxw, hyw⟩ ↦
        hno_tri w ⟨(deleteEdges_adj.mp hxw).1, (deleteEdges_adj.mp hyw).1⟩⟩
    · refine ⟨x, z, hxz_ne, fun h ↦ hxz_nadj (deleteEdges_adj.mp h).1, fun w ⟨hxw, hzw⟩ ↦ ?_⟩
      have hwy : w = y := (huniq w).mp ⟨(deleteEdges_adj.mp hxw).1, (deleteEdges_adj.mp hzw).1⟩
      subst hwy; exact (deleteEdges_adj.mp hxw).2 rfl
    · refine ⟨y, z, hyz_ne, fun h ↦ hyz_nadj (deleteEdges_adj.mp h).1, fun w ⟨hyw, hzw⟩ ↦ ?_⟩
      have hwx : w = x := (huniq w).mp ⟨(deleteEdges_adj.mp hyw).1, (deleteEdges_adj.mp hzw).1⟩
      subst hwx; exact (deleteEdges_adj.mp hyw).2 Sym2.eq_swap

/-- In the induced graph `C.toSimpleGraph` on a connected component `C` of a finite simple graph
`G`, the degree of every vertex `w : C` equals its degree in `G`. -/
@[simp, grind =]
theorem ConnectedComponent.degree_toSimpleGraph_eq [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel G.Adj] [DecidableRel C.toSimpleGraph.Adj] (w : C) :
    C.toSimpleGraph.degree w = G.degree w.val := by
  classical
  rw [← C.toSimpleGraph.card_neighborFinset_eq_degree w, ← G.card_neighborFinset_eq_degree w.val]
  refine Finset.card_bij (fun (x : C) _ ↦ x.val)
    (fun x hx ↦ (G.mem_neighborFinset w.val x.val).mpr
      ((C.toSimpleGraph.mem_neighborFinset w x).mp hx))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
  have hadj : G.Adj w.val u := (G.mem_neighborFinset w.val u).mp hu
  have huC : u ∈ C.supp := C.mem_supp_of_adj_mem_supp w.property hadj
  exact ⟨⟨u, huC⟩, (C.toSimpleGraph.mem_neighborFinset w ⟨u, huC⟩).mpr hadj, rfl⟩

end EdiamTwo

/-! ### 2. Diameter-`d`-Critical Simple Graphs and Canonical Families -/

section DiamCritical

variable {V W : Type*}

/-- A simple graph `G` is **diameter-`d`-critical** if `G.ediam ≤ d` and deleting any single edge of
`G` strictly increases the extended diameter above `d`. -/
def IsDiamCritical (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.ediam ≤ d ∧ ∀ e ∈ G.edgeSet, (d : ℕ∞) < (G.deleteEdges {e}).ediam

/-- Definitional expansion of `SimpleGraph.IsDiamCritical`. -/
theorem isDiamCritical_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDiamCritical d ↔ G.ediam ≤ d ∧ ∀ e ∈ G.edgeSet, (d : ℕ∞) < (G.deleteEdges {e}).ediam :=
  Iff.rfl

/-- Every diameter-`d`-critical graph has extended diameter at most `d`. -/
theorem IsDiamCritical.ediam_le {G : SimpleGraph V} {d : ℕ} (h : G.IsDiamCritical d) :
    G.ediam ≤ d := h.1

/-- Deleting any edge of a diameter-`d`-critical graph yields extended diameter above `d`. -/
theorem IsDiamCritical.lt_ediam_deleteEdges {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDiamCritical d) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (d : ℕ∞) < (G.deleteEdges {e}).ediam := h.2 e he

/-- `G` is diameter-`d`-critical iff `G` is minimal among spanning graphs with `ediam ≤ d`. -/
theorem isDiamCritical_iff_minimal (G : SimpleGraph V) (d : ℕ) :
    G.IsDiamCritical d ↔ Minimal (fun H : SimpleGraph V ↦ H.ediam ≤ d) G := by
  constructor
  · intro hG
    refine ⟨hG.ediam_le, fun H hHd hHG u v huv ↦ ?_⟩
    by_contra hnadj
    have hle_del : H ≤ G.deleteEdges {s(u, v)} := fun a b hab ↦
      deleteEdges_adj.mpr ⟨hHG hab, fun heq ↦ by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnadj hab
        · exact hnadj hab.symm⟩
    exact not_lt_of_ge ((ediam_anti hle_del).trans hHd)
      (hG.lt_ediam_deleteEdges (G.mem_edgeSet.mpr huv))
  · intro hmin
    refine ⟨hmin.prop, fun e he ↦ ?_⟩
    by_contra hnotlt
    have hle : G ≤ G.deleteEdges {e} := hmin.le_of_le (not_lt.mp hnotlt) (G.deleteEdges_le {e})
    induction e using Sym2.ind with | _ u v =>
    exact (deleteEdges_adj.mp (hle (G.mem_edgeSet.mp he))).2 rfl

private def deleteEdgesSingletonIso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) : G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map φ e} where
  toEquiv := φ.toEquiv
  map_rel_iff' {a b} := by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, Set.mem_singleton_iff, φ.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr
      ⟨fun h ↦ sym2_map_injective φ.injective (by simpa using h),
        fun h ↦ by simpa using congrArg (Sym2.map φ) h⟩

/-- Diameter-`d`-criticality transfers forward along graph isomorphisms. -/
theorem IsDiamCritical.map_iso {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.IsDiamCritical d) (φ : G ≃g H) : H.IsDiamCritical d := by
  refine ⟨iso_ediam_eq φ ▸ hG.ediam_le, fun e he ↦ ?_⟩
  have he' : Sym2.map φ.symm e ∈ G.edgeSet := φ.symm.map_mem_edgeSet_iff.mpr he
  have hiso := deleteEdgesSingletonIso φ (Sym2.map φ.symm e)
  rw [sym2_map_iso_symm φ e] at hiso
  exact iso_ediam_eq hiso ▸ hG.lt_ediam_deleteEdges he'

/-- Diameter-`d`-criticality is invariant under graph isomorphism. -/
theorem Iso.isDiamCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {d : ℕ} :
    G.IsDiamCritical d ↔ H.IsDiamCritical d :=
  ⟨fun h ↦ h.map_iso φ, fun h ↦ h.map_iso φ.symm⟩

/-- Every diameter-`d`-critical graph on a nonempty vertex type is connected. -/
theorem IsDiamCritical.connected {G : SimpleGraph V} [Nonempty V] {d : ℕ}
    (hG : G.IsDiamCritical d) : G.Connected :=
  G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hG.ediam_le)

/-- Every finite diameter-`2`-critical graph on at least `3` vertices has `ediam = 2`. -/
theorem IsDiamCritical.ediam_eq_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDiamCritical 2) (hn : 3 ≤ Fintype.card V) : G.ediam = 2 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne0 : G.ediam ≠ 0 := G.ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := by
    intro h1
    have htop : G = ⊤ := ediam_eq_one.mp h1
    subst htop
    obtain ⟨x, y, hxy_ne⟩ := exists_pair_ne V
    have hcard_lt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨z, -, hz_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_notMem
    have hediam_del : ((⊤ : SimpleGraph V).deleteEdges {s(x, y)}).ediam ≤ 2 := by
      refine ediam_le_two_iff_forall_exists_adj.mpr fun u v huv_ne huv_nadj ↦ ?_
      have huv_eq : s(u, v) = s(x, y) := by
        by_contra hne_s
        exact huv_nadj (deleteEdges_adj.mpr ⟨huv_ne, Set.notMem_singleton_iff.mpr hne_s⟩)
      have hzx : ((⊤ : SimpleGraph V).deleteEdges {s(x, y)}).Adj x z :=
        deleteEdges_adj.mpr ⟨Ne.symm hz_notMem.1, Set.notMem_singleton_iff.mpr fun heq ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hz_notMem.2 h.2) (fun h ↦ hz_notMem.1 h.2)⟩
      have hzy : ((⊤ : SimpleGraph V).deleteEdges {s(x, y)}).Adj y z :=
        deleteEdges_adj.mpr ⟨Ne.symm hz_notMem.2, Set.notMem_singleton_iff.mpr fun heq ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hz_notMem.2 h.2) (fun h ↦ hz_notMem.1 h.2)⟩
      exact (Sym2.eq_iff.mp huv_eq).elim (fun ⟨rfl, rfl⟩ ↦ ⟨z, hzx, hzy⟩)
        (fun ⟨rfl, rfl⟩ ↦ ⟨z, hzy, hzx⟩)
    exact not_lt_of_ge hediam_del (hG.lt_ediam_deleteEdges (e := s(x, y)) (by simpa using hxy_ne))
  have hle2 : G.ediam ≤ 2 := hG.ediam_le
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle2)
  rw [← hk] at hne0 hne1 hle2 ⊢
  norm_cast at hne0 hne1 hle2 ⊢
  omega

/-- Every finite diameter-`2`-critical graph on at least `3` vertices has `diam = 2`. -/
theorem IsDiamCritical.diam_eq_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDiamCritical 2) (hn : 3 ≤ Fintype.card V) : G.diam = 2 := by
  rw [diam, hG.ediam_eq_two hn]; rfl

/-- Every triangle-free simple graph of extended diameter at most `2` is diameter-`2`-critical. -/
theorem CliqueFree.isDiamCritical_two_of_ediam_le_two {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (hd : G.ediam ≤ 2) : G.IsDiamCritical 2 := by
  classical
  refine ⟨hd, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := G.mem_edgeSet.mp he
  exact (two_lt_deleteEdges_singleton_ediam_iff hd hxy).mpr (Or.inl fun w ⟨hxw, hyw⟩ ↦
    hcf {x, y, w} (is3Clique_triple_iff.mpr ⟨hxy, hxw, hyw⟩))

/-- Every star graph `starGraph r` is diameter-`2`-critical. -/
theorem isDiamCritical_two_starGraph (r : V) : (starGraph r).IsDiamCritical 2 := by
  refine (cliqueFree_starGraph_three r).isDiamCritical_two_of_ediam_le_two
    (ediam_le_two_iff_forall_exists_adj.mpr fun u v huv_ne huv_nadj ↦ ?_)
  have hur : u ≠ r := fun hur ↦ huv_nadj (starGraph_adj.mpr ⟨huv_ne, Or.inl hur⟩)
  have hvr : v ≠ r := fun hvr ↦ huv_nadj (starGraph_adj.mpr ⟨huv_ne, Or.inr hvr⟩)
  exact ⟨r, starGraph_adj.mpr ⟨hur, Or.inr rfl⟩, starGraph_adj.mpr ⟨hvr, Or.inr rfl⟩⟩

/-- Every complete bipartite graph `completeBipartiteGraph A B` with nonempty parts is
diameter-`2`-critical. -/
theorem isDiamCritical_two_completeBipartiteGraph (A B : Type*) [Nonempty A] [Nonempty B] :
    (completeBipartiteGraph A B).IsDiamCritical 2 := by
  have hcf : (completeBipartiteGraph A B).CliqueFree 3 := by
    classical
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    rcases u with a | b <;> rcases v with a' | b' <;> rcases w with a'' | b'' <;>
      simp_all [completeBipartiteGraph_adj]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine hcf.isDiamCritical_two_of_ediam_le_two
    (ediam_le_two_iff_forall_exists_adj.mpr fun u v _ huv_nadj ↦ ?_)
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact ⟨Sum.inr b₀, by simp, by simp⟩
  · exact (huv_nadj (by simp)).elim
  · exact (huv_nadj (by simp)).elim
  · exact ⟨Sum.inl a₀, by simp, by simp⟩

/-- For every `n : ℕ`, the balanced bipartite Turán graph `turanGraph n 2` is
diameter-`2`-critical. -/
theorem isDiamCritical_two_turanGraph_two (n : ℕ) : (turanGraph n 2).IsDiamCritical 2 := by
  refine (turanGraph_cliqueFree (n := n) (r := 2) zero_lt_two).isDiamCritical_two_of_ediam_le_two
    (ediam_le_two_iff_forall_exists_adj.mpr fun u v huv_ne huv_nadj ↦ ?_)
  rw [turanGraph_adj, Classical.not_not] at huv_nadj
  have huv_val_ne : u.val ≠ v.val := Fin.val_ne_of_ne huv_ne
  have hn2 : 2 ≤ n := by have := u.isLt; have := v.isLt; omega
  by_cases hpar : u.val % 2 = 0
  · refine ⟨⟨1, by omega⟩, ?_, ?_⟩ <;> simp [turanGraph_adj, hpar, ← huv_nadj]
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> simp only [turanGraph_adj] <;> omega

/-- Every maximal triangle-free simple graph is diameter-`2`-critical. -/
theorem IsMaximalTriangleFree.isDiamCritical_two {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) : G.IsDiamCritical 2 :=
  (IsMaximalTriangleFree.cliqueFree hG).isDiamCritical_two_of_ediam_le_two
    (ediam_le_two_iff_forall_exists_adj.mpr
      fun _ _ hne hnadj ↦ IsMaximalTriangleFree.exists_common_neighbor_of_not_adj hG hne hnadj)

end DiamCritical

/-! ### 3. Critical and Noncritical Non-Edges -/

section CriticalNonEdges

variable {V W : Type*}

/-- An unordered pair `e : Sym2 V` is a **critical non-edge** of `G` if `e ∈ Gᶜ.edgeSet` and its
two endpoints share a unique common neighbor in `G`. -/
def IsCriticalNonEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ Gᶜ.edgeSet ∧ ∃! u : V, ∀ v ∈ e, G.Adj u v

/-- An unordered pair `e : Sym2 V` is a **noncritical non-edge** of `G` if `e ∈ Gᶜ.edgeSet` and `e`
is not a critical non-edge of `G`. -/
def IsNoncriticalNonEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ Gᶜ.edgeSet ∧ ¬ G.IsCriticalNonEdge e

/-- Definitional expansion of `SimpleGraph.IsCriticalNonEdge`. -/
theorem isCriticalNonEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsCriticalNonEdge e ↔ e ∈ Gᶜ.edgeSet ∧ ∃! u : V, ∀ v ∈ e, G.Adj u v := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsNoncriticalNonEdge`. -/
theorem isNoncriticalNonEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsNoncriticalNonEdge e ↔ e ∈ Gᶜ.edgeSet ∧ ¬ G.IsCriticalNonEdge e := Iff.rfl

/-- Every critical non-edge of `G` belongs to `Gᶜ.edgeSet`. -/
theorem IsCriticalNonEdge.mem_compl_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) : e ∈ Gᶜ.edgeSet := h.1

/-- No critical non-edge is a diagonal pair. -/
theorem IsCriticalNonEdge.not_isDiag {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) : ¬ e.IsDiag := Gᶜ.not_isDiag_of_mem_edgeSet h.1

/-- Every noncritical non-edge of `G` belongs to `Gᶜ.edgeSet`. -/
theorem IsNoncriticalNonEdge.mem_compl_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsNoncriticalNonEdge e) : e ∈ Gᶜ.edgeSet := h.1

/-- No noncritical non-edge is a critical non-edge. -/
theorem IsNoncriticalNonEdge.not_isCriticalNonEdge {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsNoncriticalNonEdge e) : ¬ G.IsCriticalNonEdge e := h.2

/-- Characterization of `G.IsCriticalNonEdge s(y, z)` on an explicit unordered pair. -/
@[simp, grind =]
theorem isCriticalNonEdge_mk_iff {G : SimpleGraph V} {y z : V} :
    G.IsCriticalNonEdge s(y, z) ↔ y ≠ z ∧ ¬ G.Adj y z ∧ ∃! u : V, G.Adj u y ∧ G.Adj u z := by
  rw [isCriticalNonEdge_def, mem_edgeSet, compl_adj, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ existsUnique_congr fun u ↦ ?_
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- In a graph `G` of extended diameter at most `2`, `s(y, z)` is a noncritical non-edge if and
only if `y ≠ z`, `¬ G.Adj y z`, and `y` and `z` share at least two distinct common neighbors. -/
theorem isNoncriticalNonEdge_mk_iff_of_ediam_le_two {G : SimpleGraph V} (hd : G.ediam ≤ 2)
    {y z : V} :
    G.IsNoncriticalNonEdge s(y, z) ↔
      y ≠ z ∧ ¬ G.Adj y z ∧
        ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ (G.Adj u₁ y ∧ G.Adj u₁ z) ∧ (G.Adj u₂ y ∧ G.Adj u₂ z) := by
  rw [isNoncriticalNonEdge_def, mem_edgeSet, compl_adj, isCriticalNonEdge_mk_iff]
  constructor
  · rintro ⟨⟨hne, hnadj⟩, hnc⟩
    refine ⟨hne, hnadj, ?_⟩
    obtain ⟨u₁, hyu₁, hzu₁⟩ := ediam_le_two_iff_forall_exists_adj.mp hd hne hnadj
    have hu₁ : G.Adj u₁ y ∧ G.Adj u₁ z := ⟨hyu₁.symm, hzu₁.symm⟩
    by_contra hno
    refine hnc ⟨hne, hnadj, u₁, hu₁, fun u₂ hu₂ ↦ ?_⟩
    by_contra hne_u
    exact hno ⟨u₁, u₂, Ne.symm hne_u, hu₁, hu₂⟩
  · rintro ⟨hne, hnadj, u₁, u₂, hu_ne, hu₁, hu₂⟩
    refine ⟨⟨hne, hnadj⟩, fun hcrit ↦ ?_⟩
    rcases hcrit with ⟨-, -, u, -, huniq⟩
    exact hu_ne ((huniq u₁ hu₁).trans (huniq u₂ hu₂).symm)

/-- Graph isomorphism preserves and reflects critical non-edges. -/
theorem Iso.isCriticalNonEdge_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    H.IsCriticalNonEdge (Sym2.map φ e) ↔ G.IsCriticalNonEdge e := by
  induction e using Sym2.ind with | _ y z =>
  simp only [Sym2.map_mk, isCriticalNonEdge_mk_iff, φ.injective.ne_iff, φ.map_adj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, ⟨hwy, hwz⟩, hw_uniq⟩
    have hwy' : G.Adj (φ.symm w) y := φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hwy)
    have hwz' : G.Adj (φ.symm w) z := φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hwz)
    refine ⟨φ.symm w, ⟨hwy', hwz'⟩, fun u ⟨huy, huz⟩ ↦ φ.injective ?_⟩
    simpa [φ.apply_symm_apply] using hw_uniq (φ u) ⟨φ.map_adj_iff.mpr huy, φ.map_adj_iff.mpr huz⟩
  · rintro ⟨u, ⟨huy, huz⟩, hu_uniq⟩
    refine ⟨φ u, ⟨φ.map_adj_iff.mpr huy, φ.map_adj_iff.mpr huz⟩, fun w ⟨hwy, hwz⟩ ↦ ?_⟩
    have hwy' : G.Adj (φ.symm w) y := φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hwy)
    have hwz' : G.Adj (φ.symm w) z := φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hwz)
    simpa [φ.apply_symm_apply] using congrArg φ (hu_uniq (φ.symm w) ⟨hwy', hwz'⟩)

/-- Graph isomorphism preserves and reflects noncritical non-edges. -/
theorem Iso.isNoncriticalNonEdge_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    H.IsNoncriticalNonEdge (Sym2.map φ e) ↔ G.IsNoncriticalNonEdge e := by
  rw [isNoncriticalNonEdge_def, isNoncriticalNonEdge_def, φ.isCriticalNonEdge_map_iff]
  refine and_congr_left fun _ ↦ ?_
  induction e using Sym2.ind with | _ y z =>
  simp [compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

/-- The unique vertex adjacent in `G` to both endpoints of a critical non-edge `e`. -/
noncomputable def IsCriticalNonEdge.uniqueCommonNeighbor {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) : V := h.2.choose

/-- `h.uniqueCommonNeighbor` is adjacent in `G` to every endpoint of `e`. -/
theorem IsCriticalNonEdge.adj_uniqueCommonNeighbor {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) {v : V} (hv : v ∈ e) : G.Adj h.uniqueCommonNeighbor v :=
  h.2.choose_spec.1 v hv

/-- Any vertex adjacent in `G` to every endpoint of `e` equals `h.uniqueCommonNeighbor`. -/
theorem IsCriticalNonEdge.uniqueCommonNeighbor_unique {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) {u : V} (hu : ∀ v ∈ e, G.Adj u v) :
    u = h.uniqueCommonNeighbor := h.2.choose_spec.2 u hu

/-- `h.uniqueCommonNeighbor = u` holds if and only if `u` is adjacent to every endpoint of `e`. -/
theorem IsCriticalNonEdge.uniqueCommonNeighbor_eq_iff {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) {u : V} :
    h.uniqueCommonNeighbor = u ↔ ∀ v ∈ e, G.Adj u v :=
  ⟨fun heq v hv ↦ by subst heq; exact h.adj_uniqueCommonNeighbor hv,
    fun hu ↦ (h.uniqueCommonNeighbor_unique hu).symm⟩

/-- The unique common neighbor of a critical non-edge `e` is not an endpoint of `e`. -/
@[simp]
theorem IsCriticalNonEdge.uniqueCommonNeighbor_notMem {G : SimpleGraph V} {e : Sym2 V}
    (h : G.IsCriticalNonEdge e) : h.uniqueCommonNeighbor ∉ e :=
  fun hmem ↦ (h.adj_uniqueCommonNeighbor hmem).ne rfl

/-- If `G` is diameter-`2`-critical and `s(x, y)` lies in a triangle `{x, y, w}`, then either `x`
belongs to a critical non-edge `s(x, z)` with unique common neighbor `y`, or `y` belongs to a
critical non-edge `s(y, z)` with unique common neighbor `x`. -/
theorem IsDiamCritical.exists_isCriticalNonEdge_of_common_neighbor {G : SimpleGraph V}
    (hG : G.IsDiamCritical 2) {x y w : V} (hxy : G.Adj x y) (hxw : G.Adj x w) (hyw : G.Adj y w) :
    (∃ z : V, G.IsCriticalNonEdge s(x, z) ∧ ∀ u : V, G.Adj u x ∧ G.Adj u z ↔ u = y) ∨
      (∃ z : V, G.IsCriticalNonEdge s(y, z) ∧ ∀ u : V, G.Adj u y ∧ G.Adj u z ↔ u = x) := by
  have hlt : 2 < (G.deleteEdges {s(x, y)}).ediam :=
    hG.lt_ediam_deleteEdges (G.mem_edgeSet.mpr hxy)
  rcases (two_lt_deleteEdges_singleton_ediam_iff hG.ediam_le hxy).mp hlt with
    hno_tri | ⟨z, hxz_ne, hxz_nadj, huniq⟩ | ⟨z, hyz_ne, hyz_nadj, huniq⟩
  · exact (hno_tri w ⟨hxw, hyw⟩).elim
  · refine Or.inl ⟨z, isCriticalNonEdge_mk_iff.mpr ⟨hxz_ne, hxz_nadj, y,
      ⟨((huniq y).mpr rfl).1.symm, ((huniq y).mpr rfl).2.symm⟩,
      fun u hu ↦ (huniq u).mp ⟨hu.1.symm, hu.2.symm⟩⟩, ?_⟩
    intro u; simp only [adj_comm (G := G) (u := u), huniq]
  · refine Or.inr ⟨z, isCriticalNonEdge_mk_iff.mpr ⟨hyz_ne, hyz_nadj, x,
      ⟨((huniq x).mpr rfl).1.symm, ((huniq x).mpr rfl).2.symm⟩,
      fun u hu ↦ (huniq u).mp ⟨hu.1.symm, hu.2.symm⟩⟩, ?_⟩
    intro u; simp only [adj_comm (G := G) (u := u), huniq]

end CriticalNonEdges

/-! ### 4. Maximal Matchings and Matching Partner Involutions -/

section MaximalMatchings

variable {V W : Type*}

/-- Inclusion-maximal matching set of `G`. -/
def IsMaximalMatchingSet (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop := Maximal G.IsMatchingSet M

/-- Definitional expansion of `SimpleGraph.IsMaximalMatchingSet`. -/
theorem isMaximalMatchingSet_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsMaximalMatchingSet M ↔ Maximal G.IsMatchingSet M := Iff.rfl

/-- Every maximal matching set of `G` is a matching set of `G`. -/
theorem IsMaximalMatchingSet.isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMaximalMatchingSet M) : G.IsMatchingSet M := hM.prop

/-- `M` is a maximal matching set of `G` if and only if `M` is a matching set of `G` and every edge
of `G` has at least one endpoint covered by `M`. -/
theorem isMaximalMatchingSet_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsMaximalMatchingSet M ↔
      G.IsMatchingSet M ∧ ∀ ⦃x y : V⦄, G.Adj x y → (∃ e ∈ M, x ∈ e) ∨ (∃ e ∈ M, y ∈ e) := by
  constructor
  · intro hM
    refine ⟨hM.isMatchingSet, fun x y hxy ↦ ?_⟩
    by_contra hncov
    push Not at hncov
    rcases hncov with ⟨hx, hy⟩
    rcases (G.isMatchingSet_iff M).mp hM.isMatchingSet with ⟨hsub, hpair⟩
    have hins : G.IsMatchingSet (insert s(x, y) M) := by
      rw [isMatchingSet_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
      · exact (Set.mem_insert_iff.mp he).elim (fun h ↦ h ▸ G.mem_edgeSet.mpr hxy) fun h ↦ hsub h
      · rcases Set.mem_insert_iff.mp he₁ with rfl | he₁M <;>
          rcases Set.mem_insert_iff.mp he₂ with rfl | he₂M
        · exact hne rfl
        · exact (Sym2.mem_iff.mp hw₁).elim (fun h ↦ hx e₂ he₂M (h ▸ hw₂))
            (fun h ↦ hy e₂ he₂M (h ▸ hw₂))
        · exact (Sym2.mem_iff.mp hw₂).elim (fun h ↦ hx e₁ he₁M (h ▸ hw₁))
            (fun h ↦ hy e₁ he₁M (h ▸ hw₁))
        · exact Set.disjoint_left.mp (hpair he₁M he₂M hne) hw₁ hw₂
    exact hx s(x, y) (hM.le_of_ge hins (Set.subset_insert _ _) (Set.mem_insert _ _))
      (Sym2.mem_mk_left x y)
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun M' hM' hsub e heM' ↦ ?_⟩
    have he_edge : e ∈ G.edgeSet := ((G.isMatchingSet_iff M').mp hM').1 heM'
    induction e using Sym2.ind with | _ x y =>
    rcases hcov (G.mem_edgeSet.mp he_edge) with ⟨f, hfM, hxf⟩ | ⟨f, hfM, hyf⟩
    · exact hM'.eq_of_mem heM' (hsub hfM) (Sym2.mem_mk_left x y) hxf ▸ hfM
    · exact hM'.eq_of_mem heM' (hsub hfM) (Sym2.mem_mk_right x y) hyf ▸ hfM

/-- In a maximal matching set `M` of `G`, two vertices uncovered by `M` cannot be adjacent. -/
theorem IsMaximalMatchingSet.not_adj_of_not_covered {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMaximalMatchingSet M) {x y : V} (hx : ∀ e ∈ M, x ∉ e) (hy : ∀ e ∈ M, y ∉ e) :
    ¬ G.Adj x y := fun hxy ↦
  ((isMaximalMatchingSet_iff.mp hM).2 hxy).elim
    (fun ⟨e, he, hxe⟩ ↦ hx e he hxe) (fun ⟨e, he, hye⟩ ↦ hy e he hye)

/-- Graph isomorphism preserves and reflects maximal matching sets. -/
theorem Iso.isMaximalMatchingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M : Set (Sym2 V)) :
    H.IsMaximalMatchingSet (Sym2.map φ '' M) ↔ G.IsMaximalMatchingSet M := by
  constructor
  · intro hmax
    refine ⟨(φ.isMatchingSet_image_iff M).mp hmax.isMatchingSet, fun M' hM' hsub e he ↦ ?_⟩
    obtain ⟨f, hfM, hfeq⟩ :=
      hmax.le_of_ge ((φ.isMatchingSet_image_iff M').mpr hM') (Set.image_mono hsub) ⟨e, he, rfl⟩
    exact sym2_map_injective φ.injective hfeq ▸ hfM
  · intro hmax
    refine ⟨(φ.isMatchingSet_image_iff M).mpr hmax.isMatchingSet, fun N hN hsub e heN ↦ ?_⟩
    have hpre : G.IsMatchingSet (Sym2.map φ.symm '' N) :=
      (φ.symm.isMatchingSet_image_iff N).mpr hN
    have hsub_pre : M ⊆ Sym2.map φ.symm '' N := fun f hfM ↦
      ⟨Sym2.map φ f, hsub ⟨f, hfM, rfl⟩, sym2_map_iso_symm φ.symm f⟩
    exact ⟨Sym2.map φ.symm e, hmax.le_of_ge hpre hsub_pre ⟨e, heN, rfl⟩, sym2_map_iso_symm φ e⟩

/-- Every matching set of a graph on a finite vertex type extends to a maximal matching set. -/
theorem IsMatchingSet.exists_isMaximalMatchingSet [Finite V] {G : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : G.IsMatchingSet M) :
    ∃ M' : Set (Sym2 V), M ⊆ M' ∧ G.IsMaximalMatchingSet M' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset (Finset (Sym2 V)) :=
    G.matchingFinsets.filter fun N : Finset (Sym2 V) ↦ M ⊆ (N : Set (Sym2 V))
  have hMmem : M.toFinset ∈ F := Finset.mem_filter.mpr
    ⟨(G.mem_matchingFinsets _).mpr (by simpa [Set.coe_toFinset] using hM),
      by simp [Set.coe_toFinset]⟩
  obtain ⟨N, hNmem, hNmax⟩ :=
    Finset.exists_max_image F (fun K : Finset (Sym2 V) ↦ K.card) ⟨M.toFinset, hMmem⟩
  rcases Finset.mem_filter.mp hNmem with ⟨hNmatch, hMN⟩
  refine ⟨(N : Set (Sym2 V)), hMN, (G.mem_matchingFinsets N).mp hNmatch, fun K hK hNK ↦ ?_⟩
  have hKmem : K.toFinset ∈ F := Finset.mem_filter.mpr
    ⟨(G.mem_matchingFinsets _).mpr (by simpa [Set.coe_toFinset] using hK),
      by simpa [Set.coe_toFinset] using hMN.trans hNK⟩
  have heq : N = K.toFinset := Finset.eq_of_subset_of_card_le
    (fun e he ↦ Set.mem_toFinset.mpr (hNK he)) (hNmax K.toFinset hKmem)
  exact fun e he ↦ Finset.mem_coe.mpr (heq ▸ Set.mem_toFinset.mpr he)

/-- Every simple graph on a finite vertex type admits a finite maximal matching set. -/
theorem exists_finset_isMaximalMatchingSet [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsMaximalMatchingSet (M : Set (Sym2 V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M', -, hM'⟩ := G.isMatchingSet_empty.exists_isMaximalMatchingSet
  exact ⟨M'.toFinset, by simpa [Set.coe_toFinset] using hM'⟩

private lemma IsMatchingSet.existsUnique_ne_mk_mem {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    ∃! w : V, w ≠ v ∧ s(v, w) ∈ M := by
  obtain ⟨e, heM, hve⟩ := hv
  have hnot_diag : ¬ e.IsDiag := hM.not_isDiag heM
  obtain ⟨w₀, hw₀_ne, hvw₀⟩ : ∃ w₀ : V, w₀ ≠ v ∧ s(v, w₀) ∈ M := by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := fun h ↦ hnot_diag (Sym2.mk_isDiag_iff.mpr h)
    exact (Sym2.mem_iff.mp hve).elim (fun h ↦ ⟨b, h ▸ hab.symm, h ▸ heM⟩)
      (fun h ↦ ⟨a, h ▸ hab, h ▸ Sym2.eq_swap ▸ heM⟩)
  refine ⟨w₀, ⟨hw₀_ne, hvw₀⟩, fun w ⟨_, hvw⟩ ↦ ?_⟩
  exact (Sym2.eq_iff.mp (hM.eq_of_mem hvw hvw₀ (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v w₀))).elim
    And.right fun h ↦ (hw₀_ne h.1.symm).elim

/-- The **matching partner** of `v` with respect to `M : Set (Sym2 V)`: returns the unique vertex
`w ≠ v` satisfying `s(v, w) ∈ M` if one exists, and fixes `v` otherwise. -/
noncomputable def matchingPartner (M : Set (Sym2 V)) (v : V) : V := by
  classical
  exact if h : ∃! w : V, w ≠ v ∧ s(v, w) ∈ M then h.choose else v

/-- Definitional expansion of `SimpleGraph.matchingPartner`. -/
theorem matchingPartner_def (M : Set (Sym2 V)) (v : V)
    [Decidable (∃! w : V, w ≠ v ∧ s(v, w) ∈ M)] :
    matchingPartner M v = if h : ∃! w : V, w ≠ v ∧ s(v, w) ∈ M then h.choose else v := by
  simp only [matchingPartner]

/-- On an uncovered vertex `v`, `matchingPartner M v = v`. -/
theorem matchingPartner_eq_self_of_forall_notMem {M : Set (Sym2 V)} {v : V}
    (hv : ∀ e ∈ M, v ∉ e) : matchingPartner M v = v := by
  have hno : ¬ (∃! w : V, w ≠ v ∧ s(v, w) ∈ M) := by
    rintro ⟨w, ⟨-, hvw⟩, -⟩
    exact hv s(v, w) hvw (Sym2.mem_mk_left v w)
  simp [matchingPartner, hno]

/-- The matching partner map for the empty set fixes every vertex. -/
@[simp, grind =]
theorem matchingPartner_empty (v : V) : matchingPartner (∅ : Set (Sym2 V)) v = v :=
  matchingPartner_eq_self_of_forall_notMem fun _ he ↦ he.elim

/-- If `v` is covered by a matching set `M` of `G`, then `s(v, matchingPartner M v) ∈ M`. -/
theorem IsMatchingSet.mk_matchingPartner_mem {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    s(v, matchingPartner M v) ∈ M := by
  classical
  have hex := hM.existsUnique_ne_mk_mem hv
  rw [matchingPartner_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1.2

/-- If `v` is covered by a matching set `M` of `G`, then `G.Adj v (matchingPartner M v)`. -/
theorem IsMatchingSet.adj_matchingPartner {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    G.Adj v (matchingPartner M v) :=
  G.mem_edgeSet.mp (((G.isMatchingSet_iff M).mp hM).1 (hM.mk_matchingPartner_mem hv))

/-- If `v` is covered by a matching set `M` of `G`, then `matchingPartner M v ≠ v`. -/
theorem IsMatchingSet.matchingPartner_ne {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    matchingPartner M v ≠ v :=
  (hM.adj_matchingPartner hv).ne.symm

/-- If `s(v, w) ∈ M` for a matching set `M` of `G`, then `matchingPartner M v = w`. -/
theorem IsMatchingSet.matchingPartner_eq_of_mem {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v w : V} (hvw : s(v, w) ∈ M) :
    matchingPartner M v = w := by
  classical
  have hex := hM.existsUnique_ne_mk_mem ⟨s(v, w), hvw, Sym2.mem_mk_left v w⟩
  have hw_ne : w ≠ v := fun h ↦ hM.not_isDiag hvw (Sym2.mk_isDiag_iff.mpr h.symm)
  rw [matchingPartner_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (hex.choose_spec.2 w ⟨hw_ne, hvw⟩).symm

/-- For a covered vertex `v`, `matchingPartner M v = w` holds if and only if `s(v, w) ∈ M`. -/
theorem IsMatchingSet.matchingPartner_eq_iff {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) {w : V} :
    matchingPartner M v = w ↔ s(v, w) ∈ M :=
  ⟨fun heq ↦ heq ▸ hM.mk_matchingPartner_mem hv, hM.matchingPartner_eq_of_mem⟩

/-- If `M` is a matching set of `G`, then `matchingPartner M` is an involution on all of `V`. -/
theorem IsMatchingSet.matchingPartner_involutive {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) (v : V) :
    matchingPartner M (matchingPartner M v) = v := by
  by_cases hv : ∃ e ∈ M, v ∈ e
  · exact hM.matchingPartner_eq_of_mem (Sym2.eq_swap ▸ hM.mk_matchingPartner_mem hv)
  · have hfix : matchingPartner M v = v :=
      matchingPartner_eq_self_of_forall_notMem fun e he hve ↦ hv ⟨e, he, hve⟩
    rw [hfix, hfix]

/-- If `v` is covered by a matching set `M` of `G`, then `matchingPartner M v` is also covered. -/
theorem IsMatchingSet.matchingPartner_covered {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {v : V} (hv : ∃ e ∈ M, v ∈ e) :
    ∃ e ∈ M, matchingPartner M v ∈ e :=
  ⟨s(v, matchingPartner M v), hM.mk_matchingPartner_mem hv,
    Sym2.mem_mk_right v (matchingPartner M v)⟩

end MaximalMatchings

/-! ### 5. Complement Edges, Balanced Bipartite Turán Graphs, and Mantel's Theorem -/

section Mantel

variable {V : Type*}

/-- The edge counts of a finite simple graph `G` and its complement `Gᶜ` sum to
`(Fintype.card V).choose 2`. -/
theorem card_edgeFinset_add_card_compl_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr disjoint_compl_right
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    by_cases hadj : G.Adj u v
    · simp [compl_adj, hadj, hadj.ne]
    · simp [compl_adj, hadj]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

/-- Explicit parity isomorphism between the balanced bipartite Turán graph `turanGraph n 2` and
the complete bipartite graph `completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2))`. -/
def turanGraphTwoIsoCompleteBipartite (n : ℕ) :
    turanGraph n 2 ≃g completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2)) where
  toFun v :=
    if hv : v.val % 2 = 0 then Sum.inl ⟨v.val / 2, by have := v.isLt; omega⟩
    else Sum.inr ⟨v.val / 2, by have := v.isLt; omega⟩
  invFun
    | Sum.inl a => ⟨2 * a.val, by have := a.isLt; omega⟩
    | Sum.inr b => ⟨2 * b.val + 1, by have := b.isLt; omega⟩
  left_inv v := by
    by_cases hv : v.val % 2 = 0 <;> simp only [hv, ↓reduceDIte] <;> ext <;> dsimp only <;> omega
  right_inv
    | Sum.inl a => by
      have hmod : (2 * a.val) % 2 = 0 := by omega
      simp only [hmod, ↓reduceDIte, Sum.inl.injEq]; ext; dsimp only; omega
    | Sum.inr b => by
      have hmod : (2 * b.val + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp only; omega
  map_rel_iff' {v w} := by
    simp only [Equiv.coe_fn_mk, turanGraph_adj]
    by_cases hv : v.val % 2 = 0 <;> by_cases hw : w.val % 2 = 0
    · simp [hv, hw]
    · simp [hv, hw, Ne.symm hw]
    · simp [hv, hw]
    · have heq : v.val % 2 = w.val % 2 := by omega
      simp [hw, heq]

/-- Forward evaluation of `turanGraphTwoIsoCompleteBipartite`. -/
@[simp, grind =]
theorem turanGraphTwoIsoCompleteBipartite_apply (n : ℕ) (v : Fin n) :
    turanGraphTwoIsoCompleteBipartite n v =
      if hv : v.val % 2 = 0 then Sum.inl ⟨v.val / 2, by have := v.isLt; omega⟩
      else Sum.inr ⟨v.val / 2, by have := v.isLt; omega⟩ := rfl

/-- Inverse evaluation of `turanGraphTwoIsoCompleteBipartite` on the left part. -/
@[simp, grind =]
theorem turanGraphTwoIsoCompleteBipartite_symm_inl (n : ℕ) (a : Fin ((n + 1) / 2)) :
    (turanGraphTwoIsoCompleteBipartite n).symm (Sum.inl a) =
      ⟨2 * a.val, by have := a.isLt; omega⟩ := rfl

/-- Inverse evaluation of `turanGraphTwoIsoCompleteBipartite` on the right part. -/
@[simp, grind =]
theorem turanGraphTwoIsoCompleteBipartite_symm_inr (n : ℕ) (b : Fin (n / 2)) :
    (turanGraphTwoIsoCompleteBipartite n).symm (Sum.inr b) =
      ⟨2 * b.val + 1, by have := b.isLt; omega⟩ := rfl

/-- **Mantel's theorem.** Every finite triangle-free simple graph `G` on `V` has at most
`Fintype.card V ^ 2 / 4` edges. -/
theorem CliqueFree.card_edgeFinset_le_quarter_sq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 :=
  (hG.card_edgeFinset_le (r := 2)).trans_eq turanNumber_two

/-- **Mantel's theorem (Turán equality form).** A finite triangle-free simple graph `G` on `V`
attains `G.edgeFinset.card = Fintype.card V ^ 2 / 4` if and only if `G` is isomorphic to
`turanGraph (Fintype.card V) 2`. -/
theorem CliqueFree.card_edgeFinset_eq_quarter_sq_iff_nonempty_iso_turanGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.edgeFinset.card = Fintype.card V ^ 2 / 4 ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) 2) := by
  rw [← isTuranMaximal_iff_nonempty_iso_turanGraph (r := 2) zero_lt_two]
  refine ⟨fun heq ↦ ⟨hG, fun H _ hH ↦ heq ▸ hH.card_edgeFinset_le_quarter_sq⟩, fun hmax ↦ ?_⟩
  apply le_antisymm hG.card_edgeFinset_le_quarter_sq
  obtain ⟨φ⟩ := hmax.nonempty_iso_turanGraph
  exact φ.card_edgeFinset_eq ▸ turanNumber_two.ge

/-- **Mantel's theorem with equality characterization.** A finite triangle-free simple graph `G` on
`V` attains `G.edgeFinset.card = Fintype.card V ^ 2 / 4` if and only if `G` is isomorphic to
`completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2)) (Fin (Fintype.card V / 2))`. -/
theorem CliqueFree.card_edgeFinset_eq_quarter_sq_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.edgeFinset.card = Fintype.card V ^ 2 / 4 ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2))
        (Fin (Fintype.card V / 2))) := by
  rw [hG.card_edgeFinset_eq_quarter_sq_iff_nonempty_iso_turanGraph]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans (turanGraphTwoIsoCompleteBipartite (Fintype.card V))⟩,
    fun ⟨ψ⟩ ↦ ⟨ψ.trans (turanGraphTwoIsoCompleteBipartite (Fintype.card V)).symm⟩⟩

end Mantel

/-! ### 6. Non-Vacuity Witnesses on Concrete `[Nontrivial]` Finite Graphs -/

section Witnesses

/-- Positive witness for `IsDiamCritical` on `Fin 3`. -/
theorem isDiamCritical_starGraph_fin_three_witness :
    (starGraph (0 : Fin 3)).IsDiamCritical 2 :=
  isDiamCritical_two_starGraph (0 : Fin 3)

/-- Negative witness for `IsDiamCritical`: `⊤` on `Fin 3` is not diameter-`2`-critical. -/
theorem not_isDiamCritical_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsDiamCritical 2 := by
  intro h
  have hediam : (⊤ : SimpleGraph (Fin 3)).ediam = 2 := h.ediam_eq_two (by decide)
  rw [ediam_top] at hediam
  exact absurd hediam (by decide)

/-- Positive witness for `IsCriticalNonEdge` on `starGraph (0 : Fin 3)`. -/
theorem isCriticalNonEdge_starGraph_fin_three_witness :
    (starGraph (0 : Fin 3)).IsCriticalNonEdge s((1 : Fin 3), (2 : Fin 3)) := by
  rw [isCriticalNonEdge_mk_iff]
  refine ⟨by decide, by decide, 0, ⟨by decide, by decide⟩, fun u ⟨hu1, _⟩ ↦ ?_⟩
  exact (starGraph_adj.mp hu1).2.elim id fun h10 ↦ absurd h10 (by decide)

/-- Negative witness for `IsCriticalNonEdge` on `completeBipartiteGraph (Fin 2) (Fin 2)`. -/
theorem not_isCriticalNonEdge_completeBipartite_fin_two :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsCriticalNonEdge
        s(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)) := by
  rw [isCriticalNonEdge_mk_iff]
  rintro ⟨-, -, u, _, huniq⟩
  have h0 : u = Sum.inr 0 := (huniq (Sum.inr 0) ⟨by simp, by simp⟩).symm
  have h1 : u = Sum.inr 1 := (huniq (Sum.inr 1) ⟨by simp, by simp⟩).symm
  exact absurd (h0.symm.trans h1) (by decide)

/-- Positive witness for `IsNoncriticalNonEdge` on `completeBipartiteGraph (Fin 2) (Fin 2)`. -/
theorem isNoncriticalNonEdge_completeBipartite_fin_two_witness :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsNoncriticalNonEdge
      s(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)) :=
  ⟨(mem_edgeSet _).mpr ⟨by decide, by simp⟩, not_isCriticalNonEdge_completeBipartite_fin_two⟩

/-- Negative witness for `IsNoncriticalNonEdge` on `starGraph (0 : Fin 3)`. -/
theorem not_isNoncriticalNonEdge_starGraph_fin_three :
    ¬ (starGraph (0 : Fin 3)).IsNoncriticalNonEdge s((1 : Fin 3), (2 : Fin 3)) :=
  fun h ↦ h.not_isCriticalNonEdge isCriticalNonEdge_starGraph_fin_three_witness

/-- Positive witness for `IsMaximalMatchingSet` on `starGraph (0 : Fin 3)`. -/
theorem isMaximalMatchingSet_starGraph_fin_three_witness :
    (starGraph (0 : Fin 3)).IsMaximalMatchingSet {s((0 : Fin 3), (1 : Fin 3))} := by
  rw [isMaximalMatchingSet_iff]
  refine ⟨(isMatchingSet_singleton_iff _ _).mpr (by decide), fun x y hxy ↦ ?_⟩
  rcases (starGraph_adj.mp hxy).2 with rfl | rfl
  · exact Or.inl ⟨s(0, 1), rfl, Sym2.mem_mk_left 0 1⟩
  · exact Or.inr ⟨s(0, 1), rfl, Sym2.mem_mk_left 0 1⟩

/-- Negative witness for `IsMaximalMatchingSet` on `starGraph (0 : Fin 3)`. -/
theorem not_isMaximalMatchingSet_starGraph_fin_three_empty :
    ¬ (starGraph (0 : Fin 3)).IsMaximalMatchingSet ∅ := fun hmax ↦
  hmax.not_adj_of_not_covered (fun _ he ↦ he.elim) (fun _ he ↦ he.elim) (x := 0) (y := 1)
    (by decide)

end Witnesses

end SimpleGraph
