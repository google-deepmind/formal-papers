module

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs

import PaperLib.Combinatorics.SimpleGraph.Brooks

/-!
# Maximum-Degree-Two Equality and Critical-Block Structure for Chromatic Vertex Stability

This module establishes under standard Lean axioms the first two pillars of the Brooks-regime
theory of chromatic vertex stability on finite simple graphs:
1. **Unconditional $\Delta(G) \le 2$ equality**: for every finite simple graph `G` satisfying
   `G.maxDegree ≤ 2`, `G.chromaticVertexStability = G.indepChromaticVertexStability`.
2. **Critical-block structure of edge-minimal optimal deletion sets**: for a finite simple graph `G`
   satisfying `G.maxDegree ≤ Δ`, `G.chromaticNumber = Δ`, and `3 ≤ Δ`, every edge `u ~ v` inside a
   minimum-edge optimal chromatic deletion set `T` determines a `(Δ - 1)`-regular, `2`-connected,
   critical component `B` of `G - (T \ {u})` whose vertices each possess a unique external neighbor
   in `T \ {u}`, with at least one vertex `x ∈ B \ {u}` having external neighbor distinct from `v`.

## Main declarations

- `SimpleGraph.chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two`
- `SimpleGraph.finsetEdgeCount`, `SimpleGraph.finsetEdgeCount_def`,
  `SimpleGraph.finsetEdgeCount_eq_zero_iff`, `SimpleGraph.finsetEdgeCount_insert_erase`
- `SimpleGraph.neighborFinset_inter_card_le_one_of_opt`
- `SimpleGraph.AkbariBlock`, `SimpleGraph.akbariBlockOfMinimal`

## References

* Stijn Cambie, John Haslegrave, Ross J. Kang, *When removing an independent set is optimal for
  reducing the chromatic number*, arXiv:2203.13833 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Induced-Subgraph and Component Helpers -/

section Helpers

variable {V : Type*}

private lemma colorable_of_maxDegree_le_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) :=
  G.isSubgraphDegenerate_maxDegree.colorable_of_finite

private lemma chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  (colorable_of_maxDegree_le_add_one G).chromaticNumber_le

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.val := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma colorable_induce_mono {G : SimpleGraph V} {S T : Set V} {k : ℕ} (hST : S ⊆ T)
    (hT : (G.induce T).Colorable k) : (G.induce S).Colorable k :=
  hT.of_hom { toFun := fun v ↦ ⟨v.val, hST v.property⟩, map_rel' := id }

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma colorable_induce_compl_singleton_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hconn : G.Connected) (v₀ : V) :
    (G.induce ({v₀}ᶜ : Set V)).Colorable Δ := by
  classical
  set K := G.induce ({v₀}ᶜ : Set V)
  rw [colorable_iff_forall_connectedComponent]
  intro D
  change (K.induce D.supp).Colorable Δ
  have hDconn : (K.induce D.supp).Connected := D.connected_toSimpleGraph
  have hDdeg : ∀ x : D.supp, (K.induce D.supp).degree x ≤ Δ := fun x ↦
    (degree_induce_le x).trans ((degree_induce_le x.val).trans (hdeg x.val.val))
  obtain ⟨d₀, hd₀D⟩ := D.nonempty_supp
  obtain ⟨p⟩ := hconn d₀.val v₀
  let S_D : Set V := {u : V | ∃ hu : u ∈ ({v₀}ᶜ : Set V), (⟨u, hu⟩ : ({v₀}ᶜ : Set V)) ∈ D.supp}
  have hd₀_SD : d₀.val ∈ S_D := ⟨d₀.property, hd₀D⟩
  have hv₀_not_SD : v₀ ∉ S_D := fun ⟨h, _⟩ ↦ h rfl
  obtain ⟨x, ⟨hx_ne, hxD⟩, y, hy_not_SD, hxy⟩ := exists_adj_mem_notMem_of_walk p hd₀_SD hv₀_not_SD
  have hy_v₀ : y = v₀ := by
    by_contra hy_ne
    have hadjK : K.Adj ⟨x, hx_ne⟩ ⟨y, hy_ne⟩ := hxy
    exact hy_not_SD ⟨hy_ne, (D.mem_supp_congr_adj hadjK).mp hxD⟩
  subst hy_v₀
  have hlt : (K.induce D.supp).degree ⟨⟨x, hx_ne⟩, hxD⟩ < Δ := by
    have hss : Finset.image (fun w : D.supp ↦ w.val.val)
        ((K.induce D.supp).neighborFinset ⟨⟨x, hx_ne⟩, hxD⟩) ⊂ G.neighborFinset x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
        exact (mem_neighborFinset G x w'.val.val).mpr
          ((mem_neighborFinset (K.induce D.supp) _ w').mp hw')
      · have hmem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
        rw [← heq] at hmem
        obtain ⟨w', _, hw'eq⟩ := Finset.mem_image.mp hmem
        exact w'.val.property (by simpa using hw'eq)
    have hcard : (K.induce D.supp).degree ⟨⟨x, hx_ne⟩, hxD⟩ < G.degree x := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun w : D.supp ↦ w.val.val) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_lt_card hss
    exact hcard.trans_le (hdeg x)
  exact colorable_of_connected_of_exists_degree_lt hDconn hDdeg ⟨⟨⟨x, hx_ne⟩, hxD⟩, hlt⟩

private lemma colorable_induce_compl_of_forall_component_deg [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (I : Finset V) (hcomp : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph.Colorable Δ ∨ (∃ v₀ ∈ C.supp, v₀ ∈ I)) :
    (G.induce (I : Set V)ᶜ).Colorable Δ := by
  classical
  rw [colorable_iff_forall_connectedComponent]
  intro D
  change ((G.induce (I : Set V)ᶜ).induce D.supp).Colorable Δ
  obtain ⟨⟨d₀, hd₀I⟩, hd₀D⟩ := D.nonempty_supp
  set C : G.ConnectedComponent := G.connectedComponentMk d₀
  have hD_sub : ∀ w : D.supp, w.val.val ∈ C.supp := fun w ↦ by
    obtain ⟨p⟩ := D.connected_toSimpleGraph ⟨⟨d₀, hd₀I⟩, hd₀D⟩ w
    let f : (G.induce (I : Set V)ᶜ).induce D.supp →g G :=
      { toFun := fun z ↦ z.val.val, map_rel' := id }
    exact (ConnectedComponent.eq.mpr ⟨p.map f⟩).symm.trans
      ConnectedComponent.connectedComponentMk_mem
  rcases hcomp C with hcol | ⟨v₀, hv₀C', hv₀I⟩
  · exact hcol.of_hom
      { toFun := fun w ↦ ⟨w.val.val, hD_sub w⟩, map_rel' := id }
  · have hC_col : (C.toSimpleGraph.induce ({⟨v₀, hv₀C'⟩}ᶜ : Set C.supp)).Colorable Δ :=
      colorable_induce_compl_singleton_of_maxDegree_le
        (fun x ↦ (degree_induce_le x).trans ((G.degree_le_maxDegree x.val).trans hdeg))
        C.connected_toSimpleGraph ⟨v₀, hv₀C'⟩
    refine hC_col.of_hom
      { toFun := fun w ↦ ⟨⟨w.val.val, hD_sub w⟩, fun heq ↦ w.val.property (by
          have : w.val.val = v₀ := congrArg Subtype.val heq
          exact this ▸ hv₀I)⟩
        map_rel' := id }

end Helpers

/-! ### 2. Unconditional Equality for $\Delta(G) \le 2$ -/

section MaxDegreeLeTwo

variable {V : Type*}

private lemma chromaticVertexStability_eq_of_colorable_one [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h1 : G.Colorable 1) :
    G.chromaticVertexStability = G.indepChromaticVertexStability := by
  have := Fintype.ofFinite V
  obtain rfl : G = ⊥ := colorable_one_iff.mp h1
  rw [chromaticVertexStability_bot, indepChromaticVertexStability_bot]

private lemma card_component_sub_le_two_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 2) (C : G.ConnectedComponent) (Cfin : Finset V)
    (hCfin : ∀ v, v ∈ Cfin ↔ v ∈ C.supp) {S : Finset V}
    (h1 : (C.toSimpleGraph.induce ({x : C.supp | x.val ∈ S}ᶜ : Set C.supp)).Colorable 1) :
    Cfin.card / 2 ≤ (S ∩ Cfin).card := by
  classical
  have hconn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hvert : Cfin.card ≤ C.toSimpleGraph.edgeFinset.card + 1 := by
    have hc := hconn.card_vert_le_card_edgeSet_add_one
    have hC_eq : Nat.card C = Cfin.card := by
      change Nat.card C.supp = _
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Cfin]
      exact Fintype.card_congr (Equiv.subtypeEquivRight hCfin).symm
    have hE : Nat.card C.toSimpleGraph.edgeSet = C.toSimpleGraph.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    omega
  have hbot : C.toSimpleGraph.induce ({x : C.supp | x.val ∈ S}ᶜ : Set C.supp) = ⊥ :=
    colorable_one_iff.mp h1
  have hcov : ∀ e ∈ C.toSimpleGraph.edgeFinset, ∃ w : C.supp, w.val ∈ S ∩ Cfin ∧ w ∈ e := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | mk a b =>
      rw [mem_edgeSet] at he
      by_cases haS : a.val ∈ S
      · exact ⟨a, Finset.mem_inter.mpr ⟨haS, (hCfin a.val).mpr a.property⟩, Sym2.mem_mk_left a b⟩
      · by_cases hbS : b.val ∈ S
        · exact ⟨b, Finset.mem_inter.mpr ⟨hbS, (hCfin b.val).mpr b.property⟩,
            Sym2.mem_mk_right a b⟩
        · have hadj : (C.toSimpleGraph.induce ({x : C.supp | x.val ∈ S}ᶜ : Set C.supp)).Adj
              ⟨a, haS⟩ ⟨b, hbS⟩ := he
          rw [hbot] at hadj
          exact False.elim hadj
  let inc : {v : V // v ∈ S ∩ Cfin} → Finset (Sym2 C.supp) := fun v ↦
    C.toSimpleGraph.incidenceFinset ⟨v.val, (hCfin v.val).mp (Finset.mem_inter.mp v.property).2⟩
  have hsub : C.toSimpleGraph.edgeFinset ⊆ (S ∩ Cfin).attach.biUnion inc := by
    intro e he
    obtain ⟨w, hw, hwe⟩ := hcov e he
    refine Finset.mem_biUnion.mpr ⟨⟨w.val, hw⟩, Finset.mem_attach _ _, ?_⟩
    rw [mem_incidenceFinset]
    exact ⟨(mem_edgeFinset (G := C.toSimpleGraph)).mp he, hwe⟩
  have hdeg_inc : ∀ v : {v : V // v ∈ S ∩ Cfin}, (inc v).card ≤ 2 := fun v ↦ by
    dsimp only [inc]
    rw [card_incidenceFinset_eq_degree, ← ncard_neighborSet]
    have hle := degree_induce_le (G := G)
      ⟨v.val, (hCfin v.val).mp (Finset.mem_inter.mp v.property).2⟩
    rw [← ncard_neighborSet] at hle
    exact hle.trans ((G.degree_le_maxDegree v.val).trans hdeg)
  have hcard_bi : ((S ∩ Cfin).attach.biUnion inc).card ≤ 2 * (S ∩ Cfin).card := by
    calc ((S ∩ Cfin).attach.biUnion inc).card
        ≤ ∑ v ∈ (S ∩ Cfin).attach, (inc v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (S ∩ Cfin).attach, 2 := Finset.sum_le_sum fun v _ ↦ hdeg_inc v
      _ = 2 * (S ∩ Cfin).card := by
          rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  have hedge_le : C.toSimpleGraph.edgeFinset.card ≤ 2 * (S ∩ Cfin).card :=
    (Finset.card_le_card hsub).trans hcard_bi
  omega

/-- **Unconditional equality for $\Delta(G) \le 2$**: every finite simple graph of maximum degree
at most `2` satisfies `G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 2) :
    G.chromaticVertexStability = G.indepChromaticVertexStability := by
  classical
  refine le_antisymm G.chromaticVertexStability_le_indepChromaticVertexStability ?_
  cases isEmpty_or_nonempty V with
  | inl _ => rw [chromaticVertexStability_of_isEmpty, indepChromaticVertexStability_of_isEmpty]
  | inr _ =>
    have hle3 : G.chromaticNumber ≤ (3 : ℕ) :=
      (chromaticNumber_le_maxDegree_add_one G).trans (Nat.cast_le.mpr (by omega))
    have hne_top : G.chromaticNumber ≠ ⊤ := (hle3.trans_lt (ENat.natCast_lt_top 3)).ne
    have hpos : 0 < G.chromaticNumber := G.colorable_of_fintype.chromaticNumber_pos
    set k := G.chromaticNumber.toNat
    have hk_eq : G.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hne_top).symm
    have hk_le3 : k ≤ 3 := by exact_mod_cast (hk_eq ▸ hle3)
    have hk_ge1 : 1 ≤ k := by exact_mod_cast (hk_eq ▸ hpos)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with hk1 | hk2 | hk3
    · have hc1 : G.Colorable 1 :=
        chromaticNumber_le_iff_colorable.mp (hk_eq ▸ hk1 ▸ le_rfl)
      exact (chromaticVertexStability_eq_of_colorable_one hc1).ge
    · have hchi2 : G.chromaticNumber = (2 : ℕ) := by rw [hk_eq, hk2]
      have hc2 : G.Colorable 2 := chromaticNumber_le_iff_colorable.mp hchi2.le
      obtain ⟨c⟩ := hc2
      let suppFin : G.ConnectedComponent → Finset V := fun C ↦
        Finset.univ.filter fun v ↦ v ∈ C.supp
      have hsuppFin : ∀ C v, v ∈ suppFin C ↔ v ∈ C.supp := fun C v ↦ by
        simp [suppFin]
      let pickC : G.ConnectedComponent → Finset V := fun C ↦
        if 2 ≤ #(suppFin C) then
          let A := (suppFin C).filter fun v ↦ c v = 0
          let B := (suppFin C).filter fun v ↦ c v = 1
          if #A ≤ #B then A else B
        else ∅
      have hpick_sub : ∀ C, pickC C ⊆ suppFin C := fun C v hv ↦ by
        dsimp only [pickC] at hv
        split_ifs at hv with h2 hAB
        · exact (Finset.mem_filter.mp hv).1
        · exact (Finset.mem_filter.mp hv).1
        · simp at hv
      have hpick_ind : ∀ C, G.IsIndepSet (pickC C : Set V) := fun C x hx y hy _ hadj ↦ by
        dsimp only [pickC] at hx hy
        split_ifs at hx hy with h2 hAB
        · exact c.valid hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        · exact c.valid hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        · simp at hx
      have hpick_card : ∀ C, 2 ≤ #(suppFin C) →
          #(pickC C) ≤ #(suppFin C) / 2 := fun C h2 ↦ by
        dsimp only [pickC]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
        set A := (suppFin C).filter fun v ↦ c v = 0
        set B := (suppFin C).filter fun v ↦ c v = 1
        have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
          simp [h0] at h1
        have hunion : A ∪ B = suppFin C := by
          ext v
          simp only [A, B, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
          have hcv : c v = 0 ∨ c v = 1 := by omega
          rcases hcv with h0 | h1
          · exact Or.inl ⟨hv, h0⟩
          · exact Or.inr ⟨hv, h1⟩
        have hsum : #A + #B = #(suppFin C) := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        split_ifs with hAB <;> omega
      have hpick_compl : ∀ C : G.ConnectedComponent,
          (C.toSimpleGraph.induce ({x : C.supp | x.val ∈ pickC C}ᶜ : Set C.supp)).Colorable 1 := by
        intro C
        rw [colorable_one_iff]
        ext ⟨⟨u, huC⟩, huP⟩ ⟨⟨v, hvC⟩, hvP⟩
        simp only [induce_adj, ConnectedComponent.toSimpleGraph_adj, bot_adj, iff_false]
        intro huv
        by_cases h2 : 2 ≤ #(suppFin C)
        · have hu_in : u ∈ suppFin C := (hsuppFin C u).mpr huC
          have hv_in : v ∈ suppFin C := (hsuppFin C v).mpr hvC
          dsimp only [pickC] at huP hvP
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)] at huP hvP
          split_ifs at huP hvP with hAB
          · have hneq : ∀ w ∈ suppFin C, w ∉ (suppFin C).filter (fun z ↦ c z = 0) →
                c w = 1 := fun w hw hnw ↦ by
              have hcw : c w = 0 ∨ c w = 1 := by omega
              rcases hcw with h0 | h1
              · exact (hnw (Finset.mem_filter.mpr ⟨hw, h0⟩)).elim
              · exact h1
            exact c.valid huv ((hneq u hu_in huP).trans (hneq v hv_in hvP).symm)
          · have hneq : ∀ w ∈ suppFin C, w ∉ (suppFin C).filter (fun z ↦ c z = 1) →
                c w = 0 := fun w hw hnw ↦ by
              have hcw : c w = 0 ∨ c w = 1 := by omega
              rcases hcw with h0 | h1
              · exact h0
              · exact (hnw (Finset.mem_filter.mpr ⟨hw, h1⟩)).elim
            exact c.valid huv ((hneq u hu_in huP).trans (hneq v hv_in hvP).symm)
        · have hsub : #(suppFin C) ≤ 1 := by omega
          have hsub' : Fintype.card (suppFin C) ≤ 1 := by simpa using hsub
          have heq_sub := Fintype.card_le_one_iff_subsingleton.mp hsub'
          have hmem_u : u ∈ suppFin C := (hsuppFin C u).mpr huC
          have hmem_v : v ∈ suppFin C := (hsuppFin C v).mpr hvC
          have heq : (⟨u, hmem_u⟩ : suppFin C) = ⟨v, hmem_v⟩ := Subsingleton.elim _ _
          exact huv.ne (congrArg Subtype.val heq)
      let I : Finset V := Finset.univ.biUnion pickC
      have hI_ind : G.IsIndepSet (I : Set V) := by
        intro u hu v hv huv hadj
        obtain ⟨Cu, _, huCu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
        obtain ⟨Cv, _, hvCv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
        have huS : u ∈ Cu.supp := (hsuppFin Cu u).mp (hpick_sub Cu huCu)
        have hvS : v ∈ Cv.supp := (hsuppFin Cv v).mp (hpick_sub Cv hvCv)
        have hCeq : Cu = Cv :=
          Cu.eq_of_common_vertex huS ((Cv.mem_supp_congr_adj hadj.symm).mp hvS)
        subst hCeq
        exact hpick_ind Cu huCu hvCv huv hadj
      have hI_col : (G.induce (I : Set V)ᶜ).Colorable 1 := by
        rw [colorable_one_iff]
        ext ⟨u, huI⟩ ⟨v, hvI⟩
        simp only [induce_adj, bot_adj, iff_false]
        intro hadj
        set C := G.connectedComponentMk u
        have huC : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
        have hvC : v ∈ C.supp := (C.mem_supp_congr_adj hadj).mp huC
        have huP : u ∉ pickC C := fun h ↦ huI (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, h⟩))
        have hvP : v ∉ pickC C := fun h ↦ hvI (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, h⟩))
        have hbot := colorable_one_iff.mp (hpick_compl C)
        have hadj' : (C.toSimpleGraph.induce ({x : C.supp | x.val ∈ pickC C}ᶜ : Set C.supp)).Adj
            ⟨⟨u, huC⟩, huP⟩ ⟨⟨v, hvC⟩, hvP⟩ := hadj
        rw [hbot] at hadj'
        exact hadj'
      have hI_lt : (G.induce (I : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
        (chromaticNumber_induce_compl_lt_iff_colorable hchi2 (by decide)).mpr hI_col
      have hle_I : G.indepChromaticVertexStability ≤ #I :=
        G.indepChromaticVertexStability_le_card_of_lt hI_ind hI_lt
      refine hle_I.trans (natCast_le_chromaticVertexStability_iff.mpr fun S hSlt ↦ ?_)
      have hS1 : (G.induce (S : Set V)ᶜ).Colorable 1 :=
        (chromaticNumber_induce_compl_lt_iff_colorable hchi2 (by decide)).mp hSlt
      have hpart : #S = ∑ C : G.ConnectedComponent, #(S ∩ suppFin C) := by
        have hunion :
            S = Finset.univ.biUnion (fun C : G.ConnectedComponent ↦ S ∩ suppFin C) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, hsuppFin, true_and]
          exact ⟨fun hv ↦
              ⟨G.connectedComponentMk v, hv, ConnectedComponent.connectedComponentMk_mem⟩,
            fun ⟨_, hv, _⟩ ↦ hv⟩
        conv_lhs => rw [hunion]
        refine Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ ?_
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
        exact ConnectedComponent.eq_of_common_vertex
          ((hsuppFin C₁ v).mp (Finset.mem_inter.mp hv1).2)
          ((hsuppFin C₂ v).mp (Finset.mem_inter.mp hv2).2)
      have hI_card : #I = ∑ C : G.ConnectedComponent, #(pickC C) := by
        refine Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ ?_
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
        exact ConnectedComponent.eq_of_common_vertex
          ((hsuppFin C₁ v).mp (hpick_sub C₁ hv1))
          ((hsuppFin C₂ v).mp (hpick_sub C₂ hv2))
      rw [hI_card, hpart]
      refine Finset.sum_le_sum fun C _ ↦ ?_
      by_cases h2 : 2 ≤ #(suppFin C)
      · exact (hpick_card C h2).trans (card_component_sub_le_two_mul hdeg C (suppFin C)
          (hsuppFin C) (hS1.of_hom { toFun := fun x ↦ ⟨x.val.val, x.property⟩, map_rel' := id }))
      · have h0 : #(pickC C) = 0 := by
          dsimp only [pickC]
          rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), Finset.card_empty]
        omega
    · have hchi3 : G.chromaticNumber = (3 : ℕ) := by rw [hk_eq, hk3]
      let bad : Finset G.ConnectedComponent :=
        Finset.univ.filter fun C ↦ ¬ C.toSimpleGraph.Colorable 2
      have hchoose : ∀ C : G.ConnectedComponent, ∃ v : V, v ∈ C.supp := fun C ↦ C.nonempty_supp
      let pick : G.ConnectedComponent → V := fun C ↦ Classical.choose (hchoose C)
      have hpick_mem : ∀ C, pick C ∈ C.supp := fun C ↦ Classical.choose_spec (hchoose C)
      have hpick_inj : Function.Injective pick := fun C₁ C₂ heq ↦
        C₁.eq_of_common_vertex (hpick_mem C₁) (heq ▸ hpick_mem C₂)
      let I : Finset V := bad.image pick
      have hI_card : #I = #bad := Finset.card_image_of_injective bad hpick_inj
      have hI_ind : G.IsIndepSet (I : Set V) := by
        intro u hu v hv huv hadj
        obtain ⟨Cu, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨Cv, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        have hCeq : Cu = Cv :=
          Cu.eq_of_common_vertex (hpick_mem Cu)
            ((Cv.mem_supp_congr_adj hadj.symm).mp (hpick_mem Cv))
        exact huv (congrArg pick hCeq)
      have hI_col : (G.induce (I : Set V)ᶜ).Colorable 2 := by
        refine colorable_induce_compl_of_forall_component_deg hdeg I fun C ↦ ?_
        by_cases hC : C.toSimpleGraph.Colorable 2
        · exact Or.inl hC
        · exact Or.inr ⟨pick C, hpick_mem C,
            Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)⟩
      have hI_lt : (G.induce (I : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
        (chromaticNumber_induce_compl_lt_iff_colorable hchi3 (by decide)).mpr hI_col
      have hle_I : G.indepChromaticVertexStability ≤ #bad :=
        (G.indepChromaticVertexStability_le_card_of_lt hI_ind hI_lt).trans_eq (by rw [hI_card])
      refine hle_I.trans (natCast_le_chromaticVertexStability_iff.mpr fun S hSlt ↦ ?_)
      have hS2 : (G.induce (S : Set V)ᶜ).Colorable 2 :=
        (chromaticNumber_induce_compl_lt_iff_colorable hchi3 (by decide)).mp hSlt
      have hhit : ∀ C ∈ bad, ∃ v ∈ S, v ∈ C.supp := by
        intro C hC
        by_contra! hdisj
        exact (Finset.mem_filter.mp hC).2 (hS2.of_hom
          { toFun := fun v ↦ ⟨v.val, fun hvS ↦ hdisj v.val hvS v.property⟩, map_rel' := id })
      let fHit : bad → S := fun C ↦
        ⟨Classical.choose (hhit C.val C.property), (Classical.choose_spec
            (hhit C.val C.property)).1⟩
      have hfHit_mem : ∀ C : bad, (fHit C).val ∈ C.val.supp :=
        fun C ↦ (Classical.choose_spec (hhit C.val C.property)).2
      have hfHit_inj : Function.Injective fHit := fun C₁ C₂ heq ↦
        Subtype.ext (C₁.val.eq_of_common_vertex (hfHit_mem C₁)
          (congrArg Subtype.val heq ▸ hfHit_mem C₂))
      have hle_card := Fintype.card_le_of_injective fHit hfHit_inj
      simpa [Fintype.card_coe] using hle_card

end MaxDegreeLeTwo

/-! ### 3. The Akbari–Beikmohammadi–Klavžar–Movarraei Theorem ($\chi(G) \ge \Delta(G)$) -/

section Akbari

variable {V : Type*}

/-- Ordered-pair count `2 |E(G[T])|` of edges induced on a finite vertex subset `T`. -/
def finsetEdgeCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : ℕ :=
  ((T.product T).filter fun p ↦ G.Adj p.1 p.2).card

/-- Definitional expansion of `SimpleGraph.finsetEdgeCount`. -/
lemma finsetEdgeCount_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) :
    G.finsetEdgeCount T = ((T.product T).filter fun p ↦ G.Adj p.1 p.2).card := by rfl

/-- `G.finsetEdgeCount T = 0` if and only if `T` is an independent set in `G`. -/
@[simp, grind =]
lemma finsetEdgeCount_eq_zero_iff {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :
    finsetEdgeCount G T = 0 ↔ G.IsIndepSet (T : Set V) := by
  simp only [finsetEdgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_coe, IsIndepSet, Set.Pairwise]
  constructor
  · intro h x hx y hy _ hadj
    exact @h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩) hadj
  · rintro h ⟨x, y⟩ hxy hadj
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact h hx hy (G.ne_of_adj hadj) hadj

/-- Edge-count identity under a single-vertex swap `(T \ {u}) ∪ {x}`. -/
lemma finsetEdgeCount_insert_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype V] {T : Finset V} {u x : V} (huT : u ∈ T) (hxT : x ∉ T) :
    finsetEdgeCount G (insert x (T.erase u)) + 2 * (G.neighborFinset u ∩ T).card =
      finsetEdgeCount G T + 2 * (G.neighborFinset x ∩ (T.erase u)).card := by
  let T₀ := T.erase u
  have huT₀ : u ∉ T₀ := Finset.notMem_erase u T
  have hxT₀ : x ∉ T₀ := fun h ↦ hxT (Finset.mem_of_mem_erase h)
  have hT : insert u T₀ = T := Finset.insert_erase huT
  have hsplit : ∀ (a : V), a ∉ T₀ →
      finsetEdgeCount G (insert a T₀) =
        finsetEdgeCount G T₀ + 2 * (G.neighborFinset a ∩ T₀).card := by
    intro a ha
    let E₀ := (T₀.product T₀).filter fun p ↦ G.Adj p.1 p.2
    let EL := (G.neighborFinset a ∩ T₀).image fun w ↦ (a, w)
    let ER := (G.neighborFinset a ∩ T₀).image fun w ↦ (w, a)
    have hE_eq : ((insert a T₀).product (insert a T₀)).filter (fun p ↦ G.Adj p.1 p.2) =
        E₀ ∪ (EL ∪ ER) := by
      ext ⟨p₁, p₂⟩
      simp only [E₀, EL, ER, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_inter, mem_neighborFinset, Prod.ext_iff]
      constructor
      · rintro ⟨hp, hadj⟩
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        rcases Finset.mem_insert.mp hp1 with hp1a | hp1' <;>
          rcases Finset.mem_insert.mp hp2 with hp2a | hp2'
        · rw [show p₁ = a from hp1a, show p₂ = a from hp2a] at hadj
          exact (G.loopless.irrefl _ hadj).elim
        · exact Or.inr (Or.inl ⟨p₂, ⟨(show p₁ = a from hp1a) ▸ hadj, hp2'⟩,
            (show p₁ = a from hp1a).symm, rfl⟩)
        · exact Or.inr (Or.inr ⟨p₁, ⟨(show p₂ = a from hp2a) ▸ hadj.symm, hp1'⟩,
            rfl, (show p₂ = a from hp2a).symm⟩)
        · exact Or.inl ⟨Finset.mem_product.mpr ⟨hp1', hp2'⟩, hadj⟩
      · rintro (⟨hp, hadj⟩ | ⟨w, ⟨haw, hw⟩, hp1, hp2⟩ | ⟨w, ⟨haw, hw⟩, hp1, hp2⟩)
        · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hp1,
            Finset.mem_insert_of_mem hp2⟩, hadj⟩
        · have h1 : p₁ = a := hp1.symm
          have h2 : p₂ = w := hp2.symm
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (Or.inl h1),
            Finset.mem_insert_of_mem (h2 ▸ hw)⟩, h1 ▸ h2 ▸ haw⟩
        · have h1 : p₁ = w := hp1.symm
          have h2 : p₂ = a := hp2.symm
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (h1 ▸ hw),
            Finset.mem_insert.mpr (Or.inl h2)⟩, h1 ▸ h2 ▸ haw.symm⟩
    have hdisj1 : Disjoint E₀ (EL ∪ ER) := by
      rw [Finset.disjoint_left]
      intro ⟨p₁, p₂⟩ hp0 hpLR
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp0).1
      rcases Finset.mem_union.mp hpLR with hpL | hpR
      · obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hpL
        have hfst : a = p₁ := congrArg Prod.fst heq
        exact ha (hfst ▸ hp1)
      · obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hpR
        have hsnd : a = p₂ := congrArg Prod.snd heq
        exact ha (hsnd ▸ hp2)
    have hdisj2 : Disjoint EL ER := by
      rw [Finset.disjoint_left]
      intro ⟨p₁, p₂⟩ hpL hpR
      obtain ⟨_, _, heq₁⟩ := Finset.mem_image.mp hpL
      obtain ⟨w₂, hw₂, heq₂⟩ := Finset.mem_image.mp hpR
      have h1 : a = p₁ := congrArg Prod.fst heq₁
      have h2 : w₂ = p₁ := congrArg Prod.fst heq₂
      exact ha ((h1.trans h2.symm) ▸ (Finset.mem_inter.mp hw₂).2)
    have hcardL : EL.card = (G.neighborFinset a ∩ T₀).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
    have hcardR : ER.card = (G.neighborFinset a ∩ T₀).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
    dsimp only [finsetEdgeCount]
    rw [hE_eq, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hcardL, hcardR]
    dsimp only [E₀]
    omega
  have hL := hsplit x hxT₀
  have hR := hsplit u huT₀
  have hL' : finsetEdgeCount G (insert x (T.erase u)) =
      finsetEdgeCount G T₀ + 2 * (G.neighborFinset x ∩ (T.erase u)).card := hL
  have hR' : finsetEdgeCount G T =
      finsetEdgeCount G T₀ + 2 * (G.neighborFinset u ∩ T₀).card := hT ▸ hR
  have hinter : G.neighborFinset u ∩ T₀ = G.neighborFinset u ∩ T := by
    ext w
    simp only [T₀, Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
    exact ⟨fun ⟨hadj, _, hw⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨hadj, hadj.ne', hw⟩⟩
  rw [hinter] at hR'
  omega

/-- Every vertex of an optimal chromatic deletion set `T` at `χ(G) = Δ ≥ 3` has at most one
neighbor inside `T`. -/
lemma neighborFinset_inter_card_le_one_of_opt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ r : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hchi : G.chromaticNumber = (Δ : ℕ)) (hΔ : 3 ≤ Δ)
    (hr : G.chromaticVertexStability = r) {T : Finset V} (hT_card : T.card = r)
    (hT_col : (G.induce (T : Set V)ᶜ).Colorable (Δ - 1)) {u : V} (huT : u ∈ T) :
    (G.neighborFinset u ∩ T).card ≤ 1 := by
  classical
  by_contra! hge2
  have hpart : (G.neighborFinset u ∩ T).card + (G.neighborFinset u \ T).card = G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_inter_add_card_sdiff (G.neighborFinset u) T
  have hdeg_u : G.degree u ≤ Δ := (G.degree_le_maxDegree u).trans hdeg
  have hcompl_lt : (G.neighborFinset u \ T).card < Δ - 1 := by omega
  obtain ⟨c⟩ := hT_col
  let used : Finset (Fin (Δ - 1)) :=
    (G.neighborFinset u \ T).attach.image fun w ↦
      c ⟨w.val, Finset.mem_coe.mpr.mt fun hwT ↦ (Finset.mem_sdiff.mp w.property).2 hwT⟩
  have hused_lt : used.card < (Finset.univ : Finset (Fin (Δ - 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (by simpa [Finset.card_attach] using hcompl_lt)
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  let c' : (G.induce ((T.erase u : Finset V) : Set V)ᶜ).Coloring (Fin (Δ - 1)) :=
    Coloring.mk (fun v ↦ if hv : v.val = u then c₀ else
      c ⟨v.val, fun hvT ↦ v.property (Finset.mem_erase.mpr ⟨hv, hvT⟩)⟩) <| by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      by_cases hau : a = u <;> by_cases hbu : b = u
      · exact (hab'.ne (hau.trans hbu.symm)).elim
      · simp only [hau, hbu, ↓reduceDIte]
        intro heq; apply hc₀
        exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G u b).mpr (hau ▸ hab'),
            fun hbT ↦ hb (Finset.mem_erase.mpr ⟨hbu, hbT⟩)⟩⟩, Finset.mem_attach _ _, heq.symm⟩
      · simp only [hau, hbu, ↓reduceDIte]
        intro heq; apply hc₀
        exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G u a).mpr (hbu ▸ hab'.symm),
            fun haT ↦ ha (Finset.mem_erase.mpr ⟨hau, haT⟩)⟩⟩, Finset.mem_attach _ _, heq⟩
      · simp only [hau, hbu, ↓reduceDIte]
        exact c.valid hab'
  have hlt_chi : (G.induce ((T.erase u : Finset V) : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
    (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr ⟨c'⟩
  have hle_r : (r : ℕ∞) ≤ (T.erase u).card := hr ▸ G.chromaticVertexStability_le_card_of_lt hlt_chi
  have hcard_erase : (T.erase u).card = r - 1 := by rw [Finset.card_erase_of_mem huT, hT_card]
  have hle_nat : r ≤ r - 1 := hcard_erase ▸ Nat.cast_le.mp hle_r
  have hr_pos : 1 ≤ r := by
    have := hr ▸ G.one_le_chromaticVertexStability
    exact_mod_cast this
  omega

/-- Critical-block witness around an edge `u ~ v` of an edge-minimal optimal chromatic deletion
set `T` in the `χ(G) = Δ ≥ 3` regime (`lem:sg_vs_akbari_block`). -/
structure AkbariBlock {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (T : Finset V) (u v : V) where
  /-- Underlying vertex subset of the critical connected component in `G - (T \ {u})`. -/
  B : Finset V
  u_mem : u ∈ B
  disj : ∀ x ∈ B, x ∉ T.erase u
  comp_conn : (G.induce (B : Set V)).Connected
  boundary : ∀ x ∈ B, ∀ y ∉ T.erase u, G.Adj x y → y ∈ B
  erase_col : ∀ x ∈ B, (G.induce ((B.erase x : Finset V) : Set V)).Colorable (Δ - 1)
  not_col : ¬ (G.induce (B : Set V)).Colorable (Δ - 1)
  reg : ∀ x : (B : Set V), (G.induce (B : Set V)).degree x = Δ - 1
  /-- Unique external neighbor in `T \ {u}` of each vertex in `B`. -/
  extNbr : B → V
  extNbr_mem_erase : ∀ x (hx : x ∈ B), extNbr ⟨x, hx⟩ ∈ T.erase u
  extNbr_adj : ∀ x (hx : x ∈ B), G.Adj x (extNbr ⟨x, hx⟩)
  extNbr_unique : ∀ x (hx : x ∈ B) y, G.Adj x y → y ∉ B → y = extNbr ⟨x, hx⟩
  extNbr_u : extNbr ⟨u, u_mem⟩ = v
  exists_diff_partner : ∃ x : B, x.val ≠ u ∧ extNbr x ≠ v
  card_ge : Δ ≤ B.card
  erase_conn : ∀ x ∈ B, (G.induce ((B.erase x : Finset V) : Set V)).Connected

private lemma connected_induce_erase_of_degree_two_regular [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hreg : ∀ x : V, H.degree x = 2) (x : V) :
    (H.induce ((Finset.univ.erase x : Finset V) : Set V)).Connected := by
  classical
  by_contra hnc_x
  set Hx := H.induce ((Finset.univ.erase x : Finset V) : Set V)
  have hx_ne : ∀ y : V, y ≠ x → y ∈ (Finset.univ.erase x : Set V) :=
    fun y hy ↦ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ x := by
    by_contra! hsub
    have : H.degree x = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact ((mem_neighborFinset H x y).mp hy).ne (hsub y).symm
    have := hreg x; omega
  set D₀ : Hx.ConnectedComponent := Hx.connectedComponentMk ⟨w₀, hx_ne w₀ hw₀⟩
  obtain ⟨w₁, hw₁_ne, hw₁_not⟩ : ∃ w₁ : V, ∃ hw₁ : w₁ ≠ x,
      (⟨w₁, hx_ne w₁ hw₁⟩ : (Finset.univ.erase x : Set V)) ∉ D₀.supp := by
    by_contra! hall
    apply hnc_x
    have : Nonempty ((Finset.univ.erase x : Set V) : Set V) := ⟨⟨w₀, hx_ne w₀ hw₀⟩⟩
    refine Connected.mk fun a b ↦ ?_
    exact ConnectedComponent.eq.mp
      ((hall a.val (Finset.mem_erase.mp a.property).1).trans (hall b.val
          (Finset.mem_erase.mp b.property).1).symm)
  let compFin : Hx.ConnectedComponent → Finset V := fun D ↦
    Finset.univ.filter fun y ↦ ∃ hy : y ∈ (Finset.univ.erase x : Set V), (⟨y, hy⟩ : _) ∈ D.supp
  let D₁ : Hx.ConnectedComponent := Hx.connectedComponentMk ⟨w₁, hx_ne w₁ hw₁_ne⟩
  have hD01 : D₀ ≠ D₁ := fun heq ↦ hw₁_not (heq ▸ ConnectedComponent.connectedComponentMk_mem)
  have hdisj : Disjoint (H.neighborFinset x ∩ compFin D₀) (H.neighborFinset x ∩ compFin D₁) := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    obtain ⟨_, hmem0⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy0).2).2
    obtain ⟨_, hmem1⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).2).2
    exact hD01 (ConnectedComponent.eq_of_common_vertex hmem0 hmem1)
  have hle2 : (H.neighborFinset x ∩ compFin D₀).card +
      (H.neighborFinset x ∩ compFin D₁).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (H.neighborFinset x ∩ compFin D₀) ∪ (H.neighborFinset x ∩ compFin D₁) ⊆
        H.neighborFinset x := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    exact (Finset.card_le_card hsub).trans (by rw [card_neighborFinset_eq_degree, hreg x])
  have hzero_or : ∀ D : Hx.ConnectedComponent,
      (H.neighborFinset x ∩ compFin D).Nonempty := by
    intro D
    obtain ⟨⟨d, hd⟩, hdD⟩ := D.nonempty_supp
    obtain ⟨p⟩ := hconn d x
    let SD : Set V :=
      {u : V | ∃ hu : u ∈ (Finset.univ.erase x : Set V), (⟨u, hu⟩ : _) ∈ D.supp}
    have hx_not_SD : x ∉ SD := fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp h).1 rfl
    obtain ⟨a, ⟨ha_er, haD⟩, b, hb_not, hab⟩ :=
      exists_adj_mem_notMem_of_walk p (show d ∈ SD from ⟨hd, hdD⟩) hx_not_SD
    have hbx : b = x := by
      by_contra hne
      exact hb_not ⟨hx_ne b hne,
        (D.mem_supp_congr_adj (show Hx.Adj ⟨a, ha_er⟩ ⟨b, hx_ne b hne⟩ from hab)).mp haD⟩
    subst hbx
    exact ⟨a, Finset.mem_inter.mpr ⟨(mem_neighborFinset H b a).mpr hab.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_er, haD⟩⟩⟩
  have h1_0 : (H.neighborFinset x ∩ compFin D₀).card = 1 := by
    have hpos0 := Finset.card_pos.mpr (hzero_or D₀)
    have hpos1 := Finset.card_pos.mpr (hzero_or D₁)
    omega
  let G₀ := H.induce (compFin D₀ : Set V)
  have hdeg_sum : ∀ y : (compFin D₀ : Set V),
      G₀.degree y + (if y.val ∈ H.neighborFinset x then 1 else 0) = 2 := by
    intro ⟨y, hy⟩
    obtain ⟨hy_er, hyD₀⟩ := (Finset.mem_filter.mp hy).2
    let incY : Finset V := (G₀.neighborFinset ⟨y, hy⟩).image Subtype.val
    have hincY_card : incY.card = G₀.degree ⟨y, hy⟩ := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_image_of_injective _ Subtype.val_injective
    by_cases hadj_x : y ∈ H.neighborFinset x
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hadj_x).elim)]
      have hx_not : x ∉ incY := fun h ↦ by
        obtain ⟨z, _, hzx⟩ := Finset.mem_image.mp h
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp z.property).2.1).1 hzx
      have heq_nbr : insert x incY = H.neighborFinset y := by
        ext z
        simp only [incY, Finset.mem_insert, Finset.mem_image, Finset.mem_coe, Subtype.exists,
          mem_neighborFinset]
        constructor
        · rintro (rfl | ⟨w, _, hw_adj, rfl⟩)
          · exact ((mem_neighborFinset H _ _).mp hadj_x).symm
          · exact hw_adj
        · intro hyz
          by_cases hzx : z = x
          · exact Or.inl hzx
          · have hz_er : z ∈ Finset.univ.erase x := hx_ne z hzx
            have hz_D₀ : (⟨z, hz_er⟩ : (Finset.univ.erase x : Set V)) ∈ D₀.supp :=
              (D₀.mem_supp_congr_adj (show Hx.Adj ⟨y, hy_er⟩ ⟨z, hz_er⟩ from hyz)).mp hyD₀
            exact Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_er, hz_D₀⟩, hyz, rfl⟩
      have hcard := congrArg Finset.card heq_nbr
      rw [Finset.card_insert_of_notMem hx_not, hincY_card, card_neighborFinset_eq_degree,
        hreg y] at hcard
      exact hcard
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hadj_x h).elim)]
      have heq_nbr : incY = H.neighborFinset y := by
        ext z
        simp only [incY, Finset.mem_image, Finset.mem_coe, Subtype.exists, mem_neighborFinset]
        constructor
        · rintro ⟨w, _, hw_adj, rfl⟩; exact hw_adj
        · intro hyz
          have hzx : z ≠ x := fun heq ↦ hadj_x ((mem_neighborFinset H x y).mpr (heq ▸ hyz.symm))
          have hz_er : z ∈ Finset.univ.erase x := hx_ne z hzx
          have hz_D₀ : (⟨z, hz_er⟩ : (Finset.univ.erase x : Set V)) ∈ D₀.supp :=
            (D₀.mem_supp_congr_adj (show Hx.Adj ⟨y, hy_er⟩ ⟨z, hz_er⟩ from hyz)).mp hyD₀
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_er, hz_D₀⟩, hyz, rfl⟩
      have hcard := congrArg Finset.card heq_nbr
      rw [hincY_card, card_neighborFinset_eq_degree, hreg y] at hcard
      exact hcard
  have hsum_all := Finset.sum_congr (rfl : (Finset.univ : Finset (compFin D₀ : Set V)) = _)
    fun y _ ↦ hdeg_sum y
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    G₀.sum_degrees_eq_twice_card_edges] at hsum_all
  have hsum_ind :
      ∑ y : (compFin D₀ : Set V), (if y.val ∈ H.neighborFinset x then 1 else 0) =
        (H.neighborFinset x ∩ compFin D₀).card := by
    have heq_card : (Finset.univ.filter fun y : (compFin D₀ : Set V) ↦
        y.val ∈ H.neighborFinset x).card = (H.neighborFinset x ∩ compFin D₀).card := by
      refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_inter.mpr ⟨hy, Finset.mem_coe.mp y.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        exact ⟨⟨z, hz2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩, rfl⟩)
    rw [← heq_card, Finset.card_filter]
  rw [hsum_ind, h1_0] at hsum_all
  omega

private lemma connected_induce_erase_of_clique [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hcard : Fintype.card V = Δ) (hcl : H.IsClique (Finset.univ : Finset V)) (x : V) :
    (H.induce ((Finset.univ.erase x : Finset V) : Set V)).Connected := by
  have h1lt : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ, hcard]; omega
  obtain ⟨y, _, hyx⟩ := Finset.exists_mem_ne h1lt x
  have hne : Nonempty ((Finset.univ.erase x : Finset V) : Set V) :=
    ⟨⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩⟩⟩
  refine Connected.mk fun a b ↦ ?_
  by_cases hab : a = b
  · rw [hab]
  · exact Adj.reachable (hcl (Finset.mem_univ a.val) (Finset.mem_univ b.val)
      (fun h ↦ hab (Subtype.ext h)))

/-- Construct the critical block `C(T, u)` around an edge `u ~ v` in an edge-minimal optimal
deletion set `T` (`lem:sg_vs_akbari_block`). -/
noncomputable def akbariBlockOfMinimal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ r : ℕ} (hdeg : G.maxDegree ≤ Δ) (hchi : G.chromaticNumber = (Δ : ℕ))
    (hΔ : 3 ≤ Δ) (hr : G.chromaticVertexStability = r)
    {T : Finset V} (hT_card : T.card = r)
    (hT_col : (G.induce (T : Set V)ᶜ).Colorable (Δ - 1))
    (hT_min : ∀ T' : Finset V, T'.card = r → (G.induce (T' : Set V)ᶜ).Colorable (Δ - 1) →
      finsetEdgeCount G T ≤ finsetEdgeCount G T')
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : G.Adj u v) :
    AkbariBlock G Δ T u v := by
  classical
  set T₀ := T.erase u
  have huT₀ : u ∉ T₀ := Finset.notMem_erase u T
  have hvT₀ : v ∈ T₀ := Finset.mem_erase.mpr ⟨huv.ne', hvT⟩
  set H := G.induce (T₀ : Set V)ᶜ
  set C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨u, huT₀⟩
  let B : Finset V :=
    Finset.univ.filter fun x ↦ ∃ hx : x ∉ T₀, (⟨x, hx⟩ : ↑(T₀ : Set V)ᶜ) ∈ C₀.supp
  have hB_mem : ∀ x, x ∈ B ↔ ∃ hx : x ∉ T₀, (⟨x, hx⟩ : ↑(T₀ : Set V)ᶜ) ∈ C₀.supp :=
    fun x ↦ by simp [B]
  have huB : u ∈ B := (hB_mem u).mpr ⟨huT₀, ConnectedComponent.connectedComponentMk_mem⟩
  have hB_disj : ∀ x ∈ B, x ∉ T₀ := fun x hx ↦ ((hB_mem x).mp hx).1
  have hB_boundary : ∀ x ∈ B, ∀ y ∉ T₀, G.Adj x y → y ∈ B := by
    intro x hx y hy hxy
    obtain ⟨hx₀, hxC⟩ := (hB_mem x).mp hx
    exact (hB_mem y).mpr
      ⟨hy, (C₀.mem_supp_congr_adj (show H.Adj ⟨x, hx₀⟩ ⟨y, hy⟩ from hxy)).mp hxC⟩
  have hB_conn : (G.induce (B : Set V)).Connected := by
    have hne : Nonempty (B : Set V) := ⟨⟨u, huB⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨ha₀, haC⟩ := (hB_mem a).mp ha
    obtain ⟨hb₀, hbC⟩ := (hB_mem b).mp hb
    obtain ⟨p⟩ := C₀.connected_toSimpleGraph ⟨⟨a, ha₀⟩, haC⟩ ⟨⟨b, hb₀⟩, hbC⟩
    let f : C₀.toSimpleGraph →g G.induce (B : Set V) :=
      { toFun := fun z ↦ ⟨z.val.val,
          (hB_mem z.val.val).mpr ⟨z.val.property, z.property⟩⟩, map_rel' := id }
    exact ⟨(p.map f).copy rfl rfl⟩
  have hH_not_col : ¬ H.Colorable (Δ - 1) := by
    intro hcol
    have hlt_chi : H.chromaticNumber < G.chromaticNumber :=
      (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hcol
    have hle_r : (r : ℕ∞) ≤ T₀.card := hr ▸ G.chromaticVertexStability_le_card_of_lt hlt_chi
    have hcard_er : T₀.card = r - 1 := by rw [Finset.card_erase_of_mem huT, hT_card]
    have hle_nat : r ≤ r - 1 := hcard_er ▸ Nat.cast_le.mp hle_r
    have hr_pos : 1 ≤ r := by
      have := hr ▸ G.one_le_chromaticVertexStability
      exact_mod_cast this
    omega
  have hother_col : (G.induce {x : V | x ∉ T₀ ∧ x ∉ B}).Colorable (Δ - 1) := by
    refine colorable_induce_mono (S := {x : V | x ∉ T₀ ∧ x ∉ B}) (T := (T : Set V)ᶜ)
      (fun x ⟨hx₀, hxB⟩ hxT ↦ ?_) hT_col
    by_cases hxu : x = u
    · subst hxu; exact hxB huB
    · exact hx₀ (Finset.mem_erase.mpr ⟨hxu, hxT⟩)
  have hB_not_col : ¬ (G.induce (B : Set V)).Colorable (Δ - 1) := by
    intro hBcol
    apply hH_not_col
    obtain ⟨c₁⟩ := hother_col
    obtain ⟨c₂⟩ := hBcol
    refine ⟨Coloring.mk (fun v ↦ if hv : v.val ∈ B then c₂ ⟨v.val, hv⟩
      else c₁ ⟨v.val, v.property, hv⟩) ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.Adj a b := hab
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · simp only [haB, hbB, ↓reduceDIte]; exact c₂.valid hab'
    · exact (hbB (hB_boundary a haB b hb hab')).elim
    · exact (haB (hB_boundary b hbB a ha hab'.symm)).elim
    · simp only [haB, hbB, ↓reduceDIte]; exact c₁.valid hab'
  have hBu_col : (G.induce ((B.erase u : Finset V) : Set V)).Colorable (Δ - 1) :=
    colorable_induce_mono (S := ((B.erase u : Finset V) : Set V)) (T := (T : Set V)ᶜ)
      (fun x hx hxT ↦ by
        obtain ⟨hxu, hxB⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
        exact hB_disj x hxB (Finset.mem_erase.mpr ⟨hxu, hxT⟩)) hT_col
  let R : Set V :=
    {x : V | x ∈ B ∧ (G.induce ((B.erase x : Finset V) : Set V)).Colorable (Δ - 1)}
  have hR_swap : ∀ x ∈ R,
      (insert x T₀).card = r ∧
      (G.induce ((insert x T₀ : Finset V) : Set V)ᶜ).Colorable (Δ - 1) := by
    intro x ⟨hxB, hxcol⟩
    have hxT₀ : x ∉ T₀ := hB_disj x hxB
    refine ⟨by
      rw [Finset.card_insert_of_notMem hxT₀, Finset.card_erase_of_mem huT, hT_card]
      have hr_pos : 1 ≤ r := by
        have := hr ▸ G.one_le_chromaticVertexStability
        exact_mod_cast this
      omega, ?_⟩
    obtain ⟨c₁⟩ := hother_col
    obtain ⟨c₂⟩ := hxcol
    refine ⟨Coloring.mk (fun v ↦ if hv : v.val ∈ B then
      c₂ ⟨v.val, Finset.mem_erase.mpr ⟨fun heq ↦ v.property (Finset.mem_coe.mpr
        (by rw [heq]; exact Finset.mem_insert_self x T₀)), hv⟩⟩
      else c₁ ⟨v.val, fun hvT₀ ↦ v.property (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem hvT₀)), hv⟩) ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.Adj a b := hab
    have haT₀ : a ∉ T₀ := fun h ↦ ha (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
    have hbT₀ : b ∉ T₀ := fun h ↦ hb (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · simp only [haB, hbB, ↓reduceDIte]; exact c₂.valid hab'
    · exact (hbB (hB_boundary a haB b hbT₀ hab')).elim
    · exact (haB (hB_boundary b hbB a haT₀ hab'.symm)).elim
    · simp only [haB, hbB, ↓reduceDIte]; exact c₁.valid hab'
  have hR_ext_pos : ∀ x ∈ R, 1 ≤ (G.neighborFinset x ∩ T₀).card := by
    intro x hxR
    by_cases hxu : x = u
    · subst hxu
      exact Finset.card_pos.mpr
        ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x v).mpr huv, hvT₀⟩⟩
    · have hxT : x ∉ T := fun hx ↦ hB_disj x hxR.1 (Finset.mem_erase.mpr ⟨hxu, hx⟩)
      obtain ⟨hcard', hcol'⟩ := hR_swap x hxR
      have hle_edge := hT_min (insert x T₀) hcard' hcol'
      have heq_edge := finsetEdgeCount_insert_erase G huT hxT
      have heq_edge' : finsetEdgeCount G (insert x T₀) + 2 * (G.neighborFinset u ∩ T).card =
          finsetEdgeCount G T + 2 * (G.neighborFinset x ∩ T₀).card := heq_edge
      have hu_inter : 1 ≤ (G.neighborFinset u ∩ T).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr huv, hvT⟩⟩
      omega
  have hR_deg : ∀ x (hxR : x ∈ R),
      (G.induce (B : Set V)).degree ⟨x, hxR.1⟩ = Δ - 1 := by
    intro x hxR
    have hx_ext := hR_ext_pos x hxR
    have hdisj_nbr : Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ T₀) := by
      rw [Finset.disjoint_left]
      intro y hyB hyT₀
      exact hB_disj y (Finset.mem_inter.mp hyB).2 (Finset.mem_inter.mp hyT₀).2
    have hsub_nbr : (G.neighborFinset x ∩ B) ∪ (G.neighborFinset x ∩ T₀) ⊆ G.neighborFinset x :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcard_le : (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ T₀).card ≤ Δ := by
      rw [← Finset.card_union_of_disjoint hdisj_nbr]
      exact (Finset.card_le_card hsub_nbr).trans
        (by rw [card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree x).trans hdeg)
    have hB_deg_eq : (G.induce (B : Set V)).degree ⟨x, hxR.1⟩ = (G.neighborFinset x ∩ B).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x w.val).mpr ((mem_neighborFinset (G.induce (B : Set V)) _ w).mp hw),
          w.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
      obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
      exact ⟨⟨w, hwB⟩, (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr
        ((mem_neighborFinset G x w).mp hwN), rfl⟩
    have hdeg_le : (G.induce (B : Set V)).degree ⟨x, hxR.1⟩ ≤ Δ - 1 := by omega
    by_contra hne
    have hlt : (G.induce (B : Set V)).degree ⟨x, hxR.1⟩ < Δ - 1 := lt_of_le_of_ne hdeg_le hne
    obtain ⟨c⟩ := hxR.2
    let used : Finset (Fin (Δ - 1)) :=
      ((G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩).attach.image fun w ↦
        c ⟨w.val.val, Finset.mem_erase.mpr ⟨fun heq ↦
          ((mem_neighborFinset (G.induce (B : Set V)) _ _).mp w.property).ne'
            (Subtype.ext heq), w.val.property⟩⟩
    have hused_lt : used.card < (Finset.univ : Finset (Fin (Δ - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc used.card ≤ ((G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩).attach.card :=
            Finset.card_image_le
        _ = (G.induce (B : Set V)).degree ⟨x, hxR.1⟩ := by
            rw [Finset.card_attach, card_neighborFinset_eq_degree]
        _ < Δ - 1 := hlt
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    apply hB_not_col
    refine ⟨Coloring.mk (fun v ↦ if hv : v.val = x then c₀ else
      c ⟨v.val, Finset.mem_erase.mpr ⟨hv, v.property⟩⟩) ?_⟩
    intro ⟨a, haB⟩ ⟨b, hbB⟩ hab
    have hab' : G.Adj a b := hab
    by_cases hax : a = x <;> by_cases hbx : b = x
    · exact (hab'.ne (hax.trans hbx.symm)).elim
    · simp only [hax, hbx, ↓reduceDIte]
      intro heq
      apply hc₀
      have hwb : (⟨b, hbB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hax ▸ hab')
      exact Finset.mem_image.mpr ⟨⟨⟨b, hbB⟩, hwb⟩, Finset.mem_attach _ _, heq.symm⟩
    · simp only [hax, hbx, ↓reduceDIte]
      intro heq
      apply hc₀
      have hwa : (⟨a, haB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hbx ▸ hab'.symm)
      exact Finset.mem_image.mpr ⟨⟨⟨a, haB⟩, hwa⟩, Finset.mem_attach _ _, heq⟩
    · simp only [hax, hbx, ↓reduceDIte]
      exact c.valid hab'
  have hR_adj : ∀ x ∈ R, ∀ y ∈ B, G.Adj x y → y ∈ R := by
    intro x hxR y hyB hxy
    refine ⟨hyB, ?_⟩
    obtain ⟨c⟩ := hxR.2
    have hdeg_x := hR_deg x hxR
    let used : Finset (Fin (Δ - 1)) :=
      ((G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩).attach.image fun w ↦
        c ⟨w.val.val, Finset.mem_erase.mpr ⟨fun h ↦
          ((mem_neighborFinset (G.induce (B : Set V)) _ _).mp w.property).ne' (Subtype.ext h),
          w.val.property⟩⟩
    have hused_eq : used = Finset.univ := by
      by_contra hne_u
      have hss : used ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_u⟩
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hss)
      apply hB_not_col
      refine ⟨Coloring.mk (fun v ↦ if hv : v.val = x then c₀ else
        c ⟨v.val, Finset.mem_erase.mpr ⟨hv, v.property⟩⟩) ?_⟩
      intro ⟨a, haB⟩ ⟨b, hbB⟩ hab
      have hab' : G.Adj a b := hab
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact (hab'.ne (hax.trans hbx.symm)).elim
      · simp only [hax, hbx, ↓reduceDIte]
        intro heq
        apply hc₀
        have hwb : (⟨b, hbB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
          (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hax ▸ hab')
        exact Finset.mem_image.mpr ⟨⟨⟨b, hbB⟩, hwb⟩, Finset.mem_attach _ _, heq.symm⟩
      · simp only [hax, hbx, ↓reduceDIte]
        intro heq
        apply hc₀
        have hwa : (⟨a, haB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
          (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hbx ▸ hab'.symm)
        exact Finset.mem_image.mpr ⟨⟨⟨a, haB⟩, hwa⟩, Finset.mem_attach _ _, heq⟩
      · simp only [hax, hbx, ↓reduceDIte]
        exact c.valid hab'
    let usedFn : ↑((G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩) → Fin (Δ - 1) :=
      fun w ↦ c ⟨w.val.val, Finset.mem_erase.mpr ⟨fun h ↦
        ((mem_neighborFinset (G.induce (B : Set V)) _ _).mp w.property).ne' (Subtype.ext h),
        w.val.property⟩⟩
    have hinj : Function.Injective usedFn := by
      have hcard_eq : Fintype.card ↑((G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩) =
          Fintype.card (Fin (Δ - 1)) := by
        rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdeg_x, Fintype.card_fin]
      refine ((Fintype.bijective_iff_surjective_and_card usedFn).mpr ⟨?_, hcard_eq⟩).1
      intro col
      have hmem : col ∈ used := by rw [hused_eq]; exact Finset.mem_univ col
      rcases Finset.mem_image.mp hmem with ⟨w, _, hwcol⟩
      exact ⟨w, hwcol⟩
    let cy := c ⟨y, Finset.mem_erase.mpr ⟨hxy.ne', hyB⟩⟩
    refine ⟨Coloring.mk (fun v ↦ if hv : v.val = x then cy else
      c ⟨v.val, Finset.mem_erase.mpr ⟨hv, (Finset.mem_erase.mp v.property).2⟩⟩) ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.Adj a b := hab
    have hay : a ≠ y := (Finset.mem_erase.mp ha).1
    have hby : b ≠ y := (Finset.mem_erase.mp hb).1
    have haB : a ∈ B := Finset.mem_of_mem_erase ha
    have hbB : b ∈ B := Finset.mem_of_mem_erase hb
    by_cases hax : a = x <;> by_cases hbx : b = x
    · exact (hab'.ne (hax.trans hbx.symm)).elim
    · simp only [hax, hbx, ↓reduceDIte]
      intro heq
      have hwb : (⟨b, hbB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hax ▸ hab')
      have hwy : (⟨y, hyB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr hxy
      have := hinj (a₁ := ⟨⟨b, hbB⟩, hwb⟩) (a₂ := ⟨⟨y, hyB⟩, hwy⟩) heq.symm
      exact hby (congrArg (fun z ↦ z.val.val) this)
    · simp only [hax, hbx, ↓reduceDIte]
      intro heq
      have hwa : (⟨a, haB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr (hbx ▸ hab'.symm)
      have hwy : (⟨y, hyB⟩ : (B : Set V)) ∈ (G.induce (B : Set V)).neighborFinset ⟨x, hxR.1⟩ :=
        (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr hxy
      have := hinj (a₁ := ⟨⟨a, haB⟩, hwa⟩) (a₂ := ⟨⟨y, hyB⟩, hwy⟩) heq
      exact hay (congrArg (fun z ↦ z.val.val) this)
    · simp only [hax, hbx, ↓reduceDIte]
      exact c.valid hab'
  have hB_sub_R : ∀ x ∈ B, x ∈ R := by
    intro x hxB
    obtain ⟨p⟩ := hB_conn ⟨u, huB⟩ ⟨x, hxB⟩
    have hwalk : ∀ {a b : (B : Set V)}, (G.induce (B : Set V)).Walk a b → a.val ∈ R →
        b.val ∈ R := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ a₂ _ ha₁₂ _ ih =>
        intro ha₁R
        exact ih (hR_adj a₁.val ha₁R a₂.val a₂.property ha₁₂)
    exact hwalk p ⟨huB, hBu_col⟩
  have hreg_all : ∀ x : (B : Set V), (G.induce (B : Set V)).degree x = Δ - 1 :=
    fun ⟨x, hxB⟩ ↦ hR_deg x (hB_sub_R x hxB)
  have hB_erase_col : ∀ x ∈ B, (G.induce ((B.erase x : Finset V) : Set V)).Colorable (Δ - 1) :=
    fun x hxB ↦ (hB_sub_R x hxB).2
  have hex_uniq_ext : ∀ x (hxB : x ∈ B), G.degree x = Δ ∧
      ∃! y : V, y ∈ T₀ ∧ G.Adj x y := by
    intro x hxB
    have hxR := hB_sub_R x hxB
    have hx_ext := hR_ext_pos x hxR
    have hdisj_nbr : Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ T₀) := by
      rw [Finset.disjoint_left]
      intro y hyB hyT₀
      exact hB_disj y (Finset.mem_inter.mp hyB).2 (Finset.mem_inter.mp hyT₀).2
    have hsub_nbr : (G.neighborFinset x ∩ B) ∪ (G.neighborFinset x ∩ T₀) ⊆ G.neighborFinset x :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hB_deg_eq : (G.neighborFinset x ∩ B).card = Δ - 1 := by
      have hB_deg := hR_deg x hxR
      rw [← card_neighborFinset_eq_degree] at hB_deg
      rw [← hB_deg]
      symm
      refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x w.val).mpr ((mem_neighborFinset (G.induce (B : Set V)) _ w).mp hw),
          w.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
      obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
      exact ⟨⟨w, hwB⟩, (mem_neighborFinset (G.induce (B : Set V)) _ _).mpr
        ((mem_neighborFinset G x w).mp hwN), rfl⟩
    have hcard_le : (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ T₀).card ≤
        G.degree x := by
      rw [← Finset.card_union_of_disjoint hdisj_nbr, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub_nbr
    have hdeg_le : G.degree x ≤ Δ := (G.degree_le_maxDegree x).trans hdeg
    have hdeg_eq : G.degree x = Δ := by omega
    have hT₀_eq_one : (G.neighborFinset x ∩ T₀).card = 1 := by omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hT₀_eq_one
    refine ⟨hdeg_eq, y, ?_, fun z hz ↦ ?_⟩
    · have hy' : y ∈ G.neighborFinset x ∩ T₀ := hy ▸ Finset.mem_singleton_self y
      exact ⟨(Finset.mem_inter.mp hy').2, (mem_neighborFinset G x y).mp (Finset.mem_inter.mp hy').1⟩
    · have hz' : z ∈ G.neighborFinset x ∩ T₀ :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hz.2, hz.1⟩
      rw [hy, Finset.mem_singleton] at hz'
      exact hz'
  let extNbr : B → V := fun x ↦ Classical.choose (hex_uniq_ext x.val x.property).2
  have hext_spec : ∀ (x : B), (extNbr x ∈ T₀ ∧ G.Adj x.val (extNbr x)) ∧
      ∀ z, z ∈ T₀ ∧ G.Adj x.val z → z = extNbr x :=
    fun x ↦ Classical.choose_spec (hex_uniq_ext x.val x.property).2
  have hext_uniq_out : ∀ x (hxB : x ∈ B) y, G.Adj x y → y ∉ B → y = extNbr ⟨x, hxB⟩ := by
    intro x hxB y hxy hyB
    have hyT₀ : y ∈ T₀ := by
      by_contra hyT₀'
      exact hyB (hB_boundary x hxB y hyT₀' hxy)
    exact (hext_spec ⟨x, hxB⟩).2 y ⟨hyT₀, hxy⟩
  have hext_u : extNbr ⟨u, huB⟩ = v := ((hext_spec ⟨u, huB⟩).2 v ⟨hvT₀, huv⟩).symm
  have hB_card_ge : Δ ≤ B.card := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (B : Set V), True := ⟨⟨u, huB⟩, trivial⟩
    have hlt := (G.induce (B : Set V)).degree_lt_card_verts x₀
    have hcard_eq : Fintype.card (B : Set V) = B.card := Fintype.card_coe B
    rw [hreg_all x₀, hcard_eq] at hlt
    omega
  have hex_diff : ∃ x : B, x.val ≠ u ∧ extNbr x ≠ v := by
    by_contra! hall
    have hall' : ∀ x ∈ B, G.Adj v x := fun x hxB ↦ by
      by_cases hxu : x = u
      · subst hxu; exact huv.symm
      · exact hall ⟨x, hxB⟩ hxu ▸ (hext_spec ⟨x, hxB⟩).1.2.symm
    have hB_sub_v : B ⊆ G.neighborFinset v := fun x hxB ↦
      (mem_neighborFinset G v x).mpr (hall' x hxB)
    have hB_le_Δ : B.card ≤ Δ := by
      calc B.card ≤ (G.neighborFinset v).card := Finset.card_le_card hB_sub_v
        _ = G.degree v := card_neighborFinset_eq_degree G v
        _ ≤ Δ := (G.degree_le_maxDegree v).trans hdeg
    have hB_eq_Δ : B.card = Δ := le_antisymm hB_le_Δ hB_card_ge
    have hvB : v ∉ B := fun hvB' ↦ hB_disj v hvB' hvT₀
    have hcl : G.IsClique ((insert v B : Finset V) : Set V) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haB <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbB
      · exact (hab rfl).elim
      · exact hall' b hbB
      · exact (hall' a haB).symm
      · have hdeg_a := hreg_all ⟨a, haB⟩
        have hsub_a : ((G.induce (B : Set V)).neighborFinset ⟨a, haB⟩).image Subtype.val ⊆
            B.erase a := fun z hz ↦ by
          obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ ((mem_neighborFinset (G.induce (B : Set V)) _ _).mp hz').ne'
              (Subtype.ext h), z'.property⟩
        have hcard_er : (B.erase a).card = Δ - 1 := by rw [Finset.card_erase_of_mem haB, hB_eq_Δ]
        have heq_a : ((G.induce (B : Set V)).neighborFinset ⟨a, haB⟩).image Subtype.val =
            B.erase a :=
          Finset.eq_of_subset_of_card_le hsub_a (by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              card_neighborFinset_eq_degree, hdeg_a, hcard_er])
        have hb_img : b ∈ ((G.induce (B : Set V)).neighborFinset ⟨a, haB⟩).image Subtype.val := by
          rw [heq_a]; exact Finset.mem_erase.mpr ⟨hab.symm, hbB⟩
        obtain ⟨b', hb', hbeq⟩ := Finset.mem_image.mp hb_img
        exact hbeq ▸ ((mem_neighborFinset (G.induce (B : Set V)) _ _).mp hb')
    have hle_chi : (Δ + 1 : ℕ∞) ≤ G.chromaticNumber := by
      have hcard_ins : (insert v B).card = Δ + 1 := by
        rw [Finset.card_insert_of_notMem hvB, hB_eq_Δ]
      simpa [hcard_ins] using hcl.card_le_chromaticNumber
    rw [hchi] at hle_chi
    have hnat : Δ + 1 ≤ Δ := Nat.cast_le.mp hle_chi
    omega
  have hB_erase_conn : ∀ x ∈ B, (G.induce ((B.erase x : Finset V) : Set V)).Connected := by
    intro x hxB
    have hiso : (G.induce (B : Set V)).induce ((Finset.univ.erase (⟨x, hxB⟩ : (B : Set V)) :
        Finset (B : Set V)) : Set (B : Set V)) ≃g G.induce ((B.erase x : Finset V) : Set V) :=
      { toFun := fun z ↦ ⟨z.val.val, Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp z.property).1 (Subtype.ext heq), z.val.property⟩⟩
        invFun := fun z ↦ ⟨⟨z.val, Finset.mem_of_mem_erase z.property⟩,
          Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp z.property).1
              (congrArg Subtype.val heq),
            Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [← hiso.connected_iff]
    by_cases hΔ3 : Δ = 3
    · have hreg2 : ∀ w : (B : Set V), (G.induce (B : Set V)).degree w = 2 := fun w ↦ by
        rw [hreg_all w, hΔ3]
      exact connected_induce_erase_of_degree_two_regular hB_conn hreg2 ⟨x, hxB⟩
    · have hdeg_ge3 : 3 ≤ Δ - 1 := by omega
      have hnot_cf : ¬ (G.induce (B : Set V)).CliqueFree Δ := fun hcf ↦
        hB_not_col (colorable_of_forall_degree_le_of_cliqueFree hdeg_ge3
          (fun w ↦ (hreg_all w).le) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ Δ)] using hcf))
      rw [CliqueFree] at hnot_cf; push Not at hnot_cf
      obtain ⟨K, hK⟩ := hnot_cf
      have hB_eq_Δ : Fintype.card (B : Set V) = Δ := by
        have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
        obtain ⟨k₀, hk₀⟩ := hKne
        have hcomp_eq : K = Finset.univ := by
          by_contra hne_u
          have hnot_all : ¬ ∀ w : (B : Set V), w ∈ K := fun hall ↦
            hne_u (Finset.eq_univ_iff_forall.mpr hall)
          push Not at hnot_all
          obtain ⟨w₀, hw₀⟩ := hnot_all
          obtain ⟨p⟩ := hB_conn k₀ w₀
          obtain ⟨a, haK, b, hbK, hab⟩ :=
            exists_adj_mem_notMem_of_walk (S := (K : Set (B : Set V))) p hk₀ hw₀
          have hsub_a : K.erase a ⊆ (G.induce (B : Set V)).neighborFinset a := fun z hz ↦
            (mem_neighborFinset (G.induce (B : Set V)) a z).mpr
              (hK.isClique haK (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm)
          have heq_a : (G.induce (B : Set V)).neighborFinset a = K.erase a :=
            (Finset.eq_of_subset_of_card_le hsub_a (by
              rw [card_neighborFinset_eq_degree, hreg_all a,
                Finset.card_erase_of_mem haK, hK.card_eq])).symm
          have hb_mem : b ∈ (G.induce (B : Set V)).neighborFinset a :=
            (mem_neighborFinset (G.induce (B : Set V)) a b).mpr hab
          rw [heq_a] at hb_mem
          exact hbK (Finset.mem_of_mem_erase hb_mem)
        have hcu : (Finset.univ : Finset (B : Set V)).card = Fintype.card (B : Set V) :=
          Finset.card_univ
        rw [← hcu, ← hcomp_eq, hK.card_eq]
      have hcl_univ : (G.induce (B : Set V)).IsClique (Finset.univ : Finset (B : Set V)) := by
        have hcomp_eq : K = Finset.univ :=
          Finset.eq_univ_of_card K (by
            have hcu : (Finset.univ : Finset (B : Set V)).card = Fintype.card (B : Set V) :=
              Finset.card_univ
            exact hK.card_eq.trans (hcu.symm ▸ hB_eq_Δ.symm))
        exact hcomp_eq ▸ hK.isClique
      exact connected_induce_erase_of_clique hΔ hB_eq_Δ hcl_univ ⟨x, hxB⟩
  exact
    { B := B
      u_mem := huB
      disj := hB_disj
      comp_conn := hB_conn
      boundary := hB_boundary
      erase_col := hB_erase_col
      not_col := hB_not_col
      reg := hreg_all
      extNbr := extNbr
      extNbr_mem_erase := fun x hxB ↦ (hext_spec ⟨x, hxB⟩).1.1
      extNbr_adj := fun x hxB ↦ (hext_spec ⟨x, hxB⟩).1.2
      extNbr_unique := hext_uniq_out
      extNbr_u := hext_u
      exists_diff_partner := hex_diff
      card_ge := hB_card_ge
      erase_conn := hB_erase_conn }


end Akbari

end SimpleGraph
