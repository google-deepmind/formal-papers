module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian

import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock

/-!
# Degeneracy, Low-Degree Vertices, and $3$-Choosability of Outerplanar Graphs

Develops greedy list coloring along degeneracy orderings and proves that every finite
outerplanar graph on at least $2$ vertices contains at least two vertices of degree at most $2$
(`SimpleGraph.IsOuterplanar.exists_degree_le_two_ne`). Consequently, every outerplanar graph
(on an arbitrary vertex type) is $2$-subgraph-degenerate, every finite outerplanar graph is
$2$-degenerate, and every finite outerplanar graph is $3$-choosable (and hence $3$-colorable).

## Main declarations

- **List coloring from degeneracy**:
  `SimpleGraph.IsDegeneracyOrdering.hasListColoring`,
  `SimpleGraph.IsDegenerate.hasListColoring`,
  `SimpleGraph.IsSubgraphDegenerate.hasListColoring`.
- **Two vertices of degree at most $2$ in outerplanar graphs**:
  `SimpleGraph.IsOuterplanar.exists_degree_le_two_ne`,
  `SimpleGraph.IsOuterplanar.exists_degree_le_two`.
- **Outerplanar $2$-degeneracy and $3$-choosability**:
  `SimpleGraph.IsOuterplanar.isSubgraphDegenerate_two`,
  `SimpleGraph.IsOuterplanar.isDegenerate_two`,
  `SimpleGraph.IsOuterplanar.degeneracy_le_two`,
  `SimpleGraph.IsOuterplanar.minDegree_le_two`,
  `SimpleGraph.IsOuterplanar.hasListColoring_three`,
  `SimpleGraph.IsOuterplanar.colorable_three`.
- **Concrete `[Nontrivial]` and sharpness witnesses**:
  `SimpleGraph.outerplanar_witness_cycleGraph_four`,
  `SimpleGraph.outerplanar_witness_cycleGraph_five`,
  `SimpleGraph.outerplanar_witness_diamondGraph`,
  `SimpleGraph.outerplanar_sharpness_cycleGraph_three`,
  `SimpleGraph.outerplanar_sharpness_completeGraph_fin_four`.

## References

* Sam Barr, Therese Biedl, *All Subgraphs of a Wheel are 5-Coupled-Choosable*, arXiv:2102.02918
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Greedy List Coloring from Degeneracy -/

section ListColoring

variable {V α : Type*}

/-- Greedy list coloring along a `d`-degeneracy ordering: if every vertex has a list of at least
`d + 1` colors, then `G` admits an `L`-list coloring. -/
theorem IsDegeneracyOrdering.hasListColoring {d n : ℕ} {G : SimpleGraph V}
    {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord)
    {L : V → Finset α} (hL : ∀ v : V, d + 1 ≤ (L v).card) : G.HasListColoring L := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := ord.symm.isEmpty
    exact ⟨Coloring.mk isEmptyElim (fun {x} ↦ isEmptyElim x), fun v ↦ isEmptyElim v⟩
  | succ m ih =>
    classical
    let v_last : V := ord (Fin.last m)
    let S : Set V := {w : V | w ≠ v_last}
    let f : Fin m → S := fun k ↦
      ⟨ord k.castSucc, fun heq ↦ Fin.castSucc_ne_last k (ord.injective heq)⟩
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.castSucc_injective m (ord.injective (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hne : ord.symm w ≠ Fin.last m := fun heq ↦ hw (by simp [v_last, ← heq])
      exact ⟨(ord.symm w).castPred hne, Subtype.ext (by simp [f])⟩
    let ord' : Fin m ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord'_val : ∀ k : Fin m, (ord' k).val = ord k.castSucc := fun _ ↦ rfl
    have hord' : (G.induce S).IsDegeneracyOrdering d ord' := by
      intro k
      have hsub :
          Fin.castSucc '' ({j : Fin m | j < k ∧
            (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)) ⊆
          {j : Fin (m + 1) | j < k.castSucc ∧ G.Adj (ord j) (ord k.castSucc)} := by
        rintro _ ⟨_, ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, hadj⟩
      calc ({j : Fin m | j < k ∧ (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)).ncard
          = (Fin.castSucc '' ({j : Fin m | j < k ∧
              (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m))).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ ({j : Fin (m + 1) | j < k.castSucc ∧
              G.Adj (ord j) (ord k.castSucc)} : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := h k.castSucc
    obtain ⟨C', hC'⟩ := ih hord' (fun w ↦ hL w.val)
    let nbrs : Finset (Fin m) := Finset.univ.filter fun k ↦ G.Adj (ord k.castSucc) v_last
    have hnbrs_le : #nbrs ≤ d := by
      have hsub : nbrs.image Fin.castSucc ⊆ G.earlierNeighborFinset ord (Fin.last m) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact mem_earlierNeighborFinset.mpr ⟨Fin.castSucc_lt_last k, (Finset.mem_filter.mp hk).2⟩
      calc #nbrs = #(nbrs.image Fin.castSucc) :=
            (Finset.card_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ #(G.earlierNeighborFinset ord (Fin.last m)) := Finset.card_le_card hsub
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h (Fin.last m)
    let used : Finset α := nbrs.image fun k ↦ C' (ord' k)
    have hlt : #used < #(L v_last) := by
      calc #used ≤ #nbrs := Finset.card_image_le
        _ ≤ d := hnbrs_le
        _ < d + 1 := Nat.lt_succ_self d
        _ ≤ #(L v_last) := hL v_last
    obtain ⟨c₀, hc₀L, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ {x : V} (hx : x ≠ v_last), G.Adj x v_last → C' ⟨x, hx⟩ ≠ c₀ := by
      intro x hx hadj hcol
      let k : Fin m := ord'.symm ⟨x, hx⟩
      have hxk : ord k.castSucc = x := by
        rw [← hord'_val k]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
      have hk_mem : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk.symm ▸ hadj⟩
      exact hc₀ (Finset.mem_image.mpr ⟨k, hk_mem, by simpa [k] using hcol⟩)
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v_last then c₀ else C' ⟨v, hv⟩) ?_, fun v ↦ ?_⟩
    · intro u w hadj
      by_cases hu : u = v_last <;> by_cases hw : w = v_last
      · subst hu; subst hw; exact (G.loopless.irrefl _ hadj).elim
      · simp only [hu, hw, ↓reduceDIte]; exact (havoid hw (hu ▸ hadj).symm).symm
      · simp only [hu, hw, ↓reduceDIte]; exact havoid hu (hw ▸ hadj)
      · simp only [hu, hw, ↓reduceDIte]; exact C'.valid hadj
    · by_cases hv : v = v_last
      · change (if hx : v = v_last then c₀ else C' ⟨v, hx⟩) ∈ L v
        simp only [hv, ↓reduceDIte]; exact hc₀L
      · change (if hx : v = v_last then c₀ else C' ⟨v, hx⟩) ∈ L v
        simp only [hv, ↓reduceDIte]; exact hC' ⟨v, hv⟩

/-- Every `d`-degenerate graph is `(d + 1)`-choosable. -/
theorem IsDegenerate.hasListColoring {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsDegenerate d) {L : V → Finset α} (hL : ∀ v : V, d + 1 ≤ (L v).card) :
    G.HasListColoring L :=
  let ⟨_, hord⟩ := hG; hord.hasListColoring hL

/-- Every finite `d`-subgraph-degenerate graph is `(d + 1)`-choosable. -/
theorem IsSubgraphDegenerate.hasListColoring [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsSubgraphDegenerate d) {L : V → Finset α} (hL : ∀ v : V, d + 1 ≤ (L v).card) :
    G.HasListColoring L :=
  hG.isDegenerate.hasListColoring hL

end ListColoring

/-! ### 2. Two Vertices of Degree at Most `2` in Outerplanar Graphs -/

section OuterplanarLowDegree

variable {V : Type*}

private lemma degree_induce_eq_of_forall_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : Set V} [Fintype C] [DecidableRel (G.induce C).Adj]
    (u : C) (hclosed : ∀ ⦃y : V⦄, G.Adj u.val y → y ∈ C) :
    (G.induce C).degree u = G.degree u.val := by
  classical
  let emb : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce C).neighborFinset u).map emb = G.neighborFinset u.val := by
    ext w
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Subtype.exists]
    exact ⟨fun ⟨y, _, hy, h⟩ ↦ h ▸ hy, fun huw ↦ ⟨w, hclosed huw, huw, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap, card_neighborFinset_eq_degree]

private lemma card_subtype_lt_of_notMem {V : Type*} [Fintype V] {S : Set V} [Fintype S]
    {x : V} (hx : x ∉ S) : Fintype.card S < Fintype.card V := by
  classical
  exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → V)
    Subtype.val_injective (b := x) fun ⟨y, heq⟩ ↦ hx (heq ▸ y.property)

private lemma exists_degree_le_two_ne_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsOuterplanar → 2 ≤ n → ∀ v₀ : V,
        ∃ v : V, v ≠ v₀ ∧ G.degree v ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hn hO h2 v₀
    classical
    by_cases hn3 : n ≤ 3
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := exists_ne v₀
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      exact ⟨v, hv, by omega⟩
    · by_cases hconn : G.Connected
      · by_cases hcut : ∃ c : V, G.IsCutVertex c
        · obtain ⟨B₁, B₂, hB₁₂, hB₁, hB₂, ⟨c₁, ⟨hc₁B, hc₁cut⟩, hc₁_uniq⟩,
              ⟨c₂, ⟨hc₂B, hc₂cut⟩, hc₂_uniq⟩⟩ :=
            exists_two_endblocks_of_exists_isCutVertex hconn hcut
          have hchoose : ∃ (B : Set V) (c : V), G.IsBlock B ∧ c ∈ B ∧ G.IsCutVertex c ∧
              (∀ v ∈ B, G.IsCutVertex v → v = c) ∧ v₀ ∉ B \ {c} := by
            by_cases hv₀1 : v₀ ∈ B₁ \ {c₁}
            · refine ⟨B₂, c₂, hB₂, hc₂B, hc₂cut, fun v hv hvcut ↦ hc₂_uniq v ⟨hv, hvcut⟩, ?_⟩
              intro hv₀2
              have hcut_v₀ : G.IsCutVertex v₀ := hB₁.isCutVertex_of_ne hB₂ hB₁₂ hv₀1.1 hv₀2.1
              exact hv₀1.2 (hc₁_uniq v₀ ⟨hv₀1.1, hcut_v₀⟩)
            · exact ⟨B₁, c₁, hB₁, hc₁B, hc₁cut, fun v hv hvcut ↦ hc₁_uniq v ⟨hv, hvcut⟩, hv₀1⟩
          obtain ⟨B, c, hB, hcB, hccut, hc_uniq, hv₀B⟩ := hchoose
          have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          have hB_nt : Nontrivial B := (hB.nontrivial_of_connected hconn).coe_sort
          have hB2 : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff_nontrivial.mpr hB_nt
          have hex_not : ∃ y : V, y ∉ B := by
            by_contra h
            push Not at h
            let iso : G.induce B ≃g G :=
              { toEquiv := Equiv.subtypeUnivEquiv h, map_rel_iff' := Iff.rfl }
            exact hB.not_isCutVertex ⟨c, hcB⟩ ((iso.isCutVertex_iff (v := ⟨c, hcB⟩)).mp hccut)
          obtain ⟨y, hyB⟩ := hex_not
          have hB_lt : Fintype.card B < n := hn ▸ card_subtype_lt_of_notMem hyB
          obtain ⟨u, hu_ne_c, hu_deg⟩ :=
            ih (Fintype.card B) hB_lt (G.induce B) rfl (hO.induce B) hB2 ⟨c, hcB⟩
          have hu_ne : u.val ≠ c := fun h ↦ hu_ne_c (Subtype.ext h)
          have hu_ne_v₀ : u.val ≠ v₀ := fun h ↦ hv₀B ⟨h ▸ u.property, h ▸ hu_ne⟩
          have hu_not_cut : ¬ G.IsCutVertex u.val :=
              fun hucut ↦ hu_ne (hc_uniq u.val u.property hucut)
          rw [degree_induce_eq_of_forall_adj u fun _ hadj ↦
            forall_adj_mem_isBlock_of_not_isCutVertex hB u.property hu_not_cut hadj] at hu_deg
          exact ⟨u.val, hu_ne_v₀, hu_deg⟩
        · push Not at hcut
          set m := Nat.card V
          have hm_eq : m = n := by rw [← hn]; exact Nat.card_eq_fintype_card
          have hm4 : 4 ≤ m := by omega
          obtain ⟨e, he0, hNI, _⟩ :=
            hO.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hcut (by omega) v₀
          let H : SimpleGraph (Fin m) := G.comap e.toEmbedding
          let iso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
          let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦
            p.1.val + 1 < p.2.val ∧ H.Adj p.1 p.2 ∧ ¬ (p.1.val = 0 ∧ p.2.val + 1 = m)
          by_cases hS : S.Nonempty
          · obtain ⟨p, hpS, hp_min⟩ := Finset.exists_min_image S (fun p ↦ p.2.val - p.1.val) hS
            obtain ⟨hpl, hadj_ab, _⟩ := (Finset.mem_filter.mp hpS).2
            let a := p.1
            let b := p.2
            let y : Fin m := ⟨a.val + 1, by omega⟩
            have hy_ne0 : y ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [y] at this; omega
            have hey_ne : e y ≠ v₀ := he0 ▸ e.injective.ne hy_ne0
            have hay : a < y := Fin.lt_def.mpr (by dsimp [y]; omega)
            have hyb : y < b := Fin.lt_def.mpr (by dsimp [y]; exact hpl)
            have hsub : H.neighborFinset y ⊆ ({a, ⟨a.val + 2, by omega⟩} : Finset (Fin m)) := by
              intro x hx
              have hxy : H.Adj y x := (mem_neighborFinset H y x).mp hx
              have hx_bounds : a ≤ x ∧ x ≤ b := by
                by_contra hnot
                have hnot' : x < a ∨ b < x := by
                  rcases lt_or_ge x a with hxa | hax
                  · exact Or.inl hxa
                  · exact Or.inr (lt_of_not_ge fun hxb ↦ hnot ⟨hax, hxb⟩)
                exact hNI.hasNoncrossingEdges.not_adj_of_chord hadj_ab hnot' ⟨hay, hyb⟩ hxy.symm
              have hne_y : x ≠ y := hxy.ne'
              have hnot_gt : ¬ (y.val + 1 < x.val) := fun hgt ↦ by
                have hmem : (y, x) ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hgt, hxy, fun ⟨hy0, _⟩ ↦ by dsimp [y] at hy0; omega⟩
                have hle := hp_min (y, x) hmem
                have hxb : x.val ≤ b.val := hx_bounds.2
                dsimp [y] at hle
                omega
              have hax : a.val ≤ x.val := hx_bounds.1
              have hxy_val : x.val ≠ y.val := fun h ↦ hne_y (Fin.ext h)
              dsimp [y] at hnot_gt hxy_val
              rcases (by omega : x.val = a.val ∨ x.val = a.val + 2) with hxa | hxa2
              · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxa))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hxa2)))
            have hdeg_y : H.degree y ≤ 2 :=
              (Finset.card_le_card hsub).trans Finset.card_le_two
            exact ⟨e y, hey_ne, (iso.degree_eq y).trans_le hdeg_y⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hS
            let y : Fin m := ⟨1, by omega⟩
            have hy_ne0 : y ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [y] at this; omega
            have hey_ne : e y ≠ v₀ := he0 ▸ e.injective.ne hy_ne0
            have hsub :
                H.neighborFinset y ⊆ ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)) := by
              intro x hx
              have hxy : H.Adj y x := (mem_neighborFinset H y x).mp hx
              have hne_y : x ≠ y := hxy.ne'
              have hnot_gt : ¬ (y.val + 1 < x.val) := fun hgt ↦ by
                have hmem : (y, x) ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hgt, hxy, fun ⟨hy0, _⟩ ↦ by dsimp [y] at hy0; omega⟩
                rw [hS] at hmem
                exact Finset.notMem_empty _ hmem
              have hxy_val : x.val ≠ y.val := fun h ↦ hne_y (Fin.ext h)
              dsimp [y] at hnot_gt hxy_val
              rcases (by omega : x.val = 0 ∨ x.val = 2) with hx0 | hx2
              · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx0))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hx2)))
            have hdeg_y : H.degree y ≤ 2 :=
              (Finset.card_le_card hsub).trans Finset.card_le_two
            exact ⟨e y, hey_ne, (iso.degree_eq y).trans_le hdeg_y⟩
      · have : Nonempty V := ⟨v₀⟩
        have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hconn ⟨hpre⟩
        rw [Preconnected] at hnot_pre
        push Not at hnot_pre
        obtain ⟨a, b, hab⟩ := hnot_pre
        obtain ⟨w, hw⟩ : ∃ w : V, ¬ G.Reachable v₀ w := by
          by_cases ha : G.Reachable v₀ a
          · exact ⟨b, fun hb ↦ hab (ha.symm.trans hb)⟩
          · exact ⟨a, ha⟩
        let C : Set V := {u : V | G.Reachable w u}
        have hwC : w ∈ C := Reachable.refl w
        have hv₀C : v₀ ∉ C := fun h ↦ hw h.symm
        have hC_lt : Fintype.card C < n := hn ▸ card_subtype_lt_of_notMem hv₀C
        by_cases hC2 : 2 ≤ Fintype.card C
        · obtain ⟨u, _, hu_deg⟩ :=
            ih (Fintype.card C) hC_lt (G.induce C) rfl (hO.induce C) hC2 ⟨w, hwC⟩
          have hu_ne : u.val ≠ v₀ := fun h ↦ hv₀C (h ▸ u.property)
          rw [degree_induce_eq_of_forall_adj u
            fun _ hadj ↦ u.property.trans hadj.reachable] at hu_deg
          exact ⟨u.val, hu_ne, hu_deg⟩
        · have hw_ne : w ≠ v₀ := fun h ↦ hv₀C (h ▸ hwC)
          have hlt := (G.induce C).degree_lt_card_verts ⟨w, hwC⟩
          have hdeg_w : G.degree w = (G.induce C).degree ⟨w, hwC⟩ :=
            (degree_induce_eq_of_forall_adj ⟨w, hwC⟩ fun _ hadj ↦ hwC.trans hadj.reachable).symm
          exact ⟨w, hw_ne, by omega⟩

/-- Every finite outerplanar simple graph on at least `2` vertices contains a vertex `v ≠ v₀`
of degree at most `2` (in particular, it has at least two vertices of degree at most `2`). -/
theorem IsOuterplanar.exists_degree_le_two_ne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) (hcard : 2 ≤ Fintype.card V) (v₀ : V) :
    ∃ v : V, v ≠ v₀ ∧ G.degree v ≤ 2 :=
  exists_degree_le_two_ne_ind (Fintype.card V) G rfl hO hcard v₀

/-- Every finite nonempty outerplanar simple graph contains a vertex of degree at most `2`. -/
theorem IsOuterplanar.exists_degree_le_two [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) : ∃ v : V, G.degree v ≤ 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨v, _, hv⟩ := hO.exists_degree_le_two_ne hcard v₀
    exact ⟨v, hv⟩
  · have hlt := G.degree_lt_card_verts v₀
    exact ⟨v₀, by omega⟩

end OuterplanarLowDegree

/-! ### 3. Outerplanar `2`-Degeneracy and `3`-Choosability -/

section OuterplanarChoosability

variable {V α : Type*}

/-- Every outerplanar simple graph (on an arbitrary vertex type) is `2`-subgraph-degenerate. -/
private theorem IsOuterplanar.isSubgraphDegenerate_two {G : SimpleGraph V}
    (hO : G.IsOuterplanar) : G.IsSubgraphDegenerate 2 := by
  intro S hSfin hSne
  have : Fintype S := hSfin.fintype
  have : Nonempty S := hSne.to_subtype
  classical
  obtain ⟨v, hv⟩ := (hO.induce S).exists_degree_le_two
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.val w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← ncard_neighborSet, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg] at hv
  exact ⟨v.val, v.property, hv⟩

/-- Every finite outerplanar simple graph is `2`-degenerate. -/
private theorem IsOuterplanar.isDegenerate_two [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) : G.IsDegenerate 2 :=
  hO.isSubgraphDegenerate_two.isDegenerate

/-- Every outerplanar simple graph (on an arbitrary vertex type) has degeneracy at most `2`. -/
private theorem IsOuterplanar.degeneracy_le_two {G : SimpleGraph V}
    (hO : G.IsOuterplanar) : G.degeneracy ≤ 2 :=
  hO.isSubgraphDegenerate_two.degeneracy_le

/-- Every finite nonempty outerplanar simple graph has minimum degree at most `2`. -/
theorem IsOuterplanar.minDegree_le_two [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) : G.minDegree ≤ 2 := by
  obtain ⟨v, hv⟩ := hO.exists_degree_le_two
  exact (G.minDegree_le_degree v).trans hv

/-- **Outerplanar `3`-choosability**: every finite outerplanar simple graph admits an `L`-list
coloring whenever `3 ≤ (L v).card` for all vertices `v`. -/
theorem IsOuterplanar.hasListColoring_three [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {L : V → Finset α} (hL : ∀ v : V, 3 ≤ (L v).card) :
    G.HasListColoring L :=
  hO.isDegenerate_two.hasListColoring hL

/-- Every finite outerplanar simple graph is `3`-colorable. -/
private theorem IsOuterplanar.colorable_three [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) : G.Colorable 3 :=
  hO.isDegenerate_two.colorable_of_finite

end OuterplanarChoosability

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `cycleGraph 4` is outerplanar, `2`-degenerate, and `3`-choosable. -/
theorem outerplanar_witness_cycleGraph_four {α : Type*} :
    (cycleGraph 4).IsOuterplanar ∧
    (cycleGraph 4).IsDegenerate 2 ∧
    ∀ L : Fin 4 → Finset α, (∀ v : Fin 4, 3 ≤ (L v).card) → (cycleGraph 4).HasListColoring L := by
  have hO : (cycleGraph 4).IsOuterplanar := isOuterplanar_cycleGraph 4
  exact ⟨hO, hO.isDegenerate_two, fun _ hL ↦ hO.hasListColoring_three hL⟩

/-- Positive witness: `cycleGraph 5` is outerplanar, `2`-degenerate, and `3`-choosable. -/
theorem outerplanar_witness_cycleGraph_five {α : Type*} :
    (cycleGraph 5).IsOuterplanar ∧
    (cycleGraph 5).IsDegenerate 2 ∧
    ∀ L : Fin 5 → Finset α, (∀ v : Fin 5, 3 ≤ (L v).card) → (cycleGraph 5).HasListColoring L := by
  have hO : (cycleGraph 5).IsOuterplanar := isOuterplanar_cycleGraph 5
  exact ⟨hO, hO.isDegenerate_two, fun _ hL ↦ hO.hasListColoring_three hL⟩

/-- Positive non-regular witness: `diamondGraph` is outerplanar, non-regular (`degree 1 = 3` and
`degree 3 = 2`), `2`-degenerate (and not `1`-degenerate), and `3`-choosable. -/
theorem outerplanar_witness_diamondGraph {α : Type*} :
    diamondGraph.IsOuterplanar ∧
    diamondGraph.degree 1 = 3 ∧
    diamondGraph.degree 3 = 2 ∧
    diamondGraph.IsDegenerate 2 ∧
    ¬ diamondGraph.IsDegenerate 1 ∧
    ∀ L : Fin 4 → Finset α, (∀ v : Fin 4, 3 ≤ (L v).card) → diamondGraph.HasListColoring L := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
  let H : SimpleGraph (Fin 4) := diamondGraph.comap e.toEmbedding
  have hNC : H.HasNoncrossingEdges := by
    rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
    rw [Fin.lt_def] at hij hjk hkl
    have hi : i = 0 := Fin.ext (by omega)
    have hk : k = 2 := Fin.ext (by omega)
    subst hi hk
    change diamondGraph.Adj (e 0) (e 2) at hik
    have he0 : e 0 = 0 := by decide
    have he2 : e 2 = 3 := by decide
    rw [he0, he2] at hik
    exact not_adj_diamondGraph_zero_three hik
  let iso : H ≃g diamondGraph := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hO : diamondGraph.IsOuterplanar := iso.isOuterplanar_iff.mp hNC.isOuterplanar
  have hdeg1 : diamondGraph.degree 1 = 3 := by decide
  have hdeg3 : diamondGraph.degree 3 = 2 := by decide
  have hnot1 : ¬ diamondGraph.IsDegenerate 1 := fun h1 ↦
    not_isAcyclic_diamondGraph (isDegenerate_one_iff_isAcyclic.mp h1)
  exact ⟨hO, hdeg1, hdeg3, hO.isDegenerate_two, hnot1, fun _ hL ↦ hO.hasListColoring_three hL⟩

/-- Sharpness witness: `cycleGraph 3` is outerplanar, yet neither `1`-degenerate nor
`2`-list-colorable, showing that both `2`-degeneracy and `3`-choosability are optimal. -/
theorem outerplanar_sharpness_cycleGraph_three :
    (cycleGraph 3).IsOuterplanar ∧
    ¬ (cycleGraph 3).IsDegenerate 1 ∧
    ¬ (cycleGraph 3).HasListColoring (fun _ : Fin 3 ↦ ({0, 1} : Finset ℕ)) := by
  refine ⟨isOuterplanar_cycleGraph 3, fun h1 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · exact (isDegenerate_one_iff_isAcyclic.mp h1) (cycleGraph.cycle 0) cycleGraph.isCycle_cycle
  · have h01 : (cycleGraph 3).Adj 0 1 := by decide
    have h12 : (cycleGraph 3).Adj 1 2 := by decide
    have h02 : (cycleGraph 3).Adj 0 2 := by decide
    have hc0 : c 0 = 0 ∨ c 0 = 1 := by simpa using hc 0
    have hc1 : c 1 = 0 ∨ c 1 = 1 := by simpa using hc 1
    have hc2 : c 2 = 0 ∨ c 2 = 1 := by simpa using hc 2
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
    · exact c.valid h01 (h0.trans h1.symm)
    · exact c.valid h01 (h0.trans h1.symm)
    · exact c.valid h02 (h0.trans h2.symm)
    · exact c.valid h12 (h1.trans h2.symm)
    · exact c.valid h12 (h1.trans h2.symm)
    · exact c.valid h02 (h0.trans h2.symm)
    · exact c.valid h01 (h0.trans h1.symm)
    · exact c.valid h01 (h0.trans h1.symm)

/-- Hypothesis-sharpness witness: `completeGraph (Fin 4)` is neither outerplanar nor
`2`-subgraph-degenerate nor `2`-degenerate. -/
theorem outerplanar_sharpness_completeGraph_fin_four :
    ¬ (completeGraph (Fin 4)).IsOuterplanar ∧
    ¬ (completeGraph (Fin 4)).IsSubgraphDegenerate 2 ∧
    ¬ (completeGraph (Fin 4)).IsDegenerate 2 :=
  ⟨not_isOuterplanar_completeGraph_fin4,
    fun h ↦ degeneracy_witness_completeGraph_fin_four.2.2.1 h.isDegenerate,
    degeneracy_witness_completeGraph_fin_four.2.2.1⟩

end Witnesses

end SimpleGraph
