module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.BridgeGluing

/-!
# Unconditional Shrink-Gluing and $M$-Admissibility Foundations

This module provides two foundational ingredients for Jackson–Jordán's inductive characterization
of $3$-connected planar $M$-connected graphs:

1. **Unconditional Shrink-Gluing**:
   * `isMConnected_deleteEdges_of_shrink_gluing` and `isMConnected_of_shrink_gluing`: whenever
     a $1$-pendant region `B` (with unique cross-edge `s(z, v)` from `B \ {p, q}` to `Bᶜ`) has
     both `(G + pq)[B]` and `shrinkGraph G B p q z` spanning $M$-connected, `G - pq` (hence `G`)
     is spanning $M$-connected unconditionally.
2. **$M$-Admissibility & Minimality**:
   * `SimpleGraph.IsMAdmAt`, `SimpleGraph.IsMAdm`, `SimpleGraph.IsThreeAdmMAt`,
     `SimpleGraph.IsThreeAdmM`, `SimpleGraph.IsMinMConnExcept`, `SimpleGraph.IsMinMConnected`.
   * `not_isMAdm_of_isMinMConnExcept_delete` and `isThreeAdmM_of_delete_isMinMConnExcept`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

section ShrinkGluing

/-- **Unconditional Shrink-Gluing Theorem**: if `B` contains distinct `p, q, z`, `v ∉ B` with
`G.Adj z v` being the unique cross-edge between `B \ {p, q}` and `Bᶜ`, and both
`(G + pq)[B]` and `shrinkGraph G B p q z` are `IsMConnected`, then `G - pq` is `IsMConnected`. -/
theorem isMConnected_deleteEdges_of_shrink_gluing [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∈ B)
    (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hvB : v ∉ B) (hzv : G.Adj z v)
    (hcross : ∀ a ∈ B \ {p, q}, ∀ b ∈ Bᶜ, G.Adj a b → a = z ∧ b = v)
    (hH1 : ((G.addEdge p q).induce (B : Set V)).IsMConnected)
    (hH2 : (shrinkGraph G B p q z).IsMConnected) :
    (G.deleteEdges {s(p, q)}).IsMConnected := by
  classical
  let S : Finset V := shrinkSet B p q z
  let S' : Finset V := S.erase z
  let Gno : SimpleGraph V := G.deleteEdges {s(p, q)}
  let Gp : SimpleGraph V := G.addEdge p q
  let G3 : SimpleGraph V := ((G.addEdge p q).addEdge p z).addEdge q z
  have hGno_le_G3 : Gno ≤ G3 :=
    (G.deleteEdges_le _).trans ((le_addEdge G p q).trans
      ((le_addEdge _ p z).trans (le_addEdge _ q z)))
  have hGp_le_G3 : Gp ≤ G3 := (le_addEdge Gp p z).trans (le_addEdge _ q z)
  have hpS : p ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inl rfl))
  have hqS : q ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzS : z ∈ S := mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hvS : v ∈ S := mem_shrinkSet.mpr (Or.inl hvB)
  have hpS' : p ∈ S' := Finset.mem_erase.mpr ⟨hpz, hpS⟩
  have hqS' : q ∈ S' := Finset.mem_erase.mpr ⟨hqz, hqS⟩
  have hzS' : z ∉ S' := Finset.notMem_erase z S
  have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hzv.ne.symm, hvS⟩
  have hBS_inter : B ∩ S = {p, q, z} := by
    ext u; simp only [S, mem_shrinkSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huB, h | rfl | rfl | rfl⟩
      · exact (h huB).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpB, Or.inr (Or.inl rfl)⟩
      · exact ⟨hqB, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hzB, Or.inr (Or.inr (Or.inr rfl))⟩
  have hBS'_inter : B ∩ S' = {p, q} := by
    ext u; simp only [S', Finset.mem_inter, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨huB, huz, huS⟩
      have hu3 : u ∈ ({p, q, z} : Finset V) := hBS_inter ▸ Finset.mem_inter.mpr ⟨huB, huS⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
      rcases hu3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (huz rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨hpB, hpz, hpS⟩
      · exact ⟨hqB, hqz, hqS⟩
  have hBS_union : B ∪ S = Finset.univ := by
    ext u; simp only [S, mem_shrinkSet, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hu : u ∈ B
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
  have hcardB : Fintype.card ↥(B : Set V) = B.card :=
    Fintype.card_of_subtype B fun _ ↦ Finset.mem_coe
  have hcardS : Fintype.card ↥(S : Set V) = S.card :=
    Fintype.card_of_subtype S fun _ ↦ Finset.mem_coe
  have hB4 : 4 ≤ B.card := hcardB ▸ hH1.four_le_card
  have hS4 : 4 ≤ S.card := hcardS ▸ hH2.four_le_card
  have hcu : B.card + S.card = Fintype.card V + 3 := by
    have h1 := Finset.card_union_add_card_inter B S
    have hc3 : ({p, q, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpz]), Finset.card_pair hqz]
    rw [hBS_union, hBS_inter, Finset.card_univ, hc3] at h1
    exact h1.symm
  have hV4 : 4 ≤ Fintype.card V := by omega
  -- Every vertex has a neighbor in Gno
  have hno : ∀ u : V, ∃ w : V, Gno.Adj u w := by
    intro u
    by_cases huB : u ∈ B
    · have h3 := hH1.three_le_degree ⟨u, huB⟩
      have hgt : 1 < ((Gp.induce (B : Set V)).neighborFinset ⟨u, huB⟩).card := by
        rw [card_neighborFinset_eq_degree]
        change 1 < ((G.addEdge p q).induce (B : Set V)).degree ⟨u, huB⟩; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ := Finset.one_lt_card.mp hgt
      have h1 : Gp.Adj u w₁.val := ((Gp.induce (B : Set V)).mem_neighborFinset _ _).mp hw₁
      have h2 : Gp.Adj u w₂.val := ((Gp.induce (B : Set V)).mem_neighborFinset _ _).mp hw₂
      by_cases heq1 : s(u, w₁.val) = s(p, q)
      · have hne2 : s(u, w₂.val) ≠ s(p, q) := by
          intro heq2; rw [← heq1] at heq2; simp only [Sym2.eq_iff] at heq2
          rcases heq2 with ⟨_, h⟩ | ⟨h1', _⟩
          · exact hne12 (Subtype.ext h.symm)
          · exact h1.ne h1'
        refine ⟨w₂.val, ?_⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨((G.addEdge_adj p q u w₂.val).mp h2).resolve_right (fun ⟨_, h⟩ ↦ hne2 h), hne2⟩
      · refine ⟨w₁.val, ?_⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨((G.addEdge_adj p q u w₁.val).mp h1).resolve_right (fun ⟨_, h⟩ ↦ heq1 h), heq1⟩
    · have huS : u ∈ S := mem_shrinkSet.mpr (Or.inl huB)
      obtain ⟨w, hw⟩ := hH2.2 ⟨u, huS⟩
      have huw : G.Adj u w.val :=
        (shrinkGraph_adj_of_mem_compl hpB hqB hzB (Finset.mem_compl.mpr huB)).mp hw
      have hne_pq : s(u, w.val) ≠ s(p, q) := fun heq ↦ by
        simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact huB (by assumption)
      exact ⟨w.val, deleteEdges_adj.mpr ⟨huw, hne_pq⟩⟩
  rw [isMConnected_iff_rk_add_ge hV4 hno]
  -- Rank lifting helpers between G3, H₁ = Gp[B], and H₂ = G3[S]
  let M := G3.rigidityMatroid 2
  have hrk_Gno_eq : ∀ F : Set (Sym2 V), F ⊆ Gno.edgeSet →
      (Gno.rigidityMatroid 2).rk F = M.rk F := fun F hF ↦ by
    rw [← rigidityMatroid_restrict_of_le hGno_le_G3 2, Matroid.restrict_rk_eq _ hF]
  have hM_induce : ∀ {G₀ : SimpleGraph V} {W : Finset V} (hle : G₀ ≤ G3),
      (G₀.induce (W : Set V)).IsMConnected →
      ∀ X Y : Set (Sym2 V),
        X ⊆ (G₀.edgeFinsetOn W : Set (Sym2 V)) → Y ⊆ (G₀.edgeFinsetOn W : Set (Sym2 V)) →
        Disjoint X Y → X ∪ Y = (G₀.edgeFinsetOn W : Set (Sym2 V)) →
        X.Nonempty → Y.Nonempty →
        2 * W.card - 2 ≤ M.rk X + M.rk Y := by
    intro G₀ W hle hW X Y hXW hYW hdisj hU hXne hYne
    let HW := G₀.induce (W : Set V)
    let f : Sym2 ↥(W : Set V) → Sym2 V := Sym2.map Subtype.val
    have hpre : ∀ F : Set (Sym2 V), F ⊆ (G₀.edgeFinsetOn W : Set (Sym2 V)) →
        f '' (f ⁻¹' F) = F ∧ f ⁻¹' F ⊆ HW.edgeSet ∧
          M.rk F = (HW.rigidityMatroid 2).rk (f ⁻¹' F) := by
      intro F hFW
      have hfim : f '' (f ⁻¹' F) = F := by
        refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun e he ↦ ?_
        have heW := Finset.mem_coe.mp (hFW he)
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp heW
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa [f] using he, rfl⟩
      have hsub : f ⁻¹' F ⊆ HW.edgeSet := fun e he ↦ by
        have heW := Finset.mem_coe.mp (hFW he)
        induction e using Sym2.inductionOn with
        | _ a b => exact (edgeFinsetOn_mk_mem.mp heW).1
      have hFG : F ⊆ G3.edgeSet := hFW.trans fun e he ↦
        edgeSet_mono hle (mem_edgeFinset.mp (G₀.edgeFinsetOn_subset_edgeFinset W
          (Finset.mem_coe.mp he)))
      have hrk : M.rk F = (HW.rigidityMatroid 2).rk (f ⁻¹' F) := by
        have hFG₀ : F ⊆ G₀.edgeSet := hFW.trans fun e he ↦
          mem_edgeFinset.mp (G₀.edgeFinsetOn_subset_edgeFinset W (Finset.mem_coe.mp he))
        have hle_rk : M.rk F = (G₀.rigidityMatroid 2).rk F := by
          change (G3.rigidityMatroid 2).rk F = (G₀.rigidityMatroid 2).rk F
          rw [← rigidityMatroid_restrict_of_le hle 2, Matroid.restrict_rk_eq _ hFG₀]
        rw [hle_rk]
        exact rk_eq_rk_induce_preimage (G := G₀) (W := (W : Set V)) hFG₀ fun e he u hu ↦ by
          induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hFW he))
            simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
      exact ⟨hfim, hsub, hrk⟩
    obtain ⟨hXim, hXsub, hXrk⟩ := hpre X hXW
    obtain ⟨hYim, hYsub, hYrk⟩ := hpre Y hYW
    have hXne' : (f ⁻¹' X).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty] at hXim; exact hXne.ne_empty hXim.symm
    have hYne' : (f ⁻¹' Y).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty] at hYim; exact hYne.ne_empty hYim.symm
    have hcompl : HW.edgeSet \ (f ⁻¹' X) = f ⁻¹' Y := by
      ext e; simp only [Set.mem_sdiff, Set.mem_preimage]
      constructor
      · rintro ⟨heHW, hnotX⟩
        have hfe : f e ∈ (G₀.edgeFinsetOn W : Set (Sym2 V)) := by
          induction e using Sym2.inductionOn with
          | _ a b =>
            exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨heHW, a.property, b.property⟩)
        rw [← hU] at hfe; exact hfe.resolve_left hnotX
      · intro heY; exact ⟨hYsub heY, fun heX ↦ Set.disjoint_left.mp hdisj heX heY⟩
    have hcardW : Fintype.card ↥(W : Set V) = W.card :=
      Fintype.card_of_subtype W fun _ ↦ Finset.mem_coe
    have hbound := (isMConnected_iff_rk_add_ge hW.four_le_card hW.2).mp hW
      (f ⁻¹' X) hXsub hXne' (hcompl ▸ hYne')
    rw [hcompl, hcardW, ← hXrk, ← hYrk] at hbound
    exact hbound
  -- Key edge sets: T = {pq, zp, zq}, EB_full, EB_no, ES_full, ES_no, ES_no'
  have hpq_G3 : s(p, q) ∈ G3.edgeSet :=
    G3.mem_edgeSet.mpr (hGp_le_G3 ((G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)))
  have hzp_G3 : s(z, p) ∈ G3.edgeSet := by
    have : ((G.addEdge p q).addEdge p z).Adj z p :=
      ((G.addEdge p q).addEdge_adj p z z p).mpr (Or.inr ⟨hpz.symm, Sym2.eq_swap⟩)
    exact G3.mem_edgeSet.mpr (le_addEdge _ q z this)
  have hzq_G3 : s(z, q) ∈ G3.edgeSet :=
    G3.mem_edgeSet.mpr (((G.addEdge p q).addEdge p z).addEdge_adj q z z q |>.mpr
      (Or.inr ⟨hqz.symm, Sym2.eq_swap⟩))
  have hzv_G3 : s(z, v) ∈ G3.edgeSet :=
    G3.mem_edgeSet.mpr (hGp_le_G3 (le_addEdge G p q hzv))
  let T : Set (Sym2 V) := {s(p, q), s(z, p), s(z, q)}
  let Tf : Finset (Sym2 V) := {s(p, q), s(z, p), s(z, q)}
  have hTf_coe : (Tf : Set (Sym2 V)) = T := by simp [Tf, T]
  let EB_full : Set (Sym2 V) := (Gp.edgeFinsetOn B : Set (Sym2 V))
  let EB_no : Set (Sym2 V) := EB_full \ {s(p, q)}
  let ES_full : Set (Sym2 V) := (G3.edgeFinsetOn S : Set (Sym2 V))
  let ES_no : Set (Sym2 V) := ES_full \ T
  let ES_no' : Set (Sym2 V) := ES_no \ {s(z, v)}
  have hpq_EB : s(p, q) ∈ EB_full := Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr
    ⟨(G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩), hpB, hqB⟩)
  have hT_ES : T ⊆ ES_full := by
    intro e he
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨G3.mem_edgeSet.mp hpq_G3, hpS, hqS⟩)
    · exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨G3.mem_edgeSet.mp hzp_G3, hzS, hpS⟩)
    · exact Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨G3.mem_edgeSet.mp hzq_G3, hzS, hqS⟩)
  have hzv_notT : s(z, v) ∉ T := by
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    refine ⟨⟨fun ⟨h1, _⟩ ↦ hpz h1.symm, fun ⟨_, h2⟩ ↦ hvB (h2 ▸ hpB)⟩,
      ⟨fun ⟨_, h2⟩ ↦ hvB (h2 ▸ hpB), fun ⟨h1, _⟩ ↦ hpz h1.symm⟩,
      ⟨fun ⟨_, h2⟩ ↦ hvB (h2 ▸ hqB), fun ⟨h1, _⟩ ↦ hqz h1.symm⟩⟩
  have hzv_ES : s(z, v) ∈ ES_no :=
    ⟨Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨G3.mem_edgeSet.mp hzv_G3, hzS, hvS⟩), hzv_notT⟩
  have hE_split : Gno.edgeSet = EB_no ∪ ES_no := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Gno, EB_no, EB_full, ES_no, ES_full, T, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe,
        edgeFinsetOn_mk_mem, Gp, G3, addEdge_adj, mem_edgeSet]
      constructor
      · rintro ⟨hxy, hne_pq⟩
        by_cases hxB : x ∈ B
        · by_cases hyB : y ∈ B
          · exact Or.inl ⟨⟨Or.inl hxy, hxB, hyB⟩, hne_pq⟩
          · have hyS : y ∈ S := mem_shrinkSet.mpr (Or.inl hyB)
            have hxS : x ∈ S := by
              by_cases hxpq : x ∈ ({p, q} : Finset V)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hxpq
                rcases hxpq with rfl | rfl <;> assumption
              · obtain ⟨rfl, _⟩ := hcross x (Finset.mem_sdiff.mpr ⟨hxB, hxpq⟩)
                  y (Finset.mem_compl.mpr hyB) hxy
                exact hzS
            refine Or.inr ⟨⟨Or.inl (Or.inl (Or.inl hxy)), hxS, hyS⟩, ?_⟩
            rintro (heq | heq | heq) <;> simp only [Sym2.eq_iff] at heq <;>
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hyB (by assumption)
        · have hxS : x ∈ S := mem_shrinkSet.mpr (Or.inl hxB)
          have hyS : y ∈ S := by
            by_cases hyB : y ∈ B
            · by_cases hypq : y ∈ ({p, q} : Finset V)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hypq
                rcases hypq with rfl | rfl <;> assumption
              · obtain ⟨rfl, _⟩ := hcross y (Finset.mem_sdiff.mpr ⟨hyB, hypq⟩)
                  x (Finset.mem_compl.mpr hxB) hxy.symm
                exact hzS
            · exact mem_shrinkSet.mpr (Or.inl hyB)
          refine Or.inr ⟨⟨Or.inl (Or.inl (Or.inl hxy)), hxS, hyS⟩, ?_⟩
          rintro (heq | heq | heq) <;> simp only [Sym2.eq_iff] at heq <;>
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxB (by assumption)
      · rintro (⟨⟨h1 | ⟨_, h2⟩, _, _⟩, hne⟩ | ⟨⟨h1, _, _⟩, hnotT⟩)
        · exact ⟨h1, hne⟩
        · exact (hne h2).elim
        · refine ⟨?_, fun heq ↦ hnotT (Or.inl heq)⟩
          rcases h1 with ((hG | ⟨_, h2⟩) | ⟨_, h2⟩) | ⟨_, h2⟩
          · exact hG
          · exact (hnotT (Or.inl h2)).elim
          · exact (hnotT (Or.inr (Or.inl (h2.trans Sym2.eq_swap)))).elim
          · exact (hnotT (Or.inr (Or.inr (h2.trans Sym2.eq_swap)))).elim
  have hEB_disj_ES : Disjoint EB_no ES_no := by
    rw [Set.disjoint_left]
    intro e heB heS
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hxB, hyB⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp heB.1)
      obtain ⟨_, hxS, hyS⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp heS.1)
      have hx3 : x ∈ ({p, q, z} : Finset V) := hBS_inter ▸ Finset.mem_inter.mpr ⟨hxB, hxS⟩
      have hy3 : y ∈ ({p, q, z} : Finset V) := hBS_inter ▸ Finset.mem_inter.mpr ⟨hyB, hyS⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hy3
      apply heS.2
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
      · exact (hxy.ne rfl).elim
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact (hxy.ne rfl).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact (hxy.ne rfl).elim
  -- Every edge in ES_no' lies inside S' = S \ {z} (since s(z, v) is the unique edge at z in ES_no)
  have hES'_on_S' : ∀ e ∈ ES_no', ∀ u ∈ e, u ∈ S' := by
    intro e ⟨⟨heS, hnotT⟩, hnezv⟩ u hu
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hadj3, haS, hbS⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp heS)
      have hadjG : G.Adj a b := by
        simp only [G3, addEdge_adj] at hadj3
        rcases hadj3 with ((hG | ⟨_, h2⟩) | ⟨_, h2⟩) | ⟨_, h2⟩
        · exact hG
        · exact (hnotT (Or.inl h2)).elim
        · exact (hnotT (Or.inr (Or.inl (h2.trans Sym2.eq_swap)))).elim
        · exact (hnotT (Or.inr (Or.inr (h2.trans Sym2.eq_swap)))).elim
      have hnotz : ∀ w ∈ s(a, b), w ≠ z := by
        intro w hw hwz; subst w
        have haz_or : (a = z ∧ b ≠ z) ∨ (b = z ∧ a ≠ z) := by
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Or.inl ⟨rfl, hadjG.ne.symm⟩
          · exact Or.inr ⟨rfl, hadjG.ne⟩
        rcases haz_or with ⟨haz, hbz⟩ | ⟨hbz, haz⟩
        · subst a
          have hbB : b ∉ B := fun hbB' ↦ by
            have hb3 : b ∈ ({p, q, z} : Finset V) := hBS_inter ▸ Finset.mem_inter.mpr ⟨hbB', hbS⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb3
            rcases hb3 with rfl | rfl | rfl
            · exact hnotT (Or.inr (Or.inl rfl))
            · exact hnotT (Or.inr (Or.inr rfl))
            · exact hbz rfl
          obtain ⟨_, rfl⟩ := hcross z (Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩)
            b (Finset.mem_compl.mpr hbB) hadjG
          exact hnezv rfl
        · subst b
          have haB : a ∉ B := fun haB' ↦ by
            have ha3 : a ∈ ({p, q, z} : Finset V) := hBS_inter ▸ Finset.mem_inter.mpr ⟨haB', haS⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha3
            rcases ha3 with rfl | rfl | rfl
            · exact hnotT (Or.inr (Or.inl Sym2.eq_swap))
            · exact hnotT (Or.inr (Or.inr Sym2.eq_swap))
            · exact haz rfl
          obtain ⟨_, rfl⟩ := hcross z (Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩)
            a (Finset.mem_compl.mpr haB) hadjG.symm
          exact hnezv Sym2.eq_swap
      refine Finset.mem_erase.mpr ⟨hnotz u hu, ?_⟩
      simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
  have hEB_on_B : ∀ e ∈ EB_no, ∀ u ∈ e, u ∈ B := fun e he u hu ↦ by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp he.1)
      simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
  have hEB_G3 : EB_no ⊆ G3.edgeSet := Set.sdiff_subset.trans fun e he ↦
    edgeSet_mono hGp_le_G3 (mem_edgeFinset.mp (Gp.edgeFinsetOn_subset_edgeFinset B
      (Finset.mem_coe.mp he)))
  have hES_G3 : ES_no ⊆ G3.edgeSet := Set.sdiff_subset.trans fun e he ↦
    mem_edgeFinset.mp (G3.edgeFinsetOn_subset_edgeFinset S (Finset.mem_coe.mp he))
  have hES'_G3 : ES_no' ⊆ G3.edgeSet := Set.sdiff_subset.trans hES_G3
  -- Full rank of EB_no = 2 * B.card - 3
  have hrk_EB_no : M.rk EB_no = 2 * B.card - 3 := by
    have hEB_ne : EB_no.Nonempty := by
      obtain ⟨u, huB, hupq⟩ : ∃ u ∈ B, u ∉ ({p, q} : Finset V) :=
        ⟨z, hzB, by simp [hpz.symm, hqz.symm]⟩
      obtain ⟨w, huw⟩ := hH1.2 ⟨u, huB⟩
      refine ⟨s(u, w.val),
        Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨huw, huB, w.property⟩), ?_⟩
      intro heq; rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hupq (by simp)
    have hge := hM_induce hGp_le_G3 hH1 EB_no {s(p, q)} Set.sdiff_subset
      (Set.singleton_subset_iff.mpr hpq_EB) disjoint_sdiff_self_left
      (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EB))
      hEB_ne (Set.singleton_nonempty _)
    have hrk1 : M.rk {s(p, q)} ≤ 1 := by
      have := M.rk_insert_le (M.isRkFinite_set ∅) s(p, q); simpa using this
    have hle := rk_le_two_mul_card_sub_three (G := G3) hEB_G3 (by omega) hEB_on_B
    dsimp only [M] at hge hrk1 ⊢; omega
  -- Helper: triangle-gluing `EB_no` with `FS ⊆ ES_no` bounds `rk(EB_no ∪ FS)` via `rk(FS ∪ T)`
  have htri_glue : ∀ FS : Set (Sym2 V), FS ⊆ ES_no →
      2 * B.card + M.rk (FS ∪ T) - 6 ≤ M.rk (EB_no ∪ FS) := by
    intro FS hFS
    have hemp_sp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := G3) (by simp) (by simp)
    have hT_G3 : (Tf : Set (Sym2 V)) ⊆ G3.edgeSet := by
      rw [hTf_coe]; intro e he
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hTf_card : Tf.card = 3 := by
      have h1 : s(p, q) ≠ s(z, p) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hpz h1
        · exact hqz h2
      have h2 : s(p, q) ≠ s(z, q) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpz h1
        · exact hpq h1
      have h3 : s(z, p) ≠ s(z, q) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hpq h2
        · exact hqz h1.symm
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    have hT_sp : (SimpleGraph.fromEdgeSet (Tf : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := G3) hT_G3 (by omega)
    obtain ⟨IB, _, hIB_sub, hIB_sp, hIB_card⟩ :=
      exists_lamanSparse_basis_superset (G := G3) hEB_G3 (J := ∅) (by simp) hemp_sp
    obtain ⟨IS, hT_sub_IS, hIS_sub, hIS_sp, hIS_card⟩ :=
      exists_lamanSparse_basis_superset (G := G3)
        (Set.union_subset (hFS.trans hES_G3) (hTf_coe ▸ hT_G3))
        (J := Tf) (by rw [hTf_coe]; exact Set.subset_union_right) hT_sp
    have hglue := isLamanSparse_triangle_glue (G := G3) hpq hpz hqz hBS_inter
      (hIB_sub.trans hEB_G3) (hIS_sub.trans (Set.union_subset (hFS.trans hES_G3) (hTf_coe ▸ hT_G3)))
      (fun e he ↦ hEB_on_B e (hIB_sub he))
      (fun e he u hu ↦ by
        rcases hIS_sub he with h1 | h2
        · induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨_, ha, hb⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp (hFS h1).1)
            simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
        · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
          rcases h2 with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hu <;>
            rcases hu with rfl | rfl <;> assumption)
      hIB_sp hIS_sp
      (hT_sub_IS (by simp [Tf])) (hT_sub_IS (by simp [Tf])) (hT_sub_IS (by simp [Tf]))
    have hIS_sdiff_sub : ((IS \ Tf : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ FS := by
      intro e he
      obtain ⟨heIS, henotT⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp he)
      exact (hIS_sub heIS).resolve_right (fun hm ↦ henotT (Finset.mem_coe.mp (hTf_coe.symm ▸ hm)))
    have hdisj_BI : Disjoint IB (IS \ Tf) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Set.disjoint_left.mp hEB_disj_ES (hIB_sub he1)
        (hFS (hIS_sdiff_sub (Finset.mem_coe.mpr he2)))
    have hle := card_le_rk_of_lamanSparse (G := G3)
      (Set.union_subset hEB_G3 (hFS.trans hES_G3))
      (by rw [Finset.coe_union]; exact Set.union_subset_union hIB_sub hIS_sdiff_sub) hglue
    rw [Finset.card_union_of_disjoint hdisj_BI, Finset.card_sdiff_of_subset hT_sub_IS,
      hIB_card, hIS_card, hTf_card] at hle
    have hIS_ge3 : 3 ≤ M.rk (FS ∪ T) := by
      change 3 ≤ (G3.rigidityMatroid 2).rk (FS ∪ T)
      rw [← hIS_card, ← hTf_card]; exact Finset.card_le_card hT_sub_IS
    dsimp only [M] at hrk_EB_no hIS_ge3 ⊢
    omega
  -- Now prove the rank bound for any nonempty proper partition E₁ ⊔ E₂ = Gno.edgeSet
  intro E₁ hE₁_sub hE₁_ne hE₂_ne
  let E₂ := Gno.edgeSet \ E₁
  rw [hrk_Gno_eq E₁ hE₁_sub, hrk_Gno_eq E₂ Set.sdiff_subset]
  -- Core argument under WLOG `s(z, v) ∈ E₁` (symmetric between E₁ and E₂)
  have hcore : ∀ X₁ X₂ : Set (Sym2 V),
      X₁ ⊆ Gno.edgeSet → X₂ ⊆ Gno.edgeSet → Disjoint X₁ X₂ → X₁ ∪ X₂ = Gno.edgeSet →
      X₁.Nonempty → X₂.Nonempty → s(z, v) ∈ X₁ →
      2 * Fintype.card V - 2 ≤ M.rk X₁ + M.rk X₂ := by
    intro X₁ X₂ hX₁ hX₂ hdisjX hUX hX₁ne hX₂ne hzvX₁
    let B₁ := X₁ ∩ EB_no
    let B₂ := X₂ ∩ EB_no
    let S₁ := X₁ ∩ ES_no
    let S₂ := X₂ ∩ ES_no
    let S₁' := S₁ \ {s(z, v)}
    have hX₁_eq : X₁ = B₁ ∪ S₁ := by
      ext e; simp only [B₁, S₁, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun he ↦ (hE_split ▸ hX₁ he).imp (⟨he, ·⟩) (⟨he, ·⟩), fun h ↦ h.elim (·.1) (·.1)⟩
    have hX₂_eq : X₂ = B₂ ∪ S₂ := by
      ext e; simp only [B₂, S₂, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun he ↦ (hE_split ▸ hX₂ he).imp (⟨he, ·⟩) (⟨he, ·⟩), fun h ↦ h.elim (·.1) (·.1)⟩
    have hB_part : B₁ ∪ B₂ = EB_no ∧ Disjoint B₁ B₂ := by
      refine ⟨?_, hdisjX.mono Set.inter_subset_left Set.inter_subset_left⟩
      ext e; simp only [B₁, B₂, Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim (·.2) (·.2), fun he ↦ ?_⟩
      have he1 : e ∈ Gno.edgeSet := hE_split.symm ▸ Or.inl he
      exact (hUX.symm ▸ he1).imp (⟨·, he⟩) (⟨·, he⟩)
    have hS_part : S₁ ∪ S₂ = ES_no ∧ Disjoint S₁ S₂ := by
      refine ⟨?_, hdisjX.mono Set.inter_subset_left Set.inter_subset_left⟩
      ext e; simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim (·.2) (·.2), fun he ↦ ?_⟩
      have he1 : e ∈ Gno.edgeSet := hE_split.symm ▸ Or.inr he
      exact (hUX.symm ▸ he1).imp (⟨·, he⟩) (⟨·, he⟩)
    have hzvS₁ : s(z, v) ∈ S₁ := ⟨hzvX₁, hzv_ES⟩
    have hS₁_eq : S₁ = insert s(z, v) S₁' := (Set.insert_eq_of_mem hzvS₁).symm.trans
      (by ext e; simp [S₁'])
    have hS₁'_sub : S₁' ⊆ ES_no' := Set.sdiff_subset_sdiff Set.inter_subset_right Set.Subset.rfl
    have hS₂_sub : S₂ ⊆ ES_no' := fun e he ↦
      ⟨he.2, fun heq ↦ Set.disjoint_left.mp hdisjX hzvX₁ (heq ▸ he.1)⟩
    have hS'_part : S₁' ∪ S₂ = ES_no' ∧ Disjoint S₁' S₂ := by
      refine ⟨?_, hS_part.2.mono_left Set.sdiff_subset⟩
      ext e; simp only [S₁', ES_no', Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, hne⟩ | h2)
        · exact ⟨h1.2, hne⟩
        · exact hS₂_sub h2
      · rintro ⟨heES, hne⟩
        rcases hS_part.1.symm ▸ heES with h1 | h2
        · exact Or.inl ⟨h1, hne⟩
        · exact Or.inr h2
    -- Case 1: B₂ = ∅ (so B₁ = EB_no, S₂ ≠ ∅) -> Triangle-Glue!
    by_cases hB₂ne : B₂.Nonempty
    · -- Case 2: B₁ = ∅ (so B₂ = EB_no, S₁ ≠ ∅) -> Triangle-Glue!
      by_cases hB₁ne : B₁.Nonempty
      · -- Both B₁ and B₂ are nonempty!
        have hB_ins1 : 2 * B.card - 2 ≤ M.rk (insert s(p, q) B₁) + M.rk B₂ :=
          hM_induce hGp_le_G3 hH1 (insert s(p, q) B₁) B₂
            (Set.insert_subset hpq_EB (Set.inter_subset_right.trans Set.sdiff_subset))
            (Set.inter_subset_right.trans Set.sdiff_subset)
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hB_part.2⟩)
            (by rw [Set.insert_union, hB_part.1, Set.insert_eq, Set.union_comm,
                  Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EB)])
            (Set.insert_nonempty _ _) hB₂ne
        have hB_ins2 : 2 * B.card - 2 ≤ M.rk B₁ + M.rk (insert s(p, q) B₂) := by
          have h := hM_induce hGp_le_G3 hH1 (insert s(p, q) B₂) B₁
            (Set.insert_subset hpq_EB (Set.inter_subset_right.trans Set.sdiff_subset))
            (Set.inter_subset_right.trans Set.sdiff_subset)
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2.2 rfl, hB_part.2.symm⟩)
            (by rw [Set.insert_union, Set.union_comm B₂ B₁, hB_part.1, Set.insert_eq,
                  Set.union_comm, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpq_EB)])
            (Set.insert_nonempty _ _) hB₁ne
          omega
        -- Subcase A vs Subcase B on whether S₂ is nonempty
        by_cases hS₂ne : S₂.Nonempty
        · -- Subcase B: B₁, B₂, S₁, S₂ all nonempty!
          have hS_ins1_T : 2 * S.card - 2 ≤ M.rk (S₁ ∪ T) + M.rk S₂ :=
            hM_induce le_rfl hH2 (S₁ ∪ T) S₂
              (Set.union_subset (Set.inter_subset_right.trans Set.sdiff_subset) hT_ES)
              (Set.inter_subset_right.trans Set.sdiff_subset)
              (Set.disjoint_union_left.mpr ⟨hS_part.2,
                Set.disjoint_left.mpr fun e heT heS2 ↦ heS2.2.2 heT⟩)
              (by rw [Set.union_right_comm, hS_part.1, Set.sdiff_union_of_subset hT_ES])
              (Set.Nonempty.inl ⟨s(z, v), hzvS₁⟩) hS₂ne
          have hS_ins2_T : 2 * S.card - 2 ≤
              M.rk (S₁' ∪ {s(z, p), s(z, q), s(z, v)}) + M.rk (insert s(p, q) S₂) := by
            let Lset : Set (Sym2 V) := S₁' ∪ {s(z, p), s(z, q), s(z, v)}
            have hL_ES : Lset ⊆ ES_full := by
              refine Set.union_subset (hS₁'_sub.trans (Set.sdiff_subset.trans Set.sdiff_subset)) ?_
              intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
              rcases he with rfl | rfl | rfl
              · exact hT_ES (Or.inr (Or.inl rfl))
              · exact hT_ES (Or.inr (Or.inr rfl))
              · exact hzv_ES.1
            have hdisj_L : Disjoint Lset (insert s(p, q) S₂) := by
              rw [Set.disjoint_left]
              intro e heL heR
              rcases Set.mem_insert_iff.mp heR with rfl | heS2
              · rcases heL with h1 | h2
                · exact (hS₁'_sub h1).1.2 (Or.inl rfl)
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h2
                  rcases h2 with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact hpz h1
                  · exact hqz h2
                  · exact hpz h1
                  · exact hpq h1
                  · exact hpz h1
                  · exact hqz h2
              · rcases heL with h1 | h2
                · exact Set.disjoint_left.mp hS'_part.2 h1 heS2
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
                  rcases h2 with rfl | rfl | rfl
                  · exact heS2.2.2 (Or.inr (Or.inl rfl))
                  · exact heS2.2.2 (Or.inr (Or.inr rfl))
                  · exact (hS₂_sub heS2).2 rfl
            have hU_L : Lset ∪ insert s(p, q) S₂ = ES_full := by
              ext e; simp only [Lset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ((h1 | h2) | (rfl | h3))
                · exact (hS₁'_sub h1).1.1
                · rcases h2 with rfl | rfl | rfl
                  · exact hT_ES (Or.inr (Or.inl rfl))
                  · exact hT_ES (Or.inr (Or.inr rfl))
                  · exact hzv_ES.1
                · exact hT_ES (Or.inl rfl)
                · exact h3.2.1
              · intro heF
                by_cases heT : e ∈ T
                · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at heT
                  rcases heT with rfl | rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl (Or.inr (Or.inl rfl))
                  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                · by_cases hezv : e = s(z, v)
                  · exact Or.inl (Or.inr (Or.inr (Or.inr hezv)))
                  · have hm : e ∈ ES_no' := ⟨⟨heF, heT⟩, hezv⟩
                    rcases hS'_part.1.symm ▸ hm with h1 | h2
                    · exact Or.inl (Or.inl h1)
                    · exact Or.inr (Or.inr h2)
            exact hM_induce le_rfl hH2 Lset (insert s(p, q) S₂) hL_ES
              (Set.insert_subset (hT_ES (Or.inl rfl))
                (Set.inter_subset_right.trans Set.sdiff_subset))
              hdisj_L hU_L (Set.Nonempty.inr (Set.insert_nonempty _ _)) (Set.insert_nonempty _ _)
          -- Bound M.rk (S₁ ∪ T) ≤ M.rk (insert s(p, q) S₁') + 3 and M.rk (S₁' ∪ Star)
          have hS₁T_le : M.rk (S₁ ∪ T) ≤ M.rk (insert s(p, q) S₁') + 3 := by
            have hsub : S₁ ∪ T ⊆ insert s(z, p) (insert s(z, q) (insert s(z, v)
                (insert s(p, q) S₁'))) := by
              intro e he; rcases he with h1 | h2
              · rw [hS₁_eq] at h1
                rcases Set.mem_insert_iff.mp h1 with rfl | h1'
                · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
                · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h1')))
              · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
                rcases h2 with rfl | rfl | rfl
                · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
                · exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            have h1 := M.rk_mono hsub
            have h2 := M.rk_insert_le
              (M.isRkFinite_set (insert s(z, q) (insert s(z, v) (insert s(p, q) S₁')))) s(z, p)
            have h3 := M.rk_insert_le
              (M.isRkFinite_set (insert s(z, v) (insert s(p, q) S₁'))) s(z, q)
            have h4 := M.rk_insert_le (M.isRkFinite_set (insert s(p, q) S₁')) s(z, v)
            omega
          have hStar_le3 : M.rk (S₁' ∪ {s(z, p), s(z, q), s(z, v)}) ≤ M.rk S₁' + 3 := by
            have hsub : S₁' ∪ {s(z, p), s(z, q), s(z, v)} ⊆
                insert s(z, p) (insert s(z, q) (insert s(z, v) S₁')) := by
              intro e he; rcases he with h1 | h2
              · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ h1))
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
                rcases h2 with rfl | rfl | rfl
                · exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
                · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            have h1 := M.rk_mono hsub
            have h2 := M.rk_insert_le
              (M.isRkFinite_set (insert s(z, q) (insert s(z, v) S₁'))) s(z, p)
            have h3 := M.rk_insert_le (M.isRkFinite_set (insert s(z, v) S₁')) s(z, q)
            have h4 := M.rk_insert_le (M.isRkFinite_set S₁') s(z, v)
            omega
          -- Edge-Glue Dichotomy on (B₂, S₂) and on (B₁, S₁')
          have hG3_add : G3.addEdge p q = G3 :=
            addEdge_eq_self_of_adj (G3.mem_edgeSet.mp hpq_G3)
          have hdic2 := rk_union_edge_glue_dichotomy (G := G3) (FA := B₂) (FB := S₂) hpq
            (hBS'_inter ▸ Finset.Subset.refl _)
            (hG3_add.symm ▸ (Set.inter_subset_right.trans hEB_G3))
            (hG3_add.symm ▸ (hS₂_sub.trans hES'_G3))
            (fun e he ↦ hEB_on_B e he.2) (fun e he ↦ hES'_on_S' e (hS₂_sub he))
            (fun hm ↦ hm.2.2 rfl) (fun hm ↦ hm.2.2 (Or.inl rfl))
          rw [hG3_add] at hdic2
          have hdic1 := rk_union_edge_glue_dichotomy (G := G3) (FA := B₁) (FB := S₁') hpq
            (hBS'_inter ▸ Finset.Subset.refl _)
            (hG3_add.symm ▸ (Set.inter_subset_right.trans hEB_G3))
            (hG3_add.symm ▸ (hS₁'_sub.trans hES'_G3))
            (fun e he ↦ hEB_on_B e he.2) (fun e he ↦ hES'_on_S' e (hS₁'_sub he))
            (fun hm ↦ hm.2.2 rfl) (fun hm ↦ (hS₁'_sub hm).1.2 (Or.inl rfl))
          rw [hG3_add] at hdic1
          have hX₁_ins : X₁ = insert s(z, v) (B₁ ∪ S₁') := by
            rw [hX₁_eq, hS₁_eq, Set.union_insert]
          have hB₁_le1 := M.rk_insert_le (M.isRkFinite_set B₁) s(p, q)
          have hS₁'_le1 := M.rk_insert_le (M.isRkFinite_set S₁') s(p, q)
          have hB₁_ge := M.rk_mono (Set.subset_insert s(p, q) B₁)
          have hS₁'_ge := M.rk_mono (Set.subset_insert s(p, q) S₁')
          -- Case split on whether B₁ and S₁' span s(p, q)
          by_cases hspB1 : M.rk (insert s(p, q) B₁) = M.rk B₁
          · by_cases hspS1 : M.rk (insert s(p, q) S₁') = M.rk S₁'
            · -- Case IV: both span s(p, q) -> Bridge-Glue Span Dichotomy!
              have hbr := rk_bridge_glue_of_span (G := G3) hpq hpz hqz hBS'_inter
                hzB hzS' hvS' hvB hpq_G3 hzp_G3 hzq_G3 hzv_G3
                (Set.inter_subset_right.trans hEB_G3) (hS₁'_sub.trans hES'_G3)
                (fun e he ↦ hEB_on_B e he.2) (fun e he ↦ hES'_on_S' e (hS₁'_sub he))
                (fun hm ↦ hm.2.2 rfl) (fun hm ↦ (hS₁'_sub hm).1.2 (Or.inl rfl))
                hspB1 hspS1
              have hX₁_ge : M.rk (B₁ ∪ S₁') ≤ M.rk X₁ :=
                M.rk_mono (hX₁_ins ▸ Set.subset_insert _ _)
              rw [hX₂_eq]
              dsimp only [M, B₁, B₂] at *
              rcases hdic2 with h2 | ⟨hspB2, hspS2, h2⟩
              · rcases hdic1 with h1 | ⟨_, _, h1⟩ <;> omega
              · rcases hbr with h1 | hstar2
                · rw [hX₁_ins]; omega
                · rcases hdic1 with h1 | ⟨_, _, h1⟩ <;> omega
            · -- Case II: B₁ spans s(p, q), S₁' does not
              have hX₁_ge : M.rk (B₁ ∪ S₁') ≤ M.rk X₁ :=
                M.rk_mono (hX₁_ins ▸ Set.subset_insert _ _)
              rw [hX₂_eq]
              dsimp only [M] at *
              rcases hdic1 with h1 | ⟨_, hbad, _⟩
              · rcases hdic2 with h2 | ⟨hspB2, hspS2, h2⟩ <;> omega
              · exact (hspS1 hbad).elim
          · by_cases hspS1 : M.rk (insert s(p, q) S₁') = M.rk S₁'
            · -- Case III: S₁' spans s(p, q), B₁ does not
              have hX₁_ge : M.rk (B₁ ∪ S₁') ≤ M.rk X₁ :=
                M.rk_mono (hX₁_ins ▸ Set.subset_insert _ _)
              rw [hX₂_eq]
              dsimp only [M] at *
              rcases hdic1 with h1 | ⟨hbad, _, _⟩
              · rcases hdic2 with h2 | ⟨hspB2, hspS2, h2⟩ <;> omega
              · exact (hspB1 hbad).elim
            · -- Case I: neither spans s(p, q) -> Bridge-Glue gives +1!
              have hB₁_boost : M.rk B₁ + M.rk S₁' + 1 ≤ M.rk X₁ := by
                have hemp_sp : (SimpleGraph.fromEdgeSet
                    ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
                  isLamanSparse_fromEdgeSet_of_card_le_three (G := G3) (by simp) (by simp)
                have hB₁_G3 : B₁ ⊆ G3.edgeSet := Set.inter_subset_right.trans hEB_G3
                obtain ⟨IB, _, hIB_F, hIB_sp, hIB_card⟩ :=
                  exists_lamanSparse_basis_superset (G := G3)
                    hB₁_G3 (J := ∅) (by simp) hemp_sp
                obtain ⟨IS', _, hIS'_F, hIS'_sp, hIS'_card⟩ :=
                  exists_lamanSparse_basis_superset (G := G3)
                    (hS₁'_sub.trans hES'_G3) (J := ∅) (by simp) hemp_sp
                have hIB_G : (IB : Set (Sym2 V)) ⊆ G3.edgeSet :=
                  hIB_F.trans hB₁_G3
                have hIS'_G : (IS' : Set (Sym2 V)) ⊆ G3.edgeSet :=
                  hIS'_F.trans (hS₁'_sub.trans hES'_G3)
                have hIBp_sp : (SimpleGraph.fromEdgeSet
                    ((insert s(p, q) IB : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
                  have hIB_ind : M.Indep (IB : Set (Sym2 V)) :=
                    (indep_rigidityMatroid_two_iff_isLamanSparse hIB_G).mpr hIB_sp
                  have hnot_cl : s(p, q) ∉ M.closure (IB : Set (Sym2 V)) := fun hm ↦ by
                    have hcl : s(p, q) ∈ M.closure B₁ := M.closure_subset_closure hIB_F hm
                    have heq := M.closure_insert_eq_of_mem_closure hcl
                    apply hspB1
                    rw [← M.rk_closure_eq, heq, M.rk_closure_eq]
                  have hind' : M.Indep (insert s(p, q) (IB : Set (Sym2 V))) :=
                    (hIB_ind.notMem_closure_iff_of_notMem (fun hm ↦ (hIB_F hm).2.2 rfl)
                      (by rw [G3.rigidityMatroid_ground 2]; exact hpq_G3)).mp hnot_cl
                  exact (indep_rigidityMatroid_two_iff_isLamanSparse
                    (by rw [Finset.coe_insert]; exact Set.insert_subset hpq_G3 hIB_G)).mp
                    (by rwa [Finset.coe_insert])
                have hIS'p_sp : (SimpleGraph.fromEdgeSet
                    ((insert s(p, q) IS' : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
                  have hIS'_ind : M.Indep (IS' : Set (Sym2 V)) :=
                    (indep_rigidityMatroid_two_iff_isLamanSparse hIS'_G).mpr hIS'_sp
                  have hnot_cl : s(p, q) ∉ M.closure (IS' : Set (Sym2 V)) := fun hm ↦ by
                    have hcl : s(p, q) ∈ M.closure S₁' := M.closure_subset_closure hIS'_F hm
                    have heq := M.closure_insert_eq_of_mem_closure hcl
                    apply hspS1
                    rw [← M.rk_closure_eq, heq, M.rk_closure_eq]
                  have hind' : M.Indep (insert s(p, q) (IS' : Set (Sym2 V))) :=
                    (hIS'_ind.notMem_closure_iff_of_notMem (fun hm ↦ (hS₁'_sub (hIS'_F hm)).1.2
                      (Or.inl rfl))
                      (by rw [G3.rigidityMatroid_ground 2]; exact hpq_G3)).mp hnot_cl
                  exact (indep_rigidityMatroid_two_iff_isLamanSparse
                    (by rw [Finset.coe_insert]; exact Set.insert_subset hpq_G3 hIS'_G)).mp
                    (by rwa [Finset.coe_insert])
                have hbr_sp := isLamanSparse_bridge_glue (G := G3) hpq hBS'_inter
                  hzB hzS' hvS' hvB hpq_G3 hzv_G3 hIB_G hIS'_G
                  (fun e he ↦ hEB_on_B e (hIB_F he).2)
                  (fun e he ↦ hES'_on_S' e (hS₁'_sub (hIS'_F he)))
                  (fun hm ↦ (hIB_F hm).2.2 rfl)
                  (fun hm ↦ (hS₁'_sub (hIS'_F hm)).1.2 (Or.inl rfl)) hIBp_sp hIS'p_sp
                have hdisj_BS : Disjoint IB IS' := by
                  rw [Finset.disjoint_left]
                  intro e he1 he2
                  exact Set.disjoint_left.mp hEB_disj_ES (hIB_F he1).2 (hS₁'_sub (hIS'_F he2)).1
                have hzv_not : s(z, v) ∉ IB ∪ IS' := by
                  intro hm; rcases Finset.mem_union.mp hm with h1 | h2
                  · exact hvB (hEB_on_B _ (hIB_F h1).2 v (by simp))
                  · exact hzS' (hES'_on_S' _ (hS₁'_sub (hIS'_F h2)) z (by simp))
                have hle := card_le_rk_of_lamanSparse (G := G3)
                  (hX₁.trans (edgeSet_mono hGno_le_G3))
                  (by
                    rw [hX₁_ins, Finset.coe_insert, Finset.coe_union]
                    exact Set.insert_subset_insert (Set.union_subset_union hIB_F hIS'_F))
                  hbr_sp
                rw [Finset.card_insert_of_notMem hzv_not, Finset.card_union_of_disjoint hdisj_BS,
                  hIB_card, hIS'_card] at hle
                exact hle
              rw [hX₂_eq]
              dsimp only [M] at *
              rcases hdic2 with h2 | ⟨hspB2, hspS2, h2⟩ <;> omega
        · -- Subcase A: S₂ = ∅ (so S₁ = ES_no, S₁' = ES_no', X₂ = B₂)
          have hS₂e : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hS₂ne
          have hS₁_full : S₁ = ES_no := by rw [← hS_part.1, hS₂e, Set.union_empty]
          have hS₁'_full : S₁' = ES_no' := by rw [← hS'_part.1, hS₂e, Set.union_empty]
          have hX₂_B2 : X₂ = B₂ := by rw [hX₂_eq, hS₂e, Set.union_empty]
          have hX₁_ins : X₁ = insert s(z, v) (B₁ ∪ ES_no') := by
            rw [hX₁_eq, hS₁_eq, hS₁'_full, Set.union_insert]
          -- Compute M.rk (insert s(p, q) ES_no') ≥ 2 * S.card - 5
          have hES'_ins_ge : 2 * S.card - 5 ≤ M.rk (insert s(p, q) ES_no') := by
            let Star : Set (Sym2 V) := {s(z, p), s(z, q), s(z, v)}
            have hStar_ES : Star ⊆ ES_full := by
              intro e he; simp only [Star, Set.mem_insert_iff, Set.mem_singleton_iff] at he
              rcases he with rfl | rfl | rfl
              · exact hT_ES (Or.inr (Or.inl rfl))
              · exact hT_ES (Or.inr (Or.inr rfl))
              · exact hzv_ES.1
            have hdisj_st : Disjoint (insert s(p, q) ES_no') Star := by
              rw [Set.disjoint_left]
              intro e h1 h2
              simp only [Star, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
              rcases Set.mem_insert_iff.mp h1 with rfl | h1'
              · rcases h2 with h | h | h <;> simp only [Sym2.eq_iff] at h <;>
                  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hpz h1
                · exact hqz h2
                · exact hpz h1
                · exact hpq h1
                · exact hpz h1
                · exact hvB (h1 ▸ hpB)
              · rcases h2 with rfl | rfl | rfl
                · exact h1'.1.2 (Or.inr (Or.inl rfl))
                · exact h1'.1.2 (Or.inr (Or.inr rfl))
                · exact h1'.2 rfl
            have hU_st : insert s(p, q) ES_no' ∪ Star = ES_full := by
              ext e; simp only [Star, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ((rfl | h1) | (rfl | rfl | rfl))
                · exact hT_ES (Or.inl rfl)
                · exact h1.1.1
                · exact hT_ES (Or.inr (Or.inl rfl))
                · exact hT_ES (Or.inr (Or.inr rfl))
                · exact hzv_ES.1
              · intro heF
                by_cases heT : e ∈ T
                · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at heT
                  rcases heT with rfl | rfl | rfl
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                · by_cases hezv : e = s(z, v)
                  · exact Or.inr (Or.inr (Or.inr hezv))
                  · exact Or.inl (Or.inr ⟨⟨heF, heT⟩, hezv⟩)
            have hbd := hM_induce le_rfl hH2 (insert s(p, q) ES_no') Star
              (Set.insert_subset (hT_ES (Or.inl rfl))
                (Set.sdiff_subset.trans Set.sdiff_subset))
              hStar_ES hdisj_st hU_st (Set.insert_nonempty _ _) (Set.insert_nonempty _ _)
            change 2 * S.card - 2 ≤ _ at hbd
            have hst3 : M.rk Star ≤ 3 := by
              have h1 := M.rk_insert_le (M.isRkFinite_set (insert s(z, q) {s(z, v)})) s(z, p)
              have h2 := M.rk_insert_le (M.isRkFinite_set {s(z, v)}) s(z, q)
              have h3 : M.rk {s(z, v)} ≤ 1 :=
                (M.rk_le_ncard (Set.toFinite {s(z, v)})).trans (by simp)
              change M.rk (insert s(z, p) (insert s(z, q) {s(z, v)})) ≤ 3
              omega
            omega
          by_cases hspES : M.rk (insert s(p, q) ES_no') = M.rk ES_no'
          · -- ES_no' already spans s(p, q): glue basis of ES_no' with basis of insert s(p,q) B₁
            have hemp_sp : (SimpleGraph.fromEdgeSet
                ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
              isLamanSparse_fromEdgeSet_of_card_le_three (G := G3) (by simp) (by simp)
            have hsing_sp : (SimpleGraph.fromEdgeSet
                (({s(p, q)} : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
              isLamanSparse_fromEdgeSet_of_card_le_three (G := G3)
                (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpq_G3) (by simp)
            obtain ⟨IS', _, hIS'_F, hIS'_sp, hIS'_card⟩ :=
              exists_lamanSparse_basis_superset (G := G3) hES'_G3 (J := ∅) (by simp) hemp_sp
            obtain ⟨IB, hpq_sub, hIB_F, hIB_sp, hIB_card⟩ :=
              exists_lamanSparse_basis_superset (G := G3)
                (Set.insert_subset hpq_G3 (Set.inter_subset_right.trans hEB_G3))
                (J := {s(p, q)})
                (by
                  rw [Finset.coe_singleton]
                  exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
                hsing_sp
            have hpq_IB : s(p, q) ∈ IB := hpq_sub (Finset.mem_singleton_self _)
            have hIB_er_F : ((IB.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ B₁ := by
              intro e he
              obtain ⟨hne, heIB⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
              exact (Set.mem_insert_iff.mp (hIB_F heIB)).resolve_left hne
            have hglue := isLamanSparse_edge_glue (G := G3) hpq
              (by rw [Finset.inter_comm, hBS'_inter])
              (hIS'_F.trans hES'_G3)
              (hIB_F.trans (Set.insert_subset hpq_G3 (Set.inter_subset_right.trans hEB_G3)))
              (fun e he ↦ hES'_on_S' e (hIS'_F he))
              (fun e he u hu ↦ by
                rcases Set.mem_insert_iff.mp (hIB_F he) with rfl | h1
                · simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
                · exact hEB_on_B e h1.2 u hu)
              hIS'_sp hIB_sp hpq_IB
            have hdisj_SI : Disjoint IS' (IB.erase s(p, q)) := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              exact Set.disjoint_left.mp hEB_disj_ES (hIB_er_F (Finset.mem_coe.mpr he2)).2
                (hIS'_F he1).1
            have hle := card_le_rk_of_lamanSparse (G := G3)
              (hX₁.trans (edgeSet_mono hGno_le_G3))
              (by
                rw [hX₁_ins, Finset.coe_union]
                exact (Set.union_subset (hIS'_F.trans Set.subset_union_right)
                  (hIB_er_F.trans Set.subset_union_left)).trans (Set.subset_insert _ _))
              hglue
            rw [Finset.card_union_of_disjoint hdisj_SI, Finset.card_erase_of_mem hpq_IB,
              hIS'_card, hIB_card] at hle
            have hpos : 1 ≤ M.rk (insert s(p, q) B₁) := by
              change 1 ≤ (G3.rigidityMatroid 2).rk (insert s(p, q) B₁)
              rw [← hIB_card]; exact Finset.card_pos.mpr ⟨s(p, q), hpq_IB⟩
            rw [hX₂_B2]; dsimp only [M, B₁, B₂] at *; omega
          · -- ES_no' does NOT span s(p, q): rk(ES_no') = rk(insert s(p,q) ES_no') - 1 ≥ 2|S| - 6
            have hES'_le1 := M.rk_insert_le (M.isRkFinite_set ES_no') s(p, q)
            have hES'_ge := M.rk_mono (Set.subset_insert s(p, q) ES_no')
            by_cases hspB1 : M.rk (insert s(p, q) B₁) = M.rk B₁
            · have hG3_add : G3.addEdge p q = G3 :=
                addEdge_eq_self_of_adj (G3.mem_edgeSet.mp hpq_G3)
              have hdic := rk_union_edge_glue_dichotomy (G := G3) (FA := B₁) (FB := ES_no') hpq
                (hBS'_inter ▸ Finset.Subset.refl _)
                (hG3_add.symm ▸ (Set.inter_subset_right.trans hEB_G3))
                (hG3_add.symm ▸ hES'_G3)
                (fun e he ↦ hEB_on_B e he.2) hES'_on_S'
                (fun hm ↦ hm.2.2 rfl) (fun hm ↦ hm.1.2 (Or.inl rfl))
              rw [hG3_add] at hdic
              have hX₁_ge : M.rk (B₁ ∪ ES_no') ≤ M.rk X₁ :=
                M.rk_mono (hX₁_ins ▸ Set.subset_insert _ _)
              rw [hX₂_B2]; dsimp only [M] at *
              rcases hdic with h1 | ⟨_, hbad, _⟩
              · omega
              · exact (hspES hbad).elim
            · -- Neither spans s(p, q): Bridge-Glue gives +1!
              have hB₁_le1 := M.rk_insert_le (M.isRkFinite_set B₁) s(p, q)
              have hB₁_ge := M.rk_mono (Set.subset_insert s(p, q) B₁)
              have hemp_sp : (SimpleGraph.fromEdgeSet
                  ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
                isLamanSparse_fromEdgeSet_of_card_le_three (G := G3) (by simp) (by simp)
              have hB₁_G3 : B₁ ⊆ G3.edgeSet := Set.inter_subset_right.trans hEB_G3
              obtain ⟨IB, _, hIB_F, hIB_sp, hIB_card⟩ :=
                exists_lamanSparse_basis_superset (G := G3)
                  hB₁_G3 (J := ∅) (by simp) hemp_sp
              obtain ⟨IS', _, hIS'_F, hIS'_sp, hIS'_card⟩ :=
                exists_lamanSparse_basis_superset (G := G3) hES'_G3 (J := ∅) (by simp) hemp_sp
              have hIB_G : (IB : Set (Sym2 V)) ⊆ G3.edgeSet :=
                hIB_F.trans hB₁_G3
              have hIS'_G : (IS' : Set (Sym2 V)) ⊆ G3.edgeSet := hIS'_F.trans hES'_G3
              have hIBp_sp : (SimpleGraph.fromEdgeSet
                  ((insert s(p, q) IB : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
                have hIB_ind : M.Indep (IB : Set (Sym2 V)) :=
                  (indep_rigidityMatroid_two_iff_isLamanSparse hIB_G).mpr hIB_sp
                have hnot_cl : s(p, q) ∉ M.closure (IB : Set (Sym2 V)) := fun hm ↦ by
                  have heq := M.closure_insert_eq_of_mem_closure (M.closure_subset_closure hIB_F hm)
                  apply hspB1; rw [← M.rk_closure_eq, heq, M.rk_closure_eq]
                have hind' : M.Indep (insert s(p, q) (IB : Set (Sym2 V))) :=
                  (hIB_ind.notMem_closure_iff_of_notMem (fun hm ↦ (hIB_F hm).2.2 rfl)
                    (by rw [G3.rigidityMatroid_ground 2]; exact hpq_G3)).mp hnot_cl
                exact (indep_rigidityMatroid_two_iff_isLamanSparse
                  (by rw [Finset.coe_insert]; exact Set.insert_subset hpq_G3 hIB_G)).mp
                  (by rwa [Finset.coe_insert])
              have hIS'p_sp : (SimpleGraph.fromEdgeSet
                  ((insert s(p, q) IS' : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
                have hIS'_ind : M.Indep (IS' : Set (Sym2 V)) :=
                  (indep_rigidityMatroid_two_iff_isLamanSparse hIS'_G).mpr hIS'_sp
                have hnot_cl : s(p, q) ∉ M.closure (IS' : Set (Sym2 V)) := fun hm ↦ by
                  have heq :=
                    M.closure_insert_eq_of_mem_closure (M.closure_subset_closure hIS'_F hm)
                  apply hspES; rw [← M.rk_closure_eq, heq, M.rk_closure_eq]
                have hind' : M.Indep (insert s(p, q) (IS' : Set (Sym2 V))) :=
                  (hIS'_ind.notMem_closure_iff_of_notMem (fun hm ↦ (hIS'_F hm).1.2 (Or.inl rfl))
                    (by rw [G3.rigidityMatroid_ground 2]; exact hpq_G3)).mp hnot_cl
                exact (indep_rigidityMatroid_two_iff_isLamanSparse
                  (by rw [Finset.coe_insert]; exact Set.insert_subset hpq_G3 hIS'_G)).mp
                  (by rwa [Finset.coe_insert])
              have hbr_sp := isLamanSparse_bridge_glue (G := G3) hpq hBS'_inter
                hzB hzS' hvS' hvB hpq_G3 hzv_G3 hIB_G hIS'_G
                (fun e he ↦ hEB_on_B e (hIB_F he).2) (fun e he ↦ hES'_on_S' e (hIS'_F he))
                (fun hm ↦ (hIB_F hm).2.2 rfl) (fun hm ↦ (hIS'_F hm).1.2 (Or.inl rfl))
                hIBp_sp hIS'p_sp
              have hdisj_BS : Disjoint IB IS' := by
                rw [Finset.disjoint_left]
                intro e he1 he2
                exact Set.disjoint_left.mp hEB_disj_ES (hIB_F he1).2 (hIS'_F he2).1
              have hzv_not : s(z, v) ∉ IB ∪ IS' := by
                intro hm; rcases Finset.mem_union.mp hm with h1 | h2
                · exact hvB (hEB_on_B _ (hIB_F h1).2 v (by simp))
                · exact hzS' (hES'_on_S' _ (hIS'_F h2) z (by simp))
              have hle := card_le_rk_of_lamanSparse (G := G3)
                (hX₁.trans (edgeSet_mono hGno_le_G3))
                (by
                  rw [hX₁_ins, Finset.coe_insert, Finset.coe_union]
                  exact Set.insert_subset_insert (Set.union_subset_union hIB_F hIS'_F))
                hbr_sp
              rw [Finset.card_insert_of_notMem hzv_not, Finset.card_union_of_disjoint hdisj_BS,
                hIB_card, hIS'_card] at hle
              rw [hX₂_B2]; dsimp only [M] at *; omega
      · -- Case 2: B₁ = ∅, so B₂ = EB_no, X₁ = S₁ (nonempty), X₂ = EB_no ∪ S₂
        have hB₁e : B₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hB₁ne
        have hB₂_full : B₂ = EB_no := by rw [← hB_part.1, hB₁e, Set.empty_union]
        have h1 := htri_glue S₂ Set.inter_subset_right
        have h2 := hM_induce le_rfl hH2 S₁ (S₂ ∪ T)
          (Set.inter_subset_right.trans Set.sdiff_subset)
          (Set.union_subset (Set.inter_subset_right.trans Set.sdiff_subset) hT_ES)
          (Set.disjoint_union_right.mpr ⟨hS_part.2,
            Set.disjoint_left.mpr fun e heS1 heT ↦ heS1.2.2 heT⟩)
          (by rw [← Set.union_assoc, hS_part.1, Set.sdiff_union_of_subset hT_ES])
          ⟨s(z, v), hzvS₁⟩ (Set.Nonempty.inr ⟨s(p, q), Or.inl rfl⟩)
        change 2 * S.card - 2 ≤ _ at h2
        rw [hX₁_eq, hB₁e, Set.empty_union, hX₂_eq, hB₂_full]
        omega
    · -- Case 1: B₂ = ∅, so B₁ = EB_no, X₂ = S₂ (nonempty), X₁ = EB_no ∪ S₁
      have hB₂e : B₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hB₂ne
      have hB₁_full : B₁ = EB_no := by rw [← hB_part.1, hB₂e, Set.union_empty]
      have hS₂ne : S₂.Nonempty := by rw [hX₂_eq, hB₂e, Set.empty_union] at hX₂ne; exact hX₂ne
      have h1 := htri_glue S₁ Set.inter_subset_right
      have h2 := hM_induce le_rfl hH2 (S₁ ∪ T) S₂
        (Set.union_subset (Set.inter_subset_right.trans Set.sdiff_subset) hT_ES)
        (Set.inter_subset_right.trans Set.sdiff_subset)
        (Set.disjoint_union_left.mpr ⟨hS_part.2,
          Set.disjoint_left.mpr fun e heT heS2 ↦ heS2.2.2 heT⟩)
        (by rw [Set.union_right_comm, hS_part.1, Set.sdiff_union_of_subset hT_ES])
        (Set.Nonempty.inl ⟨s(z, v), hzvS₁⟩) hS₂ne
      change 2 * S.card - 2 ≤ _ at h2
      rw [hX₁_eq, hB₁_full, hX₂_eq, hB₂e, Set.empty_union]
      omega
  by_cases hzv1 : s(z, v) ∈ E₁
  · exact hcore E₁ E₂ hE₁_sub Set.sdiff_subset disjoint_sdiff_self_right
      (Set.union_sdiff_cancel hE₁_sub) hE₁_ne hE₂_ne hzv1
  · have hzv2 : s(z, v) ∈ E₂ := ⟨hE_split.symm ▸ Or.inr hzv_ES, hzv1⟩
    have h := hcore E₂ E₁ Set.sdiff_subset hE₁_sub disjoint_sdiff_self_left
      (by rw [Set.union_comm]; exact Set.union_sdiff_cancel hE₁_sub) hE₂_ne hE₁_ne hzv2
    omega

/-- Corollary of `isMConnected_deleteEdges_of_shrink_gluing`: `G` itself is `IsMConnected`. -/
theorem isMConnected_of_shrink_gluing [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∈ B)
    (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hvB : v ∉ B) (hzv : G.Adj z v)
    (hcross : ∀ a ∈ B \ {p, q}, ∀ b ∈ Bᶜ, G.Adj a b → a = z ∧ b = v)
    (hH1 : ((G.addEdge p q).induce (B : Set V)).IsMConnected)
    (hH2 : (shrinkGraph G B p q z).IsMConnected) :
    G.IsMConnected :=
  (isMConnected_deleteEdges_of_shrink_gluing hpB hqB hzB hpq hpz hqz hvB hzv hcross hH1 hH2).of_le
    (G.deleteEdges_le _)

end ShrinkGluing

/-! ### 2. $M$-Admissibility, Minimal $M$-Connectivity, and Deletion Lemmas -/

section MAdmissibility

variable [Fintype V]

/-- `v` is $M$-admissible via non-adjacent neighbors `x, y` if `deg v = 3` and
`G.oneReduce v x y` is `IsMConnected`. -/
def IsMAdmAt [DecidableEq V] (G : SimpleGraph V) (v x y : V) : Prop :=
  Nat.card (G.neighborSet v) = 3 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
    (G.oneReduce v x y).IsMConnected

/-- Expansion lemma for `SimpleGraph.IsMAdmAt`. -/
@[simp] theorem isMAdmAt_iff [DecidableEq V] {G : SimpleGraph V} {v x y : V} :
    G.IsMAdmAt v x y ↔
      Nat.card (G.neighborSet v) = 3 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        (G.oneReduce v x y).IsMConnected :=
  Iff.rfl

/-- `v` is $M$-admissible if some non-adjacent pair of neighbors makes `G.oneReduce v x y`
`IsMConnected`. -/
def IsMAdm [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y : V, G.IsMAdmAt v x y

/-- Expansion lemma for `SimpleGraph.IsMAdm`. -/
@[simp] theorem isMAdm_iff [DecidableEq V] {G : SimpleGraph V} {v : V} :
    G.IsMAdm v ↔ ∃ x y : V, G.IsMAdmAt v x y :=
  Iff.rfl

/-- `v` is $3$-$M$-admissible via `x, y` if `G.oneReduce v x y` is both `IsMConnected` and
$3$-vertex-connected. -/
def IsThreeAdmMAt [DecidableEq V] (G : SimpleGraph V) (v x y : V) : Prop :=
  G.IsMAdmAt v x y ∧ (G.oneReduce v x y).IsVertexConnected 3

/-- Expansion lemma for `SimpleGraph.IsThreeAdmMAt`. -/
@[simp] theorem isThreeAdmMAt_iff [DecidableEq V] {G : SimpleGraph V} {v x y : V} :
    G.IsThreeAdmMAt v x y ↔ G.IsMAdmAt v x y ∧ (G.oneReduce v x y).IsVertexConnected 3 :=
  Iff.rfl

/-- `v` is $3$-$M$-admissible if some pair `x, y` makes `G.oneReduce v x y` both `IsMConnected`
and $3$-vertex-connected. -/
def IsThreeAdmM [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y : V, G.IsThreeAdmMAt v x y

/-- Expansion lemma for `SimpleGraph.IsThreeAdmM`. -/
@[simp] theorem isThreeAdmM_iff [DecidableEq V] {G : SimpleGraph V} {v : V} :
    G.IsThreeAdmM v ↔ ∃ x y : V, G.IsThreeAdmMAt v x y :=
  Iff.rfl

/-- `G` is minimally $M$-connected except possibly at edge `ab` if `G` is `IsMConnected` and
deleting any edge other than `s(a, b)` destroys `IsMConnected`. -/
def IsMinMConnExcept (G : SimpleGraph V) (a b : V) : Prop :=
  G.IsMConnected ∧ ∀ e ∈ G.edgeSet, e ≠ s(a, b) → ¬ (G.deleteEdges {e}).IsMConnected

/-- Expansion lemma for `SimpleGraph.IsMinMConnExcept`. -/
@[simp] theorem isMinMConnExcept_iff {G : SimpleGraph V} {a b : V} :
    G.IsMinMConnExcept a b ↔
      G.IsMConnected ∧ ∀ e ∈ G.edgeSet, e ≠ s(a, b) → ¬ (G.deleteEdges {e}).IsMConnected :=
  Iff.rfl

/-- `G` is minimally $M$-connected if `G` is `IsMConnected` and deleting any edge destroys
`IsMConnected`. -/
def IsMinMConnected (G : SimpleGraph V) : Prop :=
  G.IsMConnected ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsMConnected

/-- Expansion lemma for `SimpleGraph.IsMinMConnected`. -/
@[simp] theorem isMinMConnected_iff {G : SimpleGraph V} :
    G.IsMinMConnected ↔ G.IsMConnected ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsMConnected :=
  Iff.rfl

/-- Symmetry of `IsMinMConnExcept` in `a` and `b`. -/
theorem IsMinMConnExcept.symm {G : SimpleGraph V} {a b : V} (h : G.IsMinMConnExcept a b) :
    G.IsMinMConnExcept b a :=
  ⟨h.1, fun e he hne ↦ h.2 e he (by rwa [Sym2.eq_swap])⟩

/-- Every minimally $M$-connected graph is minimally $M$-connected except at any pair `a, b`. -/
theorem IsMinMConnected.isMinMConnExcept {G : SimpleGraph V} (h : G.IsMinMConnected) (a b : V) :
    G.IsMinMConnExcept a b :=
  ⟨h.1, fun e he _ ↦ h.2 e he⟩

/-- If `G.IsMinMConnExcept a b` and `G - ab` is not `IsMConnected`, then `G.IsMinMConnected`. -/
theorem isMinMConnected_of_isMinMConnExcept {G : SimpleGraph V} {a b : V}
    (h : G.IsMinMConnExcept a b) (hnot : ¬ (G.deleteEdges {s(a, b)}).IsMConnected) :
    G.IsMinMConnected := by
  classical
  exact ⟨h.1, fun e he ↦ if heq : e = s(a, b) then heq ▸ hnot else h.2 e he heq⟩

/-- Every circuit-admissible reduction is $M$-admissible. -/
theorem IsCircuitAdmAt.isMAdmAt [DecidableEq V] {G : SimpleGraph V} {v x y : V}
    (h : G.IsCircuitAdmAt v x y) : G.IsMAdmAt v x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.isMConnected⟩

/-- Every circuit-admissible vertex is $M$-admissible. -/
theorem IsCircuitAdm.isMAdm [DecidableEq V] {G : SimpleGraph V} {v : V} (h : G.IsCircuitAdm v) :
    G.IsMAdm v := by
  obtain ⟨x, y, hxy⟩ := h; exact ⟨x, y, hxy.isMAdmAt⟩

/-- Every $3$-admissible circuit reduction is $3$-$M$-admissible. -/
theorem IsThreeAdmAt.isThreeAdmMAt [DecidableEq V] {G : SimpleGraph V} {v x y : V}
    (h : G.IsThreeAdmAt v x y) : G.IsThreeAdmMAt v x y :=
  ⟨h.1.isMAdmAt, h.2⟩

/-- Every $3$-admissible vertex of a planar circuit is $3$-$M$-admissible. -/
theorem IsThreeAdm.isThreeAdmM [DecidableEq V] {G : SimpleGraph V} {v : V} (h : G.IsThreeAdm v) :
    G.IsThreeAdmM v := by
  obtain ⟨x, y, hxy⟩ := h; exact ⟨x, y, hxy.isThreeAdmMAt⟩

omit [Fintype V] in
/-- Every $3$-connected graph remains $3$-connected upon adding edges. -/
theorem IsVertexConnected.of_le {G H : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (hGH : G ≤ H) : H.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_iff] at hG ⊢
  refine ⟨hG.1, fun s hs u v ↦ ?_⟩
  obtain ⟨w⟩ := hG.2 hs u v
  have hle : G.induce sᶜ ≤ H.induce sᶜ := fun _ _ hab ↦ hGH hab
  exact ⟨w.mapLe hle⟩

/-- **Non-Admissibility of Deleted-Edge Endpoints**: if `G.IsMinMConnExcept a b` with `G.Adj a b`
and `K = G - ab` is `IsMConnected`, then `a` is NOT $M$-admissible in `K`. -/
theorem not_isMAdm_of_isMinMConnExcept_delete [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (hmin : G.IsMinMConnExcept a b) (hab : G.Adj a b) :
    ¬ (G.deleteEdges {s(a, b)}).IsMAdm a := by
  classical
  let K := G.deleteEdges {s(a, b)}
  rintro ⟨x, y, hdegK, haxK, hayK, hxy, _, hK1⟩
  have hdegK' : K.degree a = 3 := (K.natCard_neighborSet_eq_degree a).symm.trans hdegK
  obtain ⟨z, hz_nb, hz_not⟩ : ∃ z ∈ K.neighborFinset a, z ∉ ({x, y} : Finset V) := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card hall
    rw [card_neighborFinset_eq_degree, Finset.card_pair hxy] at hle; omega
  have hazK : K.Adj a z := (K.mem_neighborFinset a z).mp hz_nb
  have haxG : G.Adj a x := G.deleteEdges_le _ haxK
  have hayG : G.Adj a y := G.deleteEdges_le _ hayK
  have hazG : G.Adj a z := G.deleteEdges_le _ hazK
  have hnot_abK : ¬ K.Adj a b := fun h ↦ (deleteEdges_adj.mp h).2 rfl
  have hzb : z ≠ b := fun h ↦ hnot_abK (h ▸ hazK)
  have hxb : x ≠ b := fun h ↦ hnot_abK (h ▸ haxK)
  have hyb : y ≠ b := fun h ↦ hnot_abK (h ▸ hayK)
  have hxz : x ≠ z := fun h ↦ hz_not (h ▸ Finset.mem_insert_self x {y})
  have hyz : y ≠ z := fun h ↦ hz_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  -- G' := G - az has oneReduce a x y = K.oneReduce a x y and deg_{G'}(a) = 3 (nbrs x, y, b)
  let G' := G.deleteEdges {s(a, z)}
  have haxG' : G'.Adj a x := deleteEdges_adj.mpr ⟨haxG, fun heq ↦ by
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxz h
    · exact hazG.ne h⟩
  have hayG' : G'.Adj a y := deleteEdges_adj.mpr ⟨hayG, fun heq ↦ by
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyz h
    · exact hazG.ne h⟩
  have habG' : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, fun heq ↦ by
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hzb.symm h
    · exact hazG.ne h⟩
  have hdegG' : 3 ≤ G'.degree a := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({x, y, b} : Finset V) ⊆ G'.neighborFinset a := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [G'.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl <;> assumption
    have hc3 : ({x, y, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxb]), Finset.card_pair hyb]
    exact hc3 ▸ Finset.card_le_card hsub
  have hor_eq : G'.oneReduce a x y = K.oneReduce a x y := by
    ext u v
    simp only [oneReduce_adj, G', K, deleteEdges_adj, Set.mem_singleton_iff]
    have hu_ab : s(u.val, v.val) ≠ s(a, b) := fun h ↦ by
      simp only [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact u.property h
      · exact v.property h
    have hu_az : s(u.val, v.val) ≠ s(a, z) := fun h ↦ by
      simp only [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact u.property h
      · exact v.property h
    simp [hu_ab, hu_az]
  have hG'_M : G'.IsMConnected :=
    isMConnected_of_oneReduce hdegG' haxG' hayG' hxy (hor_eq.symm ▸ hK1)
  have hne_az_ab : s(a, z) ≠ s(a, b) := fun h ↦ by
    simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hzb h
    · exact hab.ne h
  exact hmin.2 s(a, z) (G.mem_edgeSet.mpr hazG) hne_az_ab hG'_M

/-- **Deletion $3$-Admissibility Lifting**: if `G.IsMinMConnExcept a b` with `G.Adj a b` and
`w ∉ {a, b}` is $3$-$M$-admissible in `K = G - ab`, then `w` is $3$-$M$-admissible in `G`. -/
theorem isThreeAdmM_of_delete_isMinMConnExcept [DecidableEq V] {G : SimpleGraph V} {a b w : V}
    (hmin : G.IsMinMConnExcept a b) (hab : G.Adj a b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hadm : (G.deleteEdges {s(a, b)}).IsThreeAdmM w) : G.IsThreeAdmM w := by
  classical
  let K := G.deleteEdges {s(a, b)}
  obtain ⟨x, y, ⟨hdegK, hwxK, hwyK, hxy, hnotxyK, hK1M⟩, hK1_3⟩ := hadm
  have hnbr_eq : G.neighborSet w = K.neighborSet w := by
    ext u
    simp only [mem_neighborSet, K, deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h, fun heq ↦ ?_⟩, (·.1)⟩
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hdegG : Nat.card (G.neighborSet w) = 3 := hnbr_eq.symm ▸ hdegK
  have hwxG : G.Adj w x := G.deleteEdges_le _ hwxK
  have hwyG : G.Adj w y := G.deleteEdges_le _ hwyK
  by_cases hxyG : G.Adj x y
  · -- Then s(x, y) = s(a, b), so K.oneReduce w x y = G.induce {u | u ≠ w}!
    have hxy_eq_ab : s(x, y) = s(a, b) := by
      by_contra hne
      exact hnotxyK (deleteEdges_adj.mpr ⟨hxyG, hne⟩)
    have hK1_eq : K.oneReduce w x y = G.induce {u : V | u ≠ w} := by
      ext u v
      simp only [oneReduce_adj, K, deleteEdges_adj, Set.mem_singleton_iff, induce_adj, hxy_eq_ab]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, heq⟩)
        · exact h
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
      · intro h
        by_cases heq : s(u.val, v.val) = s(a, b)
        · exact Or.inr ⟨h.ne, heq⟩
        · exact Or.inl ⟨h, heq⟩
    have hwaG : G.Adj w a := by
      rcases Sym2.eq_iff.mp hxy_eq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hwbG : G.Adj w b := by
      rcases Sym2.eq_iff.mp hxy_eq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Pick the third neighbor z of w (distinct from a and b)
    have hdegG' : G.degree w = 3 := (G.natCard_neighborSet_eq_degree w).symm.trans hdegG
    obtain ⟨z, hz_nb, hz_not⟩ : ∃ z ∈ G.neighborFinset w, z ∉ ({a, b} : Finset V) := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card hall
      rw [card_neighborFinset_eq_degree, Finset.card_pair hab.ne] at hle; omega
    have hwzG : G.Adj w z := (G.mem_neighborFinset w z).mp hz_nb
    have haz_ne : a ≠ z := fun h ↦ hz_not (h ▸ Finset.mem_insert_self a {b})
    have hbz_ne : b ≠ z :=
      fun h ↦ hz_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    -- Show ¬ G.Adj a z (otherwise G - az is a 1-extension of K₁ = G - w)
    have hnot_az : ¬ G.Adj a z := by
      intro hazG
      let G' := G.deleteEdges {s(a, z)}
      have hG'_or : G'.oneReduce w a z = K.oneReduce w x y := by
        rw [hK1_eq]
        ext u v
        simp only [oneReduce_adj, G', deleteEdges_adj, Set.mem_singleton_iff, induce_adj]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, heq⟩)
          · exact h
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hazG
            · exact hazG.symm
        · intro h
          by_cases heq : s(u.val, v.val) = s(a, z)
          · exact Or.inr ⟨h.ne, heq⟩
          · exact Or.inl ⟨h, heq⟩
      have hwaG' : G'.Adj w a := deleteEdges_adj.mpr ⟨hwaG, fun h ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hwa h
        · exact hwzG.ne h⟩
      have hwbG' : G'.Adj w b := deleteEdges_adj.mpr ⟨hwbG, fun h ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hwa h
        · exact hwzG.ne h⟩
      have hwzG' : G'.Adj w z := deleteEdges_adj.mpr ⟨hwzG, fun h ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hwa h
        · exact hwzG.ne h⟩
      have hdegG'_w : 3 ≤ G'.degree w := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : ({a, b, z} : Finset V) ⊆ G'.neighborFinset w := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [G'.mem_neighborFinset]
          rcases hu with rfl | rfl | rfl <;> assumption
        have hc3 : ({a, b, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab.ne, haz_ne]), Finset.card_pair hbz_ne]
        exact hc3 ▸ Finset.card_le_card hsub
      have hG'_M : G'.IsMConnected :=
        isMConnected_of_oneReduce hdegG'_w hwaG' hwzG' haz_ne (hG'_or.symm ▸ hK1M)
      have hne_az_ab : s(a, z) ≠ s(a, b) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hbz_ne h.symm
        · exact hab.ne h
      exact hmin.2 s(a, z) (G.mem_edgeSet.mpr hazG) hne_az_ab hG'_M
    -- Now G.oneReduce w a z ≥ K.oneReduce w x y, so it is both IsMConnected and 3-connected!
    have hle : K.oneReduce w x y ≤ G.oneReduce w a z := by
      rw [hK1_eq]
      intro u v huv
      exact (oneReduce_adj G w a z u v).mpr (Or.inl huv)
    exact ⟨a, z, ⟨hdegG, hwaG, hwzG, haz_ne, hnot_az, hK1M.of_le hle⟩, hK1_3.mono hle⟩
  · -- ¬ G.Adj x y, so K.oneReduce w x y ≤ G.oneReduce w x y directly!
    have hle : K.oneReduce w x y ≤ G.oneReduce w x y := by
      intro u v huv
      rcases (oneReduce_adj K w x y u v).mp huv with hK | hadd
      · exact (oneReduce_adj G w x y u v).mpr (Or.inl (G.deleteEdges_le _ hK))
      · exact (oneReduce_adj G w x y u v).mpr (Or.inr hadd)
    exact ⟨x, y, ⟨hdegG, hwxG, hwyG, hxy, hxyG, hK1M.of_le hle⟩, hK1_3.mono hle⟩

end MAdmissibility

end SimpleGraph
