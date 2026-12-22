module

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic

/-!
# Cut-Vertex Decompositions, Blocks, and Outerplanar Graph Families

Establishes single-vertex separator gluing (`isOuterplanar_of_vertex_cut_union`), cut-vertex
splitting (`IsCutVertex.exists_vertex_cut_union`), the block characterization of outerplanarity
(`isOuterplanar_iff_forall_isBlock`), and the outerplanarity of forests, cycle graphs, graphs of
maximum degree at most $2$, and finite cacti.

## Main declarations

- **Cut-vertex gluing & block characterization**:
  `SimpleGraph.isOuterplanar_of_vertex_cut_union`,
  `SimpleGraph.IsCutVertex.exists_vertex_cut_union`,
  `SimpleGraph.isOuterplanar_iff_forall_isBlock`.
- **Outerplanar graph families**:
  `SimpleGraph.isOuterplanar_of_forall_encard_neighborSet_le_two`,
  `SimpleGraph.isOuterplanar_cycleGraph`,
  `SimpleGraph.IsRegularOfDegree.isOuterplanar`,
  `SimpleGraph.IsAcyclic.isOuterplanar`,
  `SimpleGraph.IsCactus.isOuterplanar`.
-/

@[expose] public section

namespace SimpleGraph

section FamiliesAndBlocks

variable {V : Type*}

private lemma not_isConnected_delete_none_k4_k23 :
    (∀ w : Fin 4, (completeGraph (Fin 4)).induce {u | u ≠ w} |>.Connected) ∧
      (∀ w : Fin 2 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 2) (Fin 3)).induce {u | u ≠ w} |>.Connected) := by
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · have hne : Nonempty {u : Fin 4 | u ≠ w} := ⟨⟨w + 1, (by decide : ∀ x : Fin 4, x + 1 ≠ x) w⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · exact hab ▸ Reachable.refl a
    · exact Adj.reachable (Subtype.coe_ne_coe.mpr hab)
  · rcases w with i₀ | j₀
    · let i₁ : Fin 2 := 1 - i₀
      have hi₁ : Sum.inl i₁ ≠ (Sum.inl i₀ : Fin 2 ⊕ Fin 3) := by
        intro h; have := Sum.inl.inj h; fin_cases i₀ <;> simp [i₁] at this
      have hne : Nonempty {u : Fin 2 ⊕ Fin 3 | u ≠ Sum.inl i₀} := ⟨⟨Sum.inl i₁, hi₁⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have to_hub : ∀ x : {u : Fin 2 ⊕ Fin 3 | u ≠ Sum.inl i₀},
          ((completeBipartiteGraph (Fin 2) (Fin 3)).induce _).Reachable x ⟨Sum.inl i₁, hi₁⟩ := by
        rintro ⟨u, hu⟩
        rcases u with i | j
        · have : i = i₁ := by fin_cases i₀ <;> fin_cases i <;> simp_all [i₁]
          subst this; exact Reachable.refl _
        · exact Adj.reachable (Or.inr ⟨rfl, rfl⟩)
      exact (to_hub a).trans (to_hub b).symm
    · let j₁ : Fin 3 := if j₀ = 0 then 1 else 0
      have hj₁ : Sum.inr j₁ ≠ (Sum.inr j₀ : Fin 2 ⊕ Fin 3) := by
        intro h; have := Sum.inr.inj h; fin_cases j₀ <;> simp [j₁] at this
      have hne : Nonempty {u : Fin 2 ⊕ Fin 3 | u ≠ Sum.inr j₀} := ⟨⟨Sum.inr j₁, hj₁⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have to_hub : ∀ x : {u : Fin 2 ⊕ Fin 3 | u ≠ Sum.inr j₀},
          ((completeBipartiteGraph (Fin 2) (Fin 3)).induce _).Reachable x ⟨Sum.inr j₁, hj₁⟩ := by
        rintro ⟨u, hu⟩
        rcases u with i | j
        · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
        · have h1 : ((completeBipartiteGraph (Fin 2) (Fin 3)).induce {u | u ≠ Sum.inr j₀}).Adj
              ⟨Sum.inr j, hu⟩ ⟨Sum.inl 0, by simp⟩ := Or.inr ⟨rfl, rfl⟩
          have h2 : ((completeBipartiteGraph (Fin 2) (Fin 3)).induce {u | u ≠ Sum.inr j₀}).Adj
              ⟨Sum.inl 0, by simp⟩ ⟨Sum.inr j₁, hj₁⟩ := Or.inl ⟨rfl, rfl⟩
          exact h1.reachable.trans h2.reachable
      exact (to_hub a).trans (to_hub b).symm

private lemma restrict_walk_to_side {G : SimpleGraph V} {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    {B : Set V} (hvB : v ∈ B) {x y : V} (hx : x ∈ B ∩ S₁) (hy : y ∈ B ∩ S₁)
    (p : (G.induce B).Walk ⟨x, hx.1⟩ ⟨y, hy.1⟩) :
    (G.induce (B ∩ S₁)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hvS₁ : v ∈ S₁ := ((Set.ext_iff.mp hint v).mpr rfl).1
  have hvBS : v ∈ B ∩ S₁ := ⟨hvB, hvS₁⟩
  have mem_S₂_diff : ∀ z : V, z ∉ S₁ → z ∈ S₂ \ {v} := fun z hz ↦
    ⟨((Set.ext_iff.mp hcov z).mpr trivial).resolve_left hz, fun hzv ↦ hz (hzv ▸ hvS₁)⟩
  have eq_v_of_adj : ∀ a b : V, a ∈ S₁ → b ∉ S₁ → G.Adj a b → a = v := fun a b ha hb hab ↦
    by_contra fun hav ↦ hno_cross a ⟨ha, hav⟩ b (mem_S₂_diff b hb) hab
  suffices ∀ {a c : B} (q : (G.induce B).Walk a c),
      (∀ (ha : a.val ∈ S₁) (hc : c.val ∈ S₁),
        (G.induce (B ∩ S₁)).Reachable ⟨a.val, a.property, ha⟩ ⟨c.val, c.property, hc⟩) ∧
      (∀ (ha : a.val ∈ S₁), c.val ∉ S₁ →
        (G.induce (B ∩ S₁)).Reachable ⟨a.val, a.property, ha⟩ ⟨v, hvBS⟩) ∧
      (∀ (hc : c.val ∈ S₁), a.val ∉ S₁ →
        (G.induce (B ∩ S₁)).Reachable ⟨v, hvBS⟩ ⟨c.val, c.property, hc⟩) from
    (this p).1 hx.2 hy.2
  intro a c q
  induction q with
  | nil =>
    exact ⟨fun _ _ ↦ Reachable.refl _, fun ha hc ↦ absurd ha hc, fun hc ha ↦ absurd hc ha⟩
  | @cons a b c hab _ ih =>
    refine ⟨fun ha hc ↦ ?_, fun ha hc ↦ ?_, fun hc ha ↦ ?_⟩
    · by_cases hb : b.val ∈ S₁
      · exact (Adj.reachable (G := G.induce (B ∩ S₁))
          (u := ⟨a.val, a.property, ha⟩) (v := ⟨b.val, b.property, hb⟩) hab).trans (ih.1 hb hc)
      · have hav : a.val = v := eq_v_of_adj a.val b.val ha hb hab
        have hsub : (⟨a.val, a.property, ha⟩ : ↥(B ∩ S₁)) = ⟨v, hvBS⟩ := Subtype.ext hav
        exact hsub ▸ ih.2.2 hc hb
    · by_cases hb : b.val ∈ S₁
      · exact (Adj.reachable (G := G.induce (B ∩ S₁))
          (u := ⟨a.val, a.property, ha⟩) (v := ⟨b.val, b.property, hb⟩) hab).trans (ih.2.1 hb hc)
      · have hav : a.val = v := eq_v_of_adj a.val b.val ha hb hab
        have hsub : (⟨a.val, a.property, ha⟩ : ↥(B ∩ S₁)) = ⟨v, hvBS⟩ := Subtype.ext hav
        exact hsub ▸ Reachable.refl _
    · by_cases hb : b.val ∈ S₁
      · have hbv : b.val = v := eq_v_of_adj b.val a.val hb ha hab.symm
        have hsub : (⟨b.val, b.property, hb⟩ : ↥(B ∩ S₁)) = ⟨v, hvBS⟩ := Subtype.ext hbv
        exact hsub ▸ ih.1 hb hc
      · exact ih.2.2 hc hb

private lemma isMinor_side_of_twoConnected_pattern {W : Type*} [Fintype W] {P : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card W) (hP_conn : P.Connected)
    (hP_del : ∀ w : W, (P.induce {u : W | u ≠ w}).Connected)
    {G : SimpleGraph V} {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    (hmin : IsMinor P G) :
    IsMinor P (G.induce S₁) ∨ IsMinor P (G.induce S₂) := by
  classical
  obtain ⟨B, hB⟩ := hmin
  have mem_or : ∀ z : V, z ≠ v → z ∈ S₁ \ {v} ∨ z ∈ S₂ \ {v} := fun z hzv ↦ by
    rcases (Set.ext_iff.mp hcov z).mpr trivial with hz₁ | hz₂
    · exact Or.inl ⟨hz₁, hzv⟩
    · exact Or.inr ⟨hz₂, hzv⟩
  have w₀_ex : ∃ w₀ : W, ∀ u : W, u ≠ w₀ → v ∉ B u := by
    by_cases hex : ∃ w₀ : W, v ∈ B w₀
    · obtain ⟨w₀, hw₀⟩ := hex
      exact ⟨w₀, fun u hu hvBu ↦ Set.disjoint_left.mp (hB.disjoint hu) hvBu hw₀⟩
    · push Not at hex
      have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      exact ⟨Classical.arbitrary W, fun u _ ↦ hex u⟩
  obtain ⟨w₀, hw₀⟩ := w₀_ex
  have walk_pure : ∀ {A C : Set V} {u : W}, A ∪ C = Set.univ → v ∉ B u →
      (∀ x ∈ A \ {v}, ∀ y ∈ C \ {v}, ¬ G.Adj x y) →
      ∀ {a b : B u}, (G.induce (B u)).Walk a b → a.val ∈ A \ {v} → b.val ∈ A \ {v} := by
    intro A C u hAC hvBu hnc a b p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro haA; apply ih
      have hbv : b.val ≠ v := fun h ↦ hvBu (h ▸ b.property)
      rcases (Set.ext_iff.mp hAC b.val).mpr trivial with hb1 | hb2
      · exact ⟨hb1, hbv⟩
      · exact False.elim (hnc a.val haA b.val ⟨hb2, hbv⟩ hab)
  have branch_pure : ∀ u : W, u ≠ w₀ → B u ⊆ S₁ \ {v} ∨ B u ⊆ S₂ \ {v} := fun u hu ↦ by
    obtain ⟨x₀, hx₀⟩ := hB.nonempty u
    rcases mem_or x₀ (fun h ↦ hw₀ u hu (h ▸ hx₀)) with hx₁ | hx₂
    · refine Or.inl fun y hy ↦ ?_
      obtain ⟨p⟩ := (hB.connected u).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      exact walk_pure hcov (hw₀ u hu) hno_cross p hx₁
    · refine Or.inr fun y hy ↦ ?_
      obtain ⟨p⟩ := (hB.connected u).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      exact walk_pure (Set.union_comm S₁ S₂ ▸ hcov) (hw₀ u hu)
        (fun a ha b hb h ↦ hno_cross b hb a ha h.symm) p hx₂
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : W, u₁ ≠ w₀ := by
    by_contra h; push Not at h
    have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  have all_same_side : ∀ {A C : Set V}, A ∪ C = Set.univ → A ∩ C = {v} →
      (∀ x ∈ A \ {v}, ∀ y ∈ C \ {v}, ¬ G.Adj x y) →
      (∀ u : W, u ≠ w₀ → B u ⊆ A \ {v} ∨ B u ⊆ C \ {v}) →
      B u₁ ⊆ A \ {v} → IsMinor P (G.induce A) := by
    intro A C hAC hACi hnc hpure hu₁A
    have walk_del : ∀ {a c : {u : W | u ≠ w₀}},
        (P.induce {u : W | u ≠ w₀}).Walk a c → B a.val ⊆ A \ {v} → B c.val ⊆ A \ {v} := by
      intro a c q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro haA; apply ih
        rcases hpure b.val b.property with hb1 | hb2
        · exact hb1
        · obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hab
          exact False.elim (hnc x (haA hx) y (hb2 hy) hadj)
    have hall : ∀ u : W, u ≠ w₀ → B u ⊆ A \ {v} := fun u hu ↦ by
      obtain ⟨q⟩ := (hP_del w₀).preconnected ⟨u₁, hu₁⟩ ⟨u, hu⟩
      exact walk_del q hu₁A
    obtain ⟨q₀⟩ := hP_conn.preconnected w₀ u₁
    have hq₀_nn : ¬ q₀.Nil := Walk.not_nil_of_ne hu₁.symm
    have hadj_w₀ : P.Adj w₀ q₀.snd := q₀.adj_snd hq₀_nn
    obtain ⟨x₀, hx₀B, y₀, hy₀B, hadj₀⟩ := hB.exists_adj hadj_w₀
    have hy₀A : y₀ ∈ A \ {v} := hall q₀.snd hadj_w₀.ne' hy₀B
    have hx₀A : x₀ ∈ A := by
      rcases (Set.ext_iff.mp hAC x₀).mpr trivial with hx1 | hx2
      · exact hx1
      · by_cases hxv : x₀ = v
        · exact hxv ▸ ((Set.ext_iff.mp hACi v).mpr rfl).1
        · exact False.elim (hnc y₀ hy₀A x₀ ⟨hx2, hxv⟩ hadj₀.symm)
    refine ⟨fun w ↦ Subtype.val ⁻¹' B w, ?_, ?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = w₀
      · subst hw; exact ⟨⟨x₀, hx₀A⟩, hx₀B⟩
      · obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨x, (hall w hw hx).1⟩, hx⟩
    · intro w
      let iso : G.induce (B w ∩ A) ≃g (G.induce A).induce (Subtype.val ⁻¹' B w) :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨z.val, z.property.2⟩, z.property.1⟩
              invFun := fun z ↦ ⟨z.val.val, z.property, z.val.property⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      rw [← iso.connected_iff]
      have hne_inter : Nonempty ↥(B w ∩ A) := by
        by_cases hw : w = w₀
        · subst hw; exact ⟨⟨x₀, hx₀B, hx₀A⟩⟩
        · obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨x, hx, (hall w hw hx).1⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := (hB.connected w).preconnected ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩
      by_cases hvBw : v ∈ B w
      · exact restrict_walk_to_side hAC hACi hnc hvBw a.property b.property p
      · have hsubA : B w ⊆ A \ {v} := fun z hz ↦ by
          obtain ⟨p'⟩ := (hB.connected w).preconnected ⟨a.val, a.property.1⟩ ⟨z, hz⟩
          exact walk_pure hAC hvBw hnc p' ⟨a.property.2, fun hav ↦ hvBw (hav ▸ a.property.1)⟩
        let iso' : G.induce (B w) ≃g G.induce (B w ∩ A) :=
          { toEquiv :=
              { toFun := fun z ↦ ⟨z.val, z.property, (hsubA z.property).1⟩
                invFun := fun z ↦ ⟨z.val, z.property.1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        exact (iso'.reachable_iff (u := ⟨a.val, a.property.1⟩) (v := ⟨b.val, b.property.1⟩)).mpr ⟨p⟩
    · intro u u' huu'
      exact Set.disjoint_left.mpr fun z hzu hzu' ↦ Set.disjoint_left.mp (hB.disjoint huu') hzu hzu'
    · intro u u' huu'
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj huu'
      have memA_of_adj : ∀ a b : V, G.Adj a b → a ∈ A \ {v} → b ∈ A := fun a b hab ha ↦ by
        rcases (Set.ext_iff.mp hAC b).mpr trivial with hb1 | hb2
        · exact hb1
        · by_cases hbv : b = v
          · exact hbv ▸ ((Set.ext_iff.mp hACi v).mpr rfl).1
          · exact False.elim (hnc a ha b ⟨hb2, hbv⟩ hab)
      by_cases hu : u = w₀
      · subst hu
        have hyA : y ∈ A \ {v} := hall u' huu'.ne' hy
        exact ⟨⟨x, memA_of_adj y x hadj.symm hyA⟩, hx, ⟨y, hyA.1⟩, hy, hadj⟩
      · have hxA : x ∈ A \ {v} := hall u hu hx
        exact ⟨⟨x, hxA.1⟩, hx, ⟨y, memA_of_adj x y hadj hxA⟩, hy, hadj⟩
  rcases branch_pure u₁ hu₁ with h1 | h2
  · exact Or.inl (all_same_side hcov hint hno_cross branch_pure h1)
  · exact Or.inr (all_same_side (Set.union_comm S₁ S₂ ▸ hcov) (Set.inter_comm S₁ S₂ ▸ hint)
      (fun a ha b hb h ↦ hno_cross b hb a ha h.symm)
      (fun u hu ↦ (branch_pure u hu).symm) h2)

/-- **Single-vertex separator gluing for outerplanarity**: if $V = S_1 \cup S_2$ with
$S_1 \cap S_2 = \{v\}$ and no edge of $G$ joins $S_1 \setminus \{v\}$ to $S_2 \setminus \{v\}$,
then $G$ is outerplanar if and only if both $G[S_1]$ and $G[S_2]$ are outerplanar. -/
theorem isOuterplanar_of_vertex_cut_union {G : SimpleGraph V} {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y) :
    G.IsOuterplanar ↔ (G.induce S₁).IsOuterplanar ∧ (G.induce S₂).IsOuterplanar := by
  refine ⟨fun hG ↦ ⟨hG.induce S₁, hG.induce S₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun h4 ↦ ?_, fun h23 ↦ ?_⟩⟩
  · rcases isMinor_side_of_twoConnected_pattern (by decide) (connected_completeGraph_fin 4)
        not_isConnected_delete_none_k4_k23.1 hcov hint hno_cross h4 with hm | hm
    · exact h₁.1 hm
    · exact h₂.1 hm
  · rcases isMinor_side_of_twoConnected_pattern (by decide)
        (connected_completeBipartiteGraph_fin 2 3)
        not_isConnected_delete_none_k4_k23.2 hcov hint hno_cross h23 with hm | hm
    · exact h₁.2 hm
    · exact h₂.2 hm

/-- Decomposition of a simple graph at a cut vertex `v` into two strictly smaller vertex sets
meeting only at `{v}` with no cross-edges. -/
theorem IsCutVertex.exists_vertex_cut_union {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v) :
    ∃ S₁ S₂ : Set V, S₁ ∪ S₂ = Set.univ ∧ S₁ ∩ S₂ = {v} ∧
      (S₁ \ {v}).Nonempty ∧ (S₂ \ {v}).Nonempty ∧
      (∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y) ∧
      (G.Connected → (G.induce S₁).Connected ∧ (G.induce S₂).Connected) := by
  classical
  have hnot_pre : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected :=
    fun hpre ↦ not_isCutVertex_of_preconnected_induce_compl hpre hv
  rw [Preconnected] at hnot_pre; push Not at hnot_pre
  obtain ⟨a₀, b₀, hnot_reach⟩ := hnot_pre
  let K : Set V :=
    {x : V | ∃ hx : x ∈ ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).Reachable a₀ ⟨x, hx⟩}
  let S₁ : Set V := insert v K
  let S₂ : Set V := {v} ∪ Kᶜ
  have ha₀K : a₀.val ∈ K := ⟨a₀.property, Reachable.refl a₀⟩
  have hb₀K : b₀.val ∉ K := fun ⟨_, hr⟩ ↦ hnot_reach hr
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext z; simp only [S₁, S₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  have hint : S₁ ∩ S₂ = {v} := by
    ext z; simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hzK ↦ h2.resolve_right (not_not.mpr hzK),
      fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
  have hS₁_diff : S₁ \ {v} = K := by
    ext z; simp only [S₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hzK ↦ ⟨Or.inr hzK, hzK.1⟩⟩
  have hS₂_diff : S₂ \ {v} = Kᶜ \ {v} := by
    ext z; simp only [S₂, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ ⟨h.resolve_left hne, hne⟩, fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
  have hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [hS₁_diff] at hx; rw [hS₂_diff] at hy
    obtain ⟨hxv, hrx⟩ := hx
    exact hy.1 ⟨hy.2, hrx.trans (Adj.reachable (G := G.induce ({v}ᶜ : Set V))
      (u := ⟨x, hxv⟩) (v := ⟨y, hy.2⟩) hxy)⟩
  refine ⟨S₁, S₂, hcov, hint, hS₁_diff ▸ ⟨a₀.val, ha₀K⟩, hS₂_diff ▸ ⟨b₀.val, hb₀K, b₀.property⟩,
    hno_cross, fun hconn ↦ ?_⟩
  have side_conn : ∀ {A C : Set V}, A ∪ C = Set.univ → A ∩ C = {v} →
      (∀ x ∈ A \ {v}, ∀ y ∈ C \ {v}, ¬ G.Adj x y) → (G.induce A).Connected := by
    intro A C hAC hACi hnc
    have hvA : v ∈ A := ((Set.ext_iff.mp hACi v).mpr rfl).1
    have hneA : Nonempty ↥A := ⟨⟨v, hvA⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected x.val y.val
    let iso_univ : G ≃g G.induce Set.univ :=
      { toEquiv := Equiv.Set.univ V |>.symm, map_rel_iff' := Iff.rfl }
    have hr := restrict_walk_to_side hAC hACi hnc (Set.mem_univ v) ⟨Set.mem_univ x.val, x.property⟩
      ⟨Set.mem_univ y.val, y.property⟩ (p.map iso_univ.toHom)
    let isoA : G.induce (Set.univ ∩ A) ≃g G.induce A :=
      { toEquiv := { toFun := fun z ↦ ⟨z.val, z.property.2⟩, invFun :=
          fun z ↦ ⟨z.val, trivial, z.property⟩,
                     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (isoA.reachable_iff (u := ⟨x.val, trivial, x.property⟩) (v :=
        ⟨y.val, trivial, y.property⟩)).mpr hr
  exact ⟨side_conn hcov hint hno_cross,
    side_conn (Set.union_comm S₁ S₂ ▸ hcov) (Set.inter_comm S₁ S₂ ▸ hint)
      (fun a ha b hb h ↦ hno_cross b hb a ha h.symm)⟩

private noncomputable def induceInduceIso {W : Type*} (H : SimpleGraph W) (S : Set W)
    (B : Set S) : (H.induce S).induce B ≃g H.induce (Subtype.val '' B) :=
  { toEquiv := Equiv.Set.image Subtype.val B Subtype.val_injective
    map_rel_iff' := Iff.rfl }

private lemma card_subtype_lt_of_not {W : Type*} [Fintype W] {p : W → Prop}
    [Fintype {y : W // p y}] {x : W} (hx : ¬ p x) :
    Fintype.card {y : W // p y} < Fintype.card W := by
  classical
  exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : {y : W // p y} → W)
    Subtype.val_injective (b := x) fun ⟨⟨y, hy⟩, heq⟩ ↦ hx (by dsimp at heq; exact heq ▸ hy)

private lemma isOuterplanar_of_forall_isBlock_card :
    ∀ (n : ℕ) {W : Type*} [Fintype W], Fintype.card W = n →
      ∀ (H : SimpleGraph W), (∀ B : Set W, H.IsBlock B → (H.induce B).IsOuterplanar) →
        H.IsOuterplanar := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hcard H hblk
    classical
    rw [isOuterplanar_iff_forall_connectedComponent]
    intro K
    by_cases hK_lt : Fintype.card ↥K < n
    · refine ih (Fintype.card ↥K) hK_lt rfl K.toSimpleGraph fun B hB ↦ ?_
      let iso := induceInduceIso H K.supp B
      have hBK_conn : (H.induce (Subtype.val '' B)).Connected :=
        iso.connected_iff.mp hB.connected
      have hBK_cut : ∀ z, ¬ (H.induce (Subtype.val '' B)).IsCutVertex z := fun z ↦ by
        obtain ⟨x, rfl⟩ := iso.surjective z
        exact fun hc ↦ hB.not_isCutVertex x ((iso.isCutVertex_iff (v := x)).mp hc)
      obtain ⟨C, hC, hBC⟩ := H.exists_isBlock_superset hBK_conn hBK_cut
      let emb : K.toSimpleGraph.induce B ↪g H.induce C :=
        { toEmbedding :=
            { toFun := fun x ↦ ⟨x.val.val, hBC ⟨x.val, x.property, rfl⟩⟩
              inj' := fun x y hxy ↦
                Subtype.ext (Subtype.ext (congrArg (Subtype.val : C → W) hxy)) }
          map_rel_iff' := Iff.rfl }
      exact emb.isOuterplanar (hblk C hC)
    · have hK_all : ∀ x : W, x ∈ K := fun x ↦ by
        by_contra hx
        have hlt : Fintype.card ↥K < Fintype.card W := card_subtype_lt_of_not hx
        omega
      let isoK : K.toSimpleGraph ≃g H :=
        { toEquiv := Equiv.subtypeUnivEquiv hK_all
          map_rel_iff' := Iff.rfl }
      rw [isoK.isOuterplanar_iff]
      by_cases hcut : ∃ v : W, H.IsCutVertex v
      · obtain ⟨v, hv⟩ := hcut
        obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hnc, _⟩ := hv.exists_vertex_cut_union
        rw [isOuterplanar_of_vertex_cut_union hcov hint hnc]
        have lift_block : ∀ S : Set W, ∀ B : Set S, (H.induce S).IsBlock B →
            (H.induce S |>.induce B).IsOuterplanar := by
          intro S B hB
          let isoS := induceInduceIso H S B
          obtain ⟨C, hC, hBC⟩ := H.exists_isBlock_superset
            (isoS.connected_iff.mp hB.connected) (fun z ↦ by
              obtain ⟨x, rfl⟩ := isoS.surjective z
              exact fun hc ↦ hB.not_isCutVertex x ((isoS.isCutVertex_iff (v := x)).mp hc))
          let emb : (H.induce S).induce B ↪g H.induce C :=
            { toEmbedding :=
                { toFun := fun x ↦ ⟨x.val.val, hBC ⟨x.val, x.property, rfl⟩⟩
                  inj' := fun x y hxy ↦
                    Subtype.ext (Subtype.ext (congrArg (Subtype.val : C → W) hxy)) }
              map_rel_iff' := Iff.rfl }
          exact emb.isOuterplanar (hblk C hC)
        have card_lt₁ : Fintype.card S₁ < n := by
          obtain ⟨y, hy₂, hyv⟩ := hne₂
          have hy_not : y ∉ S₁ := fun hy₁ ↦ hyv (Set.mem_singleton_iff.mp (hint ▸ ⟨hy₁, hy₂⟩))
          rw [← hcard]
          exact card_subtype_lt_of_not hy_not
        have card_lt₂ : Fintype.card S₂ < n := by
          obtain ⟨x, hx₁, hxv⟩ := hne₁
          have hx_not : x ∉ S₂ := fun hx₂ ↦ hxv (Set.mem_singleton_iff.mp (hint ▸ ⟨hx₁, hx₂⟩))
          rw [← hcard]
          exact card_subtype_lt_of_not hx_not
        exact ⟨ih _ card_lt₁ rfl (H.induce S₁) (lift_block S₁),
          ih _ card_lt₂ rfl (H.induce S₂) (lift_block S₂)⟩
      · push Not at hcut
        have hconnH : H.Connected := isoK.connected_iff.mp K.connected_toSimpleGraph
        have hblk_univ : H.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconnH hcut
        let isoU : H ≃g H.induce Set.univ :=
          { toEquiv := (Equiv.Set.univ W).symm, map_rel_iff' := Iff.rfl }
        exact isoU.isOuterplanar_iff.mpr (hblk Set.univ hblk_univ)

/-- **Block characterization of outerplanarity**: a finite simple graph is outerplanar if and only
if every block induces an outerplanar subgraph. -/
theorem isOuterplanar_iff_forall_isBlock [Finite V] {G : SimpleGraph V} :
    G.IsOuterplanar ↔ ∀ B : Set V, G.IsBlock B → (G.induce B).IsOuterplanar := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨fun hG B _ ↦ hG.induce B, isOuterplanar_of_forall_isBlock_card (Fintype.card V) rfl G⟩

/-- Every graph in which every vertex has open neighborhood of extended cardinality at most $2$ is
outerplanar. -/
theorem isOuterplanar_of_forall_encard_neighborSet_le_two {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 2) : G.IsOuterplanar := by
  rw [isOuterplanar_iff_not_isTopologicalMinor]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hle := (hf.encard_neighborSet_le 0).trans (hdeg (f 0))
    have h3 : ((completeGraph (Fin 4)).neighborSet 0).encard = 3 := by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]
      norm_cast
      rw [Set.ncard_eq_toFinset_card']
      decide
    rw [h3] at hle; exact absurd hle (by decide)
  · have hle := (hf.encard_neighborSet_le (Sum.inl 0)).trans (hdeg (f (Sum.inl 0)))
    have hset : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (Sum.inl 0) =
        Sum.inr '' (Set.univ : Set (Fin 3)) := by
      ext x; rcases x with i | j <;> simp [completeBipartiteGraph]
    have h3 : ((completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (Sum.inl 0)).encard = 3 := by
      rw [hset, Sum.inr_injective.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    rw [h3] at hle; exact absurd hle (by decide)

/-- Every cycle graph `SimpleGraph.cycleGraph n` ($n \in \mathbb{N}$) is outerplanar. -/
theorem isOuterplanar_cycleGraph (n : ℕ) : (cycleGraph n).IsOuterplanar := by
  rcases n with _ | _ | _ | m
  · exact isOuterplanar_of_card_le_three _ (by simp)
  · exact isOuterplanar_of_card_le_three _ (by simp)
  · exact isOuterplanar_of_card_le_three _ (by simp)
  · apply isOuterplanar_of_forall_encard_neighborSet_le_two
    intro i
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), Set.ncard_eq_toFinset_card',
      Set.toFinset_card, card_neighborSet_eq_degree, cycleGraph_degree_three_le]
    decide

/-- Every finite $d$-regular simple graph with $d \le 2$ is outerplanar. -/
theorem IsRegularOfDegree.isOuterplanar [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : d ≤ 2) :
    G.IsOuterplanar := by
  apply isOuterplanar_of_forall_encard_neighborSet_le_two
  intro v
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), Set.ncard_eq_toFinset_card',
    Set.toFinset_card, card_neighborSet_eq_degree, hreg v]
  exact_mod_cast hd

private lemma isPath_append_subdivision {W : Type*} {P : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} {Q : ∀ {u v : W}, P.Adj u v → G.Walk (f u) (f v)}
    (hinj : Function.Injective f)
    (hpath : ∀ ⦃u v : W⦄ (h : P.Adj u v), (Q h).IsPath)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : P.Adj u₁ v₁) (h₂ : P.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ x, x ∈ (Q h₁).support → x ∈ (Q h₂).support →
        (x = f u₁ ∨ x = f v₁) ∧ (x = f u₂ ∨ x = f v₂))
    {a b c : W} (hab : P.Adj a b) (hbc : P.Adj b c) (hac : a ≠ c) :
    ((Q hab).append (Q hbc)).IsPath := by
  rw [Walk.isPath_append']
  refine ⟨(hpath hab).dropLast, hpath hbc, fun z hz₁ hz₂ ↦ ?_⟩
  have hne_sym : s(a, b) ≠ s(b, c) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hab.ne rfl
    · exact hac rfl
  have hz_ne_b : z ≠ f b := by
    intro rfl
    have hnd := (hpath hab).support_nodup
    have hcat : (Q hab).support.dropLast ++ [f b] = (Q hab).support := by
      have h := List.dropLast_append_getLast (Walk.support_ne_nil (Q hab))
      rwa [Walk.getLast_support] at h
    rw [← hcat, List.nodup_append'] at hnd
    exact hnd.2.2 hz₁ (List.mem_singleton.mpr rfl)
  obtain ⟨h₁, h₂⟩ := hdisj hab hbc hne_sym z (List.mem_of_mem_dropLast hz₁) hz₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with heq | heq
  · exact hab.ne (hinj heq)
  · exact hac (hinj heq)
  · exact hz_ne_b rfl
  · exact hz_ne_b rfl

/-- Every acyclic simple graph (forest) is outerplanar. -/
theorem IsAcyclic.isOuterplanar {G : SimpleGraph V} (hG : G.IsAcyclic) : G.IsOuterplanar := by
  rw [isOuterplanar_iff_not_isTopologicalMinor]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · let Q := hf.2.choose
    obtain ⟨_, hpath, _, hdisj⟩ := hf.2.choose_spec
    have h01 : (completeGraph (Fin 4)).Adj 0 1 := by decide
    have h02 : (completeGraph (Fin 4)).Adj 0 2 := by decide
    have h21 : (completeGraph (Fin 4)).Adj 2 1 := by decide
    let p₁ : G.Path (f 0) (f 1) := ⟨Q h01, hpath h01⟩
    let p₂ : G.Path (f 0) (f 1) :=
      ⟨(Q h02).append (Q h21),
        isPath_append_subdivision hf.injective hpath hdisj h02 h21 (by decide)⟩
    have heq : p₁.val = p₂.val := congrArg Subtype.val ((hG.subsingleton_path _ _).elim p₁ p₂)
    have hmem₂ : f 2 ∈ p₂.val.support :=
      Walk.mem_support_append_iff _ _ |>.mpr (Or.inr (Walk.start_mem_support _))
    rw [← heq] at hmem₂
    rcases (hdisj h01 h02 (by decide) (f 2) hmem₂ (Walk.end_mem_support _)).1 with h | h
    · exact absurd (hf.injective h) (by decide)
    · exact absurd (hf.injective h) (by decide)
  · let Q := hf.2.choose
    obtain ⟨_, hpath, _, hdisj⟩ := hf.2.choose_spec
    have ha₀ : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) :=
      Or.inl ⟨rfl, rfl⟩
    have hb₀ : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr 0) (Sum.inl 1) :=
      Or.inr ⟨rfl, rfl⟩
    have ha₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 1) :=
      Or.inl ⟨rfl, rfl⟩
    have hb₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr 1) (Sum.inl 1) :=
      Or.inr ⟨rfl, rfl⟩
    let p₁ : G.Path (f (Sum.inl 0)) (f (Sum.inl 1)) :=
      ⟨(Q ha₀).append (Q hb₀),
        isPath_append_subdivision hf.injective hpath hdisj ha₀ hb₀ (by decide)⟩
    let p₂ : G.Path (f (Sum.inl 0)) (f (Sum.inl 1)) :=
      ⟨(Q ha₁).append (Q hb₁),
        isPath_append_subdivision hf.injective hpath hdisj ha₁ hb₁ (by decide)⟩
    have heq : p₁.val = p₂.val := congrArg Subtype.val ((hG.subsingleton_path _ _).elim p₁ p₂)
    have hmem₁ : f (Sum.inr 0) ∈ p₁.val.support :=
      Walk.mem_support_append_iff _ _ |>.mpr (Or.inr (Walk.start_mem_support _))
    rw [heq] at hmem₁
    rcases Walk.mem_support_append_iff _ _ |>.mp hmem₁ with hm | hm
    · rcases (hdisj ha₁ ha₀ (by decide) (f (Sum.inr 0)) hm (Walk.end_mem_support _)).1 with h | h
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
    · rcases (hdisj hb₁ ha₀ (by decide) (f (Sum.inr 0)) hm (Walk.end_mem_support _)).1 with h | h
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)

/-- Every finite cactus graph is outerplanar. -/
theorem IsCactus.isOuterplanar [Finite V] {G : SimpleGraph V} (hG : G.IsCactus) :
    G.IsOuterplanar := by
  rw [isOuterplanar_iff_forall_isBlock]
  intro B hB
  rcases hG.2 B hB with hsub | hedge | hcyc
  · let _ : Subsingleton B := hsub.coe_sort
    exact isOuterplanar_of_subsingleton _
  · obtain ⟨_, ⟨e⟩⟩ := isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hedge
    exact e.isOuterplanar_iff.mpr (isOuterplanar_of_card_le_three _ (by decide))
  · obtain ⟨_, i, _, ⟨e⟩⟩ := hcyc
    exact e.isOuterplanar_iff.mpr (isOuterplanar_cycleGraph i)

end FamiliesAndBlocks

end SimpleGraph
