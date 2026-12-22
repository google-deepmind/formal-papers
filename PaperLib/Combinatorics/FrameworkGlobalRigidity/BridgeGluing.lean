module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.MGluing

/-!
# Bridge-Glue Lemmas for Planar Rigidity Matroids

This module establishes the Laman-sparsity and rank-gluing lemmas across a $2$-vertex overlap
`{p, q}` augmented by a single cross-edge `s(z, v)`:

* `SimpleGraph.isLamanSparse_bridge_glue`: Laman sparsity of `insert s(z, v) (IB ∪ IS')`.
* `SimpleGraph.rk_bridge_glue_of_span`: when both `FB` on `B` and `FS'` on `S'` span `s(p, q)`,
  either `rk FB + rk FS' ≤ rk (insert s(z, v) (FB ∪ FS'))` or the $3$-star `{zp, zq, zv}` adds at
  most `2` to the rank of `FS'`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

section BridgeGluing

/-- Private adapter converting `e.toFinset ⊆ U` to `∀ x ∈ e, x ∈ U` in Laman sparsity. -/
private lemma isLamanSparse_forall_iff {G : SimpleGraph V} {I : Finset (Sym2 V)}
    (hIG : (I : Set (Sym2 V)) ⊆ G.edgeSet)
    [∀ (U : Finset V) (e : Sym2 V), Decidable (∀ x ∈ e, x ∈ U)] :
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsLamanSparse ↔
      ∀ U : Finset V, 2 ≤ U.card → (I.filter fun e ↦ ∀ x ∈ e, x ∈ U).card ≤ 2 * U.card - 3 := by
  classical
  rw [isLamanSparse_fromEdgeSet_iff hIG]
  refine forall₂_congr fun U _ ↦ ?_
  have hfeq : (I.filter fun e ↦ e.toFinset ⊆ U) = (I.filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
    ext e; simp [Finset.subset_iff, Sym2.mem_toFinset]
  rw [hfeq]

/-- **Bridge-Glue Lemma**: if `IB` on `B` and `IS'` on `S'` (`B ∩ S' = {p, q}`, both avoiding
`s(p, q)`) each stay Laman-sparse upon adding `s(p, q)`, and `z ∈ B \ S'`, `v ∈ S' \ B` with
`s(z, v) ∈ G.edgeSet`, then `insert s(z, v) (IB ∪ IS')` is Laman-sparse. -/
theorem isLamanSparse_bridge_glue [DecidableEq V] {G : SimpleGraph V}
    {B S' : Finset V} {p q z v : V} (hpq : p ≠ q)
    (hinter : B ∩ S' = {p, q})
    (hzB : z ∈ B) (hzS' : z ∉ S') (hvS' : v ∈ S') (hvB : v ∉ B)
    (hpq_G : s(p, q) ∈ G.edgeSet) (hzv_G : s(z, v) ∈ G.edgeSet)
    {IB IS' : Finset (Sym2 V)}
    (hIB_G : (IB : Set (Sym2 V)) ⊆ G.edgeSet) (hIS'_G : (IS' : Set (Sym2 V)) ⊆ G.edgeSet)
    (hIB_B : ∀ e ∈ IB, ∀ u ∈ e, u ∈ B) (hIS'_S' : ∀ e ∈ IS', ∀ u ∈ e, u ∈ S')
    (hpq_notB : s(p, q) ∉ IB) (hpq_notS' : s(p, q) ∉ IS')
    (hIBp_sp : (SimpleGraph.fromEdgeSet
      ((insert s(p, q) IB : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse)
    (hIS'p_sp : (SimpleGraph.fromEdgeSet
      ((insert s(p, q) IS' : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse) :
    (SimpleGraph.fromEdgeSet
      ((insert s(z, v) (IB ∪ IS') : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse := by
  classical
  have hIBp_G : ((insert s(p, q) IB : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_insert]; exact Set.insert_subset hpq_G hIB_G
  have hIS'p_G : ((insert s(p, q) IS' : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_insert]; exact Set.insert_subset hpq_G hIS'_G
  have hUG : ((insert s(z, v) (IB ∪ IS') : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [Finset.coe_insert, Finset.coe_union]
    exact Set.insert_subset hzv_G (Set.union_subset hIB_G hIS'_G)
  have hdisj_BS : Disjoint IB IS' := by
    rw [Finset.disjoint_left]
    intro e heB heS
    have hne := G.not_isDiag_of_mem_edgeSet (hIB_G heB)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have ha : a ∈ ({p, q} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hIB_B _ heB a (by simp), hIS'_S' _ heS a (by simp)⟩
      have hb : b ∈ ({p, q} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hIB_B _ heB b (by simp), hIS'_S' _ heS b (by simp)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hpq_notB heB
      · exact hpq_notB (Sym2.eq_swap ▸ heB)
      · exact hab rfl
  have hzv_notB : s(z, v) ∉ IB := fun hm ↦ hvB (hIB_B _ hm v (by simp))
  have hzv_notS' : s(z, v) ∉ IS' := fun hm ↦ hzS' (hIS'_S' _ hm z (by simp))
  rw [isLamanSparse_forall_iff hUG]
  have hIBp_c := (isLamanSparse_forall_iff hIBp_G).mp hIBp_sp
  have hIS'p_c := (isLamanSparse_forall_iff hIS'p_G).mp hIS'p_sp
  have hIB_c : ∀ W : Finset V, 2 ≤ W.card →
      (IB.filter fun e ↦ ∀ x ∈ e, x ∈ W).card ≤ 2 * W.card - 3 := fun W hW2 ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans
      (hIBp_c W hW2)
  have hIS'_c : ∀ W : Finset V, 2 ≤ W.card →
      (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ W).card ≤ 2 * W.card - 3 := fun W hW2 ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans
      (hIS'p_c W hW2)
  have hzero : ∀ (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ G.edgeSet →
      ∀ W : Finset V, W.card ≤ 1 → (F.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 0 := by
    intro F hFG W hW1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heF, heW⟩ := Finset.mem_filter.mp he
    have hne := G.not_isDiag_of_mem_edgeSet (hFG heF)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have h2 := Finset.one_lt_card.mpr ⟨a, heW a (by simp), b, heW b (by simp), hab⟩
      omega
  intro U hU2
  let UB := U ∩ B
  let US' := U ∩ S'
  have hIB_eq : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) := by
    ext e; simp only [Finset.mem_filter, UB, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hIB_B e h1 x hx⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
  have hIS'_eq : (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ U) = (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US') := by
    ext e; simp only [Finset.mem_filter, US', Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hIS'_S' e h1 x hx⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
  have hdisj_f : Disjoint (IB.filter fun e ↦ ∀ x ∈ e, x ∈ U)
      (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ U) :=
    hdisj_BS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_inter : UB.card + US'.card ≤ U.card + (U ∩ {p, q}).card := by
    have h1 := Finset.card_union_add_card_inter UB US'
    have hsub : UB ∪ US' ⊆ U :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hi : UB ∩ US' = U ∩ {p, q} := by
      ext x; simp only [UB, US', Finset.mem_inter]
      rw [← hinter, Finset.mem_inter]; tauto
    have hle := Finset.card_le_card hsub
    rw [hi] at h1; omega
  have hk_le : (U ∩ {p, q}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair hpq])
  by_cases hzvU : z ∈ U ∧ v ∈ U
  · have hzv_in : ∀ x ∈ s(z, v), x ∈ U := fun x hx ↦ by
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
      · exact hzvU.1
      · exact hzvU.2
    have hfilt_ins : ((insert s(z, v) (IB ∪ IS')).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
        insert s(z, v) ((IB ∪ IS').filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hzv_in⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
    have hzv_not_f : s(z, v) ∉ (IB ∪ IS').filter fun e ↦ ∀ x ∈ e, x ∈ U := fun hm ↦ by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hm).1 with h | h
      · exact hzv_notB h
      · exact hzv_notS' h
    rw [hfilt_ins, Finset.card_insert_of_notMem hzv_not_f, Finset.filter_union,
      Finset.card_union_of_disjoint hdisj_f, hIB_eq, hIS'_eq]
    have hzUB : z ∈ UB := Finset.mem_inter.mpr ⟨hzvU.1, hzB⟩
    have hvUS' : v ∈ US' := Finset.mem_inter.mpr ⟨hzvU.2, hvS'⟩
    have hUB1 : 1 ≤ UB.card := Finset.card_pos.mpr ⟨z, hzUB⟩
    have hUS'1 : 1 ≤ US'.card := Finset.card_pos.mpr ⟨v, hvUS'⟩
    have hz_not_pq : z ∉ ({p, q} : Finset V) := fun hm ↦
      hzS' (Finset.mem_inter.mp (hinter.symm ▸ hm)).2
    have hv_not_pq : v ∉ ({p, q} : Finset V) := fun hm ↦
      hvB (Finset.mem_inter.mp (hinter.symm ▸ hm)).1
    by_cases hk2 : (U ∩ {p, q}).card = 2
    · have hpq_sub : ({p, q} : Finset V) ⊆ U := by
        have heq := Finset.eq_of_subset_of_card_le (s := U ∩ {p, q}) (t := {p, q})
          Finset.inter_subset_right (by rw [Finset.card_pair hpq]; omega)
        exact heq ▸ Finset.inter_subset_left
      have hpB : p ∈ B := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_insert_self p {q})).1
      have hqB : q ∈ B := (Finset.mem_inter.mp
        (hinter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      have hpS' : p ∈ S' := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_insert_self p {q})).2
      have hqS' : q ∈ S' := (Finset.mem_inter.mp
        (hinter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
      have hpUB : p ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hpB⟩
      have hqUB : q ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hqB⟩
      have hpUS' : p ∈ US' := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hpS'⟩
      have hqUS' : q ∈ US' := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hqS'⟩
      have hUB2 : 2 ≤ UB.card :=
        Finset.one_lt_card.mpr ⟨p, hpUB, q, hqUB, hpq⟩
      have hUS'2 : 2 ≤ US'.card :=
        Finset.one_lt_card.mpr ⟨p, hpUS', q, hqUS', hpq⟩
      have hB_le : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB).card + 1 ≤ 2 * UB.card - 3 := by
        have h1 := hIBp_c UB hUB2
        have hpq_UB : ∀ x ∈ s(p, q), x ∈ UB := fun x hx ↦ by
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
        have hf : ((insert s(p, q) IB).filter fun e ↦ ∀ x ∈ e, x ∈ UB) =
            insert s(p, q) (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
            fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hpq_UB⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
        rw [hf, Finset.card_insert_of_notMem (fun hm ↦ hpq_notB (Finset.mem_filter.mp hm).1)] at h1
        exact h1
      have hS'_le : (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US').card + 1 ≤ 2 * US'.card - 3 := by
        have h1 := hIS'p_c US' hUS'2
        have hpq_US' : ∀ x ∈ s(p, q), x ∈ US' := fun x hx ↦ by
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
        have hf : ((insert s(p, q) IS').filter fun e ↦ ∀ x ∈ e, x ∈ US') =
            insert s(p, q) (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US') := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
            fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hpq_US'⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
        rw [hf, Finset.card_insert_of_notMem (fun hm ↦ hpq_notS' (Finset.mem_filter.mp hm).1)] at h1
        exact h1
      omega
    · by_cases hk1 : (U ∩ {p, q}).card = 1
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (U ∩ {p, q}).card)
        have hwU := (Finset.mem_inter.mp hw).1
        have hwpq := (Finset.mem_inter.mp hw).2
        have hwB := (Finset.mem_inter.mp (hinter.symm ▸ hwpq)).1
        have hwS' := (Finset.mem_inter.mp (hinter.symm ▸ hwpq)).2
        have hUB2 : 2 ≤ UB.card := Finset.one_lt_card.mpr
          ⟨z, hzUB, w, Finset.mem_inter.mpr ⟨hwU, hwB⟩, fun h ↦ hz_not_pq (h ▸ hwpq)⟩
        have hUS'2 : 2 ≤ US'.card := Finset.one_lt_card.mpr
          ⟨v, hvUS', w, Finset.mem_inter.mpr ⟨hwU, hwS'⟩, fun h ↦ hv_not_pq (h ▸ hwpq)⟩
        have hB_le := hIB_c UB hUB2
        have hS'_le := hIS'_c US' hUS'2
        omega
      · have hk0 : (U ∩ {p, q}).card = 0 := by omega
        by_cases hUB2 : 2 ≤ UB.card
        · by_cases hUS'2 : 2 ≤ US'.card
          · have hB_le := hIB_c UB hUB2
            have hS'_le := hIS'_c US' hUS'2
            omega
          · have hB_le := hIB_c UB hUB2
            have hS0 := hzero IS' hIS'_G US' (by omega)
            omega
        · have hB0 := hzero IB hIB_G UB (by omega)
          by_cases hUS'2 : 2 ≤ US'.card
          · have hS'_le := hIS'_c US' hUS'2
            omega
          · have hS0 := hzero IS' hIS'_G US' (by omega)
            omega
  · -- At least one of `z, v` is outside `U`: `s(z, v)` is filtered out!
    have hfilt_eq : ((insert s(z, v) (IB ∪ IS')).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
        ((IB ∪ IS').filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hU⟩
        · exact (hzvU ⟨hU z (by simp), hU v (by simp)⟩).elim
        · exact ⟨h, hU⟩
      · rintro ⟨h, hU⟩; exact ⟨Or.inr h, hU⟩
    rw [hfilt_eq, Finset.filter_union, Finset.card_union_of_disjoint hdisj_f, hIB_eq, hIS'_eq]
    by_cases hUB2 : 2 ≤ UB.card
    · by_cases hUS'2 : 2 ≤ US'.card
      · have hB_le := hIB_c UB hUB2
        have hS'_le := hIS'_c US' hUS'2
        by_cases hk2 : (U ∩ {p, q}).card = 2
        · have hpq_sub : ({p, q} : Finset V) ⊆ U := by
            have heq := Finset.eq_of_subset_of_card_le (s := U ∩ {p, q}) (t := {p, q})
              Finset.inter_subset_right (by rw [Finset.card_pair hpq]; omega)
            exact heq ▸ Finset.inter_subset_left
          have hpB : p ∈ B := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_insert_self p {q})).1
          have hqB : q ∈ B := (Finset.mem_inter.mp
            (hinter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
          have hpUB : p ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hpB⟩
          have hqUB : q ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hqB⟩
          have hB_le' : (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB).card + 1 ≤ 2 * UB.card - 3 := by
            have h1 := hIBp_c UB hUB2
            have hpq_UB : ∀ x ∈ s(p, q), x ∈ UB := fun x hx ↦ by
              simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
            have hf : ((insert s(p, q) IB).filter fun e ↦ ∀ x ∈ e, x ∈ UB) =
                insert s(p, q) (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
                fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hpq_UB⟩)
                  (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
            rw [hf, Finset.card_insert_of_notMem
              (fun hm ↦ hpq_notB (Finset.mem_filter.mp hm).1)] at h1
            exact h1
          omega
        · omega
      · have hB_le := hIB_c UB hUB2
        have hS0 := hzero IS' hIS'_G US' (by omega)
        have hUB_le : UB.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        omega
    · have hB0 := hzero IB hIB_G UB (by omega)
      by_cases hUS'2 : 2 ≤ US'.card
      · have hS'_le := hIS'_c US' hUS'2
        have hUS'_le : US'.card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        omega
      · have hS0 := hzero IS' hIS'_G US' (by omega)
        omega

/-- **Bridge-Glue Span Dichotomy**: if `FB` on `B` and `FS'` on `S'` (`B ∩ S' = {p, q}`) both
span `s(p, q)` in `G`, then either adding `s(z, v)` boosts the rank of `FB ∪ FS'` to at least
`rk FB + rk FS'`, or adding the 3-star `{s(z, p), s(z, q), s(z, v)}` to `FS'` increases rank
by at most `2`. -/
theorem rk_bridge_glue_of_span [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {B S' : Finset V} {p q z v : V} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hinter : B ∩ S' = {p, q})
    (hzB : z ∈ B) (hzS' : z ∉ S') (hvS' : v ∈ S') (hvB : v ∉ B)
    (hpq_G : s(p, q) ∈ G.edgeSet) (hzp_G : s(z, p) ∈ G.edgeSet)
    (hzq_G : s(z, q) ∈ G.edgeSet) (hzv_G : s(z, v) ∈ G.edgeSet)
    {FB FS' : Set (Sym2 V)}
    (hFB_G : FB ⊆ G.edgeSet) (hFS'_G : FS' ⊆ G.edgeSet)
    (hFB_B : ∀ e ∈ FB, ∀ u ∈ e, u ∈ B) (hFS'_S' : ∀ e ∈ FS', ∀ u ∈ e, u ∈ S')
    (hpq_notB : s(p, q) ∉ FB) (hpq_notS' : s(p, q) ∉ FS')
    (hspB : (G.rigidityMatroid 2).rk (insert s(p, q) FB) = (G.rigidityMatroid 2).rk FB)
    (hspS' : (G.rigidityMatroid 2).rk (insert s(p, q) FS') = (G.rigidityMatroid 2).rk FS') :
    let M := G.rigidityMatroid 2
    M.rk FB + M.rk FS' ≤ M.rk (insert s(z, v) (FB ∪ FS')) ∨
      M.rk (FS' ∪ {s(z, p), s(z, q), s(z, v)}) ≤ M.rk FS' + 2 := by
  classical
  intro M
  have hpB : p ∈ B := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_insert_self p {q})).1
  have hqB : q ∈ B := (Finset.mem_inter.mp
    (hinter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hpS' : p ∈ S' := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_insert_self p {q})).2
  have hqS' : q ∈ S' := (Finset.mem_inter.mp
    (hinter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hv_not_pq : v ∉ ({p, q} : Finset V) := fun hm ↦
    hvB (Finset.mem_inter.mp (hinter.symm ▸ hm)).1
  have hpv : p ≠ v := fun h ↦ hv_not_pq (h ▸ Finset.mem_insert_self p {q})
  have hqv : q ≠ v := fun h ↦ hv_not_pq (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hemp_sp : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
    isLamanSparse_fromEdgeSet_of_card_le_three (G := G) (by simp) (by simp)
  have hsing_sp :
      (SimpleGraph.fromEdgeSet (({s(p, q)} : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
    isLamanSparse_fromEdgeSet_of_card_le_three (G := G)
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpq_G) (by simp)
  obtain ⟨IB, hpq_IB_sub, hIB_F, hIB_sp, hIB_card⟩ :=
    exists_lamanSparse_basis_superset (G := G) (Set.insert_subset hpq_G hFB_G)
      (J := {s(p, q)})
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      hsing_sp
  obtain ⟨IS', _, hIS'_F, hIS'_sp, hIS'_card⟩ :=
    exists_lamanSparse_basis_superset (G := G) hFS'_G (J := ∅) (by simp) hemp_sp
  have hpq_IB : s(p, q) ∈ IB := hpq_IB_sub (Finset.mem_singleton_self _)
  have hIB_er_F : ((IB.erase s(p, q) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ FB := by
    intro e he
    obtain ⟨hne, heIB⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
    exact (Set.mem_insert_iff.mp (hIB_F heIB)).resolve_left hne
  have hIB_G : (IB : Set (Sym2 V)) ⊆ G.edgeSet := hIB_F.trans (Set.insert_subset hpq_G hFB_G)
  have hIS'_G : (IS' : Set (Sym2 V)) ⊆ G.edgeSet := hIS'_F.trans hFS'_G
  have hIB_B : ∀ e ∈ IB, ∀ u ∈ e, u ∈ B := fun e he u hu ↦ by
    rcases Set.mem_insert_iff.mp (hIB_F he) with rfl | heFB
    · simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
    · exact hFB_B e heFB u hu
  have hIS'_S' : ∀ e ∈ IS', ∀ u ∈ e, u ∈ S' := fun e he u hu ↦ hFS'_S' e (hIS'_F he) u hu
  let J : Finset (Sym2 V) := IB.erase s(p, q) ∪ IS'
  have hdisj : Disjoint (IB.erase s(p, q)) IS' := by
    rw [Finset.disjoint_left]
    intro e heB heS
    have heFB := hIB_er_F (Finset.mem_coe.mp heB)
    have hne := G.not_isDiag_of_mem_edgeSet (hFB_G heFB)
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := by simpa using hne
      have ha : a ∈ ({p, q} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hFB_B _ heFB a (by simp), hIS'_S' _ heS a (by simp)⟩
      have hb : b ∈ ({p, q} : Finset V) :=
        hinter ▸ Finset.mem_inter.mpr ⟨hFB_B _ heFB b (by simp), hIS'_S' _ heS b (by simp)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hpq_notB heFB
      · exact hpq_notB (Sym2.eq_swap ▸ heFB)
      · exact hab rfl
  have hzv_notJ : s(z, v) ∉ J := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hvB (hIB_B _ (Finset.mem_of_mem_erase h1) v (by simp))
    · exact hzS' (hIS'_S' _ h2 z (by simp))
  have hJ_sub : (J : Set (Sym2 V)) ⊆ FB ∪ FS' := by
    rw [Finset.coe_union]; exact Set.union_subset_union hIB_er_F hIS'_F
  have hJ_G : (J : Set (Sym2 V)) ⊆ G.edgeSet := hJ_sub.trans (Set.union_subset hFB_G hFS'_G)
  have hJ_sp : (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsLamanSparse := by
    have hcomm : J = IS' ∪ IB.erase s(p, q) := Finset.union_comm _ _
    rw [hcomm]
    exact isLamanSparse_edge_glue (G := G) hpq (by rw [Finset.inter_comm, hinter])
      hIS'_G hIB_G hIS'_S' hIB_B hIS'_sp hIB_sp hpq_IB
  by_cases hJz_sp :
      (SimpleGraph.fromEdgeSet ((insert s(z, v) J : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse
  · left
    have hle := card_le_rk_of_lamanSparse (G := G) (Set.insert_subset hzv_G
      (Set.union_subset hFB_G hFS'_G))
      (by
        rw [Finset.coe_insert]
        exact Set.insert_subset (Set.mem_insert _ _) (hJ_sub.trans (Set.subset_insert _ _)))
      hJz_sp
    rw [Finset.card_insert_of_notMem hzv_notJ, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem hpq_IB, hIB_card, hIS'_card, hspB] at hle
    have hpos : 1 ≤ M.rk FB := by
      change 1 ≤ (G.rigidityMatroid 2).rk FB
      rw [← hspB, ← hIB_card]
      exact Finset.card_pos.mpr ⟨s(p, q), hpq_IB⟩
    dsimp only [M] at hpos ⊢
    omega
  · right
    have hJz_G : ((insert s(z, v) J : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Finset.coe_insert]; exact Set.insert_subset hzv_G hJ_G
    rw [isLamanSparse_forall_iff hJz_G] at hJz_sp
    push Not at hJz_sp
    obtain ⟨U, hU2, hUgt⟩ := hJz_sp
    have hJ_c := (isLamanSparse_forall_iff hJ_G).mp hJ_sp U hU2
    have hzvU : z ∈ U ∧ v ∈ U := by
      by_contra hnot
      have hf : ((insert s(z, v) J).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
          (J.filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, hU⟩
          · exact (hnot ⟨hU z (by simp), hU v (by simp)⟩).elim
          · exact ⟨h, hU⟩
        · rintro ⟨h, hU⟩; exact ⟨Or.inr h, hU⟩
      rw [hf] at hUgt; omega
    have hfilt_ins : ((insert s(z, v) J).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
        insert s(z, v) (J.filter fun e ↦ ∀ x ∈ e, x ∈ U) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ fun x hx ↦ by
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact hzvU.1
          · exact hzvU.2⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
    rw [hfilt_ins, Finset.card_insert_of_notMem (fun hm ↦ hzv_notJ (Finset.mem_filter.mp hm).1)]
      at hUgt
    have hJ_tight : (J.filter fun e ↦ ∀ x ∈ e, x ∈ U).card = 2 * U.card - 3 := by omega
    let UB := U ∩ B
    let US' := U ∩ S'
    have hdisj_f : Disjoint ((IB.erase s(p, q)).filter fun e ↦ ∀ x ∈ e, x ∈ U)
        (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ U) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hIB_er_eq : ((IB.erase s(p, q)).filter fun e ↦ ∀ x ∈ e, x ∈ U) =
        (IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB).erase s(p, q) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_erase, UB, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hne, heI⟩, heU⟩
        exact ⟨hne, heI, fun x hx ↦ ⟨heU x hx, hIB_B e heI x hx⟩⟩
      · rintro ⟨hne, heI, heUB⟩
        exact ⟨⟨hne, heI⟩, fun x hx ↦ (heUB x hx).1⟩
    have hIS'_eq : (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ U) =
        (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US') := by
      ext e; simp only [Finset.mem_filter, US', Finset.mem_inter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨h2 x hx, hIS'_S' e h1 x hx⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ (h2 x hx).1⟩⟩
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj_f, hIB_er_eq, hIS'_eq] at hJ_tight
    have hIB_c := (isLamanSparse_forall_iff hIB_G).mp hIB_sp
    have hIS'_c := (isLamanSparse_forall_iff hIS'_G).mp hIS'_sp
    have hzero : ∀ (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ G.edgeSet →
        ∀ W : Finset V, W.card ≤ 1 → (F.filter fun e ↦ ∀ x ∈ e, x ∈ W).card = 0 := by
      intro F hFG W hW1
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heF, heW⟩ := Finset.mem_filter.mp he
      have hne := G.not_isDiag_of_mem_edgeSet (hFG heF)
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := by simpa using hne
        have h2 := Finset.one_lt_card.mpr ⟨a, heW a (by simp), b, heW b (by simp), hab⟩
        omega
    have hcard_inter : UB.card + US'.card ≤ U.card + (U ∩ {p, q}).card := by
      have h1 := Finset.card_union_add_card_inter UB US'
      have hsub : UB ∪ US' ⊆ U :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hi : UB ∩ US' = U ∩ {p, q} := by
        ext x; simp only [UB, US', Finset.mem_inter]
        rw [← hinter, Finset.mem_inter]; tauto
      have hle := Finset.card_le_card hsub
      rw [hi] at h1; omega
    have hk_le : (U ∩ {p, q}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair hpq])
    have hzUB : z ∈ UB := Finset.mem_inter.mpr ⟨hzvU.1, hzB⟩
    have hvUS' : v ∈ US' := Finset.mem_inter.mpr ⟨hzvU.2, hvS'⟩
    have hUB1 : 1 ≤ UB.card := Finset.card_pos.mpr ⟨z, hzUB⟩
    have hUS'1 : 1 ≤ US'.card := Finset.card_pos.mpr ⟨v, hvUS'⟩
    have her_le := Finset.card_erase_le (s := IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB) (a := s(p, q))
    -- Force k = 2 (`p, q ∈ U`) and `IS'` tight on `US'`
    have hk2 : (U ∩ {p, q}).card = 2 := by
      by_contra hne2
      have hk1 : (U ∩ {p, q}).card ≤ 1 := by omega
      have hge2_of_pos : 0 < (U ∩ {p, q}).card → 2 ≤ UB.card ∧ 2 ≤ US'.card := by
        intro hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨hwU, hwpq⟩ := Finset.mem_inter.mp hw
        have hwB : w ∈ B := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwpq
          rcases hwpq with rfl | rfl <;> assumption
        have hwS' : w ∈ S' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwpq
          rcases hwpq with rfl | rfl <;> assumption
        have hwz : w ≠ z := fun h ↦ hzS' (h ▸ hwS')
        have hwv : w ≠ v := fun h ↦ hvB (h ▸ hwB)
        exact ⟨Finset.one_lt_card.mpr ⟨w, Finset.mem_inter.mpr ⟨hwU, hwB⟩, z, hzUB, hwz⟩,
          Finset.one_lt_card.mpr ⟨w, Finset.mem_inter.mpr ⟨hwU, hwS'⟩, v, hvUS', hwv⟩⟩
      by_cases hUB2 : 2 ≤ UB.card
      · by_cases hUS'2 : 2 ≤ US'.card
        · have := hIB_c UB hUB2; have := hIS'_c US' hUS'2; omega
        · have hk0 : (U ∩ {p, q}).card = 0 := by
            by_contra hne0; exact hUS'2 (hge2_of_pos (by omega)).2
          have := hIB_c UB hUB2; have := hzero IS' hIS'_G US' (by omega); omega
      · have hk0 : (U ∩ {p, q}).card = 0 := by
          by_contra hne0; exact hUB2 (hge2_of_pos (by omega)).1
        have := hzero IB hIB_G UB (by omega)
        by_cases hUS'2 : 2 ≤ US'.card
        · have := hIS'_c US' hUS'2; omega
        · have := hzero IS' hIS'_G US' (by omega); omega
    have hpq_sub : ({p, q} : Finset V) ⊆ U := by
      have heq := Finset.eq_of_subset_of_card_le (s := U ∩ {p, q}) (t := {p, q})
        Finset.inter_subset_right (by rw [Finset.card_pair hpq]; omega)
      exact heq ▸ Finset.inter_subset_left
    have hpUB : p ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hpB⟩
    have hqUB : q ∈ UB := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hqB⟩
    have hpUS' : p ∈ US' := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hpS'⟩
    have hqUS' : q ∈ US' := Finset.mem_inter.mpr ⟨hpq_sub (by simp), hqS'⟩
    have hUB2 : 2 ≤ UB.card := Finset.one_lt_card.mpr ⟨p, hpUB, q, hqUB, hpq⟩
    have hUS'2 : 2 ≤ US'.card := Finset.one_lt_card.mpr ⟨p, hpUS', q, hqUS', hpq⟩
    have hpq_mem_f : s(p, q) ∈ IB.filter fun e ↦ ∀ x ∈ e, x ∈ UB := by
      refine Finset.mem_filter.mpr ⟨hpq_IB, fun x hx ↦ ?_⟩
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_erase_of_mem hpq_mem_f] at hJ_tight
    have hB_le := hIB_c UB hUB2
    have hS'_le := hIS'_c US' hUS'2
    have hUS'_tight : (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US').card = 2 * US'.card - 3 := by omega
    -- Deduce that `FS' ∪ {s(z, p), s(z, q), s(z, v)}` has rank ≤ M.rk FS' + 2
    by_contra hgt
    let Star : Finset (Sym2 V) := {s(z, p), s(z, q), s(z, v)}
    have hStar_G : (Star : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      simp only [Star, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hIS'_ind : M.Indep (IS' : Set (Sym2 V)) :=
      (indep_rigidityMatroid_two_iff_isLamanSparse hIS'_G).mpr hIS'_sp
    have hIS'_bas : M.IsBasis (IS' : Set (Sym2 V)) FS' := by
      obtain ⟨B₀, hB₀, hsubB₀⟩ := hIS'_ind.subset_isBasis_of_subset hIS'_F
        (by rw [G.rigidityMatroid_ground 2]; exact hFS'_G)
      have hB₀_nc : B₀.ncard = M.rk FS' := hB₀.rk_eq_ncard.symm
      have heqB₀ : (IS' : Set (Sym2 V)) = B₀ := Set.eq_of_subset_of_ncard_le hsubB₀
        (by rw [hB₀_nc, Set.ncard_coe_finset, hIS'_card]) (Set.toFinite B₀)
      exact heqB₀ ▸ hB₀
    have hcl_eq : M.closure (IS' : Set (Sym2 V)) = M.closure FS' := hIS'_bas.closure_eq_closure
    have hrk_eq : M.rk ((IS' : Set (Sym2 V)) ∪ (Star : Set (Sym2 V))) =
        M.rk (FS' ∪ (Star : Set (Sym2 V))) := by
      rw [← M.rk_closure_eq, M.closure_union_congr_left hcl_eq, M.rk_closure_eq]
    have hStar_coe : (Star : Set (Sym2 V)) = {s(z, p), s(z, q), s(z, v)} := by
      simp [Star]
    have hdisj_IS : Disjoint IS' Star := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Star, Finset.mem_insert, Finset.mem_singleton] at he2
      rcases he2 with rfl | rfl | rfl <;> exact hzS' (hIS'_S' _ he1 z (by simp))
    have hStar_card : Star.card = 3 := by
      have h1 : s(z, p) ≠ s(z, q) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hpq h'
        · exact hqz h'.symm
      have h2 : s(z, p) ≠ s(z, v) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hpv h'
        · exact hzS' (h' ▸ hvS')
      have h3 : s(z, q) ≠ s(z, v) := fun h ↦ by
        simp only [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hqv h'
        · exact hzS' (h' ▸ hvS')
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    have hU_card : (IS' ∪ Star).card = M.rk FS' + 3 := by
      rw [Finset.card_union_of_disjoint hdisj_IS, hIS'_card, hStar_card]
    have hU_rk : M.rk ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V)) ≥ (IS' ∪ Star).card := by
      rw [Finset.coe_union, hrk_eq, hStar_coe, hU_card]
      dsimp only [M] at hgt ⊢; omega
    have hU_ind : M.Indep ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V)) := by
      obtain ⟨B₀, hB₀⟩ := M.exists_isBasis ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V))
        (by
          rw [G.rigidityMatroid_ground 2, Finset.coe_union]
          exact Set.union_subset hIS'_G hStar_G)
      have hB₀_nc : B₀.ncard = M.rk ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V)) :=
        hB₀.rk_eq_ncard.symm
      have hB₀_eq : B₀ = ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V)) :=
        Set.eq_of_subset_of_ncard_le hB₀.subset (by rw [hB₀_nc, Set.ncard_coe_finset]; omega)
          (Set.toFinite _)
      exact hB₀_eq ▸ hB₀.indep
    have hU_G : ((IS' ∪ Star : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Finset.coe_union]; exact Set.union_subset hIS'_G hStar_G
    have hU_sp := (indep_rigidityMatroid_two_iff_isLamanSparse hU_G).mp hU_ind
    let W : Finset V := insert z US'
    have hz_not_US' : z ∉ US' := fun hm ↦ hzS' (Finset.mem_inter.mp hm).2
    have hW_card : W.card = US'.card + 1 := Finset.card_insert_of_notMem hz_not_US'
    have hW_le := (isLamanSparse_forall_iff hU_G).mp hU_sp W (by omega)
    have hsub_W : (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US') ∪ Star ⊆
        ((IS' ∪ Star).filter fun e ↦ ∀ x ∈ e, x ∈ W) := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨heI, heUS'⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ heI, fun x hx ↦ Finset.mem_insert_of_mem (heUS' x hx)⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h2, fun x hx ↦ ?_⟩
        simp only [Star, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hx <;>
          rcases hx with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hpUS'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hqUS'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hvUS'
    have hdisj_W : Disjoint (IS'.filter fun e ↦ ∀ x ∈ e, x ∈ US') Star :=
      hdisj_IS.mono_left (Finset.filter_subset _ _)
    have hcard_W := Finset.card_le_card hsub_W
    rw [Finset.card_union_of_disjoint hdisj_W, hUS'_tight, hStar_card] at hcard_W
    omega


end BridgeGluing

section HennebergMConn

variable [Fintype V]

/-- Partition rank bound lifted from `H := G.induce {u | u ≠ v}` being `IsMConnected`. -/
private lemma rk_add_ge_of_induce_ne_isMConnected [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hH : (G.induce {u : V | u ≠ v}).IsMConnected)
    {H₁ H₂ : Set (Sym2 V)}
    (hH₁ : H₁ ⊆ {e ∈ G.edgeSet | v ∉ e}) (hH₂ : H₂ ⊆ {e ∈ G.edgeSet | v ∉ e})
    (hdisj : Disjoint H₁ H₂) (hU : H₁ ∪ H₂ = {e ∈ G.edgeSet | v ∉ e})
    (hH₁ne : H₁.Nonempty) (hH₂ne : H₂.Nonempty) :
    2 * Fintype.card V - 4 ≤ (G.rigidityMatroid 2).rk H₁ + (G.rigidityMatroid 2).rk H₂ := by
  let H := G.induce {u : V | u ≠ v}
  let f : Sym2 {u : V // u ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hpre_ne : ∀ S : Set (Sym2 V), S ⊆ {e ∈ G.edgeSet | v ∉ e} → S.Nonempty →
      (f ⁻¹' S).Nonempty := by
    rintro S hS ⟨e, he⟩
    have hnotv := (hS he).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hav : a ≠ v := fun h ↦ hnotv (h ▸ by simp)
      have hbv : b ≠ v := fun h ↦ hnotv (h ▸ by simp)
      exact ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), by simpa [f] using he⟩
  have hsub₁ : f ⁻¹' H₁ ⊆ H.edgeSet := fun e he ↦ by
    have := (hH₁ he).1
    induction e using Sym2.inductionOn with
    | _ a b => exact this
  have hcompl : H.edgeSet \ (f ⁻¹' H₁) = f ⁻¹' H₂ := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_preimage]
    constructor
    · rintro ⟨heH, hnot1⟩
      have hfe : f e ∈ {e' ∈ G.edgeSet | v ∉ e'} := by
        induction e using Sym2.inductionOn with
        | _ a b =>
          refine ⟨heH, fun hv ↦ ?_⟩
          simp only [f, Sym2.mem_map] at hv
          rcases hv with ⟨y, _, hy⟩
          exact y.property hy
      rw [← hU] at hfe
      exact hfe.resolve_left hnot1
    · intro he2
      have hhe : e ∈ H.edgeSet := by
        have := (hH₂ he2).1
        induction e using Sym2.inductionOn with
        | _ a b => exact this
      exact ⟨hhe, fun he1 ↦ Set.disjoint_left.mp hdisj he1 he2⟩
  have hcardW : Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - 1 := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    change Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - Fintype.card {u : V // u = v} at h1
    have h2 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
    omega
  have hV5 : 5 ≤ Fintype.card V := by have := hH.four_le_card; omega
  have hbound := (isMConnected_iff_rk_add_ge hH.four_le_card hH.2).mp hH
    (f ⁻¹' H₁) hsub₁ (hpre_ne H₁ hH₁ hH₁ne) (hcompl ▸ hpre_ne H₂ hH₂ hH₂ne)
  change 2 * Fintype.card ↥{u : V | u ≠ v} - 2 ≤
    (H.rigidityMatroid 2).rk (f ⁻¹' H₁) + (H.rigidityMatroid 2).rk (H.edgeSet \ (f ⁻¹' H₁))
    at hbound
  rw [hcompl] at hbound
  have hrk1 : (G.rigidityMatroid 2).rk H₁ = (H.rigidityMatroid 2).rk (f ⁻¹' H₁) :=
    rk_eq_rk_induce_preimage (G := G) (W := {u : V | u ≠ v})
      (hH₁.trans fun _ h ↦ h.1) fun _ he _ hu huv ↦ (hH₁ he).2 (huv ▸ hu)
  have hrk2 : (G.rigidityMatroid 2).rk H₂ = (H.rigidityMatroid 2).rk (f ⁻¹' H₂) :=
    rk_eq_rk_induce_preimage (G := G) (W := {u : V | u ≠ v})
      (hH₂.trans fun _ h ↦ h.1) fun _ he _ hu huv ↦ (hH₂ he).2 (huv ▸ hu)
  rw [← hrk1, ← hrk2, hcardW] at hbound
  omega

/-- The set of edges of `G` incident to `v` has cardinality `G.degree v`. -/
private lemma card_toFinset_incident {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (Set.toFinite {e ∈ G.edgeSet | v ∈ e}).toFinset.card = G.degree v := by
  classical
  let Dvf : Finset (Sym2 V) := (G.neighborFinset v).image (fun u ↦ s(v, u))
  have heq : (Set.toFinite {e ∈ G.edgeSet | v ∈ e}).toFinset = Dvf := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Dvf, Finset.mem_image,
      G.mem_neighborFinset]
    constructor
    · rintro ⟨heG, hve⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp heG
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, hab, rfl⟩
        · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨u, huv, rfl⟩
      exact ⟨G.mem_edgeSet.mpr huv, by simp⟩
  rw [heq, Finset.card_image_of_injOn, card_neighborFinset_eq_degree]
  intro a _ b _ hab
  simp only [Sym2.eq_iff] at hab
  rcases hab with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · rw [← h1, h2]

/-- Adding a vertex `v` of degree at least `3` to a spanning `IsMConnected` graph on `V \ {v}`
produces an `IsMConnected` graph on `V`. -/
theorem isMConnected_of_delete_degThree [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdeg : 3 ≤ G.degree v) (hH : (G.induce ({u : V | u ≠ v})).IsMConnected) :
    G.IsMConnected := by
  have hcardW0 : Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - 1 := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    change Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - Fintype.card {u : V // u = v} at h1
    have h2 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
    omega
  have hV5 : 5 ≤ Fintype.card V := by have := hH.four_le_card; omega
  classical
  have hH' : (G.induce {u : V | u ≠ v}).IsMConnected :=
    isMConnected_iff.mpr (isMConnected_iff.mp hH)
  have hcardW : Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - 1 := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    change Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - Fintype.card {u : V // u = v} at h1
    have h2 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
    omega
  have hno : ∀ x : V, ∃ y : V, G.Adj x y := by
    intro x
    by_cases hxv : x = v
    · subst hxv
      have hpos : 0 < (G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, (G.mem_neighborFinset x y).mp hy⟩
    · obtain ⟨y, hy⟩ := hH'.2 ⟨x, hxv⟩
      exact ⟨y.val, hy⟩
  rw [isMConnected_iff_rk_add_ge (by omega) hno]
  let EH : Set (Sym2 V) := {e ∈ G.edgeSet | v ∉ e}
  let Dv : Set (Sym2 V) := {e ∈ G.edgeSet | v ∈ e}
  have hrk_EH : (G.rigidityMatroid 2).rk EH = 2 * Fintype.card V - 5 := by
    rw [rk_eq_rk_induce_preimage (G := G) (W := {u : V | u ≠ v}) (T := EH) (fun _ h ↦ h.1)
      (fun _ he _ hu huv ↦ he.2 (huv ▸ hu))]
    have hpre : Sym2.map Subtype.val ⁻¹' EH = (G.induce {u : V | u ≠ v}).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [EH, Set.mem_preimage, Set.mem_ofPred_eq, Sym2.mem_map]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun ⟨y, _, hy⟩ ↦ y.property hy⟩⟩
    rw [hpre, ← (G.induce {u : V | u ≠ v}).rigidityMatroid_ground 2, Matroid.rk_ground,
      ← rigidityRank_def, hH'.rigidityRank_eq, hcardW]
    omega
  intro E₁ hE₁ hE₁ne hE₂ne
  let E₂ := G.edgeSet \ E₁
  change 2 * Fintype.card V - 2 ≤ (G.rigidityMatroid 2).rk E₁ + (G.rigidityMatroid 2).rk E₂
  let H₁ := E₁ ∩ EH
  let H₂ := E₂ ∩ EH
  let D₁ := E₁ ∩ Dv
  let D₂ := E₂ ∩ Dv
  have hE₁_eq : E₁ = H₁ ∪ D₁ := by
    ext e; simp only [H₁, D₁, EH, Dv, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun he ↦ if hv : v ∈ e then Or.inr ⟨he, hE₁ he, hv⟩
        else Or.inl ⟨he, hE₁ he, hv⟩,
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hE₂_eq : E₂ = H₂ ∪ D₂ := by
    ext e; simp only [H₂, D₂, E₂, EH, Dv, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_sdiff]
    exact ⟨fun ⟨he, hn⟩ ↦ if hv : v ∈ e then Or.inr ⟨⟨he, hn⟩, he, hv⟩
        else Or.inl ⟨⟨he, hn⟩, he, hv⟩,
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hH_part : H₁ ∪ H₂ = EH ∧ Disjoint H₁ H₂ := by
    refine ⟨?_, Set.disjoint_left.mpr fun e h1 h2 ↦ h2.1.2 h1.1⟩
    ext e; simp only [H₁, H₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨h.1, he1⟩, h⟩
  have hD_card_sum : (Set.toFinite D₁).toFinset.card + (Set.toFinite D₂).toFinset.card =
      G.degree v := by
    rw [← card_toFinset_incident (G := G) v]
    have hdisj : Disjoint (Set.toFinite D₁).toFinset (Set.toFinite D₂).toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Set.Finite.mem_toFinset _ |>.mp h2).1.2 (Set.Finite.mem_toFinset _ |>.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, D₁, D₂, E₂, Set.mem_inter_iff,
      Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨h.1, he1⟩, h⟩
  have hinc₁ : (G.rigidityMatroid 2).rk H₁ + min (Set.toFinite D₁).toFinset.card 2 ≤
      (G.rigidityMatroid 2).rk E₁ := by
    conv_rhs => rw [hE₁_eq]
    exact rk_add_inc_ge (Set.inter_subset_right.trans fun _ h ↦ h.1)
      (Set.inter_subset_right.trans fun _ h ↦ h.1) (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.2)
  have hinc₂ : (G.rigidityMatroid 2).rk H₂ + min (Set.toFinite D₂).toFinset.card 2 ≤
      (G.rigidityMatroid 2).rk E₂ := by
    conv_rhs => rw [hE₂_eq]
    exact rk_add_inc_ge (Set.inter_subset_right.trans fun _ h ↦ h.1)
      (Set.inter_subset_right.trans fun _ h ↦ h.1) (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.2)
  have hstar_rk : ∀ D : Set (Sym2 V), D ⊆ Dv →
      (Set.toFinite D).toFinset.card ≤ (G.rigidityMatroid 2).rk D := by
    intro D hD
    have hDG : D ⊆ G.edgeSet := hD.trans fun _ h ↦ h.1
    have hDfG : ((Set.toFinite D).toFinset : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Set.Finite.coe_toFinset]; exact hDG
    exact card_le_rk_of_lamanSparse hDG (by rw [Set.Finite.coe_toFinset])
      (isLamanSparse_fromEdgeSet_star hDfG fun e he ↦ (hD ((Set.Finite.mem_toFinset _).mp he)).2)
  by_cases hH₁ne : H₁.Nonempty
  · by_cases hH₂ne : H₂.Nonempty
    · have hHsum := rk_add_ge_of_induce_ne_isMConnected hH' Set.inter_subset_right
        Set.inter_subset_right hH_part.2 hH_part.1 hH₁ne hH₂ne
      dsimp only [H₁, H₂, EH] at hinc₁ hinc₂ hHsum
      omega
    · have hH₂e : H₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hH₂ne
      have hH₁full : H₁ = EH := by rw [← hH_part.1, hH₂e, Set.union_empty]
      have hE₂eq : E₂ = D₂ := by rw [hE₂_eq, hH₂e, Set.empty_union]
      have hD₂ge := hstar_rk D₂ Set.inter_subset_right
      have hD₂pos : 1 ≤ (Set.toFinite D₂).toFinset.card := by
        obtain ⟨e, he⟩ := hE₂ne
        have he' : e ∈ E₂ := he
        rw [hE₂eq] at he'
        exact Finset.card_pos.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he'⟩
      rw [hH₁full, hrk_EH] at hinc₁
      conv_rhs at hD₂ge => rw [← hE₂eq]
      omega
  · have hH₁e : H₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hH₁ne
    have hH₂full : H₂ = EH := by rw [← hH_part.1, hH₁e, Set.empty_union]
    have hE₁eq : E₁ = D₁ := by rw [hE₁_eq, hH₁e, Set.empty_union]
    have hD₁ge := hstar_rk D₁ Set.inter_subset_right
    have hD₁pos : 1 ≤ (Set.toFinite D₁).toFinset.card := by
      obtain ⟨e, he⟩ := hE₁ne
      rw [hE₁eq] at he
      exact Finset.card_pos.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
    rw [hH₂full, hrk_EH] at hinc₂
    conv_rhs at hD₁ge => rw [← hE₁eq]
    omega

/-- **Henneberg $1$-Extension Lemma** for `IsMConnected`: if `v` has degree at least `3` in `G`,
`x` and `y` are distinct neighbors of `v`, and `G.oneReduce v x y` is `IsMConnected`, then
`G` is `IsMConnected`. -/
theorem isMConnected_of_oneReduce [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x y : V} (hdeg : 3 ≤ G.degree v) (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y)
    (hH : (G.oneReduce v x y).IsMConnected) : G.IsMConnected := by
  by_cases hadjxy : G.Adj x y
  · have heq : G.oneReduce v x y = G.induce {u : V | u ≠ v} := by
      ext a b
      simp only [oneReduce_adj, induce_adj]
      refine ⟨fun h ↦ h.elim id fun ⟨_, hs⟩ ↦ ?_, Or.inl⟩
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadjxy
      · exact hadjxy.symm
    exact isMConnected_of_delete_degThree hdeg (heq ▸ hH)
  have hcardW0 : Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - 1 := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    change Fintype.card ↥{u : V | u ≠ v} = Fintype.card V - Fintype.card {u : V // u = v} at h1
    have h2 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
    omega
  have hV5 : 5 ≤ Fintype.card V := by
    have h4 : 4 ≤ Fintype.card ↥{u : V | u ≠ v} := hH.four_le_card
    omega
  classical
  have hH' : (G.oneReduce v x y).IsMConnected := isMConnected_iff.mpr (isMConnected_iff.mp hH)
  have hno : ∀ a : V, ∃ b : V, G.Adj a b := by
    intro a
    by_cases hav : a = v
    · exact ⟨x, hav ▸ hvx⟩
    · have h3 := hH'.three_le_degree ⟨a, hav⟩
      have hgt : 1 < ((G.oneReduce v x y).neighborFinset ⟨a, hav⟩).card := by
        rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hgt
      have h1 := ((G.oneReduce v x y).mem_neighborFinset ⟨a, hav⟩ u₁).mp hu₁
      have h2 := ((G.oneReduce v x y).mem_neighborFinset ⟨a, hav⟩ u₂).mp hu₂
      rcases (oneReduce_adj G v x y _ _).mp h1 with h1G | ⟨_, heq1⟩
      · exact ⟨u₁.val, h1G⟩
      · rcases (oneReduce_adj G v x y _ _).mp h2 with h2G | ⟨hne2, heq2⟩
        · exact ⟨u₂.val, h2G⟩
        · exfalso
          rw [← heq1] at heq2
          simp only [Sym2.eq_iff] at heq2
          rcases heq2 with ⟨_, h⟩ | ⟨_, h2'⟩
          · exact hne12 (Subtype.ext h.symm)
          · exact hne2 h2'.symm
  rw [isMConnected_iff_rk_add_ge (by omega) hno]
  -- Pick a third neighbor z of v distinct from x, y
  obtain ⟨z, hz_nb, hz_not⟩ : ∃ z ∈ G.neighborFinset v, z ∉ ({x, y} : Finset V) := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card hall
    rw [card_neighborFinset_eq_degree, Finset.card_pair hxy] at hle
    omega
  have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz_nb
  have hxz : x ≠ z := fun h ↦ hz_not (h ▸ Finset.mem_insert_self x {y})
  have hyz : y ≠ z := fun h ↦ hz_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  let Gp := G.addEdge x y
  let M := Gp.rigidityMatroid 2
  have hGp_le : G ≤ Gp := fun _ _ h ↦ (G.addEdge_adj x y _ _).mpr (Or.inl h)
  have hrk_G_eq : ∀ S : Set (Sym2 V), S ⊆ G.edgeSet → (G.rigidityMatroid 2).rk S = M.rk S :=
    fun S hS ↦ by rw [← rigidityMatroid_restrict_of_le hGp_le 2, Matroid.restrict_rk_eq _ hS]
  have hxy_Gp : s(x, y) ∈ Gp.edgeSet :=
    Gp.mem_edgeSet.mpr ((G.addEdge_adj x y x y).mpr (Or.inr ⟨hxy, rfl⟩))
  have hxy_notG : s(x, y) ∉ G.edgeSet := fun hm ↦ hadjxy (G.mem_edgeSet.mp hm)
  let EHp : Set (Sym2 V) := {e ∈ Gp.edgeSet | v ∉ e}
  let EH : Set (Sym2 V) := {e ∈ G.edgeSet | v ∉ e}
  let Dv : Set (Sym2 V) := {e ∈ G.edgeSet | v ∈ e}
  have hxy_EHp : s(x, y) ∈ EHp := ⟨hxy_Gp, fun hm ↦ by
    simp only [Sym2.mem_iff] at hm; rcases hm with h | h
    · exact hvx.ne h
    · exact hvy.ne h⟩
  have hEH_eq : EH = EHp \ {s(x, y)} := by
    ext e; simp only [EH, EHp, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨heG, hnotv⟩
      exact ⟨⟨edgeSet_mono hGp_le heG, hnotv⟩, fun h ↦ hxy_notG (h ▸ heG)⟩
    · rintro ⟨⟨heGp, hnotv⟩, hne⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases (G.addEdge_adj x y a b).mp (Gp.mem_edgeSet.mp heGp) with hG | ⟨_, heq⟩
        · exact ⟨G.mem_edgeSet.mpr hG, hnotv⟩
        · exact (hne heq).elim
  -- Swap bound: when all of Dv is on one side, rk (H₀ ∪ Dv) ≥ rk (insert s(x,y) H₀) + 2
  have hswap_rk : ∀ H₀ : Set (Sym2 V), H₀ ⊆ EH →
      M.rk (insert s(x, y) H₀) + 2 ≤ M.rk (H₀ ∪ Dv) := by
    intro H₀ hH₀
    have hH₀G : H₀ ⊆ Gp.edgeSet := hH₀.trans fun _ h ↦ edgeSet_mono hGp_le h.1
    have hDvG : Dv ⊆ Gp.edgeSet := fun _ h ↦ edgeSet_mono hGp_le h.1
    have hsing_sp :
        (SimpleGraph.fromEdgeSet (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V))).IsLamanSparse :=
      isLamanSparse_fromEdgeSet_of_card_le_three (G := Gp)
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hxy_Gp) (by simp)
    obtain ⟨I, hxy_I, hI_sub, hI_sp, hI_card⟩ :=
      exists_lamanSparse_basis_superset (G := Gp) (Set.insert_subset hxy_Gp hH₀G)
        (J := {s(x, y)})
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        hsing_sp
    have hxy_mem : s(x, y) ∈ I := hxy_I (Finset.mem_singleton_self _)
    have hI_notv : ∀ e ∈ I, v ∉ e := fun e he ↦ by
      rcases Set.mem_insert_iff.mp (hI_sub he) with rfl | heH₀
      · exact hxy_EHp.2
      · exact (hH₀ heH₀).2
    let D3 : Finset (Sym2 V) := {s(v, x), s(v, y), s(v, z)}
    have hsp' := isLamanSparse_oneExt_swap (G := G)
      (hI_sub.trans (Set.insert_subset hxy_Gp hH₀G)) hI_notv hI_sp hxy_mem hvx hvy hvz
    have hD3_card : D3.card = 3 := by
      have h1 : s(v, x) ≠ s(v, y) := fun h ↦ by
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hxy h'
        · exact hvy.ne h'
      have h2 : s(v, x) ≠ s(v, z) := fun h ↦ by
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hxz h'
        · exact hvz.ne h'
      have h3 : s(v, y) ≠ s(v, z) := fun h ↦ by
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hyz h'
        · exact hvz.ne h'
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    have hdisj : Disjoint (I.erase s(x, y)) D3 := by
      rw [Finset.disjoint_left]
      intro e heI heD
      have hnv := hI_notv e (Finset.mem_of_mem_erase heI)
      simp only [D3, Finset.mem_insert, Finset.mem_singleton] at heD
      rcases heD with rfl | rfl | rfl <;> exact hnv (by simp)
    have hsub : ((I.erase s(x, y) ∪ D3 : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ H₀ ∪ Dv := by
      rw [Finset.coe_union]
      refine Set.union_subset_union (fun e he ↦ ?_) (fun e he ↦ ?_)
      · obtain ⟨hne, heI⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
        exact (Set.mem_insert_iff.mp (hI_sub heI)).resolve_left hne
      · simp only [D3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨G.mem_edgeSet.mpr hvx, by simp⟩
        · exact ⟨G.mem_edgeSet.mpr hvy, by simp⟩
        · exact ⟨G.mem_edgeSet.mpr hvz, by simp⟩
    have hle := card_le_rk_of_lamanSparse (G := Gp) (Set.union_subset hH₀G hDvG) hsub hsp'
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hxy_mem, hI_card,
      hD3_card] at hle
    have hpos : 1 ≤ M.rk (insert s(x, y) H₀) := by
      change 1 ≤ (Gp.rigidityMatroid 2).rk (insert s(x, y) H₀)
      rw [← hI_card]; exact Finset.card_pos.mpr ⟨s(x, y), hxy_mem⟩
    dsimp only [M] at *
    omega
  intro E₁ hE₁ hE₁ne hE₂ne
  let E₂ := G.edgeSet \ E₁
  rw [hrk_G_eq E₁ hE₁, hrk_G_eq E₂ Set.sdiff_subset]
  let H₁ := E₁ ∩ EH
  let H₂ := E₂ ∩ EH
  let D₁ := E₁ ∩ Dv
  let D₂ := E₂ ∩ Dv
  have hE₁_eq : E₁ = H₁ ∪ D₁ := by
    ext e; simp only [H₁, D₁, EH, Dv, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun he ↦ if hv : v ∈ e then Or.inr ⟨he, hE₁ he, hv⟩
        else Or.inl ⟨he, hE₁ he, hv⟩,
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hE₂_eq : E₂ = H₂ ∪ D₂ := by
    ext e; simp only [H₂, D₂, E₂, EH, Dv, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_sdiff]
    exact ⟨fun ⟨he, hn⟩ ↦ if hv : v ∈ e then Or.inr ⟨⟨he, hn⟩, he, hv⟩
        else Or.inl ⟨⟨he, hn⟩, he, hv⟩,
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hH_part : H₁ ∪ H₂ = EH ∧ Disjoint H₁ H₂ := by
    refine ⟨?_, Set.disjoint_left.mpr fun e h1 h2 ↦ h2.1.2 h1.1⟩
    ext e; simp only [H₁, H₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨h.1, he1⟩, h⟩
  have hD_part : D₁ ∪ D₂ = Dv ∧ Disjoint D₁ D₂ := by
    refine ⟨?_, Set.disjoint_left.mpr fun e h1 h2 ↦ h2.1.2 h1.1⟩
    ext e; simp only [D₁, D₂, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases he1 : e ∈ E₁
      · exact Or.inl ⟨he1, h⟩
      · exact Or.inr ⟨⟨h.1, he1⟩, h⟩
  have hD_card_sum : (Set.toFinite D₁).toFinset.card + (Set.toFinite D₂).toFinset.card =
      G.degree v := by
    rw [← card_toFinset_incident (G := G) v]
    have hdisj : Disjoint (Set.toFinite D₁).toFinset (Set.toFinite D₂).toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Set.disjoint_left.mp hD_part.2 ((Set.Finite.mem_toFinset _).mp h1)
        ((Set.Finite.mem_toFinset _).mp h2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    rw [← Set.mem_union, hD_part.1]
  have hEH_ne : EH.Nonempty := by
    have hH2 := hH'.1.1
    have hcard : (G.oneReduce v x y).edgeFinset.card ≥ 2 := by
      rw [Nat.card_eq_fintype_card, card_edgeSet] at hH2; omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (G.oneReduce v x y).edgeFinset.card)
    let f : Sym2 {u : V // u ≠ v} → Sym2 V := Sym2.map Subtype.val
    have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    have hmem_EHp : ∀ e ∈ (G.oneReduce v x y).edgeFinset, f e ∈ EHp := fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        refine ⟨Gp.mem_edgeSet.mpr (mem_edgeFinset.mp he), fun hv ↦ ?_⟩
        simp only [f, Sym2.mem_map] at hv
        rcases hv with ⟨w, _, hw⟩
        exact w.property hw
    by_cases h1 : f e₁ = s(x, y)
    · refine ⟨f e₂, hEH_eq.symm ▸ ⟨hmem_EHp e₂ he₂, fun h2 ↦ hne (hf_inj (h1.trans h2.symm))⟩⟩
    · exact ⟨f e₁, hEH_eq.symm ▸ ⟨hmem_EHp e₁ he₁, h1⟩⟩
  by_cases hD₁ne : D₁.Nonempty
  · by_cases hD₂ne : D₂.Nonempty
    · -- Both D₁ and D₂ are nonempty: min |D₁| 2 + min |D₂| 2 ≥ 3
      have hD₁pos : 1 ≤ (Set.toFinite D₁).toFinset.card := by
        obtain ⟨e, he⟩ := hD₁ne; exact Finset.card_pos.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
      have hD₂pos : 1 ≤ (Set.toFinite D₂).toFinset.card := by
        obtain ⟨e, he⟩ := hD₂ne; exact Finset.card_pos.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
      have hinc₁ : M.rk H₁ + min (Set.toFinite D₁).toFinset.card 2 ≤ M.rk E₁ := by
        conv_rhs => rw [hE₁_eq]
        exact rk_add_inc_ge (G := Gp)
          (Set.inter_subset_right.trans fun _ h ↦ edgeSet_mono hGp_le h.1)
          (Set.inter_subset_right.trans fun _ h ↦ edgeSet_mono hGp_le h.1)
          (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.2)
      have hinc₂ : M.rk H₂ + min (Set.toFinite D₂).toFinset.card 2 ≤ M.rk E₂ := by
        conv_rhs => rw [hE₂_eq]
        exact rk_add_inc_ge (G := Gp)
          (Set.inter_subset_right.trans fun _ h ↦ edgeSet_mono hGp_le h.1)
          (Set.inter_subset_right.trans fun _ h ↦ edgeSet_mono hGp_le h.1)
          (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.2)
      have hH_sum : 2 * Fintype.card V - 5 ≤ M.rk H₁ + M.rk H₂ := by
        by_cases hH₂ne : H₂.Nonempty
        · have hb := rk_add_ge_of_induce_ne_isMConnected (G := Gp) (v := v) hH'
            (Set.insert_subset hxy_EHp (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset)))
            (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset))
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ (hEH_eq ▸ hm.2).2 rfl, hH_part.2⟩)
            (by rw [Set.insert_union, hH_part.1, hEH_eq, Set.insert_eq, Set.union_comm,
                  Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxy_EHp)])
            (Set.insert_nonempty _ _) hH₂ne
          have hle1 := M.rk_insert_le (M.isRkFinite_set H₁) s(x, y)
          dsimp only [M, H₁, H₂, E₂] at hb hle1 ⊢
          omega
        · have hH₂e : H₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hH₂ne
          have hH₁full : H₁ = EH := by rw [← hH_part.1, hH₂e, Set.union_empty]
          have hb := rk_add_ge_of_induce_ne_isMConnected (G := Gp) (v := v) hH'
            (hH₁full ▸ hEH_eq ▸ Set.sdiff_subset)
            (Set.singleton_subset_iff.mpr hxy_EHp)
            (hH₁full ▸ hEH_eq ▸ disjoint_sdiff_self_left)
            (by rw [hH₁full, hEH_eq, Set.sdiff_union_of_subset
                  (Set.singleton_subset_iff.mpr hxy_EHp)])
            (hH₁full ▸ hEH_ne) (Set.singleton_nonempty _)
          have hle1 : M.rk {s(x, y)} ≤ 1 := by
            have := M.rk_insert_le (M.isRkFinite_set ∅) s(x, y)
            simpa using this
          rw [hH₁full] at hb
          dsimp only [M] at hb hle1 ⊢
          rw [hH₁full, hH₂e, Matroid.rk_empty, add_zero]
          omega
      dsimp only [M, E₂] at hinc₁ hinc₂ hH_sum ⊢
      omega
    · -- D₂ = ∅, so D₁ = Dv and E₂ = H₂ is nonempty
      have hD₂e : D₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hD₂ne
      have hD₁full : D₁ = Dv := by rw [← hD_part.1, hD₂e, Set.union_empty]
      have hE₂eq : E₂ = H₂ := by rw [hE₂_eq, hD₂e, Set.union_empty]
      have hH₂ne : H₂.Nonempty := hE₂eq ▸ hE₂ne
      have h1 := hswap_rk H₁ Set.inter_subset_right
      have h2 := rk_add_ge_of_induce_ne_isMConnected (G := Gp) (v := v) hH'
        (Set.insert_subset hxy_EHp (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset)))
        (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset))
        (Set.disjoint_insert_left.mpr ⟨fun hm ↦ (hEH_eq ▸ hm.2).2 rfl, hH_part.2⟩)
        (by rw [Set.insert_union, hH_part.1, hEH_eq, Set.insert_eq, Set.union_comm,
              Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxy_EHp)])
        (Set.insert_nonempty _ _) hH₂ne
      rw [hE₁_eq, hD₁full, hE₂eq]
      dsimp only [M, H₁, H₂, E₂] at h1 h2 ⊢
      omega
  · -- D₁ = ∅, so D₂ = Dv and E₁ = H₁ is nonempty
    have hD₁e : D₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hD₁ne
    have hD₂full : D₂ = Dv := by rw [← hD_part.1, hD₁e, Set.empty_union]
    have hE₁eq : E₁ = H₁ := by rw [hE₁_eq, hD₁e, Set.union_empty]
    have hH₁ne : H₁.Nonempty := hE₁eq ▸ hE₁ne
    have h1 := hswap_rk H₂ Set.inter_subset_right
    have h2 := rk_add_ge_of_induce_ne_isMConnected (G := Gp) (v := v) hH'
      (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset))
      (Set.insert_subset hxy_EHp (Set.inter_subset_right.trans (hEH_eq ▸ Set.sdiff_subset)))
      (Set.disjoint_insert_right.mpr ⟨fun hm ↦ (hEH_eq ▸ hm.2).2 rfl, hH_part.2⟩)
      (by rw [Set.union_insert, hH_part.1, hEH_eq, Set.insert_eq, Set.union_comm,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxy_EHp)])
      hH₁ne (Set.insert_nonempty _ _)
    rw [hE₁eq, hE₂_eq, hD₂full]
    dsimp only [M, H₁, H₂, E₂] at h1 h2 ⊢
    omega

end HennebergMConn

end SimpleGraph
