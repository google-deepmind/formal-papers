module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Interval Edge Colorings of Forests

Proof of Kamalian's theorem (1989) that every finite nonempty forest admits an interval edge
coloring, via induction on the number of edges and greedy extension at a degree-`1` leaf.

## Main declarations

- `SimpleGraph.IsAcyclic.isIntervalColorable_of_ne_bot`: every nonempty finite acyclic simple graph
  (forest) is interval colorable (`G.IsIntervalColorable`).

## References

* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

section Forests

variable {V : Type*}

private lemma isIntervalColorable_insert_pendant_aux {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hiso : G.IsIsolated v)
    {C₁ : G.EdgeLabeling ℕ} {t r cNew : ℕ} (ht : 0 < t) (hcNew : 1 ≤ cNew)
    (hprop : G.IsProperEdgeColoring C₁)
    (hord : ∀ w : V, Set.OrdConnected (C₁.incidentColorSet w))
    (hrange : Set.range C₁ = Set.Ico r (r + t))
    (hcompat : (G.IsIsolated u ∧ r = 1 ∧ cNew = 1) ∨
      (¬ G.IsIsolated u ∧ cNew + 1 = C₁.minIncidentColor u ∧
        ((cNew = 1 ∧ r = 2) ∨ (r = 1 ∧ cNew ≤ t)))) :
    (G ⊔ fromEdgeSet {s(u, v)}).IsIntervalColorable := by
  classical
  let H := G ⊔ fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∨ s(x, y) = s(u, v) := by
    intro x y
    simp only [H, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr h'.1,
      fun h ↦ h.elim Or.inl fun heq ↦ Or.inr ⟨heq, fun hxy ↦ huv ?_⟩⟩
    subst hxy
    exact Sym2.mk_isDiag_iff.mp (by rw [← heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  let f : ∀ x y : V, H.Adj x y → ℕ := fun x y h ↦
    if hs : s(x, y) = s(u, v) then cNew
    else C₁.get x y (((hH_adj x y).mp h).resolve_right hs)
  have hf_symm : ∀ (x y : V) (h : H.Adj x y), f y x h.symm = f x y h := by
    intro x y h
    dsimp only [f]
    have hswap : s(y, x) = s(x, y) := Sym2.eq_swap
    by_cases hs₁ : s(y, x) = s(u, v) <;> by_cases hs₂ : s(x, y) = s(u, v)
    · simp only [hs₁, hs₂, ↓reduceDIte]
    · exact False.elim (hs₂ (hswap.symm.trans hs₁))
    · exact False.elim (hs₁ (hswap.trans hs₂))
    · simp only [hs₁, hs₂, ↓reduceDIte]
      exact C₁.get_comm x y _
  let C' : H.EdgeLabeling ℕ := EdgeLabeling.mk f hf_symm
  have hget_new : ∀ {x y : V} (h : H.Adj x y), s(x, y) = s(u, v) → C'.get x y h = cNew :=
    fun {_ _} h hs ↦ by
      change f _ _ h = cNew
      dsimp only [f]
      split_ifs
      rfl
  have hget_old : ∀ {x y : V} (hx : G.Adj x y) (h : H.Adj x y),
      C'.get x y h = C₁.get x y hx := fun {x y} hx h ↦ by
    have hne : s(x, y) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
      · rw [hxu, hyv] at hx; exact hiso u hx.symm
      · rw [hxv, hyu] at hx; exact hiso u hx
    change f x y h = C₁.get x y hx
    dsimp only [f]
    split_ifs
    · contradiction
    · rfl
  let t' : ℕ := if r = 2 then t + 1 else t
  have ht' : 0 < t' := by dsimp [t']; split_ifs <;> omega
  refine ⟨t', ht', C', ?_, ⟨1, ?_⟩, fun w ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro w z₁ z₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq C' w z₁ h₁, ← EdgeLabeling.get_eq C' w z₂ h₂] at heq
    rcases (hH_adj w z₁).mp h₁ with hw1 | hs1 <;>
      rcases (hH_adj w z₂).mp h₂ with hw2 | hs2
    · rw [hget_old hw1 h₁, hget_old hw2 h₂] at heq
      exact isProperEdgeColoring_iff_forall_adj.mp hprop w z₁ z₂ hw1 hw2 heq
    · rw [hget_old hw1 h₁, hget_new h₂ hs2] at heq
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcompat with ⟨hiso_u, _⟩ | ⟨_, hmin, _⟩
        · exact False.elim (hiso_u z₁ hw1)
        · have hle := C₁.minIncidentColor_le_of_adj hw1; omega
      · exact False.elim (hiso z₁ hw1)
    · rw [hget_new h₁ hs1, hget_old hw2 h₂] at heq
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcompat with ⟨hiso_u, _⟩ | ⟨_, hmin, _⟩
        · exact False.elim (hiso_u z₂ hw2)
        · have hle := C₁.minIncidentColor_le_of_adj hw2; omega
      · exact False.elim (hiso z₂ hw2)
    · rcases Sym2.eq_iff.mp (hs1.trans hs2.symm) with ⟨_, hz⟩ | ⟨hwz, _⟩
      · exact hz
      · exact False.elim (h₂.ne hwz)
  · ext c
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x y := he
      rw [← EdgeLabeling.get_eq C' x y hadj]
      rcases (hH_adj x y).mp hadj with hx | hs
      · rw [hget_old hx hadj, EdgeLabeling.get_eq]
        have hmem := hrange ▸ Set.mem_range_self (⟨s(x, y), hx⟩ : G.edgeSet)
        rw [Set.mem_Ico] at hmem
        rcases hcompat with ⟨_, rfl, rfl⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, _⟩⟩ <;>
          dsimp only [t'] <;> split_ifs <;> omega
      · rw [hget_new hadj hs]
        rcases hcompat with ⟨_, rfl, rfl⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, _⟩⟩ <;>
          dsimp only [t'] <;> split_ifs <;> omega
    · rintro ⟨hc1, hct⟩
      by_cases hcn : c = cNew
      · subst hcn
        have hadj : H.Adj u v := (hH_adj u v).mpr (Or.inr rfl)
        refine ⟨⟨s(u, v), hadj⟩, ?_⟩
        exact (EdgeLabeling.get_eq C' u v hadj).symm.trans (hget_new hadj rfl)
      · have hmem : c ∈ Set.range C₁ := by
          rw [hrange, Set.mem_Ico]
          rcases hcompat with ⟨_, rfl, rfl⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, _⟩⟩ <;>
            dsimp only [t'] at hct <;> split_ifs at hct <;> omega
        obtain ⟨⟨e, he⟩, hce⟩ := hmem
        induction e using Sym2.ind with | _ x y =>
        have hadj : H.Adj x y := (hH_adj x y).mpr (Or.inl he)
        exact ⟨⟨s(x, y), hadj⟩,
          (EdgeLabeling.get_eq C' x y hadj).symm.trans ((hget_old he hadj).trans hce)⟩
  · by_cases hwu : w = u
    · subst hwu
      rcases hcompat with ⟨hiso_u, _⟩ | ⟨hnu, hmin, _⟩
      · have hset : C'.incidentColorSet w = {cNew} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨z, hz, hc⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases (hH_adj w z).mp hz with hw | hs
            · exact False.elim (hiso_u z hw)
            · rw [← hc, hget_new hz hs]
          · subst h
            exact ⟨v, (hH_adj w v).mpr (Or.inr rfl), hget_new _ rfl⟩
        rw [hset]; exact Set.ordConnected_singleton
      · have hset : C'.incidentColorSet w = insert cNew (C₁.incidentColorSet w) := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff]
          refine ⟨fun ⟨z, hz, hc⟩ ↦ ?_, ?_⟩
          · rcases (hH_adj w z).mp hz with hw | hs
            · exact Or.inr ⟨z, hw, by rw [← hc, hget_old hw hz]⟩
            · exact Or.inl (by rw [← hc, hget_new hz hs])
          · rintro (rfl | ⟨z, hz, hc⟩)
            · exact ⟨v, (hH_adj w v).mpr (Or.inr rfl), hget_new _ rfl⟩
            · exact ⟨z, (hH_adj w z).mpr (Or.inl hz), (hget_old hz _).trans hc⟩
        rw [hset, Set.ordConnected_def]
        rintro a ha b hb z ⟨hz1, hz2⟩
        have hmin_mem : C₁.minIncidentColor w ∈ C₁.incidentColorSet w :=
          C₁.minIncidentColor_mem_of_not_isIsolated hnu
        have hmin_le : ∀ x ∈ C₁.incidentColorSet w, C₁.minIncidentColor w ≤ x := fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hx
          exact C₁.minIncidentColor_le_of_adj hy
        rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
        · rw [ha_eq] at hz1; rw [hb_eq] at hz2
          exact Or.inl (le_antisymm hz2 hz1)
        · rw [ha_eq] at hz1
          by_cases hza : z = cNew
          · exact Or.inl hza
          · exact Or.inr ((hord w).out hmin_mem hb ⟨by omega, hz2⟩)
        · rw [hb_eq] at hz2
          have := hmin_le a ha
          omega
        · exact Or.inr ((hord w).out ha hb ⟨hz1, hz2⟩)
    · by_cases hwv : w = v
      · subst hwv
        have hset : C'.incidentColorSet w = {cNew} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨z, hz, hc⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases (hH_adj w z).mp hz with hw | hs
            · exact False.elim (hiso z hw)
            · rw [← hc, hget_new hz hs]
          · subst h
            exact ⟨u, (hH_adj w u).mpr (Or.inr Sym2.eq_swap), hget_new _ Sym2.eq_swap⟩
        rw [hset]; exact Set.ordConnected_singleton
      · have hset : C'.incidentColorSet w = C₁.incidentColorSet w := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff]
          refine ⟨fun ⟨z, hz, hc⟩ ↦ ?_,
            fun ⟨z, hz, hc⟩ ↦ ⟨z, (hH_adj w z).mpr (Or.inl hz), (hget_old hz _).trans hc⟩⟩
          rcases (hH_adj w z).mp hz with hw | hs
          · exact ⟨z, hw, by rw [← hc, hget_old hw hz]⟩
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact False.elim (hwu rfl)
            · exact False.elim (hwv rfl)
        rw [hset]; exact hord w

private lemma isIntervalColorable_sup_singleton_of_isIsolated {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hiso : G.IsIsolated v) (hG : G = ⊥ ∨ G.IsIntervalColorable) :
    (G ⊔ fromEdgeSet {s(u, v)}).IsIntervalColorable := by
  classical
  rcases hG with rfl | ⟨t, ht, C₀, hC₀⟩
  · let H := (⊥ : SimpleGraph V) ⊔ fromEdgeSet ({s(u, v)} : Set (Sym2 V))
    let C : H.EdgeLabeling ℕ := EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
    refine ⟨1, Nat.one_pos, C, ?_, ⟨1, ?_⟩, fun w ↦ ?_⟩
    · rw [isProperEdgeColoring_iff_forall_adj]
      intro w z₁ z₂ h₁ h₂ _
      have h₁' := h₁
      have h₂' := h₂
      simp only [sup_adj, bot_adj, fromEdgeSet_adj, Set.mem_singleton_iff, false_or] at h₁' h₂'
      rcases Sym2.eq_iff.mp (h₁'.1.trans h₂'.1.symm) with ⟨_, hz⟩ | ⟨hwz, _⟩
      · exact hz
      · exact False.elim (h₂.ne hwz)
    · ext c
      simp only [Set.mem_Ico]
      refine ⟨fun ⟨⟨e, he⟩, hce⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ?_⟩
      · induction e using Sym2.ind with | _ x y =>
        have hadj : H.Adj x y := he
        have h1 : C.get x y hadj = 1 := rfl
        rw [EdgeLabeling.get_eq C x y hadj] at h1
        rw [← hce, h1]
        exact ⟨le_rfl, by omega⟩
      · obtain rfl : c = 1 := by omega
        have hadj : H.Adj u v := by simp [H, huv]
        exact ⟨⟨s(u, v), hadj⟩, rfl⟩
    · have hsub : C.incidentColorSet w ⊆ {1} := by rintro c ⟨z, hz, rfl⟩; rfl
      rcases Set.subset_singleton_iff_eq.mp hsub with h0 | h1
      · rw [h0]; exact Set.ordConnected_empty
      · rw [h1]; exact Set.ordConnected_singleton
  · obtain ⟨C, hC⟩ := hC₀.exists_isNormalizedIntervalEdgeColoring ht
    by_cases hiso_u : G.IsIsolated u
    · exact isIntervalColorable_insert_pendant_aux huv hiso ht le_rfl
        hC.1 hC.2.2 hC.2.1 (Or.inl ⟨hiso_u, rfl, rfl⟩)
    · have ha1 : 1 ≤ C.minIncidentColor u := hC.one_le_minIncidentColor hiso_u
      by_cases h1 : C.minIncidentColor u = 1
      · let C₁ := C.compRight (· + 1)
        have hC₁ := hC.isIntervalEdgeColoring.compRight_add 1
        have hrange₁ : Set.range C₁ = Set.Ico 2 (2 + t) := by
          obtain ⟨c₁, hc₁⟩ := hC₁.exists_range_eq_Ico
          have hc1_eq : c₁ = 2 := by
            obtain ⟨z', hz', heq'⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
              (C.minIncidentColor_mem_of_not_isIsolated hiso_u)
            have hmem2 : 2 ∈ Set.Ico c₁ (c₁ + t) := by
              rw [← hc₁]
              refine ⟨⟨s(u, z'), hz'⟩, ?_⟩
              change C.get u z' hz' + 1 = 2
              rw [heq', h1]
            have h1not : 1 ∉ Set.range C₁ := by
              rintro ⟨e, he⟩
              have hge := hC.one_le_apply e
              change C e + 1 = 1 at he
              omega
            rw [hc₁] at h1not
            rw [Set.mem_Ico] at hmem2 h1not
            omega
          exact hc1_eq ▸ hc₁
        have hmin₁ : C₁.minIncidentColor u = 2 := by
          rw [C.minIncidentColor_compRight_add 1 hiso_u, h1]
        exact isIntervalColorable_insert_pendant_aux huv hiso ht le_rfl
          hC₁.1 hC₁.2.2 hrange₁ (Or.inr ⟨hiso_u, hmin₁.symm, Or.inl ⟨rfl, rfl⟩⟩)
      · have hle_t : C.minIncidentColor u - 1 ≤ t := by
          obtain ⟨z, hz, heq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
            (C.minIncidentColor_mem_of_not_isIsolated hiso_u)
          have := hC.apply_le ⟨s(u, z), hz⟩
          rw [← heq, EdgeLabeling.get_eq]
          omega
        exact isIntervalColorable_insert_pendant_aux huv hiso ht (by omega)
          hC.1 hC.2.2 hC.2.1 (Or.inr ⟨hiso_u, by omega, Or.inr ⟨rfl, hle_t⟩⟩)

private lemma exists_degree_eq_one_of_isAcyclic [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) :
    ∃ v u : V, F.Adj v u ∧ ∀ w : V, F.Adj v w → w = u := by
  classical
  have := Fintype.ofFinite V
  let S : Set V := {v : V | ¬ F.IsIsolated v}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    apply hne
    ext x y
    simp only [bot_adj, iff_false]
    intro hxy
    exact hemp ⟨x, fun hiso ↦ hiso y hxy⟩
  let F' := F.induce S
  have hF'_acyc : F'.IsAcyclic := hF.induce S
  have hsum_deg := F'.sum_degrees_eq_twice_card_edges
  have hac := hF'_acyc.ncard_edgeSet_add_card_connectedComponent
  have hS_nonempty : Nonempty S := hS_ne.to_subtype
  have hfin_cc : Finite F'.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have hc_pos : 0 < Nat.card F'.ConnectedComponent := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨F'.connectedComponentMk hS_nonempty.some⟩, hfin_cc⟩
  have hedge_lt : F'.edgeFinset.card < Fintype.card S := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Nat.card_eq_fintype_card]
    omega
  have hlt : ∃ v : S, F'.degree v < 2 := by
    by_contra hall
    push Not at hall
    have hge : 2 * Fintype.card S ≤ ∑ v : S, F'.degree v :=
      calc
        2 * Fintype.card S = ∑ _v : S, 2 := by simp [mul_comm]
        _ ≤ ∑ v : S, F'.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    omega
  obtain ⟨v, hv⟩ := hlt
  have hv_pos : 0 < F'.degree v := by
    rw [← F'.card_neighborFinset_eq_degree, Finset.card_pos]
    have hex : ∃ w : V, F.Adj v.val w := by
      by_contra hnone; push Not at hnone; exact v.property hnone
    obtain ⟨w, hw⟩ := hex
    have hwS : w ∈ S := fun hiso ↦ hiso v.val hw.symm
    exact ⟨⟨w, hwS⟩, (F'.mem_neighborFinset v ⟨w, hwS⟩).mpr hw⟩
  have hv1 : F'.degree v = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (F'.card_neighborFinset_eq_degree v ▸ hv1)
  have huv : F.Adj v.val u.val :=
    (F'.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
  refine ⟨v.val, u.val, huv, fun w hw ↦ ?_⟩
  have hwS : w ∈ S := fun hiso ↦ hiso v.val hw.symm
  have hmem : (⟨w, hwS⟩ : S) ∈ F'.neighborFinset v := (F'.mem_neighborFinset v ⟨w, hwS⟩).mpr hw
  rw [hu, Finset.mem_singleton] at hmem
  exact congrArg Subtype.val hmem

/-- **Kamalian's theorem (1989).** Every nonempty finite acyclic simple graph (forest) is interval
colorable. -/
theorem IsAcyclic.isIntervalColorable_of_ne_bot [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) : F.IsIntervalColorable := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ {G : SimpleGraph V},
      G.IsAcyclic → G.edgeSet.ncard = n → G = ⊥ ∨ G.IsIntervalColorable from
    (hmain F.edgeSet.ncard hF rfl).resolve_left hne
  intro n
  induction n with
  | zero =>
    intro G _ hcard
    left
    ext x y
    simp only [bot_adj, iff_false]
    intro hxy
    have hpos : 0 < G.edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(x, y), hxy⟩
    omega
  | succ n ih =>
    intro G hG hcard
    right
    have hneG : G ≠ ⊥ := by
      intro hbot; subst hbot; simp at hcard
    obtain ⟨v, u, huv, huniq⟩ := exists_degree_eq_one_of_isAcyclic hG hneG
    let G' := G.deleteEdges {s(u, v)}
    have hG'_acyc : G'.IsAcyclic := hG.anti (G.deleteEdges_le _)
    have hG'_card : G'.edgeSet.ncard = n := by
      have hset : G'.edgeSet = G.edgeSet \ {s(u, v)} := by
        ext e; simp [G']
      have hmem : s(u, v) ∈ G.edgeSet := huv.symm
      rw [hset, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hmem) (Set.toFinite _),
        Set.ncard_singleton, hcard]
      simp
    have hiso : G'.IsIsolated v := fun w hw ↦ by
      rw [G.deleteEdges_adj] at hw
      have hwu := huniq w hw.1
      subst hwu
      exact hw.2 Sym2.eq_swap
    have hsup : G' ⊔ fromEdgeSet {s(u, v)} = G := by
      ext x y
      simp only [G', sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨h, _⟩ | ⟨heq, _⟩)
        · exact h
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv.symm; exact huv]
      · by_cases heq : s(x, y) = s(u, v)
        · exact Or.inr ⟨heq, h.ne⟩
        · exact Or.inl ⟨h, heq⟩
    rw [← hsup]
    exact isIntervalColorable_sup_singleton_of_isIsolated huv.ne.symm hiso (ih hG'_acyc hG'_card)

end Forests

end SimpleGraph
