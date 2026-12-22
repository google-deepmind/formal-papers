module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCases

/-!
# Check 3A Case Handler for the Chen--Yu Planar Circumference Proof

This module proves `chopping_check3A`, resolving Check 3A of the Chen--Yu (2002) chopping loop
when both boundary arcs `s.pTop` and `s.pBot` have at least $3$ vertices and `v` is a cut vertex
of `(G.induce s.B) - aT`.
-/

@[expose] public section

namespace ChenYuPlanar

open SimpleGraph Set Real
open PaperLib.Combinatorics.StructuralDecomposition (OuterBlockDecomp)

section Check3A

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma support_map_val_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih => exact congrArg (List.cons _) (ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma edges_map_val_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hp).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons _ q ih => exact congrArg (List.cons _) (ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma mem_edges_of_support_getElem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    s(p.support[i]'(by omega), p.support[i + 1]'hi) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons _ q ih =>
    cases i with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        Walk.edges_cons, List.mem_cons]
      left
      rw [← List.head_eq_getElem_zero (Walk.support_ne_nil q), Walk.head_support]
    | succ j =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih j (by simpa using hi))

private lemma mem_edges_iff_exists_getElem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {e : Sym2 V} :
    e ∈ p.edges ↔ ∃ (i : ℕ) (hi : i + 1 < p.support.length),
      e = s(p.support[i]'(by omega), p.support[i + 1]'hi) := by
  constructor
  · intro he
    induction p with
    | nil => simp at he
    | cons _ q ih =>
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨0, by simp [Walk.length_support], ?_⟩
        simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [← List.head_eq_getElem_zero (Walk.support_ne_nil q), Walk.head_support]
      · obtain ⟨i, hi, rfl⟩ := ih he'
        exact ⟨i + 1, by simpa using hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_edges_of_support_getElem p i hi

private lemma exists_interior_of_isPath_three_le {V : Type*} {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (h3 : 3 ≤ p.support.length) :
    ∃ t ∈ p.support, t ≠ a ∧ t ≠ b := by
  cases p with
  | nil => simp at h3
  | @cons _ t1 _ h1 q =>
    refine ⟨t1, List.mem_cons_of_mem _ q.start_mem_support, h1.ne.symm, fun hEq ↦ ?_⟩
    subst hEq
    cases q with
    | nil => simp at h3
    | cons _ q' =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      exact hnd.2.1 q'.end_mem_support

/-- **Check 3A**: when both boundary arcs `s.pTop` and `s.pBot` have at least $3$ vertices and `v`
is a cut vertex of `(G.induce s.B) - aT`, splits `s.B` into `V2, V3`, constructs all four Case-2
candidate paths (using `twoCutSplit_circuit`, `starBlock_circuit`, `lift_starBlock_avoiding`, and
`modContract_caseTwo_paths`), and concludes via `caseTwo_bound`. -/
theorem chopping_check3A {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (hpTop3 : 3 ≤ s.pTop.support.length) (hpBot3 : 3 ≤ s.pBot.support.length)
    (hcut : ((G.induce s.B).induce ({x : s.B | x.val ≠ s.aT} : Set s.B)).IsCutVertex
      ⟨⟨v, s.v_mem_B⟩, s.hav.symm⟩)
    (ih : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧
      (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 ≤ pathWeight w p := by
  classical
  let aT' : s.B := ⟨s.aT, s.aT_mem_B⟩
  let v' : s.B := ⟨v, s.v_mem_B⟩
  have hav' : aT' ≠ v' := fun hEq ↦ s.hav (congrArg Subtype.val hEq)
  have haT_cB : aT' ∈ s.cB := by
    have hm : s.aT ∈ s.cB.map Subtype.val :=
      (s.hCB_verts s.aT).mpr (Or.inl s.pTop.start_mem_support)
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hm
    have hy_eq : y = aT' := Subtype.ext hya
    exact hy_eq ▸ hy
  -- Rotate `s.cB` to `aT' :: P_B` and apply `deleteOuter_cutSplit`
  obtain ⟨P_B, kB, hrot_eq, hPB_len⟩ := exists_rotate_head s.hB_circ.outer.cycle haT_cB
  have hB_rot :
      IsCircuitGraph (G.induce s.B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) (aT' :: P_B) :=
    hrot_eq ▸ s.hB_circ.rotate kB
  have hcut' : ((G.induce s.B).induce ({x : s.B | x ≠ aT'} : Set s.B)).IsCutVertex
      ⟨v', hav'.symm⟩ := by
    let iso : (G.induce s.B).induce ({x : s.B | x.val ≠ s.aT} : Set s.B) ≃g
        (G.induce s.B).induce ({x : s.B | x ≠ aT'} : Set s.B) := {
      toFun := fun x ↦ ⟨x.val, fun hEq ↦ x.property (congrArg Subtype.val hEq)⟩
      invFun := fun x ↦ ⟨x.val, fun hEq ↦ x.property (Subtype.ext hEq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
    exact isCutVertex_of_iso iso hcut
  obtain ⟨k, hk0, hk1, L, R, hPk, hdisjLR, hpartLR, hL_ne, hR_ne, hno_LR, hPL, hPR, -, -⟩ :=
    deleteOuter_cutSplit hB_rot rfl hcut'
  -- Map `s.pTop` and `s.pBot` into `G.induce s.B`
  let pTopB : (G.induce s.B).Walk aT' v' :=
    s.pTop.induce s.B (fun z hz ↦ s.hCin_in z (s.hpTop_supp ▸ hz))
  let pBotB : (G.induce s.B).Walk aT' v' := s.pBot.induce s.B s.hpBot_sub
  have hpTopB_p : pTopB.IsPath := by
    rw [Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val ((support_map_val_induce _ _).symm ▸ s.hpTop.support_nodup)
  have hpBotB_p : pBotB.IsPath := by
    rw [Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val ((support_map_val_induce _ _).symm ▸ s.hpBot.support_nodup)
  have hpTopB_len : 3 ≤ pTopB.support.length := by
    have h : pTopB.support.map Subtype.val = s.pTop.support := support_map_val_induce _ _
    have hl := congrArg List.length h
    rw [List.length_map] at hl; omega
  have hpBotB_len : 3 ≤ pBotB.support.length := by
    have h : pBotB.support.map Subtype.val = s.pBot.support := support_map_val_induce _ _
    have hl := congrArg List.length h
    rw [List.length_map] at hl; omega
  have hpTopB_mem : ∀ x : s.B, x ∈ pTopB.support ↔ x.val ∈ s.pTop.support := fun x ↦ by
    have h : pTopB.support.map Subtype.val = s.pTop.support := support_map_val_induce _ _
    rw [← h, List.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ Subtype.ext hEq ▸ hy⟩
  have hpBotB_mem : ∀ x : s.B, x ∈ pBotB.support ↔ x.val ∈ s.pBot.support := fun x ↦ by
    have h : pBotB.support.map Subtype.val = s.pBot.support := support_map_val_induce _ _
    rw [← h, List.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ Subtype.ext hEq ▸ hy⟩
  have htop_side := walk_interior_mem_side hpartLR hno_LR hpTopB_p hpTopB_len
  have hbot_side := walk_interior_mem_side hpartLR hno_LR hpBotB_p hpBotB_len
  -- `P_B[0] ∈ L` and `P_B[last] ∈ R` both lie on `pTopB ∪ pBotB`, so `pTopB` and `pBotB`
  -- occupy opposite sides of `(L, R)`.
  have hmem_CB_or : ∀ x : s.B, x ∈ P_B → x ∈ pTopB.support ∨ x ∈ pBotB.support := fun x hx ↦ by
    have hxcB : x ∈ s.cB := by
      have : x ∈ aT' :: P_B := List.mem_cons_of_mem _ hx
      rw [← hrot_eq, List.mem_rotate] at this; exact this
    have hm : x.val ∈ s.cB.map Subtype.val := List.mem_map_of_mem hxcB
    rcases (s.hCB_verts x.val).mp hm with h1 | h2
    · exact Or.inl ((hpTopB_mem x).mpr h1)
    · exact Or.inr ((hpBotB_mem x).mpr h2)
  have hP0_L : P_B[0]'(by omega) ∈ L := hPL 0 (by omega) hk0
  have hPlast_R : P_B[P_B.length - 1]'(by omega) ∈ R := hPR (P_B.length - 1) (by omega) (by omega)
  -- Orient `(L2, R3)` in `Set s.B` so `L2` holds `pTopB` interior and `R3` holds `pBotB` interior
  have horient : ∃ L2 R3 : Set s.B,
      Disjoint L2 R3 ∧
      (∀ z : s.B, z ≠ aT' → z ≠ v' → z ∈ L2 ∨ z ∈ R3) ∧
      (∀ z ∈ L2, z ≠ aT' ∧ z ≠ v') ∧ (∀ z ∈ R3, z ≠ aT' ∧ z ≠ v') ∧
      (∀ x ∈ L2, ∀ y ∈ R3, ¬ (G.induce s.B).Adj x y) ∧
      (∀ z ∈ pTopB.support, z ≠ aT' → z ≠ v' → z ∈ L2) ∧
      (∀ z ∈ pBotB.support, z ≠ aT' → z ≠ v' → z ∈ R3) := by
    rcases htop_side with htopL | htopR
    · rcases hbot_side with hbotL | hbotR
      · exfalso
        have hne := hR_ne _ hPlast_R
        rcases hmem_CB_or (P_B[P_B.length - 1]'(by omega)) (List.getElem_mem (by omega)) with
          h1 | h2
        · exact Set.disjoint_left.mp hdisjLR (htopL _ h1 hne.1 hne.2) hPlast_R
        · exact Set.disjoint_left.mp hdisjLR (hbotL _ h2 hne.1 hne.2) hPlast_R
      · exact ⟨L, R, hdisjLR, hpartLR, hL_ne, hR_ne, hno_LR, htopL, hbotR⟩
    · rcases hbot_side with hbotL | hbotR
      · exact ⟨R, L, hdisjLR.symm, fun z ha hv ↦ (hpartLR z ha hv).symm, hR_ne, hL_ne,
          fun x hx y hy hxy ↦ hno_LR y hy x hx hxy.symm, htopR, hbotL⟩
      · exfalso
        have hne := hL_ne _ hP0_L
        rcases hmem_CB_or (P_B[0]'(by omega)) (List.getElem_mem (by omega)) with h1 | h2
        · exact Set.disjoint_left.mp hdisjLR hP0_L (htopR _ h1 hne.1 hne.2)
        · exact Set.disjoint_left.mp hdisjLR hP0_L (hbotR _ h2 hne.1 hne.2)
  obtain ⟨L2, R3, hdisj23, hpart23, hL2_ne, hR3_ne, hno23, htop2, hbot3⟩ := horient
  -- Lift `L2, R3` to subsets of `V` and define `V2 = L2V ∪ {aT, v}`, `V3 = R3V ∪ {aT, v}`
  let L2B : Set s.B := L2 ∪ {aT', v'}
  let R3B : Set s.B := R3 ∪ {aT', v'}
  let L2V : Set V := Subtype.val '' L2
  let R3V : Set V := Subtype.val '' R3
  let V2 : Set V := L2V ∪ {s.aT, v}
  let V3 : Set V := R3V ∪ {s.aT, v}
  have hL2_nonempty : L2.Nonempty := by
    obtain ⟨t, ht, ha, hv⟩ := exists_interior_of_isPath_three_le hpTopB_p hpTopB_len
    exact ⟨t, htop2 t ht ha hv⟩
  have hR3_nonempty : R3.Nonempty := by
    obtain ⟨t, ht, ha, hv⟩ := exists_interior_of_isPath_three_le hpBotB_p hpBotB_len
    exact ⟨t, hbot3 t ht ha hv⟩
  have hB_edges : ∀ e : Sym2 s.B, e ∈ cycleEdgeSet s.cB ↔ e ∈ pTopB.edges ∨ e ∈ pBotB.edges := by
    intro e
    have hmap_top : pTopB.edges.map (Sym2.map Subtype.val) = s.pTop.edges :=
      edges_map_val_induce s.pTop (fun z hz ↦ s.hCin_in z (s.hpTop_supp ▸ hz))
    have hmap_bot : pBotB.edges.map (Sym2.map Subtype.val) = s.pBot.edges :=
      edges_map_val_induce s.pBot s.hpBot_sub
    have hmem_top : e ∈ pTopB.edges ↔ Sym2.map Subtype.val e ∈ s.pTop.edges := by
      rw [← hmap_top, List.mem_map]
      exact ⟨fun h ↦ ⟨e, h, rfl⟩,
        fun ⟨e', h', hEq⟩ ↦ (Sym2.map.injective Subtype.val_injective hEq) ▸ h'⟩
    have hmem_bot : e ∈ pBotB.edges ↔ Sym2.map Subtype.val e ∈ s.pBot.edges := by
      rw [← hmap_bot, List.mem_map]
      exact ⟨fun h ↦ ⟨e, h, rfl⟩,
        fun ⟨e', h', hEq⟩ ↦ (Sym2.map.injective Subtype.val_injective hEq) ▸ h'⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [hmem_top, hmem_bot]
      change s(x, y) ∈ cycleEdgeSet s.cB ↔
        s(x.val, y.val) ∈ s.pTop.edges ∨ s(x.val, y.val) ∈ s.pBot.edges
      rw [← s.hCB_edges, cycleEdgeSet_map_val_iff]
  have hinter_B : ∀ x : s.B, x ∈ pTopB.support → x ∈ pBotB.support → x = aT' ∨ x = v' := by
    intro x h1 h2
    rcases s.hCB_inter x.val ((hpTopB_mem x).mp h1) ((hpBotB_mem x).mp h2) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  -- Build `twoCutSplit_circuit` for `L2B` (`V2`) and `R3B` (`V3`)
  have haL2B : aT' ∈ L2B := Or.inr (Or.inl rfl)
  have hvL2B : v' ∈ L2B := Or.inr (Or.inr rfl)
  have haR3B : aT' ∈ R3B := Or.inr (Or.inl rfl)
  have hvR3B : v' ∈ R3B := Or.inr (Or.inr rfl)
  obtain ⟨C2, γ2, hC2_circ, hC2_supp, hC2_edge⟩ := twoCutSplit_circuit s.hB_circ hav' haL2B hvL2B
    hpTopB_p hpBotB_p hinter_B hB_edges
    (fun x hx ↦ by
      by_cases hxa : x = aT'
      · exact Or.inr (Or.inl hxa)
      · by_cases hxv : x = v'
        · exact Or.inr (Or.inr hxv)
        · exact Or.inl (htop2 x hx hxa hxv))
    (fun x hx hx2 ↦ by
      by_contra hne; push Not at hne
      rcases hx2 with hL2 | (h1 | h2)
      · exact Set.disjoint_left.mp hdisj23 hL2 (hbot3 x hx hne.1 hne.2)
      · exact hne.1 h1
      · exact hne.2 h2)
    hpTopB_len
    (fun x hx hxa hxv y hxy ↦ by
      have hxL2 : x ∈ L2 := by
        rcases hx with h | (h | h)
        · exact h
        · exact (hxa h).elim
        · exact (hxv h).elim
      by_cases hya : y = aT'
      · exact Or.inr (Or.inl hya)
      · by_cases hyv : y = v'
        · exact Or.inr (Or.inr hyv)
        · exact Or.inl ((hpart23 y hya hyv).resolve_right (fun hyR ↦ hno23 x hxL2 y hyR hxy)))
  obtain ⟨C3, γ3, hC3_circ, hC3_supp, hC3_edge⟩ := twoCutSplit_circuit s.hB_circ hav' haR3B hvR3B
    hpBotB_p hpTopB_p (fun x h1 h2 ↦ hinter_B x h2 h1)
    (fun e ↦ (hB_edges e).trans or_comm)
    (fun x hx ↦ by
      by_cases hxa : x = aT'
      · exact Or.inr (Or.inl hxa)
      · by_cases hxv : x = v'
        · exact Or.inr (Or.inr hxv)
        · exact Or.inl (hbot3 x hx hxa hxv))
    (fun x hx hx3 ↦ by
      by_contra hne; push Not at hne
      rcases hx3 with hR3 | (h1 | h2)
      · exact Set.disjoint_left.mp hdisj23 (htop2 x hx hne.1 hne.2) hR3
      · exact hne.1 h1
      · exact hne.2 h2)
    hpBotB_len
    (fun x hx hxa hxv y hxy ↦ by
      have hxR3 : x ∈ R3 := by
        rcases hx with h | (h | h)
        · exact h
        · exact (hxa h).elim
        · exact (hxv h).elim
      by_cases hya : y = aT'
      · exact Or.inr (Or.inl hya)
      · by_cases hyv : y = v'
        · exact Or.inr (Or.inr hyv)
        · exact Or.inl ((hpart23 y hya hyv).resolve_left (fun hyL ↦ hno23 y hyL x hxR3 hxy.symm)))
  -- Strict cardinality bounds: `Nat.card L2B < Nat.card s.B < Nat.card V` and same for `R3B`
  have hL2B_lt : Nat.card L2B < Nat.card V := by
    obtain ⟨x3, hx3⟩ := hR3_nonempty
    have hx3_not : x3 ∉ L2B := by
      rintro (h1 | h2 | h3)
      · exact Set.disjoint_left.mp hdisj23 h1 hx3
      · exact (hR3_ne x3 hx3).1 h2
      · exact (hR3_ne x3 hx3).2 h3
    have hltB : Nat.card L2B < Nat.card s.B := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard
        (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ hx3_not (hEq.symm ▸ mem_univ x3)⟩)
        (Set.toFinite univ)
    exact hltB.trans s.card_B_lt
  have hR3B_lt : Nat.card R3B < Nat.card V := by
    obtain ⟨x2, hx2⟩ := hL2_nonempty
    have hx2_not : x2 ∉ R3B := by
      rintro (h1 | h2 | h3)
      · exact Set.disjoint_left.mp hdisj23 hx2 h1
      · exact (hL2_ne x2 hx2).1 h2
      · exact (hL2_ne x2 hx2).2 h3
    have hltB : Nat.card R3B < Nat.card s.B := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard
        (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ hx2_not (hEq.symm ▸ mem_univ x2)⟩)
        (Set.toFinite univ)
    exact hltB.trans s.card_B_lt
  -- Apply IH (A) on `L2B` (`V2`) and `R3B` (`V3`) and lift to `G`
  let W2 : ℝ := betaWeight w L2V
  let W3 : ℝ := betaWeight w R3V
  have hW2_0 : 0 ≤ W2 := betaWeight_nonneg fun x _ ↦ hw x
  have hW3_0 : 0 ≤ W3 := betaWeight_nonneg fun x _ ↦ hw x
  have hside_path : ∀ {S : Set s.B}
      {haS : aT' ∈ S ∪ ({aT', v'} : Set s.B)} {hvS : v' ∈ S ∪ ({aT', v'} : Set s.B)}
      (hS_ne : ∀ z ∈ S, z ≠ aT' ∧ z ≠ v')
      {CS : List (S ∪ ({aT', v'} : Set s.B) : Set s.B)}
      {γS : ∀ ⦃x y : (S ∪ ({aT', v'} : Set s.B) : Set s.B)⦄,
        (addEdge ((G.induce s.B).induce (S ∪ {aT', v'})) ⟨aT', haS⟩ ⟨v', hvS⟩).Adj x y →
          _root_.Path (ν x.val.val) (ν y.val.val)},
      IsCircuitGraph (addEdge ((G.induce s.B).induce (S ∪ {aT', v'})) ⟨aT', haS⟩ ⟨v', hvS⟩)
        (fun x ↦ ν x.val.val) γS CS →
      s((⟨aT', haS⟩ : (S ∪ ({aT', v'} : Set s.B) : Set s.B)), ⟨v', hvS⟩) ∈ cycleEdgeSet CS →
      Nat.card (S ∪ ({aT', v'} : Set s.B) : Set s.B) < Nat.card V →
      ∃ P : G.Walk s.aT v, P.IsPath ∧
        (∀ z ∈ P.support, z ∈ (Subtype.val '' S) ∪ {s.aT, v}) ∧
        (betaWeight w (Subtype.val '' S)) ^ logb 3 2 ≤ pathWeight w P := by
    intro S haS hvS hS_ne CS γS hCS_circ hCS_edge hSB_lt
    let SB : Set s.B := S ∪ {aT', v'}
    obtain ⟨qS, hqS_p, hqS_noE, hqS_wt⟩ := (ih _ hSB_lt hCS_circ.three_le_natCard).1
      rfl hCS_circ hCS_edge (fun x : SB ↦ w x.val.val) (fun x ↦ hw x.val.val)
    obtain ⟨pBS, hpBS_p, -, -, hpBS_in, -, hpBS_w⟩ := lift_addEdge_avoiding qS hqS_noE
    let PS : G.Walk s.aT v := pBS.map (Embedding.induce s.B).toHom
    have hPS_supp : PS.support = pBS.support.map Subtype.val :=
      Walk.support_map (Embedding.induce s.B).toHom pBS
    have hPS_wt : pathWeight w PS = pathWeight (w ∘ Subtype.val) pBS :=
      pathWeight_map (Embedding.induce s.B).toHom w pBS
    have hPS_p : PS.IsPath := by
      rw [Walk.isPath_def, hPS_supp]
      exact (hpBS_p hqS_p).support_nodup.map Subtype.val_injective
    have hPS_sub : ∀ z ∈ PS.support, z ∈ (Subtype.val '' S) ∪ {s.aT, v} := fun z hz ↦ by
      rw [hPS_supp, List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases hpBS_in t ht with h | (h | h)
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    have hbetaS : betaWeight (fun x : SB ↦ w x.val.val)
        (univ \ ({⟨aT', haS⟩, ⟨v', hvS⟩} : Set SB)) = betaWeight w (Subtype.val '' S) := by
      let f : SB → V := fun x ↦ x.val.val
      have hf : Function.Injective f := fun x y hEq ↦ Subtype.ext (Subtype.ext hEq)
      have himg : f '' (univ \ ({⟨aT', haS⟩, ⟨v', hvS⟩} : Set SB)) = Subtype.val '' S := by
        ext z
        simp only [f, mem_image, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x.val, ?_, rfl⟩
          rcases x.property with h | (h | h)
          · exact h
          · exact (hx (Or.inl (Subtype.ext h))).elim
          · exact (hx (Or.inr (Subtype.ext h))).elim
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨t, Or.inl ht⟩, ?_, rfl⟩
          rintro (h | h)
          · exact (hS_ne t ht).1 (congrArg Subtype.val h)
          · exact (hS_ne t ht).2 (congrArg Subtype.val h)
      rw [← himg, betaWeight_image w hf]
      exact betaWeight_congr fun _ _ ↦ rfl
    rw [hbetaS] at hqS_wt
    refine ⟨PS, hPS_p, hPS_sub, ?_⟩
    rw [hPS_wt, hpBS_w]
    exact hqS_wt
  obtain ⟨P_H2, hPH2_p, hPH2_sub, hPH2_wt⟩ := hside_path hL2_ne hC2_circ hC2_edge hL2B_lt
  obtain ⟨P_H3, hPH3_p, hPH3_sub, hPH3_wt⟩ := hside_path hR3_ne hC3_circ hC3_edge hR3B_lt
  -- Candidate 4 via `starBlock_circuit` on `V3` + `lift_starBlock_avoiding` + `P_H2`
  have haV3 : s.aT ∈ V3 := Or.inr (Or.inl rfl)
  have hvV3 : v ∈ V3 := Or.inr (Or.inr rfl)
  have hV3_sub_B : ∀ z ∈ V3, z ∈ s.B := fun z hz ↦ by
    rcases hz with ⟨t, -, rfl⟩ | (rfl | rfl)
    · exact t.property
    · exact s.aT_mem_B
    · exact s.v_mem_B
  have hV2_sub_B : ∀ z ∈ V2, z ∈ s.B := fun z hz ↦ by
    rcases hz with ⟨t, -, rfl⟩ | (rfl | rfl)
    · exact t.property
    · exact s.aT_mem_B
    · exact s.v_mem_B
  have hV2_inter_V3 : ∀ z, z ∈ V2 → z ∈ V3 → z = s.aT ∨ z = v := fun z h2 h3 ↦ by
    rcases h2 with ⟨t2, ht2, rfl⟩ | h2'
    · rcases h3 with ⟨t3, ht3, hEq⟩ | h3'
      · have hteq : t3 = t2 := Subtype.ext hEq
        exact (Set.disjoint_left.mp hdisj23 ht2 (hteq ▸ ht3)).elim
      · exact h3'
    · exact h2'
  have hPc4 : ∃ P4 : G.Walk u v, P4.IsPath ∧ s(u, v) ∉ P4.edges ∧
      W2 ^ logb 3 2 + w s.aT + W3 ^ logb 3 2 ≤ pathWeight w P4 := by
    let iso3 : addEdge ((G.induce s.B).induce R3B) ⟨aT', haR3B⟩ ⟨v', hvR3B⟩ ≃g
        addEdge (G.induce V3) ⟨s.aT, haV3⟩ ⟨v, hvV3⟩ := {
      toFun := fun x ↦ ⟨x.val.val, by
        rcases x.property with h | (h | h)
        · exact Or.inl ⟨x.val, h, rfl⟩
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))⟩
      invFun := fun y ↦ ⟨⟨y.val, hV3_sub_B y.val y.property⟩, by
        rcases y.property with ⟨t, ht, hEq⟩ | (h | h)
        · have hteq : t = ⟨y.val, hV3_sub_B y.val y.property⟩ := Subtype.ext hEq
          exact Or.inl (hteq ▸ ht)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        simp only [addEdge_adj, SimpleGraph.induce_adj, Sym2.eq_iff, ne_eq, Subtype.ext_iff]
        rfl }
    have hH3_circ := hC3_circ.of_iso iso3
    let H3 : SimpleGraph V3 := addEdge (G.induce V3) ⟨s.aT, haV3⟩ ⟨v, hvV3⟩
    let pBotV3 : H3.Walk ⟨s.aT, haV3⟩ ⟨v, hvV3⟩ :=
      (s.pBot.induce V3 fun z hz ↦ by
        by_cases hza : z = s.aT
        · exact hza ▸ haV3
        · by_cases hzv : z = v
          · exact hzv ▸ hvV3
          · have hzB := s.hpBot_sub z hz
            have hmem : (⟨z, hzB⟩ : s.B) ∈ R3 :=
              hbot3 ⟨z, hzB⟩ ((hpBotB_mem ⟨z, hzB⟩).mpr hz)
                (fun h ↦ hza (congrArg Subtype.val h))
                (fun h ↦ hzv (congrArg Subtype.val h))
            exact Or.inl ⟨⟨z, hzB⟩, hmem, rfl⟩).map ⟨id, fun h ↦ Or.inl h⟩
    have hpBotV3_supp : pBotV3.support.map Subtype.val = s.pBot.support := by
      simp only [pBotV3, Walk.support_map, List.map_map]
      exact support_map_val_induce s.pBot _
    have hpBotV3_p : pBotV3.IsPath := by
      rw [Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val (hpBotV3_supp.symm ▸ s.hpBot.support_nodup)
    have hpBotV3_len : 3 ≤ pBotV3.support.length := by
      have h := congrArg List.length hpBotV3_supp
      rw [List.length_map] at h; omega
    have hC3_map_supp : (C3.map iso3).map Subtype.val = pBotV3.support.map Subtype.val := by
      rw [hpBotV3_supp]
      have h1 : (C3.map iso3).map Subtype.val = (C3.map Subtype.val).map Subtype.val := by
        rw [List.map_map, List.map_map]; rfl
      rw [h1, hC3_supp, support_map_val_induce]
    have hC3_eq_supp : C3.map iso3 = pBotV3.support :=
      List.map_injective_iff.mpr Subtype.val_injective hC3_map_supp
    have hC3_edges : ∀ e : Sym2 V3, e ∈ cycleEdgeSet (C3.map iso3) ↔
        e ∈ pBotV3.edges ∨ e = s((⟨s.aT, haV3⟩ : V3), ⟨v, hvV3⟩) := by
      intro e
      rw [hC3_eq_supp]
      have hlen3 : 3 ≤ pBotV3.support.length := hpBotV3_len
      have hne_s : pBotV3.support ≠ [] := Walk.support_ne_nil _
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hil : i + 1 < pBotV3.support.length
        · left
          have hnext :
              pBotV3.support[(i + 1) % pBotV3.support.length]'(Nat.mod_lt _ (by omega)) =
                pBotV3.support[i + 1]'hil := list_getElem_eq _ _ (Nat.mod_eq_of_lt hil)
          rw [hnext]
          exact mem_edges_of_support_getElem pBotV3 i hil
        · right
          have hieq : i = pBotV3.support.length - 1 := by omega
          have hmod : (i + 1) % pBotV3.support.length = 0 := by
            rw [hieq, Nat.sub_add_cancel (by omega), Nat.mod_self]
          have h1 : pBotV3.support[i]'hi = ⟨v, hvV3⟩ :=
            (list_getElem_eq _ _ hieq).trans
              ((List.getLast_eq_getElem hne_s).symm.trans (Walk.getLast_support pBotV3))
          have h2 : pBotV3.support[(i + 1) % pBotV3.support.length]'(Nat.mod_lt _ (by omega)) =
              ⟨s.aT, haV3⟩ :=
            (list_getElem_eq _ _ hmod).trans
              ((List.head_eq_getElem_zero hne_s).symm.trans (Walk.head_support pBotV3))
          rw [h1, h2, Sym2.eq_swap]
      · rintro (he | rfl)
        · obtain ⟨i, hi, hEq⟩ := mem_edges_iff_exists_getElem_support.mp he
          refine ⟨i, by omega, ?_⟩
          have hnext :
              pBotV3.support[(i + 1) % pBotV3.support.length]'(Nat.mod_lt _ (by omega)) =
                pBotV3.support[i + 1]'hi := list_getElem_eq _ _ (Nat.mod_eq_of_lt hi)
          rw [hnext, hEq]
        · refine ⟨pBotV3.support.length - 1, by omega, ?_⟩
          have hmod : (pBotV3.support.length - 1 + 1) % pBotV3.support.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have h1 : pBotV3.support[pBotV3.support.length - 1]'(by omega) = ⟨v, hvV3⟩ :=
            (List.getLast_eq_getElem hne_s).symm.trans (Walk.getLast_support pBotV3)
          have h2 : pBotV3.support[(pBotV3.support.length - 1 + 1) % pBotV3.support.length]'
              (Nat.mod_lt _ (by omega)) = ⟨s.aT, haV3⟩ :=
            (list_getElem_eq _ _ hmod).trans
              ((List.head_eq_getElem_zero hne_s).symm.trans (Walk.head_support pBotV3))
          rw [h1, h2, Sym2.eq_swap]
    obtain ⟨νs, γs, Cs, hCs_circ, hCs_edge⟩ := starBlock_circuit hG (B := s.B) haV3 hvV3 s.hav
      (fun x hx hxa hxv hxC ↦ by
        rw [s.hC_eq, List.mem_append] at hxC
        rcases hxC with h1 | h2
        · exact s.hCout_out x h1 (hV3_sub_B x hx)
        · have hxB := s.hCin_in x h2
          have hxTop : (⟨x, hxB⟩ : s.B) ∈ pTopB.support :=
            (hpTopB_mem ⟨x, hxB⟩).mpr (s.hpTop_supp.symm ▸ h2)
          have hxL2 : (⟨x, hxB⟩ : s.B) ∈ L2 :=
            htop2 ⟨x, hxB⟩ hxTop (fun h ↦ hxa (congrArg Subtype.val h))
              (fun h ↦ hxv (congrArg Subtype.val h))
          rcases hx with ⟨t, ht, hEq⟩ | (h | h)
          · have hteq : t = ⟨x, hxB⟩ := Subtype.ext hEq
            exact Set.disjoint_left.mp hdisj23 hxL2 (hteq ▸ ht)
          · exact hxa h
          · exact hxv h)
      (fun x hx hxa hxv y hyB hxy ↦ by
        rcases hx with ⟨t, ht, rfl⟩ | (h | h)
        · by_cases hya : y = s.aT
          · exact hya ▸ haV3
          · by_cases hyv : y = v
            · exact hyv ▸ hvV3
            · have hy_ne_a : (⟨y, hyB⟩ : s.B) ≠ aT' := fun h ↦ hya (congrArg Subtype.val h)
              have hy_ne_v : (⟨y, hyB⟩ : s.B) ≠ v' := fun h ↦ hyv (congrArg Subtype.val h)
              have hyR3 : (⟨y, hyB⟩ : s.B) ∈ R3 :=
                (hpart23 ⟨y, hyB⟩ hy_ne_a hy_ne_v).resolve_left
                  (fun hyL ↦ hno23 ⟨y, hyB⟩ hyL t ht hxy.symm)
              exact Or.inl ⟨⟨y, hyB⟩, hyR3, rfl⟩
        · exact (hxa h).elim
        · exact (hxv h).elim)
      hH3_circ hpBotV3_p hpBotV3_len hC3_edges
      (fun x ⟨y, hyB, hxy⟩ ↦ by
        have hx_pBot : x.val ∈ s.pBot.support :=
          s.adj_out_mem_pBot hG y hyB x.val (hV3_sub_B x.val x.property) hxy.symm
        rw [← hpBotV3_supp, List.mem_map] at hx_pBot
        obtain ⟨t, ht, hEq⟩ := hx_pBot
        have hteq : t = x := Subtype.ext hEq
        exact hteq ▸ ht)
    let Va : Set (Option V3) := {x : Option V3 | x ≠ some ⟨v, hvV3⟩}
    let apex : Va := ⟨none, fun h ↦ by cases h⟩
    let aStar : Va :=
      ⟨some ⟨s.aT, haV3⟩, fun hEq ↦ s.hav (congrArg Subtype.val (Option.some.inj hEq))⟩
    have hVa_lt : Nat.card Va < Nat.card V := by
      have hcard_Va : Nat.card Va = Nat.card V3 := by
        let e : Va ≃ V3 := {
          toFun := fun x ↦ match x.val with
            | none => ⟨v, hvV3⟩
            | some y => y
          invFun := fun y ↦ if h : y = ⟨v, hvV3⟩ then apex
            else ⟨some y, fun hEq ↦ h (Option.some.inj hEq)⟩
          left_inv := fun x ↦ by
            rcases x with ⟨ox, hox⟩
            cases ox with
            | none => simp [apex]
            | some y =>
              have hyv : y ≠ ⟨v, hvV3⟩ := fun hEq ↦ hox (congrArg some hEq)
              simp [hyv]
          right_inv := fun y ↦ by
            by_cases h : y = ⟨v, hvV3⟩
            · simp [h, apex]
            · simp [h] }
        exact Nat.card_congr e
      have hV3_eq_R3B : Nat.card V3 = Nat.card R3B := Nat.card_congr iso3.toEquiv.symm
      omega
    let wStar : Va → ℝ := fun x ↦ match x.val with
      | none => 0
      | some y => w y.val
    have hwStar : ∀ x, 0 ≤ wStar x := fun x ↦ by
      cases hx : x.val with
      | none => simp [wStar, hx]
      | some y => simp only [wStar, hx]; exact hw y.val
    obtain ⟨Q_star, hQs_p, hQs_noE, hQs_wt⟩ :=
      (ih _ hVa_lt hCs_circ.three_le_natCard).1 rfl hCs_circ hCs_edge wStar hwStar
    have hbeta_star : betaWeight wStar (univ \ ({apex, aStar} : Set Va)) = W3 := by
      let f : ({x : V | x ∈ R3V} : Set V) → Va := fun x ↦
        ⟨some ⟨x.val, Or.inl x.property⟩, fun hEq ↦ by
          obtain ⟨t, ht, htEq⟩ := x.property
          have htv : t = v' :=
            Subtype.ext (htEq.trans (congrArg Subtype.val (Option.some.inj hEq)))
          exact (hR3_ne t ht).2 htv⟩
      have hf : Function.Injective f := fun a b hEq ↦ by
        dsimp only [f] at hEq
        exact Subtype.ext (congrArg (Subtype.val : V3 → V)
          (Option.some.inj (congrArg (Subtype.val : Va → Option V3) hEq)))
      have himg : f '' univ = univ \ ({apex, aStar} : Set Va) := by
        ext z
        simp only [f, mem_image, mem_univ, true_and, mem_sdiff, mem_insert_iff, mem_singleton_iff,
          not_or]
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨t, ht, htEq⟩ := x.property
          refine ⟨fun hEq ↦ (nomatch congrArg Subtype.val hEq), fun hEq ↦ ?_⟩
          have hta : t = aT' := Subtype.ext
            (htEq.trans (congrArg Subtype.val (Option.some.inj (congrArg Subtype.val hEq))))
          exact (hR3_ne t ht).1 hta
        · rintro ⟨hzap, hzaS⟩
          cases hz : z.val with
          | none => exact (hzap (Subtype.ext hz)).elim
          | some y =>
            have hyR3 : y.val ∈ R3V := by
              rcases y.property with h | (h | h)
              · exact h
              · exact (hzaS (Subtype.ext (by rw [hz]; exact congrArg some (Subtype.ext h)))).elim
              · exact (z.property (by rw [hz]; exact congrArg some (Subtype.ext h))).elim
            exact ⟨⟨y.val, hyR3⟩, Subtype.ext (by rw [hz])⟩
      have hsub_eq : Subtype.val '' (univ : Set ({x : V | x ∈ R3V} : Set V)) = R3V := by
        ext x; simp
      calc betaWeight wStar (univ \ ({apex, aStar} : Set Va))
          = betaWeight wStar (f '' univ) := by rw [himg]
        _ = betaWeight (wStar ∘ f) univ := betaWeight_image wStar hf univ
        _ = betaWeight (w ∘ Subtype.val) univ := betaWeight_congr fun _ _ ↦ rfl
        _ = betaWeight w (Subtype.val '' (univ : Set ({x : V | x ∈ R3V} : Set V))) :=
            (betaWeight_image w Subtype.val_injective univ).symm
        _ = W3 := by rw [hsub_eq]
    rw [hbeta_star] at hQs_wt
    obtain ⟨r, xExt, P_R, hr_V3, hr_at, hr_v, hxExt_B, hr_xExt, hPR_p, hPR_sub, hPR_w⟩ :=
      lift_starBlock_avoiding haV3 hvV3 s.hav Q_star hQs_p hQs_noE
    obtain ⟨qExt0, hqExt0⟩ := s.hB_out_reach xExt hxExt_B
    let qExt : G.Walk u xExt := qExt0.toPath.val
    have hqExt_B : ∀ z ∈ qExt.support, z ∉ s.B := fun z hz ↦
      hqExt0 z (Walk.support_toPath_subset_support qExt0 hz)
    let P_u_r : G.Walk u r := qExt.concat hr_xExt.symm
    have hPur_p : P_u_r.IsPath :=
      isPath_concat_of_notMem qExt0.toPath.property hr_xExt.symm
        (fun hm ↦ hqExt_B r hm (hV3_sub_B r hr_V3))
    have hPur_out : ∀ z ∈ P_u_r.support, z ≠ r → z ∉ s.B := fun z hz hzr ↦ by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hqExt_B z (hz.resolve_right hzr)
    let P_u_at : G.Walk u s.aT := P_u_r.append P_R
    have hPuat_p : P_u_at.IsPath :=
      isPath_append_of_inter_eq_singleton hPur_p hPR_p fun z hz1 hz2 ↦ by
        by_contra hzr
        exact hPur_out z hz1 hzr (hV3_sub_B z (hPR_sub z hz2).1)
    let P4 : G.Walk u v := P_u_at.append P_H2
    have hP4_p : P4.IsPath :=
      isPath_append_of_inter_eq_singleton hPuat_p hPH2_p fun z hz1 hz2 ↦ by
        rw [Walk.mem_support_append_iff] at hz1
        rcases hz1 with h1 | h2
        · by_cases hzr : z = r
          · subst hzr
            rcases hV2_inter_V3 z (hPH2_sub z hz2) hr_V3 with h | h
            · exact h
            · exact (hr_v h).elim
          · exact (hPur_out z h1 hzr (hV2_sub_B z (hPH2_sub z hz2))).elim
        · rcases hV2_inter_V3 z (hPH2_sub z hz2) (hPR_sub z h2).1 with h | h
          · exact h
          · exact ((hPR_sub z h2).2 h).elim
    have hPur_nn : ¬ P_u_r.Nil :=
      not_nil_of_ne P_u_r (fun hEq ↦ s.u_notMem_B (hEq ▸ hV3_sub_B r hr_V3))
    have hPR_nn : ¬ P_R.Nil := not_nil_of_ne P_R hr_at
    have hPuat_nn : ¬ P_u_at.Nil := not_nil_of_ne P_u_at
      (fun hEq ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) hEq) s.aT_mem_B))
    have hPH2_nn : ¬ P_H2.Nil := not_nil_of_ne P_H2 s.hav
    have hP4_len : 2 ≤ P4.length := two_le_length_append_of_not_nil hPuat_nn hPH2_nn
    have hP4_wt :
        pathWeight w P4 = pathWeight w P_u_r + (w r + pathWeight w P_R) + w s.aT +
          pathWeight w P_H2 := by
      rw [pathWeight_append w P_u_at P_H2 hPuat_nn hPH2_nn,
        pathWeight_append w P_u_r P_R hPur_nn hPR_nn]
      ring
    have hPR_eq : w r + pathWeight w P_R = pathWeight wStar Q_star :=
      hPR_w w wStar fun x y hx ↦ by simp [wStar, hx]
    have hPur_0 : 0 ≤ pathWeight w P_u_r := pathWeight_nonneg hw P_u_r
    refine ⟨P4, hP4_p, notMem_edges_of_isPath_two_le hP4_p hP4_len, ?_⟩
    rw [hP4_wt, hPR_eq]
    linarith
  obtain ⟨P4, hP4_p, hP4_noE, hP4_wt⟩ := hPc4
  -- Obtain Case-2 leg parameters `(p0, q0, P_p0, P_c1)` and build Candidates 2 and 3
  have h4B' : 4 ≤ Nat.card s.B := by
    obtain ⟨x2, hx2⟩ := hL2_nonempty
    obtain ⟨x3, hx3⟩ := hR3_nonempty
    have hx2_ne := hL2_ne x2 hx2
    have hx3_ne := hR3_ne x3 hx3
    have hx23 : x2 ≠ x3 := fun hEq ↦ Set.disjoint_left.mp hdisj23 hx2 (hEq ▸ hx3)
    have hcard4 : ({aT', v', x2, x3} : Set s.B).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hav', hx2_ne.1.symm, hx3_ne.1.symm]),
        Set.ncard_insert_of_notMem (by simp [hx2_ne.2.symm, hx3_ne.2.symm]),
        Set.ncard_pair hx23]
    rw [← Set.ncard_univ, ← hcard4]
    exact Set.ncard_le_ncard (subset_univ _) (Set.toFinite univ)
  obtain ⟨p0, q0, P_p0, P_c1, hp0_0, hq0_0, hPp0_p, hPp0_out, hPp0_wt, hleg,
    hPc1_p, hPc1_noE, hPc1_wt⟩ := modContract_caseTwo_paths hG s h4B' ih w hw
  have hPp0_nn : ¬ P_p0.Nil := not_nil_of_ne P_p0
    (fun hEq ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) hEq) s.aT_mem_B))
  have hPH2_nn : ¬ P_H2.Nil := not_nil_of_ne P_H2 s.hav
  have hPH3_nn : ¬ P_H3.Nil := not_nil_of_ne P_H3 s.hav
  -- Candidate 2: `P_p0.append P_H3` (`≥ p0 + wa + W3^α`)
  let P2 : G.Walk u v := P_p0.append P_H3
  have hP2_p : P2.IsPath :=
    isPath_append_of_inter_eq_singleton hPp0_p hPH3_p fun z hz1 hz2 ↦ by
      by_contra hza; exact hPp0_out z hz1 hza (hV3_sub_B z (hPH3_sub z hz2))
  have hP2_len : 2 ≤ P2.length := two_le_length_append_of_not_nil hPp0_nn hPH3_nn
  have hP2_wt : p0 + w s.aT + W3 ^ logb 3 2 ≤ pathWeight w P2 := by
    rw [pathWeight_append w P_p0 P_H3 hPp0_nn hPH3_nn, hPp0_wt]; linarith
  -- Candidate 3: `P_p0.append P_H2` (`≥ p0 + wa + W2^α`)
  let P3 : G.Walk u v := P_p0.append P_H2
  have hP3_p : P3.IsPath :=
    isPath_append_of_inter_eq_singleton hPp0_p hPH2_p fun z hz1 hz2 ↦ by
      by_contra hza; exact hPp0_out z hz1 hza (hV2_sub_B z (hPH2_sub z hz2))
  have hP3_len : 2 ≤ P3.length := two_le_length_append_of_not_nil hPp0_nn hPH2_nn
  have hP3_wt : p0 + w s.aT + W2 ^ logb 3 2 ≤ pathWeight w P3 := by
    rw [pathWeight_append w P_p0 P_H2 hPp0_nn hPH2_nn, hPp0_wt]; linarith
  -- Weight partition: `betaWeight w (s.B \ {aT, v}) = W2 + W3` and `W = W1 + wa^β + W2 + W3`
  have hB_int_eq : betaWeight w (s.B \ {s.aT, v}) = W2 + W3 := by
    have hunion : s.B \ ({s.aT, v} : Set V) = L2V ∪ R3V := by
      ext z
      simp only [L2V, R3V, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_union, mem_image]
      constructor
      · rintro ⟨hzB, hzn⟩
        have hza : (⟨z, hzB⟩ : s.B) ≠ aT' := fun h ↦ hzn (Or.inl (congrArg Subtype.val h))
        have hzv : (⟨z, hzB⟩ : s.B) ≠ v' := fun h ↦ hzn (Or.inr (congrArg Subtype.val h))
        rcases hpart23 ⟨z, hzB⟩ hza hzv with h | h
        · exact Or.inl ⟨⟨z, hzB⟩, h, rfl⟩
        · exact Or.inr ⟨⟨z, hzB⟩, h, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · refine ⟨t.property, ?_⟩
          rintro (h | h)
          · exact (hL2_ne t ht).1 (Subtype.ext h)
          · exact (hL2_ne t ht).2 (Subtype.ext h)
        · refine ⟨t.property, ?_⟩
          rintro (h | h)
          · exact (hR3_ne t ht).1 (Subtype.ext h)
          · exact (hR3_ne t ht).2 (Subtype.ext h)
    have hdisjV : Disjoint L2V R3V := by
      rw [Set.disjoint_left]
      rintro z ⟨t2, ht2, rfl⟩ ⟨t3, ht3, hEq⟩
      have hteq : t3 = t2 := Subtype.ext hEq
      exact Set.disjoint_left.mp hdisj23 ht2 (hteq ▸ ht3)
    rw [hunion, betaWeight_union w hdisjV]
  have hW_eq : betaWeight w (univ \ ({u, v} : Set V)) =
      betaWeight w (s.Bᶜ \ {u}) + (w s.aT) ^ logb 2 3 + W2 + W3 := by
    have hunion : univ \ ({u, v} : Set V) = (s.Bᶜ \ {u}) ∪ (insert s.aT (s.B \ {s.aT, v})) := by
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, mem_union,
        mem_compl_iff]
      by_cases hzB : z ∈ s.B
      · by_cases hzv : z = v
        · subst hzv; simp [s.v_mem_B, s.hav.symm]
        · by_cases hza : z = s.aT
          · subst hza
            have hau : s.aT ≠ u :=
              fun h ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) h.symm) s.aT_mem_B)
            simp [hzB, hau, hzv]
          · have hzu : z ≠ u := fun h ↦ s.u_notMem_B (h ▸ hzB)
            simp [hzB, hzu, hza, hzv]
      · have hzv : z ≠ v := fun h ↦ hzB (h ▸ s.v_mem_B)
        have hza : z ≠ s.aT := fun h ↦ hzB (h ▸ s.aT_mem_B)
        simp [hzB, hzv, hza]
    have hdisj : Disjoint (s.Bᶜ \ {u}) (insert s.aT (s.B \ {s.aT, v})) := by
      rw [Set.disjoint_left]
      rintro z ⟨hzB, -⟩ (rfl | ⟨hzB', -⟩)
      · exact hzB s.aT_mem_B
      · exact hzB hzB'
    rw [hunion, betaWeight_union w hdisj, betaWeight_insert w (by simp), hB_int_eq]
    ring
  rw [hB_int_eq] at hPc1_wt
  have hbound :=
    caseTwo_bound (betaWeight_nonneg fun x _ ↦ hw x) hW2_0 hW3_0 (hw s.aT) hp0_0 hq0_0 hleg
  rw [hW_eq]
  have hM : max (max (q0 + (2 : ℝ) ^ (-logb 3 2) * ((w s.aT) ^ logb 2 3 + W2 + W3) ^ logb 3 2)
      (p0 + w s.aT + W3 ^ logb 3 2))
      (max (p0 + w s.aT + W2 ^ logb 3 2) (W2 ^ logb 3 2 + w s.aT + W3 ^ logb 3 2)) ≤
      max (max (pathWeight w P_c1) (pathWeight w P2))
        (max (pathWeight w P3) (pathWeight w P4)) := by
    have hPc1' : q0 + (2 : ℝ) ^ (-logb 3 2) * ((w s.aT) ^ logb 2 3 + W2 + W3) ^ logb 3 2 ≤
        pathWeight w P_c1 := by simpa [add_assoc] using hPc1_wt
    exact max_le_max (max_le_max hPc1' hP2_wt) (max_le_max hP3_wt hP4_wt)
  have htot := hbound.trans hM
  rcases le_total (max (pathWeight w P_c1) (pathWeight w P2))
      (max (pathWeight w P3) (pathWeight w P4)) with h12 | h34
  · rw [max_eq_right h12] at htot
    rcases le_total (pathWeight w P3) (pathWeight w P4) with h3 | h4
    · rw [max_eq_right h3] at htot; exact ⟨P4, hP4_p, hP4_noE, htot⟩
    · rw [max_eq_left h4] at htot
      exact ⟨P3, hP3_p, notMem_edges_of_isPath_two_le hP3_p hP3_len, htot⟩
  · rw [max_eq_left h34] at htot
    rcases le_total (pathWeight w P_c1) (pathWeight w P2) with h1 | h2
    · rw [max_eq_right h1] at htot
      exact ⟨P2, hP2_p, notMem_edges_of_isPath_two_le hP2_p hP2_len, htot⟩
    · rw [max_eq_left h2] at htot; exact ⟨P_c1, hPc1_p, hPc1_noE, htot⟩

end Check3A


end ChenYuPlanar
