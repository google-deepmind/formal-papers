module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.Sorting

import PaperLib.RingTheory.SortableIdeal.ShellingOrder
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Brugesser–Mani Shelling Chordality and Herzog–Zhu Sortable Graph Equivalence

From the Brugesser–Mani lower-hull shelling
`Finsupp.IsSortableExpFinset.exists_shelling_maximal_cliques`
established in `PaperLib.RingTheory.SortableIdeal.ShellingOrder`, rules out `3`-gap obstructions
and proves Herzog and Zhu's edge-count and sumset characterizations of chordality for
`Finsupp.sortedExpGraph B` (`Finsupp.IsSortableExpFinset.card_edgeFinset_eq_iff_isChordal`,
`Finsupp.IsSortableExpFinset.card_add_eq_iff_isChordal`).

## Main declarations

- `Finsupp.IsSortableExpFinset.card_edgeFinset_eq_iff_isChordal`
- `Finsupp.IsSortableExpFinset.card_add_eq_iff_isChordal`

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finsupp

/-! ### 1. Zero `3`-gap shelling, chordality, and Herzog–Zhu characterizations -/

section HerzogZhu
variable {n d : ℕ}

private lemma shelling_no_three_gap {V : Type*} [DecidableEq V] {t ω : ℕ} (ht : 0 < t)
    (F : Fin t → Finset V) (hF_inj : Function.Injective F) (hF_card : ∀ j : Fin t, (F j).card = ω)
    (hF_pos : ∀ j : Fin t, 0 < j.val → ∃ v ∈ F j, ∃ k < j, F k ∩ F j = (F j).erase v)
    (hF_shell : ∀ i j : Fin t, i < j → ∃ v ∈ F j, ∃ k < j,
      F k ∩ F j = (F j).erase v ∧ F i ∩ F j ⊆ F k ∩ F j)
    (hc2 : (Finset.univ.filter fun j : Fin t ↦
      ((F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v).card = 2).card = 0) :
    ∀ j : Fin t, 0 < j.val →
      ((F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v).card = 1 := by
  classical
  let Res : Fin t → Finset V := fun j ↦ (F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v
  let r : Fin t → ℕ := fun j ↦ (Res j).card
  have hr0 : r ⟨0, ht⟩ = 0 := by
    have : Res ⟨0, ht⟩ = ∅ := by
      ext v; simp only [Res, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro _ k hk; exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)
    simp [r, this]
  have hr_pos {j : Fin t} (hj : 0 < j.val) : 1 ≤ r j := by
    obtain ⟨v, hvFj, k, hkj, hinter⟩ := hF_pos j hj
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvFj, k, hkj, hinter⟩⟩
  by_contra! hex_not; obtain ⟨j_bad, hj_bad_pos, hj_bad_ne⟩ := hex_not
  change r j_bad ≠ 1 at hj_bad_ne
  let Sbad := Finset.univ.filter fun j : Fin t ↦ 2 ≤ r j
  have hSbad_ne : Sbad.Nonempty := ⟨j_bad, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by have := hr_pos hj_bad_pos; omega⟩⟩
  let j₀ := Sbad.min' hSbad_ne
  have hj₀_ge2 : 2 ≤ r j₀ := (Finset.mem_filter.mp (Finset.min'_mem Sbad hSbad_ne)).2
  have hj₀_ne2 : r j₀ ≠ 2 := fun h2 ↦ by
    have hmem : j₀ ∈ Finset.univ.filter fun j : Fin t ↦ r j = 2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h2⟩
    change (Finset.univ.filter fun j : Fin t ↦ r j = 2).card = 0 at hc2
    rw [Finset.card_eq_zero.mp hc2] at hmem; exact Finset.notMem_empty j₀ hmem
  have hj₀_ge3 : 3 ≤ r j₀ := by omega
  have hj₀_pos : 1 ≤ j₀.val := by
    by_contra! h0
    have : j₀ = ⟨0, ht⟩ := Fin.ext (by simp; omega)
    rw [this, hr0] at hj₀_ge3; omega
  have hlt_one {k : Fin t} (hk_pos : 0 < k.val) (hkj₀ : k < j₀) : r k = 1 := by
    have hnot : k ∉ Sbad := fun hkS ↦ not_le_of_gt hkj₀ (Finset.min'_le Sbad k hkS)
    have : r k < 2 := by by_contra! hge; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩)
    have := hr_pos hk_pos; omega
  have hcl_ind : ∀ m : ℕ, 1 ≤ m → m ≤ j₀.val → ∀ C : Finset V,
      (∀ x ∈ C, ∃ i : Fin t, i.val < m ∧ x ∈ F i) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i : Fin t, i.val < m ∧ x ∈ F i ∧ y ∈ F i) →
      ∃ i : Fin t, i.val < m ∧ C ⊆ F i := by
    intro m hm1; induction m with
    | zero => omega
    | succ m' ihm =>
      intro hm'_le C hC_v hC_e
      rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · refine ⟨⟨0, ht⟩, by simp, fun x hx ↦ ?_⟩
        obtain ⟨i, hi_lt, hxi⟩ := hC_v x hx
        exact (Fin.ext (by simp; omega) : i = ⟨0, ht⟩) ▸ hxi
      · let km : Fin t := ⟨m', lt_of_lt_of_le (Nat.lt_succ_self m') (hm'_le.trans j₀.isLt.le)⟩
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
          (hlt_one (k := km) hm'_pos (Fin.lt_def.mpr hm'_le))
        obtain ⟨hw_Fkm, p, hp_km, hinter_p⟩ := Finset.mem_filter.mp
          (by rw [hw_eq]; exact Finset.mem_singleton_self w : w ∈ Res km)
        have hw_not_lt {i : Fin t} (hi_lt : i.val < m') : w ∉ F i := fun hwi ↦ by
          obtain ⟨v, hvFkm, k, hkj, hinter_k, hsub⟩ := hF_shell i km (Fin.lt_def.mpr hi_lt)
          have hv_mem : v ∈ Res km := Finset.mem_filter.mpr ⟨hvFkm, k, hkj, hinter_k⟩
          rw [hw_eq, Finset.mem_singleton] at hv_mem; subst hv_mem
          have hvin := hsub (Finset.mem_inter.mpr ⟨hwi, hw_Fkm⟩)
          rw [hinter_k, Finset.mem_erase] at hvin; exact hvin.1 rfl
        by_cases hwC : w ∈ C
        · refine ⟨km, Nat.lt_succ_self m', fun x hx ↦ ?_⟩
          by_cases hxw : x = w; · exact hxw ▸ hw_Fkm
          · obtain ⟨i, hi_lt, hxi, hwi⟩ := hC_e x hx w hwC hxw
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt) with hi_m' | hi_eq
            · exact absurd hwi (hw_not_lt hi_m')
            · exact (Fin.ext hi_eq : i = km) ▸ hxi
        · obtain ⟨i, hi_lt, hCi⟩ := ihm hm'_pos (by omega) C
            (fun x hx ↦ by
              obtain ⟨i, hi_lt, hxi⟩ := hC_v x hx
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt) with hi_m' | hi_eq
              · exact ⟨i, hi_m', hxi⟩
              · have hxp : x ∈ F p ∩ F km := by
                  rw [hinter_p]; exact Finset.mem_erase.mpr
                    ⟨fun h ↦ hwC (h ▸ hx), (Fin.ext hi_eq : i = km) ▸ hxi⟩
                exact ⟨p, Fin.lt_def.mp hp_km, (Finset.mem_inter.mp hxp).1⟩)
            (fun x hx y hy hxy ↦ by
              obtain ⟨i, hi_lt, hxi, hyi⟩ := hC_e x hx y hy hxy
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt) with hi_m' | hi_eq
              · exact ⟨i, hi_m', hxi, hyi⟩
              · have hikm : i = km := Fin.ext hi_eq
                have hxp : x ∈ F p ∩ F km := by
                  rw [hinter_p]; exact Finset.mem_erase.mpr ⟨fun h ↦ hwC (h ▸ hx), hikm ▸ hxi⟩
                have hyp : y ∈ F p ∩ F km := by
                  rw [hinter_p]; exact Finset.mem_erase.mpr ⟨fun h ↦ hwC (h ▸ hy), hikm ▸ hyi⟩
                exact ⟨p, Fin.lt_def.mp hp_km, (Finset.mem_inter.mp hxp).1,
                  (Finset.mem_inter.mp hyp).1⟩)
          exact ⟨i, Nat.lt_succ_of_lt hi_lt, hCi⟩
  obtain ⟨i, hi_lt, hFj₀_sub⟩ := hcl_ind j₀.val hj₀_pos le_rfl (F j₀)
    (fun x hx ↦ by
      obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by dsimp [r] at hj₀_ge3; omega : 0 < (Res j₀).card)
      by_cases hxz₁ : x = z₁
      · obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hz₁]; dsimp [r] at hj₀_ge3; omega :
            0 < ((Res j₀).erase z₁).card)
        obtain ⟨hz₂_ne, hz₂_Res⟩ := Finset.mem_erase.mp hz₂
        obtain ⟨_, k, hkj₀, hinter⟩ := Finset.mem_filter.mp hz₂_Res
        have hxk : x ∈ F k ∩ F j₀ := by
          rw [hinter]; exact Finset.mem_erase.mpr ⟨hxz₁ ▸ hz₂_ne.symm, hx⟩
        exact ⟨k, Fin.lt_def.mp hkj₀, (Finset.mem_inter.mp hxk).1⟩
      · obtain ⟨_, k, hkj₀, hinter⟩ := Finset.mem_filter.mp hz₁
        have hxk : x ∈ F k ∩ F j₀ := by rw [hinter]; exact Finset.mem_erase.mpr ⟨hxz₁, hx⟩
        exact ⟨k, Fin.lt_def.mp hkj₀, (Finset.mem_inter.mp hxk).1⟩)
    (fun x hx y hy _ ↦ by
      have hpos3 : 0 < (((Res j₀).erase x).erase y).card := by
        have card_er (s : Finset V) (a : V) : s.card - 1 ≤ (s.erase a).card := by
          by_cases ha : a ∈ s
          · rw [Finset.card_erase_of_mem ha]
          · rw [Finset.erase_eq_of_notMem ha]; omega
        have h1 := card_er (Res j₀) x; have h2 := card_er ((Res j₀).erase x) y
        dsimp [r] at hj₀_ge3; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos3
      obtain ⟨hzy, hzx_er⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hz_Res⟩ := Finset.mem_erase.mp hzx_er
      obtain ⟨_, k, hkj₀, hinter⟩ := Finset.mem_filter.mp hz_Res
      have hxk : x ∈ F k ∩ F j₀ := by rw [hinter]; exact Finset.mem_erase.mpr ⟨hzx.symm, hx⟩
      have hyk : y ∈ F k ∩ F j₀ := by rw [hinter]; exact Finset.mem_erase.mpr ⟨hzy.symm, hy⟩
      exact ⟨k, Fin.lt_def.mp hkj₀, (Finset.mem_inter.mp hxk).1, (Finset.mem_inter.mp hyk).1⟩)
  have heq : F j₀ = F i := Finset.eq_of_subset_of_card_le hFj₀_sub (by rw [hF_card i, hF_card j₀])
  exact Nat.ne_of_gt hi_lt (congrArg Fin.val (hF_inj heq))

private lemma isChordal_of_shelling_all_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 0 < t) (F : Fin t → Finset V)
    (hF_cl : ∀ j : Fin t, G.IsClique (F j : Set V))
    (hF_cov : ∀ S : Finset V, G.IsClique (S : Set V) → ∃ j : Fin t, S ⊆ F j)
    (hF_shell : ∀ i j : Fin t, i < j → ∃ v ∈ F j, ∃ k < j,
      F k ∩ F j = (F j).erase v ∧ F i ∩ F j ⊆ F k ∩ F j)
    (hall_one : ∀ j : Fin t, 0 < j.val →
      ((F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v).card = 1) : G.IsChordal := by
  classical
  let Res : Fin t → Finset V := fun j ↦ (F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v
  have hRes_sub (j : Fin t) : Res j ⊆ F j := Finset.filter_subset _ _
  have hpart {j : Fin t} {S : Finset V} (hSF : S ⊆ F j) :
      (∀ i < j, ¬ (S ⊆ F i)) ↔ Res j ⊆ S := by
    constructor
    · intro hnew v hv; obtain ⟨_, k, hkj, hinter⟩ := Finset.mem_filter.mp hv
      by_contra hvS; apply hnew k hkj; intro x hxS
      have hxe : x ∈ (F j).erase v := Finset.mem_erase.mpr ⟨fun hxv ↦ hvS (hxv ▸ hxS), hSF hxS⟩
      rw [← hinter] at hxe; exact (Finset.mem_inter.mp hxe).1
    · intro hResS i hij hSFi; obtain ⟨v, hvFj, k, hkj, hinter, hsub⟩ := hF_shell i j hij
      have hv_in := hsub (Finset.mem_inter.mpr
        ⟨hSFi (hResS (Finset.mem_filter.mpr ⟨hvFj, k, hkj, hinter⟩)), hvFj⟩)
      rw [hinter, Finset.mem_erase] at hv_in; exact hv_in.1 rfl
  have hex_vert (x : V) : (Finset.univ.filter fun j : Fin t ↦ x ∈ F j).Nonempty := by
    obtain ⟨j, hj⟩ := hF_cov {x} (by simp)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj (Finset.mem_singleton_self x)⟩⟩
  let firstV : V → Fin t := fun x ↦ (Finset.univ.filter fun j : Fin t ↦ x ∈ F j).min' (hex_vert x)
  have hfirstV_iff (x : V) (j : Fin t) : firstV x = j ↔ x ∈ F j ∧ Res j ⊆ {x} := by
    constructor
    · rintro rfl; have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (hex_vert x))).2
      refine ⟨hmem, (hpart (Finset.singleton_subset_iff.mpr hmem)).mp fun i hi hsub ↦ ?_⟩
      exact not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hsub (Finset.mem_singleton_self x)⟩))
    · rintro ⟨hxF, hRes_x⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxF⟩)) ?_
      by_contra! hlt
      exact (hpart (Finset.singleton_subset_iff.mpr hxF)).mpr hRes_x (firstV x) hlt
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem _ (hex_vert x))).2)
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun emb ↦ ?_⟩; obtain ⟨d₀, rfl⟩ : ∃ d₀, m = d₀ + 4 := ⟨m - 4, by omega⟩
  obtain ⟨rmax, -, hrmax_le⟩ := (Finset.univ : Finset (Fin (d₀ + 4))).exists_max_image
    (fun s ↦ firstV (emb s)) ⟨0, Finset.mem_univ 0⟩
  let jmax := firstV (emb rmax)
  have add_one_val (x : Fin (d₀ + 4)) : (x + 1).val = (x.val + 1) % (d₀ + 4) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d₀ + 4)]
  have mod_ne_self (x : Fin (d₀ + 4)) {k : ℕ} (hk1 : 0 < k) (hk2 : k < d₀ + 4) :
      (x.val + k) % (d₀ + 4) ≠ x.val := by
    have := x.isLt; by_cases hlt : x.val + k < d₀ + 4
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show x.val + k = (d₀ + 4) + (x.val + k - (d₀ + 4)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  rcases Nat.eq_zero_or_pos jmax.val with hj0 | hj_pos
  · have hall_F0 (s : Fin (d₀ + 4)) : emb s ∈ F ⟨0, ht⟩ := by
      have hle : firstV (emb s) ≤ ⟨0, ht⟩ :=
        (Fin.ext hj0 : jmax = ⟨0, ht⟩) ▸ hrmax_le s (Finset.mem_univ s)
      have heq0 : firstV (emb s) = ⟨0, ht⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle))
      exact ((hfirstV_iff (emb s) ⟨0, ht⟩).mp heq0).1
    let s₀ : Fin (d₀ + 4) := ⟨0, by omega⟩; let s₂ : Fin (d₀ + 4) := ⟨2, by omega⟩
    have hs_ne : s₀ ≠ s₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [s₀, s₂] at this; omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (emb.map_adj_iff.mp
        (hF_cl ⟨0, ht⟩ (hall_F0 s₀) (hall_F0 s₂) (emb.injective.ne hs_ne))) with h1 | h2
    · have hv := congrArg Fin.val h1; rw [add_one_val] at hv
      dsimp [s₀, s₂] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hv := congrArg Fin.val h2; rw [add_one_val] at hv; dsimp [s₀, s₂] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hadj_mem_Fjmax {s : Fin (d₀ + 4)}
        (hadj : (SimpleGraph.cycleGraph (d₀ + 4)).Adj rmax s) : emb s ∈ F jmax := by
      have hG_adj : G.Adj (emb rmax) (emb s) := emb.map_adj_iff.mpr hadj
      let S : Finset V := {emb rmax, emb s}
      have hS_cl : G.IsClique (S : Set V) := by
        rw [Finset.coe_insert, Finset.coe_singleton]; intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact (Set.mem_singleton_iff.mp hb') ▸ hG_adj
        · exact (Set.mem_singleton_iff.mp ha') ▸ hG_adj.symm
        · exact absurd
            ((Set.mem_singleton_iff.mp ha').trans (Set.mem_singleton_iff.mp hb').symm) hab
      have hex_S : (Finset.univ.filter fun j : Fin t ↦ S ⊆ F j).Nonempty := by
        obtain ⟨j, hj⟩ := hF_cov S hS_cl; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let k := (Finset.univ.filter fun j : Fin t ↦ S ⊆ F j).min' hex_S
      have hSFk : S ⊆ F k := (Finset.mem_filter.mp (Finset.min'_mem _ hex_S)).2
      have hResk_S : Res k ⊆ S := (hpart hSFk).mp fun i hi hsub ↦
        not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩))
      have hjmax_le_k : jmax ≤ k :=
        Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hSFk (by simp [S])⟩)
      have hk_eq_jmax : k = jmax := le_antisymm (by
        obtain ⟨wk, hwk_eq⟩ := Finset.card_eq_one.mp
          (hall_one k (lt_of_lt_of_le hj_pos (Fin.le_def.mp hjmax_le_k)))
        change Res k = {wk} at hwk_eq
        have hwk_Res : wk ∈ Res k := by rw [hwk_eq]; exact Finset.mem_singleton_self wk
        have hfirst_wk := (hfirstV_iff wk k).mpr ⟨hRes_sub k hwk_Res, by rw [hwk_eq]⟩
        rcases Finset.mem_insert.mp (hResk_S hwk_Res) with h | h
        · rw [← hfirst_wk, h]
        · rw [← hfirst_wk, Finset.mem_singleton.mp h]
          exact hrmax_le s (Finset.mem_univ s)) hjmax_le_k
      exact hk_eq_jmax ▸ hSFk (by simp [S])
    have hadj_prev : (SimpleGraph.cycleGraph (d₀ + 4)).Adj rmax (rmax - 1) := by
      simpa [sub_add_cancel] using
        (TauCeti.cycleGraph_adj_add_one (m := d₀ + 4) (by omega) (rmax - 1)).symm
    have hadj_next : (SimpleGraph.cycleGraph (d₀ + 4)).Adj rmax (rmax + 1) :=
      TauCeti.cycleGraph_adj_add_one (m := d₀ + 4) (by omega) rmax
    have hne_pn : rmax - 1 ≠ rmax + 1 := fun heq ↦ by
      have h2 := congrArg (· + 1) heq; rw [sub_add_cancel] at h2
      have hval := congrArg Fin.val h2; rw [add_one_val, add_one_val, Nat.mod_add_mod] at hval
      exact mod_ne_self rmax (k := 2) (by omega) (by omega) hval.symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (emb.map_adj_iff.mp
        (hF_cl jmax (hadj_mem_Fjmax hadj_prev) (hadj_mem_Fjmax hadj_next)
          (emb.injective.ne hne_pn))) with h1 | h2
    · rw [sub_add_cancel] at h1; have hval := congrArg Fin.val h1; rw [add_one_val] at hval
      exact mod_ne_self rmax (k := 1) (by omega) (by omega) hval
    · have h3 := congrArg (· + 1) h2; rw [sub_add_cancel] at h3; have hval := congrArg Fin.val h3
      rw [add_one_val, add_one_val, add_one_val, Nat.mod_add_mod,
        Nat.add_assoc ((rmax.val + 1) % (d₀ + 4)), Nat.mod_add_mod] at hval
      exact mod_ne_self rmax (k := 3) (by omega) (by omega)
        (by simpa [Nat.add_assoc] using hval.symm)

private lemma shelling_edge_formula_and_chordal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω t : ℕ} (ht : 0 < t) (F : Fin t → Finset V)
    (hF_inj : Function.Injective F) (hF_cl : ∀ j : Fin t, G.IsClique (F j : Set V))
    (hF_card : ∀ j : Fin t, (F j).card = ω)
    (hF_cov : ∀ S : Finset V, G.IsClique (S : Set V) → ∃ j : Fin t, S ⊆ F j)
    (hF_pos : ∀ j : Fin t, 0 < j.val → ∃ v ∈ F j, ∃ k < j, F k ∩ F j = (F j).erase v)
    (hF_shell : ∀ i j : Fin t, i < j → ∃ v ∈ F j, ∃ k < j,
      F k ∩ F j = (F j).erase v ∧ F i ∩ F j ⊆ F k ∩ F j) :
    ∃ r : Fin t → ℕ, G.edgeFinset.card + ω.choose 2 =
        (ω - 1) * Fintype.card V + (Finset.univ.filter fun j : Fin t ↦ r j = 2).card ∧
      ((Finset.univ.filter fun j : Fin t ↦ r j = 2).card = 0 → G.IsChordal) := by
  classical
  let Res : Fin t → Finset V := fun j ↦ (F j).filter fun v ↦ ∃ k < j, F k ∩ F j = (F j).erase v
  let r : Fin t → ℕ := fun j ↦ (Res j).card
  have hRes_sub (j : Fin t) : Res j ⊆ F j := Finset.filter_subset _ _
  have hr_pos {j : Fin t} (hj : 0 < j.val) : 1 ≤ r j := by
    obtain ⟨v, hvFj, k, hkj, hinter⟩ := hF_pos j hj
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvFj, k, hkj, hinter⟩⟩
  have hpart {j : Fin t} {S : Finset V} (hSF : S ⊆ F j) : (∀ i < j, ¬ (S ⊆ F i)) ↔ Res j ⊆ S := by
    constructor
    · intro hnew v hv; obtain ⟨_, k, hkj, hinter⟩ := Finset.mem_filter.mp hv
      by_contra hvS; apply hnew k hkj; intro x hxS
      have hxe : x ∈ (F j).erase v := Finset.mem_erase.mpr ⟨fun hxv ↦ hvS (hxv ▸ hxS), hSF hxS⟩
      rw [← hinter] at hxe; exact (Finset.mem_inter.mp hxe).1
    · intro hResS i hij hSFi; obtain ⟨v, hvFj, k, hkj, hinter, hsub⟩ := hF_shell i j hij
      have hv_in := hsub (Finset.mem_inter.mpr
        ⟨hSFi (hResS (Finset.mem_filter.mpr ⟨hvFj, k, hkj, hinter⟩)), hvFj⟩)
      rw [hinter, Finset.mem_erase] at hv_in; exact hv_in.1 rfl
  have hRes0 : Res ⟨0, ht⟩ = ∅ := by
    ext v; simp only [Res, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
    intro _ k hk; exact absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _)
  have hr0 : r ⟨0, ht⟩ = 0 := by simp [r, hRes0]
  have hex_vert (x : V) : (Finset.univ.filter fun j : Fin t ↦ x ∈ F j).Nonempty := by
    obtain ⟨j, hj⟩ := hF_cov {x} (by simp)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj (Finset.mem_singleton_self x)⟩⟩
  let firstV : V → Fin t := fun x ↦ (Finset.univ.filter fun j : Fin t ↦ x ∈ F j).min' (hex_vert x)
  have hfirstV_iff (x : V) (j : Fin t) : firstV x = j ↔ x ∈ F j ∧ Res j ⊆ {x} := by
    constructor
    · rintro rfl; have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (hex_vert x))).2
      refine ⟨hmem, (hpart (Finset.singleton_subset_iff.mpr hmem)).mp fun i hi hsub ↦ ?_⟩
      exact not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hsub (Finset.mem_singleton_self x)⟩))
    · rintro ⟨hxF, hRes_x⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxF⟩)) ?_
      by_contra! hlt
      exact (hpart (Finset.singleton_subset_iff.mpr hxF)).mpr hRes_x (firstV x) hlt
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem _ (hex_vert x))).2)
  have hcard_V : Fintype.card V = ω + (Finset.univ.filter fun j : Fin t ↦ r j = 1).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := firstV) fun _ _ ↦ Finset.mem_univ _,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, ht⟩),
      show (Finset.univ.filter fun x : V ↦ firstV x = ⟨0, ht⟩) = F ⟨0, ht⟩ from by
        ext x; simp [hfirstV_iff, hRes0], hF_card ⟨0, ht⟩]
    congr 1
    have hfilt_er : (Finset.univ.filter fun j : Fin t ↦ r j = 1) =
        (Finset.univ.erase ⟨0, ht⟩).filter fun j : Fin t ↦ r j = 1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h ↦ ⟨fun hj0 ↦ by rw [hj0, hr0] at h; omega, h⟩, fun h ↦ h.2⟩
    rw [hfilt_er, Finset.card_filter]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    by_cases hr1 : r j = 1
    · rw [ite_eq_left hr1]; obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hr1
      have hvF : v ∈ F j := hRes_sub j (hv_eq ▸ Finset.mem_singleton_self v)
      rw [show (Finset.univ.filter fun x : V ↦ firstV x = j) = {v} from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfirstV_iff, hv_eq,
          Finset.singleton_subset_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hvF, h.symm⟩⟩, Finset.card_singleton]
    · rw [ite_eq_right hr1]; have hr2 : 2 ≤ r j := by have := hr_pos hj_pos; omega
      rw [show (Finset.univ.filter fun x : V ↦ firstV x = j) = ∅ from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfirstV_iff,
          Finset.notMem_empty, iff_false, not_and]
        intro _ hsub; have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle
        dsimp [r] at hr2; omega, Finset.card_empty]
  let E₂ : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard 2).filter fun S ↦ G.IsClique (S : Set V)
  have hcard_E₂ : G.edgeFinset.card = E₂.card := by
    let toFin : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
    refine Finset.card_bij (fun e _ ↦ toFin e) (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_)
      fun S hS ↦ ?_
    · rw [SimpleGraph.mem_edgeFinset] at he; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [show toFin s(a, b) = {a, b} from by ext x; simp [toFin]]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair he.ne⟩, ?_⟩
      rw [Finset.coe_insert, Finset.coe_singleton]; intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxb <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyb
      · exact absurd rfl hxy
      · exact (Set.mem_singleton_iff.mp hyb) ▸ he
      · exact (Set.mem_singleton_iff.mp hxb) ▸ he.symm
      · exact absurd ((Set.mem_singleton_iff.mp hxb).trans (Set.mem_singleton_iff.mp hyb).symm) hxy
    · induction e₁ using Sym2.ind with | _ a₁ b₁ => induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      rw [Sym2.ext_iff]; intro x; simpa [toFin] using Finset.ext_iff.mp heq x
    · obtain ⟨hS2, hScl⟩ := Finset.mem_filter.mp hS
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS2).2
      exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr (hScl (by simp) (by simp) hab),
        by ext x; simp [toFin]⟩
  have hex_edge (S : ↥E₂) : (Finset.univ.filter fun j : Fin t ↦ S.val ⊆ F j).Nonempty := by
    obtain ⟨j, hj⟩ := hF_cov S.val (Finset.mem_filter.mp S.property).2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let firstE : ↥E₂ → Fin t := fun S ↦
    (Finset.univ.filter fun j : Fin t ↦ S.val ⊆ F j).min' (hex_edge S)
  have hfirstE_iff (S : ↥E₂) (j : Fin t) : firstE S = j ↔ S.val ⊆ F j ∧ Res j ⊆ S.val := by
    constructor
    · rintro rfl; have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (hex_edge S))).2
      exact ⟨hmem, (hpart hmem).mp fun i hi hsub ↦
        not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩))⟩
    · rintro ⟨hSF, hRes_S⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hSF⟩)) ?_
      by_contra! hlt
      exact (hpart hSF).mpr hRes_S (firstE S) hlt
        (Finset.mem_filter.mp (Finset.min'_mem _ (hex_edge S))).2
  have hcard_fiber_E (j : Fin t) : (Finset.univ.filter fun S : ↥E₂ ↦ firstE S = j).card =
      (((F j).powersetCard 2).filter fun S ↦ Res j ⊆ S).card :=
    Finset.card_bij (fun S _ ↦ S.val)
      (fun S hS ↦ by
        obtain ⟨hSF, hRes_S⟩ := (hfirstE_iff S j).mp (Finset.mem_filter.mp hS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨hSF, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.property).1).2⟩, hRes_S⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ by
        obtain ⟨hSpow, hRes_S⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSF, hcard2⟩ := Finset.mem_powersetCard.mp hSpow
        have hSE₂ : S ∈ E₂ := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2⟩,
           (hF_cl j).subset (Finset.coe_subset.mpr hSF)⟩
        exact ⟨⟨S, hSE₂⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hfirstE_iff ⟨S, hSE₂⟩ j).mpr ⟨hSF, hRes_S⟩⟩, rfl⟩)
  have hcard_E : G.edgeFinset.card = ω.choose 2 +
      (ω - 1) * (Finset.univ.filter fun j : Fin t ↦ r j = 1).card +
      (Finset.univ.filter fun j : Fin t ↦ r j = 2).card := by
    rw [hcard_E₂, ← Fintype.card_coe E₂, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := firstE) fun _ _ ↦ Finset.mem_univ _]
    simp_rw [hcard_fiber_E]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, ht⟩),
      show (((F ⟨0, ht⟩).powersetCard 2).filter fun S ↦ Res ⟨0, ht⟩ ⊆ S) =
          (F ⟨0, ht⟩).powersetCard 2 from by ext S; simp [hRes0],
      Finset.card_powersetCard, hF_card ⟨0, ht⟩, add_assoc]
    congr 1
    have hfilt1 : (Finset.univ.filter fun j : Fin t ↦ r j = 1) =
        (Finset.univ.erase ⟨0, ht⟩).filter fun j : Fin t ↦ r j = 1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h ↦ ⟨fun hj0 ↦ by rw [hj0, hr0] at h; omega, h⟩, fun h ↦ h.2⟩
    have hfilt2 : (Finset.univ.filter fun j : Fin t ↦ r j = 2) =
        (Finset.univ.erase ⟨0, ht⟩).filter fun j : Fin t ↦ r j = 2 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h ↦ ⟨fun hj0 ↦ by rw [hj0, hr0] at h; omega, h⟩, fun h ↦ h.2⟩
    rw [hfilt1, hfilt2, Finset.card_filter, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    by_cases hr1 : r j = 1
    · rw [ite_eq_left hr1, mul_one, ite_eq_right (by omega : r j ≠ 2), add_zero]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hr1
      have hvF : v ∈ F j := hRes_sub j (hv_eq ▸ Finset.mem_singleton_self v)
      have hbij : (((F j).powersetCard 2).filter fun S ↦ Res j ⊆ S).card =
          ((F j).erase v).card := by
        refine (Finset.card_bij (fun u _ ↦ {v, u}) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ _ heq ↦ ?_)
          (fun S hS ↦ ?_)).symm
        · obtain ⟨huv, huF⟩ := Finset.mem_erase.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
            Finset.card_pair huv.symm⟩, by simp [hv_eq]⟩
          rcases Finset.mem_insert.mp hx with rfl | hxu
          exacts [hvF, Finset.mem_singleton.mp hxu ▸ huF]
        · have huv₁ := (Finset.mem_erase.mp hu₁).1
          have hmem : u₁ ∈ ({v, u₂} : Finset V) := by rw [← heq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h
          · exact absurd rfl huv₁
          · exact Finset.mem_singleton.mp h
        · obtain ⟨hSpow, hResS⟩ := Finset.mem_filter.mp hS
          obtain ⟨hSF, hScard⟩ := Finset.mem_powersetCard.mp hSpow
          have hvS : v ∈ S := hResS (hv_eq ▸ Finset.mem_singleton_self v)
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hvS, hScard])
          obtain ⟨huv, huS⟩ := Finset.mem_erase.mp
            (hu_eq ▸ Finset.mem_singleton_self u : u ∈ S.erase v)
          exact ⟨u, Finset.mem_erase.mpr ⟨huv, hSF huS⟩, by rw [← Finset.insert_erase hvS, hu_eq]⟩
      rw [hbij, Finset.card_erase_of_mem hvF, hF_card j]
    · by_cases hr2 : r j = 2
      · have hr2_le : 2 ≤ (Res j).card := by dsimp [r] at hr2; omega
        rw [ite_eq_right hr1, mul_zero, zero_add, ite_eq_left hr2,
          show (((F j).powersetCard 2).filter fun S ↦ Res j ⊆ S) = {Res j} from by
            ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
            refine ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦
                (Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hr2_le)).symm, ?_⟩
            rintro rfl; exact ⟨⟨hRes_sub j, hr2⟩, Finset.Subset.rfl⟩,
          Finset.card_singleton]
      · rw [ite_eq_right hr1, mul_zero, zero_add, ite_eq_right hr2]
        have hr3 : 3 ≤ r j := by have := hr_pos hj_pos; omega
        rw [show (((F j).powersetCard 2).filter fun S ↦ Res j ⊆ S) = ∅ from by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨_, hc⟩ hs; have hle := Finset.card_le_card hs; rw [hc] at hle
          dsimp [r] at hr3; omega, Finset.card_empty]
  have h2ch : 2 * ω.choose 2 = (ω - 1) * ω := by
    rcases ω with _ | m; · simp
    · rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm m (m + 1)]
      have hev : 2 ∣ (m + 1) * m := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp
        (by simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1)))
      exact Nat.mul_div_cancel' hev
  refine ⟨r, by rw [hcard_E, hcard_V]; linarith, fun hc2 ↦ isChordal_of_shelling_all_one ht F
    hF_cl hF_cov hF_shell (shelling_no_three_gap ht F hF_inj hF_card hF_pos hF_shell hc2)⟩

/-- **Herzog–Zhu Edge-Count Characterization for Sortable Finsets.** For `1 ≤ d` and any
`d`-sortable finite exponent set `B`, the sorted graph `G = sortedExpGraph B` satisfies
`G.edgeFinset.card + G.cliqueNum.choose 2 = (G.cliqueNum - 1) * B.card` if and only if `G` is
chordal. -/
theorem IsSortableExpFinset.card_edgeFinset_eq_iff_isChordal (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) :
    (sortedExpGraph B).edgeFinset.card + (sortedExpGraph B).cliqueNum.choose 2 =
        ((sortedExpGraph B).cliqueNum - 1) * B.card ↔
      (sortedExpGraph B).IsChordal := by
  classical
  by_cases hBne : B.Nonempty
  · obtain ⟨t, ht, F, hF_inj, hF_max, hF_cov, hF_pos, hF_shell⟩ :=
      hB.exists_shelling_maximal_cliques hd hBne
    obtain ⟨r, hedge_id, hchord⟩ := shelling_edge_formula_and_chordal ht F hF_inj
      (fun j ↦ (hF_max j).1) (fun j ↦ hB.card_eq_cliqueNum_of_maximal_isClique hd (hF_max j))
      hF_cov hF_pos hF_shell
    rw [Fintype.card_coe B] at hedge_id
    refine ⟨fun heq ↦ hchord (by omega), fun hG_ch ↦ ?_⟩
    have hle := hG_ch.card_edgeFinset_add_choose_cliqueNum_le
    rw [Fintype.card_coe B] at hle; omega
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne; subst hB0
    have he0 : (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).edgeFinset = ∅ :=
      Finset.eq_empty_of_isEmpty _
    obtain ⟨S, hS⟩ := (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).exists_isNClique_cliqueNum
    have hω0 : (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).cliqueNum = 0 := by
      rw [← hS.card_eq, Finset.eq_empty_of_isEmpty S, Finset.card_empty]
    have hch : (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).IsChordal :=
      SimpleGraph.isChordal_iff.mpr fun u ↦ isEmptyElim u
    rw [he0, hω0]; simp [hch]

/-- **Herzog–Zhu Sumset Characterization for Sortable Finsets.** For `1 ≤ d` and any `d`-sortable
finite exponent set `B` with `ω = (sortedExpGraph B).cliqueNum`, the sumset equality
`(B + B).card = ω * B.card - ω.choose 2` holds if and only if `sortedExpGraph B` is chordal. -/
theorem IsSortableExpFinset.card_add_eq_iff_isChordal (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) :
    (B + B).card =
        (sortedExpGraph B).cliqueNum * B.card - (sortedExpGraph B).cliqueNum.choose 2 ↔
      (sortedExpGraph B).IsChordal := by
  rw [hB.card_add, ← hB.card_edgeFinset_eq_iff_isChordal hd]
  by_cases hBne : B.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hBne; set ω := (sortedExpGraph B).cliqueNum
    have hω_pos : 1 ≤ ω := by
      have hcl : (sortedExpGraph B).IsClique (({⟨b₀, hb₀⟩} : Finset ↥B) : Set ↥B) := by simp
      simpa [ω] using hcl.card_le_cliqueNum
    obtain ⟨S, hS⟩ := (sortedExpGraph B).exists_isNClique_cliqueNum
    have hω_le : ω ≤ B.card := by
      have := Finset.card_le_univ S; rw [Fintype.card_coe B, hS.card_eq] at this; exact this
    have hch_le : ω.choose 2 ≤ (ω - 1) * B.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hω_le)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ω ≠ 0)
    have hmul : ω * B.card = B.card + (ω - 1) * B.card := by
      rw [hm, Nat.succ_sub_one, Nat.succ_mul]; ring
    omega
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne; subst hB0
    have he0 : (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).edgeFinset = ∅ :=
      Finset.eq_empty_of_isEmpty _
    obtain ⟨S, hS⟩ := (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).exists_isNClique_cliqueNum
    have hω0 : (sortedExpGraph (∅ : Finset (Fin n →₀ ℕ))).cliqueNum = 0 := by
      rw [← hS.card_eq, Finset.eq_empty_of_isEmpty S, Finset.card_empty]
    rw [he0, hω0]; simp

end HerzogZhu
end Finsupp
