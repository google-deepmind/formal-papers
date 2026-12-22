module

public import PaperLib.Combinatorics.SimpleGraph.WpClass

/-!
# Degree Bounds, Localization Stability, and Component Decomposition of $\mathbf{W}_p$

This module continues the structural theory of $\mathbf{W}_p$ graphs on canonical Mathlib
`SimpleGraph` carriers:

1. **Minimum degree bound (`SimpleGraph.IsWpGraph.le_degree_of_connected_of_ne_top`)**:
   - Every connected non-complete graph in $\mathbf{W}_p$ ($p \ge 2$) has minimum degree at
     least $p$.
2. **Localization stability and disjoint extension**:
   - Single-vertex and independent-set localization stability
     (`SimpleGraph.IsWpGraph.localizeVertex`, `SimpleGraph.IsWpGraph.localize`).
   - Disjoint extension of non-maximum independent sets
     (`SimpleGraph.IsWpGraph.exists_pairwiseDisjoint_sup_isNIndepSet`,
     `SimpleGraph.IsWpGraph.exists_pairwiseDisjoint_disjoint_isNIndepSet`).
3. **Componentwise decomposition (`SimpleGraph.isWpGraph_iff_forall_connectedComponent`)**:
   - A nonempty finite graph belongs to $\mathbf{W}_p$ if and only if each of its connected
     components belongs to $\mathbf{W}_p$.

## Main declarations

* `SimpleGraph.IsWpGraph.le_degree_of_connected_of_ne_top`
* `SimpleGraph.IsWpGraph.localizeVertex`, `SimpleGraph.IsWpGraph.localize`
* `SimpleGraph.IsWpGraph.exists_pairwiseDisjoint_sup_isNIndepSet`,
  `SimpleGraph.IsWpGraph.exists_pairwiseDisjoint_disjoint_isNIndepSet`
* `SimpleGraph.isWpGraph_iff_forall_connectedComponent`

## References

* Do Trong Hoang, Vadim E. Levit, Eugen Mandrescu, *Structural properties and characterizations
  of $\mathbf{W}_{p}$ class*, arXiv:2509.03847 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section OperationsAndComponents

variable {V : Type*}

/-- **Minimum degree bound for $\mathbf{W}_p$**: If $G \in \mathbf{W}_p$ ($p \ge 2$) is connected
and non-complete, then $\deg_G(v) \ge p$ for every $v \in V(G)$. -/
theorem IsWpGraph.le_degree_of_connected_of_ne_top [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hp : 2 ≤ p) (hG : G.IsWpGraph p) (hconn : G.Connected) (hneTop : G ≠ ⊤)
    (v : V) [Fintype (G.neighborSet v)] :
    p ≤ G.degree v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hlt
  have hdeg_le : G.degree v ≤ p - 1 := by omega
  have hdeg_pos : 1 ≤ G.degree v := (G.degree_pos v).mpr (hG.not_isIsolated hp v)
  have hex_nonadj : ∃ z : V, z ≠ v ∧ ¬ G.Adj v z := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := fun z hz ↦
      (G.mem_neighborFinset v z).mpr (hall z (Finset.mem_erase.mp hz).1)
    have hcard_ge : Nat.card V - 1 ≤ G.degree v := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        ← Nat.card_eq_fintype_card, G.card_neighborFinset_eq_degree] at hc
      exact hc
    have hcard_eq : Nat.card V = p := by
      have := hG.le_natCard
      omega
    have hmul := hG.mul_indepNum_le_card
    have hα_pos : 1 ≤ G.indepNum :=
      (by simp : G.IsIndepSet (({v} : Finset V) : Set V)).card_le_indepNum
    have hα_eq1 : G.indepNum = 1 := by nlinarith
    apply hneTop
    ext a b
    simp only [top_adj]
    refine ⟨fun hab ↦ G.ne_of_adj hab, fun hab ↦ ?_⟩
    by_contra hnot
    have hind2 : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnot
      · exact fun h ↦ hnot h.symm
      · exact (hxy rfl).elim
    have hle2 := hind2.card_le_indepNum
    rw [Finset.card_pair hab, hα_eq1] at hle2
    omega
  obtain ⟨z, hzv, hnot_vz⟩ := hex_nonadj
  obtain ⟨w_walk⟩ := hconn.preconnected v z
  have hex_edge : ∃ w u : V, G.Adj v w ∧ G.Adj w u ∧ u ≠ v ∧ ¬ G.Adj v u := by
    have haux : ∀ (n : ℕ) {x y : V} (q : G.Walk x y),
        q.length = n → y ≠ x → ¬ G.Adj x y →
        ∃ w u : V, G.Adj x w ∧ G.Adj w u ∧ u ≠ x ∧ ¬ G.Adj x u := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x y q hn hyx hnot_xy
        cases q with
        | nil => exact (hyx rfl).elim
        | @cons _ b _ hab q' =>
          by_cases hby : b = y
          · subst hby; exact (hnot_xy hab).elim
          · have haux2 : ∀ {d e : V} (r : G.Walk d e),
                r.length < n → G.Adj x d → e ≠ x → ¬ G.Adj x e →
                ∃ w u : V, G.Adj x w ∧ G.Adj w u ∧ u ≠ x ∧ ¬ G.Adj x u := by
              intro d e r
              induction r with
              | nil => intro _ hxd _ hnot_xd; exact (hnot_xd hxd).elim
              | @cons u₁ u₂ u₃ hu₁₂ r' ih2 =>
                intro hrlen hxu₁ hu₃ hnot_xu₃
                by_cases hu₂_x : u₂ = x
                · subst hu₂_x
                  exact ih r'.length (by simp at hrlen; omega) r' rfl hu₃ hnot_xu₃
                · by_cases hadj_xu₂ : G.Adj x u₂
                  · exact ih2 (by simp at hrlen; omega) hadj_xu₂ hu₃ hnot_xu₃
                  · exact ⟨u₁, u₂, hxu₁, hu₁₂, hu₂_x, hadj_xu₂⟩
            exact haux2 q' (by simp [← hn]) hab hyx hnot_xy
    exact haux w_walk.length w_walk rfl hzv hnot_vz
  obtain ⟨w, u, hvw, hwu, huv, hnot_vu⟩ := hex_edge
  let t := G.degree v
  have ht_pos : 1 ≤ t := hdeg_pos
  have ht1_le_p : t + 1 ≤ p := by omega
  have hWt1 : G.IsWpGraph (t + 1) := hG.anti (by omega) ht1_le_p
  let eNbr : Fin t ≃ G.neighborFinset v :=
    Fintype.equivOfCardEq
      (by simp only [t, Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree])
  let idxW : Fin t := eNbr.symm ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  let A : Fin (t + 1) → Finset V := fun i ↦
    if h : i.val < t then {(eNbr ⟨i.val, h⟩).val} else {u}
  have hAind : ∀ i, G.IsIndepSet (A i : Set V) := by
    intro i; dsimp only [A]; split_ifs <;> simp
  have hAdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    dsimp only [Function.onFun, A]
    split_ifs with hi hj hj2
    · rw [Finset.disjoint_singleton]
      intro heq
      exact hij (Fin.ext (congrArg (Fin.val : Fin t → ℕ) (eNbr.injective (Subtype.ext heq))))
    · rw [Finset.disjoint_singleton]
      rintro rfl
      exact hnot_vu ((G.mem_neighborFinset v _).mp (eNbr ⟨i.val, hi⟩).property)
    · rw [Finset.disjoint_singleton]
      rintro rfl
      exact hnot_vu ((G.mem_neighborFinset v _).mp (eNbr ⟨j.val, hj2⟩).property)
    · exfalso; apply hij; apply Fin.ext; omega
  obtain ⟨S, hSmax, hSdisj, hSsub⟩ := hWt1.2.2 A hAind hAdisj
  let lastIdx : Fin (t + 1) := ⟨t, by omega⟩
  have hu_Slast : u ∈ S lastIdx := by
    have hsub := hSsub lastIdx
    dsimp only [A, lastIdx] at hsub
    rw [dite_eq_right (fun h ↦ (lt_irrefl _ h).elim)] at hsub
    exact Finset.singleton_subset_iff.mp hsub
  have hnbr_in_S : ∀ k : Fin t, (eNbr k).val ∈ S ⟨k.val, by omega⟩ := by
    intro k
    have hsub := hSsub ⟨k.val, by omega⟩
    dsimp only [A] at hsub
    rw [dite_eq_left k.isLt] at hsub
    exact Finset.singleton_subset_iff.mp hsub
  have hno_nbr_in_Slast : ∀ x, G.Adj v x → x ∉ S lastIdx := by
    intro x hvx hxS
    let k : Fin t := eNbr.symm ⟨x, (G.mem_neighborFinset v x).mpr hvx⟩
    have hxk : (eNbr k).val = x := by simp [k]
    have hne : (⟨k.val, by omega⟩ : Fin (t + 1)) ≠ lastIdx := by
      intro h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
    have hx_in : x ∈ S ⟨k.val, by omega⟩ := by
      have hsub := hnbr_in_S k
      rwa [hxk] at hsub
    exact Finset.disjoint_left.mp (hSdisj hne) hx_in hxS
  by_cases hv_Slast : v ∈ S lastIdx
  · let idxW' : Fin (t + 1) := ⟨idxW.val, by omega⟩
    have hw_SidxW : w ∈ S idxW' := by
      have h1 := hnbr_in_S idxW
      have h2 : (eNbr idxW).val = w := by simp [idxW]
      rwa [h2] at h1
    let T1 : Finset V := insert v ((S idxW').erase w)
    have hT1_ind : G.IsIndepSet (T1 : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb] at hab; exact (hab rfl).elim
      · rw [ha]
        rw [Finset.mem_coe, Finset.mem_erase] at hb
        intro hvb
        let k : Fin t := eNbr.symm ⟨b, (G.mem_neighborFinset v b).mpr hvb⟩
        have hbk : (eNbr k).val = b := by simp [k]
        have hkne : (⟨k.val, by omega⟩ : Fin (t + 1)) ≠ idxW' := by
          intro h
          have hkeq : k = idxW := Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) h)
          apply hb.1
          have hbw : (eNbr k).val = w := by rw [hkeq]; simp [idxW]
          exact hbk.symm.trans hbw
        have hb_in : b ∈ S ⟨k.val, by omega⟩ := by
          have hsub := hnbr_in_S k
          rwa [hbk] at hsub
        exact Finset.disjoint_left.mp (hSdisj hkne) hb_in hb.2
      · rw [hb]
        rw [Finset.mem_coe, Finset.mem_erase] at ha
        intro hab_v
        let k : Fin t := eNbr.symm ⟨a, (G.mem_neighborFinset v a).mpr hab_v.symm⟩
        have hak : (eNbr k).val = a := by simp [k]
        have hkne : (⟨k.val, by omega⟩ : Fin (t + 1)) ≠ idxW' := by
          intro h
          have hkeq : k = idxW := Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) h)
          apply ha.1
          have haw : (eNbr k).val = w := by rw [hkeq]; simp [idxW]
          exact hak.symm.trans haw
        have ha_in : a ∈ S ⟨k.val, by omega⟩ := by
          have hsub := hnbr_in_S k
          rwa [hak] at hsub
        exact Finset.disjoint_left.mp (hSdisj hkne) ha_in ha.2
      · rw [Finset.mem_coe, Finset.mem_erase] at ha hb
        exact (hSmax idxW').isIndepSet ha.2 hb.2 hab
    have hu_not_T1 : u ∉ T1 := by
      simp only [T1, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      refine ⟨huv, fun _ huS ↦ ?_⟩
      have hne : idxW' ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp only [idxW', lastIdx] at this; omega
      exact Finset.disjoint_left.mp (hSdisj hne) huS hu_Slast
    let A' : Fin (t + 1) → Finset V := fun i ↦
      if i = idxW' then T1
      else if h : i.val < t then {(eNbr ⟨i.val, h⟩).val}
      else {u}
    have hA'ind : ∀ i, G.IsIndepSet (A' i : Set V) := by
      intro i
      dsimp only [A']
      split_ifs
      · exact hT1_ind
      · simp
      · simp
    have hA'disj : Pairwise (Disjoint on A') := by
      intro i j hij
      dsimp only [Function.onFun, A']
      by_cases hi : i = idxW'
      · by_cases hj : j = idxW'
        · exact (hij (hi.trans hj.symm)).elim
        · subst hi
          rw [ite_eq_left rfl, ite_eq_right hj]
          split_ifs with hj2
          · rw [Finset.disjoint_singleton_right]
            intro hmem
            have hkne : (⟨j.val, by omega⟩ : Fin (t + 1)) ≠ idxW' := by
              intro h; exact hij (Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) h)).symm
            rcases Finset.mem_insert.mp hmem with hveq | hmem'
            · exact (G.ne_of_adj ((G.mem_neighborFinset v _).mp
                (eNbr ⟨j.val, hj2⟩).property)) hveq.symm
            · exact Finset.disjoint_left.mp (hSdisj hkne)
                (hnbr_in_S ⟨j.val, hj2⟩) (Finset.mem_of_mem_erase hmem')
          · rw [Finset.disjoint_singleton_right]
            exact hu_not_T1
      · by_cases hj : j = idxW'
        · subst hj
          rw [ite_eq_right hi, ite_eq_left rfl]
          split_ifs with hi2
          · rw [Finset.disjoint_singleton_left]
            intro hmem
            have hkne : (⟨i.val, by omega⟩ : Fin (t + 1)) ≠ idxW' := by
              intro h; exact hij (Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) h))
            rcases Finset.mem_insert.mp hmem with hveq | hmem'
            · exact (G.ne_of_adj ((G.mem_neighborFinset v _).mp
                (eNbr ⟨i.val, hi2⟩).property)) hveq.symm
            · exact Finset.disjoint_left.mp (hSdisj hkne)
                (hnbr_in_S ⟨i.val, hi2⟩) (Finset.mem_of_mem_erase hmem')
          · rw [Finset.disjoint_singleton_left]
            exact hu_not_T1
        · rw [ite_eq_right hi, ite_eq_right hj]
          split_ifs with hi2 hj2 hj3
          · rw [Finset.disjoint_singleton]
            intro heq
            exact hij (Fin.ext (congrArg (Fin.val : Fin t → ℕ) (eNbr.injective (Subtype.ext heq))))
          · rw [Finset.disjoint_singleton]
            rintro rfl
            exact hnot_vu ((G.mem_neighborFinset v _).mp (eNbr ⟨i.val, hi2⟩).property)
          · rw [Finset.disjoint_singleton]
            rintro rfl
            exact hnot_vu ((G.mem_neighborFinset v _).mp (eNbr ⟨j.val, hj3⟩).property)
          · exfalso; apply hij; apply Fin.ext; omega
    obtain ⟨R, hRmax, hRdisj, hRsub⟩ := hWt1.2.2 A' hA'ind hA'disj
    have hu_Rlast : u ∈ R lastIdx := by
      have hsub := hRsub lastIdx
      have hne : lastIdx ≠ idxW' := by
        intro h; have := congrArg Fin.val h; dsimp only [lastIdx, idxW'] at this; omega
      dsimp only [A', lastIdx] at hsub
      rw [ite_eq_right hne, dite_eq_right (fun h ↦ (lt_irrefl _ h).elim)] at hsub
      exact Finset.singleton_subset_iff.mp hsub
    have hv_RidxW : v ∈ R idxW' := by
      have hsub := hRsub idxW'
      dsimp only [A'] at hsub
      rw [ite_eq_left rfl] at hsub
      exact hsub (Finset.mem_insert_self v _)
    have hv_not_Rlast : v ∉ R lastIdx := by
      have hne : idxW' ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp only [idxW', lastIdx] at this; omega
      exact Finset.disjoint_left.mp (hRdisj hne) hv_RidxW
    have hno_nbr_Rlast : ∀ x, G.Adj v x → x ∉ R lastIdx := by
      intro x hvx hxR
      let k : Fin t := eNbr.symm ⟨x, (G.mem_neighborFinset v x).mpr hvx⟩
      have hxk : (eNbr k).val = x := by simp [k]
      by_cases hkx : (⟨k.val, by omega⟩ : Fin (t + 1)) = idxW'
      · have hkeq : k = idxW := Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) hkx)
        have hxw : x = w := hxk.symm.trans (by rw [hkeq]; simp [idxW])
        subst hxw
        exact (hRmax lastIdx).isIndepSet hu_Rlast hxR hwu.ne.symm hwu.symm
      · have hsub := hRsub ⟨k.val, by omega⟩
        dsimp only [A'] at hsub
        rw [ite_eq_right hkx, dite_eq_left k.isLt] at hsub
        have hne : (⟨k.val, by omega⟩ : Fin (t + 1)) ≠ lastIdx := by
          intro h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
        have hx_in : x ∈ R ⟨k.val, by omega⟩ := by
          have hsub' := Finset.singleton_subset_iff.mp hsub
          rwa [hxk] at hsub'
        exact Finset.disjoint_left.mp (hRdisj hne) hx_in hxR
    have hins_ind : G.IsIndepSet ((insert v (R lastIdx) : Finset V) : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact fun hvb ↦ hno_nbr_Rlast b hvb hb
      · exact fun hab_v ↦ hno_nbr_Rlast a hab_v.symm ha
      · exact (hRmax lastIdx).isIndepSet ha hb hab
    have hle := hins_ind.card_le_indepNum
    rw [Finset.card_insert_of_notMem hv_not_Rlast, (hRmax lastIdx).card_eq] at hle
    omega
  · have hins_ind : G.IsIndepSet ((insert v (S lastIdx) : Finset V) : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact fun hvb ↦ hno_nbr_in_Slast b hvb hb
      · exact fun hab_v ↦ hno_nbr_in_Slast a hab_v.symm ha
      · exact (hSmax lastIdx).isIndepSet ha hb hab
    have hle := hins_ind.card_le_indepNum
    rw [Finset.card_insert_of_notMem hv_Slast, (hSmax lastIdx).card_eq] at hle
    omega

/-- **Single-vertex localization stability**: If $G \in \mathbf{W}_p$ and $\alpha(G) > 1$, then
$G_x \in \mathbf{W}_p$ for every $x \in V(G)$. -/
theorem IsWpGraph.localizeVertex [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hG : G.IsWpGraph p) (hα : 1 < G.indepNum) (x : V) :
    (G.localizeVertex x).IsWpGraph p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hG.nonempty
  have hwc : G.IsWellCovered :=
    (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl hG.one_le)
  obtain ⟨hwc_x, hα_x⟩ := (isWellCovered_iff_forall_localizeVertex hα).mp hwc x
  have hne_x : Nonempty {y : V // y ∈ (G.closedNeighborSet x)ᶜ} := by
    obtain ⟨M, hM⟩ := (G.localizeVertex x).maximumIndepSet_exists
    have hMpos : 0 < M.card := by
      rw [maximumIndepSet_card_eq_indepNum M hM, hα_x]
      omega
    obtain ⟨y, _⟩ := Finset.card_pos.mp hMpos
    exact ⟨y⟩
  by_cases hp1 : p = 1
  · subst hp1
    exact (isWpGraph_one_iff_isWellCovered (G.localizeVertex x)).mpr hwc_x
  · have hp2 : 2 ≤ p := by have := hG.one_le; omega
    have hcard_x : p ≤ Nat.card {y : V // y ∈ (G.closedNeighborSet x)ᶜ} := by
      by_contra hlt
      have hle_p1 : Nat.card {y : V // y ∈ (G.closedNeighborSet x)ᶜ} ≤ p - 1 := by omega
      let Sx : Finset V :=
        (Finset.univ : Finset {y : V // y ∈ (G.closedNeighborSet x)ᶜ}).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hx_not_Sx : x ∉ Sx := by
        simp only [Sx, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro u _ hux
        exact u.property ((G.mem_closedNeighborSet _ _).mpr (Or.inl hux))
      have hSx_card : Sx.card ≤ p - 1 := by
        rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact hle_p1
      have hrem_ge : p - 1 - Sx.card ≤ ((Finset.univ.erase x) \ Sx).card := by
        have hsub : Sx ⊆ Finset.univ.erase x := fun y hy ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hx_not_Sx (h ▸ hy), Finset.mem_univ y⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, ← Nat.card_eq_fintype_card]
        have := hG.le_natCard
        omega
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hrem_ge
      let A : Finset V := Sx ∪ B
      have hdisj_AB : Disjoint Sx B := Finset.disjoint_left.mpr fun y hyS hyB ↦
        (Finset.mem_sdiff.mp (hB_sub hyB)).2 hyS
      have hA_card : A.card = p - 1 := by
        rw [Finset.card_union_of_disjoint hdisj_AB, hB_card]
        omega
      have hx_not_A : x ∉ A := by
        rw [Finset.mem_union, not_or]
        exact ⟨hx_not_Sx,
          fun hxB ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB_sub hxB)).1).1 rfl⟩
      obtain ⟨hwc_A, hα_A⟩ := hG.deleteVertices_isWellCovered_of_card hp2 A hA_card
      obtain ⟨hwc_Ax, hα_Ax⟩ :=
        (isWellCovered_iff_forall_localizeVertex
          (by omega : 1 < (G.deleteVertices (A : Set V)).indepNum)).mp hwc_A ⟨x, hx_not_A⟩
      let eIso := G.localizeDeleteVerticesIso (A : Set V) hx_not_A
      have hα_iso : ((G.localizeVertex x).deleteVertices
          {y : {z : V // z ∈ (G.closedNeighborSet x)ᶜ} | y.val ∈ (A : Set V)}).indepNum =
          G.indepNum - 1 := by
        rw [← ((G.deleteVertices (A : Set V)).localizeVertex ⟨x, hx_not_A⟩).indepNum_congr eIso,
          hα_Ax, hα_A]
      let delSet : Set {z : V // z ∈ (G.closedNeighborSet x)ᶜ} :=
        {y | y.val ∈ (A : Set V)}
      have hemp_del : IsEmpty (delSetᶜ : Set _) := by
        refine ⟨fun y ↦ y.property ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y.val, Finset.mem_univ y.val, rfl⟩)
      have hα0 : ((G.localizeVertex x).deleteVertices delSet).indepNum = 0 := by
        have : IsEmpty (delSetᶜ : Set _) := hemp_del
        obtain ⟨N, hN⟩ := ((G.localizeVertex x).deleteVertices delSet).maximumIndepSet_exists
        rw [← maximumIndepSet_card_eq_indepNum N hN]
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty N)
      dsimp only [delSet] at hα0
      omega
    rw [isWpGraph_iff_forall_deleteVertices_card (G.localizeVertex x) hp2 (by omega)]
    intro B hBcard
    let A : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hA_card : A.card = p - 1 := by rw [Finset.card_map, hBcard]
    have hx_not_A : x ∉ A := by
      simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro u _ hux
      exact u.property ((G.mem_closedNeighborSet _ _).mpr (Or.inl hux))
    obtain ⟨hwc_A, hα_A⟩ := hG.deleteVertices_isWellCovered_of_card hp2 A hA_card
    obtain ⟨hwc_Ax, hα_Ax⟩ :=
      (isWellCovered_iff_forall_localizeVertex
        (by omega : 1 < (G.deleteVertices (A : Set V)).indepNum)).mp hwc_A ⟨x, hx_not_A⟩
    let eIso := G.localizeDeleteVerticesIso (A : Set V) hx_not_A
    let eSet : (G.localizeVertex x).deleteVertices
        {y : {z : V // z ∈ (G.closedNeighborSet x)ᶜ} | y.val ∈ (A : Set V)} ≃g
        (G.localizeVertex x).deleteVertices
          (B : Set {z : V // z ∈ (G.closedNeighborSet x)ᶜ}) :=
      { toFun := fun y ↦
          ⟨y.val, fun hyB ↦ y.property (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y.val, hyB, rfl⟩))⟩
        invFun := fun y ↦ ⟨y.val, fun hyA ↦ by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hyA) with ⟨u, huB, huy⟩
          exact y.property (Subtype.ext huy ▸ huB)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let hfull : ((G.deleteVertices (A : Set V)).localizeVertex ⟨x, hx_not_A⟩) ≃g
        (G.localizeVertex x).deleteVertices
          (B : Set {z : V // z ∈ (G.closedNeighborSet x)ᶜ}) :=
      eIso.trans eSet
    refine ⟨hfull.isWellCovered_iff.mp hwc_Ax, ?_⟩
    rw [← ((G.deleteVertices (A : Set V)).localizeVertex ⟨x, hx_not_A⟩).indepNum_congr hfull,
      hα_Ax, hα_A, hα_x]

/-- **Independent-set localization stability**: If $G \in \mathbf{W}_p$ and $S$ is an independent
set with $|S| < \alpha(G)$, then $G_S \in \mathbf{W}_p$ and $\alpha(G_S) + |S| = \alpha(G)$. -/
theorem IsWpGraph.localize [Finite V] {G : SimpleGraph V} {p : ℕ} (hG : G.IsWpGraph p) :
    ∀ {S : Finset V}, G.IsIndepSet (S : Set V) → S.card < G.indepNum →
      (G.localize (S : Set V)).IsWpGraph p ∧
        (G.localize (S : Set V)).indepNum + S.card = G.indepNum := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    let eEmpty : G.localize ((∅ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨(eEmpty.isWpGraph_iff p).mpr hG, ?_⟩
    rw [Finset.card_empty, add_zero]
    exact (G.localize ((∅ : Finset V) : Set V)).indepNum_congr eEmpty
  | @insert v S' hvS' ih =>
    intro hSind hScard
    have hS'ind : G.IsIndepSet (S' : Set V) :=
      hSind.mono (Finset.coe_subset.mpr (Finset.subset_insert v S'))
    have hS'lt : S'.card < G.indepNum := by
      rw [Finset.card_insert_of_notMem hvS'] at hScard
      omega
    obtain ⟨hWp_S', hα_S'⟩ := ih hS'ind hS'lt
    have hv_loc : v ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ := by
      simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Finset.mem_coe, not_or, not_exists,
        not_and]
      refine ⟨hvS', fun u huS' huv ↦ ?_⟩
      have hne : u ≠ v := fun h ↦ hvS' (h ▸ huS')
      exact hSind (Finset.mem_coe.mpr (Finset.mem_insert_of_mem huS'))
        (Finset.mem_coe.mpr (Finset.mem_insert_self v S')) hne huv
    have hα_S'_gt1 : 1 < (G.localize (S' : Set V)).indepNum := by
      rw [Finset.card_insert_of_notMem hvS'] at hScard
      omega
    have hWp_v : ((G.localize (S' : Set V)).localizeVertex ⟨v, hv_loc⟩).IsWpGraph p :=
      hWp_S'.localizeVertex hα_S'_gt1 ⟨v, hv_loc⟩
    have : Nonempty {x : V // x ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ} := hWp_S'.nonempty
    have hwc_S' : (G.localize (S' : Set V)).IsWellCovered :=
      (isWpGraph_one_iff_isWellCovered (G.localize (S' : Set V))).mp
        (hWp_S'.anti le_rfl hWp_S'.one_le)
    obtain ⟨_, hα_v⟩ := (isWellCovered_iff_forall_localizeVertex hα_S'_gt1).mp hwc_S' ⟨v, hv_loc⟩
    have hdisj : Disjoint (G.setClosedNeighborSet (S' : Set V)) ({v} : Set V) :=
      Set.disjoint_singleton_right.mpr hv_loc
    have hset_eq : (S' : Set V) ∪ ({v} : Set V) = ((insert v S' : Finset V) : Set V) := by
      ext x; simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_insert]
      tauto
    let eSingleton : (G.localize (S' : Set V)).localize ({⟨v, hv_loc⟩} :
        Set {y : V // y ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ}) ≃g
        (G.localize (S' : Set V)).localize
          {x : {y : V // y ∈ (G.setClosedNeighborSet (S' : Set V))ᶜ} | x.val ∈ ({v} : Set V)} :=
      { toFun := fun x ↦ ⟨x.val, by
          have hx := x.property
          simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_singleton_iff,
            Subtype.ext_iff, Set.mem_ofPred_eq, comap_adj,
            Function.Embedding.coe_subtype] at hx ⊢
          exact hx⟩
        invFun := fun x ↦ ⟨x.val, by
          have hx := x.property
          simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_singleton_iff,
            Subtype.ext_iff, Set.mem_ofPred_eq, comap_adj,
            Function.Embedding.coe_subtype] at hx ⊢
          exact hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eTail : G.localize ((S' : Set V) ∪ ({v} : Set V)) ≃g
        G.localize ((insert v S' : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.val, by
          have hx := x.property; simp only [Set.mem_compl_iff] at hx ⊢; rwa [← hset_eq]⟩
        invFun := fun x ↦ ⟨x.val, by
          have hx := x.property; simp only [Set.mem_compl_iff] at hx ⊢; rwa [hset_eq]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eStep : ((G.localize (S' : Set V)).localizeVertex ⟨v, hv_loc⟩) ≃g
        G.localize ((insert v S' : Finset V) : Set V) :=
      (localizeVertexIsoLocalizeSingleton (G.localize (S' : Set V)) ⟨v, hv_loc⟩).trans
        (eSingleton.trans ((localizeCommIso hdisj).trans eTail))
    refine ⟨(eStep.isWpGraph_iff p).mp hWp_v, ?_⟩
    rw [← ((G.localize (S' : Set V)).localizeVertex ⟨v, hv_loc⟩).indepNum_congr eStep,
      hα_v, Finset.card_insert_of_notMem hvS']
    omega

/-- **Disjoint extension of non-maximum independent sets**: If $G \in \mathbf{W}_p$ and $A$ is a
non-maximum independent set, there exist $p$ pairwise disjoint independent sets $B_1, \ldots, B_p$
disjoint from $A$ such that each $A \cup B_i$ is a maximum independent set of $G$. -/
theorem IsWpGraph.exists_pairwiseDisjoint_sup_isNIndepSet [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {p : ℕ}
    (hG : G.IsWpGraph p) {A : Finset V} (hAind : G.IsIndepSet (A : Set V))
    (hAlt : A.card < G.indepNum) :
    ∃ B : Fin p → Finset V,
      Pairwise (Disjoint on B) ∧
      (∀ i, Disjoint A (B i) ∧ G.IsNIndepSet G.indepNum (A ∪ B i)) := by
  classical
  obtain ⟨hWp_loc, hα_loc⟩ := hG.localize hAind hAlt
  obtain ⟨S, hSmax, hSdisj, -⟩ :=
    hWp_loc.2.2 (fun _ ↦ ∅) (fun _ ↦ by simp) (fun _ _ _ ↦ Finset.disjoint_empty_left _)
  let emb : {x : V // x ∈ (G.setClosedNeighborSet (A : Set V))ᶜ} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let B : Fin p → Finset V := fun i ↦ (S i).map emb
  refine ⟨B, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B, Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨u, hu, rfl⟩
    rcases hx2 with ⟨w, hw, hw_eq⟩
    exact Finset.disjoint_left.mp (hSdisj hij) hu
      (Subtype.ext (hw_eq.symm : u.val = w.val) ▸ hw)
  · have hdisj_i : Disjoint A (B i) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [B, Finset.mem_map] at hxB
      rcases hxB with ⟨u, _, rfl⟩
      exact u.property ((G.mem_setClosedNeighborSet _ _).mpr (Or.inl hxA))
    refine ⟨hdisj_i, fun a ha b hb hab ↦ ?_, ?_⟩
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, B, Finset.coe_map,
        Set.mem_image] at ha hb
      rcases ha with haA | ⟨u, hu, rfl⟩ <;> rcases hb with hbA | ⟨w, hw, rfl⟩
      · exact hAind haA hbA hab
      · intro h_aw
        exact w.property ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨a, haA, h_aw⟩))
      · intro h_ub
        exact u.property ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨b, hbA, h_ub.symm⟩))
      · exact (hSmax i).isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
    · rw [Finset.card_union_of_disjoint hdisj_i, Finset.card_map, (hSmax i).card_eq]
      omega

/-- **Disjoint maximum independent sets avoiding $A$**: If $G \in \mathbf{W}_p$ ($p \ge 2$) and $A$
is a non-maximum independent set, there exist $p - 1$ pairwise disjoint maximum independent sets
disjoint from $A$. -/
theorem IsWpGraph.exists_pairwiseDisjoint_disjoint_isNIndepSet [Finite V] {G : SimpleGraph V}
    {p : ℕ} (hp : 2 ≤ p) (hG : G.IsWpGraph p) {A : Finset V} (hAind : G.IsIndepSet (A : Set V))
    (hAlt : A.card < G.indepNum) :
    ∃ S : Fin (p - 1) → Finset V,
      (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
      Pairwise (Disjoint on S) ∧
      ∀ i, Disjoint A (S i) := by
  classical
  have : Nonempty V := hG.nonempty
  have hwc : G.IsWellCovered :=
    (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl hG.one_le)
  obtain ⟨M, hMmax, hAM⟩ :=
    (isWellCovered_iff_forall_exists_isMaximumIndepSet G).mp hwc A hAind
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hAM, maximumIndepSet_card_eq_indepNum M hMmax]
    omega : 0 < (M \ A).card)
  rcases Finset.mem_sdiff.mp hu with ⟨huM, huA⟩
  let lastIdx : Fin p := ⟨p - 1, by omega⟩
  let A' : Fin p → Finset V := fun i ↦
    if i.val = 0 then {u} else if i = lastIdx then A else ∅
  have hA'ind : ∀ i, G.IsIndepSet (A' i : Set V) := by
    intro i
    dsimp only [A']
    split_ifs
    · simp
    · exact hAind
    · simp
  have hA'disj : Pairwise (Disjoint on A') := by
    intro i j hij
    dsimp only [Function.onFun, A']
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact (hij (Fin.ext (hi0.trans hj0.symm))).elim
      · rw [ite_eq_left hi0, ite_eq_right hj0]
        split_ifs with hjL
        · exact Finset.disjoint_singleton_left.mpr huA
        · exact Finset.disjoint_empty_right _
    · rw [ite_eq_right hi0]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0]
        split_ifs with hiL
        · exact Finset.disjoint_singleton_right.mpr huA
        · exact Finset.disjoint_empty_left _
      · rw [ite_eq_right hj0]
        split_ifs with hiL hjL hjL2
        · exact (hij (hiL.trans hjL.symm)).elim
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
  obtain ⟨S', hS'max, hS'disj, hS'sub⟩ := hG.2.2 A' hA'ind hA'disj
  have hA_Slast : A ⊆ S' lastIdx := by
    have hsub := hS'sub lastIdx
    have hne0 : lastIdx.val ≠ 0 := by dsimp only [lastIdx]; omega
    dsimp only [A'] at hsub
    rw [ite_eq_right hne0, ite_eq_left rfl] at hsub
    exact hsub
  refine ⟨fun i ↦ S' ⟨i.val, by omega⟩, fun i ↦ hS'max _, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact hS'disj (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)))
  · have hne : (⟨i.val, by omega⟩ : Fin p) ≠ lastIdx := by
      intro h; have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega
    exact Finset.disjoint_of_subset_left hA_Slast (hS'disj hne).symm

/-- **Componentwise decomposition of $\mathbf{W}_p$**: A nonempty finite graph belongs to
$\mathbf{W}_p$ if and only if each of its connected components belongs to $\mathbf{W}_p$. -/
theorem isWpGraph_iff_forall_connectedComponent [Finite V] [Nonempty V] (G : SimpleGraph V)
    {p : ℕ} (hp : 1 ≤ p) :
    G.IsWpGraph p ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).IsWpGraph p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk (fun c ↦ ⟨c.out, c.out_eq⟩)
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hα_sum : G.indepNum = ∑ c : G.ConnectedComponent, (G.induce c.supp).indepNum := by
    refine le_antisymm ?_ ?_
    · obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
      rw [← maximumIndepSet_card_eq_indepNum M hM]
      have hpart : M.card = ∑ c : G.ConnectedComponent, (M.subtype (fun x ↦ x ∈ c.supp)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.card_subtype]
        congr 1; ext x; simp
      rw [hpart]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hind_c : (G.induce c.supp).IsIndepSet
          ((M.subtype (fun x ↦ x ∈ c.supp)) : Set {x : V // x ∈ c.supp}) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
        exact hM.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
      exact hind_c.card_le_indepNum
    · choose M_c hM_c using fun c : G.ConnectedComponent ↦
        (G.induce c.supp).maximumIndepSet_exists
      let M : Finset V := Finset.univ.biUnion fun c ↦
        (M_c c).map ⟨Subtype.val, Subtype.val_injective⟩
      have hMind : G.IsIndepSet (M : Set V) := by
        intro a ha b hb hab
        simp only [M, Finset.coe_biUnion, Finset.mem_univ, Finset.coe_map,
          Function.Embedding.coeFn_mk, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
          exists_prop, true_and] at ha hb
        rcases ha with ⟨c₁, u, hu, rfl⟩
        rcases hb with ⟨c₂, w, hw, rfl⟩
        by_cases hc : c₁ = c₂
        · subst hc
          exact (hM_c c₁).isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
        · intro hadj
          exact hc (u.property.symm.trans ((ConnectedComponent.sound
              (Adj.reachable hadj)).trans w.property))
      have hMcard : M.card = ∑ c : G.ConnectedComponent, (G.induce c.supp).indepNum := by
        rw [Finset.card_biUnion]
        · simp only [Finset.card_map, fun c ↦ maximumIndepSet_card_eq_indepNum (M_c c) (hM_c c)]
        · intro c₁ _ c₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
          rcases hx1 with ⟨u, _, rfl⟩
          rcases hx2 with ⟨w, _, hw_eq⟩
          exact hne (u.property.symm.trans
              ((congrArg G.connectedComponentMk hw_eq.symm).trans w.property))
      rw [← hMcard]
      exact hMind.card_le_indepNum
  constructor
  · intro hG c
    have hcard_c : p ≤ Nat.card c.supp := by
      have hα_pos : 1 ≤ (G.induce c.supp).indepNum := by
        obtain ⟨x, hx⟩ := c.nonempty_supp
        exact (by simp : (G.induce c.supp).IsIndepSet
          (({⟨x, hx⟩} : Finset {y : V // y ∈ c.supp}) : Set _)).card_le_indepNum
      have hmul := (hG.2.2 (fun _ ↦ ∅) (fun _ ↦ by simp)
        (fun _ _ _ ↦ Finset.disjoint_empty_left _))
      obtain ⟨S, hSmax, hSdisj, -⟩ := hmul
      have hcard_i : ∀ i : Fin p, ((S i).subtype (fun x ↦ x ∈ c.supp)).card =
          (G.induce c.supp).indepNum := by
        intro i
        have hle_d : ∀ d : G.ConnectedComponent,
            ((S i).subtype (fun x ↦ x ∈ d.supp)).card ≤ (G.induce d.supp).indepNum := by
          intro d
          have hind_d : (G.induce d.supp).IsIndepSet
              (((S i).subtype (fun x ↦ x ∈ d.supp)) : Set _) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
            exact (hSmax i).isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
          exact hind_d.card_le_indepNum
        have hpart : (S i).card =
            ∑ d : G.ConnectedComponent, ((S i).subtype (fun x ↦ x ∈ d.supp)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_subtype]
          congr 1; ext x; simp
        have hsum_eq : ∑ d : G.ConnectedComponent, ((S i).subtype (fun x ↦ x ∈ d.supp)).card =
            ∑ d : G.ConnectedComponent, (G.induce d.supp).indepNum := by
          rw [← hpart, (hSmax i).card_eq, hα_sum]
        by_contra hne_c
        have hlt_c : ((S i).subtype (fun x ↦ x ∈ c.supp)).card < (G.induce c.supp).indepNum :=
          Nat.lt_of_le_of_ne (hle_d c) hne_c
        have hsum_lt := Finset.sum_lt_sum (fun d _ ↦ hle_d d) ⟨c, Finset.mem_univ c, hlt_c⟩
        omega
      have huniv_le := Finset.card_le_univ
        (Finset.univ.biUnion fun i : Fin p ↦ (S i).subtype (fun x ↦ x ∈ c.supp))
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_subtype] at hx1 hx2
        exact Finset.disjoint_left.mp (hSdisj hij) hx1 hx2)] at huniv_le
      simp only [hcard_i, Finset.sum_const, Finset.card_univ, Nat.card_fin, smul_eq_mul,
        ← Nat.card_eq_fintype_card] at huniv_le
      nlinarith
    refine ⟨hp, hcard_c, fun A_c hAind hAdisj ↦ ?_⟩
    let A : Fin p → Finset V := fun i ↦
      (A_c i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hA_ind_G : ∀ i, G.IsIndepSet (A i : Set V) := by
      intro i a ha b hb hab
      simp only [A, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨w, hw, rfl⟩
      exact hAind i hu hw (fun h ↦ hab (congrArg Subtype.val h))
    have hA_disj_G : Pairwise (Disjoint on A) := by
      intro i j hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨u, hu, rfl⟩
      rcases hx2 with ⟨w, hw, hw_eq⟩
      exact Finset.disjoint_left.mp (hAdisj hij) hu (Subtype.ext (hw_eq.symm : u.val = w.val) ▸ hw)
    obtain ⟨S, hSmax, hSdisj, hSsub⟩ := hG.2.2 A hA_ind_G hA_disj_G
    refine ⟨fun i ↦ (S i).subtype (fun x ↦ x ∈ c.supp), fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
        exact (hSmax i).isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
      · have hle_d : ∀ d : G.ConnectedComponent,
            ((S i).subtype (fun x ↦ x ∈ d.supp)).card ≤ (G.induce d.supp).indepNum := by
          intro d
          have hind_d : (G.induce d.supp).IsIndepSet
              (((S i).subtype (fun x ↦ x ∈ d.supp)) : Set _) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
            exact (hSmax i).isIndepSet ha hb (fun h ↦ hab (Subtype.ext h))
          exact hind_d.card_le_indepNum
        have hpart : (S i).card =
            ∑ d : G.ConnectedComponent, ((S i).subtype (fun x ↦ x ∈ d.supp)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_subtype]
          congr 1; ext x; simp
        have hsum_eq : ∑ d : G.ConnectedComponent, ((S i).subtype (fun x ↦ x ∈ d.supp)).card =
            ∑ d : G.ConnectedComponent, (G.induce d.supp).indepNum := by
          rw [← hpart, (hSmax i).card_eq, hα_sum]
        by_contra hne_c
        have hlt_c : ((S i).subtype (fun x ↦ x ∈ c.supp)).card < (G.induce c.supp).indepNum :=
          Nat.lt_of_le_of_ne (hle_d c) hne_c
        have hsum_lt := Finset.sum_lt_sum (fun d _ ↦ hle_d d) ⟨c, Finset.mem_univ c, hlt_c⟩
        omega
    · rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_subtype] at hx1 hx2
      exact Finset.disjoint_left.mp (hSdisj hij) hx1 hx2
    · intro x hx
      rw [Finset.mem_subtype]
      exact hSsub i (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hc
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcardV : p ≤ Nat.card V := by
      have hle := (hc (G.connectedComponentMk v₀)).le_natCard
      have hemb : {x : V // x ∈ (G.connectedComponentMk v₀).supp} ↪ V :=
        ⟨Subtype.val, Subtype.val_injective⟩
      exact hle.trans (Nat.card_le_card_of_injective hemb.toFun hemb.inj')
    refine ⟨hp, hcardV, fun A hAind hAdisj ↦ ?_⟩
    choose S_c hS_c_max hS_c_disj hS_c_sub using fun c : G.ConnectedComponent ↦
      (hc c).2.2
        (fun i ↦ (A i).subtype (fun x ↦ x ∈ c.supp))
        (fun i a ha b hb hab ↦ by
          rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
          exact hAind i ha hb (fun h ↦ hab (Subtype.ext h)))
        (fun i j hij ↦ by
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_subtype] at hx1 hx2
          exact Finset.disjoint_left.mp (hAdisj hij) hx1 hx2)
    let S : Fin p → Finset V := fun i ↦
      Finset.univ.biUnion fun c ↦ (S_c c i).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨S, fun i ↦ ⟨fun a ha b hb hab ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i x hx ↦ ?_⟩
    · simp only [S, Finset.coe_biUnion, Finset.mem_univ, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
        exists_prop, true_and] at ha hb
      rcases ha with ⟨c₁, u, hu, rfl⟩
      rcases hb with ⟨c₂, w, hw, rfl⟩
      by_cases hceq : c₁ = c₂
      · subst hceq
        exact (hS_c_max c₁ i).isIndepSet hu hw (fun h ↦ hab (congrArg Subtype.val h))
      · intro hadj
        exact hceq (u.property.symm.trans ((ConnectedComponent.sound
            (Adj.reachable hadj)).trans w.property))
    · dsimp only [S]
      rw [Finset.card_biUnion]
      · simp only [Finset.card_map, fun c ↦ (hS_c_max c i).card_eq, hα_sum]
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨u, _, rfl⟩
        rcases hx2 with ⟨w, _, hw_eq⟩
        exact hne (u.property.symm.trans
            ((congrArg G.connectedComponentMk hw_eq.symm).trans w.property))
    · rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and] at hx1 hx2
      rcases hx1 with ⟨c₁, u, hu, rfl⟩
      rcases hx2 with ⟨c₂, w, hw, hw_eq⟩
      have hceq : c₁ = c₂ :=
        u.property.symm.trans ((congrArg G.connectedComponentMk hw_eq.symm).trans w.property)
      subst hceq
      exact Finset.disjoint_left.mp (hS_c_disj c₁ hij) hu
        (Subtype.ext (hw_eq.symm : u.val = w.val) ▸ hw)
    · simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and]
      refine ⟨G.connectedComponentMk x, ⟨x, rfl⟩, ?_, rfl⟩
      exact hS_c_sub (G.connectedComponentMk x) i (Finset.mem_subtype.mpr hx)


end OperationsAndComponents

end SimpleGraph
