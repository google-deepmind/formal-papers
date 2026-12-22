module

public import PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Swapping

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Mozhan Partitions: Shared Neighborhoods Lemma and Concrete Witnesses

Proof of Mozhan's Shared Neighborhoods Lemma (`MozhanPartition.shared_neighborhoods`) together
with concrete positive and negative witness instantiations on `K₉`, `K₈`, and `C₅ ∨ K₆`.

## Main declarations

- `SimpleGraph.MozhanPartition.shared_neighborhoods`: if `P` is a proper `t`-partition,
  `y ∈ P.partCompSet i \ {P.special}` is low, and `y` has a neighbor
  `z ∈ P.partCompSet j \ {P.special}` (`j ≠ i`), then
  `G.neighborSet P.special ∩ P.part j = G.neighborSet y ∩ P.part j`.
- `SimpleGraph.completeGraph_nine_isLowVertex`,
  `SimpleGraph.not_completeGraph_nine_isHighVertex`,
  `SimpleGraph.completeGraph_nine_isVertexCritical`,
  `SimpleGraph.completeGraph_nine_hasCranstonRabernProperty`,
  `SimpleGraph.not_copy_k3JoinE6_completeGraph_eight`,
  `SimpleGraph.cycleGraph_five_join_completeGraph_six_mixed`.

## References

* Rachel Galindo, Jessica McDonald, *On graphs with chromatic number and maximum degree both
  equal to nine*, arXiv:2408.12693 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. The Shared Neighborhoods Lemma -/

section SharedNeighborhoods

variable {V : Type*} {G : SimpleGraph V} {k p : ℕ} {t : Fin p → ℕ}

private lemma mem_of_walk_closedN {W : Type*} {H : SimpleGraph W} {S : Set W}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {a b : W} (q : H.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction q with
  | nil => exact ha
  | @cons u v _ huv _ ih => exact ih (hclosed u ha v huv)

private lemma cycleGraph_induce_compl_connected (n : ℕ) (i₀ : Fin (n + 3)) :
    ((cycleGraph (n + 3)).induce ({i₀}ᶜ : Set (Fin (n + 3)))).Connected := by
  let H := (cycleGraph (n + 3)).induce ({i₀}ᶜ : Set (Fin (n + 3)))
  let step : Fin (n + 2) → ({i₀}ᶜ : Set (Fin (n + 3))) := fun r ↦
    ⟨i₀ + ⟨r.val + 1, by omega⟩, fun heq ↦ by
      have hval := congrArg Fin.val (sub_eq_zero.mpr heq)
      rw [add_sub_cancel_left] at hval
      simp only [Fin.val_zero] at hval
      omega⟩
  have hadj_step : ∀ r : ℕ, (hr : r + 1 < n + 2) →
      H.Adj (step ⟨r, Nat.lt_of_succ_lt hr⟩) (step ⟨r + 1, hr⟩) := by
    intro r hr
    change (cycleGraph (n + 3)).Adj (i₀ + ⟨r + 1, by omega⟩) (i₀ + ⟨r + 1 + 1, by omega⟩)
    rw [cycleGraph_adj]
    right
    ext
    simp only [add_sub_add_left_eq_sub, Fin.val_one' (n + 3)]
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3),
      Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
    simp
  have hreach0 : ∀ r : Fin (n + 2), H.Reachable (step ⟨0, by omega⟩) (step r) := by
    rintro ⟨r, hr⟩
    induction r with
    | zero => exact Reachable.refl _
    | succ r ih =>
      exact (ih (Nat.lt_of_succ_lt hr)).trans (Adj.reachable (hadj_step r hr))
  have hsurj : Function.Surjective step := by
    rintro ⟨x, hx⟩
    have hne : x ≠ i₀ := hx
    have hpos : 0 < (x - i₀).val := by
      by_contra h0
      have h0' : (x - i₀).val = 0 := by omega
      exact hne (sub_eq_zero.mp (Fin.ext h0'))
    refine ⟨⟨(x - i₀).val - 1, by omega⟩, Subtype.ext ?_⟩
    change i₀ + ⟨(x - i₀).val - 1 + 1, by omega⟩ = x
    have hsub : (⟨(x - i₀).val - 1 + 1, by omega⟩ : Fin (n + 3)) = x - i₀ :=
      Fin.ext (by simp only; omega)
    rw [hsub, add_sub_cancel]
  have : Nonempty ({i₀}ᶜ : Set (Fin (n + 3))) := ⟨step ⟨0, by omega⟩⟩
  refine Connected.mk fun a b ↦ ?_
  obtain ⟨ra, rfl⟩ := hsurj a
  obtain ⟨rb, rfl⟩ := hsurj b
  exact (hreach0 ra).symm.trans (hreach0 rb)

private lemma partComp_isRegularOfDegree_two_of_two [Finite V] [DecidableRel G.Adj]
    (hG : G.IsVertexCritical k) (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (P : G.MozhanPartition t) (hopt : P.IsOptimal) (j : Fin p)
    [Fintype (P.partCompSet j)] (ht2 : t j = 2)
    (hdeg : G.partDegree P.special (P.part j) = 2) :
    (P.partComp j).IsRegularOfDegree 2 := by
  have := Fintype.ofFinite V
  rcases P.main_mozhan_lemma_three hG ht hsum hopt j (ht2 ▸ hdeg) with
    ⟨hcl, hcard⟩ | ⟨_, m, ⟨e⟩⟩
  · have h1 : (P.partCompSet j).ncard = #(P.partCompSet j).toFinset := by simp
    have h2 := Set.toFinset_card (P.partCompSet j)
    have h3 : Fintype.card (P.partCompSet j) = 3 := by omega
    have hcard_eq : Fintype.card (Fin 3) = Fintype.card (P.partCompSet j) := by simp [h3]
    let eqv := Fintype.equivOfCardEq hcard_eq
    let iso : (⊤ : SimpleGraph (Fin 3)) ≃g P.partComp j :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by
          simp only [top_adj, ne_eq]
          constructor
          · intro hab heq
            subst heq
            exact (P.partComp j).loopless.irrefl _ hab
          · intro hab
            exact hcl (eqv a).property (eqv b).property (fun h ↦ hab (eqv.injective
                (Subtype.ext h))) }
    have hdeg3 : ∀ x : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree x = 2 := by decide
    intro u
    obtain ⟨x, rfl⟩ := iso.surjective u
    rw [iso.degree_eq x, hdeg3]
  · intro u
    obtain ⟨x, rfl⟩ := e.surjective u
    rw [e.degree_eq x]
    exact cycleGraph_degree_three_le

private lemma partCompSet_sdiff_connected [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k)
    (Q : G.MozhanPartition t) (hopt : Q.IsOptimal) (j : Fin p)
    (hdeg : G.partDegree Q.special (Q.part j) = t j) :
    (G.induce (Q.partCompSet j \ {Q.special})).Connected := by
  classical
  rcases Q.main_mozhan_lemma_three hG ht hsum hopt j hdeg with
    ⟨hcl, hcard⟩ | ⟨_, m, ⟨e⟩⟩
  · have hne : Q.partCompSet j \ {Q.special} ≠ ∅ := by
      intro hemp
      have hsub : Q.partCompSet j ⊆ {Q.special} := Set.sdiff_eq_empty.mp hemp
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton Q.special)
      rw [Set.ncard_singleton, hcard] at hle
      have := ht j
      omega
    have hpos : 0 < (Q.partCompSet j \ {Q.special}).ncard :=
      Nat.pos_of_ne_zero fun h0 ↦ hne ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
    obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    let S : Set V := Q.partCompSet j \ {Q.special}
    have : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact Adj.reachable (hcl ha.1 hb.1 hab)
  · let v₀ : Fin (2 * m + 3) := e.symm ⟨Q.special, Q.special_mem_partCompSet j⟩
    have hconnC := cycleGraph_induce_compl_connected (2 * m) v₀
    have hne_univ : ∃ a b : Fin (2 * m + 3), a ≠ b :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by cases Fin.ext_iff.mp h⟩
    obtain ⟨a₀, b₀, hab₀⟩ := hne_univ
    have hne_v0 : ∃ c : Fin (2 * m + 3), c ≠ v₀ :=
      if h : a₀ = v₀ then ⟨b₀, fun h' ↦ hab₀ (h.trans h'.symm)⟩ else ⟨a₀, h⟩
    obtain ⟨c₀, hc₀⟩ := hne_v0
    let SQ : Set V := Q.partCompSet j \ {Q.special}
    have : Nonempty SQ :=
      ⟨⟨(e c₀).val, ⟨(e c₀).property, fun h ↦ hc₀ (by
        have h1 : e c₀ = ⟨Q.special, Q.special_mem_partCompSet j⟩ := Subtype.ext h
        exact (e.symm_apply_apply c₀).symm.trans (congrArg e.symm h1))⟩⟩⟩
    refine Connected.mk fun a b ↦ ?_
    have ha' : e.symm ⟨a.val, a.property.1⟩ ∈ ({v₀}ᶜ : Set (Fin (2 * m + 3))) :=
        fun h ↦ a.property.2 (by
      have h1 := congrArg e (Set.mem_singleton_iff.mp h)
      simp only [v₀, RelIso.apply_symm_apply] at h1
      exact congrArg Subtype.val h1)
    have hb' : e.symm ⟨b.val, b.property.1⟩ ∈ ({v₀}ᶜ : Set (Fin (2 * m + 3))) :=
        fun h ↦ b.property.2 (by
      have h1 := congrArg e (Set.mem_singleton_iff.mp h)
      simp only [v₀, RelIso.apply_symm_apply] at h1
      exact congrArg Subtype.val h1)
    obtain ⟨q⟩ := hconnC ⟨e.symm ⟨a.val, a.property.1⟩, ha'⟩ ⟨e.symm ⟨b.val, b.property.1⟩, hb'⟩
    let f : (cycleGraph (2 * m + 3)).induce ({v₀}ᶜ : Set (Fin (2 * m + 3))) →g
        G.induce (Q.partCompSet j \ {Q.special}) :=
      { toFun := fun x ↦ ⟨(e x.val).val, ⟨(e x.val).property, fun h ↦ x.property
          (Set.mem_singleton_iff.mpr (by
          have h1 : e x.val = ⟨Q.special, Q.special_mem_partCompSet j⟩ := Subtype.ext h
          exact (e.symm_apply_apply x.val).symm.trans (congrArg e.symm h1)))⟩⟩
        map_rel' := fun hadj ↦ e.map_rel_iff.mpr hadj }
    have ha_eq : f ⟨e.symm ⟨a.val, a.property.1⟩, ha'⟩ = a :=
      Subtype.ext (congrArg (fun x : Q.partCompSet j ↦ x.val)
          (e.apply_symm_apply ⟨a.val, a.property.1⟩))
    have hb_eq : f ⟨e.symm ⟨b.val, b.property.1⟩, hb'⟩ = b :=
      Subtype.ext (congrArg (fun x : Q.partCompSet j ↦ x.val)
          (e.apply_symm_apply ⟨b.val, b.property.1⟩))
    exact ⟨(q.map f).copy ha_eq hb_eq⟩

private lemma partCompSet_sdiff_subset_of_adj {Q₁ Q₂ : G.MozhanPartition t} {j : Fin p}
    (hconn : (G.induce (Q₁.partCompSet j \ {Q₁.special})).Connected)
    (hsub : Q₁.partCompSet j \ {Q₁.special} ⊆ Q₂.part j) {z₀ : V}
    (hz₀ : z₀ ∈ Q₁.partCompSet j \ {Q₁.special}) (hadj : G.Adj Q₂.special z₀) :
    Q₁.partCompSet j \ {Q₁.special} ⊆ Q₂.partCompSet j \ {Q₂.special} := by
  intro w hw
  have hz₀_comp₂ : z₀ ∈ Q₂.partCompSet j :=
    Q₂.mem_partCompSet_of_adj j (Q₂.special_mem_partCompSet j)
      (Set.mem_insert_of_mem Q₂.special (hsub hz₀)) hadj
  obtain ⟨q⟩ := hconn ⟨z₀, hz₀⟩ ⟨w, hw⟩
  let S₁ : Set V := Q₁.partCompSet j \ {Q₁.special}
  let T : Set S₁ := {x | x.val ∈ Q₂.partCompSet j}
  have hclosed : ∀ u ∈ T, ∀ x, (G.induce S₁).Adj u x → x ∈ T :=
    fun u hu x hux ↦
      Q₂.mem_partCompSet_of_adj j hu (Set.mem_insert_of_mem Q₂.special (hsub x.property)) hux
  exact ⟨mem_of_walk_closedN hclosed q hz₀_comp₂, Q₂.ne_special_of_mem_part (hsub hw)⟩

private lemma adj_special_iff_degree_sdiff_eq_one [DecidableRel G.Adj]
    (Q : G.MozhanPartition t) {j : Fin p} (SQ : Set V)
    (hSQ : SQ = Q.partCompSet j \ {Q.special})
    [Fintype (Q.partCompSet j)] [Fintype SQ]
    {w : V} (hw : w ∈ SQ)
    (hdeg2 : (Q.partComp j).degree ⟨w, (hSQ ▸ hw).1⟩ = 2) :
    G.Adj Q.special w ↔ (G.induce SQ).degree ⟨w, hw⟩ = 1 := by
  classical
  have mem_of_SQ : ∀ {u : V}, u ∈ SQ → u ∈ Q.partCompSet j ∧ u ≠ Q.special := fun {u} hu ↦ by
    rw [hSQ] at hu; exact hu
  have mem_SQ_of : ∀ {u : V}, u ∈ Q.partCompSet j → u ≠ Q.special → u ∈ SQ :=
    fun {u} h1 h2 ↦ by rw [hSQ]; exact ⟨h1, h2⟩
  let w₀ : Q.partCompSet j := ⟨w, (mem_of_SQ hw).1⟩
  let wS : SQ := ⟨w, hw⟩
  let v₀ : Q.partCompSet j := ⟨Q.special, Q.special_mem_partCompSet j⟩
  have hdeg_H : (Q.partComp j).degree w₀ = 2 := hdeg2
  rw [← (Q.partComp j).card_neighborSet_eq_degree w₀] at hdeg_H
  change G.Adj Q.special w ↔ (G.induce SQ).degree wS = 1
  rw [← (G.induce SQ).card_neighborSet_eq_degree wS]
  by_cases hadj : G.Adj Q.special w
  · let e : (Q.partComp j).neighborSet w₀ ≃ Option ((G.induce SQ).neighborSet wS) :=
      { toFun := fun ⟨⟨u, hu⟩, hwu⟩ ↦
          if huv : u = Q.special then none
          else some ⟨⟨u, mem_SQ_of hu huv⟩, hwu⟩
        invFun := fun o ↦ match o with
          | none => ⟨v₀, hadj.symm⟩
          | some ⟨⟨z, hz⟩, hwz⟩ => ⟨⟨z, (mem_of_SQ hz).1⟩, hwz⟩
        left_inv := fun ⟨⟨u, hu⟩, hwu⟩ ↦ by
          by_cases huv : u = Q.special
          · subst huv; simp [v₀]
          · simp [huv]
        right_inv := fun o ↦ by
          rcases o with _ | ⟨⟨z, hz⟩, hwz⟩
          · simp [v₀]
          · simp [(mem_of_SQ hz).2] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_option] at hcard
    have h1 : Fintype.card ((G.induce SQ).neighborSet wS) = 1 := by omega
    exact iff_of_true hadj h1
  · let e : (Q.partComp j).neighborSet w₀ ≃ (G.induce SQ).neighborSet wS :=
      { toFun := fun ⟨⟨u, hu⟩, hwu⟩ ↦
          ⟨⟨u, mem_SQ_of hu (fun h ↦ hadj (h ▸ hwu.symm))⟩, hwu⟩
        invFun := fun ⟨⟨z, hz⟩, hwz⟩ ↦ ⟨⟨z, (mem_of_SQ hz).1⟩, hwz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard := Fintype.card_congr e
    have h2 : Fintype.card ((G.induce SQ).neighborSet wS) = 2 := by omega
    exact iff_of_false hadj (by omega)

/-- **Mozhan's Shared Neighborhoods Lemma**: if `P` is proper, `y ∈ P.partCompSet i \ {P.special}`
is low in `G`, and `y` has a neighbor `z ∈ P.partCompSet j \ {P.special}` for some `j ≠ i`, then
`G.neighborSet P.special ∩ P.part j = G.neighborSet y ∩ P.part j`. -/
theorem MozhanPartition.shared_neighborhoods [Finite V] (hG : G.IsVertexCritical k)
    (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) (P : G.MozhanPartition t)
    (hprop : P.IsProper) {i j : Fin p} (hij : i ≠ j) {y z : V}
    (hy : y ∈ P.partCompSet i \ {P.special}) (hy_low : G.IsLowVertex y)
    (hz : z ∈ P.partCompSet j \ {P.special}) (hyz : G.Adj y z) :
    G.neighborSet P.special ∩ P.part j = G.neighborSet y ∩ P.part j := by
  have := Fintype.ofFinite V
  classical
  have hdeg_v : G.partDegree P.special (P.part j) = t j :=
    P.main_mozhan_lemma_two hG ht hsum hprop.isLowVertex j
  let P' := P.swapOfPartComp hG ht hsum hprop.isOptimal i
    (P.main_mozhan_lemma_two hG ht hsum hprop.isLowVertex i) hy
  have hP'_prop : P'.IsProper := P.swapping_is_proper hG ht hsum hprop i hy hy_low
  have hP'_part_j : P'.part j = P.part j :=
    P.swapOfPartComp_part_ne hG ht hsum hprop.isOptimal i
      (P.main_mozhan_lemma_two hG ht hsum hprop.isLowVertex i) hy hij.symm
  have hdeg_y' : G.partDegree P'.special (P'.part j) = t j :=
    P'.main_mozhan_lemma_two hG ht hsum hP'_prop.isLowVertex j
  have hdeg_y : G.partDegree y (P.part j) = t j := by
    simpa [P', hP'_part_j] using hdeg_y'
  let S : Set V := P.partCompSet j \ {P.special}
  let S' : Set V := P'.partCompSet j \ {P'.special}
  have hS_sub_part : S ⊆ P.part j := P.sdiff_singleton_partCompSet_subset j
  have hS'_sub_part : S' ⊆ P.part j := hP'_part_j ▸ P'.sdiff_singleton_partCompSet_subset j
  have hS_conn := partCompSet_sdiff_connected hG ht hsum P hprop.isOptimal j hdeg_v
  have hS'_conn := partCompSet_sdiff_connected hG ht hsum P' hP'_prop.isOptimal j hdeg_y'
  have hS_sub_S' : S ⊆ S' :=
    partCompSet_sdiff_subset_of_adj hS_conn (hP'_part_j ▸ hS_sub_part) hz hyz
  have hw₀_ne : (G.neighborSet P.special ∩ P.part j).ncard ≠ 0 := by
    rw [← partDegree_def, hdeg_v]
    have := ht j
    omega
  obtain ⟨w₀, hvw₀, hw₀_part⟩ := Set.nonempty_of_ncard_ne_zero hw₀_ne
  have hw₀_S : w₀ ∈ S :=
    ⟨P.mem_partCompSet_of_adj j (P.special_mem_partCompSet j)
      (Set.mem_insert_of_mem P.special hw₀_part) hvw₀, hvw₀.ne'⟩
  have hS'_sub_S : S' ⊆ S :=
    partCompSet_sdiff_subset_of_adj hS'_conn hS'_sub_part (hS_sub_S' hw₀_S) hvw₀
  have hSS' : S = S' := Set.Subset.antisymm hS_sub_S' hS'_sub_S
  have hnbr_v_sub : G.neighborSet P.special ∩ P.part j ⊆ S := fun w ⟨hvw, hw_part⟩ ↦
    ⟨P.mem_partCompSet_of_adj j (P.special_mem_partCompSet j)
      (Set.mem_insert_of_mem P.special hw_part) hvw, hvw.ne'⟩
  have hnbr_y_sub : G.neighborSet y ∩ P.part j ⊆ S := fun w ⟨hyw, hw_part⟩ ↦ by
    rw [hSS']
    exact ⟨P'.mem_partCompSet_of_adj j (P'.special_mem_partCompSet j)
      (Set.mem_insert_of_mem P'.special (hP'_part_j ▸ hw_part)) hyw, hyw.ne'⟩
  rcases P.main_mozhan_lemma_three hG ht hsum hprop.isOptimal j hdeg_v with
    ⟨_, hcard⟩ | ⟨ht2, _, _⟩
  · have hins : insert P.special S = P.partCompSet j := by
      ext w
      simp only [S, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hw, _⟩)
        · exact P.special_mem_partCompSet j
        · exact hw
      · intro hw
        by_cases hwv : w = P.special
        · exact Or.inl hwv
        · exact Or.inr ⟨hw, hwv⟩
    have hnot : P.special ∉ S := fun h ↦ h.2 rfl
    have hS_card : S.ncard = t j := by
      have hnc := Set.ncard_insert_of_notMem hnot (Set.toFinite S)
      rw [hins, hcard] at hnc
      omega
    have hL : G.neighborSet P.special ∩ P.part j = S :=
      Set.eq_of_subset_of_ncard_le hnbr_v_sub
        (by rw [← partDegree_def, hdeg_v, hS_card]) (Set.toFinite S)
    have hR : G.neighborSet y ∩ P.part j = S :=
      Set.eq_of_subset_of_ncard_le hnbr_y_sub
        (by rw [← partDegree_def, hdeg_y, hS_card]) (Set.toFinite S)
    exact hL.trans hR.symm
  · have hreg : (P.partComp j).IsRegularOfDegree 2 :=
      partComp_isRegularOfDegree_two_of_two hG ht hsum P hprop.isOptimal j ht2 (ht2 ▸ hdeg_v)
    have hreg' : (P'.partComp j).IsRegularOfDegree 2 :=
      partComp_isRegularOfDegree_two_of_two hG ht hsum P' hP'_prop.isOptimal j ht2 (ht2 ▸ hdeg_y')
    have hdeg_induce_eq : ∀ {w : V} (hw : w ∈ S),
        (G.induce S).degree ⟨w, hw⟩ = (G.induce S').degree ⟨w, hSS' ▸ hw⟩ := by
      intro w hw
      let iso : G.induce S ≃g G.induce S' :=
        { toFun := fun x ↦ ⟨x.val, hSS' ▸ x.property⟩
          invFun := fun x ↦ ⟨x.val, hSS'.symm ▸ x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact (iso.degree_eq ⟨w, hw⟩).symm
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet]
    by_cases hw : w ∈ S
    · have hw' : w ∈ S' := hSS' ▸ hw
      have h1 : G.Adj P.special w ↔ (G.induce S).degree ⟨w, hw⟩ = 1 :=
        adj_special_iff_degree_sdiff_eq_one P S rfl hw (hreg ⟨w, hw.1⟩)
      have h2 : G.Adj P'.special w ↔ (G.induce S').degree ⟨w, hw'⟩ = 1 :=
        adj_special_iff_degree_sdiff_eq_one P' S' rfl hw' (hreg' ⟨w, hw'.1⟩)
      have hy_sp : P'.special = y := rfl
      rw [h1, hdeg_induce_eq hw, ← h2, hy_sp]
    · refine ⟨fun h ↦ absurd (hnbr_v_sub h) hw, fun h ↦ absurd (hnbr_y_sub h) hw⟩

end SharedNeighborhoods

/-! ### 2. Concrete Non-Vacuity and Tightness Witnesses -/

section Witnesses

/-- Every vertex of the complete graph `K₉` is low (`IsLowVertex`). -/
theorem completeGraph_nine_isLowVertex (u : Fin 9) :
    (⊤ : SimpleGraph (Fin 9)).IsLowVertex u := by
  rw [isLowVertex_iff_degree_lt_chromaticNumber, chromaticNumber_top]
  fin_cases u <;> decide

/-- No vertex of `K₉` is high (`¬ IsHighVertex`). -/
theorem not_completeGraph_nine_isHighVertex (u : Fin 9) :
    ¬ (⊤ : SimpleGraph (Fin 9)).IsHighVertex u :=
  not_isHighVertex_iff_isLowVertex.mpr (completeGraph_nine_isLowVertex u)

/-- The complete graph `K₉` is `9`-vertex-critical. -/
theorem completeGraph_nine_isVertexCritical :
    (⊤ : SimpleGraph (Fin 9)).IsVertexCritical 9 := by
  refine ⟨by simp [chromaticNumber_top], fun v ↦ ?_⟩
  have hcol : ((⊤ : SimpleGraph (Fin 9)).induce ({v}ᶜ : Set (Fin 9))).Colorable 8 := by
    refine ⟨Coloring.mk (fun x ↦
      ⟨x.val.val - if v.val < x.val.val then 1 else 0, by
        have hlt := x.val.isLt
        have hne : x.val.val ≠ v.val := fun h ↦ x.property (Fin.ext h)
        split_ifs <;> omega⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab hEq
    have hab' : a ≠ b := hab
    have ha' : a.val ≠ v.val := fun h ↦ ha (Fin.ext h)
    have hb' : b.val ≠ v.val := fun h ↦ hb (Fin.ext h)
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have hval : a.val - (if v.val < a.val then 1 else 0) =
        b.val - (if v.val < b.val then 1 else 0) := congrArg Fin.val hEq
    split_ifs at hval <;> exact absurd (Fin.ext (by omega)) hab'
  exact hcol.chromaticNumber_le.trans_lt (by decide)

/-- The complete graph `K₉` satisfies `HasCranstonRabernProperty` (vacuously in its `maxDegree = 9`
premise since `Δ(K₉) = 8`). -/
theorem completeGraph_nine_hasCranstonRabernProperty :
    (⊤ : SimpleGraph (Fin 9)).HasCranstonRabernProperty := by
  rw [hasCranstonRabernProperty_iff]
  intro _ hΔ
  have hΔ8 : (⊤ : SimpleGraph (Fin 9)).maxDegree = 8 := by decide
  omega

/-- `K₃ ∨ E₆` (`k3JoinE6`) does not embed into `K₈`. -/
theorem not_copy_k3JoinE6_completeGraph_eight :
    ¬ (k3JoinE6 ⊑ (⊤ : SimpleGraph (Fin 8))) := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp at hle

/-- In the join `C₅ ∨ K₆` (`χ = 9`), vertices in `C₅` are low (`degree = 8`) while vertices in `K₆`
are high (`degree = 10`). -/
theorem cycleGraph_five_join_completeGraph_six_mixed :
    ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).IsLowVertex (.inl 0) ∧
    ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).IsHighVertex (.inr 0) := by
  have hchi : ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).chromaticNumber = 9 := by
    have hcol : ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).Colorable 9 := by
      let cC : (cycleGraph 5).Coloring (Fin 3) :=
        Coloring.mk (fun i ↦ match i with
          | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2) (by decide)
      refine ⟨Coloring.mk (fun x ↦ match x with
        | .inl i => ⟨(cC i).val, by omega⟩
        | .inr j => ⟨3 + j.val, by omega⟩) ?_⟩
      rintro (a | a) (b | b) hab hEq
      · exact cC.valid hab (Fin.ext (by simp at hEq; omega))
      · simp at hEq; omega
      · simp at hEq; omega
      · rw [join_adj] at hab
        rcases hab with ⟨_, _, h, _⟩ | ⟨u, w, hu, hw, huv⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
        · cases h
        · cases hu; cases hw
          exact huv (Fin.ext (by simp at hEq; omega))
        · cases h
        · cases h
    refine le_antisymm (by simpa using hcol.chromaticNumber_le) ?_
    by_contra hlt; push Not at hlt
    have hlt' : ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).chromaticNumber <
        ((8 : ℕ) : ℕ∞) + 1 := hlt
    rw [ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt'
    obtain ⟨c⟩ := hlt'
    have hinj : Function.Injective (fun j : Fin 6 ↦ c (.inr j)) := fun i j hij ↦ by
      by_contra hne
      exact c.valid (show ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).Adj (.inr i) (.inr j)
        from hne) hij
    let usedK : Finset (Fin 8) := Finset.univ.image fun j : Fin 6 ↦ c (.inr j)
    have hle6 : 6 ≤ #usedK := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub2 : #(Finset.univ \ usedK) ≤ 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedK)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hcC : (cycleGraph 5).Colorable 2 := by
      have hex : ∃ f : Fin 5 → Fin 2, ∀ a b : Fin 5, (cycleGraph 5).Adj a b → f a ≠ f b := by
        let rem := (Finset.univ \ usedK).sort (· ≤ ·)
        have hrem_len : rem.length ≤ 2 := by simpa [rem] using hsub2
        refine ⟨fun i ↦ ⟨rem.idxOf (c (.inl i)), ?_⟩, fun a b hab hEq ↦ ?_⟩
        · have hmem_sdiff : c (.inl i) ∈ Finset.univ \ usedK := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            exact c.valid (show ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).Adj
              (.inl i) (.inr j) from trivial) hj.symm
          have hmem_rem : c (.inl i) ∈ rem := (Finset.mem_sort (· ≤ ·)).mpr hmem_sdiff
          exact (List.idxOf_lt_length_iff.mpr hmem_rem).trans_le hrem_len
        · have hmem_a : c (.inl a) ∈ rem := (Finset.mem_sort (· ≤ ·)).mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
              let ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
              c.valid (show ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).Adj
                (.inl a) (.inr j) from trivial) hj.symm⟩)
          have hinj_idx := (List.idxOf_inj hmem_a).mp (congrArg Fin.val hEq)
          exact c.valid (show ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).Adj
            (.inl a) (.inl b) from hab) hinj_idx
      obtain ⟨f, hf⟩ := hex
      exact ⟨Coloring.mk f (fun {a b} hab ↦ hf a b hab)⟩
    have hle2 := hcC.chromaticNumber_le
    have hnot2 : ¬ ((cycleGraph 5).chromaticNumber ≤ 2) := by
      intro h2
      obtain ⟨g⟩ := chromaticNumber_le_iff_colorable.mp h2
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      have h02 : g 0 = g 2 := by
        have h01 : g 0 ≠ g 1 := g.valid (by decide)
        have h12 : g 1 ≠ g 2 := g.valid (by decide)
        rcases hfin2 (g 0) with h0 | h0 <;> rcases hfin2 (g 1) with h1 | h1 <;>
          rcases hfin2 (g 2) with h2' | h2' <;> simp_all
      have h24 : g 2 = g 4 := by
        have h23 : g 2 ≠ g 3 := g.valid (by decide)
        have h34 : g 3 ≠ g 4 := g.valid (by decide)
        rcases hfin2 (g 2) with h2' | h2' <;> rcases hfin2 (g 3) with h3 | h3 <;>
          rcases hfin2 (g 4) with h4 | h4 <;> simp_all
      exact g.valid (show (cycleGraph 5).Adj 0 4 by decide) (h02.trans h24)
    exact hnot2 (by simpa using hle2)
  rw [isLowVertex_iff_degree_lt_chromaticNumber, isHighVertex_iff_chromaticNumber_le_degree, hchi]
  have hdeg_l : ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).degree (.inl 0) = 8 := by
    decide
  have hdeg_r : ((cycleGraph 5).join (⊤ : SimpleGraph (Fin 6))).degree (.inr 0) = 10 := by
    decide
  rw [hdeg_l, hdeg_r]
  exact ⟨by decide, by decide⟩

end Witnesses

end SimpleGraph
