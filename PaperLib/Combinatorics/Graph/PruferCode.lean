/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Prüfer Codes and Cayley's Formula

This module develops the Prüfer bijection between labeled trees `T : SimpleGraph (Fin (n + 2))`
(`T.IsTree`) and sequences `f : Fin n → Fin (n + 2)`, deduces the degree--multiplicity formula,
the explicit edge partition bijection into `n` leaf-deletion edges plus the final edge containing
`Fin.last (n + 1)`, and Cayley's enumeration formula `Fintype.card {T // T.IsTree} = (n + 2) ^ n`.

## Main declarations

* `SimpleGraph.pruferLeafSeq`, `SimpleGraph.pruferCode`, `SimpleGraph.pruferLastEdge`:
  deleted minimum-label leaves, Prüfer code neighbors, and the final remaining edge.
* `SimpleGraph.ofPruferCode`, `SimpleGraph.isTree_ofPruferCode`, `SimpleGraph.pruferEquiv`:
  inverse decoding and bijection `{T // T.IsTree} ≃ (Fin n → Fin (n + 2))`.
* `SimpleGraph.degree_eq_card_pruferCode_add_one`,
  `SimpleGraph.two_le_degree_iff_mem_range_pruferCode`: degree--multiplicity formula.
* `SimpleGraph.pruferEdgeEquiv`: edge partition `Fin n ⊕ Unit ≃ {e // e ∈ T.edgeSet}`.
* `SimpleGraph.card_isTree_fin_add_two`, `SimpleGraph.natCard_isTree_fin_add_two`:
  Cayley's formula `(n + 2) ^ n`.
* `SimpleGraph.pruferCode_pathGraph_three`, `SimpleGraph.not_isTree_bot_fin_three`,
  `SimpleGraph.not_isTree_cycleGraph_three`: positive and negative witnesses on `Fin 3`.
-/

public section

namespace SimpleGraph

section InducedTreeHelpers

private def IsLeafIn {V : Type*} (T : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∃! w, w ∈ S ∧ T.Adj v w

private lemma nonempty_of_card_two {α : Type*} {S : Finset α} (h : S.card = 2) : S.Nonempty :=
  Finset.card_pos.mp (h.symm ▸ Nat.zero_lt_two)

private lemma min'_congr {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : s.min' hs = t.min' ht := by subst h; rfl

private lemma max'_congr {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : s.max' hs = t.max' ht := by subst h; rfl

private lemma nat_down_ind {n : ℕ} {P : ∀ k, k ≤ n → Prop} (h0 : P n le_rfl)
    (hstep : ∀ k (hk : k < n), P (k + 1) hk → P k hk.le) : ∀ k (hk : k ≤ n), P k hk := by
  have hcast : ∀ {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n), a = b → P a ha → P b hb := by
    rintro a _ _ _ rfl h; exact h
  suffices ∀ d, d ≤ n → P (n - d) (Nat.sub_le n d) from
    fun k hk ↦ hcast _ hk (Nat.sub_sub_self hk) (this (n - k) (Nat.sub_le n k))
  intro d; induction d with
  | zero => exact fun _ ↦ h0
  | succ d ih => intro hd; exact hstep _ (by omega) (hcast (Nat.sub_le n d) (by omega) (by omega)
      (ih (by omega)))

private lemma isLeafIn_iff_degree_induce_eq_one {V : Type*} {T : SimpleGraph V} {S : Finset V}
    {v : V} (hv : v ∈ S) [Fintype ↑((T.induce (S : Set V)).neighborSet ⟨v, hv⟩)] :
    IsLeafIn T S v ↔ (T.induce (S : Set V)).degree ⟨v, hv⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  exact ⟨fun ⟨_, w, ⟨hwS, hvw⟩, hu⟩ ↦ ⟨⟨w, hwS⟩, hvw, fun u h ↦ Subtype.ext (hu u.val ⟨u.property,
    h⟩)⟩,
    fun ⟨w, hvw, hu⟩ ↦ ⟨hv, w.val, ⟨w.property, hvw⟩, fun u h ↦ congrArg Subtype.val (hu ⟨u,
      h.1⟩ h.2)⟩⟩

private lemma isLeafIn_iff_card_filter_eq_one {V : Type*} {T : SimpleGraph V} {S : Finset V}
    {v : V} (hv : v ∈ S) [DecidablePred (T.Adj v)] :
    IsLeafIn T S v ↔ (S.filter (T.Adj v)).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨fun ⟨_, w, hw, hu⟩ ↦ ⟨w, Finset.ext fun u ↦ by
      simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨hu u, (· ▸ hw)⟩⟩,
    fun ⟨w, hf⟩ ↦ ⟨hv, w, Finset.mem_filter.mp (hf ▸ Finset.mem_singleton_self w),
      fun u hu ↦ Finset.mem_singleton.mp (hf ▸ Finset.mem_filter.mpr hu)⟩⟩

private lemma exists_two_leaves_of_isTree_induce {V : Type*} {T : SimpleGraph V} {S : Finset V}
    (hT : (T.induce (S : Set V)).IsTree) (hcard : 2 ≤ S.card) :
    ∃ u v, u ≠ v ∧ IsLeafIn T S u ∧ IsLeafIn T S v := by
  classical
  have : Nontrivial (S : Set V) := by rw [← Fintype.one_lt_card_iff_nontrivial]; simp; omega
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  exact ⟨u.val, v.val, fun h ↦ huv (Subtype.ext h),
    (isLeafIn_iff_degree_induce_eq_one u.property).mpr hu,
      (isLeafIn_iff_degree_induce_eq_one v.property).mpr hv⟩

private def induceEraseIso {V : Type*} [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    {ℓ : V} (hℓ : ℓ ∈ S) :
    T.induce ((S.erase ℓ : Finset V) : Set V) ≃g
      (T.induce (S : Set V)).induce ({⟨ℓ, hℓ⟩}ᶜ : Set (S : Set V)) where
  toFun x := ⟨⟨x.val, Finset.mem_of_mem_erase x.property⟩,
    fun h ↦ Finset.ne_of_mem_erase x.property (congrArg Subtype.val h)⟩
  invFun y := ⟨y.val.val, Finset.mem_erase.mpr ⟨fun h ↦ y.property (Subtype.ext h), y.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isTree_induce_erase_of_isLeafIn {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {S : Finset V} {ℓ : V} (hT : (T.induce (S : Set V)).IsTree) (hℓ : IsLeafIn T S ℓ) :
    (T.induce ((S.erase ℓ : Finset V) : Set V)).IsTree := by
  classical
  rw [(induceEraseIso T S hℓ.1).isTree_iff]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one
    ((isLeafIn_iff_degree_induce_eq_one hℓ.1).mp hℓ), hT.isAcyclic.induce _⟩

private lemma isTree_induce_of_isTree_induce_erase {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {S : Finset V} {ℓ : V} (hℓ : IsLeafIn T S ℓ)
    (hT : (T.induce ((S.erase ℓ : Finset V) : Set V)).IsTree) :
    (T.induce (S : Set V)).IsTree := by
  obtain ⟨p, ⟨hpS, hℓp⟩, hp_uniq⟩ := hℓ.2
  have hp_er : p ∈ S.erase ℓ := Finset.mem_erase.mpr ⟨hℓp.ne', hpS⟩
  have : Nonempty (S : Set V) := ⟨⟨p, hpS⟩⟩
  let inc : T.induce ((S.erase ℓ : Finset V) : Set V) →g T.induce (S : Set V) :=
    ⟨fun z ↦ ⟨z.val, Finset.mem_of_mem_erase z.property⟩, fun h ↦ h⟩
  have hreach : ∀ x : (S : Set V), (T.induce (S : Set V)).Reachable x ⟨p, hpS⟩ := fun x ↦ by
    by_cases hx : x.val = ℓ
    · have : x = ⟨ℓ, hℓ.1⟩ := Subtype.ext hx; rw [this]; exact Adj.reachable hℓp
    · exact (hT.connected ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩ ⟨p, hp_er⟩).map inc
  refine ⟨⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩, fun v c hc ↦ ?_⟩
  have hnot : (⟨ℓ, hℓ.1⟩ : (S : Set V)) ∉ c.support := fun hmem ↦ by
    let c' := c.rotate ⟨ℓ, hℓ.1⟩ hmem
    have hc' : c'.IsCycle := hc.rotate hmem
    exact hc'.snd_ne_penultimate <| Subtype.ext <|
      (hp_uniq _ ⟨c'.snd.property, c'.adj_snd hc'.not_nil⟩).trans
        (hp_uniq _ ⟨c'.penultimate.property, (c'.adj_penultimate hc'.not_nil).symm⟩).symm
  exact ((induceEraseIso T S hℓ.1).isTree_iff.mp hT).isAcyclic _
    (Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rw [Walk.map_induce]; exact hc) :
      (c.induce ({⟨ℓ, hℓ.1⟩}ᶜ : Set (S : Set V)) (fun _ hz h ↦ hnot (h ▸ hz))).IsCycle)

private lemma card_two_eq_pair_min'_max' {α : Type*} [LinearOrder α] {S : Finset α}
    (hcard : S.card = 2) :
    S = {S.min' (nonempty_of_card_two hcard), S.max' (nonempty_of_card_two hcard)} ∧
      S.min' (nonempty_of_card_two hcard) < S.max' (nonempty_of_card_two hcard) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.min'_insert a {b} (Finset.singleton_nonempty b), Finset.min'_singleton,
    Finset.max'_insert a {b} (Finset.singleton_nonempty b), Finset.max'_singleton]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨rfl, hlt⟩
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact ⟨Finset.pair_comm a b, hlt⟩

private lemma pair_eq_min'_max'_of_card_two {α : Type*} [LinearOrder α] {S : Finset α}
    (hcard : S.card = 2) {u v : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    s(u, v) = s(S.min' (nonempty_of_card_two hcard), S.max' (nonempty_of_card_two hcard)) := by
  rw [(card_two_eq_pair_min'_max' hcard).1] at hu hv
  rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
  · exact absurd rfl huv
  · rw [Finset.mem_singleton.mp hv]
  · rw [Finset.mem_singleton.mp hu, Sym2.eq_swap]
  · exact absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) huv

private lemma isTree_induce_of_card_eq_two {V : Type*} {T : SimpleGraph V} {S : Finset V}
    (hcard : S.card = 2) (hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → T.Adj u v) :
    (T.induce (S : Set V)).IsTree := by
  classical
  obtain ⟨u, hu⟩ := nonempty_of_card_two hcard
  have : Nonempty (S : Set V) := ⟨⟨u, hu⟩⟩
  refine ⟨⟨fun x y ↦ if h : x = y then h ▸ Reachable.refl _ else
      Adj.reachable (hadj x.val x.property y.val y.property (fun he ↦ h (Subtype.ext he)))⟩,
    IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; simp [hcard])⟩

private lemma adj_of_isTree_induce_card_two {V : Type*} {T : SimpleGraph V}
    {S : Finset V} (hT : (T.induce (S : Set V)).IsTree) (hcard : S.card = 2)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : T.Adj u v := by
  classical
  have hS : S = {u, v} := (Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hu) (Finset.mem_singleton.mp · ▸ hv))
    (by rw [Finset.card_pair hne, hcard])).symm
  obtain ⟨p, _⟩ := hT.connected.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  have hadj : T.Adj u p.snd.val :=
    p.adj_snd (Walk.not_nil_of_ne (fun h ↦ hne (congrArg Subtype.val h)))
  exact (Finset.mem_insert.mp (show p.snd.val ∈ ({u, v} : Finset V) from hS ▸ p.snd.property)).elim
    (fun h ↦ absurd h hadj.ne') (fun h ↦ Finset.mem_singleton.mp h ▸ hadj)

end InducedTreeHelpers

section PeelingInvariant

/-! ### Unified Leaf-Peeling Invariant -/

private def IsPeeling {n : ℕ} (G : SimpleGraph (Fin (n + 2)))
    (S : (k : ℕ) → k ≤ n → Finset (Fin (n + 2))) (ℓ p : Fin n → Fin (n + 2)) : Prop :=
  (S n le_rfl).card = 2 ∧
  (∀ u ∈ S n le_rfl, ∀ v ∈ S n le_rfl, u ≠ v → G.Adj u v) ∧
  (∀ i : Fin n, S (i.val + 1) i.isLt = (S i.val i.isLt.le).erase (ℓ i)) ∧
  (∀ i : Fin n, ℓ i ∈ S i.val i.isLt.le ∧ p i ∈ S i.val i.isLt.le ∧ G.Adj (ℓ i) (p i) ∧
    ∀ w ∈ S i.val i.isLt.le, G.Adj (ℓ i) w → w = p i) ∧
  (∀ i m : Fin n, i.val ≤ m.val → p m ≠ ℓ i)

variable {n : ℕ} {G : SimpleGraph (Fin (n + 2))}
  {S : (k : ℕ) → k ≤ n → Finset (Fin (n + 2))} {ℓ p : Fin n → Fin (n + 2)}

private lemma peeling_subset (hstep : ∀ i : Fin n, S (i.val + 1) i.isLt =
    (S i.val i.isLt.le).erase (ℓ i))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : S k hk ⊆ S j (hjk.trans hk) := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk; exact Finset.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · exact ((hstep ⟨k, hk⟩).symm ▸ Finset.erase_subset _ _).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk))

private lemma peeling_notMem_of_lt
    (hstep : ∀ i : Fin n, S (i.val + 1) i.isLt = (S i.val i.isLt.le).erase (ℓ i))
    {i : Fin n} {k : ℕ} (hik : i.val < k) (hk : k ≤ n) : ℓ i ∉ S k hk := fun hmem ↦
  (Finset.notMem_erase _ _) ((hstep i) ▸ peeling_subset hstep hik hk hmem)

private lemma peeling_notMem_pair
    (hstep : ∀ i : Fin n, S (i.val + 1) i.isLt = (S i.val i.isLt.le).erase (ℓ i))
    {i : Fin n} {k : ℕ} (hik : i.val < k) (hk : k ≤ n) {a b : Fin (n + 2)}
    (ha : a ∈ S k hk) (hb : b ∈ S k hk) : ℓ i ∉ s(a, b) := fun hmem ↦
  (Sym2.mem_iff.mp hmem).elim
    (fun h ↦ peeling_notMem_of_lt hstep hik hk (h ▸ ha))
    (fun h ↦ peeling_notMem_of_lt hstep hik hk (h ▸ hb))

private lemma peeling_degree (hP : IsPeeling G S ℓ p) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (hk : k ≤ n) (v : Fin (n + 2)), v ∈ S k hk →
      ((S k hk).filter (G.Adj v)).card =
        (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val ∧ p m = v)).card + 1 := by
  obtain ⟨hlast_card, hlast_adj, hstep, hleaf, hnotmem⟩ := hP
  refine nat_down_ind (P := fun k hk ↦ ∀ v ∈ S k hk,
      ((S k hk).filter (G.Adj v)).card =
        (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val ∧ p m = v)).card + 1) ?_ ?_
  · intro v hv
    have hE : Finset.univ.filter (fun m : Fin n ↦ n ≤ m.val ∧ p m = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m _ ⟨h, _⟩ ↦ by omega
    have hF : (S n le_rfl).filter (G.Adj v) = (S n le_rfl).erase v := Finset.ext fun w ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hw, h⟩ ↦ ⟨h.ne', hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, hlast_adj v hv w hw hne.symm⟩⟩
    rw [hE, Finset.card_empty, zero_add, hF, Finset.card_erase_of_mem hv, hlast_card]
  · intro k hk ih v hv
    let idx : Fin n := ⟨k, hk⟩
    obtain ⟨hℓS, hpS, hℓp, huniq⟩ := hleaf idx
    by_cases hvℓ : v = ℓ idx
    · subst hvℓ
      rw [(isLeafIn_iff_card_filter_eq_one hℓS).mp
          ⟨hℓS, p idx, ⟨hpS, hℓp⟩, fun w ⟨hwS, hadj⟩ ↦ huniq w hwS hadj⟩,
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun m _ ⟨h, hm⟩ ↦ hnotmem idx m h hm)]
    · have hih := ih v (hstep idx ▸ Finset.mem_erase.mpr ⟨hvℓ, hv⟩)
      have hL_er : ((S k hk.le).filter (G.Adj v)).erase (ℓ idx) =
          (S (k + 1) hk).filter (G.Adj v) := by rw [hstep idx, Finset.filter_erase]
      have hR_er : (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val ∧ p m = v)).erase idx =
          Finset.univ.filter (fun m : Fin n ↦ k + 1 ≤ m.val ∧ p m = v) := Finset.ext fun m ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle, hm⟩ ↦ ⟨lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h.symm)), hm⟩,
          fun ⟨hle, hm⟩ ↦ ⟨fun h ↦ by rw [h] at hle; exact Nat.not_succ_le_self k hle,
            Nat.le_of_succ_le hle, hm⟩⟩
      have hL_mem : ℓ idx ∈ (S k hk.le).filter (G.Adj v) ↔ p idx = v := by
        rw [Finset.mem_filter]
        exact ⟨fun ⟨_, h⟩ ↦ (huniq v hv h.symm).symm, fun h ↦ ⟨hℓS, h ▸ hℓp.symm⟩⟩
      have hR_mem : idx ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val ∧ p m = v) ↔ p idx = v := by
        simp [idx]
      by_cases hpi : p idx = v
      · rw [← Finset.card_erase_add_one (hL_mem.mpr hpi),
          ← Finset.card_erase_add_one (hR_mem.mpr hpi), hL_er, hR_er, hih]
      · rw [← Finset.erase_eq_of_notMem (mt hL_mem.mp hpi),
          ← Finset.erase_eq_of_notMem (mt hR_mem.mp hpi), hL_er, hR_er, hih]

private lemma peeling_isLeafIn_iff (hP : IsPeeling G S ℓ p) {k : ℕ} (hk : k ≤ n)
    {v : Fin (n + 2)} (hv : v ∈ S k hk) :
    IsLeafIn G (S k hk) v ↔ ∀ m : Fin n, k ≤ m.val → p m ≠ v := by
  classical
  rw [isLeafIn_iff_card_filter_eq_one hv, peeling_degree hP k hk v hv]
  simp only [Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_and]

private lemma peeling_mem_edgeSet_iff (hP : IsPeeling G S ℓ p) :
    ∀ (k : ℕ) (hk : k ≤ n) (e : Sym2 (Fin (n + 2))), (∀ u ∈ e, u ∈ S k hk) →
      (e ∈ G.edgeSet ↔ e = s((S n le_rfl).min' (nonempty_of_card_two hP.1),
          (S n le_rfl).max' (nonempty_of_card_two hP.1)) ∨
        ∃ m : Fin n, k ≤ m.val ∧ e = s(ℓ m, p m)) := by
  obtain ⟨hlast_card, hlast_adj, hstep, hleaf, _⟩ := hP
  refine nat_down_ind (P := fun k hk ↦ ∀ e : Sym2 (Fin (n + 2)), (∀ u ∈ e, u ∈ S k hk) →
      (e ∈ G.edgeSet ↔ e = s((S n le_rfl).min' (nonempty_of_card_two hlast_card),
          (S n le_rfl).max' (nonempty_of_card_two hlast_card)) ∨
        ∃ m : Fin n, k ≤ m.val ∧ e = s(ℓ m, p m))) ?_ ?_
  · intro e he; obtain ⟨a, b⟩ := e
    have hlt := (card_two_eq_pair_min'_max' hlast_card).2
    have hno : ¬ ∃ m : Fin n, n ≤ m.val ∧ s(a, b) = s(ℓ m, p m) := fun ⟨m, h, _⟩ ↦ by omega
    simp only [hno, or_false, mem_edgeSet]
    exact ⟨fun hab ↦ pair_eq_min'_max'_of_card_two hlast_card (he a (by simp)) (he b (by simp))
        hab.ne, fun heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hlast_adj _ (Finset.min'_mem _ _) _ (Finset.max'_mem _ _) hlt.ne)
      (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hlast_adj _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _) hlt.ne')⟩
  · intro k hk ih e he
    let idx : Fin n := ⟨k, hk⟩
    obtain ⟨_, _, hℓp, huniq⟩ := hleaf idx
    by_cases hmem : ℓ idx ∈ e
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hmem; simp only [mem_edgeSet]
      refine ⟨fun hadj ↦ Or.inr ⟨idx, le_rfl, by rw [huniq w (he w (by simp)) hadj]⟩, ?_⟩
      rintro (hlast | ⟨m, hle, heq⟩)
      · exact absurd (hlast ▸ Sym2.mem_mk_left (ℓ idx) w)
          (peeling_notMem_pair hstep hk le_rfl (Finset.min'_mem _ _) (Finset.max'_mem _ _))
      · rcases eq_or_lt_of_le hle with hkm | hkm
        · obtain rfl : m = idx := Fin.ext hkm.symm
          exact (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ ↦ h ▸ hℓp) (fun ⟨h, _⟩ ↦ absurd h hℓp.ne)
        · exact absurd (heq ▸ Sym2.mem_mk_left (ℓ idx) w)
            (peeling_notMem_pair hstep hkm m.isLt.le (hleaf m).1 (hleaf m).2.1)
    · rw [ih e (fun u hu ↦ hstep idx ▸ Finset.mem_erase.mpr ⟨fun h ↦ hmem (h ▸ hu), he u hu⟩)]
      refine ⟨fun h ↦ h.imp id (fun ⟨m, hle, hm⟩ ↦ ⟨m, Nat.le_of_succ_le hle, hm⟩), ?_⟩
      rintro (h | ⟨m, hle, hm⟩)
      · exact Or.inl h
      · rcases eq_or_lt_of_le hle with hkm | hkm
        · obtain rfl : m = idx := Fin.ext hkm.symm; exact absurd (hm ▸ Sym2.mem_mk_left _ _) hmem
        · exact Or.inr ⟨m, hkm, hm⟩

private lemma peeling_edges_distinct (hP : IsPeeling G S ℓ p) :
    (Function.Injective fun i : Fin n ↦ s(ℓ i, p i)) ∧
      ∀ i : Fin n, s(ℓ i, p i) ≠ s((S n le_rfl).min' (nonempty_of_card_two hP.1),
        (S n le_rfl).max' (nonempty_of_card_two hP.1)) := by
  obtain ⟨_, _, hstep, hleaf, _⟩ := hP
  have hne : ∀ a b : Fin n, a.val < b.val → s(ℓ a, p a) ≠ s(ℓ b, p b) := fun a b h heq ↦
    peeling_notMem_pair hstep h b.isLt.le (hleaf b).1 (hleaf b).2.1 (heq ▸ Sym2.mem_mk_left _ _)
  exact ⟨fun i j hij ↦ (lt_trichotomy i.val j.val).elim (fun h ↦ absurd hij (hne i j h))
      fun h ↦ h.elim Fin.ext (fun h ↦ absurd hij.symm (hne j i h)),
    fun i heq ↦ peeling_notMem_pair hstep i.isLt le_rfl (Finset.min'_mem _ _) (Finset.max'_mem _ _)
      (heq ▸ Sym2.mem_mk_left _ _)⟩

end PeelingInvariant

section Encoding

/-! ### Prüfer Encoding of Finite Trees -/

private noncomputable def minLeaf {n : ℕ} (T : SimpleGraph (Fin (n + 2)))
    (S : Finset (Fin (n + 2))) (hT : (T.induce (S : Set (Fin (n + 2)))).IsTree)
    (hcard : 2 ≤ S.card) : Fin (n + 2) := by
  classical
  exact (S.filter (IsLeafIn T S)).min' <| by
    obtain ⟨u, _, _, hu, _⟩ := exists_two_leaves_of_isTree_induce hT hcard
    exact ⟨u, Finset.mem_filter.mpr ⟨hu.1, hu⟩⟩

private lemma minLeaf_spec {n : ℕ} (T : SimpleGraph (Fin (n + 2)))
    (S : Finset (Fin (n + 2))) (hT : (T.induce (S : Set (Fin (n + 2)))).IsTree)
    (hcard : 2 ≤ S.card) :
    IsLeafIn T S (minLeaf T S hT hcard) ∧
      ∀ v : Fin (n + 2), IsLeafIn T S v → minLeaf T S hT hcard ≤ v := by
  classical
  unfold minLeaf
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,
    fun v hv ↦ Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv.1, hv⟩)⟩

variable {n : ℕ} (T : SimpleGraph (Fin (n + 2))) (hT : T.IsTree)

private noncomputable def pruferRem : (k : ℕ) → k ≤ n →
    {S : Finset (Fin (n + 2)) // (T.induce (S : Set (Fin (n + 2)))).IsTree ∧ S.card + k = n + 2}
  | 0, _ => ⟨Finset.univ, by
      rw [Finset.coe_univ]; exact (induceUnivIso T).isTree_iff.mpr hT, by simp⟩
  | k + 1, hk =>
    let prev := pruferRem k (Nat.le_of_succ_le hk)
    have hcard : 2 ≤ prev.val.card := by have := prev.property.2; omega
    have hℓ := (minLeaf_spec T prev.val prev.property.1 hcard).1
    ⟨prev.val.erase (minLeaf T prev.val prev.property.1 hcard),
      isTree_induce_erase_of_isLeafIn prev.property.1 hℓ,
      by have := Finset.card_erase_add_one hℓ.1; have := prev.property.2; omega⟩

private noncomputable def pruferRemSet (k : ℕ) (hk : k ≤ n) : Finset (Fin (n + 2)) :=
  (pruferRem T hT k hk).val

/-- The sequence of `n` vertices deleted as minimum-label leaves during the Prüfer encoding of a
tree `T` on `Fin (n + 2)`. -/
noncomputable def pruferLeafSeq (i : Fin n) : Fin (n + 2) :=
  let prev := pruferRem T hT i.val i.isLt.le
  minLeaf T prev.val prev.property.1 (by have := prev.property.2; omega)

/-- The Prüfer code of a tree `T` on `Fin (n + 2)`: at step `i : Fin n`, the unique neighbor of
the deleted minimum-label leaf `pruferLeafSeq T hT i` among the remaining vertices. -/
noncomputable def pruferCode (i : Fin n) : Fin (n + 2) :=
  let prev := pruferRem T hT i.val i.isLt.le
  (minLeaf_spec T prev.val prev.property.1 (by have := prev.property.2; omega)).1.2.choose

private lemma pruferRemSet_last_card : (pruferRemSet T hT n le_rfl).card = 2 := by
  have := (pruferRem T hT n le_rfl).property.2; dsimp [pruferRemSet]; omega

/-- The unique edge remaining between the final two vertices after `n` minimum-leaf deletions from
a tree `T` on `Fin (n + 2)`. -/
noncomputable def pruferLastEdge : Sym2 (Fin (n + 2)) :=
  s((pruferRemSet T hT n le_rfl).min' (nonempty_of_card_two (pruferRemSet_last_card T hT)),
    (pruferRemSet T hT n le_rfl).max' (nonempty_of_card_two (pruferRemSet_last_card T hT)))

private lemma prufer_isPeeling :
    IsPeeling T (pruferRemSet T hT) (pruferLeafSeq T hT) (pruferCode T hT) := by
  have hstep : ∀ i : Fin n, pruferRemSet T hT (i.val + 1) i.isLt =
      (pruferRemSet T hT i.val i.isLt.le).erase (pruferLeafSeq T hT i) := fun _ ↦ rfl
  have hleaf := fun i : Fin n ↦
    (minLeaf_spec T (pruferRem T hT i.val i.isLt.le).val (pruferRem T hT i.val i.isLt.le).property.1
      (by have := (pruferRem T hT i.val i.isLt.le).property.2; omega)).1
  refine ⟨pruferRemSet_last_card T hT, fun _ hu _ hv hne ↦
    adj_of_isTree_induce_card_two (pruferRem T hT n le_rfl).property.1 (pruferRemSet_last_card T hT)
      hu hv hne, hstep, fun i ↦ ⟨(hleaf i).1, (hleaf i).2.choose_spec.1.1,
    (hleaf i).2.choose_spec.1.2, fun w hw h ↦ (hleaf i).2.choose_spec.2 w ⟨hw, h⟩⟩,
    fun i m him heq ↦ peeling_notMem_of_lt hstep (Nat.lt_succ_self i.val) i.isLt (heq ▸
      peeling_subset hstep (Nat.succ_le_succ him) m.isLt (Finset.mem_erase.mpr
        ⟨(hleaf m).2.choose_spec.1.2.ne', (hleaf m).2.choose_spec.1.1⟩))⟩

private lemma mem_pruferRemSet_iff (k : ℕ) (hk : k ≤ n) (v : Fin (n + 2)) :
    v ∈ pruferRemSet T hT k hk ↔ ∀ j : Fin n, j.val < k → pruferLeafSeq T hT j ≠ v := by
  induction k with
  | zero => simp [pruferRemSet, pruferRem]
  | succ k ih =>
    rw [(prufer_isPeeling T hT).2.2.1 ⟨k, hk⟩, Finset.mem_erase, ih (Nat.le_of_succ_le hk)]
    exact ⟨fun ⟨hne, hp⟩ j hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
        (fun h ↦ (Fin.ext h : j = ⟨k, hk⟩) ▸ hne.symm) (hp j),
      fun hall ↦ ⟨(hall ⟨k, hk⟩ (Nat.lt_succ_self k)).symm,
        fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩⟩

private lemma mem_edgeSet_iff_prufer (e : Sym2 (Fin (n + 2))) :
    e ∈ T.edgeSet ↔
      e = pruferLastEdge T hT ∨ ∃ i : Fin n, e = s(pruferLeafSeq T hT i, pruferCode T hT i) := by
  simpa [pruferLastEdge] using peeling_mem_edgeSet_iff (prufer_isPeeling T hT) 0 (Nat.zero_le n) e
    (fun _ _ ↦ Finset.mem_univ _)

/-- The `n` deleted leaves `pruferLeafSeq T hT` are pairwise distinct. -/
theorem pruferLeafSeq_injective : Function.Injective (pruferLeafSeq T hT) := fun i j hij ↦ by
  have hP := prufer_isPeeling T hT
  rcases lt_trichotomy i.val j.val with hlt | heq | hlt
  · exact absurd (hij ▸ (hP.2.2.2.1 j).1) (peeling_notMem_of_lt hP.2.2.1 hlt j.isLt.le)
  · exact Fin.ext heq
  · exact absurd (hij.symm ▸ (hP.2.2.2.1 i).1) (peeling_notMem_of_lt hP.2.2.1 hlt i.isLt.le)

/-- The largest-label vertex `Fin.last (n + 1)` is never deleted during the Prüfer encoding. -/
theorem pruferLeafSeq_ne_last (i : Fin n) : pruferLeafSeq T hT i ≠ Fin.last (n + 1) := fun heq ↦ by
  let prev := pruferRem T hT i.val i.isLt.le
  have hcard : 2 ≤ prev.val.card := by have := prev.property.2; omega
  obtain ⟨u, v, huv, hu, hv⟩ := exists_two_leaves_of_isTree_induce prev.property.1 hcard
  have hmin := (minLeaf_spec T prev.val prev.property.1 hcard).2
  exact huv ((le_antisymm (Fin.le_last u) (heq ▸ hmin u hu)).trans
    (le_antisymm (Fin.le_last v) (heq ▸ hmin v hv)).symm)

/-- At each step `i : Fin n`, the deleted leaf `pruferLeafSeq T hT i` is adjacent in `T` to its
recorded Prüfer code entry `pruferCode T hT i`. -/
theorem pruferLeafSeq_adj_pruferCode (i : Fin n) :
    T.Adj (pruferLeafSeq T hT i) (pruferCode T hT i) :=
  ((prufer_isPeeling T hT).2.2.2.1 i).2.2.1

/-- For `i ≤ m`, the code entry `pruferCode T hT m` never equals the deleted leaf
`pruferLeafSeq T hT i`. -/
theorem pruferCode_ne_pruferLeafSeq_of_le {i m : Fin n} (him : i ≤ m) :
    pruferCode T hT m ≠ pruferLeafSeq T hT i :=
  (prufer_isPeeling T hT).2.2.2.2 i m him

/-- Definitional characterization of `pruferLeafSeq T hT i` as the least remaining vertex that is
a leaf in the induced tree on vertices not deleted before step `i`. -/
theorem pruferLeafSeq_def (i : Fin n) :
    IsLeast {v : Fin (n + 2) | (∀ j : Fin n, j < i → pruferLeafSeq T hT j ≠ v) ∧
      ∃! w, (∀ j : Fin n, j < i → pruferLeafSeq T hT j ≠ w) ∧ T.Adj v w}
      (pruferLeafSeq T hT i) := by
  let prev := pruferRem T hT i.val i.isLt.le
  have hspec := minLeaf_spec T prev.val prev.property.1 (by have := prev.property.2; omega)
  have hiff : ∀ v, IsLeafIn T prev.val v ↔ (∀ j : Fin n, j < i → pruferLeafSeq T hT j ≠ v) ∧
      ∃! w, (∀ j : Fin n, j < i → pruferLeafSeq T hT j ≠ w) ∧ T.Adj v w := fun v ↦ by
    change (v ∈ pruferRemSet T hT i.val i.isLt.le ∧
      ∃! w, w ∈ pruferRemSet T hT i.val i.isLt.le ∧ T.Adj v w) ↔ _
    simp only [Fin.lt_def, mem_pruferRemSet_iff T hT i.val i.isLt.le]
  exact ⟨(hiff _).mp hspec.1, fun v hv ↦ hspec.2 v ((hiff v).mpr hv)⟩

/-- Definitional characterization of `pruferCode T hT i` as the unique remaining neighbor of
`pruferLeafSeq T hT i` after deleting all earlier leaves. -/
theorem pruferCode_def (i : Fin n) (w : Fin (n + 2)) :
    ((∀ j : Fin n, j < i → pruferLeafSeq T hT j ≠ w) ∧ T.Adj (pruferLeafSeq T hT i) w) ↔
      w = pruferCode T hT i := by
  have hspec := (prufer_isPeeling T hT).2.2.2.1 i
  simp only [Fin.lt_def, ← mem_pruferRemSet_iff T hT i.val i.isLt.le]
  exact ⟨fun ⟨hw, hadj⟩ ↦ hspec.2.2.2 w hw hadj, fun h ↦ h ▸ ⟨hspec.2.1, hspec.2.2.1⟩⟩

/-- The largest-label vertex `Fin.last (n + 1)` belongs to `pruferLastEdge T hT`. -/
theorem mem_pruferLastEdge_last : Fin.last (n + 1) ∈ pruferLastEdge T hT := by
  have hmax : (pruferRemSet T hT n le_rfl).max' (nonempty_of_card_two (pruferRemSet_last_card T hT))
      = Fin.last (n + 1) := le_antisymm (Fin.le_last _) (Finset.le_max' _ _
    ((mem_pruferRemSet_iff T hT n le_rfl _).mpr fun j _ ↦ pruferLeafSeq_ne_last T hT j))
  unfold pruferLastEdge; rw [hmax]; exact Sym2.mem_mk_right _ _

/-- The final remaining edge `pruferLastEdge T hT` belongs to `T.edgeSet`. -/
theorem pruferLastEdge_mem_edgeSet : pruferLastEdge T hT ∈ T.edgeSet := by
  have hne := nonempty_of_card_two (pruferRemSet_last_card T hT)
  exact (prufer_isPeeling T hT).2.1 _ (Finset.min'_mem _ hne) _ (Finset.max'_mem _ hne)
    (card_two_eq_pair_min'_max' (pruferRemSet_last_card T hT)).2.ne

/-- Definitional characterization of `pruferLastEdge T hT` as the unordered pair of the two
distinct vertices omitted from `Set.range (pruferLeafSeq T hT)`. -/
theorem pruferLastEdge_def (u v : Fin (n + 2)) :
    s(u, v) = pruferLastEdge T hT ↔
      u ≠ v ∧ u ∉ Set.range (pruferLeafSeq T hT) ∧ v ∉ Set.range (pruferLeafSeq T hT) := by
  have hcard := pruferRemSet_last_card T hT
  have hlt := (card_two_eq_pair_min'_max' hcard).2
  have hmem : ∀ x, x ∈ pruferRemSet T hT n le_rfl ↔ x ∉ Set.range (pruferLeafSeq T hT) := fun x ↦ by
    rw [mem_pruferRemSet_iff T hT n le_rfl, Set.mem_range]; push Not
    exact ⟨fun h j ↦ h j j.isLt, fun h j _ ↦ h j⟩
  unfold pruferLastEdge
  exact ⟨fun heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hlt.ne, (hmem _).mp (h1 ▸ Finset.min'_mem _ _),
        (hmem _).mp (h2 ▸ Finset.max'_mem _ _)⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hlt.ne', (hmem _).mp (h1 ▸ Finset.max'_mem _ _),
        (hmem _).mp (h2 ▸ Finset.min'_mem _ _)⟩),
    fun ⟨huv, hu, hv⟩ ↦
      pair_eq_min'_max'_of_card_two hcard ((hmem u).mpr hu) ((hmem v).mpr hv) huv⟩

private lemma eq_fromEdgeSet_prufer :
    T = SimpleGraph.fromEdgeSet (insert (pruferLastEdge T hT)
      (Set.range fun i : Fin n ↦ s(pruferLeafSeq T hT i, pruferCode T hT i))) := by
  apply edgeSet_inj.mp; ext e
  rw [mem_edgeSet_iff_prufer T hT e, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_range]
  exact ⟨fun h ↦ ⟨h.imp id fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩,
      T.not_isDiag_of_mem_edgeSet ((mem_edgeSet_iff_prufer T hT e).mpr h)⟩,
    fun ⟨h, _⟩ ↦ h.imp id fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- **Degree--multiplicity theorem**: for every tree `T` on `Fin (n + 2)` and every vertex `v`,
`T.degree v` equals one plus the number of times `v` occurs in `pruferCode T hT`. -/
theorem degree_eq_card_pruferCode_add_one (v : Fin (n + 2)) [Fintype ↑(T.neighborSet v)] :
    T.degree v = (Finset.univ.filter (fun i : Fin n ↦ pruferCode T hT i = v)).card + 1 := by
  classical
  have hdeg : T.degree v = ((Finset.univ : Finset (Fin (n + 2))).filter (T.Adj v)).card := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext w; simp [mem_neighborFinset]
  rw [hdeg]
  simpa [pruferRemSet, pruferRem] using
    peeling_degree (prufer_isPeeling T hT) 0 (Nat.zero_le n) v (Finset.mem_univ v)

/-- A vertex of a tree `T` on `Fin (n + 2)` has degree at least `2` if and only if it appears in
the Prüfer code `pruferCode T hT`. -/
theorem two_le_degree_iff_mem_range_pruferCode (v : Fin (n + 2)) [Fintype ↑(T.neighborSet v)] :
    2 ≤ T.degree v ↔ v ∈ Set.range (pruferCode T hT) := by
  rw [degree_eq_card_pruferCode_add_one T hT v, Nat.succ_le_succ_iff,
    Finset.one_le_card, Finset.filter_nonempty_iff]
  simp [Set.mem_range]

/-- Explicit edge partition bijection `Fin n ⊕ Unit ≃ {e // e ∈ T.edgeSet}` decomposing the edge
set of a tree `T` on `Fin (n + 2)` into its `n` leaf-deletion edges
`s(pruferLeafSeq T hT i, pruferCode T hT i)` together with `pruferLastEdge T hT`. -/
noncomputable def pruferEdgeEquiv : Fin n ⊕ Unit ≃ {e : Sym2 (Fin (n + 2)) // e ∈ T.edgeSet} :=
  Equiv.ofBijective
    (Sum.elim (fun i ↦ ⟨s(pruferLeafSeq T hT i, pruferCode T hT i),
      pruferLeafSeq_adj_pruferCode T hT i⟩)
      (fun _ ↦ ⟨pruferLastEdge T hT, pruferLastEdge_mem_edgeSet T hT⟩))
    (by
      have hdist := peeling_edges_distinct (prufer_isPeeling T hT)
      refine ⟨?_, fun ⟨e, he⟩ ↦ (mem_edgeSet_iff_prufer T hT e).mp he |>.elim
        (fun h ↦ ⟨Sum.inr (), Subtype.ext h.symm⟩) (fun ⟨m, hm⟩ ↦ ⟨Sum.inl m, Subtype.ext hm.symm⟩)⟩
      rintro (i | ⟨⟩) (j | ⟨⟩) h
      · exact congrArg Sum.inl (hdist.1 (congrArg Subtype.val h))
      · exact absurd (congrArg Subtype.val h) (hdist.2 i)
      · exact absurd (congrArg Subtype.val h).symm (hdist.2 j)
      · rfl)

/-- Evaluation of `pruferEdgeEquiv` on the `i`-th leaf-deletion index `Sum.inl i`. -/
@[simp, grind =]
theorem pruferEdgeEquiv_inl (i : Fin n) :
    pruferEdgeEquiv T hT (Sum.inl i) =
      ⟨s(pruferLeafSeq T hT i, pruferCode T hT i), pruferLeafSeq_adj_pruferCode T hT i⟩ := by rfl

/-- Evaluation of `pruferEdgeEquiv` on the final edge index `Sum.inr ()`. -/
@[simp, grind =]
theorem pruferEdgeEquiv_inr :
    pruferEdgeEquiv T hT (Sum.inr ()) =
      ⟨pruferLastEdge T hT, pruferLastEdge_mem_edgeSet T hT⟩ := by rfl

/-- Inverse evaluation of `pruferEdgeEquiv` on the `i`-th leaf-deletion edge. -/
@[simp, grind =]
theorem pruferEdgeEquiv_symm_leafEdge (i : Fin n) :
    (pruferEdgeEquiv T hT).symm
      ⟨s(pruferLeafSeq T hT i, pruferCode T hT i), pruferLeafSeq_adj_pruferCode T hT i⟩ =
      Sum.inl i :=
  (pruferEdgeEquiv T hT).symm_apply_eq.mpr (pruferEdgeEquiv_inl T hT i).symm

/-- Inverse evaluation of `pruferEdgeEquiv` on the final remaining edge. -/
@[simp, grind =]
theorem pruferEdgeEquiv_symm_lastEdge :
    (pruferEdgeEquiv T hT).symm ⟨pruferLastEdge T hT, pruferLastEdge_mem_edgeSet T hT⟩ =
      Sum.inr () :=
  (pruferEdgeEquiv T hT).symm_apply_eq.mpr (pruferEdgeEquiv_inr T hT).symm

end Encoding

/-- On `Fin 2` (`n = 0`), the final remaining edge is `s(0, 1)`. -/
@[simp, grind =]
theorem pruferLastEdge_zero (T : SimpleGraph (Fin 2)) (hT : T.IsTree) :
    pruferLastEdge T hT = s((0 : Fin 2), 1) := by
  symm; rw [pruferLastEdge_def]; exact ⟨by decide, by simp, by simp⟩

section DecodingAndBijection

/-! ### Prüfer Decoding, Bijection, and Cayley's Formula -/

private lemma decodeAvail_nonempty {n : ℕ} (f : Fin n → Fin (n + 2)) {S : Finset (Fin (n + 2))}
    {k : ℕ} (hk : k < n) (hcard : S.card + k = n + 2) :
    (S.filter (fun v ↦ ∀ m : Fin n, k ≤ m.val → f m ≠ v)).Nonempty := by
  let tail : Finset (Fin n) := Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val)
  rw [show S.filter (fun v ↦ ∀ m : Fin n, k ≤ m.val → f m ≠ v) = S \ tail.image f from
    Finset.ext fun _ ↦ by simp [tail]]
  have htail : tail.card ≤ n - k := (Nat.card_Ico k n) ▸ Finset.card_le_card_of_injOn Fin.val
    (fun m hm ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩) (fun _ _ _ _ ↦ Fin.ext)
  have := (Finset.card_image_le (f := f) (s := tail)).trans htail
  have := Finset.le_card_sdiff (tail.image f) S
  exact Finset.card_pos.mp (by omega)

variable {n : ℕ} (f : Fin n → Fin (n + 2))

private def decodeRem : (k : ℕ) → k ≤ n → {S : Finset (Fin (n + 2)) // S.card + k = n + 2}
  | 0, _ => ⟨Finset.univ, by simp⟩
  | k + 1, hk =>
    let prev := decodeRem k (Nat.le_of_succ_le hk)
    let avail := prev.val.filter (fun v ↦ ∀ m : Fin n, k ≤ m.val → f m ≠ v)
    have hne := decodeAvail_nonempty f hk prev.property
    have hℓ : avail.min' hne ∈ prev.val := (Finset.mem_filter.mp (Finset.min'_mem avail hne)).1
    ⟨prev.val.erase (avail.min' hne), by
      have := Finset.card_erase_add_one hℓ
      have := prev.property
      omega⟩

private def decodeRemSet (k : ℕ) (hk : k ≤ n) : Finset (Fin (n + 2)) := (decodeRem f k hk).val

private def decodeLeaf (i : Fin n) : Fin (n + 2) :=
  let prev := decodeRem f i.val i.isLt.le
  (prev.val.filter (fun v ↦ ∀ m : Fin n, i.val ≤ m.val → f m ≠ v)).min'
    (decodeAvail_nonempty f i.isLt prev.property)

private lemma decodeRemSet_last_card : (decodeRemSet f n le_rfl).card = 2 := by
  have := (decodeRem f n le_rfl).property; dsimp [decodeRemSet]; omega

private def decodeLastEdge : Sym2 (Fin (n + 2)) :=
  s((decodeRemSet f n le_rfl).min' (nonempty_of_card_two (decodeRemSet_last_card f)),
    (decodeRemSet f n le_rfl).max' (nonempty_of_card_two (decodeRemSet_last_card f)))

private lemma decodeLeaf_spec (i : Fin n) :
    decodeLeaf f i ∈ decodeRemSet f i.val i.isLt.le ∧
      ∀ m : Fin n, i.val ≤ m.val → f m ≠ decodeLeaf f i :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

private lemma decodeCode_mem_rem :
    ∀ (k : ℕ) (hk : k ≤ n) (m : Fin n), k ≤ m.val → f m ∈ decodeRemSet f k hk := by
  intro k hk; induction k with
  | zero => exact fun _ _ ↦ Finset.mem_univ _
  | succ k ih =>
    intro m hkm
    change f m ∈ (decodeRemSet f k (Nat.le_of_succ_le hk)).erase (decodeLeaf f ⟨k, hk⟩)
    exact Finset.mem_erase.mpr ⟨(decodeLeaf_spec f ⟨k, hk⟩).2 m (Nat.le_of_succ_le hkm),
      ih (Nat.le_of_succ_le hk) m (Nat.le_of_succ_le hkm)⟩

/-- The simple graph on `Fin (n + 2)` reconstructed from a Prüfer sequence
`f : Fin n → Fin (n + 2)` by iteratively connecting the minimum available vertex not appearing in
the suffix `{f m | i ≤ m}` to `f i`, and finally joining the two remaining vertices. -/
def ofPruferCode : SimpleGraph (Fin (n + 2)) :=
  SimpleGraph.fromEdgeSet
    (insert (decodeLastEdge f) (Set.range fun i : Fin n ↦ s(decodeLeaf f i, f i)))

private lemma decode_isPeeling :
    IsPeeling (ofPruferCode f) (decodeRemSet f) (decodeLeaf f) f := by
  have hstep : ∀ i : Fin n,
      decodeRemSet f (i.val + 1) i.isLt = (decodeRemSet f i.val i.isLt.le).erase (decodeLeaf f i) :=
    fun _ ↦ rfl
  refine ⟨decodeRemSet_last_card f, fun u hu v hv huv ↦
      ⟨Or.inl (pair_eq_min'_max'_of_card_two (decodeRemSet_last_card f) hu hv huv), huv⟩,
    hstep, fun i ↦ ?_, fun i m him ↦ (decodeLeaf_spec f i).2 m him⟩
  have hℓ := decodeLeaf_spec f i
  have hℓ_ne : decodeLeaf f i ≠ f i := (hℓ.2 i le_rfl).symm
  refine ⟨hℓ.1, decodeCode_mem_rem f i.val i.isLt.le i le_rfl, ⟨Or.inr ⟨i, rfl⟩, hℓ_ne⟩,
    fun w hwS hlw ↦ ?_⟩
  rcases hlw.1 with hlast | ⟨m, hm⟩
  · exact absurd (hlast ▸ Sym2.mem_mk_left (decodeLeaf f i) w)
      (peeling_notMem_pair hstep i.isLt le_rfl (Finset.min'_mem _ _) (Finset.max'_mem _ _))
  · have hm' : s(decodeLeaf f m, f m) = s(decodeLeaf f i, w) := hm
    rcases lt_trichotomy m.val i.val with hlt | heq | hgt
    · exact absurd (hm' ▸ Sym2.mem_mk_left (decodeLeaf f m) (f m))
        (peeling_notMem_pair hstep hlt i.isLt.le hℓ.1 hwS)
    · obtain rfl : m = i := Fin.ext heq
      exact (Sym2.eq_iff.mp hm').elim (·.2.symm) (fun h ↦ absurd h.2 hℓ_ne.symm)
    · exact absurd (hm'.symm ▸ Sym2.mem_mk_left (decodeLeaf f i) w)
        (peeling_notMem_pair hstep (Nat.lt_succ_self i.val) i.isLt
          (peeling_subset hstep hgt m.isLt.le (decodeLeaf_spec f m).1)
          (decodeCode_mem_rem f (i.val + 1) i.isLt m hgt))

/-- Every Prüfer sequence `f : Fin n → Fin (n + 2)` decodes to a tree `ofPruferCode f` on
`Fin (n + 2)`. -/
theorem isTree_ofPruferCode : (ofPruferCode f).IsTree := by
  have hP := decode_isPeeling f
  have h0 := nat_down_ind (P := fun k hk ↦
      ((ofPruferCode f).induce (decodeRemSet f k hk : Set (Fin (n + 2)))).IsTree)
    (isTree_induce_of_card_eq_two hP.1 hP.2.1) (fun k hk ih ↦
      let hs := hP.2.2.2.1 ⟨k, hk⟩
      isTree_induce_of_isTree_induce_erase
        ⟨hs.1, f ⟨k, hk⟩, ⟨hs.2.1, hs.2.2.1⟩, fun w hw ↦ hs.2.2.2 w hw.1 hw.2⟩
        (hP.2.2.1 ⟨k, hk⟩ ▸ ih)) 0 (Nat.zero_le n)
  change ((ofPruferCode f).induce ((Finset.univ : Finset (Fin (n + 2))) : Set _)).IsTree at h0
  rw [Finset.coe_univ] at h0; exact (induceUnivIso (ofPruferCode f)).isTree_iff.mp h0

private lemma rem_and_leaf_eq_of_peeling {T : SimpleGraph (Fin (n + 2))} (hT : T.IsTree)
    (hP : IsPeeling T (pruferRemSet T hT) (pruferLeafSeq T hT) f ∨
      IsPeeling T (decodeRemSet f) (decodeLeaf f) f) :
    (∀ (k : ℕ) (hk : k ≤ n), decodeRemSet f k hk = pruferRemSet T hT k hk) ∧
      ∀ i : Fin n, decodeLeaf f i = pruferLeafSeq T hT i := by
  have hstep : ∀ i : Fin n, decodeRemSet f i.val i.isLt.le = pruferRemSet T hT i.val i.isLt.le →
      decodeLeaf f i = pruferLeafSeq T hT i := fun i hprev ↦ by
    classical
    have hfilt : (decodeRemSet f i.val i.isLt.le).filter (fun v ↦ ∀ m : Fin n, i.val ≤ m.val →
      f m ≠ v) =
        (pruferRemSet T hT i.val i.isLt.le).filter (IsLeafIn T (pruferRemSet T hT i.val i.isLt.le))
          :=
      Finset.ext fun v ↦ by
        rcases hP with h | h <;> [rw [hprev]; rw [← hprev]] <;>
          simp only [Finset.mem_filter, and_congr_right_iff] <;>
          exact fun hv ↦ (peeling_isLeafIn_iff h i.isLt.le hv).symm
    unfold decodeLeaf pruferLeafSeq minLeaf; exact min'_congr hfilt _ _
  have hrem : ∀ (k : ℕ) (hk : k ≤ n), decodeRemSet f k hk = pruferRemSet T hT k hk := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hp := ih (Nat.le_of_succ_le hk)
      change (decodeRemSet f k _).erase (decodeLeaf f ⟨k, hk⟩) =
        (pruferRemSet T hT k _).erase (pruferLeafSeq T hT ⟨k, hk⟩)
      rw [hp, hstep ⟨k, hk⟩ hp]
  exact ⟨hrem, fun i ↦ hstep i (hrem i.val i.isLt.le)⟩

/-- Reconstructing a tree from the Prüfer code of `T` recovers `T`. -/
@[simp, grind =]
theorem ofPruferCode_pruferCode (T : SimpleGraph (Fin (n + 2))) (hT : T.IsTree) :
    ofPruferCode (pruferCode T hT) = T := by
  obtain ⟨hrem, hleaf_eq⟩ :=
    rem_and_leaf_eq_of_peeling (pruferCode T hT) hT (Or.inl (prufer_isPeeling T hT))
  have hlast_eq : decodeLastEdge (pruferCode T hT) = pruferLastEdge T hT :=
    congrArg₂ (s(·, ·)) (min'_congr (hrem n le_rfl) _ _) (max'_congr (hrem n le_rfl) _ _)
  rw [ofPruferCode, hlast_eq]; simp_rw [hleaf_eq]; exact (eq_fromEdgeSet_prufer T hT).symm

/-- Encoding the decoded tree `ofPruferCode f` recovers the Prüfer sequence `f`. -/
@[simp, grind =]
theorem pruferCode_ofPruferCode : pruferCode (ofPruferCode f) (isTree_ofPruferCode f) = f := by
  obtain ⟨hrem, hleaf_eq⟩ :=
    rem_and_leaf_eq_of_peeling f (isTree_ofPruferCode f) (Or.inr (decode_isPeeling f))
  funext i
  have hs := (prufer_isPeeling (ofPruferCode f) (isTree_ofPruferCode f)).2.2.2.1 i
  have hd := (decode_isPeeling f).2.2.2.1 i
  exact (hs.2.2.2 (f i) ((hrem i.val i.isLt.le) ▸ hd.2.1) ((hleaf_eq i) ▸ hd.2.2.1)).symm

/-- Definitional edge-set characterization of `ofPruferCode f` in terms of its leaf-deletion edges
and final edge. -/
theorem ofPruferCode_def :
    ofPruferCode f = SimpleGraph.fromEdgeSet
      (insert (pruferLastEdge (ofPruferCode f) (isTree_ofPruferCode f))
        (Set.range fun i : Fin n ↦
          s(pruferLeafSeq (ofPruferCode f) (isTree_ofPruferCode f) i, f i))) := by
  simpa only [pruferCode_ofPruferCode] using
    eq_fromEdgeSet_prufer (ofPruferCode f) (isTree_ofPruferCode f)

end DecodingAndBijection

/-- On `Fin 2` (`n = 0`), the unique Prüfer sequence decodes to the complete graph `⊤`. -/
@[simp, grind =]
theorem ofPruferCode_zero (f : Fin 0 → Fin 2) : ofPruferCode f = ⊤ := by
  ext u v; refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  have hlast := pruferLastEdge_mem_edgeSet (ofPruferCode f) (isTree_ofPruferCode f)
  rw [pruferLastEdge_zero] at hlast
  fin_cases u <;> fin_cases v <;>
    [exact absurd rfl huv; exact hlast; exact hlast.symm; exact absurd rfl huv]

/-- **Prüfer bijection**: explicit equivalence between labeled trees on `Fin (n + 2)` and
length-`n` sequences over `Fin (n + 2)`. -/
noncomputable def pruferEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2)) where
  toFun T := pruferCode T.val T.property
  invFun f := ⟨ofPruferCode f, isTree_ofPruferCode f⟩
  left_inv T := Subtype.ext (ofPruferCode_pruferCode T.val T.property)
  right_inv f := pruferCode_ofPruferCode f

/-- Forward evaluation of `pruferEquiv`. -/
@[simp, grind =]
theorem pruferEquiv_apply (n : ℕ) (T : {T : SimpleGraph (Fin (n + 2)) // T.IsTree}) :
    pruferEquiv n T = pruferCode T.val T.property := by rfl

/-- Inverse evaluation of `pruferEquiv`. -/
@[simp, grind =]
theorem pruferEquiv_symm_apply (n : ℕ) (f : Fin n → Fin (n + 2)) :
    (pruferEquiv n).symm f = ⟨ofPruferCode f, isTree_ofPruferCode f⟩ := by rfl

/-- **Cayley's formula** (`Fintype.card` form): the number of labeled trees on `Fin (n + 2)` is
`(n + 2) ^ n`. -/
theorem card_isTree_fin_add_two (n : ℕ) [Fintype {T : SimpleGraph (Fin (n + 2)) // T.IsTree}] :
    Fintype.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree} = (n + 2) ^ n := by
  rw [Fintype.card_congr (pruferEquiv n), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Cayley's formula** (`Nat.card` form): the number of labeled trees on `Fin (n + 2)` is
`(n + 2) ^ n`. -/
theorem natCard_isTree_fin_add_two (n : ℕ) :
    Nat.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree} = (n + 2) ^ n := by
  classical
  rw [Nat.card_eq_fintype_card, card_isTree_fin_add_two]

section Witnesses

/-! ### Concrete Positive and Negative Witnesses on `Fin 3` -/

/-- The path graph `0 — 1 — 2` on `Fin 3` has deleted leaf `0` at step `0`. -/
theorem pruferLeafSeq_pathGraph_three :
    pruferLeafSeq (pathGraph 3) (isTree_pathGraph_add_one 2) 0 = 0 := by
  refine le_antisymm ((pruferLeafSeq_def (pathGraph 3) (isTree_pathGraph_add_one 2) 0).2
    ⟨fun j h ↦ absurd h (Fin.not_lt_zero j), 1, ⟨fun j h ↦ absurd h (Fin.not_lt_zero j),
      by simp [pathGraph_adj]⟩, fun w ⟨_, hw⟩ ↦ ?_⟩) (Fin.zero_le _)
  rw [pathGraph_adj] at hw; fin_cases w <;> simp at hw ⊢

/-- Positive `[Nontrivial]` witness on `Fin 3`: the path graph `0 — 1 — 2` has Prüfer code
`fun _ ↦ 1`. -/
theorem pruferCode_pathGraph_three :
    pruferCode (pathGraph 3) (isTree_pathGraph_add_one 2) = fun _ ↦ 1 := by
  funext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  symm; rw [← pruferCode_def (pathGraph 3) (isTree_pathGraph_add_one 2) 0 1,
    pruferLeafSeq_pathGraph_three]
  exact ⟨fun j h ↦ absurd h (Fin.not_lt_zero j), by simp [pathGraph_adj]⟩

/-- The final remaining edge of `pathGraph 3` is `s(1, 2)`. -/
theorem pruferLastEdge_pathGraph_three :
    pruferLastEdge (pathGraph 3) (isTree_pathGraph_add_one 2) = s((1 : Fin 3), 2) := by
  symm; rw [pruferLastEdge_def]
  refine ⟨by decide, ?_, ?_⟩ <;>
    · rintro ⟨j, hj⟩; obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [pruferLeafSeq_pathGraph_three] at hj; exact absurd hj (by decide)

/-- Decoding the constant sequence `fun _ : Fin 1 ↦ (1 : Fin 3)` recovers `pathGraph 3`. -/
theorem ofPruferCode_const_one_fin_three :
    ofPruferCode (fun _ : Fin 1 ↦ (1 : Fin 3)) = pathGraph 3 := by
  rw [← pruferCode_pathGraph_three, ofPruferCode_pruferCode]

/-- Negative `[Nontrivial]` witness on `Fin 3`: the edgeless (disconnected) graph `⊥` is not a
tree. -/
theorem not_isTree_bot_fin_three : ¬ (⊥ : SimpleGraph (Fin 3)).IsTree := fun h ↦ by
  have hcard := h.card_edgeFinset; simp at hcard

/-- Negative `[Nontrivial]` witness on `Fin 3`: the 3-cycle `cycleGraph 3` is not a tree. -/
theorem not_isTree_cycleGraph_three : ¬ (cycleGraph 3).IsTree := fun h ↦
  (isAcyclic_iff_free_cycleGraph.mp h.isAcyclic 3 le_rfl) ⟨Copy.id (cycleGraph 3)⟩

end Witnesses

end SimpleGraph
