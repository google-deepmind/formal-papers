module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity.FanAugmentation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Li–Li–Zhou Lower Bound for Generalized 3-Connectivity

This module proves the Li–Li–Zhou (2010) lower bound relating classical vertex connectivity
$\kappa(G)$ to generalized $3$-connectivity $\kappa_3(G)$ for finite simple graphs.

## Main results

- `SimpleGraph.IsVertexConnected.le_genConnectivity_three` and
  `SimpleGraph.IsVertexConnected.le_generalizedConnectivity_three`: if `G` is finite and
  `(4 * k + r)`-vertex-connected with `r ≤ 3`, then
  `((3 * k + (r + 1) / 2 : ℕ) : ℕ∞) ≤ G.genConnectivity 3` (and
  `3 * k + (r + 1) / 2 ≤ G.generalizedConnectivity 3` when `3 ≤ Nat.card V`).
- `SimpleGraph.le_genConnectivity_three_of_le_vertexConnectivity`,
  `SimpleGraph.le_genConnectivity_three_of_vertexConnectivity_eq`, and their
  `generalizedConnectivity` counterparts in terms of `G.vertexConnectivity`.
- Concrete sharpness witnesses across all four residue classes modulo `4`:
  `SimpleGraph.genConnectivity_top_fin_five_three` / `generalizedConnectivity_top_fin_five_three`
  ($\kappa_3(K_5) = 3$, $r = 0$),
  `SimpleGraph.genConnectivity_top_fin_six_three` / `generalizedConnectivity_top_fin_six_three`
  ($\kappa_3(K_6) = 4$, $r = 1$),
  `SimpleGraph.genConnectivity_top_fin_three_three` ($\kappa_3(K_3) = 1$, $r = 2$), and
  `SimpleGraph.genConnectivity_completeBipartite_three_three_three` /
  `generalizedConnectivity_completeBipartite_three_three_three` ($\kappa_3(K_{3,3}) = 2$, $r = 3$).

## References

* S. Li, X. Li, and W. Zhou, *Sharp bounds for the generalized connectivity $\kappa_3(G)$*,
  Discrete Mathematics 310 (2010), 2147–2163.
* Jing Wang, Zuozheng Zhang, Yuanqiu Huang, *The generalized 3-connectivity of burnt pancake
  graphs and godan graphs*, arXiv:2211.05619 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Walk, Path, and Subgraph Helpers -/

section WalkHelpers

private lemma idxOf_eq_iff_of_mem {α : Type*} [DecidableEq α] {l : List α} {u v : α}
    (hu : u ∈ l) (hv : v ∈ l) : l.idxOf u = l.idxOf v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  simp only [h] at h1
  exact h1.symm.trans h2

private lemma isPath_idxOf_le_iff_mem_takeUntil {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {a b t u : V} {p : G.Walk a b} (hp : p.IsPath)
    (ht : t ∈ p.support) (hu : u ∈ p.support) :
    u ∈ (p.takeUntil t ht).support ↔ p.support.idxOf u ≤ p.support.idxOf t := by
  let q := p.takeUntil t ht
  have hpref : q.support <+: p.support := p.support_takeUntil_prefix_support ht
  have hqlen : q.support.length = p.support.idxOf t + 1 := by
    rw [Walk.length_support, p.length_takeUntil ht]
  have hulen : p.support.idxOf u < p.support.length := List.idxOf_lt_length_of_mem hu
  constructor
  · intro huq
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp huq
    have hpeq : p.support[i]'(hi.trans_le hpref.length_le) = u :=
      (hpref.getElem hi).symm.trans hget
    have hidx : p.support.idxOf u = i :=
      hp.support_nodup.getElem_inj_iff.mp ((List.getElem_idxOf hulen).trans hpeq.symm)
    have : i < q.support.length := hi
    omega
  · intro hle
    have hiq : p.support.idxOf u < q.support.length := by omega
    exact List.mem_iff_getElem.mpr ⟨p.support.idxOf u, hiq,
      (hpref.getElem hiq).trans (List.getElem_idxOf hulen)⟩

private lemma isPath_idxOf_le_iff_mem_dropUntil {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {a b t u : V} {p : G.Walk a b} (hp : p.IsPath)
    (ht : t ∈ p.support) (hu : u ∈ p.support) :
    u ∈ (p.dropUntil t ht).support ↔ p.support.idxOf t ≤ p.support.idxOf u := by
  by_cases hut : u = t
  · subst hut; simp [Walk.start_mem_support]
  · have hidxne : p.support.idxOf u ≠ p.support.idxOf t :=
      fun h ↦ hut ((idxOf_eq_iff_of_mem hu ht).mp h)
    rw [show p.support.idxOf t ≤ p.support.idxOf u ↔
        ¬(p.support.idxOf u ≤ p.support.idxOf t) by omega,
      ← isPath_idxOf_le_iff_mem_takeUntil hp ht hu]
    refine ⟨fun hud hutake ↦ ?_, fun hnot ↦ ?_⟩
    · have hnil : ¬(p.dropUntil t ht).Nil := fun h ↦
        hut (List.mem_singleton.mp ((Walk.nil_iff_support_eq.mp h) ▸ hud))
      have hud_tail : u ∈ (p.dropUntil t ht).tail.support := by
        rw [Walk.support_tail_of_not_nil _ hnil]
        exact ((Walk.mem_support_iff _).mp hud).resolve_left hut
      have hp_app : ((p.takeUntil t ht).append (p.dropUntil t ht)).IsPath := by
        rwa [p.take_spec ht]
      exact (hp_app.disjoint_support_of_append hnil) hutake hud_tail
    · have hmem : u ∈ ((p.takeUntil t ht).append (p.dropUntil t ht)).support := by
        rwa [p.take_spec ht]
      exact ((Walk.mem_support_append_iff _ _).mp hmem).resolve_left hnot

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  rw [Walk.isPath_append]
  exact ⟨hp, hq.tail, List.disjoint_left.mpr fun v hvp hvq ↦
    hq.start_notMem_tail_support (hinter v hvp (List.mem_of_mem_tail hvq) ▸ hvq)⟩

private lemma walk_eq_of_length_eq_one {V : Type*} {G : SimpleGraph V} {x y : V}
    (p q : G.Walk x y) (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  cases p with
  | nil => simp at hp
  | cons _ p' => cases p' with
    | cons _ _ => simp at hp
    | nil => cases q with
      | nil => simp at hq
      | cons _ q' => cases q' with | nil => rfl | cons _ _ => simp at hq

private lemma pair_notMem_edges_of_mem_support {V : Type*} {G : SimpleGraph V}
    {a b m : V} {p : G.Walk a b} (hp : p.IsPath) (hm : m ∈ p.support)
    (hma : m ≠ a) (hmb : m ≠ b) : s(a, b) ∉ p.edges := fun he ↦ by
  have hlen := hp.length_eq_one_of_mem_edges he
  cases p with
  | nil => simp at hlen
  | cons _ p' => cases p' with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      exact hm.elim hma hmb
    | cons _ _ => simp at hlen

private lemma disjoint_edgeSet_of_inter_verts_subset_triple {V : Type*} {G : SimpleGraph V}
    {x y z : V} {H₁ H₂ : G.Subgraph} (hverts : H₁.verts ∩ H₂.verts ⊆ ({x, y, z} : Set V))
    (hxy : ¬(s(x, y) ∈ H₁.edgeSet ∧ s(x, y) ∈ H₂.edgeSet))
    (hxz : ¬(s(x, z) ∈ H₁.edgeSet ∧ s(x, z) ∈ H₂.edgeSet))
    (hyz : ¬(s(y, z) ∈ H₁.edgeSet ∧ s(y, z) ∈ H₂.edgeSet)) :
    Disjoint H₁.edgeSet H₂.edgeSet := by
  rw [Set.disjoint_left]; intro e he1 he2
  induction e using Sym2.ind with | _ u v =>
  have he1' := Subgraph.mem_edgeSet.mp he1; have he2' := Subgraph.mem_edgeSet.mp he2
  have huv : u ≠ v := (H₁.adj_sub he1').ne
  have hu := hverts ⟨H₁.edge_vert he1', H₂.edge_vert he2'⟩
  have hv := hverts ⟨H₁.edge_vert he1'.symm, H₂.edge_vert he2'.symm⟩
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap]

end WalkHelpers

/-! ### 2. Pruned-Support Two-Per-Path Fan Extraction -/

section PrunedSupportFan

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

private def intVerts {x y : V} (p : G.Walk x y) : Finset V :=
  (p.support.toFinset.erase x).erase y

private lemma mem_intVerts_iff {x y v : V} {p : G.Walk x y} :
    v ∈ intVerts p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  simp only [intVerts, mem_erase, List.mem_toFinset]; tauto

private lemma disjoint_intVerts {x y : V} {p q : G.Walk x y} (h : p.InternallyDisjoint q) :
    Disjoint (intVerts p) (intVerts q) := by
  rw [Finset.disjoint_left]
  intro v hvp hvq
  rw [mem_intVerts_iff] at hvp hvq
  exact (Walk.internallyDisjoint_def.mp h v hvp.1 hvq.1).elim hvp.2.1 hvp.2.2

private lemma length_eq_one_of_intVerts_eq_empty {x y : V} (hxy : x ≠ y) {p : G.Walk x y}
    (hp : p.IsPath) (hemp : intVerts p = ∅) : p.length = 1 := by
  have hsub : p.support.toFinset ⊆ {x, y} := fun v hv ↦ by
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact Finset.notMem_empty v (hemp ▸ mem_intVerts_iff.mpr ⟨List.mem_toFinset.mp hv, hnot⟩)
  have hcard : p.support.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hp.support_nodup]
    exact (card_le_card hsub).trans card_le_two
  have hpos : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hxy | cons _ _ => simp
  have := Walk.length_support p; omega

private def prunedSet {x y : V} (p : G.Walk x y) (T : Finset V) : Finset V :=
  (intVerts p).filter fun v ↦
    (∀ t ∈ T ∩ intVerts p, p.support.idxOf v ≤ p.support.idxOf t) ∨
    (∀ t ∈ T ∩ intVerts p, p.support.idxOf t ≤ p.support.idxOf v)

private lemma mem_prunedSet_iff {x y v : V} {p : G.Walk x y} {T : Finset V} :
    v ∈ prunedSet p T ↔ v ∈ intVerts p ∧
      ((∀ t ∈ T ∩ intVerts p, p.support.idxOf v ≤ p.support.idxOf t) ∨
       (∀ t ∈ T ∩ intVerts p, p.support.idxOf t ≤ p.support.idxOf v)) := by
  simp only [prunedSet, mem_filter]

private lemma prunedSet_subset_intVerts {x y : V} (p : G.Walk x y) (T : Finset V) :
    prunedSet p T ⊆ intVerts p := filter_subset _ _

private lemma prunedSet_anti {x y : V} (p : G.Walk x y) {T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) :
    prunedSet p T₂ ⊆ prunedSet p T₁ := fun _ hv ↦ by
  rw [mem_prunedSet_iff] at hv ⊢
  exact ⟨hv.1, hv.2.imp (fun hl t ht ↦ hl t (inter_subset_inter_right h ht))
    (fun hr t ht ↦ hr t (inter_subset_inter_right h ht))⟩

private lemma prunedSet_congr {x y : V} (p : G.Walk x y) {T₁ T₂ : Finset V}
    (h : T₁ ∩ intVerts p = T₂ ∩ intVerts p) : prunedSet p T₁ = prunedSet p T₂ := by
  simp only [prunedSet, h]

private lemma prunedSet_eq_intVerts_of_card_le_one {x y : V} {p : G.Walk x y} {T : Finset V}
    (hc : (T ∩ intVerts p).card ≤ 1) : prunedSet p T = intVerts p := by
  ext v
  simp only [mem_prunedSet_iff, and_iff_left_iff_imp]
  intro _
  by_cases hne : (T ∩ intVerts p).Nonempty
  · obtain ⟨c, hc_mem⟩ := hne
    rcases le_total (p.support.idxOf v) (p.support.idxOf c) with hle | hge
    · exact Or.inl fun t ht ↦ (Finset.card_le_one.mp hc t ht c hc_mem) ▸ hle
    · exact Or.inr fun t ht ↦ (Finset.card_le_one.mp hc t ht c hc_mem) ▸ hge
  · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]

private lemma inter_subset_prunedSet_of_card_le_two {x y : V} {p : G.Walk x y} {T : Finset V}
    (hc : (T ∩ intVerts p).card ≤ 2) : T ∩ intVerts p ⊆ prunedSet p T := by
  intro u hu
  rw [mem_prunedSet_iff]
  refine ⟨(mem_inter.mp hu).2, ?_⟩
  by_cases hall : ∀ t ∈ T ∩ intVerts p, p.support.idxOf u ≤ p.support.idxOf t
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨v, hv, hvu⟩ := hall
    have huv : u ≠ v := fun hEq ↦ by subst hEq; omega
    have hpair : T ∩ intVerts p = {u, v} := (eq_of_subset_of_card_le
      (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [card_pair huv]; exact hc)).symm
    refine Or.inr fun t ht ↦ ?_
    rw [hpair, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> omega

private lemma prunedSet_nonempty_of_intVerts_nonempty {x y : V} {p : G.Walk x y} {T : Finset V}
    (hne : (intVerts p).Nonempty) (hc : (T ∩ intVerts p).card ≤ 2) :
    (prunedSet p T).Nonempty := by
  by_cases hT : (T ∩ intVerts p).Nonempty
  · exact hT.mono (inter_subset_prunedSet_of_card_le_two hc)
  · rw [not_nonempty_iff_eq_empty] at hT
    rwa [prunedSet_eq_intVerts_of_card_le_one (by simp [hT])]

private lemma exists_ordered_pair_of_card_eq_two {x y : V} {p : G.Walk x y} {T : Finset V}
    (hc : (T ∩ intVerts p).card = 2) :
    ∃ a b : V, T ∩ intVerts p = {a, b} ∧ p.support.idxOf a < p.support.idxOf b := by
  obtain ⟨u, v, huv, hEq⟩ := card_eq_two.mp hc
  have hu_int : u ∈ T ∩ intVerts p := by simp [hEq]
  have hv_int : v ∈ T ∩ intVerts p := by simp [hEq]
  have hu_mem : u ∈ p.support := (mem_intVerts_iff.mp (mem_inter.mp hu_int).2).1
  have hv_mem : v ∈ p.support := (mem_intVerts_iff.mp (mem_inter.mp hv_int).2).1
  have hne_idx : p.support.idxOf u ≠ p.support.idxOf v :=
    fun h ↦ huv ((idxOf_eq_iff_of_mem hu_mem hv_mem).mp h)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · exact ⟨u, v, hEq, hlt⟩
  · exact ⟨v, u, by rw [pair_comm]; exact hEq, hgt⟩

private lemma inter_insert_erase_eq {S I : Finset V} {w u : V} (hw : w ∈ I) :
    (insert w (S.erase u)) ∩ I = insert w ((S ∩ I).erase u) := by
  ext z; simp only [mem_inter, mem_insert, mem_erase]
  exact ⟨by tauto, by rintro (rfl | h) <;> tauto⟩

private lemma exists_replace_of_mem_prunedSet_of_card_eq_two {x y : V} {p : G.Walk x y}
    {T : Finset V} (hc : (T ∩ intVerts p).card = 2) {w : V}
    (hw_pruned : w ∈ prunedSet p T) (hwT : w ∉ T) :
    ∃ u ∈ T ∩ intVerts p, ((insert w (T.erase u)) ∩ intVerts p).card = 2 ∧
      prunedSet p (insert w (T.erase u)) ⊆ prunedSet p T ∧
      u ∉ prunedSet p (insert w (T.erase u)) := by
  obtain ⟨a, b, hab_eq, hab_lt⟩ := exists_ordered_pair_of_card_eq_two hc
  have ha_mem : a ∈ T ∩ intVerts p := by simp [hab_eq]
  have hb_mem : b ∈ T ∩ intVerts p := by simp [hab_eq]
  have hab : a ≠ b := fun h ↦ by subst h; omega
  obtain ⟨hw_int, hw_ord⟩ := mem_prunedSet_iff.mp hw_pruned
  have hw_supp := (mem_intVerts_iff.mp hw_int).1
  have ha_supp := (mem_intVerts_iff.mp (mem_inter.mp ha_mem).2).1
  have hb_supp := (mem_intVerts_iff.mp (mem_inter.mp hb_mem).2).1
  have hwa : w ≠ a := fun h ↦ hwT (h ▸ (mem_inter.mp ha_mem).1)
  have hwb : w ≠ b := fun h ↦ hwT (h ▸ (mem_inter.mp hb_mem).1)
  have hwa_idx := mt (idxOf_eq_iff_of_mem hw_supp ha_supp).mp hwa
  have hwb_idx := mt (idxOf_eq_iff_of_mem hw_supp hb_supp).mp hwb
  rcases hw_ord with hleft | hright
  · have hwa_lt : p.support.idxOf w < p.support.idxOf a := lt_of_le_of_ne (hleft a ha_mem) hwa_idx
    have hinter_new : (insert w (T.erase a)) ∩ intVerts p = {w, b} := by
      rw [inter_insert_erase_eq hw_int, hab_eq, erase_insert_eq_erase,
        erase_eq_of_notMem (notMem_singleton.mpr hab)]
    refine ⟨a, ha_mem, by rw [hinter_new, card_pair hwb], fun z hz ↦ ?_, fun ha_in ↦ ?_⟩
    · rw [mem_prunedSet_iff] at hz ⊢; rw [hinter_new] at hz; rw [hab_eq]
      refine ⟨hz.1, hz.2.imp (fun hzl t ht ↦ ?_) (fun hzr t ht ↦ ?_)⟩
      · have := hzl w (by simp); rcases mem_insert.mp ht with rfl | ht' <;>
          [omega; (rw [mem_singleton.mp ht']; omega)]
      · have := hzr b (by simp); rcases mem_insert.mp ht with rfl | ht' <;>
          [omega; (rw [mem_singleton.mp ht']; omega)]
    · rw [mem_prunedSet_iff, hinter_new] at ha_in
      rcases ha_in.2 with hal | har <;> [have := hal w (by simp); have := har b (by simp)] <;> omega
  · have hbw_lt : p.support.idxOf b < p.support.idxOf w :=
      lt_of_le_of_ne (hright b hb_mem) (Ne.symm hwb_idx)
    have hinter_new : (insert w (T.erase b)) ∩ intVerts p = {a, w} := by
      rw [inter_insert_erase_eq hw_int, hab_eq, pair_comm a b, erase_insert_eq_erase,
        erase_eq_of_notMem (notMem_singleton.mpr hab.symm), pair_comm]
    refine ⟨b, hb_mem, by rw [hinter_new, card_pair hwa.symm], fun z hz ↦ ?_, fun hb_in ↦ ?_⟩
    · rw [mem_prunedSet_iff] at hz ⊢; rw [hinter_new] at hz; rw [hab_eq]
      refine ⟨hz.1, hz.2.imp (fun hzl t ht ↦ ?_) (fun hzr t ht ↦ ?_)⟩
      · have := hzl a (by simp); rcases mem_insert.mp ht with rfl | ht' <;>
          [omega; (rw [mem_singleton.mp ht']; omega)]
      · have := hzr w (by simp); rcases mem_insert.mp ht with rfl | ht' <;>
          [omega; (rw [mem_singleton.mp ht']; omega)]
    · rw [mem_prunedSet_iff, hinter_new] at hb_in
      rcases hb_in.2 with hbl | hbr <;> [have := hbl a (by simp); have := hbr w (by simp)] <;> omega

private def targetU {p : ℕ} (x y : V) (P : Fin p → G.Walk x y) (T : Finset V) : Finset V :=
  {x, y} ∪ Finset.univ.biUnion fun i ↦ prunedSet (P i) T

private def IsPrunedFan {p : ℕ} (x y z : V) (P : Fin p → G.Walk x y)
    (T : Finset V) (Q : ∀ t : V, G.Walk z t) : Prop :=
  T ⊆ {x, y} ∪ (Finset.univ.biUnion fun i ↦ intVerts (P i)) ∧
  (∀ i, (T ∩ intVerts (P i)).card ≤ 2) ∧
  (∀ t ∈ T, (Q t).IsPath) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∀ v ∈ (Q t₁).support, v ∈ (Q t₂).support → v = z) ∧
  (∀ t ∈ T, ∀ v ∈ (Q t).support, v ≠ t → v ∉ targetU x y P T)

private lemma notMem_targetU_of_notMem_support {p : ℕ} {x y z : V} (hxz : x ≠ z) (hyz : y ≠ z)
    {P : Fin p → G.Walk x y} (hP_noz : ∀ i, z ∉ (P i).support) (T : Finset V) :
    z ∉ targetU x y P T := by
  simp only [targetU, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_univ, true_and,
    not_or, not_exists]
  exact ⟨⟨hxz.symm, hyz.symm⟩, fun i hz ↦
    hP_noz i (mem_intVerts_iff.mp (prunedSet_subset_intVerts _ _ hz)).1⟩

private lemma subset_targetU_of_subset_union {p : ℕ} {x y : V} {P : Fin p → G.Walk x y}
    {T : Finset V} (hT_sub : T ⊆ {x, y} ∪ Finset.univ.biUnion fun i ↦ intVerts (P i))
    (hT_two : ∀ i, (T ∩ intVerts (P i)).card ≤ 2) :
    T ⊆ targetU x y P T := fun t ht ↦
  (mem_union.mp (hT_sub ht)).elim (mem_union_left _) fun hbi ↦ by
    obtain ⟨i, -, ht_int⟩ := mem_biUnion.mp hbi
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
      inter_subset_prunedSet_of_card_le_two (hT_two i) (mem_inter.mpr ⟨ht, ht_int⟩)⟩)

private lemma card_targetU_ge {p : ℕ} {x y : V} (hxy : x ≠ y)
    {P : Fin p → G.Walk x y} (hP_inj : Function.Injective P) (hP_path : ∀ i, (P i).IsPath)
    (hP_disj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {T : Finset V} (hT_two : ∀ i, (T ∩ intVerts (P i)).card ≤ 2) :
    p + 1 ≤ (targetU x y P T).card := by
  have hdisj_xy : Disjoint ({x, y} : Finset V)
      (Finset.univ.biUnion fun i ↦ prunedSet (P i) T) := Finset.disjoint_left.mpr fun v hv hbi ↦ by
    obtain ⟨i, -, hvp⟩ := mem_biUnion.mp hbi
    have hv_int := mem_intVerts_iff.mp (prunedSet_subset_intVerts _ _ hvp)
    rcases mem_insert.mp hv with rfl | hv'
    · exact hv_int.2.1 rfl
    · exact hv_int.2.2 (mem_singleton.mp hv')
  have hdisj_bi : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i ↦ prunedSet (P i) T) := fun i _ j _ hij ↦ (disjoint_intVerts (hP_disj hij)).mono
    (prunedSet_subset_intVerts _ _) (prunedSet_subset_intVerts _ _)
  have hcard_eq : (targetU x y P T).card = 2 + ∑ i : Fin p, (prunedSet (P i) T).card := by
    rw [targetU, card_union_of_disjoint hdisj_xy, card_pair hxy, card_biUnion hdisj_bi]
  let S_emp := Finset.univ.filter fun i : Fin p ↦ intVerts (P i) = ∅
  let S_ne := Finset.univ.filter fun i : Fin p ↦ (intVerts (P i)).Nonempty
  have hS_emp_le : S_emp.card ≤ 1 := card_le_one.mpr fun i hi j hj ↦ hP_inj
    (walk_eq_of_length_eq_one (P i) (P j)
      (length_eq_one_of_intVerts_eq_empty hxy (hP_path i) (mem_filter.mp hi).2)
      (length_eq_one_of_intVerts_eq_empty hxy (hP_path j) (mem_filter.mp hj).2))
  have hpart : S_ne.card + S_emp.card = p := by
    have hd : Disjoint S_ne S_emp := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (mem_filter.mp h1).2.ne_empty (mem_filter.mp h2).2
    have hu : S_ne ∪ S_emp = Finset.univ := by
      ext i; simp only [S_ne, S_emp, mem_union, mem_filter, mem_univ, true_and,
        ← not_nonempty_iff_eq_empty, iff_true]; exact em _
    have hc := congrArg Finset.card hu
    rwa [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at hc
  have hsum_ge : S_ne.card ≤ ∑ i : Fin p, (prunedSet (P i) T).card :=
    (by simp : S_ne.card = ∑ _i ∈ S_ne, 1).trans_le ((sum_le_sum fun i hi ↦ card_pos.mpr
      (prunedSet_nonempty_of_intVerts_nonempty (mem_filter.mp hi).2 (hT_two i))).trans
      (sum_le_sum_of_subset (filter_subset _ _)))
  omega

private lemma exists_pruned_fan [Finite V] {κ p : ℕ} (hG : G.IsVertexConnected κ)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hκp : κ ≤ p + 1)
    {P : Fin p → G.Walk x y} (hP_inj : Function.Injective P) (hP_path : ∀ i, (P i).IsPath)
    (hP_disj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hP_noz : ∀ i, z ∉ (P i).support)
    {T₀ : Finset V} (hT₀_xy : T₀ ⊆ {x, y}) (hT₀_card : T₀.card ≤ κ)
    (Q₀ : ∀ t : V, G.Walk z t) (hQ₀_path : ∀ t ∈ T₀, (Q₀ t).IsPath)
    (hQ₀_disj : ∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀, t₁ ≠ t₂ →
      ∀ v ∈ (Q₀ t₁).support, v ∈ (Q₀ t₂).support → v = z)
    (hQ₀_avoid : ∀ t ∈ T₀, ∀ v ∈ (Q₀ t).support, v ≠ t → v ∉ targetU x y P T₀) :
    ∃ (T : Finset V) (Q : ∀ t : V, G.Walk z t),
      T₀ ⊆ T ∧ T.card = κ ∧ IsPrunedFan x y z P T Q := by
  cases nonempty_fintype V
  have step : ∀ (m : ℕ) (T : Finset V) (Q : ∀ t : V, G.Walk z t),
      (κ - T.card) * (Fintype.card V + 1) + (targetU x y P T).card ≤ m →
      T₀ ⊆ T → T.card ≤ κ → IsPrunedFan x y z P T Q →
      ∃ (T' : Finset V) (Q' : ∀ t : V, G.Walk z t),
        T₀ ⊆ T' ∧ T'.card = κ ∧ IsPrunedFan x y z P T' Q' := by
    intro m; induction m with
    | zero =>
      rintro T _ hm _ _ ⟨_, hT_two, _⟩
      have := card_targetU_ge hxy hP_inj hP_path hP_disj hT_two; omega
    | succ m ih =>
      rintro T Q hm hT₀ hTk hFan
      by_cases hEq : T.card = κ
      · exact ⟨T, Q, hT₀, hEq, hFan⟩
      · obtain ⟨hT_all, hT_two, hQ_path, hQ_disj, hQ_avoid⟩ := hFan
        have hT_lt : T.card < κ := lt_of_le_of_ne hTk hEq
        have hzU : z ∉ targetU x y P T := notMem_targetU_of_notMem_support hxz hyz hP_noz T
        have hU_ge : κ ≤ (targetU x y P T).card :=
          hκp.trans (card_targetU_ge hxy hP_inj hP_path hP_disj hT_two)
        have hTU : T ⊆ targetU x y P T := subset_targetU_of_subset_union hT_all hT_two
        obtain ⟨w, Q_sub, hwU, hwT, hQs_path, hQs_disj, hQs_avoid⟩ :=
          hG.exists_fan_insert hzU hU_ge hTU hT_lt (fun t _ ↦ Q t)
            (fun t ht ↦ hQ_path t ht) (fun t₁ ht₁ t₂ ht₂ ↦ hQ_disj t₁ ht₁ t₂ ht₂)
            (fun t ht ↦ hQ_avoid t ht)
        let Q' : ∀ t : V, G.Walk z t := fun t ↦ if ht : t ∈ insert w T then Q_sub t ht else Q t
        have hQ'_path : ∀ t ∈ insert w T, (Q' t).IsPath := fun t ht ↦ by
          simpa only [Q', ht, ↓reduceDIte] using hQs_path t ht
        have hQ'_disj : ∀ t₁ ∈ insert w T, ∀ t₂ ∈ insert w T, t₁ ≠ t₂ →
            ∀ v ∈ (Q' t₁).support, v ∈ (Q' t₂).support → v = z :=
          fun t₁ ht₁ t₂ ht₂ hne v hv1 hv2 ↦ by
            simp only [Q', ht₁, ht₂, ↓reduceDIte] at hv1 hv2
            exact hQs_disj t₁ ht₁ t₂ ht₂ hne v hv1 hv2
        have hQ'_avoid : ∀ t ∈ insert w T, ∀ v ∈ (Q' t).support, v ≠ t → v ∉ targetU x y P T :=
          fun t ht v hv hvt ↦ by
            simp only [Q', ht, ↓reduceDIte] at hv
            exact hQs_avoid t ht v hv hvt
        have hw_all := (mem_union.mp hwU).elim (mem_union_left _) fun hbi ↦ by
          obtain ⟨i, -, hw_pr⟩ := mem_biUnion.mp hbi
          exact mem_union_right _
            (mem_biUnion.mpr ⟨i, mem_univ i, prunedSet_subset_intVerts _ _ hw_pr⟩)
        by_cases hw_sat : ∃ i : Fin p, w ∈ prunedSet (P i) T ∧ (T ∩ intVerts (P i)).card = 2
        · obtain ⟨i, hw_pr, hi2⟩ := hw_sat
          obtain ⟨u, hu_mem, hnew_card2, hpr_sub, hu_not_pr⟩ :=
            exists_replace_of_mem_prunedSet_of_card_eq_two hi2 hw_pr hwT
          let T_next := insert w (T.erase u)
          have huT : u ∈ T := (mem_inter.mp hu_mem).1
          have hu_int : u ∈ intVerts (P i) := (mem_inter.mp hu_mem).2
          have hcard_next : T_next.card = T.card := by
            rw [card_insert_of_notMem (fun h ↦ hwT (erase_subset u T h)), card_erase_of_mem huT]
            exact Nat.sub_add_cancel (card_pos.mpr ⟨u, huT⟩)
          have hu_not_T₀ : u ∉ T₀ := fun hu0 ↦ by
            have hv := mem_intVerts_iff.mp hu_int
            rcases mem_insert.mp (hT₀_xy hu0) with rfl | h'
            · exact hv.2.1 rfl
            · exact hv.2.2 (mem_singleton.mp h')
          have hT₀_next : T₀ ⊆ T_next := fun v hv ↦
            mem_insert_of_mem (mem_erase.mpr ⟨fun hvu ↦ hu_not_T₀ (hvu ▸ hv), hT₀ hv⟩)
          have hinter_other : ∀ j : Fin p, j ≠ i →
              T_next ∩ intVerts (P j) = T ∩ intVerts (P j) := fun j hji ↦ by
            have hdisj_ij := disjoint_intVerts (hP_disj (Ne.symm hji))
            have hw_not_j := Finset.disjoint_left.mp hdisj_ij (prunedSet_subset_intVerts _ _ hw_pr)
            have hu_not_j := Finset.disjoint_left.mp hdisj_ij hu_int
            ext z; simp only [T_next, mem_inter, mem_insert, mem_erase]
            exact ⟨by rintro ⟨rfl | ⟨_, hzT⟩, hzJ⟩
                      · exact absurd hzJ hw_not_j
                      · exact ⟨hzT, hzJ⟩,
                   fun ⟨hzT, hzJ⟩ ↦ ⟨Or.inr ⟨fun hzu ↦ hu_not_j (hzu ▸ hzJ), hzT⟩, hzJ⟩⟩
          have hT_next_two : ∀ j : Fin p, (T_next ∩ intVerts (P j)).card ≤ 2 := fun j ↦
            if hji : j = i then hji ▸ hnew_card2.le else (hinter_other j hji).symm ▸ hT_two j
          have hU_sub : targetU x y P T_next ⊆ targetU x y P T := fun z hz ↦
            (mem_union.mp hz).elim (mem_union_left _) fun hbi ↦ by
              obtain ⟨j, -, hzj⟩ := mem_biUnion.mp hbi
              refine mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩)
              by_cases hji : j = i
              · exact hji ▸ hpr_sub (hji ▸ hzj)
              · rwa [prunedSet_congr (P j) (hinter_other j hji)] at hzj
          have hu_not_UT_next : u ∉ targetU x y P T_next := by
            simp only [targetU, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_univ,
              true_and, not_or, not_exists]
            have hv := mem_intVerts_iff.mp hu_int
            refine ⟨⟨hv.2.1, hv.2.2⟩, fun j huj ↦ ?_⟩
            by_cases hji : j = i
            · exact hu_not_pr (hji ▸ huj)
            · exact Finset.disjoint_left.mp (disjoint_intVerts (hP_disj (Ne.symm hji)))
                hu_int (prunedSet_subset_intVerts _ _ huj)
          have hU_lt : (targetU x y P T_next).card < (targetU x y P T).card :=
            card_lt_card (ssubset_iff_subset_not_subset.mpr
              ⟨hU_sub, fun h ↦ hu_not_UT_next (h (hTU huT))⟩)
          have hsub_ins : T_next ⊆ insert w T := insert_subset_insert w (erase_subset u T)
          exact ih T_next Q' (by rw [hcard_next]; omega) hT₀_next (hcard_next ▸ hTk)
            ⟨insert_subset hw_all ((erase_subset u T).trans hT_all), hT_next_two,
              fun t ht ↦ hQ'_path t (hsub_ins ht),
              fun t₁ ht₁ t₂ ht₂ hne ↦ hQ'_disj t₁ (hsub_ins ht₁) t₂ (hsub_ins ht₂) hne,
              fun t ht v hv hvt hvU ↦ hQ'_avoid t (hsub_ins ht) v hv hvt (hU_sub hvU)⟩
        · let T_next := insert w T
          have hcard_next : T_next.card = T.card + 1 := card_insert_of_notMem hwT
          have hT_next_two : ∀ j : Fin p, (T_next ∩ intVerts (P j)).card ≤ 2 := fun j ↦ by
            by_cases hwj : w ∈ intVerts (P j)
            · have hj_le1 : (T ∩ intVerts (P j)).card ≤ 1 := by
                by_contra hgt
                have hj2 : (T ∩ intVerts (P j)).card = 2 := by have := hT_two j; omega
                have hw_in_pr : w ∈ prunedSet (P j) T := by
                  rcases mem_union.mp hwU with hxy_w | hbi
                  · have hv := mem_intVerts_iff.mp hwj
                    rcases mem_insert.mp hxy_w with rfl | h'
                    · exact absurd rfl hv.2.1
                    · exact absurd (mem_singleton.mp h') hv.2.2
                  · obtain ⟨i, -, hw_pri⟩ := mem_biUnion.mp hbi
                    by_cases hij : i = j
                    · exact hij ▸ hw_pri
                    · exact absurd hwj (Finset.disjoint_left.mp
                        (disjoint_intVerts (hP_disj hij)) (prunedSet_subset_intVerts _ _ hw_pri))
                exact hw_sat ⟨j, hw_in_pr, hj2⟩
              have heq_ins : T_next ∩ intVerts (P j) = insert w (T ∩ intVerts (P j)) := by
                ext z; simp only [T_next, mem_inter, mem_insert]
                exact ⟨by tauto, by rintro (rfl | h) <;> tauto⟩
              rw [heq_ins]; exact (card_insert_le w _).trans (by omega)
            · have heq_same : T_next ∩ intVerts (P j) = T ∩ intVerts (P j) := by
                ext z; simp only [T_next, mem_inter, mem_insert]
                exact ⟨fun ⟨h1, hzJ⟩ ↦ ⟨h1.resolve_left (fun hEq ↦ hwj (hEq ▸ hzJ)), hzJ⟩,
                  fun ⟨hzT, hzJ⟩ ↦ ⟨Or.inr hzT, hzJ⟩⟩
              rw [heq_same]; exact hT_two j
          have hU_sub : targetU x y P T_next ⊆ targetU x y P T := fun z hz ↦
            (mem_union.mp hz).elim (mem_union_left _) fun hbi ↦ by
              obtain ⟨j, -, hzj⟩ := mem_biUnion.mp hbi
              exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j,
                prunedSet_anti (P j) (subset_insert w T) hzj⟩)
          have hU_card_le : (targetU x y P T_next).card ≤ Fintype.card V := card_le_univ _
          have hm_next :
              (κ - T_next.card) * (Fintype.card V + 1) + (targetU x y P T_next).card ≤ m := by
            have hdecomp : κ - T.card = (κ - (T.card + 1)) + 1 := by omega
            rw [hcard_next]; rw [hdecomp, Nat.add_mul, one_mul] at hm; omega
          exact ih T_next Q' hm_next (hT₀.trans (subset_insert w T)) (by omega)
            ⟨insert_subset hw_all hT_all, hT_next_two, hQ'_path, hQ'_disj,
              fun t ht v hv hvt hvU ↦ hQ'_avoid t ht v hv hvt (hU_sub hvU)⟩
  refine step ((κ - T₀.card) * (Fintype.card V + 1) + (targetU x y P T₀).card) T₀ Q₀ le_rfl
    Subset.rfl hT₀_card ⟨hT₀_xy.trans subset_union_left, fun i ↦ ?_, hQ₀_path, hQ₀_disj, hQ₀_avoid⟩
  have hemp : T₀ ∩ intVerts (P i) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv0i ↦ by
    have hv := mem_intVerts_iff.mp (mem_inter.mp hv0i).2
    rcases mem_insert.mp (hT₀_xy (mem_inter.mp hv0i).1) with rfl | h'
    · exact hv.2.1 rfl
    · exact hv.2.2 (mem_singleton.mp h')
  simp [hemp]

end PrunedSupportFan

/-! ### 3. Three-Pile Heterogeneous Pairing and Tree Assembly -/

section ThreePileAssembly

private lemma assemble_trees_from_three_piles {V : Type*} {G : SimpleGraph V}
    {x y z : V} {n₁ B_cnt X_cnt Y_cnt : ℕ}
    (Tree₁ : Fin n₁ → G.Subgraph) (Pxy : Fin B_cnt → G.Walk x y)
    (Pxz : Fin X_cnt → G.Walk x z) (Pyz : Fin Y_cnt → G.Walk y z)
    (hTree₁ : ∀ i, (Tree₁ i).IsSubtree ∧ ({x, y, z} : Set V) ⊆ (Tree₁ i).verts ∧
      s(x, y) ∉ (Tree₁ i).edgeSet ∧ s(x, z) ∉ (Tree₁ i).edgeSet ∧ s(y, z) ∉ (Tree₁ i).edgeSet)
    (hPxy : ∀ i, (Pxy i).IsPath ∧ z ∉ (Pxy i).support)
    (hPxz : ∀ i, (Pxz i).IsPath ∧ y ∉ (Pxz i).support)
    (hPyz : ∀ i, (Pyz i).IsPath ∧ x ∉ (Pyz i).support)
    (hxy_uniq : ∀ i j, s(x, y) ∈ (Pxy i).edges → s(x, y) ∈ (Pxy j).edges → i = j)
    (hxz_uniq : ∀ i j, s(x, z) ∈ (Pxz i).edges → s(x, z) ∈ (Pxz j).edges → i = j)
    (hyz_uniq : ∀ i j, s(y, z) ∈ (Pyz i).edges → s(y, z) ∈ (Pyz j).edges → i = j)
    (hdisj_verts : Pairwise fun (α β : Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) ↦
      (match α with
        | .inl i => (Tree₁ i).verts | .inr (.inl i) => (Pxy i).toSubgraph.verts
        | .inr (.inr (.inl i)) => (Pxz i).toSubgraph.verts
        | .inr (.inr (.inr i)) => (Pyz i).toSubgraph.verts) ∩
      (match β with
        | .inl i => (Tree₁ i).verts | .inr (.inl i) => (Pxy i).toSubgraph.verts
        | .inr (.inr (.inl i)) => (Pxz i).toSubgraph.verts
        | .inr (.inr (.inr i)) => (Pyz i).toSubgraph.verts) ⊆ ({x, y, z} : Set V))
    {a b c : ℕ} (hab : a + b ≤ B_cnt) (hac : a + c ≤ X_cnt) (hbc : b + c ≤ Y_cnt) :
    ∃ T : (Fin n₁ ⊕ Fin a ⊕ Fin b ⊕ Fin c) → G.Subgraph,
      G.IsInternallyDisjointSteinerFamily ({x, y, z} : Set V) T := by
  let pieceVerts : Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt → Set V
    | .inl i => (Tree₁ i).verts | .inr (.inl i) => (Pxy i).toSubgraph.verts
    | .inr (.inr (.inl i)) => (Pxz i).toSubgraph.verts
    | .inr (.inr (.inr i)) => (Pyz i).toSubgraph.verts
  let T : (Fin n₁ ⊕ Fin a ⊕ Fin b ⊕ Fin c) → G.Subgraph
    | .inl i => Tree₁ i
    | .inr (.inl i) => (Pxy ⟨i.val, by omega⟩).toSubgraph ⊔ (Pxz ⟨i.val, by omega⟩).toSubgraph
    | .inr (.inr (.inl i)) =>
      (Pxy ⟨a + i.val, by omega⟩).toSubgraph ⊔ (Pyz ⟨i.val, by omega⟩).toSubgraph
    | .inr (.inr (.inr i)) =>
      (Pxz ⟨a + i.val, by omega⟩).toSubgraph ⊔ (Pyz ⟨b + i.val, by omega⟩).reverse.toSubgraph
  have hT_sub : ∀ idx, (T idx).IsSubtree := by
    rintro (i | i | i | i)
    · exact (hTree₁ i).1
    · refine ((hPxy _).1).isSubtree_toSubgraph.sup_isPath ((hPxz _).1)
        (Walk.start_mem_verts_toSubgraph _) fun w hw1 hw2 ↦ ?_
      have hint := hdisj_verts (by simp : (Sum.inr (Sum.inl ⟨i.val, _⟩) :
        Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) ≠ Sum.inr (Sum.inr (Sum.inl ⟨i.val, _⟩)))
        ⟨hw2, ((Pxz _).mem_verts_toSubgraph).mpr hw1⟩
      rcases hint with rfl | rfl | rfl
      · rfl
      · exact absurd hw1 (hPxz _).2
      · exact absurd (((Pxy _).mem_verts_toSubgraph).mp hw2) (hPxy _).2
    · refine ((hPxy _).1).isSubtree_toSubgraph.sup_isPath ((hPyz _).1)
        (Walk.end_mem_verts_toSubgraph _) fun w hw1 hw2 ↦ ?_
      have hint := hdisj_verts (by simp : (Sum.inr (Sum.inl ⟨a + i.val, _⟩) :
        Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) ≠ Sum.inr (Sum.inr (Sum.inr ⟨i.val, _⟩)))
        ⟨hw2, ((Pyz _).mem_verts_toSubgraph).mpr hw1⟩
      rcases hint with rfl | rfl | rfl
      · exact absurd hw1 (hPyz _).2
      · rfl
      · exact absurd (((Pxy _).mem_verts_toSubgraph).mp hw2) (hPxy _).2
    · refine ((hPxz _).1).isSubtree_toSubgraph.sup_isPath ((hPyz _).1.reverse)
        (Walk.end_mem_verts_toSubgraph _) fun w hw1 hw2 ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hw1
      have hint := hdisj_verts (by simp : (Sum.inr (Sum.inr (Sum.inl ⟨a + i.val, _⟩)) :
        Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) ≠ Sum.inr (Sum.inr (Sum.inr ⟨b + i.val, _⟩)))
        ⟨hw2, ((Pyz _).mem_verts_toSubgraph).mpr hw1⟩
      rcases hint with rfl | rfl | rfl
      · exact absurd hw1 (hPyz _).2
      · exact absurd (((Pxz _).mem_verts_toSubgraph).mp hw2) (hPxz _).2
      · rfl
  have hT_verts_sub : ∀ idx, ({x, y, z} : Set V) ⊆ (T idx).verts := by
    rintro (i | i | i | i)
    · exact (hTree₁ i).2.1
    · rintro u (rfl | rfl | rfl) <;> [exact Or.inl (Walk.start_mem_verts_toSubgraph _);
        exact Or.inl (Walk.end_mem_verts_toSubgraph _);
        exact Or.inr (Walk.end_mem_verts_toSubgraph _)]
    · rintro u (rfl | rfl | rfl) <;> [exact Or.inl (Walk.start_mem_verts_toSubgraph _);
        exact Or.inl (Walk.end_mem_verts_toSubgraph _);
        exact Or.inr (Walk.end_mem_verts_toSubgraph _)]
    · rintro u (rfl | rfl | rfl) <;> [exact Or.inl (Walk.start_mem_verts_toSubgraph _);
        exact Or.inr (Walk.end_mem_verts_toSubgraph _);
        exact Or.inl (Walk.end_mem_verts_toSubgraph _)]
  let usesPiece : (Fin n₁ ⊕ Fin a ⊕ Fin b ⊕ Fin c) →
      (Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) → Prop
    | .inl i, π => π = .inl i ∨ π = .inl i
    | .inr (.inl i), π =>
      π = .inr (.inl ⟨i.val, by omega⟩) ∨ π = .inr (.inr (.inl ⟨i.val, by omega⟩))
    | .inr (.inr (.inl i)), π =>
      π = .inr (.inl ⟨a + i.val, by omega⟩) ∨ π = .inr (.inr (.inr ⟨i.val, by omega⟩))
    | .inr (.inr (.inr i)), π =>
      π = .inr (.inr (.inl ⟨a + i.val, by omega⟩)) ∨ π = .inr (.inr (.inr ⟨b + i.val, by omega⟩))
  have hverts_to_piece : ∀ idx u, u ∈ (T idx).verts →
      ∃ π, usesPiece idx π ∧ u ∈ pieceVerts π := by
    rintro (i | i | i | i) u hu
    · exact ⟨.inl i, Or.inl rfl, hu⟩
    · exact hu.elim (⟨_, Or.inl rfl, ·⟩) (⟨_, Or.inr rfl, ·⟩)
    · exact hu.elim (⟨_, Or.inl rfl, ·⟩) (⟨_, Or.inr rfl, ·⟩)
    · refine hu.elim (⟨_, Or.inl rfl, ·⟩) fun hu2 ↦ ⟨_, Or.inr rfl, ?_⟩
      rwa [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse,
        ← Walk.mem_verts_toSubgraph] at hu2
  have huses_disj : ∀ {idx₁ idx₂ π}, usesPiece idx₁ π → usesPiece idx₂ π → idx₁ = idx₂ := by
    rintro (i₁ | i₁ | i₁ | i₁) (i₂ | i₂ | i₂ | i₂) π (rfl | rfl) h2 <;>
      rcases h2 with h2 | h2 <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at h2 ⊢ <;> omega
  have hT_inter : ∀ {idx₁ idx₂}, idx₁ ≠ idx₂ →
      (T idx₁).verts ∩ (T idx₂).verts = ({x, y, z} : Set V) := fun {idx₁ idx₂} hne ↦ by
    refine subset_antisymm (fun u ⟨hu1, hu2⟩ ↦ ?_)
      (Set.subset_inter (hT_verts_sub idx₁) (hT_verts_sub idx₂))
    obtain ⟨π₁, hπ₁, huπ₁⟩ := hverts_to_piece idx₁ u hu1
    obtain ⟨π₂, hπ₂, huπ₂⟩ := hverts_to_piece idx₂ u hu2
    exact hdisj_verts (fun hEq ↦ hne (huses_disj hπ₁ (by rwa [hEq]))) ⟨huπ₁, huπ₂⟩
  have hnot_snd : ∀ {s t u v : V} (p : G.Walk s t), v ∉ p.support →
      s(u, v) ∉ p.toSubgraph.edgeSet := fun p hv he ↦
    hv (p.snd_mem_support_of_mem_edges (by simpa [Walk.edgeSet_toSubgraph] using he))
  have hnot_fst : ∀ {s t u v : V} (p : G.Walk s t), u ∉ p.support →
      s(u, v) ∉ p.toSubgraph.edgeSet := fun p hu he ↦
    hu (p.fst_mem_support_of_mem_edges (by simpa [Walk.edgeSet_toSubgraph] using he))
  have hrev_edge : ∀ j (e : Sym2 V),
      e ∈ (Pyz j).reverse.toSubgraph.edgeSet ↔ e ∈ (Pyz j).toSubgraph.edgeSet := fun j e ↦ by
    simp [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]
  have howner_xy : ∀ idx, s(x, y) ∈ (T idx).edgeSet →
      ∃ j : Fin B_cnt, usesPiece idx (.inr (.inl j)) ∧ s(x, y) ∈ (Pxy j).edges := by
    rintro (i | i | i | i) he
    · exact absurd he (hTree₁ i).2.2.1
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact ⟨_, Or.inl rfl, by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he1⟩
      · exact absurd he2 (hnot_snd _ (hPxz _).2)
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact ⟨_, Or.inl rfl, by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he1⟩
      · exact absurd he2 (hnot_fst _ (hPyz _).2)
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_snd _ (hPxz _).2)
      · exact absurd ((hrev_edge _ _).mp he2) (hnot_fst _ (hPyz _).2)
  have howner_xz : ∀ idx, s(x, z) ∈ (T idx).edgeSet →
      ∃ j : Fin X_cnt, usesPiece idx (.inr (.inr (.inl j))) ∧ s(x, z) ∈ (Pxz j).edges := by
    rintro (i | i | i | i) he
    · exact absurd he (hTree₁ i).2.2.2.1
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_snd _ (hPxy _).2)
      · exact ⟨_, Or.inr rfl, by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he2⟩
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_snd _ (hPxy _).2)
      · exact absurd he2 (hnot_fst _ (hPyz _).2)
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact ⟨_, Or.inl rfl, by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he1⟩
      · exact absurd ((hrev_edge _ _).mp he2) (hnot_fst _ (hPyz _).2)
  have howner_yz : ∀ idx, s(y, z) ∈ (T idx).edgeSet →
      ∃ j : Fin Y_cnt, usesPiece idx (.inr (.inr (.inr j))) ∧ s(y, z) ∈ (Pyz j).edges := by
    rintro (i | i | i | i) he
    · exact absurd he (hTree₁ i).2.2.2.2
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_snd _ (hPxy _).2)
      · exact absurd he2 (hnot_fst _ (hPxz _).2)
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_snd _ (hPxy _).2)
      · exact ⟨_, Or.inr rfl, by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he2⟩
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with he1 | he2
      · exact absurd he1 (hnot_fst _ (hPxz _).2)
      · exact ⟨_, Or.inr rfl,
          by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using (hrev_edge _ _).mp he2⟩
  refine ⟨T, fun idx ↦ ⟨hT_sub idx, hT_verts_sub idx⟩, fun idx₁ idx₂ hne ↦ ⟨hT_inter hne,
    disjoint_edgeSet_of_inter_verts_subset_triple (hT_inter hne).le
      (fun ⟨h1, h2⟩ ↦ ?_) (fun ⟨h1, h2⟩ ↦ ?_) (fun ⟨h1, h2⟩ ↦ ?_)⟩⟩
  · obtain ⟨j₁, hu₁, he₁⟩ := howner_xy idx₁ h1; obtain ⟨j₂, hu₂, he₂⟩ := howner_xy idx₂ h2
    exact hne (huses_disj hu₁ ((hxy_uniq j₁ j₂ he₁ he₂) ▸ hu₂))
  · obtain ⟨j₁, hu₁, he₁⟩ := howner_xz idx₁ h1; obtain ⟨j₂, hu₂, he₂⟩ := howner_xz idx₂ h2
    exact hne (huses_disj hu₁ ((hxz_uniq j₁ j₂ he₁ he₂) ▸ hu₂))
  · obtain ⟨j₁, hu₁, he₁⟩ := howner_yz idx₁ h1; obtain ⟨j₂, hu₂, he₂⟩ := howner_yz idx₂ h2
    exact hne (huses_disj hu₁ ((hyz_uniq j₁ j₂ he₁ he₂) ▸ hu₂))

private lemma exists_trees_of_pruned_fan {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {k r p : ℕ} (hr : r ≤ 3)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {P : Fin p → G.Walk x y} (hP_inj : Function.Injective P) (hP_path : ∀ i, (P i).IsPath)
    (hP_disj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hP_noz : ∀ i, z ∉ (P i).support)
    {T : Finset V} {Q : ∀ t : V, G.Walk z t}
    (hT_card : T.card = 4 * k + r) (hFan : IsPrunedFan x y z P T Q)
    (hcase : p = 4 * k + r ∨ (3 ≤ 4 * k + r ∧ p = 4 * k + r - 1 ∧ x ∈ T ∧ y ∈ T)) :
    ∃ Trees : Fin (3 * k + (r + 1) / 2) → G.Subgraph,
      G.IsInternallyDisjointSteinerFamily ({x, y, z} : Set V) Trees := by
  obtain ⟨hT_all, hT_two, hQ_path, hQ_disj, hQ_avoid⟩ := hFan
  let U := targetU x y P T
  have hxU : x ∈ U := mem_union_left _ (by simp)
  have hyU : y ∈ U := mem_union_left _ (by simp)
  let I₀ := Finset.univ.filter fun i : Fin p ↦ (T ∩ intVerts (P i)).card = 0
  let I₁ := Finset.univ.filter fun i : Fin p ↦ (T ∩ intVerts (P i)).card = 1
  let I₂ := Finset.univ.filter fun i : Fin p ↦ (T ∩ intVerts (P i)).card = 2
  have h1_ex : ∀ i : {i : Fin p // i ∈ I₁}, ∃ v, T ∩ intVerts (P i.val) = {v} :=
    fun i ↦ card_eq_one.mp (mem_filter.mp i.property).2
  let vOf (i : {i : Fin p // i ∈ I₁}) : V := (h1_ex i).choose
  have hvOf_eq : ∀ i, T ∩ intVerts (P i.val) = {vOf i} := fun i ↦ (h1_ex i).choose_spec
  have h2_ex : ∀ i : {i : Fin p // i ∈ I₂}, ∃ a b, T ∩ intVerts (P i.val) = {a, b} ∧
      (P i.val).support.idxOf a < (P i.val).support.idxOf b :=
    fun i ↦ exists_ordered_pair_of_card_eq_two (mem_filter.mp i.property).2
  let aOf (i : {i : Fin p // i ∈ I₂}) : V := (h2_ex i).choose
  let bOf (i : {i : Fin p // i ∈ I₂}) : V := (h2_ex i).choose_spec.choose
  have habOf_eq : ∀ i, T ∩ intVerts (P i.val) = {aOf i, bOf i} :=
    fun i ↦ (h2_ex i).choose_spec.choose_spec.1
  have habOf_lt : ∀ i, (P i.val).support.idxOf (aOf i) < (P i.val).support.idxOf (bOf i) :=
    fun i ↦ (h2_ex i).choose_spec.choose_spec.2
  have haOf_mem : ∀ i, aOf i ∈ T ∩ intVerts (P i.val) := fun i ↦ by simp [habOf_eq i]
  have hbOf_mem : ∀ i, bOf i ∈ T ∩ intVerts (P i.val) := fun i ↦ by simp [habOf_eq i]
  have hvOf_mem : ∀ i, vOf i ∈ T ∩ intVerts (P i.val) := fun i ↦ by simp [hvOf_eq i]
  have haOf_supp : ∀ i, aOf i ∈ (P i.val).support :=
    fun i ↦ (mem_intVerts_iff.mp (mem_inter.mp (haOf_mem i)).2).1
  have hbOf_supp : ∀ i, bOf i ∈ (P i.val).support :=
    fun i ↦ (mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem i)).2).1
  let ι₁ := {i : Fin p // i ∈ I₁}
  let ι_xy := {i : Fin p // i ∈ I₀}
  let ι_xz := {i : Fin p // i ∈ I₂} ⊕ {u : V // u ∈ T ∩ {x}}
  let ι_yz := {i : Fin p // i ∈ I₂} ⊕ {u : V // u ∈ T ∩ {y}}
  let rawTree₁ (i : ι₁) : G.Subgraph := (P i.val).toSubgraph ⊔ (Q (vOf i)).reverse.toSubgraph
  let rawPxy (i : ι_xy) : G.Walk x y := P i.val
  let rawPxz : ι_xz → G.Walk x z
    | .inl i => ((P i.val).takeUntil (aOf i) (haOf_supp i)).append (Q (aOf i)).reverse
    | .inr _ => (Q x).reverse
  let rawPyz : ι_yz → G.Walk y z
    | .inl i => ((P i.val).dropUntil (bOf i) (hbOf_supp i)).reverse.append (Q (bOf i)).reverse
    | .inr _ => (Q y).reverse
  have htake_in_U : ∀ (i : {i : Fin p // i ∈ I₂}) u,
      u ∈ ((P i.val).takeUntil (aOf i) (haOf_supp i)).support →
        u ≠ y ∧ (u = x ∨ (u ∈ intVerts (P i.val) ∧
          (P i.val).support.idxOf u ≤ (P i.val).support.idxOf (aOf i))) ∧ u ∈ U := fun i u hu ↦ by
    have hu_supp := Walk.support_takeUntil_subset_support _ _ hu
    have hu_le := (isPath_idxOf_le_iff_mem_takeUntil (hP_path i.val) (haOf_supp i) hu_supp).mp hu
    have hy_ge := (isPath_idxOf_le_iff_mem_dropUntil (hP_path i.val) (hbOf_supp i)
      (Walk.end_mem_support _)).mp (Walk.end_mem_support _)
    have huy : u ≠ y := fun hEq ↦ by subst hEq; have := habOf_lt i; omega
    by_cases hux : u = x
    · exact ⟨huy, Or.inl hux, hux ▸ hxU⟩
    · have hu_int : u ∈ intVerts (P i.val) := mem_intVerts_iff.mpr ⟨hu_supp, hux, huy⟩
      refine ⟨huy, Or.inr ⟨hu_int, hu_le⟩, mem_union_right _ (mem_biUnion.mpr ⟨i.val, mem_univ _,
        mem_prunedSet_iff.mpr ⟨hu_int, Or.inl fun t ht ↦ ?_⟩⟩)⟩
      rw [habOf_eq i] at ht; rcases mem_insert.mp ht with rfl | ht'
      · exact hu_le
      · rw [mem_singleton.mp ht']; have := habOf_lt i; omega
  have hdrop_in_U : ∀ (i : {i : Fin p // i ∈ I₂}) u,
      u ∈ ((P i.val).dropUntil (bOf i) (hbOf_supp i)).support →
        u ≠ x ∧ (u = y ∨ (u ∈ intVerts (P i.val) ∧
          (P i.val).support.idxOf (bOf i) ≤ (P i.val).support.idxOf u)) ∧ u ∈ U := fun i u hu ↦ by
    have hu_supp := Walk.support_dropUntil_subset_support _ _ hu
    have hu_ge := (isPath_idxOf_le_iff_mem_dropUntil (hP_path i.val) (hbOf_supp i) hu_supp).mp hu
    have hx_le := (isPath_idxOf_le_iff_mem_takeUntil (hP_path i.val) (haOf_supp i)
      (Walk.start_mem_support _)).mp (Walk.start_mem_support _)
    have hux : u ≠ x := fun hEq ↦ by subst hEq; have := habOf_lt i; omega
    by_cases huy : u = y
    · exact ⟨hux, Or.inl huy, huy ▸ hyU⟩
    · have hu_int : u ∈ intVerts (P i.val) := mem_intVerts_iff.mpr ⟨hu_supp, hux, huy⟩
      refine ⟨hux, Or.inr ⟨hu_int, hu_ge⟩, mem_union_right _ (mem_biUnion.mpr ⟨i.val, mem_univ _,
        mem_prunedSet_iff.mpr ⟨hu_int, Or.inr fun t ht ↦ ?_⟩⟩)⟩
      rw [habOf_eq i] at ht; rcases mem_insert.mp ht with rfl | ht'
      · have := habOf_lt i; omega
      · rw [mem_singleton.mp ht']; exact hu_ge
  have hrawTree₁ : ∀ i : ι₁, (rawTree₁ i).IsSubtree ∧ ({x, y, z} : Set V) ⊆ (rawTree₁ i).verts ∧
      s(x, y) ∉ (rawTree₁ i).edgeSet ∧ s(x, z) ∉ (rawTree₁ i).edgeSet ∧
      s(y, z) ∉ (rawTree₁ i).edgeSet := fun i ↦ by
    have hvT : vOf i ∈ T := (mem_inter.mp (hvOf_mem i)).1
    have hv_int := mem_intVerts_iff.mp (mem_inter.mp (hvOf_mem i)).2
    have hpr_eq := prunedSet_eq_intVerts_of_card_le_one (mem_filter.mp i.property).2.le
    have hP_in_U : ∀ u ∈ (P i.val).support, u ∈ U := fun u hu ↦
      if hux : u = x then hux ▸ hxU else if huy : u = y then huy ▸ hyU
      else mem_union_right _ (mem_biUnion.mpr ⟨i.val, mem_univ _,
        hpr_eq ▸ mem_intVerts_iff.mpr ⟨hu, hux, huy⟩⟩)
    have hsub : (rawTree₁ i).IsSubtree := by
      refine (hP_path i.val).isSubtree_toSubgraph.sup_isPath ((hQ_path (vOf i) hvT).reverse)
        (((P i.val).mem_verts_toSubgraph).mpr hv_int.1) fun u huQ huP ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at huQ
      by_contra huv
      exact hQ_avoid (vOf i) hvT u huQ huv (hP_in_U u (((P i.val).mem_verts_toSubgraph).mp huP))
    have hx_not_Q : x ∉ (Q (vOf i)).support :=
      fun hxQ ↦ hQ_avoid (vOf i) hvT x hxQ hv_int.2.1.symm hxU
    have hy_not_Q : y ∉ (Q (vOf i)).support :=
      fun hyQ ↦ hQ_avoid (vOf i) hvT y hyQ hv_int.2.2.symm hyU
    have hnoQ : ∀ u, u ∉ (Q (vOf i)).support →
        ∀ w, s(u, w) ∉ (Q (vOf i)).reverse.toSubgraph.edgeSet :=
      fun u hu w he ↦ hu ((Q (vOf i)).fst_mem_support_of_mem_edges
        (by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using he))
    refine ⟨hsub, ?_, fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
    · rintro u (rfl | rfl | rfl) <;> [exact Or.inl (Walk.start_mem_verts_toSubgraph _);
        exact Or.inl (Walk.end_mem_verts_toSubgraph _);
        exact Or.inr (Walk.end_mem_verts_toSubgraph _)]
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with heP | heQ
      · exact pair_notMem_edges_of_mem_support (hP_path i.val) hv_int.1 hv_int.2.1 hv_int.2.2
          (by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using heP)
      · exact hnoQ x hx_not_Q y heQ
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with heP | heQ
      · exact hP_noz i.val ((P i.val).snd_mem_support_of_mem_edges
          (by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using heP))
      · exact hnoQ x hx_not_Q z heQ
    · rw [Subgraph.edgeSet_sup, Set.mem_union] at he; rcases he with heP | heQ
      · exact hP_noz i.val ((P i.val).snd_mem_support_of_mem_edges
          (by simpa [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using heP))
      · exact hnoQ y hy_not_Q z heQ
  have hrawPxy : ∀ i : ι_xy, (rawPxy i).IsPath ∧ z ∉ (rawPxy i).support :=
    fun i ↦ ⟨hP_path i.val, hP_noz i.val⟩
  have hrawPxz : ∀ s : ι_xz, (rawPxz s).IsPath ∧ y ∉ (rawPxz s).support := by
    rintro (i | ⟨u, hu⟩)
    · have haT : aOf i ∈ T := (mem_inter.mp (haOf_mem i)).1
      have ha_int := mem_intVerts_iff.mp (mem_inter.mp (haOf_mem i)).2
      refine ⟨isPath_append_of_inter_eq ((hP_path i.val).takeUntil (haOf_supp i))
        (hQ_path (aOf i) haT).reverse fun v hv1 hv2 ↦ ?_, fun hy_mem ↦ ?_⟩
      · rw [Walk.support_reverse, List.mem_reverse] at hv2
        by_contra hva; exact hQ_avoid (aOf i) haT v hv2 hva (htake_in_U i v hv1).2.2
      · rcases (Walk.mem_support_append_iff _ _).mp hy_mem with hy1 | hy2
        · exact (htake_in_U i y hy1).1 rfl
        · rw [Walk.support_reverse, List.mem_reverse] at hy2
          exact hQ_avoid (aOf i) haT y hy2 ha_int.2.2.symm hyU
    · have hxT : x ∈ T := (mem_singleton.mp (mem_inter.mp hu).2) ▸ (mem_inter.mp hu).1
      refine ⟨(hQ_path x hxT).reverse, fun hy_mem ↦ hQ_avoid x hxT y ?_ hxy.symm hyU⟩
      rwa [Walk.support_reverse, List.mem_reverse] at hy_mem
  have hrawPyz : ∀ s : ι_yz, (rawPyz s).IsPath ∧ x ∉ (rawPyz s).support := by
    rintro (i | ⟨u, hu⟩)
    · have hbT : bOf i ∈ T := (mem_inter.mp (hbOf_mem i)).1
      have hb_int := mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem i)).2
      refine ⟨isPath_append_of_inter_eq ((hP_path i.val).dropUntil (hbOf_supp i)).reverse
        (hQ_path (bOf i) hbT).reverse fun v hv1 hv2 ↦ ?_, fun hx_mem ↦ ?_⟩
      · rw [Walk.support_reverse, List.mem_reverse] at hv1 hv2
        by_contra hvb; exact hQ_avoid (bOf i) hbT v hv2 hvb (hdrop_in_U i v hv1).2.2
      · rcases (Walk.mem_support_append_iff _ _).mp hx_mem with hx1 | hx2
        · rw [Walk.support_reverse, List.mem_reverse] at hx1
          exact (hdrop_in_U i x hx1).1 rfl
        · rw [Walk.support_reverse, List.mem_reverse] at hx2
          exact hQ_avoid (bOf i) hbT x hx2 hb_int.2.1.symm hxU
    · have hyT : y ∈ T := (mem_singleton.mp (mem_inter.mp hu).2) ▸ (mem_inter.mp hu).1
      refine ⟨(hQ_path y hyT).reverse, fun hx_mem ↦ hQ_avoid y hyT x ?_ hxy hxU⟩
      rwa [Walk.support_reverse, List.mem_reverse] at hx_mem
  have hraw_xy_uniq : ∀ i j : ι_xy,
      s(x, y) ∈ (rawPxy i).edges → s(x, y) ∈ (rawPxy j).edges → i = j := fun i j hi hj ↦
    Subtype.ext (hP_inj (walk_eq_of_length_eq_one _ _
      ((hP_path i.val).length_eq_one_of_mem_edges hi)
      ((hP_path j.val).length_eq_one_of_mem_edges hj)))
  have hraw_xz_uniq : ∀ s₁ s₂ : ι_xz,
      s(x, z) ∈ (rawPxz s₁).edges → s(x, z) ∈ (rawPxz s₂).edges → s₁ = s₂ := by
    have hnot_inl : ∀ i : {i : Fin p // i ∈ I₂}, s(x, z) ∉ (rawPxz (.inl i)).edges := fun i ↦ by
      have ha_int := mem_intVerts_iff.mp (mem_inter.mp (haOf_mem i)).2
      exact pair_notMem_edges_of_mem_support (hrawPxz (.inl i)).1
        ((Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))) ha_int.2.1
        (fun hEq ↦ hP_noz i.val (hEq ▸ ha_int.1))
    rintro (i₁ | ⟨u₁, hu₁⟩) (i₂ | ⟨u₂, hu₂⟩) he₁ he₂ <;>
      first | exact absurd he₁ (hnot_inl _) | exact absurd he₂ (hnot_inl _) |
        (congr 1; exact Subtype.ext ((mem_singleton.mp (mem_inter.mp hu₁).2).trans
          (mem_singleton.mp (mem_inter.mp hu₂).2).symm))
  have hraw_yz_uniq : ∀ s₁ s₂ : ι_yz,
      s(y, z) ∈ (rawPyz s₁).edges → s(y, z) ∈ (rawPyz s₂).edges → s₁ = s₂ := by
    have hnot_inl : ∀ i : {i : Fin p // i ∈ I₂}, s(y, z) ∉ (rawPyz (.inl i)).edges := fun i ↦ by
      have hb_int := mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem i)).2
      exact pair_notMem_edges_of_mem_support (hrawPyz (.inl i)).1
        ((Walk.mem_support_append_iff _ _).mpr (.inl (Walk.end_mem_support _))) hb_int.2.2
        (fun hEq ↦ hP_noz i.val (hEq ▸ hb_int.1))
    rintro (i₁ | ⟨u₁, hu₁⟩) (i₂ | ⟨u₂, hu₂⟩) he₁ he₂ <;>
      first | exact absurd he₁ (hnot_inl _) | exact absurd he₂ (hnot_inl _) |
        (congr 1; exact Subtype.ext ((mem_singleton.mp (mem_inter.mp hu₁).2).trans
          (mem_singleton.mp (mem_inter.mp hu₂).2).symm))
  let rawVerts : ι₁ ⊕ ι_xy ⊕ ι_xz ⊕ ι_yz → Set V
    | .inl i => (rawTree₁ i).verts | .inr (.inl i) => (rawPxy i).toSubgraph.verts
    | .inr (.inr (.inl s)) => (rawPxz s).toSubgraph.verts
    | .inr (.inr (.inr s)) => (rawPyz s).toSubgraph.verts
  let qTerm : ι₁ ⊕ ι_xy ⊕ ι_xz ⊕ ι_yz → Option V
    | .inl i => some (vOf i) | .inr (.inl _) => none
    | .inr (.inr (.inl (.inl i))) => some (aOf i) | .inr (.inr (.inl (.inr _))) => some x
    | .inr (.inr (.inr (.inl i))) => some (bOf i) | .inr (.inr (.inr (.inr _))) => some y
  have hmem_outside_U : ∀ α u, u ∈ rawVerts α → u ∉ ({x, y, z} : Set V) → u ∉ U →
      ∃ t ∈ T, qTerm α = some t ∧ u ∈ (Q t).support := by
    rintro (i | i | (i | ⟨w, hw⟩) | (i | ⟨w, hw⟩)) u hu hxyz huU
    · rcases hu with huP | huQ
      · exfalso; rw [Walk.mem_verts_toSubgraph] at huP
        have hpr_eq := prunedSet_eq_intVerts_of_card_le_one (mem_filter.mp i.property).2.le
        exact huU (mem_union_right _ (mem_biUnion.mpr ⟨i.val, mem_univ _, hpr_eq ▸
          mem_intVerts_iff.mpr ⟨huP, fun h ↦ hxyz (by simp [h]), fun h ↦ hxyz (by simp [h])⟩⟩))
      · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at huQ
        exact ⟨vOf i, (mem_inter.mp (hvOf_mem i)).1, rfl, huQ⟩
    · exfalso; rw [Walk.mem_verts_toSubgraph] at hu
      have hpr_eq :=
        prunedSet_eq_intVerts_of_card_le_one (by rw [(mem_filter.mp i.property).2]; omega)
      exact huU (mem_union_right _ (mem_biUnion.mpr ⟨i.val, mem_univ _, hpr_eq ▸
        mem_intVerts_iff.mpr ⟨hu, fun h ↦ hxyz (by simp [h]), fun h ↦ hxyz (by simp [h])⟩⟩))
    · dsimp only [rawVerts, rawPxz] at hu
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hu)
        with hu1 | hu2
      · exact absurd (htake_in_U i u hu1).2.2 huU
      · rw [Walk.support_reverse, List.mem_reverse] at hu2
        exact ⟨aOf i, (mem_inter.mp (haOf_mem i)).1, rfl, hu2⟩
    · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at hu
      exact ⟨x, (mem_singleton.mp (mem_inter.mp hw).2) ▸ (mem_inter.mp hw).1, rfl, hu⟩
    · dsimp only [rawVerts, rawPyz] at hu
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hu)
        with hu1 | hu2
      · rw [Walk.support_reverse, List.mem_reverse] at hu1
        exact absurd (hdrop_in_U i u hu1).2.2 huU
      · rw [Walk.support_reverse, List.mem_reverse] at hu2
        exact ⟨bOf i, (mem_inter.mp (hbOf_mem i)).1, rfl, hu2⟩
    · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at hu
      exact ⟨y, (mem_singleton.mp (mem_inter.mp hw).2) ▸ (mem_inter.mp hw).1, rfl, hu⟩
  have hint_eq : ∀ {j₁ j₂ : Fin p} {u : V},
      u ∈ intVerts (P j₁) → u ∈ intVerts (P j₂) → j₁ = j₂ := fun h1 h2 ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (disjoint_intVerts (hP_disj hne)) h1 h2
  have hqTerm_inj : ∀ α β t, qTerm α = some t → qTerm β = some t → α = β := by
    rintro (i₁ | i₁ | (i₁ | ⟨w₁, hw₁⟩) | (i₁ | ⟨w₁, hw₁⟩))
      (i₂ | i₂ | (i₂ | ⟨w₂, hw₂⟩) | (i₂ | ⟨w₂, hw₂⟩)) t h1 h2 <;>
      simp only [qTerm, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
      first
      | (subst h1; first
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (hvOf_mem _)).2).2.1
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (hvOf_mem _)).2).2.2
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (haOf_mem _)).2).2.1
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (haOf_mem _)).2).2.2
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem _)).2).2.1
        | exact absurd h2 (mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem _)).2).2.2
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (hvOf_mem _)).2).2.1
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (hvOf_mem _)).2).2.2
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (haOf_mem _)).2).2.1
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (haOf_mem _)).2).2.2
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem _)).2).2.1
        | exact absurd h2.symm (mem_intVerts_iff.mp (mem_inter.mp (hbOf_mem _)).2).2.2
        | exact absurd h2 hxy | exact absurd h2.symm hxy)
      | (subst h1; exact congrArg Sum.inl (Subtype.ext
          (hint_eq (mem_inter.mp (hvOf_mem i₁)).2 (h2 ▸ (mem_inter.mp (hvOf_mem i₂)).2))))
      | (subst h1; exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl) (Subtype.ext
          (hint_eq (mem_inter.mp (haOf_mem i₁)).2 (h2 ▸ (mem_inter.mp (haOf_mem i₂)).2))))
      | (subst h1; exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext
          (hint_eq (mem_inter.mp (hbOf_mem i₁)).2 (h2 ▸ (mem_inter.mp (hbOf_mem i₂)).2))))
      | (subst h1; have hij := hint_eq (mem_inter.mp (hvOf_mem i₁)).2
          (h2 ▸ (mem_inter.mp (haOf_mem i₂)).2)
         have hc1 := (mem_filter.mp i₁.property).2; have hc2 := (mem_filter.mp i₂.property).2
         rw [hij] at hc1; omega)
      | (subst h1; have hij := hint_eq (mem_inter.mp (hvOf_mem i₁)).2
          (h2 ▸ (mem_inter.mp (hbOf_mem i₂)).2)
         have hc1 := (mem_filter.mp i₁.property).2; have hc2 := (mem_filter.mp i₂.property).2
         rw [hij] at hc1; omega)
      | (subst h1; have hij := hint_eq (mem_inter.mp (haOf_mem i₁)).2
          (h2 ▸ (mem_inter.mp (hvOf_mem i₂)).2)
         have hc1 := (mem_filter.mp i₁.property).2; have hc2 := (mem_filter.mp i₂.property).2
         rw [hij] at hc1; omega)
      | (subst h1; have hij := hint_eq (mem_inter.mp (hbOf_mem i₁)).2
          (h2 ▸ (mem_inter.mp (hvOf_mem i₂)).2)
         have hc1 := (mem_filter.mp i₁.property).2; have hc2 := (mem_filter.mp i₂.property).2
         rw [hij] at hc1; omega)
      | (subst h1; have hi_eq : i₁ = i₂ := Subtype.ext
          (hint_eq (mem_inter.mp (haOf_mem i₁)).2 (h2 ▸ (mem_inter.mp (hbOf_mem i₂)).2))
         subst hi_eq; have hlt := habOf_lt i₁; rw [h2] at hlt; omega)
      | (subst h1; have hi_eq : i₁ = i₂ := Subtype.ext
          (hint_eq (mem_inter.mp (hbOf_mem i₁)).2 (h2 ▸ (mem_inter.mp (haOf_mem i₂)).2))
         subst hi_eq; have hlt := habOf_lt i₁; rw [← h2] at hlt; omega)
      | (congr 4; exact Subtype.ext ((mem_singleton.mp (mem_inter.mp hw₁).2).trans
          (mem_singleton.mp (mem_inter.mp hw₂).2).symm))
  have hmem_inside_U : ∀ α u, u ∈ rawVerts α → u ∉ ({x, y, z} : Set V) → u ∈ U →
      match α with
      | .inl i => u ∈ intVerts (P i.val) | .inr (.inl i) => u ∈ intVerts (P i.val)
      | .inr (.inr (.inl (.inl i))) =>
        u ∈ intVerts (P i.val) ∧ (P i.val).support.idxOf u ≤ (P i.val).support.idxOf (aOf i)
      | .inr (.inr (.inl (.inr _))) => False
      | .inr (.inr (.inr (.inl i))) =>
        u ∈ intVerts (P i.val) ∧ (P i.val).support.idxOf (bOf i) ≤ (P i.val).support.idxOf u
      | .inr (.inr (.inr (.inr _))) => False := by
    rintro (i | i | (i | ⟨w, hw⟩) | (i | ⟨w, hw⟩)) u hu hxyz huU
    · rcases hu with huP | huQ
      · exact mem_intVerts_iff.mpr ⟨((P i.val).mem_verts_toSubgraph).mp huP,
          fun h ↦ hxyz (by simp [h]), fun h ↦ hxyz (by simp [h])⟩
      · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at huQ
        by_cases huv : u = vOf i
        · exact huv ▸ (mem_inter.mp (hvOf_mem i)).2
        · exact absurd huU (hQ_avoid (vOf i) (mem_inter.mp (hvOf_mem i)).1 u huQ huv)
    · exact mem_intVerts_iff.mpr ⟨((P i.val).mem_verts_toSubgraph).mp hu,
        fun h ↦ hxyz (by simp [h]), fun h ↦ hxyz (by simp [h])⟩
    · dsimp only [rawVerts, rawPxz] at hu
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hu)
        with hu1 | hu2
      · exact (htake_in_U i u hu1).2.1.resolve_left fun h ↦ hxyz (by simp [h])
      · rw [Walk.support_reverse, List.mem_reverse] at hu2
        by_cases hua : u = aOf i
        · exact ⟨hua ▸ (mem_inter.mp (haOf_mem i)).2, by simp [hua]⟩
        · exact absurd huU (hQ_avoid (aOf i) (mem_inter.mp (haOf_mem i)).1 u hu2 hua)
    · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at hu
      exact hQ_avoid x ((mem_singleton.mp (mem_inter.mp hw).2) ▸ (mem_inter.mp hw).1) u hu
        (fun h ↦ hxyz (by simp [h])) huU
    · dsimp only [rawVerts, rawPyz] at hu
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hu)
        with hu1 | hu2
      · rw [Walk.support_reverse, List.mem_reverse] at hu1
        exact (hdrop_in_U i u hu1).2.1.resolve_left fun h ↦ hxyz (by simp [h])
      · rw [Walk.support_reverse, List.mem_reverse] at hu2
        by_cases hub : u = bOf i
        · exact ⟨hub ▸ (mem_inter.mp (hbOf_mem i)).2, by simp [hub]⟩
        · exact absurd huU (hQ_avoid (bOf i) (mem_inter.mp (hbOf_mem i)).1 u hu2 hub)
    · rw [Walk.mem_verts_toSubgraph, Walk.support_reverse, List.mem_reverse] at hu
      exact hQ_avoid y ((mem_singleton.mp (mem_inter.mp hw).2) ▸ (mem_inter.mp hw).1) u hu
        (fun h ↦ hxyz (by simp [h])) huU
  have hraw_disj : Pairwise fun α β ↦ rawVerts α ∩ rawVerts β ⊆ ({x, y, z} : Set V) := by
    intro α β hne u ⟨hu1, hu2⟩
    by_contra hxyz
    by_cases huU : u ∈ U
    · have hm1 := hmem_inside_U α u hu1 hxyz huU
      have hm2 := hmem_inside_U β u hu2 hxyz huU
      rcases α with i₁ | i₁ | (i₁ | _) | (i₁ | _) <;>
        rcases β with i₂ | i₂ | (i₂ | _) | (i₂ | _) <;>
        dsimp only at hm1 hm2 <;>
        first
        | (have hij := hint_eq hm1 hm2; have hc1 := (mem_filter.mp i₁.property).2
           have hc2 := (mem_filter.mp i₂.property).2; rw [hij] at hc1; omega)
        | (have hij := hint_eq hm1 hm2.1; have hc1 := (mem_filter.mp i₁.property).2
           have hc2 := (mem_filter.mp i₂.property).2; rw [hij] at hc1; omega)
        | (have hij := hint_eq hm1.1 hm2; have hc1 := (mem_filter.mp i₁.property).2
           have hc2 := (mem_filter.mp i₂.property).2; rw [hij] at hc1; omega)
        | exact hne (congrArg Sum.inl (Subtype.ext (hint_eq hm1 hm2)))
        | exact hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (hint_eq hm1 hm2)))
        | exact hne (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
            (Subtype.ext (hint_eq hm1.1 hm2.1)))
        | exact hne (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
            (Subtype.ext (hint_eq hm1.1 hm2.1)))
        | (have hi_eq : i₁ = i₂ := Subtype.ext (hint_eq hm1.1 hm2.1)
           subst hi_eq; have := habOf_lt i₁; have := hm1.2; have := hm2.2; omega)
    · obtain ⟨t₁, ht₁T, hq₁, huQ₁⟩ := hmem_outside_U α u hu1 hxyz huU
      obtain ⟨t₂, ht₂T, hq₂, huQ₂⟩ := hmem_outside_U β u hu2 hxyz huU
      have ht_eq : t₁ = t₂ := by
        by_contra ht_ne; exact hxyz (by simp [hQ_disj t₁ ht₁T t₂ ht₂T ht_ne u huQ₁ huQ₂])
      exact hne (hqTerm_inj α β t₁ hq₁ (ht_eq ▸ hq₂))
  let n₁ := Fintype.card ι₁; let B_cnt := Fintype.card ι_xy
  let X_cnt := Fintype.card ι_xz; let Y_cnt := Fintype.card ι_yz
  let e₁ := (Fintype.equivFin ι₁).symm; let e_xy := (Fintype.equivFin ι_xy).symm
  let e_xz := (Fintype.equivFin ι_xz).symm; let e_yz := (Fintype.equivFin ι_yz).symm
  let e_sum : (Fin n₁ ⊕ Fin B_cnt ⊕ Fin X_cnt ⊕ Fin Y_cnt) ≃ (ι₁ ⊕ ι_xy ⊕ ι_xz ⊕ ι_yz) :=
    Equiv.sumCongr e₁ (Equiv.sumCongr e_xy (Equiv.sumCongr e_xz e_yz))
  have hn₁_eq : n₁ = I₁.card := Fintype.card_coe I₁
  have hB_eq : B_cnt = I₀.card := Fintype.card_coe I₀
  let e_x := (T ∩ {x}).card; let e_y := (T ∩ {y}).card
  have hX_eq : X_cnt = I₂.card + e_x := by
    change Fintype.card (↥I₂ ⊕ ↥(T ∩ {x})) = I₂.card + e_x
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hY_eq : Y_cnt = I₂.card + e_y := by
    change Fintype.card (↥I₂ ⊕ ↥(T ∩ {y})) = I₂.card + e_y
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hex_le : e_x ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
  have hey_le : e_y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
  have hI_disj01 : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun i h0 h1 ↦ by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hI_disj012 : Disjoint (I₀ ∪ I₁) I₂ := Finset.disjoint_left.mpr fun i h01 h2 ↦ by
    have := (mem_filter.mp h2).2
    rcases mem_union.mp h01 with h0 | h1 <;>
      [have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2] <;> omega
  have hI_union : (I₀ ∪ I₁) ∪ I₂ = Finset.univ := by
    ext i; simp only [I₀, I₁, I₂, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hT_two i; omega
  have hp_sum : I₀.card + I₁.card + I₂.card = p := by
    have h := congrArg Finset.card hI_union
    rwa [card_union_of_disjoint hI_disj012, card_union_of_disjoint hI_disj01,
      card_univ, Fintype.card_fin] at h
  have hsum_int : ∑ i : Fin p, (T ∩ intVerts (P i)).card = I₁.card + 2 * I₂.card := by
    rw [← hI_union, sum_union hI_disj012, sum_union hI_disj01]
    have h0 := sum_eq_zero (s := I₀) fun i hi ↦ (mem_filter.mp hi).2
    have h1 : ∑ i ∈ I₁, (T ∩ intVerts (P i)).card = I₁.card :=
      (sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2).trans
        (by rw [sum_const, smul_eq_mul, mul_one])
    have h2 : ∑ i ∈ I₂, (T ∩ intVerts (P i)).card = 2 * I₂.card :=
      (sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  have hT_decomp : T = (T ∩ {x}) ∪ (T ∩ {y}) ∪ Finset.univ.biUnion fun i ↦ T ∩ intVerts (P i) := by
    ext v; simp only [mem_union, mem_inter, mem_singleton, mem_biUnion, mem_univ, true_and]
    refine ⟨fun hvT ↦ ?_, by rintro ((⟨hvT, _⟩ | ⟨hvT, _⟩) | ⟨_, hvT, _⟩) <;> exact hvT⟩
    rcases mem_union.mp (hT_all hvT) with hxy_v | hbi
    · rcases mem_insert.mp hxy_v with rfl | hv'
      · exact Or.inl (Or.inl ⟨hvT, rfl⟩)
      · exact Or.inl (Or.inr ⟨hvT, mem_singleton.mp hv'⟩)
    · obtain ⟨i, -, hv_int⟩ := mem_biUnion.mp hbi; exact Or.inr ⟨i, hvT, hv_int⟩
  have hT_sum : T.card = e_x + e_y + I₁.card + 2 * I₂.card := by
    have hd_xy : Disjoint (T ∩ {x}) (T ∩ {y}) := Finset.disjoint_left.mpr fun v hx1 hy1 ↦
      hxy ((mem_singleton.mp (mem_inter.mp hx1).2).symm.trans
        (mem_singleton.mp (mem_inter.mp hy1).2))
    have hd_rest : Disjoint ((T ∩ {x}) ∪ (T ∩ {y}))
        (Finset.univ.biUnion fun i ↦ T ∩ intVerts (P i)) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp hv2
      have hv_int := mem_intVerts_iff.mp (mem_inter.mp hvi).2
      rcases mem_union.mp hv1 with hx1 | hy1
      · exact hv_int.2.1 (mem_singleton.mp (mem_inter.mp hx1).2)
      · exact hv_int.2.2 (mem_singleton.mp (mem_inter.mp hy1).2)
    have hd_bi : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
        (fun i ↦ T ∩ intVerts (P i)) :=
      fun i _ j _ hij ↦ (disjoint_intVerts (hP_disj hij)).mono inter_subset_right inter_subset_right
    have hc := congrArg Finset.card hT_decomp
    rw [card_union_of_disjoint hd_rest, card_union_of_disjoint hd_xy, card_biUnion hd_bi,
      hsum_int] at hc; omega
  let a := (B_cnt + X_cnt - Y_cnt + 1) / 2
  let b := (B_cnt + Y_cnt - X_cnt) / 2
  let c := (X_cnt + Y_cnt - B_cnt) / 2
  have harith : a + b ≤ B_cnt ∧ a + c ≤ X_cnt ∧ b + c ≤ Y_cnt ∧
      3 * k + (r + 1) / 2 ≤ n₁ + a + b + c := by
    rcases hcase with hp_eq | ⟨hκ3, hp_eq, hxT, hyT⟩
    · have hB_val : B_cnt = I₂.card + e_x + e_y := by omega
      have ha : a = (I₂.card + 1) / 2 + e_x := by dsimp only [a]; rw [hB_val, hX_eq, hY_eq]; omega
      have hb : b = I₂.card / 2 + e_y := by dsimp only [b]; rw [hB_val, hX_eq, hY_eq]; omega
      have hc : c = I₂.card / 2 := by dsimp only [c]; rw [hB_val, hX_eq, hY_eq]; omega
      rw [hn₁_eq, hB_val, hX_eq, hY_eq, ha, hb, hc]; omega
    · have hex1 := le_antisymm hex_le (card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_singleton_self x⟩⟩)
      have hey1 := le_antisymm hey_le (card_pos.mpr ⟨y, mem_inter.mpr ⟨hyT, mem_singleton_self y⟩⟩)
      have hB_val : B_cnt = I₂.card + 1 := by omega
      have hX_val : X_cnt = I₂.card + 1 := by omega
      have hY_val : Y_cnt = I₂.card + 1 := by omega
      have ha : a = (I₂.card + 2) / 2 := by dsimp only [a]; rw [hB_val, hX_val, hY_val]; omega
      have hb : b = (I₂.card + 1) / 2 := by dsimp only [b]; rw [hB_val, hX_val, hY_val]; omega
      have hc : c = (I₂.card + 1) / 2 := by dsimp only [c]; rw [hB_val, hX_val, hY_val]; omega
      rw [hn₁_eq, hB_val, hX_val, hY_val, ha, hb, hc]; omega
  obtain ⟨Trees_sum, hTrees_sum⟩ := assemble_trees_from_three_piles
    (fun i ↦ rawTree₁ (e₁ i)) (fun i ↦ rawPxy (e_xy i))
    (fun i ↦ rawPxz (e_xz i)) (fun i ↦ rawPyz (e_yz i))
    (fun i ↦ hrawTree₁ (e₁ i)) (fun i ↦ hrawPxy (e_xy i))
    (fun i ↦ hrawPxz (e_xz i)) (fun i ↦ hrawPyz (e_yz i))
    (fun i j hi hj ↦ e_xy.injective (hraw_xy_uniq _ _ hi hj))
    (fun i j hi hj ↦ e_xz.injective (hraw_xz_uniq _ _ hi hj))
    (fun i j hi hj ↦ e_yz.injective (hraw_yz_uniq _ _ hi hj))
    (fun α β hne ↦ by
      have h := hraw_disj (e_sum.injective.ne hne)
      rcases α with i | i | i | i <;> rcases β with j | j | j | j <;> exact h)
    harith.1 harith.2.1 harith.2.2.1
  have hcard_sum : 3 * k + (r + 1) / 2 ≤ Fintype.card (Fin n₁ ⊕ Fin a ⊕ Fin b ⊕ Fin c) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; have := harith.2.2.2; omega
  exact ⟨Trees_sum ∘ (Fintype.equivFin _).symm ∘ Fin.castLE hcard_sum,
    hTrees_sum.comp ((Fintype.equivFin _).symm.injective.comp
      (Fin.castLE_injective hcard_sum))⟩

end ThreePileAssembly

/-! ### 4. Main Li–Li–Zhou Lower Bound -/

section MainTheorem

/-- **Li–Li–Zhou Lower Bound (2010).** If `G` is a finite `(4 * k + r)`-vertex-connected simple
graph with `r ≤ 3`, then `3 * k + (r + 1) / 2 ≤ κ₃(G)`. -/
theorem IsVertexConnected.le_genConnectivity_three {V : Type*} {G : SimpleGraph V} [Finite V]
    {k r : ℕ} (hr : r ≤ 3) (hG : G.IsVertexConnected (4 * k + r)) :
    ((3 * k + (r + 1) / 2 : ℕ) : ℕ∞) ≤ G.genConnectivity 3 := by
  cases nonempty_fintype V; classical
  let κ : ℕ := 4 * k + r
  have hG' : G.IsVertexConnected κ := by simpa [κ] using hG
  by_cases hκ0 : κ = 0
  · have ht0 : 3 * k + (r + 1) / 2 = 0 := by omega
    simp [ht0]
  · have hconn : G.Connected := hG'.connected (Nat.cast_ne_zero.mpr hκ0)
    by_cases hκ2 : κ ≤ 2
    · have ht1 : 3 * k + (r + 1) / 2 = 1 := by omega
      rw [ht1, natCast_le_genConnectivity_iff]; intro S _
      have := hconn.nonempty
      have htop_conn : (⊤ : G.Subgraph).Connected :=
        ((⊤ : G.Subgraph).connected_iff_forall_exists_walk_subgraph).mpr
          ⟨⟨Classical.arbitrary V, trivial⟩, fun {_ _} _ _ ↦ ⟨(hconn _ _).some, le_top⟩⟩
      obtain ⟨T₀, -, hT₀_sub, hT₀_verts⟩ := htop_conn.exists_isSubtree_le
      refine ⟨fun _ ↦ T₀, fun _ ↦ ⟨hT₀_sub, fun u _ ↦ hT₀_verts.symm ▸ Set.mem_univ u⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    · have hκ3 : 3 ≤ κ := by omega
      rw [natCast_le_genConnectivity_iff]; intro S hS
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      obtain ⟨P₀, hP₀_inj, hP₀_path, hP₀_disj⟩ :=
        (G.isVertexConnected_iff_forall_exists_paths
          (Nat.lt_of_succ_le hG'.add_one_le_natCard)).mp hG' x y hxy
      by_cases hz_hit : ∃ i₀ : Fin κ, z ∈ (P₀ i₀).support
      · obtain ⟨i₀, hi₀⟩ := hz_hit
        let eκ : Fin ((κ - 1) + 1) ≃ Fin κ := finCongr (by omega)
        let f : Fin (κ - 1) → Fin κ := fun j ↦ eκ ((eκ.symm i₀).succAbove j)
        have hf_inj : Function.Injective f := eκ.injective.comp Fin.succAbove_right_injective
        have hf_ne : ∀ j : Fin (κ - 1), f j ≠ i₀ := fun j hEq ↦
          Fin.succAbove_ne (eκ.symm i₀) j (eκ.injective (hEq.trans (eκ.apply_symm_apply i₀).symm))
        let P : Fin (κ - 1) → G.Walk x y := P₀ ∘ f
        have hP_inj : Function.Injective P := hP₀_inj.comp hf_inj
        have hP_path : ∀ j, (P j).IsPath := fun j ↦ hP₀_path (f j)
        have hP_disj : Pairwise fun j₁ j₂ ↦ (P j₁).InternallyDisjoint (P j₂) :=
          fun _ _ hne ↦ hP₀_disj (hf_inj.ne hne)
        have hP_noz : ∀ j, z ∉ (P j).support := fun j hz ↦
          (Walk.internallyDisjoint_def.mp (hP₀_disj (hf_ne j)) z hz hi₀).elim
            (fun h ↦ hxz h.symm) (fun h ↦ hyz h.symm)
        let T₀ : Finset V := {x, y}
        let Q₀ : ∀ t : V, G.Walk z t := fun t ↦
          if htx : t = x then htx ▸ ((P₀ i₀).takeUntil z hi₀).reverse
          else if hty : t = y then hty ▸ (P₀ i₀).dropUntil z hi₀ else (hconn z t).some
        have hQ₀x : Q₀ x = ((P₀ i₀).takeUntil z hi₀).reverse := by simp [Q₀]
        have hQ₀y : Q₀ y = (P₀ i₀).dropUntil z hi₀ := by simp [Q₀, hxy.symm]
        have hQ₀_inter : ∀ v ∈ (Q₀ x).support, v ∈ (Q₀ y).support → v = z := fun v hvx hvy ↦ by
          rw [hQ₀x, Walk.support_reverse, List.mem_reverse] at hvx; rw [hQ₀y] at hvy
          have hv_supp := Walk.support_dropUntil_subset_support _ _ hvy
          have hle1 := (isPath_idxOf_le_iff_mem_takeUntil (hP₀_path i₀) hi₀ hv_supp).mp hvx
          have hle2 := (isPath_idxOf_le_iff_mem_dropUntil (hP₀_path i₀) hi₀ hv_supp).mp hvy
          exact (idxOf_eq_iff_of_mem hv_supp hi₀).mp (by omega)
        have hQ₀_path : ∀ t ∈ T₀, (Q₀ t).IsPath := fun t ht ↦ by
          rcases mem_insert.mp ht with rfl | ht'
          · rw [hQ₀x]; exact ((hP₀_path i₀).takeUntil hi₀).reverse
          · rw [mem_singleton.mp ht', hQ₀y]; exact (hP₀_path i₀).dropUntil hi₀
        have hQ₀_disj : ∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀, t₁ ≠ t₂ →
            ∀ v ∈ (Q₀ t₁).support, v ∈ (Q₀ t₂).support → v = z := by
          intro t₁ ht₁ t₂ ht₂ hne v hv1 hv2
          rcases mem_insert.mp ht₁ with rfl | ht₁' <;> rcases mem_insert.mp ht₂ with rfl | ht₂'
          · exact absurd rfl hne
          · rw [mem_singleton.mp ht₂'] at hv2; exact hQ₀_inter v hv1 hv2
          · rw [mem_singleton.mp ht₁'] at hv1; exact hQ₀_inter v hv2 hv1
          · exact absurd ((mem_singleton.mp ht₁').trans (mem_singleton.mp ht₂').symm) hne
        have hQ₀_avoid : ∀ t ∈ T₀, ∀ v ∈ (Q₀ t).support, v ≠ t →
            v ∉ targetU x y P T₀ := fun t ht v hv hvt hvU ↦ by
          have hv_Pz : v ∈ (P₀ i₀).support := by
            rcases mem_insert.mp ht with rfl | ht'
            · rw [hQ₀x, Walk.support_reverse, List.mem_reverse] at hv
              exact Walk.support_takeUntil_subset_support _ _ hv
            · rw [mem_singleton.mp ht', hQ₀y] at hv
              exact Walk.support_dropUntil_subset_support _ _ hv
          rcases mem_union.mp hvU with hxy_v | hbi
          · rcases mem_insert.mp ht with rfl | ht'
            · rcases mem_insert.mp hxy_v with rfl | hvy
              · exact hvt rfl
              · rw [mem_singleton.mp hvy] at hv
                exact hyz (hQ₀_inter y hv (by rw [hQ₀y]; exact Walk.end_mem_support _))
            · rw [mem_singleton.mp ht'] at hv hvt
              rcases mem_insert.mp hxy_v with rfl | hvy
              · exact hxz (hQ₀_inter v (by rw [hQ₀x]; exact Walk.end_mem_support _) hv)
              · exact hvt (mem_singleton.mp hvy)
          · obtain ⟨j, -, hv_pr⟩ := mem_biUnion.mp hbi
            have hv_int := mem_intVerts_iff.mp (prunedSet_subset_intVerts _ _ hv_pr)
            exact (Walk.internallyDisjoint_def.mp (hP₀_disj (hf_ne j)) v hv_int.1 hv_Pz).elim
              hv_int.2.1 hv_int.2.2
        obtain ⟨T, Q, hT₀T, hT_card, hFan⟩ :=
          exists_pruned_fan hG' hxy hxz hyz (by omega) hP_inj hP_path hP_disj hP_noz
            Subset.rfl (by rw [card_pair hxy]; omega) Q₀ hQ₀_path hQ₀_disj hQ₀_avoid
        exact exists_trees_of_pruned_fan hr hxy hxz hyz hP_inj hP_path hP_disj hP_noz
          hT_card hFan (Or.inr ⟨hκ3, rfl, hT₀T (by simp), hT₀T (by simp)⟩)
      · push Not at hz_hit
        obtain ⟨T, Q, -, hT_card, hFan⟩ :=
          exists_pruned_fan hG' hxy hxz hyz (by omega) hP₀_inj hP₀_path hP₀_disj hz_hit
            (empty_subset _) (Nat.zero_le _) (fun t ↦ (hconn z t).some)
            (fun _ h ↦ absurd h (notMem_empty _)) (fun _ h ↦ absurd h (notMem_empty _))
            (fun _ h ↦ absurd h (notMem_empty _))
        exact exists_trees_of_pruned_fan hr hxy hxz hyz hP₀_inj hP₀_path hP₀_disj hz_hit
          hT_card hFan (Or.inl rfl)

/-- Lower bound on `G.genConnectivity 3` when `4 * k + r ≤ G.vertexConnectivity` (`r ≤ 3`). -/
theorem le_genConnectivity_three_of_le_vertexConnectivity {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] {k r : ℕ} (hr : r ≤ 3)
    (hG : ((4 * k + r : ℕ) : ℕ∞) ≤ G.vertexConnectivity) :
    ((3 * k + (r + 1) / 2 : ℕ) : ℕ∞) ≤ G.genConnectivity 3 :=
  ((G.isVertexConnected_iff_le_vertexConnectivity (4 * k + r)).mpr hG).le_genConnectivity_three hr

/-- Lower bound on `G.genConnectivity 3` when `G.vertexConnectivity = 4 * k + r` (`r ≤ 3`). -/
theorem le_genConnectivity_three_of_vertexConnectivity_eq {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] {k r : ℕ} (hr : r ≤ 3)
    (hG : G.vertexConnectivity = (4 * k + r : ℕ)) :
    ((3 * k + (r + 1) / 2 : ℕ) : ℕ∞) ≤ G.genConnectivity 3 :=
  le_genConnectivity_three_of_le_vertexConnectivity hr hG.ge

/-- **Li–Li–Zhou Lower Bound (2010)** for canonical `SimpleGraph.generalizedConnectivity`: if
`G` is a finite `(4 * k + r)`-vertex-connected simple graph with `r ≤ 3` and `3 ≤ Nat.card V`,
then `3 * k + (r + 1) / 2 ≤ G.generalizedConnectivity 3`. -/
theorem IsVertexConnected.le_generalizedConnectivity_three {V : Type*} {G : SimpleGraph V}
    [Finite V] (hV : 3 ≤ Nat.card V) {k r : ℕ} (hr : r ≤ 3)
    (hG : G.IsVertexConnected (4 * k + r)) :
    3 * k + (r + 1) / 2 ≤ G.generalizedConnectivity 3 := by
  have h := hG.le_genConnectivity_three hr
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) hV] at h
  exact Nat.cast_le.mp h

/-- Lower bound on `G.generalizedConnectivity 3` when `4 * k + r ≤ G.vertexConnectivity`
(`r ≤ 3`, `3 ≤ Nat.card V`). -/
theorem le_generalizedConnectivity_three_of_le_vertexConnectivity {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] (hV : 3 ≤ Nat.card V) {k r : ℕ} (hr : r ≤ 3)
    (hG : ((4 * k + r : ℕ) : ℕ∞) ≤ G.vertexConnectivity) :
    3 * k + (r + 1) / 2 ≤ G.generalizedConnectivity 3 :=
  ((G.isVertexConnected_iff_le_vertexConnectivity (4 * k + r)).mpr
    hG).le_generalizedConnectivity_three hV hr

/-- Lower bound on `G.generalizedConnectivity 3` when `G.vertexConnectivity = 4 * k + r`
(`r ≤ 3`, `3 ≤ Nat.card V`). -/
theorem le_generalizedConnectivity_three_of_vertexConnectivity_eq {V : Type*} {G : SimpleGraph V}
    [Finite V] [Nonempty V] (hV : 3 ≤ Nat.card V) {k r : ℕ} (hr : r ≤ 3)
    (hG : G.vertexConnectivity = (4 * k + r : ℕ)) :
    3 * k + (r + 1) / 2 ≤ G.generalizedConnectivity 3 :=
  le_generalizedConnectivity_three_of_le_vertexConnectivity hV hr hG.ge

end MainTheorem

/-! ### 5. Concrete Sharpness Witnesses Across Residue Classes Modulo 4 -/

section Witnesses

private lemma genConnectivity_top_fin_le_sub_two {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).genConnectivity 3 ≤ (n - 2 : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hup := genConnectivity_three_le_minDegree_sub_one (G := (⊤ : SimpleGraph (Fin n)))
    (by simpa using hn) ⟨0, ⟨1, by omega⟩, h01, by simp [minDegree_top], by simp [minDegree_top]⟩
  exact hup.trans (by simp [minDegree_top]; norm_cast; omega)

/-- Sharpness witness for residue $r = 2$ ($\kappa(K_3) = 2 = 4 \cdot 0 + 2$): $\kappa_3(K_3) = 1$.
-/
theorem genConnectivity_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).genConnectivity 3 = 1 := by
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) (by simp)]
  exact_mod_cast generalizedConnectivity_top_fin_three_three

/-- Sharpness witness for residue $r = 0$ ($\kappa(K_5) = 4 = 4 \cdot 1 + 0$): $\kappa_3(K_5) = 3$.
-/
theorem genConnectivity_top_fin_five_three :
    (⊤ : SimpleGraph (Fin 5)).genConnectivity 3 = 3 := by
  refine le_antisymm (genConnectivity_top_fin_le_sub_two (by decide)) ?_
  have hvc : (⊤ : SimpleGraph (Fin 5)).IsVertexConnected (4 * 1 + 0) := by
    rw [isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  simpa using hvc.le_genConnectivity_three (k := 1) (r := 0) (by decide)

/-- Canonical sharpness witness for residue $r = 0$: $\kappa_3(K_5) = 3$. -/
theorem generalizedConnectivity_top_fin_five_three :
    (⊤ : SimpleGraph (Fin 5)).generalizedConnectivity 3 = 3 := by
  have h := genConnectivity_top_fin_five_three
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) (by simp)] at h
  exact_mod_cast h

/-- Sharpness witness for residue $r = 1$ ($\kappa(K_6) = 5 = 4 \cdot 1 + 1$): $\kappa_3(K_6) = 4$.
-/
theorem genConnectivity_top_fin_six_three :
    (⊤ : SimpleGraph (Fin 6)).genConnectivity 3 = 4 := by
  refine le_antisymm (genConnectivity_top_fin_le_sub_two (by decide)) ?_
  have hvc : (⊤ : SimpleGraph (Fin 6)).IsVertexConnected (4 * 1 + 1) := by
    rw [isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  simpa using hvc.le_genConnectivity_three (k := 1) (r := 1) (by decide)

/-- Canonical sharpness witness for residue $r = 1$: $\kappa_3(K_6) = 4$. -/
theorem generalizedConnectivity_top_fin_six_three :
    (⊤ : SimpleGraph (Fin 6)).generalizedConnectivity 3 = 4 := by
  have h := genConnectivity_top_fin_six_three
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) (by simp)] at h
  exact_mod_cast h

private lemma exists_fin3_notMem_of_encard_lt_three {α : Type*} {f : Fin 3 → α}
    (hf : Function.Injective f) {s : Set α} (hs : s.encard < 3) : ∃ i : Fin 3, f i ∉ s := by
  by_contra! hall
  have hcard : ({f 0, f 1, f 2} : Set α).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hf.eq_iff]),
      Set.encard_pair (hf.ne (by decide))]; rfl
  exact not_lt_of_ge (hcard ▸ Set.encard_le_encard fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> exact hall _) hs

/-- Sharpness witness for residue $r = 3$ ($\kappa(K_{3,3}) = 3 = 4 \cdot 0 + 3$):
$\kappa_3(K_{3,3}) = 2$. -/
theorem genConnectivity_completeBipartite_three_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).genConnectivity 3 = 2 := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hdeg_l : ∀ l : Fin 3, G.degree (Sum.inl l) = 3 := fun l ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inl l) =
      {Sum.inr 0, Sum.inr 1, Sum.inr 2} by
      ext (a | b) <;> simp only [mem_neighborFinset, mem_insert, mem_singleton,
        completeBipartiteGraph_adj, G]
      · simp
      · fin_cases b <;> simp]; decide
  have hdeg_r : ∀ r : Fin 3, G.degree (Sum.inr r) = 3 := fun r ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inr r) =
      {Sum.inl 0, Sum.inl 1, Sum.inl 2} by
      ext (a | b) <;> simp only [mem_neighborFinset, mem_insert, mem_singleton,
        completeBipartiteGraph_adj, G]
      · fin_cases a <;> simp
      · simp]; decide
  have hmin : G.minDegree = 3 := by
    refine le_antisymm (by simpa [hdeg_l 0] using G.minDegree_le_degree (Sum.inl 0)) ?_
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]; rcases v with l | r <;> simp [hdeg_l, hdeg_r]
  refine le_antisymm ?_ ?_
  · have hup := genConnectivity_three_le_minDegree_sub_one (G := G) (by simp)
      ⟨Sum.inl 0, Sum.inr 0, by simp [G, completeBipartiteGraph_adj],
        by rw [hdeg_l 0, hmin], by rw [hdeg_r 0, hmin]⟩
    exact hup.trans (by rw [hmin]; norm_num)
  · have hvc : G.IsVertexConnected (4 * 0 + 3) := by
      rw [isVertexConnected_iff]
      refine ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin]
                 decide, fun s hs ↦ ?_⟩
      obtain ⟨l₀, hl₀⟩ := exists_fin3_notMem_of_encard_lt_three Sum.inl_injective hs
      obtain ⟨r₀, hr₀⟩ := exists_fin3_notMem_of_encard_lt_three Sum.inr_injective hs
      have hadj0 : (G.induce sᶜ).Adj ⟨Sum.inl l₀, hl₀⟩ ⟨Sum.inr r₀, hr₀⟩ := by
        simp [G, completeBipartiteGraph_adj]
      have hreach : ∀ u : (sᶜ : Set (Fin 3 ⊕ Fin 3)),
          (G.induce sᶜ).Reachable ⟨Sum.inl l₀, hl₀⟩ u := by
        rintro ⟨l | r, _⟩
        · exact hadj0.reachable.trans (Adj.reachable (by simp [G, completeBipartiteGraph_adj]))
        · exact Adj.reachable (by simp [G, completeBipartiteGraph_adj])
      exact fun u v ↦ (hreach u).symm.trans (hreach v)
    simpa using hvc.le_genConnectivity_three (k := 0) (r := 3) (by decide)

/-- Canonical sharpness witness for residue $r = 3$: $\kappa_3(K_{3,3}) = 2$. -/
theorem generalizedConnectivity_completeBipartite_three_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).generalizedConnectivity 3 = 2 := by
  have h := genConnectivity_completeBipartite_three_three_three
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) (by simp)] at h
  exact_mod_cast h

end Witnesses

end SimpleGraph
