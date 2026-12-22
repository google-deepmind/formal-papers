/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteTripartiteHypergraph

import Mathlib.Tactic.Ring

/-!
# Zykov Symmetrization for Cancellative 3-Uniform Hypergraphs

This module develops Zykov symmetrization on finite cancellative $3$-uniform hypergraphs:

- `IsCancellative.exists_saturated_isCompleteTripartite3_of_card_edges_eq`:
  every cancellative $3$-uniform hypergraph $H$ on a finite vertex set $V$ admits a cancellative
  $3$-uniform hypergraph $H'$ on $V$ with $|E(H)| \le |E(H')|$ in which any two non-adjacent
  vertices have identical link graphs; moreover, if $|E(H)| = |E(H')| = t_3(|V|)$ and $H'$ is
  complete tripartite, then $H$ itself is complete tripartite.

## Main declarations

- `TauCeti.UniformHypergraph.IsCancellative.exists_saturated_isCompleteTripartite3_of_card_edges_eq`

## References

- B. Bollobás, *Three-graphs without two triples whose symmetric difference is contained in a
  third*, Discrete Math. **8** (1974), 21–24.
- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin.
  Theory Ser. B **92** (2004), no. 1, 163–175.
* Zhenyu Ni, Lele Liu, Liying Kang, *Spectral Tur\'an Type Problems on Cancellative
  Hypergraphs*, arXiv:2207.03271 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti.UniformHypergraph

section CancellativeZykov

variable {V : Type*} [DecidableEq V]

private def zykovSwap (H : UniformHypergraph 3 V) (u v : V) : UniformHypergraph 3 V where
  edges := H.edges.filter (v ∉ ·) ∪
    (H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e).image fun e ↦ insert v (e.erase u)
  edge_card e he := by
    rcases mem_union.mp he with h1 | h2
    · exact H.edge_card e (mem_filter.mp h1).1
    · rcases mem_image.mp h2 with ⟨f, hf, rfl⟩
      rcases mem_filter.mp hf with ⟨hfH, huf, hvf⟩
      rw [card_insert_of_notMem (fun h ↦ hvf (mem_of_mem_erase h)), card_erase_of_mem huf,
        H.edge_card f hfH]

private lemma mem_zykovSwap_iff {H : UniformHypergraph 3 V} {u v : V} {e : Finset V} :
    e ∈ (zykovSwap H u v).edges ↔
      (e ∈ H.edges ∧ v ∉ e) ∨ (v ∈ e ∧ u ∉ e ∧ insert u (e.erase v) ∈ H.edges) := by
  simp only [zykovSwap, mem_union, mem_filter, mem_image]
  refine ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ?_), fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ?_)⟩
  · rcases h2 with ⟨f, ⟨hfH, huf, hvf⟩, rfl⟩
    refine ⟨mem_insert_self v _, fun hu_ins ↦ ?_, ?_⟩
    · rcases mem_insert.mp hu_ins with rfl | hu_er
      exacts [hvf huf, (mem_erase.mp hu_er).1 rfl]
    · rwa [erase_insert (fun h ↦ hvf (mem_of_mem_erase h)), insert_erase huf]
  · rcases h2 with ⟨hve, hue, hins⟩
    refine ⟨insert u (e.erase v), ⟨hins, mem_insert_self u _, fun hv_ins ↦ ?_⟩, ?_⟩
    · rcases mem_insert.mp hv_ins with rfl | hv_er
      exacts [hue hve, (mem_erase.mp hv_er).1 rfl]
    · rw [erase_insert (fun h ↦ hue (mem_of_mem_erase h)), insert_erase hve]

private lemma isCancellative_zykovSwap {H : UniformHypergraph 3 V} (hcan : H.IsCancellative)
    (u v : V) : (zykovSwap H u v).IsCancellative := by
  rw [isCancellative_iff] at hcan ⊢
  intro e₁ he₁ e₂ he₂ e₃ he₃ hne hsub
  have hnot_uv : ∀ e ∈ (zykovSwap H u v).edges, ¬ (u ∈ e ∧ v ∈ e) := fun e he ⟨hue, hve⟩ ↦ by
    rcases mem_zykovSwap_iff.mp he with ⟨_, hnv⟩ | ⟨_, hnu, _⟩
    exacts [hnv hve, hnu hue]
  have hpull : ∀ e ∈ (zykovSwap H u v).edges, v ∈ e → insert u (e.erase v) ∈ H.edges :=
    fun e he hve ↦ by
      rcases mem_zykovSwap_iff.mp he with ⟨_, hnv⟩ | ⟨_, _, hins⟩
      exacts [absurd hve hnv, hins]
  have hsd_pull : ∀ A B : Finset V, v ∈ A → v ∈ B → u ∉ A → u ∉ B →
      insert u (A.erase v) ∆ insert u (B.erase v) = A ∆ B := by
    intro A B hvA hvB huA huB
    ext x; simp only [mem_symmDiff, mem_insert, mem_erase]
    by_cases hxu : x = u; · subst hxu; simp [huA, huB]
    by_cases hxv : x = v; · subst hxv; simp [hvA, hvB, hxu]
    simp [hxu, hxv]
  have hne_pull : ∀ A B : Finset V, v ∈ A → v ∈ B → u ∉ A → u ∉ B → A ≠ B →
      insert u (A.erase v) ≠ insert u (B.erase v) := by
    intro A B hvA hvB huA huB hAB hEq
    apply hAB
    have huA' : u ∉ A.erase v := fun h ↦ huA (mem_of_mem_erase h)
    have huB' : u ∉ B.erase v := fun h ↦ huB (mem_of_mem_erase h)
    have her : A.erase v = B.erase v := by
      have := congrArg (·.erase u) hEq
      rwa [erase_insert huA', erase_insert huB'] at this
    rw [← insert_erase hvA, ← insert_erase hvB, her]
  have hmix : ∀ A B : Finset V, A ∈ (zykovSwap H u v).edges → B ∈ H.edges →
      v ∈ A → v ∉ B → v ∈ e₃ → A ∆ B ⊆ e₃ → False := by
    intro A B hA hB hvA hvB hv3 hAB
    by_cases hEq : insert u (A.erase v) = B
    · have huB : u ∈ B := hEq ▸ mem_insert_self u _
      have huA : u ∉ A := fun h ↦ hnot_uv A hA ⟨h, hvA⟩
      exact hnot_uv e₃ he₃ ⟨hAB (mem_symmDiff.mpr (Or.inr ⟨huB, huA⟩)), hv3⟩
    · refine hcan _ (hpull A hA hvA) B hB _ (hpull e₃ he₃ hv3) hEq (fun x hx ↦ ?_)
      rcases mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
      · rcases mem_insert.mp hx1 with hxu | hx1'
        · rw [hxu]; exact mem_insert_self u _
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx1').1,
            hAB (mem_symmDiff.mpr (Or.inl ⟨mem_of_mem_erase hx1', hx2⟩))⟩)
      · have hxv : x ≠ v := fun h ↦ hvB (h ▸ hx2)
        exact mem_insert_of_mem (mem_erase.mpr ⟨hxv,
          hAB (mem_symmDiff.mpr (Or.inr ⟨hx2, fun hxA ↦ hx1 (mem_insert_of_mem
            (mem_erase.mpr ⟨hxv, hxA⟩))⟩))⟩)
  by_cases hv1 : v ∈ e₁ <;> by_cases hv2 : v ∈ e₂ <;> by_cases hv3 : v ∈ e₃
  · refine hcan _ (hpull e₁ he₁ hv1) _ (hpull e₂ he₂ hv2) _ (hpull e₃ he₃ hv3)
      (hne_pull e₁ e₂ hv1 hv2 (fun h ↦ hnot_uv e₁ he₁ ⟨h, hv1⟩)
        (fun h ↦ hnot_uv e₂ he₂ ⟨h, hv2⟩) hne) ?_
    rw [hsd_pull e₁ e₂ hv1 hv2 (fun h ↦ hnot_uv e₁ he₁ ⟨h, hv1⟩)
      (fun h ↦ hnot_uv e₂ he₂ ⟨h, hv2⟩)]
    intro x hx
    have hxv : x ≠ v := fun h ↦ by
      subst h
      rcases mem_symmDiff.mp hx with ⟨_, hnv⟩ | ⟨_, hnv⟩
      exacts [hnv hv2, hnv hv1]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hxv, hsub hx⟩)
  · have he₃H : e₃ ∈ H.edges := (mem_zykovSwap_iff.mp he₃).resolve_right (fun h ↦ hv3 h.1) |>.1
    exact hcan _ (hpull e₁ he₁ hv1) _ (hpull e₂ he₂ hv2) e₃ he₃H
      (hne_pull e₁ e₂ hv1 hv2 (fun h ↦ hnot_uv e₁ he₁ ⟨h, hv1⟩)
        (fun h ↦ hnot_uv e₂ he₂ ⟨h, hv2⟩) hne)
      (by rw [hsd_pull e₁ e₂ hv1 hv2 (fun h ↦ hnot_uv e₁ he₁ ⟨h, hv1⟩)
            (fun h ↦ hnot_uv e₂ he₂ ⟨h, hv2⟩)]; exact hsub)
  · exact hmix e₁ e₂ he₁ ((mem_zykovSwap_iff.mp he₂).resolve_right (fun h ↦ hv2 h.1) |>.1)
      hv1 hv2 hv3 hsub
  · exact hv3 (hsub (mem_symmDiff.mpr (Or.inl ⟨hv1, hv2⟩)))
  · exact hmix e₂ e₁ he₂ ((mem_zykovSwap_iff.mp he₁).resolve_right (fun h ↦ hv1 h.1) |>.1)
      hv2 hv1 hv3 (symmDiff_comm e₂ e₁ ▸ hsub)
  · exact hv3 (hsub (mem_symmDiff.mpr (Or.inr ⟨hv2, hv1⟩)))
  · have he₁H : e₁ ∈ H.edges := (mem_zykovSwap_iff.mp he₁).resolve_right (fun h ↦ hv1 h.1) |>.1
    have he₂H : e₂ ∈ H.edges := (mem_zykovSwap_iff.mp he₂).resolve_right (fun h ↦ hv2 h.1) |>.1
    refine hcan e₁ he₁H e₂ he₂H _ (hpull e₃ he₃ hv3) hne (fun x hx ↦ ?_)
    have hxv : x ≠ v := fun h ↦ by
      subst h
      rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
      exacts [hv1 h1, hv2 h2]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hxv, hsub hx⟩)
  · have he₁H : e₁ ∈ H.edges := (mem_zykovSwap_iff.mp he₁).resolve_right (fun h ↦ hv1 h.1) |>.1
    have he₂H : e₂ ∈ H.edges := (mem_zykovSwap_iff.mp he₂).resolve_right (fun h ↦ hv2 h.1) |>.1
    have he₃H : e₃ ∈ H.edges := (mem_zykovSwap_iff.mp he₃).resolve_right (fun h ↦ hv3 h.1) |>.1
    exact hcan e₁ he₁H e₂ he₂H e₃ he₃H hne hsub

private lemma card_edges_zykovSwap_of_not_adj {H : UniformHypergraph 3 V} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v) :
    #(zykovSwap H u v).edges + H.degree v = #H.edges + H.degree u := by
  have hdisj : Disjoint (H.edges.filter (v ∉ ·))
      ((H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e).image fun e ↦ insert v (e.erase u)) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      rcases mem_image.mp h2 with ⟨f, _, rfl⟩
      exact (mem_filter.mp h1).2 (mem_insert_self v _)
  have hinj : #((H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e).image fun e ↦ insert v (e.erase u)) =
      #(H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e) :=
    card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ by
      rcases mem_filter.mp (mem_coe.mp hf₁) with ⟨_, huf₁, hvf₁⟩
      rcases mem_filter.mp (mem_coe.mp hf₂) with ⟨_, huf₂, hvf₂⟩
      have hv1 : v ∉ f₁.erase u := fun h ↦ hvf₁ (mem_of_mem_erase h)
      have hv2 : v ∉ f₂.erase u := fun h ↦ hvf₂ (mem_of_mem_erase h)
      have her : f₁.erase u = f₂.erase u := by
        have := congrArg (·.erase v) hEq; rwa [erase_insert hv1, erase_insert hv2] at this
      rw [← insert_erase huf₁, ← insert_erase huf₂, her]
  have hfilt_u : (H.edges.filter fun e ↦ u ∈ e ∧ v ∉ e) = H.incEdges u := by
    ext e; simp only [mem_filter, mem_incEdges_iff]
    refine ⟨fun ⟨he, hu, _⟩ ↦ ⟨he, hu⟩, fun ⟨he, hu⟩ ↦ ⟨he, hu, fun hv ↦ hnadj ⟨huv, e, he, ?_⟩⟩⟩
    intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hfilt_not : H.edges.filter (v ∉ ·) = H.edges.filter fun e ↦ ¬ v ∈ e := rfl
  have hpart := card_filter_add_card_filter_not (s := H.edges) (fun e ↦ v ∈ e)
  rw [zykovSwap, card_union_of_disjoint hdisj, hinj, hfilt_u, hfilt_not]
  simp_rw [degree_def, incEdges_def]
  omega

private lemma erase_triple_self_of_ne {v a b : V} (hav : a ≠ v) (hbv : b ≠ v) :
    ({v, a, b} : Finset V).erase v = {a, b} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  refine ⟨fun ⟨hzv, hz⟩ ↦ hz.resolve_left hzv, fun hz ↦ ?_⟩
  rcases hz with rfl | rfl
  exacts [⟨hav, Or.inr (Or.inl rfl)⟩, ⟨hbv, Or.inr (Or.inr rfl)⟩]

private lemma triple_ne_of_mem_edges {H : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ H.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 := H.edge_card _ he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [insert_eq_of_mem (by simp)] at h3
    have hle := card_insert_le a ({c} : Finset V); simp only [card_singleton] at hle; omega
  · subst h; rw [insert_eq_of_mem (by simp)] at h3
    have hle := card_insert_le b ({a} : Finset V); simp only [card_singleton] at hle; omega
  · subst h; rw [pair_eq_singleton] at h3
    have hle := card_insert_le a ({b} : Finset V); simp only [card_singleton] at hle; omega

private lemma linkGraph_zykovSwap_of_not_adj {H : UniformHypergraph 3 V} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v) :
    (zykovSwap H u v).linkGraph v = H.linkGraph u ∧
    (zykovSwap H u v).linkGraph u = H.linkGraph u := by
  have hv_not_uab : ∀ {a b : V}, ({u, a, b} : Finset V) ∈ H.edges → v ∉ ({u, a, b} : Finset V) := by
    intro a b he hv_in
    exact hnadj ⟨huv, {u, a, b}, he, fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [mem_insert_self w _, hv_in]⟩
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [linkGraph_adj, mem_zykovSwap_iff, mem_insert, mem_singleton, true_or,
      not_true_eq_false, and_false, true_and, false_or]
    refine ⟨fun ⟨hab, _, hins⟩ ↦ ⟨hab, ?_⟩, fun ⟨hab, he⟩ ↦ ⟨hab, ?_, ?_⟩⟩
    · have hcard3 := H.edge_card _ hins
      have her_card := card_insert_le u (({v, a, b} : Finset V).erase v)
      have hav : a ≠ v := fun h ↦ by
        have hsub : ({v, a, b} : Finset V).erase v ⊆ {b} := fun x hx ↦ by
          simp only [mem_erase, mem_insert, mem_singleton, h] at hx ⊢; tauto
        have hle := card_le_card hsub; simp only [card_singleton] at hle; omega
      have hbv : b ≠ v := fun h ↦ by
        have hsub : ({v, a, b} : Finset V).erase v ⊆ {a} := fun x hx ↦ by
          simp only [mem_erase, mem_insert, mem_singleton, h] at hx ⊢; tauto
        have hle := card_le_card hsub; simp only [card_singleton] at hle; omega
      rwa [erase_triple_self_of_ne hav hbv] at hins
    · rcases triple_ne_of_mem_edges he with ⟨hua, hub, _⟩
      rintro (hu_v | hu_a | hu_b); exacts [huv hu_v, hua hu_a, hub hu_b]
    · have hv_not := hv_not_uab he
      simp only [mem_insert, mem_singleton, not_or] at hv_not
      rwa [erase_triple_self_of_ne (Ne.symm hv_not.2.1) (Ne.symm hv_not.2.2)]
  · ext a b
    simp only [linkGraph_adj, mem_zykovSwap_iff, mem_insert, mem_singleton, true_or,
      not_true_eq_false, false_and, and_false, or_false]
    refine ⟨fun ⟨hab, he, _⟩ ↦ ⟨hab, he⟩, fun ⟨hab, he⟩ ↦ ⟨hab, he, ?_⟩⟩
    simpa only [mem_insert, mem_singleton] using hv_not_uab he

private lemma linkGraph_eq_zykovSwap_of_linkGraph_eq
    {H : UniformHypergraph 3 V} {u v x y : V}
    (huv : u ≠ v) (hxv : x ≠ v) (hyv : y ≠ v)
    (hxy : H.linkGraph x = H.linkGraph y) :
    (zykovSwap H u v).linkGraph x = (zykovSwap H u v).linkGraph y := by
  have hadj_iff : ∀ z : V, z ≠ v → ∀ a b : V,
      ((zykovSwap H u v).linkGraph z).Adj a b ↔
        a ≠ b ∧
          ((v ≠ a ∧ v ≠ b ∧ (H.linkGraph z).Adj a b) ∨
           (a = v ∧ b ≠ v ∧ u ≠ b ∧ (H.linkGraph z).Adj u b) ∨
           (b = v ∧ a ≠ v ∧ u ≠ a ∧ (H.linkGraph z).Adj a u)) := by
    intro z hzv a b
    rw [linkGraph_adj, mem_zykovSwap_iff]
    refine ⟨fun ⟨hab, h⟩ ↦ ⟨hab, ?_⟩, fun ⟨hab, h⟩ ↦ ⟨hab, ?_⟩⟩
    · rcases h with ⟨he, hnv⟩ | ⟨hv_in, hu_not, hins⟩
      · left
        exact ⟨fun h ↦ hnv (by simp [h]), fun h ↦ hnv (by simp [h]), linkGraph_adj.mpr ⟨hab, he⟩⟩
      · simp only [mem_insert, mem_singleton] at hv_in
        rcases hv_in with hvz | hva | hvb
        · exact absurd hvz.symm hzv
        · right; left
          have hub : u ≠ b := fun h ↦ hu_not (by simp [h])
          have hbv : b ≠ v := hva ▸ hab.symm
          have her : ({z, a, b} : Finset V).erase v = {z, b} := by
            ext w; simp only [mem_erase, mem_insert, mem_singleton, ← hva]
            exact ⟨fun ⟨hwv, hw⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr (h.resolve_left hwv)),
              fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ hzv, Or.inl h⟩)
                (fun h ↦ ⟨h ▸ hbv, Or.inr (Or.inr h)⟩)⟩
          have hset : ({z, u, b} : Finset V) = insert u ({z, b} : Finset V) := by
            ext w; simp only [mem_insert, mem_singleton]; tauto
          rw [her, ← hset] at hins
          exact ⟨hva.symm, hbv, hub, linkGraph_adj.mpr ⟨hub, hins⟩⟩
        · right; right
          have hua : u ≠ a := fun h ↦ hu_not (by simp [h])
          have hav : a ≠ v := hvb ▸ hab
          have her : ({z, a, b} : Finset V).erase v = {z, a} := by
            ext w; simp only [mem_erase, mem_insert, mem_singleton, ← hvb]
            exact ⟨fun ⟨hwv, hw⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr (h.resolve_right hwv)),
              fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ hzv, Or.inl h⟩)
                (fun h ↦ ⟨h ▸ hav, Or.inr (Or.inl h)⟩)⟩
          have hset : ({z, a, u} : Finset V) = insert u ({z, a} : Finset V) := by
            ext w; simp only [mem_insert, mem_singleton]; tauto
          rw [her, ← hset] at hins
          exact ⟨hvb.symm, hav, hua, linkGraph_adj.mpr ⟨hua.symm, hins⟩⟩
    · rcases h with ⟨hva, hvb, hadj⟩ | ⟨hav, hvb, hub, hadj⟩ | ⟨hbv, hva, hua, hadj⟩
      · left
        refine ⟨(linkGraph_adj.mp hadj).2, ?_⟩
        simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
        exacts [hzv rfl, hva rfl, hvb rfl]
      · right
        have he : ({z, u, b} : Finset V) ∈ H.edges := (linkGraph_adj.mp hadj).2
        rcases triple_ne_of_mem_edges he with ⟨hzu, _, _⟩
        have hu_not : u ∉ ({z, a, b} : Finset V) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
          exacts [hzu rfl, huv hav, hub rfl]
        have her : ({z, a, b} : Finset V).erase v = {z, b} := by
          ext w; simp only [mem_erase, mem_insert, mem_singleton, hav]
          exact ⟨fun ⟨hwv, hw⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr (h.resolve_left hwv)),
            fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ hzv, Or.inl h⟩)
              (fun h ↦ ⟨h ▸ hvb, Or.inr (Or.inr h)⟩)⟩
        have hset : insert u ({z, b} : Finset V) = {z, u, b} := by
          ext w; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨by simp [hav], hu_not, ?_⟩; rwa [her, hset]
      · right
        have he : ({z, a, u} : Finset V) ∈ H.edges := (linkGraph_adj.mp hadj).2
        rcases triple_ne_of_mem_edges he with ⟨_, hzu, _⟩
        have hu_not : u ∉ ({z, a, b} : Finset V) := by
          simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
          exacts [hzu rfl, hua rfl, huv hbv]
        have her : ({z, a, b} : Finset V).erase v = {z, a} := by
          ext w; simp only [mem_erase, mem_insert, mem_singleton, hbv]
          exact ⟨fun ⟨hwv, hw⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr (h.resolve_right hwv)),
            fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ hzv, Or.inl h⟩)
              (fun h ↦ ⟨h ▸ hva, Or.inr (Or.inl h)⟩)⟩
        have hset : insert u ({z, a} : Finset V) = {z, a, u} := by
          ext w; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨by simp [hbv], hu_not, ?_⟩; rwa [her, hset]
  ext a b
  rw [hadj_iff x hxv a b, hadj_iff y hyv a b, hxy]

private lemma cancellative_elim_pair {H : UniformHypergraph 3 V} (hcan : H.IsCancellative)
    {p q r s : V} {e₃ : Finset V} (hpq : p ≠ q)
    (he₁ : ({p, r, s} : Finset V) ∈ H.edges) (he₂ : ({q, r, s} : Finset V) ∈ H.edges)
    (he₃ : e₃ ∈ H.edges) (hp₃ : p ∈ e₃) (hq₃ : q ∈ e₃) : False := by
  rcases triple_ne_of_mem_edges he₁ with ⟨hpr, hps, _⟩
  have hne : ({p, r, s} : Finset V) ≠ {q, r, s} := fun hEq ↦ by
    have hp_mem : p ∈ ({q, r, s} : Finset V) := hEq ▸ mem_insert_self p _
    simp only [mem_insert, mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    exacts [hpq rfl, hpr rfl, hps rfl]
  have hsub : ({p, r, s} : Finset V) ∆ {q, r, s} ⊆ e₃ := by
    intro w hw
    rcases mem_symmDiff.mp hw with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
    · rcases mem_insert.mp hw1 with rfl | hw_rs
      exacts [hp₃, absurd (mem_insert_of_mem hw_rs) hw2]
    · rcases mem_insert.mp hw2 with rfl | hw_rs
      exacts [hq₃, absurd (mem_insert_of_mem hw_rs) hw1]
  exact isCancellative_iff.mp hcan _ he₁ _ he₂ e₃ he₃ hne hsub

private lemma triple_perm132 (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_perm213 (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_perm312 (a b c : V) : ({a, b, c} : Finset V) = {c, a, b} := by
  ext w; simp only [mem_insert, mem_singleton]; tauto

variable [Fintype V]

private noncomputable def linkClass (H : UniformHypergraph 3 V) (u : V) : Finset V := by
  classical
  exact univ.filter fun w ↦ H.linkGraph w = H.linkGraph u

private lemma mem_linkClass_iff {H : UniformHypergraph 3 V} {u w : V} :
    w ∈ linkClass H u ↔ H.linkGraph w = H.linkGraph u := by
  classical
  simp [linkClass]

private noncomputable def twinCount (H : UniformHypergraph 3 V) : ℕ := by
  classical
  exact #((univ ×ˢ univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ H.linkGraph p.1 = H.linkGraph p.2)

private lemma twinCount_le (H : UniformHypergraph 3 V) :
    twinCount H ≤ (Fintype.card V) ^ 2 := by
  classical
  dsimp [twinCount]
  refine (card_le_card (filter_subset _ _)).trans_eq ?_
  rw [card_univ, Fintype.card_prod, sq]

private lemma twinCount_lt_zykovSwap {H : UniformHypergraph 3 V}
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v)
    (hlink_ne : H.linkGraph u ≠ H.linkGraph v)
    (hclass_le : #(linkClass H v) ≤ #(linkClass H u)) :
    twinCount H < twinCount (zykovSwap H u v) := by
  classical
  set H' := zykovSwap H u v
  obtain ⟨hlink_v, hlink_u⟩ := linkGraph_zykovSwap_of_not_adj huv hnadj
  set C_u := linkClass H u
  set C_v := linkClass H v
  have hv_mem_Cv : v ∈ C_v := mem_linkClass_iff.mpr rfl
  have hv_not_Cu : v ∉ C_u := fun h ↦ hlink_ne (mem_linkClass_iff.mp h).symm
  let T := (univ ×ˢ univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ H.linkGraph p.1 = H.linkGraph p.2
  let T' := (univ ×ˢ univ).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ H'.linkGraph p.1 = H'.linkGraph p.2
  let drop := (C_v.erase v ×ˢ {v}) ∪ ({v} ×ˢ C_v.erase v)
  let add := (C_u ×ˢ {v}) ∪ ({v} ×ˢ C_u)
  have hsub : T \ drop ⊆ T' \ add := by
    intro p hp
    rcases mem_sdiff.mp hp with ⟨hpT, hp_not_drop⟩
    rcases mem_filter.mp hpT with ⟨_, hp_ne, hp_link⟩
    have hp1_v_not : ¬ (p.1 = v ∧ p.2 ∈ C_v) := by
      rintro ⟨hp1_eq, hp2Cv⟩
      exact hp_not_drop (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton.mpr hp1_eq, mem_erase.mpr ⟨hp1_eq ▸ hp_ne.symm, hp2Cv⟩⟩))
    have hp2_v_not : ¬ (p.2 = v ∧ p.1 ∈ C_v) := by
      rintro ⟨hp2_eq, hp1Cv⟩
      exact hp_not_drop (mem_union_left _ (mem_product.mpr
        ⟨mem_erase.mpr ⟨hp2_eq ▸ hp_ne, hp1Cv⟩, mem_singleton.mpr hp2_eq⟩))
    have hp1_ne_v : p.1 ≠ v := fun h ↦ hp1_v_not ⟨h, mem_linkClass_iff.mpr (h ▸ hp_link.symm)⟩
    have hp2_ne_v : p.2 ≠ v := fun h ↦ hp2_v_not ⟨h, mem_linkClass_iff.mpr (h ▸ hp_link)⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp_ne,
      linkGraph_eq_zykovSwap_of_linkGraph_eq huv hp1_ne_v hp2_ne_v hp_link⟩, ?_⟩
    rw [mem_union, mem_product, mem_product, mem_singleton, mem_singleton]
    rintro (⟨_, hp2⟩ | ⟨hp1, _⟩)
    exacts [hp2_ne_v hp2, hp1_ne_v hp1]
  have hadd_sub : add ⊆ T' := by
    rintro ⟨x, y⟩ hp
    rcases mem_union.mp hp with h1 | h2
    · have hxCu : x ∈ C_u := (mem_product.mp h1).1
      rw [show y = v from mem_singleton.mp (mem_product.mp h1).2]
      have hxv : x ≠ v := fun h ↦ hv_not_Cu (h ▸ hxCu)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hxv,
        (linkGraph_eq_zykovSwap_of_linkGraph_eq huv hxv huv
          (mem_linkClass_iff.mp hxCu)).trans (hlink_u.trans hlink_v.symm)⟩
    · have hyCu : y ∈ C_u := (mem_product.mp h2).2
      rw [show x = v from mem_singleton.mp (mem_product.mp h2).1]
      have hyv : y ≠ v := fun h ↦ hv_not_Cu (h ▸ hyCu)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hyv.symm,
        hlink_v.trans (hlink_u.symm.trans (linkGraph_eq_zykovSwap_of_linkGraph_eq huv huv hyv
          (mem_linkClass_iff.mp hyCu).symm))⟩
  have hdrop_sub : drop ⊆ T := by
    rintro ⟨x, y⟩ hp
    rcases mem_union.mp hp with h1 | h2
    · rcases mem_erase.mp (show x ∈ C_v.erase v from (mem_product.mp h1).1) with ⟨hxv, hxCv⟩
      rw [show y = v from mem_singleton.mp (mem_product.mp h1).2]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hxv,
        mem_linkClass_iff.mp hxCv⟩
    · rcases mem_erase.mp (show y ∈ C_v.erase v from (mem_product.mp h2).2) with ⟨hyv, hyCv⟩
      rw [show x = v from mem_singleton.mp (mem_product.mp h2).1]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hyv.symm,
        (mem_linkClass_iff.mp hyCv).symm⟩
  have hdrop_card : #drop = 2 * (#C_v - 1) := by
    have hdisj_d : Disjoint (C_v.erase v ×ˢ ({v} : Finset V)) ({v} ×ˢ C_v.erase v) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        (mem_erase.mp (mem_product.mp h1).1).1 (mem_singleton.mp (mem_product.mp h2).1)
    rw [card_union_of_disjoint hdisj_d, card_product, card_product, card_singleton,
      card_erase_of_mem hv_mem_Cv]; ring
  have hadd_card : #add = 2 * #C_u := by
    have hdisj_a : Disjoint (C_u ×ˢ ({v} : Finset V)) ({v} ×ˢ C_u) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        hv_not_Cu (mem_singleton.mp (mem_product.mp h2).1 ▸ (mem_product.mp h1).1)
    rw [card_union_of_disjoint hdisj_a, card_product, card_product, card_singleton]; ring
  have hT_split := card_sdiff_add_card_inter T drop
  have hT'_split := card_sdiff_add_card_inter T' add
  rw [inter_eq_right.mpr hdrop_sub] at hT_split; rw [inter_eq_right.mpr hadd_sub] at hT'_split
  have hle_diff := card_le_card hsub; have hv_pos : 1 ≤ #C_v := card_pos.mpr ⟨v, hv_mem_Cv⟩
  have hcardT : twinCount H = #T := rfl; have hcardT' : twinCount H' = #T' := rfl
  omega

private noncomputable def zykovPot (H : UniformHypergraph 3 V) : ℕ :=
  ((Fintype.card V).choose 3 - #H.edges) * ((Fintype.card V) ^ 2 + 1) +
    ((Fintype.card V) ^ 2 - twinCount H)

private lemma zykovPot_lt_of_card_edges_lt {H H' : UniformHypergraph 3 V}
    (hlt : #H.edges < #H'.edges) : zykovPot H' < zykovPot H := by
  have hG'_max : #H'.edges ≤ (Fintype.card V).choose 3 := H'.card_edges_le
  have htwin_max : twinCount H ≤ (Fintype.card V) ^ 2 := twinCount_le H
  have htwin'_max : twinCount H' ≤ (Fintype.card V) ^ 2 := twinCount_le H'
  have hmul : 1 * ((Fintype.card V) ^ 2 + 1) ≤
      (((Fintype.card V).choose 3 - #H.edges) -
        ((Fintype.card V).choose 3 - #H'.edges)) * ((Fintype.card V) ^ 2 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul, one_mul] at hmul
  dsimp [zykovPot]
  omega

private lemma exists_zykov_step {H : UniformHypergraph 3 V} (hcan : H.IsCancellative)
    (hnot_sat : ¬ ∀ u v : V, u ≠ v → ¬ H.shadowGraph.Adj u v → H.linkGraph u = H.linkGraph v) :
    ∃ u v : V, u ≠ v ∧ ¬ H.shadowGraph.Adj u v ∧
      (zykovSwap H u v).IsCancellative ∧
      #H.edges ≤ #(zykovSwap H u v).edges ∧
      zykovPot (zykovSwap H u v) < zykovPot H := by
  push Not at hnot_sat
  obtain ⟨u₀, v₀, huv₀, hnadj₀, hlink₀⟩ := hnot_sat
  have hgood : ∀ u v : V, u ≠ v → ¬ H.shadowGraph.Adj u v → H.linkGraph u ≠ H.linkGraph v →
      H.degree v ≤ H.degree u → #(linkClass H v) ≤ #(linkClass H u) →
      ∃ a b : V, a ≠ b ∧ ¬ H.shadowGraph.Adj a b ∧
        (zykovSwap H a b).IsCancellative ∧
        #H.edges ≤ #(zykovSwap H a b).edges ∧
        zykovPot (zykovSwap H a b) < zykovPot H := by
    intro u v huv hnadj hlink hdeg hcls
    refine ⟨u, v, huv, hnadj, isCancellative_zykovSwap hcan u v, ?_, ?_⟩
    · have := card_edges_zykovSwap_of_not_adj huv hnadj; omega
    · have hedge_eq := card_edges_zykovSwap_of_not_adj huv hnadj
      have hG_le : #H.edges ≤ #(zykovSwap H u v).edges := by omega
      rcases eq_or_lt_of_le hG_le with heq_e | hlt_e
      · have htwin_max : twinCount H ≤ (Fintype.card V) ^ 2 := twinCount_le H
        have htwin'_max : twinCount (zykovSwap H u v) ≤ (Fintype.card V) ^ 2 := twinCount_le _
        have htw := twinCount_lt_zykovSwap huv hnadj hlink hcls
        dsimp [zykovPot]; rw [heq_e]; omega
      · exact zykovPot_lt_of_card_edges_lt hlt_e
  rcases Nat.lt_trichotomy (H.degree v₀) (H.degree u₀) with hlt | heq | hgt
  · have hedge_eq := card_edges_zykovSwap_of_not_adj huv₀ hnadj₀
    exact ⟨u₀, v₀, huv₀, hnadj₀, isCancellative_zykovSwap hcan u₀ v₀,
      by omega, zykovPot_lt_of_card_edges_lt (by omega)⟩
  · rcases le_total #(linkClass H v₀) #(linkClass H u₀) with hcls | hcls
    · exact hgood u₀ v₀ huv₀ hnadj₀ hlink₀ heq.le hcls
    · exact hgood v₀ u₀ huv₀.symm (fun h ↦ hnadj₀ h.symm) hlink₀.symm heq.ge hcls
  · have hedge_eq := card_edges_zykovSwap_of_not_adj huv₀.symm (fun h ↦ hnadj₀ h.symm)
    exact ⟨v₀, u₀, huv₀.symm, fun h ↦ hnadj₀ h.symm, isCancellative_zykovSwap hcan v₀ u₀,
      by omega, zykovPot_lt_of_card_edges_lt (by omega)⟩

private lemma bilinear_eq_zero_of_le {b c b₁ c₁ a_B a_C : ℕ}
    (hb_pos : 1 ≤ b) (hc_pos : 1 ≤ c) (hb₁_le : b₁ ≤ b) (hc₁_le : c₁ ≤ c)
    (ha_lt_b : a_B + a_C < b) (ha_lt_c : a_B + a_C < c)
    (hbound : b * c ≤ (b - b₁) * (c - c₁) + a_B * b₁ + a_C * c₁) :
    b₁ = 0 ∧ c₁ = 0 := by
  set b₀ := b - b₁
  set c₀ := c - c₁
  have hb_eq : b = b₀ + b₁ := by omega
  have hc_eq : c = c₀ + c₁ := by omega
  have h1 : a_B * b + 1 ≤ b * c := by
    calc a_B * b + 1 ≤ a_B * b + b := by omega
      _ = b * (a_B + 1) := by ring
      _ ≤ b * c := Nat.mul_le_mul_left b (by omega)
  have h2 : a_C * c + 1 ≤ b * c := by
    calc a_C * c + 1 ≤ a_C * c + c := by omega
      _ = (a_C + 1) * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right c (by omega)
  have h3 : a_B * b + a_C * c + 1 ≤ b * c := by
    rcases le_total b c with hbc | hcb
    · calc a_B * b + a_C * c + 1 ≤ a_B * c + a_C * c + c :=
            Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left a_B hbc) _) hc_pos
        _ = (a_B + a_C + 1) * c := by ring
        _ ≤ b * c := Nat.mul_le_mul_right c (by omega)
    · calc a_B * b + a_C * c + 1 ≤ a_B * b + a_C * b + b :=
            Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left a_C hcb) _) hb_pos
        _ = b * (a_B + a_C + 1) := by ring
        _ ≤ b * c := Nat.mul_le_mul_left b (by omega)
  have hm1 : b₁ * c₀ * (a_B * b) + b₁ * c₀ ≤ b₁ * c₀ * (b * c) := by
    simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (b₁ * c₀) h1
  have hm2 : b₀ * c₁ * (a_C * c) + b₀ * c₁ ≤ b₀ * c₁ * (b * c) := by
    simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (b₀ * c₁) h2
  have hm3 : b₁ * c₁ * (a_B * b + a_C * c) + b₁ * c₁ ≤ b₁ * c₁ * (b * c) := by
    simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (b₁ * c₁) h3
  have hid1 : b * c * (b * c) =
      b₀ * c₀ * (b * c) + b₁ * c₀ * (b * c) + b₀ * c₁ * (b * c) + b₁ * c₁ * (b * c) := by
    calc b * c * (b * c) = (b₀ + b₁) * (c₀ + c₁) * (b * c) := by rw [hb_eq, hc_eq]
      _ = b₀ * c₀ * (b * c) + b₁ * c₀ * (b * c) + b₀ * c₁ * (b * c) + b₁ * c₁ * (b * c) := by ring
  have hid2 : b * c * (b₀ * c₀ + a_B * b₁ + a_C * c₁) =
      b₀ * c₀ * (b * c) + b₁ * c₀ * (a_B * b) + b₀ * c₁ * (a_C * c) +
        b₁ * c₁ * (a_B * b + a_C * c) := by
    have hbc_exp : b * c = (b₀ + b₁) * (c₀ + c₁) := by rw [hb_eq, hc_eq]
    calc b * c * (b₀ * c₀ + a_B * b₁ + a_C * c₁)
        = (b₀ + b₁) * (c₀ + c₁) * (b₀ * c₀ + a_B * b₁ + a_C * c₁) := by rw [hbc_exp]
      _ = b₀ * c₀ * ((b₀ + b₁) * (c₀ + c₁)) + b₁ * c₀ * (a_B * (b₀ + b₁)) +
            b₀ * c₁ * (a_C * (c₀ + c₁)) +
            b₁ * c₁ * (a_B * (b₀ + b₁) + a_C * (c₀ + c₁)) := by ring
      _ = b₀ * c₀ * (b * c) + b₁ * c₀ * (a_B * b) + b₀ * c₁ * (a_C * c) +
            b₁ * c₁ * (a_B * b + a_C * c) := by rw [← hbc_exp, ← hb_eq, ← hc_eq]
  have hmul_le := Nat.mul_le_mul_left (b * c) hbound
  have hb₁c : b₁ * c = b₁ * c₀ + b₁ * c₁ := by rw [hc_eq]; ring
  have hbc₁ : b * c₁ = b₀ * c₁ + b₁ * c₁ := by rw [hb_eq]; ring
  have hb₁_zero : b₁ * c = 0 := by omega
  have hc₁_zero : b * c₁ = 0 := by omega
  exact ⟨(Nat.mul_eq_zero.mp hb₁_zero).resolve_right (by omega),
    (Nat.mul_eq_zero.mp hc₁_zero).resolve_left (by omega)⟩

private lemma eq_zykovSwap_of_same_part {H : UniformHypergraph 3 V}
    (hcan : H.IsCancellative) {u v : V} (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v)
    (hEq_step : #H.edges = #(zykovSwap H u v).edges)
    (hEq_bal : #(zykovSwap H u v).edges = balancedTripartiteCount (Fintype.card V))
    {A B C : Finset V} (hpart : IsTripartition A B C)
    (hcross : (zykovSwap H u v).edges = (univ.powersetCard 3).filter (IsCrossTriple A B C))
    (hB_ne : B.Nonempty) (hC_ne : C.Nonempty) (huA : u ∈ A) (hvA : v ∈ A) :
    H = zykovSwap H u v := by
  classical
  rcases isTripartition_iff.mp hpart with ⟨dAB, dAC, dBC, hunion⟩
  obtain ⟨b₀, hb₀⟩ := hB_ne
  obtain ⟨c₀, hc₀⟩ := hC_ne
  have hsum : #A + #B + #C = Fintype.card V := card_add_card_add_card_of_isTripartition hpart
  have hmul_bal : #A * #B * #C = balancedTripartiteCount (Fintype.card V) := by
    rw [← card_crossTriples_eq_mul_mul hpart, ← hcross, hEq_bal]
  have hB_pos : 1 ≤ #B := card_pos.mpr ⟨b₀, hb₀⟩
  have hC_pos : 1 ≤ #C := card_pos.mpr ⟨c₀, hc₀⟩
  have hA_le_B : #A ≤ #B + 1 := by
    by_contra hlt
    obtain ⟨d, hd⟩ : ∃ d, #A = #B + 2 + d := ⟨#A - (#B + 2), by omega⟩
    have hle := mul_mul_le_balancedTripartiteCount (a := #B + 1 + d) (b := #B + 1) (c := #C)
      (n := Fintype.card V) (by omega)
    rw [← hmul_bal, hd] at hle
    have hident : (#B + 1 + d) * (#B + 1) * #C = (#B + 2 + d) * #B * #C + (d + 1) * #C := by ring
    have hpos : 1 ≤ (d + 1) * #C := Nat.mul_pos (by omega) hC_pos
    omega
  have hA_le_C : #A ≤ #C + 1 := by
    by_contra hlt
    obtain ⟨d, hd⟩ : ∃ d, #A = #C + 2 + d := ⟨#A - (#C + 2), by omega⟩
    have hle := mul_mul_le_balancedTripartiteCount (a := #C + 1 + d) (b := #B) (c := #C + 1)
      (n := Fintype.card V) (by omega)
    rw [← hmul_bal, hd] at hle
    have hident : (#C + 1 + d) * #B * (#C + 1) = (#C + 2 + d) * #B * #C + (d + 1) * #B := by ring
    have hpos : 1 ≤ (d + 1) * #B := Nat.mul_pos (by omega) hB_pos
    omega
  let A' : Finset V := A \ {u, v}
  have huv_sub : ({u, v} : Finset V) ⊆ A := fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hcard_A' : #A' + 2 = #A := by
    dsimp [A']
    rw [card_sdiff_of_subset huv_sub, card_pair huv]
    have hle := card_le_card huv_sub
    rw [card_pair huv] at hle; omega
  have hA'_lt_B : #A' < #B := by omega
  have hA'_lt_C : #A' < #C := by omega
  have hcross_H : ∀ a ∈ A, a ≠ v → ∀ b ∈ B, ∀ c ∈ C, ({a, b, c} : Finset V) ∈ H.edges := by
    intro a ha hav b hb c hc
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp dAB ha (h ▸ hb)
    have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp dAC ha (h ▸ hc)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp dBC hb (h ▸ hc)
    have hmem' : ({a, b, c} : Finset V) ∈ (zykovSwap H u v).edges := by
      rw [hcross]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        (isCrossTriple_iff_exists_mem hpart).mpr ⟨a, ha, b, hb, c, hc, rfl⟩⟩
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    refine (mem_zykovSwap_iff.mp hmem').resolve_right (fun h ↦ ?_) |>.1
    simp only [mem_insert, mem_singleton] at h
    rcases h.1 with rfl | rfl | rfl
    exacts [hav rfl, Finset.disjoint_left.mp dAB hvA hb, Finset.disjoint_left.mp dAC hvA hc]
  have hdeg_u : H.degree u = #B * #C := by
    rw [degree_def, ← card_product]
    symm
    refine card_bij (fun (p : V × V) _ ↦ ({u, p.1, p.2} : Finset V)) ?_ ?_ ?_
    · rintro ⟨b, c⟩ hp
      rcases mem_product.mp hp with ⟨hb, hc⟩
      exact mem_incEdges_iff.mpr ⟨hcross_H u huA huv b hb c hc, by simp⟩
    · rintro ⟨b₁, c₁⟩ hp₁ ⟨b₂, c₂⟩ hp₂ hEq
      rcases mem_product.mp hp₁ with ⟨hb₁, hc₁⟩
      rcases mem_product.mp hp₂ with ⟨hb₂, hc₂⟩
      have hb_eq : b₁ = b₂ := by
        have hm : b₁ ∈ ({u, b₂, c₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [absurd hb₁ (Finset.disjoint_left.mp dAB huA), rfl,
          absurd hc₂ (Finset.disjoint_left.mp dBC hb₁)]
      have hc_eq : c₁ = c₂ := by
        have hm : c₁ ∈ ({u, b₂, c₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [absurd hc₁ (Finset.disjoint_left.mp dAC huA),
          absurd hb₂ (Finset.disjoint_right.mp dBC hc₁), rfl]
      exact Prod.ext hb_eq hc_eq
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heH, hue⟩
      have hnv : v ∉ e := fun hve ↦ hnadj ⟨huv, e, heH, fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption⟩
      have he' : e ∈ (zykovSwap H u v).edges := mem_zykovSwap_iff.mpr (Or.inl ⟨heH, hnv⟩)
      rw [hcross] at he'
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ :=
        (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp he').2
      have ha_eq : a = u := by
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with rfl | rfl | rfl
        exacts [rfl, absurd hb (Finset.disjoint_left.mp dAB huA),
          absurd hc (Finset.disjoint_left.mp dAC huA)]
      subst ha_eq
      exact ⟨(b, c), mem_product.mpr ⟨hb, hc⟩, rfl⟩
  have hdeg_eq : H.degree v = H.degree u := by
    have := card_edges_zykovSwap_of_not_adj huv hnadj; omega
  let Lv := H.linkGraph v
  have hcard_Lv : #Lv.edgeFinset = #B * #C :=
    (H.card_edgeFinset_linkGraph v).trans (hdeg_eq.trans hdeg_u)
  have hadj_mem : ∀ {x y : V}, Lv.Adj x y → x ∈ A' ∪ B ∪ C := by
    intro x y hxy
    have hxv : x ≠ v := fun h ↦ by subst h; exact H.not_linkGraph_adj_self_left x y hxy
    have hxu : x ≠ u := fun h ↦ hnadj ⟨huv, {v, x, y}, (linkGraph_adj.mp hxy).2, fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [by simp [h], by simp]⟩
    have hxU : x ∈ A ∪ B ∪ C := hunion.symm ▸ mem_univ x
    simp only [mem_union] at hxU ⊢
    rcases hxU with (hxA | hxB) | hxC
    · exact Or.inl (Or.inl (mem_sdiff.mpr ⟨hxA, by simp [hxu, hxv]⟩))
    · exact Or.inl (Or.inr hxB)
    · exact Or.inr hxC
  have hno_A' : ∀ {x y : V}, x ∈ A' → y ∈ A' → ¬ Lv.Adj x y := by
    intro x y hx hy ⟨hxy, he⟩
    have hxv : x ≠ v := fun h ↦ (mem_sdiff.mp hx).2 (by simp [h])
    have hyv : y ≠ v := fun h ↦ (mem_sdiff.mp hy).2 (by simp [h])
    exact cancellative_elim_pair hcan hxy (hcross_H x (mem_sdiff.mp hx).1 hxv b₀ hb₀ c₀ hc₀)
      (hcross_H y (mem_sdiff.mp hy).1 hyv b₀ hb₀ c₀ hc₀) he (by simp) (by simp)
  have hno_B : ∀ {x y : V}, x ∈ B → y ∈ B → ¬ Lv.Adj x y := by
    intro x y hx hy ⟨hxy, he⟩
    exact cancellative_elim_pair hcan hxy (triple_perm213 u x c₀ ▸ hcross_H u huA huv x hx c₀ hc₀)
      (triple_perm213 u y c₀ ▸ hcross_H u huA huv y hy c₀ hc₀) he (by simp) (by simp)
  have hno_C : ∀ {x y : V}, x ∈ C → y ∈ C → ¬ Lv.Adj x y := by
    intro x y hx hy ⟨hxy, he⟩
    exact cancellative_elim_pair hcan hxy (triple_perm312 u b₀ x ▸ hcross_H u huA huv b₀ hb₀ x hx)
      (triple_perm312 u b₀ y ▸ hcross_H u huA huv b₀ hb₀ y hy) he (by simp) (by simp)
  have hno_AB_BC : ∀ {x y c : V}, x ∈ A' → y ∈ B → c ∈ C → Lv.Adj x y → ¬ Lv.Adj y c := by
    intro x y c hx hy hc hxy hyc
    have hxv : x ≠ v := fun h ↦ (mem_sdiff.mp hx).2 (by simp [h])
    exact cancellative_elim_pair hcan hxv (hcross_H x (mem_sdiff.mp hx).1 hxv y hy c hc)
      (linkGraph_adj.mp hyc).2 (linkGraph_adj.mp hxy).2 (by simp) (by simp)
  have hno_AB_AC : ∀ {x y c : V}, x ∈ A' → y ∈ B → c ∈ C → Lv.Adj x y → ¬ Lv.Adj x c := by
    intro x y c hx hy hc hxy hxc
    have hxv : x ≠ v := fun h ↦ (mem_sdiff.mp hx).2 (by simp [h])
    have hyv : y ≠ v := fun h ↦ Finset.disjoint_left.mp dAB hvA (h ▸ hy)
    exact cancellative_elim_pair hcan hyv
      (triple_perm213 x y c ▸ hcross_H x (mem_sdiff.mp hx).1 hxv y hy c hc)
      (linkGraph_adj.mp hxc).2 (linkGraph_adj.mp hxy).2 (by simp) (by simp)
  have hno_AC_BC : ∀ {x y c : V}, x ∈ A' → y ∈ B → c ∈ C → Lv.Adj x c → ¬ Lv.Adj y c := by
    intro x y c hx hy hc hxc hyc
    have hxv : x ≠ v := fun h ↦ (mem_sdiff.mp hx).2 (by simp [h])
    exact cancellative_elim_pair hcan hxv
      (triple_perm132 x y c ▸ hcross_H x (mem_sdiff.mp hx).1 hxv y hy c hc)
      (triple_perm132 v y c ▸ (linkGraph_adj.mp hyc).2) (linkGraph_adj.mp hxc).2
      (by simp) (by simp)
  let B₁ := B.filter fun y ↦ ∃ x ∈ A', Lv.Adj x y
  let C₁ := C.filter fun c ↦ ∃ x ∈ A', Lv.Adj x c
  let A'_B := A'.filter fun x ↦ ∃ y ∈ B, Lv.Adj x y
  let A'_C := A' \ A'_B
  let S : Finset (V × V) := ((B \ B₁) ×ˢ (C \ C₁)) ∪ (A'_B ×ˢ B₁) ∪ (A'_C ×ˢ C₁)
  have hmem_AB : ∀ {x y : V}, x ∈ A' → y ∈ B → Lv.Adj x y → (x, y) ∈ S := fun hx hy hxy ↦
    mem_union_left _ (mem_union_right _ (mem_product.mpr
      ⟨mem_filter.mpr ⟨hx, _, hy, hxy⟩, mem_filter.mpr ⟨hy, _, hx, hxy⟩⟩))
  have hmem_AC : ∀ {x y : V}, x ∈ A' → y ∈ C → Lv.Adj x y → (x, y) ∈ S := fun hx hy hxy ↦
    mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, fun h ↦ by
      rcases (mem_filter.mp h).2 with ⟨b, hb, hxb⟩
      exact hno_AB_AC hx hb hy hxb hxy⟩, mem_filter.mpr ⟨hy, _, hx, hxy⟩⟩)
  have hmem_BC : ∀ {x y : V}, x ∈ B → y ∈ C → Lv.Adj x y → (x, y) ∈ S := fun hx hy hxy ↦
    mem_union_left _ (mem_union_left _ (mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hx, fun h ↦ by
        rcases (mem_filter.mp h).2 with ⟨a, ha, hax⟩
        exact hno_AB_BC ha hx hy hax hxy⟩,
       mem_sdiff.mpr ⟨hy, fun h ↦ by
        rcases (mem_filter.mp h).2 with ⟨a, ha, hay⟩
        exact hno_AC_BC ha hx hy hay hxy⟩⟩))
  have hpair_mem : ∀ {x y : V}, Lv.Adj x y → (x, y) ∈ S ∨ (y, x) ∈ S := by
    intro x y hxy
    have hxM := hadj_mem hxy; have hyM := hadj_mem hxy.symm
    simp only [mem_union] at hxM hyM
    rcases hxM with (hxA' | hxB) | hxC <;> rcases hyM with (hyA' | hyB) | hyC
    · exact absurd hxy (hno_A' hxA' hyA')
    · exact Or.inl (hmem_AB hxA' hyB hxy)
    · exact Or.inl (hmem_AC hxA' hyC hxy)
    · exact Or.inr (hmem_AB hyA' hxB hxy.symm)
    · exact absurd hxy (hno_B hxB hyB)
    · exact Or.inl (hmem_BC hxB hyC hxy)
    · exact Or.inr (hmem_AC hyA' hxC hxy.symm)
    · exact Or.inr (hmem_BC hyB hxC hxy.symm)
    · exact absurd hxy (hno_C hxC hyC)
  have hedge_sub : Lv.edgeFinset ⊆ S.image fun p ↦ s(p.1, p.2) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rcases hpair_mem (SimpleGraph.mem_edgeFinset.mp he) with h1 | h2
    · exact mem_image.mpr ⟨(x, y), h1, rfl⟩
    · exact mem_image.mpr ⟨(y, x), h2, Sym2.eq_swap⟩
  have hb₁_le : #B₁ ≤ #B := card_le_card (filter_subset _ _)
  have hc₁_le : #C₁ ≤ #C := card_le_card (filter_subset _ _)
  have hbound_nat : #B * #C ≤ (#B - #B₁) * (#C - #C₁) + #A'_B * #B₁ + #A'_C * #C₁ := by
    calc #B * #C = #Lv.edgeFinset := hcard_Lv.symm
      _ ≤ #(S.image fun p ↦ s(p.1, p.2)) := card_le_card hedge_sub
      _ ≤ #S := card_image_le
      _ ≤ #(((B \ B₁) ×ˢ (C \ C₁)) ∪ (A'_B ×ˢ B₁)) + #(A'_C ×ˢ C₁) := card_union_le _ _
      _ ≤ #((B \ B₁) ×ˢ (C \ C₁)) + #(A'_B ×ˢ B₁) + #(A'_C ×ˢ C₁) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ = (#B - #B₁) * (#C - #C₁) + #A'_B * #B₁ + #A'_C * #C₁ := by
          rw [card_product, card_product, card_product,
            card_sdiff_of_subset (filter_subset _ _), card_sdiff_of_subset (filter_subset _ _)]
  have hA'_split : #A'_B + #A'_C = #A' := by
    dsimp [A'_C]
    rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
  have hBC_empty : B₁ = ∅ ∧ C₁ = ∅ := by
    obtain ⟨hb₁_0, hc₁_0⟩ := bilinear_eq_zero_of_le hB_pos hC_pos hb₁_le hc₁_le
      (by omega) (by omega) hbound_nat
    exact ⟨card_eq_zero.mp hb₁_0, card_eq_zero.mp hc₁_0⟩
  have hsub_edges : H.edges ⊆ (zykovSwap H u v).edges := by
    intro e heH
    by_cases hve : v ∈ e
    · have hue : u ∉ e := fun hu_in ↦ hnadj ⟨huv, e, heH, fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption⟩
      obtain ⟨x, y, hxy, her_eq⟩ :=
        card_eq_two.mp (by rw [card_erase_of_mem hve, H.edge_card e heH])
      have he_vxy : ({v, x, y} : Finset V) ∈ H.edges := by
        have heq : ({v, x, y} : Finset V) = e := by rw [← insert_erase hve, her_eq]
        rwa [heq]
      have huxy : ({u, x, y} : Finset V) ∈ H.edges := by
        rcases hpair_mem (linkGraph_adj.mpr ⟨hxy, he_vxy⟩) with h1 | h2
        · simp only [S, hBC_empty.1, hBC_empty.2, sdiff_empty, product_empty,
            union_empty, mem_product] at h1
          exact hcross_H u huA huv x h1.1 y h1.2
        · simp only [S, hBC_empty.1, hBC_empty.2, sdiff_empty, product_empty,
            union_empty, mem_product] at h2
          exact triple_perm132 u y x ▸ hcross_H u huA huv y h2.1 x h2.2
      exact mem_zykovSwap_iff.mpr (Or.inr ⟨hve, hue, her_eq ▸ huxy⟩)
    · exact mem_zykovSwap_iff.mpr (Or.inl ⟨heH, hve⟩)
  have hedges_eq : H.edges = (zykovSwap H u v).edges :=
    eq_of_subset_of_card_le hsub_edges hEq_step.ge
  ext e; rw [hedges_eq]

private lemma isCompleteTripartite3_of_zykovSwap_eq {H : UniformHypergraph 3 V}
    (hcan : H.IsCancellative) {u v : V} (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v)
    (hEq_step : #H.edges = #(zykovSwap H u v).edges)
    (hEq_bal : #(zykovSwap H u v).edges = balancedTripartiteCount (Fintype.card V))
    (hcomp_step : (zykovSwap H u v).IsCompleteTripartite3) :
    H.IsCompleteTripartite3 := by
  by_cases hH_empty : H.edges = ∅
  · refine isCompleteTripartite3_iff.mpr ⟨univ, ∅, ∅,
      isTripartition_iff.mpr ⟨disjoint_bot_right, disjoint_bot_right, disjoint_bot_left, by simp⟩,
      ?_⟩
    ext e; simp [hH_empty, isCrossTriple_iff]
  · rcases isCompleteTripartite3_iff.mp hcomp_step with ⟨U₁, U₂, U₃, hpart, hcross⟩
    rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, hunion⟩
    have hpos_prod : 0 < #U₁ * #U₂ * #U₃ := by
      rw [← card_crossTriples_eq_mul_mul hpart, ← hcross, ← hEq_step]
      exact card_pos.mpr (ne_empty_iff_nonempty.mp hH_empty)
    obtain ⟨v₁, hv₁⟩ : U₁.Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos_prod)
    obtain ⟨v₂, hv₂⟩ : U₂.Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos_prod)
    obtain ⟨v₃, hv₃⟩ : U₃.Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos_prod)
    have hnot_adj' : ¬ (zykovSwap H u v).shadowGraph.Adj u v := fun ⟨_, e, he, hsub⟩ ↦ by
      rcases mem_zykovSwap_iff.mp he with ⟨_, hnv⟩ | ⟨_, hnu, _⟩
      exacts [hnv (hsub (by simp)), hnu (hsub (by simp))]
    have hcross_uv : ∀ a ∈ U₁, ∀ b ∈ U₂, ∀ c ∈ U₃,
        u ∈ ({a, b, c} : Finset V) → v ∈ ({a, b, c} : Finset V) → False := by
      intro a ha b hb c hc hu_in hv_in
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp d12 ha (h ▸ hb)
      have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp d13 ha (h ▸ hc)
      have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp d23 hb (h ▸ hc)
      have hmem : ({a, b, c} : Finset V) ∈ (zykovSwap H u v).edges := by
        rw [hcross]
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          (isCrossTriple_iff_exists_mem hpart).mpr ⟨a, ha, b, hb, c, hc, rfl⟩⟩
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      refine hnot_adj' ⟨huv, {a, b, c}, hmem, fun w hw ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hsame_part : (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂) ∨ (u ∈ U₃ ∧ v ∈ U₃) := by
      have huU : u ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ u
      have hvU : v ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ v
      simp only [mem_union] at huU hvU
      rcases huU with (hu1 | hu2) | hu3 <;> rcases hvU with (hv1 | hv2) | hv3
      · exact Or.inl ⟨hu1, hv1⟩
      · exact False.elim (hcross_uv u hu1 v hv2 v₃ hv₃ (by simp) (by simp))
      · exact False.elim (hcross_uv u hu1 v₂ hv₂ v hv3 (by simp) (by simp))
      · exact False.elim (hcross_uv v hv1 u hu2 v₃ hv₃ (by simp) (by simp))
      · exact Or.inr (Or.inl ⟨hu2, hv2⟩)
      · exact False.elim (hcross_uv v₁ hv₁ u hu2 v hv3 (by simp) (by simp))
      · exact False.elim (hcross_uv v hv1 v₂ hv₂ u hu3 (by simp) (by simp))
      · exact False.elim (hcross_uv v₁ hv₁ v hv2 u hu3 (by simp) (by simp))
      · exact Or.inr (Or.inr ⟨hu3, hv3⟩)
    have hH_eq : H = zykovSwap H u v := by
      rcases hsame_part with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
      · exact eq_zykovSwap_of_same_part hcan huv hnadj hEq_step hEq_bal hpart hcross
          ⟨v₂, hv₂⟩ ⟨v₃, hv₃⟩ hu1 hv1
      · exact eq_zykovSwap_of_same_part hcan huv hnadj hEq_step hEq_bal
          (isTripartition_iff.mpr ⟨d12.symm, d23, d13, by rw [union_comm U₂ U₁, hunion]⟩)
          (by rw [hcross]; refine filter_congr fun e _ ↦ ?_; simp only [isCrossTriple_iff]; tauto)
          ⟨v₁, hv₁⟩ ⟨v₃, hv₃⟩ hu2 hv2
      · exact eq_zykovSwap_of_same_part hcan huv hnadj hEq_step hEq_bal
          (isTripartition_iff.mpr ⟨d13.symm, d23.symm, d12, by
            ext w; rw [← hunion]; simp only [mem_union]; tauto⟩)
          (by rw [hcross]; refine filter_congr fun e _ ↦ ?_; simp only [isCrossTriple_iff]; tauto)
          ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hu3 hv3
    rwa [hH_eq]

private lemma zykov_induction_aux : ∀ m : ℕ, ∀ H : UniformHypergraph 3 V,
    zykovPot H = m → H.IsCancellative →
    ∃ H' : UniformHypergraph 3 V, H'.IsCancellative ∧ #H.edges ≤ #H'.edges ∧
      (∀ u v : V, u ≠ v → ¬ H'.shadowGraph.Adj u v → H'.linkGraph u = H'.linkGraph v) ∧
      (#H.edges = #H'.edges → #H'.edges = balancedTripartiteCount (Fintype.card V) →
        H'.IsCompleteTripartite3 → H.IsCompleteTripartite3) := by
  intro m; induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro H hm hcan
  by_cases hsat : ∀ u v : V, u ≠ v → ¬ H.shadowGraph.Adj u v → H.linkGraph u = H.linkGraph v
  · exact ⟨H, hcan, le_rfl, hsat, fun _ _ hcomp ↦ hcomp⟩
  · obtain ⟨u, v, huv, hnadj, hcan', hle, hpot⟩ := exists_zykov_step hcan hsat
    obtain ⟨H', hcanH', hle', hsat', hback'⟩ :=
      ih (zykovPot (zykovSwap H u v)) (hm ▸ hpot) (zykovSwap H u v) rfl hcan'
    refine ⟨H', hcanH', hle.trans hle', hsat', fun hEq hEq_bal hcomp' ↦ ?_⟩
    have hEq1 : #H.edges = #(zykovSwap H u v).edges := by omega
    have hEq2 : #(zykovSwap H u v).edges = #H'.edges := by omega
    exact isCompleteTripartite3_of_zykovSwap_eq hcan huv hnadj hEq1 (hEq2.trans hEq_bal)
      (hback' hEq2 hEq_bal hcomp')

/-- **Zykov Reduction for Cancellative 3-Graphs**: every cancellative $3$-uniform hypergraph $H$ on
a finite vertex set $V$ admits a cancellative $3$-uniform hypergraph $H'$ on $V$ with
$|E(H)| \le |E(H')|$ in which any two non-adjacent vertices have identical link graphs; moreover,
if $|E(H)| = |E(H')| = t_3(|V|)$ and $H'$ is complete tripartite, then $H$ itself is complete
tripartite. -/
theorem IsCancellative.exists_saturated_isCompleteTripartite3_of_card_edges_eq
    {H : UniformHypergraph 3 V} (hcan : H.IsCancellative) :
    ∃ H' : UniformHypergraph 3 V, H'.IsCancellative ∧ #H.edges ≤ #H'.edges ∧
      (∀ u v : V, u ≠ v → ¬ H'.shadowGraph.Adj u v → H'.linkGraph u = H'.linkGraph v) ∧
      (#H.edges = #H'.edges → #H'.edges = balancedTripartiteCount (Fintype.card V) →
        H'.IsCompleteTripartite3 → H.IsCompleteTripartite3) :=
  zykov_induction_aux (zykovPot H) H rfl hcan

end CancellativeZykov

end TauCeti.UniformHypergraph
