module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.MobiusLadder

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Classification of Small Cubic Triangle-Free Graphs and the Petersen Moore Graph

This module establishes the isomorphism classifications of finite $3$-regular triangle-free simple
graphs (`IsRegularOfDegree 3` and `CliqueFree 3`) of orders $6$ and $8$, together with the degree-3
diameter-2 Moore bound (`≤ 10` vertices) and the uniqueness of the Petersen graph at equality.

## Main declarations

- `SimpleGraph.nonempty_iso_completeEquipartiteGraph_two_three_of_cubic_cliqueFree`
- `SimpleGraph.nonempty_iso_hypercubeGraph_three_or_mobiusLadderGraph_four_of_cubic_cliqueFree`,
  `SimpleGraph.nonempty_iso_hypercubeGraph_three_of_cubic_cliqueFree_diam_three`,
  `SimpleGraph.nonempty_iso_mobiusLadderGraph_four_of_cubic_cliqueFree_diam_two`
- `SimpleGraph.connected_petersenGraph`, `SimpleGraph.cliqueFree_three_petersenGraph`,
  `SimpleGraph.isSRGWith_petersenGraph`, `SimpleGraph.diam_petersenGraph`
- `SimpleGraph.card_le_ten_of_cubic_diam_le_two`, `SimpleGraph.card_le_ten_of_cubic_diam_two`,
  `SimpleGraph.isSRGWith_of_cubic_cliqueFree_diam_two`,
  `SimpleGraph.nonempty_iso_petersenGraph_of_cubic_cliqueFree_diam_two`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

private noncomputable def isoOfBijectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hregH : H.IsRegularOfDegree k) (hregG : G.IsRegularOfDegree k)
    (f : α → β) (hf : Function.Bijective f) (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) :
    H ≃g G := by
  classical
  let e : α ≃ β := Equiv.ofBijective f hf
  have hnbhd : ∀ x : α, (H.neighborFinset x).map e.toEmbedding = G.neighborFinset (e x) :=
    fun x ↦ Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hadj x y ((H.mem_neighborFinset _ _).mp hy)))
      (by rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
            hregH x, hregG (e x)])
  refine RelIso.mk e fun {x y} ↦ ⟨fun h ↦ ?_, fun h ↦ hadj x y h⟩
  obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp (hnbhd x ▸ (G.mem_neighborFinset _ _).mpr h)
  exact e.injective hze ▸ (H.mem_neighborFinset _ _).mp hz

private noncomputable def isoOfInjectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hregH : H.IsRegularOfDegree k)
    (hregG : G.IsRegularOfDegree k) (f : α → β) (hf : Function.Injective f)
    (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) : H ≃g G :=
  isoOfBijectiveOfRegular hregH hregG f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, hcard⟩) hadj

private noncomputable def isoOfSurjectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hregH : H.IsRegularOfDegree k)
    (hregG : G.IsRegularOfDegree k) (f : α → β) (hf : Function.Surjective f)
    (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) : H ≃g G :=
  isoOfBijectiveOfRegular hregH hregG f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hf, hcard⟩) hadj

private lemma iso_ediam_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.ediam ≤ H.ediam :=
  ediam_le_of_edist_le fun u v ↦ (φ.edist_eq u v).symm.trans_le edist_le_ediam

private lemma iso_diam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.diam = H.diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm (iso_ediam_le φ) (iso_ediam_le φ.symm)]

private lemma exists_mem_of_card_eq_one {α : Type*} {s : Finset α} (h : #s = 1) :
    ∃ x ∈ s, ∀ y ∈ s, y = x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  exact ⟨x, hx ▸ Finset.mem_singleton_self x, fun y hy ↦ Finset.mem_singleton.mp (hx ▸ hy)⟩

private lemma not_adj_of_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htri : G.CliqueFree 3) {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) : ¬ G.Adj x y := by
  classical exact fun hxy ↦ htri {u, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

private lemma card_neighborFinset_inter_compl_insert_of_cubic_cliqueFree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (htri : G.CliqueFree 3) (v₀ : V) {a : V} (ha : a ∈ G.neighborFinset v₀) :
    #(G.neighborFinset a ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) = 2 := by
  have hv₀ : v₀ ∉ G.neighborFinset a ∩ (insert v₀ (G.neighborFinset v₀))ᶜ := fun h ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h).2) (Finset.mem_insert_self v₀ _)
  have heq : G.neighborFinset a =
      insert v₀ (G.neighborFinset a ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_compl, G.mem_neighborFinset]
    refine ⟨fun haz ↦ ?_, fun h ↦ h.elim
      (fun hzv ↦ hzv ▸ ((G.mem_neighborFinset v₀ a).mp ha).symm) And.left⟩
    by_cases hzv : z = v₀
    · exact Or.inl hzv
    · exact Or.inr ⟨haz, fun h ↦ h.elim hzv fun hzA ↦
        not_adj_of_adj_of_cliqueFree_three htri ((G.mem_neighborFinset v₀ a).mp ha) hzA haz⟩
  have h3 : #(G.neighborFinset a) = 3 := by rw [card_neighborFinset_eq_degree, hreg a]
  rw [heq, Finset.card_insert_of_notMem hv₀] at h3; omega

private lemma card_inter_add_card_inter_of_mem_compl_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (v₀ : V)
    {b : V} (hb : b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ) :
    #(G.neighborFinset b ∩ G.neighborFinset v₀) +
      #(G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) = 3 := by
  have hb_not : b ∉ insert v₀ (G.neighborFinset v₀) := Finset.mem_compl.mp hb
  have hunion : G.neighborFinset b = (G.neighborFinset b ∩ G.neighborFinset v₀) ∪
      (G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_insert]
    refine ⟨fun hbz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hzA : z ∈ G.neighborFinset v₀
    · exact Or.inl ⟨hbz, hzA⟩
    · exact Or.inr ⟨hbz, fun h ↦ h.elim (fun hzv ↦ hb_not (Finset.mem_insert_of_mem
        ((G.mem_neighborFinset v₀ b).mpr (hzv ▸ (G.mem_neighborFinset b z).mp hbz).symm))) hzA⟩
  have hdisj : Disjoint (G.neighborFinset b ∩ G.neighborFinset v₀)
      (G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp hz2).2)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hz1).2)
  have h3 : #(G.neighborFinset b) = 3 := by rw [card_neighborFinset_eq_degree, hreg b]
  rw [hunion, Finset.card_union_of_disjoint hdisj] at h3; exact h3

private lemma sum_compl_inter_neighborFinset_eq_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (htri : G.CliqueFree 3) (v₀ : V) :
    ∑ b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ, #(G.neighborFinset b ∩ G.neighborFinset v₀) = 6 := by
  have hcomm : ∀ S T : Finset V,
      ∑ x ∈ S, #(G.neighborFinset x ∩ T) = ∑ y ∈ T, #(G.neighborFinset y ∩ S) := fun S T ↦ by
    have hl : ∀ x, #(G.neighborFinset x ∩ T) = ∑ y ∈ T, if G.Adj x y then 1 else 0 := fun x ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
    have hr : ∀ y, #(G.neighborFinset y ∩ S) = ∑ x ∈ S, if G.Adj x y then 1 else 0 := fun y ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [adj_comm, and_comm]
    simp_rw [hl, hr]; exact Finset.sum_comm
  have hA : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  rw [hcomm, Finset.sum_congr rfl fun a ha ↦
    card_neighborFinset_inter_compl_insert_of_cubic_cliqueFree hreg htri v₀ ha,
    Finset.sum_const, hA, smul_eq_mul]

private lemma sum_compl_inter_compl_eq_six_of_card_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (v₀ : V) :
    ∑ b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ,
      #(G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) = 6 := by
  have hcardA : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  have hcardB : #((insert v₀ (G.neighborFinset v₀))ᶜ) = 4 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      hcard, hcardA]
  have htot : ∑ b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ, (#(G.neighborFinset b ∩ G.neighborFinset v₀)
      + #(G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ)) = 12 := by
    rw [Finset.sum_congr rfl fun b hb ↦ card_inter_add_card_inter_of_mem_compl_insert hreg v₀ hb,
      Finset.sum_const, hcardB, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_compl_inter_neighborFinset_eq_six hreg htri v₀] at htot; omega

/-! ### 1. Order $6$: Complete Bipartite Graph $K_{3,3}$ -/

/-- Every $6$-vertex $3$-regular triangle-free simple graph is isomorphic to $K_{3,3}$
(`SimpleGraph.completeEquipartiteGraph 2 3`). -/
theorem nonempty_iso_completeEquipartiteGraph_two_three_of_cubic_cliqueFree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) :
    Nonempty (G ≃g completeEquipartiteGraph 2 3) := by
  classical
  obtain ⟨u₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcardA0 : #(G.neighborFinset u₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg u₀]
  set A := G.neighborFinset u₀
  have hcardAc : #Aᶜ = 3 := by rw [Finset.card_compl, hcard, hcardA0]
  have hnbhdA : ∀ a ∈ A, G.neighborFinset a = Aᶜ := fun a ha ↦
    Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_compl.mpr fun hzA ↦
      not_adj_of_adj_of_cliqueFree_three htri ((G.mem_neighborFinset u₀ a).mp ha)
        ((G.mem_neighborFinset u₀ z).mp hzA) ((G.mem_neighborFinset a z).mp hz))
      (by rw [hcardAc, card_neighborFinset_eq_degree, hreg a])
  let e₀ : Fin 3 ≃ {x : V // x ∈ Aᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardAc])).symm
  let e₁ : Fin 3 ≃ {x : V // x ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardA0])).symm
  let f : Fin 2 × Fin 3 → V := fun p ↦ if p.1 = 0 then (e₀ p.2).val else (e₁ p.2).val
  have hf_inj : Function.Injective f := by
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq; fin_cases r₁ <;> fin_cases r₂
    exacts [Prod.ext rfl (e₀.injective (Subtype.ext (by simpa [f] using heq))),
      False.elim ((Finset.mem_compl.mp (e₀ i₁).property) ((by simpa [f] using heq) ▸
          (e₁ i₂).property)),
      False.elim ((Finset.mem_compl.mp (e₀ i₂).property) ((by simpa [f] using heq.symm) ▸
          (e₁ i₁).property)),
      Prod.ext rfl (e₁.injective (Subtype.ext (by simpa [f] using heq)))]
  have hregK : (completeEquipartiteGraph 2 3).IsRegularOfDegree 3 := fun v ↦ by
    simpa using degree_completeEquipartiteGraph (r := 2) (t := 3) v
  refine ⟨(isoOfInjectiveOfRegular (by simp [hcard]) hregK hreg f hf_inj ?_).symm⟩
  rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hadj; rw [completeEquipartiteGraph_adj] at hadj
  fin_cases r₁ <;> fin_cases r₂
  · exact False.elim (hadj rfl)
  · have hm : (e₀ i₁).val ∈ G.neighborFinset (e₁ i₂).val := by
      rw [hnbhdA _ (e₁ i₂).property]; exact (e₀ i₁).property
    simpa [f] using ((G.mem_neighborFinset _ _).mp hm).symm
  · have hm : (e₀ i₂).val ∈ G.neighborFinset (e₁ i₁).val := by
      rw [hnbhdA _ (e₁ i₁).property]; exact (e₀ i₂).property
    simpa [f] using (G.mem_neighborFinset _ _).mp hm
  · exact False.elim (hadj rfl)

/-! ### 2. Order $8$: Hypercube $Q_3$ vs. Eight-Vertex Möbius Ladder $M_8$ -/

private lemma isRegularOfDegree_hypercubeGraph_three :
    (hypercubeGraph 3).IsRegularOfDegree 3 := by intro x; revert x; decide

private lemma exists_iso_hypercube_of_deg_three_in_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (v₀ b₀ : V)
    (hb₀_in : b₀ ∈ (insert v₀ (G.neighborFinset v₀))ᶜ)
    (hdB₀_in : #(G.neighborFinset b₀ ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) = 3) :
    Nonempty (G ≃g hypercubeGraph 3) := by
  have hcardA0 : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  have hsumB0 := sum_compl_inter_compl_eq_six_of_card_eight hcard hreg htri v₀
  have hdegAB := fun b hb ↦ card_inter_add_card_inter_of_mem_compl_insert hreg v₀ (b := b) hb
  have haAB := fun a ha ↦ card_neighborFinset_inter_compl_insert_of_cubic_cliqueFree hreg htri v₀
    (a := a) ha
  set A := G.neighborFinset v₀; set B := (insert v₀ A)ᶜ; set B' := B.erase b₀
  have hcardB : #B = 4 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      hcard, hcardA0]
  have hcardB' : #B' = 3 := by rw [Finset.card_erase_of_mem hb₀_in, hcardB]
  have hnbhd_b₀ : G.neighborFinset b₀ = B' :=
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [card_neighborFinset_eq_degree, hreg b₀, hdB₀_in])).symm.trans
      (Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ G.notMem_neighborFinset_self b₀ (h ▸ (Finset.mem_inter.mp hz).1),
         (Finset.mem_inter.mp hz).2⟩) (by rw [hcardB', hdB₀_in]))
  have hdA_two : ∀ b ∈ B', #(G.neighborFinset b ∩ A) = 2 := by
    have hsumB' : ∑ b ∈ B', #(G.neighborFinset b ∩ B) = 3 := by
      have her := Finset.add_sum_erase B (fun b ↦ #(G.neighborFinset b ∩ B)) hb₀_in
      rw [show B.erase b₀ = B' from rfl] at her; omega
    have hge : ∀ b ∈ B', 1 ≤ #(G.neighborFinset b ∩ B) := fun b hb ↦ Finset.card_pos.mpr
      ⟨b₀, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (hnbhd_b₀ ▸ hb)).symm, hb₀_in⟩⟩
    intro b hb; have := hdegAB b (Finset.mem_of_mem_erase hb)
    have : #(G.neighborFinset b ∩ B) = 1 := by
      by_contra hne; have hgt := Finset.sum_lt_sum hge ⟨b, hb, by have := hge b hb; omega⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcardB', hsumB'] at hgt; omega
    omega
  have ha_B' : ∀ a ∈ A, #(G.neighborFinset a ∩ B') = 2 := fun a ha ↦ by
    have hnot : b₀ ∉ G.neighborFinset a := fun hab₀ ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase
      (hnbhd_b₀ ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hab₀).symm)))
      (Finset.mem_insert_of_mem ha)
    have heq : G.neighborFinset a ∩ B' = G.neighborFinset a ∩ B := by
      ext z; simp only [B', Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hzb₀ ↦ hnot (hzb₀ ▸ h1), h2⟩⟩
    exact heq.symm ▸ haAB a ha
  let a : Fin 3 ≃ {x : V // x ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardA0])).symm
  have hex_b : ∀ i : Fin 3, ∃ b ∈ B', ¬ G.Adj (a i).val b := fun i ↦ by
    obtain ⟨b, hb, -⟩ := exists_mem_of_card_eq_one
      (by rw [Finset.card_sdiff, ha_B' (a i).val (a i).property, hcardB'] :
        #(B' \ G.neighborFinset (a i).val) = 1)
    exact ⟨b, (Finset.mem_sdiff.mp hb).1,
      fun h ↦ (Finset.mem_sdiff.mp hb).2 ((G.mem_neighborFinset _ _).mpr h)⟩
  choose b hb_mem hb_nadj using hex_b
  have hab_adj_iff : ∀ i j : Fin 3, G.Adj (a i).val (b j) ↔ i ≠ j := fun i j ↦ by
    refine ⟨fun h hij ↦ hb_nadj j (hij ▸ h), fun hij ↦ ?_⟩; by_contra hna
    obtain ⟨w, -, hw⟩ := exists_mem_of_card_eq_one (by
      rw [Finset.card_sdiff, hdA_two (b j) (hb_mem j), hcardA0] : #(A \ G.neighborFinset (b j)) = 1)
    exact hij (a.injective (Subtype.ext ((hw (a i).val (Finset.mem_sdiff.mpr
      ⟨(a i).property, fun h ↦ hna ((G.mem_neighborFinset _ _).mp h).symm⟩)).trans
      (hw (a j).val (Finset.mem_sdiff.mpr
        ⟨(a j).property, fun h ↦ hb_nadj j ((G.mem_neighborFinset _ _).mp h).symm⟩)).symm)))
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne; exact hb_nadj i (hij ▸ (hab_adj_iff i j).mpr hne)
  have hB'_eq : B' = Finset.univ.image b := (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hb_mem i)
    (by rw [hcardB', Finset.card_image_of_injective _ hb_inj, Finset.card_fin])).symm
  let f : (Fin 3 → Bool) → V := fun x ↦
    match x 0, x 1, x 2 with
    | false, false, false => v₀      | true,  false, false => (a 0).val
    | false, true,  false => (a 1).val | false, false, true  => (a 2).val
    | false, true,  true  => b 0     | true,  false, true  => b 1
    | true,  true,  false => b 2     | true,  true,  true  => b₀
  have hf_surj : Function.Surjective f := fun z ↦ by
    by_cases hzv₀ : z = v₀
    · exact ⟨fun _ ↦ false, hzv₀.symm⟩
    · by_cases hzA : z ∈ A
      · obtain ⟨i, hi⟩ := a.surjective ⟨z, hzA⟩; have hiz : (a i).val = z := congrArg Subtype.val hi
        fin_cases i; exacts [⟨![true, false, false], hiz⟩, ⟨![false, true, false], hiz⟩,
          ⟨![false, false, true], hiz⟩]
      · by_cases hzb₀ : z = b₀
        · exact ⟨fun _ ↦ true, hzb₀.symm⟩
        · have hzB' : z ∈ B' := Finset.mem_erase.mpr ⟨hzb₀,
            Finset.mem_compl.mpr fun h ↦ (Finset.mem_insert.mp h).elim hzv₀ hzA⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hB'_eq ▸ hzB')
          fin_cases i; exacts [⟨![false, true, true], rfl⟩, ⟨![true, false, true], rfl⟩,
            ⟨![true, true, false], rfl⟩]
  refine ⟨(isoOfSurjectiveOfRegular (by simp [hcard])
    isRegularOfDegree_hypercubeGraph_three hreg f hf_surj ?_).symm⟩
  have hv₀_a : ∀ i : Fin 3, G.Adj v₀ (a i).val :=
      fun i ↦ (G.mem_neighborFinset _ _).mp (a i).property
  have hb₀_b : ∀ i : Fin 3, G.Adj b₀ (b i) := fun i ↦
    (G.mem_neighborFinset _ _).mp (hnbhd_b₀.symm ▸ hb_mem i)
  have hdir : ∀ x y : Fin 3 → Bool, ∀ k : Fin 3, x k = false → y k = true →
      (∀ j, j ≠ k → x j = y j) → G.Adj (f x) (f y) := by
    intro x y ⟨k, hk⟩; interval_cases k <;> intro hxk hyk hrest
    · change x 0 = false at hxk; change y 0 = true at hyk
      have h1 := hrest 1 (by simp); have h2 := hrest 2 (by simp [Fin.ext_iff])
      dsimp only [f]; rw [hxk, hyk, ← h1, ← h2]; rcases x 1 <;> rcases x 2
      exacts [hv₀_a 0, (hab_adj_iff 2 1).mpr (by decide), (hab_adj_iff 1 2).mpr (by decide),
        (hb₀_b 0).symm]
    · change x 1 = false at hxk; change y 1 = true at hyk
      have h0 := hrest 0 (by simp); have h2 := hrest 2 (by simp [Fin.ext_iff])
      dsimp only [f]; rw [hxk, hyk, ← h0, ← h2]; rcases x 0 <;> rcases x 2
      exacts [hv₀_a 1, (hab_adj_iff 2 0).mpr (by decide), (hab_adj_iff 0 2).mpr (by decide),
        (hb₀_b 1).symm]
    · change x 2 = false at hxk; change y 2 = true at hyk
      have h0 := hrest 0 (by simp [Fin.ext_iff]); have h1 := hrest 1 (by simp [Fin.ext_iff])
      dsimp only [f]; rw [hxk, hyk, ← h0, ← h1]; rcases x 0 <;> rcases x 1
      exacts [hv₀_a 2, (hab_adj_iff 1 0).mpr (by decide), (hab_adj_iff 0 1).mpr (by decide),
        (hb₀_b 2).symm]
  intro x y hadj; obtain ⟨k, hxyk, hrest⟩ := hypercubeGraph_adj.mp hadj
  rcases hx : x k <;> rcases hy : y k
  exacts [False.elim (hxyk (hx.trans hy.symm)), hdir x y k hx hy hrest,
    (hdir y x k hy hx fun j hj ↦ (hrest j hj).symm).symm, False.elim (hxyk (hx.trans hy.symm))]

private lemma card_inter_compl_ne_zero_of_card_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (v₀ : V)
    {b : V} (hb_in : b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ) :
    #(G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) ≠ 0 := fun h0 ↦ by
  have hcardA0 : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  have hsumB0 := sum_compl_inter_compl_eq_six_of_card_eight hcard hreg htri v₀
  set B := (insert v₀ (G.neighborFinset v₀))ᶜ; set B' := B.erase b
  have hcardB' : #B' = 3 := by
    rw [Finset.card_erase_of_mem hb_in, Finset.card_compl,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀), hcard, hcardA0]
  have hnot_b : ∀ x ∈ B', b ∉ G.neighborFinset x := fun x hx hxb ↦ absurd (Finset.card_pos.mpr
    ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
      hxb).symm, Finset.mem_of_mem_erase hx⟩⟩) (by omega)
  have hsumB' : ∑ x ∈ B', #(G.neighborFinset x ∩ B') = 6 := by
    have heq_card : ∀ x ∈ B', #(G.neighborFinset x ∩ B') = #(G.neighborFinset x ∩ B) :=
      fun x hx ↦ congrArg Finset.card <| by
        ext z; simp only [B', Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hzb ↦ hnot_b x hx (hzb ▸ h1), h2⟩⟩
    rw [Finset.sum_congr rfl heq_card]
    have her := Finset.add_sum_erase B (fun x ↦ #(G.neighborFinset x ∩ B)) hb_in
    rw [show B.erase b = B' from rfl] at her; omega
  have hsub_er : ∀ x : V, G.neighborFinset x ∩ B' ⊆ B'.erase x := fun x z hz ↦
    Finset.mem_erase.mpr ⟨fun hzx ↦ G.notMem_neighborFinset_self x
      (by simpa [hzx] using (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
  have hle2 : ∀ x ∈ B', #(G.neighborFinset x ∩ B') ≤ 2 := fun x hx ↦
    (Finset.card_le_card (hsub_er x)).trans_eq (by rw [Finset.card_erase_of_mem hx, hcardB'])
  refine htri B' ⟨fun x hx y hy hxy ↦ ?_, hcardB'⟩
  have hx2 : #(G.neighborFinset x ∩ B') = 2 := by
    by_contra hxne; have hlt := Finset.sum_lt_sum hle2 ⟨x, hx, by have := hle2 x hx; omega⟩
    simp only [hsumB', Finset.sum_const, smul_eq_mul, hcardB'] at hlt; omega
  have heq := Finset.eq_of_subset_of_card_le (hsub_er x)
    (by rw [Finset.card_erase_of_mem hx, hcardB', hx2])
  exact (G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)).1

private lemma exists_iso_mobiusLadder_of_forall_deg_in_compl_le_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3)
    (v₀ : V) (hno3_in : ∀ b ∈ (insert v₀ (G.neighborFinset v₀))ᶜ,
      #(G.neighborFinset b ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) ≠ 3) :
    Nonempty (G ≃g mobiusLadderGraph 4) := by
  have hcardA0 : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  have hsumB0 := sum_compl_inter_compl_eq_six_of_card_eight hcard hreg htri v₀
  have hdegAB := fun b hb ↦ card_inter_add_card_inter_of_mem_compl_insert hreg v₀ (b := b) hb
  have haAB := fun a ha ↦ card_neighborFinset_inter_compl_insert_of_cubic_cliqueFree hreg htri v₀
    (a := a) ha
  have hne0 := fun b hb ↦ card_inter_compl_ne_zero_of_card_eight hcard hreg htri v₀ (b := b) hb
  set A := G.neighborFinset v₀; set B := (insert v₀ A)ᶜ
  have hno3 : ∀ b ∈ B, #(G.neighborFinset b ∩ B) ≠ 3 := hno3_in
  have hcardB : #B = 4 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      hcard, hcardA0]
  have hdB_mem : ∀ b ∈ B, #(G.neighborFinset b ∩ B) = 1 ∨ #(G.neighborFinset b ∩ B) = 2 :=
    fun b hb ↦ by have := hdegAB b hb; have := hno3 b hb; have := hne0 b hb; omega
  set B₁ := B.filter fun b ↦ #(G.neighborFinset b ∩ B) = 1
  set B₂ := B.filter fun b ↦ #(G.neighborFinset b ∩ B) = 2
  have hB_union : B₁ ∪ B₂ = B := by
    ext b; simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hb ↦ (hdB_mem b hb).elim (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩)⟩
  have hB_disj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
    have := (Finset.mem_filter.mp hb1).2; have := (Finset.mem_filter.mp hb2).2; omega
  have hcards_sum : #B₁ + #B₂ = 4 := by
    rw [← Finset.card_union_of_disjoint hB_disj, hB_union, hcardB]
  have hdeg_sum : #B₁ + 2 * #B₂ = 6 := by
    have h1 := (Finset.sum_congr rfl fun b (hb : b ∈ B₁) ↦ (Finset.mem_filter.mp hb).2).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have h2 := (Finset.sum_congr rfl fun b (hb : b ∈ B₂) ↦ (Finset.mem_filter.mp hb).2).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    have h3 : ∑ b ∈ B, #(G.neighborFinset b ∩ B) =
        ∑ b ∈ B₁, #(G.neighborFinset b ∩ B) + ∑ b ∈ B₂, #(G.neighborFinset b ∩ B) := by
      rw [← hB_union, Finset.sum_union hB_disj]
    omega
  have hcardB₁ : #B₁ = 2 := by omega
  obtain ⟨b₂, b₃, hb₂₃_ne, hB₂_eq⟩ := Finset.card_eq_two.mp (by omega : #B₂ = 2)
  have hb₂_B₂ : b₂ ∈ B₂ := hB₂_eq ▸ Finset.mem_insert_self b₂ {b₃}
  have hb₃_B₂ : b₃ ∈ B₂ := hB₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₃)
  have hb₂_B := (Finset.mem_filter.mp hb₂_B₂).1; have hb₃_B := (Finset.mem_filter.mp hb₃_B₂).1
  have hdB_b₂ := (Finset.mem_filter.mp hb₂_B₂).2; have hdB_b₃ := (Finset.mem_filter.mp hb₃_B₂).2
  have hmem_B₁ : ∀ z ∈ B, z ≠ b₂ → z ≠ b₃ → z ∈ B₁ := fun z hz h2 h3 ↦ by
    rcases Finset.mem_union.mp (hB_union.symm ▸ hz) with h | h
    · exact h
    · rw [hB₂_eq] at h; rcases Finset.mem_insert.mp h with rfl | h'
      exacts [absurd rfl h2, absurd (Finset.mem_singleton.mp h') h3]
  have hnadj_both : ∀ u ∈ B₁, ¬ (G.Adj u b₂ ∧ G.Adj u b₃) := fun u hu ⟨hu2, hu3⟩ ↦ by
    have hsub : ({b₂, b₃} : Finset V) ⊆ G.neighborFinset u ∩ B := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu2, hb₂_B⟩
      · exact Finset.mem_singleton.mp hz' ▸
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu3, hb₃_B⟩
    have := (Finset.card_pair hb₂₃_ne) ▸ Finset.card_le_card hsub
    have := (Finset.mem_filter.mp hu).2; omega
  have hadj_b₂₃ : G.Adj b₂ b₃ := by
    by_contra hna
    have heq₂ : G.neighborFinset b₂ ∩ B = B₁ := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ hmem_B₁ z (Finset.mem_inter.mp hz).2
        (fun h ↦ G.notMem_neighborFinset_self b₂ (h ▸ (Finset.mem_inter.mp hz).1))
        (fun h ↦ hna (h ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz).1)))
      (by rw [hcardB₁, hdB_b₂])
    have heq₃ : G.neighborFinset b₃ ∩ B = B₁ := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ hmem_B₁ z (Finset.mem_inter.mp hz).2
        (fun h ↦ hna (h ▸ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz).1).symm))
        (fun h ↦ G.notMem_neighborFinset_self b₃ (h ▸ (Finset.mem_inter.mp hz).1)))
      (by rw [hcardB₁, hdB_b₃])
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #B₁)
    exact hnadj_both u hu
      ⟨((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (heq₂ ▸ hu)).1).symm,
       ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (heq₃ ▸ hu)).1).symm⟩
  obtain ⟨p₁, hp₁_er, -⟩ := exists_mem_of_card_eq_one (by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj_b₂₃, hb₃_B⟩), hdB_b₂] :
    #((G.neighborFinset b₂ ∩ B).erase b₃) = 1)
  have hadj_b₂_p₁ := (G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp (Finset.mem_of_mem_erase hp₁_er)).1
  have hp₁_B₁ := hmem_B₁ p₁ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hp₁_er)).2
    hadj_b₂_p₁.ne.symm (Finset.mem_erase.mp hp₁_er).1
  obtain ⟨p₄, hp₄_er, hp₄_uniq⟩ := exists_mem_of_card_eq_one (by
    rw [Finset.card_erase_of_mem hp₁_B₁, hcardB₁] : #(B₁.erase p₁) = 1)
  have hp₄_ne_p₁ := (Finset.mem_erase.mp hp₄_er).1; have hp₄_B₁ := Finset.mem_of_mem_erase hp₄_er
  obtain ⟨q, hq_er, -⟩ := exists_mem_of_card_eq_one (by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj_b₂₃.symm, hb₂_B⟩), hdB_b₃] :
    #((G.neighborFinset b₃ ∩ B).erase b₂) = 1)
  have hadj_b₃_p₄ : G.Adj b₃ p₄ := by
    have hq_adj := (G.mem_neighborFinset _ _).mp
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase hq_er)).1
    have hq_B₁ := hmem_B₁ q (Finset.mem_inter.mp (Finset.mem_of_mem_erase hq_er)).2
      (Finset.mem_erase.mp hq_er).1 hq_adj.ne.symm
    exact hp₄_uniq q (Finset.mem_erase.mpr
      ⟨fun hqp ↦ hnadj_both p₁ hp₁_B₁ ⟨hadj_b₂_p₁.symm, hqp ▸ hq_adj.symm⟩, hq_B₁⟩) ▸ hq_adj
  have hB₁_pair : B₁ = {p₁, p₄} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      exacts [hp₁_B₁, Finset.mem_singleton.mp hz ▸ hp₄_B₁])
    (by rw [hcardB₁, Finset.card_pair hp₄_ne_p₁.symm])).symm
  obtain ⟨a₁, ha₁_mem, ha₁_uniq⟩ := exists_mem_of_card_eq_one
    (by have := hdegAB b₂ hb₂_B; omega : #(G.neighborFinset b₂ ∩ A) = 1)
  obtain ⟨a₂, ha₂_mem, ha₂_uniq⟩ := exists_mem_of_card_eq_one
    (by have := hdegAB b₃ hb₃_B; omega : #(G.neighborFinset b₃ ∩ A) = 1)
  have hadj_b₂_a₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₁_mem).1
  have hadj_b₃_a₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha₂_mem).1
  have ha₁_A := (Finset.mem_inter.mp ha₁_mem).2; have ha₂_A := (Finset.mem_inter.mp ha₂_mem).2
  have ha₁₂_ne : a₁ ≠ a₂ := fun h ↦
    not_adj_of_adj_of_cliqueFree_three htri hadj_b₂_a₁.symm (h ▸ hadj_b₃_a₂.symm) hadj_b₂₃
  obtain ⟨a₃, ha₃_er, -⟩ := exists_mem_of_card_eq_one (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁₂_ne.symm, ha₂_A⟩),
      Finset.card_erase_of_mem ha₁_A, hcardA0] : #((A.erase a₁).erase a₂) = 1)
  have ha₃_ne_a₂ := (Finset.mem_erase.mp ha₃_er).1
  have ha₃_ne_a₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₃_er)).1
  have ha₃_A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃_er)
  have hA_eq : A = {a₁, a₂, a₃} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha₁_A
      · rcases Finset.mem_insert.mp hz with rfl | hz
        exacts [ha₂_A, Finset.mem_singleton.mp hz ▸ ha₃_A])
    (by rw [hcardA0, Finset.card_insert_of_notMem (by simp [ha₁₂_ne, ha₃_ne_a₁.symm]),
          Finset.card_pair ha₃_ne_a₂.symm])).symm
  have ha₃_B₁ : G.neighborFinset a₃ ∩ B = {p₁, p₄} := hB₁_pair ▸ Finset.eq_of_subset_of_card_le
    (fun z hz ↦ hmem_B₁ z (Finset.mem_inter.mp hz).2
      (fun h ↦ ha₃_ne_a₁ (ha₁_uniq a₃ (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (h ▸ ((G.mem_neighborFinset _ _).mp
          (Finset.mem_inter.mp hz).1).symm), ha₃_A⟩)))
      (fun h ↦ ha₃_ne_a₂ (ha₂_uniq a₃ (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (h ▸ ((G.mem_neighborFinset _ _).mp
          (Finset.mem_inter.mp hz).1).symm), ha₃_A⟩))))
    (by rw [hcardB₁, haAB a₃ ha₃_A])
  have hadj_a₃_p₁ := (G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp (ha₃_B₁ ▸ Finset.mem_insert_self p₁ {p₄})).1
  have hadj_a₃_p₄ := (G.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp (ha₃_B₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₄))).1
  have hadj_p_other : ∀ p ∈ B₁, ∀ x y : V, A = {x, y, a₃} → y ≠ a₃ → ¬ G.Adj p x → G.Adj p y :=
    fun p hpB₁ x y hAxy hya₃ hnpx ↦ by
      have hdAp : #(G.neighborFinset p ∩ A) = 2 := by
        have := hdegAB p (Finset.mem_filter.mp hpB₁).1
        have := (Finset.mem_filter.mp hpB₁).2; omega
      have hsub : G.neighborFinset p ∩ A ⊆ {y, a₃} := fun z hz ↦ by
        have hzA := (Finset.mem_inter.mp hz).2; rw [hAxy] at hzA
        rcases Finset.mem_insert.mp hzA with hzx | hz'
        exacts [absurd (hzx ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz).1) hnpx, hz']
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hya₃, hdAp])
      exact (G.mem_neighborFinset _ _).mp
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self y {a₃})).1
  have hadj_p₁_a₂ := hadj_p_other p₁ hp₁_B₁ a₁ a₂ hA_eq ha₃_ne_a₂.symm
    (not_adj_of_adj_of_cliqueFree_three htri hadj_b₂_p₁ hadj_b₂_a₁)
  have hadj_p₄_a₁ := hadj_p_other p₄ hp₄_B₁ a₂ a₁ (by rw [hA_eq]; ext z; simp [or_left_comm])
    ha₃_ne_a₁.symm (not_adj_of_adj_of_cliqueFree_three htri hadj_b₃_p₄ hadj_b₃_a₂)
  let f : ZMod (2 * 4) → V := fun i ↦
    match i.val with
    | 0 => v₀ | 1 => a₁ | 2 => b₂ | 3 => p₁ | 4 => a₃ | 5 => p₄ | 6 => b₃ | _ => a₂
  have hf_surj : Function.Surjective f := fun z ↦ by
    by_cases hzv₀ : z = v₀
    · exact ⟨0, hzv₀.symm⟩
    · by_cases hzA : z ∈ A
      · rw [hA_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
        rcases hzA with rfl | rfl | rfl; exacts [⟨1, rfl⟩, ⟨7, rfl⟩, ⟨4, rfl⟩]
      · have hzB : z ∈ B₁ ∪ B₂ := hB_union.symm ▸
          Finset.mem_compl.mpr fun h ↦ (Finset.mem_insert.mp h).elim hzv₀ hzA
        rw [hB₁_pair, hB₂_eq] at hzB
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with (rfl | rfl) | (rfl | rfl); exacts [⟨3, rfl⟩, ⟨5, rfl⟩, ⟨2, rfl⟩, ⟨6, rfl⟩]
  have h8 : ∀ i : ZMod (2 * 4),
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  have hstep1 : ∀ i : ZMod (2 * 4), G.Adj (f i) (f (i + 1)) := fun i ↦ by
    rcases h8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(G.mem_neighborFinset _ _).mp ha₁_A, hadj_b₂_a₁.symm, hadj_b₂_p₁, hadj_a₃_p₁.symm,
      hadj_a₃_p₄, hadj_b₃_p₄.symm, hadj_b₃_a₂, ((G.mem_neighborFinset _ _).mp ha₂_A).symm]
  have hrung : ∀ i : ZMod (2 * 4), G.Adj (f i) (f (i + 4)) := fun i ↦ by
    rcases h8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(G.mem_neighborFinset _ _).mp ha₃_A, hadj_p₄_a₁.symm, hadj_b₂₃, hadj_p₁_a₂,
      ((G.mem_neighborFinset _ _).mp ha₃_A).symm, hadj_p₄_a₁, hadj_b₂₃.symm, hadj_p₁_a₂.symm]
  have hm_cases : ∀ x y : ZMod (2 * 4), (mobiusLadderGraph 4).Adj x y →
      y = x + 1 ∨ x = y + 1 ∨ y = x + 4 := by decide
  refine ⟨(isoOfSurjectiveOfRegular (by rw [ZMod.card, hcard])
    (isRegularOfDegree_mobiusLadderGraph (n := 4) (by decide)) hreg f hf_surj ?_).symm⟩
  intro x y hadj; rcases hm_cases x y hadj with rfl | rfl | rfl
  exacts [hstep1 x, (hstep1 y).symm, hrung x]

/-- Every $8$-vertex $3$-regular triangle-free simple graph is isomorphic either to the
three-dimensional hypercube `SimpleGraph.hypercubeGraph 3` or to the eight-vertex Möbius ladder
`SimpleGraph.mobiusLadderGraph 4`. -/
theorem nonempty_iso_hypercubeGraph_three_or_mobiusLadderGraph_four_of_cubic_cliqueFree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) :
    Nonempty (G ≃g hypercubeGraph 3) ∨ Nonempty (G ≃g mobiusLadderGraph 4) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases h3 : ∃ b₀ ∈ (insert v₀ (G.neighborFinset v₀))ᶜ,
      #(G.neighborFinset b₀ ∩ (insert v₀ (G.neighborFinset v₀))ᶜ) = 3
  · obtain ⟨b₀, hb₀, hdB₀⟩ := h3
    exact Or.inl (exists_iso_hypercube_of_deg_three_in_compl hcard hreg htri v₀ b₀ hb₀ hdB₀)
  · push Not at h3
    exact Or.inr (exists_iso_mobiusLadder_of_forall_deg_in_compl_le_two hcard hreg htri v₀ h3)

private lemma diam_hypercubeGraph_three_eq : (hypercubeGraph 3).diam = 3 := by
  have hed_le : (hypercubeGraph 3).ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ by
    rw [edist_hypercubeGraph]
    exact mod_cast (hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (by simp)
  refine le_antisymm (by simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hed_le (by simp)) ?_
  have hd01 : (hypercubeGraph 3).dist (fun _ ↦ false) (fun _ ↦ true) = 3 := by
    rw [dist_hypercubeGraph]; decide
  calc 3 = (hypercubeGraph 3).dist (fun _ ↦ false) (fun _ ↦ true) := hd01.symm
    _ ≤ (hypercubeGraph 3).diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp (connected_hypercubeGraph 3))

/-- Every $8$-vertex $3$-regular triangle-free simple graph of diameter `3` is isomorphic to
`SimpleGraph.hypercubeGraph 3`. -/
theorem nonempty_iso_hypercubeGraph_three_of_cubic_cliqueFree_diam_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (hdiam : G.diam = 3) :
    Nonempty (G ≃g hypercubeGraph 3) := by
  rcases nonempty_iso_hypercubeGraph_three_or_mobiusLadderGraph_four_of_cubic_cliqueFree
      hcard hreg htri with hQ | hM
  · exact hQ
  · obtain ⟨φ⟩ := hM; have hd := iso_diam_eq φ; rw [diam_mobiusLadderGraph_four, hdiam] at hd; omega

/-- Every $8$-vertex $3$-regular triangle-free simple graph of diameter `2` is isomorphic to
`SimpleGraph.mobiusLadderGraph 4`. -/
theorem nonempty_iso_mobiusLadderGraph_four_of_cubic_cliqueFree_diam_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (hdiam : G.diam = 2) :
    Nonempty (G ≃g mobiusLadderGraph 4) := by
  rcases nonempty_iso_hypercubeGraph_three_or_mobiusLadderGraph_four_of_cubic_cliqueFree
      hcard hreg htri with hQ | hM
  · obtain ⟨φ⟩ := hQ; have hd := iso_diam_eq φ
    rw [diam_hypercubeGraph_three_eq, hdiam] at hd; omega
  · exact hM

/-! ### 3. Order $10$, Diameter $2$: Moore Bound and Uniqueness of the Petersen Graph -/

/-- The Petersen graph `SimpleGraph.petersenGraph` is connected. -/
theorem connected_petersenGraph : petersenGraph.Connected := by
  have hreach0 : ∀ x : Fin 5 × Bool, petersenGraph.Reachable (0, false) x := by
    rintro ⟨i, b⟩
    have hout : petersenGraph.Reachable (0, false) (i, false) := by
      fin_cases i; exacts [.refl _, (by decide : petersenGraph.Adj (0, false) (1, false)).reachable,
        (by decide : petersenGraph.Adj (0, false) (1, false)).reachable.trans
          (by decide : petersenGraph.Adj (1, false) (2, false)).reachable,
        (by decide : petersenGraph.Adj (0, false) (4, false)).reachable.trans
          (by decide : petersenGraph.Adj (4, false) (3, false)).reachable,
        (by decide : petersenGraph.Adj (0, false) (4, false)).reachable]
    cases b
    · exact hout
    · have hsp : petersenGraph.Adj (i, false) (i, true) := by simp [petersenGraph_adj]
      exact hout.trans hsp.reachable
  exact Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

/-- The Petersen graph `SimpleGraph.petersenGraph` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_petersenGraph : petersenGraph.CliqueFree 3 := by
  have hs1 : ∀ i j k : Fin 5,
      ¬ ((j = i + 1 ∨ i = j + 1) ∧ (k = i + 1 ∨ i = k + 1) ∧ (k = j + 1 ∨ j = k + 1)) := by decide
  have hs2 : ∀ i j k : Fin 5,
      ¬ ((j = i + 2 ∨ i = j + 2) ∧ (k = i + 2 ∨ i = k + 2) ∧ (k = j + 2 ∨ j = k + 2)) := by decide
  intro s hs; obtain ⟨⟨i, ba⟩, ⟨j, bb⟩, ⟨k, bc⟩, hab, hac, hbc, rfl⟩ :=
    Finset.card_eq_three.mp hs.card_eq
  have ha_b := hs.isClique (by simp) (by simp) hab
  have ha_c := hs.isClique (by simp) (by simp) hac
  have hb_c := hs.isClique (by simp) (by simp) hbc
  cases ba <;> cases bb <;> cases bc <;> simp only [petersenGraph_adj] at ha_b ha_c hb_c
  exacts [hs1 i j k ⟨ha_b, ha_c, hb_c⟩, hab (Prod.ext (ha_c.trans hb_c.symm) rfl),
    hac (Prod.ext (ha_b.trans hb_c) rfl), hbc (Prod.ext (ha_b.symm.trans ha_c) rfl),
    hbc (Prod.ext (ha_b.symm.trans ha_c) rfl), hac (Prod.ext (ha_b.trans hb_c) rfl),
    hab (Prod.ext (ha_c.trans hb_c.symm) rfl), hs2 i j k ⟨ha_b, ha_c, hb_c⟩]

/-- The Petersen graph is strongly regular with parameters `(10, 3, 0, 1)`. -/
theorem isSRGWith_petersenGraph : petersenGraph.IsSRGWith 10 3 0 1 where
  card := by decide
  regular := isRegularOfDegree_petersenGraph
  of_adj _ _ hxy := Fintype.card_eq_zero_iff.mpr
    ⟨fun z ↦ not_adj_of_adj_of_cliqueFree_three cliqueFree_three_petersenGraph hxy z.property.1
        z.property.2⟩
  of_not_adj x y hne hna := by
    rw [← petersenGraph.card_neighborFinset_inter_eq_card_commonNeighbors x y]
    revert x y hne hna; decide

/-- The Petersen graph has diameter `2`. -/
theorem diam_petersenGraph : petersenGraph.diam = 2 := by
  have hle2 : ∀ u v : Fin 5 × Bool, petersenGraph.dist u v ≤ 2 := fun u v ↦ by
    by_cases huv : u = v
    · rw [huv, dist_self]; omega
    · by_cases hadj : petersenGraph.Adj u v
      · rw [dist_eq_one_iff_adj.mpr hadj]; omega
      · obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp
          (by rw [isSRGWith_petersenGraph.of_not_adj huv hadj]; decide :
            0 < Fintype.card (petersenGraph.commonNeighbors u v))
        refine (connected_petersenGraph.dist_triangle (u := u) (v := w) (w := v)).trans ?_
        rw [dist_eq_one_iff_adj.mpr hw.1, dist_eq_one_iff_adj.mpr hw.2.symm]
  obtain ⟨u₀, v₀, hdiam⟩ := petersenGraph.exists_dist_eq_diam
  refine le_antisymm (hdiam ▸ hle2 u₀ v₀) ?_
  have hd02 : petersenGraph.dist (0, false) (2, false) = 2 := by
    have := hle2 (0, false) (2, false)
    have := (connected_petersenGraph (0, false) (2, false)).dist_eq_zero_iff.not.mpr (by decide)
    have := dist_eq_one_iff_adj.not.mpr (by decide : ¬ petersenGraph.Adj (0, false) (2, false))
    omega
  calc 2 = petersenGraph.dist (0, false) (2, false) := hd02.symm
    _ ≤ petersenGraph.diam := dist_le_diam (connected_iff_ediam_ne_top.mp connected_petersenGraph)

/-- **Degree-$3$, diameter-$\le 2$ Moore bound**: every finite connected $3$-regular simple graph of
diameter at most `2` has at most `10` vertices (`1 + 3 + 3 * 2`). -/
theorem card_le_ten_of_cubic_diam_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hdiam : G.diam ≤ 2) : Fintype.card V ≤ 10 := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty; have : Nonempty V := ⟨v₀⟩
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hcardN₁0 : #(G.neighborFinset v₀) = 3 := by rw [card_neighborFinset_eq_degree, hreg v₀]
  set N₁ := G.neighborFinset v₀; set N₂ := N₁.biUnion fun y ↦ (G.neighborFinset y).erase v₀
  have hcov : (Finset.univ : Finset V) ⊆ insert v₀ (N₁ ∪ N₂) := fun z _ ↦ by
    have hdz : G.dist v₀ z ≤ 2 := (dist_le_diam hed).trans hdiam
    interval_cases hd : G.dist v₀ z
    · exact Finset.mem_insert.mpr (Or.inl ((hconn v₀ z).dist_eq_zero_iff.mp hd).symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((G.mem_neighborFinset v₀ z).mpr (dist_eq_one_iff_adj.mp hd)))
    · obtain ⟨hzv₀_ne, -, y, hy1, hy2⟩ := edist_eq_two_iff.mp
        (by rw [← (hconn v₀ z).coe_dist_eq_edist, hd]; rfl)
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, (G.mem_neighborFinset v₀ y).mpr hy1,
          Finset.mem_erase.mpr ⟨hzv₀_ne.symm, (G.mem_neighborFinset y z).mpr hy2.symm⟩⟩))
  have hcardN₂ : #N₂ ≤ 6 := Finset.card_biUnion_le.trans <| by
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y v₀).mpr
        ((G.mem_neighborFinset v₀ y).mp hy).symm), card_neighborFinset_eq_degree, hreg y],
      Finset.sum_const, hcardN₁0, smul_eq_mul]
  have hins := (Finset.card_insert_le v₀ (N₁ ∪ N₂)).trans
    (Nat.add_le_add_right (Finset.card_union_le N₁ N₂) 1)
  have hle := Finset.card_le_card hcov; rw [Finset.card_univ] at hle; omega

/-- **Degree-$3$, diameter-$2$ Moore bound**: every finite $3$-regular simple graph of diameter `2`
has at most `10` vertices. -/
theorem card_le_ten_of_cubic_diam_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 2) :
    Fintype.card V ≤ 10 :=
  card_le_ten_of_cubic_diam_le_two
    (by by_contra hnc; simp [diam_eq_zero_of_not_connected hnc] at hdiam) hreg hdiam.le

/-- Every $10$-vertex $3$-regular triangle-free simple graph of diameter `2` is strongly regular
with parameters `(10, 3, 0, 1)`. -/
theorem isSRGWith_of_cubic_cliqueFree_diam_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 10) (hreg : G.IsRegularOfDegree 3)
    (htri : G.CliqueFree 3) (hdiam : G.diam = 2) : G.IsSRGWith 10 3 0 1 := by
  classical
  have hconn : G.Connected := by by_contra hnc; simp [diam_eq_zero_of_not_connected hnc] at hdiam
  have : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  refine ⟨hcard, hreg, fun x y hxy ↦ Fintype.card_eq_zero_iff.mpr
    ⟨fun w ↦ not_adj_of_adj_of_cliqueFree_three htri hxy w.property.1 w.property.2⟩, fun x z hxz
        hna ↦ ?_⟩
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors x z, Finset.inter_comm]
  have hcardA0 : #(G.neighborFinset x) = 3 := by rw [card_neighborFinset_eq_degree, hreg x]
  have hsum6 := sum_compl_inter_neighborFinset_eq_six hreg htri x
  set A := G.neighborFinset x; set B := (insert x A)ᶜ
  have hcardB : #B = 6 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      hcard, hcardA0]
  have hge1 : ∀ b ∈ B, 1 ≤ #(G.neighborFinset b ∩ A) := fun b hb ↦ by
    have hb_not := Finset.mem_compl.mp hb
    have hd_le : G.dist x b ≤ 2 := hdiam ▸ dist_le_diam hed
    have hd0 := (hconn x b).dist_eq_zero_iff.not.mpr fun h ↦ hb_not (h ▸ Finset.mem_insert_self x A)
    have hd1 := dist_eq_one_iff_adj.not.mpr fun h ↦
      hb_not (Finset.mem_insert_of_mem ((G.mem_neighborFinset x b).mpr h))
    obtain ⟨-, -, y, hy1, hy2⟩ := edist_eq_two_iff.mp
      (by rw [← (hconn x b).coe_dist_eq_edist]; exact congrArg Nat.cast (by omega : G.dist x b = 2))
    exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset b y).mpr hy2, (G.mem_neighborFinset x y).mpr hy1⟩⟩
  have hz_B : z ∈ B := Finset.mem_compl.mpr fun h ↦ (Finset.mem_insert.mp h).elim
    (fun hzx ↦ hxz hzx.symm) (fun hzA ↦ hna ((G.mem_neighborFinset x z).mp hzA))
  by_contra hne1; have hlt := Finset.sum_lt_sum hge1 ⟨z, hz_B, by have := hge1 z hz_B; omega⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcardB] at hlt; omega

private lemma existsUnique_common_adj_of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k l : ℕ} (hsrg : G.IsSRGWith v k l 1) (x z : V) (hxz : x ≠ z)
    (hna : ¬ G.Adj x z) : ∃! y : V, G.Adj x y ∧ G.Adj z y := by
  obtain ⟨y, huniq⟩ := Fintype.card_eq_one_iff.mp (hsrg.of_not_adj hxz hna)
  exact ⟨y.val, ⟨y.property.1, y.property.2⟩, fun y' hy' ↦ congrArg Subtype.val (huniq ⟨y', hy'⟩)⟩

private lemma exists_induced_five_cycle_of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hsrg : G.IsSRGWith 10 3 0 1) :
    ∃ v : Fin 5 → V, ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := by
  classical
  have hcard := hsrg.card; have hreg := hsrg.regular
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp (by
    rw [card_neighborFinset_eq_degree, hreg v₀]; decide : 0 < #(G.neighborFinset v₀))
  have hadj01 := (G.mem_neighborFinset _ _).mp hv₁_mem
  obtain ⟨v₂, hv₂_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj01.symm),
      card_neighborFinset_eq_degree, hreg v₁]; decide : 0 < #((G.neighborFinset v₁).erase v₀))
  have hv₂_ne0 := (Finset.mem_erase.mp hv₂_er).1
  have hadj12 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hv₂_er)
  have hnadj02 := not_adj_of_adj_of_cliqueFree_three htri hadj01.symm hadj12
  obtain ⟨v₃, hv₃_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj12.symm),
      card_neighborFinset_eq_degree, hreg v₂]; decide : 0 < #((G.neighborFinset v₂).erase v₁))
  have hv₃_ne1 := (Finset.mem_erase.mp hv₃_er).1
  have hadj23 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hv₃_er)
  have hnadj13 := not_adj_of_adj_of_cliqueFree_three htri hadj12.symm hadj23
  have hv₃_ne0 : v₃ ≠ v₀ := fun h ↦ hnadj02 (h ▸ hadj23.symm)
  have hnadj03 : ¬ G.Adj v₀ v₃ := fun hadj03 ↦ hv₃_ne1
    ((existsUnique_common_adj_of_isSRGWith hsrg v₀ v₂ hv₂_ne0.symm hnadj02).unique
      ⟨hadj03, hadj23⟩ ⟨hadj01, hadj12.symm⟩)
  obtain ⟨v₄, ⟨hadj04, hadj34⟩, -⟩ :=
    existsUnique_common_adj_of_isSRGWith hsrg v₀ v₃ hv₃_ne0.symm hnadj03
  have hnadj14 := not_adj_of_adj_of_cliqueFree_three htri hadj01 hadj04
  have hnadj24 := not_adj_of_adj_of_cliqueFree_three htri hadj23.symm hadj34
  refine ⟨fun i ↦ match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄, ?_⟩
  have hlt : ∀ i j : Fin 5, i < j →
      (G.Adj (match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄)
             (match j with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄) ↔
        j = i + 1 ∨ i = j + 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> intro hij <;>
      first | exact absurd hij (by decide) |
        simp [hadj01, hnadj02, hnadj03, hadj04, hadj12, hnadj13, hnadj14, hadj23, hnadj24, hadj34]
  intro i j; rcases lt_trichotomy i j with hij | rfl | hji
  exacts [hlt i j hij, by simp, by rw [adj_comm, hlt j i hji, or_comm]]

/-- **Uniqueness of the $(3, 5)$ Moore graph**: every $10$-vertex $3$-regular triangle-free simple
graph of diameter `2` is isomorphic to `SimpleGraph.petersenGraph`. -/
theorem nonempty_iso_petersenGraph_of_cubic_cliqueFree_diam_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 10)
    (hreg : G.IsRegularOfDegree 3) (htri : G.CliqueFree 3) (hdiam : G.diam = 2) :
    Nonempty (G ≃g petersenGraph) := by
  classical
  have hsrg := isSRGWith_of_cubic_cliqueFree_diam_two hcard hreg htri hdiam
  obtain ⟨v, hv_adj⟩ := exists_induced_five_cycle_of_isSRGWith htri hsrg
  have hfin5_inj : ∀ i j : Fin 5,
      (∀ k : Fin 5, (j = k + 1 ∨ k = j + 1) ↔ (i = k + 1 ∨ k = i + 1)) → i = j := by decide
  have hfin5_step2 : ∀ i j : Fin 5, i ≠ j → ¬ (j = i + 1 ∨ i = j + 1) →
      j = i + 2 ∨ i = j + 2 := by decide
  have hfin5_all : ∀ i j : Fin 5,
      j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by decide
  have hfin5_pair : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
  have hfin5_two_one : ∀ k : Fin 5, k + 2 = (k + 1) + 1 := by decide
  have hfin5_ne_succ : ∀ i : Fin 5, i ≠ i + 1 := by decide
  have hfin5_sub_succ : ∀ i : Fin 5, (i - 1) + 1 = i := by decide
  have hv_inj : Function.Injective v := fun i j hij ↦
    hfin5_inj i j fun k ↦ by rw [← hv_adj k j, ← hij, hv_adj k i]
  set C : Finset V := Finset.univ.image v
  have hcardC : #C = 5 := by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
  have hnbhd_inter_C : ∀ i : Fin 5, G.neighborFinset (v i) ∩ C = {v (i - 1), v (i + 1)} := by
    intro i; ext z; simp only [C, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, j, hzj⟩ ↦ ?_, ?_⟩
    · subst hzj; rcases (hv_adj i j).mp hadj with rfl | rfl
      exacts [Or.inr rfl, Or.inl (congrArg v (by abel))]
    · rintro (rfl | rfl)
      exacts [⟨(hv_adj i (i - 1)).mpr (Or.inr (hfin5_sub_succ i).symm), i - 1, rfl⟩,
        ⟨(hv_adj i (i + 1)).mpr (Or.inl rfl), i + 1, rfl⟩]
  choose w hw_spec hw_uniq using fun i : Fin 5 ↦ exists_mem_of_card_eq_one (by
    have h2 : #(G.neighborFinset (v i) ∩ C) = 2 := by
      rw [hnbhd_inter_C i, Finset.card_pair (hv_inj.ne (hfin5_pair i))]
    rw [Finset.card_sdiff, Finset.inter_comm C, h2, card_neighborFinset_eq_degree, hreg (v i)] :
    #(G.neighborFinset (v i) \ C) = 1)
  have hadj_vw : ∀ i : Fin 5, G.Adj (v i) (w i) :=
    fun i ↦ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hw_spec i)).1
  have hw_notC : ∀ i : Fin 5, w i ∉ C := fun i ↦ (Finset.mem_sdiff.mp (hw_spec i)).2
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    by_contra hne; have hadj_jw : G.Adj (v j) (w i) := hij ▸ hadj_vw j
    by_cases hvij : G.Adj (v i) (v j)
    · exact not_adj_of_adj_of_cliqueFree_three htri (hadj_vw i).symm hadj_jw.symm hvij
    · rcases hfin5_step2 i j hne (mt (hv_adj i j).mpr hvij) with rfl | rfl
      · exact hw_notC i (((existsUnique_common_adj_of_isSRGWith hsrg (v i) (v (i + 2))
          (hv_inj.ne hne) hvij).unique ⟨hadj_vw i, hadj_jw⟩
          ⟨(hv_adj i (i + 1)).mpr (Or.inl rfl),
           (hv_adj (i + 2) (i + 1)).mpr (Or.inr (hfin5_two_one i))⟩) ▸
          Finset.mem_image_of_mem v (Finset.mem_univ (i + 1)))
      · exact hw_notC (j + 2) (((existsUnique_common_adj_of_isSRGWith hsrg (v (j + 2)) (v j)
          (hv_inj.ne hne) hvij).unique ⟨hadj_vw (j + 2), hadj_jw⟩
          ⟨(hv_adj (j + 2) (j + 1)).mpr (Or.inr (hfin5_two_one j)),
           (hv_adj j (j + 1)).mpr (Or.inl rfl)⟩) ▸
          Finset.mem_image_of_mem v (Finset.mem_univ (j + 1)))
  have hadj_vw_iff : ∀ i j : Fin 5, G.Adj (v i) (w j) ↔ i = j := fun i j ↦
    ⟨fun h ↦ (hw_inj (hw_uniq i (w j)
      (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hw_notC j⟩))).symm,
     fun h ↦ h ▸ hadj_vw i⟩
  set W : Finset V := Finset.univ.image w
  have hcardW : #W = 5 := by rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
  have hdisjCW : Disjoint C W := Finset.disjoint_right.mpr fun z hzW hzC ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzW; exact hw_notC i hzC
  have hunivCW : C ∪ W = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisjCW, hcardC, hcardW, hcard])
  have hnadj_w_succ : ∀ i : Fin 5, ¬ G.Adj (w i) (w (i + 1)) := fun i hadj ↦
    hw_notC i (((existsUnique_common_adj_of_isSRGWith hsrg (v i) (w (i + 1))
      (fun h ↦ hw_notC (i + 1) (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)))
      ((hadj_vw_iff i (i + 1)).not.mpr (hfin5_ne_succ i))).unique
      ⟨hadj_vw i, hadj.symm⟩ ⟨(hv_adj i (i + 1)).mpr (Or.inl rfl), (hadj_vw (i + 1)).symm⟩) ▸
      Finset.mem_image_of_mem v (Finset.mem_univ (i + 1)))
  have hadj_w_add_two : ∀ i : Fin 5, G.Adj (w i) (w (i + 2)) := fun i ↦ by
    have hsub : G.neighborFinset (w i) ⊆ {v i, w (i + 2), w (i - 2)} := fun z hz ↦ by
      have hadj_z : G.Adj (w i) z := (G.mem_neighborFinset _ _).mp hz
      rcases Finset.mem_union.mp (hunivCW ▸ Finset.mem_univ z) with hzC | hzW
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzC
        exact ((hadj_vw_iff j i).mp hadj_z.symm) ▸ Finset.mem_insert_self _ _
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzW
        rcases hfin5_all i j with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj_z (G.loopless.irrefl _)
        · exact absurd hadj_z (hnadj_w_succ i)
        · have hadj' : G.Adj (w (i - 1)) (w ((i - 1) + 1)) := by
            rw [hfin5_sub_succ i]; exact hadj_z.symm
          exact absurd hadj' (hnadj_w_succ (i - 1))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hle3 : #({v i, w (i + 2), w (i - 2)} : Finset V) ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (w i)]; exact hle3)
    exact (G.mem_neighborFinset _ _).mp
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  let f : Fin 5 × Bool → V := fun p ↦ if p.2 then w p.1 else v p.1
  have hf_inj : Function.Injective f := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at heq
    exacts [Prod.ext (hv_inj heq) rfl,
      absurd (heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)) (hw_notC j),
      absurd (heq.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)) (hw_notC i),
      Prod.ext (hw_inj heq) rfl]
  refine ⟨(isoOfInjectiveOfRegular (by simp [hcard]) isRegularOfDegree_petersenGraph hreg f hf_inj
    ?_).symm⟩
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hadj
  cases b₁ <;> cases b₂ <;>
    simp only [petersenGraph_adj, f, Bool.false_eq_true, ↓reduceIte] at hadj ⊢
  exacts [(hv_adj i j).mpr hadj, hadj ▸ hadj_vw i, hadj ▸ (hadj_vw i).symm,
    hadj.elim (fun h ↦ h ▸ hadj_w_add_two i) (fun h ↦ h ▸ (hadj_w_add_two j).symm)]

end SimpleGraph
