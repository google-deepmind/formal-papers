/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.AttachmentsInEndSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.TwoHubs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Saturation inside two end sets forces a degenerate appearance

Let `S` be a `J`-strip system whose rungs form `L(H₀)`, and let `X` saturate it. Suppose every
vertex of `X` on the rungs lies in `N b₁ ∪ N b₂` for an edge `b₁b₂` of `J`. Then every other vertex
of `J` sees both `b₁` and `b₂` and has at most one other neighbour. This file shows that `J` is then
`K₄` and the appearance is degenerate.

## Main results

* `degenerateAppearance_of_saturation_in_two_ends`: the degenerate case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `w ∉ {b₁, b₂}` has at most one neighbour outside `{b₁, b₂}` in a 3-connected graph `J`,
then `w` is adjacent to `b₁`. -/
private theorem adj_hub_of_subsingleton_outside {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : IsKConnected J 3) {b₁ b₂ w : U}
    (hout : {p : U | J.Adj w p ∧ p ≠ b₁ ∧ p ≠ b₂}.Subsingleton) : J.Adj w b₁ := by
  have := Fintype.ofFinite U
  classical
  have hdegw : 3 ≤ (J.neighborSet w).ncard := three_le_degree_of_three_connected J hJ w
  obtain ⟨p, hwp, hpb₁, hpb₂⟩ := exists_mem_ne_two hdegw b₁ b₂
  by_contra hnot
  have hsub : J.neighborSet w ⊆ ({b₂, p} : Set U) := by
    intro q hwq
    by_cases hqb₂ : q = b₂
    · exact Or.inl hqb₂
    · exact Or.inr (hout ⟨hwq, fun h => hnot (h ▸ hwq), hqb₂⟩ ⟨hwp, hpb₁, hpb₂⟩)
  have hn := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpairs : ({b₂, p} : Set U).ncard ≤ 2 := by
    have := Set.ncard_insert_le b₂ ({p} : Set U)
    rw [Set.ncard_singleton] at this
    exact this
  omega

/-- Every rung from a vertex `w ∉ {b₁, b₂}` to `b₁` has path length `0` when all rung vertices of
a saturating set `X` lie in `N b₁ ∪ N b₂`. -/
private theorem pathLength_eq_zero_to_hub {V U : Type*} [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {X : Set V} (hsat : SaturatesStripSystem J S N X)
    {b₁ b₂ : U} (hbne : b₁ ≠ b₂) {n : ℕ} {H₀ : SimpleGraph (Fin n)} {R : U → U → List V}
    (hforms : FormsLineGraph G J S N R H₀)
    (hinside : X ∩ (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) ⊆ N b₁ ∪ N b₂)
    (hbad : ∀ w p : U, w ≠ b₁ → w ≠ b₂ → p ≠ b₁ → p ≠ b₂ → J.Adj w p →
      ¬ stripSystemNuv S N w p ⊆ X)
    {w : U} (hwb₁ : w ≠ b₁) (hwb₂ : w ≠ b₂) (hwb₁adj : J.Adj w b₁) :
    pathLength (R w b₁) = 0 := by
  have := Fintype.ofFinite U
  classical
  have hdegw : 3 ≤ (J.neighborSet w).ncard := three_le_degree_of_three_connected J hJ w
  obtain ⟨p, hwp, hpb₁, hpb₂⟩ := exists_mem_ne_two hdegw b₁ b₂
  have hgood₁ : stripSystemNuv S N w b₁ ⊆ X := by
    by_contra hnot
    exact hpb₁ (hsat w ⟨hwp, hbad w p hwb₁ hwb₂ hpb₁ hpb₂ hwp⟩ ⟨hwb₁adj, hnot⟩)
  obtain ⟨-, s, t, hpath, hRsub, hsN, htN⟩ := hforms.1 w b₁ hwb₁adj
  have hsR : s ∈ R w b₁ := List.mem_of_mem_head? hpath.head?_eq
  have hsX : s ∈ X := hgood₁ ⟨(hsN s hsR).mpr rfl, hRsub s hsR⟩
  have hsK : s ∈ ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨w, b₁, hwb₁adj, hsR⟩
  have hsNb₁ : s ∈ N b₁ := by
    rcases hinside ⟨hsX, hsK⟩ with hs₁ | hs₂
    · exact hs₁
    · have : s ∈ S w b₁ ∩ N b₂ := ⟨hRsub s hsR, hs₂⟩
      rw [strip_inter_N_eq_empty hSN hwb₁adj hwb₂.symm hbne.symm] at this
      exact this.elim
  have hst : s = t := (htN s hsR).mp hsNb₁
  have hpos : 0 < (R w b₁).length := path_length_pos hpath.isPathList
  have helem : (R w b₁)[0]'hpos = (R w b₁)[(R w b₁).length - 1]'(by omega) :=
    (getElem_zero_of_head? hpath.head?_eq hpos).trans
      (hst.trans (getElem_last_of_getLast? hpath.getLast?_eq hpos).symm)
  have hind : 0 = (R w b₁).length - 1 := hpath.nodup.getElem_inj_iff.mp helem
  simp only [pathLength]
  omega

/-- Let `J` be 3-connected, let the rungs `R` of a `J`-strip system form `L(H₀)`, and let `X`
saturate the strip system. If every vertex of `X` on the rungs lies in `N b₁ ∪ N b₂` for an edge
`b₁b₂` of `J`, then `J` is isomorphic to `K₄` and the appearance `L(H₀)` of `J` is degenerate. -/
theorem degenerateAppearance_of_saturation_in_two_ends
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N)
    (X : Set V) (hsat : SaturatesStripSystem J S N X)
    (b₁ b₂ : U) (hb₁b₂ : J.Adj b₁ b₂)
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (R : U → U → List V)
    (hforms : FormsLineGraph G J S N R H₀)
    (hinside :
      X ∩ (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) ⊆ N b₁ ∪ N b₂) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H₀ := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hbne : b₁ ≠ b₂ := hb₁b₂.ne
  have hbad : ∀ w p : U, w ≠ b₁ → w ≠ b₂ → p ≠ b₁ → p ≠ b₂ →
      J.Adj w p → ¬ stripSystemNuv S N w p ⊆ X := by
    intro w p hwb₁ hwb₂ hpb₁ hpb₂ hwp hgood
    obtain ⟨-, s, _, hpath, hRsub, hsN, -⟩ := hforms.1 w p hwp
    have hsR : s ∈ R w p := List.mem_of_mem_head? hpath.head?_eq
    have hsX : s ∈ X := hgood ⟨(hsN s hsR).mpr rfl, hRsub s hsR⟩
    have hsK : s ∈ ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨w, p, hwp, hsR⟩
    rcases hinside ⟨hsX, hsK⟩ with hs₁ | hs₂
    · have : s ∈ S w p ∩ N b₁ := ⟨hRsub s hsR, hs₁⟩
      rw [strip_inter_N_eq_empty hSN hwp hwb₁.symm hpb₁.symm] at this; exact this
    · have : s ∈ S w p ∩ N b₂ := ⟨hRsub s hsR, hs₂⟩
      rw [strip_inter_N_eq_empty hSN hwp hwb₂.symm hpb₂.symm] at this; exact this
  have hout : ∀ w : U, w ≠ b₁ → w ≠ b₂ →
      {p : U | J.Adj w p ∧ p ≠ b₁ ∧ p ≠ b₂}.Subsingleton := fun w hwb₁ hwb₂ p hp q hq =>
    hsat w ⟨hp.1, hbad w p hwb₁ hwb₂ hp.2.1 hp.2.2 hp.1⟩
      ⟨hq.1, hbad w q hwb₁ hwb₂ hq.2.1 hq.2.2 hq.1⟩
  have hends : ∀ w : U, w ≠ b₁ → w ≠ b₂ → J.Adj w b₁ ∧ J.Adj w b₂ := fun w hwb₁ hwb₂ =>
    ⟨adj_hub_of_subsingleton_outside hJ (hout w hwb₁ hwb₂),
     adj_hub_of_subsingleton_outside hJ (fun p hp q hq =>
       hout w hwb₁ hwb₂ ⟨hp.1, hp.2.2, hp.2.1⟩ ⟨hq.1, hq.2.2, hq.2.1⟩)⟩
  have hzero₁ : ∀ w : U, w ≠ b₁ → w ≠ b₂ → pathLength (R w b₁) = 0 := fun w hwb₁ hwb₂ =>
    pathLength_eq_zero_to_hub hJ hSN hsat hbne hforms hinside hbad hwb₁ hwb₂
      (hends w hwb₁ hwb₂).1
  have hzero₂ : ∀ w : U, w ≠ b₁ → w ≠ b₂ → pathLength (R w b₂) = 0 := fun w hwb₁ hwb₂ =>
    pathLength_eq_zero_to_hub hJ hSN hsat hbne.symm hforms (by rwa [Set.union_comm])
      (fun w' p' h1 h2 h3 h4 hwp => hbad w' p' h2 h1 h4 h3 hwp) hwb₂ hwb₁ (hends w hwb₁ hwb₂).2
  have hK₄ := k4_of_two_hubs J hJ b₁ b₂ hout
  obtain ⟨c, hcb₁, hcb₁ne, hcb₂ne⟩ :=
    exists_mem_ne_two (three_le_degree_of_three_connected J hJ b₁) b₁ b₂
  obtain ⟨d, hcd, hdb₁, hdb₂⟩ :=
    exists_mem_ne_two (three_le_degree_of_three_connected J hJ c) b₁ b₂
  have hcdne : c ≠ d := hcd.ne
  obtain ⟨ι, B, hιinj, hrange, hbranch, hdict, -⟩ :=
    exists_branch_dictionary_of_formsLineGraph G J hJ S N hSN H₀ R hforms
  have hab : H₀.Adj (ι b₁) (ι c) :=
    (adj_of_zero_length_rung hbranch hdict hcb₁.symm (hzero₁ c hcb₁ne hcb₂ne)).symm
  have hbc : H₀.Adj (ι c) (ι b₂) :=
    adj_of_zero_length_rung hbranch hdict (hends c hcb₁ne hcb₂ne).2 (hzero₂ c hcb₁ne hcb₂ne)
  have hcdH : H₀.Adj (ι b₂) (ι d) :=
    (adj_of_zero_length_rung hbranch hdict (hends d hdb₁ hdb₂).2 (hzero₂ d hdb₁ hdb₂)).symm
  have hda : H₀.Adj (ι d) (ι b₁) :=
    adj_of_zero_length_rung hbranch hdict (hends d hdb₁ hdb₂).1 (hzero₁ d hdb₁ hdb₂)
  have hnodup : [ι b₁, ι c, ι b₂, ι d].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, by simp⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact hcb₁ne (hιinj h.symm)
      · exact hbne (hιinj h)
      · exact hdb₁ (hιinj h.symm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hcb₂ne (hιinj h)
      · exact hcdne (hιinj h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => hdb₂ (hιinj h.symm)
  have hcard4 : Fintype.card U = 4 := by
    obtain ⟨e⟩ := hK₄; simpa using Fintype.card_congr e.toEquiv
  have hfour : ({b₁, c, b₂, d} : Set U) = Set.univ := by
    rw [Set.eq_univ_iff_ncard, Nat.card_eq_fintype_card, hcard4,
      Set.ncard_insert_of_notMem (by simp [Ne.symm hcb₁ne, hbne, Ne.symm hdb₁]),
      Set.ncard_insert_of_notMem (by simp [hcb₂ne, hcdne]),
      Set.ncard_insert_of_notMem (by simp [Ne.symm hdb₂]), Set.ncard_singleton]
  have hbr : branchVertices H₀ ⊆ ({ι b₁, ι c, ι b₂, ι d} : Set (Fin n)) := by
    intro z hz
    rw [← hrange] at hz
    obtain ⟨w, rfl⟩ := hz
    have hw : w ∈ ({b₁, c, b₂, d} : Set U) := by rw [hfour]; exact Set.mem_univ w
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  exact ⟨hK₄, Or.inl ⟨hK₄, ⟨ι b₁, ι c, ι b₂, ι d, hnodup, hab, hbc, hcdH, hda, hbr⟩⟩⟩

end PaperLib.PerfectGraph
