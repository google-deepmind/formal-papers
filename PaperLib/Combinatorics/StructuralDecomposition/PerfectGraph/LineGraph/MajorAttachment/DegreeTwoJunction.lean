/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.ComplementK4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.JunctionTriads
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A junction of degree two

This file finishes the case of the even antipath argument where the edges `d₁` and `d₂` meet at a
vertex of degree two. Then `J` is `K₄` and `Gᶜ` has an overshadowed appearance of `J`.

## Main results

* `majorAttachmentOutcome_of_degree_two_junction`: the outcome at a junction of degree two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph

/-- The last step of `majorAttachmentOutcome_of_degree_two_junction`. Let `g` be the last edge of
`B₃`. It misses `b`, `b₁`, `b₂` and `v`, so it is disjoint from `e₁`, `e₂`, `d₁` and `d₂`. Then
these edges give an overshadowed appearance of `K₄` in the complement, which is one of the outcomes.
-/
private theorem outcome_of_last_edge_of_B₃ {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y) {y₁ y₂ : V} {Q : List V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (x : V), x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q)) {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)} {B₃ : List (Fin n)}
    {b₁ b₂ b₃ : Fin n} {f₁ f₂ d₁ d₂ : Sym2 (Fin n)} {v : Fin n}
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₂X : f₂ ∈ completeEdges G H K φ Y)
    (hd₁ : d₁ ∈ incidentEdges H b₁) (hd₁X : d₁ ∈ extraEdges G H K φ Y y₂)
    (hd₂ : d₂ ∈ incidentEdges H b₂) (hd₂X : d₂ ∈ extraEdges G H K φ Y y₁) (hd₁eq : d₁ = s(b₁, v))
    (hd₂eq : d₂ = s(b₂, v)) (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂) (hvdeg : (H.neighborSet v).ncard = 2)
    (he₁ : e₁ ∈ incidentEdges H b) (he₁X : e₁ ∈ extraEdges G H K φ Y y₁)
    (he₂ : e₂ ∈ incidentEdges H b) (he₂X : e₂ ∈ extraEdges G H K φ Y y₂)
    (he₃ : e₃ ∈ incidentEdges H b) (he₃ne₁ : e₃ ≠ e₁) (he₃ne₂ : e₃ ≠ e₂) (hB₃ : IsBranch H B₃)
    (hfrom₃ : IsTrackFrom H B₃ b b₃) (hb₁V : b₁ ∈ branchVertices H) (hb₂V : b₂ ∈ branchVertices H)
    (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (hb₂b₃ : b₂ ≠ b₃) (he₁eq : e₁ = s(b, b₁)) (he₂eq : e₂ = s(b, b₂))
    (hXE : completeEdges G H K φ Y ⊆ H.edgeSet) (he₃X : e₃ ∈ completeEdges G H K φ Y) (hvb : v ≠ b)
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) (hdegapp : DegenerateAppearance J H)
    (hf₁eq : f₁ = s(b₁, b₃)) (hf₂eq : f₂ = s(b₂, b₃)) (huv : b₃ ≠ v) (hd₁d₂ : d₁ ≠ d₂)
    (he₃d₁ne : e₃ ≠ d₁) (he₃d₂ne : e₃ ≠ d₂)
    (disjoint_pair : ∀ {a c : Fin n} {e : Sym2 (Fin n)}, a ∉ e → c ∉ e → DisjointEdges e s(a, c))
    (he₃d₂ : DisjointEdges e₃ d₂) (he₃f₂ : DisjointEdges e₃ f₂) (he₃f₁ : DisjointEdges e₃ f₁)
    (he₃d₁ : DisjointEdges e₃ d₁) (he₃m₁ : MeetEdges e₃ e₁) (he₃m₂ : MeetEdges e₃ e₂)
    (hB₃two : 2 ≤ trackLength B₃) :
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (J ≃g (⊤ :
      SimpleGraph (Fin 4)))) ∧ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' :
      Set V) (φ' : H'.lineGraph ≃g SimpleGraph.induce K' G),
      IsAppearance G J H' K' ∧ IsOvershadowedAppearance G H' K' φ') ∨
      ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (J ≃g (⊤ :
      SimpleGraph (Fin 4)))) ∧ DegenerateAppearance J H ∧ ∃ (n' : ℕ) (H' :
      SimpleGraph (Fin n')) (K' : Set V) (φ' :
      H'.lineGraph ≃g SimpleGraph.induce K' Gᶜ), IsAppearance Gᶜ J H' K' ∧
      IsOvershadowedAppearance Gᶜ H' K' φ') ∨
      (Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ DegenerateAppearance J H ∧
      ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J J' ∧ Appears Gᶜ J') ∨
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Fintype.card (Fin n) = 6 ∨
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H ∧ ∃ y ∈ Y,
      ∃ y' ∈ Y, ¬G.Adj y y' ∧ ∃ (v₁ : Fin n) (v₂ : Fin n) (v₃ : Fin n) (v₄ : Fin n) (a :
      Sym2 (Fin n)) (b : Sym2 (Fin n)) (c : Sym2 (Fin n)) (d : Sym2 (Fin n)) (p :
      Sym2 (Fin n)) (q : Sym2 (Fin n)) (r : Sym2 (Fin n)) (s : Sym2 (Fin n)), [v₁, v₂, v₃,
      v₄].Nodup ∧ branchVertices H = {v₁, v₂, v₃, v₄} ∧ H.Adj v₁ v₂ ∧ H.Adj v₂ v₃ ∧
      H.Adj v₃ v₄ ∧ H.Adj v₄ v₁ ∧ a = s(v₁, v₂) ∧ b = s(v₂, v₃) ∧ c = s(v₃, v₄) ∧ d = s(v₄, v₁) ∧
      p ∈ incidentEdges H v₂ ∧ p ≠ a ∧ p ≠ b ∧ q ∈ incidentEdges H v₃ ∧ q ≠ b ∧ q ≠ c ∧
      r ∈ incidentEdges H v₄ ∧ r ≠ c ∧ r ≠ d ∧ s ∈ incidentEdges H v₁ ∧ s ≠ d ∧ s ≠ a ∧ {a, b, d,
      q, r} ⊆ {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y ↑(φ ⟨e, he⟩)} ∧ {e :
      Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y ↑(φ ⟨e, he⟩)} ⊆ {a, b, c, d, q, r} ∧ {b, c,
      d, p, s} ⊆ {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y' ↑(φ ⟨e, he⟩)} ∧ {e :
      Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y' ↑(φ ⟨e, he⟩)} ⊆ {a, b, c, d, p, s} := by
  have := Fintype.ofFinite V
  have hB₃len : 3 ≤ B₃.length := by simp only [trackLength] at hB₃two; omega
  let g : Sym2 (Fin n) := s(B₃[B₃.length - 2]'(by omega), B₃[B₃.length - 1]'(by omega))
  have hgB : g ∈ trackEdges B₃ := by
    refine ⟨B₃.length - 2, by omega, ?_⟩
    dsimp [g]
    congr 2; omega
  have hgE : g ∈ H.edgeSet := by
    apply H.mem_edgeSet.mpr
    have hi : B₃.length - 2 + 1 = B₃.length - 1 := by omega
    simpa only [hi] using hfrom₃.1.2.2 (B₃.length - 2) (by omega)
  have hbg : b ∉ g := by
    intro hbg
    have hhead : B₃[0]'(by omega) = b := head_getElem hfrom₃.2.1 (by omega)
    rcases Sym2.mem_iff.mp hbg with h | h
    · rw [← hhead] at h
      have hi := hB₃.1.2.1.getElem_inj_iff.mp h
      omega
    · rw [← hhead] at h
      have hi := hB₃.1.2.1.getElem_inj_iff.mp h
      omega
  have hb₁g : b₁ ∉ g :=
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hgB hb₁V hbb₁.symm hb₁b₃
  have hb₂g : b₂ ∉ g :=
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hgB hb₂V hbb₂.symm hb₂b₃
  have hgd₁ : g ≠ d₁ := by
    intro h
    exact hb₁g (h ▸ hd₁.2)
  have hgd₂ : g ≠ d₂ := by
    intro h
    exact hb₂g (h ▸ hd₂.2)
  have hvg : v ∉ g := by
    intro hvg
    have hd₁v : d₁ ∈ incidentEdges H v := ⟨hd₁.1, by rw [hd₁eq]; simp⟩
    have hd₂v : d₂ ∈ incidentEdges H v := ⟨hd₂.1, by rw [hd₂eq]; simp⟩
    have hgv : g ∈ incidentEdges H v := ⟨hgE, hvg⟩
    have hsubinc : ({d₁, d₂, g} : Set (Sym2 (Fin n))) ⊆ incidentEdges H v := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hc : ({d₁, d₂, g} : Set (Sym2 (Fin n))).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨d₁, d₂, g, hd₁d₂, hgd₁.symm, hgd₂.symm, rfl⟩
    have hle := Set.ncard_le_ncard hsubinc (Set.toFinite _)
    rw [hc, incidentEdges_ncard, hvdeg] at hle
    omega
  have hgd₂dis : DisjointEdges g d₂ := by rw [hd₂eq]; exact disjoint_pair hb₂g hvg
  have hge₁ : DisjointEdges g e₁ := by rw [he₁eq]; exact disjoint_pair hbg hb₁g
  have hge₂ : DisjointEdges g e₂ := by rw [he₂eq]; exact disjoint_pair hbg hb₂g
  have hgd₁dis : DisjointEdges g d₁ := by rw [hd₁eq]; exact disjoint_pair hb₁g hvg
  have hnd : [b, b₁, b₂, b₃, v].Nodup := by
    simp [hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃,
      hvb.symm, hv₁.symm, hv₂.symm, huv]
  have hYout : ∀ x ∈ Y, x ∉ K := fun x hx => (hYmajor x hx).1
  have happ :=
    exists_overshadowed_k4_appearance_compl
      G m J hJiso n H K φ Y Q y₁ y₂ hQ hQY hy hQeven hYout
      b b₁ b₂ b₃ v e₁ e₂ e₃ f₁ f₂ d₁ d₂ g hnd
      he₁.1 he₂.1 he₃.1 (hXE hf₁X) (hXE hf₂X) hd₁.1 hd₂.1 hgE
      he₁eq he₂eq hf₁eq hf₂eq hd₁eq hd₂eq
      he₃d₂ he₃f₂ he₃f₁ he₃d₁ he₃m₁ he₃m₂ he₃ne₁ he₃ne₂
      hd₂X he₁X hf₂X hf₁X he₂X hd₁X he₃X
      hgd₂dis hge₁ hge₂ hgd₁dis
  exact Or.inr (Or.inl ⟨Or.inr hJiso, hdegapp, happ⟩)

/-- The step of `majorAttachmentOutcome_of_degree_two_junction` once `J` is `K₄` and `u = b₃`. The
edge `e₃` misses `b₁`, `b₂` and `v`, so it is disjoint from `f₁`, `f₂`, `d₁` and `d₂`. The branch
`B₃` has at least two edges, since `H` has no triangles. Then the last step applies. -/
private theorem outcome_of_k4_junction {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y) {y₁ y₂ : V} {Q : List V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (x : V), x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q)) {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)} {B₁ B₂ B₃ : List (Fin n)}
    {b₁ b₂ b₃ : Fin n} {f₁ f₂ d₁ d₂ : Sym2 (Fin n)} {v : Fin n}
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₁b : b₁ ∈ f₁) (hf₁e : ¬MeetEdges f₁ e₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂b : b₂ ∈ f₂) (hf₂e : ¬MeetEdges f₂ e₃)
    (hd₁ : d₁ ∈ incidentEdges H b₁) (hd₁X : d₁ ∈ extraEdges G H K φ Y y₂)
    (hd₂ : d₂ ∈ incidentEdges H b₂) (hd₂X : d₂ ∈ extraEdges G H K φ Y y₁) (hd₁eq : d₁ = s(b₁, v))
    (hd₂eq : d₂ = s(b₂, v)) (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂) (hvdeg : (H.neighborSet v).ncard = 2)
    (he₁ : e₁ ∈ incidentEdges H b) (he₁X : e₁ ∈ extraEdges G H K φ Y y₁)
    (he₂ : e₂ ∈ incidentEdges H b) (he₂X : e₂ ∈ extraEdges G H K φ Y y₂)
    (he₃ : e₃ ∈ incidentEdges H b) (he₃ne₁ : e₃ ≠ e₁) (he₃ne₂ : e₃ ≠ e₂) (hB₃ : IsBranch H B₃)
    (he₃B₃ : e₃ ∈ trackEdges B₃) (hfrom₃ : IsTrackFrom H B₃ b b₃)
    (hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃) (hB₃pos : 1 ≤ trackLength B₃)
    (hb₁V : b₁ ∈ branchVertices H) (hb₂V : b₂ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂)
    (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃) (he₁eq : e₁ = s(b, b₁))
    (he₂eq : e₂ = s(b, b₂)) (hXE : completeEdges G H K φ Y ⊆ H.edgeSet)
    (hX₁X₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (he₃X : e₃ ∈ completeEdges G H K φ Y) (hf₁dis : DisjointEdges f₁ e₃)
    (hf₂dis : DisjointEdges f₂ e₃) (hvb : v ≠ b) (hbb₁A : H.Adj b b₁)
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) (hdegapp : DegenerateAppearance J H)
    (hf₁eq : f₁ = s(b₁, b₃)) (hf₂eq : f₂ = s(b₂, b₃)) (huv : b₃ ≠ v) (hb₁uA : H.Adj b₁ b₃) :
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (J ≃g (⊤ :
      SimpleGraph (Fin 4)))) ∧ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' :
      Set V) (φ' : H'.lineGraph ≃g SimpleGraph.induce K' G),
      IsAppearance G J H' K' ∧ IsOvershadowedAppearance G H' K' φ') ∨
      ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (J ≃g (⊤ :
      SimpleGraph (Fin 4)))) ∧ DegenerateAppearance J H ∧ ∃ (n' : ℕ) (H' :
      SimpleGraph (Fin n')) (K' : Set V) (φ' :
      H'.lineGraph ≃g SimpleGraph.induce K' Gᶜ), IsAppearance Gᶜ J H' K' ∧
      IsOvershadowedAppearance Gᶜ H' K' φ') ∨
      (Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ DegenerateAppearance J H ∧
      ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J J' ∧ Appears Gᶜ J') ∨
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Fintype.card (Fin n) = 6 ∨
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H ∧ ∃ y ∈ Y,
      ∃ y' ∈ Y, ¬G.Adj y y' ∧ ∃ (v₁ : Fin n) (v₂ : Fin n) (v₃ : Fin n) (v₄ : Fin n) (a :
      Sym2 (Fin n)) (b : Sym2 (Fin n)) (c : Sym2 (Fin n)) (d : Sym2 (Fin n)) (p :
      Sym2 (Fin n)) (q : Sym2 (Fin n)) (r : Sym2 (Fin n)) (s : Sym2 (Fin n)), [v₁, v₂, v₃,
      v₄].Nodup ∧ branchVertices H = {v₁, v₂, v₃, v₄} ∧ H.Adj v₁ v₂ ∧ H.Adj v₂ v₃ ∧
      H.Adj v₃ v₄ ∧ H.Adj v₄ v₁ ∧ a = s(v₁, v₂) ∧ b = s(v₂, v₃) ∧ c = s(v₃, v₄) ∧ d = s(v₄, v₁) ∧
      p ∈ incidentEdges H v₂ ∧ p ≠ a ∧ p ≠ b ∧ q ∈ incidentEdges H v₃ ∧ q ≠ b ∧ q ≠ c ∧
      r ∈ incidentEdges H v₄ ∧ r ≠ c ∧ r ≠ d ∧ s ∈ incidentEdges H v₁ ∧ s ≠ d ∧ s ≠ a ∧ {a, b, d,
      q, r} ⊆ {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y ↑(φ ⟨e, he⟩)} ∧ {e :
      Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y ↑(φ ⟨e, he⟩)} ⊆ {a, b, c, d, q, r} ∧ {b, c,
      d, p, s} ⊆ {e : Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y' ↑(φ ⟨e, he⟩)} ∧ {e :
      Sym2 (Fin n) | ∃ (he : e ∈ H.edgeSet), G.Adj y' ↑(φ ⟨e, he⟩)} ⊆ {a, b, c, d, p, s} := by
  have := Fintype.ofFinite V
  have hsymm : ∀ {a c : Sym2 (Fin n)}, DisjointEdges a c → DisjointEdges c a := by
    intro a c h x hx
    exact h x ⟨hx.2, hx.1⟩
  have hb₁e₃ : b₁ ∉ e₃ := by
    intro h
    exact hf₁dis b₁ ⟨hf₁b, h⟩
  have hb₂e₃ : b₂ ∉ e₃ := by
    intro h
    exact hf₂dis b₂ ⟨hf₂b, h⟩
  have hb₃e₃ : b₃ ∉ e₃ := by
    intro h
    exact hf₁dis b₃ ⟨by rw [hf₁eq]; simp, h⟩
  have hd₁d₂ : d₁ ≠ d₂ := by
    intro h
    exact (Set.disjoint_right.mp hX₁X₂ hd₁X) (h ▸ hd₂X)
  have he₃d₁ne : e₃ ≠ d₁ := by
    intro h
    exact hb₁e₃ (h ▸ hd₁.2)
  have he₃d₂ne : e₃ ≠ d₂ := by
    intro h
    exact hb₂e₃ (h ▸ hd₂.2)
  have hve₃ : v ∉ e₃ := by
    intro hve₃
    have hd₁v : d₁ ∈ incidentEdges H v := ⟨hd₁.1, by rw [hd₁eq]; simp⟩
    have hd₂v : d₂ ∈ incidentEdges H v := ⟨hd₂.1, by rw [hd₂eq]; simp⟩
    have he₃v : e₃ ∈ incidentEdges H v := ⟨he₃.1, hve₃⟩
    have hsubinc : ({d₁, d₂, e₃} : Set (Sym2 (Fin n))) ⊆ incidentEdges H v := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hc : ({d₁, d₂, e₃} : Set (Sym2 (Fin n))).ncard = 3 :=
      Set.ncard_eq_three.mpr
        ⟨d₁, d₂, e₃, hd₁d₂, he₃d₁ne.symm, he₃d₂ne.symm, rfl⟩
    have hle := Set.ncard_le_ncard hsubinc (Set.toFinite _)
    rw [hc, incidentEdges_ncard, hvdeg] at hle
    omega
  have disjoint_pair {a c : Fin n} {e : Sym2 (Fin n)} (ha : a ∉ e) (hc : c ∉ e) :
      DisjointEdges e s(a, c) := by
    intro x hx
    rcases Sym2.mem_iff.mp hx.2 with h | h
    · exact ha (h ▸ hx.1)
    · exact hc (h ▸ hx.1)
  have he₃d₂ : DisjointEdges e₃ d₂ := by rw [hd₂eq]; exact disjoint_pair hb₂e₃ hve₃
  have he₃f₂ : DisjointEdges e₃ f₂ := hsymm hf₂dis
  have he₃f₁ : DisjointEdges e₃ f₁ := hsymm hf₁dis
  have he₃d₁ : DisjointEdges e₃ d₁ := by rw [hd₁eq]; exact disjoint_pair hb₁e₃ hve₃
  have he₃m₁ : MeetEdges e₃ e₁ := by
    unfold MeetEdges DisjointEdges
    push Not
    exact ⟨b, he₃.2, he₁.2⟩
  have he₃m₂ : MeetEdges e₃ e₂ := by
    unfold MeetEdges DisjointEdges
    push Not
    exact ⟨b, he₃.2, he₂.2⟩
  have hB₃two : 2 ≤ trackLength B₃ := by
    by_contra hlt
    have hone : trackLength B₃ = 1 := by omega
    have hset := trackEdges_eq_singleton_of_length_one hfrom₃ hone
    have heq : e₃ = s(b, b₃) := by
      rw [hset] at he₃B₃
      exact Set.mem_singleton_iff.mp he₃B₃
    have hbb₃A : H.Adj b b₃ := by
      apply H.mem_edgeSet.mp
      rw [← heq]
      exact he₃.1
    exact no_triangle_of_bipartite hsub.2 hbb₁A hb₁uA hbb₃A
  exact outcome_of_last_edge_of_B₃ hYmajor hQ hQY hy hQeven hf₁X hf₂X hd₁ hd₁X hd₂ hd₂X hd₁eq hd₂eq
    hv₁ hv₂ hvdeg he₁ he₁X he₂ he₂X he₃ he₃ne₁ he₃ne₂ hB₃ hfrom₃ hb₁V hb₂V hbb₁ hbb₂ hbb₃ hb₁b₂
    hb₁b₃ hb₂b₃ he₁eq he₂eq hXE he₃X hvb hJiso hdegapp hf₁eq hf₂eq huv hd₁d₂ he₃d₁ne he₃d₂ne
    disjoint_pair he₃d₂ he₃f₂ he₃f₁ he₃d₁ he₃m₁ he₃m₂ hB₃two

/-- If the common end `v` of `d₁` and `d₂` has degree two, then `MajorAttachmentOutcome` holds. In
this case `J` is `K₄` and the complement has an overshadowed appearance. -/
theorem majorAttachmentOutcome_of_degree_two_junction
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ d₁ d₂ : Sym2 (Fin n)) (u v : Fin n)
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₁b : b₁ ∈ f₁)
    (hf₁e : ¬ MeetEdges f₁ e₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂b : b₂ ∈ f₂)
    (hf₂e : ¬ MeetEdges f₂ e₃)
    (hf₁ne : f₁ ≠ s(b₁, b₂)) (hf₂ne : f₂ ≠ s(b₁, b₂))
    (hd₁ : d₁ ∈ incidentEdges H b₁) (hd₁X : d₁ ∈ extraEdges G H K φ Y y₂)
    (hd₂ : d₂ ∈ incidentEdges H b₂) (hd₂X : d₂ ∈ extraEdges G H K φ Y y₁)
    (hf₁eq : f₁ = s(b₁, u)) (hf₂eq : f₂ = s(b₂, u))
    (hd₁eq : d₁ = s(b₁, v)) (hd₂eq : d₂ = s(b₂, v))
    (hu₁ : u ≠ b₁) (hu₂ : u ≠ b₂) (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂)
    (huv : u ≠ v) (hvdeg : (H.neighborSet v).ncard = 2) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  rcases hbc with ⟨hbV, hnon, he₁, he₁X, he₂, he₂X, he₃, he₃ne₁, he₃ne₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  have hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ :=
    ⟨hbV, hnon, he₁, he₁X, he₂, he₂X, he₃, he₃ne₁, he₃ne₂,
      hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
      hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc'
  obtain ⟨htri₁, htri₂, hB₁one, hB₂one⟩ :=
    triads_and_short_branches_of_junction G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' f₁ f₂
      hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hf₁ne hf₂ne
  obtain ⟨hb₁deg, -, -, -⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₁ htri₁
  obtain ⟨hb₂deg, -, -, -⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ htri₂
  have he₁eq : e₁ = s(b, b₁) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁one] at he₁B₁
    exact Set.mem_singleton_iff.mp he₁B₁
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂one] at he₂B₂
    exact Set.mem_singleton_iff.mp he₂B₂
  obtain ⟨hXE, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁ he₁X he₂ he₂X he₃
      he₃ne₁ he₃ne₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hf₁dis : DisjointEdges f₁ e₃ := by
    unfold MeetEdges at hf₁e
    exact Classical.byContradiction hf₁e
  have hf₂dis : DisjointEdges f₂ e₃ := by
    unfold MeetEdges at hf₂e
    exact Classical.byContradiction hf₂e
  have hub : u ≠ b := by
    intro hub
    have heq : f₁ = e₁ := by rw [hf₁eq, hub, he₁eq, Sym2.eq_swap]
    exact (Set.disjoint_left.mp hXX₁ hf₁X) (heq ▸ he₁X)
  have hvb : v ≠ b := by
    intro hvb
    have heq : d₁ = e₁ := by rw [hd₁eq, hvb, he₁eq, Sym2.eq_swap]
    exact (Set.disjoint_left.mp hX₁X₂ he₁X) (by rw [← heq]; exact hd₁X)
  have hbb₁A : H.Adj b b₁ := by
    apply H.mem_edgeSet.mp
    rw [← he₁eq]
    exact he₁.1
  have hbb₂A : H.Adj b b₂ := by
    apply H.mem_edgeSet.mp
    rw [← he₂eq]
    exact he₂.1
  have hb₁uA : H.Adj b₁ u := by
    apply H.mem_edgeSet.mp
    rw [← hf₁eq]
    exact hXE hf₁X
  have hub₂A : H.Adj u b₂ := by
    apply H.mem_edgeSet.mp
    rw [Sym2.eq_swap, ← hf₂eq]
    exact hXE hf₂X
  have hb₁vA : H.Adj b₁ v := by
    apply H.mem_edgeSet.mp
    rw [← hd₁eq]
    exact hd₁.1
  have hvb₂A : H.Adj v b₂ := by
    apply H.mem_edgeSet.mp
    rw [Sym2.eq_swap, ← hd₂eq]
    exact hd₂.1
  obtain ⟨hub₃, hJiso, hdegapp⟩ := k4_of_degree_two_junction J hJ H hsub.1
    hbV hb₁V hb₂V hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂
    hb₁b₃ hb₂b₃ hub hu₁ hu₂ hv₁ hv₂ huv hbb₁A hbb₂A hb₁uA hub₂A
    hb₁vA hvb₂A hb₁deg hb₂deg hvdeg
  subst u
  exact outcome_of_k4_junction hsub hYmajor hQ hQY hy hQeven hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hd₁ hd₁X
    hd₂ hd₂X hd₁eq hd₂eq hv₁ hv₂ hvdeg he₁ he₁X he₂ he₂X he₃ he₃ne₁ he₃ne₂ hB₃ he₃B₃ hfrom₃ hbc'
    hB₃pos hb₁V hb₂V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ he₁eq he₂eq hXE hX₁X₂ he₃X hf₁dis hf₂dis hvb
    hbb₁A hJiso hdegapp hf₁eq hf₂eq huv hb₁uA

end PaperLib.PerfectGraph
