/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchExtensionSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeIndexedIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ThetaBranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.AddBranch
import Mathlib.Tactic.TypeStar

/-!
# Replacing an edge of `L(K₃,₃)` by an antipath

This file builds an overshadowed appearance of `K₃,₃` in the complement. It starts from nine
vertices that induce `L(K₃,₃)` and an even antipath attached in the right way. It is used in the
`K₃,₃` case of the major attachment theorem.

## Main results

* `rook_path_replacement`: a branch of length one gives the second outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Characterize edges of `rookTheta` incident to a vertex via their images under `φ₀`. -/
private theorem rookTheta_incident_iff {V : Type*} {G : SimpleGraph V} {K₀ : Set V}
    {φ₀ : rookTheta.lineGraph ≃g Gᶜ.induce K₀} {w8 : Fin 8 → V}
    (hw8inj : Function.Injective w8) (hφ₀ : ∀ k : Fin 8, (↑(φ₀ (rookEdge k)) : V) = w8 k)
    (c : Fin 6) (k₁ k₂ : Fin 8)
    (hmem : ∀ k : Fin 8, c ∈ (rookEdge k : Sym2 (Fin 6)) ↔ k = k₁ ∨ k = k₂)
    (e : rookTheta.edgeSet) :
    c ∈ (e : Sym2 (Fin 6)) ↔ ((↑(φ₀ e) : V) = w8 k₁ ∨ (↑(φ₀ e) : V) = w8 k₂) := by
  obtain ⟨k, rfl⟩ := rookEdge_bijective.2 e
  rw [hφ₀ k, hmem k]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (hw8inj h)
    · exact Or.inr (hw8inj h)

/-- An even-length antipath between distinct vertices has odd length at least three. -/
private theorem three_le_length_and_mod_of_even_antipath {V : Type*} {G : SimpleGraph V}
    {Q : List V} {y₁ y₂ : V} (hQ : IsAntipathFrom G Q y₁ y₂) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q)) : 3 ≤ Q.length ∧ Q.length % 2 = 1 := by
  have hQlen2 : 2 ≤ Q.length := by
    have hpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
    by_contra hnot
    have hlen : Q.length = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hh := hQ.head?_eq
    have hl := hQ.getLast?_eq
    simp only [List.head?_cons, List.getLast?_singleton] at hh hl
    exact hy ((Option.some.inj hh).symm.trans (Option.some.inj hl))
  rw [Nat.even_iff] at hQeven
  simp only [pathLength] at hQeven
  exact ⟨by omega, by omega⟩

/-- The branch extension of `rookTheta` along an odd path of length at least three gives a branch
and an appearance of `K₃,₃` in `Gᶜ`. -/
private theorem isBranch_and_isAppearance_rookTheta_extension {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K' : Set V}
    {ρ : Fin 6 → Fin n} {p : List (Fin n)}
    (hext : IsBranchExtension rookTheta 3 1 H ρ p)
    (hpOdd : Odd (trackLength p)) (hp3 : 3 ≤ p.length)
    (ψ : H.lineGraph ≃g Gᶜ.induce K') :
    IsBranch H p ∧ IsAppearance Gᶜ (completeBipartiteGraph (Fin 3) (Fin 3)) H K' := by
  have hb3 : ρ 3 ∈ branchVertices H :=
    end_mem_branchVertices hext hp3 (by decide : (0 : Fin 6) ≠ 2)
      rookTheta_adj_three_zero rookTheta_adj_three_two
  have hb1 : ρ 1 ∈ branchVertices H :=
    end_mem_branchVertices (reverse_extension hext) (by simpa using hp3)
      (by decide : (4 : Fin 6) ≠ 5) rookTheta_adj_one_four rookTheta_adj_one_five
  have hpBranch : IsBranch H p := by
    have hnb := interior_not_branchVertex hext
    obtain ⟨hρ, _, hpfrom, _, _, _, _⟩ := hext
    exact isBranch_of_ends_branch hpfrom (fun h => (by decide : (3 : Fin 6) ≠ 1) (hρ h))
      hnb hb3 hb1
  have hbip : H.IsBipartite :=
    bipartite_of_odd_extension rookColoring rookColoring_three rookColoring_one hext hpOdd
  have hsubd0 : IsSubdivision (rookTheta ⊔ SimpleGraph.edge (3 : Fin 6) 1) H :=
    subdivision_of_extension rookTheta 3 1 (by decide) rookTheta_not_adj H ρ p hext
  rw [rookTheta_sup_edge] at hsubd0
  obtain ⟨σ⟩ := k33Six_iso
  exact ⟨hpBranch, ⟨isSubdivision_of_iso_base σ hsubd0, hbip⟩, ⟨ψ⟩⟩

/-- An edge of a `rookTheta` branch extension incident to `ρ c` and not adjacent to `a` in `Gᶜ`
must lie on the added track `p`. -/
private theorem mem_trackEdges_of_not_adj_rookTheta {V : Type*} {G : SimpleGraph V}
    {K₀ K' : Set V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {φ₀ : rookTheta.lineGraph ≃g Gᶜ.induce K₀} {w8 : Fin 8 → V}
    (hφ₀ : ∀ k : Fin 8, (↑(φ₀ (rookEdge k)) : V) = w8 k)
    {ρ : Fin 6 → Fin n} (hρ : Function.Injective ρ) {p : List (Fin n)}
    (hpedges : H.edgeSet = Sym2.map ρ '' rookTheta.edgeSet ∪ trackEdges p)
    {ψ : H.lineGraph ≃g Gᶜ.induce K'}
    (hold : ∀ (e₀ : rookTheta.edgeSet) (he : Sym2.map ρ (e₀ : Sym2 (Fin 6)) ∈ H.edgeSet),
      (↑(ψ ⟨Sym2.map ρ (e₀ : Sym2 (Fin 6)), he⟩) : V) = (↑(φ₀ e₀) : V))
    {a : V} (c : Fin 6) (k l : Fin 8)
    (hstar : ∀ e : rookTheta.edgeSet, c ∈ (e : Sym2 (Fin 6)) → e = rookEdge k ∨ e = rookEdge l)
    (hak : Gᶜ.Adj a (w8 k)) (hal : Gᶜ.Adj a (w8 l))
    {e : Sym2 (Fin n)}
    (he : e ∈ incidentEdges H (ρ c) \
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, Gᶜ.Adj a (↑(ψ ⟨e, he⟩) : V)}) :
    e ∈ trackEdges p := by
  rcases he with ⟨⟨heE, heInc⟩, heNot⟩
  have heEdge := heE
  rw [hpedges] at heEdge
  rcases heEdge with ⟨e₀, he₀, hemapEq⟩ | hep
  · exfalso
    have hmem : c ∈ e₀ := by
      have hinc : ρ c ∈ Sym2.map ρ e₀ := by rw [hemapEq]; exact heInc
      obtain ⟨d, hd, hdρ⟩ := Sym2.mem_map.mp hinc
      rwa [hρ hdρ] at hd
    have heMap : Sym2.map ρ e₀ ∈ H.edgeSet := by rw [hemapEq]; exact heE
    have hedgeEq :
        (⟨Sym2.map ρ ((⟨e₀, he₀⟩ : rookTheta.edgeSet) : Sym2 (Fin 6)), heMap⟩ : H.edgeSet) =
          ⟨e, heE⟩ := Subtype.ext hemapEq
    apply heNot
    refine ⟨heE, ?_⟩
    rcases hstar ⟨e₀, he₀⟩ hmem with hidx | hidx
    · have hlab : (↑(ψ ⟨e, heE⟩) : V) = w8 k := by
        rw [← hedgeEq, hold ⟨e₀, he₀⟩ heMap, hidx, hφ₀ k]
      rwa [hlab]
    · have hlab : (↑(ψ ⟨e, heE⟩) : V) = w8 l := by
        rw [← hedgeEq, hold ⟨e₀, he₀⟩ heMap, hidx, hφ₀ l]
      rwa [hlab]
  · exact hep

/-- Let nine vertices of `G` induce `L(K₃,₃)` and let `Q` be an even antipath outside them, attached
as in the hypotheses. Then `Gᶜ` has an overshadowed appearance of `K₃,₃`. In the complement the nine
vertices again induce `L(K₃,₃)`, and the antipath replaces the edge at one cell. -/
theorem rook_path_replacement
    {V : Type*} (G : SimpleGraph V)
    (w : Fin 3 × Fin 3 → V) (hwinj : Function.Injective w)
    (hrel : ∀ i j, G.Adj (w i) (w j) ↔ rook33.Adj i j)
    (Q : List V) (y₁ y₂ : V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hy : y₁ ≠ y₂) (hQeven : Even (pathLength Q))
    (hQout : ∀ x ∈ Q, x ∉ Set.range w)
    (hattach : ∀ x ∈ Q, ∀ i : Fin 3 × Fin 3, i ≠ (2, 2) →
      (Gᶜ.Adj x (w i) ↔
        (x = y₁ ∧ (i = (0, 0) ∨ i = (1, 1))) ∨
        (x = y₂ ∧ (i = (0, 1) ∨ i = (1, 0))))) :
    ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
        (φ' : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (completeBipartiteGraph (Fin 3) (Fin 3)) H' K' ∧
        IsOvershadowedAppearance Gᶜ H' K' φ' := by
  classical
  have hcompl : ∀ i j, Gᶜ.Adj (w i) (w j) ↔ rook33ᶜ.Adj i j := by
    intro i j
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, hrel]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h]), h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun h => h1 (hwinj h), h2⟩⟩
  set w8 : Fin 8 → V := fun k => w (rookCell k) with hw8def
  have hw8inj : Function.Injective w8 := fun _ _ h => rookCell_injective (hwinj h)
  have hrel8 : ∀ k l : Fin 8,
      rookTheta.lineGraph.Adj (rookEdge k) (rookEdge l) ↔ Gᶜ.Adj (w8 k) (w8 l) := fun k l => by
    rw [rookEdge_lineGraph_adj, hcompl]
  set K₀ : Set V := Set.range w8
  set φ₀ : rookTheta.lineGraph ≃g Gᶜ.induce K₀ :=
    lineGraphIsoInduceOfEdgeIndex Gᶜ rookTheta rookEdgeEquiv w8 hw8inj hrel8
  have hφ₀ : ∀ k : Fin 8, (↑(φ₀ (rookEdge k)) : V) = w8 k := fun k =>
    lineGraphIsoInduceOfEdgeIndex_apply_edge Gᶜ rookTheta rookEdgeEquiv w8 hw8inj hrel8 k
  have hy₁Q : y₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
  have hy₂Q : y₂ ∈ Q := List.mem_of_mem_getLast? hQ.getLast?_eq
  have hcell : ∀ k : Fin 8,
      ((rookCell k = ((0 : Fin 3), (0 : Fin 3)) ∨ rookCell k = (1, 1)) ↔ (k = 0 ∨ k = 4)) ∧
      ((rookCell k = ((0 : Fin 3), (1 : Fin 3)) ∨ rookCell k = (1, 0)) ↔ (k = 1 ∨ k = 3)) := by
    decide
  have hatt : ∀ x ∈ Q, ∀ k : Fin 8, (Gᶜ.Adj x (w8 k) ↔
      (x = y₁ ∧ (k = 0 ∨ k = 4)) ∨ (x = y₂ ∧ (k = 1 ∨ k = 3))) := fun x hx k => by
    rw [hattach x hx (rookCell k) (rookCell_ne_two_two k), (hcell k).1, (hcell k).2]
  have hy₁0 : Gᶜ.Adj y₁ (w8 0) := (hatt y₁ hy₁Q 0).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hy₁4 : Gᶜ.Adj y₁ (w8 4) := (hatt y₁ hy₁Q 4).2 (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hy₂1 : Gᶜ.Adj y₂ (w8 1) := (hatt y₂ hy₂Q 1).2 (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hy₂3 : Gᶜ.Adj y₂ (w8 3) := (hatt y₂ hy₂Q 3).2 (Or.inr ⟨rfl, Or.inr rfl⟩)
  have h04 : Gᶜ.Adj (w8 0) (w8 4) := (hcompl _ _).mpr (by decide)
  have h13 : Gᶜ.Adj (w8 1) (w8 3) := (hcompl _ _).mpr (by decide)
  have hQK : ∀ x ∈ Q, x ∈ K₀ᶜ := fun x hx ⟨k, hk⟩ => hQout x hx ⟨rookCell k, hk⟩
  have hother : ∀ x ∈ Q, ∀ k ∈ K₀, Gᶜ.Adj x k →
      (x = y₁ ∧ (k = w8 0 ∨ k = w8 4)) ∨ (x = y₂ ∧ (k = w8 1 ∨ k = w8 3)) := by
    rintro x hx k ⟨j, rfl⟩ hxk
    rcases (hatt x hx j).1 hxk with ⟨hxy, rfl | rfl⟩ | ⟨hxy, rfl | rfl⟩
    · exact Or.inl ⟨hxy, Or.inl rfl⟩
    · exact Or.inl ⟨hxy, Or.inr rfl⟩
    · exact Or.inr ⟨hxy, Or.inl rfl⟩
    · exact Or.inr ⟨hxy, Or.inr rfl⟩
  have hzinc := rookTheta_incident_iff hw8inj hφ₀ 3 0 4 rookEdge_mem_three
  have hz'inc := rookTheta_incident_iff hw8inj hφ₀ 1 1 3 rookEdge_mem_one
  obtain ⟨H, ρ, p, -, hext, hplen⟩ :=
    exists_thetaBranchExtension Gᶜ K₀ 6 rookTheta φ₀ 3 1 (by decide) rookTheta_not_adj
      Q y₁ y₂ (w8 0) (w8 4) (w8 1) (w8 3) hQ hQK
      hy₁0 hy₁4 hy₂1 hy₂3 hother hzinc hz'inc
  obtain ⟨ψ, hold, -⟩ :=
    exists_thetaBranchExtension_labelled_iso Gᶜ K₀ 6 rookTheta φ₀ 3 1 rookTheta_not_adj
      Q y₁ y₂ (w8 0) (w8 4) (w8 1) (w8 3) hQ hQK hy₁0 hy₁4 hy₂1 hy₂3 hother hzinc hz'inc
      (6 + (Q.length - 1)) H ρ p hext hplen
  obtain ⟨hQlen3, hQmod⟩ := three_le_length_and_mod_of_even_antipath hQ hy hQeven
  have hpLength : trackLength p = Q.length := by simp only [trackLength]; omega
  have hpOdd : Odd (trackLength p) := by rw [Nat.odd_iff, hpLength]; exact hQmod
  have hpLong : 3 ≤ trackLength p := by rw [hpLength]; exact hQlen3
  obtain ⟨hpBranch, happ⟩ := isBranch_and_isAppearance_rookTheta_extension hext hpOdd (by omega) ψ
  set a : V := w (2, 2)
  have ha : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 → Gᶜ.Adj a (w8 k) := by
    intro k hk
    rw [hcompl]
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hρ, _, hpfrom, hp2, _, _, hpedges⟩ := hext
  refine ⟨6 + (Q.length - 1), H, K₀ ∪ {x : V | x ∈ Q}, ψ, happ,
    p, ρ 3, ρ 1, hpBranch, hpfrom, hpOdd, hpLong, a, ?_, ?_⟩
  · intro e he f hf
    have h1 := trackEdge_at_head hpfrom hp2 (mem_trackEdges_of_not_adj_rookTheta hφ₀ hρ hpedges
      hold 3 0 4 rookTheta_edge_incident_three (ha 0 (by decide)) (ha 4 (by decide)) he) he.1.2
    have h2 := trackEdge_at_head hpfrom hp2 (mem_trackEdges_of_not_adj_rookTheta hφ₀ hρ hpedges
      hold 3 0 4 rookTheta_edge_incident_three (ha 0 (by decide)) (ha 4 (by decide)) hf) hf.1.2
    exact h1.trans h2.symm
  · intro e he f hf
    have h1 := trackEdge_at_last hpfrom hp2 (mem_trackEdges_of_not_adj_rookTheta hφ₀ hρ hpedges
      hold 1 1 3 rookTheta_edge_incident_one (ha 1 (by decide)) (ha 3 (by decide)) he) he.1.2
    have h2 := trackEdge_at_last hpfrom hp2 (mem_trackEdges_of_not_adj_rookTheta hφ₀ hρ hpedges
      hold 1 1 3 rookTheta_edge_incident_one (ha 1 (by decide)) (ha 3 (by decide)) hf) hf.1.2
    exact h1.trans h2.symm

end PaperLib.PerfectGraph
