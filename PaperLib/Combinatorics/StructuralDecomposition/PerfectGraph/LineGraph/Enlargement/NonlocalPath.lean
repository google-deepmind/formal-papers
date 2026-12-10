/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar

/-!
# An enlargement from a nonlocal attachment path

Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph `G`, and let `P` be a path
outside it whose ends are complete to the edges of `H` at two vertices `c₁` and `c₂` that lie on no
common branch. This file shows that some enlargement `J'` of `J` has a nondegenerate appearance in
`G`. It is the main result of this directory and is used in the proofs about overshadowed
appearances and line graphs.

## Main results

* `exists_enlargement_of_nonlocal_attachment_path`: the enlargement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

private theorem nondegenerateAppearance_map {A B X : Type*} {J : SimpleGraph X}
    {H : SimpleGraph A} {H' : SimpleGraph B} (ψ : H ≃g H')
    (h : NondegenerateAppearance J H) : NondegenerateAppearance J H' := by
  intro hdeg
  apply h
  rcases hdeg with ⟨hk4, hd⟩ | ⟨hnk4, hk33, ⟨iso⟩⟩
  · exact Or.inl ⟨hk4,
      degenerateK4Appearance_of_iso ψ.symm hd⟩
  · exact Or.inr ⟨hnk4, hk33, ⟨ψ.trans iso⟩⟩

/-- Let `G` be Berge, `J` 3-connected, and `L(H)` an appearance of `J` in `G` with vertex set `K`.
Let `P` be a path off `K` whose only attachments in `K` are the edges of `H` at `c₁`, all adjacent
to the end `p₁`, and the edges at `c₂`, all adjacent to the end `p₂`, where `c₁` and `c₂` lie on no
common branch. If the appearance is nondegenerate whenever `J` is `K₄`, then some enlargement `J'`
of `J` has a nondegenerate appearance in `G`. -/
theorem exists_enlargement_of_nonlocal_attachment_path {V : Type*} [Finite V]
    {U : Type*} [Finite U] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U)
    (hJ : IsKConnected J 3) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (happ : IsAppearance G J H K) (φ : H.lineGraph ≃g G.induce K)
    (Nc : Fin n → Set V)
    (hN : ∀ c : Fin n, Nc c = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K)
    (c₁ c₂ : Fin n) (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (h₁ : ∀ x ∈ Nc c₁, G.Adj p₁ x) (h₂ : ∀ x ∈ Nc c₂, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ Nc c₁) ∨ (x = p₂ ∧ y ∈ Nc c₂))
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H' := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hc :=
    ne_and_not_adj_of_no_common_branch
      J hJ H happ.isBipartiteSubdivision.1 c₁ c₂ hnb
  have h₁' : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c₁ ∈ e →
      G.Adj p₁ (↑(φ ⟨e, he⟩) : V) := by
    intro e he hce
    apply h₁
    rw [hN c₁]
    exact ⟨e, he, ⟨he, hce⟩, rfl⟩
  have h₂' : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c₂ ∈ e →
      G.Adj p₂ (↑(φ ⟨e, he⟩) : V) := by
    intro e he hce
    apply h₂
    rw [hN c₂]
    exact ⟨e, he, ⟨he, hce⟩, rfl⟩
  have hno' : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c₁ ∈ e ∧
        y = (↑(φ ⟨e, he⟩) : V)) ∨
      (x = p₂ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c₂ ∈ e ∧
        y = (↑(φ ⟨e, he⟩) : V)) := by
    intro x hx y hy hxy
    rcases hno x hx y hy hxy with h | h
    · left
      refine ⟨h.1, ?_⟩
      rw [hN c₁] at h
      obtain ⟨e, he, hinc, hval⟩ := h.2
      exact ⟨e, he, hinc.2, hval⟩
    · right
      refine ⟨h.1, ?_⟩
      rw [hN c₂] at h
      obtain ⟨e, he, hinc, hval⟩ := h.2
      exact ⟨e, he, hinc.2, hval⟩
  obtain ⟨D, q, ψ, hext, hqlen, -, -⟩ :=
    exists_branchExtension_lineGraph_iso
      G H K φ P p₁ p₂ hP hPK c₁ c₂ hc.1 hc.2 h₁' h₂' hno'
  obtain ⟨m, J', henl, hDsub, hclass⟩ :=
    exists_enlargement_of_branchExtension
      J hJ H happ.isBipartiteSubdivision.1 c₁ c₂ hnb D Sum.inl q hext
  have hbip : D.IsBipartite :=
    isBipartite_of_branchExtension
      G hG J hJ H happ.isBipartiteSubdivision c₁ c₂ hnb D Sum.inl q hext
        (K ∪ {x : V | x ∈ P}) ψ
  have hnondeg : NondegenerateAppearance J' D :=
    nondegenerate_of_branchExtension
      J hJ H happ.isBipartiteSubdivision.1 c₁ c₂ D Sum.inl q hext J' henl hclass hnd
  let e := Fintype.equivFin (Fin n ⊕ Fin (P.length - 1))
  let H' : SimpleGraph (Fin (Fintype.card (Fin n ⊕ Fin (P.length - 1)))) :=
    D.map e.toEmbedding
  let θ : D ≃g H' := SimpleGraph.Iso.map e D
  refine ⟨m, J', henl, Fintype.card (Fin n ⊕ Fin (P.length - 1)), H',
    K ∪ {x : V | x ∈ P}, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact isSubdivision_of_iso θ hDsub
    · exact SimpleGraph.Colorable.of_hom θ.symm.toHom hbip
    · exact ⟨θ.lineGraph.symm.trans ψ⟩
  · exact nondegenerateAppearance_map θ hnondeg

end PaperLib.PerfectGraph
