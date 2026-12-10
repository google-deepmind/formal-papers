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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Degree
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar

/-!
# A path between two cliques of an appearance

Let `L(H)` be an appearance of `K₄` in a Berge graph `G`, carried by the set `K`. For a vertex `c`
of `H`, write `N c` for the clique of vertices of `K` that carry the edges of `H` at `c`. This file
treats the first outcome of the result on paths with nonlocal attachments. There the ends of a path
are complete to `N d₁` and `N d₂`, for two vertices `d₁, d₂` on no common branch, and the path has
no other edges to `K`. Such a path gives an appearance of a `K₄`-enlargement. First, the path avoids
`K`. Every vertex of `K` has a neighbour in `K`, so a vertex of `K` on the path would be an end of
it that is complete to some `N c`. Then it would be adjacent to itself, or `H` would have a
triangle. The construction is the one used for nonlocal attachment paths in general. Its proof that
the new appearance is nondegenerate is dropped, because here the old appearance may be degenerate.

## Main results

* `exists_enlargement_of_clique_attachment_path`: an enlargement appears

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every element of `Sym2` is a pair. -/
private theorem sym2_pair {W : Type*} (e : Sym2 W) : ∃ a b : W, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- A path whose only edges to `K` are from its ends to two cliques `N d₁, N d₂` is disjoint from
`K`. -/
private theorem path_disjoint {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K) (N : Fin n → Set V)
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p₁ p₂ : V) (d₁ d₂ : Fin n)
    (h₁ : ∀ x ∈ N d₁, G.Adj p₁ x) (h₂ : ∀ x ∈ N d₂, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N d₁) ∨ (x = p₂ ∧ y ∈ N d₂)) :
    ∀ x ∈ P, x ∉ K := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨col⟩ := happ.isBipartiteSubdivision.2
  have hdeg2 : ∀ w : Fin n, 2 ≤ (H.neighborSet w).ncard := fun w =>
    two_le_degree_of_isSubdivision k4_three_connected
      happ.isBipartiteSubdivision.1 w
  -- two distinct neighbours of any vertex
  have htwo : ∀ w : Fin n, ∃ u₁ u₂ : Fin n, H.Adj w u₁ ∧ H.Adj w u₂ ∧ u₁ ≠ u₂ := by
    intro w
    have hnt : (H.neighborSet w).Nontrivial := by
      rw [← Set.one_lt_ncard_iff_nontrivial]
      have := hdeg2 w; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hnt
    exact ⟨u₁, u₂, hu₁, hu₂, hne⟩
  -- adjacency in `G` between two vertices of `K` is adjacency in `L(H)`
  have hadjK : ∀ a b : H.edgeSet,
      G.Adj (↑(phi a) : V) (↑(phi b) : V) ↔ H.lineGraph.Adj a b := by
    intro a b
    constructor
    · intro h
      exact phi.map_adj_iff.mp h
    · intro h
      exact phi.map_adj_iff.mpr h
  -- a vertex of `K` cannot see every edge of `H` at a vertex `c`
  have hA : ∀ (c : Fin n) (v : V) (hv : v ∈ K), (∀ x ∈ N c, G.Adj v x) → False := by
    intro c v hv hall
    have hphi : (↑(phi (phi.symm ⟨v, hv⟩)) : V) = v := by simp
    have hmemN : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c ∈ e →
        (↑(phi ⟨e, he⟩) : V) ∈ N c := by
      intro e he hce
      rw [hN c]
      exact ⟨e, he, ⟨he, hce⟩, rfl⟩
    by_cases hc : c ∈ ((phi.symm ⟨v, hv⟩ : H.edgeSet) : Sym2 (Fin n))
    · have hvN : v ∈ N c := by
        have := hmemN _ (phi.symm ⟨v, hv⟩).2 hc
        rwa [Subtype.coe_eta, hphi] at this
      exact G.irrefl (hall v hvN)
    · have key : ∀ w : Fin n, H.Adj c w →
          w ∈ ((phi.symm ⟨v, hv⟩ : H.edgeSet) : Sym2 (Fin n)) := by
        intro w hcw
        have hedge : s(c, w) ∈ H.edgeSet := hcw
        have hadj : G.Adj v (↑(phi ⟨s(c, w), hedge⟩) : V) :=
          hall _ (hmemN _ hedge (by simp))
        rw [← hphi] at hadj
        have hl := (hadjK _ _).mp hadj
        rw [← SimpleGraph.mem_neighborSet, mem_lineGraph_neighborSet_iff] at hl
        obtain ⟨-, z, hz1, hz2⟩ := hl
        have : z = c ∨ z = w := by simpa using hz2
        rcases this with rfl | rfl
        · exact absurd hz1 hc
        · exact hz1
      obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := htwo c
      have hm : ((phi.symm ⟨v, hv⟩ : H.edgeSet) : Sym2 (Fin n)) = s(u₁, u₂) :=
        (Sym2.mem_and_mem_iff hne).mp ⟨key u₁ hu₁, key u₂ hu₂⟩
      have hadj12 : H.Adj u₁ u₂ := by
        have := (phi.symm ⟨v, hv⟩ : H.edgeSet).2
        rwa [hm] at this
      have c1 : col c ≠ col u₁ := col.valid hu₁
      have c2 : col c ≠ col u₂ := col.valid hu₂
      have c3 : col u₁ ≠ col u₂ := col.valid hadj12
      have : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
      exact this _ _ _ c1 c2 c3
  -- every vertex of `K` has a neighbour in `K`
  have hnbr : ∀ (v : V) (hv : v ∈ K), ∃ y ∈ K, G.Adj v y := by
    intro v hv
    obtain ⟨a, b, hab⟩ := sym2_pair ((phi.symm ⟨v, hv⟩ : H.edgeSet) : Sym2 (Fin n))
    have habE : s(a, b) ∈ H.edgeSet := by
      have := (phi.symm ⟨v, hv⟩ : H.edgeSet).2
      rwa [hab] at this
    obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := htwo a
    have hex : ∃ u : Fin n, H.Adj a u ∧ u ≠ b := by
      by_cases h : u₁ = b
      · exact ⟨u₂, hu₂, by rw [← h]; exact hne.symm⟩
      · exact ⟨u₁, hu₁, h⟩
    obtain ⟨u, hu, hub⟩ := hex
    have huE : s(a, u) ∈ H.edgeSet := hu
    have hadj : H.lineGraph.Adj (phi.symm ⟨v, hv⟩) ⟨s(a, u), huE⟩ := by
      rw [← SimpleGraph.mem_neighborSet, mem_lineGraph_neighborSet_iff]
      refine ⟨?_, a, by rw [hab]; simp, by simp⟩
      intro hcon
      have : s(a, u) = s(a, b) := by rw [← hab]; exact congrArg Subtype.val hcon
      exact hub (Sym2.congr_right.mp this)
    have hG := (hadjK _ _).mpr hadj
    have hphi : (↑(phi (phi.symm ⟨v, hv⟩)) : V) = v := by simp
    rw [hphi] at hG
    exact ⟨_, (phi ⟨s(a, u), huE⟩).2, hG⟩
  intro x hx hxK
  obtain ⟨y, hyK, hadj⟩ := hnbr x hxK
  rcases hno x hx y hyK hadj with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hA d₁ x hxK h₁
  · exact hA d₂ x hxK h₂

/-- Let `L(H)` be an appearance of `K₄` in a Berge graph `G`, given by `φ`, and let `N c` be the set
of vertices of `K` that carry the edges of `H` at `c`. Let `P` be a path from `p₁` to `p₂`, and let
`d₁, d₂` be vertices of `H` that lie on no common branch. Suppose `p₁` is complete to `N d₁`, `p₂`
is complete to `N d₂`, and these are the only edges between `P` and `K`. Then some `K₄`-enlargement
appears in `G`. -/
theorem exists_enlargement_of_clique_attachment_path {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K) (N : Fin n → Set V)
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂)
    (d₁ d₂ : Fin n)
    (hnb : ¬ ∃ q, IsBranch H q ∧ d₁ ∈ q ∧ d₂ ∈ q)
    (h₁ : ∀ x ∈ N d₁, G.Adj p₁ x) (h₂ : ∀ x ∈ N d₂, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N d₁) ∨ (x = p₂ ∧ y ∈ N d₂)) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ Appears G J' := by
  have := Fintype.ofFinite V
  classical
  have hPK := path_disjoint G H K phi happ N hN P p₁ p₂ d₁ d₂ h₁ h₂ hno
  have hc :=
    ne_and_not_adj_of_no_common_branch
      (⊤ : SimpleGraph (Fin 4)) k4_three_connected H happ.isBipartiteSubdivision.1 d₁ d₂ hnb
  have h₁' : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), d₁ ∈ e →
      G.Adj p₁ (↑(phi ⟨e, he⟩) : V) := by
    intro e he hce
    exact h₁ _ (by rw [hN d₁]; exact ⟨e, he, ⟨he, hce⟩, rfl⟩)
  have h₂' : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), d₂ ∈ e →
      G.Adj p₂ (↑(phi ⟨e, he⟩) : V) := by
    intro e he hce
    exact h₂ _ (by rw [hN d₂]; exact ⟨e, he, ⟨he, hce⟩, rfl⟩)
  have hno' : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), d₁ ∈ e ∧
        y = (↑(phi ⟨e, he⟩) : V)) ∨
      (x = p₂ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), d₂ ∈ e ∧
        y = (↑(phi ⟨e, he⟩) : V)) := by
    intro x hx y hy hxy
    rcases hno x hx y hy hxy with h | h
    · refine Or.inl ⟨h.1, ?_⟩
      rw [hN d₁] at h
      obtain ⟨e, he, hinc, hval⟩ := h.2
      exact ⟨e, he, hinc.2, hval⟩
    · refine Or.inr ⟨h.1, ?_⟩
      rw [hN d₂] at h
      obtain ⟨e, he, hinc, hval⟩ := h.2
      exact ⟨e, he, hinc.2, hval⟩
  obtain ⟨D, qq, psi, hext, -⟩ :=
    exists_branchExtension_lineGraph_iso
      G H K phi P p₁ p₂ hP hPK d₁ d₂ hc.1 hc.2 h₁' h₂' hno'
  obtain ⟨m, J', henl, hDsub, -⟩ :=
    exists_enlargement_of_branchExtension
      (⊤ : SimpleGraph (Fin 4)) k4_three_connected H happ.isBipartiteSubdivision.1 d₁ d₂ hnb
      D Sum.inl qq hext
  have hbip : D.IsBipartite :=
    isBipartite_of_branchExtension
      G hG (⊤ : SimpleGraph (Fin 4)) k4_three_connected H happ.isBipartiteSubdivision d₁ d₂ hnb
      D Sum.inl qq hext (K ∪ {x : V | x ∈ P}) psi
  let ee := Fintype.equivFin (Fin n ⊕ Fin (P.length - 1))
  let H' : SimpleGraph (Fin (Fintype.card (Fin n ⊕ Fin (P.length - 1)))) :=
    D.map ee.toEmbedding
  let θ : D ≃g H' := SimpleGraph.Iso.map ee D
  refine ⟨m, J', henl, Fintype.card (Fin n ⊕ Fin (P.length - 1)), H',
    K ∪ {x : V | x ∈ P}, ⟨?_, ?_⟩, ?_⟩
  · exact isSubdivision_of_iso θ hDsub
  · exact SimpleGraph.Colorable.of_hom θ.symm.toHom hbip
  · exact ⟨θ.lineGraph.symm.trans psi⟩

end PaperLib.PerfectGraph
