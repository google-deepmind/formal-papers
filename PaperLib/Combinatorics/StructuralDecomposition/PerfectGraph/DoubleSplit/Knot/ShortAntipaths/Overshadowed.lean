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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.SixBranches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Degree
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.AddedEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.Colouring
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.EdgeBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An overshadowed appearance from a one-edge branch

Let `L(H)` be an appearance of `K₄` carried by `K`, and let the edge `d₁d₂` of `H` be a branch by
itself, carrying the vertex `x` of `K`. Let `P` be a path of even positive length whose first end is
complete to `N d₁` minus `x`, whose last end is complete to `N d₂` minus `x`, and which has no other
edges to `K` except possibly to `x`. This file shows that `G` has an overshadowed appearance of
`K₄`. Deleting `x` from `K` and adding the vertices of `P` gives the line graph of the graph
obtained from `H` by replacing the edge `d₁d₂` with a track. This track has as many edges as `P` has
vertices. Since `P` has even length, the new branch has odd length at least three, and the new graph
is again bipartite. The vertex `x` misses at most one edge of the new graph at each of `d₁` and
`d₂`, so the new appearance is overshadowed.

## Main results

* `exists_overshadowed_of_even_path_at_edge_branch`: an overshadowed appearance exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The single vertex of a one-edge branch is the vertex carried by that edge. -/
private theorem adj_of_short_branch {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) {N : Fin n → Set V}
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    {d₁ d₂ : Fin n} (hne : d₁ ≠ d₂) {x : V} (h₁ : x ∈ N d₁) (h₂ : x ∈ N d₂) :
    ∃ hadj : H.Adj d₁ d₂, (↑(phi ⟨s(d₁, d₂), hadj⟩) : V) = x := by
  rw [hN d₁] at h₁
  rw [hN d₂] at h₂
  obtain ⟨e, he, ⟨-, hd₁e⟩, hxe⟩ := h₁
  obtain ⟨f, hf, ⟨-, hd₂f⟩, hxf⟩ := h₂
  have hef : e = f := by
    have : phi ⟨e, he⟩ = phi ⟨f, hf⟩ := Subtype.ext (hxe.symm.trans hxf)
    exact congrArg Subtype.val (phi.injective this)
  subst hef
  have hpair : e = s(d₁, d₂) := (Sym2.mem_and_mem_iff hne).mp ⟨hd₁e, hd₂f⟩
  subst hpair
  exact ⟨he, hxe.symm⟩

omit [Fintype V] [DecidableEq V] in
/-- Adjacency in `G` between two vertices of the appearance is adjacency in `L(H)`. -/
private theorem adj_iff {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (a b : H.edgeSet) :
    G.Adj (↑(phi a) : V) (↑(phi b) : V) ↔ H.lineGraph.Adj a b :=
  ⟨fun h => phi.map_adj_iff.mp h, fun h => phi.map_adj_iff.mpr h⟩

/-- Two edges of `H` are adjacent in `L(H)` exactly when they are distinct and meet. -/
private theorem lineGraph_adj_iff' {n : ℕ} {H : SimpleGraph (Fin n)} (a b : H.edgeSet) :
    H.lineGraph.Adj a b ↔ (a ≠ b ∧ ∃ w : Fin n, w ∈ (a : Sym2 (Fin n)) ∧ w ∈ (b : Sym2 (Fin n))) :=
        by
  rw [← SimpleGraph.mem_neighborSet, mem_lineGraph_neighborSet_iff]
  constructor
  · rintro ⟨h, w, h1, h2⟩; exact ⟨h.symm, w, h1, h2⟩
  · rintro ⟨h, w, h1, h2⟩; exact ⟨h.symm, w, h1, h2⟩

omit [Fintype V] [DecidableEq V] in
/-- Membership in the clique `N c` of the appearance, unfolded. -/
private theorem mem_N_iff {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {phi : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (c : Fin n) (v : V) :
    v ∈ N c ↔ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), c ∈ e ∧ v = (↑(phi ⟨e, he⟩) : V) := by
  rw [hN c]
  exact ⟨fun ⟨e, he, hinc, hv⟩ => ⟨e, he, hinc.2, hv⟩,
    fun ⟨e, he, hinc, hv⟩ => ⟨e, he, ⟨he, hinc⟩, hv⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- **A vertex of `K` cannot be complete to `N c \ x` when `c` is a branch-vertex.**

`N c \ x` is the image of the at least two edges of `H` at `c` other than `d₁d₂`; a vertex of
`K` adjacent to all of them would be an edge of `H` containing two distinct neighbours of `c`,
so `H` would have a triangle. -/
private theorem not_complete_of_mem_K [Finite V] {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph
    (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (col : H.Coloring (Fin 2)) {N : Fin n → Set V}
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    {c c' : Fin n} (hdeg : 3 ≤ (H.neighborSet c).ncard) (hcc' : H.Adj c c')
    {x : V} (hx : (↑(phi ⟨s(c, c'), hcc'⟩) : V) = x)
    {v : V} (hv : v ∈ K) (hvx : v ≠ x) (hall : ∀ w ∈ N c \ {x}, G.Adj v w) : False := by
  have := Fintype.ofFinite V
  classical
  set f : H.edgeSet := phi.symm ⟨v, hv⟩ with hf
  have hphif : (↑(phi f) : V) = v := by rw [hf]; simp
  -- the image of an edge at `c` other than `cc'` lies in `N c \ x`
  have hmem : ∀ (g : Sym2 (Fin n)) (hg : g ∈ H.edgeSet), c ∈ g → g ≠ s(c, c') →
      (↑(phi ⟨g, hg⟩) : V) ∈ N c \ {x} := by
    intro g hg hcg hne
    refine ⟨(mem_N_iff hN c _).mpr ⟨g, hg, hcg, rfl⟩, ?_⟩
    intro hcon
    apply hne
    have : phi ⟨g, hg⟩ = phi ⟨s(c, c'), hcc'⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp hcon).trans hx.symm)
    exact congrArg Subtype.val (phi.injective this)
  by_cases hcf : c ∈ (f : Sym2 (Fin n))
  · have hfne : (f : Sym2 (Fin n)) ≠ s(c, c') := by
      intro hcon
      apply hvx
      rw [← hphif, ← hx]
      exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext hcon)
    have := hall _ (hmem (f : Sym2 (Fin n)) f.2 hcf hfne)
    rw [Subtype.coe_eta, hphif] at this
    exact G.irrefl this
  · -- two neighbours of `c` other than `c'`
    have hnt : (H.neighborSet c \ {c'}).Nontrivial := by
      rw [← Set.one_lt_ncard_iff_nontrivial]
      have hmem' : c' ∈ H.neighborSet c := hcc'
      rw [Set.ncard_sdiff_singleton_of_mem hmem']
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := hnt
    have key : ∀ w : Fin n, w ∈ H.neighborSet c \ {c'} → w ∈ (f : Sym2 (Fin n)) := by
      intro w hw
      have hadjw : H.Adj c w := hw.1
      have hgE : s(c, w) ∈ H.edgeSet := hadjw
      have hgne : s(c, w) ≠ s(c, c') := fun hcon => hw.2 (Sym2.congr_right.mp hcon)
      have := hall _ (hmem _ hgE (by simp) hgne)
      rw [← hphif] at this
      have hl := (lineGraph_adj_iff' _ _).mp ((adj_iff phi _ _).mp this)
      obtain ⟨-, z, hz1, hz2⟩ := hl
      have : z = c ∨ z = w := by simpa using hz2
      rcases this with rfl | rfl
      · exact absurd hz1 hcf
      · exact hz1
    have hfeq : (f : Sym2 (Fin n)) = s(w₁, w₂) :=
      (Sym2.mem_and_mem_iff hw12).mp ⟨key w₁ hw₁, key w₂ hw₂⟩
    have hadj12 : H.Adj w₁ w₂ := by have := f.2; rwa [hfeq] at this
    have c1 : col c ≠ col w₁ := col.valid hw₁.1
    have c2 : col c ≠ col w₂ := col.valid hw₂.1
    have c3 : col w₁ ≠ col w₂ := col.valid hadj12
    have hfin : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b ≠ d → False := by decide
    exact hfin _ _ _ c1 c2 c3

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `K` has two distinct neighbours in `K`. -/
private theorem two_neighbours_in_K [Finite V] {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (hdeg2 : ∀ w : Fin n, 2 ≤ (H.neighborSet w).ncard)
    (v : V) (hv : v ∈ K) :
    ∃ y₁ y₂ : V, y₁ ∈ K ∧ y₂ ∈ K ∧ G.Adj v y₁ ∧ G.Adj v y₂ ∧ y₁ ≠ y₂ := by
  have := Fintype.ofFinite V
  classical
  have hother : ∀ w z : Fin n, H.Adj w z → ∃ t : Fin n, H.Adj w t ∧ t ≠ z := by
    intro w z hwz
    have hnt : (H.neighborSet w \ {z}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hmem' : z ∈ H.neighborSet w := hwz
      rw [Set.ncard_sdiff_singleton_of_mem hmem']
      have := hdeg2 w; omega
    obtain ⟨t, ht⟩ := hnt
    exact ⟨t, ht.1, ht.2⟩
  set f : H.edgeSet := phi.symm ⟨v, hv⟩ with hf
  have hphif : (↑(phi f) : V) = v := by rw [hf]; simp
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, (f : Sym2 (Fin n)) = s(a, b) := by
    induction (f : Sym2 (Fin n)) using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  have habE : H.Adj a b := by have := f.2; rwa [hab] at this
  obtain ⟨c, hac, hcb⟩ := hother a b habE
  obtain ⟨c', hbc', hc'a⟩ := hother b a habE.symm
  have hg₁ : s(a, c) ∈ H.edgeSet := hac
  have hg₂ : s(b, c') ∈ H.edgeSet := hbc'
  have hne₁ : (⟨s(a, c), hg₁⟩ : H.edgeSet) ≠ f := by
    intro hcon
    have : s(a, c) = s(a, b) := by rw [← hab]; exact congrArg Subtype.val hcon
    exact hcb (Sym2.congr_right.mp this)
  have hne₂ : (⟨s(b, c'), hg₂⟩ : H.edgeSet) ≠ f := by
    intro hcon
    have h' : s(b, c') = s(a, b) := by rw [← hab]; exact congrArg Subtype.val hcon
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact habE.ne h1.symm
    · exact hc'a h2
  have hne₁₂ : (⟨s(a, c), hg₁⟩ : H.edgeSet) ≠ ⟨s(b, c'), hg₂⟩ := by
    intro hcon
    have h' : s(a, c) = s(b, c') := congrArg Subtype.val hcon
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact habE.ne h1
    · exact hcb h2
  refine ⟨↑(phi ⟨s(a, c), hg₁⟩), ↑(phi ⟨s(b, c'), hg₂⟩), (phi _).2, (phi _).2, ?_, ?_, ?_⟩
  · rw [← hphif]
    exact (adj_iff phi _ _).mpr ((lineGraph_adj_iff' _ _).mpr
      ⟨hne₁.symm, a, by rw [hab]; simp, by simp⟩)
  · rw [← hphif]
    exact (adj_iff phi _ _).mpr ((lineGraph_adj_iff' _ _).mpr
      ⟨hne₂.symm, b, by rw [hab]; simp, by simp⟩)
  · intro hcon
    exact hne₁₂ (phi.injective (Subtype.ext hcon))

omit [DecidableEq V] [Fintype V] in
/-- The path `P` is disjoint from the appearance `K`. -/
private theorem path_off_appearance [Finite V] {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (col : H.Coloring (Fin 2))
    (hdeg2 : ∀ w : Fin n, 2 ≤ (H.neighborSet w).ncard) {N : Fin n → Set V}
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    {d₁ d₂ : Fin n} (hdeg₁ : 3 ≤ (H.neighborSet d₁).ncard)
    (hdeg₂ : 3 ≤ (H.neighborSet d₂).ncard) (hadj : H.Adj d₁ d₂)
    {x : V} (hx : (↑(phi ⟨s(d₁, d₂), hadj⟩) : V) = x)
    {P : List V} {p₁ p₂ : V} (hp : p₁ ≠ p₂)
    (hfirst : ∀ v ∈ N d₁ \ {x}, G.Adj p₁ v) (hlast : ∀ v ∈ N d₂ \ {x}, G.Adj p₂ v)
    (hno : ∀ u ∈ P, ∀ v ∈ K, v ≠ x → G.Adj u v →
      (u = p₁ ∧ v ∈ N d₁ \ {x}) ∨ (u = p₂ ∧ v ∈ N d₂ \ {x})) :
    ∀ u ∈ P, u ∉ K := by
  have := Fintype.ofFinite V
  classical
  -- the two cliques meet exactly in `x`
  have hinter : ∀ v : V, v ∈ N d₁ → v ∈ N d₂ → v = x := by
    intro v h1 h2
    obtain ⟨g, hg, hd₁g, hvg⟩ := (mem_N_iff hN d₁ v).mp h1
    obtain ⟨g', hg', hd₂g', hvg'⟩ := (mem_N_iff hN d₂ v).mp h2
    have : g = g' := congrArg Subtype.val (phi.injective (Subtype.ext (hvg.symm.trans hvg')))
    subst this
    have : g = s(d₁, d₂) := (Sym2.mem_and_mem_iff hadj.ne).mp ⟨hd₁g, hd₂g'⟩
    subst this
    rw [hvg, ← hx]
  -- each clique has a vertex other than `x`, and `x` is adjacent to it
  have hexists : ∀ (c c' : Fin n) (hcc' : H.Adj c c'), 3 ≤ (H.neighborSet c).ncard →
      (↑(phi ⟨s(c, c'), hcc'⟩) : V) = x → ∃ v ∈ N c \ {x}, G.Adj x v := by
    intro c c' hcc' hdc hxc
    have hnt : (H.neighborSet c \ {c'}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hmem' : c' ∈ H.neighborSet c := hcc'
      rw [Set.ncard_sdiff_singleton_of_mem hmem']
      omega
    obtain ⟨t, ht⟩ := hnt
    have hgE : s(c, t) ∈ H.edgeSet := ht.1
    have hgne : (⟨s(c, t), hgE⟩ : H.edgeSet) ≠ ⟨s(c, c'), hcc'⟩ := by
      intro hcon
      exact ht.2 (Sym2.congr_right.mp (congrArg Subtype.val hcon))
    refine ⟨↑(phi ⟨s(c, t), hgE⟩), ⟨(mem_N_iff hN c _).mpr ⟨_, hgE, by simp, rfl⟩, ?_⟩, ?_⟩
    · intro hcon
      exact hgne (phi.injective (Subtype.ext ((Set.mem_singleton_iff.mp hcon).trans hxc.symm)))
    · rw [← hxc]
      exact (adj_iff phi _ _).mpr ((lineGraph_adj_iff' _ _).mpr
        ⟨hgne.symm, c, by simp, by simp⟩)
  -- `x` itself is not on the path
  have hxP : x ∉ P := by
    intro hxmem
    obtain ⟨v₁, hv₁, hxv₁⟩ := hexists d₁ d₂ hadj hdeg₁ hx
    obtain ⟨v₂, hv₂, hxv₂⟩ := hexists d₂ d₁ hadj.symm hdeg₂ (by
      rw [← hx]
      exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext (Sym2.eq_swap)))
    have hv₁K : v₁ ∈ K := by
      obtain ⟨g, hg, -, hvg⟩ := (mem_N_iff hN d₁ v₁).mp hv₁.1
      rw [hvg]; exact (phi _).2
    have hv₂K : v₂ ∈ K := by
      obtain ⟨g, hg, -, hvg⟩ := (mem_N_iff hN d₂ v₂).mp hv₂.1
      rw [hvg]; exact (phi _).2
    have hv₁x : v₁ ≠ x := hv₁.2
    have hv₂x : v₂ ≠ x := hv₂.2
    have e₁ := hno x hxmem v₁ hv₁K hv₁x hxv₁
    have e₂ := hno x hxmem v₂ hv₂K hv₂x hxv₂
    have hx₁ : x = p₁ := by
      rcases e₁ with ⟨h, -⟩ | ⟨-, hm⟩
      · exact h
      · exact absurd (hinter v₁ hv₁.1 hm.1) hv₁x
    have hx₂ : x = p₂ := by
      rcases e₂ with ⟨-, hm⟩ | ⟨h, -⟩
      · exact absurd (hinter v₂ hm.1 hv₂.1) hv₂x
      · exact h
    exact hp (hx₁ ▸ hx₂ ▸ rfl)
  intro u hu huK
  obtain ⟨y₁, y₂, hy₁K, hy₂K, ha₁, ha₂, hy12⟩ := two_neighbours_in_K phi hdeg2 u huK
  have : ∃ y ∈ K, y ≠ x ∧ G.Adj u y := by
    by_cases h : y₁ = x
    · exact ⟨y₂, hy₂K, fun hc => hy12 (h.trans hc.symm), ha₂⟩
    · exact ⟨y₁, hy₁K, h, ha₁⟩
  obtain ⟨y, hyK, hyx, hadjy⟩ := this
  rcases hno u hu y hyK hyx hadjy with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact not_complete_of_mem_K phi col hN hdeg₁ hadj hx huK
        (fun hc => hxP (by rw [← hc]; exact hu)) hfirst
  · refine not_complete_of_mem_K phi col hN hdeg₂ hadj.symm ?_ huK
      (fun hc => hxP (by rw [← hc]; exact hu)) hlast
    rw [← hx]
    exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext (Sym2.eq_swap))

/-! ### Deleting the short branch from the appearance -/

omit [DecidableEq V] [Fintype V] in
/-- **Deleting one edge of `H` deletes the vertex it carries from `L(H)`.** -/
private theorem deleted_iso [Finite V] {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) {d₁ d₂ : Fin n} (hadj : H.Adj d₁ d₂)
    {x : V} (hx : (↑(phi ⟨s(d₁, d₂), hadj⟩) : V) = x) :
    ∃ phi₀ : (H.deleteEdges {s(d₁, d₂)}).lineGraph ≃g G.induce (K \ {x}),
      ∀ (e : Sym2 (Fin n)) (he : e ∈ (H.deleteEdges {s(d₁, d₂)}).edgeSet)
        (he' : e ∈ H.edgeSet), (↑(phi₀ ⟨e, he⟩) : V) = (↑(phi ⟨e, he'⟩) : V) := by
  have := Fintype.ofFinite V
  classical
  set H₀ : SimpleGraph (Fin n) := H.deleteEdges {s(d₁, d₂)} with hH₀
  have hsub : ∀ {e : Sym2 (Fin n)}, e ∈ H₀.edgeSet → e ∈ H.edgeSet := by
    intro e he
    rw [hH₀, SimpleGraph.edgeSet_deleteEdges] at he
    exact he.1
  have hne : ∀ {e : Sym2 (Fin n)}, e ∈ H₀.edgeSet → e ≠ s(d₁, d₂) := by
    intro e he
    rw [hH₀, SimpleGraph.edgeSet_deleteEdges] at he
    intro hcon
    exact he.2 (by rw [hcon]; rfl)
  have hvne : ∀ (e : Sym2 (Fin n)) (he : e ∈ H₀.edgeSet),
      (↑(phi ⟨e, hsub he⟩) : V) ≠ x := by
    intro e he hcon
    have hEq : (⟨e, hsub he⟩ : H.edgeSet) = ⟨s(d₁, d₂), hadj⟩ :=
      phi.injective (Subtype.ext (by simpa using hcon.trans hx.symm))
    exact hne he (congrArg Subtype.val hEq)
  let f : H₀.edgeSet → (K \ {x} : Set V) :=
    fun e => ⟨(↑(phi ⟨(e : Sym2 (Fin n)), hsub e.2⟩) : V),
      ⟨(phi ⟨(e : Sym2 (Fin n)), hsub e.2⟩).2, Set.mem_singleton_iff.not.mpr (hvne _ e.2)⟩⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have : (↑(phi ⟨(a : Sym2 (Fin n)), hsub a.2⟩) : V)
        = (↑(phi ⟨(b : Sym2 (Fin n)), hsub b.2⟩) : V) :=
      congrArg (fun t : (K \ {x} : Set V) => (t : V)) hab
    have h2 : (⟨(a : Sym2 (Fin n)), hsub a.2⟩ : H.edgeSet)
        = ⟨(b : Sym2 (Fin n)), hsub b.2⟩ := phi.injective (Subtype.ext this)
    exact Subtype.ext (congrArg (fun t : H.edgeSet => (t : Sym2 (Fin n))) h2)
  have hfsurj : Function.Surjective f := by
    rintro ⟨v, hv, hvx⟩
    obtain ⟨g, hg⟩ := phi.surjective ⟨v, hv⟩
    have hgval : (↑(phi g) : V) = v := congrArg Subtype.val hg
    have hgne : (g : Sym2 (Fin n)) ≠ s(d₁, d₂) := by
      intro hcon
      apply hvx
      rw [← hgval, ← hx]
      exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext hcon)
    have hgmem : (g : Sym2 (Fin n)) ∈ H₀.edgeSet := by
      rw [hH₀, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨g.2, by simpa using hgne⟩
    refine ⟨⟨(g : Sym2 (Fin n)), hgmem⟩, ?_⟩
    apply Subtype.ext
    dsimp only [f]
    rw [Subtype.coe_eta, hgval]
  have hfbij : Function.Bijective f := ⟨hfinj, hfsurj⟩
  refine ⟨⟨Equiv.ofBijective f hfbij, ?_⟩, ?_⟩
  · intro a b
    have ha : (↑(Equiv.ofBijective f hfbij a) : V) = (↑(phi ⟨(a : Sym2 (Fin n)), hsub a.2⟩) : V) :=
      rfl
    have hb : (↑(Equiv.ofBijective f hfbij b) : V) = (↑(phi ⟨(b : Sym2 (Fin n)), hsub b.2⟩) : V) :=
      rfl
    rw [SimpleGraph.induce_adj, ha, hb, adj_iff phi, lineGraph_adj_iff', lineGraph_adj_iff']
    constructor
    · rintro ⟨hne', w, h1, h2⟩
      exact ⟨fun hcon => hne' (Subtype.ext
        (congrArg (fun t : H₀.edgeSet => (t : Sym2 (Fin n))) hcon)), w, h1, h2⟩
    · rintro ⟨hne', w, h1, h2⟩
      exact ⟨fun hcon => hne' (Subtype.ext
        (congrArg (fun t : H.edgeSet => (t : Sym2 (Fin n))) hcon)), w, h1, h2⟩
  · intro e he he'
    rfl

/-! ### The subdivision after deleting the short branch -/

/-- In a `K₄`-subdivision `H`, if two branch-vertices `ι a` and `ι b` are adjacent, then the edge
`s(ι a, ι b)` lies only on the track for `s(a, b)`, and `T a b = [ι a, ι b]`. -/
private lemma short_branch_track_eq_pair {n : ℕ} {H : SimpleGraph (Fin n)}
    {ι : Fin 4 → Fin n} {T : Fin 4 → Fin 4 → List (Fin n)}
    (hs : IsSubdivisionWith (⊤ : SimpleGraph (Fin 4)) H ι T)
    {a b : Fin 4} (hab : a ≠ b) (hadj : H.Adj (ι a) (ι b)) :
    (∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      s(ι a, ι b) ∈ trackEdges (T u v) → s(u, v) = s(a, b)) ∧
    T a b = [ι a, ι b] := by
  have hkey : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      s(ι a, ι b) ∈ trackEdges (T u v) → s(u, v) = s(a, b) := by
    intro u v huv hmem
    obtain ⟨h1, h2⟩ := mem_of_mem_trackEdges hmem
    have hend : ∀ z : Fin 4, ι z ∈ T u v → z = u ∨ z = v := fun z hz => by
      have hnotint : ι z ∉ trackInterior (T u v) := fun hc => hs.new u v huv _ hc ⟨z, rfl⟩
      rcases mem_ends_of_mem (hs.track u v huv).head?_eq (hs.track u v huv).getLast?_eq
        hz hnotint with h | h
      · exact Or.inl (hs.inj h)
      · exact Or.inr (hs.inj h)
    rcases hend a h1 with rfl | rfl <;> rcases hend b h2 with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab
  refine ⟨hkey, ?_⟩
  have hadjE : s(ι a, ι b) ∈ H.edgeSet := hadj
  rw [hs.edges] at hadjE
  simp only [Set.mem_iUnion] at hadjE
  obtain ⟨u, v, huv, hmem⟩ := hadjE
  have hmem' : s(ι a, ι b) ∈ trackEdges (T a b) := by
    rcases Sym2.eq_iff.mp (hkey u v huv hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem
    · rw [hs.rev _ _ huv, trackEdges_reverse]; exact hmem
  have hABadj : (⊤ : SimpleGraph (Fin 4)).Adj a b := hab
  obtain ⟨⟨-, hnd, -⟩, hhd, hlt⟩ := hs.track a b hABadj
  have hint : ∀ z : Fin n, z ∈ Set.range ι → z ∉ trackInterior (T a b) :=
    fun z hz hc => hs.new a b hABadj z hc hz
  have hlen : (T a b).length = 2 := length_eq_two_of_ends_adjacent hnd (List.mem_of_mem_head? hhd)
    (List.mem_of_getLast? hlt) (fun hc => hint _ ⟨a, rfl⟩ hc) (fun hc => hint _ ⟨b, rfl⟩ hc) hmem'
  obtain ⟨p, r, hpr⟩ := List.length_eq_two.mp hlen
  rw [hpr] at hhd hlt
  have hp : p = ι a := by simpa using hhd
  have hr : r = ι b := by simpa using hlt
  rw [hpr, hp, hr]

/-- **Deleting a branch that is a single edge leaves a subdivision of `K₄` minus that edge.**

The track of the skeleton edge `ab` carrying the deleted edge is `[d₁, d₂]` itself, so every
other track survives untouched. -/
private theorem short_branch_isSubdivisionWith {n : ℕ} {H : SimpleGraph (Fin n)}
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H)
    {d₁ d₂ : Fin n} (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hadj : H.Adj d₁ d₂) :
    ∃ (a b : Fin 4) (ι : Fin 4 → Fin n) (T : Fin 4 → Fin 4 → List (Fin n)),
      a ≠ b ∧ ι a = d₁ ∧ ι b = d₂ ∧
      IsSubdivisionWith
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)})
        (H.deleteEdges {s(d₁, d₂)}) ι T := by
  classical
  obtain ⟨ι, T, hs⟩ := hsub
  have hrange : branchVertices H = Set.range ι := branch_eq_range k4_three_connected hs
  obtain ⟨a, ha⟩ : ∃ a, ι a = d₁ := by rw [hrange] at hd₁; exact hd₁
  obtain ⟨b, hb⟩ : ∃ b, ι b = d₂ := by rw [hrange] at hd₂; exact hd₂
  have hab : a ≠ b := fun h => hadj.ne (by rw [← ha, ← hb, h])
  obtain ⟨hkey, hTab⟩ := short_branch_track_eq_pair hs hab (by rw [ha, hb]; exact hadj)
  rw [ha, hb] at hkey hTab
  have hABadj : (⊤ : SimpleGraph (Fin 4)).Adj a b := hab
  have hTuv : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v → s(u, v) = s(a, b) →
      T u v = [d₁, d₂] ∨ T u v = [d₂, d₁] := fun u v _ hsuv => by
    rcases Sym2.eq_iff.mp hsuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hTab
    · exact Or.inr (by rw [hs.rev v u hABadj, hTab]; rfl)
  refine ⟨a, b, ι, T, hab, ha, hb, ?_⟩
  have hBle : ∀ u v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).Adj u v →
      (⊤ : SimpleGraph (Fin 4)).Adj u v := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
  have hedgeNe : ∀ u v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).Adj u v →
      ∀ e ∈ trackEdges (T u v), e ≠ s(d₁, d₂) := fun u v huv e he hcon => by
    have h := SimpleGraph.deleteEdges_adj.mp huv
    exact h.2 (by rw [hkey u v h.1 (hcon ▸ he)]; rfl)
  refine ⟨hs.inj, ?_, fun u v h => hs.len u v (hBle u v h),
    fun u v h => hs.rev u v (hBle u v h),
    fun u v u' v' h h' hne => hs.disj u v u' v' (hBle u v h) (hBle u' v' h') hne,
    fun u v h => hs.new u v (hBle u v h), ?_, ?_⟩
  · intro u v huv
    obtain ⟨⟨hne, hnd, hadjtr⟩, hhd, hlt⟩ := hs.track u v (hBle u v huv)
    refine ⟨⟨hne, hnd, fun i hi => SimpleGraph.deleteEdges_adj.mpr ⟨hadjtr i hi, ?_⟩⟩, hhd, hlt⟩
    simpa using hedgeNe u v huv _ ⟨i, hi, rfl⟩
  · intro t
    rcases hs.cover t with h | ⟨u, v, huv, hint⟩
    · exact Or.inl h
    · by_cases hsuv : s(u, v) = s(a, b)
      · rcases hTuv u v huv hsuv with h | h <;> rw [h] at hint <;> simp [trackInterior] at hint
      · exact Or.inr ⟨u, v, SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using hsuv⟩, hint⟩
  · ext e
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hne⟩
      rw [hs.edges] at he; simp only [Set.mem_iUnion] at he
      obtain ⟨u, v, huv, hmem⟩ := he
      by_cases hsuv : s(u, v) = s(a, b)
      · exfalso; apply hne
        rcases hTuv u v huv hsuv with h | h <;> rw [h, trackEdges_two_vertex_list] at hmem <;>
          simp only [Set.mem_singleton_iff] at hmem
        · exact hmem
        · rw [hmem, Sym2.eq_swap]
      · exact ⟨u, v, SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using hsuv⟩, hmem⟩
    · rintro ⟨u, v, huv, hmem⟩
      exact ⟨by rw [hs.edges]; simp only [Set.mem_iUnion]; exact ⟨u, v, hBle u v huv, hmem⟩,
        hedgeNe u v huv e hmem⟩

/-! ### Degrees in the extended host -/

section Extension

variable {W Z : Type*} {H₀ : SimpleGraph W} {D : SimpleGraph Z} {rho : W → Z}
  {qq : List Z} {c₁ c₂ : W}

/-- Adjacency in the extended host: an old edge, or an edge of the new track. -/
private theorem ext_adj_iff (hext : IsBranchExtension H₀ c₁ c₂ D rho qq) (z w : Z) :
    D.Adj z w ↔ ((∃ e ∈ H₀.edgeSet, Sym2.map rho e = s(z, w)) ∨ s(z, w) ∈ trackEdges qq) := by
  constructor
  · intro h
    have hmem : s(z, w) ∈ D.edgeSet := h
    rw [hext.edges] at hmem
    rcases hmem with ⟨e, he, heq⟩ | h'
    · exact Or.inl ⟨e, he, heq⟩
    · exact Or.inr h'
  · intro h
    have : s(z, w) ∈ D.edgeSet := by
      rw [hext.edges]
      rcases h with ⟨e, he, heq⟩ | h'
      · exact Or.inl ⟨e, he, heq⟩
      · exact Or.inr h'
    exact this

/-- An internal vertex of the new track has degree at most two. -/
private theorem ext_interior_degree [Finite Z] (hext : IsBranchExtension H₀ c₁ c₂ D rho qq)
    {z : Z} (hz : z ∈ trackInterior qq) : (D.neighborSet z).ncard ≤ 2 := by
  classical
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hext.track
  have hzq : z ∈ qq := mem_track_of_mem_trackInterior
      hz
  obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hzq
  have hzrange : z ∉ Set.range rho := hext.newInterior z hz
  have hsub : D.neighborSet z ⊆ {qq.getD (j + 1) z, qq.getD (j - 1) z} := by
    intro w hw
    have hadj : D.Adj z w := hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (ext_adj_iff hext z w).mp hadj with ⟨e, he, heq⟩ | ⟨i, hi, hie⟩
    · exfalso
      have hmemz : z ∈ Sym2.map rho e := by rw [heq]; exact Sym2.mem_mk_left _ _
      obtain ⟨u, -, hu⟩ := Sym2.mem_map.mp hmemz
      exact hzrange ⟨u, hu⟩
    · rcases Sym2.eq_iff.mp hie with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : j = i := hnd.getElem_inj_iff.mp (hjz.trans h1)
        left
        rw [List.getD_eq_getElem qq z (by omega), h2]
        exact getElem_eq_of_index_eq qq
          (by omega) _ _
      · have hij : j = i + 1 := hnd.getElem_inj_iff.mp (hjz.trans h1)
        right
        rw [List.getD_eq_getElem qq z (by omega), h2]
        exact getElem_eq_of_index_eq qq
          (by omega) _ _
  calc (D.neighborSet z).ncard
      ≤ ({qq.getD (j + 1) z, qq.getD (j - 1) z} : Set Z).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := by
        refine le_trans (Set.ncard_insert_le _ _) ?_
        simp [Set.ncard_singleton]

/-- An end of the new track keeps its old neighbours and gains a new one. -/
private theorem ext_end_degree [Finite W] [Finite Z] (hext : IsBranchExtension H₀ c₁ c₂ D rho qq)
    (h2 : 2 ≤ (H₀.neighborSet c₁).ncard) (hlen : 3 ≤ qq.length) :
    3 ≤ (D.neighborSet (rho c₁)).ncard := by
  classical
  have hnt : (H₀.neighborSet c₁).Nontrivial := by
    rw [← Set.one_lt_ncard_iff_nontrivial]; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := hnt
  have hz : qq[1]'(by omega) ∈ trackInterior qq :=
    mem_trackInterior_getElem qq 0 (by omega)
  have hznew : qq[1]'(by omega) ∉ Set.range rho := hext.newInterior _ hz
  have hhead : qq[0]'(by omega) = rho c₁ :=
    track_head hext.track (by omega)
  have hadjnew : D.Adj (rho c₁) (qq[1]'(by omega)) := by
    obtain ⟨⟨-, -, hadjqq⟩, -, -⟩ := hext.track
    have := hadjqq 0 (by omega)
    rwa [hhead] at this
  have hsub : ({rho u₁, rho u₂, qq[1]'(by omega)} : Set Z) ⊆ D.neighborSet (rho c₁) := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hext.oldAdj _ _ hu₁
    · exact hext.oldAdj _ _ hu₂
    · exact hadjnew
  have hcard : ({rho u₁, rho u₂, qq[1]'(by omega)} : Set Z).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨rho u₁, rho u₂, qq[1]'(by omega), fun h => h12 (hext.inj h),
      fun h => hznew ⟨u₁, h⟩, fun h => hznew ⟨u₂, h⟩, rfl⟩
  calc (3 : ℕ) = ({rho u₁, rho u₂, qq[1]'(by omega)} : Set Z).ncard := hcard.symm
    _ ≤ (D.neighborSet (rho c₁)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

end Extension

omit [Fintype V] [DecidableEq V] in
/-- The set of edges at a vertex that a fixed vertex of `G` misses transports along `θ`. -/
private theorem transport_subsingleton {G : SimpleGraph V} {α β : Type*} {D : SimpleGraph α}
    {D' : SimpleGraph β} (θ : D ≃g D') {K : Set V} (psi : D.lineGraph ≃g G.induce K)
    {v : V} {c : α}
    (hc : (incidentEdges D c \
      {e : Sym2 α | ∃ he : e ∈ D.edgeSet, G.Adj v (↑(psi ⟨e, he⟩) : V)}).Subsingleton) :
    (incidentEdges D' (θ c) \
      {e : Sym2 β | ∃ he : e ∈ D'.edgeSet,
        G.Adj v (↑(((lineGraphIso θ).symm.trans psi)
            ⟨e, he⟩) : V)}
      ).Subsingleton := by
  classical
  have hpull : ∀ f : Sym2 β, f ∈ incidentEdges D' (θ c) →
      (f ∉ {e : Sym2 β | ∃ he : e ∈ D'.edgeSet,
        G.Adj v (↑(((lineGraphIso θ).symm.trans psi)
            ⟨e, he⟩) : V)}) →
      Sym2.map θ.symm f ∈ incidentEdges D c \
        {e : Sym2 α | ∃ he : e ∈ D.edgeSet, G.Adj v (↑(psi ⟨e, he⟩) : V)} := by
    intro f hf hf'
    have hfeq : Sym2.map θ (Sym2.map (⇑θ.symm) f) = f :=
      sym2_map_symm' θ f
    have hmem : Sym2.map (⇑θ.symm) f ∈ incidentEdges D c := by
      rw [← mem_incidentEdges_map θ c
          (Sym2.map (⇑θ.symm) f), hfeq]
      exact hf
    refine ⟨hmem, ?_⟩
    rintro ⟨he, hadj⟩
    apply hf'
    refine ⟨by rw [← hfeq]; exact map_mem_edgeSet θ _ he,
        ?_⟩
    have hbridge := phi_bridge θ psi
        (Sym2.map (⇑θ.symm) f) he
    have : (↑(((lineGraphIso θ).symm.trans psi)
        ⟨Sym2.map θ (Sym2.map (⇑θ.symm) f),
          map_mem_edgeSet θ _ he⟩) : V)
        = (↑(psi ⟨Sym2.map (⇑θ.symm) f, he⟩) : V) := hbridge
    simp only [hfeq] at this
    rw [this]
    exact hadj
  intro f hf g hg
  have h1 := hpull f hf.1 hf.2
  have h2 := hpull g hg.1 hg.2
  have := hc h1 h2
  have hf' : Sym2.map θ (Sym2.map (⇑θ.symm) f) = f :=
      sym2_map_symm' θ f
  have hg' : Sym2.map θ (Sym2.map (⇑θ.symm) g) = g :=
      sym2_map_symm' θ g
  rw [← hf', ← hg', this]

/-- A branch extension read from the other end. -/
private theorem ext_symm {W Z : Type*} {H₀ : SimpleGraph W} {D : SimpleGraph Z} {rho : W → Z}
    {qq : List Z} {c₁ c₂ : W} (hext : IsBranchExtension H₀ c₁ c₂ D rho qq) :
    IsBranchExtension H₀ c₂ c₁ D rho qq.reverse where
  inj := hext.inj
  oldAdj := hext.oldAdj
  track := isTrackFrom_reverse hext.track
  length := by simpa using hext.length
  newInterior := by
    intro z hz
    rw [trackInterior_reverse, List.mem_reverse] at hz
    exact hext.newInterior z hz
  cover := by
    intro z
    rcases hext.cover z with h | h
    · exact Or.inl h
    · exact Or.inr (by
        rw [trackInterior_reverse, List.mem_reverse]
        exact h)
  edges := by
    rw [hext.edges, trackEdges_reverse]

omit [DecidableEq V] [Fintype V] in
/-- **The deleted vertex sees all but one of the edges at an end of the new branch.**

The old edges of `D` at `c` are the edges of `H` at `c` other than `cc'`, and each of them
meets `cc'`, so the vertex `x` carried by `cc'` is adjacent in `G` to each of them.  The only
other edge of `D` at `c` is the first edge of the new track. -/
private theorem miss_subsingleton [Finite V] {n m : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)}
    {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) {H₀ : SimpleGraph (Fin n)}
    (hH₀ : ∀ e : Sym2 (Fin n), e ∈ H₀.edgeSet → e ∈ H.edgeSet)
    {c c' : Fin n} (hcc' : H.Adj c c') {x : V}
    (hx : (↑(phi ⟨s(c, c'), hcc'⟩) : V) = x)
    (hnotin : s(c, c') ∉ H₀.edgeSet)
    {D : SimpleGraph (Fin n ⊕ Fin m)} {qq : List (Fin n ⊕ Fin m)} {c₂ : Fin n}
    (hext : IsBranchExtension H₀ c c₂ D Sum.inl qq)
    {K' : Set V} (psi : D.lineGraph ≃g G.induce K')
    (hcompat : ∀ (e : Sym2 (Fin n)) (he₀ : e ∈ H₀.edgeSet)
      (hd : Sym2.map (@Sum.inl (Fin n) (Fin m)) e ∈ D.edgeSet),
      (↑(psi ⟨Sym2.map (@Sum.inl (Fin n) (Fin m)) e, hd⟩) : V)
        = (↑(phi ⟨e, hH₀ e he₀⟩) : V)) :
    (incidentEdges D (Sum.inl c) \
      {f : Sym2 (Fin n ⊕ Fin m) | ∃ hf : f ∈ D.edgeSet,
        G.Adj x (↑(psi ⟨f, hf⟩) : V)}).Subsingleton := by
  have := Fintype.ofFinite V
  classical
  have hlen2 : 2 ≤ qq.length := hext.length
  have hhead : qq[0]'(by omega) = Sum.inl c :=
    track_head hext.track (by omega)
  refine Set.subsingleton_of_subset_singleton
    (a := s(qq[0]'(by omega), qq[1]'(by omega))) ?_
  intro f hf
  have hfD : f ∈ D.edgeSet := hf.1.1
  have hfc : Sum.inl c ∈ f := hf.1.2
  have hfE := hfD
  rw [hext.edges] at hfE
  rcases hfE with ⟨e, he, rfl⟩ | ⟨i, hi, rfl⟩
  · exfalso
    apply hf.2
    obtain ⟨u, hu, hueq⟩ := Sym2.mem_map.mp hfc
    have huc : u = c := Sum.inl_injective hueq
    subst huc
    have hene : e ≠ s(u, c') := by
      intro hcon
      exact hnotin (by rw [← hcon]; exact he)
    refine ⟨hfD, ?_⟩
    rw [hcompat e he hfD, ← hx]
    exact (adj_iff phi _ _).mpr ((lineGraph_adj_iff' _ _).mpr
      ⟨fun hcon => hene (congrArg Subtype.val hcon).symm, u, by simp, hu⟩)
  · have hi0 : i = 0 := by
      obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hext.track
      rcases Sym2.mem_iff.mp hfc with h | h
      · exact (hnd.getElem_inj_iff.mp (h.symm.trans hhead.symm) : i = 0)
      · exfalso
        have : i + 1 = 0 := hnd.getElem_inj_iff.mp (h.symm.trans hhead.symm)
        omega
    subst hi0
    rfl

/-! ### Transporting an overshadowed appearance along an isomorphism of the host -/

omit [DecidableEq V] [Fintype V] in
/-- Overshadowing is a property of the appearance, not of the vertex type of the host. -/
private theorem overshadowed_map [Finite V] {G : SimpleGraph V} {α β : Type*} {D : SimpleGraph α}
    {D' : SimpleGraph β} (θ : D ≃g D') {K : Set V} (psi : D.lineGraph ≃g G.induce K)
    (h : IsOvershadowedAppearance G D K psi) :
    IsOvershadowedAppearance G D' K ((lineGraphIso
        θ).symm.trans psi) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨B, b₁, b₂, hbranch, htrack, hodd, hlong, v, hv₁, hv₂⟩ := h
  have hlen : trackLength (B.map θ) = trackLength B := by
    simp [trackLength]
  refine ⟨B.map θ, θ b₁, θ b₂, isBranch_map θ hbranch,
    ⟨isTrackList_map θ htrack.1, ?_, ?_⟩,
    by rwa [hlen], by rwa [hlen], v, ?_, ?_⟩
  · simp only [List.head?_map, htrack.2.1, Option.map_some]
  · simp only [List.getLast?_map, htrack.2.2, Option.map_some]
  · exact transport_subsingleton θ psi hv₁
  · exact transport_subsingleton θ psi hv₂

/-! ### Replacing the deleted short branch by an odd track -/

/-- Replacing the edge `d₁d₂` of a bipartite subdivision of `K₄` by an odd track produces a
bipartite subdivision of `K₄`. -/
private theorem bipartite_subdivision_of_replaced_edge {n m : ℕ} {H : SimpleGraph (Fin n)}
    (hbipsub : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H)
    {d₁ d₂ : Fin n} (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hadj : H.Adj d₁ d₂) {D : SimpleGraph (Fin n ⊕ Fin m)} {qq : List (Fin n ⊕ Fin m)}
    (hext : IsBranchExtension (H.deleteEdges {s(d₁, d₂)}) d₁ d₂ D Sum.inl qq)
    (hoddqq : ¬ Even (trackLength qq)) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) D ∧ D.IsBipartite := by
  obtain ⟨a, b, ι, T, hab, ha, hb, hsd⟩ :=
    short_branch_isSubdivisionWith hbipsub.1 hd₁ hd₂ hadj
  have hext' : IsBranchExtension (H.deleteEdges {s(d₁, d₂)}) (ι a) (ι b) D Sum.inl qq := by
    rw [ha, hb]; exact hext
  have hnadjB : ¬ ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).Adj a b := fun hcon =>
    (SimpleGraph.deleteEdges_adj.mp hcon).2 rfl
  have hDsub0 := isSubdivision_sup_edge_of_branchExtension
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}) (H.deleteEdges {s(d₁, d₂)}) ι T hsd
    a b hab hnadjB D Sum.inl qq hext'
  have hsup : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}) ⊔ SimpleGraph.edge a b
      = (⊤ : SimpleGraph (Fin 4)) := by
    ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
      SimpleGraph.top_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      by_cases hs : s(u, v) = s(a, b)
      · exact Or.inr ⟨Sym2.eq_iff.mp hs, h⟩
      · exact Or.inl ⟨h, hs⟩
  have hDsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) D := by rw [← hsup]; exact hDsub0
  obtain ⟨colB⟩ := exists_boolColoring_of_isBipartite hbipsub.2
  have hle : H.deleteEdges {s(d₁, d₂)} ≤ H := SimpleGraph.deleteEdges_le _
  let col₀ : (H.deleteEdges {s(d₁, d₂)}).Coloring Bool :=
    SimpleGraph.Coloring.mk colB (fun {u v} h => colB.valid (hle h))
  have hpar : Even (trackLength qq) ↔ col₀ d₁ = col₀ d₂ :=
    ⟨fun h => absurd h hoddqq, fun h => absurd h (colB.valid hadj)⟩
  exact ⟨hDsub, bipartite_of_parity hext col₀ hpar⟩

/-- After deleting the edge `d₁d₂` between two branch-vertices and adding a track `qq` of length at
least three between them, `qq` is a branch of the extended host. -/
private theorem isBranch_of_replaced_edge {n m : ℕ} {H : SimpleGraph (Fin n)}
    {d₁ d₂ : Fin n} (hdne : d₁ ≠ d₂) (hadj : H.Adj d₁ d₂)
    (hdeg₁ : 3 ≤ (H.neighborSet d₁).ncard) (hdeg₂ : 3 ≤ (H.neighborSet d₂).ncard)
    {D : SimpleGraph (Fin n ⊕ Fin m)} {qq : List (Fin n ⊕ Fin m)}
    (hext : IsBranchExtension (H.deleteEdges {s(d₁, d₂)}) d₁ d₂ D Sum.inl qq)
    (hqq3 : 3 ≤ qq.length) :
    IsBranch D qq := by
  classical
  have hns₁ : (H.deleteEdges {s(d₁, d₂)}).neighborSet d₁ = H.neighborSet d₁ \ {d₂} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      SimpleGraph.deleteEdges_adj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (by rw [hc])⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (Sym2.congr_right.mp (by simpa using hc))⟩
  have hns₂ : (H.deleteEdges {s(d₁, d₂)}).neighborSet d₂ = H.neighborSet d₂ \ {d₁} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      SimpleGraph.deleteEdges_adj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (by rw [hc, Sym2.eq_swap])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hc => h2 ?_⟩
      rw [Sym2.eq_swap (a := d₁) (b := d₂)] at hc
      exact Sym2.congr_right.mp (by simpa using hc)
  have hdeg₀₁ : 2 ≤ ((H.deleteEdges {s(d₁, d₂)}).neighborSet d₁).ncard := by
    rw [hns₁, Set.ncard_sdiff_singleton_of_mem hadj]
    omega
  have hdeg₀₂ : 2 ≤ ((H.deleteEdges {s(d₁, d₂)}).neighborSet d₂).ncard := by
    rw [hns₂, Set.ncard_sdiff_singleton_of_mem hadj.symm]
    omega
  have hbv₁ : Sum.inl d₁ ∈ branchVertices D :=
    mem_branchVertices_iff.mpr (ext_end_degree hext hdeg₀₁ hqq3)
  have hbv₂ : Sum.inl d₂ ∈ branchVertices D :=
    mem_branchVertices_iff.mpr (ext_end_degree (ext_symm hext) hdeg₀₂ (by simpa using hqq3))
  have hint : ∀ w ∈ trackInterior qq, w ∉ branchVertices D := by
    intro w hw hcon
    have h1 : 3 ≤ (D.neighborSet w).ncard := mem_branchVertices_iff.mp hcon
    have h2 := ext_interior_degree hext hw
    omega
  exact isBranch_of_ends_branch hext.track (fun h => hdne (Sum.inl_injective h)) hint hbv₁ hbv₂

/-! ### The construction -/

omit [DecidableEq V] [Fintype V] in
/-- Deleting the edge `s(d₁, d₂)` from `H` and adjoining `P` as a new branch yields an extended
host graph `D`, track `qq`, and line-graph isomorphism `psi` agreeing with `phi` on surviving
edges. -/
private lemma exists_replaced_edge_extension [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (phi : H.lineGraph ≃g G.induce K)
    {N : Fin n → Set V}
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    {d₁ d₂ : Fin n} (hdne : d₁ ≠ d₂) (hadj : H.Adj d₁ d₂)
    {x : V} (hx : (↑(phi ⟨s(d₁, d₂), hadj⟩) : V) = x)
    {P : List V} {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ u ∈ P, u ∉ K)
    (hfirst : ∀ v ∈ N d₁ \ {x}, G.Adj p₁ v) (hlast : ∀ v ∈ N d₂ \ {x}, G.Adj p₂ v)
    (hno : ∀ u ∈ P, ∀ v ∈ K, v ≠ x → G.Adj u v →
      (u = p₁ ∧ v ∈ N d₁ \ {x}) ∨ (u = p₂ ∧ v ∈ N d₂ \ {x})) :
    let H₀ := H.deleteEdges {s(d₁, d₂)}
    ∃ (D : SimpleGraph (Fin n ⊕ Fin (P.length - 1)))
      (qq : List (Fin n ⊕ Fin (P.length - 1)))
      (psi : D.lineGraph ≃g G.induce (K \ {x} ∪ {v : V | v ∈ P})),
      IsBranchExtension H₀ d₁ d₂ D Sum.inl qq ∧
      qq.length = P.length + 1 ∧
      (∀ (e : Sym2 (Fin n)), e ∈ H₀.edgeSet → ∀ (he : e ∈ H.edgeSet)
        (hd : Sym2.map (@Sum.inl (Fin n) (Fin (P.length - 1))) e ∈ D.edgeSet),
        (↑(psi ⟨Sym2.map (@Sum.inl (Fin n) (Fin (P.length - 1))) e, hd⟩) : V)
          = (↑(phi ⟨e, he⟩) : V)) := by
  have := Fintype.ofFinite V
  intro H₀
  have hH₀sub : ∀ e : Sym2 (Fin n), e ∈ H₀.edgeSet → e ∈ H.edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_deleteEdges] at he; exact he.1
  have hH₀ne : ∀ e : Sym2 (Fin n), e ∈ H₀.edgeSet → e ≠ s(d₁, d₂) := fun e he hcon => by
    rw [SimpleGraph.edgeSet_deleteEdges] at he; exact he.2 (by rw [hcon]; rfl)
  obtain ⟨phi₀, hphi₀⟩ := deleted_iso phi hadj hx
  have hmemN : ∀ (c : Fin n) (e : Sym2 (Fin n)) (he : e ∈ H₀.edgeSet), c ∈ e →
      (↑(phi ⟨e, hH₀sub e he⟩) : V) ∈ N c \ {x} := fun c e he hce =>
    ⟨by rw [hN c]; exact ⟨e, hH₀sub e he, ⟨hH₀sub e he, hce⟩, rfl⟩, fun hcon =>
      hH₀ne e he (congrArg Subtype.val
        (phi.injective (Subtype.ext (by simpa using hcon.trans hx.symm))))⟩
  have hno' : ∀ u ∈ P, ∀ y ∈ K \ {x}, G.Adj u y →
      (u = p₁ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H₀.edgeSet), d₁ ∈ e ∧
        y = (↑(phi₀ ⟨e, he⟩) : V)) ∨
      (u = p₂ ∧ ∃ (e : Sym2 (Fin n)) (he : e ∈ H₀.edgeSet), d₂ ∈ e ∧
        y = (↑(phi₀ ⟨e, he⟩) : V)) := by
    intro u hu y hy hadjuy
    have hcvt : ∀ (c : Fin n), y ∈ N c \ {x} →
        ∃ (e : Sym2 (Fin n)) (he : e ∈ H₀.edgeSet), c ∈ e ∧ y = (↑(phi₀ ⟨e, he⟩) : V) := by
      intro c hyc; rw [hN c] at hyc
      obtain ⟨e, he, ⟨-, hce⟩, hval⟩ := hyc.1
      have hene : e ≠ s(d₁, d₂) := fun hcon => hyc.2 (by
        rw [hval, ← hx]; exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext hcon))
      have he₀ : e ∈ H₀.edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he, by simpa using hene⟩
      exact ⟨e, he₀, hce, by rw [hphi₀ e he₀ he]; exact hval⟩
    rcases hno u hu y hy.1 hy.2 hadjuy with ⟨h, hm⟩ | ⟨h, hm⟩
    · exact Or.inl ⟨h, hcvt d₁ hm⟩
    · exact Or.inr ⟨h, hcvt d₂ hm⟩
  obtain ⟨D, qq, psi, hext, hqqlen, hcompat0, -⟩ :=
    exists_branchExtension_lineGraph_iso G H₀ (K \ {x}) phi₀ P p₁ p₂ hP
      (fun u hu hmem => hPK u hu hmem.1) d₁ d₂ hdne (fun hcon => hH₀ne _ hcon rfl)
      (fun e he hce => by rw [hphi₀ e he (hH₀sub e he)]; exact hfirst _ (hmemN d₁ e he hce))
      (fun e he hce => by rw [hphi₀ e he (hH₀sub e he)]; exact hlast _ (hmemN d₂ e he hce)) hno'
  exact ⟨D, qq, psi, hext, hqqlen, fun e he₀ he hd => by
    rw [hcompat0 e he₀ hd, hphi₀ e he₀ he]⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `L(H)` be an appearance of `K₄` in `G`, given by `φ`, with cliques `N c`. Let `q` be a track
from the branch-vertex `d₁` to the branch-vertex `d₂` that carries the path `R`, where `N d₁` and `N
d₂` both meet `R` only in `x`. Let `P` be a path of even length from `p₁` to `p₂`, with `p₁ ≠ p₂`.
Suppose `p₁` is complete to `N d₁` minus `x`, `p₂` is complete to `N d₂` minus `x`, and these are
the only edges from `P` to `K` other than edges to `x`. Then `G` has an overshadowed appearance of
`K₄`. -/
theorem exists_overshadowed_of_even_path_at_edge_branch [Finite V] (G : SimpleGraph V) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K) (N : Fin n → Set V)
    (hN : ∀ c, N c = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (x : V)
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqt : IsTrackFrom H q d₁ d₂)
    (hRset : {v | v ∈ R} = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (hR₁ : N d₁ ∩ {v | v ∈ R} = {x}) (hR₂ : N d₂ ∩ {v | v ∈ R} = {x})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hne : p₁ ≠ p₂)
    (hfirst : ∀ v ∈ N d₁ \ {x}, G.Adj p₁ v)
    (hlast : ∀ v ∈ N d₂ \ {x}, G.Adj p₂ v)
    (hno : ∀ u ∈ P, ∀ v ∈ K, v ≠ x → G.Adj u v →
      (u = p₁ ∧ v ∈ N d₁ \ {x}) ∨ (u = p₂ ∧ v ∈ N d₂ \ {x}))
    (heven : Even (pathLength P)) :
    ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧
        IsOvershadowedAppearance G H' K' psi := by
  have := Fintype.ofFinite V
  classical
  have hx₁ : x ∈ N d₁ := (hR₁.symm.subset (Set.mem_singleton x)).1
  have hxRmem : x ∈ {v | v ∈ R} := (hR₁.symm.subset (Set.mem_singleton x)).2
  have hx₂ : x ∈ N d₂ := (hR₂.symm.subset (Set.mem_singleton x)).1
  have hqlen : 2 ≤ q.length := by
    rw [hRset] at hxRmem; obtain ⟨-, -, ⟨i, hi, -⟩, -⟩ := hxRmem; omega
  have hdne : d₁ ≠ d₂ := ends_ne_of_two_le_length hqt hqlen
  obtain ⟨hadj, hx⟩ := adj_of_short_branch phi hN hdne hx₁ hx₂
  have hdeg2 : ∀ w : Fin n, 2 ≤ (H.neighborSet w).ncard :=
    fun w => two_le_degree_of_isSubdivision k4_three_connected happ.isBipartiteSubdivision.1 w
  have hdeg₁ : 3 ≤ (H.neighborSet d₁).ncard := mem_branchVertices_iff.mp hd₁
  have hdeg₂ : 3 ≤ (H.neighborSet d₂).ncard := mem_branchVertices_iff.mp hd₂
  obtain ⟨col2⟩ : Nonempty (H.Coloring (Fin 2)) := happ.isBipartiteSubdivision.2
  have hPK : ∀ u ∈ P, u ∉ K :=
    path_off_appearance phi col2 hdeg2 hN hdeg₁ hdeg₂ hadj hx hne hfirst hlast hno
  have hlenP : 2 ≤ P.length := by
    by_contra hc
    have h0 : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp (by omega : P.length = 1)
    have h1 := hP.head?_eq; have h2 := hP.getLast?_eq; rw [hz] at h1 h2
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact hne (h1.symm.trans h2)
  set H₀ : SimpleGraph (Fin n) := H.deleteEdges {s(d₁, d₂)}
  have hH₀sub : ∀ e : Sym2 (Fin n), e ∈ H₀.edgeSet → e ∈ H.edgeSet := fun _ he => by
    rw [SimpleGraph.edgeSet_deleteEdges] at he
    exact he.1
  have hnotin : s(d₁, d₂) ∉ H₀.edgeSet := fun hcon => by
    rw [SimpleGraph.edgeSet_deleteEdges] at hcon
    exact hcon.2 rfl
  obtain ⟨D, qq, psi, hext, hqqlen, hcompat⟩ :=
    exists_replaced_edge_extension phi hN hdne hadj hx hP hPK hfirst hlast hno
  have hlenqq : trackLength qq = P.length := by simp only [trackLength, hqqlen]; omega
  have hPlen3 : 3 ≤ P.length := by rcases heven with ⟨k, hk⟩; simp only [pathLength] at hk; omega
  have hoddqq : ¬ Even (trackLength qq) := by
    rw [hlenqq]; rcases heven with ⟨k, hk⟩; simp only [pathLength] at hk; rintro ⟨j, hj⟩; omega
  obtain ⟨hDsub, hbip⟩ :=
    bipartite_subdivision_of_replaced_edge happ.isBipartiteSubdivision hd₁ hd₂ hadj hext hoddqq
  have hbranchD : IsBranch D qq := isBranch_of_replaced_edge hdne hadj hdeg₁ hdeg₂ hext (by omega)
  have hxswap : (↑(phi ⟨s(d₂, d₁), hadj.symm⟩) : V) = x := by
    rw [← hx]; exact congrArg (fun t : H.edgeSet => (↑(phi t) : V)) (Subtype.ext Sym2.eq_swap)
  have hover : IsOvershadowedAppearance G D (K \ {x} ∪ {v : V | v ∈ P}) psi :=
    ⟨qq, Sum.inl d₁, Sum.inl d₂, hbranchD, hext.track, Nat.not_even_iff_odd.mp hoddqq,
      by rw [hlenqq]; exact hPlen3, x,
      miss_subsingleton phi hH₀sub hadj hx hnotin hext psi
        (fun e he₀ hd => hcompat e he₀ (hH₀sub e he₀) hd),
      miss_subsingleton phi hH₀sub hadj.symm hxswap (by rw [Sym2.eq_swap]; exact hnotin)
        (ext_symm hext) psi (fun e he₀ hd => hcompat e he₀ (hH₀sub e he₀) hd)⟩
  let ee := Fintype.equivFin (Fin n ⊕ Fin (P.length - 1))
  let θ : D ≃g D.map ee.toEmbedding := SimpleGraph.Iso.map ee D
  exact ⟨Fintype.card (Fin n ⊕ Fin (P.length - 1)), D.map ee.toEmbedding, K \ {x} ∪ {v : V | v ∈ P},
    (lineGraphIso θ).symm.trans psi,
    ⟨⟨isSubdivision_of_iso θ hDsub, SimpleGraph.Colorable.of_hom θ.symm.toHom hbip⟩,
      ⟨(lineGraphIso θ).symm.trans psi⟩⟩,
    overshadowed_map θ psi hover⟩

end PaperLib.PerfectGraph
