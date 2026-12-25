/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Adding a track between two vertices

Let `D` be the graph `H` with a new track `q` from `c₁` to `c₂`, as in `IsBranchExtension`. This
file shows where the old and the new part of `D` meet, and it carries two structures of `H` over to
`D`. A two-colouring of `H` extends to `D` when the length of `q` has the parity given by the
colours of `c₁` and `c₂`. If `H` is a subdivision of `J` in which `c₁` and `c₂` are the images of
two nonadjacent vertices of `J`, then `D` is a subdivision of `J` with one more edge.

## Main results

* `IsBranchExtension.map`, `IsBranchExtension.reverse`: an isomorphic graph, and the track read
  backwards
* `IsBranchExtension.apply_eq_getElem_iff`, `IsBranchExtension.eq_or_eq_of_mem`: only the ends of
  `q` are old vertices
* `IsBranchExtension.disjoint_trackEdges`: the edges of `q` are new
* `IsBranchExtension.isBipartite_of_parity`: when `D` is bipartite
* `IsSubdivisionWith.exists_sup_edge`: when `D` is a subdivision

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A branch extension stays one when the extended graph is replaced by an isomorphic graph. -/
theorem IsBranchExtension.map {W Vx Wx : Type*} {H : SimpleGraph W} {c₁ c₂ : W}
    {A : SimpleGraph Vx} {B : SimpleGraph Wx} (ψ : A ≃g B) {ρ : W → Vx} {q : List Vx}
    (h : IsBranchExtension H c₁ c₂ A ρ q) : IsBranchExtension H c₁ c₂ B (ψ ∘ ρ) (q.map ψ) where
  inj := (EquivLike.injective ψ).comp h.inj
  map_adj x y hxy := ψ.map_adj_iff.mpr (h.map_adj x y hxy)
  track := h.track.map (EquivLike.injective ψ) fun _ _ => ψ.map_adj_iff.mpr
  length := by simpa using h.length
  notMem_range x hx := by
    rw [interior_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rintro ⟨w, hw⟩
    exact h.notMem_range y hy ⟨w, EquivLike.injective ψ hw⟩
  cover x := by
    obtain ⟨y, rfl⟩ := EquivLike.surjective ψ x
    rw [interior_map]
    exact (h.cover y).imp (fun ⟨w, hw⟩ => ⟨w, congrArg ψ hw⟩) List.mem_map_of_mem
  edges := by
    rw [← edgeSet_image_of_iso ψ, h.edges, Set.image_union, trackEdges_map, Set.image_image]
    simp only [Sym2.map_map]

variable {W Z : Type*} {H : SimpleGraph W} {D : SimpleGraph Z} {c₁ c₂ : W} {ρ : W → Z} {q : List Z}

/-- Reading the new track backwards exchanges its two ends. -/
theorem IsBranchExtension.reverse (h : IsBranchExtension H c₁ c₂ D ρ q) :
    IsBranchExtension H c₂ c₁ D ρ q.reverse where
  inj := h.inj
  map_adj := h.map_adj
  track := h.track.reverse
  length := by simpa using h.length
  notMem_range x hx := h.notMem_range x (mem_interior_reverse.mp hx)
  cover x := (h.cover x).imp_right mem_interior_reverse.mpr
  edges := by rw [h.edges, trackEdges_reverse]

/-- An old vertex is an entry of the new track only as its first end `c₁` or its last end `c₂`. -/
theorem IsBranchExtension.apply_eq_getElem_iff (h : IsBranchExtension H c₁ c₂ D ρ q) {c : W} {k : ℕ}
    (hk : k < q.length) : ρ c = q[k] ↔ k = 0 ∧ c = c₁ ∨ k + 1 = q.length ∧ c = c₂ := by
  have h0 := h.track.getElem_zero (by omega)
  have hl := h.track.getElem_last (by omega)
  have hnd := h.track.nodup
  constructor
  · intro hc
    rcases h.track.eq_or_eq_of_notMem_interior (List.getElem_mem hk)
      (fun hi => h.notMem_range _ hi ⟨c, hc⟩) with h' | h'
    · exact Or.inl ⟨hnd.getElem_inj_iff.mp (h'.trans h0.symm), h.inj (hc.trans h')⟩
    · have := hnd.getElem_inj_iff.mp (h'.trans hl.symm)
      exact Or.inr ⟨by omega, h.inj (hc.trans h')⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hk', rfl⟩)
    · exact h0.symm
    · exact hl.symm.trans (getElem_congr_idx (by omega))

/-- An old vertex on the new track is one of its ends. -/
theorem IsBranchExtension.eq_or_eq_of_mem (h : IsBranchExtension H c₁ c₂ D ρ q) {c : W}
    (hc : ρ c ∈ q) : c = c₁ ∨ c = c₂ := by
  obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.mp hc
  exact ((h.apply_eq_getElem_iff hj).mp hjc.symm).imp And.right And.right

/-- If the ends of the new track are nonadjacent in the old graph, then no edge is both old and
new. -/
theorem IsBranchExtension.disjoint_trackEdges (h : IsBranchExtension H c₁ c₂ D ρ q)
    (hn : ¬ H.Adj c₁ c₂) : Disjoint (Sym2.map ρ '' H.edgeSet) (trackEdges q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩ heq
  induction e with | mk x y
  rcases h.eq_or_eq_of_mem (ends_mem_of_mem_trackEdges heq (Sym2.mem_mk_left ..)) with rfl | rfl <;>
    rcases h.eq_or_eq_of_mem (ends_mem_of_mem_trackEdges heq (Sym2.mem_mk_right ..)) with rfl | rfl
  exacts [he.ne rfl, hn he, hn he.symm, he.ne rfl]

/-- Let `D` be `H` with a new track `q` between `c₁` and `c₂`, and let `col` be a two-colouring of
`H`. If `q` is even exactly when `c₁` and `c₂` have the same colour, then `D` is bipartite. The
colours alternate along `q`. -/
theorem IsBranchExtension.isBipartite_of_parity (hext : IsBranchExtension H c₁ c₂ D ρ q)
    (col : H.Coloring Bool) (hpar : Even (pathLength q) ↔ col c₁ = col c₂) : D.IsBipartite := by
  classical
  let color : Z → Bool := fun v =>
    if h : ∃ u, ρ u = v then col h.choose else xor (col c₁) (decide (Odd (q.idxOf v)))
  have hold : ∀ u, color (ρ u) = col u := fun u => by
    have h : ∃ w, ρ w = ρ u := ⟨u, rfl⟩
    simp only [color, dite_eq_left h, hext.inj h.choose_spec]
  have hpath : ∀ i (hi : i < q.length), color q[i] = xor (col c₁) (decide (Odd i)) := by
    intro i hi
    by_cases hr : ∃ u, ρ u = q[i]
    · obtain ⟨u, hu⟩ := hr
      rw [← hu, hold]
      rcases (hext.apply_eq_getElem_iff hi).mp hu with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
      · simp
      · rw [pathLength, ← h, Nat.add_sub_cancel] at hpar
        simp only [← Nat.not_even_iff_odd, hpar]
        cases col c₁ <;> cases col u <;> simp
    · simp only [color, dite_eq_right hr, hext.track.nodup.idxOf_getElem i hi]
  have c : D.Coloring Bool := SimpleGraph.Coloring.mk color fun {u v} huv => by
    have he : s(u, v) ∈ D.edgeSet := huv
    rw [hext.edges] at he
    rcases he with ⟨e, he, heq⟩ | ⟨i, hi, heq⟩
    · induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hold, hold]
          exact col.valid he
        · rw [hold, hold]
          exact (col.valid he).symm
    · have hne : color q[i] ≠ color q[i + 1] := by
        rw [hpath, hpath]
        by_cases h : Odd i <;> cases col c₁ <;> simp [h, Nat.odd_add_one]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne, hne.symm]
  exact ⟨D.recolorOfEquiv finTwoEquiv.symm c⟩

/-- Let `H` be a subdivision of `J` with branch-vertices `ι` and tracks `T`, and let `a` and `b` be
nonadjacent in `J`. If `D` is `H` with a new track `p` between `ι a` and `ι b`, then `D` is a
subdivision of `J` with the edge `ab` added, and `p` is the track of the edge `ab`. -/
theorem IsSubdivisionWith.exists_sup_edge {U W Z : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hs : IsSubdivisionWith J H ι T) {a b : U}
    (hnadj : ¬ J.Adj a b) {D : SimpleGraph Z} {rho : W → Z} {p : List Z}
    (hext : IsBranchExtension H (ι a) (ι b) D rho p) :
    ∃ R, IsSubdivisionWith (J ⊔ SimpleGraph.edge a b) D (rho ∘ ι) R ∧ R a b = p := by
  have hab : a ≠ b := ne_of_apply_ne (rho ∘ ι) (hext.track.two_le_length_iff.mp hext.length)
  obtain ⟨R, hR, hRp, hRo⟩ := (hs.map hext.inj hext.map_adj).exists_sup_edge hab hnadj hext.track
    (fun w hw ⟨u, hu⟩ => hext.notMem_range w hw ⟨ι u, hu⟩) fun w hw u v _ hwT =>
      have ⟨x, _, hx⟩ := List.mem_map.mp hwT
      hext.notMem_range w hw ⟨x, hx⟩
  have hnew : (J ⊔ SimpleGraph.edge a b).Adj a b :=
    Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
  refine ⟨R, hR.isSubdivisionWith (fun z => ?_) fun e he => ?_, hRp⟩
  · rcases hext.cover z with ⟨w, rfl⟩ | hz
    · rcases hs.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨u, v, Or.inl huv, hRo u v huv ▸ List.mem_map_of_mem (interior_subset hw)⟩
    · exact Or.inr ⟨a, b, hnew, hRp ▸ interior_subset hz⟩
  · rcases hext.edges.le he with ⟨f, hf, rfl⟩ | he
    · obtain ⟨u, v, huv, hf⟩ := hs.mem_edgeSet_iff.mp hf
      exact ⟨u, v, Or.inl huv, hRo u v huv ▸ trackEdges_map .. ▸ ⟨f, hf, rfl⟩⟩
    · exact ⟨a, b, hnew, hRp ▸ he⟩

/-! ### Example -/

/-- The triangle is the edge `01` with a new track `0, 2, 1` between its ends. -/
example : IsBranchExtension (⊤ : SimpleGraph (Fin 2)) 0 1 (⊤ : SimpleGraph (Fin 3)) Fin.castSucc
    [0, 2, 1] where
  inj := Fin.castSucc_injective 2
  map_adj := by decide
  track := ⟨isTrackList_iff_isChain.mpr ⟨by simp, by decide, by simp⟩, rfl, rfl⟩
  length := by simp
  notMem_range := by simp [interior]
  cover := by decide
  edges := by
    have h : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := Set.ext <| Sym2.ind <| by
      simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff]
      decide
    rw [h, Set.image_singleton, trackEdges_triple]
    refine Set.ext <| Sym2.ind ?_
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

end PaperLib.PerfectGraph
