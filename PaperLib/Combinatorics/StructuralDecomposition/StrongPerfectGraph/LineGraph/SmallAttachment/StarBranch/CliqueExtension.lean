/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Extending the third path through the clique at `c`

The third path of the link runs along the rung of the shortest track from `w` to `c`, then through
the clique at `c` into `F`. This file builds the part after the rung: a neighbour of `p₁` in the
clique at `c` when needed, followed by a piece of `P`.

## Main results

* `exists_star_extension`: the third path after its rung, through the clique at `c` into `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- Vertices of `P` are outside the appearance. -/
theorem mem_P_not_mem_K (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) {u : V}
    (hu : u ∈ P) : u ∉ K := by
  have hF : F ⊆ Kᶜ := h.ready.subset_compl
  have : u ∈ F := by rw [← StarBranchContext.vertexSet_eq h]; exact hu
  exact hF this

/-- An edge of `G` between the rung of the minimal track and `P` runs from the last vertex of
that rung to `p₁`. -/
private theorem rung_adj_P (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    {S₂ : List (Fin n)} {w : Fin n} (hS₂ : IsTrackFrom H S₂ w c) (hlen₂ : 2 ≤ S₂.length)
    (hS₂q : ∀ z ∈ S₂, z ∉ q) {u y : V} (hu : u ∈ P)
    (hy : y ∈ trackRung φ S₂ hS₂.isTrackList) (hadj : G.Adj y u) :
    y = lastRungVertex φ S₂ hS₂.isTrackList hlen₂ ∧ u = p₁ := by
  classical
  obtain ⟨e, he, heS, rfl⟩ := (mem_trackRung_iff φ hS₂.isTrackList).mp hy
  have hyK : (φ ⟨e, he⟩ : V) ∈ K := (φ ⟨e, he⟩).property
  rcases edges_of_disjoint h (star_disjoint_branch h hcq) u hu _ hyK hadj.symm with hh | hh
  · refine ⟨?_, hh.1⟩
    -- the edge lies in the star at `c`, hence contains `c`, hence is the last edge
    have hstar : (φ ⟨e, he⟩ : V) ∈ edgeImage φ (H.incidenceSet c) := by
      rw [← StarBranchContext.star_eq h c]; exact hh.2
    have hce : e ∈ H.incidenceSet c := (image_mem_iff (φ := φ) he).mp hstar
    have := edge_eq_lastTrackEdge hS₂ hlen₂ heS hce.2
    exact congrArg (fun t : H.edgeSet => (φ t : V)) (Subtype.ext this)
  · exfalso
    have heq : e ∈ trackEdges q := (image_mem_iff (φ := φ) he).mp hh.2
    obtain ⟨i, hi, rfl⟩ := heq
    obtain ⟨j, hj, hje⟩ := heS
    have : q[i]'(by omega) ∈ S₂ := by
      have : q[i]'(by omega) ∈ s(S₂[j]'(by omega), S₂[j + 1]'hj) := by
        rw [← hje]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp this with hh' | hh' <;> rw [hh'] <;> exact List.getElem_mem _
    exact hS₂q _ this (List.getElem_mem _)

/-- The last step of `exists_star_extension_strong`, when a new star vertex `a` is needed. The
vertex `a` is not on the rung and is adjacent to the last vertex of the rung. So the path
`[a] ++ Q₀` has the required properties. -/
private theorem star_extension_of_new_vertex {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∉ q) {S₂ : List (Fin n)} {hlen₂ : 2 ≤ S₂.length} (w : Fin n)
    (hS₂ : IsTrackFrom H S₂ w c) (hS₂q : ∀ z ∈ S₂, z ∉ q)
    (hchord : ∀ y ∈ S₂, H.Adj c y → y = S₂[S₂.length - 2]) {Q₀ : List V} {yend : V}
    (hQ₀P : ∀ u ∈ Q₀, u ∈ P) {A : Set (Fin n)} (hQ₀K : ∀ u ∈ Q₀, u ∉ K)
    (hrungK : ∀ y ∈ trackRung φ S₂ (IsTrackFrom.isTrackList hS₂), y ∈ K)
    (hcase : ¬G.Adj p₁ (lastRungVertex φ S₂ (IsTrackFrom.isTrackList hS₂) hlen₂)) {x : Fin n}
    {hx : s(c, x) ∈ H.edgeSet} (hxA : x ∉ S₂ → x ∉ A) {a : V} (ha : a = (φ ⟨s(c, x), hx⟩ : V))
    (hax : G.Adj p₁ a) (haK : a ∈ K) (hxS₂ : x ∉ S₂) (hxA' : x ∉ A)
    (hacross : ∀ u ∈ Q₀, G.Adj a u ↔ u = p₁) (hQ : IsPathFrom G ([a] ++ Q₀) a yend) :
    ∃ (Q : List V) (z : V), IsPathFrom G Q z yend ∧ (∀ u ∈ Q,
      u ∉ trackRung φ S₂ (IsTrackFrom.isTrackList hS₂)) ∧ (∀ u ∈ Q,
      ∀ y ∈ trackRung φ S₂ (IsTrackFrom.isTrackList hS₂), G.Adj y u ↔
      y = lastRungVertex φ S₂ (IsTrackFrom.isTrackList hS₂) hlen₂ ∧ u = z) ∧ (∀ u ∈ Q, u ∈ Q₀ ∨
      ∃ (x : Fin n) (hx : s(c, x) ∈ H.edgeSet), x ∉ A ∧ u = ↑(φ ⟨s(c, x), hx⟩)) ∧ ∀ u ∈ Q₀,
      u ∈ Q := by
  subst ha
  set a : V := (φ ⟨s(c, x), hx⟩ : V) with ha
  -- the new star vertex is not on the rung
  have hanotrung : a ∉ trackRung φ S₂ hS₂.isTrackList := by
    intro hmem
    obtain ⟨e, he, heS, hae⟩ := (mem_trackRung_iff φ hS₂.isTrackList).mp hmem
    have : s(c, x) = e := congrArg Subtype.val (φ.injective (Subtype.ext hae))
    obtain ⟨j, hj, hje⟩ := heS
    apply hxS₂
    have : x ∈ s(S₂[j]'(by omega), S₂[j + 1]'hj) := by
      rw [← hje, ← this]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp this with hh | hh <;> rw [hh] <;> exact List.getElem_mem _
  have halast : G.Adj (lastRungVertex φ S₂ hS₂.isTrackList hlen₂) a := by
    apply φ.map_rel_iff.mpr
    refine ⟨fun hh => ?_, c, lastTrackEdge_contains hS₂ hlen₂, Sym2.mem_mk_left _ _⟩
    · -- the two edges are different, since `x` is not on the track
      have hlt : lastTrackEdge S₂ hlen₂ = s(c, x) := congrArg Subtype.val hh
      apply hxS₂
      have : x ∈ lastTrackEdge S₂ hlen₂ := by rw [hlt]; exact Sym2.mem_mk_right _ _
      simp only [lastTrackEdge] at this
      rcases Sym2.mem_iff.mp this with hh' | hh' <;> rw [hh'] <;> exact List.getElem_mem _
  refine ⟨[a] ++ Q₀, a, hQ, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu' | hu'
    · rw [List.mem_singleton] at hu'; subst hu'; exact hanotrung
    · exact fun hmem => hQ₀K u hu' (hrungK u hmem)
  · intro u hu y hy
    rcases List.mem_append.mp hu with hu' | hu'
    · rw [List.mem_singleton] at hu'
      subst hu'
      constructor
      · intro hadj
        refine ⟨?_, rfl⟩
        obtain ⟨e, he, heS, rfl⟩ := (mem_trackRung_iff φ hS₂.isTrackList).mp hy
        obtain ⟨hne, z, hze, hza⟩ :=
          SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_rel_iff.mp hadj)
        have hz : z = c ∨ z = x := by simpa using hza
        rcases hz with rfl | rfl
        · exact congrArg (fun t : H.edgeSet => (φ t : V))
            (Subtype.ext (edge_eq_lastTrackEdge hS₂ hlen₂ heS hze))
        · exfalso
          apply hxS₂
          obtain ⟨j, hj, hje⟩ := heS
          have : z ∈ s(S₂[j]'(by omega), S₂[j + 1]'hj) := by rw [← hje]; exact hze
          rcases Sym2.mem_iff.mp this with hh | hh <;> rw [hh] <;> exact List.getElem_mem _
      · rintro ⟨rfl, -⟩
        exact halast
    · constructor
      · intro hadj
        exfalso
        obtain ⟨hy1, hu1⟩ := rung_adj_P h hcq hS₂ hlen₂ hS₂q (hQ₀P u hu') hy hadj
        rw [hy1, hu1] at hadj
        exact hcase hadj.symm
      · rintro ⟨-, hua⟩
        exact absurd (hua ▸ haK) (hQ₀K u hu')
  · intro u hu
    rcases List.mem_append.mp hu with hu' | hu'
    · rw [List.mem_singleton] at hu'
      exact Or.inr ⟨x, hx, hxA', hu'.trans ha⟩
    · exact Or.inl hu'
  · intro u hu
    exact List.mem_append.mpr (Or.inr hu)

/-- The extension of the third path after its rung, as in `exists_star_extension`, together with the
fact that each of its vertices is a vertex of `Q₀` or the added clique vertex. So the extension
avoids `p₂` when `Q₀` does. -/
theorem exists_star_extension_strong
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    {S₂ : List (Fin n)} {w : Fin n} (hS₂ : IsTrackFrom H S₂ w c) (hlen₂ : 2 ≤ S₂.length)
    (hS₂q : ∀ z ∈ S₂, z ∉ q)
    (hchord : ∀ y : Fin n, y ∈ S₂ → H.Adj c y → y = S₂[S₂.length - 2]'(by omega))
    {Q₀ : List V} {yend : V} (hQ₀ : IsPathFrom G Q₀ p₁ yend) (hQ₀P : ∀ u ∈ Q₀, u ∈ P)
    (A : Set (Fin n))
    (hstar : ∃ (x : Fin n) (hx : s(c, x) ∈ H.edgeSet),
        G.Adj p₁ (φ ⟨s(c, x), hx⟩ : V) ∧ (x ∉ S₂ → x ∉ A)) :
    ∃ (Q : List V) (z : V), IsPathFrom G Q z yend ∧
      (∀ u ∈ Q, u ∉ trackRung φ S₂ hS₂.isTrackList) ∧
      (∀ u ∈ Q, ∀ y ∈ trackRung φ S₂ hS₂.isTrackList,
        (G.Adj y u ↔ (y = lastRungVertex φ S₂ hS₂.isTrackList hlen₂ ∧ u = z))) ∧
      (∀ u ∈ Q, u ∈ Q₀ ∨ ∃ (x : Fin n) (hx : s(c, x) ∈ H.edgeSet),
          x ∉ A ∧ u = (φ ⟨s(c, x), hx⟩ : V)) ∧
      (∀ u ∈ Q₀, u ∈ Q) := by
  classical
  have hp₁Q₀ : p₁ ∈ Q₀ := List.mem_of_mem_head? hQ₀.head?_eq
  have hQ₀K : ∀ u ∈ Q₀, u ∉ K := fun u hu => mem_P_not_mem_K h (hQ₀P u hu)
  have hrungK : ∀ y ∈ trackRung φ S₂ hS₂.isTrackList, y ∈ K := trackRung_subset_K φ S₂
      hS₂.isTrackList
  by_cases hcase : G.Adj p₁ (lastRungVertex φ S₂ hS₂.isTrackList hlen₂)
  · -- the neighbour of `p₁` in the star is already the last vertex of the rung
    refine ⟨Q₀, p₁, hQ₀, ?_, ?_, fun u hu => Or.inl hu, fun u hu => hu⟩
    · exact fun u hu hmem => hQ₀K u hu (hrungK u hmem)
    · intro u hu y hy
      constructor
      · exact fun hadj => rung_adj_P h hcq hS₂ hlen₂ hS₂q (hQ₀P u hu) hy hadj
      · rintro ⟨rfl, rfl⟩
        exact hcase.symm
  · -- a genuinely new star vertex is needed
    obtain ⟨x, hx, hax, hxA⟩ := hstar
    set a : V := (φ ⟨s(c, x), hx⟩ : V) with ha
    have haK : a ∈ K := (φ ⟨s(c, x), hx⟩).property
    have hxS₂ : x ∉ S₂ := by
      intro hmem
      apply hcase
      have hxadj : H.Adj c x := (SimpleGraph.mem_edgeSet H).mp hx
      have hxe : x = S₂[S₂.length - 2]'(by omega) := hchord x hmem hxadj
      have hclast : S₂[S₂.length - 1]'(by omega) = c := by
        have hh := hS₂.getLast?_eq
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
        exact Option.some_injective _ hh
      have : s(c, x) = lastTrackEdge S₂ hlen₂ := by
        rw [hxe, ← hclast]
        simp only [lastTrackEdge]
        exact Sym2.eq_swap
      have : a = lastRungVertex φ S₂ hS₂.isTrackList hlen₂ :=
        congrArg (fun t : H.edgeSet => (φ t : V)) (Subtype.ext this)
      rw [← this]
      exact hax
    have hxA' : x ∉ A := hxA hxS₂
    -- `a` sees exactly `p₁` inside `P`
    have hacross : ∀ u ∈ Q₀, (G.Adj a u ↔ u = p₁) := by
      intro u hu
      constructor
      · intro hadj
        rcases edges_of_disjoint h (star_disjoint_branch h hcq) u (hQ₀P u hu) a haK hadj.symm
          with hh | hh
        · exact hh.1
        · exact absurd hh.2 (fun hmem => Set.disjoint_left.mp (star_disjoint_branch h hcq)
            (by
                rw [StarBranchContext.star_eq h c]; exact ⟨s(c, x), hx, ⟨hx, Sym2.mem_mk_left _ _⟩,
                    ha⟩) hmem)
      · rintro rfl
        exact hax.symm
    have hQ : IsPathFrom G ([a] ++ Q₀) a yend := by
      refine glue_path ⟨isPathList_singleton G a, rfl, rfl⟩ hQ₀ ?_ ?_
      · intro z hz
        rw [List.mem_singleton] at hz
        rw [hz]
        exact fun hmem => hQ₀K a hmem haK
      · intro z hz u hu
        rw [List.mem_singleton] at hz
        subst hz
        rw [hacross u hu]
        simp
    exact star_extension_of_new_vertex h hcq w hS₂ hS₂q hchord hQ₀P hQ₀K hrungK hcase hxA rfl hax
      haK hxS₂ hxA' hacross hQ

/-- Let `Q₀` be an induced path inside `P` that starts at `p₁`. Then `Q₀`, preceded if needed by a
neighbour of `p₁` in the clique at `c` whose edge avoids the vertices in `A`, extends the rung of
the track from `w` to `c` into an induced path. -/
theorem exists_star_extension
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    {S₂ : List (Fin n)} {w : Fin n} (hS₂ : IsTrackFrom H S₂ w c) (hlen₂ : 2 ≤ S₂.length)
    (hS₂q : ∀ z ∈ S₂, z ∉ q)
    (hchord : ∀ y : Fin n, y ∈ S₂ → H.Adj c y → y = S₂[S₂.length - 2]'(by omega))
    {Q₀ : List V} {yend : V} (hQ₀ : IsPathFrom G Q₀ p₁ yend) (hQ₀P : ∀ u ∈ Q₀, u ∈ P)
    (A : Set (Fin n))
    (hstar : ∃ (x : Fin n) (hx : s(c, x) ∈ H.edgeSet),
        G.Adj p₁ (φ ⟨s(c, x), hx⟩ : V) ∧ (x ∉ S₂ → x ∉ A)) :
    ∃ (Q : List V) (z : V), IsPathFrom G Q z yend ∧
      (∀ u ∈ Q, u ∉ trackRung φ S₂ hS₂.isTrackList) ∧
      (∀ u ∈ Q, ∀ y ∈ trackRung φ S₂ hS₂.isTrackList,
        (G.Adj y u ↔ (y = lastRungVertex φ S₂ hS₂.isTrackList hlen₂ ∧ u = z))) ∧
      (∀ u ∈ Q, u ∈ P ∨ ∃ (x : Fin n) (hx : s(c, x) ∈ H.edgeSet),
          x ∉ A ∧ u = (φ ⟨s(c, x), hx⟩ : V)) ∧
      (∀ u ∈ Q₀, u ∈ Q) := by
  obtain ⟨Q, z, hQ, h1, h2, h3, h4⟩ :=
    exists_star_extension_strong h hcq hS₂ hlen₂ hS₂q hchord hQ₀ hQ₀P A hstar
  exact ⟨Q, z, hQ, h1, h2, fun u hu => (h3 u hu).imp (fun hh => hQ₀P u hh) id, h4⟩

end PaperLib.PerfectGraph
