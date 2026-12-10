/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.HoleCompletion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The data of the common neighbour case

This file bundles the objects of the common neighbour case: the branch `q` from `c₁` to `c₂`, its
rung `R` with ends `r₁` and `r₂`, the common neighbour `w`, and the two single attachment vertices
`a₁` and `a₂`. It records the basic facts about them. It also shows that the branch has even length,
so that the rung has an even number of vertices and `r₁ ≠ r₂`, and that `P` has an even number of
vertices.

## Main definitions

* `CommonNeighbourCase`: the hypotheses of the common neighbour case
* `CommonNeighbourCase.a₁`: the image of the edge `c₁w`
* `CommonNeighbourCase.a₂`: the image of the edge `c₂w`

## Main results

* `CommonNeighbourCase.even_rung_length`: the rung has an even number of vertices
* `CommonNeighbourCase.rung_ends_ne`: the two ends of the rung differ
* `CommonNeighbourCase.r₁_not_mem_star₂`: `r₁` is not in the clique at `c₂`
* `CommonNeighbourCase.even_path_length`: the path `P` has an even number of vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ w : Fin n}
  {q : List (Fin n)} {R : List V} {r₁ r₂ : V}

/-- The hypotheses of the common neighbour case: the two-clique context, a branch `q` from `c₁` to
`c₂` with rung `R` and rung ends `r₁, r₂`, and a common neighbour `w` of `c₁` and `c₂` such that
each attachment set is the single vertex given by the edge from `cᵢ` to `w`. -/
structure CommonNeighbourCase (G : SimpleGraph V) (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (F : Set V) (P : List V) (p₁ p₂ : V) (c₁ c₂ w : Fin n)
    (q : List (Fin n)) (R : List V) (r₁ r₂ : V) : Prop where
  ctx : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂
  branch : IsBranch H q
  from' : IsTrackFrom H q c₁ c₂
  len2 : 2 ≤ q.length
  rung : IsPathFrom G R r₁ r₂
  rungSet : {x : V | x ∈ R} = edgeImage φ (trackEdges q)
  int₁ : N c₁ ∩ {x : V | x ∈ R} = {r₁}
  int₂ : N c₂ ∩ {x : V | x ∈ R} = {r₂}
  adjw₁ : H.Adj c₁ w
  adjw₂ : H.Adj c₂ w
  off₁ : s(c₁, w) ∉ trackEdges q
  off₂ : s(c₂, w) ∉ trackEdges q
  sing₁ : ∀ x ∈ N c₁ \ {r₁}, G.Adj p₁ x → x = (φ ⟨s(c₁, w), adjw₁⟩ : V)
  sing₂ : ∀ x ∈ N c₂ \ {r₂}, G.Adj p₂ x → x = (φ ⟨s(c₂, w), adjw₂⟩ : V)
  ne₁ : ∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x
  ne₂ : ∃ x ∈ N c₂ \ {r₂}, G.Adj p₂ x

variable (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q R r₁ r₂)

/-- The vertex of the appearance given by the edge `c₁w`. -/
@[expose] def CommonNeighbourCase.a₁ (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q
    R r₁ r₂) : V :=
  (φ ⟨s(c₁, w), hc.adjw₁⟩ : V)

/-- The vertex of the appearance given by the edge `c₂w`. -/
@[expose] def CommonNeighbourCase.a₂ (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q
    R r₁ r₂) : V :=
  (φ ⟨s(c₂, w), hc.adjw₂⟩ : V)

include hc

/-! ## The two star vertices, `w`, and the two attachment vertices -/

/-- The vertices `c₁` and `c₂` are different. -/
theorem CommonNeighbourCase.stars_ne : c₁ ≠ c₂ := StarStarContext.stars_ne hc.ctx

/-- The vertex `w` is not `c₁`. -/
theorem CommonNeighbourCase.w_ne₁ : w ≠ c₁ := hc.adjw₁.ne'

/-- The vertex `w` is not `c₂`. -/
theorem CommonNeighbourCase.w_ne₂ : w ≠ c₂ := hc.adjw₂.ne'

/-- The image of an edge lies on the rung exactly when the edge lies on the branch `q`. -/
theorem CommonNeighbourCase.edge_mem_rung_iff {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) :
    (φ ⟨e, he⟩ : V) ∈ R ↔ e ∈ trackEdges q := by
  have : ((φ ⟨e, he⟩ : V) ∈ {x : V | x ∈ R}) ↔ (φ ⟨e, he⟩ : V) ∈ edgeImage φ (trackEdges q) := by
    rw [hc.rungSet]
  rw [Set.mem_ofPred_eq] at this
  rw [this, image_mem_iff he]

private theorem a₁_mem_star₁ [Finite V] : hc.a₁ ∈ N c₁ :=
  (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₁).mpr (Sym2.mem_mk_left _ _)

/-- The vertex `a₁` lies in the clique at `w`. -/
theorem CommonNeighbourCase.a₁_mem_star_w [Finite V] : hc.a₁ ∈ N w :=
  (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₁).mpr (Sym2.mem_mk_right _ _)

/-- The vertex `a₂` lies in the clique at `c₂`. -/
theorem CommonNeighbourCase.a₂_mem_star₂ [Finite V] : hc.a₂ ∈ N c₂ :=
  (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₂).mpr (Sym2.mem_mk_left _ _)

/-- The vertex `a₂` lies in the clique at `w`. -/
theorem CommonNeighbourCase.a₂_mem_star_w [Finite V] : hc.a₂ ∈ N w :=
  (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₂).mpr (Sym2.mem_mk_right _ _)

private theorem a₁_mem_K [Finite V] : hc.a₁ ∈ K :=
  StarStarContext.star_subset hc.ctx c₁ (a₁_mem_star₁ hc)

/-- The vertex `a₂` lies in the appearance. -/
theorem CommonNeighbourCase.a₂_mem_K [Finite V] : hc.a₂ ∈ K :=
    StarStarContext.star_subset hc.ctx c₂ (CommonNeighbourCase.a₂_mem_star₂ hc)

private theorem a₁_not_mem_star₂ [Finite V] : hc.a₁ ∉ N c₂ := by
  intro hmem
  have hin : c₂ ∈ s(c₁, w) :=
    (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₁).mp hmem
  rcases Sym2.mem_iff.mp hin with h | h
  · exact CommonNeighbourCase.stars_ne hc h.symm
  · exact CommonNeighbourCase.w_ne₂ hc h.symm

/-- The vertex `a₂` is not in the clique at `c₁`. -/
theorem CommonNeighbourCase.a₂_not_mem_star₁ [Finite V] : hc.a₂ ∉ N c₁ := by
  intro hmem
  have hin : c₁ ∈ s(c₂, w) :=
    (mem_star_iff (StarStarContext.star_eq hc.ctx) hc.adjw₂).mp hmem
  rcases Sym2.mem_iff.mp hin with h | h
  · exact CommonNeighbourCase.stars_ne hc h
  · exact CommonNeighbourCase.w_ne₁ hc h.symm

private theorem a₁_not_mem_R : hc.a₁ ∉ R :=
    fun hmem => hc.off₁ ((CommonNeighbourCase.edge_mem_rung_iff hc hc.adjw₁).mp hmem)

/-- The vertex `a₂` is not on the rung. -/
theorem CommonNeighbourCase.a₂_not_mem_rung : hc.a₂ ∉ R :=
    fun hmem => hc.off₂ ((CommonNeighbourCase.edge_mem_rung_iff hc hc.adjw₂).mp hmem)

private theorem a_ne [Finite V] : hc.a₁ ≠ hc.a₂ := fun hcon =>
    a₁_not_mem_star₂ hc (hcon ▸ CommonNeighbourCase.a₂_mem_star₂ hc)

private theorem a_adj [Finite V] : G.Adj hc.a₁ hc.a₂ :=
  star_adj (StarStarContext.star_eq hc.ctx) w (CommonNeighbourCase.a₁_mem_star_w hc)
      (CommonNeighbourCase.a₂_mem_star_w hc) (a_ne hc)

private theorem adj_p₁_a₁ : G.Adj p₁ hc.a₁ := by
  obtain ⟨x, hx, hadj⟩ := hc.ne₁
  have hx' := hc.sing₁ x hx hadj
  rw [hx'] at hadj
  exact hadj

/-- The end `p₂` is adjacent to `a₂`. -/
theorem CommonNeighbourCase.adj_p₂_a₂ : G.Adj p₂ hc.a₂ := by
  obtain ⟨x, hx, hadj⟩ := hc.ne₂
  have hx' := hc.sing₂ x hx hadj
  rw [hx'] at hadj
  exact hadj

private theorem not_adj_p₁_a₂ [Finite V] : ¬ G.Adj p₁ hc.a₂ := fun hadj =>
  CommonNeighbourCase.a₂_not_mem_star₁ hc (StarStarContext.first_adj_mem hc.ctx
      (CommonNeighbourCase.a₂_mem_K hc) hadj)

private theorem not_adj_p₂_a₁ [Finite V] : ¬ G.Adj p₂ hc.a₁ := fun hadj =>
  a₁_not_mem_star₂ hc (StarStarContext.last_adj_mem hc.ctx (a₁_mem_K hc) hadj)

/-! ## Parity of the branch and of the rung -/

private theorem even_trackLength : Even (trackLength q) := by
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite hc.ctx.ready.isBipartite
  have htwo : IsTrackFrom H [c₁, w, c₂] c₁ c₂ := by
    refine ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩
    · simp [hc.adjw₁.ne, CommonNeighbourCase.stars_ne hc, hc.adjw₂.ne']
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simpa using hc.adjw₁
      · simpa using hc.adjw₂.symm
  have hlen2 : trackLength [c₁, w, c₂] = 2 := by simp [trackLength]
  have h2 : Even (trackLength [c₁, w, c₂]) := by rw [hlen2]; exact ⟨1, rfl⟩
  have hcol := (even_trackLength_iff col htwo).mp h2
  exact (even_trackLength_iff col hc.from').mpr hcol

/-- The branch `q` has at least three vertices. -/
theorem CommonNeighbourCase.three_le_branch_length : 3 ≤ q.length := by
  have h := even_trackLength hc
  have h2 := hc.len2
  simp only [trackLength] at h
  rcases h with ⟨k, hk⟩
  omega

/-- The rung has one vertex per edge of the branch. -/
private theorem R_length : R.length = trackLength q := by
  classical
  have hq2 : 2 ≤ q.length := hc.len2
  have hpath : IsPathList G (trackRung φ q hc.branch.1) :=
    trackRung_isPathList φ q hc.branch.1 (by simp only [trackLength]; omega)
  have hset : R.toFinset = (trackRung φ q hc.branch.1).toFinset := by
    ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hx
      have hx' : x ∈ edgeImage φ (trackEdges q) := by
        rw [← hc.rungSet]; exact hx
      obtain ⟨e, he, heq, rfl⟩ := hx'
      exact (mem_trackRung_iff φ hc.branch.1).mpr ⟨e, he, heq, rfl⟩
    · intro hx
      obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hc.branch.1).mp hx
      have : (φ ⟨e, he⟩ : V) ∈ edgeImage φ (trackEdges q) := ⟨e, he, heq, rfl⟩
      have h2 : (φ ⟨e, he⟩ : V) ∈ {x : V | x ∈ R} := by rw [hc.rungSet]; exact this
      exact h2
  have h1 : R.toFinset.card = R.length := List.toFinset_card_of_nodup hc.rung.1.2.1
  have h2 : (trackRung φ q hc.branch.1).toFinset.card = (trackRung φ q hc.branch.1).length :=
    List.toFinset_card_of_nodup hpath.nodup
  rw [← h1, hset, h2, trackRung_length]

/-- The rung has an even number of vertices, so as a path it has odd length. -/
theorem CommonNeighbourCase.even_rung_length : Even R.length := by
  rw [R_length hc]; exact even_trackLength hc

/-- The rung has at least two vertices. -/
theorem CommonNeighbourCase.two_le_rung_length : 2 ≤ R.length := by
  have := CommonNeighbourCase.three_le_branch_length hc
  rw [R_length hc]
  simp only [trackLength]
  omega

/-- The two ends of the rung differ. -/
theorem CommonNeighbourCase.rung_ends_ne : r₁ ≠ r₂ :=
  isPathFrom_ends_ne hc.rung (by
    have := CommonNeighbourCase.two_le_rung_length hc
    simp only [pathLength]
    omega)

/-- The vertex `r₁` lies on the rung. -/
theorem CommonNeighbourCase.r₁_mem_rung : r₁ ∈ R := by
  have : r₁ ∈ N c₁ ∩ {y : V | y ∈ R} := by rw [hc.int₁]; rfl
  exact this.2

/-- The vertex `r₂` lies on the rung. -/
theorem CommonNeighbourCase.r₂_mem_rung : r₂ ∈ R := by
  have : r₂ ∈ N c₂ ∩ {y : V | y ∈ R} := by rw [hc.int₂]; rfl
  exact this.2

/-- The vertex `r₁` lies in the clique at `c₁`. -/
theorem CommonNeighbourCase.r₁_mem_star₁ : r₁ ∈ N c₁ := by
  have : r₁ ∈ N c₁ ∩ {y : V | y ∈ R} := by rw [hc.int₁]; rfl
  exact this.1

/-- The vertex `r₂` lies in the clique at `c₂`. -/
theorem CommonNeighbourCase.r₂_mem_star₂ : r₂ ∈ N c₂ := by
  have : r₂ ∈ N c₂ ∩ {y : V | y ∈ R} := by rw [hc.int₂]; rfl
  exact this.1

/-- The vertex `r₁` is not in the clique at `c₂`. -/
theorem CommonNeighbourCase.r₁_not_mem_star₂ : r₁ ∉ N c₂ := by
  intro hmem
  have : r₁ ∈ N c₂ ∩ {y : V | y ∈ R} := ⟨hmem, CommonNeighbourCase.r₁_mem_rung hc⟩
  rw [hc.int₂] at this
  exact CommonNeighbourCase.rung_ends_ne hc this

private theorem r₂_not_mem_star₁ : r₂ ∉ N c₁ := by
  intro hmem
  have : r₂ ∈ N c₁ ∩ {y : V | y ∈ R} := ⟨hmem, CommonNeighbourCase.r₂_mem_rung hc⟩
  rw [hc.int₁] at this
  exact (CommonNeighbourCase.rung_ends_ne hc) this.symm

/-- The vertex `r₁` is not `a₁`. -/
theorem CommonNeighbourCase.r₁_ne_a₁ : r₁ ≠ hc.a₁ :=
    fun hcon => a₁_not_mem_R hc (hcon ▸ CommonNeighbourCase.r₁_mem_rung hc)

/-! ## The hole through `a₁` and `a₂` -/

private theorem completion_a [Finite V] :
    PathCompletion G K (N c₁ ∩ N c₂) p₁ p₂ [hc.a₁, hc.a₂] hc.a₁ hc.a₂ := by
  refine ⟨⟨isPathList_pair (a_adj hc), rfl, rfl⟩, ?_, adj_p₁_a₁ hc,
      CommonNeighbourCase.adj_p₂_a₂ hc,
    ?_, ?_, ?_, a_ne hc⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact a₁_mem_K hc
    · rw [List.mem_singleton.mp hx]; exact CommonNeighbourCase.a₂_mem_K hc
  · intro x hx hadj
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rw [List.mem_singleton.mp hx] at hadj ⊢
      exact absurd hadj (not_adj_p₁_a₂ hc)
  · intro x hx hadj
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hadj (not_adj_p₂_a₁ hc)
    · exact List.mem_singleton.mp hx
  · intro x hx hmem
    rcases List.mem_cons.mp hx with rfl | hx
    · exact a₁_not_mem_star₂ hc hmem.2
    · rw [List.mem_singleton.mp hx] at hmem
      exact CommonNeighbourCase.a₂_not_mem_star₁ hc hmem.1

/-- The path `P` has an even number of vertices. This holds because the hole formed by `P`, `a₂` and
`a₁` is even. -/
theorem CommonNeighbourCase.even_path_length [Finite V] : Even P.length := by
  have hhole : IsHoleList G ([hc.a₁, hc.a₂] ++ P.reverse) :=
    isHoleList_of_pathCompletion hc.ctx (completion_a hc)
  have heven := (StarStarContext.berge hc.ctx).even_of_isHoleList hhole
  simp only [holeLength, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil] at heven
  rcases heven with ⟨k, hk⟩
  exact ⟨k - 1, by omega⟩

end PaperLib.PerfectGraph
