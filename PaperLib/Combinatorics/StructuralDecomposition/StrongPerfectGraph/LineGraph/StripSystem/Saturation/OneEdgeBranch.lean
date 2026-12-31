/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# A branch with one edge gives a degenerate line graph

Let `J` be `K₄` with vertices `a, b, c, d`, and let `R` and `R'` be choices of rungs in a `J`-strip
system that differ only on the edge `ab`. Let `y` be a vertex outside the system whose neighbours
saturate the rungs of `R`. Suppose that `R'` forms `L(H')`, that `H'` has an edge `st`, and that the
other edges of `H'` that are sent to neighbours of `y` are exactly the edges at `s` or `t`. This
file shows that the line graph formed by `R` is degenerate.

First, `c` and `d` each have at least two edges that are sent to neighbours of `y`. Since `H'` is
bipartite, no other vertex than `s` and `t` has two such edges. So `st` is the branch of the edge
`cd`. Hence `R' c d` has length zero, and on the other rungs of `R'` the neighbours of `y` are the
vertices in `N c` or `N d`.

The remaining steps use only these facts, which are symmetric in `a, b` and in `c, d`. The lengths
of the rungs around a triangle of `J` have odd sum. So the rungs on `ac` and `ad` do not both have
length zero, and `y` is not adjacent to both of their ends in `N a`. As `y` misses at most one
vertex of `R` in `N a`, one of the two rungs has length zero, and `y` is adjacent to the end of `R a
b` in `N a`. The same holds at `b`, and we may assume that the rung on `bc` has length zero. If `R a
b` had positive length, then its end `t` in `N b` would lie on an odd hole through `y`, the rungs
`R' a b` and `R' a d` and the end of `R' b d` in `N b`. So `R a b` has length zero. By parity the
rung on `ac` does not have length zero, so the rung on `ad` does. Now the rungs on `ab`, `bc`, `cd`
and `da` have length zero, and the line graph is degenerate.

## Main results

* `degenerate_of_one_edge_branch`: the degenerate line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R R' : U → U → List V} {y t : V} {a b c d : U} {H : SimpleGraph W}

/-! ### The rungs -/

/-- The graph `J` is complete with the vertices `a, b, c, d`, the choices of rungs `R` and `R'`
agree off the edge `ab`, and `y` is a vertex outside the strip system. For each `u`, the vertex `y`
misses at most one vertex of `R` in `N u`. The rung `R' c d` has length zero, and on the other rungs
of `R'` the neighbours of `y` are the vertices in `N c` or `N d`. -/
private structure OneEdgeBranch (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V)
    (N : U → Set V) (R R' : U → U → List V) (y : V) (a b c d : U) : Prop where
  isBerge : IsBerge G
  isVertexConnected : J.IsVertexConnected 3
  isJStripSystem : IsJStripSystem G J S N
  adj : ∀ u v, u ≠ v → J.Adj u v
  nodup : [a, b, c, d].Nodup
  choice : RungChoice G J S N R
  choice' : RungChoice G J S N R'
  agree : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v
  notMem : y ∉ stripSystemVertices J S
  subsingleton : ∀ u, ((N u ∩ rungUnion J R) \ G.neighborSet y).Subsingleton
  zero : pathLength (R' c d) = 0
  adj_iff : ∀ x ∈ rungUnion J R', x ∉ S c d → (G.Adj y x ↔ x ∈ N c ∨ x ∈ N d)

namespace OneEdgeBranch

/-- The vertices `a` and `b` can be exchanged. -/
private theorem swap_left (h : OneEdgeBranch G J S N R R' y a b c d) :
    OneEdgeBranch G J S N R R' y b a c d :=
  { h with
    nodup := (List.Perm.swap a b [c, d]).nodup_iff.mpr h.nodup
    agree := fun u v huv hne => h.agree u v huv (by rwa [Sym2.eq_swap (a := a)]) }

/-- The vertices `c` and `d` can be exchanged. -/
private theorem swap_right (h : OneEdgeBranch G J S N R R' y a b c d) (hcd : J.Adj c d) :
    OneEdgeBranch G J S N R R' y a b d c :=
  { h with
    nodup := (((List.Perm.swap c d []).cons b).cons a).nodup_iff.mpr h.nodup
    zero := by rw [h.choice'.pathLength_symm hcd, h.zero]
    adj_iff := fun x hx hxS =>
      (h.adj_iff x hx (by rwa [h.isJStripSystem.symm c d hcd])).trans or_comm }

private theorem ne (h : OneEdgeBranch G J S N R R' y a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simpa [and_assoc] using h.nodup

/-- On the rung `R' a c`, the only neighbour of `y` is the end in `N c`. -/
private theorem adj_iff_mem_N (h : OneEdgeBranch G J S N R R' y a b c d) {x : V}
    (hx : x ∈ R' a c) : G.Adj y x ↔ x ∈ N c := by
  obtain ⟨-, hac, had, -, -, hcd⟩ := h.ne
  have hac' := h.adj a c hac
  have hxS := (h.choice'.isUVRung a c hac').mem_strip x hx
  rw [h.adj_iff x (mem_rungUnion.mpr ⟨a, c, hac', hx⟩) fun hxS' => ?_, or_iff_left
    (h.isJStripSystem.notMem_N_of_mem_strip hac' had.symm hcd.symm hxS)]
  have := h.isJStripSystem.edge_eq_of_mem_strips hac' (h.adj c d hcd) hxS hxS'
  simp [hac, had] at this

/-- The vertex `y` has no neighbour on `R' a b`. -/
private theorem not_adj (h : OneEdgeBranch G J S N R R' y a b c d) {x : V} (hx : x ∈ R' a b) :
    ¬ G.Adj y x := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  have hab' := h.adj a b hab
  have hxS := (h.choice'.isUVRung a b hab').mem_strip x hx
  rw [h.adj_iff x (mem_rungUnion.mpr ⟨a, b, hab', hx⟩) fun hxS' => ?_, not_or]
  · exact ⟨h.isJStripSystem.notMem_N_of_mem_strip hab' hac.symm hbc.symm hxS,
      h.isJStripSystem.notMem_N_of_mem_strip hab' had.symm hbd.symm hxS⟩
  · have := h.isJStripSystem.edge_eq_of_mem_strips hab' (h.adj c d hcd) hxS hxS'
    simp [hac, had] at this

/-- If `y` is adjacent to the end of `R' a c` in `N a`, then this rung has length zero. -/
private theorem zero_of_adj (h : OneEdgeBranch G J S N R R' y a b c d) {x : V} (hx : x ∈ R' a c)
    (hxN : x ∈ N a) (hyx : G.Adj y x) : pathLength (R' a c) = 0 :=
  (h.choice'.isUVRung a c (h.adj a c h.ne.2.1)).pathLength_eq_zero_of_common_end hx hxN
    ((h.adj_iff_mem_N hx).mp hyx)

/-- The lengths of `R' a c` and `R' a d` have odd sum. -/
private theorem odd_add [Finite U] (h : OneEdgeBranch G J S N R R' y a b c d) :
    Odd (pathLength (R' a c) + pathLength (R' a d)) := by
  obtain ⟨-, hac, had, -, -, hcd⟩ := h.ne
  have hodd := odd_sum_rung_lengths_triangle h.isBerge h.isVertexConnected h.isJStripSystem
    h.choice'.isUVRung (h.adj a c hac) (h.adj c d hcd) (h.adj d a had.symm)
  rwa [h.zero, add_zero, h.choice'.pathLength_symm (h.adj a d had)] at hodd

/-- One of the rungs `R' a c` and `R' a d` has length zero, and `y` is adjacent to the end of `R a
b` in `N a`. -/
private theorem zero_or_zero [Finite U] (h : OneEdgeBranch G J S N R R' y a b c d) :
    (pathLength (R' a c) = 0 ∨ pathLength (R' a d) = 0) ∧ ∀ x ∈ R a b, x ∈ N a → G.Adj y x := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  have hSN := h.isJStripSystem
  have hR := h.choice.isUVRung
  have hK : ∀ v (hav : a ≠ v), v ≠ b → ∃ x ∈ R' a v, x ∈ N a ∩ S a v ∧ x ∈ rungUnion J R := by
    intro v hav hvb
    obtain ⟨x, hx, hxS, hxN, -⟩ := (h.choice'.isUVRung a v (h.adj a v hav)).exists_head
    refine ⟨x, hx, ⟨hxN, hxS⟩, mem_rungUnion.mpr ⟨a, v, h.adj a v hav, ?_⟩⟩
    rwa [h.agree a v (h.adj a v hav) fun he => hvb (Sym2.congr_right.mp he)]
  obtain ⟨p, hp, hpS, hpK⟩ := hK c hac hbc.symm
  obtain ⟨q, hq, hqS, hqK⟩ := hK d had hbd.symm
  have hpz := h.zero_of_adj hp hpS.1
  have hqz := (h.swap_right (h.adj c d hcd)).zero_of_adj hq hqS.1
  -- if `y` misses the end of the rung on `av`, then it is adjacent to the other ends in `N a`
  have key : ∀ {v w : U} {z x : V}, a ≠ v → a ≠ w → v ≠ w → z ∈ N a ∩ S a v → z ∈ rungUnion J R →
      ¬ G.Adj y z → x ∈ N a ∩ S a w → x ∈ rungUnion J R → G.Adj y x := by
    intro v w z x hav haw hvw hz hzK hyz hx hxK
    by_contra hyx
    obtain rfl := h.subsingleton a ⟨⟨hz.1, hzK⟩, hyz⟩ ⟨⟨hx.1, hxK⟩, hyx⟩
    exact hvw (hSN.eq_of_mem_stripSystemNuv (h.adj a v hav) (h.adj a w haw) hz hx)
  have hend : ∀ {v z}, a ≠ v → v ≠ b → z ∈ N a ∩ S a v → z ∈ rungUnion J R → ¬ G.Adj y z →
      ∀ x ∈ R a b, x ∈ N a → G.Adj y x := fun hav hvb hz hzK hyz x hx hxN =>
    have hab' := h.adj a b hab
    key hav hab hvb hz hzK hyz ⟨hxN, (hR a b hab').mem_strip x hx⟩
      (mem_rungUnion.mpr ⟨a, b, hab', hx⟩)
  by_cases hyp : G.Adj y p
  · refine ⟨Or.inl (hpz hyp), hend had hbd.symm hqS hqK fun hyq => ?_⟩
    have hodd := h.odd_add
    rw [hpz hyp, hqz hyq] at hodd
    exact Nat.not_odd_zero hodd
  · exact ⟨Or.inr (hqz (key hac had hcd hpS hpK hyp hqS hqK)), hend hac hbc.symm hpS hpK hyp⟩

/-- Let `t` be a neighbour of `y` in the strip of `ab` that does not lie in `N a`. Then `t` has no
neighbour on `R' a b`. Otherwise `y` could be linked onto the triangle formed by the ends of the
three rungs of `R'` in `N a`, by a path through `t` and by the other two rungs. This is impossible,
since `y` is adjacent to at most one vertex of this triangle. -/
private theorem not_adj_of_notMem_N [Finite U] (h : OneEdgeBranch G J S N R R' y a b c d)
    (hyt : G.Adj y t) (htS : t ∈ S a b) (htN : t ∉ N a) : ∀ x ∈ R' a b, ¬ G.Adj t x := by
  intro x hx htx
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  have hSN := h.isJStripSystem
  have h' := h.swap_right (h.adj c d hcd)
  obtain ⟨a₁, b₁, hP, hPN, -⟩ := (h.choice'.isUVRung a b (h.adj a b hab)).exists_isPathFrom
  obtain ⟨a₂, c₂, hC, hCN, hCc⟩ := (h.choice'.isUVRung a c (h.adj a c hac)).exists_isPathFrom
  obtain ⟨a₃, d₃, hD, hDN, hDd⟩ := (h.choice'.isUVRung a d (h.adj a d had)).exists_isPathFrom
  obtain ⟨hP₁, -⟩ := hP.ends_mem
  obtain ⟨hC₁, hC₂⟩ := hC.ends_mem
  obtain ⟨hD₁, hD₂⟩ := hD.ends_mem
  -- a path from `t` to the end of `R' a b` in `N a`
  obtain ⟨L, hL, hLs⟩ := ConnectedSet.exists_isPathFrom
    (hP.isPathList.connectedSet_setOf_mem.union_singleton ⟨x, hx, htx⟩) (Or.inr rfl) (Or.inl hP₁)
  have hLS : ∀ z ∈ L, z ∈ S a b ∧ (z ∈ N a → z = a₁) := fun z hz => (hLs z hz).elim
    (fun hz => ⟨(h.choice'.isUVRung a b (h.adj a b hab)).mem_strip z hz, (hPN z hz).mp⟩)
    fun hz => ⟨hz ▸ htS, fun hzN => absurd (hz ▸ hzN) htN⟩
  -- the edges between vertices in the strips of two edges at `a`
  have hcross : ∀ {v w : U} {p q z₁ z₂ : V}, a ≠ v → a ≠ w → v ≠ w → z₁ ∈ S a v →
      (z₁ ∈ N a → z₁ = p) → z₂ ∈ R' a w → (z₂ ∈ N a ↔ z₂ = q) →
      z₁ ≠ z₂ ∧ (G.Adj z₁ z₂ → z₁ = p ∧ z₂ = q) := by
    intro v w p q z₁ z₂ hav haw hvw hz₁ hp hz₂ hq
    have hz₂S := (h.choice'.isUVRung a w (h.adj a w haw)).mem_strip z₂ hz₂
    refine ⟨?_, fun hadj => (hSN.mem_N_of_adj (h.adj a v hav) (h.adj a w haw) hvw hz₁ hz₂S hadj).imp
      hp hq.mp⟩
    rintro rfl
    exact hvw (Sym2.congr_right.mp
      (hSN.edge_eq_of_mem_strips (h.adj a v hav) (h.adj a w haw) hz₁ hz₂S))
  have hLC := fun z hz w hw => hcross hab hac hbc (hLS z hz).1 (hLS z hz).2 hw (hCN w hw)
  have hLD := fun z hz w hw => hcross hab had hbd (hLS z hz).1 (hLS z hz).2 hw (hDN w hw)
  have hCD := fun z hz w hw => hcross hac had hcd
    ((h.choice'.isUVRung a c (h.adj a c hac)).mem_strip z hz) (hCN z hz).mp hw (hDN w hw)
  have hN₁ : ∀ {v p}, a ≠ v → p ∈ R' a v → p ∈ N a → p ∈ N a ∩ S a v := fun hav hp hpN =>
    ⟨hpN, (h.choice'.isUVRung a _ (h.adj a _ hav)).mem_strip _ hp⟩
  have ha₁ := hN₁ hab hP₁ ((hPN a₁ hP₁).mpr rfl)
  have ha₂ := hN₁ hac hC₁ ((hCN a₂ hC₁).mpr rfl)
  have ha₃ := hN₁ had hD₁ ((hDN a₃ hD₁).mpr rfl)
  rcases fin3_cases_of_nontrivial <| adj_two_of_linked_onto_triangle h.isBerge (v := y)
    ⟨_, isTriangleLinkage_of_paths hL.isPathList hC.isPathList hD.isPathList
      (fun z hz hz' => (hLC z hz z hz').1 rfl) (fun z hz hz' => (hLD z hz z hz').1 rfl)
      (fun z hz hz' => (hCD z hz z hz').1 rfl) (Or.inr hL.getLast?_eq) (Or.inl hC.head?_eq)
      (Or.inl hD.head?_eq)
      (hSN.stripSystemNuv_complete (h.adj a b hab) (h.adj a c hac) hbc ha₁ ha₂)
      (hSN.stripSystemNuv_complete (h.adj a b hab) (h.adj a d had) hbd ha₁ ha₃)
      (hSN.stripSystemNuv_complete (h.adj a c hac) (h.adj a d had) hcd ha₂ ha₃)
      (fun z hz w hw => (hLC z hz w hw).2) (fun z hz w hw => (hLD z hz w hw).2)
      (fun z hz w hw => (hCD z hz w hw).2) ⟨t, hL.ends_mem.1, hyt⟩
      ⟨c₂, hC₂, (h.adj_iff_mem_N hC₂).mpr ((hCc c₂ hC₂).mpr rfl)⟩
      ⟨d₃, hD₂, (h'.adj_iff_mem_N hD₂).mpr ((hDd d₃ hD₂).mpr rfl)⟩⟩ with hy | hy | ⟨hy₂, hy₃⟩
  · exact h.not_adj hP₁ hy.1
  · exact h.not_adj hP₁ hy.1
  · have hodd := h.odd_add
    rw [h.zero_of_adj hC₁ ha₂.1 hy₂, h'.zero_of_adj hD₁ ha₃.1 hy₃] at hodd
    exact Nat.not_odd_zero hodd

/-- Let the rung on `bc` have length zero, but not `R a b`. Then `R' b d` has odd length, and `y` is
adjacent to the end `t` of `R a b` in `N b`, but not to the end `z` of `R' b d` in `N b`. -/
private theorem exists_ends_of_zero [Finite U] (h : OneEdgeBranch G J S N R R' y a b c d)
    (hbc₀ : pathLength (R' b c) = 0) (hpos : pathLength (R a b) ≠ 0) :
    Odd (pathLength (R' b d)) ∧ (∃ t ∈ S a b, t ∈ N b ∧ t ∉ N a ∧ G.Adj y t) ∧
      ∃ z ∈ S b d, z ∈ N b ∧ z ∉ N d ∧ ¬ G.Adj y z := by
  obtain ⟨hab, -, -, -, hbd, hcd⟩ := h.ne
  have hab' := h.adj a b hab
  have hbd' := h.adj b d hbd
  have hodd := h.swap_left.odd_add
  rw [hbc₀, zero_add] at hodd
  obtain ⟨t, ht, htS, htN, -⟩ := (h.choice.isUVRung a b hab').exists_last
  obtain ⟨z, hz, hzS, hzN, -⟩ := (h.choice'.isUVRung b d hbd').exists_head
  have hzd : z ∉ N d := fun hzd => by
    rw [(h.choice'.isUVRung b d hbd').pathLength_eq_zero_of_common_end hz hzN hzd] at hodd
    exact Nat.not_odd_zero hodd
  exact ⟨hodd, ⟨t, htS, htN, fun hta => hpos
    ((h.choice.isUVRung a b hab').pathLength_eq_zero_of_common_end ht hta htN),
    h.swap_left.zero_or_zero.2 t (by rwa [h.choice.reverse a b hab', List.mem_reverse]) htN⟩,
    z, hzS, hzN, hzd, fun hyz =>
      hzd (((h.swap_left.swap_right (h.adj c d hcd)).adj_iff_mem_N hz).mp hyz)⟩

/-- If the rung on `bc` has length zero, then `R a b` has length zero. Otherwise let `t` be its end
in `N b`, and let `z` be the end of `R' b d` in `N b`. Then `y`, `t`, `z` and the rungs `R' a b` and
`R' a d` form an odd hole. -/
private theorem zero_of_zero [Finite U] (h : OneEdgeBranch G J S N R R' y a b c d)
    (hbc₀ : pathLength (R' b c) = 0) : pathLength (R a b) = 0 := by
  by_contra hpos
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  have hSN := h.isJStripSystem
  have hab' := h.adj a b hab
  have had' := h.adj a d had
  have hbd' := h.adj b d hbd
  -- `t` is the end of `R a b` in `N b`, and `z` is the end of `R' b d` in `N b`
  obtain ⟨hbd₀, ⟨t, htS, htN, htNa, hyt⟩, z, hzS, hzN, hzd, hyz⟩ := h.exists_ends_of_zero hbc₀ hpos
  obtain ⟨a₁, b₁, hP, hPa, hPb⟩ := (h.choice'.isUVRung a b hab').exists_isPathFrom
  obtain ⟨a₂, d₂, hD, hDa, hDd⟩ := (h.choice'.isUVRung a d had').exists_isPathFrom
  have hPS := (h.choice'.isUVRung a b hab').mem_strip
  have hDS := (h.choice'.isUVRung a d had').mem_strip
  have hbS : ∀ {x}, x ∈ S a b → x ∈ S b a := fun hx => (hSN.symm a b hab').subset hx
  have hdS : ∀ {x u}, u ≠ d → x ∈ S u d → x ∈ S d u := fun hud hx =>
    (hSN.symm _ d (h.adj _ d hud)).subset hx
  have hyS : ∀ {u v x}, J.Adj u v → x ∈ S u v → x ≠ y := fun huv hx he =>
    h.notMem (he ▸ strip_subset_vertices huv hx)
  have htz : G.Adj t z := hSN.stripSystemNuv_complete hab'.symm hbd' had ⟨htN, hbS htS⟩ ⟨hzN, hzS⟩
  -- the path `P` through `R' a b` and `R' a d`, and the path `z-t-y`
  have hPD : IsPathFrom G ((R' a b).reverse ++ R' a d) b₁ d₂ := by
    refine hP.reverse.append hD (fun x hx hx' => ?_) fun x hx w hw => ?_ <;>
      rw [List.mem_reverse] at hx
    · exact hbd (Sym2.congr_right.mp (hSN.edge_eq_of_mem_strips hab' had' (hPS x hx) (hDS x hx')))
    · rw [hSN.adj_iff_mem_N hab' had' hbd (hPS x hx) (hDS w hw), hPa x hx, hDa w hw]
  have hQ : IsPathFrom G [z, t, y] z y := by
    refine (isPathFrom_pair hyt.symm).cons_of_seesOnly ⟨?_, ?_⟩
    · simp [htz.ne', hyS hbd' hzS]
    · simp [htz.symm, hyt.ne, G.adj_comm z y, hyz]
  have hP₀ := hP.isPathList.length_pos
  have hD₀ := hD.isPathList.length_pos
  -- the two paths together form a hole, so the sum of their lengths is even
  have heven := even_length_add_of_ends_joined h.isBerge hPD hQ (fun x hx hxQ => ?_)
    (fun x hx w hw => ?_) (by simp only [List.length_append, List.length_cons]; omega)
  · -- this contradicts the parity of the three rungs in a triangle of `J`
    have hodd := odd_sum_rung_lengths_triangle h.isBerge h.isVertexConnected hSN
      h.choice'.isUVRung hab' hbd' had'.symm
    rw [h.choice'.pathLength_symm had'] at hodd
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      Nat.even_iff] at heven
    simp only [pathLength, Nat.odd_iff] at hodd hbd₀
    omega
  · -- the two paths are disjoint
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_reverse] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ
      rcases hxQ with rfl | rfl | rfl
      · exact had (Sym2.congr_right.mp
          (hSN.edge_eq_of_mem_strips hab'.symm hbd' (hbS (hPS x hx)) hzS))
      · exact h.not_adj hx hyt
      · exact hyS hab' (hPS x hx) rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ
      rcases hxQ with rfl | rfl | rfl
      · exact hab (Sym2.congr_left.mp (hSN.edge_eq_of_mem_strips had' hbd' (hDS x hx) hzS))
      · exact hbd (Sym2.congr_right.mp (hSN.edge_eq_of_mem_strips hab' had' htS (hDS x hx)))
      · exact hyS had' (hDS x hx) rfl
  · -- the only edges between the paths join `z` to `b₁` and `y` to `d₂`
    have hw' : w = z ∨ w = t ∨ w = y := by simpa using hw
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_reverse] at hx
      have hxb : x ≠ d₂ := fun he => hbd (Sym2.congr_right.mp
        (hSN.edge_eq_of_mem_strips hab' had' (hPS x hx) (he ▸ hDS d₂ hD.ends_mem.2)))
      rcases hw' with rfl | rfl | rfl
      · rw [hSN.adj_iff_mem_N hab'.symm hbd' had (hbS (hPS x hx)) hzS, hPb x hx]
        simp [hzN, hxb]
      · simp [G.adj_comm x, h.not_adj_of_notMem_N hyt htS htNa x hx, htz.ne, hyt.ne', hxb]
      · simp [G.adj_comm x, h.not_adj hx, (hyS hbd' hzS).symm, hxb]
    · have hxb : x ≠ b₁ := fun he => hbd (Sym2.congr_right.mp
        (hSN.edge_eq_of_mem_strips hab' had' (hPS b₁ hP.ends_mem.2) (he ▸ hDS x hx)))
      rcases hw' with rfl | rfl | rfl
      · have hxz : ¬ G.Adj x w := fun hxz => hzd (hSN.mem_N_of_adj had'.symm hbd'.symm hab
          (hdS had (hDS x hx)) (hdS hbd hzS) hxz).2
        simp [hxz, hxb, hyS hbd' hzS]
      · have hxt : ¬ G.Adj x w := fun hxt => htNa
          (hSN.mem_N_of_adj hab' had' hbd htS (hDS x hx) hxt.symm).1
        simp [hxt, hxb, hyt.ne']
      · rw [G.adj_comm, (h.swap_right (h.adj c d hcd)).adj_iff_mem_N hx, hDd x hx]
        simp [hxb]

/-- The rungs `R a b`, `R b c`, `R c d` and `R d a` have length zero, or this holds with `c` and `d`
exchanged. So the line graph formed by `R` is degenerate. -/
private theorem degenerate [Finite U] [Finite W] (h : OneEdgeBranch G J S N R R' y a b c d)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) (hForms : FormsLineGraph G J S N R H)
    (hcover : ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d) : DegenerateAppearance J H := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  wlog hbc₀ : pathLength (R' b c) = 0 generalizing c d
  · exact this (h.swap_right (h.adj c d hcd)) (fun u => by have := hcover u; tauto)
      had hac hbd hbc hcd.symm (h.swap_left.zero_or_zero.1.resolve_left hbc₀)
  have hagree : ∀ {u v}, u ≠ v → s(u, v) ≠ s(a, b) → pathLength (R' u v) = 0 →
      pathLength (R u v) = 0 := fun huv hne h₀ => by rwa [h.agree _ _ (h.adj _ _ huv) hne]
  have hab₀ := h.zero_of_zero hbc₀
  have hbc₁ := hagree hbc (by simp [hab.symm, hac.symm]) hbc₀
  -- the rungs of `R` around the triangle `abc` do not all have length zero
  have hac₀ : pathLength (R' a c) ≠ 0 := fun hac₀ => by
    have hodd := odd_sum_rung_lengths_triangle h.isBerge h.isVertexConnected h.isJStripSystem
      h.choice.isUVRung (h.adj a b hab) (h.adj b c hbc) (h.adj c a hac.symm)
    rw [hab₀, hbc₁, h.choice.pathLength_symm (h.adj a c hac),
      hagree hac (by simp [hbc.symm, hab]) hac₀] at hodd
    exact Nat.not_odd_zero hodd
  have had₀ := hagree had (by simp [hbd.symm, hab]) (h.zero_or_zero.1.resolve_left hac₀)
  exact degenerate_of_zero_four_cycle h.isVertexConnected h.isJStripSystem hForms hK4 h.nodup hcover
    hab₀ hbc₁
    (hagree hcd (by simp [hac.symm, had.symm, hbc.symm, hbd.symm]) h.zero)
    (by rw [h.choice.pathLength_symm (h.adj a d had), had₀])

end OneEdgeBranch

/-! ### The branch -/

/-- Two vertices of `K₄` leave exactly two other vertices. -/
private theorem exists_other_vertices (e : U ≃ Fin 4) (hab : a ≠ b) :
    ∃ c d, [a, b, c, d].Nodup ∧ ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d := by
  have key : ∀ i j : Fin 4, i ≠ j →
      ∃ k l, [i, j, k, l].Nodup ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide
  obtain ⟨k, l, hnd, hcover⟩ := key (e a) (e b) (e.injective.ne hab)
  refine ⟨e.symm k, e.symm l, List.Nodup.of_map e (by simpa using hnd), fun u => ?_⟩
  simpa only [e.eq_symm_apply, e.injective.eq_iff] using hcover (e u)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph, where `J` is isomorphic to `K₄`. Let `R`
and `R'` be choices of rungs that form `L(H)` and `L(H')` and agree off the edge `ab` of `J`. Let
`y` be a vertex outside the system. Suppose that for each `u`, the vertex `y` misses at most one
vertex of `R` in `N u`, and that for each `u` other than `a` and `b`, it is adjacent to at least two
vertices of `R'` in `N u`. Suppose also that `H'` has an edge `st` such that every other edge of
`H'` is sent to a neighbour of `y` exactly when it contains `s` or `t`. Then the appearance given by
`H` is degenerate. -/
theorem degenerate_of_one_edge_branch {W' : Type*} [Finite U] [Finite W] [Finite W']
    {H' : SimpleGraph W'} (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hForms : FormsLineGraph G J S N R H) (hForms' : FormsLineGraph G J S N R' H')
    (φ : H'.lineGraph ≃g G.induce (rungUnion J R')) (hab : a ≠ b)
    (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v)
    (hy : y ∉ stripSystemVertices J S)
    (hsat : ∀ u, ((N u ∩ rungUnion J R) \ G.neighborSet y).Subsingleton)
    (hfork : ∀ u, u ≠ a → u ≠ b → (N u ∩ rungUnion J R' ∩ G.neighborSet y).Nontrivial)
    {s t : W'} (hst : H'.Adj s t)
    (hE : ∀ (e : Sym2 W') (he : e ∈ H'.edgeSet), e ≠ s(s, t) →
      (G.Adj y (φ ⟨e, he⟩) ↔ s ∈ e ∨ t ∈ e)) : DegenerateAppearance J H := by
  obtain ⟨eJ⟩ := id hK4
  obtain ⟨c, d, hnd, hcover⟩ := exists_other_vertices eJ.toEquiv hab
  have hne : ∀ u v, u ≠ v → J.Adj u v := fun u v huv =>
    eJ.map_adj_iff.mp ((SimpleGraph.top_adj _ _).mpr (eJ.injective.ne huv))
  obtain ⟨ι, hι⟩ := exists_incidence_dictionary hJ hSN hForms' φ
  -- `st` is the branch of the edge `cd`, since `H'` has no triangle
  have hend : ∀ u, u ≠ a → u ≠ b → ι u ∈ s(s, t) := by
    intro u hua hub
    by_contra hu
    obtain ⟨e, ⟨⟨he, heu⟩, _, hey⟩, f, ⟨⟨hf, hfu⟩, _, hfy⟩, hef⟩ :=
      (nontrivial_incidenceSet_iff (hι.mem_iff u)).mpr (hfork u hua hub)
    have key : ∀ g ∈ H'.edgeSet, ι u ∈ g → (∀ hg : g ∈ H'.edgeSet, G.Adj y (φ ⟨g, hg⟩)) →
        g = s(ι u, s) ∨ g = s(ι u, t) := fun g hg hgu hgy =>
      ((hE g hg fun h => hu (h ▸ hgu)).mp (hgy hg)).imp
        (fun h => (Sym2.mem_and_mem_iff fun h' => hu (by simp [h'])).mp ⟨hgu, h⟩)
        fun h => (Sym2.mem_and_mem_iff fun h' => hu (by simp [h'])).mp ⟨hgu, h⟩
    rcases key e he heu fun _ => hey with rfl | rfl <;>
      rcases key f hf hfu fun _ => hfy with rfl | rfl
    · exact hef rfl
    · exact no_triangle_of_bipartite hForms'.isAppearance.isBipartiteSubdivision.2 he hst hf
    · exact no_triangle_of_bipartite hForms'.isAppearance.isBipartiteSubdivision.2 hf hst he
    · exact hef rfl
  obtain ⟨⟨-, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa using hnd
  have hcd' : s(s, t) = s(ι c, ι d) := (Sym2.mem_and_mem_iff (hι.injective.ne hcd)).mp
    ⟨hend c hac.symm hbc.symm, hend d had.symm hbd.symm⟩
  have hmem : ∀ e : Sym2 W', s ∈ e ∨ t ∈ e ↔ ι c ∈ e ∨ ι d ∈ e := fun e => by
    rcases Sym2.eq_iff.mp hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Iff.rfl, or_comm]
  have hR' := rungChoice_of_formsLineGraph hJ hSN hForms'
  -- the vertex of this branch lies in `N c` and `N d`
  have hc := (hι.mem_iff c ⟨s(s, t), hst⟩).mp (hend c hac.symm hbc.symm)
  have hd := (hι.mem_iff d ⟨s(s, t), hst⟩).mp (hend d had.symm hbd.symm)
  have hS := hSN.N_inter_N_subset_strip (hne c d hcd) ⟨hc, hd⟩
  refine OneEdgeBranch.degenerate (R' := R') (y := y) ⟨hG, hJ, hSN, hne, hnd,
    rungChoice_of_formsLineGraph hJ hSN hForms, hR', hagree, hy, hsat,
    (hR'.isUVRung c d (hne c d hcd)).pathLength_eq_zero_of_common_end (hR'.mem_of_mem_strip hSN
      (φ ⟨s(s, t), hst⟩).property (hne c d hcd) hS) hc hd, fun x hx hxS => ?_⟩ hK4 hForms hcover
  obtain ⟨e, he, rfl⟩ := exists_edge φ hx
  rw [hE e he (by rintro rfl; exact hxS hS), hmem, ← hι.mem_iff c ⟨e, he⟩, ← hι.mem_iff d ⟨e, he⟩]

end PaperLib.PerfectGraph
