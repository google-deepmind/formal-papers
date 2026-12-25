/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.AntipathLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.MissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke
import Mathlib.Tactic.TypeStar

/-!
# Two consecutive neighbours of the first vertex of the antipath

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5, with the antipath
`x₁-⋯-xₛ-y₁-⋯-yₜ`, and let `W` be the set of the vertices of the antipath strictly between `x₁` and
the first vertex not adjacent to `p₁`. Let `p_a` and `p_d` be consecutive neighbours of `x₁` on the
path, with an odd number of `W`-complete edges between them. Then the second vertex of the path is
`W`-complete, and all `W`-complete vertices are at positions `0`, `1` and `3`.

The part of the path from `p_a` to `p_d` and `x₁` form a hole, so this part has only one
`W`-complete edge. This edge cuts it into two stretches. Each of them, with `z` and `x₁` in front,
is a path with `W`-complete ends and no `W`-complete vertex inside. The first stretch is even and
the second one has length one.

## Main results

* `OptimalEvenEdgePath.second_vertexComplete_of_odd`: the second vertex of the path is `W`-complete,
  and all `W`-complete vertices are at positions `0`, `1` and `3`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}
  {x₁ x₂ y : V} {l m r : List V}

/-- The path `S` runs along `P` from `u` to `v`, and it is a spoke for `x` and `W`. So `u` is the
only neighbour of `x` on `S`, and `v` is the only `W`-complete vertex of `S`. -/
private structure IsStretch (G : SimpleGraph V) (P : List V) (x : V) (W : Set V) (S : List V)
    (u v : V) : Prop extends IsSpoke G W x S u v where
  /-- The vertices of the stretch are on `P`. -/
  subset : ∀ a ∈ S, a ∈ P

namespace OptimalEvenEdgePath

omit [Finite V] in
/-- If `S` is such a stretch for `x₁`, then `z-x₁-S` is a path without a `W`-complete vertex in its
interior. -/
private theorem isPathFrom_hub_first (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {S : List V} {u v : V}
    (hS : IsStretch G P x₁ {v | v ∈ x₂ :: (l ++ m)} S u v) :
    IsPathFrom G (z :: x₁ :: S) z v ∧ pathLength (z :: x₁ :: S) = pathLength S + 2 ∧
      (∀ a ∈ interior (z :: x₁ :: S), a = x₁ ∨ a ∈ S ∧ a ≠ v) ∧
      ∀ a ∈ interior (z :: x₁ :: S), ¬ VertexComplete G a {v | v ∈ x₂ :: (l ++ m)} := by
  have hzx := h.hub_vertexComplete_left x₁ L.first_mem
  have hp : IsPathFrom G (z :: x₁ :: S) z v :=
    IsPathFrom.cons (hS.isPathFrom.cons hS.adj
      (fun hx => h.notMem (hS.subset _ hx) (Or.inl L.first_mem))
      fun a ha hne hadj => hne ((hS.adj_iff a ha).mp hadj)) hzx
      (fun hz => (List.mem_cons.mp hz).elim hzx.ne fun hz => h.hub_notMem (hS.subset z hz))
      fun a ha hne => h.hub_not_adj a (hS.subset a ((List.mem_cons.mp ha).resolve_left hne))
  have hint : ∀ a ∈ interior (z :: x₁ :: S), a = x₁ ∨ a ∈ S ∧ a ≠ v := fun a ha => by
    obtain ⟨ha, haz, hav⟩ := hp.mem_interior_iff.mp ha
    exact (List.mem_cons.mp ((List.mem_cons.mp ha).resolve_left haz)).imp_right (⟨·, hav⟩)
  have hpos := hS.isPathFrom.isPathList.length_pos
  refine ⟨hp, by simp only [pathLength, List.length_cons]; omega, hint, fun a ha hc => ?_⟩
  rcases hint a ha with rfl | ⟨haS, hav⟩
  exacts [L.first_not_vertexComplete hc, hav ((hS.vertexComplete_iff a haS).mp hc)]

/-- Let `S` be a stretch from `u` to `v`, and let `w` be a `W`-complete vertex that is not adjacent
to `x₁` and whose only possible neighbour on `S` is `v`. Then `S` is even. Otherwise the path
`z-x₁-S` would be odd with `W`-complete ends, and `w` would have a neighbour in its interior. -/
private theorem even_of_isStretch (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {S : List V} {u v w : V}
    (hS : IsStretch G P x₁ {v | v ∈ x₂ :: (l ++ m)} S u v)
    (hw : VertexComplete G w {v | v ∈ x₂ :: (l ++ m)}) (hwx : ¬ G.Adj x₁ w)
    (hwS : ∀ a ∈ S, a ≠ v → ¬ G.Adj w a) : Even (pathLength S) := by
  obtain ⟨hp, hlen, hint, hclean⟩ := h.isPathFrom_hub_first L hS
  have heven := even_pathLength_of_no_interior_adj h.inF7.isBerge hp (by omega)
    L.anticonnected_between hclean (h.hub_vertexComplete.mono L.subset_union) hS.complete hw
    fun a ha => by
      rcases hint a ha with rfl | ⟨haS, hav⟩
      exacts [fun hadj => hwx hadj.symm, hwS a haS hav]
  rw [hlen, Nat.even_iff] at heven
  rw [Nat.even_iff]
  omega

/-- Let `S` be an odd stretch from `u` to `v`. Then `S` has length one, and every `W`-complete
vertex is adjacent to `x₁` or to `u`. The path `z-x₁-S` is odd with `W`-complete ends, so it has
length three by statement 13.6, and every `W`-complete vertex has a neighbour in its interior. -/
private theorem pathLength_eq_one_of_isStretch (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {S : List V} {u v : V}
    (hS : IsStretch G P x₁ {v | v ∈ x₂ :: (l ++ m)} S u v) (hodd : Odd (pathLength S)) :
    pathLength S = 1 ∧ ∀ w, VertexComplete G w {v | v ∈ x₂ :: (l ++ m)} →
      G.Adj x₁ w ∨ G.Adj w u := by
  obtain ⟨hp, hlen, hint, hclean⟩ := h.isPathFrom_hub_first L hS
  have hzW := h.hub_vertexComplete.mono L.subset_union
  have hpodd : Odd (pathLength (z :: x₁ :: S)) := hlen ▸ hodd.add_even even_two
  have hone : pathLength S = 1 := by
    by_contra hne
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨a, ha, hc⟩ := exists_vertexComplete_interior_of_odd_path h.inF7.toInF5 hp hpodd
      (by omega) L.anticonnected_between hzW hS.complete
    exact hclean a ha hc
  refine ⟨hone, fun w hw => ?_⟩
  obtain ⟨a, ha, hadj⟩ := exists_interior_adj_of_odd_path h.inF7.isBerge hp hpodd (by omega)
    L.anticonnected_between hclean hzW hS.complete hw
  rcases hint a ha with rfl | ⟨haS, hav⟩
  · exact Or.inl hadj.symm
  · obtain rfl := hS.isPathFrom.eq_pair_of_length_one hone
    obtain rfl | rfl : a = u ∨ a = v := by simpa using haS
    exacts [Or.inr hadj, (hav rfl).elim]

/-- Let `p_a` and `p_d` be consecutive neighbours of `x₁` on the path, with an odd number of
`W`-complete edges between them. Together with `x₁` this part of the path is a hole, so `d - a` is
even, and there is only one such edge `pᵢpᵢ₊₁`. Its ends are the only `W`-complete vertices between
`p_a` and `p_d`. -/
private theorem exists_only_completeEdge (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {a d : ℕ} (had : a < d) (hd : d < P.length)
    (hxa : G.Adj x₁ P[a]) (hxd : G.Adj x₁ P[d])
    (hno : ∀ (k : ℕ) (hk : k < P.length), a < k → k < d → ¬ G.Adj x₁ P[k])
    (hodd : Odd (listCompleteEdges G {v | v ∈ x₂ :: (l ++ m)}
      ((P.drop a).take (d - a + 1))).ncard) :
    Even (d - a) ∧ ∃ i, a ≤ i ∧ i + 1 < d ∧ ∀ (k : ℕ) (hk : k < P.length), a ≤ k → k ≤ d →
      (VertexComplete G P[k] {v | v ∈ x₂ :: (l ++ m)} ↔ k = i ∨ k = i + 1) := by
  have hP := h.isPathFrom.isPathList
  have hG := h.inF7.isBerge
  have hW := L.anticonnected_between
  have hWx := fun k (hk : k < P.length) => h.eq_zero_of_first_adj L hk
  have hxW := L.first_not_vertexComplete
  generalize {v | v ∈ x₂ :: (l ++ m)} = W at *
  have hS := hP.isPathFrom_slice had.le hd
  have hSlen := length_slice P had.le hd
  -- this part of the path has a complete edge `pᵢpᵢ₊₁`, and `i + 1 < d`
  obtain ⟨i, hai, hid, hiW, hiW'⟩ : ∃ (i : ℕ) (_ : a ≤ i) (hid : i + 1 < d),
      VertexComplete G P[i] W ∧ VertexComplete G P[i + 1] W := by
    have hodd' := hodd
    rw [← hS.isPathList.ncard_edgeCompleteIndices] at hodd'
    obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero hodd'.pos.ne'
    have ht' := edgeCompleteIndices_lt ht
    have hc := (hS.isPathList.mem_edgeCompleteIndices_iff ht').mp ht
    rw [hSlen] at ht'
    simp only [List.getElem_take, List.getElem_drop] at hc
    refine ⟨a + t, by omega, ?_, hc.1, hc.2⟩
    by_contra hge
    have := hWx (a + (t + 1)) (by omega) hc.2
      (by simpa only [show a + (t + 1) = d by omega] using hxd)
    omega
  have hmem : ∀ k (hk : k < P.length), a ≤ k → k ≤ d → P[k] ∈ x₁ :: (P.drop a).take (d - a + 1) :=
    fun k hk h1 h2 => List.mem_cons_of_mem _ ((mem_slice_iff P had.le hd).mpr ⟨k, hk, h1, h2, rfl⟩)
  -- together with `x₁` this part of the path is a hole, which has an odd number of complete edges
  have hC : IsHoleList G (x₁ :: (P.drop a).take (d - a + 1)) := by
    refine hS.isHoleList_cons (by rw [pathLength, hSlen]; omega) hxa hxd
      (fun hx => h.notMem (List.mem_of_mem_drop (List.mem_of_mem_take hx)) (Or.inl L.first_mem))
      fun v hv => ?_
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_interior_slice_iff P had.le hd).mp hv
    exact hno k hk h1 h2
  have hCodd : Odd (listCompleteEdges G W (x₁ :: (P.drop a).take (d - a + 1))).ncard := by
    rwa [listCompleteEdges_cons hxW]
  refine ⟨?_, i, hai, hid, fun k hk h1 h2 => ⟨fun hc => ?_, ?_⟩⟩
  · -- the hole is even
    have := hG.even_of_isHoleList hC
    rw [List.length_cons, hSlen, Nat.even_iff] at this
    rw [Nat.even_iff]
    omega
  · -- a third complete vertex would make the number of complete edges of the hole even
    by_contra hne
    exact Nat.not_even_iff_odd.mpr hCodd (even_completeEdges_of_three hG hW hC
      ⟨hmem i (by omega) hai (by omega), hiW⟩ ⟨hmem (i + 1) (by omega) (by omega) hid.le, hiW'⟩
      ⟨hmem k hk h1 h2, hc⟩ (hP.ne_of_ne_index _ _ (by omega))
      (hP.ne_of_ne_index _ _ (by omega)) (hP.ne_of_ne_index _ _ (by omega)))
  · rintro (rfl | rfl)
    exacts [hiW, hiW']

/-- In an optimal counterexample, let `W` be the set of the vertices of the antipath strictly
between `x₁` and the first vertex `y` not adjacent to `p₁`. Let `p_a` and `p_d` be consecutive
neighbours of `x₁` on the path, with an odd number of `W`-complete edges between them. Then the
second vertex of the path is `W`-complete, and every `W`-complete vertex is at position `0`, `1` or
`3`. Let `pᵢpᵢ₊₁` be the only `W`-complete edge between `p_a` and `p_d`. The stretch from `p_a` to
`pᵢ` is even, so the one from `p_d` to `pᵢ₊₁` is odd. Hence `d = i + 2`, and every `W`-complete
vertex is adjacent to `x₁` or `p_d`. -/
theorem second_vertexComplete_of_odd (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {a d : ℕ} (had : a < d) (hd : d < P.length)
    (hxa : G.Adj x₁ P[a]) (hxd : G.Adj x₁ P[d])
    (hno : ∀ (k : ℕ) (hk : k < P.length), a < k → k < d → ¬ G.Adj x₁ P[k])
    (hodd : Odd (listCompleteEdges G {v | v ∈ x₂ :: (l ++ m)}
      ((P.drop a).take (d - a + 1))).ncard) :
    VertexComplete G (P[1]'(by have := h.two_lt_length; omega)) {v | v ∈ x₂ :: (l ++ m)} ∧
      ∀ (k : ℕ) (hk : k < P.length), VertexComplete G P[k] {v | v ∈ x₂ :: (l ++ m)} →
        k = 0 ∨ k = 1 ∨ k = 3 := by
  have hP := h.isPathFrom.isPathList
  obtain ⟨heven, i, hai, hid, hiff⟩ := h.exists_only_completeEdge L had hd hxa hxd hno hodd
  have hinj : ∀ {s t : ℕ} (hs : s < P.length) (ht : t < P.length), P[s] = P[t] ↔ s = t :=
    fun _ _ => hP.nodup.getElem_inj_iff
  have hiW' := (hiff (i + 1) (by omega) (by omega) hid.le).mpr (Or.inr rfl)
  -- The stretch from `p_a` to `pᵢ`.
  have hleft : IsStretch G P x₁ {v | v ∈ x₂ :: (l ++ m)} ((P.drop a).take (i - a + 1)) P[a] P[i] :=
    { isPathFrom := hP.isPathFrom_slice hai (by omega)
      subset := fun v hv => List.mem_of_mem_drop (List.mem_of_mem_take hv)
      adj_iff := fun v hv => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hai (by omega)).mp hv
        rw [hinj hk]
        refine ⟨fun hadj => ?_, fun he => by subst he; exact hxa⟩
        by_contra hne
        exact hno k hk (by omega) (by omega) hadj
      vertexComplete_iff := fun v hv => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hai (by omega)).mp hv
        rw [hinj hk, hiff k hk h1 (by omega)]
        omega }
  have hlenl := length_slice P hai (by omega)
  have hevenl := h.even_of_isStretch L hleft hiW' (hno (i + 1) _ (by omega) hid) fun v hv hvi => by
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hai (by omega)).mp hv
    rw [ne_eq, hinj hk] at hvi
    exact hP.not_adj_of_gap _ hk (by omega) (by omega)
  -- The stretch from `p_d` to `pᵢ₊₁`.
  have hright : IsStretch G P x₁ {v | v ∈ x₂ :: (l ++ m)}
      ((P.drop (i + 1)).take (d - (i + 1) + 1)).reverse P[d] P[i + 1] :=
    { isPathFrom := (hP.isPathFrom_slice hid.le hd).reverse
      subset := fun v hv => List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hv))
      adj_iff := fun v hv => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hid.le hd).mp (List.mem_reverse.mp hv)
        rw [hinj hk]
        refine ⟨fun hadj => ?_, fun he => by subst he; exact hxd⟩
        by_contra hne
        exact hno k hk (by omega) (by omega) hadj
      vertexComplete_iff := fun v hv => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hid.le hd).mp (List.mem_reverse.mp hv)
        rw [hinj hk, hiff k hk (by omega) h2]
        omega }
  have hlenr := length_slice P hid.le hd
  obtain ⟨hone, hcov⟩ := h.pathLength_eq_one_of_isStretch L hright (by
    rw [pathLength, hlenl, Nat.even_iff] at hevenl
    rw [pathLength_reverse, pathLength, hlenr, Nat.odd_iff]
    rw [Nat.even_iff] at heven
    omega)
  rw [pathLength_reverse, pathLength, hlenr] at hone
  have hcov' : ∀ (k : ℕ) (hk : k < P.length), VertexComplete G P[k] {v | v ∈ x₂ :: (l ++ m)} →
      k = 0 ∨ k = i + 1 ∨ k = i + 3 := fun k hk hc => by
    refine (hcov _ hc).imp (h.eq_zero_of_first_adj L hk hc) fun hadj => ?_
    have := (hP.adj_iff hk hd).mp hadj
    omega
  obtain rfl : i = 0 := by
    have := hcov' i (by omega) ((hiff i _ hai (by omega)).mpr (Or.inl rfl))
    omega
  exact ⟨hiW', hcov'⟩

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
