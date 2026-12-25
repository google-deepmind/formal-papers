/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.DeletableVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Optimal
import Mathlib.Tactic.TypeStar

/-!
# The antipath through both sets

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5. The result on two deletable
vertices shows that there is an antipath `x₁-⋯-xₛ-y₁-⋯-yₜ` with `X = {x₁, …, xₛ}`,
`Y = {y₁, …, yₜ}` and `s ≥ 2`. The vertex `p₁` is `X`-complete and not `Y`-complete, so there is a
first vertex `y` in this order that is not adjacent to `p₁`. The proof then works with the set `W`
of the vertices strictly between `x₁` and `y`.

## Main definitions

* `IsAntipathLayout`: such an antipath, cut into `x₁`, `x₂`, the rest of `X`, the vertices of `Y`
  before `y`, `y`, and the rest of `Y`

## Main results

* `OptimalEvenEdgePath.exists_isAntipathLayout`: the antipath exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- The list `x₁, x₂, l, m, y, r` is an antipath, `X` is the set of the vertices `x₁, x₂, l`, and
`Y` is the set of the vertices `m, y, r`. The vertex `p₁` is adjacent to all vertices of `m`, and
not to `y`. This collects the notation of the proof of statement 17.5. -/
structure IsAntipathLayout (G : SimpleGraph V) (X Y : Set V) (p₁ x₁ x₂ y : V) (l m r : List V) :
    Prop where
  /-- The whole list is an antipath. -/
  isAntipathList : IsAntipathList G (x₁ :: x₂ :: (l ++ (m ++ y :: r)))
  /-- The first part is `X`. -/
  mem_left_iff : ∀ v, v ∈ X ↔ v ∈ x₁ :: x₂ :: l
  /-- The second part is `Y`. -/
  mem_right_iff : ∀ v, v ∈ Y ↔ v ∈ m ++ y :: r
  /-- The vertex `p₁` is adjacent to the vertices of `Y` before `y`. -/
  adj_of_mem : ∀ v ∈ m, G.Adj p₁ v
  /-- The vertex `p₁` is not adjacent to `y`. -/
  not_adj : ¬ G.Adj p₁ y

namespace IsAntipathLayout

variable {x₁ x₂ y : V} {l m r : List V} (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r)
include L

/-- The vertex `x₁` is in `X`. -/
theorem first_mem : x₁ ∈ X := (L.mem_left_iff x₁).mpr List.mem_cons_self

/-- The vertex `x₂` is in `X`. -/
theorem second_mem : x₂ ∈ X :=
  (L.mem_left_iff x₂).mpr (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The vertex `y` is in `Y`. -/
theorem missed_mem : y ∈ Y := (L.mem_right_iff y).mpr (by simp)

/-- The vertices from `x₁` to `y` form an antipath. -/
theorem isAntipathFrom : IsAntipathFrom G (x₁ :: (x₂ :: (l ++ m) ++ [y])) x₁ y := by
  refine ⟨?_, rfl, by rw [← List.cons_append, List.getLast?_concat]⟩
  have hpre := L.isAntipathList.isPathList.take
    (k := (x₁ :: (x₂ :: (l ++ m) ++ [y])).length) (by simp)
  rwa [show x₁ :: x₂ :: (l ++ (m ++ y :: r)) = x₁ :: (x₂ :: (l ++ m) ++ [y]) ++ r by simp,
    List.take_left] at hpre

omit L in
/-- The interior of the antipath from `x₁` to `y`. -/
theorem interior_eq : interior (x₁ :: (x₂ :: (l ++ m) ++ [y])) = x₂ :: (l ++ m) := by
  rw [interior, List.tail_cons, List.dropLast_concat]

/-- The vertices of `X` other than `x₁` are strictly between `x₁` and `y`. -/
theorem mem_of_mem_left {v : V} (hv : v ∈ X) : v = x₁ ∨ v ∈ x₂ :: (l ++ m) := by
  have := (L.mem_left_iff v).mp hv
  simp only [List.mem_cons, List.mem_append] at this ⊢
  tauto

/-- The vertices strictly between `x₁` and `y` are in `X ∪ Y`. -/
theorem subset_union : {v | v ∈ x₂ :: (l ++ m)} ⊆ X ∪ Y := fun v hv => by
  rw [Set.mem_union, L.mem_left_iff, L.mem_right_iff]
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hv ⊢
  tauto

/-- The vertices of the antipath before `y` are those of `X` and of `m`. -/
theorem mem_before_iff {v : V} : v ∈ x₁ :: x₂ :: (l ++ m) ↔ v ∈ X ∨ v ∈ m := by
  rw [L.mem_left_iff]
  simp only [List.mem_cons, List.mem_append]
  tauto

/-- The vertices of the antipath before `y` are in `X ∪ Y`. -/
theorem before_subset : {v | v ∈ x₁ :: x₂ :: (l ++ m)} ⊆ X ∪ Y := fun v hv =>
  (L.mem_before_iff.mp hv).imp_right fun hv => (L.mem_right_iff v).mpr (List.mem_append_left _ hv)

/-- The vertex `x₁` is not in `Y`. -/
theorem first_notMem : x₁ ∉ Y := fun hx => by
  have h1 := (List.nodup_cons.mp L.isAntipathList.nodup).1
  rw [L.mem_right_iff] at hx
  exact h1 (List.mem_cons_of_mem _ (List.mem_append_right _ hx))

/-- The vertex `x₁` is not adjacent to `x₂`. -/
theorem first_not_adj : ¬ G.Adj x₁ x₂ :=
  (L.isAntipathList.isPathList.adj_succ (i := 0) (by simp)).2

/-- The vertex `x₁` is not adjacent to all vertices strictly between `x₁` and `y`. -/
theorem first_not_vertexComplete : ¬ VertexComplete G x₁ {v | v ∈ x₂ :: (l ++ m)} :=
  fun hc => L.first_not_adj (hc x₂ List.mem_cons_self)

/-- The vertex `x₁` is adjacent to every vertex after `x₂`. -/
theorem first_adj {v : V} (hv : v ∈ l ++ (m ++ y :: r)) : G.Adj x₁ v :=
  L.isAntipathList.adj_of_cons_cons hv

/-- A vertex adjacent to `x₁` and to all vertices strictly between `x₁` and `y` is `X`-complete. -/
theorem vertexComplete_left {v : V} (hv : VertexComplete G v {v | v ∈ x₂ :: (l ++ m)})
    (hx : G.Adj v x₁) : VertexComplete G v X := fun x hxX => by
  rcases L.mem_of_mem_left hxX with rfl | hx'
  exacts [hx, hv x hx']

/-- The set of the vertices strictly between `x₁` and `y` is anticonnected. -/
theorem anticonnected_between : AnticonnectedSet G {v | v ∈ x₂ :: (l ++ m)} := by
  have h1 := IsPathList.tail (L.isAntipathFrom.isPathFrom.isPathList.dropLast (by simp))
    (by simp only [List.length_dropLast, List.length_cons, List.length_append]; omega)
  rw [← interior_eq (x₁ := x₁) (y := y), interior, ← List.tail_dropLast]
  exact h1.connectedSet_setOf_mem

/-- The union of `Y` and the vertices strictly between `x₁` and `y` is anticonnected. -/
theorem anticonnected_between_union : AnticonnectedSet G ({v | v ∈ x₂ :: (l ++ m)} ∪ Y) := by
  have hset : {v | v ∈ x₂ :: (l ++ m)} ∪ Y = {v | v ∈ x₂ :: (l ++ (m ++ y :: r))} := by
    ext v
    rw [Set.mem_union, L.mem_right_iff]
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append]
    tauto
  rw [hset]
  exact IsPathList.connectedSet_setOf_mem
    (L.isAntipathList.isPathList.tail (by simp))

/-- The set of the vertices of the antipath before `y` is anticonnected. -/
theorem anticonnected_before : AnticonnectedSet G {v | v ∈ x₁ :: x₂ :: (l ++ m)} := by
  have h1 := IsPathList.connectedSet_setOf_mem
    (L.isAntipathFrom.isPathFrom.isPathList.dropLast (by simp))
  rwa [← List.cons_append, List.dropLast_concat] at h1

/-- The vertices before `y` form an antipath that starts at `x₁`. -/
theorem exists_isAntipathFrom_before : ∃ u, IsAntipathFrom G (x₁ :: x₂ :: (l ++ m)) x₁ u := by
  have h1 := L.isAntipathFrom.isPathFrom.isPathList.dropLast (by simp)
  rw [← List.cons_append, List.dropLast_concat] at h1
  exact ⟨_, h1, rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩

/-- The part of the antipath through `X` is an antipath from `x₁` to its last vertex in `X`. -/
private theorem isAntipathFrom_left {t : List V} {u : V} (ht : x₁ :: x₂ :: l = t ++ [u]) :
    IsAntipathFrom G (t ++ [u]) x₁ u := by
  refine ⟨?_, by rw [← ht]; rfl, List.getLast?_concat⟩
  have hpre := L.isAntipathList.isPathList.take (k := (x₁ :: x₂ :: l).length) (by simp)
  rwa [← List.cons_append, ← List.cons_append, List.take_left, ht] at hpre

/-- The vertex `y` is adjacent to all vertices of the antipath before it, except the one just before
it. -/
private theorem missed_adj {t : List V} {u : V} (ht : x₁ :: x₂ :: (l ++ m) = t ++ [u]) :
    (∀ v ∈ t, G.Adj y v) ∧ ¬ G.Adj y u := by
  have h1 := L.isAntipathFrom.reverse
  rw [← List.cons_append, ht, List.append_assoc, List.reverse_append, List.singleton_append,
    List.reverse_cons, List.reverse_singleton] at h1
  have h2 : IsAntipathList G (y :: u :: t.reverse) := by simpa using h1.isAntipathList
  exact ⟨fun v hv => h2.adj_of_cons_cons (List.mem_reverse.mpr hv),
    (h2.isPathList.adj_succ (i := 0) (by simp)).2⟩

/-- Some vertex before `y` is not adjacent to `y`. -/
theorem missed_not_vertexComplete : ¬ VertexComplete G y {v | v ∈ x₁ :: x₂ :: (l ++ m)} := by
  obtain ⟨t, u, ht⟩ := (List.eq_nil_or_concat (x₁ :: x₂ :: (l ++ m))).resolve_left (by simp)
  rw [List.concat_eq_append] at ht
  exact fun hc => (L.missed_adj ht).2 (hc u (by rw [Set.mem_ofPred_eq, ht]; simp))

/-- If `y` is not the first vertex of `Y`, then `y` is `X`-complete. -/
theorem missed_vertexComplete (hm : m ≠ []) : VertexComplete G y X := by
  obtain ⟨m, u, rfl⟩ := (List.eq_nil_or_concat m).resolve_left hm
  refine fun v hv => (L.missed_adj (t := x₁ :: x₂ :: (l ++ m)) (u := u) (by simp)).1 v ?_
  have := (L.mem_left_iff v).mp hv
  simp only [List.mem_cons, List.mem_append] at this ⊢
  tauto

omit L in
/-- Suppose that `y` is the first vertex of `Y`, and let `u` be the last vertex of `X`. The part of
the antipath through `X` goes from `x₁` to `u`, and `y` is complete to `X \ {u}`. -/
theorem exists_last_left (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l [] r) :
    ∃ (u : V) (D : List V), IsAntipathFrom G D x₁ u ∧ (∀ v, v ∈ D ↔ v ∈ X) ∧
      pathLength D = l.length + 1 ∧ VertexComplete G y (X \ {u}) := by
  obtain ⟨t, u, ht⟩ := (List.eq_nil_or_concat (x₁ :: x₂ :: l)).resolve_left (by simp)
  rw [List.concat_eq_append] at ht
  have hXt : ∀ v, v ∈ t ++ [u] ↔ v ∈ X := fun v => by rw [L.mem_left_iff, ht]
  refine ⟨u, _, L.isAntipathFrom_left ht, hXt, ?_, fun v hv => ?_⟩
  · rw [← ht]
    rfl
  · exact (L.missed_adj (by rw [List.append_nil, ht])).1 v
      ((List.mem_append.mp ((hXt v).mpr hv.1)).resolve_right (hv.2 ∘ List.mem_singleton.mp))

end IsAntipathLayout

/-- Let `X` be anticonnected with at least two vertices. Suppose that for any two distinct vertices
`a, b ∈ X` such that `X \ {a}` and `X \ {b}` are anticonnected, one of `a` and `b` is the only
vertex of `X` that is not `Y`-complete. Then `X` is the vertex set of an antipath that ends at the
only vertex of `X` that is not `Y`-complete. -/
private theorem exists_antipath_of_deletable [Finite V] (hX : AnticonnectedSet G X)
    (hns : ¬ X.Subsingleton)
    (hdel : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → AnticonnectedSet G (X \ {a}) → AnticonnectedSet G (X \ {b}) →
      (∀ v ∈ X, VertexComplete G v Y ↔ v ≠ a) ∨ ∀ v ∈ X, VertexComplete G v Y ↔ v ≠ b) :
    ∃ (q : List V) (a b : V), IsAntipathFrom G q a b ∧ a ≠ b ∧ (∀ v, v ∈ q ↔ v ∈ X) ∧
      ∀ v ∈ X, VertexComplete G v Y ↔ v ≠ b := by
  obtain ⟨a, ha, b, hb, hab, hda, hdb⟩ := hX.exists_two_nonanticut hns
  wlog hu : ∀ v ∈ X, VertexComplete G v Y ↔ v ≠ b generalizing a b with H
  · exact H b hb a ha hab.symm hdb hda ((hdel a ha b hb hab hda hdb).resolve_right hu)
  have hbY : ¬ VertexComplete G b Y := fun hc => (hu b hb).mp hc rfl
  obtain ⟨q, hq, hqX⟩ := hX.exists_isPathFrom ha hb
  refine ⟨q, a, b, hq, hab, fun v => ⟨hqX v, fun hv => ?_⟩, hu⟩
  by_contra hvq
  -- Some vertex `u` of `X` outside the antipath is deletable. Then `b` would be `Y`-complete.
  obtain ⟨u, ⟨huX, huq⟩, hdu⟩ := hX.exists_noncut_outside
    hq.isPathList.connectedSet_setOf_mem hqX fun he =>
      hvq (show v ∈ {u | u ∈ q} from he ▸ hv)
  have hua : u ≠ a := fun he => huq (he ▸ hq.ends_mem.1)
  have hub : u ≠ b := fun he => huq (he ▸ hq.ends_mem.2)
  rcases hdel u huX a ha hua hdu hda with h' | h'
  exacts [hbY ((h' b hb).mpr hub.symm), hbY ((h' b hb).mpr hab.symm)]

namespace OptimalEvenEdgePath

/-- In an optimal counterexample, `X` has at least two vertices. If `X = {x}`, then `z-x-p₁-⋯-pₙ` is
an odd path of length at least five. Its ends are `Y`-complete and its interior vertices are not,
which contradicts statement 13.6. -/
private theorem left_not_subsingleton [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) :
    ¬ X.Subsingleton := by
  intro hX
  obtain ⟨x, hxX⟩ : X.Nonempty := by
    by_contra hne
    exact h.first_ne_last ((h.vertexComplete_left_iff h.last_mem).mp
      fun v hv => (hne ⟨v, hv⟩).elim).symm
  have hxY : ¬ VertexComplete G x Y := fun hc =>
    not_anticonnectedSet_union_of_complete (fun u hu => hX hxX hu ▸ hc) ⟨x, hxX⟩ h.right_nonempty
      h.union_anticonnected
  have hzx := h.hub_vertexComplete_left x hxX
  have hxP : IsPathFrom G (x :: P) x pₙ :=
    h.isPathFrom.cons (h.vertexComplete_first x hxX).symm
      (fun hx => h.notMem hx (Or.inl hxX)) fun v hv hne hadj =>
        hne ((h.vertexComplete_left_iff hv).mp fun u hu => hX hxX hu ▸ hadj.symm)
  have hzP : IsPathFrom G (z :: x :: P) z pₙ :=
    hxP.cons hzx (by simp [hzx.ne, h.hub_notMem]) fun v hv hne =>
      h.hub_not_adj v ((List.mem_cons.mp hv).resolve_left hne)
  have hlen : pathLength (z :: x :: P) = pathLength P + 2 := by
    have := h.two_lt_length
    simp only [pathLength, List.length_cons]
    omega
  have hodd := h.odd_pathLength
  have h1 := h.one_lt_pathLength
  rw [Nat.odd_iff] at hodd
  obtain ⟨v, hv, hvY⟩ := exists_vertexComplete_interior_of_odd_path h.inF7.toInF5 hzP
    (by rw [hlen, Nat.odd_iff]; omega) (by omega) h.right_anticonnected h.hub_vertexComplete_right
    h.vertexComplete_last
  obtain ⟨hv, hvz, hvn⟩ := hzP.mem_interior_iff.mp hv
  rcases List.mem_cons.mp ((List.mem_cons.mp hv).resolve_left hvz) with rfl | hv
  exacts [hxY hvY, hvn ((h.vertexComplete_right_iff v hv).mp hvY)]

/-- In an optimal counterexample, there is an antipath that goes first through all of `X` and then
through all of `Y`, and `X` has at least two vertices. This is step (3) in the proof of statement
17.5. The antipaths for `X` and for `Y` come from the result on two deletable vertices and the
symmetry between `X` and `Y`. -/
theorem exists_isAntipathLayout [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) :
    ∃ (x₁ x₂ y : V) (l m r : List V), IsAntipathLayout G X Y p₁ x₁ x₂ y l m r := by
  have h' := h.reverse
  obtain ⟨a, ha, b, hb, hab, hda, hdb⟩ :=
    h.left_anticonnected.exists_two_nonanticut h.left_not_subsingleton
  have hdisj := (h.disjoint_and_vertexComplete_iff ha hb hab hda hdb).1
  obtain ⟨p, a, b, hp, hab, hpX, hbY⟩ := exists_antipath_of_deletable h.left_anticonnected
    h.left_not_subsingleton fun a ha b hb hab hda hdb =>
      (h.disjoint_and_vertexComplete_iff ha hb hab hda hdb).2
  obtain ⟨q, c, d, hq, -, hqY, hdX⟩ := exists_antipath_of_deletable h'.left_anticonnected
    h'.left_not_subsingleton fun a ha b hb hab hda hdb =>
      (h'.disjoint_and_vertexComplete_iff ha hb hab hda hdb).2
  have hbX := (hpX b).mp hp.ends_mem.2
  have hbd : ¬ G.Adj b d := by
    obtain ⟨w, hwY, hbw⟩ := not_vertexComplete_iff.mp fun hc => (hbY b hbX).mp hc rfl
    obtain rfl : w = d := by
      by_contra hwd
      exact hbw ((hdX w hwY).mpr hwd b hbX).symm
    exact hbw
  have hpq : IsAntipathFrom G (p ++ q.reverse) a c := by
    refine hp.append hq.reverse (fun v hv hvq =>
      Set.disjoint_left.mp hdisj ((hpX v).mp hv) ((hqY v).mp (List.mem_reverse.mp hvq)))
      fun v hv w hw => ?_
    have hvX := (hpX v).mp hv
    have hwY := (hqY w).mp (List.mem_reverse.mp hw)
    refine ⟨fun hvw => ⟨?_, ?_⟩, ?_⟩
    · by_contra hvb
      exact hvw.2 ((hbY v hvX).mpr hvb w hwY)
    · by_contra hwd
      exact hvw.2 ((hdX w hwY).mpr hwd v hvX).symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun he => Set.disjoint_left.mp hdisj hvX (he ▸ hwY), hbd⟩
  -- Cut the second part at the first vertex not adjacent to `p₁`.
  obtain ⟨w, hwY, hw⟩ := not_vertexComplete_iff.mp fun hc =>
    h.first_ne_last ((h.vertexComplete_right_iff _ h.first_mem).mp hc)
  obtain ⟨k, ⟨hk, hky⟩, hkmin⟩ := exists_isLeast_positions (l := q.reverse) (p := (¬ G.Adj p₁ ·))
    ⟨w, List.mem_reverse.mpr ((hqY w).mpr hwY), hw⟩
  have hcut : q.reverse.take k ++ q.reverse[k] :: q.reverse.drop (k + 1) = q.reverse := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  obtain ⟨x₁, x₂, l, rfl⟩ : ∃ x₁ x₂ l, p = x₁ :: x₂ :: l := by
    have := hp.two_le_length_of_ends_ne hab
    match p, this with
    | x₁ :: x₂ :: l, _ => exact ⟨x₁, x₂, l, rfl⟩
  refine ⟨x₁, x₂, q.reverse[k], l, q.reverse.take k, q.reverse.drop (k + 1), ?_,
    fun v => (hpX v).symm, fun v => ?_, fun v hv => ?_, hky⟩
  · rw [hcut]
    exact hpq.isAntipathList
  · rw [hcut, List.mem_reverse, hqY]
  · obtain ⟨i, hi, hik, rfl⟩ := mem_take_iff_exists_getElem.mp hv
    by_contra hn
    exact hik.not_ge (hkmin ⟨hi, hn⟩)

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
