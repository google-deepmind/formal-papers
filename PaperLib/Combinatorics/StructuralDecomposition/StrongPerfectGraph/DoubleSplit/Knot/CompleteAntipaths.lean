/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.MajorVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.LocalSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Anticonnected sets complete to the short antipaths of a knot

Let the antipaths of a knot have length one, and let one of its paths be longer. Let `F` be an
anticonnected set off the knot, and suppose that at most one vertex of every corner is not complete
to `F`, but that the vertices complete to `F` do not resolve the knot. Then they miss some path `P
i`, so all four ends of the antipaths are complete to `F`. An end of `Q 0`, then `P i`, and then the
other end of `Q 0` form an odd path. Its ends are complete to `F` and its internal vertices are not.
By the theorem of Roussel and Rubio every vertex complete to `F` has a neighbour on `P i`, so no
vertex of the other path is complete to `F` either.

Now both paths of the knot play the same role. For the longer one the theorem gives a leap: two
nonadjacent vertices of `F`, one of which sees only the first vertex of the path and the other one
only the last vertex. They have no common neighbour on the other path, since this would close an odd
hole. So the theorem, applied to these two vertices and the other path, gives the same pattern
there. Since the signs of a knot have odd sum, the two vertices see the paths as the two ends of an
antipath do.

## Main results

* `Knot.exists_seesAs_of_subsingleton`: two nonadjacent vertices that see the paths as the two ends
  of an antipath do

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The two vertices of a leap on an odd path `b-Q-a` have no common neighbour in any disjoint set
`Q'` anticomplete to `Q`. -/
private theorem no_common_neighbor {G : SimpleGraph V} (hG : IsBerge G)
    {Q Q' : List V} {x y a b f g : V}
    (hQ : IsPathFrom G Q x y) (hodd : Odd (pathLength Q))
    (hleap : IsLeapForPath G (b :: (Q ++ [a])) f g)
    (hanti : G.IsAntiCompleteBetween {v | v ∈ Q'} {v | v ∈ Q}) :
    ∀ w ∈ Q', ¬ (G.Adj f w ∧ G.Adj g w) := by
  have hQlen := hQ.isPathList.length_eq_pathLength_add_one
  have hp := hleap.isPathFrom
  rw [interior_cons_append_singleton] at hp
  intro w hw ⟨hwf, hwg⟩
  obtain ⟨v, hv, hwv⟩ := exists_adj_interior_of_odd_pathLength hG hp hleap.not_adj hwf.symm
    hwg.symm (by rw [pathLength_cons_append_singleton, hQlen]; exact hodd.add_one.add_one)
  rw [interior_cons_append_singleton] at hv
  exact hanti hw hv hwv

/-- In a four-vertex antipath `[x, f, g, y]`, `g` sees only `x` among `{x, y}` and `f` sees only
`y`. -/
private theorem four_antipath_neighbors {G : SimpleGraph V} {x y f g : V}
    (h : IsAntipathFrom G [x, f, g, y] x y) :
    (∀ w ∈ [x, y], G.Adj g w ↔ w = x) ∧
    (∀ w ∈ [x, y], G.Adj f w ↔ w = y) := by
  have hnd := h.nodup
  obtain ⟨hxf, -, hgy, hxg, -, hfy⟩ := isPathList_four_iff.mp h.isPathList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨-, hxg', hxy⟩, ⟨-, hfy'⟩, -⟩ := hnd
  constructor <;> intro w hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl
  · exact iff_of_true (adj_of_not_compl_adj hxg' hxg).symm rfl
  · exact iff_of_false hgy.2 (Ne.symm hxy)
  · exact iff_of_false (fun h => hxf.2 h.symm) hxy
  · exact iff_of_true (adj_of_not_compl_adj hfy' hfy) rfl

/-- On an odd path `b-Q-a` whose ends are complete to a nonadjacent pair `{f, g}` with no common
neighbour on `Q`, `f` and `g` see the two ends of `Q` privately in some order. -/
private theorem second_pair_neighbors [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Q : List V} {x y a b f g : V}
    (hQ : IsPathFrom G Q x y) (hodd : Odd (pathLength Q))
    (hp : IsPathFrom G (b :: (Q ++ [a])) b a)
    (hnfg : ¬ G.Adj f g)
    (ha : VertexComplete G a ({f, g} : Set V)) (hb : VertexComplete G b ({f, g} : Set V))
    (hcommon : ∀ w ∈ Q, ¬ (G.Adj f w ∧ G.Adj g w)) :
    ((∀ w ∈ Q, G.Adj f w ↔ w = x) ∧ (∀ w ∈ Q, G.Adj g w ↔ w = y)) ∨
    ((∀ w ∈ Q, G.Adj g w ↔ w = x) ∧ (∀ w ∈ Q, G.Adj f w ↔ w = y)) := by
  have hlen := pathLength_cons_append_singleton_of_ne_nil b a hQ.ne_nil
  rcases leap_or_short_antipath_of_odd_path hG hp (odd_pathLength_cons_append_singleton b a hodd)
    (by omega) (anticonnectedSet_pair hnfg) (fun w hw hc => by
      rw [interior_cons_append_singleton] at hw
      exact hcommon w hw ⟨(hc f (Or.inl rfl)).symm, (hc g (Or.inr rfl)).symm⟩) hb ha with
    ⟨-, u, hu, v, hv, hl⟩ | ⟨-, c, d, hcd, R, hR, hRodd, hRint⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hl.ne
    · exact Or.inl (hl.adj_iff_of_cons_concat hQ)
    · exact Or.inr (hl.adj_iff_of_cons_concat hQ)
    · exact absurd rfl hl.ne
  · rw [interior_cons_append_singleton] at hcd
    subst hcd
    obtain rfl : c = x := by simpa using hQ.head?_eq
    obtain rfl : d = y := by simpa using hQ.getLast?_eq
    have hadj : G.Adj c d := hQ.isPathList.adj_succ (i := 0) (by simp)
    rcases hR.eq_four_of_interior_subset_pair hRodd (fun h => h.2 hadj) hRint with rfl | rfl
    · exact Or.inr (four_antipath_neighbors hR)
    · exact Or.inl (four_antipath_neighbors hR)

namespace Knot

variable {G : SimpleGraph V} (k : Knot G) {F : Set V}

/-- A path of the knot can be extended at both ends by the two ends of an antipath of length one. -/
private theorem isPathFrom_extended (hQ : ∀ j, pathLength (k.Q j) = 1) (i : Fin 2) :
    IsPathFrom G (k.q 0 (k.sign i 0) :: (k.P i ++ [k.q 0 (k.sign i 0 + 1)])) (k.q 0 (k.sign i 0))
      (k.q 0 (k.sign i 0 + 1)) := by
  have hs : ∀ a : Fin 2, a + a = 0 ∧ a + 1 + a = 1 ∧ a ≠ a + 1 := by decide
  obtain ⟨h₀, h₁, hne⟩ := hs (k.sign i 0)
  have hadj : ∀ t, ∀ x ∈ k.P i, (G.Adj (k.q 0 t) x ↔ x = k.p i (t + k.sign i 0)) := fun t x hx => by
    rw [G.adj_comm, k.adj_iff i 0 t x hx]
  have hq : ∀ t, k.q 0 t ∉ k.P i := fun t h => k.disjoint i 0 _ h (k.q_mem 0 t)
  exact (k.isPathFrom i).cons_concat ((hadj _ _ (k.p_mem i 0)).mpr (by rw [h₀]))
    ((hadj _ _ (k.p_mem i 1)).mpr (by rw [h₁])) (fun h => (k.adj_q_q_iff hQ).mp h rfl)
    ((k.q_injective 0).ne hne)
    (fun x hx hne h => hne (by rw [(hadj _ x hx).mp h, h₀]))
    fun x hx hne h => hne (by rw [(hadj _ x hx).mp h, h₁])

/-- Any choice of one end of each path is the choice of the ends that see some end of an antipath.
-/
private theorem exists_column : ∀ σ : Fin 2 → Fin 2 → Fin 2, σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 →
    ∀ s : Fin 2 → Fin 2, ∃ j t, ∀ i, s i = t + σ i j := by
  decide

/-- Let the antipaths of a knot in a Berge graph have length one, and let some path be longer. Let
`F` be an anticonnected set. Suppose that at most one vertex of every corner is not complete to `F`,
but that the vertices complete to `F` do not resolve the knot. Then there are nonadjacent vertices
`y, y'` in `F` and an antipath `Q j` such that `y` and `y'` see the paths as the two ends of `Q j`
do. -/
theorem exists_seesAs_of_subsingleton [Finite V] (hG : IsBerge G)
    (hQ : ∀ j, pathLength (k.Q j) = 1) (hlong : ∃ i, pathLength (k.P i) ≠ 1)
    (hanti : AnticonnectedSet G F)
    (hsat : ∀ u, (k.corner u \ {x | VertexComplete G x F}).Subsingleton)
    (hres : ¬ k.Resolves {x | VertexComplete G x F}) :
    ∃ y ∈ F, ∃ y' ∈ F, ¬ G.Adj y y' ∧ ∃ j t, k.SeesAs y j t ∧ k.SeesAs y' j (t + 1) := by
  have hodd := k.odd_pathLength_P hG
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ v ∈ k.P i, ¬ VertexComplete G v F := by
    by_contra! h
    exact hres ((k.resolves_iff hQ).mpr ⟨hsat, h⟩)
  -- the ends of the antipaths are complete to `F`
  have hqF : ∀ j t, VertexComplete G (k.q j t) F := fun j t => by
    have hs : ∀ t a : Fin 2, t = t + a + a := by decide
    by_contra h
    have he := hsat (i₀, t + k.sign i₀ j) ⟨Or.inl rfl, hi₀ _ (k.p_mem _ _)⟩
      ⟨k.q_mem_corner_iff.mpr (hs _ _), h⟩
    exact k.disjoint i₀ j _ (k.p_mem _ _) (he ▸ k.q_mem j t)
  -- the other path has no vertex complete to `F`
  have hint : ∀ {i}, (∀ v ∈ k.P i, ¬ VertexComplete G v F) →
      ∀ v ∈ interior (k.q 0 (k.sign i 0) :: (k.P i ++ [k.q 0 (k.sign i 0 + 1)])),
        ¬ VertexComplete G v F := fun h => by rwa [interior_cons_append_singleton]
  have hlen : ∀ i, pathLength (k.q 0 (k.sign i 0) :: (k.P i ++ [k.q 0 (k.sign i 0 + 1)])) =
      pathLength (k.P i) + 2 := fun i =>
    pathLength_cons_append_singleton_of_ne_nil _ _ (k.isPathFrom i).ne_nil
  have hPF : ∀ i, ∀ v ∈ k.P i, ¬ VertexComplete G v F := by
    intro i v hv hvF
    by_cases hi : i₀ = i
    · exact hi₀ v (hi ▸ hv) hvF
    · obtain ⟨w, hw, hvw⟩ := exists_interior_adj_of_odd_path hG (k.isPathFrom_extended hQ i₀)
        (odd_pathLength_cons_append_singleton _ _ (hodd i₀)) (by rw [hlen]; omega) hanti (hint hi₀)
        (hqF _ _) (hqF _ _) hvF
      rw [interior_cons_append_singleton] at hw
      exact k.anticomplete_of_ne hi hw hv hvw.symm
  -- a leap for the longer path
  obtain ⟨i, hi⟩ := hlong
  have hi3 : 3 ≤ pathLength (k.P i) := by
    obtain ⟨l, hl⟩ := hodd i
    omega
  obtain ⟨y, hy, y', hy', hleap⟩ := exists_leap_of_long_odd_path hG (k.isPathFrom_extended hQ i)
    (odd_pathLength_cons_append_singleton _ _ (hodd i)) (by rw [hlen]; omega) hanti
    (hint (hPF i)) (hqF _ _) (hqF _ _)
  obtain ⟨-, -, -, hyy', -⟩ := id hleap
  obtain ⟨hyP, hyP'⟩ := hleap.adj_iff_of_cons_concat (k.isPathFrom i)
  -- the same pattern on the other path
  have hpair : ∀ j t, VertexComplete G (k.q j t) {y, y'} := by
    rintro j t w (rfl | rfl)
    exacts [hqF j t w hy, hqF j t w hy']
  have hother := second_pair_neighbors hG (k.isPathFrom (i + 1)) (hodd _)
    (k.isPathFrom_extended hQ (i + 1)) hyy' (hpair _ _) (hpair _ _)
    (no_common_neighbor hG (k.isPathFrom i) (hodd i) hleap fun w hw v hv h =>
      k.anticomplete i v hv w hw h.symm)
  obtain ⟨s, hs⟩ : ∃ s : Fin 2 → Fin 2, ∀ l, ∀ w ∈ k.P l,
      (G.Adj y w ↔ w = k.p l (s l)) ∧ (G.Adj y' w ↔ w = k.p l (s l + 1)) := by
    have hl : ∀ i l : Fin 2, l ≠ i → l = i + 1 := by decide
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, ∀ w ∈ k.P (i + 1),
        (G.Adj y w ↔ w = k.p (i + 1) b) ∧ (G.Adj y' w ↔ w = k.p (i + 1) (b + 1)) := by
      rcases hother with h | h
      exacts [⟨0, fun w hw => ⟨h.1 w hw, h.2 w hw⟩⟩, ⟨1, fun w hw => ⟨h.2 w hw, h.1 w hw⟩⟩]
    refine ⟨fun l => if l = i then 0 else b, fun l w hw => ?_⟩
    by_cases h : l = i
    · obtain rfl := h
      simpa only [ite_eq_left rfl] using ⟨hyP w hw, hyP' w hw⟩
    · obtain rfl := hl i l h
      simpa only [ite_eq_right h] using hb w hw
  obtain ⟨j, t, ht⟩ := exists_column _ k.sign_sum s
  refine ⟨y, hy, y', hy', hyy', j, t,
    ⟨fun {l w} hw => ?_, fun {j' t'} h => absurd (hqF j' t' y hy).symm h⟩,
    fun {l w} hw => ?_, fun {j' t'} h => absurd (hqF j' t' y' hy').symm h⟩
  · rw [(hs l w hw).1, ht]
  · rw [(hs l w hw).2, ht, add_right_comm]

end Knot

end PaperLib.PerfectGraph
