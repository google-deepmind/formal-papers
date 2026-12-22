/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.ThirdVertexNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePairEvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.EndMissesInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.MiddlePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.OddWheelRim
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.Orientation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.PathToRim
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesMiddle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Construction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# The remaining steps of the no-wheel argument

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w` other than `z,
x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not `Y`-complete.
Suppose `y` is not adjacent to both `x₀` and `x₁`, and `y` has no rim neighbour outside `{z, x₀,
x₁}`. This file records the three remaining tasks. One of `x₀, x₁` has no neighbour in the interior
of `T`. The two triples share an end. A path from `z` to `c₂` through the interior of `T` then gives
an odd wheel.

## Main definitions

* `TailRimPathData`: the path from `z` through the tail to the rim
* `TwoTriplesContext`: all hypotheses after `y` is shown to miss the rim

## Main results

* `end_anticomplete_tail_interior`: one end misses the interior of `T`
* `orientation_of_context`: the triples share an end
* `exists_clean_path_to_middle_of_context`: the path to `c₂`
* `false_of_context_clean_path`: the final contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A path `P = z-y-p₁-⋯-p_k` from `z` to a `Y`-complete rim vertex `p_k` outside `{z, x₀, x₁}` that
is not complete to `{x₀, x₁}`. It avoids `Y`, `x₀` and `x₁`, has length at least four, has `z` and
`p_k` as its only `Y`-complete vertices, runs through the rim and the interior of `T`, and contains
the interior of `T`. -/
private structure TailRimPathData (G : SimpleGraph V) (C : List V) (Y : Set V) (x₀ z x₁ y : V)
    (T : List V) where
  /-- The path `z-y-p₁-⋯-p_k` from `z` to `pn`, with `y` as its second vertex. -/
  P : List V
  /-- The `Y`-complete end vertex `p_k` of `P` in `C \ {z, x₀, x₁}`. -/
  pn : V
  path : IsPathFrom G P z pn
  second : P.tail.head? = some y
  outside : ∀ v ∈ P, v ∉ Y ∧ v ∉ ({x₀, x₁} : Set V)
  long : 4 ≤ pathLength P
  hubComplete : ∀ v ∈ P, VertexComplete G v Y ↔ v = z ∨ v = pn
  pnNotPairComplete : ¬ VertexComplete G pn ({x₀, x₁} : Set V)
  pnInA : pn ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V))
  interiorAllowed : ∀ v ∈ interior P,
    v ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)) ∪
      {q : V | q ∈ interior T}
  tailContains : ∀ v ∈ interior T, v ∈ P.tail

/-- Existence of `TailRimPathData` under the hypotheses of the no-wheel closing step. -/
private theorem exists_tailRimPathData [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z)
    (hw0 : w ≠ x₀) (hw1 : w ≠ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (h3 : VertexAnticomplete G y
      ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hattach : ∀ (i : ℕ) (hi : i + 2 < T.length),
      VertexAnticomplete G (T[i]'(by omega))
        ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V))) :
    Nonempty (TailRimPathData G C Y x₀ z x₁ y T) := by
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_length
  have hn : 0 < C.length := by omega
  have hCY : ∀ v ∈ C, v ∉ Y := hw.notMem
  obtain ⟨-, hc2C, -, -⟩ := hole_triple hC ⟨k + d, hpre2⟩
  have p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ hn) = x₀ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 0) (j := k + 0) (by simp) rfl).symm
  have p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z :=
    (getElem_of_prefix_rotate hn hpre1 (i := 1) (j := k + 1) (by simp) rfl).symm
  have p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 2) (j := k + 2) (by simp) rfl).symm
  have pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) = c₂ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 1) (j := k + (d + 1)) (by simp)
      (by omega)).symm
  have hmodne : ∀ i : ℕ, i ≤ 2 → i % C.length ≠ (d + 1) % C.length := by
    intro i hi
    rw [mod_eq_ite_of_le (by omega),
      mod_eq_ite_of_le (by omega)]
    split_ifs <;> omega
  have hc2A : c₂ ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
    refine ⟨hc2C, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro he
      exact cyclic_getElem_ne hC.2.1 hn k 1 (d + 1) (hmodne 1 (by omega))
        (by rw [p1, pd1, he])
    · intro he
      exact cyclic_getElem_ne hC.2.1 hn k 0 (d + 1) (hmodne 0 (by omega))
        (by rw [p0, pd1, he])
    · intro he
      exact cyclic_getElem_ne hC.2.1 hn k 2 (d + 1) (hmodne 2 (by omega))
        (by rw [p2, pd1, he])
  have hwA : w ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
    refine ⟨hwC, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hwz, hw0, hw1⟩
  have hshort_noncomplete : T.length = 4 → ∀ v ∈ interior T, v ≠ y →
      ∀ u ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)), G.Adj v u →
        ¬ VertexComplete G u Y := by
    intro hlen4 v hv hvy u hu hadj
    have hRlen : R.length = 2 := by rw [hTeq] at hlen4; simpa using hlen4
    obtain ⟨v₁, w', hR⟩ : ∃ a b, R = [a, b] := by
      match R, hRlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    subst hR
    have hTeq4 : T = [z, y, v₁, w'] := hTeq
    have hww : w' = w := by
      have := hpath.2.2
      rw [hTeq4] at this
      simpa using this
    subst hww
    have hv' : v = v₁ := by
      rw [hTeq4] at hv
      have hv : v = y ∨ v = v₁ := by simpa [interior] using hv
      rcases hv with hv | hv
      · exact absurd hv hvy
      · exact hv
    subst hv'
    exact not_vertexComplete_of_adj_third_vertex G hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ k d
        hd2 hdn
      hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh T y v w' hTeq4 hpath hwA
      havoid hint h3 u hu hadj
  obtain ⟨P, pn, hpathP, hsecond, houtside, hlong, hhub, hpnpair, hpnA, hinterior,
    htail⟩ :=
    exists_tail_path_to_rim G C Y hC hn6 hCY x₀ z x₁ c₂ k hpre1 hnb hzY
      hc2A hc2Y T R y w hTeq hpath hwA havoid hint hattach h3 hshort_noncomplete
  exact ⟨⟨P, pn, hpathP, hsecond, houtside, hlong, hhub, hpnpair, hpnA, hinterior,
    htail⟩⟩

/-- The path `data.P` from `z` to `data.pn` has even length. -/
private theorem even_pathLength_tailRimPath [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ y : V) (T : List V) (data : TailRimPathData G C Y x₀ z x₁ y T) :
    Even (pathLength data.P) := by
  classical
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  rcases Nat.even_or_odd (pathLength data.P) with heven | hodd
  · exact heven
  · exfalso
    have hYP : Y ⊆ {v : V | v ∈ data.P}ᶜ := fun v hvY hvP => (data.outside v hvP).1 hvY
    have hYanti : AnticonnectedSet G Y := hopt.1.anticonnected
    have hzY : VertexComplete G z Y :=
      (data.hubComplete z (List.mem_of_mem_head? data.path.2.1)).mpr (Or.inl rfl)
    have hpnY : VertexComplete G data.pn Y :=
      (data.hubComplete data.pn (List.mem_of_mem_getLast? data.path.2.2)).mpr (Or.inr rfl)
    have hlen : 5 ≤ data.P.length := by
      have hlong := data.long; rw [pathLength.eq_1] at hlong; omega
    have hzn : ¬ G.Adj z data.pn := fun hadj => by
      have hfirst : data.P[0]'(by omega) = z := getElem_zero_of_head? data.path.2.1 (by omega)
      have hlast : data.P[data.P.length - 1]'(by omega) = data.pn :=
        getElem_last_of_getLast? data.path.2.2 (by omega)
      exact path_ends_not_adj data.path.1 (by omega) (by simpa only [hfirst, hlast] using hadj)
    rcases complete_edge_or_short_of_odd_path G hF5 data.P z data.pn
        data.path hodd Y hYP hYanti hzY hpnY with ⟨u, hu, v, hv, huv⟩ | hthree
    · rcases (data.hubComplete u hu).mp huv.2.1 with rfl | rfl <;>
        rcases (data.hubComplete v hv).mp huv.2.2 with rfl | rfl
      · exact G.irrefl huv.1
      · exact hzn huv.1
      · exact hzn huv.1.symm
      · exact G.irrefl huv.1
    · have hlong := data.long; omega

/-- When `a :: data.P.tail ++ [b]` is an induced path, `b` has no neighbour in `interior T`. -/
private theorem anticomplete_interior_of_tailRimPath_ext {G : SimpleGraph V}
    {C : List V} {Y : Set V}
    {x₀ z x₁ y a b : V} {T : List V}
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (data : TailRimPathData G C Y x₀ z x₁ y T)
    (hpath : IsPathList G (a :: (data.P.tail ++ [b]))) :
    VertexAnticomplete G b {v : V | v ∈ interior T} := by
  have hlen : 5 ≤ data.P.length := by have hlong := data.long; rw [pathLength.eq_1] at hlong; omega
  have hpnY : VertexComplete G data.pn Y :=
    (data.hubComplete data.pn (List.mem_of_mem_getLast? data.path.2.2)).mpr (Or.inr rfl)
  exact vertexAnticomplete_interior_of_path_extension (by omega) data.path.2.2
    hpnY data.tailContains (fun v hv => (hint v hv).2) hpath

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w`
other than `z, x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. Suppose `y` is not adjacent to both `x₀` and `x₁`, and `y` has no rim neighbour
outside `{z, x₀, x₁}`. If no vertex of `T` before the last two has a rim neighbour outside `{z, x₀,
x₁}`, then `x₀` or `x₁` has no neighbour in the interior of `T`. -/
theorem end_anticomplete_tail_interior [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z)
    (hw0 : w ≠ x₀) (hw1 : w ≠ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (h2 : ¬ (G.Adj y x₀ ∧ G.Adj y x₁))
    (h3 : VertexAnticomplete G y
      ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)))
    (hattach : ∀ (i : ℕ) (hi : i + 2 < T.length),
      VertexAnticomplete G (T[i]'(by omega))
        ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V))) :
    VertexAnticomplete G x₀ {v : V | v ∈ interior T} ∨
      VertexAnticomplete G x₁ {v : V | v ∈ interior T} := by
  classical
  let pair : Set V := {x₀, x₁}
  have hwheel : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hwheel.isHoleList
  obtain ⟨hx₀C, hzC, hx₁C, -⟩ :=
    hole_triple hC ⟨k, hpre1⟩
  have hYne : Y.Nonempty := hwheel.nonempty
  have hYanti : AnticonnectedSet G Y := hwheel.anticonnected
  have hCY : ∀ v ∈ C, v ∉ Y := hwheel.notMem
  have hpairNe : pair.Nonempty := ⟨x₀, by simp [pair]⟩
  have hpairNadj : ¬ G.Adj x₀ x₁ :=
    rimNeighbours_not_adj hC hzC hnb
  have hsingle : AnticonnectedSet G ({x₀} : Set V) := by
    intro p q
    exact (Subtype.ext (p.property.trans q.property.symm) ▸ SimpleGraph.Reachable.refl p)
  have hpairAnti : AnticonnectedSet G pair := by
    have heq : pair = ({x₀} : Set V) ∪ {x₁} := by
      ext v
      simp [pair, or_comm]
    rw [heq]
    exact connectedSet_union_singleton hsingle
      ⟨x₀, rfl, by
        rw [SimpleGraph.compl_adj]
        exact ⟨hnb.1.symm, fun h => hpairNadj h.symm⟩⟩
  have hdisj : Disjoint Y pair := by
    rw [Set.disjoint_left]
    intro v hvY hvp
    simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hvp
    rcases hvp with hvp | hvp
    · exact hCY v (hvp.symm ▸ hx₀C) hvY
    · exact hCY v (hvp.symm ▸ hx₁C) hvY
  have hYpair : G.IsCompleteBetween Y pair := by
    intro a ha b hb
    simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact (h0Y a ha).symm
    · exact (h1Y a ha).symm
  have hpairY : G.IsCompleteBetween pair Y := by
    intro a ha b hb
    simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact h0Y b hb
    · exact h1Y b hb
  obtain ⟨-, -, -, hzx₀, hzx₁, -⟩ := id hnb
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hzPair : VertexComplete G z pair := by
    intro v hv
    simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hzx₀
    · exact hzx₁
  have hyNotPair : ¬ VertexComplete G y pair := by
    intro hy
    apply h2
    exact ⟨hy x₀ (by simp [pair]), hy x₁ (by simp [pair])⟩
  obtain ⟨data⟩ := exists_tailRimPathData G hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn
    hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh T R y w hTeq hpath
    hwC hwz hw0 hw1 havoid hint h3 hattach
  have hlen : 5 ≤ data.P.length := by
    have hlong := data.long
    rw [pathLength.eq_1] at hlong
    omega
  have hzmem : z ∈ data.P := List.mem_of_mem_head? data.path.2.1
  have hpairUnique : ∀ v ∈ data.P, VertexComplete G v pair ↔ v = z :=
    unique_vertexComplete_of_no_pseudowheel
      hG.2.1 hdisj hYne hpairNe hYanti hpairAnti hYpair data.path data.second
      data.outside hlen data.hubComplete hzmem hzPair hyNotPair data.pnNotPairComplete
  have heven := even_pathLength_tailRimPath G hG C Y hopt x₀ z x₁ y T data
  have hpairCase := anticomplete_or_path_of_complete_pair G hBerge pair Y
    hdisj.symm hpairAnti hYanti hpairY data.P z data.pn data.path.1
    (fun v hv hmem => hmem.elim (data.outside v hv).2 (data.outside v hv).1)
    heven data.long data.path.2.1 data.path.2.2 hpairUnique data.hubComplete
  rcases hpairCase with ⟨a, ha, hanti⟩ | ⟨a, ha, b, hb, hab, habPath⟩
  · simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Or.inl (fun v hv => hanti v (data.tailContains v hv))
    · exact Or.inr (fun v hv => hanti v (data.tailContains v hv))
  · have hanti := anticomplete_interior_of_tailRimPath_ext hint data habPath
    simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact Or.inl hanti
    · exact Or.inr hanti

/-- All hypotheses available in the no-wheel argument once `y` is known to have no rim neighbour
outside `{z, x₀, x₁}`: the optimal wheel, the two triples, the path `T` and the facts about `y`. -/
structure TwoTriplesContext (G : SimpleGraph V) (C : List V) (Y : Set V)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ) (T R : List V) (y w : V) : Prop where
  /-- `G` is in `F₈`. -/
  inF8 : InF8 G
  /-- `G` admits no balanced skew partition. -/
  not_admitsBalancedSkewPartition : ¬ AdmitsBalancedSkewPartition G
  /-- `(C, Y)` is an optimal wheel. -/
  optimalWheel : OptimalWheel G C Y
  /-- The two triples are at distance at least two. -/
  two_le_d : 2 ≤ d
  /-- The two triples are at distance at least two going the other way round. -/
  d_add_two_le_length : d + 2 ≤ C.length
  /-- `x₀, z, x₁` are consecutive on the rim. -/
  isPrefix_rotate_k : [x₀, z, x₁] <+: C.rotate k
  /-- `c₁, c₂, c₃` are consecutive on the rim. -/
  isPrefix_rotate_k_add_d : [c₁, c₂, c₃] <+: C.rotate (k + d)
  /-- `x₀` is `Y`-complete. -/
  vertexComplete_x₀ : VertexComplete G x₀ Y
  /-- `z` is `Y`-complete. -/
  vertexComplete_z : VertexComplete G z Y
  /-- `x₁` is `Y`-complete. -/
  vertexComplete_x₁ : VertexComplete G x₁ Y
  /-- `c₁` is `Y`-complete. -/
  vertexComplete_c₁ : VertexComplete G c₁ Y
  /-- `c₂` is `Y`-complete. -/
  vertexComplete_c₂ : VertexComplete G c₂ Y
  /-- `c₃` is `Y`-complete. -/
  vertexComplete_c₃ : VertexComplete G c₃ Y
  /-- `x₀` and `x₁` are the rim neighbours of `z`. -/
  isRimNeighbours_z : IsRimNeighbours G C z x₀ x₁
  /-- `c₁` and `c₃` are the rim neighbours of `c₂`. -/
  isRimNeighbours_c₂ : IsRimNeighbours G C c₂ c₁ c₃
  /-- The only `Y`-complete rim edges are the four edges of the two triples. -/
  edgeComplete_cases : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
    ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
    ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃}
  /-- The path `T` starts with `z` and then `y`. -/
  T_eq : T = z :: y :: R
  /-- `T` is a path from `z` to `w`. -/
  isPathFrom : IsPathFrom G T z w
  /-- The end `w` lies on the rim. -/
  w_mem_C : w ∈ C
  /-- The end `w` is not `z`. -/
  w_ne_z : w ≠ z
  /-- The end `w` is not `x₀`. -/
  w_ne_x₀ : w ≠ x₀
  /-- The end `w` is not `x₁`. -/
  w_ne_x₁ : w ≠ x₁
  /-- `T` avoids `x₀` and `x₁`. -/
  ne_x₀_and_ne_x₁ : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁
  /-- The interior of `T` avoids `Y` and has no `Y`-complete vertex. -/
  notMem_Y_and_not_vertexComplete : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y
  /-- `y` is not adjacent to both `x₀` and `x₁`. -/
  not_adj_y_x₀_and_adj_y_x₁ : ¬ (G.Adj y x₀ ∧ G.Adj y x₁)
  /-- `y` has no rim neighbour outside `{z, x₀, x₁}`. -/
  vertexAnticomplete_y : VertexAnticomplete G y ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V))

/-- In the context of the no-wheel argument, if `x₀` or `x₁` has no neighbour in the interior of
`T`, then either `x₀` has none, `x₀ = c₃` and `x₁` has one, or `x₁` has none, `x₁ = c₁` and `x₀` has
one. -/
theorem orientation_of_context [Finite V] (G : SimpleGraph V) (C : List V) (Y : Set V)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ) (T R : List V) (y w : V)
    (ctx : TwoTriplesContext G C Y x₀ z x₁ c₁ c₂ c₃ k d T R y w)
    (hF : VertexAnticomplete G x₀ {v : V | v ∈ interior T} ∨
      VertexAnticomplete G x₁ {v : V | v ∈ interior T}) :
    (VertexAnticomplete G x₀ {v : V | v ∈ interior T} ∧ x₀ = c₃ ∧
        ∃ v ∈ interior T, G.Adj x₁ v) ∨
      (VertexAnticomplete G x₁ {v : V | v ∈ interior T} ∧ x₁ = c₁ ∧
        ∃ v ∈ interior T, G.Adj x₀ v) := by
  classical
  obtain ⟨hG, -, hopt, hd2, hdn, hpre1, hpre2, h0Y, hzY, h1Y, -, -, -, hnb, -, hexh, hTeq, hpath,
    hwC, hwz, -, -, havoid, hint, -, h3⟩ := ctx
  exact orientation_of_anticomplete_end G hG C Y hopt.1
    x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2 h0Y hzY h1Y hnb hexh T R y w hTeq hpath
    hwC hwz havoid hint h3 hF

/-- In the context of the no-wheel argument, after the triples are oriented, there is a path `Q`
from `z` to `c₂` with interior in the interior of `T`, such that no rim vertex other than `z` and
`c₂` has a neighbour in the interior of `Q`. -/
theorem exists_clean_path_to_middle_of_context [Finite V] (G : SimpleGraph V) (C : List V) (Y :
    Set V)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ) (T R : List V) (y w : V)
    (ctx : TwoTriplesContext G C Y x₀ z x₁ c₁ c₂ c₃ k d T R y w)
    (horient :
      (VertexAnticomplete G x₀ {v : V | v ∈ interior T} ∧ x₀ = c₃ ∧
          ∃ v ∈ interior T, G.Adj x₁ v) ∨
        (VertexAnticomplete G x₁ {v : V | v ∈ interior T} ∧ x₁ = c₁ ∧
          ∃ v ∈ interior T, G.Adj x₀ v)) :
    ∃ Q : List V, IsPathFrom G Q z c₂ ∧
      (∀ v ∈ interior Q, v ∈ interior T) ∧
      (∀ c ∈ C, ∀ v ∈ interior Q, G.Adj c v → c = z ∨ c = c₂) := by
  classical
  obtain ⟨hG, -, hopt, hd2, hdn, hpre1, hpre2, h0Y, hzY, h1Y, hc1Y, hc2Y, hc3Y, hnb, hnbc, hexh,
    -, hpath, hwC, hwz, -, -, havoid, hint, -, -⟩ := ctx
  exact exists_clean_path_to_middle G hG C Y hopt
    x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2
    h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh
    T w hpath hwC hwz havoid hint
    (horient.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩))

/-- In the context of the no-wheel argument, after the triples are oriented, a path from `z` to `c₂`
with interior in the interior of `T` and no rim neighbours of its interior other than `z` and `c₂`
gives a contradiction. -/
theorem false_of_context_clean_path [Finite V] (G : SimpleGraph V) (C : List V) (Y : Set V)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ) (T R : List V) (y w : V)
    (ctx : TwoTriplesContext G C Y x₀ z x₁ c₁ c₂ c₃ k d T R y w)
    (Q : List V)
    (horient :
      (VertexAnticomplete G x₀ {v : V | v ∈ interior T} ∧ x₀ = c₃ ∧
          ∃ v ∈ interior T, G.Adj x₁ v) ∨
        (VertexAnticomplete G x₁ {v : V | v ∈ interior T} ∧ x₁ = c₁ ∧
          ∃ v ∈ interior T, G.Adj x₀ v))
    (hQ : IsPathFrom G Q z c₂)
    (hQF : ∀ v ∈ interior Q, v ∈ interior T)
    (hQiso : ∀ c ∈ C, ∀ v ∈ interior Q, G.Adj c v → c = z ∨ c = c₂) :
    False := by
  classical
  obtain ⟨hG, -, hopt, hd2, hdn, hpre1, hpre2, h0Y, hzY, h1Y, hc1Y, hc2Y, hc3Y, hnb, hnbc, hexh,
    -, -, -, -, -, -, -, hint, -, -⟩ := ctx
  exact false_of_clean_path_to_middle G hG C Y hopt.1
    x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2
    h0Y hzY h1Y hc1Y hc2Y hc3Y hexh hnb hnbc
    (horient.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1))
    Q hQ (fun v hv => (hint v (hQF v hv)).1)
    (fun v hv => (hint v (hQF v hv)).2) hQiso

end PaperLib.PerfectGraph
