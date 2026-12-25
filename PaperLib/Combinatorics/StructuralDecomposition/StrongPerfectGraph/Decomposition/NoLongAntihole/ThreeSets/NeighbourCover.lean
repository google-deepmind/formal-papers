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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.TriangleOnHole
import Mathlib.Tactic.TypeStar

/-!
# A connected set seen by two of three complete sets

Let `G` be in `F₁₁` with no balanced skew partition, and let `X₁, X₂, X₃` be nonempty anticonnected
sets that are pairwise complete. Let `F` be a connected set such that, for two of the three sets,
every vertex of the set has a neighbour in `F`. This file shows that some vertex of `F` is complete
to two of the three sets. Take a counterexample in which no set can be made smaller. Then `F` is the
vertex set of a path. Two cases are treated, according to whether `F` has vertices complete to two
different sets. In each case, this path and vertices of the three sets give a hole with a vertex
adjacent to two adjacent vertices of it, or an antipath with at least five vertices. The result on
triangles on holes forbids both.

## Main results

* `exists_vertex_complete_to_two_of_neighbours`: a vertex complete to two of the sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.7)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X : Fin 3 → Set V} {F : Set V} {i j k : Fin 3}

/-- A counterexample to the result of this file: three nonempty anticonnected sets that are pairwise
complete, and a connected set `F` that has no vertex complete to two of them, although for two of
the sets every vertex of the set has a neighbour in `F`. -/
private structure IsCounterexample (G : SimpleGraph V) (X : Fin 3 → Set V) (F : Set V) : Prop where
  nonempty : ∀ i, (X i).Nonempty
  anticonnected : ∀ i, AnticonnectedSet G (X i)
  complete : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j)
  connected : ConnectedSet G F
  neighbours : ∃ i j, i ≠ j ∧ (∀ x ∈ X i, ∃ f ∈ F, G.Adj x f) ∧ ∀ x ∈ X j, ∃ f ∈ F, G.Adj x f
  not_complete : ∀ f ∈ F, ∀ i j, i ≠ j → VertexComplete G f (X i) → ¬ VertexComplete G f (X j)

/-- A counterexample in which neither `F` nor one of the three sets can be made smaller. -/
private abbrev IsMinimalCounterexample (G : SimpleGraph V) (X : Fin 3 → Set V) (F : Set V) : Prop :=
  Minimal (fun p : (Fin 3 → Set V) × Set V => IsCounterexample G p.1 p.2) (X, F)

/-- The set `F` is disjoint from the three sets, since a vertex of `X i` is complete to the two
other sets. -/
private theorem IsCounterexample.notMem (h : IsCounterexample G X F) {f : V} (hf : f ∈ F)
    (i : Fin 3) : f ∉ X i := by
  intro hfi
  obtain ⟨j, k, hij, hik, hjk⟩ := fin3_exists_others i
  exact h.not_complete f hf j k hjk (fun _ hy => h.complete i j hij hfi hy)
    fun _ hy => h.complete i k hik hfi hy

/-- Different sets among the three are disjoint, since they are complete to each other. -/
private theorem IsCounterexample.ne (h : IsCounterexample G X F) (hij : i ≠ j) {x y : V}
    (hx : x ∈ X i) (hy : y ∈ X j) : x ≠ y :=
  (h.complete i j hij hx hy).ne

/-- Let `D` be a connected subset of `F` such that, for two of the three sets, every vertex of the
set has a neighbour in `D`. Then `D = F`, since otherwise `F` could be replaced by `D`. -/
private theorem subset_of_minimal (h : IsMinimalCounterexample G X F) {D : Set V} (hDF : D ⊆ F)
    (hD : ConnectedSet G D) (hij : i ≠ j) (hi : ∀ x ∈ X i, ∃ f ∈ D, G.Adj x f)
    (hj : ∀ x ∈ X j, ∃ f ∈ D, G.Adj x f) : F ⊆ D :=
  have hc : IsCounterexample G X F := h.prop
  (h.2 (y := (X, D)) ⟨hc.nonempty, hc.anticonnected, hc.complete, hD,
    ⟨i, j, hij, hi, hj⟩, fun f hf => hc.not_complete f (hDF hf)⟩ ⟨le_rfl, hDF⟩).2

/-- Let `a` and `b` be vertices of `F` such that, for two of the three sets, every vertex of the set
sees `a` or `b`. Then `F` is the vertex set of a path from `a` to `b`. -/
private theorem exists_isPathFrom_mem_iff (h : IsMinimalCounterexample G X F) (hij : i ≠ j)
    {a b : V} (ha : a ∈ F) (hb : b ∈ F) (hi : ∀ x ∈ X i, G.Adj x a ∨ G.Adj x b)
    (hj : ∀ x ∈ X j, G.Adj x a ∨ G.Adj x b) :
    ∃ p, IsPathFrom G p a b ∧ ∀ w, w ∈ p ↔ w ∈ F := by
  obtain ⟨p, hp, hpF⟩ := h.prop.connected.exists_isPathFrom ha hb
  obtain ⟨hap, hbp⟩ := hp.ends_mem
  have hsee : ∀ x, G.Adj x a ∨ G.Adj x b → ∃ f ∈ {w | w ∈ p}, G.Adj x f := fun x hx =>
    hx.elim (fun hx => ⟨a, hap, hx⟩) fun hx => ⟨b, hbp, hx⟩
  exact ⟨p, hp, fun w => ⟨hpF w, fun hw => subset_of_minimal h (D := {w | w ∈ p}) hpF
    hp.isPathList.connectedSet_setOf_mem hij (fun x hx => hsee x (hi x hx))
    (fun x hx => hsee x (hj x hx)) hw⟩⟩

/-- Suppose every vertex of `X i` has a neighbour in `F`, and a vertex `x` can be deleted from `X i`
so that the rest is nonempty and anticonnected. Then some vertex of `F` is complete to `X i \ {x}`
and to one of the two other sets, since otherwise `X i` could be replaced by `X i \ {x}`. -/
private theorem exists_complete_sdiff_singleton (h : IsMinimalCounterexample G X F)
    (hi : ∀ x ∈ X i, ∃ f ∈ F, G.Adj x f) {x : V} (hx : x ∈ X i) (hne : (X i \ {x}).Nonempty)
    (hanti : AnticonnectedSet G (X i \ {x})) :
    ∃ f ∈ F, VertexComplete G f (X i \ {x}) ∧ ∃ j, j ≠ i ∧ VertexComplete G f (X j) := by
  by_contra! hno
  have hc : IsCounterexample G X F := h.prop
  let X' := Function.update X i (X i \ {x})
  have hX'i : X' i = X i \ {x} := Function.update_self ..
  have hX' : ∀ j, j ≠ i → X' j = X j := fun j hj => Function.update_of_ne hj ..
  have hle : X' ≤ X := update_le_self_iff.mpr Set.sdiff_subset
  obtain ⟨j, hj, hjF⟩ : ∃ j, j ≠ i ∧ ∀ x ∈ X j, ∃ f ∈ F, G.Adj x f := by
    obtain ⟨a, b, hab, ha, hb⟩ := hc.neighbours
    by_cases hai : a = i
    · exact ⟨b, fun hbi => hab (hai.trans hbi.symm), hb⟩
    · exact ⟨a, hai, ha⟩
  have hcounter : IsCounterexample G X' F := by
    refine ⟨fun l => ?_, fun l => ?_, fun a b hab u hu w hw => hc.complete a b hab (hle a hu)
      (hle b hw), hc.connected, ⟨i, j, hj.symm, fun y hy => hi y (hle i hy),
        fun y hy => hjF y (hle j hy)⟩, fun f hf a b hab ha hb => ?_⟩
    · by_cases hl : l = i
      · rwa [hl, hX'i]
      · exact hX' l hl ▸ hc.nonempty l
    · by_cases hl : l = i
      · rwa [hl, hX'i]
      · exact hX' l hl ▸ hc.anticonnected l
    · by_cases hai : a = i
      · subst hai
        exact hno f hf (hX'i ▸ ha) b hab.symm (hX' b hab.symm ▸ hb)
      by_cases hbi : b = i
      · subst hbi
        exact hno f hf (hX'i ▸ hb) a hai (hX' a hai ▸ ha)
      exact hc.not_complete f hf a b hab (hX' a hai ▸ ha) (hX' b hbi ▸ hb)
  have hx' : x ∈ X' i := (h.2 (y := (X', F)) hcounter ⟨hle, le_rfl⟩).1 i hx
  exact (hX'i ▸ hx' : x ∈ X i \ {x}).2 rfl

/-- Let `F` be the vertex set of a path `p` from `a` to `b ≠ a`, where `b` is `X j`-complete. Then
for each `i ≠ j`, some vertex of `X i` has no neighbour in `F` other than `a`. Otherwise `F` could
be replaced by the path without `a`. -/
private theorem exists_only_neighbour (h : IsMinimalCounterexample G X F) {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hab : a ≠ b) (hpF : ∀ w, w ∈ p ↔ w ∈ F)
    (hb : VertexComplete G b (X j)) (hij : i ≠ j) :
    ∃ x ∈ X i, ∀ f ∈ F, G.Adj x f → f = a := by
  by_contra! hno
  have hmem : ∀ w, w ∈ p.tail ↔ w ∈ F ∧ w ≠ a := fun w => by
    rw [hp.mem_tail_iff, hpF]
  obtain ⟨ha, hb'⟩ := hp.ends_mem
  refine ((hmem a).mp (subset_of_minimal h (D := {w | w ∈ p.tail}) (fun w hw => ((hmem w).mp hw).1)
    (IsPathList.connectedSet_setOf_mem
      (hp.isPathList.tail (hp.two_le_length_of_ends_ne hab))) hij (fun x hx => ?_)
    (fun x hx => ⟨b, (hmem b).mpr ⟨(hpF b).mp hb', hab.symm⟩, (hb x hx).symm⟩)
    ((hpF a).mp ha))).2 rfl
  obtain ⟨f, hf, hxf, hfa⟩ := hno x hx
  exact ⟨f, (hmem f).mpr ⟨hf, hfa⟩, hxf⟩

/-- Let `F` be the vertex set of a path from `a` to `b ≠ a`, where `b` is `X j`-complete and
complete to `X i \ {x}`. Then `x` has no neighbour in `F` other than `a`. -/
private theorem eq_of_adj_of_complete_sdiff (h : IsMinimalCounterexample G X F) {p : List V}
    {a b x : V} (hp : IsPathFrom G p a b) (hab : a ≠ b) (hpF : ∀ w, w ∈ p ↔ w ∈ F)
    (hb : VertexComplete G b (X j)) (hij : i ≠ j) (hbi : VertexComplete G b (X i \ {x})) :
    ∀ f ∈ F, G.Adj x f → f = a := by
  obtain ⟨y, hy, hyF⟩ := exists_only_neighbour h hp hab hpF hb hij
  by_cases hyx : y = x
  · exact hyx ▸ hyF
  · exact (hab (hyF b ((hpF b).mp hp.ends_mem.2) (hbi y ⟨hy, hyx⟩).symm).symm).elim

/-- A hole that contains vertices of two of the three sets has length four, since every vertex of
the third set sees both. -/
private theorem IsCounterexample.length_eq_four [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (hc : IsCounterexample G X F) (hij : i ≠ j)
    {C : List V} (hC : IsHoleList G C) {x y : V} (hx : x ∈ X i) (hy : y ∈ X j) (hxC : x ∈ C)
    (hyC : y ∈ C) : C.length = 4 := by
  obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  obtain ⟨z, hz⟩ := hc.nonempty k
  exact (length_eq_four_of_adj_adj hG hbsp hC hxC hyC (hc.complete i k hik hx hz).symm
    (hc.complete j k hjk hy hz).symm (hc.complete i j hij hx hy)).1

/-- In a minimal counterexample, at most one of the three sets has a complete vertex in `F`. Suppose
`a` is `X i`-complete and `b` is `X j`-complete. Then `F` is the vertex set of a path from `a` to
`b`. Some `x ∈ X i` and `y ∈ X j` have the only neighbours `a` and `b` in `F`. So this path with `x`
and `y` is a hole. A vertex of the third set `X k` sees `x` and `y`, so the hole has length four and
`a` and `b` are adjacent. An antipath from `b` to `a` through `X k` together with `x` and `y` is an
antipath with at least five vertices, which is impossible. -/
private theorem not_exists_two_complete [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (h : IsMinimalCounterexample G X F) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {a b : V} (ha : a ∈ F) (hb : b ∈ F)
    (hai : VertexComplete G a (X i)) (hbj : VertexComplete G b (X j)) : False := by
  have hc : IsCounterexample G X F := h.prop
  have hab : a ≠ b := fun hab => hc.not_complete a ha i j hij hai (hab ▸ hbj)
  obtain ⟨p, hp, hpF⟩ := exists_isPathFrom_mem_iff h hij ha hb
    (fun x hx => Or.inl (hai x hx).symm) fun x hx => Or.inr (hbj x hx).symm
  obtain ⟨x, hx, hxa⟩ := exists_only_neighbour h hp hab hpF hbj hij
  obtain ⟨y, hy, hyb⟩ := exists_only_neighbour h hp.reverse hab.symm
    (fun w => List.mem_reverse.trans (hpF w)) hai hij.symm
  have hxy := hc.complete i j hij hx hy
  -- the path with `x` and `y` is a hole, so `a` and `b` are adjacent
  have hp2 := hp.two_le_length_of_ends_ne hab
  have hhole : IsHoleList G (y :: x :: p) :=
    hp.isHoleList_of_two_attachments (by rw [pathLength.eq_1]; omega) hxy
      ⟨fun h' => hc.notMem ((hpF x).mp h') i hx,
        fun w hw => ⟨hxa w ((hpF w).mp hw), fun h => h ▸ (hai x hx).symm⟩⟩
      ⟨fun h' => hc.notMem ((hpF y).mp h') j hy,
        fun w hw => ⟨hyb w ((hpF w).mp hw), fun h => h ▸ (hbj y hy).symm⟩⟩
  have hlen := hc.length_eq_four hG hbsp hij hhole hx hy (by simp) (by simp)
  have habG : G.Adj a b := hp.adj_ends_iff.mpr (by
    simp only [List.length_cons] at hlen
    rw [pathLength.eq_1]
    omega)
  -- an antipath through `X k` with `x` and `y` is too long
  obtain ⟨Q, hQ, hQX⟩ := (hc.anticonnected k).exists_antipath_interior_in
    (hc.not_complete b hb j k hjk hbj) (hc.not_complete a ha i k hik hai)
  have hQ3 := hQ.three_le_length_of_adj habG.symm
  have hQmem : ∀ w ∈ Q, w = b ∨ w = a ∨ w ∈ X k := fun w hw =>
    hQ.isPathFrom.mem_ends_or_mem_of_interior_subset hQX hw
  have hne : ∀ (l : Fin 3) (u : V), l ≠ k → u ∈ X l → u ∉ Q := by
    intro l u hl hu huQ
    rcases hQmem u huQ with rfl | rfl | h'
    exacts [hc.notMem hb l hu, hc.notMem ha l hu, hc.ne hl hu h' rfl]
  have hR := hQ.isPathFrom.cons_concat (s := x) (t := y)
    ⟨fun h' => hc.notMem hb i (h' ▸ hx), fun h' => hab.symm (hxa b hb h')⟩
    ⟨fun h' => hc.notMem ha j (h' ▸ hy), fun h' => hab (hyb a ha h')⟩ (fun h' => h'.2 hxy)
    hxy.ne
    (fun w hw hwb h' => (hQmem w hw).elim hwb fun hw => h'.2 (hw.elim (fun hw =>
      hw ▸ (hai x hx).symm) fun hw => hc.complete i k hik hx hw))
    (fun w hw hwa h' => h'.2 ((hQmem w hw).elim (fun hw => hw ▸ (hbj y hy).symm) fun hw =>
      hc.complete j k hjk hy (hw.resolve_left hwa)))
  have := length_le_four_of_isAntipathList hG hbsp hR.isPathList
  simp only [List.length_cons, List.length_append, List.length_nil] at this
  omega

/-- Let `f ∈ F` miss `x ∈ X i` and see all other vertices of `X i`, and suppose that `f` is not
`X j`-complete. Then `x` is not adjacent to any other vertex `x'` of `X i`. Suppose not. An antipath
from `x` to `x'` through `X i` extends by `f` and by a nonneighbour of `f` in `X j`. So it is an
antipath with at least five vertices, which is impossible. -/
private theorem not_adj_of_complete_sdiff [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (hc : IsCounterexample G X F) (hij : i ≠ j)
    {f x x' : V} (hf : f ∈ F) (hx : x ∈ X i) (hx' : x' ∈ X i) (hxx' : x ≠ x') (hxf : ¬ G.Adj f x)
    (hfi : VertexComplete G f (X i \ {x})) (hfj : ¬ VertexComplete G f (X j)) :
    ¬ G.Adj x x' := by
  obtain ⟨Q, hQ, hQX⟩ := (hc.anticonnected i).exists_isAntipathFrom hx hx'
  obtain ⟨u, hu, hfu⟩ := not_vertexComplete_iff.mp hfj
  have hfQ : f ∉ Q := fun h' => hc.notMem hf i (hQX f h')
  have hR := hQ.isPathFrom.cons (s := f) ⟨fun h' => hc.notMem hf i (h' ▸ hx), hxf⟩ hfQ
    fun w hw hwx h' => h'.2 (hfi w ⟨hQX w hw, hwx⟩)
  have hR' := hR.cons (s := u) ⟨fun h' => hc.notMem hf j (h' ▸ hu), fun h' =>
      hfu h'.symm⟩
    (by
      rintro (_ | ⟨_, h'⟩)
      exacts [hc.notMem hf j hu, hc.ne hij (hQX u h') hu rfl])
    fun w hw hwf h' => h'.2 (hc.complete j i hij.symm hu
      (hQX w ((List.mem_cons.mp hw).resolve_left hwf)))
  have := length_le_four_of_isAntipathList hG hbsp hR'.isPathList
  have hQ2 := hQ.isPathFrom.two_le_length_of_ends_ne hxx'
  simp only [List.length_cons] at this
  exact (hQ.isPathFrom.adj_ends_iff.mpr (by rw [pathLength.eq_1]; omega)).2

/-- Let `F` be the vertex set of a path from `f'` to `f ≠ f'`, let `x` and `x'` be nonadjacent
vertices of `X i`, and let `y ∈ X j`. Then it cannot happen that `f'` is the only neighbour of `x`
in `F`, that `f` is the only neighbour of `x'` in `F`, and that `y` has no neighbour in `F`.
Otherwise `y`, `x`, the path and `x'` form a hole of length at least five with a vertex of `X i` and
a vertex of `X j`. -/
private theorem false_of_second_hole [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (hc : IsCounterexample G X F) (hij : i ≠ j)
    {p : List V} {f f' x x' y : V} (hp : IsPathFrom G p f' f) (hff' : f' ≠ f)
    (hpF : ∀ w, w ∈ p ↔ w ∈ F) (hx : x ∈ X i) (hx' : x' ∈ X i) (hy : y ∈ X j) (hnxx' : ¬ G.Adj x x')
    (hxF : ∀ g ∈ F, (G.Adj x g ↔ g = f')) (hxF' : ∀ g ∈ F, (G.Adj x' g ↔ g = f))
    (hyF : ∀ g ∈ F, ¬ G.Adj y g) : False := by
  have hends := hp.ends_mem
  have hf' := (hpF f').mp hends.1
  have hxx' : x ≠ x' := fun h => hff' ((hxF' f' hf').mp (h ▸ (hxF f' hf').mpr rfl))
  have hp2 := hp.two_le_length_of_ends_ne hff'
  have hoff : ∀ {l v}, v ∈ X l → v ∉ p := fun hv h => hc.notMem ((hpF _).mp h) _ hv
  have hxy := hc.complete i j hij hx hy
  have hq := hp.concat ((hxF' f ((hpF f).mp hends.2)).mpr rfl) (hoff hx')
    fun w hw hwf h' => hwf ((hxF' w ((hpF w).mp hw)).mp h')
  have hhole : IsHoleList G (y :: x :: (p ++ [x'])) := by
    refine hq.isHoleList_of_two_attachments ?_ hxy ⟨by simp [hoff hx, hxx'], fun w hw => ?_⟩
      ⟨by simp [hoff hy, hc.ne hij.symm hy hx'], fun w hw => ?_⟩
    · rw [pathLength.eq_1, List.length_append, List.length_singleton]
      omega
    · rcases List.mem_append.mp hw with hw | hw
      · exact hxF w ((hpF w).mp hw)
      · rw [List.mem_singleton.mp hw]
        exact iff_of_false hnxx' fun h' => hoff hx' (h' ▸ hends.1)
    · rcases List.mem_append.mp hw with hw | hw
      · exact iff_of_false (hyF w ((hpF w).mp hw)) fun h' => hoff hx' (h' ▸ hw)
      · rw [List.mem_singleton.mp hw]
        exact iff_of_true (hc.complete i j hij hx' hy).symm rfl
  have := hc.length_eq_four hG hbsp hij hhole hx hy (by simp) (by simp)
  simp only [List.length_cons, List.length_append, List.length_nil] at this
  omega

/-- In a minimal counterexample, let `X i` and `X j` have no complete vertex in `F`. Then some
vertex of `X i` has no neighbour in `F`. Suppose not. Since no vertex of `F` is `X i`-complete, the
set `X i` has two vertices `x` and `x'` whose deletion leaves it anticonnected. So some vertices `f`
and `f'` of `F` are complete to `X k` and to `X i \ {x}` and `X i \ {x'}`. Then `F` is the vertex
set of a path from `f` to `f'`. The only neighbours of `x` and `x'` in `F` are `f'` and `f`, and
some `y ∈ X j` has no neighbour in `F` other than `f`. The vertices `x` and `x'` are nonadjacent. If
`y` sees `f`, then `y`, `x` and the path form a hole, and `x'` sees exactly two of its vertices, `y`
and `f`, which are adjacent. If `y` misses `f`, then `y`, `x`, the path and `x'` form a hole of
length at least five, although a hole with vertices of two of the sets has length four. -/
private theorem not_forall_exists_adj [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (h : IsMinimalCounterexample G X F) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : ∀ f ∈ F, ¬ VertexComplete G f (X i))
    (hj : ∀ f ∈ F, ¬ VertexComplete G f (X j)) : ¬ ∀ x ∈ X i, ∃ f ∈ F, G.Adj x f := by
  intro hiF
  have hc : IsCounterexample G X F := h.prop
  obtain ⟨x, hx, x', hx', hxx', hXx, hXx'⟩ := (hc.anticonnected i).exists_two_nonanticut
    fun hsub => by
      obtain ⟨x, hx⟩ := hc.nonempty i
      obtain ⟨f, hf, hxf⟩ := hiF x hx
      exact hi f hf fun y hy => hsub hx hy ▸ hxf.symm
  -- the vertices `f` and `f'`
  have hcompl : ∀ x ∈ X i, (X i \ {x}).Nonempty → AnticonnectedSet G (X i \ {x}) →
      ∃ f ∈ F, VertexComplete G f (X i \ {x}) ∧ VertexComplete G f (X k) := by
    intro x hx hne hanti
    obtain ⟨f, hf, hfi, l, hl, hfl⟩ := exists_complete_sdiff_singleton h hiF hx hne hanti
    have hlj : l ≠ j := fun hlj => hj f hf (hlj ▸ hfl)
    obtain rfl : l = k := by omega
    exact ⟨f, hf, hfi, hfl⟩
  obtain ⟨f, hf, hfi, hfk⟩ := hcompl x hx ⟨x', hx', hxx'.symm⟩ hXx
  obtain ⟨f', hf', hfi', hfk'⟩ := hcompl x' hx' ⟨x, hx, hxx'⟩ hXx'
  have hxf' : G.Adj x f' := (hfi' x ⟨hx, hxx'⟩).symm
  have hxf : ¬ G.Adj f x := by
    refine fun hxf => hi f hf fun y hy => ?_
    by_cases hyx : y = x
    exacts [hyx ▸ hxf, hfi y ⟨hy, hyx⟩]
  have hff' : f ≠ f' := fun he => hxf (he ▸ hxf'.symm)
  -- the set `F` is the vertex set of a path from `f` to `f'`
  obtain ⟨p, hp, hpF⟩ := exists_isPathFrom_mem_iff h hik hf hf' (fun y hy => by
    by_cases hyx : y = x
    exacts [Or.inr (hyx ▸ hxf'), Or.inl (hfi y ⟨hy, hyx⟩).symm]) fun y hy => Or.inl (hfk y hy).symm
  have hp' := hp.reverse
  have hpF' : ∀ w, w ∈ p.reverse ↔ w ∈ F := fun w => List.mem_reverse.trans (hpF w)
  -- the neighbours of `x`, `x'` and `y` in `F`
  have hxF := eq_of_adj_of_complete_sdiff h hp' hff'.symm hpF' hfk hik hfi
  have hxF' := eq_of_adj_of_complete_sdiff h hp hff' hpF hfk' hik hfi'
  obtain ⟨y, hy, hyF⟩ := exists_only_neighbour h hp hff' hpF hfk' hjk
  have hnxx' := not_adj_of_complete_sdiff hG hbsp hc hij hf hx hx' hxx' hxf hfi (hj f hf)
  have hp2 := hp.two_le_length_of_ends_ne hff'
  have hxp : x ∉ p.reverse := fun h' => hc.notMem ((hpF' x).mp h') i hx
  have hyp : y ∉ p.reverse := fun h' => hc.notMem ((hpF' y).mp h') j hy
  have hxy := hc.complete i j hij hx hy
  by_cases hyf : G.Adj y f
  · -- the vertices `y`, `x` and the path form a hole
    have hhole : IsHoleList G (y :: x :: p.reverse) :=
      hp'.isHoleList_of_two_attachments (by rw [pathLength.eq_1, List.length_reverse]; omega) hxy
        ⟨hxp, fun w hw => ⟨hxF w ((hpF' w).mp hw), fun h => h ▸ hxf'⟩⟩
        ⟨hyp, fun w hw => ⟨hyF w ((hpF' w).mp hw), fun h => h ▸ hyf⟩⟩
    obtain ⟨-, c, hc, hcy, hcf, hx'c⟩ := length_eq_four_of_adj_adj hG hbsp hhole (z := x') (a := y)
      (b := f) (by simp) (by simp [hp.ends_mem.1]) (hc.complete i j hij hx' hy)
      (hfi x' ⟨hx', hxx'.symm⟩).symm hyf
    rcases List.mem_cons.mp ((List.mem_cons.mp hc).resolve_left hcy) with rfl | hc
    · exact hnxx' hx'c.symm
    · exact hcf (hxF' c ((hpF' c).mp hc) hx'c)
  · exact false_of_second_hole hG hbsp hc hij hp' hff'.symm hpF' hx hx' hy hnxx'
      (fun g hg => ⟨hxF g hg, fun h => h ▸ hxf'⟩)
      (fun g hg => ⟨hxF' g hg, fun h => h ▸ (hfi x' ⟨hx', hxx'.symm⟩).symm⟩)
      fun g hg h' => hyf (hyF g hg h' ▸ h')

/-- Let `G` be in `F₁₁` with no balanced skew partition, and let `X 0, X 1, X 2` be nonempty,
anticonnected and pairwise complete. Let `F` be a connected set such that, for two of the three
sets, every vertex of the set has a neighbour in `F`. Then some vertex of `F` is complete to two of
the three sets. This is statement 24.7 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_vertex_complete_to_two_of_neighbours [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {X : Fin 3 → Set V} (hXne : ∀ i, (X i).Nonempty)
    (hXa : ∀ i, AnticonnectedSet G (X i)) (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j))
    {F : Set V} (hF : ConnectedSet G F)
    (hXF : ∃ i j, i ≠ j ∧ (∀ x ∈ X i, ∃ f ∈ F, G.Adj x f) ∧ ∀ x ∈ X j, ∃ f ∈ F, G.Adj x f) :
    ∃ f ∈ F, ∃ i j, i ≠ j ∧ VertexComplete G f (X i) ∧ VertexComplete G f (X j) := by
  by_contra! hno
  -- take a minimal counterexample
  obtain ⟨⟨X, F⟩, -, h⟩ := exists_minimal_le_of_wellFoundedLT
    (fun p : (Fin 3 → Set V) × Set V => IsCounterexample G p.1 p.2) (X, F)
    ⟨hXne, hXa, hXc, hF, hXF, hno⟩
  have htwo : ∀ i j, i ≠ j → (∃ f ∈ F, VertexComplete G f (X i)) →
      ∀ f ∈ F, ¬ VertexComplete G f (X j) := by
    rintro i j hij ⟨a, ha, hai⟩ b hb hbj
    obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
    exact not_exists_two_complete hG hbsp h hij hik hjk ha hb hai hbj
  -- one of the sets has no complete vertex in `F`, although its vertices have neighbours in `F`
  obtain ⟨i, hi, hiF⟩ : ∃ i, (∀ f ∈ F, ¬ VertexComplete G f (X i)) ∧
      ∀ x ∈ X i, ∃ f ∈ F, G.Adj x f := by
    obtain ⟨a, b, hab, ha, hb⟩ := h.prop.neighbours
    by_cases ha' : ∃ f ∈ F, VertexComplete G f (X a)
    · exact ⟨b, htwo a b hab ha', hb⟩
    · push Not at ha'
      exact ⟨a, ha', ha⟩
  obtain ⟨j, k, hij, hik, hjk⟩ := fin3_exists_others i
  by_cases hj : ∃ f ∈ F, VertexComplete G f (X j)
  · exact not_forall_exists_adj hG hbsp h hik hij hjk.symm hi (htwo j k hjk hj) hiF
  · push Not at hj
    exact not_forall_exists_adj hG hbsp h hij hik hjk hi hj hiF

end PaperLib.PerfectGraph
