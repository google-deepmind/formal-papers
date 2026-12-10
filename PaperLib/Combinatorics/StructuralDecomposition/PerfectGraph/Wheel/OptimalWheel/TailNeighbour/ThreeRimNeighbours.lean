/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.OppositeNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex with three rim neighbours

Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. A vertex off the wheel,
not `Y`-complete, cannot be adjacent to an edge `ab` of the rim with opposite wheel parity and also
to a rim vertex `z` whose rim neighbours are `x₀, x₁`, when `a, b` lie outside `{x₀, z, x₁}`. Each
of the three outcomes of the result on a vertex with neighbours of opposite parity is impossible
here.

## Main results

* `false_of_adj_opposite_pair_and_tail_start`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- On a three-vertex path, any third distinct vertex is adjacent to one of the other two. -/
private theorem third_vertex_adjacent_in_three_path
    {V : Type*} {G : SimpleGraph V} {p₁ p₂ p₃ a b c : V}
    (hP : IsPathList G [p₁, p₂, p₃])
    (ha : a ∈ [p₁, p₂, p₃]) (hb : b ∈ [p₁, p₂, p₃]) (hc : c ∈ [p₁, p₂, p₃])
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.Adj c a ∨ G.Adj c b := by
  have h12 : G.Adj p₁ p₂ := by
    simpa using path_adj_succ hP (i := 0) (by simp)
  have h23 : G.Adj p₂ p₃ := by
    simpa using path_adj_succ hP (i := 1) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp_all [SimpleGraph.adj_comm]

/-- A vertex `q` off `C ∪ Y` that is not `Y`-complete, sees a `(Y ∪ {q})`-complete consecutive
triple on `C`, and also sees three rim vertices `a, b, z` with `z` nonadjacent to `a` and `b`,
must be a kite for `(C, Y)`. -/
private theorem isKite_of_triple_and_isolated_nbr {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : List V} {Y : Set V} {q z a b p₁ p₂ p₃ : V}
    (hw : IsWheel G C Y) (hqC : q ∉ C) (hqY : q ∉ Y) (hqnc : ¬ VertexComplete G q Y)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (haC : a ∈ C) (hbC : b ∈ C) (hzC : z ∈ C)
    (hqa : G.Adj q a) (hqb : G.Adj q b) (hqz : G.Adj q z)
    (hza : ¬ G.Adj z a) (hzb : ¬ G.Adj z b) (hP : IsPathList G [p₁, p₂, p₃])
    (hblock : ∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k)
    (hp₁ : VertexComplete G p₁ (Y ∪ {q})) (hp₂ : VertexComplete G p₂ (Y ∪ {q}))
    (hp₃ : VertexComplete G p₃ (Y ∪ {q})) : IsKite G C Y q := by
  classical
  obtain ⟨hp₁C, hp₂C, hp₃C⟩ : p₁ ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C := by
    obtain ⟨k, hk | hk⟩ := hblock <;>
      exact ⟨List.mem_rotate.mp (hk.subset (by simp)),
        List.mem_rotate.mp (hk.subset (by simp)), List.mem_rotate.mp (hk.subset (by simp))⟩
  have hp₁q : G.Adj q p₁ := (hp₁ q (Or.inr rfl)).symm
  have hp₂q : G.Adj q p₂ := (hp₂ q (Or.inr rfl)).symm
  have hp₃q : G.Adj q p₃ := (hp₃ q (Or.inr rfl)).symm
  have hextra : ∃ r : V, r ∈ C ∧ G.Adj q r ∧ r ∉ ({p₁, p₂, p₃} : Set V) := by
    by_cases haP : a ∈ ({p₁, p₂, p₃} : Set V)
    · by_cases hbP : b ∈ ({p₁, p₂, p₃} : Set V)
      · by_cases hzP : z ∈ ({p₁, p₂, p₃} : Set V)
        · rcases third_vertex_adjacent_in_three_path hP (by simpa using haP) (by simpa using hbP)
              (by simpa using hzP) hab haz hbz with hadj | hadj
          · exact (hza hadj).elim
          · exact (hzb hadj).elim
        · exact ⟨z, hzC, hqz, hzP⟩
      · exact ⟨b, hbC, hqb, hbP⟩
    · exact ⟨a, haC, hqa, haP⟩
  obtain ⟨r, hrC, hqr, hrout⟩ := hextra
  have hdistinct : (p₁ ≠ p₂ ∧ p₁ ≠ p₃) ∧ p₂ ≠ p₃ := by simpa using hP.2.1
  have hr₁ : r ≠ p₁ := fun h => hrout (by simp [h])
  have hr₂ : r ≠ p₂ := fun h => hrout (by simp [h])
  have hr₃ : r ≠ p₃ := fun h => hrout (by simp [h])
  have hfour : ({p₁, p₂, p₃, r} : Set V).ncard = 4 := by
    simp [hdistinct.1.1, hdistinct.1.2, hdistinct.2, Ne.symm hr₁, Ne.symm hr₂, Ne.symm hr₃]
  have hsub : ({p₁, p₂, p₃, r} : Set V) ⊆ {c : V | c ∈ C ∧ G.Adj q c} := fun v hv => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨hp₁C, hp₁q⟩
    · exact ⟨hp₂C, hp₂q⟩
    · exact ⟨hp₃C, hp₃q⟩
    · exact ⟨hrC, hqr⟩
  have hdeg : 4 ≤ {c : V | c ∈ C ∧ G.Adj q c}.ncard := by
    rw [← hfour]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨hw, hqY, hqC, hqnc, hdeg, ?_⟩
  rcases hblock with ⟨k, hk | hk⟩
  · exact ⟨p₁, p₂, p₃, ⟨k, hk⟩, hp₁q, hp₂q, hp₃q,
      fun v hv => hp₁ v (Or.inl hv), fun v hv => hp₂ v (Or.inl hv), fun v hv => hp₃ v (Or.inl hv)⟩
  · exact ⟨p₃, p₂, p₁, ⟨k, hk⟩, hp₃q, hp₂q, hp₁q,
      fun v hv => hp₃ v (Or.inl hv), fun v hv => hp₂ v (Or.inl hv), fun v hv => hp₁ v (Or.inl hv)⟩

/-- Let `G` be in `F₆` and let `(C, Y)` be an optimal wheel with no kite. Let `z` be a rim vertex
with rim neighbours `x₀` and `x₁`, and let `a, b` be adjacent `Y`-complete rim vertices outside
`{x₀, z, x₁}` with opposite wheel parity. Then no vertex `q` off `C` and `Y`, not `Y`-complete, is
adjacent to all of `a`, `b` and `z`. -/
theorem false_of_adj_opposite_pair_and_tail_start
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y : Set V} {q z a b x₀ x₁ : V}
    (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    (hqC : q ∉ C)
    (hqY : q ∉ Y)
    (hqnc : ¬ VertexComplete G q Y)
    (hab : a ≠ b)
    (haC : a ∈ C)
    (hbC : b ∈ C)
    (habAdj : G.Adj a b)
    (haY : VertexComplete G a Y)
    (hbY : VertexComplete G b Y)
    (hopp : OppositeWheelParity G C Y a b)
    (hzC : z ∈ C)
    (hqa : G.Adj q a)
    (hqb : G.Adj q b)
    (hqz : G.Adj q z)
    (haOutside : a ∉ ({x₀, z, x₁} : Set V))
    (hbOutside : b ∉ ({x₀, z, x₁} : Set V))
    (hnb : IsRimNeighbours G C z x₀ x₁) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hopt.1
  have haz : a ≠ z := fun h => haOutside (by simp [h])
  have hbz : b ≠ z := fun h => hbOutside (by simp [h])
  obtain ⟨-, -, -, -, -, hnbOnly⟩ := hnb
  have hza : ¬ G.Adj z a := fun h =>
    (hnbOnly a haC h).elim (fun ha0 => haOutside (by simp [ha0]))
      (fun ha1 => haOutside (by simp [ha1]))
  have hzb : ¬ G.Adj z b := fun h =>
    (hnbOnly b hbC h).elim (fun hb0 => hbOutside (by simp [hb0]))
      (fun hb1 => hbOutside (by simp [hb1]))
  have htri := rim_neighbours_of_opposite_parity G hG C Y hw q hqC hqY hqnc a b hqa hqb hopp
  rcases htri.2 with ⟨a₁, a₂, ha₁a₂, hneighbors, -, -, -⟩ |
      ⟨p₁, p₂, p₃, hP, hblock, hp₁, hp₂, hp₃, -⟩ | hlarger
  · have hsub : ({a, b, z} : Set V) ⊆ ({a₁, a₂} : Set V) := by
      rw [← hneighbors]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨haC, hqa⟩
      · exact ⟨hbC, hqb⟩
      · exact ⟨hzC, hqz⟩
    have hcard3 : ({a, b, z} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, haz]), Set.ncard_pair hbz]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcard3, Set.ncard_pair ha₁a₂] at hle
    omega
  · exact hnokite ⟨q, isKite_of_triple_and_isolated_nbr hw hqC hqY hqnc hab haz hbz haC hbC hzC
      hqa hqb hqz hza hzb hP hblock hp₁ hp₂ hp₃⟩
  · exact hopt.2 ⟨C, Y ∪ {q}, hlarger, ssubset_union_singleton hqY⟩

end PaperLib.PerfectGraph
