/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The antipath blocks and the first missed vertex

This file fixes the antipath `x₁-⋯-x_s-y₁-⋯-y_t` together with the first vertex `y_{t₀}` of `Y` that
is not adjacent to `p₁`. It defines the set `W = (X \ {x₁}) ∪ {y₁, …, y_{t₀-1}}` and proves its
basic properties. Optimality gives an odd number of `W`-complete edges on the path.

## Main definitions

* `FirstMissBlocks`: the antipath blocks with the first missed vertex
* `listCompleteEdges`: the complete edges of a list
* `FirstMissBlocks.missSet`: the set `W`
* `FirstMissBlocks.antiPrefix`: the antipath up to the first missed vertex

## Main results

* `FirstMissBlocks.odd_listCompleteEdges_missSet`: an odd number of `W`-complete edges
* `FirstMissBlocks.isAntipathFrom_antiPrefix_append`: the antipath to `p₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- For a counterexample `c`, an antipath `qX ++ qY` from `x₁` to `y_t` whose two parts have more
than one vertex and list exactly `X` and `Y`, together with the index `t₀` of the first vertex of
`qY` not adjacent to `p₁`. Indices start at zero. -/
@[ext] structure FirstMissBlocks (c : EvenEdgeCounterexample G z) where
  /-- The `X`-block of the antipath `qX ++ qY`, listing the vertices of `c.X`. -/
  qX : List V
  /-- The `Y`-block of the antipath `qX ++ qY`, listing the vertices of `c.Y`. -/
  qY : List V
  /-- The first vertex of `qX` and starting end of the antipath `qX ++ qY`. -/
  x₁ : V
  /-- The last vertex of `qY` and ending vertex of the antipath `qX ++ qY`. -/
  yₜ : V
  /-- The block `qX` has more than one vertex. -/
  one_lt_length_qX : 1 < qX.length
  /-- The block `qY` has more than one vertex. -/
  one_lt_length_qY : 1 < qY.length
  /-- The block `qX` starts at `x₁`. -/
  head?_qX_eq : qX.head? = some x₁
  /-- The block `qY` ends at `yₜ`. -/
  getLast?_qY_eq : qY.getLast? = some yₜ
  /-- The list `qX ++ qY` is an antipath from `x₁` to `yₜ`. -/
  isAntipathFrom : IsAntipathFrom G (qX ++ qY) x₁ yₜ
  /-- The block `qX` lists exactly the vertices of `c.X`. -/
  mem_qX_iff : ∀ x : V, x ∈ qX ↔ x ∈ c.X
  /-- The block `qY` lists exactly the vertices of `c.Y`. -/
  mem_qY_iff : ∀ y : V, y ∈ qY ↔ y ∈ c.Y
  /-- The zero-based index in `qY` of the first vertex of `Y` nonadjacent to `p₁`. -/
  t₀ : ℕ
  /-- The index `t₀` is a valid index of `qY`. -/
  t₀_lt_length : t₀ < qY.length
  /-- The vertex of `qY` at index `t₀` is not adjacent to `p₁`. -/
  not_adj_getElem_t₀ : ¬ G.Adj c.core.p₁ (qY[t₀]'t₀_lt_length)
  /-- Every vertex of `qY` before index `t₀` is adjacent to `p₁`. -/
  adj_getElem_of_lt : ∀ j (hj : j < t₀),
    G.Adj c.core.p₁ (qY[j]'(lt_trans hj t₀_lt_length))

/-- The set `W = (X \ {x₁}) ∪ {y₁, …, y_{t₀-1}}`. -/
@[expose] def FirstMissBlocks.missSet (s : FirstMissBlocks c) : Set V :=
  (c.X \ {s.x₁}) ∪ {y : V | y ∈ s.qY.take s.t₀}

/-- The `A`-complete edges of a list, each counted once as an unordered pair. -/
@[expose] def listCompleteEdges (G : SimpleGraph V) (A : Set V) (p : List V) : Set (Sym2 V) :=
  {e | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G A u v}

/-- The vertex `x₁` lies in `X`. -/
theorem FirstMissBlocks.x₁_mem (s : FirstMissBlocks c) : s.x₁ ∈ c.X :=
  (s.mem_qX_iff _).mp (List.mem_of_mem_head? s.head?_qX_eq)

/-- The vertex `x₁` is not on the path. -/
theorem FirstMissBlocks.x₁_notMem_path (s : FirstMissBlocks c)
    : s.x₁ ∉ c.core.p := by
  exact fun h => c.core.notMem_X _ h (FirstMissBlocks.x₁_mem s)

/-- The sets `X` and `Y` are disjoint. -/
theorem FirstMissBlocks.disjoint_X_Y (s : FirstMissBlocks c) : Disjoint c.X c.Y := by
  have hd := (List.nodup_append.mp s.isAntipathFrom.nodup).2.2
  refine Set.disjoint_left.mpr ?_
  intro v hvX hvY
  exact hd v ((s.mem_qX_iff v).mpr hvX) v ((s.mem_qY_iff v).mpr hvY) rfl

/-- The vertex `x₁` is not in `W`. -/
theorem FirstMissBlocks.x₁_notMem_missSet (s : FirstMissBlocks c) : s.x₁ ∉
    FirstMissBlocks.missSet s := by
  classical
  rintro (hx | hy)
  · exact hx.2 rfl
  · exact Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) (FirstMissBlocks.x₁_mem s)
      ((s.mem_qY_iff _).mp (List.take_subset _ _ hy))

private theorem wSet_subset (s : FirstMissBlocks c) : FirstMissBlocks.missSet s ⊆ c.X ∪ c.Y := by
  rintro v (hv | hv)
  · exact Or.inl hv.1
  · exact Or.inr ((s.mem_qY_iff v).mp (List.take_subset _ _ hv))

/-- No vertex of the path lies in `W`. -/
theorem FirstMissBlocks.notMem_missSet_of_mem_path (s : FirstMissBlocks c) : ∀ v ∈
    c.core.p, v ∉ FirstMissBlocks.missSet s := by
  classical
  intro v hv hw
  rcases wSet_subset s hw with hx | hy
  · exact c.core.notMem_X v hv hx
  · exact c.core.notMem_Y v hv hy

/-- The vertex `p₁` is complete to `W`. -/
theorem FirstMissBlocks.vertexComplete_p₁_missSet (s : FirstMissBlocks c) : VertexComplete G
    c.core.p₁ (FirstMissBlocks.missSet s) := by
  rintro v (hv | hv)
  · exact c.core.vertexComplete_p₁ v hv.1
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hjt : j < s.t₀ := lt_of_lt_of_le hj (List.length_take_le _ _)
    simpa using s.adj_getElem_of_lt j hjt

/-- The vertex `z` is complete to `W`. -/
theorem FirstMissBlocks.vertexComplete_z_missSet (s : FirstMissBlocks c) :
    VertexComplete G z (FirstMissBlocks.missSet s) := by
  exact fun v hv => c.vertexComplete_z v (wSet_subset s hv)

/-- A vertex complete to `W` and adjacent to `x₁` is complete to `X`. -/
theorem FirstMissBlocks.vertexComplete_X_of_missSet (s : FirstMissBlocks c) {v : V}
    (hv : VertexComplete G v (FirstMissBlocks.missSet s)) (hx : G.Adj s.x₁ v) :
    VertexComplete G v c.X := by
  classical
  intro x hxX
  by_cases he : x = s.x₁
  · simpa [he] using hx.symm
  · exact hv x (Or.inl ⟨hxX, he⟩)

/-- The set `W` is the set of vertices of `qX.tail ++ qY.take t₀`. -/
theorem FirstMissBlocks.missSet_eq_list (s : FirstMissBlocks c) :
    FirstMissBlocks.missSet s = {v | v ∈ s.qX.tail ++ s.qY.take s.t₀} := by
  have hxshape : s.qX = s.x₁ :: s.qX.tail := by
    cases he : s.qX with
    | nil => have hh := s.one_lt_length_qX; simp [he] at hh
    | cons a L =>
      have ha : a = s.x₁ := by simpa [he] using s.head?_qX_eq
      simp [ha]
  have hnd : s.qX.Nodup := (List.nodup_append.mp s.isAntipathFrom.nodup).1
  have hxnt : s.x₁ ∉ s.qX.tail := by
    rw [hxshape] at hnd
    exact (List.nodup_cons.mp hnd).1
  ext v
  simp only [FirstMissBlocks.missSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, List.mem_append]
  apply or_congr _ Iff.rfl
  rw [← s.mem_qX_iff v]
  conv_lhs => rw [hxshape, List.mem_cons]
  constructor
  · rintro ⟨he | hv, hn⟩
    · exact (hn he).elim
    · exact hv
  · intro hv
    exact ⟨Or.inr hv, fun he => hxnt (he ▸ hv)⟩

/-- The set `W` is anticonnected. -/
theorem FirstMissBlocks.anticonnectedSet_missSet (s : FirstMissBlocks c) :
    AnticonnectedSet G (FirstMissBlocks.missSet s) := by
  classical
  have hdrop : IsPathList Gᶜ ((s.qX ++ s.qY).drop 1) :=
    isPathList_drop s.isAntipathFrom.isAntipathList.isPathList
      (by simp only [List.length_append]; have := s.one_lt_length_qX; omega)
  have heq : ((s.qX ++ s.qY).drop 1).take (s.qX.length - 1 + s.t₀) =
      s.qX.tail ++ s.qY.take s.t₀ := by
    rw [List.drop_append_of_le_length (by have := s.one_lt_length_qX; omega), List.drop_one]
    rw [List.take_append]
    simp only [List.length_tail]
    rw [List.take_of_length_le (by simp)]
    congr 2
    omega
  rw [FirstMissBlocks.missSet_eq_list, ← heq]
  exact connectedSet_setOf_mem_of_isPathList
    (isPathList_take hdrop (by have := s.one_lt_length_qX; omega))

private theorem wSet_union_Y (s : FirstMissBlocks c) :
    FirstMissBlocks.missSet s ∪ c.Y = {v | v ∈ (s.qX ++ s.qY).tail} := by
  rw [FirstMissBlocks.missSet_eq_list, List.tail_append_of_ne_nil (by
    intro he; have := s.one_lt_length_qX; simp [he] at this)]
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ((hx | hy) | hy)
    · exact Or.inl hx
    · exact Or.inr (List.take_subset _ _ hy)
    · exact Or.inr ((s.mem_qY_iff v).mpr hy)
  · rintro (hx | hy)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr ((s.mem_qY_iff v).mp hy)

private theorem wSet_union_Y_anticonnected (s : FirstMissBlocks c) :
    AnticonnectedSet G (FirstMissBlocks.missSet s ∪ c.Y) := by
  rw [wSet_union_Y, ← List.drop_one]
  exact connectedSet_setOf_mem_of_isPathList
    (isPathList_drop s.isAntipathFrom.isAntipathList.isPathList
      (by simp only [List.length_append]; have := s.one_lt_length_qX; omega))

/-- If `c` is optimal, the path has an odd number of `W`-complete edges. Otherwise the path with `W`
and `Y` would be a smaller counterexample. -/
theorem FirstMissBlocks.odd_listCompleteEdges_missSet [Finite V] (s : FirstMissBlocks c) (hopt :
    IsOptimalCounterexample c) :
    Odd (listCompleteEdges G (FirstMissBlocks.missSet s) c.core.p).ncard := by
  classical
  by_contra hodd
  have heven := Nat.not_odd_iff_even.mp hodd
  let d : EvenEdgeCounterexample G z :=
    { X := FirstMissBlocks.missSet s
      Y := c.Y
      core :=
        { p := c.core.p
          p₁ := c.core.p₁
          pₙ := c.core.pₙ
          isPathFrom := c.core.isPathFrom
          odd_pathLength := c.core.odd_pathLength
          one_lt_pathLength := c.core.one_lt_pathLength
          notMem_X := FirstMissBlocks.notMem_missSet_of_mem_path s
          notMem_Y := c.core.notMem_Y
          vertexComplete_p₁ := FirstMissBlocks.vertexComplete_p₁_missSet s
          vertexComplete_Y_iff := c.core.vertexComplete_Y_iff
          z_notMem := c.core.z_notMem
          vertexAnticomplete_z := c.core.vertexAnticomplete_z
          even_ncard := heven }
      anticonnectedSet_X := FirstMissBlocks.anticonnectedSet_missSet s
      anticonnectedSet_Y := c.anticonnectedSet_Y
      anticonnectedSet_union := wSet_union_Y_anticonnected s
      z_notMem_union := fun h => h.elim (fun hw => c.z_notMem_union (wSet_subset s hw))
        (fun hy => c.z_notMem_union (Or.inr hy))
      vertexComplete_z := fun v hv => hv.elim (FirstMissBlocks.vertexComplete_z_missSet s v)
        (fun hy => c.vertexComplete_z v (Or.inr hy)) }
  apply hopt.2.1 d rfl
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro v (hv | hv)
    · exact wSet_subset s hv
    · exact Or.inr hv
  · intro he
    have hx : s.x₁ ∈ d.X ∪ d.Y := he ▸ Or.inl (FirstMissBlocks.x₁_mem s)
    rcases hx with hw | hy
    · exact FirstMissBlocks.x₁_notMem_missSet s hw
    · exact Set.disjoint_left.mp (FirstMissBlocks.disjoint_X_Y s) (FirstMissBlocks.x₁_mem s) hy

/-- The antipath from `x₁` up to the first vertex of `Y` missed by `p₁`. -/
@[expose] def FirstMissBlocks.antiPrefix (s : FirstMissBlocks c) : List V :=
    s.qX ++ s.qY.take (s.t₀ + 1)

private theorem prefix_eq_take (s : FirstMissBlocks c) :
    FirstMissBlocks.antiPrefix s = (s.qX ++ s.qY).take (s.qX.length + s.t₀ + 1) := by
  rw [List.take_append, List.take_of_length_le (by omega)]
  simp [FirstMissBlocks.antiPrefix, Nat.add_assoc]

/-- The prefix is an antipath from `x₁` to the first missed vertex. -/
theorem FirstMissBlocks.isAntipathFrom_antiPrefix (s : FirstMissBlocks c) :
    IsAntipathFrom G (FirstMissBlocks.antiPrefix s) s.x₁ (s.qY[s.t₀]'s.t₀_lt_length) := by
  classical
  have hX := s.one_lt_length_qX
  have ht := s.t₀_lt_length
  have hk : s.qX.length + s.t₀ < (s.qX ++ s.qY).length := by
    simp only [List.length_append]; omega
  have hpath := isPathFrom_slice s.isAntipathFrom.isAntipathList.isPathList
    (show 0 < s.qX.length + s.t₀ by omega) hk
  have h0 := getElem_zero_of_head? s.isAntipathFrom.head?_eq
    (show 0 < (s.qX ++ s.qY).length by simp only [List.length_append]; omega)
  have hkval : (s.qX ++ s.qY)[s.qX.length + s.t₀]'hk =
      s.qY[s.t₀]'ht := by simp
  simpa only [IsAntipathFrom, List.drop_zero, Nat.sub_zero, ← prefix_eq_take s, h0, hkval]
    using hpath

/-- Every vertex of the prefix lies in `X ∪ Y`. -/
theorem FirstMissBlocks.antiPrefix_subset (s : FirstMissBlocks c) : ∀ v ∈
    FirstMissBlocks.antiPrefix s, v ∈ c.X ∪ c.Y := by
  intro v hv
  rcases List.mem_append.mp hv with hx | hy
  · exact Or.inl ((s.mem_qX_iff v).mp hx)
  · exact Or.inr ((s.mem_qY_iff v).mp (List.take_subset _ _ hy))

/-- Adding `p₁` at the end of the prefix gives an antipath from `x₁` to `p₁`. -/
theorem FirstMissBlocks.isAntipathFrom_antiPrefix_append (s : FirstMissBlocks c) :
    IsAntipathFrom G (FirstMissBlocks.antiPrefix s ++ [c.core.p₁]) s.x₁ c.core.p₁ := by
  classical
  have hp₁ : c.core.p₁ ∈ c.core.p := mem_of_head?_eq_some c.core.isPathFrom.head?_eq
  have hout : c.core.p₁ ∉ FirstMissBlocks.antiPrefix s := by
    intro hp
    rcases FirstMissBlocks.antiPrefix_subset s _ hp with hx | hy
    · exact c.core.notMem_X _ hp₁ hx
    · exact c.core.notMem_Y _ hp₁ hy
  apply isPathFrom_concat (FirstMissBlocks.isAntipathFrom_antiPrefix s)
  · apply (SimpleGraph.compl_adj G _ _).mpr
    exact ⟨fun he => c.core.notMem_Y _ hp₁ (he ▸
      ((s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length))), s.not_adj_getElem_t₀⟩
  · exact hout
  · intro v hv hne hvadj
    apply ((SimpleGraph.compl_adj G _ _).mp hvadj).2
    rcases List.mem_append.mp hv with hx | hy
    · exact c.core.vertexComplete_p₁ v ((s.mem_qX_iff v).mp hx)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hjt : j < s.t₀ + 1 := lt_of_lt_of_le hj (List.length_take_le _ _)
      have hjne : j ≠ s.t₀ := by
        intro he
        apply hne
        simp only [List.getElem_take]
        subst j
        rfl
      simpa using s.adj_getElem_of_lt j (by omega)

end PaperLib.PerfectGraph
