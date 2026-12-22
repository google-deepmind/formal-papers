module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.Defs
public import PaperLib.Analysis.MetricGraph.Walk
public import PaperLib.Geometry.Euclidean.SegmentGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Star Metric Graphs and Euclidean Star-Graph Configurations

This module develops the combinatorial and Euclidean foundations of extended star metric graphs
(wheel graphs with a central hub, `m ≥ 2` radial edges, and `m` cyclic outer edges) under
standard Lean axioms:

1. **Cyclic indexing on `Fin m` (`2 ≤ m`)**: `MetricGraph.extendedStarNextIdx`,
   `MetricGraph.extendedStarPrevIdx`, and their mutual inversion and non-fixed-point identities.
2. **Combinatorial and metric extended star graph**: `MetricGraph.ExtendedStarVertex`,
   `MetricGraph.ExtendedStarEdge`, `MetricGraph.extendedStarSrc`, `MetricGraph.extendedStarTgt`,
   `MetricGraph.extendedStarGraph`, together with connectivity, finiteness, compactness,
   first Betti number `β₁ = m`, cycle-space dimension, and the double-sum Kirchhoff vanishing
   equivalence `MetricGraph.double_sum_kirchhoff_eq_zero_iff`.
3. **Euclidean star-graph configurations**: `EuclideanGeometry.StarGraphConfig` in an arbitrary
   real inner-product space `E`, outer edge lengths `StarGraphConfig.extEdgeLen`, the Euclidean
   Law of Cosines (`StarGraphConfig.extEdgeLen_sq_eq_law_of_cosines`), positivity, inter-edge
   angle uniqueness (`StarGraphConfig.angle_eq_of_extEdgeLen_eq`), canonical realizations as an
   embedded `SegmentGraph` (`StarGraphConfig.toSegmentGraph`) and `MetricGraph`
   (`StarGraphConfig.toMetricGraph`), and a concrete planar witness
   (`EuclideanGeometry.exists_starGraphConfig_witness`).

## Main declarations

* `MetricGraph.extendedStarNextIdx`, `MetricGraph.extendedStarPrevIdx`,
  `MetricGraph.extendedStarPrevIdx_nextIdx`, `MetricGraph.extendedStarNextIdx_prevIdx`.
* `MetricGraph.ExtendedStarVertex`, `MetricGraph.ExtendedStarEdge`,
  `MetricGraph.extendedStarSrc`, `MetricGraph.extendedStarTgt`,
  `MetricGraph.extendedStarGraph`.
* `MetricGraph.isConnected_extendedStarGraph`, `MetricGraph.isFiniteGraph_extendedStarGraph`,
  `MetricGraph.isCompactGraph_extendedStarGraph`, `MetricGraph.bettiNumber_extendedStarGraph`,
  `MetricGraph.finrank_cycleSpace_extendedStarGraph`,
  `MetricGraph.double_sum_kirchhoff_eq_zero_iff`.
* `EuclideanGeometry.StarGraphConfig`, `EuclideanGeometry.StarGraphConfig.extEdgeLen`,
  `EuclideanGeometry.StarGraphConfig.extEdgeLen_sq_eq_law_of_cosines`,
  `EuclideanGeometry.StarGraphConfig.extEdgeLen_pos`,
  `EuclideanGeometry.StarGraphConfig.angle_eq_of_extEdgeLen_eq`.
* `EuclideanGeometry.StarGraphConfig.toSegmentGraph`,
  `EuclideanGeometry.StarGraphConfig.toMetricGraph`,
  `EuclideanGeometry.StarGraphConfig.toMetricGraph_edgeLen_eq_segmentGraph`,
  `EuclideanGeometry.exists_starGraphConfig_witness`.

## References

* Lung-Hui Chen, *Recovering the Topology in One Point Interaction Problem on Extended Non-Local
  Star Graphs*, arXiv:2506.22322 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

/-! ### Cyclic indexing on `Fin m` -/

/-- Cyclic successor index `(j + 1) mod m` on `Fin m` for `2 ≤ m`. -/
def extendedStarNextIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `extendedStarNextIdx` as a function on `Fin m`. -/
theorem extendedStarNextIdx_def {m : ℕ} (hm : 2 ≤ m) :
    extendedStarNextIdx hm = fun j ↦ ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Applied definitional unfolding of `extendedStarNextIdx`. -/
theorem extendedStarNextIdx_apply {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarNextIdx hm j = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Underlying natural value of `extendedStarNextIdx`. -/
@[simp]
theorem extendedStarNextIdx_val {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (extendedStarNextIdx hm j).val = (j.val + 1) % m := by
  rfl

/-- Cyclic predecessor index `(j + m - 1) mod m` on `Fin m` for `2 ≤ m`. -/
def extendedStarPrevIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `extendedStarPrevIdx` as a function on `Fin m`. -/
theorem extendedStarPrevIdx_def {m : ℕ} (hm : 2 ≤ m) :
    extendedStarPrevIdx hm = fun j ↦ ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Applied definitional unfolding of `extendedStarPrevIdx`. -/
theorem extendedStarPrevIdx_apply {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarPrevIdx hm j = ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Underlying natural value of `extendedStarPrevIdx`. -/
@[simp]
theorem extendedStarPrevIdx_val {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (extendedStarPrevIdx hm j).val = (j.val + (m - 1)) % m := by
  rfl

/-- Applying `extendedStarPrevIdx` after `extendedStarNextIdx` recovers the original index. -/
@[simp]
theorem extendedStarPrevIdx_nextIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarPrevIdx hm (extendedStarNextIdx hm j) = j := by
  ext
  simp only [extendedStarPrevIdx_val, extendedStarNextIdx_val, Nat.mod_add_mod]
  have h1 : j.val + 1 + (m - 1) = j.val + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Applying `extendedStarNextIdx` after `extendedStarPrevIdx` recovers the original index. -/
@[simp]
theorem extendedStarNextIdx_prevIdx {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarNextIdx hm (extendedStarPrevIdx hm j) = j := by
  ext
  simp only [extendedStarPrevIdx_val, extendedStarNextIdx_val, Nat.mod_add_mod]
  have h1 : j.val + (m - 1) + 1 = j.val + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- The cyclic successor has no fixed points when `2 ≤ m`. -/
theorem extendedStarNextIdx_ne_self {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarNextIdx hm j ≠ j := by
  intro h
  have hval : (j.val + 1) % m = j.val := congrArg Fin.val h
  by_cases hj : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hj] at hval
    omega
  · have hjm : j.val + 1 = m := by omega
    rw [hjm, Nat.mod_self] at hval
    omega

/-- The cyclic predecessor has no fixed points when `2 ≤ m`. -/
theorem extendedStarPrevIdx_ne_self {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarPrevIdx hm j ≠ j := by
  intro h
  have h' := congrArg (extendedStarNextIdx hm) h
  rw [extendedStarNextIdx_prevIdx] at h'
  exact extendedStarNextIdx_ne_self hm j h'.symm

/-! ### Extended star metric graph -/

/-- Vertex index type of an extended star graph with `m` radial edges: `none` is the central
hub and `some j` is the `j`-th outer vertex. -/
abbrev ExtendedStarVertex (m : ℕ) : Type := Option (Fin m)

/-- Bounded-edge index type of an extended star graph with `m` radial edges: `.inl j` is the
`j`-th radial edge and `.inr j` is the `j`-th cyclic outer edge. -/
abbrev ExtendedStarEdge (m : ℕ) : Type := Fin m ⊕ Fin m

/-- Source-vertex map of the extended star graph: radial edges start at the central hub `none`
and outer edges start at `some j`. -/
def extendedStarSrc {m : ℕ} (_hm : 2 ≤ m) : ExtendedStarEdge m → ExtendedStarVertex m
  | .inl _ => none
  | .inr j => some j

/-- Definitional unfolding of `extendedStarSrc`. -/
theorem extendedStarSrc_def {m : ℕ} (hm : 2 ≤ m) :
    extendedStarSrc hm = Sum.elim (fun _ ↦ none) some := by
  funext e
  cases e <;> rfl

/-- Every radial edge `.inl j` originates at the central hub `none`. -/
@[simp]
theorem extendedStarSrc_inl {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarSrc hm (.inl j) = none := by
  rfl

/-- Every outer edge `.inr j` originates at the outer vertex `some j`. -/
@[simp]
theorem extendedStarSrc_inr {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarSrc hm (.inr j) = some j := by
  rfl

/-- Target-vertex map of the extended star graph: radial edges terminate at `some j` and
outer edges terminate at `some (extendedStarNextIdx hm j)`. -/
def extendedStarTgt {m : ℕ} (hm : 2 ≤ m) : ExtendedStarEdge m → ExtendedStarVertex m
  | .inl j => some j
  | .inr j => some (extendedStarNextIdx hm j)

/-- Definitional unfolding of `extendedStarTgt`. -/
theorem extendedStarTgt_def {m : ℕ} (hm : 2 ≤ m) :
    extendedStarTgt hm = Sum.elim some (fun j ↦ some (extendedStarNextIdx hm j)) := by
  funext e
  cases e <;> rfl

/-- Every radial edge `.inl j` terminates at the outer vertex `some j`. -/
@[simp]
theorem extendedStarTgt_inl {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarTgt hm (.inl j) = some j := by
  rfl

/-- Every outer edge `.inr j` terminates at the cyclic successor outer vertex. -/
@[simp]
theorem extendedStarTgt_inr {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    extendedStarTgt hm (.inr j) = some (extendedStarNextIdx hm j) := by
  rfl

/-- Canonical compact metric multigraph realization of an extended star graph with `m ≥ 2`
radial edges of positive lengths `radLen` and `m` cyclic outer edges of positive lengths
`extLen`. -/
def extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    MetricGraph (ExtendedStarVertex m) (ExtendedStarEdge m) Empty :=
  MetricGraph.ofEdgeLen (extendedStarSrc hm) (extendedStarTgt hm)
    (Sum.elim radLen extLen) (Sum.rec hrad hext) Empty.elim

/-- Definitional unfolding of `extendedStarGraph` via `MetricGraph.ofEdgeLen`. -/
theorem extendedStarGraph_def {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    extendedStarGraph hm radLen extLen hrad hext =
      MetricGraph.ofEdgeLen (extendedStarSrc hm) (extendedStarTgt hm)
        (Sum.elim radLen extLen) (Sum.rec hrad hext) Empty.elim := by
  rfl

/-- Source-vertex map of `extendedStarGraph`. -/
@[simp]
theorem extendedStarGraph_src {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).src = extendedStarSrc hm := by
  rfl

/-- Target-vertex map of `extendedStarGraph`. -/
@[simp]
theorem extendedStarGraph_tgt {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).tgt = extendedStarTgt hm := by
  rfl

/-- Length of the `j`-th radial edge in `extendedStarGraph`. -/
@[simp]
theorem extendedStarGraph_edgeLen_inl {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) (j : Fin m) :
    (extendedStarGraph hm radLen extLen hrad hext).edgeLen (.inl j) = radLen j := by
  rfl

/-- Length of the `j`-th cyclic outer edge in `extendedStarGraph`. -/
@[simp]
theorem extendedStarGraph_edgeLen_inr {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) (j : Fin m) :
    (extendedStarGraph hm radLen extLen hrad hext).edgeLen (.inr j) = extLen j := by
  rfl

/-- Ray-origin map of `extendedStarGraph` (vacuously `Empty.elim`). -/
@[simp]
theorem extendedStarGraph_rayOrigin {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).rayOrigin = Empty.elim := by
  rfl

private def extendedStarWalkToHub {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j)
    (u : ExtendedStarVertex m) :
    (extendedStarGraph hm radLen extLen hrad hext).Walk u none :=
  match u with
  | none => .nil none
  | some j => .consBwd (.inl j) (by simp) (by simp) (.nil none)

private def extendedStarWalkFromHub {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j)
    (v : ExtendedStarVertex m) :
    (extendedStarGraph hm radLen extLen hrad hext).Walk none v :=
  match v with
  | none => .nil none
  | some j => .consFwd (.inl j) (by simp) (by simp) (.nil (some j))

/-- Every extended star metric graph is connected. -/
theorem isConnected_extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).IsConnected := by
  rw [isConnected_iff, isPreconnected_iff]
  refine ⟨⟨none⟩, fun u v ↦ ?_⟩
  exact ⟨(extendedStarWalkToHub hm radLen extLen hrad hext u).append
    (extendedStarWalkFromHub hm radLen extLen hrad hext v)⟩

/-- Every extended star metric graph is a finite metric graph. -/
theorem isFiniteGraph_extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite]
  refine ⟨isConnected_extendedStarGraph hm radLen extLen hrad hext,
    ⟨.inl (.inl ⟨0, by omega⟩)⟩, inferInstance, inferInstance, inferInstance⟩

/-- Every extended star metric graph is compact (finitely many bounded edges and no rays). -/
theorem isCompactGraph_extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).IsCompactGraph := by
  rw [isCompactGraph_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- The first Betti number of an extended star metric graph with `m ≥ 2` radial edges equals
`m`. -/
theorem bettiNumber_extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    (extendedStarGraph hm radLen extLen hrad hext).bettiNumber = m := by
  rw [bettiNumber_def]
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  omega

/-- The binary cycle space of an extended star metric graph with `m ≥ 2` radial edges has
dimension `m`. -/
theorem finrank_cycleSpace_extendedStarGraph {m : ℕ} (hm : 2 ≤ m) (radLen extLen : Fin m → ℝ)
    (hrad : ∀ j, 0 < radLen j) (hext : ∀ j, 0 < extLen j) :
    Module.finrank (ZMod 2)
      (extendedStarGraph hm radLen extLen hrad hext).cycleSpace = m := by
  rw [(extendedStarGraph hm radLen extLen hrad hext).finrank_cycleSpace_eq_bettiNumber
      (isConnected_extendedStarGraph hm radLen extLen hrad hext),
    bettiNumber_extendedStarGraph]

/-- Vanishing of the symmetric double Kirchhoff sum over `Fin m × Fin m` (`2 ≤ m`) is
equivalent to vanishing of the sum of the two single sums. -/
theorem double_sum_kirchhoff_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (A B : Fin m → ℂ) :
    (∑ j : Fin m, ∑ j' : Fin m, (A j + B j') = 0) ↔
      (∑ j : Fin m, A j + ∑ j' : Fin m, B j' = 0) := by
  have hsum :
      (∑ j : Fin m, ∑ j' : Fin m, (A j + B j')) =
        (m : ℂ) * (∑ j : Fin m, A j + ∑ j' : Fin m, B j') := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, mul_eq_zero, or_iff_right hm0]

end MetricGraph

namespace EuclideanGeometry

/-! ### Euclidean star-graph configurations -/

/-- Geometric configuration of a star graph centered at `0` in a real inner-product space `E`,
with `m ≥ 2` radial edges of lengths `edgeLen j > 0`, outer endpoints `vertex j`, and
consecutive inter-edge angles `angle j ∈ (0, π]`. -/
@[ext]
structure StarGraphConfig (m : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Number of radial edges is at least `2`. -/
  two_le_edges : 2 ≤ m
  /-- Positive lengths of the radial edges. -/
  edgeLen : Fin m → ℝ
  /-- Positivity of every radial edge length. -/
  edgeLen_pos : ∀ j, 0 < edgeLen j
  /-- Outer vertex positions in `E` relative to the central hub at `0`. -/
  vertex : Fin m → E
  /-- Each outer vertex lies at distance `edgeLen j` from the origin. -/
  norm_vertex : ∀ j, ‖vertex j‖ = edgeLen j
  /-- Consecutive angles between adjacent radial edges. -/
  angle : Fin m → ℝ
  /-- Each consecutive inter-edge angle lies in `(0, π]`. -/
  angle_mem_Ioc : ∀ j, angle j ∈ Set.Ioc 0 Real.pi
  /-- Inner-product law relating consecutive outer vertices to their lengths and angle. -/
  inner_vertex_next : ∀ j,
    @inner ℝ E _ (vertex j) (vertex (MetricGraph.extendedStarNextIdx two_le_edges j)) =
      edgeLen j * edgeLen (MetricGraph.extendedStarNextIdx two_le_edges j) *
        Real.cos (angle j)

namespace StarGraphConfig

section Basic

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Length `‖v_{j+1} - v_j‖` of the `j`-th cyclic outer edge joining `T.vertex j` to
`T.vertex (extendedStarNextIdx T.two_le_edges j)`. -/
noncomputable def extEdgeLen (T : StarGraphConfig m E) (j : Fin m) : ℝ :=
  ‖T.vertex (MetricGraph.extendedStarNextIdx T.two_le_edges j) - T.vertex j‖

/-- Definitional unfolding of `StarGraphConfig.extEdgeLen` as a function on `Fin m`. -/
theorem extEdgeLen_def (T : StarGraphConfig m E) :
    T.extEdgeLen =
      fun j ↦ ‖T.vertex (MetricGraph.extendedStarNextIdx T.two_le_edges j) - T.vertex j‖ := by
  rfl

/-- Applied definitional unfolding of `StarGraphConfig.extEdgeLen`. -/
@[simp]
theorem extEdgeLen_apply (T : StarGraphConfig m E) (j : Fin m) :
    T.extEdgeLen j =
      ‖T.vertex (MetricGraph.extendedStarNextIdx T.two_le_edges j) - T.vertex j‖ := by
  rfl

/-- Euclidean Law of Cosines relating each extended outer edge length to the two adjacent
radial edge lengths and the enclosed inter-edge angle. -/
theorem extEdgeLen_sq_eq_law_of_cosines (T : StarGraphConfig m E) (j : Fin m) :
    T.extEdgeLen j ^ 2 =
      T.edgeLen j ^ 2 + T.edgeLen (MetricGraph.extendedStarNextIdx T.two_le_edges j) ^ 2 -
        2 * T.edgeLen j * T.edgeLen (MetricGraph.extendedStarNextIdx T.two_le_edges j) *
          Real.cos (T.angle j) := by
  let k := MetricGraph.extendedStarNextIdx T.two_le_edges j
  rw [extEdgeLen_apply, norm_sub_sq_real, T.norm_vertex k, T.norm_vertex j,
    real_inner_comm, T.inner_vertex_next j]
  ring

/-- Every cyclic outer edge of a `StarGraphConfig` has strictly positive length. -/
theorem extEdgeLen_pos (T : StarGraphConfig m E) (j : Fin m) :
    0 < T.extEdgeLen j := by
  have hθ := T.angle_mem_Ioc j
  have hcos : Real.cos (T.angle j) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2 hθ.1
  have hl1 := T.edgeLen_pos j
  have hl2 := T.edgeLen_pos (MetricGraph.extendedStarNextIdx T.two_le_edges j)
  have hsq : 0 < T.extEdgeLen j ^ 2 := by
    rw [T.extEdgeLen_sq_eq_law_of_cosines j]
    have hdiff :
        0 ≤ (T.edgeLen j - T.edgeLen (MetricGraph.extendedStarNextIdx T.two_le_edges j)) ^ 2 :=
      sq_nonneg _
    have hprod :
        0 < 2 * T.edgeLen j * T.edgeLen (MetricGraph.extendedStarNextIdx T.two_le_edges j) *
          (1 - Real.cos (T.angle j)) := by
      have : 0 < 1 - Real.cos (T.angle j) := sub_pos.mpr hcos
      positivity
    linarith
  have hnonneg : 0 ≤ T.extEdgeLen j := norm_nonneg _
  nlinarith

/-- Canonical realization of a `StarGraphConfig` as an embedded Euclidean `SegmentGraph`
with central hub at `0` and outer vertices at `T.vertex j`. -/
def toSegmentGraph (T : StarGraphConfig m E) :
    SegmentGraph (MetricGraph.ExtendedStarVertex m) (MetricGraph.ExtendedStarEdge m) E :=
  ⟨Option.elim' 0 T.vertex,
    MetricGraph.extendedStarSrc T.two_le_edges,
    MetricGraph.extendedStarTgt T.two_le_edges⟩

/-- Definitional unfolding of `StarGraphConfig.toSegmentGraph`. -/
theorem toSegmentGraph_def (T : StarGraphConfig m E) :
    T.toSegmentGraph =
      ⟨Option.elim' 0 T.vertex,
        MetricGraph.extendedStarSrc T.two_le_edges,
        MetricGraph.extendedStarTgt T.two_le_edges⟩ := by
  rfl

/-- Vertex position map of `T.toSegmentGraph`. -/
@[simp]
theorem toSegmentGraph_pos (T : StarGraphConfig m E) :
    T.toSegmentGraph.pos = Option.elim' 0 T.vertex := by
  rfl

/-- Source-vertex map of `T.toSegmentGraph`. -/
@[simp]
theorem toSegmentGraph_src (T : StarGraphConfig m E) :
    T.toSegmentGraph.src = MetricGraph.extendedStarSrc T.two_le_edges := by
  rfl

/-- Target-vertex map of `T.toSegmentGraph`. -/
@[simp]
theorem toSegmentGraph_dst (T : StarGraphConfig m E) :
    T.toSegmentGraph.dst = MetricGraph.extendedStarTgt T.two_le_edges := by
  rfl

/-- Segment length of the `j`-th radial edge in `T.toSegmentGraph` equals `T.edgeLen j`. -/
@[simp]
theorem toSegmentGraph_edgeLength_inl (T : StarGraphConfig m E) (j : Fin m) :
    T.toSegmentGraph.edgeLength (.inl j) = T.edgeLen j := by
  rw [SegmentGraph.edgeLength_def, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  simp [dist_zero_left, T.norm_vertex]

/-- Segment length of the `j`-th outer edge in `T.toSegmentGraph` equals `T.extEdgeLen j`. -/
@[simp]
theorem toSegmentGraph_edgeLength_inr (T : StarGraphConfig m E) (j : Fin m) :
    T.toSegmentGraph.edgeLength (.inr j) = T.extEdgeLen j := by
  rw [SegmentGraph.edgeLength_def, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
  simp [dist_eq_norm']

/-- Canonical realization of a `StarGraphConfig` as an extended star `MetricGraph` whose
radial and cyclic outer edge lengths are `T.edgeLen` and `T.extEdgeLen`. -/
noncomputable def toMetricGraph (T : StarGraphConfig m E) :
    MetricGraph (MetricGraph.ExtendedStarVertex m) (MetricGraph.ExtendedStarEdge m) Empty :=
  MetricGraph.extendedStarGraph T.two_le_edges T.edgeLen T.extEdgeLen T.edgeLen_pos
    T.extEdgeLen_pos

/-- Definitional unfolding of `StarGraphConfig.toMetricGraph`. -/
theorem toMetricGraph_def (T : StarGraphConfig m E) :
    T.toMetricGraph =
      MetricGraph.extendedStarGraph T.two_le_edges T.edgeLen T.extEdgeLen T.edgeLen_pos
        T.extEdgeLen_pos := by
  rfl

/-- Source-vertex map of `T.toMetricGraph`. -/
@[simp]
theorem toMetricGraph_src (T : StarGraphConfig m E) :
    T.toMetricGraph.src = MetricGraph.extendedStarSrc T.two_le_edges := by
  rfl

/-- Target-vertex map of `T.toMetricGraph`. -/
@[simp]
theorem toMetricGraph_tgt (T : StarGraphConfig m E) :
    T.toMetricGraph.tgt = MetricGraph.extendedStarTgt T.two_le_edges := by
  rfl

/-- Length of the `j`-th radial edge in `T.toMetricGraph`. -/
@[simp]
theorem toMetricGraph_edgeLen_inl (T : StarGraphConfig m E) (j : Fin m) :
    T.toMetricGraph.edgeLen (.inl j) = T.edgeLen j := by
  rfl

/-- Length of the `j`-th cyclic outer edge in `T.toMetricGraph`. -/
@[simp]
theorem toMetricGraph_edgeLen_inr (T : StarGraphConfig m E) (j : Fin m) :
    T.toMetricGraph.edgeLen (.inr j) = T.extEdgeLen j := by
  rfl

/-- Ray-origin map of `T.toMetricGraph` (vacuously `Empty.elim`). -/
@[simp]
theorem toMetricGraph_rayOrigin (T : StarGraphConfig m E) :
    T.toMetricGraph.rayOrigin = Empty.elim := by
  rfl

/-- The metric-graph edge lengths of `T.toMetricGraph` agree identically with the Euclidean
segment lengths of `T.toSegmentGraph`. -/
theorem toMetricGraph_edgeLen_eq_segmentGraph (T : StarGraphConfig m E)
    (e : MetricGraph.ExtendedStarEdge m) :
    T.toMetricGraph.edgeLen e = T.toSegmentGraph.edgeLength e := by
  cases e with
  | inl j => simp
  | inr j => simp

/-- The metric graph associated to a `StarGraphConfig` is connected. -/
theorem isConnected_toMetricGraph (T : StarGraphConfig m E) :
    T.toMetricGraph.IsConnected :=
  MetricGraph.isConnected_extendedStarGraph T.two_le_edges T.edgeLen T.extEdgeLen
    T.edgeLen_pos T.extEdgeLen_pos

/-- The metric graph associated to a `StarGraphConfig` is a finite metric graph. -/
theorem isFiniteGraph_toMetricGraph (T : StarGraphConfig m E) :
    T.toMetricGraph.IsFiniteGraph :=
  MetricGraph.isFiniteGraph_extendedStarGraph T.two_le_edges T.edgeLen T.extEdgeLen
    T.edgeLen_pos T.extEdgeLen_pos

/-- The first Betti number of `T.toMetricGraph` equals the number of radial edges `m`. -/
theorem bettiNumber_toMetricGraph (T : StarGraphConfig m E) :
    T.toMetricGraph.bettiNumber = m :=
  MetricGraph.bettiNumber_extendedStarGraph T.two_le_edges T.edgeLen T.extEdgeLen
    T.edgeLen_pos T.extEdgeLen_pos

end Basic

/-- If two star-graph configurations (possibly in different real inner-product spaces) have
equal radial edge lengths and equal `j`-th outer edge lengths, then their `j`-th inter-edge
angles coincide. -/
theorem angle_eq_of_extEdgeLen_eq {m : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (T₁ : StarGraphConfig m E₁) (T₂ : StarGraphConfig m E₂)
    (hlen : T₁.edgeLen = T₂.edgeLen) (j : Fin m)
    (hext : T₁.extEdgeLen j = T₂.extEdgeLen j) :
    T₁.angle j = T₂.angle j := by
  have hsq1 := T₁.extEdgeLen_sq_eq_law_of_cosines j
  have hsq2 := T₂.extEdgeLen_sq_eq_law_of_cosines j
  have hk : MetricGraph.extendedStarNextIdx T₁.two_le_edges j =
      MetricGraph.extendedStarNextIdx T₂.two_le_edges j := by
    ext
    rfl
  rw [hext, hlen, hk] at hsq1
  rw [hsq1] at hsq2
  have hl1 : T₂.edgeLen j ≠ 0 := (T₂.edgeLen_pos j).ne'
  have hl2 : T₂.edgeLen (MetricGraph.extendedStarNextIdx T₂.two_le_edges j) ≠ 0 :=
    (T₂.edgeLen_pos (MetricGraph.extendedStarNextIdx T₂.two_le_edges j)).ne'
  have hcos : Real.cos (T₁.angle j) = Real.cos (T₂.angle j) := by
    have hmul :
        2 * T₂.edgeLen j * T₂.edgeLen (MetricGraph.extendedStarNextIdx T₂.two_le_edges j) *
          Real.cos (T₁.angle j) =
        2 * T₂.edgeLen j * T₂.edgeLen (MetricGraph.extendedStarNextIdx T₂.two_le_edges j) *
          Real.cos (T₂.angle j) := by
      linarith
    exact mul_left_cancel₀ (by positivity) hmul
  have h1 : T₁.angle j ∈ Set.Icc 0 Real.pi := Set.Ioc_subset_Icc_self (T₁.angle_mem_Ioc j)
  have h2 : T₂.angle j ∈ Set.Icc 0 Real.pi := Set.Ioc_subset_Icc_self (T₂.angle_mem_Ioc j)
  exact Real.injOn_cos h1 h2 hcos

end StarGraphConfig

private noncomputable def equilateralStarVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[(1 : ℝ), 0]
  | 1 => !₂[-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  | 2 => !₂[-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]

private theorem norm_equilateralStarVertex (j : Fin 3) :
    ‖equilateralStarVertex j‖ = 1 := by
  have hsq : ‖equilateralStarVertex j‖ ^ 2 = 1 := by
    fin_cases j <;>
      simp [equilateralStarVertex, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num
  have hnonneg : 0 ≤ ‖equilateralStarVertex j‖ := norm_nonneg _
  nlinarith

private theorem inner_equilateralStarVertex_next (j : Fin 3) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (equilateralStarVertex j)
      (equilateralStarVertex (MetricGraph.extendedStarNextIdx (by omega : 2 ≤ 3) j)) =
      -(1 / 2 : ℝ) := by
  fin_cases j
  · change @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (equilateralStarVertex 0)
        (equilateralStarVertex 1) = -(1 / 2 : ℝ)
    simp [equilateralStarVertex, EuclideanSpace.inner_eq_star_dotProduct]
  · change @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (equilateralStarVertex 1)
        (equilateralStarVertex 2) = -(1 / 2 : ℝ)
    simp [equilateralStarVertex, EuclideanSpace.inner_eq_star_dotProduct]
    ring_nf
    norm_num
  · change @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (equilateralStarVertex 2)
        (equilateralStarVertex 0) = -(1 / 2 : ℝ)
    simp [equilateralStarVertex, EuclideanSpace.inner_eq_star_dotProduct]

private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Non-degenerate planar witness: the regular `3`-spoke star configuration on the unit circle
in `EuclideanSpace ℝ (Fin 2)` has radial lengths `1`, inter-edge angles `2π / 3`, and cyclic
outer edge lengths `√3`. -/
theorem exists_starGraphConfig_witness :
    ∃ T : StarGraphConfig 3 (EuclideanSpace ℝ (Fin 2)),
      (∀ j, T.edgeLen j = 1) ∧
      (∀ j, T.angle j = 2 * Real.pi / 3) ∧
      (∀ j, T.extEdgeLen j = Real.sqrt 3) := by
  let T : StarGraphConfig 3 (EuclideanSpace ℝ (Fin 2)) :=
    { two_le_edges := by omega
      edgeLen := fun _ ↦ 1
      edgeLen_pos := fun _ ↦ zero_lt_one
      vertex := equilateralStarVertex
      norm_vertex := norm_equilateralStarVertex
      angle := fun _ ↦ 2 * Real.pi / 3
      angle_mem_Ioc := fun _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩
      inner_vertex_next := fun j ↦ by
        rw [inner_equilateralStarVertex_next j, cos_two_pi_div_three]
        ring }
  refine ⟨T, fun _ ↦ rfl, fun _ ↦ rfl, fun j ↦ ?_⟩
  have hsq : T.extEdgeLen j ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [T.extEdgeLen_sq_eq_law_of_cosines j]
    change (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (2 * Real.pi / 3) = Real.sqrt 3 ^ 2
    rw [cos_two_pi_div_three, Real.sq_sqrt (by norm_num)]
    ring
  have h1 : 0 ≤ T.extEdgeLen j := (T.extEdgeLen_pos j).le
  have h2 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

end EuclideanGeometry

end
