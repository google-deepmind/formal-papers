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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HubExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HubTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Lowering the height of a wheel system

Let `x₀, …, x_s` be a wheel system for a frame `(z, A₀)`, and let `Y` be a nonempty anticonnected
set complete to `z, x₀, …, x_s`. Suppose there is no wheel with hub `Y`. The sequence extends to a
wheel system with hub `Y`, and the theorem on wheel systems with a hub fails for it. So some shorter
wheel system with hub `Y` has a member of `Y` with no neighbour in `A_r ∪ {x_{r+1}}`. This file
states the result for general wheel systems and for the wheel system formed by the two rim
neighbours of a vertex of an optimal wheel.

## Main results

* `exists_descent_vertex_of_no_wheel`: the smaller height and the vertex, for a wheel system
* `exists_wheelSystem_of_rimNeighbours`: the same for two rim neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `x₀, …, x_s` be a wheel system for `(z, A₀)`, and let `Y` be a nonempty anticonnected set,
disjoint from `A₀`, such that `z, x₀, …, x_s` are `Y`-complete. Suppose at most one member of `Y`
has no neighbour in `A₁`, and there is no wheel with hub `Y`. Then there are `r ≥ 1` and a wheel
system `x'₀, …, x'_{r+1}` with hub `Y` such that some member of `Y` has no neighbour in
`A_r ∪ {x'_{r+1}}`. The terms of `x'` up to `min(r, s)` are those of `x`, and `x'_{r+1}` is none of
`x₀, …, x_s`. -/
private theorem exists_shorter_wheelSystem [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀)
    {x : ℕ → V} {s : ℕ} (hws : IsWheelSystem G z A₀ x s) {Y : Set V} (hYA₀ : ∀ y ∈ Y, y ∉ A₀)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hzY : VertexComplete G z Y)
    (hxY : ∀ i ≤ s, VertexComplete G (x i) Y)
    (hone : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)}.Subsingleton)
    (hnowheel : ∀ C, ¬ IsWheel G C Y) :
    ∃ (x' : ℕ → V) (r : ℕ), 1 ≤ r ∧ (∀ i ≤ s, i ≤ r → x' i = x i) ∧
      (∀ i ≤ s, x' (r + 1) ≠ x i) ∧ IsHubForWheelSystem G z A₀ x' (r + 1) Y ∧
      ∃ y ∈ Y, VertexAnticomplete G y (wheelSystemA G z A₀ x' r ∪ {x' (r + 1)}) := by
  obtain ⟨x', n, hsn, hx', hhub⟩ :=
    exists_hub_wheelSystem_extension G hG hbsp z A₀ hframe x s hws Y hYA₀ hYne hYanti hzY hxY
  obtain ⟨r, hr, hrn, hwsr, y, hy, hyA⟩ : ∃ r, 1 ≤ r ∧ r ≤ n ∧
      IsWheelSystem G z A₀ (truncateWithLast x' r n) (r + 1) ∧
      ∃ y ∈ Y, ∀ a ∈ wheelSystemA G z A₀ x' r ∪ {x' (n + 1)}, ¬ G.Adj y a := by
    by_contra! hstep
    obtain ⟨C, hC⟩ := exists_wheel_of_isHubForWheelSystem G hG z A₀ hframe x' n Y hhub
      (hws.one_le.trans hsn) (by rwa [wheelSystemA_congr hx' hws.one_le]) hstep
    exact hnowheel C hC
  refine ⟨_, r, hr, fun i his hir => (truncateWithLast_of_le x' n hir).trans (hx' i his),
    fun i hi => ?_, hhub.truncateWithLast hrn hwsr, y, hy, ?_⟩
  · rw [truncateWithLast_succ, ← hx' i hi]
    exact hhub.isWheelSystem.term_ne le_rfl (by omega) (by omega)
  · rwa [wheelSystemA_truncateWithLast G z A₀ x' n le_rfl, truncateWithLast_succ]

/-- Let `G` be in `F₈` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Let `Y` be a nonempty anticonnected set, disjoint from `A₀`, such
that `z, x₀, …, x_s` are `Y`-complete. Suppose every member of `Y` has a neighbour in `A_s`, at most
one member of `Y` has no neighbour in `A₁`, and there is no wheel with hub `Y`. Then there are `r`
with `1 ≤ r < s`, a vertex `y ∈ Y`, and a vertex `v ∉ Y ∪ {z, x₀, …, x_s}` with the following
properties. The vertex `y` has no neighbour in `A_r ∪ {v}`. The vertex `v` is adjacent to `z` and to
some vertex of `A_r`, and `v` is not `X_r`-complete. This is statement 22.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_descent_vertex_of_no_wheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s)
    (Y : Set V) (hYA₀ : ∀ y ∈ Y, y ∉ A₀) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : VertexComplete G z Y) (hxY : ∀ i ≤ s, VertexComplete G (x i) Y)
    (hYAs : ∀ y ∈ Y, ∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a)
    (hone : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)}.Subsingleton)
    (hnowheel : ∀ C, ¬ IsWheel G C Y) :
    ∃ r, 1 ≤ r ∧ r < s ∧ ∃ y ∈ Y, ∃ v, (v ∉ Y ∧ v ≠ z ∧ v ∉ wheelSystemX x s) ∧
      VertexAnticomplete G y (wheelSystemA G z A₀ x r ∪ {v}) ∧ G.Adj v z ∧
      (∃ a ∈ wheelSystemA G z A₀ x r, G.Adj v a) ∧ ¬ VertexComplete G v (wheelSystemX x r) := by
  obtain ⟨x', r, hr, hx', hne, hhub, y, hy, hyA⟩ :=
    exists_shorter_wheelSystem hG hbsp hframe hws hYA₀ hYne hYanti hzY hxY hone hnowheel
  have hA : ∀ i ≤ s, i ≤ r → wheelSystemA G z A₀ x' i = wheelSystemA G z A₀ x i := fun i his hir =>
    wheelSystemA_congr (fun j hj => hx' j (hj.trans his) (hj.trans hir)) le_rfl
  have hrs : r < s := by
    by_contra! hsr
    obtain ⟨a, ha, hadj⟩ := hYAs y hy
    exact hyA a (Or.inl (wheelSystemA_mono hsr (hA s le_rfl hsr ▸ ha))) hadj
  have hws' := hhub.isWheelSystem
  have hnb := hws'.exists_nbr_wheelSystemA hframe le_rfl hr le_rfl
  have hnc := hws'.not_vertexComplete (r + 1) (by omega) le_rfl
  rw [hA r hrs.le le_rfl] at hyA hnb
  rw [Nat.add_sub_cancel, wheelSystemX_congr (fun j hj => hx' j (hj.trans hrs.le) hj) le_rfl] at hnc
  exact ⟨r, hr, hrs, y, hy, x' (r + 1), ⟨hhub.term_notMem le_rfl, hws'.ne_z _ le_rfl,
    fun ⟨i, hi, h⟩ => hne i hi h⟩, hyA, (hws'.adj _ le_rfl).symm, hnb, hnc⟩

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Let
`x₀` and `x₁` be the rim neighbours of `z`, and let `y` be a vertex outside `C` and `Y` that is not
`Y`-complete, such that `z, x₀, x₁` are `Y`-complete and adjacent to `y`. Then `x₀, x₁` are the
first two terms of a wheel system `x₀, …, x_{r+1}` with `r ≥ 1` and hub `Y ∪ {y}`, for the frame of
`z` and `V(C) \ {z, x₀, x₁}`, such that `y` has no neighbour in `A_r ∪ {x_{r+1}}`. -/
theorem exists_wheelSystem_of_rimNeighbours [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} {Y : Set V} (hopt : OptimalWheel G C Y)
    {z x₀ x₁ y : V} (hnb : IsRimNeighbours G C z x₀ x₁) (hyC : y ∉ C) (hyY : y ∉ Y)
    (hync : ¬ VertexComplete G y Y)
    (hY : ∀ v ∈ ({z, x₀, x₁} : Set V), G.Adj y v ∧ VertexComplete G v Y) :
    ∃ (x : ℕ → V) (r : ℕ), x 0 = x₀ ∧ x 1 = x₁ ∧ 1 ≤ r ∧
      IsHubForWheelSystem G z ({v | v ∈ C} \ {z, x₀, x₁}) x (r + 1) (Y ∪ {y}) ∧
      VertexAnticomplete G y (wheelSystemA G z ({v | v ∈ C} \ {z, x₀, x₁}) x r ∪ {x (r + 1)}) := by
  have hC := hopt.isHoleList
  have hlen : 5 ≤ C.length := Nat.le_of_succ_le hopt.six_le_length
  have hframe := hnb.isFrame_rim hC hlen
  obtain ⟨x, rfl, rfl, hws⟩ := hnb.exists_isWheelSystem_rim hC hlen
  have hY' : ∀ v ∈ ({z, x 0, x 1} : Set V), VertexComplete G v (Y ∪ {y}) := fun v hv =>
    vertexComplete_union_singleton.mpr ⟨(hY v hv).2, (hY v hv).1.symm⟩
  -- Every vertex of `Y` has a neighbour in `A₀`, so only `y` can miss `A₁`.
  have hone : ∀ (x' : ℕ → V) (t r : ℕ), 1 ≤ r →
      IsWheelSystem G z ({v | v ∈ C} \ {z, x 0, x 1}) x' t → ∀ c ∈ Y ∪ {y},
      VertexAnticomplete G c (wheelSystemA G z ({v | v ∈ C} \ {z, x 0, x 1}) x' r) → c = y := by
    rintro x' t r hr hws' c (hc | rfl) hanti
    · obtain ⟨a, ha, hadj⟩ := hopt.exists_adj_rim hc z (x 0) (x 1)
      exact absurd hadj (hanti a (hws'.subset_wheelSystemA_of_one_le hframe hr ha))
    · rfl
  obtain ⟨x', r, hr, hx', -, hhub, c, hc, hcA⟩ := exists_shorter_wheelSystem hG hbsp hframe hws
    (Y := Y ∪ {y}) (by rintro c (hc | rfl) hcC; exacts [hopt.notMem c hcC.1 hc, hyC hcC.1])
    ⟨y, Or.inr rfl⟩ (hopt.anticonnected.union_singleton hync) (hY' z (by simp))
    (fun i hi => by interval_cases i <;> exact hY' _ (by simp))
    (fun a ha b hb => (hone x 1 1 le_rfl hws a ha.1 ha.2).trans
      (hone x 1 1 le_rfl hws b hb.1 hb.2).symm)
    (hopt.not_isWheel_union_singleton hyY)
  obtain rfl := hone x' _ r hr hhub.isWheelSystem c hc fun a ha => hcA a (Or.inl ha)
  exact ⟨x', r, hx' 0 zero_le_one (by omega), hx' 1 le_rfl hr, hr, hhub, hcA⟩

end PaperLib.PerfectGraph
