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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HeightDescent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HubExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# No vertex complete to a wheel system

Let `(z, A₀)` be a frame with a wheel system `x₀, …, x_s` in a graph of the class `F₉` with no
balanced skew partition. Then no vertex is adjacent to all of `z, x₀, …, x_s`. We first show this
for a vertex `y` with a neighbour in `A_s`.

Suppose `y` is such a vertex. Since there is no wheel with hub `{y}`, statement 22.2 gives `r < s`
and a neighbour `v` of `z` with a neighbour in `A_r` such that `y` has no neighbour in `A_r ∪ {v}`.
So `x₀, …, x_r` is a wheel system for the frame `(y, A₀)`, and `z` is adjacent to `v` and to all of
`y, x₀, …, x_r`. This is the same situation with a shorter wheel system.

## Main results

* `no_complete_vertex_adj_wheelSystemA`: no such vertex has a neighbour in `A_s`
* `not_exists_adj_of_isWheelSystem`: there is no such vertex at all

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z y : V} {A₀ : Set V} {x : ℕ → V}

/-- Let `x₀, …, x_r` be a wheel system for `(z, A₀)`, and let `y` be adjacent to all of
`z, x₀, …, x_r`. Let `v` be a neighbour of `z` that is not `X_r`-complete and has a neighbour in
`A_r`. If `y` has no neighbour in `A_r ∪ {v}`, then `x₀, …, x_r` is a wheel system for the frame
`(y, A₀)`, and `z` has a neighbour in the set `A_r` of this wheel system. -/
private theorem IsWheelSystem.change_center {r : ℕ} (hws : IsWheelSystem G z A₀ x r)
    (hframe : IsFrame G z A₀) (hyz : G.Adj y z) (hy : ∀ i ≤ r, G.Adj y (x i)) {v : V}
    (hzv : G.Adj z v) (hvX : ¬ VertexComplete G v (wheelSystemX x r))
    (hvA : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj v a)
    (hyA : VertexAnticomplete G y (wheelSystemA G z A₀ x r ∪ {v})) :
    IsFrame G y A₀ ∧ IsWheelSystem G y A₀ x r ∧ ∃ a ∈ wheelSystemA G y A₀ x r, G.Adj z a := by
  have hA₀ := hws.subset_wheelSystemA_of_one_le hframe hws.one_le
  refine ⟨⟨hframe.nonempty, hframe.connectedSet, fun h => hframe.not_adj y h hyz.symm,
    fun a ha => hyA a (Or.inl (hA₀ ha))⟩, { hws with
      notMem_and_ne := fun j hj => ⟨(hws.notMem_and_ne j hj).1, (hy j hj).ne'⟩
      exists_connectedSet := fun i h2 hi => ⟨wheelSystemA G z A₀ x (i - 1),
        hws.subset_wheelSystemA_of_one_le hframe (by omega),
        connectedSet_wheelSystemA hframe.nonempty,
        hws.exists_nbr_wheelSystemA hframe hi (by omega) (by omega),
        fun a ha => hyA a (Or.inl (wheelSystemA_mono (by omega) ha)),
        fun _ ha => wheelSystemA_no_complete ha⟩
      adj := hy }, v, ?_, hzv⟩
  refine mem_wheelSystemA_of_witness (hA₀.trans Set.subset_union_left)
    ((connectedSet_wheelSystemA hframe.nonempty).union_singleton hvA) hyA ?_
    (Or.inr rfl)
  rintro w (hw | rfl)
  exacts [wheelSystemA_no_complete hw, hvX]

/-- Let `G` be in `F₉` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Then no vertex `y` is adjacent to all of `z, x₀, …, x_s` and has a
neighbour in `A_s`. This is statement 23.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem no_complete_vertex_adj_wheelSystemA [Finite V] (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {s : ℕ} (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x s) :
    ¬ ∃ y, G.Adj y z ∧ (∀ i ≤ s, G.Adj y (x i)) ∧ ∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a := by
  induction s using Nat.strong_induction_on generalizing z with
  | _ s ih =>
    rintro ⟨y, hyz, hy, hya⟩
    obtain ⟨r, hr, hrs, _, rfl, v, -, hyA, hvz, hvA, hvX⟩ :=
      exists_descent_vertex_of_no_wheel G hG.toInF8 hbsp z A₀ hframe x s hws {y}
        (by rintro _ rfl h; exact hframe.not_adj _ h hyz.symm) ⟨y, rfl⟩
        (anticonnectedSet_singleton y) (vertexComplete_singleton.mpr hyz.symm)
        (fun i hi => vertexComplete_singleton.mpr (hy i hi).symm) (by rintro _ rfl; exact hya)
        (Set.subsingleton_singleton.anti fun _ h => h.1) fun C hC => hG.not_isWheel ⟨C, _, hC⟩
    obtain ⟨hframe', hws', ha⟩ := (hws.truncate hr hrs.le).change_center hframe hyz
      (fun i hi => hy i (hi.trans hrs.le)) hvz.symm hvX hvA hyA
    exact ih r hrs hframe' hws' ⟨z, hyz.symm, fun i hi => hws.adj i (hi.trans hrs.le), ha⟩

/-- Let `G` be in `F₉` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Then no vertex `y` is adjacent to all of `z, x₀, …, x_s`. Otherwise
statement 22.1 extends the wheel system to `x₀, …, x_{t+1}`, where `y` is adjacent to
`x₀, …, x_t` but not to `x_{t+1}`. By statement 23.3, `y` has no neighbour in `A_t`. So
`x₀, …, x_t` is a wheel system for `(y, A₀)`, and `z` contradicts statement 23.3 for it. -/
theorem not_exists_adj_of_isWheelSystem [Finite V] (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {s : ℕ} (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x s) : ¬ ∃ y, G.Adj y z ∧ ∀ i ≤ s, G.Adj y (x i) := by
  rintro ⟨y, hyz, hy⟩
  obtain ⟨x', t, hst, -, hhub⟩ := exists_hub_wheelSystem_extension G hG.toInF8 hbsp z A₀ hframe x s
    hws {y} (by rintro _ rfl h; exact hframe.not_adj _ h hyz.symm) ⟨y, rfl⟩
    (anticonnectedSet_singleton y) (vertexComplete_singleton.mpr hyz.symm)
    fun i hi => vertexComplete_singleton.mpr (hy i hi).symm
  have ht := hws.one_le.trans hst
  have hws' := hhub.isWheelSystem.truncate ht t.le_succ
  have hy' : ∀ i ≤ t, G.Adj y (x' i) := fun i hi =>
    (vertexComplete_singleton.mp (hhub.vertexComplete_lt i (Nat.lt_succ_of_le hi))).symm
  obtain ⟨hframe', hws'', ha⟩ := hws'.change_center hframe hyz hy'
    (hhub.isWheelSystem.adj (t + 1) le_rfl)
    (hhub.isWheelSystem.not_vertexComplete (t + 1) (by omega) le_rfl)
    (hhub.isWheelSystem.exists_nbr_wheelSystemA hframe le_rfl ht le_rfl) (by
      rintro a (ha | rfl) hya
      · exact no_complete_vertex_adj_wheelSystemA hG hbsp hframe hws' ⟨y, hyz, hy', a, ha, hya⟩
      · exact hhub.not_vertexComplete_last (vertexComplete_singleton.mpr hya.symm))
  exact no_complete_vertex_adj_wheelSystemA hG hbsp hframe' hws''
    ⟨z, hyz.symm, hws'.adj, ha⟩

end PaperLib.PerfectGraph
