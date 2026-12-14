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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HubExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HubWheel.HubTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Lowering the height of a wheel system

Let `x₀, …, x_s` be a wheel system for a frame `(z, A₀)`, and let `Y` be a nonempty anticonnected
set complete to `z, x₀, …, x_s`. If every member of `Y` sees `A_s`, at most one misses `A₁`, and
there is no wheel with hub `Y`, then some smaller height `r` carries a new vertex `v` that one
member of `Y` does not see.

## Main results

* `exists_descent_vertex_of_no_wheel`: the smaller height and the vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Let `Y` be a nonempty anticonnected set, disjoint from `A₀ ∪ {z, x₀,
…, x_s}`, such that `z, x₀, …, x_s` are `Y`-complete. Suppose every member of `Y` has a neighbour in
`A_s`, at most one member of `Y` has no neighbour in `A₁`, and there is no wheel with hub `Y`. Then
there are `r` with `1 ≤ r < s`, a vertex `y ∈ Y`, and a vertex `v ∉ Y ∪ {z, x₀, …, x_s}` with the
following properties. The vertex `y` has no neighbour in `A_r ∪ {v}`. The vertex `v` is adjacent to
`z` and to some vertex of `A_r`, and `v` is not `X_r`-complete. This is statement 22.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_descent_vertex_of_no_wheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s)
    (Y : Set V) (hYdisj : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z ∧ ∀ i ≤ s, y ≠ x i)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : VertexComplete G z Y) (hxY : ∀ i ≤ s, VertexComplete G (x i) Y)
    (hYAs : ∀ y ∈ Y, ∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a)
    (hone : Set.Subsingleton
      {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)})
    (hnowheel : ¬ ∃ C : List V, IsWheel G C Y) :
    ∃ (r : ℕ), 1 ≤ r ∧ r < s ∧ ∃ y ∈ Y, ∃ v : V,
      (v ∉ Y ∧ v ≠ z ∧ ∀ i ≤ s, v ≠ x i) ∧
      VertexAnticomplete G y (wheelSystemA G z A₀ x r ∪ {v}) ∧
      (G.Adj v z ∧ (∃ a ∈ wheelSystemA G z A₀ x r, G.Adj v a) ∧
        ∃ b ∈ wheelSystemX x r, ¬ G.Adj v b) := by
  classical
  have hs1 : 1 ≤ s := hws.one_le
  obtain ⟨x', n, hsn, hx'eq, hhub⟩ :=
    exists_hub_wheelSystem_extension G hG hbsp z A₀ hframe x s hws Y hYdisj hYne hYanti hzY hxY
  have hn1 : 1 ≤ n := le_trans hs1 hsn
  -- `Aᵢ` agrees between `x` and its extension `x'` for every `i ≤ s`.
  have hAeq : ∀ i, i ≤ s → wheelSystemA G z A₀ x i = wheelSystemA G z A₀ x' i := by
    intro i hi
    exact wheelSystemA_congr (fun j hj => (hx'eq j (le_trans hj hi)).symm)
  have hA1eq : wheelSystemA G z A₀ x 1 = wheelSystemA G z A₀ x' 1 := hAeq 1 hs1
  have hAseq : wheelSystemA G z A₀ x s = wheelSystemA G z A₀ x' s := hAeq s (le_refl s)
  have hA₁ : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x' 1)}.Subsingleton := by
    rw [← hA1eq]; exact hone
  have hstepfail : ¬ (∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsWheelSystem G z A₀ (fun j => if j ≤ r then x' j else x' (n + 1)) (r + 1) →
      ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x' r ∪ {x' (n + 1)} : Set V), G.Adj y a) := by
    intro hstep
    exact hnowheel
      (exists_wheel_of_isHubForWheelSystem G hG z A₀ hframe x' n Y hhub hn1
          hA₁ hstep)
  push Not at hstepfail
  obtain ⟨r, hr1, hrn, hwsr, y, hyY, hyanti⟩ := hstepfail
  have hrs : r < s := by
    by_contra hcon
    obtain ⟨a, ha, hadj⟩ := hYAs y hyY
    rw [hAseq] at ha
    exact hyanti a
      (Or.inl (wheelSystemA_mono (by omega : s ≤ r) ha)) hadj
  have hxeq : wheelSystemX (fun j => if j ≤ r then x' j else x' (n + 1)) (r + 1 - 1)
      = wheelSystemX x' r := by
    simpa using
      (wheelSystemX_congr
        (x := fun j => if j ≤ r then x' j else x' (n + 1)) (x' := x') (i := r)
        (fun j hj => by rw [ite_eq_left hj]))
  have hveq : (if r + 1 ≤ r then x' (r + 1) else x' (n + 1)) = x' (n + 1) :=
    ite_eq_right (by omega)
  have hArs : wheelSystemA G z A₀ x r = wheelSystemA G z A₀ x' r := hAeq r (by omega)
  refine ⟨r, hr1, hrs, y, hyY, x' (n + 1), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hub_last_notMem hhub
  · exact (hhub.isWheelSystem.notMem_and_ne (n + 1) (le_refl _)).2
  · intro i hi
    rw [← hx'eq i hi]
    exact hub_last_ne hhub (le_trans hi hsn)
  · intro a ha
    rcases ha with ha | ha
    · rw [hArs] at ha
      exact hyanti a (Or.inl ha)
    · exact hyanti a (Or.inr ha)
  · exact (hhub.isWheelSystem.adj (n + 1) (le_refl _)).symm
  · obtain ⟨B, hA₀B, hBconn, ⟨b, hbB, hadj⟩, hBz, hBX⟩ :=
      hwsr.exists_connectedSet (r + 1) (by omega) (le_refl _)
    have hbA : b ∈ wheelSystemA G z A₀ x' r := by
      refine mem_wheelSystemA_of_witness hA₀B hBconn hBz ?_ hbB
      intro c hc hcc
      exact hBX c hc (by rw [hxeq]; exact hcc)
    have hbA' : b ∈ wheelSystemA G z A₀ x r := by rw [hArs]; exact hbA
    rw [hveq] at hadj
    exact ⟨b, hbA', hadj⟩
  · have hnc := hwsr.not_vertexComplete (r + 1) (by omega) (le_refl _)
    rw [hxeq, hveq] at hnc
    have hXrs : wheelSystemX x r = wheelSystemX x' r :=
      wheelSystemX_congr (fun j hj => (hx'eq j (by omega)).symm)
    rw [hXrs]
    by_contra hcon
    push Not at hcon
    exact hnc hcon

end PaperLib.PerfectGraph
