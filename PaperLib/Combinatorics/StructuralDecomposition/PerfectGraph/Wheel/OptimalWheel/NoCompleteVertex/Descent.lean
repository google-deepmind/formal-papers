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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.HeightDescent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The descent step

Let `(z, A₀)` be a frame with a wheel system `x₀, …, x_s`, and let `y` be complete to `{z, x₀, …,
x_s}` with a neighbour in `A_s`. The descent result on wheel systems gives a new configuration, with
frame `(y, A₀)`, the wheel system `x₀, …, x_r` and the vertex `z`, of smaller height `r < s`.

## Main results

* `exists_lower_height_configuration`: the new configuration

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Assemble the lower-height frame and wheel system around `y` from the descent vertex `v`. -/
private theorem lower_height_config_of_descent_vertex [Finite V] {G : SimpleGraph V}
    {z y v a₀ b : V} {A₀ : Set V} {x : ℕ → V} {s r : ℕ}
    (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x s)
    (hyz : y ≠ z) (hyx : ∀ i ≤ s, y ≠ x i)
    (hyzadj : G.Adj y z) (hyxadj : ∀ i ≤ s, G.Adj y (x i)) (hyA₀ : y ∉ A₀)
    (hncA₀ : ∀ i, 1 ≤ i → ∀ w ∈ A₀, ¬ VertexComplete G w (wheelSystemX x i))
    (hr1 : 1 ≤ r) (hrs : r < s)
    (hvanti : VertexAnticomplete G y (wheelSystemA G z A₀ x r ∪ {v}))
    (hvzadj : G.Adj v z) (ha₀ : a₀ ∈ wheelSystemA G z A₀ x r) (hva₀ : G.Adj v a₀)
    (hbX : b ∈ wheelSystemX x r) (hvb : ¬ G.Adj v b) :
    IsFrame G y A₀ ∧ IsWheelSystem G y A₀ x r ∧
      z ∉ insert y (wheelSystemX x r) ∧
      VertexComplete G z (insert y (wheelSystemX x r)) ∧
      (∃ a ∈ wheelSystemA G y A₀ x r, G.Adj z a) := by
  have hdist := hws.inj
  have hxA₀ := hws.notMem_and_ne
  have hcond1 := hws.start
  have hcond2 := hws.exists_connectedSet
  have hcond3 := hws.not_vertexComplete
  have hzx := hws.adj
  have hA₀Ar : A₀ ⊆ wheelSystemA G z A₀ x r :=
    A₀_subset_wheelSystemA hframe (hncA₀ r hr1)
  have hyAr : ∀ w ∈ wheelSystemA G z A₀ x r, ¬ G.Adj y w :=
    fun w hw => hvanti w (Or.inl hw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hframe.nonempty, hframe.connectedSet, hyA₀, fun w hw => hyAr w (hA₀Ar hw)⟩
  · refine ⟨hr1, ?_, ?_, hcond1, ?_, ?_, ?_⟩
    · intro j hj k hk h
      exact hdist j (by omega) k (by omega) h
    · intro j hj
      exact ⟨(hxA₀ j (by omega)).1, (hyx j (by omega)).symm⟩
    · intro i h2 hir
      refine ⟨wheelSystemA G z A₀ x (i - 1),
        A₀_subset_wheelSystemA hframe (hncA₀ (i - 1) (by omega)),
        connectedSet_wheelSystemA hframe.nonempty, ?_, ?_, ?_⟩
      · obtain ⟨B, hA₀B, hBc, hbB, hBz, hBX⟩ := hcond2 i h2 (by omega)
        exact exists_adj_wheelSystemA_of_witness hA₀B hBc hBz hBX hbB
      · intro w hw
        exact hyAr w (wheelSystemA_mono (by omega) hw)
      · intro w hw
        exact wheelSystemA_no_complete hw
    · intro i h1 hir
      exact hcond3 i h1 (by omega)
    · intro j hj
      exact hyxadj j (by omega)
  · intro h
    simp only [Set.mem_insert_iff] at h
    rcases h with h | ⟨j, hj, hzj⟩
    · exact hyz h.symm
    · exact (hxA₀ j (by omega)).2 hzj.symm
  · intro w hw
    simp only [Set.mem_insert_iff] at hw
    rcases hw with rfl | ⟨j, hj, rfl⟩
    · exact hyzadj.symm
    · exact hzx j (by omega)
  · refine ⟨v, ?_, hvzadj.symm⟩
    refine mem_wheelSystemA_of_witness
      (B := wheelSystemA G z A₀ x r ∪ {v})
      (fun w hw => Or.inl (hA₀Ar hw)) ?_ ?_ ?_ (Or.inr rfl)
    · exact connectedSet_union_singleton
        (connectedSet_wheelSystemA hframe.nonempty) ⟨a₀, ha₀, hva₀⟩
    · intro w hw
      exact hvanti w hw
    · rintro w (hw | hw)
      · exact wheelSystemA_no_complete hw
      · have hw' : w = v := hw
        subst hw'
        intro hc
        exact hvb (hc b hbX)

/-- Let `G` be in `F₉` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Let `y` be outside `{z, x₀, …, x_s}`, complete to it, with a
neighbour in `A_s`. Then there is `r` with `1 ≤ r < s` such that `(y, A₀)` is a frame, `x₀, …, x_r`
is a wheel system for it, and `z` is outside `{y, x₀, …, x_r}`, complete to it, and has a neighbour
in the corresponding set `A_r`. -/
theorem exists_lower_height_configuration [Finite V] (G : SimpleGraph V) (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s)
    (y : V)
    (hy₁ : y ∉ insert z (wheelSystemX x s))
    (hy₂ : VertexComplete G y (insert z (wheelSystemX x s)))
    (hy₃ : ∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a) :
    ∃ r : ℕ, 1 ≤ r ∧ r < s ∧
      IsFrame G y A₀ ∧ IsWheelSystem G y A₀ x r ∧
      z ∉ insert y (wheelSystemX x r) ∧
      VertexComplete G z (insert y (wheelSystemX x r)) ∧
      (∃ a ∈ wheelSystemA G y A₀ x r, G.Adj z a) := by
  have := Fintype.ofFinite V
  classical
  have hcond1 := hws.start
  have hyz : y ≠ z := fun h => hy₁ (by rw [h]; exact Set.mem_insert _ _)
  have hyx : ∀ i ≤ s, y ≠ x i := fun i hi h =>
    hy₁ (Set.mem_insert_of_mem _ ⟨i, hi, h⟩)
  have hyzadj : G.Adj y z := hy₂ z (Set.mem_insert _ _)
  have hyxadj : ∀ i ≤ s, G.Adj y (x i) :=
    fun i hi => hy₂ (x i) (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
  have hyA₀ : y ∉ A₀ := fun h => hframe.not_adj y h hyzadj.symm
  have hncA₀ : ∀ i, 1 ≤ i → ∀ w ∈ A₀, ¬ VertexComplete G w (wheelSystemX x i) := by
    intro i hi w hw hc
    refine hcond1.2.2 w hw ?_
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact hc (x 0) ⟨0, by omega, rfl⟩
    · exact hc (x 1) ⟨1, hi, rfl⟩
  have hYdisj : ∀ w ∈ ({y} : Set V), w ∉ A₀ ∧ w ≠ z ∧ ∀ i ≤ s, w ≠ x i := by
    rintro w rfl
    exact ⟨hyA₀, hyz, hyx⟩
  have hYne : ({y} : Set V).Nonempty := ⟨y, rfl⟩
  have hYanti : AnticonnectedSet G ({y} : Set V) := fun a b => by
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    rw [hab]
  have hzY : VertexComplete G z ({y} : Set V) := by
    rintro w rfl; exact hyzadj.symm
  have hxY : ∀ i ≤ s, VertexComplete G (x i) ({y} : Set V) := by
    intro i hi; rintro w rfl; exact (hyxadj i hi).symm
  have hYAs : ∀ w ∈ ({y} : Set V), ∃ a ∈ wheelSystemA G z A₀ x s, G.Adj w a := by
    rintro w rfl; exact hy₃
  have hone : Set.Subsingleton
      {w ∈ ({y} : Set V) | VertexAnticomplete G w (wheelSystemA G z A₀ x 1)} := by
    intro p hp q hq
    exact hp.1.trans hq.1.symm
  have hnowheel : ¬ ∃ C : List V, IsWheel G C ({y} : Set V) := by
    rintro ⟨C', hC'⟩; exact hG.2.1 ⟨C', ({y} : Set V), hC'⟩
  obtain ⟨r, hr1, hrs, y', hy'Y, v, -, hvanti, hvzadj, ⟨a₀, ha₀, hva₀⟩, b, hbX, hvb⟩ :=
    exists_descent_vertex_of_no_wheel G hG.1 hbsp z A₀ hframe x s hws
      ({y} : Set V) hYdisj hYne hYanti hzY hxY hYAs hone hnowheel
  have hy'eq : y' = y := hy'Y
  rw [hy'eq] at hvanti
  exact ⟨r, hr1, hrs, lower_height_config_of_descent_vertex hframe hws hyz hyx
    hyzadj hyxadj hyA₀ hncA₀ hr1 hrs hvanti hvzadj ha₀ hva₀ hbX hvb⟩

end PaperLib.PerfectGraph
