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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedFromSkew
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Extending a wheel system with a hub

Let `(z, A₀)` be a frame and `x₀, …, x_s` a wheel system. If a nonempty anticonnected set `Y` is
complete to `z, x₀, …, x_s`, then the sequence extends to a longer wheel system with hub `Y`. In a
graph with no skew partition, every wheel system with such a set `Y` has one more term. We keep
adding terms until the last one is not `Y`-complete.

## Main results

* `exists_hub_wheelSystem_extension`: the extension

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `x₀, …, x_t` be a wheel system for a frame `(z, A₀)` in a graph with no skew partition, and
let some vertex other than `z` be complete to `X_t`. Then some vertex `v ∉ X_t` is adjacent to `z`,
is not `X_t`-complete, and has a neighbour in `A_t`. -/
private theorem exists_next_term {G : SimpleGraph V} (hno : ¬ AdmitsSkewPartition G) {z : V}
    {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t)
    {y : V} (hy : VertexComplete G y (wheelSystemX x t)) (hyz : y ≠ z) :
    ∃ v, G.Adj z v ∧ v ∉ wheelSystemX x t ∧ (∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a) ∧
      ¬ VertexComplete G v (wheelSystemX x t) := by
  have hA₀ := hws.subset_wheelSystemA_of_one_le hframe hws.one_le
  have hz := hws.vertexComplete_z_wheelSystemX le_rfl
  have hX : (wheelSystemX x t).Nonempty := ⟨_, self_mem_wheelSystemX x le_rfl⟩
  -- The set `W` of vertices outside `X_t` that are not `X_t`-complete is connected and contains
  -- `A_t`.
  let N : Set V := {c | VertexComplete G c (wheelSystemX x t)}
  have hNX : G.IsCompleteBetween N (wheelSystemX x t) := fun c hc _ hj => hc _ hj
  have hW := connectedSet_compl_union_of_complete hno ⟨z, hz⟩ hX hNX
  have hAW : wheelSystemA G z A₀ x t ⊆ (N ∪ wheelSystemX x t)ᶜ := by
    rintro a ha (h | ⟨j, hj, rfl⟩)
    exacts [wheelSystemA_no_complete ha h, hws.term_notMem_wheelSystemA hj ha]
  obtain ⟨a, ha⟩ := hframe.nonempty.mono hA₀
  obtain ⟨b, hb, hzb⟩ := exists_adj_compl_union_of_complete hno ⟨z, hz, y, hy, hyz.symm⟩ hX hNX
    ⟨a, hAW ha⟩ hz
  -- Some edge of `W` leaves `A_t`. Its end outside `A_t` is adjacent to `z`, since otherwise it
  -- could be added to `A_t`.
  obtain ⟨c, -, hc, v, hvW, hv, hcv⟩ := (hW.reachableIn subset_rfl (hAW ha)
    hb).exists_adj_of_mem_of_notMem ha fun h => wheelSystemA_no_nbr h hzb
  obtain ⟨hvnc, hvX⟩ := not_or.mp hvW
  exact ⟨v, by_contra fun h => hv (hframe.mem_wheelSystemA_of_nbr hA₀ subset_rfl h hvnc
    ⟨c, hc, hcv.symm⟩), hvX, ⟨c, hc, hcv.symm⟩, hvnc⟩

/-- Let `G` be in `F₈` with no balanced skew partition, let `(z, A₀)` be a frame, and let `x₀, …,
x_s` be a wheel system for it. Let `Y` be a nonempty anticonnected set, disjoint from `A₀`, such
that `z, x₀, …, x_s` are `Y`-complete. Then there is a sequence `x_{s+1}, …, x_{t+1}` with `t ≥ s`
such that `x₀, …, x_{t+1}` is a wheel system for `(z, A₀)` with hub `Y`. This is statement 22.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_hub_wheelSystem_extension [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s)
    (Y : Set V) (hYA₀ : ∀ y ∈ Y, y ∉ A₀) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : VertexComplete G z Y) (hxY : ∀ i ≤ s, VertexComplete G (x i) Y) :
    ∃ (x' : ℕ → V) (t : ℕ), s ≤ t ∧ (∀ i ≤ s, x' i = x i) ∧
      IsHubForWheelSystem G z A₀ x' (t + 1) Y := by
  have hYz : ∀ y ∈ Y, y ≠ z := fun y hy h => G.irrefl (h ▸ hzY y hy)
  induction hn : Nat.card V - s using Nat.strong_induction_on generalizing x s with
  | _ n ih =>
  have hcard : s + 1 ≤ Nat.card V := by
    simpa using Nat.card_le_card_of_injective (fun j : Fin (s + 1) => x j)
      fun a b hab => Fin.ext (hws.inj a (by omega) b (by omega) hab)
  obtain ⟨y, hy⟩ := id hYne
  obtain ⟨v, hzv, hvX, hvA, hvnc⟩ := exists_next_term
    (fun h => hbsp (admitsBalancedSkewPartition_of_admitsSkewPartition G hG.toInF6 h)) hframe hws
    (y := y) (by rintro _ ⟨j, hj, rfl⟩; exact (hxY j hj y hy).symm) (hYz y hy)
  have hx' : ∀ i ≤ s, Function.update x (s + 1) v i = x i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hv : Function.update x (s + 1) v (s + 1) = v := Function.update_self ..
  have hws' : IsWheelSystem G z A₀ (Function.update x (s + 1) v) (s + 1) := by
    refine (hws.congr hx').extend rfl ?_ ?_ ?_ ?_ <;> rw [hv]
    · exact hzv
    · rwa [wheelSystemX_congr hx' le_rfl]
    · rwa [wheelSystemA_congr hx' le_rfl]
    · rwa [wheelSystemX_congr hx' le_rfl]
  by_cases hvY : VertexComplete G v Y
  · obtain ⟨x'', t, hst, hx'', hhub⟩ := ih _ (by omega) _ (s + 1) hws' (fun i hi => by
      rcases hi.lt_or_eq with h | rfl
      · rw [hx' i (by omega)]; exact hxY i (by omega)
      · rwa [hv]) rfl
    exact ⟨x'', t, by omega, fun i hi => (hx'' i (by omega)).trans (hx' i hi), hhub⟩
  · exact ⟨_, s, le_rfl, hx', ⟨hws', hYne, hYanti, fun i hi => by
      rw [hx' i (by omega)]; exact hxY i (by omega), by rwa [hv]⟩,
      fun y hy => ⟨hYA₀ y hy, hYz y hy⟩, hzY⟩

end PaperLib.PerfectGraph
