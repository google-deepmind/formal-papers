module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingFactor

import PaperLib.Combinatorics.EdgeColoring.ClosedAlternatingCross
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases

/-!
# Multi-Cycle Factor Reduction in Connected Closed-Alternating Multigraphs

This module proves the multi-cycle factor reduction theorem for connected closed-alternating
2-edge-colored loopless multigraphs:

- Given any alternating cycle factor `{Cᵢ}` of size `k ≥ 2` in a connected closed-alternating
  loopless multigraph `(G, c)`, connectivity yields a cross-edge `e₀` between two distinct cycles
  `Cₐ` and `C_b`. Extending `e₀` by one opposite-colored cycle edge at each endpoint forms an
  alternating `3`-path `P₀`, which closes into an alternating `4`-cycle `D₀`.
- Exhaustive analysis of the cycle memberships and subscript halves of the two interior vertices of
  `D₀` merges `2`, `3`, or `4` cycles of `{Cᵢ}` via
  `Graph.IsAlternatingCycleFactor.exists_lt_of_pathRing`, producing an alternating cycle factor of
  strictly smaller size `k' < k`.

## Main declarations

- `Graph.IsClosedAlternating.exists_smaller_cycleFactor_of_two_le`: strictly reduces the cycle
  count of any alternating cycle factor with `2 ≤ k` cycles in a connected closed-alternating
  loopless multigraph.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v

namespace Graph

section MultiCycleReduction

variable {α : Type u} {β : Type v}

private lemma merge_two_chord_cycle {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {i j : Fin k} (hij : i ≠ j)
    {bi bj : Bool} {u v : α} (hu : u ∈ (C i).cycleHalf bi) (hv : v ∈ (C i).cycleHalf bi)
    (huv : u ≠ v) {e_ch : β} (he_ch : G.IsLink e_ch u v)
    (hcross₁ : ∀ w₁ ∈ (C i).cycleHalf (!bi), ∀ w₂ ∈ (C j).cycleHalf bj,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = c ⟨e_ch, he_ch.edge_mem⟩)
    (hcross₂ : ∀ w₁ ∈ (C i).cycleHalf (!bi), ∀ w₂ ∈ (C j).cycleHalf (!bj),
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = c ⟨e_ch, he_ch.edge_mem⟩) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  let δ := c ⟨e_ch, he_ch.edge_mem⟩
  obtain ⟨hF_cyc, _, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨a₀, b₀, S₀, hp₀, ha₀, hb₀, hS₀_ap, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    (hF_cyc i).exists_spanningPath_of_cycleHalf_chord bi hu hv huv he_ch
  obtain ⟨a₁, b₁, S₁, hp₁, ha₁, hb₁, hS₁_ap, hS₁_vset, hS₁_fc, hS₁_lc⟩ :=
    (hF_cyc j).exists_spanningPath_cycleHalf bj δ.flip
  let idx : Fin 2 → Fin k | 0 => i | 1 => j
  have hidx : Function.Injective idx := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx]
  let a : Fin 2 → α | 0 => a₀ | 1 => a₁
  let b : Fin 2 → α | 0 => b₀ | 1 => b₁
  let S : ∀ t : Fin 2, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁
  have hp : ∀ t : Fin 2, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁
  refine hF.exists_lt_of_pathRing (by decide : 2 ≤ 2) idx hidx δ.flip a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap])
    (fun t ↦ by fin_cases t; exacts [hS₀_vset, hS₁_vset])
    (fun t ↦ by fin_cases t; exacts [hS₀_fc, hS₁_fc])
    (fun t ↦ by fin_cases t; exacts [hS₀_lc, hS₁_lc]) ?_
  intro t
  fin_cases t
  · obtain ⟨g, hg, hcg⟩ := hcross₁ b₀ hb₀ a₁ ha₁
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hcross₂ a₀ ha₀ b₁ hb₁
    exact ⟨g, hg.symm,
      (congrArg c (Subtype.ext rfl)).trans (hcg.trans (EdgeColor.flip_flip δ).symm)⟩

private lemma merge_two_double_chord {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {i j : Fin k} (hij : i ≠ j) {δ : EdgeColor}
    {bi bj : Bool} {u₁ v₁ u₂ v₂ : α}
    (hu₁ : u₁ ∈ (C i).cycleHalf (!bi)) (hv₁ : v₁ ∈ (C i).cycleHalf (!bi)) (hne₁ : u₁ ≠ v₁)
    {e₁ : β} (he₁ : G.IsLink e₁ u₁ v₁) (hc₁ : c ⟨e₁, he₁.edge_mem⟩ = δ)
    (hu₂ : u₂ ∈ (C j).cycleHalf (!bj)) (hv₂ : v₂ ∈ (C j).cycleHalf (!bj)) (hne₂ : u₂ ≠ v₂)
    {e₂ : β} (he₂ : G.IsLink e₂ u₂ v₂) (hc₂ : c ⟨e₂, he₂.edge_mem⟩ = δ)
    (hcross : ∀ w₁ ∈ (C i).cycleHalf bi, ∀ w₂ ∈ (C j).cycleHalf bj,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, _, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨a₀, b₀, S₀, hp₀, ha₀, hb₀, hS₀_ap, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    (hF_cyc i).exists_spanningPath_of_cycleHalf_chord (!bi) hu₁ hv₁ hne₁ he₁
  obtain ⟨a₁, b₁, S₁, hp₁, ha₁, hb₁, hS₁_ap, hS₁_vset, hS₁_fc, hS₁_lc⟩ :=
    (hF_cyc j).exists_spanningPath_of_cycleHalf_chord (!bj) hu₂ hv₂ hne₂ he₂
  simp only [Bool.not_not] at ha₀ hb₀ ha₁ hb₁
  let idx : Fin 2 → Fin k | 0 => i | 1 => j
  have hidx : Function.Injective idx := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx]
  let a : Fin 2 → α | 0 => a₀ | 1 => a₁
  let b : Fin 2 → α | 0 => b₀ | 1 => b₁
  let S : ∀ t : Fin 2, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁
  have hp : ∀ t : Fin 2, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁
  refine hF.exists_lt_of_pathRing (by decide : 2 ≤ 2) idx hidx δ.flip a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap])
    (fun t ↦ by fin_cases t; exacts [hS₀_vset, hS₁_vset])
    (fun t ↦ by
      fin_cases t
      · exact hS₀_fc.trans (congrArg EdgeColor.flip hc₁)
      · exact hS₁_fc.trans (congrArg EdgeColor.flip hc₂))
    (fun t ↦ by
      fin_cases t
      · exact hS₀_lc.trans (congrArg EdgeColor.flip hc₁)
      · exact hS₁_lc.trans (congrArg EdgeColor.flip hc₂)) ?_
  intro t
  fin_cases t
  · obtain ⟨g, hg, hcg⟩ := hcross b₀ hb₀ a₁ ha₁
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hcross a₀ ha₀ b₁ hb₁
    exact ⟨g, hg.symm,
      (congrArg c (Subtype.ext rfl)).trans (hcg.trans (EdgeColor.flip_flip δ).symm)⟩

private lemma merge_three_cycles {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {i₀ i₁ i₂ : Fin k}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (b₀ b₁ b₂ : Bool) (δ : EdgeColor)
    (hc01 : ∀ w₁ ∈ (C i₀).cycleHalf (!b₀), ∀ w₂ ∈ (C i₁).cycleHalf b₁,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ)
    (hc12 : ∀ w₁ ∈ (C i₁).cycleHalf (!b₁), ∀ w₂ ∈ (C i₂).cycleHalf b₂,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ)
    (hc20 : ∀ w₁ ∈ (C i₂).cycleHalf (!b₂), ∀ w₂ ∈ (C i₀).cycleHalf b₀,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, _, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨a₀, end₀, S₀, hp₀, ha₀, hend₀, hS₀_ap, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    (hF_cyc i₀).exists_spanningPath_cycleHalf b₀ δ.flip
  obtain ⟨a₁, end₁, S₁, hp₁, ha₁, hend₁, hS₁_ap, hS₁_vset, hS₁_fc, hS₁_lc⟩ :=
    (hF_cyc i₁).exists_spanningPath_cycleHalf b₁ δ.flip
  obtain ⟨a₂, end₂, S₂, hp₂, ha₂, hend₂, hS₂_ap, hS₂_vset, hS₂_fc, hS₂_lc⟩ :=
    (hF_cyc i₂).exists_spanningPath_cycleHalf b₂ δ.flip
  let idx : Fin 3 → Fin k | 0 => i₀ | 1 => i₁ | 2 => i₂
  have hidx : Function.Injective idx := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx, eq_comm]
  let a : Fin 3 → α | 0 => a₀ | 1 => a₁ | 2 => a₂
  let b : Fin 3 → α | 0 => end₀ | 1 => end₁ | 2 => end₂
  let S : ∀ t : Fin 3, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁ | 2 => S₂
  have hp : ∀ t : Fin 3, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁ | 2 => hp₂
  refine hF.exists_lt_of_pathRing (by decide : 2 ≤ 3) idx hidx δ.flip a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap, hS₂_ap])
    (fun t ↦ by fin_cases t; exacts [hS₀_vset, hS₁_vset, hS₂_vset])
    (fun t ↦ by fin_cases t; exacts [hS₀_fc, hS₁_fc, hS₂_fc])
    (fun t ↦ by fin_cases t; exacts [hS₀_lc, hS₁_lc, hS₂_lc]) ?_
  intro t
  fin_cases t
  · obtain ⟨g, hg, hcg⟩ := hc01 end₀ hend₀ a₁ ha₁
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc12 end₁ hend₁ a₂ ha₂
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc20 end₂ hend₂ a₀ ha₀
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩

private lemma merge_three_chord_cycles {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {i₀ i₁ i₂ : Fin k}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (b₀ b₁ b₂ : Bool) {u v : α}
    (hu : u ∈ (C i₀).cycleHalf (!b₀)) (hv : v ∈ (C i₀).cycleHalf (!b₀)) (huv : u ≠ v)
    {e_ch : β} (he_ch : G.IsLink e_ch u v)
    (hc01 : ∀ w₁ ∈ (C i₀).cycleHalf b₀, ∀ w₂ ∈ (C i₁).cycleHalf b₁,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = c ⟨e_ch, he_ch.edge_mem⟩)
    (hc12 : ∀ w₁ ∈ (C i₁).cycleHalf (!b₁), ∀ w₂ ∈ (C i₂).cycleHalf b₂,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = c ⟨e_ch, he_ch.edge_mem⟩)
    (hc20 : ∀ w₁ ∈ (C i₂).cycleHalf (!b₂), ∀ w₂ ∈ (C i₀).cycleHalf b₀,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = c ⟨e_ch, he_ch.edge_mem⟩) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  let δ := c ⟨e_ch, he_ch.edge_mem⟩
  obtain ⟨hF_cyc, _, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨a₀, end₀, S₀, hp₀, ha₀, hend₀, hS₀_ap, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    (hF_cyc i₀).exists_spanningPath_of_cycleHalf_chord (!b₀) hu hv huv he_ch
  simp only [Bool.not_not] at ha₀ hend₀
  obtain ⟨a₁, end₁, S₁, hp₁, ha₁, hend₁, hS₁_ap, hS₁_vset, hS₁_fc, hS₁_lc⟩ :=
    (hF_cyc i₁).exists_spanningPath_cycleHalf b₁ δ.flip
  obtain ⟨a₂, end₂, S₂, hp₂, ha₂, hend₂, hS₂_ap, hS₂_vset, hS₂_fc, hS₂_lc⟩ :=
    (hF_cyc i₂).exists_spanningPath_cycleHalf b₂ δ.flip
  let idx : Fin 3 → Fin k | 0 => i₀ | 1 => i₁ | 2 => i₂
  have hidx : Function.Injective idx := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx, eq_comm]
  let a : Fin 3 → α | 0 => a₀ | 1 => a₁ | 2 => a₂
  let b : Fin 3 → α | 0 => end₀ | 1 => end₁ | 2 => end₂
  let S : ∀ t : Fin 3, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁ | 2 => S₂
  have hp : ∀ t : Fin 3, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁ | 2 => hp₂
  refine hF.exists_lt_of_pathRing (by decide : 2 ≤ 3) idx hidx δ.flip a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap, hS₂_ap])
    (fun t ↦ by fin_cases t; exacts [hS₀_vset, hS₁_vset, hS₂_vset])
    (fun t ↦ by fin_cases t; exacts [hS₀_fc, hS₁_fc, hS₂_fc])
    (fun t ↦ by fin_cases t; exacts [hS₀_lc, hS₁_lc, hS₂_lc]) ?_
  intro t
  fin_cases t
  · obtain ⟨g, hg, hcg⟩ := hc01 end₀ hend₀ a₁ ha₁
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc12 end₁ hend₁ a₂ ha₂
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc20 end₂ hend₂ a₀ ha₀
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩

private lemma merge_four_cycles {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {i₀ i₁ i₂ i₃ : Fin k}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (b₀ b₁ b₂ b₃ : Bool) (δ : EdgeColor)
    (hc01 : ∀ w₁ ∈ (C i₀).cycleHalf (!b₀), ∀ w₂ ∈ (C i₁).cycleHalf b₁,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ)
    (hc12 : ∀ w₁ ∈ (C i₁).cycleHalf (!b₁), ∀ w₂ ∈ (C i₂).cycleHalf b₂,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ)
    (hc23 : ∀ w₁ ∈ (C i₂).cycleHalf (!b₂), ∀ w₂ ∈ (C i₃).cycleHalf b₃,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ)
    (hc30 : ∀ w₁ ∈ (C i₃).cycleHalf (!b₃), ∀ w₂ ∈ (C i₀).cycleHalf b₀,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = δ) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, _, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨a₀, end₀, S₀, hp₀, ha₀, hend₀, hS₀_ap, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    (hF_cyc i₀).exists_spanningPath_cycleHalf b₀ δ.flip
  obtain ⟨a₁, end₁, S₁, hp₁, ha₁, hend₁, hS₁_ap, hS₁_vset, hS₁_fc, hS₁_lc⟩ :=
    (hF_cyc i₁).exists_spanningPath_cycleHalf b₁ δ.flip
  obtain ⟨a₂, end₂, S₂, hp₂, ha₂, hend₂, hS₂_ap, hS₂_vset, hS₂_fc, hS₂_lc⟩ :=
    (hF_cyc i₂).exists_spanningPath_cycleHalf b₂ δ.flip
  obtain ⟨a₃, end₃, S₃, hp₃, ha₃, hend₃, hS₃_ap, hS₃_vset, hS₃_fc, hS₃_lc⟩ :=
    (hF_cyc i₃).exists_spanningPath_cycleHalf b₃ δ.flip
  let idx : Fin 4 → Fin k | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃
  have hidx : Function.Injective idx := by
    intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx, eq_comm]
  let a : Fin 4 → α | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
  let b : Fin 4 → α | 0 => end₀ | 1 => end₁ | 2 => end₂ | 3 => end₃
  let S : ∀ t : Fin 4, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁ | 2 => S₂ | 3 => S₃
  have hp : ∀ t : Fin 4, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁ | 2 => hp₂ | 3 => hp₃
  refine hF.exists_lt_of_pathRing (by decide : 2 ≤ 4) idx hidx δ.flip a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap, hS₂_ap, hS₃_ap])
    (fun t ↦ by fin_cases t; exacts [hS₀_vset, hS₁_vset, hS₂_vset, hS₃_vset])
    (fun t ↦ by fin_cases t; exacts [hS₀_fc, hS₁_fc, hS₂_fc, hS₃_fc])
    (fun t ↦ by fin_cases t; exacts [hS₀_lc, hS₁_lc, hS₂_lc, hS₃_lc]) ?_
  intro t
  fin_cases t
  · obtain ⟨g, hg, hcg⟩ := hc01 end₀ hend₀ a₁ ha₁
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc12 end₁ hend₁ a₂ ha₂
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc23 end₂ hend₂ a₃ ha₃
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩
  · obtain ⟨g, hg, hcg⟩ := hc30 end₃ hend₃ a₀ ha₀
    exact ⟨g, hg, hcg.trans (EdgeColor.flip_flip δ).symm⟩

private lemma exists_cycle_neighbor_color {G : Graph α β} {c : G.TwoEdgeColoring}
    {z w : α} {C : G.Walk z z} (hC : C.IsAlternatingCycle c) {b : Bool}
    (hw : w ∈ C.cycleHalf b) (δ : EdgeColor) :
    ∃ w' ∈ C.cycleHalf (!b), ∃ (e : β) (he : G.IsLink e w w'), c ⟨e, he.edge_mem⟩ = δ := by
  have hex_i : ∃ i : ℤ, (Even i ↔ b = false) ∧ C.cycVert i = w := by
    cases b
    · obtain ⟨i, hi, h⟩ := (C.mem_oddSubscriptSet_iff_cycVert hC w).mp hw
      exact ⟨i, by simp [hi], h⟩
    · obtain ⟨i, hi, h⟩ := (C.mem_evenSubscriptSet_iff_cycVert hC w).mp hw
      exact ⟨i, by simp [Int.not_even_iff_odd.mpr hi], h⟩
  obtain ⟨i, hi_par, rfl⟩ := hex_i
  have hl_pos := C.isLink_cycEdge hC.isCycle.not_nil i
  have hl_neg := (C.isLink_cycEdge hC.isCycle.not_nil (i - 1)).symm
  have hmem_pos : C.cycVert (i + 1) ∈ C.cycleHalf (!b) := by
    cases b
    · have hi_ev : Even i := by simpa using hi_par
      exact (C.mem_evenSubscriptSet_iff_cycVert hC _).mpr ⟨i + 1, hi_ev.add_one, rfl⟩
    · have hi_odd : Odd i := Int.not_even_iff_odd.mp (by simpa using hi_par)
      exact (C.mem_oddSubscriptSet_iff_cycVert hC _).mpr ⟨i + 1, hi_odd.add_odd odd_one, rfl⟩
  have hmem_neg : C.cycVert (i - 1) ∈ C.cycleHalf (!b) := by
    cases b
    · have hi_ev : Even i := by simpa using hi_par
      exact (C.mem_evenSubscriptSet_iff_cycVert hC _).mpr
        ⟨i - 1, Even.sub_odd hi_ev odd_one, rfl⟩
    · have hi_odd : Odd i := Int.not_even_iff_odd.mp (by simpa using hi_par)
      exact (C.mem_oddSubscriptSet_iff_cycVert hC _).mpr
        ⟨i - 1, Odd.sub_odd hi_odd odd_one, rfl⟩
  by_cases hc : c ⟨C.cycEdge hC.isCycle.not_nil i, hl_pos.edge_mem⟩ = δ
  · exact ⟨C.cycVert (i + 1), hmem_pos, C.cycEdge hC.isCycle.not_nil i, hl_pos, hc⟩
  · have hc_neg : c ⟨C.cycEdge hC.isCycle.not_nil (i - 1),
        (C.isLink_cycEdge hC.isCycle.not_nil (i - 1)).edge_mem⟩ = δ := by
      have h1 := C.color_cycEdge hC i
      have h2 := C.color_cycEdge hC (i - 1)
      have hpar : Even (i - 1) ↔ ¬ Even i := by
        rcases Int.even_or_odd i with h | h
        · simp [h, Int.not_even_iff_odd.mpr (Even.sub_odd h odd_one)]
        · simp [Int.not_even_iff_odd.mpr h, Odd.sub_odd h odd_one]
      rw [h1] at hc
      rw [h2]
      by_cases hev : Even i
      · simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip] at hc
        have hn : ¬ Even (i - 1) := fun h ↦ (hpar.mp h) hev
        simp [hn, hc]
      · simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip] at hc
        simp [hpar.mpr hev, EdgeColor.flip_injective hc]
    have hl_neg' : G.IsLink (C.cycEdge hC.isCycle.not_nil (i - 1))
        (C.cycVert i) (C.cycVert (i - 1)) :=
      by simpa [sub_add_cancel] using hl_neg
    exact ⟨C.cycVert (i - 1), hmem_neg, C.cycEdge hC.isCycle.not_nil (i - 1), hl_neg',
      (congrArg c (Subtype.ext rfl)).trans hc_neg⟩

private lemma merge_three_via_dominator {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C)
    (hno_all : ∀ i j : Fin k, i ≠ j → ¬ G.HasAlternatingCycleMerge c (C i) (C j))
    {d r s : Fin k} (hdr : d ≠ r) (hds : d ≠ s) (hrs : r ≠ s)
    {bd br bs : Bool} {zr zd zs : α}
    (hzr : zr ∈ (C r).cycleHalf br) (hzd : zd ∈ (C d).cycleHalf bd)
    (hzs : zs ∈ (C s).cycleHalf bs) (δ : EdgeColor)
    (hdr₁ : ∀ wd ∈ (C d).cycleHalf bd, ∀ wr ∈ (C r).cycleHalf br,
      ∃ (e : β) (he : G.IsLink e wd wr), c ⟨e, he.edge_mem⟩ = δ)
    (hdr₂ : ∀ wd ∈ (C d).cycleHalf bd, ∀ wr ∈ (C r).cycleHalf (!br),
      ∃ (e : β) (he : G.IsLink e wd wr), c ⟨e, he.edge_mem⟩ = δ)
    (hds_flip : ∀ wd ∈ (C d).cycleHalf bd, ∀ ws ∈ (C s).cycleHalf bs,
      ∃ (e : β) (he : G.IsLink e wd ws), c ⟨e, he.edge_mem⟩ = δ.flip)
    (hds₁ : ∀ wd ∈ (C d).cycleHalf (!bd), ∀ ws ∈ (C s).cycleHalf bs,
      ∃ (e : β) (he : G.IsLink e wd ws), c ⟨e, he.edge_mem⟩ = δ)
    (hds₂ : ∀ wd ∈ (C d).cycleHalf (!bd), ∀ ws ∈ (C s).cycleHalf (!bs),
      ∃ (e : β) (he : G.IsLink e wd ws), c ⟨e, he.edge_mem⟩ = δ) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ t : Fin k', G.Walk (x' t) (x' t)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, hF_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  obtain ⟨zs', hzs', e₃, he₃, hce₃⟩ := exists_cycle_neighbor_color (hF_cyc s) hzs δ
  obtain ⟨e₁, he₁, hce₁⟩ := hdr₁ zd hzd zr hzr
  obtain ⟨e₂, he₂, hce₂⟩ := hds_flip zd hzd zs hzs
  have hzr_V : zr ∈ (C r).vertexSet :=
    (C r).cycleHalf_union_not (hF_cyc r) br ▸ Set.mem_union_left _ hzr
  have hzd_V : zd ∈ (C d).vertexSet :=
    (C d).cycleHalf_union_not (hF_cyc d) bd ▸ Set.mem_union_left _ hzd
  have hzs_V : zs ∈ (C s).vertexSet :=
    (C s).cycleHalf_union_not (hF_cyc s) bs ▸ Set.mem_union_left _ hzs
  have hzs'_V : zs' ∈ (C s).vertexSet :=
    (C s).cycleHalf_union_not (hF_cyc s) bs ▸ Set.mem_union_right _ hzs'
  have hne_s : zs ≠ zs' := fun h ↦
    Set.disjoint_left.mp ((C s).disjoint_cycleHalf_not (hF_cyc s) bs) hzs (h ▸ hzs')
  obtain ⟨g₀, hg₀⟩ := hca.exists_isLink_of_three_edges he₁.symm he₂ he₃
    (fun h ↦ Set.disjoint_left.mp (hF_disj r d hdr.symm) hzr_V (h ▸ hzd_V))
    (fun h ↦ Set.disjoint_left.mp (hF_disj r s hrs) hzr_V (h ▸ hzs_V))
    (fun h ↦ Set.disjoint_left.mp (hF_disj r s hrs) hzr_V (h ▸ hzs'_V))
    (fun h ↦ Set.disjoint_left.mp (hF_disj d s hds) hzd_V (h ▸ hzs_V))
    (fun h ↦ Set.disjoint_left.mp (hF_disj d s hds) hzd_V (h ▸ hzs'_V))
    hne_s
    (by have h1 : c ⟨e₁, he₁.symm.edge_mem⟩ = δ := (congrArg c (Subtype.ext rfl)).trans hce₁
        rw [h1, hce₂]; exact EdgeColor.self_ne_flip δ)
    (by rw [hce₂, hce₃]; exact EdgeColor.flip_ne_self δ)
  have hrs_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc r) (hF_cyc s)
    (hF_disj r s hrs) (hno_all r s hrs) hzr hzs' hg₀
  rcases EdgeColor.eq_or_eq_flip (c ⟨g₀, hg₀.edge_mem⟩) δ with hcg₀ | hcg₀
  · exact merge_three_cycles hF hrs hdr.symm hds.symm (!br) (!bs) (!bd) δ
      (fun w₁ hw₁ w₂ hw₂ ↦ by
        simpa [hcg₀] using hrs_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
      (fun w₁ hw₁ w₂ hw₂ ↦ by
        obtain ⟨g, hg, hcg⟩ := hds₁ w₂ hw₂ w₁ (by simpa using hw₁)
        exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans hcg⟩)
      (fun w₁ hw₁ w₂ hw₂ ↦ hdr₂ w₁ (by simpa using hw₁) w₂ hw₂)
  · exact merge_three_cycles hF hrs hdr.symm hds.symm br bs (!bd) δ
      (fun w₁ hw₁ w₂ hw₂ ↦ by
        obtain ⟨g, hg, hcg⟩ := hrs_blk.2 w₁ hw₁ w₂ (by simpa using hw₂) |>.1
        exact ⟨g, hg, hcg.trans (by rw [hcg₀, EdgeColor.flip_flip])⟩)
      (fun w₁ hw₁ w₂ hw₂ ↦ by
        obtain ⟨g, hg, hcg⟩ := hds₂ w₂ hw₂ w₁ hw₁
        exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans hcg⟩)
      (fun w₁ hw₁ w₂ hw₂ ↦ hdr₁ w₁ (by simpa using hw₁) w₂ hw₂)

private lemma exists_cross_edge_of_connected {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    (hk : 2 ≤ k) {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hconn : G.Connected) (hF : G.IsAlternatingCycleFactor c x C) :
    ∃ (a b : Fin k), a ≠ b ∧ ∃ (x₀ : α), x₀ ∈ (C a).vertexSet ∧
      ∃ (y₀ : α), y₀ ∈ (C b).vertexSet ∧ ∃ e₀ : β, G.IsLink e₀ x₀ y₀ := by
  obtain ⟨_, hF_disj, hF_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hx₀ : x i₀ ∈ V(G) := hF_cov ▸ Set.mem_iUnion.mpr ⟨i₀, (C i₀).start_mem_vertexSet⟩
  have hx₁ : x i₁ ∈ V(G) := hF_cov ▸ Set.mem_iUnion.mpr ⟨i₁, (C i₁).start_mem_vertexSet⟩
  obtain ⟨-, ⟨W⟩⟩ := reachable_def.mp (hconn.reachable hx₀ hx₁)
  have hwalk : ∀ {u v : α} (p : G.Walk u v) (i j : Fin k),
      u ∈ (C i).vertexSet → v ∈ (C j).vertexSet → i ≠ j →
      ∃ (a b : Fin k), a ≠ b ∧ ∃ x₀ ∈ (C a).vertexSet,
        ∃ y₀ ∈ (C b).vertexSet, ∃ e₀ : β, G.IsLink e₀ x₀ y₀ := by
    intro u v p
    induction p with
    | nil =>
        intro i j hu hv hij
        exact (Set.disjoint_left.mp (hF_disj i j hij) hu hv).elim
    | @cons w₁ w₂ w₃ e he q ih =>
        intro i j hw₁ hw₃ hij
        have hw₂_G : w₂ ∈ V(G) := he.right_mem
        rw [← hF_cov, Set.mem_iUnion] at hw₂_G
        obtain ⟨t, hw₂_t⟩ := hw₂_G
        by_cases hit : i = t
        · subst hit; exact ih i j hw₂_t hw₃ hij
        · exact ⟨i, t, hit, w₁, hw₁, w₂, hw₂_t, e, he⟩
  exact hwalk W i₀ i₁ (C i₀).start_mem_vertexSet (C i₁).start_mem_vertexSet (by simp [i₀, i₁])

private lemma exists_closing_fourCycle_of_crossEdge {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) {a b : Fin k} (hab : a ≠ b)
    (hno_ab : ¬ G.HasAlternatingCycleMerge c (C a) (C b))
    {ba bb : Bool} {x₀ y₀ : α} (hx₀ : x₀ ∈ (C a).cycleHalf ba) (hy₀ : y₀ ∈ (C b).cycleHalf bb)
    {e₀ : β} (he₀ : G.IsLink e₀ x₀ y₀) :
    let γ := c ⟨e₀, he₀.edge_mem⟩
    ∃ (xm1 ym1 u v : α) (f₀ f₁ f₂ : β)
      (hf₀ : G.IsLink f₀ xm1 u) (hf₁ : G.IsLink f₁ u v) (hf₂ : G.IsLink f₂ v ym1),
      xm1 ∈ (C a).cycleHalf (!ba) ∧ ym1 ∈ (C b).cycleHalf (!bb) ∧
        c ⟨f₀, hf₀.edge_mem⟩ = γ ∧ c ⟨f₁, hf₁.edge_mem⟩ = γ.flip ∧
        c ⟨f₂, hf₂.edge_mem⟩ = γ := by
  obtain ⟨hF_cyc, hF_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
  obtain ⟨xm1, hxm1, ea, hea, hcea⟩ := exists_cycle_neighbor_color (hF_cyc a) hx₀ γ.flip
  obtain ⟨ym1, hym1, eb, heb, hceb⟩ := exists_cycle_neighbor_color (hF_cyc b) hy₀ γ.flip
  have hx₀_V : x₀ ∈ (C a).vertexSet :=
    (C a).cycleHalf_union_not (hF_cyc a) ba ▸ Set.mem_union_left _ hx₀
  have hy₀_V : y₀ ∈ (C b).vertexSet :=
    (C b).cycleHalf_union_not (hF_cyc b) bb ▸ Set.mem_union_left _ hy₀
  have hxm1_V : xm1 ∈ (C a).vertexSet :=
    (C a).cycleHalf_union_not (hF_cyc a) ba ▸ Set.mem_union_right _ hxm1
  have hym1_V : ym1 ∈ (C b).vertexSet :=
    (C b).cycleHalf_union_not (hF_cyc b) bb ▸ Set.mem_union_right _ hym1
  let P₀ : G.Walk xm1 ym1 := Walk.cons ea hea.symm (Walk.cons e₀ he₀ (Walk.cons eb heb .nil))
  have hP₀_ap : P₀.IsAlternatingPath c := by
    refine (Walk.isAlternatingPath_def P₀ c).mpr ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      have hne_xa : xm1 ≠ x₀ := fun h ↦
        Set.disjoint_left.mp ((C a).disjoint_cycleHalf_not (hF_cyc a) ba) (h ▸ hx₀) hxm1
      have hne_yb : y₀ ≠ ym1 := fun h ↦
        Set.disjoint_left.mp ((C b).disjoint_cycleHalf_not (hF_cyc b) bb) hy₀ (h ▸ hym1)
      have hcross_ne : ∀ z₁ ∈ (C a).vertexSet, ∀ z₂ ∈ (C b).vertexSet, z₁ ≠ z₂ :=
        fun z₁ hz₁ z₂ hz₂ h ↦ Set.disjoint_left.mp (hF_disj a b hab) hz₁ (h ▸ hz₂)
      simp [P₀, hne_xa, hne_yb, hcross_ne xm1 hxm1_V y₀ hy₀_V,
        hcross_ne xm1 hxm1_V ym1 hym1_V, hcross_ne x₀ hx₀_V y₀ hy₀_V,
        hcross_ne x₀ hx₀_V ym1 hym1_V]
    · simp only [P₀, Walk.isAlternating_cons, Walk.firstColor_cons, Walk.isAlternating_nil,
        Walk.not_nil_cons, not_false_eq_true, Walk.nil_nil, not_true_eq_false,
        IsEmpty.forall_iff, forall_true_left, and_true]
      have hcea' : c ⟨ea, hea.symm.edge_mem⟩ = γ.flip :=
        (congrArg c (Subtype.ext rfl)).trans hcea
      rw [hcea', hceb]
      exact ⟨EdgeColor.flip_ne_self γ, EdgeColor.self_ne_flip γ⟩
  obtain ⟨_, _, u, v, D₀, hD₀, hD₀_len, hD₀_1, hD₀_2, hD₀_3⟩ :=
    (Walk.isClosedAlternatingThreePath_def P₀ c).mp
      ((isClosedAlternating_def G c).mp hca P₀ hP₀_ap (by simp [P₀]))
  have hD₀_0 : D₀.cycVert 0 = xm1 := D₀.cycVert_zero
  have hD₀_4 : D₀.cycVert 4 = xm1 := by
    rw [show (4 : ℤ) = 0 + (D₀.length : ℤ) by omega, D₀.cycVert_periodic, D₀.cycVert_zero]
  let f₀ := D₀.cycEdge hD₀.isCycle.not_nil 0
  let f₁ := D₀.cycEdge hD₀.isCycle.not_nil 1
  let f₂ := D₀.cycEdge hD₀.isCycle.not_nil 2
  let f₃ := D₀.cycEdge hD₀.isCycle.not_nil 3
  have hf₀ : G.IsLink f₀ xm1 u := by simpa [f₀, hD₀_0, hD₀_1] using D₀.isLink_cycEdge _ 0
  have hf₁ : G.IsLink f₁ u v :=
    by simpa [f₁, hD₀_1, show (1 : ℤ) + 1 = 2 by decide, hD₀_2] using D₀.isLink_cycEdge _ 1
  have hf₂ : G.IsLink f₂ v ym1 :=
    by simpa [f₂, hD₀_2, show (2 : ℤ) + 1 = 3 by decide, hD₀_3] using D₀.isLink_cycEdge _ 2
  have hf₃ : G.IsLink f₃ xm1 ym1 :=
    by simpa [f₃, hD₀_3, hD₀_4] using (D₀.isLink_cycEdge _ 3).symm
  have hab_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
    (hF_disj a b hab) hno_ab hx₀ hy₀ he₀
  have hcf₃ : c ⟨f₃, hf₃.edge_mem⟩ = γ.flip := hab_blk.2 xm1 hxm1 ym1 hym1 |>.2 f₃ hf₃
  have hD₀_fc : D₀.firstColor c hD₀.isCycle.not_nil = γ := by
    have hc3 := D₀.color_cycEdge hD₀ 3
    simp only [show ¬ Even (3 : ℤ) by decide, ↓reduceIte] at hc3
    have heq : (⟨f₃, hf₃.edge_mem⟩ : E(G)) =
        ⟨D₀.cycEdge hD₀.isCycle.not_nil 3, (D₀.isLink_cycEdge _ 3).edge_mem⟩ := Subtype.ext rfl
    exact EdgeColor.flip_injective ((heq ▸ hcf₃).symm.trans hc3).symm
  have hcf₀ : c ⟨f₀, hf₀.edge_mem⟩ = γ := by
    have heq : (⟨f₀, hf₀.edge_mem⟩ : E(G)) =
        ⟨D₀.cycEdge hD₀.isCycle.not_nil 0, (D₀.isLink_cycEdge _ 0).edge_mem⟩ := Subtype.ext rfl
    simpa [heq, hD₀_fc] using D₀.color_cycEdge hD₀ 0
  have hcf₁ : c ⟨f₁, hf₁.edge_mem⟩ = γ.flip := by
    have heq : (⟨f₁, hf₁.edge_mem⟩ : E(G)) =
        ⟨D₀.cycEdge hD₀.isCycle.not_nil 1, (D₀.isLink_cycEdge _ 1).edge_mem⟩ := Subtype.ext rfl
    simpa [heq, hD₀_fc, show ¬ Even (1 : ℤ) by decide] using D₀.color_cycEdge hD₀ 1
  have hcf₂ : c ⟨f₂, hf₂.edge_mem⟩ = γ := by
    have heq : (⟨f₂, hf₂.edge_mem⟩ : E(G)) =
        ⟨D₀.cycEdge hD₀.isCycle.not_nil 2, (D₀.isLink_cycEdge _ 2).edge_mem⟩ := Subtype.ext rfl
    simpa [heq, hD₀_fc, show Even (2 : ℤ) by decide] using D₀.color_cycEdge hD₀ 2
  exact ⟨xm1, ym1, u, v, f₀, f₁, f₂, hf₀, hf₁, hf₂, hxm1, hym1, hcf₀, hcf₁, hcf₂⟩

private lemma mem_cycleHalf_of_not_flip_cross {G : Graph α β} {c : G.TwoEdgeColoring}
    {x : α} {C : G.Walk x x} {b b' : Bool} {v : α} (hv : v ∈ C.cycleHalf b') {γ : EdgeColor}
    {f : β} {he_mem : f ∈ E(G)} (hcf : c ⟨f, he_mem⟩ = γ)
    (hforbid : v ∈ C.cycleHalf (!b) → c ⟨f, he_mem⟩ = γ.flip) : v ∈ C.cycleHalf b := by
  rcases Bool.eq_or_eq_not b' b with rfl | hb_not
  · exact hv
  · exact (EdgeColor.self_ne_flip γ (hcf.symm.trans (hforbid (hb_not ▸ hv)))).elim

private lemma reduce_of_left_eq_a {G : Graph α β} [G.Loopless]
    {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c) {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C)
    (hex_pair : ∀ i j : Fin k, i ≠ j → ¬ G.HasAlternatingCycleMerge c (C i) (C j))
    {a b q : Fin k} (hab : a ≠ b) {ba bb bp bq : Bool}
    {x₀ y₀ xm1 ym1 u v : α} {e₀ f₀ f₁ f₂ : β}
    (hx₀ : x₀ ∈ (C a).cycleHalf ba) (hy₀ : y₀ ∈ (C b).cycleHalf bb)
    (he₀ : G.IsLink e₀ x₀ y₀)
    (hxm1 : xm1 ∈ (C a).cycleHalf (!ba)) (hym1 : ym1 ∈ (C b).cycleHalf (!bb))
    (hu_bp : u ∈ (C a).cycleHalf bp) (hv_bq : v ∈ (C q).cycleHalf bq)
    (hf₀ : G.IsLink f₀ xm1 u) (hf₁ : G.IsLink f₁ u v) (hf₂ : G.IsLink f₂ v ym1)
    (hcf₀ : c ⟨f₀, hf₀.edge_mem⟩ = c ⟨e₀, he₀.edge_mem⟩)
    (hcf₁ : c ⟨f₁, hf₁.edge_mem⟩ = (c ⟨e₀, he₀.edge_mem⟩).flip)
    (hcf₂ : c ⟨f₂, hf₂.edge_mem⟩ = c ⟨e₀, he₀.edge_mem⟩) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, hF_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
  have hab_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
    (hF_disj a b hab) (hex_pair a b hab) hx₀ hy₀ he₀
  by_cases hqa : q = a
  · subst q
    have hv_ba : v ∈ (C a).cycleHalf ba :=
      mem_cycleHalf_of_not_flip_cross hv_bq hcf₂ (fun hv ↦ hab_blk.2 v hv ym1 hym1 |>.2 f₂ hf₂)
    have hblk₂ := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
      (hF_disj a b hab) (hex_pair a b hab) hv_ba hym1 hf₂
    rcases Bool.eq_or_eq_not bp ba with hbp_eq | hbp_not
    · subst bp
      exact merge_two_chord_cycle hF hab (bj := bb) hu_bp hv_ba hf₁.ne hf₁
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          simpa [hcf₁, hcf₂] using hblk₂.2 w₁ hw₁ w₂ (by simpa using hw₂) |>.1)
        (fun w₁ hw₁ w₂ hw₂ ↦ by simpa [hcf₁] using hab_blk.2 w₁ hw₁ w₂ hw₂ |>.1)
    · exact merge_two_chord_cycle hF hab (bi := !ba) (bj := bb) hxm1 (hbp_not ▸ hu_bp)
        hf₀.ne hf₀
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          simpa [hcf₀] using hab_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          simpa [hcf₀, hcf₂] using hblk₂.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
  · by_cases hqb : q = b
    · subst q
      rcases Bool.eq_or_eq_not bp ba with hbp_eq | hbp_not <;>
        rcases Bool.eq_or_eq_not bq bb with hbq_eq | hbq_not
      · subst bp; subst bq
        exfalso
        exact EdgeColor.flip_ne_self γ
          (hcf₁.symm.trans (hab_blk.1 u hu_bp v hv_bq |>.2 f₁ hf₁))
      · subst bp
        have hblk₁ := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
          (hF_disj a b hab) (hex_pair a b hab) hu_bp hv_bq hf₁
        exact merge_two_chord_cycle hF hab.symm (bi := !bb) (bj := ba)
          (hbq_not ▸ hv_bq) hym1 hf₂.ne hf₂
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hab_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂.symm)⟩)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hblk₁.2 w₂ hw₂ w₁ (by simpa [hbq_not] using hw₁) |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
              (hcg.trans (by rw [hcf₁, hcf₂, EdgeColor.flip_flip]))⟩)
      · subst bq
        have hblk₁ := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
          (hF_disj a b hab) (hex_pair a b hab) hu_bp hv_bq hf₁
        exact merge_two_chord_cycle hF hab (bi := !ba) (bj := bb)
          hxm1 (hbp_not ▸ hu_bp) hf₀.ne hf₀
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            simpa [hcf₀] using hab_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hblk₁.2 w₁ (by simpa [hbp_not] using hw₁) w₂ hw₂ |>.1
            exact ⟨g, hg, hcg.trans (by rw [hcf₁, hcf₀, EdgeColor.flip_flip])⟩)
      · exact merge_two_double_chord hF hab hxm1 (hbp_not ▸ hu_bp) hf₀.ne hf₀ hcf₀
          (hbq_not ▸ hv_bq) hym1 hf₂.ne hf₂ hcf₂
          (fun w₁ hw₁ w₂ hw₂ ↦ hab_blk.1 w₁ hw₁ w₂ hw₂ |>.1)
    · have hqb_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc q) (hF_cyc b)
        (hF_disj q b hqb) (hex_pair q b hqb) hv_bq hym1 hf₂
      have haq_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc q)
        (hF_disj a q (Ne.symm hqa)) (hex_pair a q (Ne.symm hqa)) hu_bp hv_bq hf₁
      rcases Bool.eq_or_eq_not bp ba with hbp_eq | hbp_not
      · subst bp
        exact merge_three_cycles hF (Ne.symm hqa) hab hqb ba (!bq) (!bb) γ
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := haq_blk.2 w₁ hw₁ w₂ hw₂ |>.1
            exact ⟨g, hg, hcg.trans (by rw [hcf₁, EdgeColor.flip_flip])⟩)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            simpa [hcf₂] using hqb_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hab_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans hcg⟩)
      · exact merge_three_chord_cycles hF hab (Ne.symm hqa) (Ne.symm hqb) ba bb bq
          hxm1 (hbp_not ▸ hu_bp) hf₀.ne hf₀
          (fun w₁ hw₁ w₂ hw₂ ↦ by simpa [hcf₀] using hab_blk.1 w₁ hw₁ w₂ hw₂ |>.1)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hqb_blk.1 w₂ hw₂ w₁ hw₁ |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
              (hcg.trans (hcf₂.trans hcf₀.symm))⟩)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := haq_blk.2 w₂ (by simpa [hbp_not] using hw₂) w₁ hw₁ |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
              (hcg.trans (by rw [hcf₁, EdgeColor.flip_flip, hcf₀]))⟩)

private lemma reduce_of_left_eq_b {G : Graph α β} [G.Loopless]
    {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c) {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C)
    (hex_pair : ∀ i j : Fin k, i ≠ j → ¬ G.HasAlternatingCycleMerge c (C i) (C j))
    {a b q : Fin k} (hab : a ≠ b) {ba bb bp bq : Bool}
    {x₀ y₀ xm1 ym1 u v : α} {e₀ f₀ f₁ f₂ : β}
    (hx₀ : x₀ ∈ (C a).cycleHalf ba) (hy₀ : y₀ ∈ (C b).cycleHalf bb)
    (he₀ : G.IsLink e₀ x₀ y₀)
    (hxm1 : xm1 ∈ (C a).cycleHalf (!ba)) (hym1 : ym1 ∈ (C b).cycleHalf (!bb))
    (hu_bp : u ∈ (C b).cycleHalf bp) (hv_bq : v ∈ (C q).cycleHalf bq)
    (hf₀ : G.IsLink f₀ xm1 u) (hf₁ : G.IsLink f₁ u v) (hf₂ : G.IsLink f₂ v ym1)
    (hcf₀ : c ⟨f₀, hf₀.edge_mem⟩ = c ⟨e₀, he₀.edge_mem⟩)
    (hcf₁ : c ⟨f₁, hf₁.edge_mem⟩ = (c ⟨e₀, he₀.edge_mem⟩).flip)
    (hcf₂ : c ⟨f₂, hf₂.edge_mem⟩ = c ⟨e₀, he₀.edge_mem⟩) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hF_cyc, hF_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
  have hab_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
    (hF_disj a b hab) (hex_pair a b hab) hx₀ hy₀ he₀
  have hu_bb : u ∈ (C b).cycleHalf bb :=
    mem_cycleHalf_of_not_flip_cross hu_bp hcf₀ (fun hu ↦ hab_blk.2 xm1 hxm1 u hu |>.2 f₀ hf₀)
  have hblk₀ := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
    (hF_disj a b hab) (hex_pair a b hab) hxm1 hu_bb hf₀
  by_cases hqa : q = a
  · subst q
    exfalso
    have hv_ba : v ∈ (C a).cycleHalf ba :=
      mem_cycleHalf_of_not_flip_cross hv_bq hcf₂ (fun hv ↦ hab_blk.2 v hv ym1 hym1 |>.2 f₂ hf₂)
    have hcomp := hblk₀.2 v (by simpa using hv_ba) ym1 hym1 |>.2 f₂ hf₂
    exact EdgeColor.self_ne_flip γ (hcf₂.symm.trans (hcomp.trans (by rw [hcf₀])))
  · by_cases hqb : q = b
    · subst q
      rcases Bool.eq_or_eq_not bq bb with hbq_eq | hbq_not
      · subst bq
        exact merge_two_chord_cycle hF hab.symm (bj := ba) hu_bb hv_bq hf₁.ne hf₁
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hblk₀.2 w₂ (by simpa using hw₂) w₁ hw₁ |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
              (hcg.trans (by rw [hcf₀, hcf₁]))⟩)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hab_blk.2 w₂ hw₂ w₁ hw₁ |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₁.symm)⟩)
      · exact merge_two_chord_cycle hF hab.symm (bi := !bb) (bj := ba)
          (hbq_not ▸ hv_bq) hym1 hf₂.ne hf₂
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hab_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂.symm)⟩)
          (fun w₁ hw₁ w₂ hw₂ ↦ by
            obtain ⟨g, hg, hcg⟩ := hblk₀.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
            exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
              (hcg.trans (hcf₀.trans hcf₂.symm))⟩)
    · have hbq_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc b) (hF_cyc q)
        (hF_disj b q (Ne.symm hqb)) (hex_pair b q (Ne.symm hqb)) hu_bb hv_bq hf₁
      have hqb_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc q) (hF_cyc b)
        (hF_disj q b hqb) (hex_pair q b hqb) hv_bq hym1 hf₂
      exact merge_three_via_dominator hca hF hex_pair hab.symm (Ne.symm hqb) (Ne.symm hqa)
        hx₀ hu_bb hv_bq γ
        (fun wd hwd wr hwr ↦ by
          obtain ⟨g, hg, hcg⟩ := hab_blk.1 wr hwr wd hwd |>.1
          exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans hcg⟩)
        (fun wd hwd wr hwr ↦ by
          obtain ⟨g, hg, hcg⟩ := hblk₀.1 wr hwr wd hwd |>.1
          exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₀)⟩)
        (fun wd hwd ws hws ↦ by simpa [hcf₁] using hbq_blk.1 wd hwd ws hws |>.1)
        (fun wd hwd ws hws ↦ by
          obtain ⟨g, hg, hcg⟩ := hqb_blk.1 ws hws wd hwd |>.1
          exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂)⟩)
        (fun wd hwd ws hws ↦ by
          obtain ⟨g, hg, hcg⟩ := hbq_blk.2 wd hwd ws hws |>.1
          exact ⟨g, hg, hcg.trans (by rw [hcf₁, EdgeColor.flip_flip])⟩)

/-- In a connected closed-alternating 2-edge-colored loopless multigraph, every alternating cycle
factor consisting of `k ≥ 2` cycles admits an alternating cycle factor with strictly fewer than `k`
cycles. -/
theorem IsClosedAlternating.exists_smaller_cycleFactor_of_two_le {G : Graph α β} [G.Loopless]
    {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c) (hconn : G.Connected)
    {k : ℕ} (hk : 2 ≤ k) {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  classical
  obtain ⟨hF_cyc, hF_disj, hF_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  by_cases hex_pair : ∃ (i j : Fin k), i ≠ j ∧ G.HasAlternatingCycleMerge c (C i) (C j)
  · obtain ⟨i, j, hij, hM_raw⟩ := hex_pair
    obtain ⟨z, M, hM, hMV⟩ := (G.hasAlternatingCycleMerge_def c (C i) (C j)).mp hM_raw
    let idx : Fin 2 → Fin k | 0 => i | 1 => j
    have hidx : Function.Injective idx := by
      intro s t hst; fin_cases s <;> fin_cases t <;> simp_all [idx]
    refine hF.exists_lt_of_merge_fin (by decide : 2 ≤ 2) idx hidx hM (hMV.trans ?_)
    ext w; simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]; rfl
  · push Not at hex_pair
    obtain ⟨a, b, hab, x₀, hx₀_V, y₀, hy₀_V, e₀, he₀⟩ :=
      exists_cross_edge_of_connected hk hconn hF
    let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
    obtain ⟨ba, hx₀⟩ := ((C a).mem_vertexSet_iff_exists_cycleHalf (hF_cyc a) x₀).mp hx₀_V
    obtain ⟨bb, hy₀⟩ := ((C b).mem_vertexSet_iff_exists_cycleHalf (hF_cyc b) y₀).mp hy₀_V
    have hab_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
      (hF_disj a b hab) (hex_pair a b hab) hx₀ hy₀ he₀
    obtain ⟨xm1, ym1, u, v, f₀, f₁, f₂, hf₀, hf₁, hf₂, hxm1, hym1, hcf₀, hcf₁, hcf₂⟩ :=
      exists_closing_fourCycle_of_crossEdge hca hF hab (hex_pair a b hab) hx₀ hy₀ he₀
    obtain ⟨p, hu_Cp⟩ := Set.mem_iUnion.mp (hF_cov.symm ▸ hf₀.right_mem)
    obtain ⟨q, hv_Cq⟩ := Set.mem_iUnion.mp (hF_cov.symm ▸ hf₁.right_mem)
    obtain ⟨bp, hu_bp⟩ := ((C p).mem_vertexSet_iff_exists_cycleHalf (hF_cyc p) u).mp hu_Cp
    obtain ⟨bq, hv_bq⟩ := ((C q).mem_vertexSet_iff_exists_cycleHalf (hF_cyc q) v).mp hv_Cq
    by_cases hpa : p = a
    · subst p
      exact reduce_of_left_eq_a hca hF hex_pair hab hx₀ hy₀ he₀ hxm1 hym1 hu_bp hv_bq
        hf₀ hf₁ hf₂ hcf₀ hcf₁ hcf₂
    · by_cases hpb : p = b
      · subst p
        exact reduce_of_left_eq_b hca hF hex_pair hab hx₀ hy₀ he₀ hxm1 hym1 hu_bp hv_bq
          hf₀ hf₁ hf₂ hcf₀ hcf₁ hcf₂
      · have hap_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc p)
          (hF_disj a p (Ne.symm hpa)) (hex_pair a p (Ne.symm hpa)) hxm1 hu_bp hf₀
        by_cases hqa : q = a
        · subst q
          have hv_ba : v ∈ (C a).cycleHalf ba :=
            mem_cycleHalf_of_not_flip_cross hv_bq hcf₂
              (fun hv ↦ hab_blk.2 v hv ym1 hym1 |>.2 f₂ hf₂)
          have hblk₂ := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc a) (hF_cyc b)
            (hF_disj a b hab) (hex_pair a b hab) hv_ba hym1 hf₂
          have hpa_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc p) (hF_cyc a)
            (hF_disj p a hpa) (hex_pair p a hpa) hu_bp hv_ba hf₁
          exact merge_three_via_dominator hca hF hex_pair hab (Ne.symm hpa) (Ne.symm hpb)
            hy₀ hv_ba hu_bp γ
            (fun wd hwd wr hwr ↦ hab_blk.1 wd hwd wr hwr |>.1)
            (fun wd hwd wr hwr ↦ by simpa [hcf₂] using hblk₂.1 wd hwd wr hwr |>.1)
            (fun wd hwd ws hws ↦ by
              obtain ⟨g, hg, hcg⟩ := hpa_blk.1 ws hws wd hwd |>.1
              exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₁)⟩)
            (fun wd hwd ws hws ↦ by simpa [hcf₀] using hap_blk.1 wd hwd ws hws |>.1)
            (fun wd hwd ws hws ↦ by
              obtain ⟨g, hg, hcg⟩ := hpa_blk.2 ws hws wd hwd |>.1
              exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
                (hcg.trans (by rw [hcf₁, EdgeColor.flip_flip]))⟩)
        · by_cases hqb : q = b
          · subst q
            have hpb_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc p) (hF_cyc b)
              (hF_disj p b hpb) (hex_pair p b hpb) hu_bp hv_bq hf₁
            rcases Bool.eq_or_eq_not bq bb with hbq_eq | hbq_not
            · subst bq
              exact merge_three_cycles hF hab (Ne.symm hpa) (Ne.symm hpb) (!ba) bb (!bp) γ
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  simpa using hab_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hpb_blk.2 w₂ hw₂ w₁ hw₁ |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
                    (hcg.trans (by rw [hcf₁, EdgeColor.flip_flip]))⟩)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hap_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₀)⟩)
            · exact merge_three_chord_cycles hF hab.symm (Ne.symm hpb) (Ne.symm hpa) bb ba bp
                (hbq_not ▸ hv_bq) hym1 hf₂.ne hf₂
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hab_blk.1 w₂ hw₂ w₁ hw₁ |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂.symm)⟩)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  simpa [hcf₀, hcf₂] using hap_blk.1 w₁ hw₁ w₂ hw₂ |>.1)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ :=
                    hpb_blk.2 w₁ hw₁ w₂ (by simpa [hbq_not] using hw₂) |>.1
                  exact ⟨g, hg, hcg.trans (by rw [hcf₁, EdgeColor.flip_flip, hcf₂])⟩)
          · by_cases hpq : p = q
            · subst q
              have hpb_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc p) (hF_cyc b)
                (hF_disj p b hpb) (hex_pair p b hpb) hv_bq hym1 hf₂
              rcases Bool.eq_or_eq_not bq bp with hbq_eq | hbq_not
              · subst bq
                exact merge_three_chord_cycles hF hpa hpb hab (!bp) ba (!bb)
                  (by simpa using hu_bp) (by simpa using hv_bq) hf₁.ne hf₁
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    obtain ⟨g, hg, hcg⟩ := hap_blk.2 w₂ (by simpa using hw₂) w₁ hw₁ |>.1
                    exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
                      (hcg.trans (by rw [hcf₀, hcf₁]))⟩)
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    simpa [hcf₁] using hab_blk.2 w₁ hw₁ w₂ (by simpa using hw₂) |>.1)
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    obtain ⟨g, hg, hcg⟩ := hpb_blk.2 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
                    exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
                      (hcg.trans (by rw [hcf₂, hcf₁]))⟩)
              · exact merge_three_cycles hF hab (Ne.symm hpa) (Ne.symm hpb) (!ba) bb (!bp) γ
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    simpa using hab_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    obtain ⟨g, hg, hcg⟩ :=
                      hpb_blk.1 w₂ (by simpa [hbq_not] using hw₂) w₁ hw₁ |>.1
                    exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂)⟩)
                  (fun w₁ hw₁ w₂ hw₂ ↦ by
                    obtain ⟨g, hg, hcg⟩ := hap_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
                    exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₀)⟩)
            · have hpq_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc p) (hF_cyc q)
                (hF_disj p q hpq) (hex_pair p q hpq) hu_bp hv_bq hf₁
              have hqb_blk := hca.cycleHalf_crossEdges_of_no_merge (hF_cyc q) (hF_cyc b)
                (hF_disj q b hqb) (hex_pair q b hqb) hv_bq hym1 hf₂
              exact merge_four_cycles hF hab (Ne.symm hqa) (Ne.symm hpa) (Ne.symm hqb) (Ne.symm hpb)
                (Ne.symm hpq) (!ba) bb bq (!bp) γ
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  simpa using hab_blk.1 w₁ (by simpa using hw₁) w₂ hw₂ |>.1)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hqb_blk.1 w₂ hw₂ w₁ hw₁ |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₂)⟩)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hpq_blk.2 w₂ hw₂ w₁ hw₁ |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans
                    (hcg.trans (by rw [hcf₁, EdgeColor.flip_flip]))⟩)
                (fun w₁ hw₁ w₂ hw₂ ↦ by
                  obtain ⟨g, hg, hcg⟩ := hap_blk.1 w₂ hw₂ w₁ (by simpa using hw₁) |>.1
                  exact ⟨g, hg.symm, (congrArg c (Subtype.ext rfl)).trans (hcg.trans hcf₀)⟩)

end MultiCycleReduction

end Graph
