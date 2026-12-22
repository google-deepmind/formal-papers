module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalClique
import Mathlib.Tactic.FinCases

/-!
# The Ma–Qiu Exact Clique-Count Extremal Theorem

This module proves the Ma–Qiu generalized Turán theorem
(`SimpleGraph.exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical`) determining
`ex(n, K_m, H)` and its unique extremal graph `turanGraph n (k - 1)` for every finite edge-critical
graph `H` with `χ(H) = k > m ≥ 2`, factored onto the canonical edge-critical clique stability
theory in `PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalClique`, together with concrete
specializations on `K_3` and `K_4`.

## Main declarations

- `SimpleGraph.exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical`
- `SimpleGraph.isEdgeCritical_top_fin_four`
- `SimpleGraph.generalizedExtremalNumber_top_fin_two_top_fin_three_eventually`
- `SimpleGraph.generalizedExtremalNumber_top_fin_three_top_fin_four_eventually`

## References

- J. Ma and Y. Qiu, *Some sharp results on the generalized Turán numbers*, European J. Combin.
  **84** (2020), 103026.
* Xiutao Zhu, Yaojun Chen, *Extremal problems for a matching and any other graph*,
  arXiv:2307.11983 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. The Ma–Qiu Exact Clique-Count Extremal Theorem -/

section MaQiuEdgeCritical

/-- **Ma–Qiu theorem (2020).** Let `H` be a finite edge-critical simple graph with
`H.chromaticNumber = k`, and let `2 ≤ m < k`. For all sufficiently large `n`:
1. `generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H` equals the number of unlabelled
   copies of `K_m` in the Turán graph `turanGraph n (k - 1)`.
2. Every `H`-free graph `G` on `Fin n` attaining this maximum is isomorphic to
   `turanGraph n (k - 1)`. -/
theorem exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    {W : Type*} [Finite W] (H : SimpleGraph W) (hcrit : H.IsEdgeCritical)
    {k m : ℕ} (hm : 2 ≤ m) (hmk : m < k) (hχ : H.chromaticNumber = (k : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H =
        (turanGraph n (k - 1)).copyCount (⊤ : SimpleGraph (Fin m)) ∧
      ∀ G : SimpleGraph (Fin n), H.Free G → G.copyCount (⊤ : SimpleGraph (Fin m)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin m)) H →
        Nonempty (G ≃g turanGraph n (k - 1)) := by
  let ℓ : ℕ := k - 1
  have hℓ : 2 ≤ ℓ := by omega
  have hmℓ : m ≤ ℓ := by omega
  have hχ' : H.chromaticNumber = (ℓ + 1 : ℕ) := by rw [hχ, show k = ℓ + 1 by omega]
  have hev₁ := eventually_generalizedExtremalNumber_top_of_isEdgeCritical
    H hcrit hℓ hχ' (by omega) hmℓ
  have hev₂ := eventually_isIso_turanGraph_of_isEdgeCritical
    H hcrit hℓ hχ' hm hmℓ
  rw [Filter.eventually_atTop] at hev₁ hev₂
  obtain ⟨N₁, hN₁⟩ := hev₁
  obtain ⟨N₂, hN₂⟩ := hev₂
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hex := hN₁ n ((le_max_left N₁ N₂).trans hn)
  refine ⟨hex, fun G hfree heq ↦ ?_⟩
  exact hN₂ n ((le_max_right N₁ N₂).trans hn) G hfree (hex ▸ heq).ge

end MaQiuEdgeCritical

/-! ### 2. Concrete Witnesses on `K_3` and `K_4` -/

section Witnesses

/-- Positive witness: the complete graph `⊤ : SimpleGraph (Fin 4)` is edge-critical. -/
theorem isEdgeCritical_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsEdgeCritical := by
  have hχ : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = (3 + 1 : ℕ) := by simp
  rw [isEdgeCritical_iff_exists_adj_colorable hχ]; refine ⟨0, 1, by decide, ⟨Coloring.mk
    (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (0 : Fin 3) else if i = 2 then 1 else 2) ?_⟩⟩
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [deleteEdges_adj]

/-- Mantel's theorem recovered from Ma–Qiu (`k = 3, m = 2`): for all sufficiently large `n`,
`ex(n, K_2, K_3)` equals the number of edges in `turanGraph n 2`, with `turanGraph n 2` as the
unique extremal graph up to isomorphism. -/
theorem generalizedExtremalNumber_top_fin_two_top_fin_three_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) =
        (turanGraph n 2).copyCount (⊤ : SimpleGraph (Fin 2)) ∧
      ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 3)).Free G →
        G.copyCount (⊤ : SimpleGraph (Fin 2)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) →
        Nonempty (G ≃g turanGraph n 2) :=
  exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    (⊤ : SimpleGraph (Fin 3)) isEdgeCritical_top_fin_three (k := 3) (m := 2)
    (by omega) (by omega) (by simp)

/-- Triangle-counting specialization of Ma–Qiu (`k = 4, m = 3`): for all sufficiently large `n`,
`ex(n, K_3, K_4)` equals the number of triangles in `turanGraph n 3`, with `turanGraph n 3` as
the unique extremal graph up to isomorphism. -/
theorem generalizedExtremalNumber_top_fin_three_top_fin_four_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) =
        (turanGraph n 3).copyCount (⊤ : SimpleGraph (Fin 3)) ∧
      ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 4)).Free G →
        G.copyCount (⊤ : SimpleGraph (Fin 3)) =
          generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) →
        Nonempty (G ≃g turanGraph n 3) :=
  exists_generalizedExtremalNumber_top_eq_turanGraph_of_isEdgeCritical
    (⊤ : SimpleGraph (Fin 4)) isEdgeCritical_top_fin_four (k := 4) (m := 3)
    (by omega) (by omega) (by simp)

end Witnesses

end SimpleGraph
