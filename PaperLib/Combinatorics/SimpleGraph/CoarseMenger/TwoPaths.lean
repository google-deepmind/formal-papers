module

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Basic

import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TightTwoPaths
import Mathlib.Tactic.FinCases

/-!
# The Coarse Menger Theorem for Two Paths (`k = 2`)

This module derives the `c ≥ 7`, `ℓ ≥ 2 * c + 5`, and radius-`161` formulations of the
unconditional `k = 2` Coarse Menger Theorem, together with the `k = 2` resolution of
`CoarseMengerConjectureAtUniv`, `LinearBallCoarseMengerConjectureAtUniv`, and
`GeorgakopoulosCoarseMengerConjectureAtUniv` for all `d ≥ 1`, directly from the tightened theorem
in `PaperLib.Combinatorics.SimpleGraph.CoarseMenger.TightTwoPaths`, under standard Lean axioms.

## Main declarations

* `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_separator`: parametric separation
  theorem on nonempty graphs for `7 ≤ c` and `2 * c + 5 ≤ ℓ` with radius `8 * ℓ + c + 2`.
* `SimpleGraph.exists_distSeparatedPaths_two_or_singleton_161`: specialization at `c = 7, ℓ = 19`
  yielding radius `161`.
* `SimpleGraph.hasCoarseMengerProp_two_three_param`, `SimpleGraph.hasCoarseMengerProp_two_three`:
  unconditional `(2, 3, 1, 8 * ℓ + c + 2)` and `(2, 3, 1, 161)` coarse Menger properties without
  nonemptiness hypotheses.
* `SimpleGraph.coarseMengerConjectureAtUniv_two_three`,
  `SimpleGraph.coarseMengerConjectureAtUniv_two`,
  `SimpleGraph.coarseMengerConjectureAt_two_three`, `SimpleGraph.coarseMengerConjectureAt_two`,
  `SimpleGraph.linearBallCoarseMengerConjectureAtUniv_two`,
  `SimpleGraph.georgakopoulosCoarseMengerConjectureAtUniv_two`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *A counterexample to the coarse Menger conjecture*,
  arXiv:2401.06685 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section PublicTwoPaths

universe u

/-- **Parametric two-path coarse Menger theorem**: on any nonempty simple graph `G` and vertex
sets `S, T ⊆ V`, for all `c ≥ 7` and `ℓ ≥ 2 * c + 5`, either `G` contains two `S`–`T` paths at
distance at least `3`, or some single closed ball of radius `8 * ℓ + c + 2` separates `S` from
`T`. -/
theorem exists_distSeparatedPaths_two_or_singleton_separator {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) {c ℓ : ℕ} (hc : 7 ≤ c) (hℓ : 2 * c + 5 ≤ ℓ) :
    G.HasDistSeparatedPaths S T 2 3 ∨
      ∃ x : V, G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x} :=
  exists_distSeparatedPaths_two_or_singleton_separator_tight G S T (by omega) (by omega)

/-- **Two-path coarse Menger theorem at radius `161`**: on any nonempty simple graph `G`, either `G`
contains two `S`–`T` paths at distance at least `3`, or some single closed ball of radius `161`
separates `S` from `T`. -/
theorem exists_distSeparatedPaths_two_or_singleton_161 {V : Type*} [Nonempty V]
    (G : SimpleGraph V) (S T : Set V) :
    G.HasDistSeparatedPaths S T 2 3 ∨ ∃ x : V, G.IsCoarseSeparator S T 161 {x} :=
  exists_distSeparatedPaths_two_or_singleton_separator G S T (c := 7) (ℓ := 19)
    (by decide) (by decide)

/-- Object-wise `(2, 3, 1, 8 * ℓ + c + 2)` coarse Menger property on arbitrary simple graphs
(including empty vertex types), for all `c ≥ 7` and `ℓ ≥ 2 * c + 5`. -/
theorem hasCoarseMengerProp_two_three_param {V : Type*} (G : SimpleGraph V) (S T : Set V)
    {c ℓ : ℕ} (hc : 7 ≤ c) (hℓ : 2 * c + 5 ≤ ℓ) :
    G.HasCoarseMengerProp S T 2 3 1 (8 * ℓ + c + 2) :=
  hasCoarseMengerProp_two_three_param_tight G S T (by omega) (by omega)

/-- Unconditional object-wise `(2, 3, 1, 161)` coarse Menger property on arbitrary simple graphs
`G : SimpleGraph V` and all vertex subsets `S, T ⊆ V`. -/
theorem hasCoarseMengerProp_two_three {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    G.HasCoarseMengerProp S T 2 3 1 161 :=
  hasCoarseMengerProp_two_three_param G S T (c := 7) (ℓ := 19) (by decide) (by decide)

/-- Unconditional validity of the universe-polymorphic `CoarseMengerConjectureAtUniv 2 3`
(with witness `ℓ = 128`). -/
theorem coarseMengerConjectureAtUniv_two_three : CoarseMengerConjectureAtUniv.{u} 2 3 :=
  ⟨128, by decide, fun _ G S T ↦ G.hasCoarseMengerProp_two_three_128 S T⟩

/-- Unconditional validity of the universe-polymorphic `CoarseMengerConjectureAtUniv 2 d` for all
`d ≥ 1` (with witness `ℓ = 128 * d`, via `SimpleGraph.HasCoarseMengerProp.of_graphPower`). -/
theorem coarseMengerConjectureAtUniv_two {d : ℕ} (hd : 1 ≤ d) :
    CoarseMengerConjectureAtUniv.{u} 2 d :=
  coarseMengerConjectureAtUniv_two_three.of_three hd

/-- Unconditional validity of `CoarseMengerConjectureAt 2 3`. -/
theorem coarseMengerConjectureAt_two_three : CoarseMengerConjectureAt 2 3 :=
  coarseMengerConjectureAtUniv_two_three.{0}

/-- Unconditional validity of `CoarseMengerConjectureAt 2 d` for all `d ≥ 1`. -/
theorem coarseMengerConjectureAt_two {d : ℕ} (hd : 1 ≤ d) : CoarseMengerConjectureAt 2 d :=
  coarseMengerConjectureAtUniv_two.{0} hd

/-- Unconditional validity of `LinearBallCoarseMengerConjectureAtUniv 2 d` for all `d ≥ 1`. -/
theorem linearBallCoarseMengerConjectureAtUniv_two {d : ℕ} (hd : 1 ≤ d) :
    LinearBallCoarseMengerConjectureAtUniv.{u} 2 d :=
  (coarseMengerConjectureAtUniv_two.{u} hd).linearBall

/-- Unconditional validity of `GeorgakopoulosCoarseMengerConjectureAtUniv 2 d` for all `d ≥ 1`. -/
theorem georgakopoulosCoarseMengerConjectureAtUniv_two {d : ℕ} (hd : 1 ≤ d) :
    GeorgakopoulosCoarseMengerConjectureAtUniv.{u} 2 d :=
  (coarseMengerConjectureAtUniv_two.{u} hd).georgakopoulos (le_refl 2)

-- Path-branch dichotomy witness for `hasCoarseMengerProp_two_three`: on `pathGraph 6`, the
-- paths `0 — 1` and `5 — 4` between `{0, 5}` and `{1, 4}` lie at pairwise distance at least `3`,
-- precluding any `1`-ball separator of radius `1`.
example :
    (pathGraph 6).HasDistSeparatedPaths ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 ∧
      ¬ (pathGraph 6).HasCoarseSeparatorCardLe
          ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 1 1 ∧
      (pathGraph 6).HasCoarseMengerProp
          ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 1 161 := by
  have h01 : (pathGraph 6).Adj 0 1 := by simp [pathGraph_adj]
  have h54 : (pathGraph 6).Adj 5 4 := by simp [pathGraph_adj]
  have hdiff : ∀ {u v : Fin 6} (p : (pathGraph 6).Walk u v),
      (u : ℕ) ≤ (v : ℕ) + p.length ∧ (v : ℕ) ≤ (u : ℕ) + p.length := by
    intro u v p
    induction p with
    | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | @cons _ _ _ hadj _ _ => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega
  have hed_ge : ∀ u v : Fin 6, (((u : ℕ) - (v : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v ∧
      (((v : ℕ) - (u : ℕ) : ℕ) : ℕ∞) ≤ (pathGraph 6).edist u v := fun u v ↦ by
    by_cases htop : (pathGraph 6).edist u v = ⊤
    · rw [htop]; exact ⟨le_top, le_top⟩
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      have hd := hdiff p
      rw [← hp]; exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩
  let a : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 0 else 5
  let b : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 1 else 4
  let P : ∀ i : Fin 2, (pathGraph 6).Walk (a i) (b i)
    | ⟨0, _⟩ => h01.toWalk
    | ⟨1, _⟩ => h54.toWalk
  have hpaths :
      (pathGraph 6).HasDistSeparatedPaths ({0, 5} : Set (Fin 6)) ({1, 4} : Set (Fin 6)) 2 3 := by
    refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a], fun i ↦ by fin_cases i <;> simp [b],
      fun i ↦ by fin_cases i <;> exact Adj.isPath_toWalk _, fun i j hij ↦ ?_⟩
    dsimp only; rw [le_edistSets_iff]; intro x hx y hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hx' : x = 0 ∨ x = 1 := by simpa [P, a, b] using hx
      have hy' : y = 5 ∨ y = 4 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 5).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 0 4).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 5).2
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 1 4).2
    · have hx' : x = 5 ∨ x = 4 := by simpa [P, a, b] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [P, a, b] using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 0 : ℕ) : ℕ∞)).trans (hed_ge 5 0).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((5 - 1 : ℕ) : ℕ∞)).trans (hed_ge 5 1).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 0 : ℕ) : ℕ∞)).trans (hed_ge 4 0).1
      · exact (by norm_num : (3 : ℕ∞) ≤ ((4 - 1 : ℕ) : ℕ∞)).trans (hed_ge 4 1).1
    · exact absurd rfl hij
  exact ⟨hpaths,
    not_hasCoarseSeparatorCardLe_of_hasDistSeparatedPaths hpaths (by decide) (by decide),
    Or.inl hpaths⟩

-- Separator-branch dichotomy witness for `hasCoarseMengerProp_two_three`: on
-- `completeBipartiteGraph (Fin 3) (Fin 3)`, no two `S`–`T` paths lie at distance at least `3`,
-- whereas the single ball centered at `Sum.inl 0` separates `S` from `T`.
example :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).HasDistSeparatedPaths
        (Set.range Sum.inl) (Set.range Sum.inr) 2 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).HasCoarseSeparatorCardLe
        (Set.range Sum.inl) (Set.range Sum.inr) 1 161 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).HasCoarseMengerProp
        (Set.range Sum.inl) (Set.range Sum.inr) 2 3 1 161 := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hno : ¬ G.HasDistSeparatedPaths (Set.range Sum.inl) (Set.range Sum.inr) 2 3 := by
    rintro ⟨a, b, P, ha, hb, _, hpair⟩
    obtain ⟨x₀, hx₀⟩ := ha 0
    obtain ⟨y₁, hy₁⟩ := hb 1
    have hadj : G.Adj (a 0) (b 1) := by rw [← hx₀, ← hy₁]; simp [G]
    have h3 := le_edistSets_iff.mp (hpair (by decide : (0 : Fin 2) ≠ 1))
      (a 0) (P 0).start_mem_support (b 1) (P 1).end_mem_support
    rw [edist_eq_one_iff_adj.mpr hadj] at h3
    exact (by norm_num : ¬ (3 : ℕ∞) ≤ 1) h3
  have hsep : G.HasCoarseSeparatorCardLe (Set.range Sum.inl) (Set.range Sum.inr) 1 161 := by
    refine ⟨{Sum.inl 0}, by simp, fun u hu v _ p _ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := hu
    refine ⟨Sum.inl 0, Set.mem_singleton _, Sum.inl x₀, p.start_mem_support, ?_⟩
    have hle2 : G.edist (Sum.inl 0) (Sum.inl x₀) ≤ 2 := by
      calc G.edist (Sum.inl 0) (Sum.inl x₀)
          ≤ G.edist (Sum.inl 0) (Sum.inr 0) + G.edist (Sum.inr 0) (Sum.inl x₀) :=
              G.edist_triangle
        _ = 1 + 1 := by
            rw [edist_eq_one_iff_adj.mpr (by simp [G]),
              edist_eq_one_iff_adj.mpr (by simp [G])]
        _ = 2 := by norm_num
    exact hle2.trans (by norm_num)
  exact ⟨hno, hsep, Or.inr hsep⟩

end PublicTwoPaths

end SimpleGraph
