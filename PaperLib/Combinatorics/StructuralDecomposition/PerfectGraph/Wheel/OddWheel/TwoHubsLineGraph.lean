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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Arcs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.TwoChordLineGraph
import Mathlib.Tactic.TypeStar

/-!
# A hole with two nonadjacent four-neighbour vertices

Let `C` be an even hole and `v`, `y` two nonadjacent vertices off `C`, each with exactly four
neighbours on `C` forming two edges of `C`, in a crossing position. Then `C` together with `v` and
`y` induces the line graph of a bipartite subdivision of `K₄`. This file shows that this
configuration cannot occur in a graph in `F₆`. It is used in the result on rim neighbours of
opposite parity in an odd wheel.

## Main results

* `no_two_hub_rim`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`, let `C` be an even hole of length `n` whose vertices in order are `D 0, …, D
(n - 1)`, and let `v`, `y` be nonadjacent vertices off `C`. Suppose `v` is adjacent on `C` exactly
to `D 0`, `D L`, `D (L + 1)` and `D (n - 1)`, and `y` exactly to `D s`, `D (s + 1)`, `D c` and `D (c
+ 1)`, with `L` and `s` even, `c` odd, and `s + 1 < L < c < n - 2`. Then we have a contradiction,
since these vertices induce the line graph of a bipartite subdivision of `K₄`. -/
theorem no_two_hub_rim [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {D : ℕ → V} {v y : V} {k₀ n L s c : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[(k₀ + t) % C.length]? = some (D t))
    (hvC : v ∉ C) (hyC : y ∉ C) (hvy : ¬ G.Adj v y)
    (hn2 : n % 2 = 0) (hL2 : L % 2 = 0) (hs2 : s % 2 = 0) (hc2 : c % 2 = 1)
    (hsL : s + 1 < L) (hLc : L + 1 ≤ c) (hcn : c + 1 ≤ n - 2)
    (hv : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1)))
    (hy : ∀ t, t < n → (G.Adj y (D t) ↔ (t = s ∨ t = s + 1 ∨ t = c ∨ t = c + 1))) :
    False := by
  classical
  have := Fintype.ofFinite V
  let E := C.rotate k₀
  obtain ⟨hE, hEn, hEget⟩ :=
    rim_rot hC hn hD hnn
  have hEpos : 0 < E.length := by simp [E, hn]
  have hED : ∀ t : ℕ, E[t % E.length]? = some (D t) := by
    intro t
    have ht : t % E.length < E.length := Nat.mod_lt _ hEpos
    rw [List.getElem?_eq_getElem ht, hEget (t % E.length) ht]
    congr 1
    apply rim_congr hD
    simp [E]
  have hne : v ≠ y := by
    intro heq
    have hLn : L < n := by omega
    have hvL : G.Adj v (D L) := (hv L hLn).2 (Or.inr (Or.inl rfl))
    have hyL : ¬ G.Adj y (D L) := by
      rw [hy L hLn]
      omega
    rw [heq] at hvL
    exact hyL hvL
  have hneven : Even n := Nat.even_iff.mpr hn2
  have hPodd : ¬ Even (L + 1) := by
    rw [Nat.not_even_iff]
    omega
  have hRQodd : ¬ Even ((s + 1) + (n - (c + 1))) := by
    rw [Nat.not_even_iff]
    omega
  have ⟨⟨⟨hF3, _⟩, _⟩, _⟩ := hG
  refine not_inF3_of_two_chord_config
    hF3 hE (by simpa [E] using hEn) hneven hED
    (show 0 < s + 1 by omega) (show s + 1 < L + 1 by omega)
    (show L + 1 < c + 1 by omega) (show c + 1 < n by omega)
    hPodd hRQodd (by simpa [E] using hvC) (by simpa [E] using hyC) hne hvy ?_ ?_
  · intro t ht
    rw [hv t ht]
    omega
  · intro t ht
    rw [hy t ht]
    omega

end PaperLib.PerfectGraph
