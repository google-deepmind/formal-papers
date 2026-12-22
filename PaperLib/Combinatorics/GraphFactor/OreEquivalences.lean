module

public import PaperLib.Combinatorics.GraphFactor.BipartiteFactor

import Mathlib.Algebra.BigOperators.Fin

/-!
# Six-Way Ore Equivalences for Bipartite Multigraph `f`-Factors

This module builds on the canonical bipartite `(g, f)`-factor and Ore theorem in
`PaperLib.Combinatorics.GraphFactor.BipartiteFactor` (`Graph.HasFFactor`,
`Graph.betweenEdgeCount`, `Graph.IsBipartition.hasFFactor_iff_ore`) to derive all six classical
balanced formulations of Ore's `f`-factor criterion for finite-edge bipartite multigraphs:

1. left cut form: `∑ x ∈ A, f x ≤ ∑ y ∈ B, f y + e_G(A, Y \ B)`;
2. right cut form: `∑ y ∈ B, f y ≤ ∑ x ∈ A, f x + e_G(X \ A, B)`;
3. left `min` form: `∑ x ∈ A, f x ≤ ∑ y ∈ Y, min (f y) (e_G({y}, A))`;
4. right `min` form: `∑ y ∈ B, f y ≤ ∑ x ∈ X, min (f x) (e_G({x}, B))`;
5. left truncated-difference form: `∑ y ∈ Y, (f y - e_G({y}, X \ A)) ≤ ∑ x ∈ A, f x`;
6. right truncated-difference form: `∑ x ∈ X, (f x - e_G({x}, Y \ B)) ≤ ∑ y ∈ B, f y`.

## Main declarations

* `Graph.sum_min_add_sum_sub_betweenEdgeCount_eq`: additive decomposition of `∑ y ∈ Y, f y` into
  the `min` sum and truncated-difference sum against `Graph.betweenEdgeCount`.
* `Graph.IsBipartition.isLeast_sum_add_betweenEdgeCount_sdiff`,
  `Graph.IsBipartition.forall_subset_le_sum_add_betweenEdgeCount_iff`: variational attainment
  (`IsLeast`) and lower-bound equivalence between cut sums and `min` sums.
* `Graph.forall_cut_left_iff_forall_cut_right`,
  `Graph.forall_subset_le_sum_min_iff_forall_subset_sum_sub_le`: balanced pure-sum
  duality across the two bipartition sides and between `min` and truncated-difference forms.
* `Graph.IsBipartition.hasFFactor_iff_ore_cut_left`,
  `Graph.IsBipartition.hasFFactor_iff_ore_cut_right`,
  `Graph.IsBipartition.hasFFactor_iff_ore_min_right`,
  `Graph.IsBipartition.hasFFactor_iff_ore_sub_left`,
  `Graph.IsBipartition.hasFFactor_iff_ore_sub_right`,
  `Graph.IsBipartition.tfae_hasFFactor_ore`: all six balanced Ore characterizations and unified
  `List.TFAE` on `Graph.HasFFactor`.

## References

* Amin Bahmanian, *Ryser's Theorem for $\rho$-latin Rectangles*, arXiv:2201.04793 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Graph

universe u v

namespace Graph

/-! ### Additive `min` and Truncated-Difference Identity -/

/-- Split-sum identity decomposing `∑ y ∈ Y, f y` into the `min` sum and truncated-difference sum
against `G.betweenEdgeCount {y.1} S`. -/
theorem sum_min_add_sum_sub_betweenEdgeCount_eq {α : Type u} {β : Type v} (G : Graph α β)
    (f : V(G) → ℕ) (Y : Finset V(G)) (S : Set α) :
    ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} S) +
        ∑ y ∈ Y, (f y - G.betweenEdgeCount {y.val} S) =
      ∑ y ∈ Y, f y := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by omega

/-! ### Variational Attainment and Six-Way Ore Equivalences -/

namespace IsBipartition

variable {α : Type u} {β : Type v} {G : Graph α β} {X Y : Finset V(G)}

/-- Variational attainment for the Ore cut expression: for `A ⊆ X`, the minimum of
`∑ y ∈ B, f y + e_G(A, Y \ B)` over all `B ⊆ Y` is attained and equals
`∑ y ∈ Y, min (f y) (e_G({y}, A))`. -/
theorem isLeast_sum_add_betweenEdgeCount_sdiff [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) {A : Finset V(G)} (hAX : A ⊆ X) :
    IsLeast
      {n : ℕ | ∃ B ⊆ Y,
        ∑ y ∈ B, f y +
          G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) = n}
      (∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))))) := by
  have hcross : ∀ B ⊆ Y,
      G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
        (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) =
      ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) := by
    intro B _
    rw [G.betweenEdgeCount_eq_sum_right (hXY.disjoint.mono hAX Finset.sdiff_subset)]
    exact Finset.sum_congr rfl fun y _ ↦ G.betweenEdgeCount_symm _ {y.val}
  refine ⟨?_, ?_⟩
  · let B₀ : Finset V(G) :=
      Y.filter fun y ↦ f y ≤ G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))
    have hB₀ : B₀ ⊆ Y := Finset.filter_subset _ Y
    refine ⟨B₀, hB₀, ?_⟩
    rw [hcross B₀ hB₀]
    have hsum1 :
        ∑ y ∈ B₀, f y =
          ∑ y ∈ B₀, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact (min_eq_left (Finset.mem_filter.mp hy).2).symm
    have hsum2 :
        ∑ y ∈ Y \ B₀, G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) =
          ∑ y ∈ Y \ B₀, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' := Finset.mem_sdiff.mp hy
      have hnot : ¬ f y ≤ G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) := fun hle ↦
        hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, hle⟩)
      exact (min_eq_right (Nat.le_of_not_ge hnot)).symm
    rw [hsum1, hsum2, add_comm, Finset.sum_sdiff hB₀]
  · rintro _ ⟨B, hB, rfl⟩
    rw [hcross B hB, ← Finset.sum_sdiff hB, add_comm (∑ y ∈ Y \ B, _)]
    exact add_le_add
      (Finset.sum_le_sum fun y _ ↦ min_le_left _ _)
      (Finset.sum_le_sum fun y _ ↦ min_le_right _ _)

/-- Lower-bound equivalence for the Ore cut expression: for `A ⊆ X`, `k` lies below
`∑ y ∈ B, f y + e_G(A, Y \ B)` for every `B ⊆ Y` if and only if
`k ≤ ∑ y ∈ Y, min (f y) (e_G({y}, A))`. -/
theorem forall_subset_le_sum_add_betweenEdgeCount_iff [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) {A : Finset V(G)} (hAX : A ⊆ X) (k : ℕ) :
    (∀ B ⊆ Y,
        k ≤ ∑ y ∈ B, f y +
          G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ↔
      k ≤ ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
  have hleast := hXY.isLeast_sum_add_betweenEdgeCount_sdiff f hAX
  refine ⟨fun h ↦ ?_, fun h B hB ↦ h.trans (hleast.2 ⟨B, hB, rfl⟩)⟩
  obtain ⟨B₀, hB₀, hEq⟩ := hleast.1
  exact hEq ▸ h B₀ hB₀

end IsBipartition

/-- Under balanced total capacities `∑ x ∈ X, f x = ∑ y ∈ Y, f y`, the left and right Ore cut
inequalities are equivalent. -/
theorem forall_cut_left_iff_forall_cut_right {α : Type u} {β : Type v} (G : Graph α β)
    [DecidableEq V(G)] {X Y : Finset V(G)} (f : V(G) → ℕ)
    (hbal : ∑ x ∈ X, f x = ∑ y ∈ Y, f y) :
    (∀ A ⊆ X, ∀ B ⊆ Y,
        ∑ x ∈ A, f x ≤ ∑ y ∈ B, f y +
          G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ↔
      (∀ B ⊆ Y, ∀ A ⊆ X,
        ∑ y ∈ B, f y ≤ ∑ x ∈ A, f x +
          G.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
            (Subtype.val '' (B : Set V(G)))) := by
  constructor
  · intro h B hB A hA
    have hcut := h (X \ A) Finset.sdiff_subset (Y \ B) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hB] at hcut
    have hsX : ∑ x ∈ X \ A, f x + ∑ x ∈ A, f x = ∑ x ∈ X, f x := Finset.sum_sdiff hA
    have hsY : ∑ y ∈ Y \ B, f y + ∑ y ∈ B, f y = ∑ y ∈ Y, f y := Finset.sum_sdiff hB
    omega
  · intro h A hA B hB
    have hcut := h (Y \ B) Finset.sdiff_subset (X \ A) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hA] at hcut
    have hsX : ∑ x ∈ X \ A, f x + ∑ x ∈ A, f x = ∑ x ∈ X, f x := Finset.sum_sdiff hA
    have hsY : ∑ y ∈ Y \ B, f y + ∑ y ∈ B, f y = ∑ y ∈ Y, f y := Finset.sum_sdiff hB
    omega

/-- Under balanced total capacities `∑ x ∈ X, f x = ∑ y ∈ Y, f y`, the Ore `min` inequality on
subsets `A ⊆ X` is equivalent to the truncated-difference inequality
`∀ A ⊆ X, ∑ y ∈ Y, (f y - e_G({y}, X \ A)) ≤ ∑ x ∈ A, f x`. -/
theorem forall_subset_le_sum_min_iff_forall_subset_sum_sub_le {α : Type u} {β : Type v}
    (G : Graph α β) [DecidableEq V(G)] {X Y : Finset V(G)} (f : V(G) → ℕ)
    (hbal : ∑ x ∈ X, f x = ∑ y ∈ Y, f y) :
    (∀ A ⊆ X,
        ∑ x ∈ A, f x ≤
          ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))))) ↔
      (∀ A ⊆ X,
        ∑ y ∈ Y, (f y - G.betweenEdgeCount {y.val}
          (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))) ≤ ∑ x ∈ A, f x) := by
  constructor
  · intro h A hA
    have hmin := h (X \ A) Finset.sdiff_subset
    have hsX : ∑ x ∈ X \ A, f x + ∑ x ∈ A, f x = ∑ x ∈ X, f x := Finset.sum_sdiff hA
    have hsY := sum_min_add_sum_sub_betweenEdgeCount_eq G f Y
      (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
    omega
  · intro h A hA
    have hsub := h (X \ A) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hA] at hsub
    have hsX : ∑ x ∈ X \ A, f x + ∑ x ∈ A, f x = ∑ x ∈ X, f x := Finset.sum_sdiff hA
    have hsY := sum_min_add_sum_sub_betweenEdgeCount_eq G f Y (Subtype.val '' (A : Set V(G)))
    omega

namespace IsBipartition

variable {α : Type u} {β : Type v} {G : Graph α β} {X Y : Finset V(G)}

/-- **Ore's `f`-Factor Theorem (Left Cut Form)**: for a finite-edge multigraph `G` with bipartition
`(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor if and only if
`∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `A ⊆ X`, `B ⊆ Y` satisfy
`∑ x ∈ A, f x ≤ ∑ y ∈ B, f y + e_G(A, Y \ B)`. -/
theorem hasFFactor_iff_ore_cut_left [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ A ⊆ X, ∀ B ⊆ Y,
          ∑ x ∈ A, f x ≤ ∑ y ∈ B, f y +
            G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
              (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) := by
  rw [hXY.hasFFactor_iff_ore f]
  exact and_congr_right fun _ ↦
    forall₂_congr fun A hAX ↦ (hXY.forall_subset_le_sum_add_betweenEdgeCount_iff f hAX _).symm

/-- **Ore's `f`-Factor Theorem (Right Cut Form)**: for a finite-edge multigraph `G` with bipartition
`(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor if and only if
`∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `B ⊆ Y`, `A ⊆ X` satisfy
`∑ y ∈ B, f y ≤ ∑ x ∈ A, f x + e_G(X \ A, B)`. -/
theorem hasFFactor_iff_ore_cut_right [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ B ⊆ Y, ∀ A ⊆ X,
          ∑ y ∈ B, f y ≤ ∑ x ∈ A, f x +
            G.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
              (Subtype.val '' (B : Set V(G))) := by
  rw [hXY.hasFFactor_iff_ore_cut_left f]
  exact and_congr_right fun hbal ↦ G.forall_cut_left_iff_forall_cut_right f hbal

/-- **Ore's `f`-Factor Theorem (Right `min` Form)**: for a finite-edge multigraph `G` with
bipartition `(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor if and
only if `∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `B ⊆ Y` satisfies
`∑ y ∈ B, f y ≤ ∑ x ∈ X, min (f x) (e_G({x}, B))`. -/
theorem hasFFactor_iff_ore_min_right [Finite E(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ B ⊆ Y, ∑ y ∈ B, f y ≤
          ∑ x ∈ X, min (f x) (G.betweenEdgeCount {x.val} (Subtype.val '' (B : Set V(G)))) := by
  rw [hXY.symm.hasFFactor_iff_ore f, eq_comm]

/-- **Ore's `f`-Factor Theorem (Left Truncated-Difference Form)**: for a finite-edge multigraph `G`
with bipartition `(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor if
and only if `∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `A ⊆ X` satisfies
`∑ y ∈ Y, (f y - e_G({y}, X \ A)) ≤ ∑ x ∈ A, f x`. -/
theorem hasFFactor_iff_ore_sub_left [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ A ⊆ X,
          ∑ y ∈ Y, (f y - G.betweenEdgeCount {y.val}
            (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))) ≤ ∑ x ∈ A, f x := by
  rw [hXY.hasFFactor_iff_ore f]
  exact and_congr_right fun hbal ↦
    G.forall_subset_le_sum_min_iff_forall_subset_sum_sub_le f hbal

/-- **Ore's `f`-Factor Theorem (Right Truncated-Difference Form)**: for a finite-edge multigraph
`G` with bipartition `(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor
if and only if `∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `B ⊆ Y` satisfies
`∑ x ∈ X, (f x - e_G({x}, Y \ B)) ≤ ∑ y ∈ B, f y`. -/
theorem hasFFactor_iff_ore_sub_right [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ B ⊆ Y,
          ∑ x ∈ X, (f x - G.betweenEdgeCount {x.val}
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤ ∑ y ∈ B, f y := by
  rw [hXY.hasFFactor_iff_ore_min_right f]
  exact and_congr_right fun hbal ↦
    G.forall_subset_le_sum_min_iff_forall_subset_sum_sub_le f hbal.symm

/-- **Ore's `f`-Factor Theorem (Six-Way TFAE)**: for a finite-edge multigraph `G` with bipartition
`(X, Y)` and vertex target function `f : V(G) → ℕ`, `G.HasFFactor f` is equivalent to all six
classical balanced Ore conditions (left/right cut, left/right `min`, and left/right
truncated-difference). -/
theorem tfae_hasFFactor_ore [Finite E(G)] [DecidableEq V(G)]
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    List.TFAE
      [G.HasFFactor f,
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ A ⊆ X, ∀ B ⊆ Y,
           ∑ x ∈ A, f x ≤ ∑ y ∈ B, f y +
             G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
               (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))),
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ B ⊆ Y, ∀ A ⊆ X,
           ∑ y ∈ B, f y ≤ ∑ x ∈ A, f x +
             G.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
               (Subtype.val '' (B : Set V(G))),
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ A ⊆ X, ∑ x ∈ A, f x ≤
           ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))),
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ B ⊆ Y, ∑ y ∈ B, f y ≤
           ∑ x ∈ X, min (f x) (G.betweenEdgeCount {x.val} (Subtype.val '' (B : Set V(G)))),
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ A ⊆ X,
           ∑ y ∈ Y, (f y - G.betweenEdgeCount {y.val}
             (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))) ≤ ∑ x ∈ A, f x,
       ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
         ∀ B ⊆ Y,
           ∑ x ∈ X, (f x - G.betweenEdgeCount {x.val}
             (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤ ∑ y ∈ B, f y] := by
  tfae_have 1 ↔ 2 := hXY.hasFFactor_iff_ore_cut_left f
  tfae_have 1 ↔ 3 := hXY.hasFFactor_iff_ore_cut_right f
  tfae_have 1 ↔ 4 := hXY.hasFFactor_iff_ore f
  tfae_have 1 ↔ 5 := hXY.hasFFactor_iff_ore_min_right f
  tfae_have 1 ↔ 6 := hXY.hasFFactor_iff_ore_sub_left f
  tfae_have 1 ↔ 7 := hXY.hasFFactor_iff_ore_sub_right f
  tfae_finish

end IsBipartition

end Graph
