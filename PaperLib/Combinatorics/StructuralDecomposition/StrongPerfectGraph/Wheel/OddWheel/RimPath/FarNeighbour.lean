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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.RimPath.Arcs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.RimPath.CompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.TwoCompleteEdges.CrossingPath
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# A far neighbour gives a contradiction

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete. This part of the
development proves that if a path `P` of `C` has ends adjacent to `v` of opposite wheel parity, then
`v` has a neighbour inside `P` or `P` is a single edge. Let the path run from `D 0` to `D L`, and
let `D s, D (s + 1)` be its only `Y'`-complete vertices. This file treats the case where `v` has a
neighbour among `D (L + 2), …, D (n - 2)`. Holes through `v` and parts of the rim, the parity result
for holes, the theorem on short odd paths and the result on kites give a contradiction.

## Main results

* `false_of_far_neighbour`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Gluing two rim arcs through `v` produces a path off `Y'` with no `Y'`-complete edge. -/
private theorem path_pack {G : SimpleGraph V} {C : List V} {Y' : Set V} {v : V}
    {D : ℕ → V} {k n : ℕ} {A A₂ : List V} {a₁ b₁ mn mx e₁ e₂ c₁ β : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hvY' : v ∉ Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hA : IsPathFrom G A (D c₁) (D e₁))
    (hAmem : ∀ z, z ∈ A ↔ ∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t)
    (hA₂ : IsPathFrom G A₂ (D e₂) (D β))
    (hA₂mem : ∀ z, z ∈ A₂ ↔ ∃ t, mn ≤ t ∧ t ≤ mx ∧ z = D t)
    (hsep : b₁ + 1 < mn) (hmnmx : mn ≤ mx) (hmx : mx < n)
    (hwrap : ¬ (a₁ = 0 ∧ mx = n - 1))
    (he₁ : a₁ ≤ e₁ ∧ e₁ ≤ b₁) (he₂ : mn ≤ e₂ ∧ e₂ ≤ mx)
    (hv₁ : ∀ t, a₁ ≤ t → t ≤ b₁ → (G.Adj v (D t) ↔ t = e₁))
    (hv₂ : ∀ t, mn ≤ t → t ≤ mx → (G.Adj v (D t) ↔ t = e₂))
    (hvZ : ¬ VertexComplete G v Y')
    (hcA : ∀ t, a₁ ≤ t → t ≤ b₁ → VertexComplete G (D t) Y' → t = c₁)
    (hcA₂ : ∀ t, mn ≤ t → t ≤ mx → VertexComplete G (D t) Y' → t = β)
    (hc₁ : a₁ ≤ c₁ ∧ c₁ ≤ b₁) (hβ : mn ≤ β ∧ β ≤ mx) :
    IsPathFrom G (A ++ (v :: A₂)) (D c₁) (D β) ∧
      (∀ z, z ∈ A ++ (v :: A₂) ↔ ((∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t) ∨ z = v ∨
        (∃ t, mn ≤ t ∧ t ≤ mx ∧ z = D t))) ∧
      (∀ w ∈ A ++ (v :: A₂), w ∉ Y') ∧
      (¬ ∃ u ∈ A ++ (v :: A₂), ∃ w ∈ A ++ (v :: A₂), EdgeComplete G Y' u w) := by
  have hpath : IsPathFrom G (A ++ (v :: A₂)) (D c₁) (D β) :=
    glue_two_arcs hC hn hD hnn hvC hA hAmem hA₂ hA₂mem hsep hmnmx hmx hwrap he₁ he₂ hv₁ hv₂
  have hmem : ∀ z, z ∈ A ++ (v :: A₂) ↔ ((∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t) ∨ z = v ∨
      (∃ t, mn ≤ t ∧ t ≤ mx ∧ z = D t)) := by
    intro z
    rw [List.mem_append, List.mem_cons, hAmem z]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((hA₂mem z).mp h))
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((hA₂mem z).mpr h))
  refine ⟨hpath, hmem, ?_, ?_⟩
  · intro w hw
    rcases (hmem w).mp hw with ⟨t, -, -, rfl⟩ | rfl | ⟨t, -, -, rfl⟩
    · exact hCY' _ (rim_mem hn hD t)
    · exact hvY'
    · exact hCY' _ (rim_mem hn hD t)
  · rintro ⟨u, hu, w, hw, hE⟩
    have hidx : ∀ z, z ∈ A ++ (v :: A₂) → VertexComplete G z Y' →
        ∃ t, (t = c₁ ∨ t = β) ∧ z = D t := by
      intro z hz hcz
      rcases (hmem z).mp hz with ⟨t, h1, h2, rfl⟩ | rfl | ⟨t, h1, h2, rfl⟩
      · exact ⟨t, Or.inl (hcA t h1 h2 hcz), rfl⟩
      · exact absurd hcz hvZ
      · exact ⟨t, Or.inr (hcA₂ t h1 h2 hcz), rfl⟩
    obtain ⟨tu, htu, rfl⟩ := hidx u hu hE.2.1
    obtain ⟨tw, htw, rfl⟩ := hidx w hw hE.2.2
    have hcn : c₁ < n := by omega
    have hbn : β < n := by omega
    have hcase := (rim_adj hC hn hD hnn (show tu < n by omega) (show tw < n by omega)).mp hE.1
    have hne : tu ≠ tw := by
      rintro rfl
      exact G.irrefl hE.1
    rcases hcase with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · exact hwrap ⟨by omega, by omega⟩
    · omega

/-- For a closest pair `(α, β)` of a far rim neighbour of `v` and a far `Y'`-complete rim vertex,
the parity of `|α - β|` is even, because an odd value would produce an odd path from `D s` to `D β`
through `v` with no `Y'`-complete interior edge and no neighbour of `D (s + 1)`. -/
private theorem even_diff_of_closest_pair [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s α β : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hα1 : L + 2 ≤ α) (hα2 : α ≤ n - 2) (hvα : G.Adj v (D α))
    (hβ1 : L + 2 ≤ β) (hβ2 : β ≤ n - 2) (hcβ : VertexComplete G (D β) Y')
    (hAdjV : ∀ t, min α β ≤ t → t ≤ max α β → G.Adj v (D t) → t = α)
    (hComplete : ∀ t, min α β ≤ t → t ≤ max α β → VertexComplete G (D t) Y' → t = β)
    {A₂ : List V} (hA₂from : IsPathFrom G A₂ (D α) (D β))
    (hA₂mem : ∀ z, z ∈ A₂ ↔ ∃ t, min α β ≤ t ∧ t ≤ max α β ∧ z = D t)
    (hA₂len : A₂.length = max α β - min α β + 1) :
    (max α β - min α β) % 2 = 0 := by
  have hse2 : s % 2 = 0 := Nat.even_iff.mp hseven
  obtain ⟨hP2, hP2mem, hP2Y, hP2noedge⟩ :=
    path_pack (a₁ := 0) (b₁ := s) (c₁ := s) (e₁ := 0) (e₂ := α)
      hC hn hD hnn hvC hvY' hCY'
      (rimArc_reverse_isPathFrom hC hn hD hnn (Nat.zero_le s) (by omega))
      (fun z => mem_rimArc_reverse_iff hn hD hnn (Nat.zero_le s) (by omega))
      hA₂from hA₂mem
      (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun t h1 h2 => by
        rw [hvD t (by omega)]
        exact ⟨fun h => h.resolve_right (by omega), fun h => Or.inl h⟩)
      (fun t h1 h2 => ⟨fun hadj => hAdjV t h1 h2 hadj, fun he => by rw [he]; exact hvα⟩)
      hvZ
      (fun t h1 h2 hcomp => (honly t (by omega) hcomp).resolve_right (by omega))
      hComplete ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hP2len : ((rimArc C k 0 s).reverse ++ (v :: A₂)).length = s + 1 + 1 + A₂.length := by
    rw [List.length_append, List.length_reverse, rimArc_length C k 0 s (by omega), List.length_cons]
    omega
  have hP2even : Even (pathLength ((rimArc C k 0 s).reverse ++ (v :: A₂))) := by
    by_contra hcon
    rw [Nat.not_even_iff_odd] at hcon
    obtain ⟨wv, hwint, hadjw⟩ :=
      exists_interior_adj_of_vertexComplete G hBerge Y' hY'anti _ (D s) (D β)
        hP2 hP2Y hcon hcs hcβ hP2noedge (D (s + 1)) hcs1
    rw [mem_interior_iff_of_pathFrom hP2] at hwint
    obtain ⟨hwmem, hw1, _⟩ := hwint
    rcases (hP2mem wv).mp hwmem with ⟨t, h1, h2, rfl⟩ | rfl | ⟨t, h1, h2, rfl⟩
    · have hts : t ≠ s := fun h => hw1 (by rw [h])
      have := (rim_adj hC hn hD hnn (by omega : s + 1 < n) (by omega : t < n)).mp hadjw
      omega
    · have := (hvD (s + 1) (by omega)).mp hadjw.symm; omega
    · have := (rim_adj hC hn hD hnn (by omega : s + 1 < n) (by omega : t < n)).mp hadjw
      omega
  rw [pathLength.eq_1, hP2len, hA₂len, Nat.even_iff] at hP2even; omega

/-- Between any two indices `α, β` on the rim arc `[L + 2, n - 2]`, there is an induced rim path
from `D α` to `D β` whose vertices are precisely `{D t | min α β ≤ t ≤ max α β}`. -/
private theorem rim_path_between_indices {G : SimpleGraph V} {C : List V} {D : ℕ → V}
    {k n α β : ℕ} (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hα2 : α ≤ n - 2) (hβ2 : β ≤ n - 2) (hαpos : 0 < α) (hβpos : 0 < β) :
    ∃ A₂ : List V, IsPathFrom G A₂ (D α) (D β) ∧
      (∀ z, z ∈ A₂ ↔ ∃ t, min α β ≤ t ∧ t ≤ max α β ∧ z = D t) ∧
      A₂.length = max α β - min α β + 1 := by
  rcases le_total α β with h | h
  · refine ⟨rimArc C k α β, rimArc_isPathFrom_of_le hC hn hD hnn h (by omega), ?_, ?_⟩
    · intro z; rw [mem_rimArc_iff hn hD hnn h (by omega)]
      exact ⟨fun ⟨t, h1, h2, h3⟩ => ⟨t, by omega, by omega, h3⟩,
        fun ⟨t, h1, h2, h3⟩ => ⟨t, by omega, by omega, h3⟩⟩
    · rw [rimArc_length C k α β (by omega)]; omega
  · refine ⟨(rimArc C k β α).reverse, rimArc_reverse_isPathFrom hC hn hD hnn h (by omega), ?_, ?_⟩
    · intro z; rw [mem_rimArc_reverse_iff hn hD hnn h (by omega)]
      exact ⟨fun ⟨t, h1, h2, h3⟩ => ⟨t, by omega, by omega, h3⟩,
        fun ⟨t, h1, h2, h3⟩ => ⟨t, by omega, by omega, h3⟩⟩
    · rw [List.length_reverse, rimArc_length C k β α (by omega)]; omega

/-- Choosing a closest pair `(α, β)` among far rim neighbours of `v` and far `Y'`-complete
vertices forces `s = 0`, `L = 2`, `α = β`, and restricts every `Y'`-complete rim vertex outside
`{D 1, D 3}` to be adjacent to `v`. -/
private theorem far_neighbour_collapse [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y')
    (hyes : ∃ t, L + 2 ≤ t ∧ t ≤ n - 2 ∧ G.Adj v (D t)) :
    s = 0 ∧ L = 2 ∧ ∃ β, 4 ≤ β ∧ β ≤ n - 2 ∧ G.Adj v (D β) ∧ VertexComplete G (D β) Y' ∧
      ∀ t, t < n → VertexComplete G (D t) Y' → (t = 1 ∨ t = 3 ∨ G.Adj v (D t)) := by
  classical
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hLe2 : L % 2 = 0 := Nat.even_iff.mp hLeven
  have hse2 : s % 2 = 0 := Nat.even_iff.mp hseven
  obtain ⟨q₀, hq₀1, hq₀2, hq₀c⟩ := hfar
  obtain ⟨t₀, ht₀1, ht₀2, ht₀a⟩ := hyes
  obtain ⟨⟨α, β⟩, ⟨hα1, hα2, hvα, hβ1, hβ2, hcβ⟩, hminp⟩ :=
    exists_min_nat
      (fun p : ℕ × ℕ => L + 2 ≤ p.1 ∧ p.1 ≤ n - 2 ∧ G.Adj v (D p.1) ∧
        L + 2 ≤ p.2 ∧ p.2 ≤ n - 2 ∧ VertexComplete G (D p.2) Y')
      (fun p => (p.1 - p.2) + (p.2 - p.1))
      ⟨(t₀, q₀), ht₀1, ht₀2, ht₀a, hq₀1, hq₀2, hq₀c⟩
  have hAdjV : ∀ t, min α β ≤ t → t ≤ max α β → G.Adj v (D t) → t = α := fun t h1 h2 hadj => by
    have hb := hminp (t, β) ⟨by omega, by omega, hadj, hβ1, hβ2, hcβ⟩; simp only at hb; omega
  have hComplete : ∀ t, min α β ≤ t → t ≤ max α β → VertexComplete G (D t) Y' → t = β :=
    fun t h1 h2 hcomp => by
      have hb := hminp (α, t) ⟨hα1, hα2, hvα, by omega, by omega, hcomp⟩; simp only at hb; omega
  obtain ⟨A₂, hA₂from, hA₂mem, hA₂len⟩ :=
    rim_path_between_indices hC hn hD hnn hα2 hβ2 (by omega) (by omega)
  have hpar : (max α β - min α β) % 2 = 0 :=
    even_diff_of_closest_pair hBerge hC hn hD hnn hvC hn4 hvD hY'anti hvY' hvZ hCY' hseven hsL
      hcs hcs1 honly hα1 hα2 hvα hβ1 hβ2 hcβ hAdjV hComplete hA₂from hA₂mem hA₂len
  obtain ⟨hP3, hP3mem, hP3Y, hP3noedge⟩ :=
    path_pack (a₁ := s + 1) (b₁ := L) (c₁ := s + 1) (e₁ := L) (e₂ := α)
      hC hn hD hnn hvC hvY' hCY'
      (rimArc_isPathFrom_of_le hC hn hD hnn (by omega : s + 1 ≤ L) (by omega))
      (fun z => mem_rimArc_iff hn hD hnn (by omega : s + 1 ≤ L) (by omega))
      hA₂from hA₂mem
      (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun t h1 h2 => by
        rw [hvD t (by omega)]
        exact ⟨fun h => h.resolve_left (by omega), fun h => Or.inr h⟩)
      (fun t h1 h2 => ⟨fun hadj => hAdjV t h1 h2 hadj, fun he => by rw [he]; exact hvα⟩)
      hvZ
      (fun t h1 h2 hcomp => (honly t (by omega) hcomp).resolve_left (by omega))
      hComplete ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hP3len : (rimArc C k (s + 1) L ++ (v :: A₂)).length = (L - s) + 1 + A₂.length := by
    rw [List.length_append, rimArc_length C k (s + 1) L (by omega), List.length_cons]; omega
  have hP3odd : Odd (pathLength (rimArc C k (s + 1) L ++ (v :: A₂))) := by
    rw [pathLength.eq_1, hP3len, hA₂len, Nat.odd_iff]; omega
  have hlen3 : pathLength (rimArc C k (s + 1) L ++ (v :: A₂)) = 3 :=
    ((complete_edge_or_short_of_odd_path G hG.1 _ (D (s + 1)) (D β) hP3 hP3odd Y'
      (fun y hy hmem => hP3Y y hmem hy) hY'anti hcs1 hcβ).resolve_left hP3noedge).1
  rw [pathLength.eq_1, hP3len, hA₂len] at hlen3
  have hLs : L = s + 2 := by omega
  have hαβ : α = β := by omega
  have hint_adj := exists_interior_adj_of_vertexComplete G hBerge Y' hY'anti _ (D (s + 1))
    (D β) hP3 hP3Y hP3odd hcs1 hcβ hP3noedge
  have hstar : ∀ t, t < n → VertexComplete G (D t) Y' →
      (t = s + 1 ∨ t = s + 3 ∨ G.Adj v (D t)) := fun t ht hcomp => by
    obtain ⟨z, hzint, hadjz⟩ := hint_adj (D t) hcomp
    obtain ⟨hzm, hz1, hz2⟩ := (mem_interior_iff_of_pathFrom hP3).mp hzint
    rcases (hP3mem z).mp hzm with ⟨r, h1, h2, rfl⟩ | rfl | ⟨r, h1, h2, rfl⟩
    · have hrL : r = L := by have : r ≠ s + 1 := fun h => hz1 (by rw [h]); omega
      rcases (rim_adj hC hn hD hnn ht (by omega : L < n)).mp (hrL ▸ hadjz) with
        h | h | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · omega
      · omega
    · exact Or.inr (Or.inr hadjz.symm)
    · exact absurd (by rw [show r = β by omega]) hz2
  have hs0 : s = 0 := by
    rcases hstar s (by omega) hcs with h | h | h
    · omega
    · omega
    · exact ((hvD s (by omega)).mp h).resolve_right (by omega)
  refine ⟨hs0, by omega, β, by omega, hβ2, by rw [← hαβ]; exact hvα, hcβ, fun t ht hcomp => ?_⟩
  simpa [hs0] using hstar t ht hcomp

/-- Both `Y'` and `Y' ∪ {v}` have an even number of complete edges on `C`, since `Y'` is complete
to three vertices `{D 0, D 1, D β}` and `Y' ∪ {v}` is complete to the nonadjacent pair `{D 0, D β}`.
-/
private theorem even_completeEdges_Y'_and_union [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n β : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hn6 : 6 ≤ n)
    (hY'anti : AnticonnectedSet G Y') (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hcs : VertexComplete G (D 0) Y') (hcs1 : VertexComplete G (D 1) Y')
    (hD0v : G.Adj (D 0) v) (hβ1 : 4 ≤ β) (hβ2 : β ≤ n - 2)
    (hvβ : G.Adj v (D β)) (hcβ : VertexComplete G (D β) Y') :
    Even {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G Y' u w}.ncard ∧
    Even {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G (Y' ∪ {v}) u w}.ncard := by
  have hnadj0β : ¬ G.Adj (D 0) (D β) := fun hadj => by
    have := (rim_adj hC hn hD hnn (by omega) (by omega : β < n)).mp hadj; omega
  have hWanti : AnticonnectedSet G (Y' ∪ {v}) := anticonnectedSet_union_singleton hY'anti hvZ
  have hWC : ∀ w ∈ C, w ∉ Y' ∪ {v} := by
    intro w hwC hmem
    rcases hmem with h | h
    · exact hCY' w hwC h
    · rw [Set.mem_singleton_iff] at h; exact hvC (by rw [← h]; exact hwC)
  constructor
  · rcases (completeEdge_parity G hBerge Y' hY'anti C hCY').2 hC with h | ⟨a, b, hset, _, _⟩
    · exact h
    · exfalso
      have hmemD : ∀ t, t < n → VertexComplete G (D t) Y' → D t = a ∨ D t = b := fun t _ hc => by
        have hin : D t ∈ ({a, b} : Set V) := by rw [← hset]; exact ⟨rim_mem hn hD t, hc⟩
        exact hin
      have h0 := hmemD 0 (by omega) hcs
      have h1 := hmemD 1 (by omega) hcs1
      have hbb := hmemD β (by omega) hcβ
      have hne01 : D 0 ≠ D 1 := rim_ne hC hn hD hnn (by omega) (by omega) (by omega)
      have hne0b : D 0 ≠ D β := rim_ne hC hn hD hnn (by omega) (by omega) (by omega)
      have hne1b : D 1 ≠ D β := rim_ne hC hn hD hnn (by omega) (by omega) (by omega)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hbb with hbb | hbb
      all_goals first
        | exact hne01 (h0.trans h1.symm)
        | exact hne0b (h0.trans hbb.symm)
        | exact hne1b (h1.trans hbb.symm)
  · rcases (completeEdge_parity G hBerge (Y' ∪ {v}) hWanti C hWC).2 hC with
      h | ⟨a, b, hset, _, hadjab⟩
    · exact h
    · exfalso
      have hmemD : ∀ t, t < n → VertexComplete G (D t) (Y' ∪ {v}) → D t = a ∨ D t = b :=
        fun t _ hc => by
          have hin : D t ∈ ({a, b} : Set V) := by rw [← hset]; exact ⟨rim_mem hn hD t, hc⟩
          exact hin
      have h0 := hmemD 0 (by omega) (vertexComplete_union.mpr ⟨hcs, hD0v⟩)
      have hbb := hmemD β (by omega) (vertexComplete_union.mpr ⟨hcβ, hvβ.symm⟩)
      have hne0b : D 0 ≠ D β := rim_ne hC hn hD hnn (by omega) (by omega) (by omega)
      rcases h0 with h0 | h0 <;> rcases hbb with hbb | hbb
      · exact hne0b (h0.trans hbb.symm)
      · exact hnadj0β (by rw [h0, hbb]; exact hadjab)
      · exact hnadj0β (by rw [h0, hbb]; exact hadjab.symm)
      · exact hne0b (h0.trans hbb.symm)

/-- The arc counts for `Y' ∪ {v}` and `Y'` agree on the tail starting at position `k + 4`. -/
private theorem arcCount_tail_eq_of_star {G : SimpleGraph V}
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n : ℕ}
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n) (hn6 : 6 ≤ n)
    (hD0v : G.Adj (D 0) v)
    (hstar : ∀ t, t < n → VertexComplete G (D t) Y' → (t = 1 ∨ t = 3 ∨ G.Adj v (D t))) :
    arcCount G (Y' ∪ {v}) C (k + 4) (n - 4) = arcCount G Y' C (k + 4) (n - 4) := by
  classical
  have hWcomp : ∀ z : V, VertexComplete G z (Y' ∪ {v}) ↔ (VertexComplete G z Y' ∧ G.Adj z v) :=
    fun _ => vertexComplete_union
  have hWY : ∀ u w : V, EdgeComplete G (Y' ∪ {v}) u w → EdgeComplete G Y' u w :=
    fun u w h => ⟨h.1, ((hWcomp u).mp h.2.1).1, ((hWcomp w).mp h.2.2).1⟩
  refine arcCount_congr (n - 4) fun t ht => ?_
  have hm : ∀ Z : Set V, CycEdge G Z C (k + 4 + t)
      ↔ EdgeComplete G Z (D (4 + t)) (D (4 + t + 1)) := fun Z => by
    rw [show k + 4 + t = k + (4 + t) from by omega]
    exact cycEdge_iff_edgeComplete (hD (4 + t))
      (by rw [show k + (4 + t) + 1 = k + (4 + t + 1) from by omega]; exact hD (4 + t + 1))
  rw [hm, hm]
  refine ⟨fun h => hWY _ _ h, fun h => ⟨h.1, (hWcomp _).mpr ⟨h.2.1, ?_⟩,
    (hWcomp _).mpr ⟨h.2.2, ?_⟩⟩⟩
  · rcases hstar (4 + t) (by omega) h.2.1 with hh | hh | hh
    · omega
    · omega
    · exact hh.symm
  · by_cases hlast : 4 + t + 1 = n
    · have hDn : D (4 + t + 1) = D 0 :=
        rim_congr hD (by rw [hlast, hnn, Nat.mod_self, Nat.zero_mod])
      rw [hDn]; exact hD0v
    · rcases hstar (4 + t + 1) (by omega) h.2.2 with hh | hh | hh
      · omega
      · omega
      · exact hh.symm

/-- Comparing the parity of `Y'`-complete edges and `(Y' ∪ {v})`-complete edges on `C` forces the
edge `D 3 - D 4` to be `Y'`-complete with `v` adjacent to `D 4` and not `D 3`. -/
private theorem complete_edge_three_four [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n β : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hn6 : 6 ≤ n)
    (hvD : ∀ t, t ≤ 2 → (G.Adj v (D t) ↔ (t = 0 ∨ t = 2)))
    (hY'anti : AnticonnectedSet G Y') (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hcs : VertexComplete G (D 0) Y') (hcs1 : VertexComplete G (D 1) Y')
    (hD2nc : ¬ VertexComplete G (D 2) Y')
    (hβ1 : 4 ≤ β) (hβ2 : β ≤ n - 2) (hvβ : G.Adj v (D β)) (hcβ : VertexComplete G (D β) Y')
    (hstar : ∀ t, t < n → VertexComplete G (D t) Y' → (t = 1 ∨ t = 3 ∨ G.Adj v (D t))) :
    EdgeComplete G Y' (D 3) (D 4) ∧ G.Adj v (D 4) ∧ ¬ G.Adj v (D 3) := by
  classical
  have hadj01 : G.Adj (D 0) (D 1) :=
    (rim_adj hC hn hD hnn (by omega) (by omega)).mpr (Or.inl rfl)
  have hD0v : G.Adj (D 0) v := ((hvD 0 (by omega)).mpr (Or.inl rfl)).symm
  have hD1v : ¬ G.Adj v (D 1) := fun h => by rcases (hvD 1 (by omega)).mp h with h' | h' <;> omega
  have hWcomp : ∀ z : V, VertexComplete G z (Y' ∪ {v}) ↔ (VertexComplete G z Y' ∧ G.Adj z v) :=
    fun _ => vertexComplete_union
  have hWY : ∀ u w : V, EdgeComplete G (Y' ∪ {v}) u w → EdgeComplete G Y' u w :=
    fun u w h => ⟨h.1, ((hWcomp u).mp h.2.1).1, ((hWcomp w).mp h.2.2).1⟩
  obtain ⟨hevenY, hevenW⟩ := even_completeEdges_Y'_and_union hBerge hC hn hD hnn hvC hn6 hY'anti
    hvZ hCY' hcs hcs1 hD0v hβ1 hβ2 hvβ hcβ
  have hcount : ∀ Z : Set V,
      {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G Z u w}.ncard
        = arcCount G Z C k n := fun Z => by
    rw [ncard_yEdges_eq_cycCount (Y := Z) hC, ← arcCount_full (G := G) (C := C) Z k n hnn]
  have hCE : ∀ (Z : Set V) (m : ℕ),
      CycEdge G Z C (k + m) ↔ EdgeComplete G Z (D m) (D (m + 1)) := fun Z m =>
    cycEdge_iff_edgeComplete (hD m)
      (by rw [show k + m + 1 = k + (m + 1) from by omega]; exact hD (m + 1))
  have hCE0 : ∀ Z : Set V, CycEdge G Z C k ↔ EdgeComplete G Z (D 0) (D 1) := fun Z => by
    simpa using hCE Z 0
  have hsplit : ∀ Z : Set V, arcCount G Z C k n
      = arcCount G Z C k 1 + arcCount G Z C (k + 1) 1 + arcCount G Z C (k + 2) 1
        + arcCount G Z C (k + 3) 1 + arcCount G Z C (k + 4) (n - 4) := by
    intro Z
    have e1 := arcCount_split (G := G) (C := C) Z k 1 (n - 1)
    have e2 := arcCount_split (G := G) (C := C) Z (k + 1) 1 (n - 2)
    have e3 := arcCount_split (G := G) (C := C) Z (k + 2) 1 (n - 3)
    have e4 := arcCount_split (G := G) (C := C) Z (k + 3) 1 (n - 4)
    rw [show 1 + (n - 1) = n from by omega] at e1
    rw [show 1 + (n - 2) = n - 1 from by omega, show k + 1 + 1 = k + 2 from by omega] at e2
    rw [show 1 + (n - 3) = n - 2 from by omega, show k + 2 + 1 = k + 3 from by omega] at e3
    rw [show 1 + (n - 4) = n - 3 from by omega, show k + 3 + 1 = k + 4 from by omega] at e4
    omega
  have hY0 : arcCount G Y' C k 1 = 1 :=
    arcCount_one_pos ((hCE0 Y').mpr ⟨hadj01, hcs, hcs1⟩)
  have hW0 : arcCount G (Y' ∪ {v}) C k 1 = 0 :=
    arcCount_one_neg fun hcon => hD1v (((hWcomp (D 1)).mp ((hCE0 (Y' ∪ {v})).mp hcon).2.2).2).symm
  have hY1 : arcCount G Y' C (k + 1) 1 = 0 :=
    arcCount_one_neg fun hcon => hD2nc ((hCE Y' 1).mp hcon).2.2
  have hY2 : arcCount G Y' C (k + 2) 1 = 0 :=
    arcCount_one_neg fun hcon => hD2nc ((hCE Y' 2).mp hcon).2.1
  have hW1 : arcCount G (Y' ∪ {v}) C (k + 1) 1 = 0 :=
    arcCount_one_neg fun hcon => hD2nc (hWY _ _ ((hCE _ 1).mp hcon)).2.2
  have hW2 : arcCount G (Y' ∪ {v}) C (k + 2) 1 = 0 :=
    arcCount_one_neg fun hcon => hD2nc (hWY _ _ ((hCE _ 2).mp hcon)).2.1
  have htail := arcCount_tail_eq_of_star hD hnn hn6 hD0v hstar
  rw [hcount Y', hsplit Y', hY0, hY1, hY2, Nat.even_iff] at hevenY
  rw [hcount (Y' ∪ {v}), hsplit (Y' ∪ {v}), hW0, hW1, hW2, htail, Nat.even_iff] at hevenW
  have hc3W : ¬ CycEdge G (Y' ∪ {v}) C (k + 3) := fun hcW => by
    have hcY : CycEdge G Y' C (k + 3) := (hCE Y' 3).mpr (hWY _ _ ((hCE _ 3).mp hcW))
    rw [arcCount_one_pos hcY] at hevenY; rw [arcCount_one_pos hcW] at hevenW; omega
  have hc3Y : CycEdge G Y' C (k + 3) := by
    by_contra hncY
    rw [arcCount_one_neg hncY] at hevenY; rw [arcCount_one_neg hc3W] at hevenW; omega
  have hE3 : EdgeComplete G Y' (D 3) (D 4) := (hCE Y' 3).mp hc3Y
  have hD4v : G.Adj v (D 4) := by
    rcases hstar 4 (by omega) hE3.2.2 with h | h | h
    · omega
    · omega
    · exact h
  have hD3v : ¬ G.Adj v (D 3) := fun h =>
    hc3W ((hCE _ 3).mpr ⟨hE3.1, (hWcomp _).mpr ⟨hE3.2.1, h.symm⟩,
      (hWcomp _).mpr ⟨hE3.2.2, hD4v.symm⟩⟩)
  exact ⟨hE3, hD4v, hD3v⟩

/-- The six-vertex sequence `[D 1, D 2, D 3, D 4, v, D 0]` is nodup and has cyclic edges plus at
most the chord `D 2 - v` between indices `1` and `4`. -/
private theorem six_cycle_chord_edges {G : SimpleGraph V} {C : List V} {v : V} {D : ℕ → V}
    {k n : ℕ} (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hn6 : 6 ≤ n)
    (hv0 : G.Adj v (D 0)) (hv1 : ¬ G.Adj v (D 1)) (hv3 : ¬ G.Adj v (D 3)) (hv4 : G.Adj v (D 4)) :
    let H : List V := [D 1, D 2, D 3, D 4, v, D 0]
    H.Nodup ∧
      (∀ (a b : ℕ) (ha : a < H.length) (hb : b < H.length),
        (b = (a + 1) % 6 ∨ a = (b + 1) % 6) → G.Adj (H[a]'ha) (H[b]'hb)) ∧
      (∀ (a b : ℕ) (ha : a < H.length) (hb : b < H.length),
        G.Adj (H[a]'ha) (H[b]'hb) →
        b = (a + 1) % 6 ∨ a = (b + 1) % 6 ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1)) := by
  intro H
  have hneD : ∀ {a b : ℕ}, a < 5 → b < 5 → a ≠ b → D a ≠ D b :=
    fun ha hb hab => rim_ne hC hn hD hnn (by omega) (by omega) hab
  have hneV : ∀ {t : ℕ}, t < 5 → D t ≠ v := fun _ h => hvC (h ▸ rim_mem hn hD _)
  have hadjD : ∀ {a b : ℕ}, a < 5 → b < 5 →
      (G.Adj (D a) (D b) ↔ b = a + 1 ∨ a = b + 1) := fun ha hb => by
    rw [rim_adj hC hn hD hnn (by omega) (by omega)]
    exact ⟨by rintro (h | h | ⟨_, _⟩ | ⟨_, _⟩) <;> [exact Or.inl h; exact Or.inr h; omega; omega],
      by rintro (h | h) <;> [exact Or.inl h; exact Or.inr (Or.inl h)]⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [H, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hneD (by omega) (by omega) (by omega), hneD (by omega) (by omega) (by omega),
      hneD (by omega) (by omega) (by omega), hneV (by omega),
      hneD (by omega) (by omega) (by omega)⟩,
      ⟨hneD (by omega) (by omega) (by omega), hneD (by omega) (by omega) (by omega),
      hneV (by omega), hneD (by omega) (by omega) (by omega)⟩,
      ⟨hneD (by omega) (by omega) (by omega), hneV (by omega),
      hneD (by omega) (by omega) (by omega)⟩,
      ⟨hneV (by omega), hneD (by omega) (by omega) (by omega)⟩,
      fun h => hneV (by omega) h.symm⟩
  · intro a b ha hb hab
    have ha' : a < 6 := ha; have hb' : b < 6 := hb
    interval_cases a <;> interval_cases b <;>
      simp only [H, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
        Nat.reduceMod] at hab ⊢ <;>
      first
        | exact False.elim (by omega)
        | exact (hadjD (by omega) (by omega)).mpr (by omega)
        | exact hv0 | exact hv0.symm | exact hv4 | exact hv4.symm
  · intro a b ha hb hadj
    have ha' : a < 6 := ha; have hb' : b < 6 := hb
    interval_cases a <;> interval_cases b <;>
      simp only [H, List.getElem_cons_zero, List.getElem_cons_succ] at hadj ⊢ <;>
      first
        | exact absurd hadj G.irrefl
        | exact absurd hadj hv1 | exact absurd hadj.symm hv1
        | exact absurd hadj hv3 | exact absurd hadj.symm hv3
        | exact absurd ((hadjD (by omega) (by omega)).mp hadj) (by omega)
        | decide

/-- The six-cycle `D 1 - D 2 - D 3 - D 4 - v - D 0 - D 1` with chord `D 2 - v` and `Y'`-complete
set `{D 0, D 1, D 3, D 4}` contradicts `crossing_path_hits_yComplete` in `F₆`. -/
private theorem false_of_six_cycle_chord [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hn6 : 6 ≤ n)
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hcs : VertexComplete G (D 0) Y') (hcs1 : VertexComplete G (D 1) Y')
    (hD2nc : ¬ VertexComplete G (D 2) Y')
    (hE3 : EdgeComplete G Y' (D 3) (D 4))
    (hv0 : G.Adj v (D 0)) (hv1 : ¬ G.Adj v (D 1)) (hv2 : G.Adj v (D 2))
    (hv3 : ¬ G.Adj v (D 3)) (hv4 : G.Adj v (D 4)) : False := by
  have hneD : ∀ {a b : ℕ}, a < 5 → b < 5 → a ≠ b → D a ≠ D b :=
    fun ha hb hab => rim_ne hC hn hD hnn (by omega) (by omega) hab
  have hneV : ∀ {t : ℕ}, t < 5 → D t ≠ v := fun _ h => hvC (h ▸ rim_mem hn hD _)
  obtain ⟨hnodup, hcyc, hchords⟩ := six_cycle_chord_edges hC hn hD hnn hvC hn6 hv0 hv1 hv3 hv4
  have hcontra := crossing_path_hits_yComplete G hG
    ([D 1, D 2, D 3, D 4, v, D 0] : List V) 6 2 3 5 rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) hnodup hcyc
    (fun a b ha hb hadj => by
      rcases hchords a b ha hb hadj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩))
    Y'
    (by
      intro y hy hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hCY' _ (rim_mem hn hD 1) hy
      · exact hCY' _ (rim_mem hn hD 2) hy
      · exact hCY' _ (rim_mem hn hD 3) hy
      · exact hCY' _ (rim_mem hn hD 4) hy
      · exact hvY' hy
      · exact hCY' _ (rim_mem hn hD 0) hy)
    hY'anti
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact iff_of_true hcs1 (Or.inr (Or.inl rfl))
      · refine iff_of_false hD2nc ?_
        rintro (h | h | h | h) <;> exact hneD (by omega) (by omega) (by omega) h
      · exact iff_of_true hE3.2.1 (Or.inr (Or.inr (Or.inl rfl)))
      · exact iff_of_true hE3.2.2 (Or.inr (Or.inr (Or.inr rfl)))
      · refine iff_of_false hvZ ?_
        rintro (h | h | h | h) <;> exact (hneV (by omega)).symm h
      · exact iff_of_true hcs (Or.inl rfl))
    ([D 2, v] : List V) ⟨isPathList_pair hv2.symm, rfl, rfl⟩
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hCY' _ (rim_mem hn hD 2)
      · exact hvY')
    (by intro x hx; simp [interior] at hx)
  obtain ⟨wv, hwF, hwc⟩ := hcontra
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwF
  rcases hwF with rfl | rfl
  · exact hD2nc hwc
  · exact hvZ hwc

/-- Let `G` be in `F₆`, `C` a hole read from position `k` by `D`, and `v` off `C` adjacent to
exactly `D 0` and `D L` among `D 0, …, D L`, with `L` even and `L + 4 ≤ n`. Let `Y'` be an
anticonnected set disjoint from `C ∪ {v}` with `v` not `Y'`-complete, such that `D s` and
`D (s + 1)` are the only `Y'`-complete vertices on the arc, with `s` even, and some `D q` with
`L + 2 ≤ q ≤ n - 2` is `Y'`-complete. Then `v` has no neighbour `D t` with `L + 2 ≤ t ≤ n - 2`. -/
theorem false_of_far_neighbour [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hn6 : 6 ≤ n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y')
    (hyes : ∃ t, L + 2 ≤ t ∧ t ≤ n - 2 ∧ G.Adj v (D t)) :
    False := by
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨rfl, rfl, β, hβ1, hβ2, hvβ, hcβ, hstar⟩ :=
    far_neighbour_collapse hG hC hn hD hnn hvC hLeven hn4 hvD hY'anti hvY' hvZ hCY' hseven hsL
      hcs hcs1 honly hfar hyes
  have hD2nc : ¬ VertexComplete G (D 2) Y' := fun hcomp => by
    rcases honly 2 (by omega) hcomp with h | h <;> omega
  obtain ⟨hE3, hD4v, hD3v⟩ :=
    complete_edge_three_four hBerge hC hn hD hnn hvC hn6 hvD hY'anti hvZ hCY' hcs hcs1 hD2nc
      hβ1 hβ2 hvβ hcβ hstar
  exact false_of_six_cycle_chord hG hC hn hD hnn hvC hn6 hY'anti hvY' hvZ hCY' hcs hcs1 hD2nc hE3
    ((hvD 0 (by omega)).mpr (Or.inl rfl))
    (fun h => by rcases (hvD 1 (by omega)).mp h with h' | h' <;> omega)
    ((hvD 2 (by omega)).mpr (Or.inr rfl)) hD3v hD4v

end PaperLib.PerfectGraph
