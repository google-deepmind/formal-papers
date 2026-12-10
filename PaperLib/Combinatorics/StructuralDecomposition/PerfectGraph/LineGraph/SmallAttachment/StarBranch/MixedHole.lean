/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.CycleArc
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.MixedCycle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.MixedHoleFromCycle
import Mathlib.Tactic.TypeStar

/-!
# A hole through both parts of the clique at `c`

This file finds a hole of `G` inside the appearance through the rung of `q` that uses one neighbour
`a` of `p₁` in the clique at `c` and one non-neighbour. Cutting this hole at `a` and at one edge
gives two induced paths.

## Main results

* `arcs_of_hole`: a hole cut at a vertex and an edge gives two induced paths
* `exists_mixed_hole`: a hole through the rung and one neighbour of `p₁` in the clique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V}

/-! ### The two arcs of a hole cut at one vertex and one edge -/

section Arcs

variable {L : List V}

private theorem hole_cycle (hL : IsHoleList G L) :
    ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      (b = (a + 1) % L.length ∨ a = (b + 1) % L.length) → G.Adj L[a] L[b] :=
  fun a b ha hb hab => (hL.adj_iff a b ha hb).mpr hab

private theorem hole_induced (hL : IsHoleList G L) :
    ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      G.Adj L[a] L[b] →
        ((b = (a + 1) % L.length ∨ a = (b + 1) % L.length) ∨
          ((a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 0))) :=
  fun a b ha hb hab => Or.inl ((hL.adj_iff a b ha hb).mp hab)

/-- Cutting a hole `L` at the vertex `L[0]` and at the edge `L[k] L[k+1]` leaves two induced paths,
one from `L[1]` to `L[k]` and one from the last vertex of `L` back to `L[k+1]`. -/
theorem arcs_of_hole [Finite V] (hL : IsHoleList G L) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ L.length) (x₀ : V) :
    ∃ T₁ T₂ : List V,
      IsPathFrom G T₁ (L[1]'(by have := hL.four_le_length; omega)) (L[k]'(by omega)) ∧
      IsPathFrom G T₂ (L[L.length - 1]'(by have := hL.four_le_length; omega)) (L[k+1]'(by omega)) ∧
      (∀ x ∈ T₁, ∃ i, 1 ≤ i ∧ i ≤ k ∧ ∃ hi : i < L.length, L[i]'hi = x) ∧
      (∀ x ∈ T₂, ∃ i, k + 1 ≤ i ∧ i < L.length ∧ ∃ hi : i < L.length, L[i]'hi = x) := by
  have := Fintype.ofFinite V
  classical
  have hn4 : 4 ≤ L.length := hL.four_le_length
  have hnd : L.Nodup := hL.nodup
  set n := L.length with hn
  -- the first arc
  have h1 : IsPathFrom G (arc L x₀ 1 k)
      (cycAt L x₀ 1) (cycAt L x₀ (1 + k - 1)) := by
    refine arc_isPathFrom (hh := 0) (jj := 0) hnd hn4 (hole_cycle hL)
      (hole_induced hL) x₀ 1 k hk1 (by omega) ?_
    rintro t ht u hu ⟨hc1, hc2⟩
    rw [Nat.mod_eq_of_lt (show 1 + t < n by omega)] at hc1
    omega
  -- the second arc
  have h2 : IsPathFrom G (arc L x₀ (k+1) (n - 1 - k))
      (cycAt L x₀ (k+1))
      (cycAt L x₀ ((k+1) + (n - 1 - k) - 1)) := by
    refine arc_isPathFrom (hh := 0) (jj := 0) hnd hn4 (hole_cycle hL)
      (hole_induced hL) x₀ (k+1) (n - 1 - k) (by omega) (by omega) ?_
    rintro t ht u hu ⟨hc1, hc2⟩
    rw [Nat.mod_eq_of_lt (show k + 1 + t < n by omega)] at hc1
    omega
  refine ⟨arc L x₀ 1 k,
    (arc L x₀ (k+1) (n - 1 - k)).reverse, ?_, ?_, ?_, ?_⟩
  · have e1 : cycAt L x₀ 1 = L[1]'(by omega) :=
      cycAt_of_lt (by omega)
    have e2 : cycAt L x₀ (1 + k - 1) = L[k]'(by omega) := by
      rw [show 1 + k - 1 = k by omega]; exact cycAt_of_lt (by omega)
    rw [e1, e2] at h1; exact h1
  · have e1 : cycAt L x₀ (k+1) = L[k+1]'(by omega) :=
      cycAt_of_lt (by omega)
    have e2 : cycAt L x₀ ((k+1) + (n - 1 - k) - 1) = L[n - 1]'(by omega) := by
      rw [show (k+1) + (n - 1 - k) - 1 = n - 1 by omega]
      exact cycAt_of_lt (by omega)
    rw [e1, e2] at h2
    exact isPathFrom_reverse h2
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff L x₀ 1 k x).mp hx
    exact ⟨1 + t, by omega, by omega, by omega,
      (cycAt_of_lt (by omega : 1 + t < L.length)).symm⟩
  · intro x hx
    rw [List.mem_reverse] at hx
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff L x₀ (k+1) (n - 1 - k) x).mp hx
    exact ⟨k + 1 + t, by omega, by omega, by omega,
      (cycAt_of_lt (by omega : k + 1 + t < L.length)).symm⟩

private theorem mem_arc_one (hL : IsHoleList G L) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ L.length)
    (x₀ : V) : (L[1]'(by have := hL.four_le_length; omega)) ∈ arc L x₀ 1 k := by
  rw [mem_arc_iff]
  exact ⟨0, by omega, (cycAt_of_lt (by omega : (1:ℕ) < L.length)).symm⟩

end Arcs

/-! ### The hole -/

variable {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- If `c` is not on `q`, `r, s` are adjacent vertices of the rung of `q`, and `p₁` is adjacent to
some but not all of the clique at `c`, then there is a hole `L` inside the appearance that starts at
a neighbour `a` of `p₁` in the clique at `c`. Its only vertex in that clique adjacent to `p₁` is
`a`, and it passes through the rung of `q`. -/
theorem exists_mixed_hole (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    (r s : V) (hr : r ∈ edgeImage φ (trackEdges q)) (hs : s ∈ edgeImage φ (trackEdges q))
    (hrs : G.Adj r s)
    (hA : ∃ a ∈ N c, G.Adj p₁ a) (hB : ∃ b ∈ N c, ¬ G.Adj p₁ b) :
    ∃ (L : List V) (a : V) (k : ℕ),
      IsHoleList G L ∧ (∀ x ∈ L, x ∈ K) ∧ L.head? = some a ∧
      a ∈ N c ∧ G.Adj p₁ a ∧
      (∀ x ∈ L, x ≠ a → ¬ G.Adj p₁ x) ∧
      1 ≤ k ∧ k + 2 ≤ L.length ∧ L[k]? = some r ∧ L[k+1]? = some s := by
  classical
  set Av : Set (Fin n) :=
    {x : Fin n | ∃ he : s(c, x) ∈ H.edgeSet, G.Adj p₁ (↑(φ ⟨s(c, x), he⟩) : V)} with hAv
  obtain ⟨a, haN, hpa⟩ := hA
  obtain ⟨b, hbN, hpb⟩ := hB
  rw [StarBranchContext.star_eq h c] at haN hbN
  obtain ⟨eA, heA, heAc, haeq⟩ := haN
  obtain ⟨eB, heB, heBc, hbeq⟩ := hbN
  obtain ⟨yA, rfl⟩ := Sym2.mem_iff_exists.mp heAc.2
  obtain ⟨yB, rfl⟩ := Sym2.mem_iff_exists.mp heBc.2
  have hAne : ∃ x, H.Adj c x ∧ x ∈ Av :=
    ⟨yA, heA, heA, by rw [← haeq]; exact hpa⟩
  have hBne : ∃ x, H.Adj c x ∧ x ∉ Av := by
    refine ⟨yB, heB, ?_⟩
    rintro ⟨he, hadj⟩
    exact hpb (by rw [hbeq]; exact hadj)
  obtain ⟨Q, D, w₁, w₂, xA, xB, j, hAedge, hxAmem, hBedge, hxBmem,
      hQ, hQ2, hQe, hD, hD3, hdisj, hj1, hj2, hcj, hxA', hxB'⟩ :=
    exists_mixed_track h hcq Av hAne hBne
  have hAadj : ∀ he : s(c, xA) ∈ H.edgeSet, G.Adj p₁ (↑(φ ⟨s(c, xA), he⟩) : V) := by
    obtain ⟨he0, hadj⟩ := hxAmem
    intro he
    exact hadj
  have hBadj : ∀ he : s(c, xB) ∈ H.edgeSet, ¬ G.Adj p₁ (↑(φ ⟨s(c, xB), he⟩) : V) := by
    intro he hadj
    exact hxBmem ⟨he, hadj⟩
  refine exists_hole h hQ hQ2 hD hD3 hdisj hj1 hj2 hcj hxA' hxB'
    hAedge hAadj hBadj ?_ ?_ hrs
  · rw [hQe]; exact hr
  · rw [hQe]; exact hs

end PaperLib.PerfectGraph
