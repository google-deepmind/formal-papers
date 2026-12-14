/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CyclicPositions
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.IndexedConfig
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.RimIndexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.TransitionArcs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.TwoCompleteEdges.CrossingPathRotated
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Where the end of the path sees the hole

In the setting of the attachment theorem for odd wheels, the last vertex `f_k` of the attaching path
has no neighbour on the hole far from the two ends of its attachment. A third hole through `f_k` and
the theorem on holes with one complete edge show that `p₁` is `Y`-complete. Parity arguments then
rule out the far neighbours on both sides.

## Main results

* `even_of_clean`: a clean path is even
* `exists_arc_between`: an arc of the hole between two positions
* `no_far_neighbours_of_path_end`: `f_k` has no far neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### Even parity of a path with `Y`-complete ends and clean interior -/

/-- Let `G` be Berge and `Y` anticonnected. Let `W` be a path off `Y` with at least three vertices,
`Y`-complete ends, and no `Y`-complete internal vertex. If some `Y`-complete vertex `z` has no
neighbour in the interior of `W`, then `W` has even length. -/
theorem even_of_clean [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G) {Y : Set V}
    (hYanti : AnticonnectedSet G Y) {W : List V} {u v z : V}
    (hW : IsPathFrom G W u v) (h3 : 3 ≤ W.length) (hWY : ∀ w ∈ W, w ∉ Y)
    (huY : VertexComplete G u Y) (hvY : VertexComplete G v Y)
    (hint : ∀ w ∈ interior W, ¬ VertexComplete G w Y)
    (hzY : VertexComplete G z Y) (hznbr : ∀ w ∈ interior W, ¬ G.Adj z w) :
    Even (pathLength W) := by
  classical
  by_contra hcon
  have hodd : Odd (pathLength W) := Nat.not_even_iff_odd.mp hcon
  have hW0 : (W[0]'(by omega)) = u := getElem_zero_of_head? hW.2.1 (by omega)
  have hWl : (W[W.length - 1]'(by omega)) = v :=
    getElem_last_of_getLast? hW.2.2 (by omega)
  have hends : ∀ x : V, x ∈ W → VertexComplete G x Y → x = u ∨ x = v := by
    intro x hxW hxY
    by_contra hc
    push Not at hc
    exact hint x ((mem_interior_iff_of_pathFrom hW).mpr ⟨hxW, hc.1, hc.2⟩) hxY
  have hnoedge : ¬ ∃ p ∈ W, ∃ r ∈ W, EdgeComplete G Y p r := by
    rintro ⟨p, hpW, r, hrW, hadj, hpY, hrY⟩
    have huv : G.Adj u v := by
      rcases hends p hpW hpY with rfl | rfl <;> rcases hends r hrW hrY with rfl | rfl
      · exact absurd rfl hadj.ne
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hadj.ne
    rw [← hW0, ← hWl] at huv
    exact path_ends_not_adj hW.1 h3 huv
  obtain ⟨w, hwint, hwadj⟩ :=
    exists_interior_adj_of_vertexComplete G hBerge Y hYanti W u v hW hWY hodd huY
      hvY hnoedge z hzY
  exact hznbr w hwint hwadj

/-! ### The arc of the rim between two prescribed cyclic positions -/

/-- For a hole `D` and two positions `β + g` and `β + h` that are not too far apart, there is a path
along `D` between the vertices at these positions. -/
theorem exists_arc_between {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) (β g h : ℕ) (hlen : max g h + 2 ≤ min g h + D.length) :
    ∃ A : List V, IsPathFrom G A (cyc D hpos (β + g)) (cyc D hpos (β + h)) ∧
      A.length = max g h - min g h + 1 ∧
      (∀ w : V, w ∈ A ↔ ∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧ cyc D hpos (β + z) = w) := by
  classical
  rcases Nat.le_total g h with hgh | hgh
  · refine ⟨cycArc D hpos (β + g) (h - g + 1), ?_, ?_, ?_⟩
    · have := cycArc_isPathFrom hD hpos (a := β + g) (L := h - g + 1) (by omega) (by omega)
      rw [show β + g + (h - g + 1) - 1 = β + h by omega] at this
      exact this
    · rw [cycArc_length]; omega
    · intro w
      rw [mem_cycArc hpos]
      constructor
      · rintro ⟨t, ht, hte⟩
        exact ⟨g + t, by omega, by omega,
          by rw [show β + (g + t) = β + g + t by omega]; exact hte⟩
      · rintro ⟨z, h1, h2, hze⟩
        refine ⟨z - g, by omega, ?_⟩
        rw [show β + g + (z - g) = β + z by omega]
        exact hze
  · refine ⟨(cycArc D hpos (β + h) (g - h + 1)).reverse, ?_, ?_, ?_⟩
    · have := cycArc_isPathFrom hD hpos (a := β + h) (L := g - h + 1) (by omega) (by omega)
      rw [show β + h + (g - h + 1) - 1 = β + g by omega] at this
      exact isPathFrom_reverse this
    · rw [List.length_reverse, cycArc_length]; omega
    · intro w
      rw [List.mem_reverse, mem_cycArc hpos]
      constructor
      · rintro ⟨t, ht, hte⟩
        exact ⟨h + t, by omega, by omega,
          by rw [show β + (h + t) = β + h + t by omega]; exact hte⟩
      · rintro ⟨z, h1, h2, hze⟩
        refine ⟨z - h, by omega, ?_⟩
        rw [show β + h + (z - h) = β + z by omega]
        exact hze

/-- A one-vertex list is a path from that vertex to itself. -/
private theorem isPathFrom_singleton {G : SimpleGraph V} (x : V) : IsPathFrom G [x] x x :=
  ⟨isPathList_singleton G x, rfl, rfl⟩

/-- Adjacent positions on a hole `D` shifted by `β` are consecutive modulo `C.length`. -/
private theorem rim_adj_indices {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hDpos : 0 < D.length) {n β s t : ℕ} (hDn : D.length = n) (hs : s < n) (ht : t < n)
    (hadj : G.Adj (cyc D hDpos (β + s)) (cyc D hDpos (β + t))) :
    t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = n - 1) ∨ (t = 0 ∧ s = n - 1) := by
  rw [cyc_adj hD hDpos, hDn] at hadj
  rcases hadj with h | h
  · have h2 : t ≡ s + 1 [MOD n] := Nat.ModEq.add_left_cancel' β (by rw [← Nat.add_assoc]; exact h)
    rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at h2
    by_cases hsl : s + 1 < n
    · rw [Nat.mod_eq_of_lt hsl] at h2; omega
    · rw [show s + 1 = n by omega, Nat.mod_self] at h2; omega
  · have h2 : s ≡ t + 1 [MOD n] := Nat.ModEq.add_left_cancel' β (by rw [← Nat.add_assoc]; exact h)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at h2
    by_cases htl : t + 1 < n
    · rw [Nat.mod_eq_of_lt htl] at h2; omega
    · rw [show t + 1 = n by omega, Nat.mod_self] at h2; omega

/-! ### Ruling out far neighbours in one direction -/

/-- Some vertex strictly between positions `1` and `c - 1` on the rim is `Y`-complete. -/
private theorem exists_yComplete_in_open_arc [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C D : List V} {Y : Set V} (hw : IsWheel G C Y)
    {π : V → ℕ} (hπ2 : ∀ x : V, π x < 2)
    (hπ : ∀ x y : V, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    (hD : IsHoleList G D) (hDpos : 0 < D.length)
    (hDC : ∀ w : V, w ∈ D ↔ w ∈ C) (hDn : D.length = C.length) (β : ℕ)
    {a c : ℕ} (hac2 : a + 2 ≤ c) (hcub : c + 1 ≤ C.length)
    (hY0 : VertexComplete G (cyc D hDpos β) Y)
    (hY1 : VertexComplete G (cyc D hDpos (β + 1)) Y)
    (hYn : VertexComplete G (cyc D hDpos (β + (C.length - 1))) Y)
    (hconfL : ∀ e : ℕ, 2 ≤ e → e ≤ a → ¬ VertexComplete G (cyc D hDpos (β + e)) Y)
    (hconfR : ∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (cyc D hDpos (β + e)) Y) :
    ∃ e : ℕ, 2 ≤ e ∧ e + 2 ≤ c ∧ VertexComplete G (cyc D hDpos (β + e)) Y := by
  have hCh : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hcyccount : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hw
  have hstep : ∀ x y : V, x ∈ C → y ∈ C → G.Adj x y → (π x ≠ π y ↔ EdgeComplete G Y x y) :=
    fun x y hx hy hadj => parity_step hCh hcyccount hπ hx hy hadj
  have hrmem : ∀ t : ℕ, cyc D hDpos (β + t) ∈ C := fun t => (hDC _).mp (cyc_mem hDpos _)
  have hadjsucc : ∀ u : ℕ, G.Adj (cyc D hDpos (β + u)) (cyc D hDpos (β + (u + 1))) := fun u =>
    (cyc_adj hD hDpos _ _).mpr (Or.inl (by rw [show β + (u + 1) = β + u + 1 by omega]))
  have hadjwrap : G.Adj (cyc D hDpos β) (cyc D hDpos (β + (C.length - 1))) :=
    (cyc_adj hD hDpos _ _).mpr
      (Or.inr (by rw [hDn, show β + (C.length - 1) + 1 = β + C.length by omega, Nat.add_mod_right]))
  have hrsurj : ∀ w : V, w ∈ C → ∃ z : ℕ, z < C.length ∧ cyc D hDpos (β + z) = w := fun w hwC => by
    obtain ⟨t, ht, hte⟩ := exists_offset_cyc hDpos β ((hDC w).mpr hwC)
    exact ⟨t, by omega, hte⟩
  have hne01 : π (cyc D hDpos β) ≠ π (cyc D hDpos (β + 1)) := by
    refine (hstep _ _ (by simpa using hrmem 0) (hrmem 1) ?_).mpr ⟨?_, hY0, hY1⟩ <;>
      simpa using hadjsucc 0
  have hne0n : π (cyc D hDpos β) ≠ π (cyc D hDpos (β + (C.length - 1))) :=
    (hstep _ _ (by simpa using hrmem 0) (hrmem _) hadjwrap).mpr ⟨hadjwrap, hY0, hYn⟩
  have hπ1n : π (cyc D hDpos (β + 1)) = π (cyc D hDpos (β + (C.length - 1))) := by
    have := hπ2 (cyc D hDpos β); have := hπ2 (cyc D hDpos (β + 1))
    have := hπ2 (cyc D hDpos (β + (C.length - 1))); omega
  by_contra hcon
  have hnoY : ∀ e : ℕ, 2 ≤ e → e + 2 ≤ c → ¬ VertexComplete G (cyc D hDpos (β + e)) Y :=
    fun e h1 h2 h3 => hcon ⟨e, h1, h2, h3⟩
  have hposcl : ∀ e : ℕ, e < C.length → VertexComplete G (cyc D hDpos (β + e)) Y →
      e = 0 ∨ e = 1 ∨ e = c - 1 ∨ e = C.length - 1 := by
    intro e he hec
    by_contra hc2; push Not at hc2; obtain ⟨h0, h1, h2, h3⟩ := hc2
    rcases Nat.lt_or_ge e (a + 1) with hcase | hcase
    · exact hconfL e (by omega) (by omega) hec
    · rcases Nat.lt_or_ge e c with hcase' | hcase'
      · exact hnoY e (by omega) (by omega) hec
      · exact hconfR e (by omega) (by omega) hec
  have htel := parity_telescope (G := G) (C := C) (Y := Y) (π := π)
    hπ2 hstep (fun t => cyc D hDpos (β + t)) 1 (C.length - 1) (by omega)
    (fun t _ _ => hrmem t) (fun t _ _ => hadjsucc t)
  have hcard1 : ((Finset.Ico 1 (C.length - 1)).filter
      (fun t => EdgeComplete G Y (cyc D hDpos (β + t)) (cyc D hDpos (β + (t + 1))))).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
    have := hposcl x (by omega) hx.2.2.1; have := hposcl (x + 1) (by omega) hx.2.2.2
    have := hposcl y (by omega) hy.2.2.1; have := hposcl (y + 1) (by omega) hy.2.2.2
    omega
  have hcard0 : ((Finset.Ico 1 (C.length - 1)).filter
      (fun t => EdgeComplete G Y (cyc D hDpos (β + t)) (cyc D hDpos (β + (t + 1))))).card = 0 := by
    have := hπ2 (cyc D hDpos (β + 1)); rw [hπ1n] at htel; omega
  have hempty : ∀ t : ℕ, 1 ≤ t → t + 1 < C.length →
      ¬ EdgeComplete G Y (cyc D hDpos (β + t)) (cyc D hDpos (β + (t + 1))) := by
    intro t h1 h2 hEc
    have hmem : t ∈ (Finset.Ico 1 (C.length - 1)).filter
        (fun t => EdgeComplete G Y (cyc D hDpos (β + t)) (cyc D hDpos (β + (t + 1)))) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, hEc⟩
    rw [Finset.card_eq_zero] at hcard0; rw [hcard0] at hmem
    exact absurd hmem (Finset.notMem_empty t)
  have hedge0 : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      u = cyc D hDpos β ∨ v = cyc D hDpos β := by
    intro u v huC hvC hEc
    obtain ⟨x, hx, hxe⟩ := hrsurj u huC
    obtain ⟨y, hy, hye⟩ := hrsurj v hvC
    have hadj : G.Adj (cyc D hDpos (β + x)) (cyc D hDpos (β + y)) := by rw [hxe, hye]; exact hEc.1
    rcases rim_adj_indices hD hDpos hDn hx hy hadj with hcase | hcase | ⟨hc1, -⟩ | ⟨hc1, -⟩
    · subst hcase
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · exact Or.inl hxe.symm
      · exact absurd (by rw [hxe, hye]; exact hEc) (hempty x hx0 (by omega))
    · subst hcase
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · exact Or.inr hye.symm
      · exact absurd (show EdgeComplete G Y (cyc D hDpos (β + y)) (cyc D hDpos (β + (y + 1))) by
          rw [hye, hxe]; exact ⟨hEc.1.symm, hEc.2.2, hEc.2.1⟩) (hempty y hy0 (by omega))
    · subst hc1; exact Or.inl hxe.symm
    · subst hc1; exact Or.inr hye.symm
  obtain ⟨A₀, B₀, D₀, E₀, hA₀, hB₀, hD₀, hE₀, hAB, hDE, hn1, hn2, hn3, hn4⟩ := hw.exists_edges
  rcases hedge0 A₀ B₀ hA₀ hB₀ hAB with hh | hh <;>
    rcases hedge0 D₀ E₀ hD₀ hE₀ hDE with hh' | hh'
  · exact hn1 (hh.trans hh'.symm)
  · exact hn2 (hh.trans hh'.symm)
  · exact hn3 (hh.trans hh'.symm)
  · exact hn4 (hh.trans hh'.symm)

/-- The path from the wrap-around neighbour `cyc D (β + n - 1)` through `f k` and `A` to
`cyc D (β + h)` has even length. -/
private theorem even_path_through_end [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C D : List V} {Y : Set V} (hYanti : AnticonnectedSet G Y) (hCY : ∀ w ∈ C, w ∉ Y)
    (hn6 : 6 ≤ C.length) (hD : IsHoleList G D) (hDpos : 0 < D.length)
    (hDC : ∀ w : V, w ∈ D ↔ w ∈ C) (hDn : D.length = C.length) (β : ℕ)
    {fk : V} (hfkC : fk ∉ C) (hfkY : fk ∉ Y) (hfknc : ¬ VertexComplete G fk Y)
    {a c g h : ℕ} (hcub : c + 1 ≤ C.length)
    (hg2 : 2 ≤ g) (hgc : g + 2 ≤ c) (hh2 : 2 ≤ h) (hhc : h + 2 ≤ c)
    (hnotAdj0 : ¬ G.Adj fk (cyc D hDpos β)) (hadjc : G.Adj fk (cyc D hDpos (β + c)))
    (hrange : ∀ e : ℕ, e < C.length → G.Adj fk (cyc D hDpos (β + e)) → a ≤ e ∧ e ≤ c)
    (hY0 : VertexComplete G (cyc D hDpos β) Y)
    (hYn : VertexComplete G (cyc D hDpos (β + (C.length - 1))) Y)
    (hhY : VertexComplete G (cyc D hDpos (β + h)) Y)
    (hconfR : ∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (cyc D hDpos (β + e)) Y)
    (hbetweenY : ∀ z : ℕ, min g h < z → z < max g h → ¬ VertexComplete G (cyc D hDpos (β + z)) Y)
    (hgnotY : g ≠ h → ¬ VertexComplete G (cyc D hDpos (β + g)) Y)
    {A : List V} (hAlen : A.length = max g h - min g h + 1)
    (hAsub : ∀ w : V, w ∈ A → ∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧ cyc D hDpos (β + z) = w)
    (hPrime : IsPathFrom G ([fk] ++ A) fk (cyc D hDpos (β + h))) :
    Even ((C.length - c) + A.length) := by
  have hrmem : ∀ t : ℕ, cyc D hDpos (β + t) ∈ C := fun t => (hDC _).mp (cyc_mem hDpos _)
  have hrinj : ∀ s t : ℕ, s < C.length → t < C.length →
      cyc D hDpos (β + s) = cyc D hDpos (β + t) → s = t := fun s t hs ht he => by
    have h1 := cyc_inj hD hDpos he; rw [hDn] at h1
    have h2 : s % C.length = t % C.length := Nat.ModEq.add_left_cancel' β h1
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  obtain ⟨B, hB, hBlen, hBmem⟩ := exists_arc_between hD hDpos β (C.length - 1) c (by omega)
  have hBsub : ∀ w : V, w ∈ B → ∃ z : ℕ, c ≤ z ∧ z ≤ C.length - 1 ∧
      cyc D hDpos (β + z) = w := fun w hw => by
    obtain ⟨z, h1, h2, h3⟩ := (hBmem w).mp hw; exact ⟨z, by omega, by omega, h3⟩
  have hBlen' : B.length = C.length - c := by rw [hBlen]; omega
  have hW2 : IsPathFrom G (B ++ ([fk] ++ A)) (cyc D hDpos (β + (C.length - 1)))
      (cyc D hDpos (β + h)) := by
    refine glue_path hB hPrime ?_ ?_
    · intro x hxB hxP
      obtain ⟨z, hz1, hz2, hze⟩ := hBsub x hxB
      rcases List.mem_append.mp hxP with hx1 | hx2
      · exact hfkC (List.mem_singleton.mp hx1 ▸ hze ▸ hrmem z)
      · obtain ⟨w, hw1, hw2, hwe⟩ := hAsub x hx2
        have := hrinj z w (by omega) (by omega) (hze.trans hwe.symm); omega
    · intro x hxB y hyP
      obtain ⟨z, hz1, hz2, hze⟩ := hBsub x hxB
      rcases List.mem_append.mp hyP with hy1 | hy2
      · rw [List.mem_singleton.mp hy1, ← hze]
        refine ⟨fun hadjz => ⟨congrArg _ (by have := hrange z (by omega) hadjz.symm; omega), rfl⟩,
          fun ⟨heq, _⟩ => ?_⟩
        have : z = c := hrinj z c (by omega) (by omega) heq
        subst this; exact hadjc.symm
      · obtain ⟨w, hw1, hw2, hwe⟩ := hAsub y hy2
        rw [← hze, ← hwe]
        exact ⟨fun hadjz => absurd (rim_adj_indices hD hDpos hDn (by omega) (by omega) hadjz)
            (by omega), fun ⟨_, heq⟩ => absurd (heq ▸ hrmem w) hfkC⟩
  have hW2mem : ∀ w : V, w ∈ (B ++ ([fk] ++ A)) →
      (∃ z : ℕ, c ≤ z ∧ z ≤ C.length - 1 ∧ cyc D hDpos (β + z) = w) ∨ w = fk ∨
        (∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧ cyc D hDpos (β + z) = w) := fun w hw => by
    rcases List.mem_append.mp hw with h1 | h2
    · exact Or.inl (hBsub w h1)
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact Or.inr (Or.inl (List.mem_singleton.mp h3))
      · exact Or.inr (Or.inr (hAsub w h4))
  have hW2Y : ∀ w ∈ (B ++ ([fk] ++ A)), w ∉ Y := fun w hw => by
    rcases hW2mem w hw with ⟨z, _, _, hze⟩ | rfl | ⟨z, _, _, hze⟩
    · exact hCY w (hze ▸ hrmem z)
    · exact hfkY
    · exact hCY w (hze ▸ hrmem z)
  have hW2int : ∀ w ∈ interior (B ++ ([fk] ++ A)),
      ¬ VertexComplete G w Y ∧ ¬ G.Adj (cyc D hDpos β) w := by
    intro w hw
    obtain ⟨hwW, hwne1, hwne2⟩ := (mem_interior_iff_of_pathFrom hW2).mp hw
    rcases hW2mem w hwW with ⟨z, hz1, hz2, hze⟩ | rfl | ⟨z, hz1, hz2, hze⟩
    · have hzn : z ≠ C.length - 1 := fun he => hwne1 (by rw [← hze, he])
      refine ⟨hze ▸ hconfR z hz1 (by omega), fun hadjw => ?_⟩
      rw [← hze] at hadjw
      exact absurd (rim_adj_indices hD hDpos hDn (s := 0) (t := z) (by omega) (by omega) hadjw)
        (by omega)
    · exact ⟨hfknc, fun hadjw => hnotAdj0 hadjw.symm⟩
    · have hzh : z ≠ h := fun he => hwne2 (by rw [← hze, he])
      refine ⟨?_, fun hadjw => ?_⟩
      · rw [← hze]
        rcases Nat.lt_or_ge (min g h) z with hlt | hge
        · rcases Nat.lt_or_ge z (max g h) with hlt2 | hge2
          · exact hbetweenY z hlt hlt2
          · rw [show z = g by omega]; exact hgnotY (by omega)
        · rw [show z = g by omega]; exact hgnotY (by omega)
      · rw [← hze] at hadjw
        exact absurd (rim_adj_indices hD hDpos hDn (s := 0) (t := z) (by omega) (by omega) hadjw)
          (by omega)
  have hW2even := even_of_clean hBerge hYanti hW2 (by
      simp only [List.length_append, List.length_cons, List.length_nil, hBlen', hAlen]; omega)
    hW2Y hYn hhY (fun w hw => (hW2int w hw).1) hY0 (fun w hw => (hW2int w hw).2)
  rw [pathLength, List.length_append, List.length_append, List.length_singleton, hBlen'] at hW2even
  rw [Nat.even_iff] at hW2even ⊢; omega

/-- Gluing `[cyc D β] ++ S ++ A` yields an odd path with `Y`-complete ends and clean interior,
contradicting `false_of_odd_complete_ends_path`. -/
private theorem odd_path_from_base_absurd [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C D : List V} {Y : Set V} (hw : IsWheel G C Y)
    {π : V → ℕ} (hπ2 : ∀ x : V, π x < 2)
    (hπ : ∀ x y : V, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    (hD : IsHoleList G D) (hDpos : 0 < D.length)
    (hDC : ∀ w : V, w ∈ D ↔ w ∈ C) (hDn : D.length = C.length) (β : ℕ)
    {S : List V} {f : ℕ → V} {k : ℕ} (hk2 : 2 ≤ k)
    (hS : IsPathFrom G S (f 1) (f k)) (hSlen : S.length = k)
    (hSmem : ∀ x : V, x ∈ S ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x)
    (hf1k : f 1 ≠ f k)
    (hfinj : ∀ s t : ℕ, 1 ≤ s → s ≤ k → 1 ≤ t → t ≤ k → f s = f t → s = t)
    (hfnotC : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ C)
    (hfnotY : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ Y)
    (hfnc : ∀ t : ℕ, 1 ≤ t → t ≤ k → ¬ VertexComplete G (f t) Y)
    (hadjFst : ∀ u : V, u ∈ C → (G.Adj (f 1) u ↔ u = cyc D hDpos β))
    (hadjMid : ∀ t : ℕ, 2 ≤ t → t + 1 ≤ k → ∀ u : V, u ∈ C → ¬ G.Adj (f t) u)
    {c g h : ℕ} (hcub : c + 1 ≤ C.length)
    (hg2 : 2 ≤ g) (hgc : g + 2 ≤ c) (hh2 : 2 ≤ h) (hhc : h + 2 ≤ c)
    (hnotAdj0 : ¬ G.Adj (f k) (cyc D hDpos β))
    (hY0 : VertexComplete G (cyc D hDpos β) Y) (hhY : VertexComplete G (cyc D hDpos (β + h)) Y)
    (hbetweenY : ∀ z : ℕ, min g h < z → z < max g h → ¬ VertexComplete G (cyc D hDpos (β + z)) Y)
    (hgnotY : g ≠ h → ¬ VertexComplete G (cyc D hDpos (β + g)) Y)
    (hfkA : ∀ z : ℕ, min g h ≤ z → z ≤ max g h → (G.Adj (f k) (cyc D hDpos (β + z)) ↔ z = g))
    {A : List V} (hA : IsPathFrom G A (cyc D hDpos (β + g)) (cyc D hDpos (β + h)))
    (hAlen : A.length = max g h - min g h + 1)
    (hAsub : ∀ w : V, w ∈ A → ∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧ cyc D hDpos (β + z) = w)
    (hpar : Even (k + (C.length - c) + 1)) (hW2par : Even ((C.length - c) + A.length))
    (hnbrk : ∀ u : V, u ∈ C → G.Adj (f k) u → π u ≠ π (cyc D hDpos β)) : False := by
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hCY : ∀ w ∈ C, w ∉ Y := hw.notMem
  have hrmem : ∀ t : ℕ, cyc D hDpos (β + t) ∈ C := fun t => (hDC _).mp (cyc_mem hDpos _)
  have hfkC : f k ∉ C := hfnotC k (by omega) le_rfl
  have hrinj : ∀ s t : ℕ, s < C.length → t < C.length →
      cyc D hDpos (β + s) = cyc D hDpos (β + t) → s = t := fun s t hs ht he => by
    have h1 := cyc_inj hD hDpos he; rw [hDn] at h1
    have h2 : s % C.length = t % C.length := Nat.ModEq.add_left_cancel' β h1
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  have hS1 : IsPathFrom G ([cyc D hDpos β] ++ S) (cyc D hDpos β) (f k) := by
    refine glue_path (isPathFrom_singleton _) hS ?_ ?_
    · intro x hx hxS
      obtain ⟨t, ht1, ht2, hte⟩ := (hSmem x).mp hxS
      exact hfnotC t ht1 ht2 (by rw [hte, List.mem_singleton.mp hx]; exact hrmem 0)
    · intro x hx y hy
      rw [List.mem_singleton.mp hx]
      obtain ⟨t, ht1, ht2, hte⟩ := (hSmem y).mp hy
      rw [← hte]
      refine ⟨fun hadjt => ⟨rfl, ?_⟩,
        fun ⟨_, heq⟩ => by rw [heq]; exact ((hadjFst _ (hrmem 0)).mpr rfl).symm⟩
      by_cases htk : t = k
      · exact absurd (by rw [← htk]; exact hadjt.symm) hnotAdj0
      · by_cases ht1' : t = 1
        · rw [ht1']
        · exact absurd hadjt.symm (hadjMid t (by omega) (by omega) _ (hrmem 0))
  have hW1 : IsPathFrom G (([cyc D hDpos β] ++ S) ++ A) (cyc D hDpos β)
      (cyc D hDpos (β + h)) := by
    refine glue_path hS1 hA ?_ ?_
    · intro x hx hxA
      obtain ⟨w, hw1, hw2, hwe⟩ := hAsub x hxA
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_singleton.mp h1] at hwe
        have : (0 : ℕ) = w := hrinj 0 w (by omega) (by omega) hwe.symm; omega
      · obtain ⟨t, ht1, ht2, hte⟩ := (hSmem x).mp h2
        exact hfnotC t ht1 ht2 (hte ▸ hwe ▸ hrmem w)
    · intro x hx y hy
      obtain ⟨w, hw1, hw2, hwe⟩ := hAsub y hy
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_singleton.mp h1, ← hwe]
        exact ⟨fun hadjw => absurd
            (rim_adj_indices hD hDpos hDn (s := 0) (t := w) (by omega) (by omega) hadjw)
            (by omega), fun ⟨heq, _⟩ => absurd (heq ▸ hrmem 0) hfkC⟩
      · obtain ⟨t, ht1, ht2, hte⟩ := (hSmem x).mp h2
        rw [← hte, ← hwe]
        by_cases htk : t = k
        · subst htk; rw [hfkA w hw1 hw2]
          exact ⟨fun he => he ▸ ⟨rfl, rfl⟩, fun ⟨_, heq⟩ => hrinj w g (by omega) (by omega) heq⟩
        · refine ⟨fun hadjw => ?_,
            fun ⟨heq, _⟩ => absurd (hfinj t k ht1 ht2 (by omega) le_rfl heq) htk⟩
          by_cases ht1' : t = 1
          · subst ht1'
            have : w = 0 := hrinj w 0 (by omega) (by omega) ((hadjFst _ (hrmem w)).mp hadjw)
            omega
          · exact absurd hadjw (hadjMid t (by omega) (by omega) _ (hrmem w))
  have hW1mem : ∀ w : V, w ∈ (([cyc D hDpos β] ++ S) ++ A) →
      w = cyc D hDpos β ∨ (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = w) ∨
        (∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧ cyc D hDpos (β + z) = w) := fun w hw => by
    rcases List.mem_append.mp hw with h1 | h2
    · rcases List.mem_append.mp h1 with h3 | h4
      · exact Or.inl (List.mem_singleton.mp h3)
      · exact Or.inr (Or.inl ((hSmem w).mp h4))
    · exact Or.inr (Or.inr (hAsub w h2))
  have hW1Y : ∀ w ∈ (([cyc D hDpos β] ++ S) ++ A), w ∉ Y := fun w hw => by
    rcases hW1mem w hw with rfl | ⟨t, ht1, ht2, rfl⟩ | ⟨z, _, _, hze⟩
    · exact hCY _ (hrmem 0)
    · exact hfnotY t ht1 ht2
    · exact hCY w (hze ▸ hrmem z)
  have hW1int : ∀ w ∈ interior (([cyc D hDpos β] ++ S) ++ A), ¬ VertexComplete G w Y := by
    intro w hw
    obtain ⟨hwW, hwne1, hwne2⟩ := (mem_interior_iff_of_pathFrom hW1).mp hw
    rcases hW1mem w hwW with rfl | ⟨t, ht1, ht2, rfl⟩ | ⟨z, hz1, hz2, hze⟩
    · exact absurd rfl hwne1
    · exact hfnc t ht1 ht2
    · have hzh : z ≠ h := fun he => hwne2 (by rw [← hze, he])
      rw [← hze]
      rcases Nat.lt_or_ge (min g h) z with hlt | hge
      · rcases Nat.lt_or_ge z (max g h) with hlt2 | hge2
        · exact hbetweenY z hlt hlt2
        · rw [show z = g by omega]; exact hgnotY (by omega)
      · rw [show z = g by omega]; exact hgnotY (by omega)
  have hW1odd : Odd (pathLength (([cyc D hDpos β] ++ S) ++ A)) := by
    have hlen1 : (([cyc D hDpos β] ++ S) ++ A).length = (1 + k) + A.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hSlen]
    have hAge : 1 ≤ A.length := by rw [hAlen]; omega
    rw [Nat.even_iff] at hpar hW2par
    rw [pathLength, hlen1, Nat.odd_iff]; omega
  refine false_of_odd_complete_ends_path hG hw hπ2 hπ hW1 hW1odd hY0 hhY
    hW1int hW1Y ?_ ?_ hf1k (fun u huC hadju => (hadjFst u huC).mp hadju) hnbrk
  · refine (mem_interior_iff_of_pathFrom hW1).mpr
      ⟨List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr ((hSmem (f 1)).mpr ⟨1, le_rfl, by omega, rfl⟩)))),
      fun he => hfnotC 1 le_rfl (by omega) (he ▸ hrmem 0),
      fun he => hfnotC 1 le_rfl (by omega) (he ▸ hrmem h)⟩
  · refine (mem_interior_iff_of_pathFrom hW1).mpr
      ⟨List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr ((hSmem (f k)).mpr ⟨k, by omega, le_rfl, rfl⟩)))),
      fun he => hfkC (he ▸ hrmem 0), fun he => hfkC (he ▸ hrmem h)⟩

/-- In one orientation of the rim `D`, the path end `f k` has no neighbour strictly between
positions `1` and `c - 1`. -/
private theorem no_far_neighbours_one_side [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    {π : V → ℕ} (hπ2 : ∀ x : V, π x < 2)
    (hπ : ∀ x y : V, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    {D : List V} (hD : IsHoleList G D) (hDpos : 0 < D.length)
    (hDC : ∀ w : V, w ∈ D ↔ w ∈ C) (hDn : D.length = C.length) (β : ℕ)
    {S : List V} {f : ℕ → V} {k : ℕ} (hk2 : 2 ≤ k)
    (hS : IsPathFrom G S (f 1) (f k)) (hSlen : S.length = k)
    (hSmem : ∀ x : V, x ∈ S ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x)
    (hf1k : f 1 ≠ f k)
    (hfinj : ∀ s t : ℕ, 1 ≤ s → s ≤ k → 1 ≤ t → t ≤ k → f s = f t → s = t)
    (hfnotC : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ C)
    (hfnotY : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ Y)
    (hfnc : ∀ t : ℕ, 1 ≤ t → t ≤ k → ¬ VertexComplete G (f t) Y)
    (hadjFst : ∀ u : V, u ∈ C → (G.Adj (f 1) u ↔ u = cyc D hDpos β))
    (hadjMid : ∀ t : ℕ, 2 ≤ t → t + 1 ≤ k → ∀ u : V, u ∈ C → ¬ G.Adj (f t) u)
    {a c : ℕ} (hac2 : a + 2 ≤ c) (hcub : c + 1 ≤ C.length)
    (hnotAdj0 : ¬ G.Adj (f k) (cyc D hDpos β))
    (hadjc : G.Adj (f k) (cyc D hDpos (β + c)))
    (hrange : ∀ e : ℕ, e < C.length → G.Adj (f k) (cyc D hDpos (β + e)) → a ≤ e ∧ e ≤ c)
    (hY0 : VertexComplete G (cyc D hDpos β) Y)
    (hY1 : VertexComplete G (cyc D hDpos (β + 1)) Y)
    (hYn : VertexComplete G (cyc D hDpos (β + (C.length - 1))) Y)
    (hconfL : ∀ e : ℕ, 2 ≤ e → e ≤ a → ¬ VertexComplete G (cyc D hDpos (β + e)) Y)
    (hconfR : ∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (cyc D hDpos (β + e)) Y)
    (hpar : Even (k + (C.length - c) + 1))
    (hnbrk : ∀ u : V, u ∈ C → G.Adj (f k) u → π u ≠ π (cyc D hDpos β)) :
    ∀ e : ℕ, 2 ≤ e → e + 2 ≤ c → ¬ G.Adj (f k) (cyc D hDpos (β + e)) := by
  intro d hd2 hdc hadjd
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hrmem : ∀ t : ℕ, cyc D hDpos (β + t) ∈ C := fun t => (hDC _).mp (cyc_mem hDpos _)
  have hrinj : ∀ s t : ℕ, s < C.length → t < C.length →
      cyc D hDpos (β + s) = cyc D hDpos (β + t) → s = t := fun s t hs ht he => by
    have h1 := cyc_inj hD hDpos he; rw [hDn] at h1
    have h2 : s % C.length = t % C.length := Nat.ModEq.add_left_cancel' β h1
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  obtain ⟨e0, he0a, he0b, he0c⟩ := exists_yComplete_in_open_arc hBerge hw hπ2 hπ hD hDpos hDC hDn
    β hac2 hcub hY0 hY1 hYn hconfL hconfR
  obtain ⟨⟨g, h⟩, ⟨⟨hg2, hgc, hgadj⟩, ⟨hh2, hhc, hhY⟩⟩, hmin⟩ := exists_min_nat
    (fun p : ℕ × ℕ =>
      (2 ≤ p.1 ∧ p.1 + 2 ≤ c ∧ G.Adj (f k) (cyc D hDpos (β + p.1))) ∧
      (2 ≤ p.2 ∧ p.2 + 2 ≤ c ∧ VertexComplete G (cyc D hDpos (β + p.2)) Y))
    (fun p => max p.1 p.2 - min p.1 p.2) ⟨(d, e0), ⟨hd2, hdc, hadjd⟩, ⟨he0a, he0b, he0c⟩⟩
  simp only at hmin hg2 hgc hgadj hh2 hhc hhY
  have hbetweenAdj : ∀ z : ℕ, min g h < z → z < max g h →
      ¬ G.Adj (f k) (cyc D hDpos (β + z)) := fun z hz1 hz2 hadjz => by
    have := hmin (z, h) ⟨⟨by omega, by omega, hadjz⟩, ⟨hh2, hhc, hhY⟩⟩; simp only at this; omega
  have hbetweenY : ∀ z : ℕ, min g h < z → z < max g h →
      ¬ VertexComplete G (cyc D hDpos (β + z)) Y := fun z hz1 hz2 hYz => by
    have := hmin (g, z) ⟨⟨hg2, hgc, hgadj⟩, ⟨by omega, by omega, hYz⟩⟩; simp only at this; omega
  have hgnotY : g ≠ h → ¬ VertexComplete G (cyc D hDpos (β + g)) Y := fun hne hYg => by
    have := hmin (g, g) ⟨⟨hg2, hgc, hgadj⟩, ⟨hg2, hgc, hYg⟩⟩; simp only at this; omega
  have hhnotAdj : g ≠ h → ¬ G.Adj (f k) (cyc D hDpos (β + h)) := fun hne hadjh => by
    have := hmin (h, h) ⟨⟨hh2, hhc, hadjh⟩, ⟨hh2, hhc, hhY⟩⟩; simp only at this; omega
  obtain ⟨A, hA, hAlen, hAmem⟩ := exists_arc_between hD hDpos β g h (by omega)
  have hfkC : f k ∉ C := hfnotC k (by omega) le_rfl
  have hAsub : ∀ w : V, w ∈ A → ∃ z : ℕ, min g h ≤ z ∧ z ≤ max g h ∧
      cyc D hDpos (β + z) = w := fun w hw => (hAmem w).mp hw
  have hfkA : ∀ z : ℕ, min g h ≤ z → z ≤ max g h →
      (G.Adj (f k) (cyc D hDpos (β + z)) ↔ z = g) := by
    intro z hz1 hz2
    refine ⟨fun hadjz => ?_, fun he => he ▸ hgadj⟩
    by_contra hzne
    rcases Nat.lt_or_ge (min g h) z with hlt | hge
    · rcases Nat.lt_or_ge z (max g h) with hlt2 | hge2
      · exact hbetweenAdj z hlt hlt2 hadjz
      · exact hhnotAdj (by omega) (by rw [show h = z by omega]; exact hadjz)
    · exact hhnotAdj (by omega) (by rw [show h = z by omega]; exact hadjz)
  have hPrime : IsPathFrom G ([f k] ++ A) (f k) (cyc D hDpos (β + h)) := by
    refine glue_path (isPathFrom_singleton (f k)) hA ?_ ?_
    · intro x hx hxA
      obtain ⟨z, _, _, hze⟩ := hAsub x hxA
      exact hfkC (List.mem_singleton.mp hx ▸ hze ▸ hrmem z)
    · intro x hx y hy
      rw [List.mem_singleton.mp hx]
      obtain ⟨z, hz1, hz2, hze⟩ := hAsub y hy
      rw [← hze, hfkA z hz1 hz2]
      exact ⟨fun he => he ▸ ⟨rfl, rfl⟩, fun ⟨_, heq⟩ => hrinj z g (by omega) (by omega) heq⟩
  have hW2par := even_path_through_end hBerge hw.anticonnected hw.notMem hn6 hD hDpos hDC hDn β
    hfkC (hfnotY k (by omega) le_rfl) (hfnc k (by omega) le_rfl) hcub hg2 hgc hh2 hhc
    hnotAdj0 hadjc hrange hY0 hYn hhY hconfR hbetweenY hgnotY hAlen hAsub hPrime
  exact odd_path_from_base_absurd hG hw hπ2 hπ hD hDpos hDC hDn β hk2 hS hSlen hSmem hf1k hfinj
    hfnotC hfnotY hfnc hadjFst hadjMid hcub hg2 hgc hh2 hhc hnotAdj0 hY0 hhY hbetweenY hgnotY
    hfkA hA hAlen hAsub hpar hW2par hnbrk

/-- If `x, y < n` and `(x + y) % n = (n - 1) % n`, then `x + y = n - 1`. -/
private theorem mod_pair_eq {n x y : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < n)
    (hh : (x + y) % n = (n - 1) % n) : x + y = n - 1 := by
  rw [Nat.mod_eq_of_lt (show n - 1 < n by omega)] at hh
  rcases Nat.lt_or_ge (x + y) n with hc | hc
  · rwa [Nat.mod_eq_of_lt hc] at hh
  · exfalso
    have hrw : (x + y) % n = x + y - n := by
      conv_lhs => rw [show x + y = (x + y - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Proving that `q 0` is `Y`-complete -/

/-- The hole formed by `f k` and the rim arc from `q c` through `q 0` to `q a`. -/
private theorem third_hole_isHoleList {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) (hp : 0 < C.length) :
    IsHoleList G ([f k] ++ cycArc C hp (b + c) (C.length - c + a + 1)) := by
  have hC : IsHoleList G C := rim_isHoleList hs
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hcub := hs.c_add_one_le_length
  have hklb := hs.two_le_k
  have halb := hs.one_le_a
  have hfkC : f k ∉ C := hs.f_notMem_C k (by omega) le_rfl
  have hqmod : ∀ x y : ℕ, q x = q y → x % C.length = y % C.length := fun x y hxy => by
    rw [rimReader_eq_cyc hs hp x, rimReader_eq_cyc hs hp y] at hxy
    exact Nat.ModEq.add_left_cancel' b (cyc_inj hC hp hxy)
  have hqcu : ∀ u : ℕ, cyc C hp (b + c + u) = q (c + u) := fun u => by
    rw [show b + c + u = b + (c + u) by omega, ← rimReader_eq_cyc hs hp (c + u)]
  have hmodsub : ∀ x : ℕ, C.length ≤ x → x % C.length = (x - C.length) % C.length := fun x hx => by
    conv_lhs => rw [show x = (x - C.length) + C.length by omega]
    exact Nat.add_mod_right _ _
  have hqLend : q (c + (C.length - c + a + 1 - 1)) = q a := rimReader_congr hs hp (by
    rw [show c + (C.length - c + a + 1 - 1) = a + C.length by omega]
    exact Nat.add_mod_right a C.length)
  have harc : IsPathFrom G (cycArc C hp (b + c) (C.length - c + a + 1)) (q c) (q a) := by
    have hh := cycArc_isPathFrom hC hp (a := b + c) (L := C.length - c + a + 1)
      (by omega) (by omega)
    have hidx : b + c + (C.length - c + a + 1) - 1 = b + c + (C.length - c + a + 1 - 1) := by omega
    rw [(rimReader_eq_cyc hs hp c).symm, hidx, hqcu (C.length - c + a + 1 - 1), hqLend] at hh
    exact hh
  have harcinj : ∀ u u' : ℕ, u < C.length - c + a + 1 → u' < C.length - c + a + 1 →
      q (c + u) = q (c + u') → u = u' := fun u u' hu hu' he => by
    have h2 : u % C.length = u' % C.length := Nat.ModEq.add_left_cancel' c (hqmod _ _ he)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have hadjarc : ∀ u : ℕ, u < C.length - c + a + 1 →
      (G.Adj (f k) (q (c + u)) ↔ (u = 0 ∨ u = C.length - c + a + 1 - 1)) := by
    intro u hu
    refine ⟨fun hadj => ?_, ?_⟩
    · by_cases hlt : c + u < C.length
      · have := last_adj_index_range hs (d := c + u) hlt hadj; omega
      · have he : q (c + u) = q (c + u - C.length) :=
          rimReader_congr hs hp (hmodsub (c + u) (by omega))
        rw [he] at hadj
        have := last_adj_index_range hs (d := c + u - C.length) (by omega) hadj; omega
    · rintro (rfl | rfl)
      · simpa using hs.adj_f_k_q_c
      · rw [hqLend]; exact hs.adj_f_k_q_a
  refine glue_hole (isPathFrom_singleton (f k)) harc ?_ ?_
    (by rw [List.length_singleton, cycArc_length]; omega)
  · intro x hx hxa
    rw [List.mem_singleton.mp hx] at hxa
    obtain ⟨u, _, hue⟩ := (mem_cycArc hp).mp hxa
    exact hfkC (hue ▸ cyc_mem hp _)
  · intro x hx y hy
    rw [List.mem_singleton.mp hx]
    obtain ⟨u, hu, hue⟩ := (mem_cycArc hp).mp hy
    rw [← hue, hqcu u, hadjarc u hu]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, hqLend⟩
    · rintro (⟨-, he⟩ | ⟨-, he⟩)
      · exact Or.inl (harcinj u 0 hu (by omega) (by simpa using he))
      · exact Or.inr (harcinj u _ hu (by omega) (by rw [he, hqLend]))

/-- Key cyclic positions inside `H3 = [f k] ++ cycArc C hp (b + c) (C.length - c + a + 1)`. -/
private theorem third_hole_positions {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 < C.length)
    {t s : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ a) (hs1 : c ≤ s) (hs2 : s + 2 ≤ C.length) :
    let H3 : List V := [f k] ++ cycArc C hp (b + c) (C.length - c + a + 1)
    ∃ hpos3 : 0 < H3.length,
      H3.length = C.length - c + a + 2 ∧
      cyc H3 hpos3 (2 + s - c + (H3.length - 1)) = q s ∧
      cyc H3 hpos3 (2 + s - c) = q (s + 1) ∧
      cyc H3 hpos3 (2 + s - c + (C.length + t - s - 1)) = q t ∧
      cyc H3 hpos3 (2 + s - c + (C.length + t - s)) = q (t + 1) ∧
      cyc H3 hpos3 (2 + s - c + (C.length - s - 1)) = q 0 ∧
      cyc H3 hpos3 (2 + s - c + (C.length + a - s + 1 - 1)) = f k := by
  intro H3
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hcub := hs.c_add_one_le_length
  have halb := hs.one_le_a
  have hqcu : ∀ u : ℕ, cyc C hp (b + c + u) = q (c + u) := fun u => by
    rw [show b + c + u = b + (c + u) by omega, ← rimReader_eq_cyc hs hp (c + u)]
  have hm : H3.length = C.length - c + a + 2 := by
    simp only [H3, List.length_append, List.length_singleton, cycArc_length]; omega
  have hpos3 : 0 < H3.length := by omega
  have hget0 : cyc H3 hpos3 0 = f k := by rw [cyc_eq hpos3 (by omega)]; simp [H3]
  have hgetu : ∀ z : ℕ, 1 ≤ z → z < C.length - c + a + 2 →
      cyc H3 hpos3 z = q (c + (z - 1)) := fun z h1 h2 => by
    rw [cyc_eq hpos3 (by omega)]
    simp only [H3]
    rw [List.getElem_append_right (by rw [List.length_singleton]; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [cycArc_getElem, hqcu (z - 1)]
  refine ⟨hpos3, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmod : (2 + s - c + (H3.length - 1)) % H3.length = (1 + s - c) % H3.length := by
      have heq : 2 + s - c + (H3.length - 1) = (1 + s - c) + H3.length := by omega
      rw [heq, Nat.add_mod_right]
    rw [cyc_congr hpos3 hmod, hgetu (1 + s - c) (by omega) (by omega)]
    exact congrArg q (by omega)
  · rw [hgetu (2 + s - c) (by omega) (by omega)]; exact congrArg q (by omega)
  · rw [hgetu _ (by omega) (by omega)]
    refine rimReader_congr hs hp ?_
    have heq : c + (2 + s - c + (C.length + t - s - 1) - 1) = t + C.length := by omega
    rw [heq]; exact Nat.add_mod_right t C.length
  · rw [hgetu _ (by omega) (by omega)]
    refine rimReader_congr hs hp ?_
    have heq : c + (2 + s - c + (C.length + t - s) - 1) = (t + 1) + C.length := by omega
    rw [heq]; exact Nat.add_mod_right (t + 1) C.length
  · rw [hgetu _ (by omega) (by omega)]
    refine rimReader_congr hs hp ?_
    have heq : c + (2 + s - c + (C.length - s - 1) - 1) = 0 + C.length := by omega
    rw [heq]; exact Nat.add_mod_right 0 C.length
  · have hmod : (2 + s - c + (C.length + a - s + 1 - 1)) % H3.length = 0 % H3.length := by
      have heq : 2 + s - c + (C.length + a - s + 1 - 1) = 0 + H3.length := by omega
      rw [heq, Nat.add_mod_right]
    rw [cyc_congr hpos3 hmod]
    simpa using hget0

/-- Prepending `q 0` to `attachingPath P k` yields an induced path from `q 0` to `f k`. -/
private theorem base_cons_attachingPath_isPathFrom {G : SimpleGraph V} {C : List V}
    {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 < C.length) :
    IsPathFrom G ([q 0] ++ attachingPath P k) (q 0) (f k) := by
  have hklb := hs.two_le_k
  refine glue_path (isPathFrom_singleton _) (attachingPath_isPathFrom hs) ?_ ?_
  · intro x hx hxS
    obtain ⟨u, hu1, hu2, hue⟩ := (mem_attachingPath hs).mp hxS
    exact hs.f_notMem_C u hu1 hu2
      (by rw [hue, List.mem_singleton.mp hx]; exact rimReader_mem hs hp 0)
  · intro x hx y hy
    rw [List.mem_singleton.mp hx]
    obtain ⟨u, hu1, hu2, hue⟩ := (mem_attachingPath hs).mp hy
    rw [← hue]
    refine ⟨fun hadju => ⟨rfl, ?_⟩,
      fun ⟨_, heq⟩ => by
        rw [heq]; exact ((hs.adj_f_one_iff (q 0) (rimReader_mem hs hp 0)).mpr rfl).symm⟩
    by_cases huk : u = k
    · exact absurd (by rw [← huk]; exact hadju.symm) hs.not_adj_f_k_q_zero
    · by_cases hu1' : u = 1
      · rw [hu1']
      · exact absurd hadju.symm (hs.not_adj_f u (by omega) (by omega) _ (rimReader_mem hs hp 0))

/-- Applying `clean_path_hits_yComplete` to the hole through `f k`, `q c`, `q 0`, `q a` rules out
`q 0` failing to be `Y`-complete. -/
private theorem not_q0_yComplete_absurd [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) (hp : 0 < C.length)
    {t s : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ a) (hs1 : c ≤ s) (hs2 : s + 2 ≤ C.length)
    (hYt : VertexComplete G (q t) Y) (hYt1 : VertexComplete G (q (t + 1)) Y)
    (hYs : VertexComplete G (q s) Y) (hYs1 : VertexComplete G (q (s + 1)) Y)
    (hYleft : ∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → e = t ∨ e = t + 1)
    (hYright : ∀ e : ℕ, c ≤ e → e < C.length → VertexComplete G (q e) Y → e = s ∨ e = s + 1)
    (hq0 : ¬ VertexComplete G (q 0) Y) : False := by
  have hC : IsHoleList G C := rim_isHoleList hs
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hcub := hs.c_add_one_le_length
  have hklb := hs.two_le_k
  have halb := hs.one_le_a
  have hCY : ∀ w ∈ C, w ∉ Y := hs.isWheel.notMem
  have hfkC : f k ∉ C := hs.f_notMem_C k (by omega) le_rfl
  have hqmod : ∀ x y : ℕ, q x = q y → x % C.length = y % C.length := fun x y hxy => by
    rw [rimReader_eq_cyc hs hp x, rimReader_eq_cyc hs hp y] at hxy
    exact Nat.ModEq.add_left_cancel' b (cyc_inj hC hp hxy)
  have hqcu : ∀ u : ℕ, cyc C hp (b + c + u) = q (c + u) := fun u => by
    rw [show b + c + u = b + (c + u) by omega, ← rimReader_eq_cyc hs hp (c + u)]
  have hmodsub : ∀ x : ℕ, C.length ≤ x → x % C.length = (x - C.length) % C.length := fun x hx => by
    conv_lhs => rw [show x = (x - C.length) + C.length by omega]
    exact Nat.add_mod_right _ _
  let H3 : List V := [f k] ++ cycArc C hp (b + c) (C.length - c + a + 1)
  have hH3 : IsHoleList G H3 := third_hole_isHoleList hs hac2 hp
  obtain ⟨hpos3, hm, hV1, hV2, hV3, hV4, hV5, hV6⟩ :=
    third_hole_positions hs hp ht1 ht2 hs1 hs2
  have hm : H3.length = C.length - c + a + 2 := hm
  have hFpath : IsPathFrom G ([q 0] ++ attachingPath P k) (q 0) (f k) :=
    base_cons_attachingPath_isPathFrom hs hp
  have hfinal := clean_path_hits_yComplete hs.inF6 hH3 hpos3 (by omega)
    (fun y hy hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hs.f_notMem_Y k (by omega) le_rfl (List.mem_singleton.mp h1 ▸ hy)
      · obtain ⟨u, _, hue⟩ := (mem_cycArc hp).mp h2
        exact hCY y (hue ▸ cyc_mem hp _) hy)
    hs.isWheel.anticonnected (2 + s - c) (h := C.length - s) (i := C.length + t - s)
    (j := C.length + a - s + 1) (F := [q 0] ++ attachingPath P k)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · obtain ⟨w, hwF, hwY⟩ := hfinal
    rcases List.mem_append.mp hwF with h1 | h2
    · exact hq0 (List.mem_singleton.mp h1 ▸ hwY)
    · obtain ⟨u, hu1, hu2, hue⟩ := (mem_attachingPath hs).mp h2
      exact hs.not_vertexComplete_f u hu1 hu2 (hue ▸ hwY)
  · intro w hw
    rw [hV1, hV2, hV3, hV4]
    rcases List.mem_append.mp hw with h1 | h2
    · rw [List.mem_singleton.mp h1]
      exact ⟨fun hc => absurd hc (hs.not_vertexComplete_f k (by omega) le_rfl), fun h => by
        rcases h with he | he | he | he <;> exact absurd (he ▸ rimReader_mem hs hp _) hfkC⟩
    · obtain ⟨u, hu, hue⟩ := (mem_cycArc hp).mp h2
      rw [← hue, hqcu u]
      by_cases hlt : c + u < C.length
      · constructor
        · intro hc
          rcases hYright (c + u) (by omega) hlt hc with he | he <;> rw [he]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (he | he | he | he)
          · rw [he]; exact hYs
          · rw [he]; exact hYs1
          · exfalso; have := hqmod _ _ he
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this; omega
          · exfalso; have := hqmod _ _ he
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this; omega
      · rw [rimReader_congr hs hp (hmodsub (c + u) (by omega))]
        constructor
        · intro hc
          rcases hYleft (c + u - C.length) (by omega) hc with he | he <;> rw [he]
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (he | he | he | he)
          · exfalso; have := hqmod _ _ he
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          · exfalso; have := hqmod _ _ he
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [he]; exact hYt
          · rw [he]; exact hYt1
  · rw [hV5, hV6]; exact hFpath
  · intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · rw [List.mem_singleton.mp h1]; exact hCY _ (rimReader_mem hs hp 0)
    · obtain ⟨u, hu1, hu2, hue⟩ := (mem_attachingPath hs).mp h2
      rw [← hue]; exact hs.f_notMem_Y u hu1 hu2
  · rw [hV5, hV6]
    intro x hx w hwD hw1 hw2 hadjxw
    obtain ⟨hxF, hxne1, hxne2⟩ := (mem_interior_iff_of_pathFrom hFpath).mp hx
    have hwC : w ∈ C := by
      rcases List.mem_append.mp hwD with h1 | h2
      · exact absurd (List.mem_singleton.mp h1) hw2
      · obtain ⟨u, _, hue⟩ := (mem_cycArc hp).mp h2; rw [← hue]; exact cyc_mem hp _
    rcases List.mem_append.mp hxF with h1 | h2
    · exact hxne1 (List.mem_singleton.mp h1)
    · obtain ⟨u, hu1, hu2, hue⟩ := (mem_attachingPath hs).mp h2
      rw [← hue] at hadjxw hxne2
      by_cases huk : u = k
      · subst huk; exact hxne2 rfl
      · by_cases hu1' : u = 1
        · subst hu1'; exact hw1 ((hs.adj_f_one_iff w hwC).mp hadjxw)
        · exact hs.not_adj_f u (by omega) (by omega) w hwC hadjxw

/-! ### Complete vertices and hole parities near `q 0` -/

/-- From the unique `Y`-complete edges on the two side holes, `q 0` must be `Y`-complete. -/
private theorem q0_yComplete_of_side_holes [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) (hp : 0 < C.length)
    {y₁ z₁ y₂ z₂ : V} (h1adj : G.Adj y₁ z₁) (h2adj : G.Adj y₂ z₂)
    (hin1 : ∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → q e = y₁ ∨ q e = z₁)
    (hin2 : ∀ e : ℕ, c ≤ e → e ≤ C.length → VertexComplete G (q e) Y → q e = y₂ ∨ q e = z₂)
    (hposA : ∀ w : V, (w = y₁ ∨ w = z₁) → VertexComplete G w Y ∧ ∃ e : ℕ, e ≤ a ∧ q e = w)
    (hposB : ∀ w : V, (w = y₂ ∨ w = z₂) →
      VertexComplete G w Y ∧ ∃ e : ℕ, c ≤ e ∧ e ≤ C.length ∧ q e = w) :
    VertexComplete G (q 0) Y := by
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hcub := hs.c_add_one_le_length
  have hqn0 : q C.length = q 0 := rimReader_congr hs hp (by simp)
  by_contra hq0nc
  obtain ⟨t, ht1, ht2, hYt, hYt1, hYleft⟩ : ∃ t : ℕ, 1 ≤ t ∧ t + 1 ≤ a ∧
      VertexComplete G (q t) Y ∧ VertexComplete G (q (t + 1)) Y ∧
      (∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → e = t ∨ e = t + 1) := by
    obtain ⟨hy₁c, u₁, hu₁a, hu₁q⟩ := hposA y₁ (Or.inl rfl)
    obtain ⟨hz₁c, u₂, hu₂a, hu₂q⟩ := hposA z₁ (Or.inr rfl)
    have hu₁0 : u₁ ≠ 0 := by intro hh; subst hh; exact hq0nc (hu₁q ▸ hy₁c)
    have hu₂0 : u₂ ≠ 0 := by intro hh; subst hh; exact hq0nc (hu₂q ▸ hz₁c)
    have hadj : G.Adj (q u₁) (q u₂) := by rw [hu₁q, hu₂q]; exact h1adj
    have hcons : u₂ = u₁ + 1 ∨ u₁ = u₂ + 1 := by
      rcases rimReader_consecutive_of_adj hs hp (show u₁ < C.length by omega)
          (show u₂ < C.length by omega) hadj with hq | hq
      · left; rwa [Nat.mod_eq_of_lt (show u₁ + 1 < C.length by omega)] at hq
      · right; rwa [Nat.mod_eq_of_lt (show u₂ + 1 < C.length by omega)] at hq
    have hYl : ∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → e = u₁ ∨ e = u₂ := fun e he hce =>
      (hin1 e he hce).elim
        (fun hh => Or.inl (rimReader_inj hs hp (by omega) (by omega) (hh.trans hu₁q.symm)))
        (fun hh => Or.inr (rimReader_inj hs hp (by omega) (by omega) (hh.trans hu₂q.symm)))
    rcases hcons with hc | hc
    · exact ⟨u₁, by omega, by omega, hu₁q ▸ hy₁c, by rw [← hc, hu₂q]; exact hz₁c,
        fun e he hce => (hYl e he hce).elim Or.inl (fun hh => Or.inr (by omega))⟩
    · exact ⟨u₂, by omega, by omega, hu₂q ▸ hz₁c, by rw [← hc, hu₁q]; exact hy₁c,
        fun e he hce => (hYl e he hce).elim (fun hh => Or.inr (by omega)) Or.inl⟩
  obtain ⟨sg, hsg1, hsg2, hYs, hYs1, hYright⟩ : ∃ sg : ℕ, c ≤ sg ∧ sg + 2 ≤ C.length ∧
      VertexComplete G (q sg) Y ∧ VertexComplete G (q (sg + 1)) Y ∧
      (∀ e : ℕ, c ≤ e → e < C.length → VertexComplete G (q e) Y → e = sg ∨ e = sg + 1) := by
    obtain ⟨hy₂c, v₁, hv₁1, hv₁2, hv₁q⟩ := hposB y₂ (Or.inl rfl)
    obtain ⟨hz₂c, v₂, hv₂1, hv₂2, hv₂q⟩ := hposB z₂ (Or.inr rfl)
    have hv₁n : v₁ ≠ C.length := by intro hh; subst hh; exact hq0nc (hqn0 ▸ hv₁q ▸ hy₂c)
    have hv₂n : v₂ ≠ C.length := by intro hh; subst hh; exact hq0nc (hqn0 ▸ hv₂q ▸ hz₂c)
    have hadj : G.Adj (q v₁) (q v₂) := by rw [hv₁q, hv₂q]; exact h2adj
    have hcons : v₂ = v₁ + 1 ∨ v₁ = v₂ + 1 := by
      rcases rimReader_consecutive_of_adj hs hp (show v₁ < C.length by omega)
          (show v₂ < C.length by omega) hadj with hq | hq
      · left
        by_cases hlt : v₁ + 1 < C.length
        · rwa [Nat.mod_eq_of_lt hlt] at hq
        · rw [show v₁ + 1 = C.length by omega, Nat.mod_self] at hq; omega
      · right
        by_cases hlt : v₂ + 1 < C.length
        · rwa [Nat.mod_eq_of_lt hlt] at hq
        · rw [show v₂ + 1 = C.length by omega, Nat.mod_self] at hq; omega
    have hYr : ∀ e : ℕ, c ≤ e → e < C.length → VertexComplete G (q e) Y →
        e = v₁ ∨ e = v₂ := fun e h1 h2 hce =>
      (hin2 e h1 (by omega) hce).elim
        (fun hh => Or.inl (rimReader_inj hs hp (by omega) (by omega) (hh.trans hv₁q.symm)))
        (fun hh => Or.inr (rimReader_inj hs hp (by omega) (by omega) (hh.trans hv₂q.symm)))
    rcases hcons with hc | hc
    · exact ⟨v₁, by omega, by omega, hv₁q ▸ hy₂c, by rw [← hc, hv₂q]; exact hz₂c,
        fun e h1 h2 hce => (hYr e h1 h2 hce).elim Or.inl (fun hh => Or.inr (by omega))⟩
    · exact ⟨v₂, by omega, by omega, hv₂q ▸ hz₂c, by rw [← hc, hv₁q]; exact hy₂c,
        fun e h1 h2 hce => (hYr e h1 h2 hce).elim (fun hh => Or.inr (by omega)) Or.inl⟩
  exact not_q0_yComplete_absurd hs hac2 hp ht1 ht2 hsg1 hsg2 hYt hYt1 hYs hYs1 hYleft hYright hq0nc

/-- Once `q 0` is `Y`-complete, the unique `Y`-complete edges on the two side holes force `q 1`
and `q (n - 1)` to be `Y`-complete and all other vertices on both side arcs not to be. -/
private theorem complete_neighbours_of_q0 {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) (hp : 0 < C.length)
    {y₁ z₁ y₂ z₂ : V} (h1ne : y₁ ≠ z₁) (h1adj : G.Adj y₁ z₁) (h2ne : y₂ ≠ z₂)
    (h2adj : G.Adj y₂ z₂)
    (hin1 : ∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → q e = y₁ ∨ q e = z₁)
    (hin2 : ∀ e : ℕ, c ≤ e → e ≤ C.length → VertexComplete G (q e) Y → q e = y₂ ∨ q e = z₂)
    (hposA : ∀ w : V, (w = y₁ ∨ w = z₁) → VertexComplete G w Y ∧ ∃ e : ℕ, e ≤ a ∧ q e = w)
    (hposB : ∀ w : V, (w = y₂ ∨ w = z₂) →
      VertexComplete G w Y ∧ ∃ e : ℕ, c ≤ e ∧ e ≤ C.length ∧ q e = w)
    (hY0 : VertexComplete G (q 0) Y) :
    VertexComplete G (q 1) Y ∧ VertexComplete G (q (C.length - 1)) Y ∧
      (∀ e : ℕ, 2 ≤ e → e ≤ a → ¬ VertexComplete G (q e) Y) ∧
      (∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (q e) Y) := by
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hcub := hs.c_add_one_le_length
  have hqn0 : q C.length = q 0 := rimReader_congr hs hp (by simp)
  have hadj0e : ∀ e : ℕ, e ≤ a → e ≠ 0 → VertexComplete G (q e) Y → G.Adj (q 0) (q e) := by
    intro e he he0 hce
    have hne : q 0 ≠ q e := fun hq => he0 (rimReader_inj hs hp (by omega) (by omega) hq).symm
    rcases hin1 0 (by omega) hY0 with h0 | h0 <;> rcases hin1 e he hce with hE | hE
    · exact absurd (h0.trans hE.symm) hne
    · rw [h0, hE]; exact h1adj
    · rw [h0, hE]; exact h1adj.symm
    · exact absurd (h0.trans hE.symm) hne
  have hadj0e2 : ∀ e : ℕ, c ≤ e → e < C.length → VertexComplete G (q e) Y →
      G.Adj (q 0) (q e) := by
    intro e h1 h2 hce
    have h0 : q 0 = y₂ ∨ q 0 = z₂ := by
      have hh := hin2 C.length (by omega) le_rfl (by rw [hqn0]; exact hY0); rwa [hqn0] at hh
    have hne : q 0 ≠ q e := fun hq => by
      have := rimReader_inj hs hp (by omega : 0 < C.length) h2 hq; omega
    rcases h0 with h0 | h0 <;> rcases hin2 e h1 (by omega) hce with hE | hE
    · exact absurd (h0.trans hE.symm) hne
    · rw [h0, hE]; exact h2adj
    · rw [h0, hE]; exact h2adj.symm
    · exact absurd (h0.trans hE.symm) hne
  have hconfL : ∀ e : ℕ, 2 ≤ e → e ≤ a → ¬ VertexComplete G (q e) Y := fun e h2 hea hce => by
    rcases rimReader_consecutive_of_adj hs hp (by omega : 0 < C.length)
        (by omega : e < C.length) (hadj0e e hea (by omega) hce) with hq | hq
    · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length)] at hq; omega
    · by_cases hlt : e + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hq; omega
      · omega
  have hconfR : ∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (q e) Y :=
    fun e h1 h2 hce => by
      rcases rimReader_consecutive_of_adj hs hp (by omega : 0 < C.length)
          (by omega : e < C.length) (hadj0e2 e h1 (by omega) hce) with hq | hq
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length)] at hq; omega
      · by_cases hlt : e + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hq; omega
        · omega
  have hY1 : VertexComplete G (q 1) Y := by
    obtain ⟨e, hea, he0, hcew⟩ : ∃ e : ℕ, e ≤ a ∧ e ≠ 0 ∧ VertexComplete G (q e) Y := by
      rcases hin1 0 (by omega) hY0 with h0 | h0
      · obtain ⟨hzc, e, hea, hqe⟩ := hposA z₁ (Or.inr rfl)
        exact ⟨e, hea, fun he0 => by subst he0; exact h1ne (h0.symm.trans hqe), hqe ▸ hzc⟩
      · obtain ⟨hyc, e, hea, hqe⟩ := hposA y₁ (Or.inl rfl)
        exact ⟨e, hea, fun he0 => by subst he0; exact h1ne (hqe.symm.trans h0), hqe ▸ hyc⟩
    have he1 : e = 1 := by
      rcases rimReader_consecutive_of_adj hs hp (by omega : 0 < C.length)
          (by omega : e < C.length) (hadj0e e hea he0 hcew) with hq | hq
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length)] at hq; omega
      · by_cases hlt : e + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hq; omega
        · omega
    exact he1 ▸ hcew
  have hYn : VertexComplete G (q (C.length - 1)) Y := by
    obtain ⟨e, he1, he2, hcew⟩ : ∃ e : ℕ, c ≤ e ∧ e < C.length ∧ VertexComplete G (q e) Y := by
      have h0 : q 0 = y₂ ∨ q 0 = z₂ := by
        have hh := hin2 C.length (by omega) le_rfl (by rw [hqn0]; exact hY0); rwa [hqn0] at hh
      rcases h0 with h0 | h0
      · obtain ⟨hzc, e, he1, he2, hqe⟩ := hposB z₂ (Or.inr rfl)
        have hne : e ≠ C.length := fun hh => by
          subst hh; exact h2ne (h0.symm.trans (hqn0.symm.trans hqe))
        exact ⟨e, he1, by omega, hqe ▸ hzc⟩
      · obtain ⟨hyc, e, he1, he2, hqe⟩ := hposB y₂ (Or.inl rfl)
        have hne : e ≠ C.length := fun hh => by
          subst hh; exact h2ne (hqe.symm.trans (hqn0.trans h0))
        exact ⟨e, he1, by omega, hqe ▸ hyc⟩
    have hen : e = C.length - 1 := by
      rcases rimReader_consecutive_of_adj hs hp (by omega : 0 < C.length) he2
          (hadj0e2 e he1 he2 hcew) with hq | hq
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length)] at hq; omega
      · by_cases hlt : e + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hq; omega
        · omega
    exact hen ▸ hcew
  exact ⟨hY1, hYn, hconfL, hconfR⟩

/-- Establishes that `q 0`, `q 1`, and `q (n - 1)` are `Y`-complete, that no other vertex in the
two side arcs is `Y`-complete, and that both side holes are even. -/
private theorem rim_complete_and_parity_data [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) (hp : 0 < C.length) :
    VertexComplete G (q 0) Y ∧ VertexComplete G (q 1) Y ∧
      VertexComplete G (q (C.length - 1)) Y ∧
      (∀ e : ℕ, 2 ≤ e → e ≤ a → ¬ VertexComplete G (q e) Y) ∧
      (∀ e : ℕ, c ≤ e → e + 2 ≤ C.length → ¬ VertexComplete G (q e) Y) ∧
      Even (k + a + 1) ∧ Even (k + (C.length - c) + 1) := by
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hC : IsHoleList G C := rim_isHoleList hs
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hs.inF6
  have hYanti : AnticonnectedSet G Y := hs.isWheel.anticonnected
  have hCY : ∀ w ∈ C, w ∉ Y := hs.isWheel.notMem
  have hcyc : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hs.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC hcyc
  have hstep : ∀ z w : V, z ∈ C → w ∈ C → G.Adj z w → (π z ≠ π w ↔ EdgeComplete G Y z w) :=
    fun z w hz hw hadj => parity_step hC hcyc hπ hz hw hadj
  have hcub := hs.c_add_one_le_length
  have hSY : ∀ z ∈ attachingPath P k, z ∉ Y := fun z hz => by
    obtain ⟨u, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz; exact hs.f_notMem_Y u h1 h2
  have hSnc : ∀ z ∈ attachingPath P k, ¬ VertexComplete G z Y := fun z hz => by
    obtain ⟨u, h1, h2, rfl⟩ := (mem_attachingPath hs).mp hz; exact hs.not_vertexComplete_f u h1 h2
  have hq0 : q 0 = cyc C hp b := rimReader_eq_cyc hs hp 0
  have hqa : q a = cyc C hp (b + a) := rimReader_eq_cyc hs hp a
  have hqc : q c = cyc C hp (b + c) := rimReader_eq_cyc hs hp c
  have hπa : π (q 0) ≠ π (q a) := fun he => (hs.oppositeWheelParity_q a hs.adj_f_k_q_a).not_same
    ((hπ (q 0) (q a) (rimReader_mem hs hp 0) (rimReader_mem hs hp a)
      (hs.oppositeWheelParity_q a hs.adj_f_k_q_a).ne).mpr he)
  have hπc : π (q 0) ≠ π (q c) := fun he => (hs.oppositeWheelParity_q c hs.adj_f_k_q_c).not_same
    ((hπ (q 0) (q c) (rimReader_mem hs hp 0) (rimReader_mem hs hp c)
      (hs.oppositeWheelParity_q c hs.adj_f_k_q_c).ne).mpr he)
  obtain ⟨h1even, -, y₁, z₁, h1set, h1ne, h1adj⟩ :=
    hole_unique_completeEdge hC hp hBerge hYanti hCY hπ2 hstep hs.one_le_a hs.a_add_two_le_length
      hSY hSnc (by rw [← hq0, ← hqa]; exact hπa) (first_side_isHoleList hs hp)
  have hqn : q 0 = cyc C hp (b + c + (C.length - c)) := by
    have hidx : b + c + (C.length - c) = b + C.length := by omega
    rw [hidx, hq0]
    exact cyc_congr hp (by rw [Nat.add_mod_right])
  obtain ⟨h2even, -, y₂, z₂, h2set, h2ne, h2adj⟩ :=
    hole_unique_completeEdge hC hp hBerge hYanti hCY hπ2 hstep
      (by omega : 1 ≤ C.length - c) (by omega : C.length - c + 2 ≤ C.length)
      (fun z hz => hSY z (List.mem_reverse.mp hz)) (fun z hz => hSnc z (List.mem_reverse.mp hz))
      (by rw [← hqc, ← hqn]; exact fun he => hπc he.symm) (second_side_isHoleList hs hp)
  rw [attachingPath_length hs] at h1even
  rw [List.length_reverse, attachingPath_length hs] at h2even
  have hin1 : ∀ e : ℕ, e ≤ a → VertexComplete G (q e) Y → q e = y₁ ∨ q e = z₁ := fun e he hce => by
    have hh := (Set.ext_iff.mp h1set (q e)).mp
      ⟨(mem_first_side_hole hs hp).mpr (Or.inr ⟨e, he, rfl⟩), hce⟩
    simpa using hh
  have hin2 : ∀ e : ℕ, c ≤ e → e ≤ C.length → VertexComplete G (q e) Y →
      q e = y₂ ∨ q e = z₂ := fun e h1 h2 hce => by
    have hh := (Set.ext_iff.mp h2set (q e)).mp
      ⟨(mem_second_side_hole hs hp).mpr (Or.inr ⟨e, h1, h2, rfl⟩), hce⟩
    simpa using hh
  have hposA : ∀ w : V, (w = y₁ ∨ w = z₁) →
      VertexComplete G w Y ∧ ∃ e : ℕ, e ≤ a ∧ q e = w := fun w hw => by
    obtain ⟨hmem, hwc⟩ := (Set.ext_iff.mp h1set w).mpr (by rcases hw with rfl | rfl <;> simp)
    refine ⟨hwc, ?_⟩
    rcases (mem_first_side_hole hs hp).mp hmem with ⟨u, hu1, hu2, rfl⟩ | ⟨e, he, rfl⟩
    · exact absurd hwc (hs.not_vertexComplete_f u hu1 hu2)
    · exact ⟨e, he, rfl⟩
  have hposB : ∀ w : V, (w = y₂ ∨ w = z₂) →
      VertexComplete G w Y ∧ ∃ e : ℕ, c ≤ e ∧ e ≤ C.length ∧ q e = w := fun w hw => by
    obtain ⟨hmem, hwc⟩ := (Set.ext_iff.mp h2set w).mpr (by rcases hw with rfl | rfl <;> simp)
    refine ⟨hwc, ?_⟩
    rcases (mem_second_side_hole hs hp).mp hmem with ⟨u, hu1, hu2, rfl⟩ | ⟨e, he1, he2, rfl⟩
    · exact absurd hwc (hs.not_vertexComplete_f u hu1 hu2)
    · exact ⟨e, he1, he2, rfl⟩
  have hY0 : VertexComplete G (q 0) Y :=
    q0_yComplete_of_side_holes hs hac2 hp h1adj h2adj hin1 hin2 hposA hposB
  obtain ⟨hY1, hYn, hconfL, hconfR⟩ :=
    complete_neighbours_of_q0 hs hac2 hp h1ne h1adj h2ne h2adj hin1 hin2 hposA hposB hY0
  exact ⟨hY0, hY1, hYn, hconfL, hconfR, h1even, h2even⟩

/-! ### Ruling out far neighbours in both directions -/

/-- Reading `C.reverse` from offset `C.length - 1 - b` reverses the rim reader `q`. -/
private theorem cyc_reverse_eq_rimReader {G : SimpleGraph V} {C : List V} {Y : Set V} {P : List V}
    {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hp : 0 < C.length)
    (hrpos : 0 < C.reverse.length) {t : ℕ} (ht : t ≤ C.length) :
    cyc C.reverse hrpos (C.length - 1 - b + t) = q (C.length - t) := by
  have hbl := hs.b_lt_length
  rw [rimReader_eq_cyc hs hp (C.length - t)]
  simp only [cyc]
  rw [List.getElem_reverse]
  refine getElem_congr_idx C _ _ ?_
  rw [List.length_reverse]
  have hsum : (((C.length - 1 - b + t) % C.length) + ((b + (C.length - t)) % C.length))
      % C.length = (C.length - 1) % C.length := by
    have hadd := Nat.ModEq.add (Nat.mod_modEq (C.length - 1 - b + t) C.length)
      (Nat.mod_modEq (b + (C.length - t)) C.length)
    rw [show (C.length - 1 - b + t) + (b + (C.length - t)) = (C.length - 1) + C.length by omega]
      at hadd
    exact hadd.trans (Nat.add_mod_right _ _)
  have hkey := mod_pair_eq hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsum
  omega

/-- In the setting of the attachment theorem for odd wheels, with `a + 2 ≤ c`, the vertex `f_k` has
no neighbour `q_d` with `2 ≤ d ≤ c - 2`, and no neighbour `q_d` with `a + 2 ≤ d ≤ n - 2`, where `n`
is the length of the hole. -/
theorem no_far_neighbours_of_path_end [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {P : List V} {q f : ℕ → V} {b a c k : ℕ}
    (hs : SingleFirstAttachmentConfig G C Y P q f b a c k) (hac2 : a + 2 ≤ c) :
    (∀ d : ℕ, 2 ≤ d → d + 2 ≤ c → ¬ G.Adj (f k) (q d)) ∧
    (∀ d : ℕ, a + 2 ≤ d → d + 2 ≤ C.length → ¬ G.Adj (f k) (q d)) := by
  have hn6 : 6 ≤ C.length := six_le_rim_length hs
  have hp : 0 < C.length := by omega
  have hC : IsHoleList G C := rim_isHoleList hs
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hs.inF6
  have hcyc : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hs.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC hcyc
  obtain ⟨hY0, hY1, hYn, hconfL, hconfR, hpar1, hpar2⟩ := rim_complete_and_parity_data hs hac2 hp
  have hka := hs.two_le_k
  have halb := hs.one_le_a
  have hcub := hs.c_add_one_le_length
  have hplen := hs.length_eq
  have hSlen := attachingPath_length hs
  have hS := attachingPath_isPathFrom hs
  have hSmem : ∀ x : V, x ∈ attachingPath P k ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ f t = x :=
    fun _ => mem_attachingPath hs
  have hf1k : f 1 ≠ f k := pathReader_ne hs (by omega) (by omega) (by omega)
  have hfinj : ∀ s t : ℕ, 1 ≤ s → s ≤ k → 1 ≤ t → t ≤ k → f s = f t → s = t :=
    fun s t _ hsk _ htk he => pathReader_inj hs (by omega) (by omega) he
  have hqn0 : q C.length = q 0 := rimReader_congr hs hp (by simp)
  have hnbrk : ∀ u : V, u ∈ C → G.Adj (f k) u → π u ≠ π (q 0) := by
    intro u huC hadju he
    obtain ⟨d, -, rfl⟩ := exists_rimReader_eq hs hp huC
    exact (hs.oppositeWheelParity_q d hadju).not_same
      ((hπ (q 0) (q d) (rimReader_mem hs hp 0) (rimReader_mem hs hp d)
        (hs.oppositeWheelParity_q d hadju).ne).mpr he.symm)
  have hqe : ∀ e : ℕ, cyc C hp (b + e) = q e := fun e => (rimReader_eq_cyc hs hp e).symm
  have hqe0 : cyc C hp b = q 0 := (rimReader_eq_cyc hs hp 0).symm
  constructor
  · -- Forward direction along the rim
    have hcore := no_far_neighbours_one_side (D := C) (hD := hC) (hDpos := hp) (β := b)
      (S := attachingPath P k) hs.inF6 hs.isWheel hπ2 hπ (fun _ => Iff.rfl) rfl
      hs.two_le_k hS hSlen hSmem hf1k hfinj
      (fun t h1 h2 => hs.f_notMem_C t h1 h2) (fun t h1 h2 => hs.f_notMem_Y t h1 h2)
      (fun t h1 h2 => hs.not_vertexComplete_f t h1 h2)
      (by intro u huC; rw [hqe0]; exact hs.adj_f_one_iff u huC)
      hs.not_adj_f hac2 hcub
      (by rw [hqe0]; exact hs.not_adj_f_k_q_zero) (by rw [hqe c]; exact hs.adj_f_k_q_c)
      (by intro e he hadj; rw [hqe e] at hadj; exact last_adj_index_range hs he hadj)
      (by rw [hqe0]; exact hY0) (by rw [hqe 1]; exact hY1)
      (by rw [hqe (C.length - 1)]; exact hYn)
      (by intro e h1 h2; rw [hqe e]; exact hconfL e h1 h2)
      (by intro e h1 h2; rw [hqe e]; exact hconfR e h1 h2)
      hpar2 (by intro u huC hadju; rw [hqe0]; exact hnbrk u huC hadju)
    intro d h1 h2; rw [← hqe d]; exact hcore d h1 h2
  · -- Reverse direction along the rim
    have hrpos : 0 < C.reverse.length := by rw [List.length_reverse]; omega
    have hbr0 : cyc C.reverse hrpos (C.length - 1 - b) = q 0 := by
      have hh := cyc_reverse_eq_rimReader hs hp hrpos (Nat.zero_le _)
      rwa [Nat.add_zero, Nat.sub_zero, hqn0] at hh
    have hcore2 := no_far_neighbours_one_side (D := C.reverse) (hD := isHoleList_reverse hC)
      (hDpos := hrpos) (β := C.length - 1 - b) (S := attachingPath P k)
      hs.inF6 hs.isWheel hπ2 hπ (fun _ => List.mem_reverse) List.length_reverse
      hs.two_le_k hS hSlen hSmem hf1k hfinj
      (fun t h1 h2 => hs.f_notMem_C t h1 h2) (fun t h1 h2 => hs.f_notMem_Y t h1 h2)
      (fun t h1 h2 => hs.not_vertexComplete_f t h1 h2)
      (by intro u huC; rw [hbr0]; exact hs.adj_f_one_iff u huC)
      hs.not_adj_f (a := C.length - c) (c := C.length - a) (by omega) (by omega)
      (by rw [hbr0]; exact hs.not_adj_f_k_q_zero)
      (by
        rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega), Nat.sub_sub_self (by omega)]
        exact hs.adj_f_k_q_a)
      (by
        intro e he hadj
        rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega)] at hadj
        rcases Nat.eq_zero_or_pos e with rfl | he0
        · exfalso; rw [Nat.sub_zero, hqn0] at hadj; exact hs.not_adj_f_k_q_zero hadj
        · have := last_adj_index_range hs (d := C.length - e) (by omega) hadj; omega)
      (by rw [hbr0]; exact hY0)
      (by rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega)]; exact hYn)
      (by
        rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega), Nat.sub_sub_self (by omega)]
        exact hY1)
      (by
        intro e h1 h2
        rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega)]
        exact hconfR (C.length - e) (by omega) (by omega))
      (by
        intro e h1 h2
        rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega)]
        exact hconfL (C.length - e) (by omega) (by omega))
      (by rw [Nat.sub_sub_self (by omega)]; exact hpar1)
      (by intro u huC hadju; rw [hbr0]; exact hnbrk u huC hadju)
    intro d h1 h2 hadj
    refine hcore2 (C.length - d) (by omega) (by omega) ?_
    rw [cyc_reverse_eq_rimReader hs hp hrpos (by omega), Nat.sub_sub_self (by omega)]
    exact hadj

end PaperLib.PerfectGraph
