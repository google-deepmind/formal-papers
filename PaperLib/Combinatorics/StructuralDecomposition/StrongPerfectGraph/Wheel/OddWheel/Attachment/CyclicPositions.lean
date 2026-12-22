/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
import Mathlib.Tactic.TypeStar

/-!
# Cyclic positions on the rim

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. Its proof numbers the rim vertices
and argues about arcs. This file gives that language: re-orienting the rim so that a given edge is
at positions `0` and `1`, the vertex `cyc D hpos t` at a cyclic position, and the list `cycArc` of
consecutive rim vertices. It also proves that along consecutive rim vertices, the number of
`Y`-complete edges has the parity of the wheel parities of the two ends.

## Main definitions

* `cyc`: the rim vertex at a cyclic position
* `cycArc`: a run of consecutive rim vertices

## Main results

* `exists_reorient`: re-orienting the rim
* `parity_telescope`: counting complete edges by parity
* `cycArc_isPathFrom`: arcs are paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### Re-orienting the rim

To place a chosen rim edge at positions `0` and `1`, we replace `C` by a rotation of `C` or of
`C.reverse`. Both vertex membership and wheel parity are preserved by this change. -/

/-- For an edge `uv` of a hole `C`, there is a hole `D` with the same vertices and length as `C`
such that `D` starts with `u, v`. -/
theorem exists_reorient {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hadj : G.Adj u v) :
    ∃ D : List V, IsHoleList G D ∧ D.length = C.length ∧ (∀ w : V, w ∈ D ↔ w ∈ C) ∧
      ∃ (h0 : 0 < D.length) (h1 : 1 < D.length), D[0]'h0 = u ∧ D[1]'h1 = v := by
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hnpos : 0 < C.length := by omega
  obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
  have hadjij : G.Adj (C[i]'hi) (C[j]'hj) := by rw [hiu, hjv]; exact hadj
  have hfb : j % C.length = (i + 1) % C.length ∨ i % C.length = (j + 1) % C.length := by
    rcases hole_adj_index hC hi hj hadjij with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show i + 1 < C.length by omega)]
      omega
    · right
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show j + 1 < C.length by omega)]
      omega
    · right
      rw [Nat.mod_eq_of_lt hi, h1, h2, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    · left
      rw [Nat.mod_eq_of_lt hj, h1, h2, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
  rcases hfb with hfwd | hbwd
  · -- `v` follows `u`: rotate `C` so that `u` comes first.
    have hlen : (C.rotate i).length = C.length := List.length_rotate C i
    refine ⟨C.rotate i, isHoleList_rotate hC i, hlen, fun w => List.mem_rotate,
      by omega, by omega, ?_, ?_⟩
    · rw [getElem_rotate_eq (C := C) hnpos (by omega),
        getElem_eq_of_index_eq C (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hi) (Nat.mod_lt _
            hnpos) hi]
      exact hiu
    · rw [getElem_rotate_eq (C := C) hnpos (by omega),
        getElem_eq_of_index_eq C (by rw [show 1 + i = i + 1 by omega, ← hfwd, Nat.mod_eq_of_lt hj])
            (Nat.mod_lt _ hnpos) hj]
      exact hjv
  · -- `u` follows `v`: reverse `C` and rotate.
    have hrlen : C.reverse.length = C.length := List.length_reverse
    have hRhole : IsHoleList G C.reverse := isHoleList_reverse hC
    have hlen : (C.reverse.rotate (C.length - 1 - i)).length = C.length := by
      rw [List.length_rotate, hrlen]
    have hidx0 : (0 + (C.length - 1 - i)) % C.reverse.length = C.length - 1 - i := by
      rw [hrlen, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hidx1 : C.length - 1 - ((1 + (C.length - 1 - i)) % C.reverse.length) = j := by
      rw [hrlen]
      by_cases h0 : i = 0
      · have hjn : j = C.length - 1 := by
          rw [h0] at hbwd
          rw [Nat.mod_eq_of_lt (show (0 : ℕ) < C.length by omega)] at hbwd
          by_cases hjl : j + 1 < C.length
          · rw [Nat.mod_eq_of_lt hjl] at hbwd; omega
          · omega
        rw [h0, show 1 + (C.length - 1 - 0) = C.length by omega, Nat.mod_self]
        omega
      · have hji : j + 1 = i := by
          rw [Nat.mod_eq_of_lt hi] at hbwd
          by_cases hjl : j + 1 < C.length
          · rw [Nat.mod_eq_of_lt hjl] at hbwd; omega
          · rw [show j + 1 = C.length by omega, Nat.mod_self] at hbwd; omega
        rw [show 1 + (C.length - 1 - i) = C.length - i by omega,
          Nat.mod_eq_of_lt (show C.length - i < C.length by omega)]
        omega
    refine ⟨C.reverse.rotate (C.length - 1 - i), isHoleList_rotate hRhole _, hlen,
      fun w => by rw [List.mem_rotate, List.mem_reverse], by omega, by omega, ?_, ?_⟩
    · rw [getElem_rotate_eq (C := C.reverse) (by omega) (by omega),
        getElem_eq_of_index_eq C.reverse hidx0 (Nat.mod_lt _ (by omega)) (show C.length - 1 - i <
            C.reverse.length by omega),
        List.getElem_reverse,
        getElem_eq_of_index_eq C (by omega) (by omega) hi]
      exact hiu
    · rw [getElem_rotate_eq (C := C.reverse) (by omega) (by omega),
        List.getElem_reverse,
        getElem_eq_of_index_eq C (by rw [hrlen] at hidx1 ⊢; omega) (by omega) hj]
      exact hjv

/-! ### The rim as an index function -/

/-- The vertex of the list `D` at position `t mod |D|`. -/
@[expose] noncomputable def cyc (D : List V) (hpos : 0 < D.length) (t : ℕ) : V :=
  D[t % D.length]'(Nat.mod_lt _ hpos)

/-- Below the length of `D`, the vertex at position `t` is the `t`-th entry of `D`. -/
theorem cyc_eq {D : List V} (hpos : 0 < D.length) {t : ℕ} (ht : t < D.length) :
    cyc D hpos t = D[t]'ht := by
  simp only [cyc]
  exact getElem_eq_of_index_eq D (Nat.mod_eq_of_lt ht) _ ht

/-- Every vertex at a cyclic position lies on `D`. -/
theorem cyc_mem {D : List V} (hpos : 0 < D.length) (t : ℕ) : cyc D hpos t ∈ D :=
  List.getElem_mem _

/-- Positions that agree modulo `|D|` give the same vertex. -/
theorem cyc_congr {D : List V} (hpos : 0 < D.length) {s t : ℕ} (h : s % D.length = t % D.length) :
    cyc D hpos s = cyc D hpos t := by
  simp only [cyc]
  exact getElem_eq_of_index_eq D h _ _

/-- On a hole, equal vertices come from positions that agree modulo `|D|`. -/
theorem cyc_inj {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D) (hpos : 0 < D.length)
    {s t : ℕ} (h : cyc D hpos s = cyc D hpos t) : s % D.length = t % D.length :=
  (List.Nodup.getElem_inj_iff hD.2.1).mp h

/-- On a hole, the vertices at positions `s` and `t` are adjacent exactly when `t ≡ s + 1` or `s ≡ t
+ 1` modulo `|D|`. -/
theorem cyc_adj {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D) (hpos : 0 < D.length)
    (s t : ℕ) :
    G.Adj (cyc D hpos s) (cyc D hpos t) ↔
      (t % D.length = (s + 1) % D.length ∨ s % D.length = (t + 1) % D.length) := by
  simp only [cyc]
  rw [hD.adj_iff (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos),
    Nat.mod_add_mod, Nat.mod_add_mod]

/-- Every vertex of `D` sits at some position below `|D|`. -/
theorem cyc_surj {D : List V} (hpos : 0 < D.length) {x : V} (hx : x ∈ D) :
    ∃ t, t < D.length ∧ cyc D hpos t = x := by
  obtain ⟨t, ht, hte⟩ := List.getElem_of_mem hx
  exact ⟨t, ht, by rw [cyc_eq hpos ht]; exact hte⟩

/-! ### Arcs of the rim -/

/-- The list of the `L` consecutive vertices of `D` from cyclic position `a`. -/
@[expose] noncomputable def cycArc (D : List V) (hpos : 0 < D.length) (a L : ℕ) : List V :=
  (List.range L).map (fun t => cyc D hpos (a + t))

/-- The run from `a` of `L` vertices has length `L`. -/
theorem cycArc_length {D : List V} (hpos : 0 < D.length) (a L : ℕ) :
    (cycArc D hpos a L).length = L := by simp [cycArc]

/-- The `t`-th vertex of the run from `a` is the vertex at position `a + t`. -/
theorem cycArc_getElem {D : List V} (hpos : 0 < D.length) {a L t : ℕ}
    (ht : t < (cycArc D hpos a L).length) :
    (cycArc D hpos a L)[t]'ht = cyc D hpos (a + t) := by
  simp only [cycArc, List.getElem_map, List.getElem_range]

/-- A vertex lies on the run from `a` of `L` vertices exactly when it sits at position `a + t` for
some `t < L`. -/
theorem mem_cycArc {D : List V} (hpos : 0 < D.length) {a L : ℕ} {x : V} :
    x ∈ cycArc D hpos a L ↔ ∃ t, t < L ∧ cyc D hpos (a + t) = x := by
  simp only [cycArc, List.mem_map, List.mem_range]

/-- On a hole, a run of at least one and at most `|D| - 1` vertices is a path. -/
theorem cycArc_isPathList {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) {a L : ℕ} (hL1 : 1 ≤ L) (hL2 : L + 1 ≤ D.length) :
    IsPathList G (cycArc D hpos a L) := by
  have hlen : (cycArc D hpos a L).length = L := cycArc_length hpos a L
  have hkey : ∀ s t : ℕ, s < L → t < L → (a + s) % D.length = (a + t) % D.length → s = t := by
    intro s t hs ht h
    have h' : s % D.length = t % D.length :=
      Nat.ModEq.add_left_cancel' a (h : (a + s) ≡ (a + t) [MOD D.length])
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact h'
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro s hs t ht hst
    rw [List.mem_range] at hs ht
    exact hkey s t hs ht (cyc_inj hD hpos hst)
  · intro s t hs ht
    rw [hlen] at hs ht
    rw [cycArc_getElem, cycArc_getElem, cyc_adj hD hpos]
    constructor
    · rintro (h | h)
      · left
        have h' : t % D.length = (s + 1) % D.length :=
          Nat.ModEq.add_left_cancel' a
            (by rw [show a + (s + 1) = a + s + 1 by omega]; exact h)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show s + 1 < D.length by omega)] at h'
        omega
      · right
        have h' : s % D.length = (t + 1) % D.length :=
          Nat.ModEq.add_left_cancel' a
            (by rw [show a + (t + 1) = a + t + 1 by omega]; exact h)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show t + 1 < D.length by omega)] at h'
        omega
    · rintro (h | h)
      · left; rw [show a + t = a + s + 1 by omega]
      · right; rw [show a + s = a + t + 1 by omega]

/-- On a hole, a run of at least one and at most `|D| - 1` vertices from position `a` is a path from
the vertex at `a` to the vertex at `a + L - 1`. -/
theorem cycArc_isPathFrom {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) {a L : ℕ} (hL1 : 1 ≤ L) (hL2 : L + 1 ≤ D.length) :
    IsPathFrom G (cycArc D hpos a L) (cyc D hpos a) (cyc D hpos (a + L - 1)) := by
  have hlen : (cycArc D hpos a L).length = L := cycArc_length hpos a L
  refine ⟨cycArc_isPathList hD hpos hL1 hL2, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
        (show 0 < (cycArc D hpos a L).length by omega)]
    rw [cycArc_getElem]
    simp
  · rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (cycArc D hpos a L).length - 1 <
          (cycArc D hpos a L).length by omega)]
    rw [cycArc_getElem]
    congr 2
    omega

/-! ### Parity of the number of `Y`-complete edges along a chain of rim vertices -/

/-- Along a chain of consecutive rim vertices the number of `Y`-complete edges has the parity of
`π` of the two ends: an edge of the rim is `Y`-complete exactly when its ends have opposite
wheel-parity. -/
theorem parity_telescope {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ}
    (hπ2 : ∀ x : V, π x < 2)
    (hstep : ∀ x y : V, x ∈ C → y ∈ C → G.Adj x y → (π x ≠ π y ↔ EdgeComplete G Y x y))
    (f : ℕ → V) (r : ℕ) :
    ∀ s : ℕ, r ≤ s → (∀ t, r ≤ t → t ≤ s → f t ∈ C) →
      (∀ t, r ≤ t → t < s → G.Adj (f t) (f (t + 1))) →
      (((Finset.Ico r s).filter (fun t => EdgeComplete G Y (f t) (f (t + 1)))).card
        + π (f r) + π (f s)) % 2 = 0 := by
  intro s
  induction s with
  | zero =>
      intro hrs _ _
      have hr0 : r = 0 := by omega
      subst hr0
      have h1 := hπ2 (f 0)
      simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.zero_add]
      omega
  | succ s ih =>
      intro hrs hmem hadj
      rcases Nat.lt_or_ge r (s + 1) with hlt | hge
      · have hrs' : r ≤ s := by omega
        have hprev := ih hrs' (fun t h1 h2 => hmem t h1 (by omega))
          (fun t h1 h2 => hadj t h1 (by omega))
        have hIco : Finset.Ico r (s + 1) = insert s (Finset.Ico r s) := by
          ext u
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : s ∉ Finset.Ico r s := by simp
        have hcard :
            ((Finset.Ico r (s + 1)).filter (fun t => EdgeComplete G Y (f t) (f (t + 1)))).card
              = ((Finset.Ico r s).filter (fun t => EdgeComplete G Y (f t) (f (t + 1)))).card
                + (if EdgeComplete G Y (f s) (f (s + 1)) then 1 else 0) := by
          rw [hIco, Finset.filter_insert]
          by_cases hE : EdgeComplete G Y (f s) (f (s + 1))
          · rw [ite_eq_left hE, ite_eq_left hE, Finset.card_insert_of_notMem
              (fun hc => hnotmem (Finset.mem_of_mem_filter _ hc))]
          · rw [ite_eq_right hE, ite_eq_right hE, Nat.add_zero]
        have hms : f s ∈ C := hmem s (by omega) (by omega)
        have hms1 : f (s + 1) ∈ C := hmem (s + 1) (by omega) (by omega)
        have hstep' := hstep (f s) (f (s + 1)) hms hms1 (hadj s (by omega) (by omega))
        have h1 := hπ2 (f r)
        have h2 := hπ2 (f s)
        have h3 := hπ2 (f (s + 1))
        rw [hcard]
        by_cases hE : EdgeComplete G Y (f s) (f (s + 1))
        · rw [ite_eq_left hE]
          have : π (f s) ≠ π (f (s + 1)) := hstep'.mpr hE
          omega
        · rw [ite_eq_right hE]
          have : π (f s) = π (f (s + 1)) := by
            by_contra hc
            exact hE (hstep'.mp hc)
          omega
      · have hre : r = s + 1 := by omega
        subst hre
        have h1 := hπ2 (f (s + 1))
        simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.zero_add]
        omega

/-! ### `%`-free hole adjacency, and the absence of triangles -/

/-- For positions `s, t` below `|D|` on a hole, adjacency of the two vertices means that `s` and `t`
are consecutive, or are `0` and `|D| - 1`. -/
theorem cyc_adj_index {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) {s t : ℕ} (hs : s < D.length) (ht : t < D.length)
    (h : G.Adj (cyc D hpos s) (cyc D hpos t)) :
    t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = D.length - 1) ∨ (t = 0 ∧ s = D.length - 1) := by
  rw [cyc_eq hpos hs, cyc_eq hpos ht] at h
  exact hole_adj_index hD hs ht h

/-- Distinct cyclic positions carry distinct vertices. -/
theorem cyc_ne {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D) (hpos : 0 < D.length)
    {s t : ℕ} (hs : s < D.length) (ht : t < D.length) (hst : s ≠ t) :
    cyc D hpos s ≠ cyc D hpos t := by
  intro he
  have hmod := cyc_inj hD hpos he
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hmod
  exact hst hmod

/-- Three distinct positions on a hole never carry three pairwise adjacent vertices. -/
theorem false_of_cyc_triangle {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D) (hpos : 0 <
    D.length)
    {s t r : ℕ} (hs : s < D.length) (ht : t < D.length) (hr : r < D.length)
    (h1 : G.Adj (cyc D hpos s) (cyc D hpos t)) (h2 : G.Adj (cyc D hpos s) (cyc D hpos r))
    (h3 : G.Adj (cyc D hpos t) (cyc D hpos r)) : False := by
  have hn4 : 4 ≤ D.length := hD.1
  have e1 := cyc_adj_index hD hpos hs ht h1
  have e2 := cyc_adj_index hD hpos hs hr h2
  have e3 := cyc_adj_index hD hpos ht hr h3
  omega

end PaperLib.PerfectGraph
