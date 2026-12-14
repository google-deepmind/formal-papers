/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteRuns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# A complete edge between neighbours of opposite parity

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete, with two rim
neighbours of opposite wheel parity. The first part of the theorem on such vertices says that every
path of `C` between two neighbours of `v` of opposite parity contains a `(Y ∪ {v})`-complete edge.
This file states the key step `ArcHasInteriorNeighbour` on cyclic positions of the rim, and derives
the first part from it.

## Main definitions

* `ArcHasInteriorNeighbour`: the key step on cyclic positions

## Main results

* `exists_completeEdge_on_path`: the complete edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {v : V}

/-! ### Small bridges -/

/-- A vertex is complete to `Y ∪ {v}` exactly when it is complete to `Y` and adjacent to `v`. -/
theorem vertexComplete_union {u : V} :
    VertexComplete G u (Y ∪ {v}) ↔ (VertexComplete G u Y ∧ G.Adj u v) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), h v (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact h2

/-- Opposite wheel parity is symmetric. -/
theorem oppositeWheelParity_symm {x y : V} (h : OppositeWheelParity G C Y x y) :
    OppositeWheelParity G C Y y x :=
  ⟨h.ne.symm, h.right_mem, h.left_mem, fun hs => h.not_same (sameWheelParity_symm hs)⟩

/-! ### Interior neighbour on an arc with opposite-parity ends -/

/-- For every arc of the rim from cyclic position `k` to `k + L`, with `1 ≤ L` and `L + 2 ≤ |C|`,
whose ends are neighbours of `v` of opposite wheel parity, either `L = 1` or some interior vertex of
the arc is a neighbour of `v`. -/
@[expose] def ArcHasInteriorNeighbour (G : SimpleGraph V) (C : List V) (Y : Set V) (v : V) : Prop :=
  ∀ (k L : ℕ) (x y : V), 1 ≤ L → L + 2 ≤ C.length →
    C[k % C.length]? = some x → C[(k + L) % C.length]? = some y →
    G.Adj v x → G.Adj v y →
    (∀ t, 0 < t → t < L → ¬ CycVert G ({v} : Set V) C (k + t)) →
    OppositeWheelParity G C Y x y →
    L = 1

/-! ### The induction -/

/-- A single-edge arc whose ends are neighbours of `v` of opposite wheel parity is
`(Y ∪ {v})`-complete. -/
private theorem base_edge (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length))
    {k : ℕ} {x y : V}
    (hx : C[k % C.length]? = some x) (hy : C[(k + 1) % C.length]? = some y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hopp : OppositeWheelParity G C Y x y) :
    CycEdge G (Y ∪ {v}) C k := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  have hxe : (C[k % C.length]'(Nat.mod_lt _ hn)) = x := by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hx
    exact Option.some_injective _ hx
  have hye : (C[(k + 1) % C.length]'(Nat.mod_lt _ hn)) = y := by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hy
    exact Option.some_injective _ hy
  have hadj : G.Adj x y := by
    rw [← hxe, ← hye]
    exact adj_of_succ_pos hC hn k
  have hxC : x ∈ C := hopp.left_mem
  have hyC : y ∈ C := hopp.right_mem
  have hxY : VertexComplete G x Y := by
    by_contra hcon
    exact hopp.not_same
      (sameWheelParity_of_adj_of_not_complete hC heven hxC hyC hadj hcon)
  have hyY : VertexComplete G y Y := by
    by_contra hcon
    exact hopp.not_same (sameWheelParity_symm
      (sameWheelParity_of_adj_of_not_complete hC heven hyC hxC hadj.symm
        hcon))
  exact ⟨x, y, hx, hy, hadj, vertexComplete_union.mpr ⟨hxY, hvx.symm⟩,
    vertexComplete_union.mpr ⟨hyY, hvy.symm⟩⟩

/-- Induction on arc length giving a `(Y ∪ {v})`-complete edge on an arc with opposite-parity ends.
-/
private theorem exists_ext_edge_aux (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length))
    (hcl : ArcHasInteriorNeighbour G C Y v)
    (π : V → ℕ)
    (hπ : ∀ z w : V, z ∈ C → w ∈ C → z ≠ w →
      (SameWheelParity G C Y z w ↔ π z = π w)) :
    ∀ (d L k : ℕ) (x y : V), L ≤ d → 1 ≤ L → L + 2 ≤ C.length →
      C[k % C.length]? = some x → C[(k + L) % C.length]? = some y →
      G.Adj v x → G.Adj v y → OppositeWheelParity G C Y x y →
      ∃ t, t < L ∧ CycEdge G (Y ∪ {v}) C (k + t) := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  intro d
  induction d with
  | zero => intro L k x y hd hL1 _ _ _ _ _ _; omega
  | succ d ih =>
      intro L k x y hd hL1 hLn hx hy hvx hvy hopp
      by_cases hnb : ∀ t, 0 < t → t < L → ¬ CycVert G ({v} : Set V) C (k + t)
      · have hL : L = 1 := hcl k L x y hL1 hLn hx hy hvx hvy hnb hopp
        subst hL
        exact ⟨0, by omega, base_edge hC heven hx hy hvx hvy hopp⟩
      · push Not at hnb
        obtain ⟨t, ht0, htL, hcv⟩ := hnb
        obtain ⟨z, hzget, hzc⟩ := hcv
        have hvz : G.Adj v z := (hzc v rfl).symm
        have hzC : z ∈ C := mem_of_pos hn hzget
        have hxC : x ∈ C := hopp.left_mem
        have hyC : y ∈ C := hopp.right_mem
        have hzx : z ≠ x := by
          rintro rfl
          have hpu := pos_unique hC hzget hx
          have h1 : (k + t) % C.length = (k + 0) % C.length := by
            rw [Nat.add_zero]; exact hpu
          have hcancel : t % C.length = 0 % C.length := Nat.ModEq.add_left_cancel' k h1
          rw [Nat.mod_eq_of_lt (show t < C.length by omega), Nat.zero_mod] at hcancel
          omega
        have hzy : z ≠ y := by
          rintro rfl
          have hpu := pos_unique hC hzget hy
          have hcancel : t % C.length = L % C.length := Nat.ModEq.add_left_cancel' k hpu
          rw [Nat.mod_eq_of_lt (show t < C.length by omega),
            Nat.mod_eq_of_lt (show L < C.length by omega)] at hcancel
          omega
        have hpxy : π x ≠ π y := fun he => hopp.not_same ((hπ x y hxC hyC hopp.ne).mpr he)
        rcases (show π z ≠ π x ∨ π z ≠ π y by omega) with hcase | hcase
        · have hoppxz : OppositeWheelParity G C Y x z :=
            ⟨fun he => hzx he.symm, hxC, hzC,
              fun hs => hcase (((hπ x z hxC hzC (fun he => hzx he.symm)).mp hs).symm)⟩
          obtain ⟨s, hs, hce⟩ :=
            ih t k x z (by omega) (by omega) (by omega) hx hzget hvx hvz hoppxz
          exact ⟨s, by omega, hce⟩
        · have hoppzy : OppositeWheelParity G C Y z y :=
            ⟨hzy, hzC, hyC, fun hs => hcase ((hπ z y hzC hyC hzy).mp hs)⟩
          obtain ⟨s, hs, hce⟩ :=
            ih (L - t) (k + t) z y (by omega) (by omega) (by omega) hzget
              (by rw [show k + t + (L - t) = k + L from by omega]; exact hy) hvz hvy hoppzy
          exact ⟨t + s, by omega, by rw [show k + (t + s) = k + t + s from by omega]; exact hce⟩

/-- Let `C` be a hole with an even number of `Y`-complete edges, and suppose
`ArcHasInteriorNeighbour G C Y v`. If the ends of the arc from position `k` to `k + L` are
neighbours of `v` of opposite wheel parity, with `1 ≤ L` and `L + 2 ≤ |C|`, then some edge of the
arc is `(Y ∪ {v})`-complete. -/
theorem exists_cycEdge_union_of_opposite (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length))
    (hcl : ArcHasInteriorNeighbour G C Y v)
    {L k : ℕ} {x y : V} (hL1 : 1 ≤ L) (hLn : L + 2 ≤ C.length)
    (hx : C[k % C.length]? = some x) (hy : C[(k + L) % C.length]? = some y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hopp : OppositeWheelParity G C Y x y) :
    ∃ t, t < L ∧ CycEdge G (Y ∪ {v}) C (k + t) := by
  obtain ⟨π, -, hπ⟩ := exists_parity_function hC heven
  exact exists_ext_edge_aux hC heven hcl π hπ L L k x y le_rfl hL1 hLn hx hy hvx hvy hopp

/-! ### The list form -/

private theorem core_edge (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length))
    (hcl : ArcHasInteriorNeighbour G C Y v)
    {Q : List V} {u w : V} {k : ℕ} (hQpath : IsPathList G Q) (hpre : Q <+: C.rotate k)
    (hQfrom : IsPathFrom G Q u w) (hvu : G.Adj v u) (hvw : G.Adj v w)
    (hopp : OppositeWheelParity G C Y u w) :
    ∃ x ∈ Q, ∃ y ∈ Q, EdgeComplete G (Y ∪ {v}) x y := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  have hQlen : Q.length + 1 ≤ C.length := length_le_of_path_prefix hC hQpath hpre
  have hQpos : 0 < Q.length := path_length_pos hQpath
  have hQ2 : 2 ≤ Q.length := by
    by_contra hcon
    have h1 : Q.length = 1 := by omega
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h1
    have e1 : z = u := by have hh := hQfrom.2.1; rw [hz] at hh; simpa using hh
    have e2 : z = w := by have hh := hQfrom.2.2; rw [hz] at hh; simpa using hh
    exact hopp.ne (e1.symm.trans e2)
  have hget : ∀ (i : ℕ) (hi : i < Q.length), C[(k + i) % C.length]? = some (Q[i]'hi) :=
    fun i hi => prefix_pos hn hpre hi
  have hu0 : (Q[0]'hQpos) = u := getElem_zero_of_head? hQfrom.2.1 hQpos
  have hwl : (Q[Q.length - 1]'(by omega)) = w :=
    getElem_last_of_getLast? hQfrom.2.2 hQpos
  have hxk : C[k % C.length]? = some u := by
    have hh := hget 0 hQpos
    rw [hu0] at hh
    simpa using hh
  have hyk : C[(k + (Q.length - 1)) % C.length]? = some w := by
    have hh := hget (Q.length - 1) (by omega)
    rw [hwl] at hh
    exact hh
  obtain ⟨t, ht, hce⟩ := exists_cycEdge_union_of_opposite hC heven hcl (L := Q.length - 1) (k := k)
    (by omega) (by omega) hxk hyk hvu hvw hopp
  obtain ⟨x, y, hx1, hy1, hE⟩ := hce
  have htlt : t < Q.length := by omega
  have ht1lt : t + 1 < Q.length := by omega
  have hxq : x = (Q[t]'htlt) := by
    have hh := hget t htlt
    exact Option.some_injective _ (hx1.symm.trans hh)
  have hyq : y = (Q[t + 1]'ht1lt) := by
    have hh := hget (t + 1) ht1lt
    exact Option.some_injective _ (hy1.symm.trans hh)
  exact ⟨x, by rw [hxq]; exact List.getElem_mem _, y, by rw [hyq]; exact List.getElem_mem _, hE⟩

/-- Let `(C, Y)` be a wheel in a Berge graph, and suppose `ArcHasInteriorNeighbour G C Y v`. If `a,
b` are neighbours of `v` of opposite wheel parity, then every path of `C` between `a` and `b`
contains a `(Y ∪ {v})`-complete edge. -/
theorem exists_completeEdge_on_path [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y) {v : V}
    (hcl : ArcHasInteriorNeighbour G C Y v) {a b : V} (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : OppositeWheelParity G C Y a b) :
    ∀ P : List V, IsPathList G P →
      (∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k) →
      (IsPathFrom G P a b ∨ IsPathFrom G P b a) →
      ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y := by
  classical
  have hC : IsHoleList G C := hw.isHoleList
  have heven : Even (cycCount G Y C C.length) :=
    even_cycCount_of_wheel hBerge hw
  have hba : OppositeWheelParity G C Y b a := oppositeWheelParity_symm hab
  intro P hPpath harc hends
  obtain ⟨k, hk⟩ := harc
  rcases hk with hk | hk
  · rcases hends with h | h
    · exact core_edge hC heven hcl hPpath hk h hva hvb hab
    · exact core_edge hC heven hcl hPpath hk h hvb hva hba
  · have hRpath : IsPathList G P.reverse := isPathList_reverse hPpath
    have hmem : ∀ z : V, z ∈ P.reverse → z ∈ P := fun z hz => List.mem_reverse.mp hz
    rcases hends with h | h
    · obtain ⟨x, hx, y, hy, hE⟩ :=
        core_edge hC heven hcl hRpath hk (isPathFrom_reverse h) hvb hva hba
      exact ⟨x, hmem x hx, y, hmem y hy, hE⟩
    · obtain ⟨x, hx, y, hy, hE⟩ :=
        core_edge hC heven hcl hRpath hk (isPathFrom_reverse h) hva hvb hab
      exact ⟨x, hmem x hx, y, hmem y hy, hE⟩

end PaperLib.PerfectGraph
