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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesMiddle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.ThirdVertexOneSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The third vertex of a short path

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Suppose the path `T` is `z-y-v₁-w`, with `w` on the rim. Then no rim
neighbour of `v₁` outside `{z, x₀, x₁}` is `Y`-complete. By symmetry we may assume `x₀ ≠ c₃`, and
the one-sided argument applies to the arc from `c₃` to `x₀`.

## Main results

* `not_vertexComplete_of_adj_third_vertex`: the rim neighbours of `v₁` are not complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Build the rim arc between cyclic offsets `s` and `e` (`s < e ≤ C.length`) avoiding the four
given offsets and show it has even length and contains no `Y`-complete edge. -/
private theorem rim_arc_data [Finite V] {hG : InF8 G} {C : List V} {Y : Set V}
    (hw : IsWheel G C Y) {x₀ z x₁ c₁ c₂ c₃ : V} {k s e : ℕ}
    (hs : s < e) (hse : e - s + 1 < C.length)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (hzC : z ∈ C) (hzY : VertexComplete G z Y)
    (hsY : VertexComplete G
      (C[(k + s) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega))) Y)
    (heY : VertexComplete G
      (C[(k + e) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega))) Y)
    (hzNot : z ∉ (C.rotate (k + s)).take (e - s + 1))
    (hc2Not : c₂ ∉ (C.rotate (k + s)).take (e - s + 1)) :
    let A0 := (C.rotate (k + s)).take (e - s + 1)
    IsPathFrom G A0 (C[(k + s) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)))
      (C[(k + e) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega))) ∧
      A0.length = e - s + 1 ∧ (∀ v ∈ A0, v ∈ C) ∧ Even (pathLength A0) := by
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  set A0 : List V := (C.rotate (k + s)).take (e - s + 1)
  have hA0len : A0.length = e - s + 1 := by
    simp only [A0, List.length_take, List.length_rotate]; omega
  have hA0sub : ∀ v ∈ A0, v ∈ C := fun v hv => List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hA0from : IsPathFrom G A0 (C[(k + s) % C.length]'(Nat.mod_lt _ hn))
      (C[(k + e) % C.length]'(Nat.mod_lt _ hn)) :=
    isPathFrom_rotate_take (G := G) (C := C) hC (k := k + s) (L := e - s + 1)
      (p := (k + s) % C.length) (q := (k + e) % C.length) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
      (by omega) (by omega) rfl (by rw [show k + s + (e - s + 1) - 1 = k + e by omega])
  have hempty : ∀ p ∈ A0, ∀ q ∈ A0, ¬ EdgeComplete G Y p q := fun p hp q hq hE => by
    rcases hexh p q (hA0sub p hp) (hA0sub q hq) hE with h | h | h | h <;>
      rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hzNot (h2 ▸ hq)
    · exact hzNot (h1 ▸ hp)
    · exact hzNot (h1 ▸ hp)
    · exact hzNot (h2 ▸ hq)
    · exact hc2Not (h2 ▸ hq)
    · exact hc2Not (h1 ▸ hp)
    · exact hc2Not (h1 ▸ hp)
    · exact hc2Not (h2 ▸ hq)
  have hA0even : Even (pathLength A0) :=
    even_length_arc_without_complete_edge hBerge hC hw.notMem hw.anticonnected A0 (k + s)
      (List.take_prefix _ _) _ _ hA0from hsY heY z hzC hzY
      (fun he => hzNot (he ▸ mem_of_head?_eq_some hA0from.2.1))
      (fun he => hzNot (he ▸ mem_of_getLast?_eq_some hA0from.2.2)) hempty
  exact ⟨hA0from, hA0len, hA0sub, hA0even⟩

/-- Case `x₀ = c₃` of `not_vertexComplete_of_adj_third_vertex`, using the reversed arc from `x₁`
to `c₁`. -/
private theorem false_of_third_vertex_adj_eq_ends [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} {Y : Set V}
    (hopt : OptimalWheel G C Y) {x₀ z x₁ c₁ c₂ c₃ y v₁ u : V} {k d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ p q : V, p ∈ C → q ∈ C → EdgeComplete G Y p q →
      ({p, q} : Set V) = {x₀, z} ∨ ({p, q} : Set V) = {z, x₁} ∨
      ({p, q} : Set V) = {c₁, c₂} ∨ ({p, q} : Set V) = {c₂, c₃})
    (hzC : z ∈ C) (hc2C : c₂ ∈ C)
    (p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) = x₀)
    (p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) = z)
    (p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) = x₁)
    (pd : C[(k + d) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) = c₁)
    (pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) =
      c₂)
    (pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by have := hopt.1.six_le_holeLength; omega)) =
      c₃)
    (hzc2 : z ≠ c₂) (hzc1 : z ≠ c₁) (h1c2 : x₁ ≠ c₂)
    (h0c2 : x₀ ≠ c₂) (h0c1 : x₀ ≠ c₁) (hx0c3 : x₀ = c₃)
    (hyC : y ∉ C) (hvC : v₁ ∉ C) (hyY : y ∉ Y) (hvY : v₁ ∉ Y)
    (hyNC : ¬ VertexComplete G y Y) (hvNC : ¬ VertexComplete G v₁ Y)
    (hzy : G.Adj z y) (hyv : G.Adj y v₁) (hzv : ¬ G.Adj z v₁)
    (huC : u ∈ C) (huz : u ≠ z) (hu0 : u ≠ x₀) (hu1 : u ≠ x₁)
    (huY : VertexComplete G u Y) (huadj : G.Adj v₁ u)
    (hyanti : ∀ c ∈ C, c ≠ z → c ≠ x₀ → c ≠ x₁ → ¬ G.Adj y c) : False := by
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hmod : (k + 0) % C.length = (k + (d + 2)) % C.length :=
    hC.2.1.getElem_inj_iff.mp (p0.trans (hx0c3.trans pd2.symm))
  have h0 : 0 % C.length = (d + 2) % C.length := Nat.ModEq.add_left_cancel' k hmod
  have hde : d + 2 = C.length := by
    rw [Nat.zero_mod, mod_eq_ite_of_le (by omega)] at h0; split_ifs at h0; omega
  have hnotmem : ∀ m : ℕ, (∀ j, 2 ≤ j → j ≤ d → m % C.length ≠ j % C.length) →
      C[(k + m) % C.length]'(Nat.mod_lt _ hn) ∉ (C.rotate (k + 2)).take (d - 2 + 1) :=
    fun m hm => getElem_not_mem_arc (C := C) hC.2.1 hn k 2 d m (by omega) (by omega) hm
  have hzA : z ∉ (C.rotate (k + 2)).take (d - 2 + 1) := by
    rw [← p1]
    exact hnotmem 1 fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hx0A : x₀ ∉ (C.rotate (k + 2)).take (d - 2 + 1) := by
    rw [← p0]
    exact hnotmem 0 fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hc3A : c₃ ∉ (C.rotate (k + 2)).take (d - 2 + 1) := by
    rw [← pd2]
    exact hnotmem (d + 2) fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hc2A : c₂ ∉ (C.rotate (k + 2)).take (d - 2 + 1) := by
    rw [← pd1]
    exact hnotmem (d + 1) fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  obtain ⟨hA0from, hA0len, hA0sub, hA0even⟩ := rim_arc_data (hG := hG) hw (s := 2) (e := d)
    (by omega) (by omega) hexh hzC hzY (by rw [p2]; exact h1Y) (by rw [pd]; exact hc1Y)
    hzA hc2A
  rw [p2, pd] at hA0from
  have hx1c1 : x₁ ≠ c₁ := by
    rw [← p2, ← pd]
    exact cyclic_getElem_ne hC.2.1 hn k 2 d
      (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  refine false_of_complete_neighbour_one_side hG hbsp C Y hopt x₁ z x₀ c₃ c₂ c₁ y v₁ u
    ((C.rotate (k + 2)).take (d - 2 + 1)).reverse (isPathFrom_reverse hA0from)
    (fun v hv => hA0sub v (List.mem_reverse.mp hv)) (by rwa [pathLength_reverse])
    (by rw [pathLength_reverse, pathLength.eq_1, hA0len]; omega)
    (fun h => hzA (List.mem_reverse.mp h)) (fun h => hx0A (List.mem_reverse.mp h))
    (fun h => hc3A (List.mem_reverse.mp h)) (fun h => hc2A (List.mem_reverse.mp h))
    hzC hc2C (isRimNeighbours_symm hnb) hnbc (fun h => hnb.1 (hx0c3.trans h.symm)) hx1c1
    h1c2 hzc1 hzc2 h0c1 h0c2 h1Y hzY hc2Y hc1Y ?_ hyC hvC hyY hvY hyNC hvNC hzy hyv hzv
    huC huz hu1 hu0 huY huadj (fun c hcC hcz hc1' hc0' => hyanti c hcC hcz hc0' hc1')
  intro p q hpC hqC hE
  rcases hexh p q hpC hqC hE with h | h | h | h
  · exact Or.inr (Or.inl (h.trans (Set.pair_comm x₀ z)))
  · exact Or.inl (h.trans (Set.pair_comm z x₁))
  · exact Or.inr (Or.inr (Or.inr (h.trans (Set.pair_comm c₁ c₂))))
  · exact Or.inr (Or.inr (Or.inl (h.trans (Set.pair_comm c₂ c₃))))

/-- Contradiction in the case `x₀ ≠ c₃`, using the rim arc from `c₃` to `x₀`. -/
private theorem false_of_third_vertex_adj_ne_ends [Finite V] {G : SimpleGraph V}
    (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    {C : List V} {Y : Set V} (hopt : OptimalWheel G C Y)
    {x₀ z x₁ c₁ c₂ c₃ y v₁ u : V} {k d : ℕ}
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ a b : V, a ∈ C → b ∈ C → EdgeComplete G Y a b →
      ({a, b} : Set V) = {x₀, z} ∨ ({a, b} : Set V) = {z, x₁} ∨
      ({a, b} : Set V) = {c₁, c₂} ∨ ({a, b} : Set V) = {c₂, c₃})
    (hzC : z ∈ C) (hc2C : c₂ ∈ C)
    (hn : 0 < C.length)
    (p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ hn) = x₀)
    (p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z)
    (p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁)
    (pd : C[(k + d) % C.length]'(Nat.mod_lt _ hn) = c₁)
    (pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) = c₂)
    (pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ hn) = c₃)
    (hzc2 : z ≠ c₂) (hzc3 : z ≠ c₃) (h1c2 : x₁ ≠ c₂)
    (h0c2 : x₀ ≠ c₂) (h0c1 : x₀ ≠ c₁) (h1c3 : x₁ ≠ c₃) (hx0c3 : x₀ ≠ c₃)
    (hyC : y ∉ C) (hvC : v₁ ∉ C) (hyY : y ∉ Y) (hvY : v₁ ∉ Y)
    (hyNc : ¬ VertexComplete G y Y) (hvNc : ¬ VertexComplete G v₁ Y)
    (hzy : G.Adj z y) (hyv : G.Adj y v₁) (hzv : ¬ G.Adj z v₁)
    (huC : u ∈ C) (huz : u ≠ z) (hu0 : u ≠ x₀) (hu1 : u ≠ x₁)
    (huY : VertexComplete G u Y) (huadj : G.Adj v₁ u)
    (hyanti : ∀ c ∈ C, c ≠ z → c ≠ x₀ → c ≠ x₁ → ¬ G.Adj y c) : False := by
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hlt : d + 2 < C.length := by
    rcases Nat.lt_or_ge (d + 2) C.length with h | h
    · exact h
    · exfalso; refine hx0c3 ?_; rw [← p0, ← pd2]
      have hdlen : d + 2 = C.length := by omega
      exact hC.2.1.getElem_inj_iff.mpr (by rw [hdlen]; simp)
  have hnotmem : ∀ m : ℕ, (∀ j, d + 2 ≤ j → j ≤ C.length → m % C.length ≠ j % C.length) →
      C[(k + m) % C.length]'(Nat.mod_lt _ hn) ∉
        (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) :=
    fun m hm => getElem_not_mem_arc (C := C) hC.2.1 hn k (d + 2) C.length m (by omega) (by omega)
      hm
  have hzA : z ∉ (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) := by
    rw [← p1]
    exact hnotmem 1 fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hx1A : x₁ ∉ (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) := by
    rw [← p2]
    exact hnotmem 2 fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hc1A : c₁ ∉ (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) := by
    rw [← pd]
    exact hnotmem d fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have hc2A : c₂ ∉ (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) := by
    rw [← pd1]
    exact hnotmem (d + 1) fun j _ _ => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
  have pLen : C[(k + C.length) % C.length]'(Nat.mod_lt _ hn) = x₀ := by
    rw [← p0]; exact hC.2.1.getElem_inj_iff.mpr (by simp)
  obtain ⟨hA0from, hA0len, hA0sub, hA0even⟩ :=
    rim_arc_data (hG := hG) hw (s := d + 2) (e := C.length)
      hlt (by omega) hexh hzC hzY (by rw [pd2]; exact hc3Y) (by rw [pLen]; exact h0Y)
      hzA hc2A
  rw [pd2, pLen] at hA0from
  exact false_of_complete_neighbour_one_side hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ y v₁ u
    ((C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1)) hA0from hA0sub hA0even
    (by rw [pathLength.eq_1, hA0len]; omega) hzA hx1A hc1A hc2A hzC hc2C hnb
    (isRimNeighbours_symm hnbc) h0c1 hx0c3 h0c2 hzc3 hzc2 h1c3 h1c2
    h0Y hzY hc2Y hc3Y hexh hyC hvC hyY hvY hyNc hvNc hzy hyv hzv huC huz hu0 hu1 huY huadj hyanti

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-v₁-w` be a path from `z` to a rim vertex `w ∉
{z, x₀, x₁}`, avoiding `x₀` and `x₁`, with `y` and `v₁` not in `Y` and not `Y`-complete. Suppose `y`
has no rim neighbour outside `{z, x₀, x₁}`. Then no rim neighbour of `v₁` outside `{z, x₀, x₁}` is
`Y`-complete. -/
theorem not_vertexComplete_of_adj_third_vertex [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T : List V) (y v₁ w : V) (hTeq : T = [z, y, v₁, w])
    (hpath : IsPathFrom G T z w)
    (hwA : w ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (h3 : VertexAnticomplete G y ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (u : V) (hu : u ∈ ({q : V | q ∈ C} \ ({z, x₀, x₁} : Set V)))
    (huadj : G.Adj v₁ u) :
    ¬ VertexComplete G u Y := by
  classical
  intro huY
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  obtain ⟨-, hzC, -, -⟩ := hole_triple hC ⟨k, hpre1⟩
  obtain ⟨-, hc2C, -, -⟩ := hole_triple hC ⟨k + d, hpre2⟩
  have hnb' := hnb
  obtain ⟨-, -, -, -, -, hnbOnly⟩ := hnb'
  subst hTeq
  have hnd : ([z, y, v₁, w] : List V).Nodup := hpath.1.nodup
  have hyint : y ∈ interior ([z, y, v₁, w] : List V) := by simp [interior]
  have hvint : v₁ ∈ interior ([z, y, v₁, w] : List V) := by simp [interior]
  have hzy : G.Adj z y := by simpa using path_adj_succ hpath.1 (i := 0) (by simp)
  have hyv : G.Adj y v₁ := by simpa using path_adj_succ hpath.1 (i := 1) (by simp)
  have hzv : ¬ G.Adj z v₁ := by
    simpa using hpath.1.adj_iff (i := 0) (j := 2) (by simp) (by simp)
  have hyv0 : y ≠ x₀ ∧ y ≠ x₁ := havoid y (by simp)
  have hv10 : v₁ ≠ x₀ ∧ v₁ ≠ x₁ := havoid v₁ (by simp)
  have hyC : y ∉ C := fun h => (hnbOnly y h hzy).elim hyv0.1 hyv0.2
  have hvz : v₁ ≠ z := by intro h; subst h; simp at hnd
  have hvC : v₁ ∉ C := fun h => h3 v₁ ⟨h, by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hvz, hv10.1, hv10.2⟩⟩ hyv
  have huz : u ≠ z := fun h => hu.2 (by simp [h])
  have hu0 : u ≠ x₀ := fun h => hu.2 (by simp [h])
  have hu1 : u ≠ x₁ := fun h => hu.2 (by simp [h])
  have hyanti : ∀ c ∈ C, c ≠ z → c ≠ x₀ → c ≠ x₁ → ¬ G.Adj y c := fun c hcC hcz hc0 hc1 =>
    h3 c ⟨hcC, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hcz, hc0, hc1⟩⟩
  have p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ hn) = x₀ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 0) (j := k + 0) (by simp) rfl).symm
  have p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z :=
    (getElem_of_prefix_rotate hn hpre1 (i := 1) (j := k + 1) (by simp) rfl).symm
  have p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 2) (j := k + 2) (by simp) rfl).symm
  have pd : C[(k + d) % C.length]'(Nat.mod_lt _ hn) = c₁ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 0) (j := k + d) (by simp) (by omega)).symm
  have pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) = c₂ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 1) (j := k + (d + 1)) (by simp) (by omega)).symm
  have pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ hn) = c₃ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 2) (j := k + (d + 2)) (by simp) (by omega)).symm
  have hne : ∀ i j : ℕ, i ≤ C.length → j ≤ C.length →
      (if i = C.length then 0 else i) ≠ (if j = C.length then 0 else j) →
      C[(k + i) % C.length]'(Nat.mod_lt _ hn) ≠ C[(k + j) % C.length]'(Nat.mod_lt _ hn) :=
    fun i j hi hj hij => cyclic_getElem_ne hC.2.1 hn k i j
      (by rw [mod_eq_ite_of_le hi, mod_eq_ite_of_le hj]; exact hij)
  have hzc2 : z ≠ c₂ := by
    rw [← p1, ← pd1]; exact hne 1 (d + 1) (by omega) (by omega) (by split_ifs <;> omega)
  have hzc1 : z ≠ c₁ := by
    rw [← p1, ← pd]; exact hne 1 d (by omega) (by omega) (by split_ifs <;> omega)
  have hzc3 : z ≠ c₃ := by
    rw [← p1, ← pd2]; exact hne 1 (d + 2) (by omega) (by omega) (by split_ifs <;> omega)
  have h1c2 : x₁ ≠ c₂ := by
    rw [← p2, ← pd1]; exact hne 2 (d + 1) (by omega) (by omega) (by split_ifs <;> omega)
  have h0c2 : x₀ ≠ c₂ := by
    rw [← p0, ← pd1]; exact hne 0 (d + 1) (by omega) (by omega) (by split_ifs <;> omega)
  have h0c1 : x₀ ≠ c₁ := by
    rw [← p0, ← pd]; exact hne 0 d (by omega) (by omega) (by split_ifs <;> omega)
  have h1c3 : x₁ ≠ c₃ := by
    rw [← p2, ← pd2]; exact hne 2 (d + 2) (by omega) (by omega) (by split_ifs <;> omega)
  by_cases hx0c3 : x₀ = c₃
  · exact false_of_third_vertex_adj_eq_ends hG hbsp hopt hd2 hdn hzY h1Y hc1Y hc2Y hnb hnbc
      hexh hzC hc2C p0 p1 p2 pd pd1 pd2 hzc2 hzc1 h1c2 h0c2 h0c1 hx0c3 hyC hvC
      (hint y hyint).1 (hint v₁ hvint).1 (hint y hyint).2 (hint v₁ hvint).2 hzy hyv hzv
      hu.1 huz hu0 hu1 huY huadj hyanti
  · exact false_of_third_vertex_adj_ne_ends hG hbsp hopt hd2 hdn h0Y hzY hc2Y hc3Y hnb hnbc
      hexh hzC hc2C hn p0 p1 p2 pd pd1 pd2 hzc2 hzc3 h1c2 h0c2 h0c1 h1c3 hx0c3 hyC hvC
      (hint y hyint).1 (hint v₁ hvint).1 (hint y hyint).2 (hint v₁ hvint).2 hzy hyv hzv
      hu.1 huz hu0 hu1 huY huadj hyanti

end PaperLib.PerfectGraph
