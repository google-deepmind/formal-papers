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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.MiddleNeighbourHoles
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# The second vertex misses the middle of the other triple

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `y` be a vertex off the wheel, adjacent to `z`, not `Y`-complete, with
no rim neighbour other than `z`, `x₀`, `x₁` and `c₂`. Then `y` is not adjacent to `c₂`. The argument
is done for one arc of `C \ z` and then applied in both directions. The file also proves small facts
about cyclic positions.

## Main results

* `even_length_arc_without_complete_edge`: arcs without complete edges are even
* `not_adj_second_vertex_middle`: `y` misses `c₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- For `m ≤ n`, the residue of `m` modulo `n` is `0` when `m = n` and `m` otherwise. -/
theorem mod_eq_ite_of_le {n m : ℕ} (h : m ≤ n) : m % n = if m = n then 0 else m := by
  by_cases he : m = n
  · simp [he]
  · rw [ite_eq_right he, Nat.mod_eq_of_lt (by omega)]

/-- The vertices of the cyclic arc of `C` that starts at position `m` and has `L` vertices. -/
theorem mem_rotate_take {C : List V} (hn : 0 < C.length) {m L : ℕ} (hL : L ≤ C.length)
    {v : V} :
    v ∈ (C.rotate m).take L ↔
      ∃ t, t < L ∧ v = C[(m + t) % C.length]'(Nat.mod_lt _ hn) := by
  have hlen : ((C.rotate m).take L).length = L := by
    simp only [List.length_take, List.length_rotate]; omega
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, htv⟩
    refine ⟨t, by omega, ?_⟩
    rw [← htv]
    have h1 : ((C.rotate m).take L)[t]'ht =
        (C.rotate m)[t]'(by simp only [List.length_rotate]; omega) := by
      simp only [List.getElem_take]
    rw [h1, getElem_rotate_eq hn]
    congr 1
    rw [Nat.add_comm]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, by omega, ?_⟩
    have h1 : ((C.rotate m).take L)[t]'(by omega) =
        (C.rotate m)[t]'(by simp only [List.length_rotate]; omega) := by
      simp only [List.getElem_take]
    rw [h1, getElem_rotate_eq hn]
    congr 1
    rw [Nat.add_comm]

/-- Two cyclic positions of a hole carry different vertices when their residues differ. -/
theorem cyclic_getElem_ne {C : List V} (hnd : C.Nodup) (hn : 0 < C.length) (k i j : ℕ)
    (h : i % C.length ≠ j % C.length) :
    C[(k + i) % C.length]'(Nat.mod_lt _ hn) ≠ C[(k + j) % C.length]'(Nat.mod_lt _ hn) := by
  intro he
  apply h
  have hmod : (k + i) % C.length = (k + j) % C.length := hnd.getElem_inj_iff.mp he
  exact Nat.ModEq.add_left_cancel' k hmod

/-- A vertex of a prefix of a rotation of `C` can be read off `C` itself. -/
theorem getElem_of_prefix_rotate {C L : List V} (hn : 0 < C.length) {m i j : ℕ}
    (hpre : L <+: C.rotate m) (hi : i < L.length) (hj : j = m + i) :
    L[i]'hi = C[j % C.length]'(Nat.mod_lt _ hn) := by
  have hle := hpre.length_le
  have hiR : i < (C.rotate m).length := by
    simp only [List.length_rotate] at hle ⊢; omega
  rw [hpre.getElem hi]
  simp only [List.getElem_rotate]
  congr 1
  subst hj
  congr 1
  omega

/-- A cyclic position outside the index range of an arc does not carry a vertex of that arc. -/
theorem getElem_not_mem_arc [Finite V] {C : List V} (hnd : C.Nodup) (hn : 0 < C.length) (k lo hi
    m : ℕ)
    (hlohi : lo ≤ hi) (hle : hi - lo + 1 ≤ C.length)
    (hne : ∀ j, lo ≤ j → j ≤ hi → m % C.length ≠ j % C.length) :
    C[(k + m) % C.length]'(Nat.mod_lt _ hn) ∉ (C.rotate (k + lo)).take (hi - lo + 1) := by
  classical
  have := Fintype.ofFinite V
  intro hmem
  obtain ⟨t, ht, htv⟩ := (mem_rotate_take hn hle).mp hmem
  have heq : k + lo + t = k + (lo + t) := by omega
  rw [heq] at htv
  exact cyclic_getElem_ne hnd hn k m (lo + t) (hne (lo + t) (by omega) (by omega)) htv

/-- Let `G` be Berge, `Y` anticonnected and `C` a hole off `Y`. Let `A` be an arc of `C` with
`Y`-complete ends and no `Y`-complete edge. If some `Y`-complete rim vertex lies outside `A`, then
`A` has even length. -/
theorem even_length_arc_without_complete_edge [Finite V] {C : List V} {Y : Set V}
    (hBerge : IsBerge G) (hC : IsHoleList G C)
    (hCY : ∀ v ∈ C, v ∉ Y) (hYanti : AnticonnectedSet G Y)
    (A : List V) (m : ℕ) (hpre : A <+: C.rotate m)
    (u v : V) (hA : IsPathFrom G A u v)
    (huC : VertexComplete G u Y) (hvC : VertexComplete G v Y)
    (w : V) (hwC : w ∈ C) (hwY : VertexComplete G w Y) (hwu : w ≠ u) (hwv : w ≠ v)
    (hempty : ∀ p ∈ A, ∀ q ∈ A, ¬ EdgeComplete G Y p q) :
    Even (pathLength A) := by
  classical
  have := Fintype.ofFinite V
  have h23 := (completeEdge_parity G hBerge Y hYanti C
    hCY).1 A u v (Or.inr ⟨hC, ⟨m, hpre⟩⟩) hA huC hvC
  rcases h23 with h | h
  · have hz : {e : Sym2 V | ∃ p ∈ A, ∃ q ∈ A, e = s(p, q) ∧ EdgeComplete G Y p q} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro e ⟨p, hp, q, hq, -, hE⟩
      exact hempty p hp q hq hE
    rw [hz, Set.ncard_empty] at h
    exact Nat.even_iff.mpr h.symm
  · exact absurd (h w hwC hwY) (by rintro (he | he) <;> [exact hwu he; exact hwv he])

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Here `a-z-b` and `f-c₂-e` are consecutive on the rim, and
`Q` is the arc of `C \ z` from `f` to `a`. Let `y` be a vertex off the wheel, adjacent to `z` and
`c₂`, not `Y`-complete, with no rim neighbour other than `z`, `a`, `b` and `c₂`. Then we get a
contradiction. -/
private theorem false_of_middle_adj_one_side [Finite V] (hG : InF8 G) (C : List V) (Y : Set V)
    (hCY : ∀ v ∈ C, v ∉ Y) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (a z b e c₂ f y : V) (Q : List V)
    (hQ : IsPathFrom G Q f a) (hQsub : ∀ v ∈ Q, v ∈ C)
    (hQeven : Even (pathLength Q)) (hQpos : 0 < pathLength Q)
    (hzQ : z ∉ Q) (hbQ : b ∉ Q) (heQ : e ∉ Q) (hc2Q : c₂ ∉ Q)
    (hnb : IsRimNeighbours G C z a b) (hnbc : IsRimNeighbours G C c₂ f e)
    (hae : a ≠ e) (haf : a ≠ f) (hc2b : c₂ ≠ b) (hzc2 : z ≠ c₂)
    (hzmem : z ∈ C) (hc2mem : c₂ ∈ C)
    (haC : VertexComplete G a Y) (hzC : VertexComplete G z Y)
    (hc2C : VertexComplete G c₂ Y) (hfC : VertexComplete G f Y)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {a, z} ∨ ({u, v} : Set V) = {z, b} ∨
      ({u, v} : Set V) = {e, c₂} ∨ ({u, v} : Set V) = {c₂, f})
    (hnone : ∀ c : V, c ∈ C → c ≠ z → c ≠ a → c ≠ b → c ≠ c₂ → ¬ G.Adj y c)
    (hyz : G.Adj y z) (hyC : y ∉ C) (hyY : y ∉ Y) (hyNC : ¬ VertexComplete G y Y)
    (hyc2 : G.Adj y c₂) :
    False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨hab, -, -, hza, -, hzonly⟩ := hnb
  obtain ⟨-, -, -, hc2f, -, hc2only⟩ := hnbc
  have haQ : a ∈ Q := mem_of_getLast?_eq_some hQ.2.2
  have hfQ : f ∈ Q := mem_of_head?_eq_some hQ.2.1
  have hQ2 : 2 ≤ pathLength Q := by
    obtain ⟨r, hr⟩ := hQeven
    omega
  have hQY : ∀ v ∈ Q, v ∉ Y := fun v hv => hCY v (hQsub v hv)
  have hyQ : y ∉ Q := fun h => hyC (hQsub y h)
  have hac2 : a ≠ c₂ := fun h => hc2Q (h ▸ haQ)
  have haz : a ≠ z := fun h => hzQ (h ▸ haQ)
  have hzadj : ∀ v ∈ Q, (G.Adj z v ↔ v = a) := by
    intro v hv
    constructor
    · intro h
      rcases hzonly v (hQsub v hv) h with h' | h'
      · exact h'
      · exact absurd (h' ▸ hv) hbQ
    · rintro rfl
      exact hza
  have hc2adj : ∀ v ∈ Q, (G.Adj c₂ v ↔ v = f) := by
    intro v hv
    constructor
    · intro h
      rcases hc2only v (hQsub v hv) h with h' | h'
      · exact h'
      · exact absurd (h' ▸ hv) heQ
    · rintro rfl
      exact hc2f
  have hnbrNC : ∀ v ∈ Q, G.Adj a v → ¬ VertexComplete G v Y := by
    intro v hv hadj hvC
    have hE : EdgeComplete G Y a v := ⟨hadj, haC, hvC⟩
    have hcases := hexh a v (hQsub a haQ) (hQsub v hv) hE
    rcases hcases with h | h | h | h <;>
      rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hzQ (h2 ▸ hv)
    · exact haz h1
    · exact haz h1
    · exact hab h1
    · exact hae h1
    · exact hac2 h1
    · exact hac2 h1
    · exact haf h1
  have hnay : ¬ G.Adj a y := by
    have := not_adj_far_end_of_even_arc hBerge Q f a y c₂ hQ hQeven hQ2
      hyQ hc2Q hyc2 ?_ hc2adj
    · exact fun h => this h.symm
    · intro v hv hva hadj
      exact hnone v (hQsub v hv) (fun he => hzQ (he ▸ hv)) hva
        (fun he => hbQ (he ▸ hv)) (fun he => hc2Q (he ▸ hv)) hadj
  have hyadj : ∀ v ∈ Q, ¬ G.Adj y v := by
    intro v hv hadj
    by_cases hva : v = a
    · exact hnay (hva ▸ hadj.symm)
    · exact hnone v (hQsub v hv) (fun he => hzQ (he ▸ hv)) hva
        (fun he => hbQ (he ▸ hv)) (fun he => hc2Q (he ▸ hv)) hadj
  have hnac2 : ¬ G.Adj a c₂ := by
    intro h
    rcases hc2only a (hQsub a haQ) h.symm with h' | h'
    · exact haf h'
    · exact hae h'
  have hnzc2 : ¬ G.Adj z c₂ := by
    intro h
    rcases hzonly c₂ hc2mem h with h' | h'
    · exact hac2 h'.symm
    · exact hc2b h'
  exact false_of_odd_wheel_through_middle hG Y hYne hYanti Q f a z y c₂ hQ hQ2 hQY
    hzQ hyQ hc2Q hyY (hCY z hzmem) (hCY c₂ hc2mem)
    hza.symm hyz.symm hyc2 hnay hnac2 hnzc2 hzc2
    hzadj hc2adj hyadj haC hzC hc2C hfC hyNC hnbrNC

/-- The rim arc `A0 = (C.rotate (k + 2)).take (d - 2 + 1)` avoids `z`, `x₀`, `c₃`, `c₂` and
contains no `Y`-complete edge. -/
private theorem shared_end_arc_avoids_and_no_edge [Finite V] {C : List V} {Y : Set V}
    {x₀ z c₂ c₃ : V} {k d : ℕ} (hnd : C.Nodup) (hn6 : 6 ≤ C.length) (hde : d + 2 = C.length)
    (p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ (by omega)) = x₀)
    (p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = z)
    (pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by omega)) = c₂)
    (pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by omega)) = c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨
      ({u, v} : Set V) = {z, C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega))} ∨
      ({u, v} : Set V) = {C[(k + d) % C.length]'(Nat.mod_lt _ (by omega)), c₂} ∨
      ({u, v} : Set V) = {c₂, c₃}) :
    let A0 := (C.rotate (k + 2)).take (d - 2 + 1)
    z ∉ A0 ∧ x₀ ∉ A0 ∧ c₃ ∉ A0 ∧ c₂ ∉ A0 ∧ ∀ p ∈ A0, ∀ q ∈ A0, ¬ EdgeComplete G Y p q := by
  intro A0
  have hn : 0 < C.length := by omega
  have hA0sub : ∀ v ∈ A0, v ∈ C := fun v hv => List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hnotmem : ∀ m : ℕ, (∀ j, 2 ≤ j → j ≤ d → m % C.length ≠ j % C.length) →
      C[(k + m) % C.length]'(Nat.mod_lt _ hn) ∉ A0 := fun m hm =>
    getElem_not_mem_arc (C := C) hnd hn k 2 d m (by omega) (by omega) hm
  have hzA : z ∉ A0 := p1 ▸ hnotmem 1 (fun j _ _ => by
    rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hx0A : x₀ ∉ A0 := p0 ▸ hnotmem 0 (fun j _ _ => by
    rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hc3A : c₃ ∉ A0 := pd2 ▸ hnotmem (d + 2) (fun j _ _ => by
    rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hc2A : c₂ ∉ A0 := pd1 ▸ hnotmem (d + 1) (fun j _ _ => by
    rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  refine ⟨hzA, hx0A, hc3A, hc2A, fun p hp q hq hE => ?_⟩
  rcases hexh p q (hA0sub p hp) (hA0sub q hq) hE with h | h | h | h <;>
    rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hzA (h2 ▸ hq)
  · exact hzA (h1 ▸ hp)
  · exact hzA (h1 ▸ hp)
  · exact hzA (h2 ▸ hq)
  · exact hc2A (h2 ▸ hq)
  · exact hc2A (h1 ▸ hp)
  · exact hc2A (h1 ▸ hp)
  · exact hc2A (h2 ▸ hq)

/-- Case `x₀ = c₃` of `not_adj_second_vertex_middle`: apply `false_of_middle_adj_one_side` on the
arc from `c₁` to `x₁`. -/
private theorem false_of_middle_adj_shared_end [Finite V] (hG : InF8 G) (C : List V) (Y : Set V)
    (hw : IsWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ y : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hzC : z ∈ C) (hc2C : c₂ ∈ C) (hzc2 : z ≠ c₂)
    (p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = x₀)
    (p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = z)
    (p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = x₁)
    (pd : C[(k + d) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₁)
    (pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₂)
    (pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₃)
    (hzY : VertexComplete G z Y) (h1Y : VertexComplete G x₁ Y)
    (hc1Y : VertexComplete G c₁ Y) (hc2Y : VertexComplete G c₂ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (hyz : G.Adj y z) (hyC : y ∉ C) (hyY : y ∉ Y) (hyNC : ¬ VertexComplete G y Y)
    (hnone : ∀ c : V, c ∈ C → c ≠ z → c ≠ x₀ → c ≠ x₁ → c ≠ c₂ → ¬ G.Adj y c)
    (hyc2 : G.Adj y c₂) (hx0c3 : x₀ = c₃) : False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hC := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hmod : (k + 0) % C.length = (k + (d + 2)) % C.length :=
    hC.2.1.getElem_inj_iff.mp (p0.trans (hx0c3.trans pd2.symm))
  have h0 : 0 % C.length = (d + 2) % C.length := Nat.ModEq.add_left_cancel' k hmod
  have hde : d + 2 = C.length := by
    rw [Nat.zero_mod, mod_eq_ite_of_le (by omega)] at h0; split_ifs at h0; omega
  set A0 : List V := (C.rotate (k + 2)).take (d - 2 + 1) with hA0def
  have hA0len : A0.length = d - 2 + 1 := by
    simp only [hA0def, List.length_take, List.length_rotate]; omega
  have hA0sub : ∀ v ∈ A0, v ∈ C := fun v hv => List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hA0from : IsPathFrom G A0 x₁ c₁ := by
    have h := isPathFrom_rotate_take (G := G) (C := C) hC (k := k + 2) (L := d - 2 + 1)
      (p := (k + 2) % C.length) (q := (k + d) % C.length) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
      (by omega) (by omega) rfl (by rw [show k + 2 + (d - 2 + 1) - 1 = k + d by omega])
    rw [p2, pd] at h; exact h
  obtain ⟨hzA, hx0A, hc3A, hc2A, hempty⟩ :=
    shared_end_arc_avoids_and_no_edge hC.2.1 hn6 hde p0 p1 pd1 pd2 (p2 ▸ pd ▸ hexh)
  have hA0even : Even (pathLength A0) :=
    even_length_arc_without_complete_edge hBerge hC hw.notMem hw.anticonnected A0 (k + 2)
      (List.take_prefix _ _) x₁ c₁ hA0from h1Y hc1Y z hzC hzY
      (fun he => hzA (he ▸ mem_of_head?_eq_some hA0from.2.1))
      (fun he => hzA (he ▸ mem_of_getLast?_eq_some hA0from.2.2)) hempty
  refine false_of_middle_adj_one_side hG C Y hw.notMem hw.nonempty hw.anticonnected
    x₁ z x₀ c₃ c₂ c₁ y A0.reverse (isPathFrom_reverse hA0from)
    (fun v hv => hA0sub v (List.mem_reverse.mp hv)) ?_ ?_
    (fun h => hzA (List.mem_reverse.mp h)) (fun h => hx0A (List.mem_reverse.mp h))
    (fun h => hc3A (List.mem_reverse.mp h)) (fun h => hc2A (List.mem_reverse.mp h))
    (isRimNeighbours_symm hnb) hnbc ?_ ?_ ?_ hzc2 hzC hc2C h1Y hzY hc2Y hc1Y ?_ ?_
    hyz hyC hyY hyNC hyc2
  · rwa [pathLength_reverse]
  · rw [pathLength_reverse, pathLength.eq_1, hA0len]; omega
  · exact fun he => hc3A (he ▸ mem_of_head?_eq_some hA0from.2.1)
  · rw [← p2, ← pd]
    exact cyclic_getElem_ne hC.2.1 hn k 2 d
      (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  · rw [← pd1, ← p0]
    exact cyclic_getElem_ne hC.2.1 hn k (d + 1) 0
      (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  · intro u v huC hvC hE
    rcases hexh u v huC hvC hE with h | h | h | h
    · exact Or.inr (Or.inl (h.trans (Set.pair_comm x₀ z)))
    · exact Or.inl (h.trans (Set.pair_comm z x₁))
    · exact Or.inr (Or.inr (Or.inr (h.trans (Set.pair_comm c₁ c₂))))
    · exact Or.inr (Or.inr (Or.inl (h.trans (Set.pair_comm c₂ c₃))))
  · intro c hcC hcz hc1' hc0' hcc2
    exact hnone c hcC hcz hc0' hc1' hcc2

/-- Case `x₀ ≠ c₃` of `not_adj_second_vertex_middle`: apply `false_of_middle_adj_one_side` on the
arc from `c₃` to `x₀`. -/
private theorem false_of_middle_adj_disjoint_end [Finite V] (hG : InF8 G) (C : List V) (Y : Set V)
    (hw : IsWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ y : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hzC : z ∈ C) (hc2C : c₂ ∈ C) (hzc2 : z ≠ c₂)
    (p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = x₀)
    (p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = z)
    (p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = x₁)
    (pd : C[(k + d) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₁)
    (pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₂)
    (pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by have := hw.six_le_holeLength; omega)) = c₃)
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (hyz : G.Adj y z) (hyC : y ∉ C) (hyY : y ∉ Y) (hyNC : ¬ VertexComplete G y Y)
    (hnone : ∀ c : V, c ∈ C → c ≠ z → c ≠ x₀ → c ≠ x₁ → c ≠ c₂ → ¬ G.Adj y c)
    (hyc2 : G.Adj y c₂) (hx0c3 : x₀ ≠ c₃) : False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hC := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hlt : d + 2 < C.length := by
    rcases Nat.lt_or_ge (d + 2) C.length with h | h
    · exact h
    · exfalso
      have hde : d + 2 = C.length := by omega
      refine hx0c3 ?_
      rw [← p0, ← pd2]
      exact hC.2.1.getElem_inj_iff.mpr (by rw [hde]; simp)
  set A0 : List V := (C.rotate (k + (d + 2))).take (C.length - (d + 2) + 1) with hA0def
  have hA0len : A0.length = C.length - (d + 2) + 1 := by
    simp only [hA0def, List.length_take, List.length_rotate]; omega
  have hA0sub : ∀ v ∈ A0, v ∈ C := fun v hv => List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hA0from : IsPathFrom G A0 c₃ x₀ := by
    have h := isPathFrom_rotate_take (G := G) (C := C) hC
      (k := k + (d + 2)) (L := C.length - (d + 2) + 1)
      (p := (k + (d + 2)) % C.length) (q := (k + 0) % C.length)
      (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega) rfl
      (by rw [show k + (d + 2) + (C.length - (d + 2) + 1) - 1 = k + C.length by omega]; simp)
    rw [pd2, p0] at h
    exact h
  have hnotmem : ∀ m : ℕ,
      (∀ j, d + 2 ≤ j → j ≤ C.length → m % C.length ≠ j % C.length) →
      C[(k + m) % C.length]'(Nat.mod_lt _ hn) ∉ A0 := fun m hm =>
    getElem_not_mem_arc (C := C) hC.2.1 hn k (d + 2) C.length m (by omega) (by omega) hm
  have hzA : z ∉ A0 := by
    rw [← p1]
    exact hnotmem 1 (fun j hj1 hj2 => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hx1A : x₁ ∉ A0 := by
    rw [← p2]
    exact hnotmem 2 (fun j hj1 hj2 => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hc1A : c₁ ∉ A0 := by
    rw [← pd]
    exact hnotmem d (fun j hj1 hj2 => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hc2A : c₂ ∉ A0 := by
    rw [← pd1]
    exact hnotmem (d + 1) (fun j hj1 hj2 => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  have hempty : ∀ p ∈ A0, ∀ q ∈ A0, ¬ EdgeComplete G Y p q := by
    intro p hp q hq hE
    rcases hexh p q (hA0sub p hp) (hA0sub q hq) hE with h | h | h | h <;>
      rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hzA (h2 ▸ hq)
    · exact hzA (h1 ▸ hp)
    · exact hzA (h1 ▸ hp)
    · exact hzA (h2 ▸ hq)
    · exact hc2A (h2 ▸ hq)
    · exact hc2A (h1 ▸ hp)
    · exact hc2A (h1 ▸ hp)
    · exact hc2A (h2 ▸ hq)
  have hA0even : Even (pathLength A0) :=
    even_length_arc_without_complete_edge hBerge hC hw.notMem hw.anticonnected A0 (k + (d + 2))
      (List.take_prefix _ _) c₃ x₀ hA0from hc3Y h0Y z hzC hzY
      (fun he => hzA (he ▸ mem_of_head?_eq_some hA0from.2.1))
      (fun he => hzA (he ▸ mem_of_getLast?_eq_some hA0from.2.2)) hempty
  refine false_of_middle_adj_one_side hG C Y hw.notMem hw.nonempty hw.anticonnected
    x₀ z x₁ c₁ c₂ c₃ y A0 hA0from hA0sub hA0even ?_ hzA hx1A hc1A hc2A
    hnb (isRimNeighbours_symm hnbc) ?_ hx0c3 ?_ hzc2
    hzC hc2C h0Y hzY hc2Y hc3Y hexh hnone hyz hyC hyY hyNC hyc2
  · rw [pathLength.eq_1, hA0len]; omega
  · exact fun he => hc1A (he ▸ mem_of_getLast?_eq_some hA0from.2.2)
  · rw [← pd1, ← p2]
    exact cyclic_getElem_ne hC.2.1 hn k (d + 1) 2
      (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `y` be a vertex off the wheel, adjacent to `z`, not
`Y`-complete, with no rim neighbour other than `z`, `x₀`, `x₁` and `c₂`. Then `y` is not adjacent to
`c₂`. -/
theorem not_adj_second_vertex_middle [Finite V] (hG : InF8 G) (C : List V) (Y : Set V)
    (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ y : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k) (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁) (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (hyz : G.Adj y z) (hyC : y ∉ C) (hyY : y ∉ Y) (hyNC : ¬ VertexComplete G y Y)
    (hnone : ∀ c : V, c ∈ C → c ≠ z → c ≠ x₀ → c ≠ x₁ → c ≠ c₂ → ¬ G.Adj y c) :
    ¬ G.Adj y c₂ := by
  classical
  have := Fintype.ofFinite V
  intro hyc2
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  obtain ⟨_, hzC, _, -⟩ := hole_triple hC ⟨k, hpre1⟩
  obtain ⟨_, hc2C, _, -⟩ := hole_triple hC ⟨k + d, hpre2⟩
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
  have hzc2 : z ≠ c₂ := by
    rw [← p1, ← pd1]
    exact cyclic_getElem_ne hC.2.1 hn k 1 (d + 1)
      (by rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega)
  by_cases hx0c3 : x₀ = c₃
  · exact false_of_middle_adj_shared_end hG C Y hw x₀ z x₁ c₁ c₂ c₃ y k d hd2 hdn hzC hc2C hzc2
      p0 p1 p2 pd pd1 pd2 hzY h1Y hc1Y hc2Y hnb hnbc hexh hyz hyC hyY hyNC hnone hyc2 hx0c3
  · exact false_of_middle_adj_disjoint_end hG C Y hw x₀ z x₁ c₁ c₂ c₃ y k d hd2 hdn hzC hc2C hzc2
      p0 p1 p2 pd pd1 pd2 h0Y hzY hc2Y hc3Y hnb hnbc hexh hyz hyC hyY hyNC hnone hyc2 hx0c3

end PaperLib.PerfectGraph
