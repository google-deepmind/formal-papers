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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.NoOppositePair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesMiddle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# The second vertex of the path misses the rim

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w` other than `x₀,
x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not `Y`-complete. If `y` is
not adjacent to both `x₀` and `x₁`, then `y` has no neighbour on the rim other than `z`, `x₀` and
`x₁`. Two pieces are kept apart: the parity reading of the four-edge layout, and the special case at
`c₂`.

## Main results

* `oppositeWheelParity_of_four_edge_layout`: the parity reading
* `vertexAnticomplete_second_vertex_rim`: `y` misses the rest of the rim

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Formula for `(i + 1) % n` when `i < n`. -/
private theorem succ_mod_eq' {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- On a cycle of length at least four, stepping twice does not return to the starting position. -/
private theorem succ_succ_ne_self {n i : ℕ} (hn : 4 ≤ n) (hi : i < n) :
    ((i + 1) % n + 1) % n ≠ i := by
  rw [succ_mod_eq' hi]
  by_cases h : i + 1 = n
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (show 1 < n by omega)]
    omega
  · rw [ite_eq_right h, succ_mod_eq' (show i + 1 < n by omega)]
    split_ifs <;> omega

/-- A cyclic edge of a nodup list has a unique cyclic position, even though its ends are
recorded as an unordered pair. -/
private theorem edge_position_eq {C : List V} (hnd : C.Nodup) (hn4 : 4 ≤ C.length)
    {m a : ℕ}
    (hpair :
      ({C[m % C.length]'(Nat.mod_lt _ (by omega)),
          C[(m + 1) % C.length]'(Nat.mod_lt _ (by omega))} : Set V) =
        {C[a % C.length]'(Nat.mod_lt _ (by omega)),
          C[(a + 1) % C.length]'(Nat.mod_lt _ (by omega))}) :
    m % C.length = a % C.length := by
  rcases Set.pair_eq_pair_iff.mp hpair with h | h
  · exact hnd.getElem_inj_iff.mp h.1
  · exfalso
    have h0 : m % C.length = (a + 1) % C.length := hnd.getElem_inj_iff.mp h.1
    have h1 : (m + 1) % C.length = a % C.length := hnd.getElem_inj_iff.mp h.2
    have ha : (a % C.length + 1) % C.length = (a + 1) % C.length :=
      Nat.mod_add_mod a C.length 1
    have hm : (m % C.length + 1) % C.length = (m + 1) % C.length :=
      Nat.mod_add_mod m C.length 1
    apply succ_succ_ne_self hn4 (Nat.mod_lt _ (by omega))
    calc
      ((a % C.length + 1) % C.length + 1) % C.length =
          ((a + 1) % C.length + 1) % C.length := by rw [ha]
      _ = (m % C.length + 1) % C.length := by rw [h0]
      _ = (m + 1) % C.length := hm
      _ = a % C.length := h1

/-- From the four-edge layout on `C`, cyclic `Y`-complete edges occur at offsets `0, 1, d, d + 1`
from `k`. -/
private theorem cycEdge_iff_of_four_edge_layout {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hC : IsHoleList G C) {x₀ z x₁ c₁ c₂ c₃ : V} {k d : ℕ}
    (hdn : d + 2 ≤ C.length)
    (hx0p : C[k % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = x₀)
    (hzp : C[(k + 1) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = z)
    (hx1p : C[(k + 2) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = x₁)
    (hc1p : C[(k + d) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = c₁)
    (hc2p : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = c₂)
    (hc3p : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = c₃)
    (hE0 : EdgeComplete G Y x₀ z) (hE1 : EdgeComplete G Y z x₁)
    (hE2 : EdgeComplete G Y c₁ c₂) (hE3 : EdgeComplete G Y c₂ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃}) :
    ∀ i : ℕ, i < C.length → (CycEdge G Y C (k + i) ↔ i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1) := by
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  intro i hi
  constructor
  · intro hce
    have hE := (cycEdge_iff_getElem hn (k + i)).mp hce
    rcases hexh _ _ (List.getElem_mem _) (List.getElem_mem _) hE with hp | hp | hp | hp
    · have hpos : (k + i) % C.length = k % C.length :=
        edge_position_eq hC.2.1 hn4 (hp.trans (by rw [hx0p, hzp]))
      have hoff : i % C.length = 0 % C.length :=
        Nat.ModEq.add_left_cancel' k
          (show (k + i) % C.length = (k + 0) % C.length by rwa [Nat.add_zero])
      rw [Nat.mod_eq_of_lt hi, Nat.zero_mod] at hoff; exact Or.inl hoff
    · have hpos : (k + i) % C.length = (k + 1) % C.length :=
        edge_position_eq hC.2.1 hn4 (hp.trans (by rw [hzp, hx1p]))
      have hoff : i % C.length = 1 % C.length := Nat.ModEq.add_left_cancel' k hpos
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show 1 < C.length by omega)] at hoff
      exact Or.inr (Or.inl hoff)
    · have hpos : (k + i) % C.length = (k + d) % C.length :=
        edge_position_eq hC.2.1 hn4
          (hp.trans (by rw [hc1p, show k + d + 1 = k + (d + 1) by omega, hc2p]))
      have hoff : i % C.length = d % C.length := Nat.ModEq.add_left_cancel' k hpos
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show d < C.length by omega)] at hoff
      exact Or.inr (Or.inr (Or.inl hoff))
    · have hpos : (k + i) % C.length = (k + (d + 1)) % C.length :=
        edge_position_eq hC.2.1 hn4
          (hp.trans (by rw [hc2p, show k + (d + 1) + 1 = k + (d + 2) by omega, hc3p]))
      have hoff : i % C.length = (d + 1) % C.length := Nat.ModEq.add_left_cancel' k hpos
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show d + 1 < C.length by omega)] at hoff
      exact Or.inr (Or.inr (Or.inr hoff))
  · rintro (rfl | rfl | hi | rfl)
    · exact (cycEdge_iff_getElem hn (k + 0)).mpr
        (by simpa only [Nat.add_zero, hx0p, hzp] using hE0)
    · exact (cycEdge_iff_getElem hn (k + 1)).mpr
        (by simpa only [Nat.add_assoc, hzp, hx1p] using hE1)
    · rw [hi]
      exact (cycEdge_iff_getElem hn (k + d)).mpr
        (by simpa only [Nat.add_assoc, hc1p, hc2p] using hE2)
    · exact (cycEdge_iff_getElem hn (k + (d + 1))).mpr
        (by simpa only [Nat.add_assoc, hc2p, hc3p] using hE3)

/-- Computing `cycCount` at offsets from `k` when cyclic `Y`-complete edges occur only at offsets
`0, 1, d, d + 1`. -/
private theorem cycCount_offset_of_four_edge_layout {G : SimpleGraph V} {C : List V} {Y : Set V}
    {k d t : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length) (ht : t < C.length)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ 2) (htd1 : t ≠ d + 1)
    (hlayout : ∀ i : ℕ, i < C.length →
      (CycEdge G Y C (k + i) ↔ i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1)) :
    cycCount G Y C (k + 1) = cycCount G Y C k + 1 ∧
      (cycCount G Y C (k + t) = cycCount G Y C k + 2 ∨
        cycCount G Y C (k + t) = cycCount G Y C k + 4) := by
  classical
  let g : ℕ → ℕ := fun j => cycCount G Y C (k + j)
  have hgsucc : ∀ j : ℕ, g (j + 1) = g j + (if CycEdge G Y C (k + j) then 1 else 0) := fun j => by
    dsimp only [g]; rw [show k + (j + 1) = (k + j) + 1 by omega, cycCount_succ]
  have hg1 : g 1 = g 0 + 1 := by
    have h := hgsucc 0
    rw [ite_eq_left ((hlayout 0 (by omega)).mpr (Or.inl rfl))] at h
    simpa using h
  have hg2 : g 2 = g 0 + 2 := by
    have h := hgsucc 1; rw [ite_eq_left ((hlayout 1 (by omega)).mpr (Or.inr (Or.inl rfl)))] at h
    have h' : g 2 = g 1 + 1 := by convert h using 1
    omega
  have hflatBefore : ∀ q : ℕ, 2 + q ≤ d → g (2 + q) = g 2 := by
    intro q; induction q with
    | zero => intro _; rfl
    | succ q ih =>
      intro hqd
      have hno : ¬ CycEdge G Y C (k + (2 + q)) := fun hce => by
        rcases (hlayout (2 + q) (by omega)).mp hce with hh | hh | hh | hh <;> omega
      have hs := hgsucc (2 + q); rw [ite_eq_right hno] at hs
      have hstep : g (2 + (q + 1)) = g (2 + q + 1) := congrArg g (by omega)
      rw [hstep, hs, ih (by omega), Nat.add_zero]
  have hgd : g d = g 0 + 2 := by
    have h := hflatBefore (d - 2) (by omega); rwa [show 2 + (d - 2) = d by omega, hg2] at h
  have hgd1 : g (d + 1) = g 0 + 3 := by
    have h := hgsucc d
    rw [ite_eq_left ((hlayout d (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))))] at h; omega
  have hgd2 : g (d + 2) = g 0 + 4 := by
    have h := hgsucc (d + 1)
    rw [ite_eq_left ((hlayout (d + 1) (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl))))] at h
    have h' : g (d + 2) = g (d + 1) + 1 := by convert h using 1
    omega
  have hflatAfter : ∀ q : ℕ, d + 2 + q ≤ C.length → g (d + 2 + q) = g (d + 2) := by
    intro q; induction q with
    | zero => intro _; rfl
    | succ q ih =>
      intro hqn
      have hno : ¬ CycEdge G Y C (k + (d + 2 + q)) := fun hce => by
        rcases (hlayout (d + 2 + q) (by omega)).mp hce with hh | hh | hh | hh <;> omega
      have hs := hgsucc (d + 2 + q); rw [ite_eq_right hno] at hs
      have hstep : g (d + 2 + (q + 1)) = g (d + 2 + q + 1) := congrArg g (by omega)
      rw [hstep, hs, ih (by omega), Nat.add_zero]
  refine ⟨by simpa only [g, Nat.add_zero] using hg1, ?_⟩
  rcases Nat.lt_or_ge t (d + 1) with htd | htd
  · left; have h := hflatBefore (t - 2) (by omega)
    rw [show 2 + (t - 2) = t by omega, hg2] at h; simpa only [g, Nat.add_zero] using h
  · right; have h := hflatAfter (t - (d + 2)) (by omega)
    rw [show d + 2 + (t - (d + 2)) = t by omega, hgd2] at h; simpa only [g, Nat.add_zero] using h

/-- Let `C` be a hole whose `Y`-complete edges are exactly the edges of the two triples `x₀-z-x₁`
and `c₁-c₂-c₃`, with an even number of them. Then every rim vertex other than `z`, `x₀`, `x₁` and
`c₂` has wheel parity opposite to `z`. So `z` and `c₂` are the two vertices of one parity class. -/
theorem oppositeWheelParity_of_four_edge_layout [Finite V] (G : SimpleGraph V) (C : List V) (Y :
    Set V)
    (hC : IsHoleList G C)
    (heven : Even (cycCount G Y C C.length))
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (c : V) (hcC : c ∈ C) (hcz : c ≠ z) (hc0 : c ≠ x₀) (hc1 : c ≠ x₁)
    (hcc2 : c ≠ c₂) :
    OppositeWheelParity G C Y c z := by
  have := Fintype.ofFinite V
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  have hget : ∀ (q i : ℕ) (hi : i < (C.rotate q).length),
      (C.rotate q)[i]'hi = C[(q + i) % C.length]'(Nat.mod_lt _ hn) := fun q i hi => by
    rw [getElem_rotate_eq hn hi]
    exact hC.2.1.getElem_inj_iff.mpr (congrArg (fun a => a % C.length) (by omega))
  obtain ⟨-, hzC, -, hnb⟩ := hole_triple hC ⟨k, hpre1⟩
  obtain ⟨-, -, -, hnbc⟩ := hole_triple hC ⟨k + d, hpre2⟩
  obtain ⟨-, -, -, hzx₀, hzx₁, -⟩ := hnb
  obtain ⟨-, -, -, hc₂c₁, hc₂c₃, -⟩ := hnbc
  obtain ⟨r₀, hr₀⟩ := hpre1
  obtain ⟨r₁, hr₁⟩ := hpre2
  have hk0 : 0 < (C.rotate k).length := by simpa using (show 0 < C.length by omega)
  have hk1 : 1 < (C.rotate k).length := by simpa using (show 1 < C.length by omega)
  have hk2 : 2 < (C.rotate k).length := by simpa using (show 2 < C.length by omega)
  have hkd0 : 0 < (C.rotate (k + d)).length := by simpa using (show 0 < C.length by omega)
  have hkd1 : 1 < (C.rotate (k + d)).length := by simpa using (show 1 < C.length by omega)
  have hkd2 : 2 < (C.rotate (k + d)).length := by simpa using (show 2 < C.length by omega)
  have hx0p : C[k % C.length]'(Nat.mod_lt _ hn) = x₀ := by
    have e : (C.rotate k)[0]? = some x₀ := by rw [← hr₀]; rfl
    rw [List.getElem?_eq_getElem hk0] at e
    simpa only [Nat.add_zero] using (hget k 0 hk0).symm.trans (Option.some_inj.mp e)
  have hzp : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z := by
    have e : (C.rotate k)[1]? = some z := by rw [← hr₀]; rfl
    rw [List.getElem?_eq_getElem hk1] at e
    exact (hget k 1 hk1).symm.trans (Option.some_inj.mp e)
  have hx1p : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁ := by
    have e : (C.rotate k)[2]? = some x₁ := by rw [← hr₀]; rfl
    rw [List.getElem?_eq_getElem hk2] at e
    exact (hget k 2 hk2).symm.trans (Option.some_inj.mp e)
  have hc1p : C[(k + d) % C.length]'(Nat.mod_lt _ hn) = c₁ := by
    have e : (C.rotate (k + d))[0]? = some c₁ := by rw [← hr₁]; rfl
    rw [List.getElem?_eq_getElem hkd0] at e
    simpa only [Nat.add_zero] using (hget (k + d) 0 hkd0).symm.trans (Option.some_inj.mp e)
  have hc2p : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) = c₂ := by
    have e : (C.rotate (k + d))[1]? = some c₂ := by rw [← hr₁]; rfl
    rw [List.getElem?_eq_getElem hkd1] at e
    have h := (hget (k + d) 1 hkd1).symm.trans (Option.some_inj.mp e)
    exact (hC.2.1.getElem_inj_iff.mpr
      (congrArg (fun a => a % C.length) (show k + (d + 1) = k + d + 1 by omega))).trans h
  have hc3p : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ hn) = c₃ := by
    have e : (C.rotate (k + d))[2]? = some c₃ := by rw [← hr₁]; rfl
    rw [List.getElem?_eq_getElem hkd2] at e
    have h := (hget (k + d) 2 hkd2).symm.trans (Option.some_inj.mp e)
    exact (hC.2.1.getElem_inj_iff.mpr
      (congrArg (fun a => a % C.length) (show k + (d + 2) = k + d + 2 by omega))).trans h
  have hlayout := cycEdge_iff_of_four_edge_layout hC hdn hx0p hzp hx1p hc1p hc2p hc3p
    ⟨hzx₀.symm, h0Y, hzY⟩ ⟨hzx₁, hzY, h1Y⟩ ⟨hc₂c₁.symm, hc1Y, hc2Y⟩ ⟨hc₂c₃, hc2Y, hc3Y⟩ hexh
  obtain ⟨m, hm, hmc⟩ := List.getElem_of_mem hcC
  obtain ⟨t, ht, hkt⟩ := exists_offset_mod_eq hn k m
  have hcpos : C[(k + t) % C.length]'(Nat.mod_lt _ hn) = c :=
    (hC.2.1.getElem_inj_iff.mpr (hkt.trans (Nat.mod_eq_of_lt hm))).trans hmc
  have ht0 : t ≠ 0 := fun h => by subst t; exact hc0 (hcpos.symm.trans hx0p)
  have ht1 : t ≠ 1 := fun h => by subst t; exact hcz (hcpos.symm.trans hzp)
  have ht2 : t ≠ 2 := fun h => by subst t; exact hc1 (hcpos.symm.trans hx1p)
  have htd1 : t ≠ d + 1 := fun h => by rw [h] at hcpos; exact hcc2 (hcpos.symm.trans hc2p)
  obtain ⟨hg1, hgt⟩ := cycCount_offset_of_four_edge_layout hd2 hdn ht ht0 ht1 ht2 htd1 hlayout
  refine ⟨hcz, hcC, hzC, fun hsame => ?_⟩
  have hitz : (k + t) % C.length ≠ (k + 1) % C.length := fun he =>
    hcz (by rw [← hcpos, ← hzp]; exact hC.2.1.getElem_inj_iff.mpr he)
  have hpar := (sameWheelParity_iff hC heven (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hitz).mp
    (by rwa [hcpos, hzp])
  have hraw : cycCount G Y C (k + t) % 2 = cycCount G Y C (k + 1) % 2 :=
    (cycCount_mod_two heven (k + t)).trans (hpar.trans (cycCount_mod_two heven (k + 1)).symm)
  rcases hgt with hgt | hgt <;> rw [hgt, hg1] at hraw <;> omega

/-- Every rim vertex outside `{z, x₀, x₁, c₂}` is nonadjacent to `y`. -/
private theorem no_neighbour_except_c2 [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k) (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w) (hwC : w ∈ C) (hw0 : w ≠ x₀) (hw1 : w ≠ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) :
    ∀ c : V, c ∈ C → c ≠ z → c ≠ x₀ → c ≠ x₁ → c ≠ c₂ → ¬ G.Adj y c := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨-, -, -, -, -, hnbOnly⟩ := id hnb
  have heven := even_cycCount_of_wheel hBerge hw
  have hzy : G.Adj z y := by
    have h := path_adj_succ hpath.1 (i := 0) (by rw [hTeq]; simp); simpa [hTeq] using h
  have hyT : y ∈ T := by rw [hTeq]; simp
  have hyw : y ≠ w := fun hyw => (hnbOnly w hwC (hyw ▸ hzy)).elim hw0 hw1
  have hyint : y ∈ interior T := (mem_interior_iff_of_pathFrom hpath).mpr ⟨hyT, hzy.ne', hyw⟩
  obtain ⟨hyY, hyNC⟩ := hint y hyint
  have hyC : y ∉ C := fun hyC => (hnbOnly y hyC hzy).elim (havoid y hyT).1 (havoid y hyT).2
  intro c hcC hcz hc0 hc1 hcc2 hyc
  have hzc : ¬ G.Adj z c := fun h => (hnbOnly c hcC h).elim hc0 hc1
  have hopp := oppositeWheelParity_of_four_edge_layout G C Y hC heven x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn
    hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hexh c hcC hcz hc0 hc1 hcc2
  exact false_of_nonadj_opposite_rim_neighbours G hG hbsp C Y hopt
    y c z hyC hyY hyNC hcC hopp.right_mem hyc hzy.symm (fun h => hzc h.symm) hopp

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w`
other than `x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. Then `y` has no neighbour in `V(C) \ {z, x₀, x₁}`. -/
theorem vertexAnticomplete_second_vertex_rim [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k) (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y) (hc1Y : VertexComplete G c₁ Y)
    (hc2Y : VertexComplete G c₂ Y) (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w) (hwC : w ∈ C) (hw0 : w ≠ x₀) (hw1 : w ≠ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) :
    VertexAnticomplete G y ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, -, -, hnbOnly⟩ := id hnb
  have hnone := no_neighbour_except_c2 G hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ k d
    hd2 hdn hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hexh T R y w hTeq hpath
    hwC hw0 hw1 havoid hint
  have hzy : G.Adj z y := by
    have h := path_adj_succ hpath.1 (i := 0) (by rw [hTeq]; simp); simpa [hTeq] using h
  have hyT : y ∈ T := by rw [hTeq]; simp
  have hyw : y ≠ w := fun hyw => (hnbOnly w hwC (hyw ▸ hzy)).elim hw0 hw1
  have hyint : y ∈ interior T := (mem_interior_iff_of_pathFrom hpath).mpr ⟨hyT, hzy.ne', hyw⟩
  have hyC : y ∉ C := fun hyC => (hnbOnly y hyC hzy).elim (havoid y hyT).1 (havoid y hyT).2
  have hc2 := not_adj_second_vertex_middle hG C Y hopt x₀ z x₁ c₁ c₂ c₃ y k d hd2 hdn
    hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh hzy.symm hyC (hint y hyint).1
    (hint y hyint).2 hnone
  intro c hcA
  obtain ⟨hcC, hcz, hc0, hc1⟩ := mem_rim_minus.mp hcA
  by_cases he : c = c₂
  · subst c; exact hc2
  · exact hnone c hcC hcz hc0 hc1 he

end PaperLib.PerfectGraph
