/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungParity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.TypeStar

/-!
# Named ends of the chosen rungs

For a symmetric choice of rungs `R`, write `r u v` for the end of `R u v` in `N u`, so that `R u v`
runs from `r u v` to `r v u`. This file names these ends and records their basic properties. The end
`r u v` is the only vertex of `R u v` in `N u`, and it lies in the strip `S u v`. A rung has length
zero exactly when its two ends are equal. Rungs of different edges are disjoint, and the only edge
between two rungs `R u v` and `R u w` is the edge between their first ends. Finally, the lengths of
the three rungs around a triangle of `J` have odd sum, since the rungs and the three edges between
their ends form a hole.

## Main definitions

* `RungEnds`: named ends of the chosen rungs

## Main results

* `exists_rungEnds`: the ends can be named
* `odd_sum_rung_lengths_triangle`: rung lengths around a triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V} {R : U → U → List V} {r : U → U → V}

/-- The map `r` names the ends of the chosen rungs. For every edge `uv` of `J`, the list `R u v` is
a path from `r u v` to `r v u` inside `S u v`, whose only vertex in `N u` is `r u v` and whose only
vertex in `N v` is `r v u`. -/
structure RungEnds (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (R : U → U → List V)
    (r : U → U → V) : Prop where
  path : ∀ u v, J.Adj u v → IsPathFrom G (R u v) (r u v) (r v u)
  sub : ∀ u v, J.Adj u v → ∀ x ∈ R u v, x ∈ S u v
  first : ∀ u v, J.Adj u v → ∀ x ∈ R u v, x ∈ N u ↔ x = r u v
  last : ∀ u v, J.Adj u v → ∀ x ∈ R u v, x ∈ N v ↔ x = r v u

/-- For a symmetric choice of rungs `R`, there is a map `r` that names the ends of the rungs. The
vertex `y` only shows that `V` is nonempty. -/
theorem exists_rungEnds (y : V)
    (hR : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hsym : ∀ u v, J.Adj u v → R v u = (R u v).reverse) :
    ∃ r, RungEnds G J S N R r := by
  classical
  let : Nonempty V := ⟨y⟩
  have hex : ∀ u v, J.Adj u v → ∃ s : V, (R u v).head? = some s := by
    intro u v huv
    obtain ⟨-, s, t, hp, -⟩ := hR u v huv
    exact ⟨s, hp.2.1⟩
  choose! r hr using hex
  have hends : ∀ u v, J.Adj u v → ∀ s t,
      IsPathFrom G (R u v) s t → s = r u v ∧ t = r v u := by
    intro u v huv s t hp
    have hlast := hr v u huv.symm
    rw [hsym u v huv, List.head?_reverse] at hlast
    exact ⟨Option.some_injective _ (hp.2.1.symm.trans (hr u v huv)),
      Option.some_injective _ (hp.2.2.symm.trans hlast)⟩
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨-, s, t, hp, -⟩ := hR u v huv
    obtain ⟨hs, ht⟩ := hends u v huv s t hp
    rwa [hs, ht] at hp
  · intro u v huv
    exact rung_subset_strip (hR u v huv)
  · intro u v huv x hx
    obtain ⟨-, s, t, hp, -, hf, -⟩ := hR u v huv
    rw [← (hends u v huv s t hp).1]
    exact hf x hx
  · intro u v huv x hx
    obtain ⟨-, s, t, hp, -, -, hl⟩ := hR u v huv
    rw [← (hends u v huv s t hp).2]
    exact hl x hx

/-- The end `r u v` lies on the rung `R u v`. -/
theorem RungEnds.head_mem (h : RungEnds G J S N R r) {u v : U} (huv : J.Adj u v) :
    r u v ∈ R u v := mem_of_head?_eq_some (h.path u v huv).2.1

/-- The end `r v u` lies on the rung `R u v`. -/
theorem RungEnds.last_mem (h : RungEnds G J S N R r) {u v : U} (huv : J.Adj u v) :
    r v u ∈ R u v := mem_of_getLast?_eq_some (h.path u v huv).2.2

/-- The end `r u v` lies in `N u`. -/
theorem RungEnds.head_N (h : RungEnds G J S N R r) {u v : U} (huv : J.Adj u v) :
    r u v ∈ N u := (h.first u v huv _ (h.head_mem huv)).mpr rfl

/-- The end `r u v` lies in the strip `S u v`. -/
theorem RungEnds.head_strip (h : RungEnds G J S N R r) {u v : U} (huv : J.Adj u v) :
    r u v ∈ S u v := h.sub u v huv _ (h.head_mem huv)

/-- The rung `R u v` has length zero exactly when `r u v = r v u`. -/
theorem RungEnds.zero_iff (h : RungEnds G J S N R r) {u v : U} (huv : J.Adj u v) :
    pathLength (R u v) = 0 ↔ r u v = r v u := by
  have hp := h.path u v huv
  have hpos := path_length_pos hp.1
  constructor
  · intro hz
    have hl : (R u v).length = 1 := by simp only [pathLength] at hz; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    rw [hx] at hp
    have h1 : x = r u v := by simpa using hp.2.1
    have h2 : x = r v u := by simpa using hp.2.2
    exact h1.symm.trans h2
  · intro he
    have h0 := getElem_zero_of_head? hp.2.1 hpos
    have hn := getElem_last_of_getLast? hp.2.2 hpos
    have hh := hp.1.2.1.getElem_inj_iff.mp (h0.trans (he.trans hn.symm))
    simp only [pathLength]
    omega

/-- In a `J`-strip system, the rungs of two different edges of `J` have no common vertex. -/
theorem RungEnds.disjoint (h : RungEnds G J S N R r) (hSN : IsJStripSystem G J S N)
    {u v w z : U} (huv : J.Adj u v) (hwz : J.Adj w z)
    (hne : s(u, v) ≠ s(w, z)) : ∀ x ∈ R u v, x ∉ R w z := by
  intro x hx hx'
  exact Set.disjoint_left.mp (strip_disjoint hSN huv hwz hne)
    (h.sub u v huv x hx) (h.sub w z hwz x hx')

/-- Let `uv` and `uw` be edges of `J` with `v ≠ w`. The only edge between the rungs `R u v` and `R u
w` is the edge between their first ends `r u v` and `r u w`. -/
theorem RungEnds.cross (h : RungEnds G J S N R r) (hSN : IsJStripSystem G J S N)
    {u v w : U} (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) :
    ∀ x ∈ R u v, ∀ z ∈ R u w, G.Adj x z ↔ x = r u v ∧ z = r u w := by
  intro x hx z hz
  constructor
  · intro hxz
    obtain ⟨hxN, hzN⟩ := mem_N_of_adj hSN huv huw hvw
      (h.sub u v huv _ hx) (h.sub u w huw _ hz) hxz
    exact ⟨(h.first u v huv _ hx).mp hxN, (h.first u w huw _ hz).mp hzN⟩
  · rintro ⟨hx', hz'⟩
    exact stripSystemNuv_complete hSN huv huw hvw
      ⟨(h.first u v huv _ hx).mpr hx', h.sub u v huv _ hx⟩
      ⟨(h.first u w huw _ hz).mpr hz', h.sub u w huw _ hz⟩

/-- If two choices of rungs with named ends agree on the edge `uv`, then they have the same first
end on `uv`. -/
theorem rungEnds_head_eq_of_eq {R' : U → U → List V} {r' : U → U → V}
    (h : RungEnds G J S N R r) (h' : RungEnds G J S N R' r')
    {u v : U} (huv : J.Adj u v) (heq : R u v = R' u v) : r u v = r' u v := by
  have hh := (h.path u v huv).2.1
  rw [heq, (h'.path u v huv).2.1] at hh
  exact (Option.some_injective _ hh).symm

section Parity
variable [Fintype V] [DecidableEq V] [Fintype U]

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- For every choice of rungs, the rung lengths around a cycle of `J` have the parity of the cycle
length, as for the special rungs of the strip system. -/
private theorem cycle_parity [Finite U] [Finite V] (hG : IsBerge G) (hJ : IsKConnected J 3)
    (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v))
    (c : List U) (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    (hadj : ∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) :
    ((c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum
      ≡ c.length [MOD 2] := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  obtain ⟨R₀, hR₀, hcycle₀⟩ := exists_special_rungs hSN
  apply (Nat.ModEq.listSum_map (l := c.zip (c.rotate 1))
    (f := fun p => pathLength (R p.1 p.2))
    (g := fun p => pathLength (R₀ p.1 p.2)) ?_).trans (hcycle₀ c hlen hnd hadj)
  intro p hp
  have hh := even_pathLength_iff_of_isUVRung
    G hG J hJ S N hSN p.1 p.2 (hadj p hp) _ _
      (hR p.1 p.2 (hadj p hp)) (hR₀ p.1 p.2 (hadj p hp))
  rw [Nat.even_iff, Nat.even_iff] at hh
  -- unfold the goal: the steps below need this form
  change pathLength (R p.1 p.2) % 2 = pathLength (R₀ p.1 p.2) % 2
  omega

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- In a Berge graph, the lengths of the three rungs around a triangle `abc` of `J` have odd sum. -/
theorem odd_sum_rung_lengths_triangle [Finite U] [Finite V] (hG : IsBerge G) (hJ : IsKConnected J 3)
    (hSN : IsJStripSystem G J S N)
    (hR : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R u v))
    {a b c : U} (hab : J.Adj a b) (hbc : J.Adj b c) (hca : J.Adj c a) :
    Odd (pathLength (R a b) + pathLength (R b c) + pathLength (R c a)) := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have hnd : [a, b, c].Nodup := by simp [hab.ne, hbc.ne, hca.ne']
  have hh := cycle_parity hG hJ hSN hR [a, b, c] (by simp) hnd (by
    intro p hp
    have hp' : p = (a, b) ∨ p = (b, c) ∨ p = (c, a) := by
      simpa [List.rotate_cons_succ] using hp
    rcases hp' with rfl | rfl | rfl
    · exact hab
    · exact hbc
    · exact hca)
  simp only [Nat.ModEq, List.rotate_cons_succ, List.cons_append, List.nil_append, List.rotate_zero,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.add_mod, dvd_refl, Nat.mod_mod_of_dvd, List.length_cons,
      List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceMod, Nat.odd_iff] at hh ⊢
  omega

end Parity
end PaperLib.PerfectGraph
