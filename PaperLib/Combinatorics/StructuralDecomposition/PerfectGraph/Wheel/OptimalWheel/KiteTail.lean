/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Kites and tails

A wheel `(C, Y)` is a hole `C` of length at least six with a nonempty anticonnected hub `Y` off `C`,
such that `C` has enough `Y`-complete edges. A kite is a vertex `y` off `Y ∪ C`, not `Y`-complete,
with at least four neighbours on `C`, three of them consecutive and `Y`-complete. A tail for a rim
vertex `z` with rim neighbours `x₀, x₁` is a path from `z` back to the rim, avoiding `x₀, x₁`, whose
second vertex sees `x₀` and `x₁` and whose interior has no vertex in `Y` or complete to `Y`. This
file gives constructors and projections for kites and tails, and the small facts about wheels that
the proofs about optimal wheels use. The main one shows that a tail for `z` gives a wheel system at
`z` with a larger hub, which is how a tail is turned into a contradiction.

## Main definitions

* `IsRimNeighbours`: `x₀` and `x₁` are the two neighbours of `z` on the rim

## Main results

* `isKite_of_triple_and_fourth`: building a kite
* `kite_spec`: the three consecutive neighbours of a kite
* `exists_wheelSystem_of_tail`: a tail gives a wheel system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {C T t : List V} {Y : Set V} {y z x₀ x₁ p q : V}

/-! ## 0. Small list and cardinality helpers -/

/-- A list of length at least four begins with three elements and a tail. -/
private theorem exists_four_cons {l : List V} (h : 4 ≤ l.length) :
    ∃ (a b c : V) (r : List V), l = a :: b :: c :: r := by
  match l, h with
  | a :: b :: c :: r, _ => exact ⟨a, b, c, r, rfl⟩

/-- Three vertices span at most three vertices. -/
private theorem ncard_triple_le (a b c : V) : ({a, b, c} : Set V).ncard ≤ 3 := by
  have h1 : ({a, b, c} : Set V).ncard ≤ ({b, c} : Set V).ncard + 1 := Set.ncard_insert_le _ _
  have h2 : ({b, c} : Set V).ncard ≤ ({c} : Set V).ncard + 1 := Set.ncard_insert_le _ _
  have h3 : ({c} : Set V).ncard = 1 := Set.ncard_singleton _
  omega

/-- Four distinct vertices cannot all lie in a set of at most three vertices. -/
private theorem exists_of_four_notMem [Finite V] {a b c d : V} (S : Set V) (hS : S.ncard ≤ 3)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ v : V, (v = a ∨ v = b ∨ v = c ∨ v = d) ∧ v ∉ S := by
  have := Fintype.ofFinite V
  by_contra hcon
  have hsub : ({a, b, c, d} : Set V) ⊆ S := by
    intro v hv
    by_contra hvS
    refine hcon ⟨v, ?_, hvS⟩
    simpa using hv
  have h4 : ({a, b, c, d} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_insert_of_notMem (by simp [hbc, hbd]),
      Set.ncard_insert_of_notMem (by simp [hcd]), Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- The vertex set of a list whose consecutive entries are adjacent is connected. -/
theorem connectedSet_of_consecutive_adj : ∀ (l : List V),
    (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)) →
      ConnectedSet G {v : V | v ∈ l} := by
  intro l
  induction l with
  | nil =>
    intro _
    have he : {v : V | v ∈ ([] : List V)} = (∅ : Set V) := by ext v; simp
    rw [he]
    intro a _
    exact absurd a.2 (Set.notMem_empty _)
  | cons a l ih =>
    intro h
    rcases l with _ | ⟨b, l'⟩
    · have he : {v : V | v ∈ [a]} = ({a} : Set V) := by ext v; simp
      rw [he]
      intro u v
      exact (Subtype.ext (u.2.trans v.2.symm) ▸ SimpleGraph.Reachable.refl u)
    · have hrest : ConnectedSet G {v : V | v ∈ b :: l'} := by
        refine ih (fun i hi => ?_)
        have hi' : i + 1 + 1 < (a :: b :: l').length := by
          simp only [List.length_cons] at hi ⊢; omega
        simpa using h (i + 1) hi'
      have hset : {v : V | v ∈ a :: b :: l'} = {v : V | v ∈ b :: l'} ∪ {a} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, List.mem_cons]
        tauto
      rw [hset]
      refine connectedSet_union_singleton hrest ⟨b, by simp, ?_⟩
      have h0 : (0 : ℕ) + 1 < (a :: b :: l').length := by simp
      simpa using h 0 h0

/-- The vertex set of a path is connected. -/
theorem connectedSet_of_isPathList {p : List V} (hp : IsPathList G p) :
    ConnectedSet G {v : V | v ∈ p} :=
  open scoped Classical in
  connectedSet_of_consecutive_adj p (fun _i hi => path_adj_succ hp hi)

/-! ## 1. Hole geometry: triangles and four-cycles -/

/-- A hole contains no triangle, so two neighbours of a rim vertex are nonadjacent. -/
private theorem hole_no_triangle (hC : IsHoleList G C) {a b c : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) : ¬ G.Adj a c := by
  intro h3
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hnd := hole_nodup hC
  have h4 : 4 ≤ C.length := hC.1
  have d1 : i ≠ j := fun e => hab (hnd.getElem_inj_iff.mpr e)
  have d2 : i ≠ k := fun e => hac (hnd.getElem_inj_iff.mpr e)
  have d3 : j ≠ k := fun e => hbc (hnd.getElem_inj_iff.mpr e)
  have c1 := hole_adj_index hC hi hj h1
  have c2 := hole_adj_index hC hj hk h2
  have c3 := hole_adj_index hC hi hk h3
  omega

/-- A hole of length at least five contains no four distinct vertices `a, b, c, d` with the edges
`ab, bc, cd, da`. -/
theorem hole_no_four_cycle (hC : IsHoleList G C) (hlen : 5 ≤ C.length) {a b c d : V}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hd
  have hnd := hole_nodup hC
  have d1 : i ≠ j := fun e => hab (hnd.getElem_inj_iff.mpr e)
  have d2 : i ≠ k := fun e => hac (hnd.getElem_inj_iff.mpr e)
  have d3 : i ≠ l := fun e => had (hnd.getElem_inj_iff.mpr e)
  have d4 : j ≠ k := fun e => hbc (hnd.getElem_inj_iff.mpr e)
  have d5 : j ≠ l := fun e => hbd (hnd.getElem_inj_iff.mpr e)
  have d6 : k ≠ l := fun e => hcd (hnd.getElem_inj_iff.mpr e)
  have c1 := hole_adj_index hC hi hj h1
  have c2 := hole_adj_index hC hj hk h2
  have c3 := hole_adj_index hC hk hl h3
  have c4 := hole_adj_index hC hl hi h4
  omega

/-! ## 2. Rim neighbours of a vertex -/

/-- `x₀` and `x₁` are distinct, lie on `C`, are adjacent to `z`, and are the only neighbours of `z`
on `C`. -/
@[expose] def IsRimNeighbours (G : SimpleGraph V) (C : List V) (z x₀ x₁ : V) : Prop :=
  x₀ ≠ x₁ ∧ x₀ ∈ C ∧ x₁ ∈ C ∧ G.Adj z x₀ ∧ G.Adj z x₁ ∧
    ∀ w ∈ C, G.Adj z w → w = x₀ ∨ w = x₁

/-- The two rim neighbours of `z` may be listed in either order. -/
theorem isRimNeighbours_symm (h : IsRimNeighbours G C z x₀ x₁) :
    IsRimNeighbours G C z x₁ x₀ := by
  obtain ⟨hne, hx0, hx1, hz0, hz1, honly⟩ := h
  exact ⟨hne.symm, hx1, hx0, hz1, hz0, fun w hw hadj => (honly w hw hadj).symm⟩

/-- Rim neighbours are invariant under cyclic rotation of `C`. -/
private theorem isRimNeighbours_rotate {k : ℕ} :
    IsRimNeighbours G (C.rotate k) z x₀ x₁ ↔ IsRimNeighbours G C z x₀ x₁ := by
  simp only [IsRimNeighbours, List.mem_rotate]

/-- The two neighbours of a rim vertex are non-adjacent (a hole has no triangle). -/
theorem rimNeighbours_not_adj [Finite V] (hC : IsHoleList G C) (hz : z ∈ C)
    (h : IsRimNeighbours G C z x₀ x₁) : ¬ G.Adj x₀ x₁ := by
  have := Fintype.ofFinite V
  open scoped Classical in
  obtain ⟨hne, hx0, hx1, hz0, hz1, -⟩ := h
  exact hole_no_triangle hC hx0 hz hx1 hz0.ne' hne hz1.ne hz0.symm hz1

/-- Two descriptions of the rim neighbours of `z` in `C` agree as unordered pairs. -/
theorem rimNeighbours_pair_eq (h₁ : IsRimNeighbours G C z x₀ x₁)
    (h₂ : IsRimNeighbours G C z p q) : ({x₀, x₁} : Set V) = {p, q} := by
  obtain ⟨-, hx0, hx1, hz0, hz1, honly1⟩ := h₁
  obtain ⟨-, hp, hq, hzp, hzq, honly2⟩ := h₂
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact honly2 v hx0 hz0
    · exact honly2 v hx1 hz1
  · rintro (rfl | rfl)
    · exact honly1 v hp hzp
    · exact honly1 v hq hzq

/-- Two descriptions of the rim neighbours of `z` give the same three-vertex set with `z`. -/
private theorem rimNeighbours_triple_eq (h₁ : IsRimNeighbours G C z x₀ x₁)
    (h₂ : IsRimNeighbours G C z p q) : ({z, x₀, x₁} : Set V) = {z, p, q} :=
  congrArg (insert z) (rimNeighbours_pair_eq h₁ h₂)

/-! ## 3. Three cyclically consecutive vertices of a hole -/

/-- The hole obtained by rotating so that a prescribed triple heads the list. -/
private theorem isHoleList_of_prefix_triple (hC : IsHoleList G C) {a b c : V} {r : List V} {k : ℕ}
    (hrot : C.rotate k = a :: b :: c :: r) : IsHoleList G (a :: b :: c :: r) := by
  have h := isHoleList_rotate hC k
  rwa [hrot] at h

/-- For a hole listed as `a :: b :: c :: r`, the vertices `a` and `c` are the rim neighbours of
`b`. -/
private theorem isRimNeighbours_head_triple {a b c : V} {r : List V}
    (hD : IsHoleList G (a :: b :: c :: r)) : IsRimNeighbours G (a :: b :: c :: r) b a c := by
  have hlen : 4 ≤ (a :: b :: c :: r).length := hD.1
  have h0 : (0 : ℕ) < (a :: b :: c :: r).length := by simp
  have h1 : (1 : ℕ) < (a :: b :: c :: r).length := by simp
  have h2 : (2 : ℕ) < (a :: b :: c :: r).length := by simp
  have hac : a ≠ c := by
    have := hole_ne_of_ne_index hD h0 h2 (by omega)
    simpa using this
  have hba : G.Adj b a := by
    have := hole_adj_succ hD (i := 0) (by simp)
    exact (by simpa using this : G.Adj a b).symm
  have hbc : G.Adj b c := by
    have := hole_adj_succ hD (i := 1) (by simp only [List.length_cons]; omega)
    simpa using this
  refine ⟨hac, by simp, by simp, hba, hbc, ?_⟩
  intro w hw hadj
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
  have hb1 : (a :: b :: c :: r)[1]'h1 = b := by simp
  have hidx := hole_adj_index hD h1 hm (by rw [hb1]; exact hadj)
  have hm2 : m = 2 ∨ m = 0 := by omega
  rcases hm2 with rfl | rfl
  · right; simp
  · left; simp

/-- If `[a, b, c]` is a prefix of some rotation of a hole `C`, then `a`, `b` and `c` lie on `C` and
`a` and `c` are the two rim neighbours of `b`. -/
theorem hole_triple [Finite V] (hC : IsHoleList G C) {a b c : V}
    (hpre : ∃ k : ℕ, [a, b, c] <+: C.rotate k) :
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ IsRimNeighbours G C b a c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, r, hr⟩ := hpre
  have hrot : C.rotate k = a :: b :: c :: r := hr.symm
  have hD := isHoleList_of_prefix_triple hC hrot
  have hnb : IsRimNeighbours G C b a c := by
    have h := isRimNeighbours_head_triple hD
    rw [← hrot] at h
    exact isRimNeighbours_rotate.mp h
  have hb : b ∈ C := by
    have : b ∈ C.rotate k := by rw [hrot]; simp
    exact List.mem_rotate.mp this
  have ⟨_, haC, hcC, _⟩ := hnb
  exact ⟨haC, hb, hcC, hnb⟩

/-! ## 4. Normal form for a rim vertex, and the frame `A₀ = V(C) \ {z, x₀, x₁}` -/

/-- Rotate the rim so that `z` occupies position `1`; its two neighbours are then the entries
on either side of it. -/
theorem exists_rim_normal_form [Finite V] (hC : IsHoleList G C) (hz : z ∈ C) :
    ∃ (a c : V) (r : List V) (k : ℕ), C.rotate k = a :: z :: c :: r := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
  have h4 : 4 ≤ C.length := hC.1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (i + (C.length - 1)) % C.length := ⟨_, rfl⟩
  have hrotlen : (C.rotate k).length = C.length := List.length_rotate C k
  obtain ⟨a, z', c, r, hDeq⟩ :=
    exists_four_cons (l := C.rotate k) (by omega)
  have hkey : (1 + k) % C.length = i := by
    rw [hk, Nat.add_mod_mod, show 1 + (i + (C.length - 1)) = i + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hlt1 : 1 < (C.rotate k).length := by omega
  have e2 : (C.rotate k)[1]'hlt1 = C[(1 + k) % C.length]'(Nat.mod_lt _ (by omega)) :=
    List.getElem_rotate C k 1 hlt1
  have e3 : C[(1 + k) % C.length]'(Nat.mod_lt _ (by omega)) = C[i]'hi :=
    (hole_nodup hC).getElem_inj_iff.mpr hkey
  have e4 : (C.rotate k)[1]'hlt1 = z := by rw [e2, e3, hzi]
  -- `getElem?` carries no proof term, so rewriting the list under it is safe
  have e5 : (C.rotate k)[1]? = some z := by rw [List.getElem?_eq_getElem hlt1, e4]
  rw [hDeq] at e5
  have hz' : z' = z := by simpa using e5
  exact ⟨a, c, r, k, by rw [hDeq, hz']⟩

/-- Deleting `z` and its two rim neighbours from a rotated hole leaves the tail `r`. -/
private theorem rim_minus_eq_arc {a c : V} {r : List V} {k : ℕ}
    (hD : IsHoleList G (a :: z :: c :: r)) (hrot : C.rotate k = a :: z :: c :: r) :
    {v : V | v ∈ C} \ ({z, a, c} : Set V) = {v : V | v ∈ r} := by
  have hnd := hole_nodup hD
  have hat : a ∉ r := fun h =>
    (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hzt : z ∉ r := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (List.mem_cons_of_mem _ h)
  have hct : c ∉ r := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 h
  have hmem : ∀ v : V, v ∈ C ↔ (v = a ∨ v = z ∨ v = c ∨ v ∈ r) := by
    intro v
    rw [← List.mem_rotate (l := C) (a := v) (n := k), hrot]
    simp only [List.mem_cons]
  ext v
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  rw [hmem v]
  constructor
  · rintro ⟨hv, hvz, hva, hvc⟩
    rcases hv with rfl | rfl | rfl | hv
    · exact absurd rfl hva
    · exact absurd rfl hvz
    · exact absurd rfl hvc
    · exact hv
  · intro hv
    refine ⟨Or.inr (Or.inr (Or.inr hv)), ?_, ?_, ?_⟩
    · rintro rfl; exact hzt hv
    · rintro rfl; exact hat hv
    · rintro rfl; exact hct hv

/-- The arc left over after deleting a rim vertex and its two rim neighbours is connected. -/
private theorem connectedSet_arc [Finite V] {a c : V} {r : List V}
    (hD : IsHoleList G (a :: z :: c :: r)) : ConnectedSet G {v : V | v ∈ r} := by
  classical
  have := Fintype.ofFinite V
  refine connectedSet_of_consecutive_adj r (fun i hi => ?_)
  have h1 : i + 3 + 1 < (a :: z :: c :: r).length := by
    simp only [List.length_cons]; omega
  exact hole_adj_succ hD h1

/-- Every vertex on a hole has two rim neighbours. -/
private theorem exists_rimNeighbours [Finite V] (hC : IsHoleList G C) (hz : z ∈ C) :
    ∃ a c : V, IsRimNeighbours G C z a c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, c, r, k, hrot⟩ := exists_rim_normal_form hC hz
  have hD := isHoleList_of_prefix_triple hC hrot
  have h := isRimNeighbours_head_triple hD
  rw [← hrot] at h
  exact ⟨a, c, isRimNeighbours_rotate.mp h⟩

/-- Every rim vertex has a rim neighbour other than a prescribed one. -/
private theorem exists_other_rim_nbr [Finite V] (hC : IsHoleList G C) {u : V} (hu : u ∈ C)
    (hz : z ∈ C) (hadj : G.Adj u z) : ∃ v ∈ C, G.Adj u v ∧ v ≠ z := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, c, hne, haC, hcC, hua, huc, huonly⟩ := exists_rimNeighbours hC hu
  rcases huonly z hz hadj with rfl | rfl
  · exact ⟨c, hcC, huc, Ne.symm hne⟩
  · exact ⟨a, haC, hua, hne⟩

/-- A vertex lies in `V(C) \ {z, x₀, x₁}` exactly when it lies on `C` and differs from `z`, `x₀` and
`x₁`. -/
theorem mem_rim_minus {v : V} :
    v ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) ↔ (v ∈ C ∧ v ≠ z ∧ v ≠ x₀ ∧ v ≠ x₁) := by
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- `V(C) \ {z, x₀, x₁}` is connected. -/
theorem connectedSet_rim_minus [Finite V] (hC : IsHoleList G C) (hz : z ∈ C)
    (hnb : IsRimNeighbours G C z x₀ x₁) :
    ConnectedSet G ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, c, r, k, hrot⟩ := exists_rim_normal_form hC hz
  have hD := isHoleList_of_prefix_triple hC hrot
  have hnb' : IsRimNeighbours G C z a c := by
    have h := isRimNeighbours_head_triple hD
    rw [← hrot] at h
    exact isRimNeighbours_rotate.mp h
  rw [rimNeighbours_triple_eq hnb hnb', rim_minus_eq_arc hD hrot]
  exact connectedSet_arc hD

/-- On a hole `C` through `z` with rim neighbours `x₀, x₁`, the set `V(C) \ {z, x₀, x₁}` is a frame
at `z`. -/
theorem isFrame_rim_minus [Finite V] (hC : IsHoleList G C) (hz : z ∈ C)
    (hnb : IsRimNeighbours G C z x₀ x₁) :
    IsFrame G z ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, _, _, _, hzonly⟩ := hnb
  obtain ⟨a, c, r, k, hrot⟩ := exists_rim_normal_form hC hz
  have hD := isHoleList_of_prefix_triple hC hrot
  have hnb' : IsRimNeighbours G C z a c := by
    have h := isRimNeighbours_head_triple hD
    rw [← hrot] at h
    exact isRimNeighbours_rotate.mp h
  have hconn := connectedSet_rim_minus hC hz hnb
  refine ⟨?_, hconn, ?_, ?_⟩
  · -- nonempty: the arc is non-null because the hole has at least four vertices
    rw [rimNeighbours_triple_eq hnb hnb', rim_minus_eq_arc hD hrot]
    have hlen : 4 ≤ (a :: z :: c :: r).length := hD.1
    have hne : r ≠ [] := by
      rintro rfl
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil r hne
    exact ⟨v, hv⟩
  · intro hzm
    exact (mem_rim_minus.mp hzm).2.1 rfl
  · intro v hvm hadj
    obtain ⟨hvC, hvz, hv0, hv1⟩ := mem_rim_minus.mp hvm
    rcases hzonly v hvC hadj with rfl | rfl
    · exact hv0 rfl
    · exact hv1 rfl

/-! ## 5. `x₀, x₁` is a wheel system of height 1 for the frame `(z, A₀)` -/

/-- On a hole of length at least five, no vertex of `V(C) \ {z, x₀, x₁}` is complete to `{x₀, x₁}`.
-/
theorem no_pair_complete_rim_minus [Finite V] (hC : IsHoleList G C) (hlen : 5 ≤ C.length)
    (hz : z ∈ C)
    (hnb : IsRimNeighbours G C z x₀ x₁) :
    ∀ v ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)), ¬ VertexComplete G v ({x₀, x₁} : Set V) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hne, hx0, hx1, hz0, hz1, -⟩ := hnb
  intro v hvm hvc
  obtain ⟨hvC, hvz, hv0, hv1⟩ := mem_rim_minus.mp hvm
  have ha0 : G.Adj v x₀ := hvc x₀ (Set.mem_insert _ _)
  have ha1 : G.Adj v x₁ := hvc x₁ (Set.mem_insert_of_mem _ rfl)
  exact hole_no_four_cycle hC hlen hz hx0 hvC hx1
    hz0.ne (Ne.symm hvz) hz1.ne (Ne.symm hv0) hne hv1
    hz0 ha0.symm ha1 hz1.symm

/-- On a hole `C` of length at least five through `z`, the two rim neighbours `x 0, x 1` of `z` form
a wheel system of height one with respect to `z` and `V(C) \ {z, x 0, x 1}`. -/
theorem isWheelSystem_rim_pair [Finite V] (hC : IsHoleList G C) (hlen : 5 ≤ C.length) (hz : z ∈ C)
    (x : ℕ → V) (hnb : IsRimNeighbours G C z (x 0) (x 1)) :
    IsWheelSystem G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1 := by
  classical
  have := Fintype.ofFinite V
  have ⟨hne, hx0, hx1, hz0, hz1, hzonly⟩ := hnb
  have hnadj : ¬ G.Adj (x 0) (x 1) := rimNeighbours_not_adj hC hz hnb
  -- a neighbour of `x 0` (resp. `x 1`) inside `A₀`
  have hother : ∀ u : V, u ∈ C → G.Adj z u →
      ∃ w ∈ ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)), G.Adj u w := by
    intro u huC hzu
    obtain ⟨w, hwC, hadj, hwz⟩ := exists_other_rim_nbr hC huC hz hzu.symm
    refine ⟨w, mem_rim_minus.mpr ⟨hwC, hwz, ?_, ?_⟩, hadj⟩
    · rintro rfl
      rcases hzonly u huC hzu with rfl | rfl
      · exact G.irrefl hadj
      · exact hnadj hadj.symm
    · rintro rfl
      rcases hzonly u huC hzu with rfl | rfl
      · exact hnadj hadj
      · exact G.irrefl hadj
  refine ⟨le_refl 1, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- distinctness of `x 0`, `x 1`
    intro j hj k hk he
    interval_cases j <;> interval_cases k <;>
      first
        | rfl
        | exact absurd he hne
        | exact absurd he.symm hne
  · -- `x j ∉ A₀` and `x j ≠ z`
    intro j hj
    interval_cases j
    · exact ⟨fun hm => (mem_rim_minus.mp hm).2.2.1 rfl, hz0.ne'⟩
    · exact ⟨fun hm => (mem_rim_minus.mp hm).2.2.2 rfl, hz1.ne'⟩
  · exact hother (x 0) hx0 hz0
  · exact hother (x 1) hx1 hz1
  · intro v hvm hvc
    exact no_pair_complete_rim_minus hC hlen hz hnb v hvm hvc
  · -- condition 2 is vacuous at height 1
    intro i h2 h1
    exact absurd h2 (by omega)
  · -- `x 1` is not `{x 0}`-complete
    intro i h1 h2
    obtain rfl : i = 1 := by omega
    intro hvc
    exact hnadj (hvc (x 0) (by
      rw [wheelSystemX_zero]; exact rfl)).symm
  · intro j hj
    interval_cases j
    · exact hz0
    · exact hz1

/-! ## 6. Enlarging the hub: `Y ∪ {y}` -/

/-- A `Y`-complete vertex adjacent to `y` is `Y ∪ {y}`-complete. -/
theorem vertexComplete_union_singleton {v : V} (hY : VertexComplete G v Y) (hadj : G.Adj v y) :
    VertexComplete G v (Y ∪ {y}) := by
  intro w hw
  rcases hw with hw | hw
  · exact hY w hw
  · exact (Set.mem_singleton_iff.mp hw) ▸ hadj

/-- Adding to an anticonnected set `Y` a vertex `y` that is not `Y`-complete gives an anticonnected
set, since `y` has a nonneighbour in `Y`. -/
theorem anticonnectedSet_union_singleton (hY : AnticonnectedSet G Y)
    (hyc : ¬ VertexComplete G y Y) : AnticonnectedSet G (Y ∪ {y}) := by
  by_cases hyY : y ∈ Y
  · have he : Y ∪ ({y} : Set V) = Y :=
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hyY)
    rw [he]
    exact hY
  · have hex : ∃ w ∈ Y, ¬ G.Adj y w := by
      by_contra hcon
      exact hyc (by
        intro w hw
        by_contra hnw
        exact hcon ⟨w, hw, hnw⟩)
    obtain ⟨w, hwY, hnw⟩ := hex
    have hne : y ≠ w := by rintro rfl; exact hyY hwY
    exact connectedSet_union_singleton (G := Gᶜ) hY
      ⟨w, hwY, ⟨hne, hnw⟩⟩

/-- `Y` is a proper subset of `Y ∪ {y}` when `y ∉ Y`. -/
theorem ssubset_union_singleton (hy : y ∉ Y) : Y ⊂ Y ∪ ({y} : Set V) :=
  (Set.ssubset_iff_of_subset Set.subset_union_left).mpr ⟨y, Or.inr rfl, hy⟩

/-! ## 7. `OptimalWheel` -/

/-- An optimal wheel is a wheel. -/
theorem optimalWheel_isWheel (h : OptimalWheel G C Y) : IsWheel G C Y := h.1

/-- If `(C, Y)` is an optimal wheel and `y ∉ Y`, then no wheel has hub `Y ∪ {y}`. -/
theorem no_wheel_hub_union_singleton [Finite V] (h : OptimalWheel G C Y) (hy : y ∉ Y) :
    ¬ ∃ C' : List V, IsWheel G C' (Y ∪ ({y} : Set V)) := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨C', hw'⟩
  exact h.2 ⟨C', Y ∪ {y}, hw', ssubset_union_singleton hy⟩

/-! ## 8. Basic projections for `IsWheel` -/

/-- The rim of a wheel is a hole. -/
theorem wheel_isHoleList (hw : IsWheel G C Y) : IsHoleList G C := hw.isHoleList

/-- The rim of a wheel has at least six vertices. -/
theorem wheel_six_le_length (hw : IsWheel G C Y) : 6 ≤ C.length := hw.six_le_holeLength

/-- The hub of a wheel is nonempty. -/
theorem wheel_hub_nonempty (hw : IsWheel G C Y) : Y.Nonempty := hw.nonempty

/-- The hub of a wheel is anticonnected. -/
theorem wheel_hub_anticonnected (hw : IsWheel G C Y) : AnticonnectedSet G Y := hw.anticonnected

/-- No rim vertex of a wheel lies in its hub. -/
theorem wheel_rim_notMem_hub (hw : IsWheel G C Y) : ∀ v ∈ C, v ∉ Y := hw.notMem

/-- Every vertex of the hub of a wheel has a neighbour on the rim different from any three given
vertices. Two disjoint `Y`-complete edges of the rim give four candidates. -/
theorem exists_hub_nbr_outside [Finite V] (hw : IsWheel G C Y) {w : V} (hwY : w ∈ Y)
    (u₁ u₂ u₃ : V) :
    ∃ v ∈ C, G.Adj w v ∧ v ≠ u₁ ∧ v ≠ u₂ ∧ v ≠ u₃ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, c, d, haC, hbC, hcC, hdC, hab, hcd, hac, had, hbc, hbd⟩ := hw.exists_edges
  obtain ⟨v, hv, hvS⟩ :=
    exists_of_four_notMem (a := a) (b := b) (c := c) (d := d) ({u₁, u₂, u₃} : Set V)
      (ncard_triple_le _ _ _) hab.1.ne hac had hbc hbd hcd.1.ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvS
  refine ⟨v, ?_, ?_, hvS.1, hvS.2.1, hvS.2.2⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact haC
    · exact hbC
    · exact hcC
    · exact hdC
  · rcases hv with rfl | rfl | rfl | rfl
    · exact (hab.2.1 w hwY).symm
    · exact (hab.2.2 w hwY).symm
    · exact (hcd.2.1 w hwY).symm
    · exact (hcd.2.2 w hwY).symm

/-- Every vertex of the hub of a wheel has a neighbour in `V(C) \ {z, x₀, x₁}`. -/
theorem hub_exists_nbr_rim_minus [Finite V] (hw : IsWheel G C Y) {w : V} (hwY : w ∈ Y) :
    ∃ a ∈ ({v : V | v ∈ C} \ ({z, x₀, x₁} : Set V)), G.Adj w a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v, hvC, hadj, h1, h2, h3⟩ := exists_hub_nbr_outside hw hwY z x₀ x₁
  exact ⟨v, mem_rim_minus.mpr ⟨hvC, h1, h2, h3⟩, hadj⟩

/-! ## 9. Kites: constructors and projections -/

/-- Constructor for `IsKite` from its component fields. -/
private theorem isKite_mk (hw : IsWheel G C Y) (hyY : y ∉ Y) (hyC : y ∉ C)
    (hync : ¬ VertexComplete G y Y)
    (hfour : 4 ≤ {v : V | v ∈ C ∧ G.Adj y v}.ncard)
    {a b c : V} (hcons : ∃ k : ℕ, [a, b, c] <+: C.rotate k)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hyc : G.Adj y c)
    (haY : VertexComplete G a Y) (hbY : VertexComplete G b Y) (hcY : VertexComplete G c Y) :
    IsKite G C Y y :=
  ⟨hw, hyY, hyC, hync, hfour, a, b, c, hcons, hya, hyb, hyc, haY, hbY, hcY⟩

/-- Let `(C, Y)` be a wheel and `y` a vertex off `Y ∪ C` that is not `Y`-complete. If `y` is
adjacent to three consecutive `Y`-complete rim vertices `a, b, c` and to a fourth rim vertex `d`,
then `y` is a kite. -/
theorem isKite_of_triple_and_fourth [Finite V] (hw : IsWheel G C Y) (hyY : y ∉ Y) (hyC : y ∉ C)
    (hync : ¬ VertexComplete G y Y)
    {a b c d : V} (hcons : ∃ k : ℕ, [a, b, c] <+: C.rotate k)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hyc : G.Adj y c)
    (haY : VertexComplete G a Y) (hbY : VertexComplete G b Y) (hcY : VertexComplete G c Y)
    (hdC : d ∈ C) (hyd : G.Adj y d) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    IsKite G C Y y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨haC, hbC, hcC, hac, -, -, hba, hbc, -⟩ := hole_triple (wheel_isHoleList hw) hcons
  have hab : a ≠ b := hba.ne'
  have hbcne : b ≠ c := hbc.ne
  refine isKite_mk hw hyY hyC hync ?_ hcons hya hyb hyc haY hbY hcY
  have hsub : ({a, b, c, d} : Set V) ⊆ {v : V | v ∈ C ∧ G.Adj y v} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨haC, hya⟩
    · exact ⟨hbC, hyb⟩
    · exact ⟨hcC, hyc⟩
    · exact ⟨hdC, hyd⟩
  have h4 : ({a, b, c, d} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, Ne.symm hda]),
      Set.ncard_insert_of_notMem (by simp [hbcne, Ne.symm hdb]),
      Set.ncard_insert_of_notMem (by simp [Ne.symm hdc]), Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- The wheel underlying a kite. -/
private theorem kite_isWheel (h : IsKite G C Y y) : IsWheel G C Y := h.isWheel

/-- A kite is not in the hub. -/
theorem kite_notMem_hub (h : IsKite G C Y y) : y ∉ Y := h.notMem_hub

/-- A kite is not on the rim. -/
theorem kite_notMem_rim (h : IsKite G C Y y) : y ∉ C := h.notMem_rim

/-- A kite is not complete to the hub. -/
theorem kite_not_vertexComplete (h : IsKite G C Y y) : ¬ VertexComplete G y Y :=
  h.not_vertexComplete

/-- A kite has at least four neighbours on the rim. -/
private theorem kite_four_le_ncard (h : IsKite G C Y y) :
    4 ≤ {v : V | v ∈ C ∧ G.Adj y v}.ncard := h.four_le_ncard

/-- A kite is adjacent to three consecutive `Y`-complete rim vertices. -/
private theorem kite_exists_triple (h : IsKite G C Y y) :
    ∃ a b c : V, (∃ k : ℕ, [a, b, c] <+: C.rotate k) ∧
      G.Adj y a ∧ G.Adj y b ∧ G.Adj y c ∧
      VertexComplete G a Y ∧ VertexComplete G b Y ∧ VertexComplete G c Y := h.exists_consecutive

/-- A kite `y` has a rim vertex `w` with rim neighbours `x₀, x₁` such that `x₀, w, x₁` are
`Y`-complete and adjacent to `y`. -/
theorem kite_spec [Finite V] (h : IsKite G C Y y) :
    ∃ x₀ w x₁ : V, w ∈ C ∧ IsRimNeighbours G C w x₀ x₁ ∧
      VertexComplete G x₀ Y ∧ VertexComplete G w Y ∧ VertexComplete G x₁ Y ∧
      G.Adj y x₀ ∧ G.Adj y w ∧ G.Adj y x₁ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, c, hcons, hya, hyb, hyc, haY, hbY, hcY⟩ := kite_exists_triple h
  obtain ⟨haC, hbC, hcC, hnb⟩ := hole_triple (wheel_isHoleList (kite_isWheel h)) hcons
  exact ⟨a, b, c, hbC, hnb, haY, hbY, hcY, hya, hyb, hyc⟩

/-- A kite has a neighbour on the rim different from any three given vertices, since it has at least
four rim neighbours. -/
theorem kite_exists_nbr_outside [Finite V] (h : IsKite G C Y y) (u₁ u₂ u₃ : V) :
    ∃ v ∈ C, G.Adj y v ∧ v ≠ u₁ ∧ v ≠ u₂ ∧ v ≠ u₃ := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  have hsub : {v : V | v ∈ C ∧ G.Adj y v} ⊆ ({u₁, u₂, u₃} : Set V) := by
    intro v hv
    by_contra hvS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvS
    exact hcon ⟨v, hv.1, hv.2, hvS.1, hvS.2.1, hvS.2.2⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 := ncard_triple_le u₁ u₂ u₃
  have h4 := kite_four_le_ncard h
  omega

/-! ## 10. Tails: constructors and projections -/

/-- Build a tail from its clauses: `z` on the rim with rim neighbours `x₀, x₁`, a path `T` from `z`
back to the rim avoiding `x₀, x₁`, with `x₀, z, x₁` and some rim edge away from them `Y`-complete,
with the second vertex of `T` adjacent to `x₀` and `x₁`, and no interior vertex of `T` in `Y` or
`Y`-complete. -/
theorem isTail_mk (hw : IsWheel G C Y) (hz : z ∈ C)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hend : ∃ w : V, IsPathFrom G T z w ∧ w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁)
    (hc0 : VertexComplete G x₀ Y) (hcz : VertexComplete G z Y)
    (hc1 : VertexComplete G x₁ Y)
    (hedge : ∃ u v : V, u ∈ C ∧ v ∈ C ∧
      (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧ (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧ EdgeComplete G Y u v)
    (hshape : ∃ (u : V) (R : List V), T = z :: u :: R ∧ G.Adj u x₀ ∧ G.Adj u x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) :
    IsTail G C Y z x₀ x₁ T :=
  ⟨hw, hz, hnb, havoid, hend, ⟨⟨hc0, hcz, hc1⟩, hedge⟩, hshape, hint⟩

/-- A tail is taken with respect to a wheel. -/
theorem tail_isWheel (h : IsTail G C Y z x₀ x₁ T) : IsWheel G C Y := h.isWheel

/-- The start `z` of a tail lies on the rim. -/
theorem tail_mem_rim (h : IsTail G C Y z x₀ x₁ T) : z ∈ C := h.mem

/-- The vertices `x₀` and `x₁` are the two rim neighbours of `z`. -/
theorem tail_rimNeighbours (h : IsTail G C Y z x₀ x₁ T) : IsRimNeighbours G C z x₀ x₁ :=
  h.rim_neighbours

/-- A tail avoids both rim neighbours `x₀` and `x₁` of `z`. -/
theorem tail_avoids (h : IsTail G C Y z x₀ x₁ T) : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁ := h.ne_of_mem

/-- A tail is a path from `z` to another rim vertex outside `{z, x₀, x₁}`. -/
theorem tail_exists_end (h : IsTail G C Y z x₀ x₁ T) :
    ∃ w : V, IsPathFrom G T z w ∧ w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁ := h.exists_end

/-- The start `z` and its two rim neighbours `x₀, x₁` are all `Y`-complete. -/
theorem tail_complete_triple (h : IsTail G C Y z x₀ x₁ T) :
    VertexComplete G x₀ Y ∧ VertexComplete G z Y ∧ VertexComplete G x₁ Y := h.complete.1

/-- For a tail at `z`, the rim has a `Y`-complete edge avoiding `x₀`, `z` and `x₁`. -/
theorem tail_exists_yEdge (h : IsTail G C Y z x₀ x₁ T) :
    ∃ u v : V, u ∈ C ∧ v ∈ C ∧
      (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧ (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧
      EdgeComplete G Y u v := h.complete.2

/-- The second vertex of a tail is adjacent to both `x₀` and `x₁`. -/
private theorem tail_shape (h : IsTail G C Y z x₀ x₁ T) :
    ∃ (u : V) (R : List V), T = z :: u :: R ∧ G.Adj u x₀ ∧ G.Adj u x₁ := h.exists_second

/-- No internal vertex of a tail lies in `Y` or is `Y`-complete. -/
theorem tail_interior (h : IsTail G C Y z x₀ x₁ T) :
    ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y := h.interior_notMem

/-- A tail is a path. -/
theorem tail_isPathList (h : IsTail G C Y z x₀ x₁ T) : IsPathList G T :=
  open scoped Classical in
  (tail_exists_end h).choose_spec.1.1

/-- The second vertex `u` of a tail at `z` is an interior vertex of the tail, is off the rim, lies
outside `Y`, is not `Y`-complete, and is adjacent to `z`, `x₀` and `x₁`. -/
theorem tail_snd_spec [Finite V] (h : IsTail G C Y z x₀ x₁ T) :
    ∃ (u : V) (R : List V), T = z :: u :: R ∧ R ≠ [] ∧
      G.Adj z u ∧ G.Adj u x₀ ∧ G.Adj u x₁ ∧
      u ∉ C ∧ u ≠ z ∧ u ≠ x₀ ∧ u ≠ x₁ ∧
      u ∈ interior T ∧ u ∉ Y ∧ ¬ VertexComplete G u Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, R, hTeq, hux₀, hux₁⟩ := tail_shape h
  obtain ⟨w, hpath, hwC, hwz, hwx₀, hwx₁⟩ := tail_exists_end h
  obtain ⟨-, -, -, -, -, hzonly⟩ := tail_rimNeighbours h
  have havoid := tail_avoids h
  have hint := tail_interior h
  subst hTeq
  have hmemu : u ∈ (z :: u :: R) := by simp
  obtain ⟨hu0, hu1⟩ := havoid u hmemu
  have hzu : G.Adj z u := by
    have h0 : (0 : ℕ) + 1 < (z :: u :: R).length := by simp
    have hadj := path_adj_succ hpath.1 h0
    simpa using hadj
  have huC : u ∉ C := by
    intro huC
    rcases hzonly u huC hzu with he | he
    · exact hu0 he
    · exact hu1 he
  have huz : u ≠ z := by
    have hnd : (z :: u :: R).Nodup := path_nodup hpath.1
    exact Ne.symm (List.ne_of_not_mem_cons (List.nodup_cons.mp hnd).1)
  have hRne : R ≠ [] := by
    rintro rfl
    have hlast : ([z, u] : List V).getLast? = some w := hpath.2.2
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    exact huC (hlast ▸ hwC)
  have huw : u ≠ w := by
    rintro rfl
    exact huC hwC
  have huint : u ∈ interior (z :: u :: R) :=
    (mem_interior_iff_of_pathFrom hpath).mpr ⟨hmemu, huz, huw⟩
  obtain ⟨huY, hunc⟩ := hint u huint
  exact ⟨u, R, rfl, hRne, hzu, hux₀, hux₁, huC, huz, hu0, hu1, huint, huY, hunc⟩

/-- Every vertex of a tail other than its two ends lies outside `Y` and is not `Y`-complete. -/
theorem tail_notYComplete_of_mem (h : IsTail G C Y z x₀ x₁ T) {w : V}
    (hend : IsPathFrom G T z w) {v : V} (hv : v ∈ T) (hvz : v ≠ z) (hvw : v ≠ w) :
    v ∉ Y ∧ ¬ VertexComplete G v Y :=
  open scoped Classical in
  tail_interior h v ((mem_interior_iff_of_pathFrom hend).mpr ⟨hv, hvz, hvw⟩)

/-! ## 11. Turning a tail into a wheel system -/

/-- On a hole through `z` with rim neighbours `x 0, x 1`, the set `V(C) \ {z, x 0, x 1}` lies in the
set `A₁` of the wheel system `x 0, x 1`. -/
theorem rim_minus_subset_wheelSystemA [Finite V] (hC : IsHoleList G C) (hlen : 5 ≤ C.length)
    (hz : z ∈ C)
    (x : ℕ → V) (hnb : IsRimNeighbours G C z (x 0) (x 1)) :
    ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) ⊆
      wheelSystemA G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1 := by
  classical
  have := Fintype.ofFinite V
  refine A₀_subset_wheelSystemA (isFrame_rim_minus hC hz hnb) ?_
  intro v hv hvc
  refine no_pair_complete_rim_minus hC hlen hz hnb v hv ?_
  intro u hu
  refine hvc u ?_
  rw [wheelSystemX_one]
  exact hu

/-- Let `T` be a tail at `z` with rim neighbours `x₀ = x 0` and `x₁ = x 1`, and let `u` be its
second vertex. Then `u` is off the rim, outside `Y` and not `Y`-complete, the set `V(C) \ {z, x 0, x
1}` is a frame at `z` with wheel system `x 0, x 1`, the set `Y ∪ {u}` is a nonempty anticonnected
hub for it, and every vertex of `Y` has a neighbour in that frame. -/
theorem exists_wheelSystem_of_tail [Finite V] (h : IsTail G C Y z x₀ x₁ T) (x : ℕ → V)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) :
    ∃ u : V, (∃ R : List V, T = z :: u :: R) ∧
      u ∉ C ∧ u ∉ Y ∧ ¬ VertexComplete G u Y ∧
      IsFrame G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) ∧
      IsWheelSystem G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1 ∧
      (Y ∪ ({u} : Set V)).Nonempty ∧
      AnticonnectedSet G (Y ∪ ({u} : Set V)) ∧
      VertexComplete G z (Y ∪ ({u} : Set V)) ∧
      (∀ i ≤ 1, VertexComplete G (x i) (Y ∪ ({u} : Set V))) ∧
      (∀ w ∈ Y ∪ ({u} : Set V),
        w ∉ ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) ∧ w ≠ z ∧ ∀ i ≤ 1, w ≠ x i) ∧
      (∀ w ∈ Y, ∃ a ∈ ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)), G.Adj w a) := by
  classical
  have := Fintype.ofFinite V
  have hw := tail_isWheel h
  have hC := wheel_isHoleList hw
  have hlen5 : 5 ≤ C.length := by have := wheel_six_le_length hw; omega
  have hz := tail_mem_rim h
  have hnb := tail_rimNeighbours h
  have ⟨_, hx0C, hx1C, _⟩ := hnb
  have hnb' : IsRimNeighbours G C z (x 0) (x 1) := by rw [hx0, hx1]; exact hnb
  obtain ⟨hc0, hcz, hc1⟩ := tail_complete_triple h
  obtain ⟨u, R, hTeq, -, hzu, hu0, hu1, huC, huz, hux0, hux1, -, huY, hunc⟩ :=
    tail_snd_spec h
  have hnotC : ∀ w : V, w ∈ Y ∪ ({u} : Set V) → w ∉ C := by
    rintro w (hwY | hwy)
    · exact fun hwC => wheel_rim_notMem_hub hw w hwC hwY
    · rw [Set.mem_singleton_iff] at hwy
      subst hwy
      exact huC
  refine ⟨u, ⟨R, hTeq⟩, huC, huY, hunc,
    isFrame_rim_minus hC hz hnb', isWheelSystem_rim_pair hC hlen5 hz x hnb',
    ⟨u, Or.inr rfl⟩,
    anticonnectedSet_union_singleton (wheel_hub_anticonnected hw) hunc,
    vertexComplete_union_singleton hcz hzu, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · rw [hx0]; exact vertexComplete_union_singleton hc0 hu0.symm
    · rw [hx1]; exact vertexComplete_union_singleton hc1 hu1.symm
  · intro w hwm
    have hwC := hnotC w hwm
    refine ⟨fun hm => hwC (mem_rim_minus.mp hm).1, ?_, ?_⟩
    · rintro rfl; exact hwC hz
    · intro i hi
      interval_cases i
      · rw [hx0]; rintro rfl; exact hwC hx0C
      · rw [hx1]; rintro rfl; exact hwC hx1C
  · intro w hwY
    obtain ⟨a, ham, hadj⟩ := hub_exists_nbr_rim_minus (z := z) (x₀ := x 0) (x₁ := x 1) hw hwY
    exact ⟨a, ham, hadj⟩

/-! ## 12. Congruence and basic properties of wheel systems

The sets `Xᵢ` and `Aᵢ` of a wheel system depend only on the first `i + 1` entries of the sequence,
which allows truncating and extending a wheel system without changing earlier sets. -/

/-- The set `Xᵢ` of a wheel system depends only on its first `i + 1` terms. -/
theorem wheelSystemX_congr [Finite V] {x x' : ℕ → V} {i : ℕ} (h : ∀ j ≤ i, x j = x' j) :
    wheelSystemX x i = wheelSystemX x' i := by
  classical
  have := Fintype.ofFinite V
  ext v
  simp only [mem_wheelSystemX]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, h j hj⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (h j hj).symm⟩

/-- The set `Aᵢ` of a wheel system depends only on its first `i + 1` terms. -/
theorem wheelSystemA_congr [Finite V] {x x' : ℕ → V} {i : ℕ} {w : V} {A₀ : Set V}
    (h : ∀ j ≤ i, x j = x' j) :
    wheelSystemA G w A₀ x i = wheelSystemA G w A₀ x' i := by
  classical
  have := Fintype.ofFinite V
  simp only [wheelSystemA, wheelSystemX_congr h]

/-- The last vertex of a wheel system with hub `Y` is not in `Y`. Otherwise it would be complete to
all earlier terms, which a wheel system forbids. -/
theorem hub_last_notMem [Finite V] {w : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {Y : Set V}
    (hhub : IsHubForWheelSystem G w A₀ x (n + 1) Y) : x (n + 1) ∉ Y := by
  classical
  have := Fintype.ofFinite V
  intro hmem
  refine hhub.isWheelSystem.not_vertexComplete (n + 1) (by omega) (le_refl _) ?_
  intro c hc
  obtain ⟨j, hj, rfl⟩ := mem_wheelSystemX.mp hc
  exact ((hhub.vertexComplete_lt j (by omega)) (x (n + 1)) hmem).symm

/-- The vertices of a wheel system are pairwise distinct, so the last one differs from every
earlier one. -/
theorem hub_last_ne {w : V} {A₀ : Set V} {x : ℕ → V} {n i : ℕ} {Y : Set V}
    (hhub : IsHubForWheelSystem G w A₀ x (n + 1) Y) (hi : i ≤ n) : x (n + 1) ≠ x i := by
  intro he
  have := hhub.isWheelSystem.inj (n + 1) (le_refl _) i (by omega) he
  omega

/-- No vertex of `A₀` is `X_t`-complete in a wheel system of height `t`. -/
private theorem no_wheelSystemX_complete_A₀ [Finite V] {w : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
    (hws : IsWheelSystem G w A₀ x n) :
    ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x n) := by
  classical
  have := Fintype.ofFinite V
  intro v hv hvc
  rcases eq_or_lt_of_le hws.one_le with hn | hn
  · -- `n = 1`: condition 1
    have hn1 : n = 1 := hn.symm
    subst hn1
    refine hws.start.2.2 v hv ?_
    rw [← wheelSystemX_one x]
    exact hvc
  · -- `n ≥ 2`: condition 2 at `i = n`
    obtain ⟨B, hA₀B, -, -, -, hBX⟩ := hws.exists_connectedSet n (by omega) (le_refl n)
    exact hBX v (hA₀B hv)
      (vertexComplete_wheelSystemX_mono (by omega) hvc)

/-- For a wheel system of height `t` with respect to a frame `(w, A₀)`, the set `A₀` lies in `A_t`.
-/
theorem A₀_subset_wheelSystemA_of_wheelSystem [Finite V] {w : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
    (hframe : IsFrame G w A₀) (hws : IsWheelSystem G w A₀ x n) :
    A₀ ⊆ wheelSystemA G w A₀ x n :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  A₀_subset_wheelSystemA hframe (no_wheelSystemX_complete_A₀ hws)

end PaperLib.PerfectGraph
