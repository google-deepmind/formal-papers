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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Long holes and long antiholes

A graph of the class `F₁₀` does not contain both a hole of length at least six and an antihole of
length at least six. It is one of the main steps of the proof of the strong perfect graph theorem.

## Main results

* `not_long_hole_and_long_antihole`: not both

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.5)
-/

public section

/-! ## Helper lemmas -/

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A singleton is anticonnected. -/
private theorem anticonn_singleton (G : SimpleGraph V) (v : V) :
    AnticonnectedSet G ({v} : Set V) := by
  intro p q
  exact (Subtype.ext (p.2.trans q.2.symm) ▸ SimpleGraph.Reachable.refl p)

/-- The first three elements of a list of length at least three form a prefix. -/
private theorem prefix_three {α : Type*} (l : List α) (h : 3 ≤ l.length) :
    [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega)] <+: l := by
  match l, h with
  | a :: b :: c :: t, _ => exact ⟨t, rfl⟩

/-- The mod-free reading of hole adjacency. -/
private theorem hole_adj_index {G : SimpleGraph V} {cl : List V} (hc : IsHoleList G cl)
    {i j : ℕ} (hi : i < cl.length) (hj : j < cl.length)
    (h : G.Adj ((cl)[i]'hi) ((cl)[j]'hj)) :
    j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = cl.length - 1) ∨ (j = 0 ∧ i = cl.length - 1) := by
  have hres := (hc.adj_iff hi hj).mp h
  have e1 : (i + 1) % cl.length = if i + 1 = cl.length then 0 else i + 1 := by
    by_cases h' : i + 1 = cl.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  have e2 : (j + 1) % cl.length = if j + 1 = cl.length then 0 else j + 1 := by
    by_cases h' : j + 1 = cl.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at hres
  split_ifs at hres <;> omega

/-- `F₁₀`'s clause, in index form: no vertex has three cyclically consecutive
neighbours on a hole of length at least six. -/
private theorem no_three {G : SimpleGraph V}
    (hG10 : ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
          G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    {C : List V} (hC : IsHoleList G C) (hm : 6 ≤ C.length) (v : V) (p : ℕ) (hp : p < C.length)
    (h0 : G.Adj v (C[p]'hp))
    (h1 : G.Adj v (C[(p + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (h2 : G.Adj v (C[(p + 2) % C.length]'(Nat.mod_lt _ (by omega)))) : False := by
  have hlr : (C.rotate p).length = C.length := by simp
  have h3 : 3 ≤ (C.rotate p).length := by rw [hlr]; omega
  have hpre := prefix_three (C.rotate p) h3
  have e0 : (C.rotate p)[0]'(by omega) = C[p]'hp := by
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hp]
  have e1 : (C.rotate p)[1]'(by omega) = C[(p + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [List.getElem_rotate]
    congr 1
    rw [Nat.add_comm]
  have e2 : (C.rotate p)[2]'(by omega) = C[(p + 2) % C.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [List.getElem_rotate]
    congr 1
    rw [Nat.add_comm]
  rw [e0, e1, e2] at hpre
  exact hG10 C hC hm ⟨v, _, _, _, ⟨p, hpre⟩, h0, h1, h2⟩

/-- The vertex form: no path `x-y-z` inside the hole has all three vertices adjacent to `v`. -/
private theorem no_three_v {G : SimpleGraph V}
    (hG10 : ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
          G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    {C : List V} (hC : IsHoleList G C) (hm : 6 ≤ C.length) {v x y z : V}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  set m := C.length with hmdef
  have h4 : 4 ≤ m := hC.1
  have r1 := hole_adj_index hC hi hj hxy
  have r2 := hole_adj_index hC hj hk hyz
  have hik : i ≠ k := by rintro rfl; exact hxz rfl
  set pj : ℕ := if j = 0 then m - 1 else j - 1 with hpj
  have hpjlt : pj < m := by rw [hpj]; split_ifs <;> omega
  have hstep1 : (pj + 1) % m = j := by
    rw [hpj]
    split_ifs with h
    · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
  have hstep2 : (pj + 2) % m = if j + 1 = m then 0 else j + 1 := by
    rw [hpj]
    split_ifs with h1 h2 h2
    · omega
    · subst h1
      have hadd : m - 1 + 2 = m + 1 := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hadd : j - 1 + 2 = j + 1 := by omega
      rw [hadd, h2, Nat.mod_self]
    · have hadd : j - 1 + 2 = j + 1 := by omega
      rw [hadd, Nat.mod_eq_of_lt (by omega)]
  have key : (i = pj ∧ k = (if j + 1 = m then 0 else j + 1)) ∨
      (k = pj ∧ i = (if j + 1 = m then 0 else j + 1)) := by
    rw [hpj]
    split_ifs <;> omega
  rcases key with ⟨rfl, hk2⟩ | ⟨rfl, hi2⟩
  · refine no_three hG10 hC hm v pj hpjlt hvx ?_ ?_
    · simpa only [← hmdef, hstep1] using hvy
    · simpa only [← hmdef, hstep2, ← hk2] using hvz
  · refine no_three hG10 hC hm v pj hpjlt hvz ?_ ?_
    · simpa only [← hmdef, hstep1] using hvy
    · simpa only [← hmdef, hstep2, ← hi2] using hvx

/-- A vertex off a long hole either has an independent neighbourhood on it or has exactly two
adjacent neighbours on it. -/
private theorem indep_or_two [Finite V] {G : SimpleGraph V} (hberge : IsBerge G)
    (hnowheel : ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y)
    (hG10 : ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
          G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    {C : List V} (hC : IsHoleList G C) (hm : 6 ≤ C.length) {v : V} (hv : v ∉ C) :
    (∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y)
      ∨ (∃ a b : V, {w : V | w ∈ C ∧ G.Adj v w} = {a, b} ∧ a ≠ b ∧ G.Adj a b) := by
  classical
  have hvc : ∀ w ∈ C, w ∉ ({v} : Set V) := by
    intro w hw hwv
    rw [Set.mem_singleton_iff] at hwv
    exact hv (hwv ▸ hw)
  have hVC : ∀ w : V, VertexComplete G w ({v} : Set V) ↔ G.Adj w v := by
    intro w
    constructor
    · intro h; exact h v rfl
    · intro h x hx; rw [Set.mem_singleton_iff] at hx; exact hx ▸ h
  have key := (completeEdge_parity G hberge ({v} : Set V)
      (anticonn_singleton G v) C hvc).2 hC
  rcases key with heven | ⟨a, b, hset, hab, hadjab⟩
  · left
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hvx, hvy, hxy⟩ := hcon
    set completeEdgeSet : Set (Sym2 V) :=
      {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G ({v} : Set V) u w} with hXed
    have hmemxy : s(x, y) ∈ completeEdgeSet :=
      ⟨x, hx, y, hy, rfl, hxy, (hVC x).mpr hvx.symm, (hVC y).mpr hvy.symm⟩
    have hpos : 0 < completeEdgeSet.ncard := by
      rw [Set.ncard_pos (Set.toFinite _)]
      exact ⟨_, hmemxy⟩
    have h1lt : 1 < completeEdgeSet.ncard := by
      rcases heven with ⟨t, ht⟩
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1lt
    obtain ⟨a, ha, b, hb, rfl, hEab⟩ := he₁
    obtain ⟨c, hc, d, hd, rfl, hEcd⟩ := he₂
    have hva : G.Adj v a := ((hVC a).mp hEab.2.1).symm
    have hvb : G.Adj v b := ((hVC b).mp hEab.2.2).symm
    have hvc' : G.Adj v c := ((hVC c).mp hEcd.2.1).symm
    have hvd : G.Adj v d := ((hVC d).mp hEcd.2.2).symm
    have hac : a ≠ c := by
      rintro rfl
      have hbd : b ≠ d := by rintro rfl; exact hne rfl
      exact no_three_v hG10 hC hm hb ha hd hEab.1.symm hEcd.1 hbd hvb hva hvd
    have had : a ≠ d := by
      rintro rfl
      have hbc : b ≠ c := by rintro rfl; exact hne (Sym2.eq_swap)
      exact no_three_v hG10 hC hm hb ha hc hEab.1.symm hEcd.1.symm hbc hvb hva hvc'
    have hbc : b ≠ c := by
      rintro rfl
      have had' : a ≠ d := by rintro rfl; exact hne (Sym2.eq_swap)
      exact no_three_v hG10 hC hm ha hb hd hEab.1 hEcd.1 had' hva hvb hvd
    have hbd : b ≠ d := by
      rintro rfl
      have hac' : a ≠ c := by rintro rfl; exact hne rfl
      exact no_three_v hG10 hC hm ha hb hc hEab.1 hEcd.1.symm hac' hva hvb hvc'
    exact hnowheel ⟨C, ({v} : Set V), hC, hm, ⟨v, rfl⟩, anticonn_singleton G v, hvc,
      ⟨a, b, c, d, ha, hb, hc, hd, hEab, hEcd, hac, had, hbc, hbd⟩⟩
  · right
    refine ⟨a, b, ?_, hab, hadjab⟩
    rw [← hset]
    ext w
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    rw [hVC w]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-! ## Counting -/

/-- The set of positions of `C` occupied by a neighbour of `v`. -/
private noncomputable def nbrIdx (G : SimpleGraph V) (v : V) (C : List V) : Finset ℕ :=
  @Finset.filter ℕ (fun i => ∃ h : i < C.length, G.Adj v (C[i]'h)) (Classical.decPred _)
    (Finset.range C.length)

/-- Membership in `nbrIdx G v C` means the position is in range and holds a neighbour of `v`. -/
private theorem mem_nbrIdx {G : SimpleGraph V} {v : V} {C : List V} {i : ℕ} :
    i ∈ nbrIdx G v C ↔ ∃ h : i < C.length, G.Adj v (C[i]'h) := by
  simp only [nbrIdx, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Every position in `nbrIdx G v C` lies below `C.length`. -/
private theorem nbrIdx_subset {G : SimpleGraph V} {v : V} {C : List V} :
    nbrIdx G v C ⊆ Finset.range C.length := by
  intro i hi
  exact Finset.mem_range.mpr (mem_nbrIdx.mp hi).1

/-- The number of neighbours of `v` inside a `Finset` of vertices. -/
private noncomputable def nbrCount (G : SimpleGraph V) (v : V) (X : Finset V) : ℕ :=
  (@Finset.filter V (fun y => G.Adj v y) (Classical.decPred _) X).card

/-- Membership in the neighbour filter of `v` inside `X`. -/
private theorem mem_nbrFilter {G : SimpleGraph V} {v : V} {X : Finset V} {y : V} :
    y ∈ (@Finset.filter V (fun y => G.Adj v y) (Classical.decPred _) X) ↔ y ∈ X ∧ G.Adj v y := by
  simp only [Finset.mem_filter]

/-- On a duplicate-free list `C`, the neighbour count equals the number of neighbour indices. -/
private theorem nbrCount_eq_card_nbrIdx [DecidableEq V] (G : SimpleGraph V) (v : V) {C : List V}
    (hnd : C.Nodup) :
    nbrCount G v C.toFinset = (nbrIdx G v C).card := by
  unfold nbrCount
  refine (Finset.card_bij (fun (i : ℕ) (hi : i ∈ nbrIdx G v C) => C[i]'((mem_nbrIdx.mp hi).1))
    ?_ ?_ ?_).symm
  · intro a ha
    exact mem_nbrFilter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (mem_nbrIdx.mp ha).2⟩
  · intro a ha b hb hab
    exact (List.Nodup.getElem_inj_iff hnd).mp hab
  · intro b hb
    obtain ⟨hbC, hadj⟩ := mem_nbrFilter.mp hb
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem (List.mem_toFinset.mp hbC)
    exact ⟨k, mem_nbrIdx.mpr ⟨hk, by rw [hkb]; exact hadj⟩, hkb⟩

/-- The successor map on positions of a cycle of length `m`. -/
private def shiftm (m i : ℕ) : ℕ := (i + 1) % m

/-- The cyclic shift `shiftm m i` stays below `m` when `0 < m`. -/
private theorem shiftm_lt {m : ℕ} (hm : 0 < m) (i : ℕ) : shiftm m i < m :=
  Nat.mod_lt _ hm

/-- The cyclic shift `shiftm m` is injective on indices below `m`. -/
private theorem shiftm_inj {m : ℕ} {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : shiftm m i = shiftm m j) : i = j := by
  unfold shiftm at h
  have e1 : (i + 1) % m = if i + 1 = m then 0 else i + 1 := by
    by_cases h' : i + 1 = m
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  have e2 : (j + 1) % m = if j + 1 = m then 0 else j + 1 := by
    by_cases h' : j + 1 = m
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at h
  split_ifs at h <;> omega

/-- If no two neighbours of `v` on the hole `C` are adjacent, the neighbour positions and
their shifts are disjoint. -/
private theorem shift_disjoint {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {v : V}
    (hindep : ∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y) :
    Disjoint (nbrIdx G v C) ((nbrIdx G v C).image (shiftm C.length)) := by
  have h4 : 4 ≤ C.length := hC.1
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj'
  obtain ⟨hilt, hvi⟩ := mem_nbrIdx.mp hi
  obtain ⟨hjlt, hvj⟩ := mem_nbrIdx.mp hj
  refine hindep _ (List.getElem_mem hilt) _ (List.getElem_mem hjlt) hvi hvj ?_
  exact (hC.adj_iff hilt hjlt).mpr (Or.inl hij.symm)

/-- A vertex with an independent neighbourhood on `C` has at most half the vertices of `C` as
neighbours. -/
private theorem two_card_le {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {v : V}
    (hindep : ∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y) :
    2 * (nbrIdx G v C).card ≤ C.length := by
  have h4 : 4 ≤ C.length := hC.1
  have himg : ((nbrIdx G v C).image (shiftm C.length)).card = (nbrIdx G v C).card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    exact shiftm_inj (mem_nbrIdx.mp ha).1 (mem_nbrIdx.mp hb).1 hab
  have hsub : nbrIdx G v C ∪ (nbrIdx G v C).image (shiftm C.length) ⊆ Finset.range C.length := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact nbrIdx_subset h
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (shiftm_lt (by omega) k)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (shift_disjoint hC hindep), himg,
    Finset.card_range] at hcard
  omega

/-- In the equality case, the neighbour positions and their shifts cover every position. -/
private theorem shift_cover {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {v : V}
    (hindep : ∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y)
    (heq : 2 * (nbrIdx G v C).card = C.length) :
    nbrIdx G v C ∪ (nbrIdx G v C).image (shiftm C.length) = Finset.range C.length := by
  have h4 : 4 ≤ C.length := hC.1
  have himg : ((nbrIdx G v C).image (shiftm C.length)).card = (nbrIdx G v C).card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    exact shiftm_inj (mem_nbrIdx.mp ha).1 (mem_nbrIdx.mp hb).1 hab
  have hsub : nbrIdx G v C ∪ (nbrIdx G v C).image (shiftm C.length) ⊆ Finset.range C.length := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact nbrIdx_subset h
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (shiftm_lt (by omega) k)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_union_of_disjoint (shift_disjoint hC hindep), himg, Finset.card_range]
  omega

/-- The covering statement in vertex form: in the equality case, of two adjacent vertices of
`C` at least one is a neighbour of `v`. -/
private theorem cover_of_eq {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {v : V}
    (hindep : ∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y)
    (heq : 2 * (nbrIdx G v C).card = C.length)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y) :
    G.Adj v x ∨ G.Adj v y := by
  have h4 : 4 ≤ C.length := hC.1
  have hcov := shift_cover hC hindep heq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hrel := (hC.adj_iff hi hj).mp hxy
  have main : ∀ (p q : ℕ) (hp : p < C.length) (hq : q < C.length), q = (p + 1) % C.length →
      G.Adj v (C[p]'hp) ∨ G.Adj v (C[q]'hq) := by
    intro p q hp hq hpq
    have hqmem : q ∈ Finset.range C.length := Finset.mem_range.mpr hq
    rw [← hcov] at hqmem
    rcases Finset.mem_union.mp hqmem with h | h
    · exact Or.inr (mem_nbrIdx.mp h).2
    · obtain ⟨k, hk, hkq⟩ := Finset.mem_image.mp h
      have hkp : k = p := shiftm_inj (mem_nbrIdx.mp hk).1 hp (by rw [hkq, hpq]; rfl)
      subst hkp
      exact Or.inl (mem_nbrIdx.mp hk).2
  rcases hrel with h | h
  · exact main i j hi hj h
  · exact (main j i hj hi h).symm

/-! ## Double counting -/

/-- Double counting edges between two finite sets of vertices. -/
private theorem nbrCount_symm (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, nbrCount G x Y = ∑ y ∈ Y, nbrCount G y X := by
  simp only [nbrCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun hh : G.Adj y x => h hh.symm)]

/-- Partitioning `Y` into neighbours of `v`, non-neighbours of `v`, and `{v}` itself. -/
private theorem nbrCount_add_compl [DecidableEq V] (G : SimpleGraph V) (v : V) (Y : Finset V) :
    nbrCount G v Y + nbrCount Gᶜ v Y + (if v ∈ Y then 1 else 0) = Y.card := by
  have hlast : (if v ∈ Y then (1 : ℕ) else 0) = ∑ y ∈ Y, (if y = v then (1 : ℕ) else 0) :=
    (Finset.sum_ite_eq' Y v (fun _ => (1 : ℕ))).symm
  simp only [nbrCount, Finset.card_eq_sum_ones, Finset.sum_filter, hlast,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = v
  · subst hy
    simp [SimpleGraph.irrefl]
  · by_cases hadj : G.Adj v y
    · have : ¬ Gᶜ.Adj v y := fun h => h.2 hadj
      simp [hadj, this, hy]
    · have : Gᶜ.Adj v y := ⟨fun h => hy h.symm, hadj⟩
      simp [hadj, this, hy]

/-- Every vertex of a hole has exactly two neighbours on it. -/
private theorem nbrIdx_hole_card {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {i : ℕ} (hi : i < C.length) : (nbrIdx G (C[i]'hi) C).card = 2 := by
  have h4 : 4 ≤ C.length := hC.1
  set m := C.length with hmdef
  set nx : ℕ := if i + 1 = m then 0 else i + 1 with hnx
  set pv : ℕ := if i = 0 then m - 1 else i - 1 with hpv
  have hnxlt : nx < m := by rw [hnx]; split_ifs <;> omega
  have hpvlt : pv < m := by rw [hpv]; split_ifs <;> omega
  have hne : nx ≠ pv := by rw [hnx, hpv]; split_ifs <;> omega
  have enx : (i + 1) % m = nx := by
    rw [hnx]; split_ifs with h
    · rw [h, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have epv : (pv + 1) % m = i := by
    rw [hpv]; split_ifs with h
    · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hset : nbrIdx G (C[i]'hi) C = ({nx, pv} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      obtain ⟨hjlt, hadj⟩ := mem_nbrIdx.mp hj
      have hres := hole_adj_index hC hi hjlt hadj
      rw [hnx, hpv]
      split_ifs <;> omega
    · intro hj
      rcases hj with rfl | rfl
      · exact mem_nbrIdx.mpr ⟨hnxlt, (hC.adj_iff hi hnxlt).mpr
          (Or.inl (by rw [← hmdef, enx]))⟩
      · exact mem_nbrIdx.mpr ⟨hpvlt, (hC.adj_iff hi hpvlt).mpr
          (Or.inr (by rw [← hmdef, epv]))⟩
  rw [hset, Finset.card_pair hne]

/-- Every vertex on a hole `C` has neighbour count two inside `C.toFinset`. -/
private theorem nbrCount_hole_eq_two [DecidableEq V] {G : SimpleGraph V} {C : List V}
    (hC : IsHoleList G C) {x : V} (hx : x ∈ C) : nbrCount G x C.toFinset = 2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [nbrCount_eq_card_nbrIdx G _ hC.2.1, nbrIdx_hole_card hC hi]

/-! ## The final configuration -/

/-- Alternating adjacencies along four consecutive steps yield the four-vertex pattern. -/
private theorem alternating_four {P : ℕ → Prop} (hstep : ∀ j < 4, P j ↔ ¬ P (j + 1)) :
    (P 0 → ¬ P 1 ∧ P 2 ∧ ¬ P 3 ∧ P 4) ∧ (¬ P 0 → P 1 ∧ ¬ P 2 ∧ P 3 ∧ ¬ P 4) := by
  constructor
  · intro h0
    have h1 : ¬ P 1 := (hstep 0 (by omega)).mp h0
    have h2 : P 2 := by by_contra h; exact h1 ((hstep 1 (by omega)).mpr h)
    have h3 : ¬ P 3 := (hstep 2 (by omega)).mp h2
    have h4 : P 4 := by by_contra h; exact h3 ((hstep 3 (by omega)).mpr h)
    exact ⟨h1, h2, h3, h4⟩
  · intro h0
    have h1 : P 1 := by by_contra h; exact h0 ((hstep 0 (by omega)).mpr h)
    have h2 : ¬ P 2 := (hstep 1 (by omega)).mp h1
    have h3 : P 3 := by by_contra h; exact h2 ((hstep 2 (by omega)).mpr h)
    have h4 : ¬ P 4 := (hstep 3 (by omega)).mp h3
    exact ⟨h1, h2, h3, h4⟩

/-- Alternating adjacencies between a long hole `C` and a disjoint long antihole `D` starting with
an edge `C[0] D[0]` produce a double diamond. -/
private theorem final_config0 {G : SimpleGraph V} {C D : List V}
    (hC : IsHoleList G C) (hD : IsHoleList Gᶜ D)
    (hm : 6 ≤ C.length) (hn : 6 ≤ D.length)
    (hdisj : ∀ x ∈ C, x ∉ D)
    (hP1 : ∀ y ∈ D, ∀ x ∈ C, ∀ x' ∈ C, G.Adj x x' → (G.Adj y x ↔ ¬ G.Adj y x'))
    (hP2 : ∀ x ∈ C, ∀ y ∈ D, ∀ y' ∈ D, Gᶜ.Adj y y' → (G.Adj x y ↔ ¬ G.Adj x y'))
    (h00 : G.Adj (C[0]'(by omega)) (D[0]'(by omega))) :
    ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  let cc : ℕ → V := fun i => C.getD i (C[0]'(by omega))
  let dd : ℕ → V := fun j => D.getD j (D[0]'(by omega))
  have hcceq : ∀ i (h : i < C.length), cc i = C[i]'h := fun i h => List.getD_eq_getElem _ _ h
  have hddeq : ∀ j (h : j < D.length), dd j = D[j]'h := fun j h => List.getD_eq_getElem _ _ h
  have hccmem : ∀ i, i < C.length → cc i ∈ C := fun i h => hcceq i h ▸ List.getElem_mem h
  have hddmem : ∀ j, j < D.length → dd j ∈ D := fun j h => hddeq j h ▸ List.getElem_mem h
  have hccne : ∀ i j, i < C.length → j < C.length → i ≠ j → cc i ≠ cc j := fun i j hi hj hij => by
    rw [hcceq i hi, hcceq j hj]; exact hole_ne_of_ne_index hC hi hj hij
  have hddne : ∀ i j, i < D.length → j < D.length → i ≠ j → dd i ≠ dd j := fun i j hi hj hij => by
    rw [hddeq i hi, hddeq j hj]; exact hole_ne_of_ne_index hD hi hj hij
  have hCedge : ∀ i, i + 1 < C.length → G.Adj (cc i) (cc (i + 1)) := fun i hi => by
    rw [hcceq i (by omega), hcceq (i + 1) hi]; exact hole_adj_succ hC hi
  have hDedge : ∀ j, j + 1 < D.length → Gᶜ.Adj (dd j) (dd (j + 1)) := fun j hj => by
    rw [hddeq j (by omega), hddeq (j + 1) hj]; exact hole_adj_succ hD hj
  have hCnon : ∀ i j, i < 5 → j < 5 → j ≠ i + 1 → i ≠ j + 1 → ¬ G.Adj (cc i) (cc j) := by
    intro i j hi hj h1 h2
    rw [hcceq i (by omega), hcceq j (by omega)]
    refine hole_not_adj_of_gap hC (by omega) (by omega) ?_ ?_
    · rw [Nat.mod_eq_of_lt (by omega)]; exact h1
    · rw [Nat.mod_eq_of_lt (by omega)]; exact h2
  have hDadj : ∀ i j, i < 5 → j < 5 → i ≠ j → j ≠ i + 1 → i ≠ j + 1 → G.Adj (dd i) (dd j) := by
    intro i j hi hj hne h1 h2
    by_contra hg
    have hnc : ¬ Gᶜ.Adj (dd i) (dd j) := by
      rw [hddeq i (by omega), hddeq j (by omega)]
      refine hole_not_adj_of_gap hD (by omega) (by omega) ?_ ?_
      · rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      · rw [Nat.mod_eq_of_lt (by omega)]; exact h2
    exact hnc ⟨hddne i j (by omega) (by omega) hne, hg⟩
  have hb0 : G.Adj (dd 0) (cc 0) := by
    rw [hcceq 0 (by omega), hddeq 0 (by omega)]; exact h00.symm
  obtain ⟨hb1, hb2, hb3, hb4⟩ := (alternating_four (P := fun i => G.Adj (dd 0) (cc i))
    (fun i hi => hP1 (dd 0) (hddmem 0 (by omega)) (cc i) (hccmem i (by omega))
      (cc (i + 1)) (hccmem (i + 1) (by omega)) (hCedge i (by omega)))).1 hb0
  have hrow : ∀ i < 5, (G.Adj (cc i) (dd 0) →
      ¬ G.Adj (cc i) (dd 1) ∧ G.Adj (cc i) (dd 2) ∧ ¬ G.Adj (cc i) (dd 3) ∧
        G.Adj (cc i) (dd 4)) ∧
      (¬ G.Adj (cc i) (dd 0) →
        G.Adj (cc i) (dd 1) ∧ ¬ G.Adj (cc i) (dd 2) ∧ G.Adj (cc i) (dd 3) ∧
          ¬ G.Adj (cc i) (dd 4)) := fun i hi =>
    alternating_four fun j hj => hP2 (cc i) (hccmem i (by omega)) (dd j) (hddmem j (by omega))
      (dd (j + 1)) (hddmem (j + 1) (by omega)) (hDedge j (by omega))
  obtain ⟨r01, r02, r03, r04⟩ := (hrow 0 (by omega)).1 hb0.symm
  obtain ⟨r11, r12, r13, r14⟩ := (hrow 1 (by omega)).2 (fun h => hb1 h.symm)
  obtain ⟨r31, r32, r33, r34⟩ := (hrow 3 (by omega)).2 (fun h => hb3 h.symm)
  obtain ⟨r41, r42, r43, r44⟩ := (hrow 4 (by omega)).1 hb4.symm
  have hndD : ([dd 0, dd 4, dd 3, dd 1] : List V).Nodup := by
    have h0 : ([0, 4, 3, 1] : List ℕ).Nodup := by decide
    simpa only [List.map_cons, List.map_nil] using
      h0.map_on fun i hi j hj hij => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        by_contra hne
        exact hddne i j (by omega) (by omega) hne hij
  have hndC : ([cc 0, cc 4, cc 1, cc 3] : List V).Nodup := by
    have h0 : ([0, 4, 1, 3] : List ℕ).Nodup := by decide
    simpa only [List.map_cons, List.map_nil] using
      h0.map_on fun i hi j hj hij => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
        by_contra hne
        exact hccne i j (by omega) (by omega) hne hij
  have hnd8 : ([dd 0, dd 4, cc 0, cc 4, dd 3, dd 1, cc 1, cc 3] : List V).Nodup := by
    have hperm : [dd 0, dd 4, cc 0, cc 4, dd 3, dd 1, cc 1, cc 3].Perm
        ([dd 0, dd 4, dd 3, dd 1] ++ [cc 0, cc 4, cc 1, cc 3]) := by
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ (List.Perm.cons _
        ((List.perm_append_comm (l₁ := [cc 0, cc 4]) (l₂ := [dd 3, dd 1])).append_right
          [cc 1, cc 3]))
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hndD, hndC, fun u hu v hv heq => ?_⟩
    subst heq
    have huD : u ∈ D := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact hddmem _ (by omega)
    have huC : u ∈ C := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact hccmem _ (by omega)
    exact hdisj u huC huD
  refine ⟨dd 0, dd 4, cc 0, cc 4, dd 3, dd 1, cc 1, cc 3, hnd8,
    ⟨hDadj 0 4 (by omega) (by omega) (by omega) (by omega) (by omega),
      hb0, hb4, r04.symm, r44.symm, hCnon 0 4 (by omega) (by omega) (by omega) (by omega)⟩,
    ⟨hDadj 3 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      r13.symm, r33.symm, r11.symm, r31.symm,
      hCnon 1 3 (by omega) (by omega) (by omega) (by omega)⟩,
    ⟨hDadj 0 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      hDadj 4 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      hCedge 0 (by omega), (hCedge 3 (by omega)).symm⟩,
    ⟨(hDedge 0 (by omega)).2, hb1, hb3, fun h => (hDedge 3 (by omega)).2 h.symm,
      fun h => r14 h.symm, fun h => r34 h.symm, r03, r01,
      hCnon 0 3 (by omega) (by omega) (by omega) (by omega), r43, r41,
      hCnon 4 1 (by omega) (by omega) (by omega) (by omega)⟩⟩

/-- Alternating adjacencies between a long hole `C` and a disjoint long antihole `D` with at least
one edge between them produce a double diamond. -/
private theorem final_config {G : SimpleGraph V} {C D : List V}
    (hC : IsHoleList G C) (hD : IsHoleList Gᶜ D)
    (hm : 6 ≤ C.length) (hn : 6 ≤ D.length)
    (hdisj : ∀ x ∈ C, x ∉ D)
    (hP1 : ∀ y ∈ D, ∀ x ∈ C, ∀ x' ∈ C, G.Adj x x' → (G.Adj y x ↔ ¬ G.Adj y x'))
    (hP2 : ∀ x ∈ C, ∀ y ∈ D, ∀ y' ∈ D, Gᶜ.Adj y y' → (G.Adj x y ↔ ¬ G.Adj x y'))
    (hex : ∃ x ∈ C, ∃ y ∈ D, G.Adj x y) :
    ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hy
  have hlenC : (C.rotate i0).length = C.length := by simp
  have hlenD : (D.rotate j0).length = D.length := by simp
  refine final_config0 (isHoleList_rotate hC i0) (isHoleList_rotate hD j0)
    (by rw [hlenC]; exact hm) (by rw [hlenD]; exact hn)
    (fun z hz hz' => hdisj z (List.mem_rotate.mp hz) (List.mem_rotate.mp hz'))
    (fun yy hyy xx hxx xx' hxx' hadj => hP1 yy (List.mem_rotate.mp hyy) xx
      (List.mem_rotate.mp hxx) xx' (List.mem_rotate.mp hxx') hadj)
    (fun xx hxx yy hyy yy' hyy' hadj => hP2 xx (List.mem_rotate.mp hxx) yy
      (List.mem_rotate.mp hyy) yy' (List.mem_rotate.mp hyy') hadj) ?_
  have e1 : (C.rotate i0)[0]'(by rw [hlenC]; omega) = C[i0]'hi0 := by
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi0]
  have e2 : (D.rotate j0)[0]'(by rw [hlenD]; omega) = D[j0]'hj0 := by
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hj0]
  rw [e1, e2]
  exact hxy

/-! ## The per-vertex half bound -/

/-- A vertex outside a long hole `C` has at most `C.length / 2` neighbours on `C`, and in the
equality case its neighbours form a maximal independent set covering every edge of `C`. -/
private theorem half_facts [Finite V] [DecidableEq V] {G : SimpleGraph V} (hberge : IsBerge G)
    (hnw : ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y)
    (hf10 : ∀ C : List V, IsHoleList G C → 6 ≤ holeLength C →
        ¬ ∃ v x y z : V, (∃ k : ℕ, [x, y, z] <+: C.rotate k) ∧
          G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
    {C : List V} (hC : IsHoleList G C) (hm : 6 ≤ C.length) {v : V} (hv : v ∉ C) :
    2 * nbrCount G v C.toFinset ≤ C.length ∧
      (2 * nbrCount G v C.toFinset = C.length →
        (∀ x ∈ C, ∀ y ∈ C, G.Adj v x → G.Adj v y → ¬ G.Adj x y) ∧
        (∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (G.Adj v x ∨ G.Adj v y))) := by
  have hnd : C.Nodup := hC.2.1
  rcases indep_or_two hberge hnw hf10 hC hm hv with hindep | ⟨a, b, hset, hab, hadjab⟩
  · rw [nbrCount_eq_card_nbrIdx G v hnd]
    exact ⟨two_card_le hC hindep, fun heq =>
      ⟨hindep, fun x hx y hy hxy => cover_of_eq hC hindep heq hx hy hxy⟩⟩
  · have hfe : (@Finset.filter V (fun y => G.Adj v y) (Classical.decPred _) C.toFinset)
        = ({a, b} : Finset V) := by
      ext u
      rw [mem_nbrFilter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        have h1 : u ∈ ({a, b} : Set V) := hset ▸ hu
        simpa using h1
      · intro hu
        have h1 : u ∈ ({a, b} : Set V) := by rcases hu with rfl | rfl <;> simp
        rw [← hset] at h1
        exact h1
    have hcard : nbrCount G v C.toFinset = 2 := by
      unfold nbrCount
      rw [hfe, Finset.card_pair hab]
    rw [hcard]
    exact ⟨by omega, fun heq => absurd heq (by omega)⟩

/-! ## The arithmetic bound -/

/-- The double-counting inequalities force `w = 0` and equality in both upper bounds. -/
private theorem arith (m n aa bb w E F : ℕ)
    (hmaa : m = aa + w) (hnbb : n = bb + w) (hm6 : 6 ≤ m) (hn6 : 6 ≤ n)
    (hid : E + F + w = m * n)
    (h1 : 2 * E ≤ bb * m + w * 4) (h2 : 2 * F ≤ aa * n + w * 4) :
    w = 0 ∧ 2 * E = m * n ∧ 2 * F = m * n := by
  have hw : w = 0 := by
    by_contra hne
    have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hne
    have hkey : 2 * (m * n) ≤ bb * m + aa * n + 10 * w := by omega
    rw [hmaa, hnbb] at hkey
    have hexp : (aa + bb + 2 * w) * w ≤ 10 * w := by nlinarith [hkey]
    have h12 : 12 ≤ aa + bb + 2 * w := by omega
    have hfin : 12 * w ≤ (aa + bb + 2 * w) * w := Nat.mul_le_mul_right w h12
    omega
  subst hw
  rw [Nat.add_zero] at hmaa hnbb
  subst hmaa
  subst hnbb
  have hc : n * m = m * n := Nat.mul_comm n m
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Splitting a finite set `S` into vertices outside and inside a hole `H` bounds twice the sum of
neighbour counts in `H`. -/
private theorem double_sum_nbrCount_le [DecidableEq V] {G : SimpleGraph V} {H : List V}
    (hH : IsHoleList G H) (S : Finset V)
    (hout : ∀ v, v ∉ H → 2 * nbrCount G v H.toFinset ≤ H.length) :
    2 * ∑ v ∈ S, nbrCount G v H.toFinset
      ≤ (S \ H.toFinset).card * H.length + (S ∩ H.toFinset).card * 4 := by
  rw [Finset.mul_sum]
  have hdisj : Disjoint (S \ H.toFinset) (S ∩ H.toFinset) :=
    Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
  have hsplit : ∑ v ∈ S, 2 * nbrCount G v H.toFinset
      = ∑ v ∈ S \ H.toFinset, 2 * nbrCount G v H.toFinset
        + ∑ v ∈ S ∩ H.toFinset, 2 * nbrCount G v H.toFinset := by
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  rw [hsplit]
  have hpart1 : ∑ v ∈ S \ H.toFinset, 2 * nbrCount G v H.toFinset
      ≤ (S \ H.toFinset).card * H.length := by
    refine le_trans (Finset.sum_le_sum ?_) (by rw [Finset.sum_const, smul_eq_mul])
    intro v hv
    exact hout v (fun hvH => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hvH))
  have hpart2 : ∑ v ∈ S ∩ H.toFinset, 2 * nbrCount G v H.toFinset
      = (S ∩ H.toFinset).card * 4 := by
    rw [Finset.sum_congr rfl (fun v hv => by
      rw [nbrCount_hole_eq_two hH (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2)]),
      Finset.sum_const, smul_eq_mul]
  omega

/-! ## The theorem -/

/-- Let `G` be in `F₁₀`. Then `G` does not contain both a hole of length at least six and an
antihole of length at least six. This is statement 23.5 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_long_hole_and_long_antihole [Finite V] (G : SimpleGraph V) (hG : InF10 G) :
    ¬ ((∃ C : List V, IsHoleList G C ∧ 6 ≤ holeLength C) ∧
        (∃ D : List V, IsAntiholeList G D ∧ 6 ≤ holeLength D)) := by
  classical
  rintro ⟨⟨C, hC, hm⟩, ⟨D, hD, hn⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hberge, _⟩, _⟩, _⟩, hndd⟩, _⟩, _⟩, hnw, hnwc⟩, hf10, hf10c⟩ := hG
  have hbergec : IsBerge Gᶜ := hberge.compl
  have hD' : IsHoleList Gᶜ D := hD
  have hmC : 6 ≤ C.length := hm
  have hnD : 6 ≤ D.length := hn
  have hCcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
  have hDcard : D.toFinset.card = D.length := List.toFinset_card_of_nodup hD'.2.1
  have HC : ∀ v : V, v ∉ C → _ := fun v hv => half_facts hberge hnw hf10 hC hmC hv
  have HD : ∀ v : V, v ∉ D → _ := fun v hv => half_facts hbergec hnwc hf10c hD' hnD hv
  have hwsum : ∑ u ∈ C.toFinset, (if u ∈ D.toFinset then (1 : ℕ) else 0)
      = (C.toFinset ∩ D.toFinset).card := by
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
  have hid : (∑ u ∈ C.toFinset, nbrCount G u D.toFinset)
      + (∑ u ∈ C.toFinset, nbrCount Gᶜ u D.toFinset)
      + (C.toFinset ∩ D.toFinset).card = C.length * D.length := by
    rw [← hwsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun u _ => nbrCount_add_compl G u D.toFinset),
      Finset.sum_const, smul_eq_mul, hCcard, hDcard]
  have hb1 : 2 * (∑ u ∈ C.toFinset, nbrCount G u D.toFinset)
      ≤ (D.toFinset \ C.toFinset).card * C.length + (C.toFinset ∩ D.toFinset).card * 4 := by
    rw [nbrCount_symm G C.toFinset D.toFinset, Finset.inter_comm C.toFinset D.toFinset]
    exact double_sum_nbrCount_le hC D.toFinset (fun v hv => (HC v hv).1)
  have hb2 : 2 * (∑ u ∈ C.toFinset, nbrCount Gᶜ u D.toFinset)
      ≤ (C.toFinset \ D.toFinset).card * D.length + (C.toFinset ∩ D.toFinset).card * 4 :=
    double_sum_nbrCount_le hD' C.toFinset (fun v hv => (HD v hv).1)
  obtain ⟨hw0, heq1, heq2⟩ := arith C.length D.length (C.toFinset \ D.toFinset).card
    (D.toFinset \ C.toFinset).card (C.toFinset ∩ D.toFinset).card
    (∑ u ∈ C.toFinset, nbrCount G u D.toFinset)
    (∑ u ∈ C.toFinset, nbrCount Gᶜ u D.toFinset)
    (by rw [← hCcard]; exact (Finset.card_sdiff_add_card_inter C.toFinset D.toFinset).symm)
    (by rw [← hDcard, Finset.inter_comm C.toFinset D.toFinset]
        exact (Finset.card_sdiff_add_card_inter D.toFinset C.toFinset).symm)
    hmC hnD hid hb1 hb2
  have hdisjCD : ∀ x ∈ C, x ∉ D := fun x hx hxD => by
    have hmem : x ∈ C.toFinset ∩ D.toFinset :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hxD⟩
    rw [Finset.card_eq_zero.mp hw0] at hmem
    simp at hmem
  have hexactC : ∀ v ∈ D.toFinset, 2 * nbrCount G v C.toFinset = C.length := by
    have hle : ∀ v ∈ D.toFinset, 2 * nbrCount G v C.toFinset ≤ C.length := fun v hv =>
      (HC v (fun hvC => hdisjCD v hvC (List.mem_toFinset.mp hv))).1
    refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_
    rw [Finset.sum_const, smul_eq_mul, hDcard, ← Finset.mul_sum,
      ← nbrCount_symm G C.toFinset D.toFinset, heq1, Nat.mul_comm]
  have hexactD : ∀ v ∈ C.toFinset, 2 * nbrCount Gᶜ v D.toFinset = D.length := by
    have hle : ∀ v ∈ C.toFinset, 2 * nbrCount Gᶜ v D.toFinset ≤ D.length := fun v hv =>
      (HD v (fun hvD => hdisjCD v (List.mem_toFinset.mp hv) hvD)).1
    refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_
    rw [Finset.sum_const, smul_eq_mul, hCcard, ← Finset.mul_sum, heq2]
  have hP1 : ∀ y ∈ D, ∀ x ∈ C, ∀ x' ∈ C, G.Adj x x' → (G.Adj y x ↔ ¬ G.Adj y x') := by
    intro y hy x hx x' hx' hxx'
    obtain ⟨hindep, hcov⟩ :=
      (HC y (fun hyC => hdisjCD y hyC hy)).2 (hexactC y (List.mem_toFinset.mpr hy))
    exact ⟨fun h h' => hindep x hx x' hx' h h' hxx',
      fun h => (hcov x hx x' hx' hxx').resolve_right h⟩
  have hP2 : ∀ x ∈ C, ∀ y ∈ D, ∀ y' ∈ D, Gᶜ.Adj y y' → (G.Adj x y ↔ ¬ G.Adj x y') := by
    intro x hx y hy y' hy' hyy'
    obtain ⟨hindep, hcov⟩ :=
      (HD x (fun hxD => hdisjCD x hx hxD)).2 (hexactD x (List.mem_toFinset.mpr hx))
    have hcompl : ∀ z ∈ D, (Gᶜ.Adj x z ↔ ¬ G.Adj x z) := fun z hz =>
      ⟨fun h => h.2, fun h => ⟨fun he => hdisjCD x hx (he ▸ hz), h⟩⟩
    refine ⟨fun h h' => ?_, fun h => by
      by_contra hg
      exact hindep y hy y' hy' ((hcompl y hy).mpr hg) ((hcompl y' hy').mpr h) hyy'⟩
    rcases hcov y hy y' hy' hyy' with hc | hc
    · exact (hcompl y hy).mp hc h
    · exact (hcompl y' hy').mp hc h'
  have hex : ∃ x ∈ C, ∃ y ∈ D, G.Adj x y := by
    have hDne : D ≠ [] := by intro h; rw [h] at hnD; simp at hnD
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil D hDne
    have hyc := hexactC y (List.mem_toFinset.mpr hy)
    have hpos : 0 < nbrCount G y C.toFinset := by omega
    unfold nbrCount at hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, List.mem_toFinset.mp (mem_nbrFilter.mp hx).1, y, hy,
      (mem_nbrFilter.mp hx).2.symm⟩
  exact hndd (final_config hC hD' hmC hnD hdisjCD hP1 hP2 hex)

end PaperLib.PerfectGraph
