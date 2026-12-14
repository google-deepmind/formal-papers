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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NoBanister
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two tracks joined by a path

Two rim tracks, each with exactly one `Y`-complete edge, are joined at their ends to the path
`f₁-⋯-f_k`. This file shows that such a configuration is impossible, using only the path structure,
the possible bridge edges between the tracks, and the parity of the two holes through `f₁-⋯-f_k`.

## Main results

* `same_side_tracks_false`: the case of bridges on the same side
* `opposite_tracks_false`: the case of crossed bridges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- A single vertex forms a path from itself to itself. -/
private theorem singleton_path (G : SimpleGraph V) (x : V) : IsPathFrom G [x] x x :=
  ⟨isPathList_singleton G x, rfl, rfl⟩

/-- A path of length at least two has distinct endpoints. -/
private theorem path_ends_ne {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length) : a ≠ b := by
  intro he
  have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
  have hl : P[P.length - 1]'(by omega) = b := getElem_last_of_getLast? hP.2.2 (by omega)
  have hi := (List.Nodup.getElem_inj_iff hP.1.nodup).mp (h0.trans (he.trans hl.symm))
  omega

/-- The head of the tail of a list of length at least two is its second element. -/
private theorem tail_head?_getElem {W : Type*} {l : List W} (h : 1 < l.length) :
    l.tail.head? = some (l[1]'h) := by
  rw [List.head?_eq_getElem?,
    List.getElem?_eq_getElem (show 0 < l.tail.length by rw [List.length_tail]; omega)]
  simp only [List.getElem_tail, Nat.zero_add]

/-- If the head of a path is one end of its unique complete edge, the next path vertex is the
other end. -/
private theorem second_complete_of_pair {G : SimpleGraph V} {Y : Set V}
    {P : List V} {a b c d : V} (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length)
    (hset : {x : V | x ∈ P ∧ VertexComplete G x Y} = {c, d})
    (hadj : G.Adj c d) (ha : VertexComplete G a Y) :
    VertexComplete G (P[1]'(by omega)) Y := by
  have haP := (isPathFrom_ends_mem hP).1
  have hc : c ∈ P ∧ VertexComplete G c Y := by
    have hm : c ∈ {x : V | x ∈ P ∧ VertexComplete G x Y} := by rw [hset]; simp
    exact hm
  have hd : d ∈ P ∧ VertexComplete G d Y := by
    have hm : d ∈ {x : V | x ∈ P ∧ VertexComplete G x Y} := by rw [hset]; simp
    exact hm
  have hapair : a = c ∨ a = d := by
    have hm : a ∈ {x : V | x ∈ P ∧ VertexComplete G x Y} := ⟨haP, ha⟩
    rw [hset] at hm; simpa using hm
  have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
  rcases hapair with hac | had
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hd.1
    have h0j : G.Adj (P[0]'(by omega)) (P[j]'hj) := by rw [h0, hac, hje]; exact hadj
    have hij := (hP.1.adj_iff (by omega) hj).mp h0j
    have hj1 : j = 1 := by rcases hij with h | h <;> omega
    have he : P[1]'(by omega) = d := (getElem_congr_idx P (by omega) hj hj1.symm).trans hje
    rw [he]; exact hd.2
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hc.1
    have h0j : G.Adj (P[0]'(by omega)) (P[j]'hj) := by rw [h0, had, hje]; exact hadj.symm
    have hij := (hP.1.adj_iff (by omega) hj).mp h0j
    have hj1 : j = 1 := by rcases hij with h | h <;> omega
    have he : P[1]'(by omega) = c := (getElem_congr_idx P (by omega) hj hj1.symm).trans hje
    rw [he]; exact hc.2

/-- If the last vertex of a path is one end of its unique complete edge, the penultimate vertex is
the other end. -/
private theorem penultimate_complete_of_pair {G : SimpleGraph V} {Y : Set V}
    {P : List V} {a b c d : V} (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length)
    (hset : {x : V | x ∈ P ∧ VertexComplete G x Y} = {c, d})
    (hadj : G.Adj c d) (hb : VertexComplete G b Y) :
    VertexComplete G (P[P.length - 2]'(by omega)) Y := by
  have hrev := second_complete_of_pair (isPathFrom_reverse hP) (by simpa using hP2)
    (show {x : V | x ∈ P.reverse ∧ VertexComplete G x Y} = {c, d} by
      ext x; simpa using Set.ext_iff.mp hset x)
    hadj hb
  simpa only [List.getElem_reverse, List.length_reverse, Nat.sub_sub] using hrev

/-- If both ends of a path are `Y`-complete and the `Y`-complete vertices of the path form a single
edge, then the path has length two. -/
private theorem length_two_of_complete_ends {G : SimpleGraph V} {Y : Set V}
    {P : List V} {a b c d : V} (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length)
    (hset : {x : V | x ∈ P ∧ VertexComplete G x Y} = {c, d})
    (hadj : G.Adj c d) (ha : VertexComplete G a Y) (hb : VertexComplete G b Y) : P.length = 2 := by
  have hab : a ≠ b := path_ends_ne hP hP2
  have ends : ∀ z : V, z = a ∨ z = b → z = c ∨ z = d := by
    intro z hz
    have hzP : z ∈ P := by
      rcases hz with rfl | rfl
      · exact (isPathFrom_ends_mem hP).1
      · exact (isPathFrom_ends_mem hP).2
    have hzC : VertexComplete G z Y := by rcases hz with rfl | rfl <;> assumption
    have hm : z ∈ {x : V | x ∈ P ∧ VertexComplete G x Y} := ⟨hzP, hzC⟩
    rw [hset] at hm; simpa using hm
  have habadj : G.Adj a b := by
    rcases ends a (Or.inl rfl) with hac | had <;> rcases ends b (Or.inr rfl) with hbc | hbd
    · exact absurd (hac.trans hbc.symm) hab
    · simpa only [hac, hbd] using hadj
    · simpa only [had, hbc] using hadj.symm
    · exact absurd (had.trans hbd.symm) hab
  by_contra hn
  exact path_ends_not_adj hP.1 (by omega) (by
    simpa only [getElem_zero_of_head? hP.2.1 (by omega),
      getElem_last_of_getLast? hP.2.2 (by omega)] using habadj)

/-- The tail of a path of length at least two is a path from its second vertex to its last. -/
private theorem pathFrom_tail {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length) :
    IsPathFrom G P.tail (P[1]'(by omega)) b := by
  have ht : IsPathList G P.tail := by
    simpa only [List.drop_one] using isPathList_drop hP.1 (show 1 < P.length by omega)
  refine ⟨ht, tail_head?_getElem (by omega), ?_⟩
  rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (show P.length - 1 < P.length by omega)]
  exact congrArg some (getElem_last_of_getLast? hP.2.2 (by omega))

/-- Dropping the last vertex of a path of length at least two gives a path to the penultimate
vertex. -/
private theorem pathFrom_dropLast {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hP2 : 2 ≤ P.length) :
    IsPathFrom G P.dropLast a (P[P.length - 2]'(by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.dropLast_eq_take]; exact isPathList_take hP.1 (by omega)
  · have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
    have hh := head?_slice P (i := 0) (j := P.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : P.length - 2 - 0 + 1 = P.length - 1 := by omega
    rw [he] at hh; simpa [h0] using hh
  · have hl := getLast?_slice P (i := 0) (j := P.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : P.length - 2 - 0 + 1 = P.length - 1 := by omega
    rw [he] at hl; exact hl

/-- Two distinct elements of a two-element set exhaust that set. -/
private theorem exact_pair_of_two_members {W : Type*} {T : Set W} {c d u v : W}
    (hT : T = {c, d}) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) : T = {u, v} := by
  rw [hT] at hu hv ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with h | h <;> simp_all [Set.pair_comm]

/-- The start vertex of a path does not appear in its tail. -/
private theorem start_not_tail {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) : a ∉ P.tail := by
  cases P with
  | nil => intro _; exact hP.1.1 rfl
  | cons x xs =>
    have hx : x = a := by simpa using hP.2.1
    subst x
    exact (List.nodup_cons.mp hP.1.nodup).1

/-- The end vertex of a path does not appear before the last position. -/
private theorem end_not_dropLast {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) : b ∉ P.dropLast := by
  have h := start_not_tail (isPathFrom_reverse hP)
  simpa only [List.tail_reverse, List.mem_reverse] using h

/-- In the same-side track configuration, one bridge edge forces the other by parity of the hole
through `fk`, `Q`, and `R`. -/
private theorem bridge_forces_other_same_side {G : SimpleGraph V} (hBerge : IsBerge G)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R) (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔ (x = q₁ ∧ y = r₁ ∧ G.Adj q₁ r₁) ∨ (x = q₂ ∧ y = r₂ ∧ G.Adj q₂ r₂)))
    (hQeven : Even (S.length + Q.length)) (hReven : Even (S.length + R.length))
    (h11 : G.Adj q₁ r₁) : G.Adj q₂ r₂ := by
  have hfkS := (isPathFrom_ends_mem hS).2
  have hq₁Q := (isPathFrom_ends_mem hQ).1
  have hf₁fk : f₁ ≠ fk := path_ends_ne hS hS2
  by_contra h22
  let A : List V := [fk] ++ Q.reverse
  have hA : IsPathFrom G A fk q₁ := by
    refine glue_path (singleton_path G fk) (isPathFrom_reverse hQ) ?_ ?_
    · intro x hx hxQ
      have hxf : x = fk := List.mem_singleton.mp hx
      subst x; exact hSQdisj fk hfkS (List.mem_reverse.mp hxQ)
    · intro x hx y hy
      have hxf : x = fk := List.mem_singleton.mp hx
      subst x; rw [List.mem_reverse] at hy
      refine ⟨fun hadj => ?_, fun ⟨_, he⟩ => (hSQ fk hfkS y hy).mpr (Or.inr ⟨rfl, he⟩)⟩
      rcases (hSQ fk hfkS y hy).mp hadj with ⟨he, -⟩ | ⟨-, he⟩
      · exact absurd he.symm hf₁fk
      · exact ⟨rfl, he⟩
  have hARdisj : ∀ x ∈ A, x ∉ R := fun x hx hxR => by
    rcases List.mem_append.mp hx with hx | hx
    · have hxf : x = fk := List.mem_singleton.mp hx
      subst x; exact hSRdisj fk hfkS hxR
    · exact hQRdisj x (List.mem_reverse.mp hx) hxR
  have hAR : ∀ x ∈ A, ∀ y ∈ R, (G.Adj x y ↔ (x = q₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)) := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · have hxf : x = fk := List.mem_singleton.mp hx
      subst x
      constructor
      · intro hadj
        rcases (hSR fk hfkS y hy).mp hadj with ⟨he, -⟩ | ⟨-, he⟩
        · exact absurd he.symm hf₁fk
        · exact Or.inr ⟨rfl, he⟩
      · rintro (⟨he, -⟩ | ⟨-, he⟩)
        · exact absurd (he ▸ hq₁Q) (hSQdisj fk hfkS)
        · exact (hSR fk hfkS y hy).mpr (Or.inr ⟨rfl, he⟩)
    · have hxQ : x ∈ Q := List.mem_reverse.mp hx
      rw [hQR x hxQ y hy]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨h.1, h.2.1⟩
        · exact absurd h.2.2 h22
      · rintro (⟨hx1, hy1⟩ | ⟨hxf, -⟩)
        · exact Or.inl ⟨hx1, hy1, h11⟩
        · exact absurd (hxf ▸ hxQ) (hSQdisj fk hfkS)
  have hH : IsHoleList G (A ++ R) := glue_hole hA hR hARdisj hAR
    (by simp only [A, List.length_append, List.length_singleton, List.length_reverse]; omega)
  have heven := hBerge.even_of_isHoleList hH
  simp only [holeLength, A, List.length_append, List.length_singleton,
    List.length_reverse] at heven
  rw [Nat.even_iff] at hQeven hReven heven
  omega

/-- Let `G` be in `F₆`, let `S` be a path from `f₁` to `f_k`, and let `Q` and `R` be tracks with
`q₁, r₁` attached to `f₁` and `q₂, r₂` attached to `f_k`. Suppose each track has exactly one
`Y`-complete edge and the holes through `S` and each track are even, and exclude the small case
where all three paths have two vertices and both bridges are present. Then we get a contradiction.
If both bridges `q₁r₁` and `q₂r₂` are present, there is a long prism. If only one is present, the
two parities give an odd hole. If neither is present, the result on banisters applies. -/
theorem same_side_tracks_false [Finite V] {G : SimpleGraph V} (hG : InF6 G) {Y : Set V}
    (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R)
    (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q,
      (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R,
      (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔
        (x = q₁ ∧ y = r₁ ∧ G.Adj q₁ r₁) ∨
        (x = q₂ ∧ y = r₂ ∧ G.Adj q₂ r₂)))
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y)
    (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    {c d e g : V}
    (hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d})
    (hcdadj : G.Adj c d)
    (hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g})
    (hegadj : G.Adj e g)
    (hQeven : Even (S.length + Q.length)) (hReven : Even (S.length + R.length))
    (hshort : Q.length = 2 → R.length = 2 → S.length = 2 →
      G.Adj q₁ r₁ → G.Adj q₂ r₂ → False) : False := by
  have ⟨hF5, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, hNoLongPrism, _⟩ := hF5
  have hf₁S := (isPathFrom_ends_mem hS).1
  have hfkS := (isPathFrom_ends_mem hS).2
  have hq₁Q := (isPathFrom_ends_mem hQ).1
  have hq₂Q := (isPathFrom_ends_mem hQ).2
  have hr₁R := (isPathFrom_ends_mem hR).1
  have hr₂R := (isPathFrom_ends_mem hR).2
  have hf₁fk : f₁ ≠ fk := path_ends_ne hS hS2
  have hbridge : G.Adj q₁ r₁ ∨ G.Adj q₂ r₂ := by
    by_contra hn
    push Not at hn
    have hanti : ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy hxy => by
      rcases (hQR x hx y hy).mp hxy with h | h
      · exact hn.1 h.2.2
      · exact hn.2 h.2.2
    exact no_banister hG hYanti hS hS2 hQ hQ2 hR hR2
      hSQdisj hSRdisj hQRdisj hSQ hSR hanti hSY hQY hRY hSnc
      hQc hcdadj hRc hegadj
  have force_other : G.Adj q₁ r₁ → G.Adj q₂ r₂ :=
    bridge_forces_other_same_side hBerge hS hS2 hQ hQ2 hR hR2 hSQdisj hSRdisj hQRdisj
      hSQ hSR hQR hQeven hReven
  have force_first : G.Adj q₂ r₂ → G.Adj q₁ r₁ :=
    bridge_forces_other_same_side hBerge (isPathFrom_reverse hS) (by simpa using hS2)
      (isPathFrom_reverse hQ) (by simpa using hQ2) (isPathFrom_reverse hR) (by simpa using hR2)
      (fun x hx hxQ => hSQdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxQ))
      (fun x hx hxR => hSRdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxR))
      (fun x hx hxR => hQRdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxR))
      (fun x hx y hy => by
        rw [hSQ x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy), or_comm])
      (fun x hx y hy => by
        rw [hSR x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy), or_comm])
      (fun x hx y hy => by
        rw [hQR x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy), or_comm])
      (by simpa only [List.length_reverse] using hQeven)
      (by simpa only [List.length_reverse] using hReven)
  have h11 : G.Adj q₁ r₁ := hbridge.elim id force_first
  have h22 : G.Adj q₂ r₂ := force_other h11
  have hqne : q₁ ≠ q₂ := path_ends_ne hQ hQ2
  have hrne : r₁ ≠ r₂ := path_ends_ne hR hR2
  have hQRfull : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔ (x = q₁ ∧ y = r₁) ∨ (x = q₂ ∧ y = r₂)) := fun x hx y hy => by
    rw [hQR x hx y hy]
    exact ⟨fun h => h.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩),
      fun h => h.elim (fun h => Or.inl ⟨h.1, h.2, h11⟩) (fun h => Or.inr ⟨h.1, h.2, h22⟩)⟩
  have hform := formPrism_of_data
    ((hSQ f₁ hf₁S q₁ hq₁Q).mpr (Or.inl ⟨rfl, rfl⟩))
    ((hSR f₁ hf₁S r₁ hr₁R).mpr (Or.inl ⟨rfl, rfl⟩)) h11
    ((hSQ fk hfkS q₂ hq₂Q).mpr (Or.inr ⟨rfl, rfl⟩))
    ((hSR fk hfkS r₂ hr₂R).mpr (Or.inr ⟨rfl, rfl⟩)) h22
    hf₁fk (fun he => hSQdisj f₁ hf₁S (he ▸ hq₂Q)) (fun he => hSRdisj f₁ hf₁S (he ▸ hr₂R))
    (fun he => hSQdisj fk hfkS (he.symm ▸ hq₁Q)) hqne (fun he => hQRdisj q₁ hq₁Q (he ▸ hr₂R))
    (fun he => hSRdisj fk hfkS (he ▸ hr₁R)) (fun he => hQRdisj q₂ hq₂Q (he ▸ hr₁R)) hrne
    hS hQ hR hSQ hSR hQRfull
  have hlong : 1 < pathLength S ∨ 1 < pathLength Q ∨ 1 < pathLength R := by
    by_contra hn; push Not at hn
    have hsL := pathLength.eq_1 S; have hqL := pathLength.eq_1 Q; have hrL := pathLength.eq_1 R
    exact hshort (by omega) (by omega) (by omega) h11 h22
  exact hNoLongPrism (exists_isLongPrism_of_formPrism hform hlong)

/-- In the crossed-bridge configuration with `q₁r₂` present and `q₂r₁` absent, the hole
`[r₂, fk] ++ Q.reverse` forces `Q` to have even vertex length. -/
private theorem even_length_of_cross_bridge {G : SimpleGraph V} (hBerge : IsBerge G)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R) (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔ (x = q₁ ∧ y = r₂ ∧ G.Adj q₁ r₂) ∨ (x = q₂ ∧ y = r₁ ∧ G.Adj q₂ r₁)))
    (h12 : G.Adj q₁ r₂) (h21 : ¬ G.Adj q₂ r₁) : Even Q.length := by
  have hfkS := (isPathFrom_ends_mem hS).2
  have hr₂R := (isPathFrom_ends_mem hR).2
  have hfne : f₁ ≠ fk := path_ends_ne hS hS2
  let AQ : List V := [r₂, fk]
  have hAQ : IsPathFrom G AQ r₂ fk :=
    ⟨isPathList_pair ((hSR fk hfkS r₂ hr₂R).mpr (Or.inr ⟨rfl, rfl⟩)).symm, rfl, rfl⟩
  have hAQdisj : ∀ x ∈ AQ, x ∉ Q.reverse := fun x hx hxQ => by
    have hxQ' := List.mem_reverse.mp hxQ
    simp only [AQ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hQRdisj _ hxQ' hr₂R
    · exact hSQdisj _ hfkS hxQ'
  have hAQcross : ∀ x ∈ AQ, ∀ y ∈ Q.reverse,
      (G.Adj x y ↔ (x = fk ∧ y = q₂) ∨ (x = r₂ ∧ y = q₁)) := by
    intro x hx y hy
    have hyQ := List.mem_reverse.mp hy
    simp only [AQ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hxr | hxf
    · subst x
      rw [SimpleGraph.adj_comm, hQR y hyQ r₂ hr₂R]
      constructor
      · rintro (hh | hh)
        · exact Or.inr ⟨rfl, hh.1⟩
        · exact absurd hh.2.2 h21
      · rintro (⟨he, -⟩ | ⟨-, he⟩)
        · exact absurd (he ▸ hr₂R) (hSRdisj fk hfkS)
        · exact Or.inl ⟨he, rfl, h12⟩
    · subst x
      rw [hSQ fk hfkS y hyQ]
      constructor
      · rintro (⟨he, -⟩ | ⟨-, he⟩)
        · exact absurd he.symm hfne
        · exact Or.inl ⟨rfl, he⟩
      · rintro (⟨-, he⟩ | ⟨he, -⟩)
        · exact Or.inr ⟨rfl, he⟩
        · exact absurd (he ▸ hr₂R) (hSRdisj fk hfkS)
  have hHQ : IsHoleList G (AQ ++ Q.reverse) := glue_hole hAQ (isPathFrom_reverse hQ) hAQdisj
    hAQcross (by simp only [AQ, List.length_cons, List.length_nil, List.length_reverse]; omega)
  have hQpar := hBerge.even_of_isHoleList hHQ
  simp only [holeLength, AQ, List.length_append, List.length_cons, List.length_nil,
    List.length_reverse] at hQpar
  rw [Nat.even_iff] at hQpar ⊢
  omega

/-- Gluing `Q.tail`, `S.reverse`, and `R.dropLast` into an odd path with `Y`-complete endpoints
forces all three paths `Q`, `R`, `S` to have length two. -/
private theorem lengths_eq_two_of_opposite_tracks [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {Y : Set V} (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R) (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔ (x = q₁ ∧ y = r₂ ∧ G.Adj q₁ r₂) ∨ (x = q₂ ∧ y = r₁ ∧ G.Adj q₂ r₁)))
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y) (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    {c d e g : V} (hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d}) (hcdadj : G.Adj c d)
    (hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g}) (hegadj : G.Adj e g)
    (hQpar : Even Q.length) (hRpar : Even R.length) (hSeven : Even S.length)
    (hq₁c : VertexComplete G q₁ Y) (hr₂c : VertexComplete G r₂ Y) (h21 : ¬ G.Adj q₂ r₁) :
    Q.length = 2 ∧ R.length = 2 ∧ S.length = 2 := by
  have hf₁S := (isPathFrom_ends_mem hS).1
  have hq₁Q := (isPathFrom_ends_mem hQ).1
  have hr₂R := (isPathFrom_ends_mem hR).2
  have hq'c : VertexComplete G (Q[1]'(by omega)) Y :=
    second_complete_of_pair hQ hQ2 hQc hcdadj hq₁c
  have hr'c : VertexComplete G (R[R.length - 2]'(by omega)) Y :=
    penultimate_complete_of_pair hR hR2 hRc hegadj hr₂c
  have hq₁notTail : q₁ ∉ Q.tail := start_not_tail hQ
  have hr₂notDrop : r₂ ∉ R.dropLast := end_not_dropLast hR
  have hQt := pathFrom_tail hQ hQ2
  have hRd := pathFrom_dropLast hR hR2
  have hq'Tail : Q[1]'(by omega) ∈ Q.tail := (isPathFrom_ends_mem hQt).1
  have hr'Drop : R[R.length - 2]'(by omega) ∈ R.dropLast := (isPathFrom_ends_mem hRd).2
  let U : List V := Q.tail ++ S.reverse
  have hUS : IsPathFrom G U (Q[1]'(by omega)) f₁ := by
    refine glue_path hQt (isPathFrom_reverse hS)
      (fun x hxQ hxS => hSQdisj x (List.mem_reverse.mp hxS) (List.mem_of_mem_tail hxQ)) ?_
    intro x hxQ y hyS
    rw [SimpleGraph.adj_comm, hSQ y (List.mem_reverse.mp hyS) x (List.mem_of_mem_tail hxQ)]
    refine ⟨?_, fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩⟩
    rintro (⟨-, hx⟩ | ⟨hy, hx⟩)
    · exact absurd (hx ▸ hxQ) hq₁notTail
    · exact ⟨hx, hy⟩
  have hURdisj : ∀ x ∈ U, x ∉ R.dropLast := fun x hx hxR => by
    rcases List.mem_append.mp hx with hxQ | hxS
    · exact hQRdisj x (List.mem_of_mem_tail hxQ) (List.mem_of_mem_dropLast hxR)
    · exact hSRdisj x (List.mem_reverse.mp hxS) (List.mem_of_mem_dropLast hxR)
  have hUR : ∀ x ∈ U, ∀ y ∈ R.dropLast, (G.Adj x y ↔ (x = f₁ ∧ y = r₁)) := by
    intro x hx y hy
    have hyR := List.mem_of_mem_dropLast hy
    rcases List.mem_append.mp hx with hxQ | hxS
    · have hxQ' := List.mem_of_mem_tail hxQ
      rw [hQR x hxQ' y hyR]
      refine ⟨?_, fun ⟨hxf, _⟩ => absurd (hxf ▸ hxQ') (hSQdisj f₁ hf₁S)⟩
      rintro (hh | hh)
      · exact absurd (hh.2.1 ▸ hy) hr₂notDrop
      · exact absurd hh.2.2 h21
    · rw [hSR x (List.mem_reverse.mp hxS) y hyR]
      refine ⟨?_, fun ⟨hxf, hyr⟩ => Or.inl ⟨hxf, hyr⟩⟩
      rintro (⟨hxf, hyr⟩ | ⟨-, hyr⟩)
      · exact ⟨hxf, hyr⟩
      · exact absurd (hyr ▸ hy) hr₂notDrop
  let W : List V := U ++ R.dropLast
  have hW : IsPathFrom G W (Q[1]'(by omega)) (R[R.length - 2]'(by omega)) :=
    glue_path hUS hRd hURdisj hUR
  have hWlen : W.length = (Q.length - 1) + S.length + (R.length - 1) := by
    simp only [W, U, List.length_append, List.length_tail, List.length_reverse,
      List.length_dropLast]
  have hWodd : Odd (pathLength W) := by
    rw [Nat.even_iff] at hQpar hRpar hSeven
    rw [pathLength.eq_1, hWlen, Nat.odd_iff]; omega
  have hWY : ∀ x ∈ W, x ∉ Y := fun x hx => by
    rcases List.mem_append.mp hx with hxU | hxR
    · rcases List.mem_append.mp hxU with hxQ | hxS
      · exact hQY x (List.mem_of_mem_tail hxQ)
      · exact hSY x (List.mem_reverse.mp hxS)
    · exact hRY x (List.mem_of_mem_dropLast hxR)
  have hQpair : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {q₁, Q[1]'(by omega)} :=
    exact_pair_of_two_members hQc ⟨hq₁Q, hq₁c⟩ ⟨List.getElem_mem (by omega), hq'c⟩
      (fun he => hq₁notTail (he ▸ hq'Tail))
  have hRpair : {x : V | x ∈ R ∧ VertexComplete G x Y} = {R[R.length - 2]'(by omega), r₂} :=
    exact_pair_of_two_members hRc ⟨List.getElem_mem (by omega), hr'c⟩ ⟨hr₂R, hr₂c⟩
      (fun he => hr₂notDrop (he ▸ hr'Drop))
  have hWends : ∀ x ∈ W, VertexComplete G x Y →
      x = Q[1]'(by omega) ∨ x = R[R.length - 2]'(by omega) := fun x hx hxc => by
    rcases List.mem_append.mp hx with hxU | hxR
    · rcases List.mem_append.mp hxU with hxQ | hxS
      · have hm : x ∈ {z : V | z ∈ Q ∧ VertexComplete G z Y} := ⟨List.mem_of_mem_tail hxQ, hxc⟩
        rw [hQpair] at hm
        rcases (by simpa using hm : x = q₁ ∨ x = Q[1]'(by omega)) with rfl | he
        · exact absurd hxQ hq₁notTail
        · exact Or.inl he
      · exact absurd hxc (hSnc x (List.mem_reverse.mp hxS))
    · have hm : x ∈ {z : V | z ∈ R ∧ VertexComplete G z Y} := ⟨List.mem_of_mem_dropLast hxR, hxc⟩
      rw [hRpair] at hm
      rcases (by simpa using hm : x = R[R.length - 2]'(by omega) ∨ x = r₂) with he | rfl
      · exact Or.inr he
      · exact absurd hxR hr₂notDrop
  have hXW : Y ⊆ {x : V | x ∈ W}ᶜ := fun y hy hyW => hWY y hyW hy
  rcases complete_edge_or_short_of_odd_path G hF5 W (Q[1]'(by omega)) (R[R.length - 2]'(by omega))
      hW hWodd Y hXW hYanti hq'c hr'c with ⟨u, hu, v, hv, huv, huc, hvc⟩ | hlen3
  · rcases hWends u hu huc with huq | hur <;> rcases hWends v hv hvc with hvq | hvr
    · simp [huq, hvq] at huv
    · rcases (hQR _ (List.getElem_mem _) _ (List.getElem_mem _)).mp
          (by simpa [huq, hvr] using huv) with hh | hh
      · exact absurd (hh.2.1 ▸ hr'Drop) hr₂notDrop
      · exact absurd hh.2.2 h21
    · rcases (hQR _ (List.getElem_mem _) _ (List.getElem_mem _)).mp
          (by simpa [hur, hvq] using huv.symm) with hh | hh
      · exact absurd (hh.2.1 ▸ hr'Drop) hr₂notDrop
      · exact absurd hh.2.2 h21
    · simp [hur, hvr] at huv
  · have hW3 := hlen3.1
    rw [pathLength.eq_1, hWlen] at hW3
    exact ⟨by omega, by omega, by omega⟩

/-- When `Q`, `R`, `S` all have length two and `q₂, r₁` are `Y`-complete nonadjacent vertices,
every `Y`-complete vertex has a neighbour in `{f₁, fk}`. -/
private theorem yComplete_adj_ends_of_short_opposite [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {Y : Set V} (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hSlen : S.length = 2)
    (hQ : IsPathFrom G Q q₁ q₂) (hQlen : Q.length = 2)
    (hR : IsPathFrom G R r₁ r₂) (hRlen : R.length = 2)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R) (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y) (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    (hq2c : VertexComplete G q₂ Y) (hr1c : VertexComplete G r₁ Y) (h21 : ¬ G.Adj q₂ r₁) :
    ∀ w : V, VertexComplete G w Y → ∃ z ∈ ([f₁, fk] : List V), G.Adj w z := by
  have hf₁S := (isPathFrom_ends_mem hS).1
  have hfkS := (isPathFrom_ends_mem hS).2
  have hq₂Q := (isPathFrom_ends_mem hQ).2
  have hr₁R := (isPathFrom_ends_mem hR).1
  have hfne : f₁ ≠ fk := path_ends_ne hS (by omega)
  have hqne : q₁ ≠ q₂ := path_ends_ne hQ (by omega)
  have hrne : r₁ ≠ r₂ := path_ends_ne hR (by omega)
  let T : List V := [r₁, f₁, fk, q₂]
  have hr₁f₁ : G.Adj r₁ f₁ := ((hSR f₁ hf₁S r₁ hr₁R).mpr (Or.inl ⟨rfl, rfl⟩)).symm
  have hf₁fk : G.Adj f₁ fk := isPathFrom_ends_adj_of_length_one hS (by rw [pathLength.eq_1, hSlen])
  have hfkq₂ : G.Adj fk q₂ := (hSQ fk hfkS q₂ hq₂Q).mpr (Or.inr ⟨rfl, rfl⟩)
  have hr₁fk : ¬ G.Adj r₁ fk := fun ha =>
    ((hSR fk hfkS r₁ hr₁R).mp ha.symm).elim (fun hh => hfne hh.1.symm) (fun hh => hrne hh.2)
  have hf₁q₂ : ¬ G.Adj f₁ q₂ := fun ha =>
    ((hSQ f₁ hf₁S q₂ hq₂Q).mp ha).elim (fun hh => hqne hh.2.symm) (fun hh => hfne hh.1)
  have hTpath : IsPathFrom G T r₁ q₂ := by
    refine ⟨isPathList_four ?_ hr₁f₁ hf₁fk hfkq₂ hr₁fk (fun ha => h21 ha.symm) hf₁q₂, rfl, rfl⟩
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (he | he | he)
      · exact hSRdisj f₁ hf₁S (he ▸ hr₁R)
      · exact hSRdisj fk hfkS (he ▸ hr₁R)
      · exact hQRdisj q₂ hq₂Q (he ▸ hr₁R)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (he | he)
      · exact hfne he
      · exact hSQdisj f₁ hf₁S (he ▸ hq₂Q)
    · simp only [List.mem_singleton]
      exact fun he => hSQdisj fk hfkS (he ▸ hq₂Q)
  have hTY : ∀ x ∈ T, x ∉ Y := fun x hx => by
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact hRY r₁ hr₁R
    · rw [hx]; exact hSY f₁ hf₁S
    · rw [hx]; exact hSY fk hfkS
    · rw [hx]; exact hQY q₂ hq₂Q
  have hTnoedge : ¬ ∃ u ∈ T, ∃ v ∈ T, EdgeComplete G Y u v := by
    rintro ⟨u, hu, v, hv, huv⟩
    have ends : ∀ z ∈ T, VertexComplete G z Y → z = r₁ ∨ z = q₂ := fun z hz hzc => by
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz | hz | hz
      · exact Or.inl hz
      · exact absurd (hz ▸ hzc) (hSnc f₁ hf₁S)
      · exact absurd (hz ▸ hzc) (hSnc fk hfkS)
      · exact Or.inr hz
    rcases ends u hu huv.2.1 with rfl | rfl <;> rcases ends v hv huv.2.2 with rfl | rfl
    · exact G.irrefl huv.1
    · exact h21 huv.1.symm
    · exact h21 huv.1
    · exact G.irrefl huv.1
  have hTresult := exists_interior_adj_of_vertexComplete G hBerge Y hYanti T r₁ q₂ hTpath hTY
    (by simp only [T, pathLength]; exact ⟨1, rfl⟩) hr1c hq2c hTnoedge
  intro w hwc
  obtain ⟨z, hz, hwz⟩ := hTresult w hwc
  exact ⟨z, by simpa [T, interior] using hz, hwz⟩

/-- Oriented crossed-bridge case where the bridge `q₁r₂` is present. -/
private theorem opposite_tracks_oriented_false [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {Y : Set V} (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R) (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R, (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔ (x = q₁ ∧ y = r₂ ∧ G.Adj q₁ r₂) ∨ (x = q₂ ∧ y = r₁ ∧ G.Adj q₂ r₁)))
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y) (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    {c d e g : V}
    (hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d}) (hcdadj : G.Adj c d)
    (hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g}) (hegadj : G.Adj e g)
    (hQeven : Even (S.length + Q.length))
    (h12 : G.Adj q₁ r₂)
    (h12complete : G.Adj q₁ r₂ → VertexComplete G q₁ Y ∧ VertexComplete G r₂ Y)
    (h21complete : G.Adj q₂ r₁ → VertexComplete G q₂ Y ∧ VertexComplete G r₁ Y)
    (hshort : Q.length = 2 → R.length = 2 → G.Adj q₁ r₂ → G.Adj q₂ r₁ → False)
    (hfinal : S.length = 2 → (∀ w : V, VertexComplete G w Y →
      ∃ z ∈ ([f₁, fk] : List V), G.Adj w z) → False) : False := by
  have ⟨hF5, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _, _⟩ := hF5
  obtain ⟨hq₁c, hr₂c⟩ := h12complete h12
  have h21 : ¬ G.Adj q₂ r₁ := fun h21 => by
    obtain ⟨hq₂c, hr₁c⟩ := h21complete h21
    exact hshort (length_two_of_complete_ends hQ hQ2 hQc hcdadj hq₁c hq₂c)
      (length_two_of_complete_ends hR hR2 hRc hegadj hr₁c hr₂c) h12 h21
  have hQpar : Even Q.length := even_length_of_cross_bridge hBerge hS hS2 hQ hQ2 hR
    hSQdisj hSRdisj hQRdisj hSQ hSR hQR h12 h21
  have hRpar : Even R.length := by
    have hRrev := even_length_of_cross_bridge hBerge (isPathFrom_reverse hS) (by simpa using hS2)
      (isPathFrom_reverse hR) (by simpa using hR2) (isPathFrom_reverse hQ)
      (fun x hx hxR => hSRdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxR))
      (fun x hx hxQ => hSQdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hxQ))
      (fun x hx hxQ => hQRdisj x (List.mem_reverse.mp hxQ) (List.mem_reverse.mp hx))
      (fun x hx y hy => by
        rw [hSR x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy), or_comm])
      (fun x hx y hy => by
        rw [hSQ x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy), or_comm])
      (fun x hx y hy => by
        rw [SimpleGraph.adj_comm, hQR y (List.mem_reverse.mp hy) x (List.mem_reverse.mp hx)]
        exact ⟨fun h => h.elim (fun hh => Or.inl ⟨hh.2.1, hh.1, hh.2.2.symm⟩)
            (fun hh => Or.inr ⟨hh.2.1, hh.1, hh.2.2.symm⟩),
          fun h => h.elim (fun hh => Or.inl ⟨hh.2.1, hh.1, hh.2.2.symm⟩)
            (fun hh => Or.inr ⟨hh.2.1, hh.1, hh.2.2.symm⟩)⟩)
      h12.symm (fun h => h21 h.symm)
    simpa only [List.length_reverse] using hRrev
  have hSeven : Even S.length := by
    rw [Nat.even_iff] at hQpar hQeven ⊢; omega
  obtain ⟨hQlen, hRlen, hSlen⟩ := lengths_eq_two_of_opposite_tracks hF5 hYanti hS hS2 hQ hQ2 hR hR2
    hSQdisj hSRdisj hQRdisj hSQ hSR hQR hSY hQY hRY hSnc hQc hcdadj hRc hegadj
    hQpar hRpar hSeven hq₁c hr₂c h21
  have hq2c : VertexComplete G q₂ Y := by
    have hq'c := second_complete_of_pair hQ hQ2 hQc hcdadj hq₁c
    have he : Q[1]'(by omega) = q₂ :=
      (getElem_congr_idx Q (by omega) (by omega) (by omega)).trans
        (getElem_last_of_getLast? hQ.2.2 (by omega))
    rwa [← he]
  have hr1c : VertexComplete G r₁ Y := by
    have hr'c := penultimate_complete_of_pair hR hR2 hRc hegadj hr₂c
    have he : R[R.length - 2]'(by omega) = r₁ :=
      (getElem_congr_idx R (by omega) (by omega) (by omega)).trans
        (getElem_zero_of_head? hR.2.1 (by omega))
    rwa [← he]
  exact hfinal hSlen (yComplete_adj_ends_of_short_opposite hBerge hYanti hS hSlen hQ hQlen hR hRlen
    hSQdisj hSRdisj hQRdisj hSQ hSR hSY hQY hRY hSnc hq2c hr1c h21)

/-- The version with crossed bridges. Let `Q` and `R` be tracks attached to the path `S` from `f₁`
to `f_k`, where the possible bridges are `q₁r₂` and `q₂r₁`, and each bridge has `Y`-complete ends.
Under the stated parity conditions and the two excluded small cases, we get a contradiction. If no
bridge exists, the three paths form the forbidden banister configuration. Otherwise the two tracks
are exchanged if needed and the oriented argument applies. -/
theorem opposite_tracks_false [Finite V] {G : SimpleGraph V} (hG : InF6 G) {Y : Set V}
    (hYanti : AnticonnectedSet G Y)
    {S Q R : List V} {f₁ fk q₁ q₂ r₁ r₂ : V}
    (hS : IsPathFrom G S f₁ fk) (hS2 : 2 ≤ S.length)
    (hQ : IsPathFrom G Q q₁ q₂) (hQ2 : 2 ≤ Q.length)
    (hR : IsPathFrom G R r₁ r₂) (hR2 : 2 ≤ R.length)
    (hSQdisj : ∀ x ∈ S, x ∉ Q) (hSRdisj : ∀ x ∈ S, x ∉ R)
    (hQRdisj : ∀ x ∈ Q, x ∉ R)
    (hSQ : ∀ x ∈ S, ∀ y ∈ Q,
      (G.Adj x y ↔ (x = f₁ ∧ y = q₁) ∨ (x = fk ∧ y = q₂)))
    (hSR : ∀ x ∈ S, ∀ y ∈ R,
      (G.Adj x y ↔ (x = f₁ ∧ y = r₁) ∨ (x = fk ∧ y = r₂)))
    (hQR : ∀ x ∈ Q, ∀ y ∈ R,
      (G.Adj x y ↔
        (x = q₁ ∧ y = r₂ ∧ G.Adj q₁ r₂) ∨
        (x = q₂ ∧ y = r₁ ∧ G.Adj q₂ r₁)))
    (hSY : ∀ x ∈ S, x ∉ Y) (hQY : ∀ x ∈ Q, x ∉ Y)
    (hRY : ∀ x ∈ R, x ∉ Y)
    (hSnc : ∀ x ∈ S, ¬ VertexComplete G x Y)
    {c d e g : V}
    (hQc : {x : V | x ∈ Q ∧ VertexComplete G x Y} = {c, d})
    (hcdadj : G.Adj c d)
    (hRc : {x : V | x ∈ R ∧ VertexComplete G x Y} = {e, g})
    (hegadj : G.Adj e g)
    (hQeven : Even (S.length + Q.length))
    (hReven : Even (S.length + R.length))
    (h12complete : G.Adj q₁ r₂ →
      VertexComplete G q₁ Y ∧ VertexComplete G r₂ Y)
    (h21complete : G.Adj q₂ r₁ →
      VertexComplete G q₂ Y ∧ VertexComplete G r₁ Y)
    (hshort : Q.length = 2 → R.length = 2 →
      G.Adj q₁ r₂ → G.Adj q₂ r₁ → False)
    (hfinal : S.length = 2 → (∀ w : V, VertexComplete G w Y →
      ∃ z ∈ ([f₁, fk] : List V), G.Adj w z) → False) : False := by
  by_cases h12 : G.Adj q₁ r₂
  · exact opposite_tracks_oriented_false hG hYanti hS hS2 hQ hQ2 hR hR2
      hSQdisj hSRdisj hQRdisj hSQ hSR hQR hSY hQY hRY hSnc
      hQc hcdadj hRc hegadj hQeven h12 h12complete h21complete hshort hfinal
  by_cases h21 : G.Adj q₂ r₁
  · have hRQdisj : ∀ x ∈ R, x ∉ Q := fun x hxR hxQ => hQRdisj x hxQ hxR
    have hRQ : ∀ x ∈ R, ∀ y ∈ Q,
        (G.Adj x y ↔
          (x = r₁ ∧ y = q₂ ∧ G.Adj r₁ q₂) ∨ (x = r₂ ∧ y = q₁ ∧ G.Adj r₂ q₁)) := by
      intro x hx y hy
      rw [SimpleGraph.adj_comm, hQR y hy x hx]
      exact ⟨fun h => h.elim (fun hh => Or.inr ⟨hh.2.1, hh.1, hh.2.2.symm⟩)
          (fun hh => Or.inl ⟨hh.2.1, hh.1, hh.2.2.symm⟩),
        fun h => h.elim (fun hh => Or.inr ⟨hh.2.1, hh.1, hh.2.2.symm⟩)
          (fun hh => Or.inl ⟨hh.2.1, hh.1, hh.2.2.symm⟩)⟩
    exact opposite_tracks_oriented_false hG hYanti hS hS2 hR hR2 hQ hQ2
      hSRdisj hSQdisj hRQdisj hSR hSQ hRQ hSY hRY hQY hSnc
      hRc hegadj hQc hcdadj hReven h21.symm
      (fun ha => have hh := h21complete ha.symm; ⟨hh.2, hh.1⟩)
      (fun ha => have hh := h12complete ha.symm; ⟨hh.2, hh.1⟩)
      (fun hRlen hQlen hrq hqr => hshort hQlen hRlen hqr.symm hrq.symm) hfinal
  · have hanti : ∀ x ∈ Q, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy hxy =>
      ((hQR x hx y hy).mp hxy).elim (fun hh => h12 hh.2.2) (fun hh => h21 hh.2.2)
    exact no_banister hG hYanti hS hS2 hQ hQ2 hR hR2
      hSQdisj hSRdisj hQRdisj hSQ hSR hanti hSY hQY hRY hSnc
      hQc hcdadj hRc hegadj

end PaperLib.PerfectGraph
