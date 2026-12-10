/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteRuns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Replacing a rim vertex by a path

Let `(C, Y)` be a wheel. Suppose `c₁-c₂-c₃` is a subpath of `C` with all three vertices
`Y`-complete, and `c₁-p₁-⋯-p_k-c₃` is a path whose interior avoids `C ∪ Y`, has no `Y`-complete
vertex, and has no neighbour on `C` other than `c₁, c₂, c₃`. This file shows that replacing `c₂` by
the interior of this path gives a hole of length at least six with exactly two fewer `Y`-complete
edges.

## Main results

* `exists_rim_surgery_of_wheel`: the new rim

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Cancels a common right summand in a modular congruence. -/
private theorem mod_cancel_add_right {n a b c : ℕ} (h : (a + c) % n = (b + c) % n) :
    a % n = b % n := Nat.ModEq.add_right_cancel' c h

/-- On a hole `C`, `C[(a + r) % n]` and `C[(b + r) % n]` are distinct for distinct `a, b < n`,
and are adjacent iff `a` and `b` are cyclically consecutive modulo `n`. -/
private theorem hole_shifted_ne_and_adj (hC : IsHoleList G C) (hn : 0 < C.length) (r : ℕ) :
    (∀ a b : ℕ, a < C.length → b < C.length → a ≠ b →
      C[(a + r) % C.length]'(Nat.mod_lt _ hn) ≠ C[(b + r) % C.length]'(Nat.mod_lt _ hn)) ∧
    (∀ a b : ℕ, a < C.length → b < C.length →
      (G.Adj (C[(a + r) % C.length]'(Nat.mod_lt _ hn))
          (C[(b + r) % C.length]'(Nat.mod_lt _ hn)) ↔
        (b = (a + 1) % C.length ∨ a = (b + 1) % C.length))) := by
  refine ⟨fun a b ha hb hab => hole_ne_of_ne_index hC _ _ fun h => hab ?_, fun a b ha hb => ?_⟩
  · have h2 : a % C.length = b % C.length := mod_cancel_add_right h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  · rw [hole_adj_iff hC (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.mod_add_mod]
    have e1 : ((b + r) % C.length = (a + r + 1) % C.length) ↔ b = (a + 1) % C.length := by
      rw [show a + r + 1 = (a + 1) + r from by omega]
      refine ⟨fun h => ?_, fun h => add_mod_congr (by rwa [Nat.mod_eq_of_lt hb]) r⟩
      have h2 := mod_cancel_add_right h; rwa [Nat.mod_eq_of_lt hb] at h2
    have e2 : ((a + r) % C.length = (b + r + 1) % C.length) ↔ a = (b + 1) % C.length := by
      rw [show b + r + 1 = (b + 1) + r from by omega]
      refine ⟨fun h => ?_, fun h => add_mod_congr (by rwa [Nat.mod_eq_of_lt ha]) r⟩
      have h2 := mod_cancel_add_right h; rwa [Nat.mod_eq_of_lt ha] at h2
    rw [e1, e2]

/-- Deleting the middle vertex `c₂` of a consecutive triple `[c₁, c₂, c₃]` from a hole `C` yields
an arc `A = (C.rotate (q + 2)).take (C.length - 1)` from `c₃` to `c₁` with shifted indexing. -/
private theorem rim_surgery_arc_facts
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    (c₁ c₂ c₃ : V) (q : ℕ) (hblock : [c₁, c₂, c₃] <+: C.rotate q) :
    let r := q + 2
    let A := (C.rotate r).take (C.length - 1)
    C[(0 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₃ ∧
    C[(C.length - 2 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₁ ∧
    C[(C.length - 1 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₂ ∧
    A.length = C.length - 1 ∧
    IsPathFrom G A c₃ c₁ ∧
    (∀ (t : ℕ) (ht : t < A.length),
      A[t]'ht = C[(t + r) % C.length]'(Nat.mod_lt _ (by omega))) ∧
    (∀ x : V, x ∈ A ↔ (x ∈ C ∧ x ≠ c₂)) ∧
    c₁ ≠ c₃ ∧ ¬ G.Adj c₁ c₃ := by
  have hn : 0 < C.length := by omega
  have gidx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a = b →
      (C[a]'ha) = (C[b]'hb) := by intro a b ha hb h; subst h; rfl
  have hmodeq : ∀ a b : ℕ, a = b → a % C.length = b % C.length := by intro a b h; rw [h]
  have hrlen : (C.rotate q).length = C.length := by simp
  have hc0 : (C[(0 + q) % C.length]'(Nat.mod_lt _ hn)) = c₁ :=
    (getElem_rotate_eq hn (by omega)).symm.trans
      (by simpa using (hblock.getElem (i := 0) (by simp)).symm)
  have hc1 : (C[(1 + q) % C.length]'(Nat.mod_lt _ hn)) = c₂ :=
    (getElem_rotate_eq hn (by omega)).symm.trans
      (by simpa using (hblock.getElem (i := 1) (by simp)).symm)
  have hc2 : (C[(2 + q) % C.length]'(Nat.mod_lt _ hn)) = c₃ :=
    (getElem_rotate_eq hn (by omega)).symm.trans
      (by simpa using (hblock.getElem (i := 2) (by simp)).symm)
  set r : ℕ := q + 2 with hrdef
  have hpos3 : (C[(0 + r) % C.length]'(Nat.mod_lt _ hn)) = c₃ :=
    (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (hmodeq (0 + r) (2 + q) (by omega))).trans hc2
  have hpos1 : (C[(C.length - 2 + r) % C.length]'(Nat.mod_lt _ hn)) = c₁ := by
    refine Eq.trans (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_) hc0
    rw [hrdef, show C.length - 2 + (q + 2) = C.length + (0 + q) from by omega, Nat.add_mod_left]
  have hpos2 : (C[(C.length - 1 + r) % C.length]'(Nat.mod_lt _ hn)) = c₂ := by
    refine Eq.trans (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_) hc1
    rw [hrdef, show C.length - 1 + (q + 2) = C.length + (1 + q) from by omega, Nat.add_mod_left]
  obtain ⟨hshift_ne, hshift_adj⟩ := hole_shifted_ne_and_adj hC hn r
  let A : List V := (C.rotate r).take (C.length - 1)
  have hAlen : A.length = C.length - 1 := by
    simp only [A, List.length_take, List.length_rotate]; omega
  have hAget : ∀ (t : ℕ) (ht : t < A.length),
      (A[t]'ht) = C[(t + r) % C.length]'(Nat.mod_lt _ hn) := fun t ht => by
    rw [getElem_rotate_take hn ht]
    exact gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (hmodeq (r + t) (t + r) (by omega))
  have hApath : IsPathFrom G A c₃ c₁ := by
    rw [← hpos3, ← hpos1]
    exact isPathFrom_rotate_take hC (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega)
      (hmodeq r (0 + r) (by omega)) (hmodeq (r + (C.length - 1) - 1) (C.length - 2 + r) (by omega))
  have hAmem : ∀ x : V, x ∈ A ↔ (x ∈ C ∧ x ≠ c₂) := fun x => by
    constructor
    · intro hx
      obtain ⟨t, ht, htx⟩ := List.getElem_of_mem hx
      rw [hAget t ht] at htx
      refine ⟨htx ▸ List.getElem_mem _, ?_⟩
      rw [← htx, ← hpos2]
      exact hshift_ne t (C.length - 1) (by omega) (by omega) (by omega)
    · rintro ⟨hxC, hxp⟩
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxC
      obtain ⟨t, ht, hteq⟩ := exists_offset_mod_eq hn r i
      have htlt : t < C.length - 1 := by
        rcases Nat.lt_or_ge t (C.length - 1) with h | h
        · exact h
        · exfalso; have hte : t = C.length - 1 := by omega
          refine hxp ?_; rw [← hix, ← hpos2]
          refine gidx i _ hi (Nat.mod_lt _ hn) ?_
          rw [hte, Nat.mod_eq_of_lt hi] at hteq
          rw [show C.length - 1 + r = r + (C.length - 1) from by omega]; exact hteq.symm
      have hval : (A[t]'(by omega)) = x := by
        rw [hAget t (by omega), ← hix]
        refine gidx _ i (Nat.mod_lt _ hn) hi ?_
        rw [show t + r = r + t from by omega, hteq, Nat.mod_eq_of_lt hi]
      exact hval ▸ List.getElem_mem _
  have hp13 : c₁ ≠ c₃ := by
    rw [← hpos1, ← hpos3]; exact hshift_ne (C.length - 2) 0 (by omega) (by omega) (by omega)
  have hnadj13 : ¬ G.Adj c₁ c₃ := by
    rw [← hpos1, ← hpos3, hshift_adj (C.length - 2) 0 (by omega) (by omega)]
    rintro (h | h)
    · rw [Nat.mod_eq_of_lt (show C.length - 2 + 1 < C.length from by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (show (0 : ℕ) + 1 < C.length from by omega)] at h; omega
  exact ⟨hpos3, hpos1, hpos2, hAlen, hApath, hAget, hAmem, hp13, hnadj13⟩

/-- Gluing the rim arc `A` with `interior P` yields a hole `E = A ++ interior P` of length at least
six avoiding `Y`. -/
private theorem rim_surgery_hole
    (hn6 : 6 ≤ C.length) (hCY : ∀ v ∈ C, v ∉ Y)
    {c₁ c₂ c₃ : V} {r : ℕ} {A P : List V}
    (hAlen : A.length = C.length - 1) (hApath : IsPathFrom G A c₃ c₁)
    (hAget : ∀ (t : ℕ) (ht : t < A.length),
      A[t]'ht = C[(t + r) % C.length]'(Nat.mod_lt _ (by omega)))
    (hAmem : ∀ x : V, x ∈ A ↔ (x ∈ C ∧ x ≠ c₂))
    (hp13 : c₁ ≠ c₃) (hnadj13 : ¬ G.Adj c₁ c₃)
    (hP : IsPathFrom G P c₁ c₃)
    (hPC : ∀ w ∈ interior P, w ∉ C) (hPY : ∀ w ∈ interior P, w ∉ Y)
    (hPno : ∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) :
    let E := A ++ interior P
    IsHoleList G E ∧ E.length = (C.length - 1) + (interior P).length ∧ 6 ≤ E.length ∧
    1 ≤ (interior P).length ∧
    (∀ (t : ℕ) (ht : t < E.length), t < C.length - 1 →
      E[t]'ht = C[(t + r) % C.length]'(Nat.mod_lt _ (by omega))) ∧
    (∀ (t : ℕ) (ht : t < E.length), C.length - 1 ≤ t → E[t]'ht ∈ interior P) ∧
    (∀ x : V, x ∈ E ↔ ((x ∈ C ∧ x ≠ c₂) ∨ x ∈ interior P)) ∧
    (∀ v ∈ E, v ∉ Y) := by
  have hPl : IsPathList G P := hP.1
  have hPpos : 0 < P.length := path_length_pos hPl
  have gidxP : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a = b →
      (P[a]'ha) = (P[b]'hb) := by intro a b ha hb h; subst h; rfl
  have hP0 : (P[0]'hPpos) = c₁ := getElem_zero_of_head? hP.2.1 hPpos
  have hPlast : (P[P.length - 1]'(by omega)) = c₃ := getElem_last_of_getLast? hP.2.2 hPpos
  have hPlen3 : 3 ≤ P.length := by
    by_contra hcon
    rcases Nat.lt_or_ge P.length 2 with h | h
    · refine hp13 ?_
      rw [← hP0, ← hPlast]
      exact gidxP 0 (P.length - 1) hPpos (by omega) (by omega)
    · refine hnadj13 ?_
      rw [← hP0, ← hPlast]
      have hadj : G.Adj (P[0]'hPpos) (P[0 + 1]'(by omega)) := path_adj_succ hPl (by omega)
      rw [gidxP (P.length - 1) (0 + 1) (by omega) (by omega) (by omega)]
      exact hadj
  have hIlen : (interior P).length = P.length - 2 := length_interior P
  have hIpath : IsPathFrom G (interior P) (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
    isPathFrom_interior hPl hPlen3
  have hdisj : ∀ x ∈ A, x ∉ interior P := fun x hx hxI => hPC x hxI ((hAmem x).mp hx).1
  have hcross : ∀ x ∈ A, ∀ y ∈ interior P,
      (G.Adj x y ↔ (x = c₁ ∧ y = (P[1]'(by omega))) ∨
        (x = c₃ ∧ y = (P[P.length - 2]'(by omega)))) := by
    intro x hx y hy
    obtain ⟨hxC, hxp2⟩ := (hAmem x).mp hx
    obtain ⟨j, hj, hj1, hj2, hjy⟩ := exists_getElem_of_mem_interior hPl hy
    constructor
    · intro hadj
      by_cases hxp1 : x = c₁
      · refine Or.inl ⟨hxp1, ?_⟩
        rw [hxp1, ← hP0, ← hjy] at hadj
        have hres := (path_adj_iff hPl hPpos hj).mp hadj
        rw [← hjy]; exact gidxP j 1 hj (by omega) (by omega)
      · by_cases hxp3 : x = c₃
        · refine Or.inr ⟨hxp3, ?_⟩
          rw [hxp3, ← hPlast, ← hjy] at hadj
          have hres := (path_adj_iff hPl (show P.length - 1 < P.length from by omega) hj).mp hadj
          rw [← hjy]; exact gidxP j (P.length - 2) hj (by omega) (by omega)
        · exact absurd hadj (fun hh => hPno y hy x hxC hxp1 hxp2 hxp3 hh.symm)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← hP0]; exact path_adj_succ hPl (by omega)
      · rw [← hPlast]
        exact (path_adj_iff hPl (show P.length - 1 < P.length from by omega)
          (show P.length - 2 < P.length from by omega)).mpr (Or.inr (by omega))
  have hElen : (A ++ interior P).length = (C.length - 1) + (interior P).length := by
    simp only [List.length_append, hAlen]
  have hEhole : IsHoleList G (A ++ interior P) := glue_hole hApath hIpath hdisj hcross (by omega)
  refine ⟨hEhole, hElen, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro t ht ht2
    rw [List.getElem_append_left (by omega)]
    exact hAget t (by omega)
  · intro t ht ht2
    rw [List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  · intro x
    rw [List.mem_append, hAmem x]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hCY v ((hAmem v).mp h).1
    · exact hPY v h

/-- If no vertex of `E` at index `i ≥ m + 1` is `Y`-complete, then `cycCount G Y E` stabilizes at
`m`. -/
private theorem cycCount_eq_prefix_of_tail_not_complete {E : List V} {m : ℕ}
    (hEhole : IsHoleList G E) (hm : m + 2 ≤ E.length)
    (hcvE2 : ∀ i : ℕ, m + 1 ≤ i → i < E.length → ¬ CycVert G Y E i) :
    cycCount G Y E E.length = cycCount G Y E m := by
  classical
  have hnoceE : ∀ t : ℕ, m + t < E.length → ¬ CycEdge G Y E (m + t) := fun t ht hce => by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · refine hcvE2 (m + 1) (by omega) (by omega) ?_
      refine (cycVert_congr (C := E) (a := m + 0 + 1) (b := m + 1)
        (by rw [show m + 0 + 1 = m + 1 from by omega])).mp ?_
      exact cycVert_succ_of_cycEdge hEhole hce
    · exact hcvE2 (m + t) (by omega) (by omega) (cycVert_of_cycEdge hEhole hce)
  have hsplit := cycCount_add (G := G) (Y := Y) (C := E) m (E.length - m)
  rw [show m + (E.length - m) = E.length from by omega] at hsplit
  have hz : ∑ t ∈ Finset.range (E.length - m), (if CycEdge G Y E (m + t) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => ite_eq_right (hnoceE t (by rw [Finset.mem_range] at ht; omega))
  rw [hsplit, hz, Nat.add_zero]

/-- Replacing a `Y`-complete triple's middle vertex `c₂` by a path with no `Y`-complete internal
vertices drops the count of `Y`-complete rim edges by exactly two. -/
private theorem rim_surgery_yEdgeCount [Finite V]
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {c₁ c₂ c₃ : V} {r : ℕ} {P E : List V}
    (hpos3 : C[(0 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₃)
    (hpos1 : C[(C.length - 2 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₁)
    (hpos2 : C[(C.length - 1 + r) % C.length]'(Nat.mod_lt _ (by omega)) = c₂)
    (h₁ : VertexComplete G c₁ Y) (h₂ : VertexComplete G c₂ Y) (h₃ : VertexComplete G c₃ Y)
    (hPnc : ∀ w ∈ interior P, ¬ VertexComplete G w Y)
    (hEhole : IsHoleList G E) (hEge : C.length ≤ E.length)
    (hEget1 : ∀ (t : ℕ) (ht : t < E.length), t < C.length - 1 →
      E[t]'ht = C[(t + r) % C.length]'(Nat.mod_lt _ (by omega)))
    (hEget2 : ∀ (t : ℕ) (ht : t < E.length), C.length - 1 ≤ t → E[t]'ht ∈ interior P) :
    yEdgeCount G Y C = yEdgeCount G Y E + 2 := by
  have := Fintype.ofFinite V
  classical
  have hn : 0 < C.length := by omega
  have hmodeq : ∀ a b : ℕ, a = b → a % C.length = b % C.length := by intro a b h; rw [h]
  have hcv_shift : ∀ a : ℕ, (CycVert G Y C (a + r) ↔
      VertexComplete G (C[(a + r) % C.length]'(Nat.mod_lt _ hn)) Y) := fun a =>
    ⟨fun ⟨u, hu, huY⟩ => by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu; rwa [Option.some_inj.mp hu],
      fun h => ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), h⟩⟩
  have hcvp1 : CycVert G Y C (C.length - 2 + r) := (hcv_shift _).mpr (by rw [hpos1]; exact h₁)
  have hcvp2 : CycVert G Y C (C.length - 1 + r) := (hcv_shift _).mpr (by rw [hpos2]; exact h₂)
  have hcvp3 : CycVert G Y C (0 + r) := (hcv_shift _).mpr (by rw [hpos3]; exact h₃)
  have hcvE1 : ∀ i : ℕ, i < C.length - 1 → (CycVert G Y E i ↔ CycVert G Y C (i + r)) := by
    intro i hi
    have hiE : i < E.length := by omega
    have hgetE : E[i % E.length]? = C[(i + r) % C.length]? := by
      rw [Nat.mod_eq_of_lt hiE, List.getElem?_eq_getElem hiE, hEget1 i hiE hi,
        List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
    simp only [CycVert, hgetE]
  have hcvE2 : ∀ i : ℕ, C.length - 1 ≤ i → i < E.length → ¬ CycVert G Y E i := by
    rintro i hi1 hi2 ⟨u, hu, huY⟩
    rw [Nat.mod_eq_of_lt hi2, List.getElem?_eq_getElem hi2] at hu
    exact hPnc u ((Option.some_inj.mp hu).symm ▸ hEget2 i hi2 hi1) huY
  have hceE : ∀ i : ℕ, i < C.length - 2 → (CycEdge G Y E i ↔ CycEdge G Y C (r + i)) := by
    intro i hi
    rw [cycEdge_iff hEhole, cycEdge_iff hC, hcvE1 i (by omega), hcvE1 (i + 1) (by omega),
      cycVert_congr (a := i + r) (b := r + i) (hmodeq (i + r) (r + i) (by omega)),
      cycVert_congr (a := i + 1 + r) (b := r + i + 1)
        (hmodeq (i + 1 + r) (r + i + 1) (by omega))]
  have hEcount : cycCount G Y E E.length = cycCount G Y E (C.length - 2) :=
    cycCount_eq_prefix_of_tail_not_complete (Y := Y) (m := C.length - 2) hEhole (by omega)
      (fun i hi1 hi2 => hcvE2 i (by omega) hi2)
  have hCcount : cycCount G Y C (r + (C.length - 2))
      = cycCount G Y C r + cycCount G Y E (C.length - 2) := by
    have h1 := cycCount_add (G := G) (Y := Y) (C := C) r (C.length - 2)
    have h2 := cycCount_eq_sum (G := G) (Y := Y) (C := E) (C.length - 2)
    have h3 : ∑ t ∈ Finset.range (C.length - 2), (if CycEdge G Y C (r + t) then 1 else 0)
        = ∑ t ∈ Finset.range (C.length - 2), (if CycEdge G Y E t then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hce : CycEdge G Y E i
      · rw [ite_eq_left hce, ite_eq_left ((hceE i hi).mp hce)]
      · rw [ite_eq_right hce, ite_eq_right (fun h => hce ((hceE i hi).mpr h))]
    rw [h1, h3, ← h2]
  have hedge1 : CycEdge G Y C (r + (C.length - 2)) := (cycEdge_iff hC).mpr
    ⟨(cycVert_congr (hmodeq (C.length - 2 + r) (r + (C.length - 2)) (by omega))).mp hcvp1,
     (cycVert_congr (hmodeq (C.length - 1 + r) (r + (C.length - 2) + 1) (by omega))).mp hcvp2⟩
  have hedge2 : CycEdge G Y C (r + (C.length - 2) + 1) := (cycEdge_iff hC).mpr
    ⟨(cycVert_congr (hmodeq (C.length - 1 + r) (r + (C.length - 2) + 1) (by omega))).mp hcvp2,
     (cycVert_congr (a := 0 + r) (b := r + (C.length - 2) + 1 + 1) (by
       rw [show r + (C.length - 2) + 1 + 1 = (0 + r) + C.length from by omega,
         Nat.add_mod_right])).mp hcvp3⟩
  have hCtot : cycCount G Y C (r + C.length) = cycCount G Y C r + cycCount G Y C C.length :=
    cycCount_add_length r
  have hCstep : cycCount G Y C (r + C.length) = cycCount G Y C (r + (C.length - 2)) + 2 := by
    have s1 : cycCount G Y C (r + (C.length - 2) + 1)
        = cycCount G Y C (r + (C.length - 2)) + 1 := by rw [cycCount_succ, ite_eq_left hedge1]
    have s2 : cycCount G Y C (r + (C.length - 2) + 1 + 1)
        = cycCount G Y C (r + (C.length - 2) + 1) + 1 := by rw [cycCount_succ, ite_eq_left hedge2]
    rw [show r + C.length = r + (C.length - 2) + 1 + 1 from by omega, s2, s1]
  have hyC : yEdgeCount G Y C = cycCount G Y C C.length := by
    rw [yEdgeCount_def]; exact ncard_yEdges_eq_cycCount hC
  have hyE : yEdgeCount G Y E = cycCount G Y E E.length := by
    rw [yEdgeCount_def]; exact ncard_yEdges_eq_cycCount hEhole
  omega

/-- Core rim surgery construction given an explicit rotation index `q`. -/
private theorem core [Finite V]
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) (hCY : ∀ v ∈ C, v ∉ Y)
    (c₁ c₂ c₃ : V) (q : ℕ) (hblock : [c₁, c₂, c₃] <+: C.rotate q)
    (h₁ : VertexComplete G c₁ Y) (h₂ : VertexComplete G c₂ Y) (h₃ : VertexComplete G c₃ Y)
    (P : List V) (hP : IsPathFrom G P c₁ c₃)
    (hPC : ∀ w ∈ interior P, w ∉ C)
    (hPY : ∀ w ∈ interior P, w ∉ Y)
    (hPnc : ∀ w ∈ interior P, ¬ VertexComplete G w Y)
    (hPno : ∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) :
    ∃ C' : List V, IsHoleList G C' ∧ 6 ≤ holeLength C' ∧ (∀ v ∈ C', v ∉ Y) ∧
      (∀ v : V, v ∈ C' ↔ ((v ∈ C ∧ v ≠ c₂) ∨ v ∈ interior P)) ∧
      yEdgeCount G Y C = yEdgeCount G Y C' + 2 := by
  obtain ⟨hpos3, hpos1, hpos2, hAlen, hApath, hAget, hAmem, hp13, hnadj13⟩ :=
    rim_surgery_arc_facts hC hn6 c₁ c₂ c₃ q hblock
  obtain ⟨hEhole, hElen, hE6, hIpos, hEget1, hEget2, hEmem, hEmemY⟩ :=
    rim_surgery_hole hn6 hCY hAlen hApath hAget hAmem hp13 hnadj13 hP hPC hPY hPno
  have hEge : C.length ≤ ((C.rotate (q + 2)).take (C.length - 1) ++ interior P).length := by omega
  have hcount := rim_surgery_yEdgeCount hC hn6 hpos3 hpos1 hpos2 h₁ h₂ h₃ hPnc
    hEhole hEge hEget1 hEget2
  exact ⟨_, hEhole, by rw [holeLength]; omega, hEmemY, hEmem, hcount⟩

/-- Replacing `c₂` in a hole `C` by the interior of a path `P` between its neighbours `c₁` and `c₃`
yields a hole of length at least six with two fewer `Y`-complete edges. -/
private theorem exists_rim_surgery [Finite V]
    (hC : IsHoleList G C) (hn6 : 6 ≤ holeLength C) (hCY : ∀ v ∈ C, v ∉ Y)
    (c₁ c₂ c₃ : V) (P : List V)
    (hblock : ∃ k : ℕ, [c₁, c₂, c₃] <+: C.rotate k)
    (h₁ : VertexComplete G c₁ Y) (h₂ : VertexComplete G c₂ Y) (h₃ : VertexComplete G c₃ Y)
    (hP : IsPathFrom G P c₁ c₃)
    (hPCY : ∀ w ∈ interior P, w ∉ C ∧ w ∉ Y)
    (hPnc : ∀ w ∈ interior P, ¬ VertexComplete G w Y)
    (hPno : ∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) :
    ∃ C' : List V,
      IsHoleList G C' ∧
      6 ≤ holeLength C' ∧
      (∀ v ∈ C', v ∉ Y) ∧
      (∀ v : V, v ∈ C' ↔ ((v ∈ C ∧ v ≠ c₂) ∨ v ∈ interior P)) ∧
      yEdgeCount G Y C = yEdgeCount G Y C' + 2 ∧
      yEdgeCount G Y C'
        = yEdgeCount G Y C - 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, hk⟩ := hblock
  obtain ⟨C', hhole, hlen, hY, hmem, hcount⟩ :=
    core hC (by rw [holeLength] at hn6; exact hn6) hCY c₁ c₂ c₃ k hk h₁ h₂ h₃ P hP
      (fun w hw => (hPCY w hw).1) (fun w hw => (hPCY w hw).2) hPnc hPno
  exact ⟨C', hhole, hlen, hY, hmem, hcount, by omega⟩

/-- Let `(C, Y)` be a wheel and let `c₁, c₂, c₃` be consecutive `Y`-complete vertices of `C`. Let
`P` be a path from `c₁` to `c₃` whose interior avoids `C ∪ Y`, contains no `Y`-complete vertex, and
has no neighbour on `C` other than `c₁, c₂, c₃`. Then there is a hole `C'` of length at least six,
disjoint from `Y`, whose vertices are those of `C` other than `c₂` together with the interior of
`P`, and `C'` has exactly two fewer `Y`-complete edges than `C`. -/
theorem exists_rim_surgery_of_wheel [Finite V]
    (hw : IsWheel G C Y)
    (c₁ c₂ c₃ : V) (P : List V)
    (hblock : ∃ k : ℕ, [c₁, c₂, c₃] <+: C.rotate k)
    (h₁ : VertexComplete G c₁ Y) (h₂ : VertexComplete G c₂ Y) (h₃ : VertexComplete G c₃ Y)
    (hP : IsPathFrom G P c₁ c₃)
    (hPCY : ∀ w ∈ interior P, w ∉ C ∧ w ∉ Y)
    (hPnc : ∀ w ∈ interior P, ¬ VertexComplete G w Y)
    (hPno : ∀ w ∈ interior P, ∀ c ∈ C, c ≠ c₁ → c ≠ c₂ → c ≠ c₃ → ¬ G.Adj w c) :
    ∃ C' : List V,
      IsHoleList G C' ∧
      6 ≤ holeLength C' ∧
      (∀ v ∈ C', v ∉ Y) ∧
      (∀ v : V, v ∈ C' ↔ ((v ∈ C ∧ v ≠ c₂) ∨ v ∈ interior P)) ∧
      yEdgeCount G Y C = yEdgeCount G Y C' + 2 ∧
      yEdgeCount G Y C'
        = yEdgeCount G Y C - 2 := by
  exact exists_rim_surgery hw.isHoleList hw.six_le_holeLength hw.notMem c₁ c₂ c₃ P hblock h₁ h₂ h₃
    hP hPCY hPnc hPno

end PaperLib.PerfectGraph
