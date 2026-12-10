/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.LeapLeftPattern
import Mathlib.Tactic.TypeStar

/-!
# The right case of an antipath across a path

The right case is the left case applied to the reversed path and reversed antipath.

## Main results

* `leap_right_nonedges`: the nonedges in the right case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Equal list indices give equal elements. -/
private theorem getElem_eq_of_eq {W : Type*} {l : List W} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- A vertex in the five-vertex window of `p` around `s` lies in the mirrored window of
`p.reverse`. -/
private theorem mem_reverse_window {p : List V} {s : ℕ}
    (hs1 : 2 ≤ s) (hsright : s ≤ p.length - 3)
    {z : V} (hz : z ∈ (p.drop (s - 2)).take 5) :
    z ∈ (p.reverse.drop (p.length - s - 3)).take 5 := by
  have hprlen : p.reverse.length = p.length := List.length_reverse
  have h5a : s + 2 - (s - 2) + 1 = 5 := by omega
  have hzslice : z ∈ (p.drop (s - 2)).take (s + 2 - (s - 2) + 1) := by rwa [h5a]
  obtain ⟨k, hk, hsk, hks, hkz⟩ :=
    (mem_slice_iff p (i := s - 2) (j := s + 2) (by omega) (by omega)).mp hzslice
  have hkr : p.length - 1 - k < p.reverse.length := by omega
  have hprkr : p.reverse[p.length - 1 - k]'hkr = z := by
    simp only [List.getElem_reverse]
    exact (getElem_eq_of_eq _ _ (by omega)).trans hkz
  have hzrevSlice :
      z ∈ (p.reverse.drop (p.length - s - 3)).take (p.length - s + 1 - (p.length - s - 3) + 1) :=
    (mem_slice_iff p.reverse (by omega) (by omega)).2
      ⟨p.length - 1 - k, hkr, by omega, by omega, hprkr⟩
  have h5b : p.length - s + 1 - (p.length - s - 3) + 1 = 5 := by omega
  rwa [h5b] at hzrevSlice

/-- In the right case, `s ≤ m - 3`, and the only nonedges between the five vertices of `p` from `p[s
- 2]` on and the vertices of `q` are `p[s - 1]` with the first vertex of `q`, `p[s]` with the last
vertex of `q`, and `p[s + 1]` with the first vertex of `q`. -/
theorem leap_right_nonedges [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (m n s : ℕ) (p q : List V)
    (hp : IsPathList G p) (hpm : p.length = m)
    (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    (hqn : q.length = n) (hn2 : 2 ≤ n) (hnodd : Odd n)
    (hQ : IsAntipathFrom G (p[s - 1] :: (q ++ [p[s]])) p[s - 1] p[s])
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y)
    (w : V) (hw : w ∈ p.drop (s + 1)) (x : V) (hx : x ∈ p.drop (s + 1))
    (hwx : ¬ Gᶜ.Adj w x)
    (hW : IsPathList Gᶜ (w :: ((q ++ [p[s]]) ++ [x]))) :
    s ≤ m - 3 ∧ ∀ z ∈ (p.drop (s - 2)).take 5, ∀ y ∈ q,
      (¬ G.Adj z y ↔
        (z = p[s - 1] ∧ y = q[0]) ∨ (z = p[s] ∧ y = q[n - 1]) ∨
          (z = p[s + 1] ∧ y = q[0])) := by
  have := Fintype.ofFinite V
  classical
  let t : ℕ := m - s
  let pr : List V := p.reverse
  let qr : List V := q.reverse
  have hprlen : pr.length = m := by simp only [pr, List.length_reverse, hpm]
  have hqrlen : qr.length = n := by simp only [qr, List.length_reverse, hqn]
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  have htle : t ≤ m - 2 := by dsimp only [t]; omega
  have hpr_tm1 : pr[t - 1]'(by omega) = p[s]'(by omega) := by
    simp only [pr, List.getElem_reverse]; exact getElem_eq_of_eq _ _ (by dsimp only [t]; omega)
  have hpr_t : pr[t]'(by omega) = p[s - 1]'(by omega) := by
    simp only [pr, List.getElem_reverse]; exact getElem_eq_of_eq _ _ (by dsimp only [t]; omega)
  have htake : pr.take (t - 1) = (p.drop (s + 1)).reverse := by
    simp only [pr, List.take_reverse]; congr 2; dsimp only [t]; omega
  have hdrop : pr.drop (t + 1) = (p.take (s - 1)).reverse := by
    simp only [pr, List.drop_reverse]; congr 2; dsimp only [t]; omega
  have hqleft' : ∀ z ∈ qr, ∃ y ∈ pr.take (t - 1), G.Adj z y := fun z hz => by
    obtain ⟨y, hy, hzy⟩ := hqright z (List.mem_reverse.mp hz)
    exact ⟨y, by rw [htake, List.mem_reverse]; exact hy, hzy⟩
  have hqright' : ∀ z ∈ qr, ∃ y ∈ pr.drop (t + 1), G.Adj z y := fun z hz => by
    obtain ⟨y, hy, hzy⟩ := hqleft z (List.mem_reverse.mp hz)
    exact ⟨y, by rw [hdrop, List.mem_reverse]; exact hy, hzy⟩
  have hQrev : IsAntipathFrom G (p[s] :: (qr ++ [p[s - 1]])) p[s] p[s - 1] := by
    simpa only [qr, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append,
      List.append_assoc] using isAntipathFrom_reverse hQ
  have hQ' : IsAntipathFrom G (pr[t - 1] :: (qr ++ [pr[t]])) pr[t - 1] pr[t] := by
    simpa only [hpr_tm1, hpr_t] using hQrev
  have hx' : x ∈ pr.take (t - 1) := by rw [htake, List.mem_reverse]; exact hx
  have hw' : w ∈ pr.take (t - 1) := by rw [htake, List.mem_reverse]; exact hw
  have hWrev : IsPathList Gᶜ (x :: ((p[s] :: qr) ++ [w])) := by
    simpa only [qr, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append,
      List.append_assoc] using isPathList_reverse hW
  have hW' : IsPathList Gᶜ (x :: ((pr[t - 1] :: qr) ++ [w])) := by
    simpa only [hpr_tm1] using hWrev
  obtain ⟨ht3, hpat⟩ := leap_left_nonedges G hG m n t pr qr (isPathList_reverse hp) hprlen
    ht2 htle hqrlen hn2 hnodd hQ' hqleft' hqright' x hx' w hw' (fun hadj => hwx hadj.symm) hW'
  have hsright : s ≤ m - 3 := by dsimp only [t] at ht3; omega
  have hpr_tm2 : pr[t - 2]'(by omega) = p[s + 1]'(by omega) := by
    simp only [pr, List.getElem_reverse]; exact getElem_eq_of_eq _ _ (by dsimp only [t]; omega)
  have hqr_last : qr[n - 1]'(by omega) = q[0]'(by omega) := by
    simp only [qr, List.getElem_reverse]; exact getElem_eq_of_eq _ _ (by omega)
  have hqr_zero : qr[0]'(by omega) = q[n - 1]'(by omega) := by
    simp only [qr, List.getElem_reverse]; exact getElem_eq_of_eq _ _ (by omega)
  refine ⟨hsright, fun z hz y hy => ?_⟩
  have hzrev : z ∈ (pr.drop (t - 3)).take 5 := by
    have hwin := mem_reverse_window hs1 (by omega) hz
    have hidx : p.length - s - 3 = t - 3 := by dsimp only [t]; omega
    rwa [hidx] at hwin
  have hiff := hpat z hzrev y (List.mem_reverse.mpr hy)
  rw [hpr_tm2, hpr_tm1, hpr_t, hqr_last, hqr_zero] at hiff
  rw [hiff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

end PaperLib.PerfectGraph
