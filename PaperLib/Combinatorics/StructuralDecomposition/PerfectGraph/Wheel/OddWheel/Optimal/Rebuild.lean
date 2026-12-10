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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteRuns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Rebuilding the rim

Let `(C, Y)` be an odd wheel with the fewest `Y`-complete rim edges among odd wheels with hub `Y`.
Suppose three consecutive rim vertices `p₁, p₂, p₃` are `Y`-complete and a path `p₁-f₁-⋯-f_k-p₃` off
`C ∪ Y`, with no `Y`-complete interior vertex, has no other edges to the rim. Replacing `p₂` by this
path gives a hole `C'` of length at least six. This file shows that `(C', Y)` is an odd wheel with
fewer `Y`-complete edges, which is a contradiction.

## Main results

* `false_of_complete_triple_path`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

private theorem mod_cancel_add_right {n a b c : ℕ} (h : (a + c) % n = (b + c) % n) :
    a % n = b % n := Nat.ModEq.add_right_cancel' c h

private theorem mod_cancel_add_left {n a b c : ℕ} (h : (c + a) % n = (c + b) % n) :
    a % n = b % n := Nat.ModEq.add_left_cancel' c h

/-- A `Y`-complete cyclic edge, read as an `EdgeComplete` fact about its two ends. -/
private theorem edgeComplete_of_cycEdge {L : List V} (hL : 0 < L.length) {m : ℕ}
    (h : CycEdge G Y L m) :
    EdgeComplete G Y (L[m % L.length]'(Nat.mod_lt _ hL))
      (L[(m + 1) % L.length]'(Nat.mod_lt _ hL)) := by
  obtain ⟨u, v, hu, hv, hec⟩ := h
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hL)] at hu hv
  rw [Option.some_inj.mp hu, Option.some_inj.mp hv]
  exact hec

/-- An odd wheel has a maximal run of `Y`-complete rim positions of even length. -/
private theorem exists_even_run [Finite V] (hBerge : IsBerge G) (hodd : IsOddWheel G C Y) :
    ∃ k L : ℕ, 2 ≤ L ∧ Even L ∧ L + 1 ≤ C.length ∧
      (∀ t < L, CycVert G Y C (k + t)) ∧
      ¬ CycVert G Y C (k + L) ∧
      ¬ CycVert G Y C (k + (C.length - 1)) := by
  classical
  have := Fintype.ofFinite V
  have hw : IsWheel G C Y := hodd.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have heven := even_cycCount_of_wheel hBerge hw
  obtain ⟨-, S, hS, hSodd⟩ := hodd
  obtain ⟨k, hL1, hLn, hall⟩ := isSegment_arc hC hS
  have hLeven : Even S.length := (odd_pathLength_iff_even_length hL1).mp hSodd
  have hLn2 : S.length + 2 ≤ C.length := by
    by_contra hcon
    have hLeq : C.length = S.length + 1 := by omega
    by_cases hfull : CycVert G Y C (k + S.length)
    · have hallpos : ∀ m : ℕ, CycVert G Y C m := by
        intro m
        obtain ⟨t, ht, hteq⟩ := exists_offset_mod_eq hn k m
        refine (cycVert_congr hteq).mp ?_
        rcases Nat.lt_or_ge t S.length with h | h
        · exact hall t h
        · have htt : t = S.length := by omega
          rw [htt]; exact hfull
      have hcc : cycCount G Y C C.length = C.length :=
        cycCount_full (fun m =>
          (cycEdge_iff hC).mpr ⟨hallpos m, hallpos (m + 1)⟩)
      rw [hcc] at heven
      obtain ⟨e, he⟩ := hLeven
      obtain ⟨f, hf⟩ := heven
      omega
    · have hcc := cycCount_run hC hall hfull
      have hcc2 : cycCount G Y C (k + C.length)
          = cycCount G Y C (k + S.length) + 0 := by
        rw [show k + C.length = (k + S.length) + 1 by omega, cycCount_succ,
          ite_eq_right (not_cycEdge_at_run_end hC hfull)]
      rw [cycCount_add_length] at hcc2
      obtain ⟨e, he⟩ := hLeven
      obtain ⟨f, hf⟩ := heven
      omega
  obtain ⟨k', -, hall', hnext', hprev', -⟩ := isSegment_run hC hS hLn2
  obtain ⟨e, he⟩ := hLeven
  exact ⟨k', S.length, by omega, ⟨e, he⟩, by omega, hall', hnext', hprev'⟩

/-- Deleting the middle vertex `p₂` of a consecutive rim triple `p₁, p₂, p₃` leaves a path from
`p₃` to `p₁` whose vertices are `C \ {p₂}`, with `p₁` and `p₃` distinct and nonadjacent. -/
private theorem rim_without_mid_facts
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) {p₁ p₂ p₃ : V} {q : ℕ}
    (hblock : [p₁, p₂, p₃] <+: C.rotate q) :
    let r := q + 2
    let A := (C.rotate r).take (C.length - 1)
    IsPathFrom G A p₃ p₁ ∧
      (∀ x : V, x ∈ A ↔ (x ∈ C ∧ x ≠ p₂)) ∧
      (C[(C.length - 2 + r) % C.length]'(Nat.mod_lt _ (by omega))) = p₁ ∧
      (C[(C.length - 1 + r) % C.length]'(Nat.mod_lt _ (by omega))) = p₂ ∧
      (C[(0 + r) % C.length]'(Nat.mod_lt _ (by omega))) = p₃ ∧
      p₁ ≠ p₃ ∧ ¬ G.Adj p₁ p₃ := by
  intro r A
  have hn : 0 < C.length := by omega
  have gidx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a = b →
      (C[a]'ha) = (C[b]'hb) := by intro a b ha hb h; subst h; rfl
  have hmodeq : ∀ a b : ℕ, a = b → a % C.length = b % C.length := by intro a b h; rw [h]
  have hrlen : (C.rotate q).length = C.length := by simp
  have hr0 : (0 : ℕ) < (C.rotate q).length := by omega
  have hr1 : (1 : ℕ) < (C.rotate q).length := by omega
  have hr2 : (2 : ℕ) < (C.rotate q).length := by omega
  have hc0 : (C[(0 + q) % C.length]'(Nat.mod_lt _ hn)) = p₁ :=
    (getElem_rotate_eq hn hr0).symm.trans (by simpa using (hblock.getElem (i := 0) (by simp)).symm)
  have hc1 : (C[(1 + q) % C.length]'(Nat.mod_lt _ hn)) = p₂ :=
    (getElem_rotate_eq hn hr1).symm.trans (by simpa using (hblock.getElem (i := 1) (by simp)).symm)
  have hc2 : (C[(2 + q) % C.length]'(Nat.mod_lt _ hn)) = p₃ :=
    (getElem_rotate_eq hn hr2).symm.trans (by simpa using (hblock.getElem (i := 2) (by simp)).symm)
  have hpos3 : (C[(0 + r) % C.length]'(Nat.mod_lt _ hn)) = p₃ :=
    (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (hmodeq (0 + r) (2 + q) (by omega))).trans hc2
  have hpos1 : (C[(C.length - 2 + r) % C.length]'(Nat.mod_lt _ hn)) = p₁ := by
    refine Eq.trans (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_) hc0
    rw [show C.length - 2 + r = C.length + (0 + q) from by omega, Nat.add_mod_left]
  have hpos2 : (C[(C.length - 1 + r) % C.length]'(Nat.mod_lt _ hn)) = p₂ := by
    refine Eq.trans (gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_) hc1
    rw [show C.length - 1 + r = C.length + (1 + q) from by omega, Nat.add_mod_left]
  have hshift_ne : ∀ a b : ℕ, a < C.length → b < C.length → a ≠ b →
      (C[(a + r) % C.length]'(Nat.mod_lt _ hn)) ≠ (C[(b + r) % C.length]'(Nat.mod_lt _ hn)) := by
    intro a b ha hb hab
    refine hole_ne_of_ne_index hC _ _ (fun h => hab ?_)
    have h2 : a % C.length = b % C.length := mod_cancel_add_right h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have hAlen : A.length = C.length - 1 := by
    simp only [A, List.length_take, List.length_rotate]; omega
  have hAget : ∀ (t : ℕ) (ht : t < A.length),
      (A[t]'ht) = C[(t + r) % C.length]'(Nat.mod_lt _ hn) := fun t ht => by
    rw [getElem_rotate_take hn ht]
    exact gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (hmodeq (r + t) (t + r) (by omega))
  have hApath : IsPathFrom G A p₃ p₁ := by
    rw [← hpos3, ← hpos1]
    exact isPathFrom_rotate_take hC (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by omega) (by omega)
      (hmodeq r (0 + r) (by omega)) (hmodeq (r + (C.length - 1) - 1) (C.length - 2 + r) (by omega))
  have hAmem : ∀ x : V, x ∈ A ↔ (x ∈ C ∧ x ≠ p₂) := by
    intro x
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
        · exfalso
          have hte : t = C.length - 1 := by omega
          refine hxp ?_
          rw [← hix, ← hpos2]
          refine gidx i _ hi (Nat.mod_lt _ hn) ?_
          rw [hte] at hteq
          rw [Nat.mod_eq_of_lt hi] at hteq
          rw [show C.length - 1 + r = r + (C.length - 1) from by omega]
          exact hteq.symm
      have htA : t < A.length := by omega
      have hval : (A[t]'htA) = x := by
        rw [hAget t htA, ← hix]
        refine gidx _ i (Nat.mod_lt _ hn) hi ?_
        rw [show t + r = r + t from by omega, hteq, Nat.mod_eq_of_lt hi]
      exact hval ▸ List.getElem_mem _
  have hp13 : p₁ ≠ p₃ := by
    rw [← hpos1, ← hpos3]; exact hshift_ne (C.length - 2) 0 (by omega) (by omega) (by omega)
  have hnadj13 : ¬ G.Adj p₁ p₃ := by
    rw [← hpos1, ← hpos3, hole_adj_iff hC (Nat.mod_lt _ hn) (Nat.mod_lt _ hn),
      Nat.mod_add_mod, Nat.mod_add_mod]
    rintro (h | h)
    · rw [show C.length - 2 + r + 1 = (C.length - 2 + 1) + r from by omega] at h
      have h2 := mod_cancel_add_right h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [show 0 + r + 1 = 1 + r from by omega] at h
      have h2 := mod_cancel_add_right h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  exact ⟨hApath, hAmem, hpos1, hpos2, hpos3, hp13, hnadj13⟩

/-- Gluing `A = (C.rotate (q + 2)).take (C.length - 1)` with `interior P` yields a hole `E` off `Y`
whose `Y`-complete positions match `C` on `A` and are never `Y`-complete on `interior P`. -/
private theorem rebuilt_hole_facts
    (hn6 : 6 ≤ C.length) (hCY : ∀ v ∈ C, v ∉ Y)
    {F : Set V} (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    {p₁ p₂ p₃ : V} {q : ℕ}
    (hApath : IsPathFrom G ((C.rotate (q + 2)).take (C.length - 1)) p₃ p₁)
    (hAmem : ∀ x : V, x ∈ (C.rotate (q + 2)).take (C.length - 1) ↔ (x ∈ C ∧ x ≠ p₂))
    (hp13 : p₁ ≠ p₃) (hnadj13 : ¬ G.Adj p₁ p₃)
    {P : List V} (hP : IsPathFrom G P p₁ p₃) (hPF : ∀ x ∈ interior P, x ∈ F)
    (hPno : ∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) :
    let E := (C.rotate (q + 2)).take (C.length - 1) ++ interior P
    IsHoleList G E ∧ C.length ≤ E.length ∧ (∀ v ∈ E, v ∉ Y) ∧
      (∀ i < C.length - 1, (CycVert G Y E i ↔ CycVert G Y C (i + (q + 2)))) ∧
      (∀ i, C.length - 1 ≤ i → i < E.length → ¬ CycVert G Y E i) := by
  intro E
  set A := (C.rotate (q + 2)).take (C.length - 1)
  set I := interior P
  have hn : 0 < C.length := by omega
  have hAlen : A.length = C.length - 1 := by
    simp only [A, List.length_take, List.length_rotate]; omega
  have hPl : IsPathList G P := hP.1
  have hPpos : 0 < P.length := path_length_pos hPl
  have gidxP : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a = b →
      (P[a]'ha) = (P[b]'hb) := by intro a b ha hb h; subst h; rfl
  have hP0 : (P[0]'hPpos) = p₁ := getElem_zero_of_head? hP.2.1 hPpos
  have hPlast : (P[P.length - 1]'(by omega)) = p₃ := getElem_last_of_getLast? hP.2.2 hPpos
  have hPlen3 : 3 ≤ P.length := by
    by_contra hcon
    rcases Nat.lt_or_ge P.length 2 with h | h
    · exact hp13 (by rw [← hP0, ← hPlast]; exact gidxP 0 (P.length - 1) hPpos (by omega) (by omega))
    · refine hnadj13 ?_
      rw [← hP0, ← hPlast, gidxP (P.length - 1) (0 + 1) (by omega) (by omega) (by omega)]
      exact path_adj_succ hPl (by omega)
  have hIlen : I.length = P.length - 2 := length_interior P
  have hElen : E.length = (C.length - 1) + I.length := by
    dsimp only [E]
    rw [List.length_append, hAlen]
  have hdisj : ∀ x ∈ A, x ∉ I := fun x hx hxI => hFC x (hPF x hxI) ((hAmem x).mp hx).1
  have hcross : ∀ x ∈ A, ∀ y ∈ I,
      (G.Adj x y ↔ (x = p₁ ∧ y = (P[1]'(by omega))) ∨
        (x = p₃ ∧ y = (P[P.length - 2]'(by omega)))) := by
    intro x hx y hy
    obtain ⟨hxC, hxp2⟩ := (hAmem x).mp hx
    obtain ⟨j, hj, hj1, hj2, hjy⟩ := exists_getElem_of_mem_interior hPl hy
    constructor
    · intro hadj
      by_cases hxp1 : x = p₁
      · refine Or.inl ⟨hxp1, ?_⟩
        rw [hxp1, ← hP0, ← hjy] at hadj
        have hres := (path_adj_iff hPl hPpos hj).mp hadj
        rw [← hjy]; exact gidxP j 1 hj (by omega) (by omega)
      · by_cases hxp3 : x = p₃
        · refine Or.inr ⟨hxp3, ?_⟩
          rw [hxp3, ← hPlast, ← hjy] at hadj
          have hres := (path_adj_iff hPl (by omega) hj).mp hadj
          rw [← hjy]; exact gidxP j (P.length - 2) hj (by omega) (by omega)
        · exact absurd hadj (fun hh => hPno y hy x hxC hxp1 hxp2 hxp3 hh.symm)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← hP0]; exact path_adj_succ hPl (by omega)
      · rw [← hPlast]
        exact (path_adj_iff hPl (by omega) (by omega)).mpr (Or.inr (by omega))
  have hEhole : IsHoleList G E := glue_hole hApath (isPathFrom_interior hPl hPlen3) hdisj hcross
    (by rw [hAlen, hIlen]; omega)
  have hEmemY : ∀ v ∈ E, v ∉ Y := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hCY v ((hAmem v).mp h).1
    · exact hFY v (hPF v h)
  have hcvE1 : ∀ i < C.length - 1, (CycVert G Y E i ↔ CycVert G Y C (i + (q + 2))) := by
    intro i hi
    have hiE : i < E.length := by omega
    have hiA : i < A.length := by omega
    have hgetE : E[i % E.length]? = C[(i + (q + 2)) % C.length]? := by
      rw [Nat.mod_eq_of_lt hiE, List.getElem?_eq_getElem hiE]
      have h1 : E[i]'hiE = A[i]'hiA := List.getElem_append_left hiA
      rw [h1, getElem_rotate_take hn hiA, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
      congr 2; rw [Nat.add_comm]
    simp only [CycVert, hgetE]
  have hcvE2 : ∀ i, C.length - 1 ≤ i → i < E.length → ¬ CycVert G Y E i := by
    rintro i hi1 hi2 ⟨u, hu, huY⟩
    rw [Nat.mod_eq_of_lt hi2, List.getElem?_eq_getElem hi2] at hu
    have hue : u = E[i]'hi2 := (Option.some_inj.mp hu).symm
    have hgeA : A.length ≤ i := by omega
    have huI : E[i]'hi2 ∈ I := by
      have h1 : E[i]'hi2 = I[i - A.length]'(by omega) := List.getElem_append_right hgeA
      rw [h1]; exact List.getElem_mem _
    exact hFnc u (hPF u (hue ▸ huI)) huY
  exact ⟨hEhole, by omega, hEmemY, hcvE1, hcvE2⟩

/-- An even maximal `Y`-complete run of `C` yields an even maximal `Y`-complete run of `E` inside
the surviving arc `A`. -/
private theorem exists_even_run_rebuilt {E : List V} {r k L : ℕ}
    (hn6 : 6 ≤ C.length) (hElen : C.length ≤ E.length)
    (hcvp1 : CycVert G Y C (C.length - 2 + r)) (hcvp3 : CycVert G Y C (0 + r))
    (hcvE1 : ∀ i < C.length - 1, (CycVert G Y E i ↔ CycVert G Y C (i + r)))
    (hcvE2 : ∀ i, C.length - 1 ≤ i → i < E.length → ¬ CycVert G Y E i)
    (hL2 : 2 ≤ L) (hLeven : Even L) (hLn : L + 1 ≤ C.length)
    (hallC : ∀ t < L, CycVert G Y C (k + t))
    (hnextC : ¬ CycVert G Y C (k + L)) (hprevC : ¬ CycVert G Y C (k + (C.length - 1))) :
    ∃ σ Λ : ℕ, 2 ≤ Λ ∧ Even Λ ∧ σ + Λ ≤ C.length - 1 ∧
      (∀ t < Λ, CycVert G Y E (σ + t)) ∧
      ¬ CycVert G Y E (σ + Λ) ∧ ¬ CycVert G Y E (σ + (E.length - 1)) := by
  have hn : 0 < C.length := by omega
  have hrun_transfer : ∀ σ Λ : ℕ, 1 ≤ Λ → σ + Λ ≤ C.length - 1 →
      (∀ t < Λ, CycVert G Y C (σ + t + r)) →
      (σ + Λ < C.length - 1 → ¬ CycVert G Y C (σ + Λ + r)) →
      (1 ≤ σ → ¬ CycVert G Y C (σ - 1 + r)) →
      ((∀ t < Λ, CycVert G Y E (σ + t)) ∧
        ¬ CycVert G Y E (σ + Λ) ∧ ¬ CycVert G Y E (σ + (E.length - 1))) := by
    intro σ Λ _ hend hall hnext hprev
    refine ⟨fun t ht => (hcvE1 (σ + t) (by omega)).mpr (hall t ht), ?_, ?_⟩
    · rcases Nat.lt_or_ge (σ + Λ) (C.length - 1) with h | h
      · exact fun hcon => hnext h ((hcvE1 (σ + Λ) h).mp hcon)
      · rw [show σ + Λ = C.length - 1 from by omega]
        exact hcvE2 (C.length - 1) (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos σ with rfl | hσ
      · rw [Nat.zero_add]; exact hcvE2 (E.length - 1) (by omega) (by omega)
      · intro hcon
        refine hprev hσ ((hcvE1 (σ - 1) (by omega)).mp ?_)
        refine (cycVert_congr (C := E) (a := σ + (E.length - 1)) (b := σ - 1) ?_).mp hcon
        rw [show σ + (E.length - 1) = (σ - 1) + E.length from by omega, Nat.add_mod_right]
  obtain ⟨s, hs, hseq⟩ : ∃ s, s < C.length ∧ (s + r) % C.length = k % C.length := by
    obtain ⟨t, ht, hteq⟩ := exists_offset_mod_eq hn r k
    exact ⟨t, ht, by rw [show t + r = r + t from by omega]; exact hteq⟩
  have hshiftall : ∀ t : ℕ, (CycVert G Y C (s + t + r) ↔ CycVert G Y C (k + t)) := fun t =>
    cycVert_congr (by rw [show s + t + r = s + r + t from by omega]; exact add_mod_congr hseq t)
  have hprevS : 1 ≤ s → ¬ CycVert G Y C (s - 1 + r) := fun hσ hc => by
    refine hprevC ((cycVert_congr (a := s - 1 + r) (b := k + (C.length - 1)) ?_).mp hc)
    have e := add_mod_congr hseq (C.length - 1)
    rw [← e, show s + r + (C.length - 1) = (s - 1 + r) + C.length from by omega, Nat.add_mod_right]
  rcases Nat.lt_or_ge (C.length - 1) (s + L) with hcase | hcase
  · have hs2 : s ≤ C.length - 2 := by
      rcases Nat.lt_or_ge s (C.length - 1) with h | h
      · omega
      · exfalso
        have hse : s = C.length - 1 := by omega
        refine hprevS (by omega) ?_
        rw [hse]
        exact (cycVert_congr (by rw [show C.length - 2 + r = C.length - 1 - 1 + r by omega])).mp
          hcvp1
    set t₀ := C.length - 1 - s
    have ht₀L2 : t₀ + 1 < L := by
      rcases Nat.lt_or_ge (t₀ + 1) L with h | h
      · exact h
      · exfalso
        have hLe : L = t₀ + 1 := by omega
        refine hnextC ((hshiftall L).mp ?_)
        rw [show s + L + r = C.length + (0 + r) from by omega]
        exact (cycVert_congr (a := 0 + r) (b := C.length + (0 + r))
          (by rw [Nat.add_mod_left])).mp hcvp3
    have hA : ∀ t < t₀, CycVert G Y C (s + t + r) := fun t ht =>
      (hshiftall t).mpr (hallC t (by omega))
    have hB : ∀ t < L - t₀ - 1, CycVert G Y C (0 + t + r) := by
      intro t ht
      refine (cycVert_congr (a := s + (t₀ + 1 + t) + r) (b := 0 + t + r) ?_).mp
        ((hshiftall (t₀ + 1 + t)).mpr (hallC (t₀ + 1 + t) (by omega)))
      rw [show s + (t₀ + 1 + t) + r = C.length + (0 + t + r) from by omega, Nat.add_mod_left]
    have hBnext : (0 : ℕ) + (L - t₀ - 1) < C.length - 1 →
        ¬ CycVert G Y C (0 + (L - t₀ - 1) + r) := fun _ hc => by
      refine hnextC ((hshiftall L).mp ?_)
      refine (cycVert_congr (a := 0 + (L - t₀ - 1) + r) (b := s + L + r) ?_).mp hc
      rw [show s + L + r = C.length + (0 + (L - t₀ - 1) + r) from by omega, Nat.add_mod_left]
    rcases Nat.even_or_odd t₀ with hev | hod
    · obtain ⟨w, hw⟩ := hev
      obtain ⟨hA1, hA2, hA3⟩ := hrun_transfer s t₀ (by omega) (by omega) hA
        (fun h => absurd h (by omega)) hprevS
      exact ⟨s, t₀, by omega, ⟨w, hw⟩, by omega, hA1, hA2, hA3⟩
    · obtain ⟨f, hf⟩ := hod
      obtain ⟨e, he⟩ := hLeven
      obtain ⟨hB1, hB2, hB3⟩ := hrun_transfer 0 (L - t₀ - 1) (by omega) (by omega) hB
        hBnext (fun h => absurd h (by omega))
      exact ⟨0, L - t₀ - 1, by omega, ⟨(L - t₀ - 1) / 2, by omega⟩, by omega, hB1, hB2, hB3⟩
  · obtain ⟨e, he⟩ := hLeven
    obtain ⟨hA1, hA2, hA3⟩ := hrun_transfer s L (by omega) (by omega)
      (fun t ht => (hshiftall t).mpr (hallC t ht))
      (fun _ hcon => hnextC ((hshiftall L).mp hcon)) hprevS
    exact ⟨s, L, by omega, ⟨e, he⟩, by omega, hA1, hA2, hA3⟩

/-- Replacing `p₂` by `interior P` lowers the number of `Y`-complete rim edges by exactly two. -/
private theorem cycCount_rebuilt_add_two {E : List V} {r : ℕ}
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    (hEhole : IsHoleList G E) (hElen : C.length ≤ E.length)
    (hcvp1 : CycVert G Y C (C.length - 2 + r)) (hcvp2 : CycVert G Y C (C.length - 1 + r))
    (hcvp3 : CycVert G Y C (0 + r))
    (hcvE1 : ∀ i < C.length - 1, (CycVert G Y E i ↔ CycVert G Y C (i + r)))
    (hcvE2 : ∀ i, C.length - 1 ≤ i → i < E.length → ¬ CycVert G Y E i) :
    cycCount G Y C C.length = cycCount G Y E E.length + 2 := by
  have hceE : ∀ i < C.length - 2, (CycEdge G Y E i ↔ CycEdge G Y C (r + i)) := by
    intro i hi
    rw [cycEdge_iff hEhole, cycEdge_iff hC, hcvE1 i (by omega), hcvE1 (i + 1) (by omega),
      cycVert_congr (a := i + r) (b := r + i) (by rw [Nat.add_comm]),
      cycVert_congr (a := i + 1 + r) (b := r + i + 1) (by rw [show i + 1 + r = r + i + 1 by omega])]
  have hnoceE : ∀ t, C.length - 2 + t < E.length → ¬ CycEdge G Y E (C.length - 2 + t) := by
    intro t ht hce
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · refine hcvE2 (C.length - 1) (by omega) (by omega) ?_
      refine (cycVert_congr (C := E) (a := C.length - 2 + 0 + 1) (b := C.length - 1)
        (by rw [show C.length - 2 + 0 + 1 = C.length - 1 by omega])).mp ?_
      exact cycVert_succ_of_cycEdge hEhole hce
    · exact hcvE2 (C.length - 2 + t) (by omega) (by omega) (cycVert_of_cycEdge hEhole hce)
  have hEcount : cycCount G Y E E.length = cycCount G Y E (C.length - 2) := by
    have hsplit := cycCount_add (G := G) (Y := Y) (C := E)
      (C.length - 2) (E.length - (C.length - 2))
    rw [show C.length - 2 + (E.length - (C.length - 2)) = E.length from by omega] at hsplit
    have hz : ∑ t ∈ Finset.range (E.length - (C.length - 2)),
        (if CycEdge G Y E (C.length - 2 + t) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => ite_eq_right (hnoceE t (by rw [Finset.mem_range] at ht; omega))
    rw [hsplit, hz, Nat.add_zero]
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
  have hedge1 : CycEdge G Y C (r + (C.length - 2)) :=
    (cycEdge_iff hC).mpr
      ⟨(cycVert_congr (by rw [Nat.add_comm])).mp hcvp1,
       (cycVert_congr (by rw [show C.length - 1 + r = r + (C.length - 2) + 1 by omega])).mp hcvp2⟩
  have hedge2 : CycEdge G Y C (r + (C.length - 2) + 1) :=
    (cycEdge_iff hC).mpr
      ⟨(cycVert_congr (by rw [show C.length - 1 + r = r + (C.length - 2) + 1 by omega])).mp hcvp2,
       (cycVert_congr (a := 0 + r) (b := r + (C.length - 2) + 1 + 1)
         (by rw [show r + (C.length - 2) + 1 + 1 = (0 + r) + C.length by omega,
           Nat.add_mod_right])).mp hcvp3⟩
  have hCtot : cycCount G Y C (r + C.length) = cycCount G Y C r + cycCount G Y C C.length :=
    cycCount_add_length r
  have hCstep : cycCount G Y C (r + C.length) = cycCount G Y C (r + (C.length - 2)) + 2 := by
    have s1 : cycCount G Y C (r + (C.length - 2) + 1)
        = cycCount G Y C (r + (C.length - 2)) + 1 := by rw [cycCount_succ, ite_eq_left hedge1]
    have s2 : cycCount G Y C (r + (C.length - 2) + 1 + 1)
        = cycCount G Y C (r + (C.length - 2) + 1) + 1 := by rw [cycCount_succ, ite_eq_left hedge2]
    rw [show r + C.length = r + (C.length - 2) + 1 + 1 from by omega, s2, s1]
  omega

/-- A hole of length at least `6` off an anticonnected hub `Y`, with an even number of `Y`-complete
edges and a maximal `Y`-complete run of even length, forms a wheel with hub `Y`. -/
private theorem isWheel_of_even_run_and_even_count {E : List V} {σ Λ : ℕ}
    (hEhole : IsHoleList G E) (hElen6 : 6 ≤ E.length)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hEmemY : ∀ v ∈ E, v ∉ Y)
    (hEeven : Even (cycCount G Y E E.length))
    (hΛ2 : 2 ≤ Λ) (hΛeven : Even Λ) (hΛE : Λ + 1 ≤ E.length)
    (hEall : ∀ t < Λ, CycVert G Y E (σ + t))
    (hEnext : ¬ CycVert G Y E (σ + Λ)) (hEprev : ¬ CycVert G Y E (σ + (E.length - 1))) :
    IsWheel G E Y := by
  have hrunc : cycCount G Y E (σ + Λ) = cycCount G Y E σ + (Λ - 1) :=
    cycCount_run hEhole hEall hEnext
  have htotc : cycCount G Y E (σ + E.length) = cycCount G Y E σ + cycCount G Y E E.length :=
    cycCount_add_length σ
  have htailc := cycCount_add (G := G) (Y := Y) (C := E) (σ + Λ) (E.length - Λ)
  rw [show σ + Λ + (E.length - Λ) = σ + E.length from by omega, htotc, hrunc] at htailc
  have hsumpos : ∑ t ∈ Finset.range (E.length - Λ),
      (if CycEdge G Y E (σ + Λ + t) then 1 else 0) ≠ 0 := by
    obtain ⟨f, hf⟩ := hEeven; obtain ⟨g, hg⟩ := hΛeven; omega
  obtain ⟨t, htmem, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumpos
  rw [Finset.mem_range] at htmem
  have htce : CycEdge G Y E (σ + Λ + t) := by
    by_contra hcon; rw [ite_eq_right hcon] at htne; exact htne rfl
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exact absurd (cycVert_of_cycEdge hEhole htce) hEnext
    · exact h
  have ht2 : t + 1 < E.length - Λ := by
    rcases Nat.lt_or_ge (t + 1) (E.length - Λ) with h | h
    · exact h
    · exfalso
      have hcv := cycVert_of_cycEdge hEhole htce
      exact hEprev (by rwa [show σ + Λ + t = σ + (E.length - 1) from by omega] at hcv)
  have hEpos : 0 < E.length := by omega
  have hcyc0 : CycEdge G Y E σ :=
    (cycEdge_iff hEhole).mpr ⟨hEall 0 (by omega), hEall 1 (by omega)⟩
  have htce' : CycEdge G Y E (σ + (Λ + t)) := by
    rw [show σ + (Λ + t) = σ + Λ + t from by omega]; exact htce
  have hcancel : ∀ a b : ℕ, a < E.length → b < E.length →
      (σ + a) % E.length = (σ + b) % E.length → a = b := fun a b ha hb h => by
    have h3 : a % E.length = b % E.length := mod_cancel_add_left h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  have hvne : ∀ a b : ℕ, a < E.length → b < E.length → a ≠ b →
      (E[(σ + a) % E.length]'(Nat.mod_lt _ hEpos)) ≠
        (E[(σ + b) % E.length]'(Nat.mod_lt _ hEpos)) := fun a b ha hb hab =>
    hole_ne_of_ne_index hEhole _ _ (fun h => hab (hcancel a b ha hb h))
  exact ⟨hEhole, by rw [holeLength]; omega, hYne, hYanti, hEmemY,
    E[(σ + 0) % E.length]'(Nat.mod_lt _ hEpos), E[(σ + 1) % E.length]'(Nat.mod_lt _ hEpos),
    E[(σ + (Λ + t)) % E.length]'(Nat.mod_lt _ hEpos),
    E[(σ + (Λ + t + 1)) % E.length]'(Nat.mod_lt _ hEpos),
    List.getElem_mem _, List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
    edgeComplete_of_cycEdge hEpos hcyc0, edgeComplete_of_cycEdge hEpos htce',
    hvne 0 (Λ + t) (by omega) (by omega) (by omega),
    hvne 0 (Λ + t + 1) (by omega) (by omega) (by omega),
    hvne 1 (Λ + t) (by omega) (by omega) (by omega),
    hvne 1 (Λ + t + 1) (by omega) (by omega) (by omega)⟩

/-- Oriented case of `false_of_complete_triple_path` where `[p₁, p₂, p₃]` is a prefix of a rotation
of `C`. -/
private theorem core [Finite V] (hBerge : IsBerge G) (hodd : IsOddWheel G C Y)
    (hmin : ∀ C' : List V, IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C')
    (F : Set V) (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (p₁ p₂ p₃ : V) (q : ℕ) (hblock : [p₁, p₂, p₃] <+: C.rotate q)
    (h₁ : VertexComplete G p₁ Y) (h₂ : VertexComplete G p₂ Y) (h₃ : VertexComplete G p₃ Y)
    (P : List V) (hP : IsPathFrom G P p₁ p₃) (hPF : ∀ x ∈ interior P, x ∈ F)
    (hPno : ∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hodd.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have heven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hw
  obtain ⟨hApath, hAmem, hpos1, hpos2, hpos3, hp13, hnadj13⟩ :=
    rim_without_mid_facts hC hn6 hblock
  obtain ⟨hEhole, hElen, hEmemY, hcvE1, hcvE2⟩ :=
    rebuilt_hole_facts hn6 hw.notMem hFC hFY hFnc hApath hAmem hp13 hnadj13 hP hPF hPno
  set r := q + 2
  set E := (C.rotate r).take (C.length - 1) ++ interior P
  have hcvp1 : CycVert G Y C (C.length - 2 + r) :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), by rw [hpos1]; exact h₁⟩
  have hcvp2 : CycVert G Y C (C.length - 1 + r) :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), by rw [hpos2]; exact h₂⟩
  have hcvp3 : CycVert G Y C (0 + r) :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hn), by rw [hpos3]; exact h₃⟩
  obtain ⟨k, L, hL2, hLeven, hLn, hallC, hnextC, hprevC⟩ := exists_even_run hBerge hodd
  obtain ⟨σ, Λ, hΛ2, hΛeven, hΛend, hEall, hEnext, hEprev⟩ :=
    exists_even_run_rebuilt hn6 hElen hcvp1 hcvp3 hcvE1 hcvE2 hL2 hLeven hLn hallC hnextC hprevC
  have hkeycount := cycCount_rebuilt_add_two hC hn6 hEhole hElen hcvp1 hcvp2 hcvp3 hcvE1 hcvE2
  have hEeven : Even (cycCount G Y E E.length) := by
    obtain ⟨f, hf⟩ := heven; exact ⟨(cycCount G Y E E.length) / 2, by omega⟩
  have hEwheel := isWheel_of_even_run_and_even_count hEhole (by omega) hw.nonempty
    hw.anticonnected hEmemY hEeven hΛ2 hΛeven (by omega) hEall hEnext hEprev
  have hseg : IsSegment G E Y ((E.rotate σ).take Λ) :=
    isSegment_of_run hEhole (by omega) (by omega) hEall hEnext hEprev
  have hseglen : ((E.rotate σ).take Λ).length = Λ := by
    simp only [List.length_take, List.length_rotate]; omega
  have hEodd : IsOddWheel G E Y :=
    ⟨hEwheel, _, hseg, by rw [odd_pathLength_iff_even_length (by omega), hseglen]; exact hΛeven⟩
  have hyC : yEdgeCount G Y C = cycCount G Y C C.length := by
    rw [yEdgeCount_def]; exact ncard_yEdges_eq_cycCount hC
  have hyE : yEdgeCount G Y E = cycCount G Y E E.length := by
    rw [yEdgeCount_def]; exact ncard_yEdges_eq_cycCount hEhole
  have hfin := hmin E hEodd
  omega

/-- Let `G` be Berge and `(C, Y)` an odd wheel with the fewest `Y`-complete rim edges among odd
wheels with hub `Y`. Let `F` be off `C ∪ Y` with no `Y`-complete vertex. Then there are no three
consecutive `Y`-complete rim vertices `p₁, p₂, p₃` with a path from `p₁` to `p₃` whose interior lies
in `F` and has no edges to the rest of the rim. -/
theorem false_of_complete_triple_path [Finite V]
    (hBerge : IsBerge G) (hodd : IsOddWheel G C Y)
    (hmin : ∀ C', IsOddWheel G C' Y →
      yEdgeCount G Y C ≤ yEdgeCount G Y C')
    (F : Set V) (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (p₁ p₂ p₃ : V) (hblock : ∃ k, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k)
    (h₁ : VertexComplete G p₁ Y) (h₂ : VertexComplete G p₂ Y) (h₃ : VertexComplete G p₃ Y)
    (P : List V) (hP : IsPathFrom G P p₁ p₃) (hPF : ∀ x ∈ interior P, x ∈ F)
    (hPno : ∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, hk⟩ := hblock
  rcases hk with hk | hk
  · exact core hBerge hodd hmin F hFC hFY hFnc p₁ p₂ p₃ k hk h₁ h₂ h₃ P hP hPF hPno
  · refine core hBerge hodd hmin F hFC hFY hFnc p₃ p₂ p₁ k hk h₃ h₂ h₁ P.reverse
      (isPathFrom_reverse hP) ?_ ?_
    · intro x hx
      exact hPF x (mem_interior_reverse.mp hx)
    · intro x hx u hu hu3 hu2 hu1
      exact hPno x (mem_interior_reverse.mp hx) u hu hu1 hu2 hu3

end PaperLib.PerfectGraph
