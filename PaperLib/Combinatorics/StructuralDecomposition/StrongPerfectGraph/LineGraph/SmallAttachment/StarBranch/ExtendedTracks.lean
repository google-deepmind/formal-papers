/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.ThreeTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar

/-!
# Three tracks from `w` walked along the branch

This file builds three tracks of `H` from the vertex `w` of the cycle. Two follow the return track
`D` to the two ends of `q` and then go along `q` toward each other, and the third is the shortest
track to `c`. They still meet only at `w`.

## Main results

* `exists_extended_tracks`: three tracks from `w` meeting only at `w`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-! ### Gluing two tracks at a common end -/

/-- Every edge of a glued track is an edge of one of the two pieces. -/
theorem trackEdges_append_tail_subset {A B : List W} (hA : A ≠ [])
    (hglue : A.getLast? = B.head?) :
    trackEdges (A ++ B.tail) ⊆ trackEdges A ∪ trackEdges B := by
  rintro e ⟨t, ht, rfl⟩
  have hAlen : 0 < A.length := List.length_pos_of_ne_nil hA
  have hlen : (A ++ B.tail).length = A.length + B.length - 1 := by
    cases B with
    | nil => exact absurd (by simpa using hglue) hA
    | cons b bs => simp
  by_cases h1 : t + 1 < A.length
  · left
    refine ⟨t, h1, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
  · right
    -- `B` has at least two entries here
    have hBlen : 2 ≤ B.length := by rw [hlen] at ht; omega
    have hB0 : B[0]'(by omega) = A[A.length - 1]'(by omega) := by
      have h1 : A.getLast? = some (A[A.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have h2 : B.head? = some (B[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      rw [h1, h2] at hglue
      exact (Option.some_injective _ hglue).symm
    have hBtail : ∀ (j : ℕ) (hj : j < B.tail.length),
        B.tail[j]'hj = B[j + 1]'(by rw [List.length_tail] at hj; omega) := fun _ _ => by
      simp only [List.getElem_tail]
    by_cases h2 : t < A.length
    · -- the junction edge
      have htA : t = A.length - 1 := by omega
      refine ⟨0, by omega, ?_⟩
      have e1 : (A ++ B.tail)[t]'(by omega) = B[0]'(by omega) := by
        rw [List.getElem_append_left h2, hB0]
        congr 1
      have e2 : (A ++ B.tail)[t + 1]'ht = B[1]'(by omega) := by
        rw [List.getElem_append_right (by omega), hBtail _ (by rw [List.length_tail]; omega)]
        congr 1
        omega
      rw [e1, e2]
    · push Not at h2
      refine ⟨t - A.length + 1, by rw [hlen] at ht; omega, ?_⟩
      have e1 : (A ++ B.tail)[t]'(by omega) = B[t - A.length + 1]'(by rw [hlen] at ht; omega) := by
        rw [List.getElem_append_right h2, hBtail _ (by rw [List.length_tail]; omega)]
      have e2 : (A ++ B.tail)[t + 1]'ht
          = B[t - A.length + 1 + 1]'(by rw [hlen] at ht; omega) := by
        rw [List.getElem_append_right (by omega), hBtail _ (by rw [List.length_tail]; omega)]
        congr 1
        omega
      rw [e1, e2]

/-- The first edge of a glued track is the first edge of the first piece. -/
theorem firstTrackEdge_append_tail {A B : List W} (h2 : 2 ≤ A.length)
    (h2' : 2 ≤ (A ++ B.tail).length) :
    firstTrackEdge (A ++ B.tail) h2' = firstTrackEdge A h2 := by
  simp only [firstTrackEdge]
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

/-- When `A` ends where `B` starts and `B` has at least two vertices, the last edge of the glued
list `A ++ B.tail` is the last edge of `B`. -/
theorem lastTrackEdge_append_tail {A B : List W} (hglue : A.getLast? = B.head?)
    (h2 : 2 ≤ B.length) (h2' : 2 ≤ (A ++ B.tail).length) :
    lastTrackEdge (A ++ B.tail) h2' = lastTrackEdge B h2 := by
  have hA : 0 < A.length := by
    rcases A with _ | ⟨a, A⟩
    · rcases B with _ | ⟨b, B⟩
      · simp at h2
      · simp at hglue
    · simp
  have hlen : (A ++ B.tail).length = A.length + B.length - 1 := by
    simp only [List.length_append, List.length_tail]
    omega
  have e2 : (A ++ B.tail)[(A ++ B.tail).length - 1]'(by omega) = B[B.length - 1]'(by omega) := by
    rw [List.getElem_append_right (by omega), List.getElem_tail]
    exact getElem_eq_of_index_eq B (by omega) _ _
  have e1 : (A ++ B.tail)[(A ++ B.tail).length - 2]'(by omega) = B[B.length - 2]'(by omega) := by
    rcases Nat.lt_or_ge 2 B.length with h3 | h3
    · rw [List.getElem_append_right (by omega), List.getElem_tail]
      exact getElem_eq_of_index_eq B (by omega) _ _
    · rw [List.getElem_append_left (by omega)]
      rw [List.getLast?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hglue
      rw [getElem_eq_of_index_eq A (show (A ++ B.tail).length - 2 = A.length - 1 by omega) _
        (by omega), hglue]
      exact getElem_eq_of_index_eq B (by omega) _ _
  simp only [lastTrackEdge]
  rw [e1, e2]

/-! ### The three extended tracks -/

/-- For `α < β < q.length`, the prefix slice `q[0..α]` and reversed suffix slice `q[β..last]` are
disjoint tracks from `v₁` to `q[α]` and from `v₂` to `q[β]` avoiding the opposite ends. -/
private theorem slice_ends_disjoint {q : List W} {v₁ v₂ : W} {α β : ℕ}
    (hq : IsTrackFrom H q v₁ v₂) (hαβ : α < β) (hβ : β < q.length) :
    IsTrackFrom H ((q.drop 0).take (α - 0 + 1)) v₁ (q[α]'(by omega)) ∧
      IsTrackFrom H ((q.drop β).take (q.length - 1 - β + 1)).reverse v₂ (q[β]'hβ) ∧
      v₂ ∉ (q.drop 0).take (α - 0 + 1) ∧
      v₁ ∉ ((q.drop β).take (q.length - 1 - β + 1)).reverse ∧
      ∀ z ∈ (q.drop 0).take (α - 0 + 1), z ∉ ((q.drop β).take (q.length - 1 - β + 1)).reverse := by
  have hq0 : q[0]'(by omega) = v₁ := by
    have h := hq.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hql : q[q.length - 1]'(by omega) = v₂ := by
    have h := hq.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := isTrackFrom_slice hq.isTrackList (show α < q.length by omega) (Nat.zero_le α)
    rwa [hq0] at h
  · have h := isTrackFrom_slice hq.isTrackList (show q.length - 1 < q.length by omega)
      (show β ≤ q.length - 1 by omega)
    rw [hql] at h
    exact isTrackFrom_reverse h
  · intro hc
    obtain ⟨t, ht, -, htα, htv⟩ :=
      (mem_slice_iff _ (Nat.zero_le α) (show α < q.length by omega)).mp hc
    have : t = q.length - 1 := hq.nodup.getElem_inj_iff.mp (by rw [htv, hql])
    omega
  · intro hc
    obtain ⟨t, ht, hβt, -, htv⟩ :=
      (mem_slice_iff _ (show β ≤ q.length - 1 by omega) (show q.length - 1 < q.length by omega)).mp
          (List.mem_reverse.mp hc)
    have : t = 0 := hq.nodup.getElem_inj_iff.mp (by rw [htv, hq0])
    omega
  · intro z hz hz'
    obtain ⟨t, ht, -, htα, htv⟩ :=
      (mem_slice_iff _ (Nat.zero_le α) (show α < q.length by omega)).mp hz
    obtain ⟨u, hu, hβu, -, huv⟩ :=
      (mem_slice_iff _ (show β ≤ q.length - 1 by omega) (show q.length - 1 < q.length by omega)).mp
          (List.mem_reverse.mp hz')
    have : t = u := hq.nodup.getElem_inj_iff.mp (by rw [htv, huv])
    omega

/-- The first edge of a glued track `A ++ B.tail` starting at `w` with `A ⊆ D` and avoiding `v_bad`
is `s(w, z)` for some `z ∈ D` that can only hit `q` at the allowed end `v_ok`. -/
private theorem firstTrackEdge_of_append_tail_branch {A B D q : List W} {w v_ok v_bad : W}
    (hA : IsTrackFrom H A w v_ok) (hAlen : 2 ≤ A.length) (hABlen : 2 ≤ (A ++ B.tail).length)
    (hsub : ∀ z ∈ A, z ∈ D) (hDq : ∀ z ∈ D, z ∈ q → z = v_ok ∨ z = v_bad) (hbad : v_bad ∉ A) :
    ∃ z ∈ D, firstTrackEdge (A ++ B.tail) hABlen = s(w, z) ∧
      (z ∈ q → z = v_ok ∧ H.Adj w v_ok) := by
  have h0 : A[0]'(by omega) = w := by
    have h := hA.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  refine ⟨A[1]'(by omega), hsub _ (List.getElem_mem _), ?_, ?_⟩
  · rw [firstTrackEdge_append_tail hAlen, firstTrackEdge, h0]
  · intro hz
    rcases hDq _ (hsub _ (List.getElem_mem _)) hz with e | e
    · refine ⟨e, ?_⟩
      have hadj := hA.adj 0 (by omega)
      rwa [h0, e] at hadj
    · exact absurd (e ▸ List.getElem_mem _) hbad

/-- When `1 ≤ α`, the last edge of `A` followed by the piece of `q` from position `0` to position
`α` without its first vertex is `s(q[α - 1], q[α])`. -/
private theorem lastTrackEdge_append_slice_zero {A q : List W} {w v₁ : W} {α : ℕ}
    (hα : α < q.length) (h1 : 1 ≤ α) (hA : IsTrackFrom H A w v₁)
    (hB0 : IsTrackFrom H ((q.drop 0).take (α - 0 + 1)) v₁ (q[α]'hα))
    (hlen : 2 ≤ (A ++ ((q.drop 0).take (α - 0 + 1)).tail).length) :
    lastTrackEdge (A ++ ((q.drop 0).take (α - 0 + 1)).tail) hlen =
      s(q[α - 1]'(by omega), q[α]'hα) := by
  have hsl : ((q.drop 0).take (α - 0 + 1)).length = α - 0 + 1 := length_slice q (Nat.zero_le α) hα
  have hglue : A.getLast? = ((q.drop 0).take (α - 0 + 1)).head? := by
    rw [hA.getLast?_eq, hB0.head?_eq]
  refine (lastTrackEdge_append_tail hglue (by omega) hlen).trans ?_
  simp only [lastTrackEdge]
  have e1 : ((q.drop 0).take (α - 0 + 1))[((q.drop 0).take (α - 0 + 1)).length - 2]'(by omega) =
      q[α - 1]'(by omega) := by
    rw [getElem_slice q (by omega)]
    exact getElem_eq_of_index_eq q (by omega) _ _
  have e2 : ((q.drop 0).take (α - 0 + 1))[((q.drop 0).take (α - 0 + 1)).length - 1]'(by omega) =
      q[α]'hα := by
    rw [getElem_slice q (by omega)]
    exact getElem_eq_of_index_eq q (by omega) _ _
  rw [e1, e2]

/-- When `β + 1 < q.length`, take the piece of `q` from position `β` to the end, reversed and
without its first vertex. The last edge of `A` followed by this piece is `s(q[β + 1], q[β])`. -/
private theorem lastTrackEdge_append_slice_reverse {A q : List W} {w v₂ : W} {β : ℕ}
    (h1 : β + 1 < q.length) (hA : IsTrackFrom H A w v₂)
    (hB1 : IsTrackFrom H ((q.drop β).take (q.length - 1 - β + 1)).reverse v₂ (q[β]'(by omega)))
    (hlen : 2 ≤ (A ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail).length) :
    lastTrackEdge (A ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail) hlen =
      s(q[β + 1]'h1, q[β]'(by omega)) := by
  have hsl : ((q.drop β).take (q.length - 1 - β + 1)).length = q.length - 1 - β + 1 :=
    length_slice q (by omega) (by omega)
  have hslr : ((q.drop β).take (q.length - 1 - β + 1)).reverse.length = q.length - 1 - β + 1 := by
    rw [List.length_reverse]; exact hsl
  have hglue : A.getLast? = ((q.drop β).take (q.length - 1 - β + 1)).reverse.head? := by
    rw [hA.getLast?_eq, hB1.head?_eq]
  refine (lastTrackEdge_append_tail hglue (by omega) hlen).trans ?_
  simp only [lastTrackEdge]
  have key : ∀ (t : ℕ) (ht : t < ((q.drop β).take (q.length - 1 - β + 1)).reverse.length)
      (ht' : β + (q.length - β - 1 - t) < q.length),
      ((q.drop β).take (q.length - 1 - β + 1)).reverse[t]'ht = q[β + (q.length - β - 1 -
          t)]'ht' := by
    intro t ht ht'
    rw [List.getElem_reverse, getElem_slice q (by omega)]
    exact getElem_eq_of_index_eq q (by omega) _ _
  rw [key _ (by omega) (by omega), key _ (by omega) (by omega)]
  congr 1
  · exact getElem_eq_of_index_eq q (by omega) _ _
  · exact getElem_eq_of_index_eq q (by omega) _ _

/-- The three extended tracks meet pairwise only at `w`. -/
private theorem extended_tracks_pairwise_meet {D q Sm : List W} {v₁ v₂ w : W} {α β : ℕ}
    {SS : Fin 3 → List W}
    (hDq : ∀ z ∈ D, z ∈ q → z = v₁ ∨ z = v₂) (hSmq : ∀ x ∈ Sm, x ∉ q)
    (hmt : ∀ i j : Fin 3, i ≠ j → ∀ z ∈ SS i, z ∈ SS j → z = w)
    (hsub0 : ∀ z ∈ SS 0, z ∈ D) (hsub1 : ∀ z ∈ SS 1, z ∈ D) (hSSm : ∀ z ∈ SS 2, z ∈ Sm)
    (hv2S0 : v₂ ∉ SS 0) (hv1S1 : v₁ ∉ SS 1)
    (hv2B0 : v₂ ∉ (q.drop 0).take (α - 0 + 1)) (hv1B1 : v₁ ∉ ((q.drop β).take (q.length - 1 - β +
        1)).reverse)
    (hB0B1 : ∀ z ∈ (q.drop 0).take (α - 0 + 1), z ∉ ((q.drop β).take (q.length - 1 - β +
        1)).reverse)
    (hm0 : ∀ z ∈ SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail, z ∈ SS 0 ∨ z ∈ (q.drop 0).take (α -
        0 + 1))
    (hm1 : ∀ z ∈ SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail,
      z ∈ SS 1 ∨ z ∈ ((q.drop β).take (q.length - 1 - β + 1)).reverse) :
    ∀ i j : Fin 3, i ≠ j →
      ∀ z ∈ ![SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail,
              SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail, SS 2] i,
        z ∈ ![SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail,
              SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail, SS 2] j → z = w := by
  have key01 : ∀ z : W, z ∈ SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail →
      z ∈ SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail → z = w := by
    intro z hz hz'
    rcases hm0 z hz with h | h <;> rcases hm1 z hz' with h' | h'
    · exact hmt 0 1 (by decide) z h h'
    · rcases hDq z (hsub0 z h) (mem_of_mem_slice (List.mem_reverse.mp h')) with e | e
      · exact absurd (e ▸ h') hv1B1
      · exact absurd (e ▸ h) hv2S0
    · rcases hDq z (hsub1 z h') (mem_of_mem_slice h) with e | e
      · exact absurd (e ▸ h') hv1S1
      · exact absurd (e ▸ h) hv2B0
    · exact absurd h' (hB0B1 z h)
  have key02 : ∀ z : W, z ∈ SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail → z ∈ SS 2 → z = w :=
      fun z hz hz' =>
    (hm0 z hz).elim (fun h => hmt 0 2 (by decide) z h hz')
      (fun h => absurd (mem_of_mem_slice h) (hSmq z (hSSm z hz')))
  have key12 : ∀ z : W, z ∈ SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail →
      z ∈ SS 2 → z = w := fun z hz hz' =>
    (hm1 z hz).elim (fun h => hmt 1 2 (by decide) z h hz')
      (fun h => absurd (mem_of_mem_slice (List.mem_reverse.mp h)) (hSmq z (hSSm z hz')))
  intro i j hij z hz hz'
  fin_cases i <;> fin_cases j <;> dsimp only at hz hz' ⊢
  · exact absurd rfl hij
  · exact key01 z hz hz'
  · exact key02 z hz hz'
  · exact key01 z hz' hz
  · exact absurd rfl hij
  · exact key12 z hz hz'
  · exact key02 z hz' hz
  · exact key12 z hz' hz
  · exact absurd rfl hij

/-- Let `D` be a return track from `v₁` to `v₂` meeting `q` only at its ends, let `w` be an internal
vertex of `D`, and let `Sm` be a track from `c` to `w` meeting `D` only at `w` and avoiding `q`. For
positions `α < β` of `q`, there are three tracks from `w` meeting only at `w`. The first runs along
`D` to `v₁` and then along `q` to `q[α]`, the second runs along `D` to `v₂` and then back along `q`
to `q[β]`, and the third is `Sm` reversed. -/
theorem exists_extended_tracks
    {D q Sm : List W} {v₁ v₂ c w : W} {k α β : ℕ}
    (hD : IsTrackFrom H D v₁ v₂) (hq : IsTrackFrom H q v₁ v₂)
    (hk0 : 0 < k) (hklt : k + 1 < D.length) (hkw : D[k]? = some w)
    (hDq : ∀ z ∈ D, z ∈ q → z = v₁ ∨ z = v₂)
    (hSm : IsTrackFrom H Sm c w) (hSm2 : 2 ≤ Sm.length)
    (hSmD : ∀ x ∈ Sm, x ∈ D → x = w) (hSmq : ∀ x ∈ Sm, x ∉ q)
    (hαβ : α < β) (hβ : β < q.length) :
    ∃ (b : Fin 3 → W) (S : Fin 3 → List W) (hS : ∀ i, IsTrackFrom H (S i) w (b i))
      (hlen : ∀ i, 2 ≤ (S i).length),
      b 0 = q[α]'(by omega) ∧ b 1 = q[β]'hβ ∧ b 2 = c ∧
      (∀ i j : Fin 3, i ≠ j → ∀ z ∈ S i, z ∈ S j → z = w) ∧
      (∀ z ∈ S 0, z ∈ D ∨ z ∈ (q.drop 0).take (α - 0 + 1)) ∧
      (∀ z ∈ S 1, z ∈ D ∨ z ∈ (q.drop β).take (q.length - 1 - β + 1)) ∧
      (∀ z ∈ S 2, z ∈ Sm) ∧ v₂ ∉ S 0 ∧ v₁ ∉ S 1 ∧
      (∃ z₀ ∈ D, firstTrackEdge (S 0) (hlen 0) = s(w, z₀) ∧ (z₀ ∈ q → z₀ = v₁ ∧ H.Adj w v₁)) ∧
      (∃ z₁ ∈ D, firstTrackEdge (S 1) (hlen 1) = s(w, z₁) ∧ (z₁ ∈ q → z₁ = v₂ ∧ H.Adj w v₂)) ∧
      (∃ z₂ ∈ Sm, firstTrackEdge (S 2) (hlen 2) = s(w, z₂)) ∧
      (∀ h1 : 1 ≤ α, lastTrackEdge (S 0) (hlen 0)
          = s(q[α - 1]'(by omega), q[α]'(by omega))) ∧
      (∀ h1 : β + 1 < q.length, lastTrackEdge (S 1) (hlen 1)
          = s(q[β + 1]'h1, q[β]'hβ)) ∧ S 2 = Sm.reverse := by
  classical
  have hDk : D[k]'(by omega) = w := by
    rw [List.getElem?_eq_getElem (by omega : k < D.length)] at hkw
    exact Option.some_injective _ hkw
  have hD0 : D[0]'(by omega) = v₁ := by
    have h := hD.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hDl : D[D.length - 1]'(by omega) = v₂ := by
    have h := hD.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hwv1 : w ≠ v₁ := fun hc => by
    have : k = 0 := hD.nodup.getElem_inj_iff.mp (by rw [hDk, hc, hD0]); omega
  have hwv2 : w ≠ v₂ := fun hc => by
    have : k = D.length - 1 := hD.nodup.getElem_inj_iff.mp (by rw [hDk, hc, hDl]); omega
  obtain ⟨bb, SS, hbb0, hbb1, hbb2, htr, hln, hmt, hsub0, hsub1, hSS2⟩ :=
    exists_three_tracks hD hk0 hklt hkw hSm hSm2 hSmD
  have hend : ∀ i : Fin 3, bb i ∈ SS i := fun i => List.mem_of_mem_getLast? (htr i).getLast?_eq
  have hSSm : ∀ z ∈ SS 2, z ∈ Sm := fun z hz => List.mem_reverse.mp (hSS2 ▸ hz)
  have hv2S0 : v₂ ∉ SS 0 := fun hc => hwv2 (hmt 0 1 (by decide) v₂ hc (hbb1 ▸ hend 1)).symm
  have hv1S1 : v₁ ∉ SS 1 := fun hc => hwv1 (hmt 1 0 (by decide) v₁ hc (hbb0 ▸ hend 0)).symm
  obtain ⟨hB0, hB1, hv2B0, hv1B1, hB0B1⟩ := slice_ends_disjoint hq hαβ hβ
  have hc0 : ∀ z : W, z ∈ SS 0 → z ∈ (q.drop 0).take (α - 0 + 1) → z = v₁ := fun z hz hz' =>
    (hDq z (hsub0 z hz) (mem_of_mem_slice hz')).resolve_right (fun h => hv2S0 (h ▸ hz))
  have hc1 : ∀ z : W, z ∈ SS 1 → z ∈ ((q.drop β).take (q.length - 1 - β + 1)).reverse → z = v₂ :=
    fun z hz hz' =>
      (hDq z (hsub1 z hz) (mem_of_mem_slice (List.mem_reverse.mp hz'))).resolve_left
        (fun h => hv1S1 (h ▸ hz))
  obtain ⟨hg0, hm0⟩ := isTrackFrom_append_tail H (SS 0) ((q.drop 0).take (α - 0 + 1)) w v₁
    (q[α]'(by omega)) (hbb0 ▸ htr 0) hB0 hc0
  obtain ⟨hg1, hm1⟩ := isTrackFrom_append_tail H (SS 1)
    ((q.drop β).take (q.length - 1 - β + 1)).reverse w v₂ (q[β]'hβ) (hbb1 ▸ htr 1) hB1 hc1
  refine ⟨![q[α]'(by omega), q[β]'hβ, c],
    ![SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail,
      SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail, SS 2],
    ?_, ?_, rfl, rfl, rfl,
    extended_tracks_pairwise_meet hDq hSmq hmt hsub0 hsub1 hSSm hv2S0 hv1S1 hv2B0 hv1B1 hB0B1
      hm0 hm1,
    fun z hz => (hm0 z hz).imp (hsub0 z) id,
    fun z hz => (hm1 z hz).imp (hsub1 z) List.mem_reverse.mp, hSSm,
    fun hc => (hm0 v₂ hc).elim hv2S0 hv2B0, fun hc => (hm1 v₁ hc).elim hv1S1 hv1B1,
    firstTrackEdge_of_append_tail_branch (hbb0 ▸ htr 0) (hln 0) _ hsub0 hDq hv2S0,
    firstTrackEdge_of_append_tail_branch (hbb1 ▸ htr 1) (hln 1) _ hsub1
      (fun z hz hzq => (hDq z hz hzq).symm) hv1S1, ?_,
    fun h1 => lastTrackEdge_append_slice_zero (by omega) h1 (hbb0 ▸ htr 0) hB0 _,
    fun h1 => lastTrackEdge_append_slice_reverse h1 (hbb1 ▸ htr 1) hB1 _, hSS2⟩
  · intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hbb2 ▸ htr 2
  · rintro ⟨_ | _ | _ | i, hi⟩
    · simp only [Fin.mk_zero, Matrix.cons_val_zero, List.length_append]; have := hln 0; omega
    · have h1 :
          (![SS 0 ++ ((q.drop 0).take (α - 0 + 1)).tail,
            SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail, SS 2] ⟨1, hi⟩) =
          SS 1 ++ ((q.drop β).take (q.length - 1 - β + 1)).reverse.tail := rfl
      rw [h1, List.length_append]
      have := hln 1; omega
    · exact hln 2
    · omega
  · have h0 : (SS 2)[0]'(by have := hln 2; omega) = w := by
      have h := (htr 2).head?_eq
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := hln 2; omega)] at h
      exact Option.some_injective _ h
    exact ⟨(SS 2)[1]'(by have := hln 2; omega), hSSm _ (List.getElem_mem _),
      congrArg (fun a => s(a, (SS 2)[1]'(by have := hln 2; omega))) h0⟩

end PaperLib.PerfectGraph
