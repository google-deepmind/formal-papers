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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.TwoChordSubdivision
import Mathlib.Tactic.TypeStar

/-!
# A hole with two crossing attachments

Let `C` be an even hole and let `a, b` be nonadjacent vertices off `C`, each with four neighbours on
`C` forming two consecutive pairs, placed so that the gaps have the right parities. Then `C` with
`a` and `b` induces the line graph of a cycle with two crossing chords, which is a bipartite
subdivision of `K₄`. This file proves that this cannot happen in a graph in `F₃`. It is the last
step of the result on rim neighbours of opposite parity in an odd wheel.

## Main results

* `not_inF3_of_two_chord_config`: no such configuration in `F₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## `Hg` is a subdivision of `K₄` -/

section SubDiv

variable {n P R Q : ℕ} [NeZero n]

variable (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)

include h0R hRP hPQ hQn

private theorem iot_injective : Function.Injective (twoChordBranch n P R Q) := by
  intro u v huv
  have h1 := twoChordBranch_val h0R hRP hPQ hQn u
  have h2 := twoChordBranch_val h0R hRP hPQ hQn v
  have hb : twoChordPos P R Q u = twoChordPos P R Q v := by rw [← h1, ← h2, huv]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    simp only [twoChordPos_zero, twoChordPos_one, twoChordPos_two, twoChordPos_three]
        at hb <;> first | rfl | omega

/-- Every vertex of `Hg` is a branch vertex or an interior vertex of a track. -/
private theorem Hg_cover (w : Fin n) :
    (∃ u : Fin 4, w = twoChordBranch n P R Q u) ∨
      ∃ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v ∧
        w ∈ interior (twoChordTrack n P R Q u v) := by
  have hw : w.val < n := w.isLt
  have hcy : ∀ k : ℕ, k < n → w.val = k → w = twoChordVertex n k := by
    intro k hk hwk
    apply Fin.val_injective
    rw [twoChordVertex_val, Nat.mod_eq_of_lt hk, hwk]
  rcases (by omega : w.val = 0 ∨ w.val = R ∨ w.val = P ∨ w.val = Q ∨
      (0 < w.val ∧ w.val < R) ∨ (R < w.val ∧ w.val < P) ∨ (P < w.val ∧ w.val < Q) ∨
      (Q < w.val ∧ w.val < n)) with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨0, by rw [twoChordBranch_zero]; exact hcy 0 (by omega) h⟩
  · exact Or.inl ⟨1, by rw [twoChordBranch_one]; exact hcy R (by omega) h⟩
  · exact Or.inl ⟨2, by rw [twoChordBranch_two]; exact hcy P (by omega) h⟩
  · exact Or.inl ⟨3, by rw [twoChordBranch_three]; exact hcy Q (by omega) h⟩
  · refine Or.inr ⟨0, 1, by decide, ?_⟩
    rw [twoChordTrack_zero_one, mem_interior_twoChordArc_iff]
    exact ⟨w.val, by omega, by omega, by rw [Nat.zero_add]; exact hcy w.val hw rfl⟩
  · refine Or.inr ⟨1, 2, by decide, ?_⟩
    rw [twoChordTrack_one_two, mem_interior_twoChordArc_iff]
    refine ⟨w.val - R, by omega, by omega, ?_⟩
    rw [show R + (w.val - R) = w.val from by omega]
    exact hcy w.val hw rfl
  · refine Or.inr ⟨2, 3, by decide, ?_⟩
    rw [twoChordTrack_two_three, mem_interior_twoChordArc_iff]
    refine ⟨w.val - P, by omega, by omega, ?_⟩
    rw [show P + (w.val - P) = w.val from by omega]
    exact hcy w.val hw rfl
  · refine Or.inr ⟨3, 0, by decide, ?_⟩
    rw [twoChordTrack_three_zero, mem_interior_twoChordArc_iff]
    refine ⟨w.val - Q, by omega, by omega, ?_⟩
    rw [show Q + (w.val - Q) = w.val from by omega]
    exact hcy w.val hw rfl

omit h0R hRP hPQ in
/-- Every edge of `Hg` is either a cycle edge `w_k w_{k+1}` or one of the two chords. -/
private theorem Hg_edge_cases {i j : Fin n} (hadj : (twoChordCycle n P R Q).Adj i j) :
    (∃ k : ℕ, k < n ∧ s(i, j) = s(twoChordVertex n k, twoChordVertex n (k + 1))) ∨
      s(i, j) = s(twoChordVertex n 0, twoChordVertex n P) ∨ s(i, j) = s(twoChordVertex n R,
          twoChordVertex n Q) := by
  obtain ⟨hne, hc⟩ := hadj
  have hself : ∀ x : Fin n, twoChordVertex n x.val = x := twoChordVertex_val_self n
  rcases hc with (h | h) | (h | h) | (h | h)
  · refine Or.inl ⟨i.val, i.isLt, ?_⟩
    have e1 : twoChordVertex n i.val = i := hself i
    have e2 : twoChordVertex n (i.val + 1) = j := by
      apply Fin.val_injective
      rw [twoChordVertex_val, ← h]
    rw [e1, e2]
  · refine Or.inl ⟨j.val, j.isLt, ?_⟩
    have e1 : twoChordVertex n j.val = j := hself j
    have e2 : twoChordVertex n (j.val + 1) = i := by
      apply Fin.val_injective
      rw [twoChordVertex_val, ← h]
    rw [e1, e2]
    exact Sym2.eq_swap
  · obtain ⟨h1, h2⟩ := h
    refine Or.inr (Or.inl ?_)
    have e1 : twoChordVertex n 0 = i := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.zero_mod, h1]
    have e2 : twoChordVertex n P = j := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : P < n), h2]
    rw [e1, e2]
  · obtain ⟨h1, h2⟩ := h
    refine Or.inr (Or.inl ?_)
    have e1 : twoChordVertex n 0 = j := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.zero_mod, h1]
    have e2 : twoChordVertex n P = i := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : P < n), h2]
    rw [e1, e2]
    exact Sym2.eq_swap
  · obtain ⟨h1, h2⟩ := h
    refine Or.inr (Or.inr ?_)
    have e1 : twoChordVertex n R = i := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : R < n), h1]
    have e2 : twoChordVertex n Q = j := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : Q < n), h2]
    rw [e1, e2]
  · obtain ⟨h1, h2⟩ := h
    refine Or.inr (Or.inr ?_)
    have e1 : twoChordVertex n R = j := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : R < n), h1]
    have e2 : twoChordVertex n Q = i := by
      apply Fin.val_injective; rw [twoChordVertex_val, Nat.mod_eq_of_lt (by omega : Q < n), h2]
    rw [e1, e2]
    exact Sym2.eq_swap

end SubDiv

section ArcEdges

variable {n : ℕ} [NeZero n]

private theorem arc_edge_mem (s len k : ℕ) (hk : k < len) :
    s(twoChordVertex n (s + k), twoChordVertex n (s + k + 1)) ∈ trackEdges (twoChordArc n s
        len) := by
  refine ⟨k, by rw [twoChordArc_length]; omega, ?_⟩
  rw [twoChordArc_getElem n s len (by rw [twoChordArc_length]; omega),
    twoChordArc_getElem n s len (by rw [twoChordArc_length]; omega), Nat.add_assoc]

private theorem arc_edge_mem' (s len k : ℕ) (h1 : s ≤ k) (h2 : k < s + len) :
    s(twoChordVertex n k, twoChordVertex n (k + 1)) ∈ trackEdges (twoChordArc n s len) := by
  have h := arc_edge_mem (n := n) s len (k - s) (by omega)
  rwa [show s + (k - s) = k from by omega] at h

end ArcEdges

section EdgeSet

variable {n P R Q : ℕ} [NeZero n]

variable (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)

include h0R hRP hPQ hQn

private theorem Hg_edgeSet :
    (twoChordCycle n P R Q).edgeSet =
      ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        trackEdges (twoChordTrack n P R Q u v) := by
  have hmem : ∀ (u v : Fin 4), u ≠ v → ∀ e : Sym2 (Fin n), e ∈ trackEdges (twoChordTrack n P R Q
      u v) →
      e ∈ (⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        trackEdges (twoChordTrack n P R Q u v)) := by
    intro u v huv e he
    simp only [Set.mem_iUnion]
    exact ⟨u, v, by simpa using huv, he⟩
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    constructor
    · intro he
      have hadj : (twoChordCycle n P R Q).Adj i j := he
      rcases Hg_edge_cases hQn hadj with ⟨k, hk, hEq⟩ | hEq | hEq
      · rw [hEq]
        rcases (by omega : k < R ∨ (R ≤ k ∧ k < P) ∨ (P ≤ k ∧ k < Q) ∨ (Q ≤ k ∧ k < n))
          with h | h | h | h
        · exact hmem 0 1 (by decide) _
              (by rw [twoChordTrack_zero_one]; exact arc_edge_mem' 0 R k (by omega) (by omega))
        · exact hmem 1 2 (by decide) _
            (by rw [twoChordTrack_one_two]; exact arc_edge_mem' R (P - R) k (by omega) (by omega))
        · exact hmem 2 3 (by decide) _
            (by rw [twoChordTrack_two_three]; exact arc_edge_mem' P (Q - P) k (by omega) (by omega))
        · exact hmem 3 0 (by decide) _
            (by
                rw [twoChordTrack_three_zero]; exact arc_edge_mem' Q (n - Q) k (by omega) (by
                    omega))
      · rw [hEq]
        refine hmem 0 2 (by decide) _ ?_
        rw [twoChordTrack_zero_two]
        exact ⟨0, by simp, rfl⟩
      · rw [hEq]
        refine hmem 1 3 (by decide) _ ?_
        rw [twoChordTrack_one_three]
        exact ⟨0, by simp, rfl⟩
    · intro he
      simp only [Set.mem_iUnion] at he
      obtain ⟨u, v, huv, k, hk, hEq⟩ := he
      rw [hEq, SimpleGraph.mem_edgeSet]
      obtain ⟨⟨-, -, hadj⟩, -, -⟩ :=
        twoChordTrack_isTrackFrom h0R hRP hPQ hQn u v (by simpa using huv)
      exact hadj k hk

/-- **`Hg n P R Q` is a subdivision of `K₄`.** -/
private theorem Hg_isSubdivision : IsSubdivision (⊤ : SimpleGraph (Fin 4)) (twoChordCycle n P R
    Q) := by
  refine ⟨twoChordBranch n P R Q, twoChordTrack n P R Q, iot_injective h0R hRP hPQ hQn, ?_, ?_, ?_,
      ?_, ?_, ?_,
    Hg_edgeSet h0R hRP hPQ hQn⟩
  · intro u v huv
    exact twoChordTrack_isTrackFrom h0R hRP hPQ hQn u v (by simpa using huv)
  · intro u v huv
    have h2 := two_le_twoChordTrack_length h0R hRP hPQ hQn u v (by simpa using huv)
    unfold pathLength
    omega
  · intro u v huv
    exact twoChordTrack_reverse u v (by simpa using huv)
  · intro u v u' v' huv huv' hs w hw hmem
    have h1 : InTwoChordArc n P R Q u v w.val :=
      inTwoChordArc_of_mem_interior h0R hRP hPQ hQn u v (by simpa using huv) w hw
    rcases mem_twoChordTrack_cases hRP hPQ hQn u' v' (by simpa using huv') w hmem with h | h | h
    · exact ne_twoChordPos_of_inTwoChordArc h0R hRP hPQ h1 u' h
    · exact ne_twoChordPos_of_inTwoChordArc h0R hRP hPQ h1 v' h
    · exact hs ((twoChordArcEdge_eq_of_inTwoChordArc hRP hPQ h1).trans
        (twoChordArcEdge_eq_of_inTwoChordArc hRP hPQ h).symm)
  · rintro u v huv w hw ⟨x, hx⟩
    have h1 : InTwoChordArc n P R Q u v w.val :=
      inTwoChordArc_of_mem_interior h0R hRP hPQ hQn u v (by simpa using huv) w hw
    refine ne_twoChordPos_of_inTwoChordArc h0R hRP hPQ h1 x ?_
    rw [← hx, twoChordBranch_val h0R hRP hPQ hQn x]
  · exact Hg_cover h0R hRP hPQ hQn

/-! ## `Hg` is bipartite -/

omit [NeZero n] h0R in
/-- The two-colouring `w ↦ w mod 2` shows that `Hg n P R Q` is bipartite, given that `n` is
even, that `P` is odd and that `Q - R` is odd. -/
private theorem Hg_bipartite (hneven : Even n) (hPodd : ¬ Even P) (hRQodd : ¬ Even (R + (n - Q))) :
    (twoChordCycle n P R Q).IsBipartite := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hneven
  have hP2 : P % 2 = 1 := Nat.not_even_iff.mp hPodd
  have hRQ2 : (R + (n - Q)) % 2 = 1 := Nat.not_even_iff.mp hRQodd
  have key : ∀ x y : ℕ, x < n → y < n → y = (x + 1) % n → x % 2 ≠ y % 2 := by
    intro x y hx hy hxy
    rcases Nat.lt_or_ge (x + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h] at hxy; omega
    · rw [show x + 1 = n from by omega, Nat.mod_self] at hxy; omega
  refine ⟨SimpleGraph.Coloring.mk (fun w : Fin n => (⟨w.val % 2, by omega⟩ : Fin 2)) ?_⟩
  intro u v huv
  obtain ⟨hne, hc⟩ := huv
  simp only [ne_eq, Fin.mk.injEq]
  rcases hc with (h | h) | ((h | h) | (h | h))
  · exact key u.val v.val u.isLt v.isLt h
  · exact (key v.val u.val v.isLt u.isLt h).symm
  · omega
  · omega
  · omega
  · omega

private theorem Hg_isBipartiteSubdivision (hneven : Even n) (hPodd : ¬ Even P)
    (hRQodd : ¬ Even (R + (n - Q))) :
    IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) (twoChordCycle n P R Q) :=
  ⟨Hg_isSubdivision h0R hRP hPQ hQn, Hg_bipartite hRP hPQ hQn hneven hPodd hRQodd⟩

end EdgeSet

/-! ## The line-graph isomorphism -/

/-- Indexing of the `n + 2` edges of `twoChordCycle n P R Q`: the `n` cycle edges followed by the
two chords `0-P` and `R-Q`. -/
private def twoChordEdgeIdx (n P R Q : ℕ) [NeZero n] (i : Fin (n + 2)) : Sym2 (Fin n) :=
  if i.val < n then s(twoChordVertex n i.val, twoChordVertex n (i.val + 1))
  else if i.val = n then s(twoChordVertex n 0, twoChordVertex n P)
  else s(twoChordVertex n R, twoChordVertex n Q)

/-- Cycle edges of `twoChordCycle` are pairwise distinct and distinct from non-cycle chords. -/
private theorem twoChord_cycle_edge_ne {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (∀ s t : ℕ, s < n → t < n → s ≠ t →
        s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
          s(twoChordVertex n t, twoChordVertex n (t + 1))) ∧
    (∀ a b : ℕ, a < n → b < n → a + 1 < b → ¬ (a = 0 ∧ b = n - 1) →
      ∀ s : ℕ, s < n →
        s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
          s(twoChordVertex n a, twoChordVertex n b)) := by
  have hce : ∀ x y : ℕ, x < n → y < n → (twoChordVertex n x = twoChordVertex n y ↔ x = y) :=
    fun x y hx hy => ⟨twoChordVertex_inj_of_lt n hx hy, fun h => by rw [h]⟩
  have hstep : ∀ x : ℕ, x < n →
      x + 1 = (x + 1) % n ∨ (x = n - 1 ∧ (x + 1) % n = 0) := fun x hx => by
    rcases Nat.lt_or_ge (x + 1) n with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h).symm
    · exact Or.inr ⟨by omega, by rw [show x + 1 = n from by omega, Nat.mod_self]⟩
  have hcycsucc : ∀ x : ℕ, twoChordVertex n (x + 1) = twoChordVertex n ((x + 1) % n) := fun x =>
    Fin.val_injective (by
      rw [twoChordVertex_val, twoChordVertex_val, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))])
  refine ⟨?_, ?_⟩
  · intro s t hs ht hst heq
    set s' := (s + 1) % n with hs'
    set t' := (t + 1) % n with ht'
    have hs'lt : s' < n := Nat.mod_lt _ (by omega)
    have ht'lt : t' < n := Nat.mod_lt _ (by omega)
    have Hs := hstep s hs; have Ht := hstep t ht
    rw [hcycsucc s, hcycsucc t, ← hs', ← ht'] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hst ((hce s t hs ht).mp h1)
    · have := (hce s t' hs ht'lt).mp h1; have := (hce s' t hs'lt ht).mp h2; omega
  · intro a b ha hb hab hwrap s hs heq
    set s' := (s + 1) % n with hs'
    have hs'lt : s' < n := Nat.mod_lt _ (by omega)
    have Hs := hstep s hs
    rw [hcycsucc s, ← hs'] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (hce s a hs ha).mp h1; have := (hce s' b hs'lt hb).mp h2; omega
    · have := (hce s b hs hb).mp h1; have := (hce s' a hs'lt ha).mp h2; omega

/-- Two cycle edges of `twoChordCycle` are distinct and share an endpoint iff their indices are
cyclically adjacent. -/
private theorem twoChord_cycle_edges_meet_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {s t : ℕ} (hs : s < n) (ht : t < n) :
    (s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
        s(twoChordVertex n t, twoChordVertex n (t + 1)) ∧
      ∃ v : Fin n, v ∈ s(twoChordVertex n s, twoChordVertex n (s + 1)) ∧
        v ∈ s(twoChordVertex n t, twoChordVertex n (t + 1))) ↔
      (t = (s + 1) % n ∨ s = (t + 1) % n) := by
  have hce : ∀ x y : ℕ, x < n → y < n → (twoChordVertex n x = twoChordVertex n y ↔ x = y) :=
    fun x y hx hy => ⟨twoChordVertex_inj_of_lt n hx hy, fun h => by rw [h]⟩
  have hstep : ∀ x : ℕ, x < n →
      x + 1 = (x + 1) % n ∨ (x = n - 1 ∧ (x + 1) % n = 0) := fun x hx => by
    rcases Nat.lt_or_ge (x + 1) n with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h).symm
    · exact Or.inr ⟨by omega, by rw [show x + 1 = n from by omega, Nat.mod_self]⟩
  have hcycsucc : ∀ x : ℕ, twoChordVertex n (x + 1) = twoChordVertex n ((x + 1) % n) := fun x =>
    Fin.val_injective (by
      rw [twoChordVertex_val, twoChordVertex_val, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))])
  have hex : ∀ x y z w : Fin n, (∃ v : Fin n, v ∈ s(x, y) ∧ v ∈ s(z, w)) ↔
      (x = z ∨ x = w ∨ y = z ∨ y = w) := fun x y z w => by
    constructor
    · rintro ⟨v, hv1, hv2⟩; rw [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> tauto
    · rintro (h | h | h | h) <;> [exact ⟨x, by simp, by simp [h]⟩;
        exact ⟨x, by simp, by simp [h]⟩; exact ⟨y, by simp, by simp [h]⟩;
        exact ⟨y, by simp, by simp [h]⟩]
  set s' := (s + 1) % n with hs'
  set t' := (t + 1) % n with ht'
  have hs'lt : s' < n := Nat.mod_lt _ (by omega)
  have ht'lt : t' < n := Nat.mod_lt _ (by omega)
  have Hs := hstep s hs; have Ht := hstep t ht
  rw [hcycsucc s, hcycsucc t, ← hs', ← ht', hex,
    hce s t hs ht, hce s t' hs ht'lt, hce s' t hs'lt ht, hce s' t' hs'lt ht'lt]
  constructor
  · rintro ⟨hne, h | h | h | h⟩
    · exact absurd (by rw [h, show s' = t' from by omega]) hne
    · exact Or.inr h
    · exact Or.inl h.symm
    · exact absurd (by rw [show s = t from by omega, h]) hne
  · rintro (h | h)
    · refine ⟨fun heq => ?_, Or.inr (Or.inr (Or.inl h.symm))⟩
      rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨e1, e2⟩
      · have := (hce s t hs ht).mp e1; omega
      · have := (hce s t' hs ht'lt).mp e1; have := (hce s' t hs'lt ht).mp e2; omega
    · refine ⟨fun heq => ?_, Or.inr (Or.inl h)⟩
      rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨e1, e2⟩
      · have := (hce s t hs ht).mp e1; omega
      · have := (hce s t' hs ht'lt).mp e1; have := (hce s' t hs'lt ht).mp e2; omega

/-- Adjacency characterization among the `n + 2` indexed edges of `twoChordCycle n P R Q` in its
line graph. -/
private theorem twoChordEdgeIdx_distinct_and_meet {n P R Q : ℕ} [NeZero n]
    (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n) :
    (∀ s t : ℕ, s < n → t < n → s ≠ t →
        s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
          s(twoChordVertex n t, twoChordVertex n (t + 1))) ∧
    (∀ s : ℕ, s < n →
        s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
          s(twoChordVertex n 0, twoChordVertex n P)) ∧
    (∀ s : ℕ, s < n →
        s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
          s(twoChordVertex n R, twoChordVertex n Q)) ∧
    (s(twoChordVertex n 0, twoChordVertex n P) ≠ s(twoChordVertex n R, twoChordVertex n Q)) ∧
    (∀ s t : ℕ, s < n → t < n →
        ((s(twoChordVertex n s, twoChordVertex n (s + 1)) ≠
            s(twoChordVertex n t, twoChordVertex n (t + 1)) ∧
          ∃ v : Fin n, v ∈ s(twoChordVertex n s, twoChordVertex n (s + 1)) ∧
            v ∈ s(twoChordVertex n t, twoChordVertex n (t + 1))) ↔
          (t = (s + 1) % n ∨ s = (t + 1) % n))) ∧
    (∀ s : ℕ, s < n →
        ((∃ v : Fin n, v ∈ s(twoChordVertex n s, twoChordVertex n (s + 1)) ∧
            v ∈ s(twoChordVertex n 0, twoChordVertex n P)) ↔
          (s = 0 ∨ s = n - 1 ∨ s = P - 1 ∨ s = P))) ∧
    (∀ s : ℕ, s < n →
        ((∃ v : Fin n, v ∈ s(twoChordVertex n s, twoChordVertex n (s + 1)) ∧
            v ∈ s(twoChordVertex n R, twoChordVertex n Q)) ↔
          (s = R - 1 ∨ s = R ∨ s = Q - 1 ∨ s = Q))) ∧
    (¬ ∃ v : Fin n, v ∈ s(twoChordVertex n 0, twoChordVertex n P) ∧
        v ∈ s(twoChordVertex n R, twoChordVertex n Q)) := by
  have hce : ∀ x y : ℕ, x < n → y < n → (twoChordVertex n x = twoChordVertex n y ↔ x = y) :=
    fun x y hx hy => ⟨twoChordVertex_inj_of_lt n hx hy, fun h => by rw [h]⟩
  have hstep : ∀ x : ℕ, x < n →
      x + 1 = (x + 1) % n ∨ (x = n - 1 ∧ (x + 1) % n = 0) := fun x hx => by
    rcases Nat.lt_or_ge (x + 1) n with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h).symm
    · exact Or.inr ⟨by omega, by rw [show x + 1 = n from by omega, Nat.mod_self]⟩
  have hcycsucc : ∀ x : ℕ, twoChordVertex n (x + 1) = twoChordVertex n ((x + 1) % n) := fun x =>
    Fin.val_injective (by
      rw [twoChordVertex_val, twoChordVertex_val, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))])
  have hex : ∀ x y z w : Fin n, (∃ v : Fin n, v ∈ s(x, y) ∧ v ∈ s(z, w)) ↔
      (x = z ∨ x = w ∨ y = z ∨ y = w) := fun x y z w => by
    constructor
    · rintro ⟨v, hv1, hv2⟩; rw [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> tauto
    · rintro (h | h | h | h) <;> [exact ⟨x, by simp, by simp [h]⟩;
        exact ⟨x, by simp, by simp [h]⟩; exact ⟨y, by simp, by simp [h]⟩;
        exact ⟨y, by simp, by simp [h]⟩]
  obtain ⟨hneRR, hneChord⟩ := twoChord_cycle_edge_ne (n := n) (by omega)
  refine ⟨hneRR, hneChord 0 P (by omega) (by omega) (by omega) (by omega),
    hneChord R Q (by omega) (by omega) (by omega) (by omega), ?_,
    fun s t hs ht => twoChord_cycle_edges_meet_iff (by omega) hs ht, ?_, ?_, ?_⟩
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := (hce 0 R (by omega) (by omega)).mp h1; omega
    · have := (hce 0 Q (by omega) (by omega)).mp h1; omega
  · intro s hs
    set s' := (s + 1) % n with hs'
    have hs'lt : s' < n := Nat.mod_lt _ (by omega); have Hs := hstep s hs
    rw [hcycsucc s, ← hs', hex, hce s 0 hs (by omega), hce s P hs (by omega),
      hce s' 0 hs'lt (by omega), hce s' P hs'lt (by omega)]; omega
  · intro s hs
    set s' := (s + 1) % n with hs'
    have hs'lt : s' < n := Nat.mod_lt _ (by omega); have Hs := hstep s hs
    rw [hcycsucc s, ← hs', hex, hce s R hs (by omega), hce s Q hs (by omega),
      hce s' R hs'lt (by omega), hce s' Q hs'lt (by omega)]; omega
  · rw [hex, hce 0 R (by omega) (by omega), hce 0 Q (by omega) (by omega),
      hce P R (by omega) (by omega), hce P Q (by omega) (by omega)]; omega

/-- `twoChordEdgeIdx` maps `Fin (n + 2)` bijectively onto the edge set of `twoChordCycle n P R Q`.
-/
private theorem twoChordEdgeIdx_bijective {n P R Q : ℕ} [NeZero n]
    (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n) :
    (∀ i : Fin (n + 2), twoChordEdgeIdx n P R Q i ∈ (twoChordCycle n P R Q).edgeSet) ∧
      Function.Injective (twoChordEdgeIdx n P R Q) ∧
      (∀ e ∈ (twoChordCycle n P R Q).edgeSet,
        ∃ i : Fin (n + 2), twoChordEdgeIdx n P R Q i = e) := by
  obtain ⟨hneRR, hneRA, hneRB, hneAB, -, -, -, -⟩ :=
    twoChordEdgeIdx_distinct_and_meet h0R hRP hPQ hQn
  have hcases : ∀ i : Fin (n + 2), i.val < n ∨ i.val = n ∨ i.val = n + 1 := fun i => by
    have := i.isLt; omega
  have hψr : ∀ i : Fin (n + 2), i.val < n →
      twoChordEdgeIdx n P R Q i = s(twoChordVertex n i.val, twoChordVertex n (i.val + 1)) :=
    fun i hi => by simp only [twoChordEdgeIdx, ite_eq_left hi]
  have hψa : ∀ i : Fin (n + 2), i.val = n →
      twoChordEdgeIdx n P R Q i = s(twoChordVertex n 0, twoChordVertex n P) :=
    fun i hi => by simp only [twoChordEdgeIdx, hi, lt_self_iff_false, ↓reduceIte]
  have hψb : ∀ i : Fin (n + 2), i.val = n + 1 →
      twoChordEdgeIdx n P R Q i = s(twoChordVertex n R, twoChordVertex n Q) :=
    fun i hi => by
      simp only [twoChordEdgeIdx, hi, show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega,
        ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases hcases i with h | h | h
    · rw [hψr i h, SimpleGraph.mem_edgeSet]; exact twoChordCycle_adj_succ (by omega) i.val
    · rw [hψa i h, SimpleGraph.mem_edgeSet]; exact twoChordCycle_adj_first_chord h0R hRP hPQ hQn
    · rw [hψb i h, SimpleGraph.mem_edgeSet]; exact twoChordCycle_adj_second_chord hRP hPQ hQn
  · intro i j hij
    apply Fin.val_injective
    rcases hcases i with hi | hi | hi <;> rcases hcases j with hj | hj | hj
    · by_contra hc; rw [hψr i hi, hψr j hj] at hij; exact hneRR i.val j.val hi hj hc hij
    · rw [hψr i hi, hψa j hj] at hij; exact False.elim (hneRA i.val hi hij)
    · rw [hψr i hi, hψb j hj] at hij; exact False.elim (hneRB i.val hi hij)
    · rw [hψa i hi, hψr j hj] at hij; exact False.elim (hneRA j.val hj hij.symm)
    · omega
    · rw [hψa i hi, hψb j hj] at hij; exact False.elim (hneAB hij)
    · rw [hψb i hi, hψr j hj] at hij; exact False.elim (hneRB j.val hj hij.symm)
    · rw [hψb i hi, hψa j hj] at hij; exact False.elim (hneAB hij.symm)
    · omega
  · intro e
    induction e using Sym2.ind with
    | _ p q =>
      intro he
      rcases Hg_edge_cases hQn ((SimpleGraph.mem_edgeSet _).mp he) with ⟨k, hk, hEq⟩ | hEq | hEq
      · exact ⟨⟨k, by omega⟩, (hψr ⟨k, by omega⟩ hk).trans hEq.symm⟩
      · exact ⟨⟨n, by omega⟩, (hψa ⟨n, by omega⟩ rfl).trans hEq.symm⟩
      · exact ⟨⟨n + 1, by omega⟩, (hψb ⟨n + 1, by omega⟩ rfl).trans hEq.symm⟩

/-- Vertex indexing of `C ∪ {a, b}` by `Fin (n + 2)`: `i < n` maps to `D i`, `n` maps to `a`,
and `n + 1` maps to `b`. -/
private def twoChordVertIdx {V : Type*} (n : ℕ) (D : ℕ → V) (a b : V) (i : Fin (n + 2)) : V :=
  if i.val < n then D i.val else if i.val = n then a else b

/-- `twoChordVertIdx` maps `Fin (n + 2)` bijectively onto `{w | w ∈ C} ∪ {a, b}`. -/
private theorem twoChordVertIdx_bijective {V : Type*} {G : SimpleGraph V}
    {C : List V} {n : ℕ} {D : ℕ → V} {a b : V}
    (hC : IsHoleList G C) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[t % C.length]? = some (D t))
    (haC : a ∉ C) (hbC : b ∉ C) (hne : a ≠ b) :
    (∀ i : Fin (n + 2), twoChordVertIdx n D a b i ∈ ({w : V | w ∈ C} ∪ {a, b} : Set V)) ∧
    Function.Injective (twoChordVertIdx n D a b) ∧
    (∀ x ∈ ({w : V | w ∈ C} ∪ {a, b} : Set V), ∃ i : Fin (n + 2), twoChordVertIdx n D a b i = x) :=
  by
  have hDC : ∀ (t : ℕ) (h : t < C.length), D t = C[t]'h := fun t h => by
    have h1 := hD t
    rw [Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h] at h1
    exact (Option.some.inj h1).symm
  have hcases : ∀ i : Fin (n + 2), i.val < n ∨ i.val = n ∨ i.val = n + 1 := fun i => by
    have := i.isLt; omega
  have hφr : ∀ i : Fin (n + 2), i.val < n → twoChordVertIdx n D a b i = D i.val := fun i hi => by
    simp only [twoChordVertIdx, ite_eq_left hi]
  have hφa : ∀ i : Fin (n + 2), i.val = n → twoChordVertIdx n D a b i = a := fun i hi => by
    simp only [twoChordVertIdx, hi, lt_self_iff_false, ↓reduceIte]
  have hφb : ∀ i : Fin (n + 2), i.val = n + 1 → twoChordVertIdx n D a b i = b := fun i hi => by
    simp only [twoChordVertIdx, hi, show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega,
      ↓reduceIte]
  have hrimC : ∀ i : Fin (n + 2), i.val < n → twoChordVertIdx n D a b i ∈ C := fun i h => by
    rw [hφr i h, hDC i.val (by omega)]; exact List.getElem_mem _
  refine ⟨fun i => ?_, fun i j hij => ?_, fun x hx => ?_⟩
  · rcases hcases i with h | h | h
    · exact Or.inl (hrimC i h)
    · exact Or.inr (Or.inl (hφa i h))
    · exact Or.inr (Or.inr (hφb i h))
  · apply Fin.val_injective
    rcases hcases i with hi | hi | hi <;> rcases hcases j with hj | hj | hj
    · have h1 : C[i.val]'(by omega) = C[j.val]'(by omega) := by
        rw [← hDC i.val (by omega), ← hDC j.val (by omega), ← hφr i hi, ← hφr j hj]; exact hij
      exact (List.Nodup.getElem_inj_iff hC.2.1).mp h1
    · exfalso; apply haC; have h := hrimC i hi; rw [hij, hφa j hj] at h; exact h
    · exfalso; apply hbC; have h := hrimC i hi; rw [hij, hφb j hj] at h; exact h
    · exfalso; apply haC; have h := hrimC j hj; rw [← hij, hφa i hi] at h; exact h
    · omega
    · exfalso; exact hne ((hφa i hi).symm.trans (hij.trans (hφb j hj)))
    · exfalso; apply hbC; have h := hrimC j hj; rw [← hij, hφb i hi] at h; exact h
    · exfalso; exact hne ((hφa j hj).symm.trans (hij.symm.trans (hφb i hi)))
    · omega
  · rcases hx with hx | hx | hx
    · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
      have hkn : k < n := by omega
      exact ⟨⟨k, by omega⟩, (hφr ⟨k, by omega⟩ hkn).trans ((hDC k hk).trans hkx)⟩
    · exact ⟨⟨n, by omega⟩, (hφa ⟨n, by omega⟩ rfl).trans hx.symm⟩
    · exact ⟨⟨n + 1, by omega⟩,
        (hφb ⟨n + 1, by omega⟩ rfl).trans (Set.mem_singleton_iff.mp hx).symm⟩

/-- Adjacency of two indexed vertices in `G` matches edge-sharing of their assigned edges in
`twoChordCycle n P R Q`. -/
private theorem twoChordVertIdx_adj_iff {V : Type*} {G : SimpleGraph V}
    {C : List V} {n P R Q : ℕ} {D : ℕ → V} {a b : V} [NeZero n]
    (hC : IsHoleList G C) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[t % C.length]? = some (D t))
    (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)
    (hab : ¬ G.Adj a b)
    (ha : ∀ t, t < n → (G.Adj a (D t) ↔ (t = 0 ∨ t = n - 1 ∨ t = P - 1 ∨ t = P)))
    (hb : ∀ t, t < n → (G.Adj b (D t) ↔ (t = R - 1 ∨ t = R ∨ t = Q - 1 ∨ t = Q)))
    (i j : Fin (n + 2)) :
    (twoChordEdgeIdx n P R Q i ≠ twoChordEdgeIdx n P R Q j ∧
      ∃ v : Fin n, v ∈ twoChordEdgeIdx n P R Q i ∧ v ∈ twoChordEdgeIdx n P R Q j) ↔
    G.Adj (twoChordVertIdx n D a b i) (twoChordVertIdx n D a b j) := by
  have hDC : ∀ (t : ℕ) (h : t < C.length), D t = C[t]'h := fun t h => by
    have h1 := hD t
    rw [Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h] at h1
    exact (Option.some.inj h1).symm
  have hcases : ∀ k : Fin (n + 2), k.val < n ∨ k.val = n ∨ k.val = n + 1 := fun k => by
    have := k.isLt; omega
  set φ := twoChordVertIdx n D a b
  set ψ := twoChordEdgeIdx n P R Q
  have hφr : ∀ k : Fin (n + 2), k.val < n → φ k = D k.val := fun k hk => by
    simp only [φ, twoChordVertIdx, ite_eq_left hk]
  have hφa : ∀ k : Fin (n + 2), k.val = n → φ k = a := fun k hk => by
    simp only [φ, twoChordVertIdx, hk, lt_self_iff_false, ↓reduceIte]
  have hφb : ∀ k : Fin (n + 2), k.val = n + 1 → φ k = b := fun k hk => by
    simp only [φ, twoChordVertIdx, hk, show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega,
      ↓reduceIte]
  have hψr : ∀ k : Fin (n + 2), k.val < n →
      ψ k = s(twoChordVertex n k.val, twoChordVertex n (k.val + 1)) :=
    fun k hk => by simp only [ψ, twoChordEdgeIdx, ite_eq_left hk]
  have hψa : ∀ k : Fin (n + 2), k.val = n → ψ k = s(twoChordVertex n 0, twoChordVertex n P) :=
    fun k hk => by simp only [ψ, twoChordEdgeIdx, hk, lt_self_iff_false, ↓reduceIte]
  have hψb : ∀ k : Fin (n + 2), k.val = n + 1 → ψ k = s(twoChordVertex n R, twoChordVertex n Q) :=
    fun k hk => by
      simp only [ψ, twoChordEdgeIdx, hk, show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega,
        ↓reduceIte]
  obtain ⟨-, hneRA, hneRB, -, hLR, hmeetRA, hmeetRB, hmeetAB⟩ :=
    twoChordEdgeIdx_distinct_and_meet h0R hRP hPQ hQn
  have hsymm : ∀ u v : Fin (n + 2),
      ((ψ u ≠ ψ v ∧ ∃ w : Fin n, w ∈ ψ u ∧ w ∈ ψ v) ↔ G.Adj (φ u) (φ v)) →
      ((ψ v ≠ ψ u ∧ ∃ w : Fin n, w ∈ ψ v ∧ w ∈ ψ u) ↔ G.Adj (φ v) (φ u)) := by
    intro u v h
    rw [SimpleGraph.adj_comm, ← h]
    exact ⟨fun ⟨h1, w, h2, h3⟩ => ⟨h1.symm, w, h3, h2⟩, fun ⟨h1, w, h2, h3⟩ => ⟨h1.symm, w, h3, h2⟩⟩
  have kAA : ∀ u v : Fin (n + 2), u.val = v.val →
      ((ψ u ≠ ψ v ∧ ∃ w : Fin n, w ∈ ψ u ∧ w ∈ ψ v) ↔ G.Adj (φ u) (φ v)) := by
    intro u v huv; obtain rfl := Fin.val_injective huv
    exact ⟨fun ⟨h1, _⟩ => absurd rfl h1, fun h => absurd rfl h.ne⟩
  have kRA : ∀ u v : Fin (n + 2), u.val < n → v.val = n →
      ((ψ u ≠ ψ v ∧ ∃ w : Fin n, w ∈ ψ u ∧ w ∈ ψ v) ↔ G.Adj (φ u) (φ v)) := by
    intro u v hu hv
    rw [hψr u hu, hψa v hv, hφr u hu, hφa v hv, G.adj_comm (D u.val) a, ha u.val hu]
    exact ⟨fun ⟨_, hm⟩ => (hmeetRA u.val hu).mp hm,
      fun h => ⟨hneRA u.val hu, (hmeetRA u.val hu).mpr h⟩⟩
  have kRB : ∀ u v : Fin (n + 2), u.val < n → v.val = n + 1 →
      ((ψ u ≠ ψ v ∧ ∃ w : Fin n, w ∈ ψ u ∧ w ∈ ψ v) ↔ G.Adj (φ u) (φ v)) := by
    intro u v hu hv
    rw [hψr u hu, hψb v hv, hφr u hu, hφb v hv, G.adj_comm (D u.val) b, hb u.val hu]
    exact ⟨fun ⟨_, hm⟩ => (hmeetRB u.val hu).mp hm,
      fun h => ⟨hneRB u.val hu, (hmeetRB u.val hu).mpr h⟩⟩
  rcases hcases i with hi | hi | hi <;> rcases hcases j with hj | hj | hj
  · have hadj : G.Adj (φ i) (φ j) ↔
        (j.val = (i.val + 1) % C.length ∨ i.val = (j.val + 1) % C.length) := by
      rw [hφr i hi, hφr j hj, hDC i.val (by omega), hDC j.val (by omega)]
      exact hC.2.2 i.val j.val (by omega) (by omega)
    rw [hnn] at hadj
    rw [hψr i hi, hψr j hj, hadj]; exact hLR i.val j.val hi hj
  · exact kRA i j hi hj
  · exact kRB i j hi hj
  · exact hsymm j i (kRA j i hj hi)
  · exact kAA i j (by omega)
  · rw [hψa i hi, hψb j hj, hφa i hi, hφb j hj]
    exact ⟨fun ⟨_, hm⟩ => absurd hm hmeetAB, fun h => absurd h hab⟩
  · exact hsymm j i (kRB j i hj hi)
  · refine hsymm j i ?_
    rw [hψa j hj, hψb i hi, hφa j hj, hφb i hi]
    exact ⟨fun ⟨_, hm⟩ => absurd hm hmeetAB, fun h => absurd h hab⟩
  · exact kAA i j (by omega)

/-- The rim plus the two extra vertices induce the line graph of `twoChordCycle n P R Q`, sending
`D t` to the cycle edge `w_t w_{t+1}`, `a` to the chord `w₀ w_P`, and `b` to `w_R w_Q`. -/
private theorem exists_iso_lineGraph {V : Type*} {G : SimpleGraph V}
    {C : List V} {n P R Q : ℕ} {D : ℕ → V} {a b : V}
    (hC : IsHoleList G C) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[t % C.length]? = some (D t))
    (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)
    (haC : a ∉ C) (hbC : b ∉ C) (hne : a ≠ b) (hab : ¬ G.Adj a b)
    (ha : ∀ t, t < n → (G.Adj a (D t) ↔ (t = 0 ∨ t = n - 1 ∨ t = P - 1 ∨ t = P)))
    (hb : ∀ t, t < n → (G.Adj b (D t) ↔ (t = R - 1 ∨ t = R ∨ t = Q - 1 ∨ t = Q))) :
    Nonempty (G.induce ({w : V | w ∈ C} ∪ {a, b}) ≃g (twoChordCycle n P R Q).lineGraph) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hφmem, hφinj, hφsurj⟩ := twoChordVertIdx_bijective hC hnn hD haC hbC hne
  obtain ⟨hψE, hψinj, hψsurj⟩ := twoChordEdgeIdx_bijective h0R hRP hPQ hQn
  let Φ : Fin (n + 2) → ({w : V | w ∈ C} ∪ {a, b} : Set V) :=
    fun i => ⟨twoChordVertIdx n D a b i, hφmem i⟩
  let Ψ : Fin (n + 2) → (twoChordCycle n P R Q).edgeSet :=
    fun i => ⟨twoChordEdgeIdx n P R Q i, hψE i⟩
  have hΦbij : Function.Bijective Φ :=
    ⟨fun i j hij => hφinj (congrArg Subtype.val hij),
     fun ⟨x, hx⟩ => let ⟨i, hi⟩ := hφsurj x hx; ⟨i, Subtype.ext hi⟩⟩
  have hΨbij : Function.Bijective Ψ :=
    ⟨fun i j hij => hψinj (congrArg Subtype.val hij),
     fun ⟨e, he⟩ => let ⟨i, hi⟩ := hψsurj e he; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨⟨(Equiv.ofBijective Φ hΦbij).symm.trans (Equiv.ofBijective Ψ hΨbij), ?_⟩⟩
  intro x y
  obtain ⟨i, rfl⟩ := hΦbij.2 x
  obtain ⟨j, rfl⟩ := hΦbij.2 y
  have hi : (Equiv.ofBijective Φ hΦbij).symm (Φ i) = i :=
    (Equiv.ofBijective Φ hΦbij).symm_apply_apply i
  have hj : (Equiv.ofBijective Φ hΦbij).symm (Φ j) = j :=
    (Equiv.ofBijective Φ hΦbij).symm_apply_apply j
  dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply, SimpleGraph.induce_adj]
  rw [hi, hj, SimpleGraph.lineGraph_adj_iff_exists]
  have hne' : (Ψ i ≠ Ψ j) ↔ (twoChordEdgeIdx n P R Q i ≠ twoChordEdgeIdx n P R Q j) :=
    ⟨fun h hc => h (Subtype.ext hc), fun h hc => h (congrArg Subtype.val hc)⟩
  rw [hne']
  exact twoChordVertIdx_adj_iff hC hnn hD h0R hRP hPQ hQn hab ha hb i j

/-! ## The main export -/

/-- Let `G` be in `F₃`, let `C` be a hole of even length `n` listed by `D`, and let `0 < R < P < Q <
n` with `P` odd and `R + (n - Q)` odd. Then there are no nonadjacent vertices `a, b` off `C` whose
neighbours on `C` are exactly the consecutive pairs described by these positions. -/
theorem not_inF3_of_two_chord_config {V : Type*}
    {G : SimpleGraph V} (hG : InF3 G)
    {C : List V} {n P R Q : ℕ} {D : ℕ → V} {a b : V}
    (hC : IsHoleList G C) (hnn : C.length = n) (hneven : Even n)
    (hD : ∀ t : ℕ, C[t % C.length]? = some (D t))
    (h0R : 0 < R) (hRP : R < P) (hPQ : P < Q) (hQn : Q < n)
    (hPodd : ¬ Even P) (hRQodd : ¬ Even (R + (n - Q)))
    (haC : a ∉ C) (hbC : b ∉ C) (hne : a ≠ b) (hab : ¬ G.Adj a b)
    (ha : ∀ t, t < n → (G.Adj a (D t) ↔ (t = 0 ∨ t = n - 1 ∨ t = P - 1 ∨ t = P)))
    (hb : ∀ t, t < n → (G.Adj b (D t) ↔ (t = R - 1 ∨ t = R ∨ t = Q - 1 ∨ t = Q))) :
    False := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine (hG.2 n (twoChordCycle n P R Q)
    (Hg_isBipartiteSubdivision h0R hRP hPQ hQn hneven hPodd hRQodd)).1
      ⟨({w : V | w ∈ C} ∪ {a, b}), ?_⟩
  exact exists_iso_lineGraph hC hnn hD h0R hRP hPQ hQn haC hbC hne hab ha hb

end PaperLib.PerfectGraph
