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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.EvenLength
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.EvenLine
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.Lines
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.OddLine
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Parity of complete edges between two complete sets

Let `G` be in `F₇`, and let `X` and `Y` be disjoint anticonnected sets complete to each
other. Let `P` be a path off `X ∪ Y` with at least five vertices whose only `X`-complete vertices
are its ends. This file proves that `P` is even, and gives the parity of maximal subpaths with no
`Y`-complete internal vertex and of the number of `Y`-complete edges. The second statement follows
by a case split on the ends of each such subpath.

## Main results

* `even_pathLength_and_completeEdge_parity`: the three conclusions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ## Small list facts about stretches of a path -/

/-- Every stretch of `p` is a contiguous block of `p`. -/
private theorem slice_infix (p : List V) (i m : ℕ) : (p.drop i).take m <:+: p := by
  refine ⟨p.take i, (p.drop i).drop m, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- A contiguous block of `p` is a stretch of `p`. -/
private theorem infix_eq_slice {p q : List V} (h : q <:+: p) :
    ∃ i : ℕ, i + q.length ≤ p.length ∧ q = (p.drop i).take q.length := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨s.length, ?_, ?_⟩
  · have : p.length = s.length + q.length + t.length := by
      rw [← hst, List.length_append, List.length_append]
    omega
  · have hp : p = s ++ (q ++ t) := by rw [← hst, List.append_assoc]
    rw [hp, List.drop_left, List.take_left]

/-- Transport an index equality through `List.getElem`. -/
private theorem getElem_congr_idx' {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h
  rfl

/-! ## At least two `Y`-complete vertices -/

/-- If `p` has at least two `Y`-complete vertices, they cannot all equal a single vertex `z`. -/
private theorem not_unique_YComplete [Finite V] {G : SimpleGraph V} {Y : Set V} {p : List V} {z : V}
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard)
    (hall : ∀ w ∈ p, VertexComplete G w Y → w = z) : False := by
  have := Fintype.ofFinite V
  have hsub : {w : V | w ∈ p ∧ VertexComplete G w Y} ⊆ ({z} : Set V) :=
    fun w hw => hall w hw.1 hw.2
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_singleton] at hle
  omega

/-! ## The second conclusion -/

/-- If a maximal subpath `q` of `p` with no `Y`-complete internal vertex has a non-`Y`-complete
end, that end must be the corresponding end of `p`. -/
private theorem maximal_slice_ends {G : SimpleGraph V} {Y : Set V} {p q : List V} {i j : ℕ}
    (hp : IsPathList G p) (hij : i < j) (hj : j < p.length)
    (hqs' : q = (p.drop i).take (j - i + 1)) (hql : q.length = j - i + 1)
    (hIint : ∀ (k : ℕ) (hk : k < p.length), i < k → k < j → ¬ VertexComplete G (p[k]'hk) Y)
    (hqmax : ∀ r : List V, r <:+: p →
      (∀ w ∈ interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q) :
    (¬ VertexComplete G (p[i]'(by omega)) Y → i = 0) ∧
      (¬ VertexComplete G (p[j]'hj) Y → j = p.length - 1) := by
  constructor
  · intro hnc
    by_contra hi0
    have hii : i - 1 + 1 = i := by omega
    have hi1 : i - 1 < p.length := by omega
    have hd : p.drop (i - 1) = (p[i - 1]'hi1) :: p.drop i := by
      rw [List.drop_eq_getElem_cons hi1, hii]
    have hrq : (p.drop (i - 1)).take (j - (i - 1) + 1) = (p[i - 1]'hi1) :: q := by
      rw [hd, show j - (i - 1) + 1 = (j - i + 1) + 1 by omega, List.take_succ_cons, hqs']
    have hrint : ∀ w ∈ interior ((p.drop (i - 1)).take (j - (i - 1) + 1)),
        ¬ VertexComplete G w Y := by
      intro w hw
      obtain ⟨k, hk, h1, h2', rfl⟩ :=
        (mem_interior_slice_iff hp (by omega : i - 1 < j) hj).mp hw
      rcases Nat.lt_or_ge i k with hlt | hge
      · exact hIint k hk hlt h2'
      · have hki : k = i := by omega
        subst hki; exact hnc
    have heq := hqmax _ (slice_infix p _ _) hrint ⟨[p[i - 1]'hi1], [], by rw [hrq]; simp⟩
    have hlen1 : ((p.drop (i - 1)).take (j - (i - 1) + 1)).length = j - (i - 1) + 1 :=
      length_slice p (by omega) hj
    rw [heq, hql] at hlen1
    omega
  · intro hnc
    by_contra hjn
    have hj1 : j + 1 < p.length := by omega
    have hrint : ∀ w ∈ interior ((p.drop i).take (j + 1 - i + 1)),
        ¬ VertexComplete G w Y := by
      intro w hw
      obtain ⟨k, hk, h1, h2', rfl⟩ :=
        (mem_interior_slice_iff hp (by omega : i < j + 1) hj1).mp hw
      rcases Nat.lt_or_ge k j with hlt | hge
      · exact hIint k hk h1 hlt
      · have hkj : k = j := by omega
        subst hkj; exact hnc
    have hqr : q <:+: (p.drop i).take (j + 1 - i + 1) := by
      refine ⟨[], ((p.drop i).drop (j - i + 1)).take 1, ?_⟩
      rw [List.nil_append, hqs', show j + 1 - i + 1 = (j - i + 1) + 1 by omega]
      exact (List.take_add (l := p.drop i) (i := j - i + 1) (j := 1)).symm
    have heq := hqmax _ (slice_infix p _ _) hrint hqr
    have hlen1 : ((p.drop i).take (j + 1 - i + 1)).length = j + 1 - i + 1 :=
      length_slice p (by omega) hj1
    rw [heq, hql] at hlen1
    omega

/-- Parity of a maximal `Y`-incomplete-interior subpath whose right end is not `Y`-complete. -/
private theorem line_parity_right_incomplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij2 : 2 ≤ j - i)
    (hIint : ∀ (k : ℕ) (hk : k < p.length), i < k → k < j → ¬ VertexComplete G (p[k]'hk) Y)
    (hca : VertexComplete G (p[i]'hi) Y) (hcb : ¬ VertexComplete G (p[j]'hj) Y)
    (hjE : j = p.length - 1) :
    (j - i) % 2 =
      {w : V | (w = p[i]'hi ∨ w = p[j]'hj) ∧ (w = p₁ ∨ w = pₙ) ∧
        ¬ VertexComplete G w Y}.ncard % 2 := by
  have := Fintype.ofFinite V
  classical
  have h0lt : 0 < p.length := by omega
  have hLlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpL : p[p.length - 1]'hLlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hbn : p[j]'hj = pₙ := (getElem_congr_idx' p hj hLlt hjE).trans hpL
  have hipos : 0 < i := by
    by_contra hi0
    refine not_unique_YComplete h2 (z := p₁) ?_
    intro w hw hwY
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hp0
    · rcases Nat.lt_or_ge k j with hlt | hge
      · exact absurd hwY (hIint k hk (by omega) hlt)
      · have hkj : k = j := by omega
        subst hkj; exact absurd hwY hcb
  have hodd := line_odd_of_last_end_not_YComplete G hG5 X Y hXY
    hXa hYa hcompl p p₁ pₙ hp hn hhead hlast hXuniq i hipos (by omega)
    (fun k hk h1 h2' => hIint k hk h1 (by omega)) hca
    (by rw [← hpL, getElem_congr_idx' p hLlt hj hjE.symm]; exact hcb)
    (by
      by_contra hcon; push Not at hcon
      refine not_unique_YComplete h2 (z := p[i]'hi) ?_
      intro w hw hwY
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      rcases Nat.lt_or_ge k i with hlt | hge
      · exact absurd hwY (hcon k hk hlt)
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt2
        · exact getElem_congr_idx' p hk hi heq.symm
        · rcases Nat.lt_or_ge k j with hlt3 | hge3
          · exact absurd hwY (hIint k hk hlt2 hlt3)
          · have hkj : k = j := by omega
            subst hkj; exact absurd hwY hcb)
  have hset : {w : V | (w = p[i]'hi ∨ w = p[j]'hj) ∧ (w = p₁ ∨ w = pₙ) ∧
      ¬ VertexComplete G w Y} = ({p[j]'hj} : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, Or.inr hbn, hcb⟩⟩
    rintro ⟨rfl | rfl, -, hnc⟩
    · exact absurd hca hnc
    · rfl
  rw [hset, Set.ncard_singleton, show j - i = p.length - 1 - i by omega]
  exact Nat.odd_iff.mp hodd

/-- Parity of a maximal `Y`-incomplete-interior subpath whose left end is not `Y`-complete. -/
private theorem line_parity_left_incomplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij2 : 2 ≤ j - i)
    (hIint : ∀ (k : ℕ) (hk : k < p.length), i < k → k < j → ¬ VertexComplete G (p[k]'hk) Y)
    (hca : ¬ VertexComplete G (p[i]'hi) Y) (hcb : VertexComplete G (p[j]'hj) Y)
    (hiE : i = 0) :
    (j - i) % 2 =
      {w : V | (w = p[i]'hi ∨ w = p[j]'hj) ∧ (w = p₁ ∨ w = pₙ) ∧
        ¬ VertexComplete G w Y}.ncard % 2 := by
  have := Fintype.ofFinite V
  classical
  have h0lt : 0 < p.length := by omega
  have hLlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpL : p[p.length - 1]'hLlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have han : p[i]'hi = p₁ := (getElem_congr_idx' p hi h0lt hiE).trans hp0
  have hjlt : j + 1 < p.length := by
    by_contra hjn
    have hjE : j = p.length - 1 := by omega
    refine not_unique_YComplete h2 (z := pₙ) ?_
    intro w hw hwY
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rcases Nat.lt_or_ge k j with hlt | hge
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact absurd hwY (hiE ▸ hca)
      · exact absurd hwY (hIint k hk (by omega) hlt)
    · exact (getElem_congr_idx' p hk hLlt (by omega)).trans hpL
  have hodd := line_odd_of_first_end_not_YComplete G hG5 X Y hXY
    hXa hYa hcompl p p₁ pₙ hp hpXY hn hhead hlast hXuniq j (by omega) hjlt
    (fun k hk h1 h2' => hIint k hk (by omega) h2') hcb
    (by rw [← hp0, getElem_congr_idx' p h0lt hi hiE.symm]; exact hca)
    (by
      by_contra hcon; push Not at hcon
      refine not_unique_YComplete h2 (z := p[j]'hj) ?_
      intro w hw hwY
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      rcases Nat.lt_or_ge j k with hlt | hge
      · exact absurd hwY (hcon k hk hlt)
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt2
        · exact getElem_congr_idx' p hk hj heq
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact absurd hwY (hiE ▸ hca)
          · exact absurd hwY (hIint k hk (by omega) hlt2))
  have hset : {w : V | (w = p[i]'hi ∨ w = p[j]'hj) ∧ (w = p₁ ∨ w = pₙ) ∧
      ¬ VertexComplete G w Y} = ({p[i]'hi} : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, Or.inl han, hca⟩⟩
    rintro ⟨rfl | rfl, -, hnc⟩
    · rfl
    · exact absurd hcb hnc
  rw [hset, Set.ncard_singleton, hiE]
  simpa using Nat.odd_iff.mp hodd

/-- A maximal subpath `q` of `p` of length at least two with no `Y`-complete internal vertex has
length of the same parity as the number of its ends in `{p₁, pₙ}` that are not `Y`-complete. -/
private theorem line_parity [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard)
    (q : List V) (a b : V) (hqp : q <:+: p) (hq : IsPathFrom G q a b)
    (hqint : ∀ w ∈ interior q, ¬ VertexComplete G w Y)
    (hqmax : ∀ r : List V, r <:+: p →
      (∀ w ∈ interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q)
    (hq2 : 2 ≤ pathLength q) :
    pathLength q % 2 =
      {w : V | (w = a ∨ w = b) ∧ (w = p₁ ∨ w = pₙ) ∧
        ¬ VertexComplete G w Y}.ncard % 2 := by
  have := Fintype.ofFinite V
  classical
  have h0lt : 0 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hqlen : 2 ≤ pathLength q := hq2
  rw [pathLength.eq_1] at hqlen
  obtain ⟨i, hile, hqs⟩ := infix_eq_slice hqp
  have hi : i < p.length := by omega
  set j : ℕ := i + q.length - 1 with hjdef
  have hij : i < j := by omega
  have hj : j < p.length := by omega
  have hql : q.length = j - i + 1 := by omega
  have hpl : pathLength q = j - i := by rw [pathLength.eq_1]; omega
  have hqs' : q = (p.drop i).take (j - i + 1) := by rw [hqs, hql]
  have hslice : IsPathFrom G q (p[i]'hi) (p[j]'hj) := hqs' ▸ isPathFrom_slice hp hij hj
  have hA : a = p[i]'hi := Option.some_injective _ (hq.2.1.symm.trans hslice.2.1)
  have hB : b = p[j]'hj := Option.some_injective _ (hq.2.2.symm.trans hslice.2.2)
  have hIint : ∀ (k : ℕ) (hk : k < p.length), i < k → k < j →
      ¬ VertexComplete G (p[k]'hk) Y := fun k hk h1 h2' hc =>
    hqint (p[k]'hk)
      (by rw [hqs']; exact (mem_interior_slice_iff hp hij hj).mpr ⟨k, hk, h1, h2', rfl⟩) hc
  obtain ⟨end_left, end_right⟩ := maximal_slice_ends hp hij hj hqs' hql hIint hqmax
  by_cases hca : VertexComplete G (p[i]'hi) Y <;> by_cases hcb : VertexComplete G (p[j]'hj) Y
  · have hev := line_even_of_both_ends_YComplete G hG5 X Y hXY hXa hYa
      hcompl p p₁ pₙ hp hpXY hn hhead hlast hXuniq i j (by omega) hj hIint hca hcb
    have hset : {w : V | (w = a ∨ w = b) ∧ (w = p₁ ∨ w = pₙ) ∧
        ¬ VertexComplete G w Y} = (∅ : Set V) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) -
      · rw [hA]; exact fun hcon => hcon hca
      · rw [hB]; exact fun hcon => hcon hcb
    rw [hset, Set.ncard_empty, hpl, Nat.even_iff.mp hev]
  · rw [hpl, hA, hB]
    exact line_parity_right_incomplete G hG5 X Y hXY hXa hYa hcompl p p₁ pₙ hp hn
      hhead hlast hXuniq h2 hi hj (by omega) hIint hca hcb (end_right hcb)
  · rw [hpl, hA, hB]
    exact line_parity_left_incomplete G hG5 X Y hXY hXa hYa hcompl p p₁ pₙ hp hpXY hn
      hhead hlast hXuniq h2 hi hj (by omega) hIint hca hcb (end_left hca)
  · exfalso
    have hiE : i = 0 := end_left hca
    have hjE : j = p.length - 1 := end_right hcb
    refine not_unique_YComplete h2 (z := p₁) ?_
    intro w hw hwY
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hp0
    · rcases Nat.lt_or_ge k j with hlt | hge
      · exact absurd hwY (hIint k hk (by omega) hlt)
      · have hkj : k = j := by omega
        subst hkj; exact absurd hwY hcb

/-! ## The full statement -/

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5`, whose only `X`-complete vertices are
`p₁` and `pₙ`. Then `P` has even length. Suppose also that at least two vertices of `P` are
`Y`-complete. Then every maximal subpath of `P` of length at least two with no `Y`-complete internal
vertex has length of the same parity as the number of its ends that lie in `{p₁, pₙ}` and are not
`Y`-complete. Also the number of `Y`-complete edges of `P` has the same parity as the number of
`Y`-complete vertices in `{p₁, pₙ}`. -/
theorem even_pathLength_and_completeEdge_parity [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ))) :
    Even (pathLength p) ∧
    (2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard →
      ((∀ (q : List V) (a b : V), q <:+: p → IsPathFrom G q a b →
          (∀ w ∈ interior q, ¬ VertexComplete G w Y) →
          (∀ r : List V, r <:+: p →
            (∀ w ∈ interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q) →
          2 ≤ pathLength q →
          pathLength q % 2 =
            {w : V | (w = a ∨ w = b) ∧ (w = p₁ ∨ w = pₙ) ∧
              ¬ VertexComplete G w Y}.ncard % 2) ∧
        {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard % 2 =
          {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y}.ncard % 2)) := by
  classical
  have := Fintype.ofFinite V
  have hG5 : InF5 G := hG.1.1
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hwX => hpXY w hw (Set.mem_union_left _ hwX)
  have hev : Even (pathLength p) :=
    even_pathLength_of_ends_only_XComplete G hG5 X hXa p p₁ pₙ hp hpX hn
      hhead hlast hXuniq
  refine ⟨hev, fun h2 => ⟨?_, ?_⟩⟩
  · exact fun q a b hqp hq hqint hqmax hq2 =>
      line_parity G hG5 X Y hXY hXa hYa hcompl p p₁ pₙ hp hpXY hn hhead hlast
        hXuniq h2 q a b hqp hq hqint hqmax hq2
  · exact completeEdge_count_parity G hG5 X Y hXY hXa hYa hcompl p p₁ pₙ hp hpXY hn
      hhead hlast hXuniq hev h2

end PaperLib.PerfectGraph
