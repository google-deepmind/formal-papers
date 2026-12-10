/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A double attachment gives a triangle with legs

Let `F` be a minimum connected set meeting three sets `N 0, N 1, N 2`, with distinct `v i ∈ F ∩ N
i`, such that every connected subset of `F` containing all `v i` is `F`. Suppose `F` is the union of
a path `Q` from `v 0` to `v 1` and a path `R` from `v 2` to a vertex of `Q`, where the vertex of `R`
before `Q` has exactly two neighbours on `Q`, and they are consecutive. This file shows that `F`
then has the shape of a triangle with three legs.

## Main results

* `exists_triangleLegs_of_double_attachment`: the triangle with legs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem getElem_congr_idx {V : Type*} {l : List V} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

private theorem mem_take_iff {V : Type*} {l : List V} {k : ℕ} {x : V} :
    x ∈ l.take k ↔ ∃ (m : ℕ) (h : m < l.length), m < k ∧ l[m]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_take] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨m, hm, hmk, rfl⟩
    exact ⟨m, by rw [List.length_take]; omega, by simp⟩

private theorem mem_drop_iff {V : Type*} {l : List V} {k : ℕ} {x : V} :
    x ∈ l.drop k ↔ ∃ (m : ℕ) (h : m < l.length), k ≤ m ∧ l[m]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    exact ⟨k + i, by omega, by omega, by simp⟩
  · rintro ⟨m, hm, hkm, rfl⟩
    refine ⟨m - k, by rw [List.length_drop]; omega, ?_⟩
    simp only [List.getElem_drop]
    exact getElem_congr_idx _ _ (by omega)

private theorem isPathFrom_take {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.take (k + 1)) (p[0]'(by omega)) (p[k]'hk) := by
  refine ⟨isPathList_take hp (Nat.succ_pos k), ?_, ?_⟩
  · rw [List.head?_take]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · rw [List.getLast?_take]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hk]
    rfl

private theorem isPathFrom_drop {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.drop k) (p[k]'hk) (p[p.length - 1]'(by omega)) := by
  refine ⟨isPathList_drop hp hk, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hk]
  · rw [List.getLast?_drop]
    simp only [Nat.not_le.mpr hk, ite_false]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

private theorem connectedSet_take {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : 0 < k) :
    ConnectedSet G {z : V | z ∈ p.take k} :=
  connectedSet_setOf_mem_of_isPathList
    (isPathList_take hp hk)

private theorem connectedSet_drop {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    ConnectedSet G {z : V | z ∈ p.drop k} :=
  connectedSet_setOf_mem_of_isPathList
    (isPathList_drop hp hk)

private theorem connectedSet_drop' {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) (k : ℕ) : ConnectedSet G {z : V | z ∈ p.drop k} := by
  rcases Nat.lt_or_ge k p.length with h | h
  · exact connectedSet_drop hp h
  · have hnil : p.drop k = [] := List.drop_eq_nil_of_le h
    rw [hnil]
    intro a b
    exact absurd a.2 (by simp)

private theorem connectedSet_union' {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hX : ConnectedSet G X) (hY : ConnectedSet G Y)
    (hlink : Y = ∅ ∨ ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b) : ConnectedSet G (X ∪ Y) := by
  rcases hlink with rfl | h
  · simpa using hX
  · exact connectedSet_union hX hY (Or.inr h)

private theorem fin3_cases {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1)
    (h2 : motive 2) (i : Fin 3) : motive i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem fin3_pairs {motive : Fin 3 → Fin 3 → Prop}
    (hsymm : ∀ i j : Fin 3, motive i j → motive j i)
    (h01 : motive 0 1) (h02 : motive 0 2) (h12 : motive 1 2) :
    ∀ i j : Fin 3, i ≠ j → motive i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact hsymm _ _ h01
      | exact hsymm _ _ h02
      | exact hsymm _ _ h12

private theorem uniq_of_connected_diff {V : Type*} {G : SimpleGraph V} {F : Set V}
    {N : Fin 3 → Set V} {v : Fin 3 → V}
    (hvF : ∀ i, v i ∈ F) (hvN : ∀ i, v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hminEq : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → S = F)
    (i : Fin 3) (hconn : ConnectedSet G (F \ {v i})) :
    ∀ w ∈ F, w ∈ N i → w = v i := by
  intro w hwF hwN
  by_contra hne
  have hmeet : ∀ j : Fin 3, ∃ x ∈ F \ {v i}, x ∈ N j := by
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨w, ⟨hwF, hne⟩, hwN⟩
    · exact ⟨v j, ⟨hvF j, hpair j i hji⟩, hvN j⟩
  have heq := hminEq (F \ {v i}) Set.sdiff_subset hconn hmeet
  have hmem : v i ∈ F \ {v i} := by
    rw [heq]
    exact hvF i
  exact hmem.2 rfl

private theorem isPathFrom_congr {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y x' y' : V} (h : IsPathFrom G l x y) (hx : x = x') (hy : y = y') :
    IsPathFrom G l x' y' :=
  ⟨h.1, hx ▸ h.2.1, hy ▸ h.2.2⟩

/-- If the last vertex of `R` lies on `Q`, then dropping it from `R` does not change the union of
the vertex sets of `Q` and `R`. -/
private theorem union_take_eq_of_last_mem {V : Type*} {Q R : List V} (hRpos : 0 < R.length)
    (hlast : R[R.length - 1]'(by omega) ∈ Q) :
    {w : V | w ∈ Q} ∪ {w : V | w ∈ R.take (R.length - 1)} = {w : V | w ∈ Q} ∪ {w : V | w ∈ R} := by
  ext w
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hwQ | hwT)
    · exact Or.inl hwQ
    · exact Or.inr (List.mem_of_mem_take hwT)
  · rintro (hwQ | hwR)
    · exact Or.inl hwQ
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hwR
      by_cases hmlast : m = R.length - 1
      · left
        rw [getElem_congr_idx hm (by omega) hmlast]
        exact hlast
      · right
        exact mem_take_iff.mpr ⟨m, hm, by omega, rfl⟩

/-- Removing the first vertex of a path `Q` from the union of `Q` and a set `T` that misses `Q`
leaves the rest of `Q` together with `T`. -/
private theorem union_sdiff_head_eq {V : Type*} {Q : List V} {T : Set V} (hQnd : Q.Nodup)
    (hTQ : ∀ w ∈ T, w ∉ Q) (hQpos : 0 < Q.length) :
    ({w : V | w ∈ Q} ∪ T) \ {Q[0]'hQpos} = {w : V | w ∈ Q.drop 1} ∪ T := by
  ext w
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwQ | hwT, hwne⟩
    · refine Or.inl ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hwQ
      refine mem_drop_iff.mpr ⟨m, hm, ?_, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact absurd rfl hwne
      · omega
    · exact Or.inr hwT
  · rintro (hwQ | hwT)
    · refine ⟨Or.inl (List.mem_of_mem_drop hwQ), ?_⟩
      obtain ⟨m, hm, h1m, rfl⟩ := mem_drop_iff.mp hwQ
      intro he
      have := (List.Nodup.getElem_inj_iff hQnd).mp he
      omega
    · exact ⟨Or.inr hwT, fun he => hTQ w hwT (by rw [he]; exact List.getElem_mem hQpos)⟩

/-- Removing the last vertex of a path `Q` from the union of `Q` and a set `T` that misses `Q`
leaves the rest of `Q` together with `T`. -/
private theorem union_sdiff_last_eq {V : Type*} {Q : List V} {T : Set V} (hQnd : Q.Nodup)
    (hTQ : ∀ w ∈ T, w ∉ Q) (hQpos : 0 < Q.length) :
    ({w : V | w ∈ Q} ∪ T) \ {Q[Q.length - 1]'(by omega)} =
      {w : V | w ∈ Q.take (Q.length - 1)} ∪ T := by
  ext w
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwQ | hwT, hwne⟩
    · refine Or.inl ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hwQ
      refine mem_take_iff.mpr ⟨m, hm, ?_, rfl⟩
      rcases Nat.lt_or_ge m (Q.length - 1) with h | h
      · exact h
      · exact absurd (getElem_congr_idx hm (by omega) (by omega)) hwne
    · exact Or.inr hwT
  · rintro (hwQ | hwT)
    · refine ⟨Or.inl (List.mem_of_mem_take hwQ), ?_⟩
      obtain ⟨m, hm, hmlt, rfl⟩ := mem_take_iff.mp hwQ
      intro he
      have := (List.Nodup.getElem_inj_iff hQnd).mp he
      omega
    · exact ⟨Or.inr hwT, fun he => hTQ w hwT (by rw [he]; exact List.getElem_mem _)⟩

private def triple {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

private theorem triple_zero {α : Type*} (a b c : α) : triple a b c 0 = a := rfl
private theorem triple_one {α : Type*} (a b c : α) : triple a b c 1 = b := rfl
private theorem triple_two {α : Type*} (a b c : α) : triple a b c 2 = c := rfl

/-- The three legs `Q.take (s + 1)`, `(Q.drop (s + 1)).reverse` and `T` built from a path `Q`
and a list `T` that misses `Q` are pairwise disjoint. -/
private theorem triple_legs_disjoint {V : Type*} {Q T : List V} {s : ℕ} (hQnd : Q.Nodup)
    (hTQ : ∀ w ∈ T, w ∉ Q) :
    ∀ i j : Fin 3, i ≠ j → ∀ a ∈ triple (Q.take (s + 1)) ((Q.drop (s + 1)).reverse) T i,
      ∀ b ∈ triple (Q.take (s + 1)) ((Q.drop (s + 1)).reverse) T j, a ≠ b := by
  refine fin3_pairs (fun i j h a ha b hb => h b hb a ha |>.symm) ?_ ?_ ?_
  · rw [triple_zero, triple_one]
    intro a ha b hb
    obtain ⟨m, hm, hmle, rfl⟩ := mem_take_iff.mp ha
    obtain ⟨m', hm', hm'ge, rfl⟩ := mem_drop_iff.mp (List.mem_reverse.mp hb)
    intro he
    have := (List.Nodup.getElem_inj_iff hQnd).mp he
    omega
  · rw [triple_zero, triple_two]
    exact fun a ha b hb he => hTQ b hb (by rw [← he]; exact List.mem_of_mem_take ha)
  · rw [triple_one, triple_two]
    exact fun a ha b hb he => hTQ b hb
      (by rw [← he]; exact List.mem_of_mem_drop (List.mem_reverse.mp ha))

/-- Let `Q` be a path and `T` a list such that `Q[m]` is adjacent to `w` in `T` exactly when
`m` is `s` or `s + 1` and `w = y`. Then the only edges between the three legs
`Q.take (s + 1)`, `(Q.drop (s + 1)).reverse` and `T` join their ends `Q[s]`, `Q[s + 1]` and `y`. -/
private theorem triple_legs_adj {V : Type*} {G : SimpleGraph V} {Q T : List V} {s : ℕ} {y : V}
    (hQl : IsPathList G Q) (hs : s + 1 < Q.length)
    (hcrossQT : ∀ (m : ℕ) (hm : m < Q.length), ∀ w ∈ T,
      (G.Adj (Q[m]'hm) w ↔ ((m = s ∨ m = s + 1) ∧ w = y))) :
    ∀ i j : Fin 3, i ≠ j → ∀ a ∈ triple (Q.take (s + 1)) ((Q.drop (s + 1)).reverse) T i,
      ∀ b ∈ triple (Q.take (s + 1)) ((Q.drop (s + 1)).reverse) T j,
        (G.Adj a b ↔ (a = triple (Q[s]'(by omega)) (Q[s + 1]'hs) y i ∧
          b = triple (Q[s]'(by omega)) (Q[s + 1]'hs) y j)) := by
  have hQnd : Q.Nodup := path_nodup hQl
  refine fin3_pairs
    (fun i j h a ha b hb => ((SimpleGraph.adj_comm G a b).trans (h b hb a ha)).trans and_comm)
    ?_ ?_ ?_
  · rw [triple_zero, triple_one, triple_zero, triple_one]
    intro a ha b hb
    obtain ⟨m, hm, hmle, rfl⟩ := mem_take_iff.mp ha
    obtain ⟨m', hm', hm'ge, rfl⟩ := mem_drop_iff.mp (List.mem_reverse.mp hb)
    rw [path_adj_iff hQl hm hm']
    constructor
    · intro hmm
      exact ⟨getElem_congr_idx _ _ (by omega), getElem_congr_idx _ _ (by omega)⟩
    · rintro ⟨h1, h2⟩
      have e1 := (List.Nodup.getElem_inj_iff hQnd).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hQnd).mp h2
      omega
  · rw [triple_zero, triple_two, triple_zero, triple_two]
    intro a ha b hb
    obtain ⟨m, hm, hmle, rfl⟩ := mem_take_iff.mp ha
    rw [hcrossQT m hm b hb]
    constructor
    · rintro ⟨hmidx, rfl⟩
      exact ⟨getElem_congr_idx _ _ (by omega), rfl⟩
    · rintro ⟨h1, rfl⟩
      have e1 := (List.Nodup.getElem_inj_iff hQnd).mp h1
      exact ⟨Or.inl e1, rfl⟩
  · rw [triple_one, triple_two, triple_one, triple_two]
    intro a ha b hb
    obtain ⟨m, hm, hmge, rfl⟩ := mem_drop_iff.mp (List.mem_reverse.mp ha)
    rw [hcrossQT m hm b hb]
    constructor
    · rintro ⟨hmidx, rfl⟩
      exact ⟨getElem_congr_idx _ _ (by omega), rfl⟩
    · rintro ⟨h1, rfl⟩
      have e1 := (List.Nodup.getElem_inj_iff hQnd).mp h1
      exact ⟨Or.inr e1, rfl⟩

/-- Let `R` be a path in `F` that ends at `z` and meets `Q` only in `z`. Every vertex of `R` other
than `z` lies in `F` and not on `Q`. -/
private theorem take_mem_and_notMem {V : Type*} {G : SimpleGraph V} {F : Set V} {Q R : List V}
    {a z : V} (hR : IsPathFrom G R a z) (hRF : ∀ w ∈ R, w ∈ F)
    (hinter : {w : V | w ∈ R} ∩ {w : V | w ∈ Q} = {z}) :
    ∀ w ∈ R.take (R.length - 1), w ∈ F ∧ w ∉ Q := by
  have hRnd : R.Nodup := path_nodup hR.1
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hRlast : R[R.length - 1]'(by omega) = z :=
    getElem_last_of_getLast? hR.2.2 hRpos
  intro w hwT
  have hwR : w ∈ R := List.mem_of_mem_take hwT
  refine ⟨hRF w hwR, ?_⟩
  intro hwQ
  have hwz : w = z := by
    have hw : w ∈ ({x : V | x ∈ R} ∩ {x : V | x ∈ Q}) := ⟨hwR, hwQ⟩
    rw [hinter] at hw
    simpa using hw
  obtain ⟨m, hm, hmlt, rfl⟩ := mem_take_iff.mp hwT
  have heq : R[m]'hm = R[R.length - 1]'(by omega) := by
    rw [hRlast]
    exact hwz
  have := (List.Nodup.getElem_inj_iff hRnd).mp heq
  omega

/-- Let `R` be a list whose vertices other than the last two have no neighbour on `Q`, and whose
second to last vertex `y` sees exactly `Q[s]` and `Q[s + 1]` on `Q`. Then a vertex `Q[m]` is
adjacent to a vertex `w` of `R` other than its last exactly when `m` is `s` or `s + 1` and
`w = y`. -/
private theorem adj_take_iff {V : Type*} {G : SimpleGraph V} {Q R : List V} {s : ℕ}
    (hRlen : 2 ≤ R.length)
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < Q.length),
      ¬ G.Adj (R[t]'(by omega)) (Q[d]'hd))
    (hattach : ∀ (d : ℕ) (hd : d < Q.length),
      G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s ∨ d = s + 1) :
    ∀ (m : ℕ) (hm : m < Q.length), ∀ w ∈ R.take (R.length - 1),
      (G.Adj (Q[m]'hm) w ↔ ((m = s ∨ m = s + 1) ∧ w = R[R.length - 2]'(by omega))) := by
  intro m hm w hwT
  obtain ⟨t, ht, htlt, rfl⟩ := mem_take_iff.mp hwT
  constructor
  · intro hadj
    by_cases hty : t = R.length - 2
    · subst t
      exact ⟨(hattach m hm).mp hadj.symm, rfl⟩
    · exact False.elim ((hclean t m (by omega) hm) hadj.symm)
  · rintro ⟨hmidx, hwy⟩
    rw [hwy]
    exact ((hattach m hm).mpr hmidx).symm

/-- Under the minimality conditions above, let `F` be the union of a path `Q` from `v 0` to `v 1`
and a path `R` from `v 2` to a vertex `z` of `Q`, meeting `Q` only in `z`, where no vertex of `R`
other than the last two has a neighbour on `Q` and the second to last vertex of `R` sees exactly
`Q[s]` and `Q[s + 1]`. Then `F` holds a triangle with three legs, as described by `TriangleLegs`. -/
theorem exists_triangleLegs_of_double_attachment
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    (Q R : List V) (z : V) (s : ℕ)
    (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F)
    (hR : IsPathFrom G R (v 2) z)
    (hRF : ∀ w ∈ R, w ∈ F)
    (hzQ : z ∈ Q)
    (hRlen : 2 ≤ R.length)
    (hinter : {w : V | w ∈ R} ∩ {w : V | w ∈ Q} = {z})
    (hcover : F = {w : V | w ∈ Q} ∪ {w : V | w ∈ R})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < Q.length),
      ¬ G.Adj (R[t]'(by omega)) (Q[d]'hd))
    (hs : s + 1 < Q.length)
    (hattach : ∀ (d : ℕ) (hd : d < Q.length),
      G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s ∨ d = s + 1) :
    ∃ (u : Fin 3 → V) (P : Fin 3 → List V), TriangleLegs G F N v u P := by
  have := Fintype.ofFinite V
  classical
  have hQl : IsPathList G Q := hQ.1
  have hQnd : Q.Nodup := path_nodup hQl
  have hQpos : 0 < Q.length := path_length_pos hQl
  have hQ0 : Q[0]'hQpos = v 0 := getElem_zero_of_head? hQ.2.1 hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = v 1 :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hQconn : ConnectedSet G {w : V | w ∈ Q} :=
    connectedSet_setOf_mem_of_isPathList hQl
  have hRl : IsPathList G R := hR.1
  have hRpos : 0 < R.length := path_length_pos hRl
  have hR0 : R[0]'hRpos = v 2 := getElem_zero_of_head? hR.2.1 hRpos
  have hRlast : R[R.length - 1]'(by omega) = z :=
    getElem_last_of_getLast? hR.2.2 hRpos
  let T : List V := R.take (R.length - 1)
  let y : V := R[R.length - 2]'(by omega)
  have hTlen : T.length = R.length - 1 := by simp [T]
  have hTpos : 0 < T.length := by omega
  have hTl : IsPathList G T := by
    dsimp [T]
    exact isPathList_take hRl (by omega)
  have hTnd : T.Nodup := path_nodup hTl
  have hT0 : T[0]'hTpos = v 2 := by
    simp only [T, List.getElem_take]
    exact hR0
  have hTfrom : IsPathFrom G T (v 2) y := by
    have h := isPathFrom_take hRl (k := R.length - 2) (by omega)
    have heq : R.length - 2 + 1 = R.length - 1 := by omega
    rw [heq] at h
    exact isPathFrom_congr h hR0 rfl
  have hTlast : T[T.length - 1]'(by omega) = y :=
    getElem_last_of_getLast? hTfrom.2.2 hTpos
  have hTconn : ConnectedSet G {w : V | w ∈ T} :=
    connectedSet_setOf_mem_of_isPathList hTl
  have hTmem : ∀ w ∈ T, w ∈ F ∧ w ∉ Q := take_mem_and_notMem hR hRF hinter
  have hFeq : {w : V | w ∈ Q} ∪ {w : V | w ∈ T} = F := by
    rw [hcover]
    exact union_take_eq_of_last_mem hRpos (by rw [hRlast]; exact hzQ)
  have hminEq : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → S = F := by
    intro S hSF hSconn hSmeet
    exact (Set.subset_iff_eq_of_ncard_le (hmin S hSF hSconn hSmeet)).mp hSF
  have hcrossQT : ∀ (m : ℕ) (hm : m < Q.length), ∀ w ∈ T,
      (G.Adj (Q[m]'hm) w ↔ ((m = s ∨ m = s + 1) ∧ w = y)) := adj_take_iff hRlen hclean hattach
  have hyT : y ∈ T := mem_of_getLast?_eq_some hTfrom.2.2
  have hys : G.Adj y (Q[s]'(by omega)) := (hattach s (by omega)).mpr (Or.inl rfl)
  have hysucc : G.Adj y (Q[s + 1]'hs) := (hattach (s + 1) hs).mpr (Or.inr rfl)
  have hTQ : ∀ w ∈ {w : V | w ∈ T}, w ∉ Q := fun w hw => (hTmem w hw).2
  have hdiff0 : ConnectedSet G (F \ {v 0}) := by
    rw [← hFeq, ← hQ0, union_sdiff_head_eq hQnd hTQ]
    exact connectedSet_union (connectedSet_drop hQl (by omega)) hTconn
      (Or.inr ⟨Q[s + 1]'hs, mem_drop_iff.mpr ⟨s + 1, hs, by omega, rfl⟩,
        y, hyT, hysucc.symm⟩)
  have hdiff1 : ConnectedSet G (F \ {v 1}) := by
    rw [← hFeq, ← hQlast, union_sdiff_last_eq hQnd hTQ hQpos]
    exact connectedSet_union (connectedSet_take hQl (by omega)) hTconn
      (Or.inr ⟨Q[s]'(by omega), mem_take_iff.mpr ⟨s, by omega, by omega, rfl⟩,
        y, hyT, hys.symm⟩)
  have hdiff2 : ConnectedSet G (F \ {v 2}) := by
    rw [← hFeq, Set.union_comm, ← hT0,
      union_sdiff_head_eq hTnd (fun w hwQ hwT => (hTmem w hwT).2 hwQ), Set.union_comm]
    refine connectedSet_union' hQconn (connectedSet_drop' hTl 1) ?_
    rcases Nat.lt_or_ge 1 T.length with h | h
    · refine Or.inr ⟨Q[s]'(by omega), List.getElem_mem (by omega), y, ?_, hys.symm⟩
      exact mem_drop_iff.mpr ⟨T.length - 1, by omega, by omega, hTlast⟩
    · refine Or.inl ?_
      have hnil : T.drop 1 = [] := List.drop_eq_nil_of_le h
      ext w
      simp [hnil]
  refine ⟨triple (Q[s]'(by omega)) (Q[s + 1]'hs) y,
    triple (Q.take (s + 1)) ((Q.drop (s + 1)).reverse) T, (fun i => (hv i).2), ?_, ?_, ?_, ?_, ?_⟩
  · refine fin3_cases ?_ ?_ ?_
    · exact uniq_of_connected_diff (fun i => (hv i).1) (fun i => (hv i).2) hpair hminEq 0 hdiff0
    · exact uniq_of_connected_diff (fun i => (hv i).1) (fun i => (hv i).2) hpair hminEq 1 hdiff1
    · exact uniq_of_connected_diff (fun i => (hv i).1) (fun i => (hv i).2) hpair hminEq 2 hdiff2
  · refine fin3_cases ?_ ?_ ?_
    · rw [triple_zero, triple_zero]
      exact isPathFrom_congr (isPathFrom_take hQl (by omega)) hQ0 rfl
    · rw [triple_one, triple_one]
      exact isPathFrom_congr (isPathFrom_reverse (isPathFrom_drop hQl hs)) hQlast rfl
    · rw [triple_two, triple_two]
      exact hTfrom
  · refine fin3_cases ?_ ?_ ?_
    · rw [triple_zero]
      exact fun w hw => hQF w (List.mem_of_mem_take hw)
    · rw [triple_one]
      exact fun w hw => hQF w (List.mem_of_mem_drop (List.mem_reverse.mp hw))
    · rw [triple_two]
      exact fun w hw => (hTmem w hw).1
  · exact triple_legs_disjoint hQnd hTQ
  · exact triple_legs_adj hQl hs hcrossQT

end PaperLib.PerfectGraph
