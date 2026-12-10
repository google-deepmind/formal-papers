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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# How a minimal connector attaches to a path

Let `F` be a smallest connected set that meets each of three sets. Such a set is a path `Q` together
with a path `R` that ends on `Q`. This file shows that the vertex of `R` just before `Q` has, on
`Q`, either exactly one neighbour or exactly two consecutive neighbours. It is used in the results
on catching a triangle and on double diamonds.

## Main results

* `penultimate_neighbours_on_path_of_minimal`: one neighbour or two consecutive neighbours on `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h
  rfl

private theorem mem_take_iff {W : Type*} (l : List W) (m : ℕ) (z : W) :
    z ∈ l.take m ↔ ∃ (c : ℕ) (hc : c < l.length), c < m ∧ l[c]'hc = z := by
  constructor
  · intro h
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem h
    rw [List.length_take] at hc
    exact ⟨c, by omega, by omega, by rw [← hcz]; simp⟩
  · rintro ⟨c, hc, hcm, hcz⟩
    refine List.mem_iff_getElem.mpr ⟨c, by rw [List.length_take]; omega, ?_⟩
    rw [← hcz]
    simp

private theorem mem_drop_iff {W : Type*} (l : List W) (m : ℕ) (z : W) :
    z ∈ l.drop m ↔ ∃ (c : ℕ) (hc : c < l.length), m ≤ c ∧ l[c]'hc = z := by
  constructor
  · intro h
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem h
    rw [List.length_drop] at hc
    refine ⟨m + c, by omega, by omega, ?_⟩
    rw [← hcz]
    simp
  · rintro ⟨c, hc, hcm, hcz⟩
    refine List.mem_iff_getElem.mpr ⟨c - m, by rw [List.length_drop]; omega, ?_⟩
    rw [← hcz, List.getElem_drop]
    exact gidx l (by omega) (by omega) hc

/-- Let `R` be a path ending at `z` that meets the path `Q` only in `z`. The vertex `Q[p + 1]` is
not in the start of `Q` up to `Q[p]`, not in `R` without `z`, and not in the end of `Q` from
`Q[p + 2]`. -/
private theorem getElem_succ_notMem {V : Type*} {G : SimpleGraph V} {Q R : List V} {a b c z : V}
    (hQ : IsPathFrom G Q a b) (hR : IsPathFrom G R c z)
    (hinter : {x : V | x ∈ R} ∩ {x : V | x ∈ Q} = {z}) {p : ℕ} (hp1 : p + 1 < Q.length) :
    Q[p + 1]'hp1 ∉ ({w : V | w ∈ Q.take (p + 1)} ∪ {w : V | w ∈ R.take (R.length - 1)}) ∪
      {w : V | w ∈ Q.drop (p + 2)} := by
  have hQnd : Q.Nodup := path_nodup hQ.1
  have hRnd : R.Nodup := path_nodup hR.1
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hRlast : R[R.length - 1]'(by omega) = z := getElem_last_of_getLast? hR.2.2 hRpos
  rintro ((hxA | hxC) | hxB)
  · obtain ⟨c, hc, hcp, hcx⟩ := (mem_take_iff Q (p + 1) _).mp hxA
    have : c = p + 1 := hQnd.getElem_inj_iff.mp hcx
    omega
  · obtain ⟨c, hc, hcR, hcx⟩ := (mem_take_iff R (R.length - 1) _).mp hxC
    have hxint : Q[p + 1]'hp1 ∈ {w : V | w ∈ R} ∩ {w : V | w ∈ Q} :=
      ⟨hcx ▸ List.getElem_mem hc, List.getElem_mem hp1⟩
    rw [hinter] at hxint
    have hxz : Q[p + 1]'hp1 = z := by simpa using hxint
    have heq : R[c]'hc = R[R.length - 1]'(by omega) := by
      rw [hcx, hxz, hRlast]
    have : c = R.length - 1 := hRnd.getElem_inj_iff.mp heq
    omega
  · obtain ⟨c, hc, hpc, hcx⟩ := (mem_drop_iff Q (p + 2) _).mp hxB
    have : c = p + 1 := hQnd.getElem_inj_iff.mp hcx
    omega

/-- In the setting of `penultimate_neighbours_on_path_of_minimal`, the neighbours on `Q` of the
vertex `y` before `z` on `R` are at most one step apart. Suppose that `y` sees `Q[p]` and `Q[q]`
with `q ≥ p + 2`. The start of `Q` up to `Q[p]`, the path `R` without `z`, and the end of `Q` from
`Q[p + 2]` form a connected subset of `F` that meets every `N i` but misses `Q[p + 1]`. This
contradicts the minimality of `F`. -/
private theorem penultimate_adj_close {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    (Q R : List V) (z : V)
    (hQ : IsPathFrom G Q (v 0) (v 1))
    (hR : IsPathFrom G R (v 2) z)
    (hRlen : 2 ≤ R.length)
    (hinter : {x : V | x ∈ R} ∩ {x : V | x ∈ Q} = {z})
    (hcover : F = {x : V | x ∈ Q} ∪ {x : V | x ∈ R})
    (p q : ℕ) (hp : p < Q.length) (hq : q < Q.length)
    (hyp : G.Adj (R[R.length - 2]'(by omega)) (Q[p]'hp))
    (hyq : G.Adj (R[R.length - 2]'(by omega)) (Q[q]'hq)) : q ≤ p + 1 := by
  have := Fintype.ofFinite V
  classical
  set y : V := R[R.length - 2]'(by omega) with hy
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQnd : Q.Nodup := path_nodup hQ.1
  have hQ0 : Q[0]'hQpos = v 0 :=
    getElem_zero_of_head? hQ.2.1 hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = v 1 :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hR0 : R[0]'(by omega) = v 2 :=
    getElem_zero_of_head? hR.2.1 (by omega)
  by_contra hfar
  have hp2q : p + 2 ≤ q := by omega
  let x : V := Q[p + 1]'(by omega)
  let A : Set V := {w : V | w ∈ Q.take (p + 1)}
  let C : Set V := {w : V | w ∈ R.take (R.length - 1)}
  let B : Set V := {w : V | w ∈ Q.drop (p + 2)}
  let S : Set V := (A ∪ C) ∪ B
  have hAconn : ConnectedSet G A := by
    dsimp [A]
    exact connectedSet_setOf_mem_of_isPathList
      (isPathList_take hQ.1 (by omega))
  have hCconn : ConnectedSet G C := by
    dsimp [C]
    exact connectedSet_setOf_mem_of_isPathList
      (isPathList_take hR.1 (by omega))
  have hBconn : ConnectedSet G B := by
    dsimp [B]
    exact connectedSet_setOf_mem_of_isPathList
      (isPathList_drop hQ.1 (by omega))
  have hQpA : Q[p]'hp ∈ A := by
    exact (mem_take_iff Q (p + 1) _).mpr ⟨p, hp, by omega, rfl⟩
  have hyC : y ∈ C := by
    exact (mem_take_iff R (R.length - 1) _).mpr
      ⟨R.length - 2, by omega, by omega, rfl⟩
  have hQqB : Q[q]'hq ∈ B := by
    exact (mem_drop_iff Q (p + 2) _).mpr ⟨q, hq, hp2q, rfl⟩
  have hACconn : ConnectedSet G (A ∪ C) :=
    connectedSet_union hAconn hCconn
      (Or.inr ⟨Q[p]'hp, hQpA, y, hyC, hyp.symm⟩)
  have hSconn : ConnectedSet G S := by
    dsimp [S]
    exact connectedSet_union hACconn hBconn
      (Or.inr ⟨y, Or.inr hyC, Q[q]'hq, hQqB, hyq⟩)
  have hSF : S ⊆ F := by
    intro w hw
    rw [hcover]
    rcases hw with (hwA | hwC) | hwB
    · exact Or.inl (List.mem_of_mem_take hwA)
    · exact Or.inr (List.mem_of_mem_take hwC)
    · exact Or.inl (List.mem_of_mem_drop hwB)
  have hxF : x ∈ F := by
    rw [hcover]
    exact Or.inl (List.getElem_mem (l := Q) (by omega))
  have hxS : x ∉ S := getElem_succ_notMem hQ hR hinter (by omega)
  have hv0S : v 0 ∈ S := by
    apply Or.inl
    apply Or.inl
    rw [← hQ0]
    exact (mem_take_iff Q (p + 1) _).mpr ⟨0, hQpos, by omega, rfl⟩
  have hv1S : v 1 ∈ S := by
    apply Or.inr
    rw [← hQlast]
    exact (mem_drop_iff Q (p + 2) _).mpr
      ⟨Q.length - 1, by omega, by omega, rfl⟩
  have hv2S : v 2 ∈ S := by
    apply Or.inl
    apply Or.inr
    rw [← hR0]
    exact (mem_take_iff R (R.length - 1) _).mpr
      ⟨0, by omega, by omega, rfl⟩
  have hmeet : ∀ i : Fin 3, ∃ w ∈ S, w ∈ N i := by
    intro i
    fin_cases i
    · exact ⟨v 0, hv0S, (hv 0).2⟩
    · exact ⟨v 1, hv1S, (hv 1).2⟩
    · exact ⟨v 2, hv2S, (hv 2).2⟩
  have hcard : F.ncard ≤ S.ncard := hmin S hSF hSconn hmeet
  have heq : S = F := Set.eq_of_subset_of_ncard_le hSF hcard
  exact hxS (heq ▸ hxF)

/-- Let `F` be a smallest connected set containing vertices `v₀, v₁, v₂` with `vᵢ ∈ Nᵢ`. Suppose `F`
is the union of a path `Q` from `v₀` to `v₁` and a path `R` from `v₂` to a vertex `z` of `Q`, where
`R` has at least two vertices and meets `Q` only at `z`. Then the vertex of `R` before `z` has, on
`Q`, either exactly one neighbour or exactly two neighbours that are consecutive on `Q`. -/
theorem penultimate_neighbours_on_path_of_minimal
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    (Q R : List V) (z : V)
    (hQ : IsPathFrom G Q (v 0) (v 1))
    (hR : IsPathFrom G R (v 2) z)
    (hzQ : z ∈ Q) (hRlen : 2 ≤ R.length)
    (hinter : {x : V | x ∈ R} ∩ {x : V | x ∈ Q} = {z})
    (hcover : F = {x : V | x ∈ Q} ∪ {x : V | x ∈ R}) :
    ∃ s : ℕ, s < Q.length ∧
      Xor
        (∀ (d : ℕ) (hd : d < Q.length),
          G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s)
        (s + 1 < Q.length ∧
          ∀ (d : ℕ) (hd : d < Q.length),
            G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔
              d = s ∨ d = s + 1) := by
  have := Fintype.ofFinite V
  classical
  let y : V := R[R.length - 2]'(by omega)
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQnd : Q.Nodup := path_nodup hQ.1
  have hRnd : R.Nodup := path_nodup hR.1
  have hQ0 : Q[0]'hQpos = v 0 :=
    getElem_zero_of_head? hQ.2.1 hQpos
  have hQlast : Q[Q.length - 1]'(by omega) = v 1 :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hR0 : R[0]'(by omega) = v 2 :=
    getElem_zero_of_head? hR.2.1 (by omega)
  have hRlast : R[R.length - 1]'(by omega) = z :=
    getElem_last_of_getLast? hR.2.2 (by omega)
  have hyz : G.Adj y z := by
    have h := (hR.adj_iff (R.length - 2) (R.length - 1) (by omega) (by omega)).2
      (Or.inl (by omega))
    simpa [y, hRlast] using h
  obtain ⟨t, ht, htz⟩ := List.getElem_of_mem hzQ
  have hyQt : G.Adj y (Q[t]'ht) := by simpa [htz] using hyz
  have hex : ∃ d : ℕ, ∃ hd : d < Q.length, G.Adj y (Q[d]'hd) :=
    ⟨t, ht, hyQt⟩
  let s : ℕ := Nat.find hex
  obtain ⟨hs, hys⟩ := Nat.find_spec hex
  have hsmin : ∀ (d : ℕ) (hd : d < Q.length), G.Adj y (Q[d]'hd) → s ≤ d := by
    intro d hd hyd
    exact Nat.find_min' hex ⟨hd, hyd⟩
  have hclass : ∀ (d : ℕ) (hd : d < Q.length),
      G.Adj y (Q[d]'hd) → d = s ∨ d = s + 1 := by
    intro d hd hyd
    have hsd : s ≤ d := hsmin d hd hyd
    by_cases hds : d = s
    · exact Or.inl hds
    · have hle := penultimate_adj_close G F N v hv hmin Q R z hQ hR hRlen hinter hcover s d hs hd
        hys hyd
      exact Or.inr (by omega)
  by_cases hnext : ∃ hsucc : s + 1 < Q.length, G.Adj y (Q[s + 1]'hsucc)
  · obtain ⟨hsucc, hynext⟩ := hnext
    refine ⟨s, hs, Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨hsucc, ?_⟩
      intro d hd
      constructor
      · exact hclass d hd
      · rintro (rfl | rfl)
        · exact hys
        · exact hynext
    · intro hsingle
      have := (hsingle (s + 1) hsucc).mp hynext
      omega
  · refine ⟨s, hs, Or.inl ⟨?_, ?_⟩⟩
    · intro d hd
      constructor
      · intro hyd
        rcases hclass d hd hyd with hds | hds
        · exact hds
        · subst d
          exact False.elim (hnext ⟨hd, hyd⟩)
      · rintro rfl
        exact hys
    · rintro ⟨hsucc, hdouble⟩
      have hySucc : G.Adj y (Q[s + 1]'hsucc) :=
        (hdouble (s + 1) hsucc).mpr (Or.inr rfl)
      exact hnext ⟨hsucc, hySucc⟩

end PaperLib.PerfectGraph
