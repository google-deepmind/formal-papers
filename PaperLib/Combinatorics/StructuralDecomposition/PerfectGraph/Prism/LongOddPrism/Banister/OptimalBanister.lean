/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import Mathlib.Tactic.TypeStar

/-!
# Choosing an optimal banister

A banister ending at `b` is `b`-optimal when the birth of its left end is as early as possible in
the right-sequence. This file makes that finite choice.

## Main results

* `exists_optimalBanister`: an optimal banister exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `x` have no repeated term, and let `u` and `v` both be births of the left-star `a`. If `u =
x[i]` and `v = x[j]`, and `a` is adjacent to neither, then `i = j`. -/
theorem isBirth_index_unique {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : x.Nodup) {a u v : V} (hu : IsBirth G A C B x a u) (hv : IsBirth G A C B x a v)
    {i j : ℕ} (hi : i < x.length) (hj : j < x.length)
    (hiu : x[i] = u) (hiv : ¬ G.Adj a x[i])
    (hju : x[j] = v) (hjv : ¬ G.Adj a x[j]) : i = j := by
  obtain ⟨_, _, i', hi', hi'u, hi'non, hbeforei⟩ := hu
  obtain ⟨_, _, j', hj', hj'v, hj'non, hbeforej⟩ := hv
  have hii : i' = i := by
    apply (List.Nodup.getElem_inj_iff hx).mp
    exact hi'u.trans hiu.symm
  have hjj : j' = j := by
    apply (List.Nodup.getElem_inj_iff hx).mp
    exact hj'v.trans hju.symm
  subst i'
  subst j'
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd (hbeforej i hij) hiv
  · exact hij
  · exact absurd (hbeforei j hij) hjv

omit [Fintype V] [DecidableEq V] in
/-- A left-star that is not complete to the terms of `x` has a birth among the terms of `x`. -/
theorem exists_isBirth {G : SimpleGraph V} {A C B : Set V} {x : List V} {a : V}
    (ha : IsLeftStar G A C B a)
    (hanc : ¬ VertexComplete G a {v : V | v ∈ x}) :
    ∃ (i : ℕ) (hi : i < x.length), IsBirth G A C B x a x[i] := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < x.length, ¬ G.Adj a (x[i]'hi) := by
    rw [VertexComplete] at hanc
    push Not at hanc
    obtain ⟨v, hv, hnav⟩ := hanc
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, hiv.symm ▸ hnav⟩
  set P : ℕ → Prop := fun i => ∃ hi : i < x.length, ¬ G.Adj a (x[i]'hi)
  have hP : ∃ i, P i := hex
  obtain ⟨hi, hni⟩ := Nat.find_spec hP
  set i := Nat.find hP
  have hbefore : ∀ k : ℕ, k < i → ∀ hk : k < x.length, G.Adj a (x[k]'hk) := by
    intro k hki hk
    have hn := Nat.find_min hP hki
    by_contra hc
    exact hn ⟨hk, hc⟩
  refine ⟨i, hi, ha, hanc, i, hi, rfl, hni, ?_⟩
  intro k hk
  exact hbefore k hk (by omega)

omit [DecidableEq V] [Fintype V] in
/-- Among all banisters ending in `b` whose left end is not complete to the
right-sequence, one has minimum birth index and is therefore `b`-optimal.  The
minimum-index clause is retained for later comparisons. -/
theorem exists_optimalBanister
    {G : SimpleGraph V} {A C B : Set V} {x : List V} {b : V}
    (hx : IsRightSequence G A C B x)
    (hex : ∃ (a : V) (R : List V), IsBanister G A C B a R b ∧
      ¬ VertexComplete G a {v : V | v ∈ x}) :
    ∃ (a : V) (R : List V) (i : ℕ) (hi : i < x.length),
      BOptimalBanister G A C B x a R b ∧ IsBirth G A C B x a x[i] ∧
      ∀ (a' : V) (R' : List V) (j : ℕ) (hj : j < x.length),
        IsBanister G A C B a' R' b →
        ¬ VertexComplete G a' {v : V | v ∈ x} →
        IsBirth G A C B x a' x[j] → i ≤ j := by
  classical
  have hcand : ∃ i : ℕ, ∃ hi : i < x.length, ∃ (a : V) (R : List V),
      IsBanister G A C B a R b ∧
      ¬ VertexComplete G a {v : V | v ∈ x} ∧ IsBirth G A C B x a x[i] := by
    obtain ⟨a, R, hban, hanc⟩ := hex
    obtain ⟨i, hi, hbirth⟩ := exists_isBirth hban.isLeftStar hanc
    exact ⟨i, hi, a, R, hban, hanc, hbirth⟩
  set P : ℕ → Prop := fun i => ∃ hi : i < x.length, ∃ (a : V) (R : List V),
    IsBanister G A C B a R b ∧
    ¬ VertexComplete G a {v : V | v ∈ x} ∧ IsBirth G A C B x a x[i]
  have hP : ∃ i, P i := hcand
  obtain ⟨hi, a, R, hban, hanc, hbirth⟩ := Nat.find_spec hP
  set i := Nat.find hP
  have hminimal : ∀ j : ℕ, j < i → ¬ P j := by
    intro j hj
    exact Nat.find_min hP hj
  have hle : ∀ (a' : V) (R' : List V) (j : ℕ) (hj : j < x.length),
      IsBanister G A C B a' R' b →
      ¬ VertexComplete G a' {v : V | v ∈ x} →
      IsBirth G A C B x a' x[j] → i ≤ j := by
    intro a' R' j hj hban' hanc' hbirth'
    by_contra hnle
    have hji : j < i := by omega
    exact hminimal j hji ⟨hj, a', R', hban', hanc', hbirth'⟩
  refine ⟨a, R, i, hi, ?_, hbirth, hle⟩
  refine ⟨hban, hanc, ?_⟩
  rintro ⟨a', R', hban', hanc', u', u, hbirth', hbirthCur, hearliers⟩
  obtain ⟨j, hj, hju, hjnon, -⟩ := hbirth'.2.2
  obtain ⟨k, hk, hku, hknon, -⟩ := hbirthCur.2.2
  obtain ⟨ib, hib, hibx, hibnon, -⟩ := hbirth.2.2
  have hki : k = i := isBirth_index_unique hx.1.1 hbirthCur hbirth hk hi hku hknon rfl
    (hibx ▸ hibnon)
  obtain ⟨p, q, hp, hq, hpu, hqu, hpq⟩ := hearliers
  have hpj : p = j := by
    apply (List.Nodup.getElem_inj_iff hx.1.1).mp
    calc
      x[p] = u' := hpu
      _ = x[j] := hju.symm
  have hqk : q = k := by
    apply (List.Nodup.getElem_inj_iff hx.1.1).mp
    calc
      x[q] = u := hqu
      _ = x[k] := hku.symm
  have hji : j < i := by omega
  exact hminimal j hji ⟨hj, a', R', hban', hanc', hju.symm ▸ hbirth'⟩

end PaperLib.PerfectGraph
