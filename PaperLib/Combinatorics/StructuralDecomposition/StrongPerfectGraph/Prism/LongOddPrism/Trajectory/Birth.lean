/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import Mathlib.Tactic.TypeStar

/-!
# Births, trajectories and optimal banisters

Let `x` be a right-sequence. This file shows that a trajectory along `x` is an antipath, and that
every vertex that is not complete to the terms of `x` starts one. It also compares births and finds
an optimal banister.

## Main definitions

* `IsTrajectoryPath`: the antipath given by a trajectory, through terms of `x`

## Main results

* `exists_isBirth`: every vertex that is not complete to `x` has a birth
* `IsTrajectory.isTrajectoryPath`, `IsRightSequence.exists_isTrajectoryPath`: trajectories are
  antipaths, and they exist
* `exists_optimalBanister`, `IsRightSequence.exists_optimalBanister`: optimal banisters exist
* `IsTrajectoryPath.right_end_notMem`: the right end of an optimal banister is not on the trajectory

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (section 13)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {x : List V} {a b : V} {i j : ℕ}

/-! ### Births -/

/-- A vertex that is not complete to the terms of `x` has a birth. -/
theorem exists_isBirth (h : ∃ y ∈ x, ¬ G.Adj a y) : ∃ i, IsBirth G x a i := by
  obtain ⟨k, ⟨hk, hn⟩, hmin⟩ := exists_isLeast_positions h
  refine ⟨k, hk, hn, fun y hy => by_contra fun hay => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_take_iff_getElem.mp hy
  have := hmin ⟨by omega, hay⟩
  omega

/-- If `a` is nonadjacent to a term before `x[i]`, then `a` is born before `x[i]`. -/
private theorem IsBirth.lt_of_not_adj (h : IsBirth G x a j) {y : V} (hy : y ∈ x.take i)
    (hay : ¬ G.Adj a y) : j < i := by
  by_contra hij
  exact hay (h.adj_of_mem_take y (List.take_subset_take_left x (not_lt.mp hij) hy))

/-- A vertex has only one birth. -/
private theorem IsBirth.unique (hi : IsBirth G x a i) (hj : IsBirth G x a j) : i = j := by
  have key : ∀ {s t : ℕ}, IsBirth G x a s → IsBirth G x a t → t ≤ s := fun hs ht =>
    Nat.lt_succ_iff.mp (ht.lt_of_not_adj (mem_take_succ_iff_exists_getElem.mpr
      ⟨_, hs.lt_length, le_rfl, rfl⟩) hs.not_adj)
  exact le_antisymm (key hj hi) (key hi hj)

/-- Among the terms up to the birth `x[i]` of `a`, only `x[i]` is nonadjacent to `a`. -/
private theorem IsBirth.not_adj_iff (h : IsBirth G x a i) {y z : V} (hz : x[i]? = some z)
    (hy : y ∈ x.take (i + 1)) : ¬ G.Adj a y ↔ y = z := by
  obtain ⟨hi, hn, hadj⟩ := h
  obtain rfl : x[i] = z := by simpa [hi] using hz
  refine ⟨fun hay => ?_, fun h => h ▸ hn⟩
  rw [List.take_add_one, List.mem_append] at hy
  exact hy.elim (fun hy => absurd (hadj y hy) hay) fun hy => by simpa [hi, eq_comm] using hy

/-- A birth in an initial part of `x` is a birth in `x`. -/
theorem IsBirth.of_take {n : ℕ} (h : IsBirth G (x.take n) a i) : IsBirth G x a i := by
  obtain ⟨hi, hn, hadj⟩ := h
  have hin : i < n ∧ i < x.length := by rwa [List.length_take, lt_min_iff] at hi
  rw [List.getElem_take] at hn
  exact ⟨hin.2, hn, by rwa [List.take_take, min_eq_left hin.1.le] at hadj⟩

/-- Some banister that ends in `b` and whose left end is not complete to `x` is `b`-optimal. -/
theorem exists_optimalBanister (h : ∃ (a : V) (R : List V), IsBanister G A C B a R b ∧
    ∃ y ∈ x, ¬ G.Adj a y) :
    ∃ (a : V) (R : List V) (i : ℕ), BOptimalBanister G A C B x a R b i := by
  obtain ⟨a, R, hR, ha⟩ := h
  obtain ⟨i, hi⟩ := exists_isBirth ha
  obtain ⟨⟨a, R, i⟩, ⟨hR, hi⟩, hmin⟩ := exists_min_nat
    (fun p : V × List V × ℕ => IsBanister G A C B p.1 p.2.1 b ∧ IsBirth G x p.1 p.2.2)
    (fun p => p.2.2) ⟨⟨a, R, i⟩, hR, hi⟩
  exact ⟨a, R, i, hR, hi, fun a' R' j hR' hj => hmin (a', R', j) ⟨hR', hj⟩⟩

/-- Every initial part of a right-sequence is a right-sequence. -/
theorem IsRightSequence.take (hx : IsRightSequence G A C B x) (n : ℕ) :
    IsRightSequence G A C B (x.take n) := by
  have htake : ∀ i < (x.take n).length, (x.take n).take i = x.take i := fun i hi => by
    rw [List.take_take, min_eq_left (by rw [List.length_take] at hi; omega)]
  refine ⟨hx.nodup.take, fun v hv => hx.complete v (List.mem_of_mem_take hv), fun i hi h => ?_,
    fun i hi h => ?_⟩
  · rw [List.getElem_take] at h ⊢
    exact htake i hi ▸ hx.exists_not_adj i _ h
  · rw [List.getElem_take] at h ⊢
    exact htake i hi ▸ hx.exists_isBanister i _ h

/-- If `B` is nonempty, then a left-star is not a term of a right-sequence, because the terms are
complete to `B`. -/
theorem IsRightSequence.leftStar_notMem (hx : IsRightSequence G A C B x) (hB : B.Nonempty)
    (ha : IsLeftStar G A C B a) : a ∉ x :=
  let ⟨y, hy⟩ := hB
  fun hax => ha.anticomplete y (Or.inl hy) (hx.complete a hax y hy)

/-- Let `z` be anticomplete to `A` and one of the terms of a right-sequence `x` up to `x[i]`. Then
`z = x[n]` for some `n ≤ i`, and some banister with right end `z` is `z`-optimal for the terms
before `x[n]`. -/
theorem IsRightSequence.exists_optimalBanister (hx : IsRightSequence G A C B x) {z : V}
    (hz : z ∈ x.take (i + 1)) (hzA : VertexAnticomplete G z A) :
    ∃ (n : ℕ) (r : V) (Q : List V) (j : ℕ), n ≤ i ∧ x[n]? = some z ∧ j < n ∧
      BOptimalBanister G A C B (x.take n) r Q z j := by
  obtain ⟨n, hn, hni, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hz
  obtain ⟨r, Q, j, h⟩ := PerfectGraph.exists_optimalBanister (hx.exists_isBanister n hn hzA)
  exact ⟨n, r, Q, j, hni, List.getElem?_eq_getElem hn,
    h.isBirth.lt_length.trans_le (List.length_take_le n x), h⟩

/-! ### Trajectories -/

/-- The list `a :: w` is an antipath from `a` to `z`. The vertices of `w` are terms of `x` up to
`x[i]`, and `z` is the only one that does not have the property `P`. -/
structure IsTrajectoryPath (G : SimpleGraph V) (P : V → Prop) (x : List V) (a : V) (w : List V)
    (z : V) (i : ℕ) : Prop where
  /-- The list `a :: w` is an antipath from `a` to `z`. -/
  isAntipathFrom : IsAntipathFrom G (a :: w) a z
  /-- The vertices of `w` are terms of `x` up to `x[i]`. -/
  mem_take : ∀ y ∈ w, y ∈ x.take (i + 1)
  /-- The vertex `z` belongs to `w`. -/
  last_mem : z ∈ w
  /-- The vertices of `w` other than `z` have the property. -/
  prop : ∀ y ∈ w, y ≠ z → P y
  /-- The vertex `z` does not have the property. -/
  not_prop : ¬ P z

/-- Putting a vertex `u` before an antipath through the terms up to the birth of `u`, which starts
at this birth, gives an antipath. -/
private theorem IsBirth.isAntipathFrom_cons {u v z : V} {w : List V} (h : IsBirth G x u i)
    (hv : x[i]? = some v) (hu : u ≠ v) (hw : IsAntipathFrom G w v z)
    (hwx : ∀ y ∈ w, y ∈ x.take (i + 1)) : IsAntipathFrom G (u :: w) u z :=
  hw.cons hu fun y hy => h.not_adj_iff hv (hwx y hy)

/-- Let `P` be a property that only vertices complete to `A` have. A trajectory that starts at the
term `x[i]` of a right-sequence is an antipath through terms up to `x[i]`, and only its last vertex
does not have the property. -/
private theorem isAntipathFrom_of_isTrajectory (hx : IsRightSequence G A C B x) {P : V → Prop}
    (hP : ∀ v, P v → VertexComplete G v A) :
    ∀ (w : List V) (i : ℕ) (u : V), x[i]? = some u → IsTrajectory G P x (u :: w) →
      ∃ z, IsAntipathFrom G (u :: w) u z ∧ (∀ y ∈ u :: w, y ∈ x.take (i + 1)) ∧
        (∀ y ∈ u :: w, y ≠ z → P y) ∧ ¬ P z := by
  intro w
  induction w with
  | nil =>
    rintro i u hu ⟨-, z, hz, hPz⟩
    obtain rfl : u = z := by simpa using hz
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    exact ⟨_, isPathFrom_singleton _ _, fun y hy => mem_take_succ_iff_exists_getElem.mpr
      ⟨i, hi, le_rfl, (List.mem_singleton.mp hy).symm⟩,
      fun y hy hne => absurd (List.mem_singleton.mp hy) hne, hPz⟩
  | cons v w ih =>
    rintro i u hu ⟨hchain, hlast⟩
    obtain ⟨⟨hPu, j, hj, hv⟩, hchain⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨z, hz, hmem, hPw, hPz⟩ := ih j v hv ⟨hchain, by simpa using hlast⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨y, hy, hny⟩ := hx.exists_not_adj i hi (hP _ hPu)
    have hji := hj.lt_of_not_adj hy hny
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hv
    refine ⟨z, hj.isAntipathFrom_cons hv (fun h => hji.ne' (hx.nodup.getElem_inj_iff.mp h)) hz hmem,
      List.forall_mem_cons.mpr ⟨mem_take_succ_iff_exists_getElem.mpr ⟨i, hi, le_rfl, rfl⟩,
        fun y hy => List.take_subset_take_left x (by omega) (hmem y hy)⟩,
      List.forall_mem_cons.mpr ⟨fun _ => hPu, hPw⟩, hPz⟩

/-- A trajectory along a right-sequence starts at every term. -/
private theorem exists_isTrajectory_getElem (hx : IsRightSequence G A C B x) {P : V → Prop}
    (hP : ∀ v, P v → VertexComplete G v A) (i : ℕ) (hi : i < x.length) :
    ∃ w, IsTrajectory G P x (x[i] :: w) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hPi : P x[i]
    · obtain ⟨y, hy, hny⟩ := hx.exists_not_adj i hi (hP _ hPi)
      obtain ⟨j, hj⟩ := exists_isBirth ⟨y, List.mem_of_mem_take hy, hny⟩
      obtain ⟨w, hchain, hlast⟩ := ih j (hj.lt_of_not_adj hy hny) hj.lt_length
      exact ⟨x[j]'hj.lt_length :: w, List.isChain_cons_cons.mpr
        ⟨⟨hPi, j, hj, List.getElem?_eq_getElem hj.lt_length⟩, hchain⟩, by simpa using hlast⟩
    · exact ⟨[], List.isChain_singleton _, _, rfl, hPi⟩

/-- Let `P` be a property that only vertices complete to `A` have, and let `x[i]` be the birth of a
vertex `a` that is not a term of the right-sequence. If `x[i] :: w` is a trajectory, then
`a-x[i]-w` is an antipath. -/
private theorem IsBirth.isTrajectoryPath (hx : IsRightSequence G A C B x) {P : V → Prop}
    (hP : ∀ v, P v → VertexComplete G v A) (hax : a ∉ x) (hi : IsBirth G x a i) {v : V}
    (hv : x[i]? = some v) {w : List V} (hw : IsTrajectory G P x (v :: w)) :
    ∃ z, IsTrajectoryPath G P x a (v :: w) z i := by
  obtain ⟨z, hz, hmem, hPw, hPz⟩ := isAntipathFrom_of_isTrajectory hx hP w i v hv hw
  exact ⟨z, hi.isAntipathFrom_cons hv (fun h => hax (h ▸ List.mem_of_getElem? hv)) hz hmem, hmem,
    hz.ends_mem.2, hPw, hPz⟩

/-- Let `P` be a property that only vertices complete to `A` have. Let `a` be a vertex that is not a
term of the right-sequence `x`, and let `x[i]` be its birth. Then some antipath goes from `a`
through terms of `x` up to `x[i]`, and only its last term does not have the property. -/
theorem IsRightSequence.exists_isTrajectoryPath (hx : IsRightSequence G A C B x) {P : V → Prop}
    (hP : ∀ v, P v → VertexComplete G v A) (hax : a ∉ x) (hi : IsBirth G x a i) :
    ∃ (w : List V) (z : V), IsTrajectoryPath G P x a w z i := by
  obtain ⟨w, hw⟩ := exists_isTrajectory_getElem hx hP i hi.lt_length
  exact ⟨_, hi.isTrajectoryPath hx hP hax (List.getElem?_eq_getElem hi.lt_length) hw⟩

/-- Let `P` be a property that only vertices complete to `A` have. Let `a` be a vertex with this
property that is not a term of the right-sequence `x`, and let `x[i]` be its birth. Then the
trajectory of `a` is an antipath through terms of `x` up to `x[i]`, and only its last term does not
have the property. -/
theorem IsTrajectory.isTrajectoryPath (hx : IsRightSequence G A C B x) {P : V → Prop}
    (hP : ∀ v, P v → VertexComplete G v A) (hax : a ∉ x) (ha : P a) (hi : IsBirth G x a i)
    {w : List V} (hw : IsTrajectory G P x (a :: w)) : ∃ z, IsTrajectoryPath G P x a w z i := by
  obtain ⟨hchain, hlast⟩ := hw
  cases w with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := hlast
    exact absurd ha ((show a = z by simpa using hz) ▸ hPz)
  | cons v w =>
    obtain ⟨⟨-, j, hj, hv⟩, hchain⟩ := List.isChain_cons_cons.mp hchain
    exact hi.isTrajectoryPath hx hP hax (hj.unique hi ▸ hv) ⟨hchain, by simpa using hlast⟩

/-- If the banister `a-R-b` is `b`-optimal and the birth of `a` is `x[i]`, then `b` does not occur
on the trajectory of `a`. Otherwise some banister with right end `b` has a left end of earlier
birth. -/
theorem IsTrajectoryPath.right_end_notMem (hx : IsRightSequence G A C B x) {P : V → Prop}
    {R w : List V} {z : V} (hopt : BOptimalBanister G A C B x a R b i)
    (h : IsTrajectoryPath G P x a w z i) : b ∉ w := by
  intro hb
  obtain ⟨n, r, Q, j, hni, -, hjn, hQ⟩ := hx.exists_optimalBanister (h.mem_take b hb)
    fun y hy => hopt.isBanister.isRightStar.anticomplete y (Or.inl hy)
  exact absurd (hopt.le_birth r Q j hQ.isBanister hQ.isBirth.of_take) (by omega)

/-! ### Examples -/

/-- In the complement of the path `0-1-2`, the list `0, 1, 2` is a trajectory path. -/
example : IsTrajectoryPath (SimpleGraph.pathGraph 3)ᶜ (· = 1) [1, 2] 0 [1, 2] 2 1 :=
  ⟨IsPathFrom.cons (isPathFrom_pair (by decide)) (by decide) (by decide) (by decide), by simp,
    by simp, by simp, by simp⟩

end PaperLib.PerfectGraph
