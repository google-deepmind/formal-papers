/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Mobius
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum

/-!
# Upper-Set Möbius Crosscut Formula and Partition Lattice Specialization

This module develops the minimal-element operator `IncidenceAlgebra.minElems` on finite sets in a
partial order and proves (under standard Lean axioms) Rota's inclusion–exclusion / crosscut formula
for finite upper sets: for any finite upper set `U` in a locally finite bounded join-semilattice `P`
and any commutative ring `𝕜`,
`∑ x ∈ U, mu 𝕜 x ⊤ = ∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id = ⊤),`
`(-1 : 𝕜) ^ (#J + 1)`.

We derive vanishing criteria (when all minimal elements of `U` lie below a proper element `q ≠ ⊤`,
or equivalently when `(minElems U).sup id ≠ ⊤`), exact evaluations for `U = {⊤}` and for
two-minimal-element upper sets with `a ⊔ b = ⊤`, specialize to `Finpartition s` using the lattice
structure from `PaperLib.Order.Partition.Join` and Rota's explicit top-endpoint Möbius formula
`IncidenceAlgebra.mu_top_finpartition`, and exhibit a concrete witness on `Fin 4` where two
complementary 2-block partitions generate an upper set `{π₁, π₂, ⊤}` with Möbius sum `-1`.

## Main definitions

- `IncidenceAlgebra.minElems`: minimal elements of a finite subset of a partial order.

## Main results

- `IncidenceAlgebra.minElems_def`, `IncidenceAlgebra.mem_minElems_iff`,
  `IncidenceAlgebra.minElems_subset`, `IncidenceAlgebra.exists_mem_minElems_le`,
  `IncidenceAlgebra.mem_upperSet_iff_exists_minElems`: membership, inclusion, and upper-set
  generation API for `minElems`.
- `IncidenceAlgebra.sum_mu_top_of_isUpperSet`: upper-set Möbius crosscut formula over any
  commutative ring `𝕜`.
- `IncidenceAlgebra.sum_mu_top_eq_zero_of_forall_minElems_le`,
  `IncidenceAlgebra.sum_mu_top_eq_zero_of_sup_minElems_ne_top`,
  `IncidenceAlgebra.sum_mu_top_eq_one_of_eq_singleton_top`,
  `IncidenceAlgebra.sum_mu_top_eq_neg_one_of_minElems_pair`: vanishing and exact-value corollaries.
- `IncidenceAlgebra.sum_mu_top_finpartition_of_isUpperSet`: specialization to upper sets in the
  partition lattice `Finpartition s`.
- `IncidenceAlgebra.exists_finpartition_upperSet_sum_mu_top_eq_neg_one_fin_four`: concrete
  nontrivial witness on `Fin 4` with `π₁ = {{0, 1}, {2, 3}}`, `π₂ = {{0, 3}, {1, 2}}`,
  `π₁ ⊔ π₂ = ⊤`, and Möbius sum `-1` over `{π₁, π₂, ⊤}`.

## References

- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie und Verw. Gebiete **2** (1964), 340–368,
  `doi:10.1007/bf00531932`.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics **49**, Cambridge University Press, 2012, ISBN `978-1-107-60262-5`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
* Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, *Arithmetic sensitivity of cumulant
  growth in lacunary sums: transcendental versus algebraic ratio limits*, arXiv:2512.15501
  (2025) (source licensed under CC BY 4.0).

## Tags

Möbius function, crosscut theorem, incidence algebra, upper set, partition lattice
-/

public section

open Finset

/-! ### 1. Minimal elements of finite subsets -/

namespace IncidenceAlgebra

section MinElems

variable {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableLE P]

/-- The finset of minimal elements of `U : Finset P`. -/
@[expose]
def minElems (U : Finset P) : Finset P :=
  U.filter fun x ↦ ∀ y ∈ U, y ≤ x → y = x

/-- Definitional unfolding of `IncidenceAlgebra.minElems`. -/
theorem minElems_def (U : Finset P) :
    minElems U = U.filter fun x ↦ ∀ y ∈ U, y ≤ x → y = x := rfl

/-- Membership characterization for `IncidenceAlgebra.minElems`. -/
@[simp, grind =]
theorem mem_minElems_iff {U : Finset P} {x : P} :
    x ∈ minElems U ↔ x ∈ U ∧ ∀ y ∈ U, y ≤ x → y = x :=
  mem_filter

/-- The minimal elements of `U` form a subset of `U`. -/
theorem minElems_subset (U : Finset P) : minElems U ⊆ U :=
  filter_subset _ _

/-- Every element `x ∈ U` of a finite subset `U` of a partial order lies above some minimal element
of `U`. -/
theorem exists_mem_minElems_le {U : Finset P} {x : P} (hx : x ∈ U) :
    ∃ t ∈ minElems U, t ≤ x := by
  obtain ⟨t, ht⟩ := (U.filter (· ≤ x)).exists_minimal ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
  obtain ⟨htU, htx⟩ := mem_filter.mp ht.prop
  exact ⟨t, mem_minElems_iff.mpr ⟨htU, fun y hyU hyt ↦
    ht.eq_of_le (mem_filter.mpr ⟨hyU, hyt.trans htx⟩) hyt⟩, htx⟩

/-- In an upper set `U : Finset P`, membership `x ∈ U` is equivalent to lying above some minimal
element of `U`. -/
theorem mem_upperSet_iff_exists_minElems {U : Finset P}
    (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) {x : P} :
    x ∈ U ↔ ∃ t ∈ minElems U, t ≤ x :=
  ⟨exists_mem_minElems_le, fun ⟨t, ht, htx⟩ ↦ hU t (minElems_subset U ht) x htx⟩

end MinElems

/-! ### 2. Upper-set Möbius crosscut theorem -/

section CrosscutHelpers

private lemma sum_powerset_neg_one_pow_card {α 𝕜 : Type*} [CommRing 𝕜] (S : Finset α) :
    ∑ J ∈ S.powerset, (-1 : 𝕜) ^ #J = if S.Nonempty then 0 else 1 := by
  classical
  have h := Finset.sum_pow_mul_eq_add_pow (-1 : 𝕜) 1 S
  simp only [one_pow, mul_one, neg_add_cancel] at h
  split_ifs with hS
  · simpa [zero_pow hS.card_pos.ne'] using h
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp

private lemma sum_nonempty_powerset_neg_one_pow_card_succ {α 𝕜 : Type*} [CommRing 𝕜]
    (S : Finset α) :
    ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : 𝕜) ^ (#J + 1) =
      if S.Nonempty then 1 else 0 := by
  classical
  have hfilt : S.powerset.filter Finset.Nonempty = S.powerset.erase ∅ := by
    ext J
    simp only [mem_filter, mem_erase, Finset.ne_empty_iff_nonempty]
    exact and_comm
  have hsum : ∑ J ∈ S.powerset.erase ∅, (-1 : 𝕜) ^ #J =
      (∑ J ∈ S.powerset, (-1 : 𝕜) ^ #J) - 1 := by
    rw [Finset.sum_erase_eq_sub (mem_powerset.mpr (empty_subset S)), card_empty, pow_zero]
  have hneg : ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : 𝕜) ^ (#J + 1) =
      -(∑ J ∈ S.powerset.erase ∅, (-1 : 𝕜) ^ #J) := by
    rw [hfilt, ← sum_neg_distrib]
    exact sum_congr rfl fun J _ ↦ by rw [pow_succ, mul_neg_one]
  rw [hneg, hsum, sum_powerset_neg_one_pow_card]
  split_ifs <;> norm_num

private lemma filter_nonempty_sup_le_eq {P : Type*} [SemilatticeSup P] [OrderBot P]
    [DecidableLE P] (M : Finset P) (x : P) :
    (M.powerset.filter fun J ↦ J.Nonempty ∧ J.sup id ≤ x) =
      (M.filter (· ≤ x)).powerset.filter Finset.Nonempty := by
  ext J
  simp only [mem_filter, mem_powerset, Finset.sup_le_iff, id_eq, subset_iff]
  exact ⟨fun ⟨hJM, hne, hsup⟩ ↦ ⟨fun t ht ↦ ⟨hJM ht, hsup t ht⟩, hne⟩,
    fun ⟨hJ, hne⟩ ↦ ⟨fun t ht ↦ (hJ ht).1, hne, fun t ht ↦ (hJ ht).2⟩⟩

private lemma sup_ne_top_of_subset_pair_not_mem {P : Type*} [SemilatticeSup P] [OrderBot P]
    [OrderTop P] [DecidableEq P] {a b : P} (hb : b ≠ ⊤) {J : Finset P} (hJ : J ⊆ {a, b})
    (haJ : a ∉ J) : J.sup id ≠ ⊤ := by
  have hJb : J ⊆ {b} := fun y hy ↦ by
    rcases mem_insert.mp (hJ hy) with rfl | hyb
    · exact (haJ hy).elim
    · exact hyb
  exact fun htop ↦
    hb (top_le_iff.mp (htop ▸ Finset.sup_le fun y hy ↦ (mem_singleton.mp (hJb hy)).le))

end CrosscutHelpers

section Crosscut

variable {P 𝕜 : Type*} [SemilatticeSup P] [OrderBot P] [OrderTop P] [LocallyFiniteOrder P]
  [DecidableEq P] [DecidableLE P] [CommRing 𝕜]

/-- **Upper-set Möbius crosscut theorem**: for any finite upper set `U` in a locally finite bounded
join-semilattice `P` and any commutative ring `𝕜`, the sum of `mu 𝕜 x ⊤` over `x ∈ U` equals the
alternating sum of `(-1)^(#J + 1)` over all nonempty subsets `J ⊆ minElems U` whose join equals
`⊤`. -/
theorem sum_mu_top_of_isUpperSet {U : Finset P} (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) :
    ∑ x ∈ U, mu 𝕜 x ⊤ =
      ∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id = ⊤),
        (-1 : 𝕜) ^ (#J + 1) := by
  -- Step 1: Express the indicator `1_{x ∈ U}` as an alternating sum over nonempty `J ⊆ minElems U`
  -- with `J.sup id ≤ x`.
  have hind : ∀ x : P,
      ∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id ≤ x),
        (-1 : 𝕜) ^ (#J + 1) = if x ∈ U then 1 else 0 := fun x ↦ by
    rw [filter_nonempty_sup_le_eq, sum_nonempty_powerset_neg_one_pow_card_succ]
    refine if_congr ?_ rfl rfl
    rw [mem_upperSet_iff_exists_minElems hU]
    simp [Finset.Nonempty]
  have hsub : ∀ J ∈ (minElems U).powerset.filter Finset.Nonempty,
      ∀ x ∈ Icc (J.sup id) ⊤, x ∈ U := by
    intro J hJ x hx
    obtain ⟨hJM, t, htJ⟩ := mem_filter.mp hJ
    exact hU t (minElems_subset U (mem_powerset.mp hJM htJ)) x
      ((Finset.le_sup (f := id) htJ).trans (mem_Icc.mp hx).1)
  -- Step 2: Substitute the indicator expansion into `∑ x ∈ U, mu 𝕜 x ⊤` and swap summations.
  have hlhs : ∑ x ∈ U, mu 𝕜 x ⊤ =
      ∑ x ∈ U,
        (∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id ≤ x),
          (-1 : 𝕜) ^ (#J + 1)) * mu 𝕜 x ⊤ :=
    sum_congr rfl fun x hx ↦ by rw [hind x, ite_eq_left hx, one_mul]
  rw [hlhs]
  have hswap :
      ∑ x ∈ U,
          (∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id ≤ x),
            (-1 : 𝕜) ^ (#J + 1)) * mu 𝕜 x ⊤ =
      ∑ J ∈ (minElems U).powerset.filter Finset.Nonempty,
        (-1 : 𝕜) ^ (#J + 1) * ∑ x ∈ Icc (J.sup id) ⊤, mu 𝕜 x ⊤ := by
    simp_rw [sum_mul]
    rw [sum_comm' (t' := (minElems U).powerset.filter Finset.Nonempty)
      (s' := fun J ↦ Icc (J.sup id) ⊤) fun x J ↦ by
        simp only [mem_filter, mem_Icc, le_top, and_true]
        refine ⟨fun ⟨_, hJM, hne, hle⟩ ↦ ⟨hle, hJM, hne⟩, fun ⟨hle, hJM, hne⟩ ↦ ?_⟩
        exact ⟨hsub J (mem_filter.mpr ⟨hJM, hne⟩) x (mem_Icc.mpr ⟨hle, le_top⟩), hJM, hne, hle⟩]
    exact sum_congr rfl fun J _ ↦ (mul_sum _ _ _).symm
  -- Step 3: Evaluate the inner interval sum via `sum_Icc_mu_left` and filter to `J.sup id = ⊤`.
  rw [hswap]
  simp_rw [sum_Icc_mu_left]
  rw [← sum_filter_of_ne (p := fun J ↦ J.sup id = ⊤)
    (fun J _ hne ↦ by by_contra h; exact hne (by simp [h]))]
  rw [filter_filter]
  exact sum_congr rfl fun J hJ ↦ by simp [(mem_filter.mp hJ).2.2]

/-- If all minimal elements of an upper set `U` lie below a proper element `q ≠ ⊤`, then
`∑ x ∈ U, mu 𝕜 x ⊤ = 0`. -/
theorem sum_mu_top_eq_zero_of_forall_minElems_le {U : Finset P}
    (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) {q : P} (hq : q ≠ ⊤)
    (hmin : ∀ t ∈ minElems U, t ≤ q) :
    ∑ x ∈ U, mu 𝕜 x ⊤ = 0 := by
  rw [sum_mu_top_of_isUpperSet hU]
  refine sum_eq_zero fun J hJ ↦ ?_
  obtain ⟨hJM, _, htop⟩ := mem_filter.mp hJ
  have hJq : J.sup id ≤ q := Finset.sup_le fun t ht ↦ hmin t (mem_powerset.mp hJM ht)
  exact (hq (top_le_iff.mp (htop ▸ hJq))).elim

/-- If the join of all minimal elements of an upper set `U` is not `⊤`, then
`∑ x ∈ U, mu 𝕜 x ⊤ = 0`. -/
theorem sum_mu_top_eq_zero_of_sup_minElems_ne_top {U : Finset P}
    (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) (hsup : (minElems U).sup id ≠ ⊤) :
    ∑ x ∈ U, mu 𝕜 x ⊤ = 0 :=
  sum_mu_top_eq_zero_of_forall_minElems_le hU hsup fun _ ht ↦ Finset.le_sup (f := id) ht

/-- If an upper set `U` has exactly two distinct non-top minimal elements `a` and `b` whose join
is `⊤`, then `∑ x ∈ U, mu 𝕜 x ⊤ = -1`. -/
theorem sum_mu_top_eq_neg_one_of_minElems_pair {U : Finset P}
    (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) {a b : P} (hmin : minElems U = {a, b})
    (hab : a ≠ b) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hsup : a ⊔ b = ⊤) :
    ∑ x ∈ U, mu 𝕜 x ⊤ = -1 := by
  rw [sum_mu_top_of_isUpperSet hU, hmin]
  have hfilt :
      (({a, b} : Finset P).powerset.filter fun J ↦ J.Nonempty ∧ J.sup id = ⊤) = {{a, b}} := by
    ext J
    simp only [mem_filter, mem_powerset, mem_singleton]
    refine ⟨fun ⟨hJ, _, hJtop⟩ ↦ Subset.antisymm hJ fun x hx ↦ ?_, ?_⟩
    · rcases mem_insert.mp hx with rfl | hx'
      · by_contra haJ
        exact sup_ne_top_of_subset_pair_not_mem hb hJ haJ hJtop
      · obtain rfl := mem_singleton.mp hx'
        by_contra hbJ
        have hJ' : J ⊆ {x, a} := hJ.trans (by rw [Finset.pair_comm])
        exact sup_ne_top_of_subset_pair_not_mem ha hJ' hbJ hJtop
    · rintro rfl
      exact ⟨Subset.rfl, insert_nonempty a {b}, by simp [hsup]⟩
  rw [hfilt, sum_singleton, card_pair hab]
  norm_num

end Crosscut

section SingletonTop

/-- For the singleton upper set `{⊤}`, the Möbius sum `∑ x ∈ {⊤}, mu 𝕜 x ⊤` equals `1`. -/
theorem sum_mu_top_eq_one_of_eq_singleton_top {P 𝕜 : Type*} [PartialOrder P] [OrderTop P]
    [LocallyFiniteOrder P] [DecidableEq P] [AddCommGroup 𝕜] [One 𝕜] {U : Finset P}
    (hU : U = {⊤}) :
    ∑ x ∈ U, mu 𝕜 x ⊤ = 1 := by
  rw [hU, sum_singleton, mu_self]

end SingletonTop

/-! ### 3. Specialization to `Finpartition s` and `Fin 4` witness -/

section FinpartitionCrosscut

variable {α : Type*} [DecidableEq α]

/-- **Upper-set Möbius crosscut formula in the partition lattice**: for a nonempty finite set
`s : Finset α` and an upper set `U : Finset (Finpartition s)`,
`∑ P ∈ U, (-1)^(#P.parts - 1) · (#P.parts - 1)!` equals the alternating sum of `(-1)^(#J + 1)`
over all nonempty subsets `J ⊆ minElems U` with `J.sup id = ⊤`. -/
theorem sum_mu_top_finpartition_of_isUpperSet {s : Finset α} (hs : s.Nonempty)
    {U : Finset (Finpartition s)}
    (hU : ∀ P ∈ U, ∀ Q : Finpartition s, P ≤ Q → Q ∈ U) :
    ∑ P ∈ U, (-1 : ℤ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℤ) =
      ∑ J ∈ (minElems U).powerset.filter (fun J ↦ J.Nonempty ∧ J.sup id = ⊤),
        (-1 : ℤ) ^ (#J + 1) := by
  rw [← sum_mu_top_of_isUpperSet (𝕜 := ℤ) hU]
  exact sum_congr rfl fun P _ ↦ (mu_top_finpartition (𝕜 := ℤ) hs P).symm

private lemma fin4_splitPartition_parts {C D : Finset (Fin 4)}
    (hC : C.Nonempty) (hcomp : (univ : Finset (Fin 4)) \ C = D) (hD : D.Nonempty) :
    (Finpartition.splitPartition (univ : Finset (Fin 4)) C).parts = {C, D} := by
  have h := Finpartition.parts_splitPartition_of_le (a := (univ : Finset (Fin 4))) (b := C)
    (subset_univ _) hC.ne_empty (hcomp ▸ hD).ne_empty
  simpa [hcomp] using h

private lemma fin4_ne_top_of_card_parts_eq_two {P : Finpartition (univ : Finset (Fin 4))}
    (hcard : #P.parts = 2) : P ≠ ⊤ := fun h ↦ by
  have hc : #P.parts = 1 := by
    rw [h, Finpartition.parts_top (univ_nonempty.ne_empty), card_singleton]
  omega

private lemma fin4_le_eq_or_top_of_card_parts_eq_two {P Q : Finpartition (univ : Finset (Fin 4))}
    (hP2 : #P.parts = 2) (hPQ : P ≤ Q) : Q = P ∨ Q = ⊤ := by
  by_cases hlt : P < Q
  · right
    have hcard : #Q.parts < 2 := hP2 ▸ Finpartition.card_parts_lt_of_lt hlt
    have hpos : 0 < #Q.parts := (Q.parts_nonempty univ_nonempty.ne_empty).card_pos
    exact (Finpartition.card_parts_eq_one_iff univ_nonempty.ne_empty).mp (by omega)
  · left
    exact (eq_of_le_of_not_lt hPQ hlt).symm

private lemma fin4_not_le_of_card_parts_eq_two_of_ne {P Q : Finpartition (univ : Finset (Fin 4))}
    (hP2 : #P.parts = 2) (hQ_top : Q ≠ ⊤) (hne : P ≠ Q) : ¬ P ≤ Q := fun h ↦ by
  rcases fin4_le_eq_or_top_of_card_parts_eq_two hP2 h with rfl | rfl
  · exact hne rfl
  · exact hQ_top rfl

/-- Explicit nontrivial witness on `Fin 4`: the two 2-block partitions
`π₁ = {{0, 1}, {2, 3}}` and `π₂ = {{0, 3}, {1, 2}}` satisfy `π₁ ⊔ π₂ = ⊤`, and the upper set
`U = {π₁, π₂, ⊤}` has Möbius sum `∑ P ∈ U, mu ℤ P ⊤ = -1`. -/
theorem exists_finpartition_upperSet_sum_mu_top_eq_neg_one_fin_four :
    ∃ π₁ π₂ : Finpartition (univ : Finset (Fin 4)),
      π₁.parts = {{0, 1}, {2, 3}} ∧
      π₂.parts = {{0, 3}, {1, 2}} ∧
      π₁ ⊔ π₂ = ⊤ ∧
      (∀ P ∈ ({π₁, π₂, ⊤} : Finset (Finpartition (univ : Finset (Fin 4)))),
        ∀ Q : Finpartition (univ : Finset (Fin 4)), P ≤ Q → Q ∈ ({π₁, π₂, ⊤} : Finset _)) ∧
      ∑ P ∈ ({π₁, π₂, ⊤} : Finset (Finpartition (univ : Finset (Fin 4)))), mu ℤ P ⊤ = -1 := by
  let s : Finset (Fin 4) := univ
  let π₁ : Finpartition s := Finpartition.splitPartition s {0, 1}
  let π₂ : Finpartition s := Finpartition.splitPartition s {0, 3}
  have hπ₁_parts : π₁.parts = {{0, 1}, {2, 3}} :=
    fin4_splitPartition_parts ⟨0, by simp⟩ (by decide) ⟨2, by simp⟩
  have hπ₂_parts : π₂.parts = {{0, 3}, {1, 2}} :=
    fin4_splitPartition_parts ⟨0, by simp⟩ (by decide) ⟨1, by simp⟩
  have hπ₁_card : #π₁.parts = 2 := by rw [hπ₁_parts]; decide
  have hπ₂_card : #π₂.parts = 2 := by rw [hπ₂_parts]; decide
  have hπ₁_ne_top : π₁ ≠ ⊤ := fin4_ne_top_of_card_parts_eq_two hπ₁_card
  have hπ₂_ne_top : π₂ ≠ ⊤ := fin4_ne_top_of_card_parts_eq_two hπ₂_card
  have hπ₁_ne_π₂ : π₁ ≠ π₂ := fun h ↦ by
    have hp := congrArg Finpartition.parts h
    rw [hπ₁_parts, hπ₂_parts] at hp
    exact absurd hp (by decide)
  have hsup : π₁ ⊔ π₂ = ⊤ := by
    rcases fin4_le_eq_or_top_of_card_parts_eq_two hπ₁_card (le_sup_left (a := π₁) (b := π₂)) with
      h1 | htop
    · exact ((fin4_not_le_of_card_parts_eq_two_of_ne hπ₂_card hπ₁_ne_top hπ₁_ne_π₂.symm)
        (h1 ▸ le_sup_right (a := π₁) (b := π₂))).elim
    · exact htop
  let U : Finset (Finpartition s) := {π₁, π₂, ⊤}
  have hU : ∀ P ∈ U, ∀ Q : Finpartition s, P ≤ Q → Q ∈ U := by
    intro P hP Q hPQ
    simp only [U, mem_insert, mem_singleton] at hP ⊢
    rcases hP with rfl | rfl | rfl
    · rcases fin4_le_eq_or_top_of_card_parts_eq_two hπ₁_card hPQ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rcases fin4_le_eq_or_top_of_card_parts_eq_two hπ₂_card hPQ with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (top_le_iff.mp hPQ))
  have hnot_le₁₂ : ¬ π₁ ≤ π₂ :=
    fin4_not_le_of_card_parts_eq_two_of_ne hπ₁_card hπ₂_ne_top hπ₁_ne_π₂
  have hnot_le₂₁ : ¬ π₂ ≤ π₁ :=
    fin4_not_le_of_card_parts_eq_two_of_ne hπ₂_card hπ₁_ne_top hπ₁_ne_π₂.symm
  have hmin : minElems U = {π₁, π₂} := by
    ext P
    simp only [mem_minElems_iff, U, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hP⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hπ₁_ne_top (hP π₁ (Or.inl rfl) le_top)).elim
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        rintro Q (rfl | rfl | rfl) hQ
        · rfl
        · exact (hnot_le₂₁ hQ).elim
        · exact (hπ₁_ne_top (top_le_iff.mp hQ)).elim
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro Q (rfl | rfl | rfl) hQ
        · exact (hnot_le₁₂ hQ).elim
        · rfl
        · exact (hπ₂_ne_top (top_le_iff.mp hQ)).elim
  have hsum : ∑ P ∈ U, mu ℤ P ⊤ = -1 :=
    sum_mu_top_eq_neg_one_of_minElems_pair hU hmin hπ₁_ne_π₂ hπ₁_ne_top hπ₂_ne_top hsup
  exact ⟨π₁, π₂, hπ₁_parts, hπ₂_parts, hsup, hU, hsum⟩

end FinpartitionCrosscut

end IncidenceAlgebra
