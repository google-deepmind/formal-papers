/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Ehresmann--Björner--Brenti Tableau Criterion and Grassmannian Coset Representatives

This module develops the column (Gale) partial order, permutation rank matrices, the
Ehresmann--Björner--Brenti tableau criterion for the strong Bruhat order on the symmetric group
`Equiv.Perm (Fin n)` equipped with its type-`A` Coxeter system `TauCeti.permCoxeterSystem n`, and
the order-isomorphic bijection between `k`-element subsets of `Fin n` and minimal coset
representatives of maximal (Grassmannian) standard parabolic subgroups.

## Main definitions

* `Equiv.Perm.rankCount`: threshold count of elements of `I : Finset (Fin n)` strictly below `m`.
* `Equiv.Perm.sortedGet`: `r`-th smallest element of `I : Finset (Fin n)`.
* `Equiv.Perm.ColLE`, `Equiv.Perm.colPartialOrder`: the column (Gale) partial order on
  equicardinal subsets of `Fin n`.
* `Equiv.Perm.prefixImage`, `Equiv.Perm.rankMatrix`: prefix images and rank matrix entries
  `rankMatrix w k m` of a permutation `w : Equiv.Perm (Fin n)`.
* `Equiv.Perm.grassmannianGenSet`, `Equiv.Perm.grassmannianPerm`: parabolic generator set and
  Grassmannian permutation attached to `I : Finset (Fin n)`.

## Main results

* `Equiv.Perm.sortedGet_val_lt_iff_le_rankCount`, `Equiv.Perm.colLE_iff_rankCount`,
  `Equiv.Perm.rankCount_add_compl`: threshold-count characterization and complement law for
  `ColLE`.
* `Equiv.Perm.rankMatrix_mul_transposition_of_ne`,
  `Equiv.Perm.rankMatrix_mul_transposition_of_lt`, `Equiv.Perm.rankMatrix_of_lt_strandSucc`,
  `Equiv.Perm.rankMatrix_mul_swap_le`: rank-matrix recursion under adjacent transpositions and
  monotonicity under order-increasing swaps.
* `CoxeterSystem.isReflection_permCoxeterSystem_iff`,
  `CoxeterSystem.length_lt_mul_swap_perm_iff`,
  `CoxeterSystem.bruhatStep_perm_iff_exists_mul_swap`,
  `CoxeterSystem.bruhatLE_perm_iff_rankMatrix`, `CoxeterSystem.bruhatLE_perm_iff_colLE`:
  characterization of reflections, Bruhat edges, and the tableau criterion for strong Bruhat order
  on `Equiv.Perm (Fin n)` in both rank-matrix and sorted-column forms.
* `Equiv.Perm.isMinimalCosetRep_grassmannian_iff`,
  `Equiv.Perm.rankMatrix_grassmannianPerm`, `Equiv.Perm.grassmannianPerm_bruhatLE_iff`,
  `Equiv.Perm.mem_parabolic_grassmannianGenSet_iff`: characterization of Grassmannian minimal
  coset representatives, closed-form rank matrix, order isomorphism with `ColLE`, and
  setwise-stabilizer description of the maximal parabolic subgroup $S_k \times S_{n-k} \le S_n$.

## References

* C. Ehresmann, *Sur la topologie de certains espaces homogènes*, Ann. of Math. (2) **35** (1934),
  396--443.
* A. Björner and F. Brenti, *An improved tableau criterion for Bruhat order*, Electron. J. Combin.
  **3** (1996), no. 1, Research Paper 22, `doi:10.37236/1246`.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, Sections 2.1, 2.4, and 2.6, `ISBN 978-3-540-44238-7`.
* Aritra Bhattacharya, *The monomial expansion formula for Hall-Littlewood $P$-polynomials*,
  arXiv:2407.14652 (2024) (source licensed under CC BY 4.0).
-/

public section

open TauCeti TauCeti.BraidGroup

/-! ### Prefix-image sorted columns and column partial order -/

namespace Equiv.Perm

section ColumnOrder

variable {n : ℕ}

/-- The number of elements of `I : Finset (Fin n)` strictly less than `m : ℕ`. -/
def rankCount (I : Finset (Fin n)) (m : ℕ) : ℕ :=
  (I.filter fun x : Fin n ↦ x.val < m).card

/-- Definitional unfolding of `rankCount`. -/
theorem rankCount_def (I : Finset (Fin n)) (m : ℕ) :
    rankCount I m = (I.filter fun x : Fin n ↦ x.val < m).card :=
  (rfl)

@[simp]
theorem rankCount_zero (I : Finset (Fin n)) : rankCount I 0 = 0 := by
  simp [rankCount_def]

/-- Every element of `I` lies below `m` once `n ≤ m`, so `rankCount I m = I.card`. -/
theorem rankCount_eq_card_of_le (I : Finset (Fin n)) {m : ℕ} (hm : n ≤ m) :
    rankCount I m = I.card := by
  rw [rankCount_def, Finset.filter_true_of_mem fun x _ ↦ lt_of_lt_of_le x.isLt hm]

/-- The threshold count `rankCount I m` never exceeds the cardinality of `I`. -/
theorem rankCount_le_card (I : Finset (Fin n)) (m : ℕ) : rankCount I m ≤ I.card :=
  Finset.card_filter_le _ _

/-- The threshold count `rankCount I m` is monotone in `m`. -/
theorem rankCount_mono (I : Finset (Fin n)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    rankCount I m₁ ≤ rankCount I m₂ := by
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

/-- The threshold counts of a subset `I` and its complement sum to `min m n`. -/
theorem rankCount_add_compl (I : Finset (Fin n)) (m : ℕ) :
    rankCount I m + rankCount Iᶜ m = min m n := by
  rw [rankCount_def, rankCount_def, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union,
    Finset.union_compl, min_comm, ← (1 : Perm (Fin n)).card_filter_val_lt (m := m)]
  congr 1

/-- The `r`-th smallest element of `I : Finset (Fin n)`, obtained from `Finset.orderEmbOfFin`. -/
def sortedGet (I : Finset (Fin n)) (r : Fin I.card) : Fin n :=
  I.orderEmbOfFin rfl r

/-- Definitional unfolding of `sortedGet`. -/
theorem sortedGet_def (I : Finset (Fin n)) (r : Fin I.card) :
    sortedGet I r = I.orderEmbOfFin rfl r :=
  (rfl)

/-- The sorted enumeration `sortedGet I` is strictly increasing. -/
theorem sortedGet_strictMono (I : Finset (Fin n)) : StrictMono (sortedGet I) :=
  (I.orderEmbOfFin rfl).strictMono

/-- Every value of `sortedGet I` belongs to `I`. -/
theorem sortedGet_mem (I : Finset (Fin n)) (r : Fin I.card) : sortedGet I r ∈ I :=
  I.orderEmbOfFin_mem rfl r

@[simp]
theorem sortedGet_lt_iff (I : Finset (Fin n)) (r₁ r₂ : Fin I.card) :
    sortedGet I r₁ < sortedGet I r₂ ↔ r₁ < r₂ :=
  (I.orderEmbOfFin rfl).lt_iff_lt

@[simp]
theorem sortedGet_le_iff (I : Finset (Fin n)) (r₁ r₂ : Fin I.card) :
    sortedGet I r₁ ≤ sortedGet I r₂ ↔ r₁ ≤ r₂ :=
  (I.orderEmbOfFin rfl).le_iff_le

/-- The `r`-th smallest element of `I` is strictly less than `m` if and only if at least `r + 1`
elements of `I` are strictly less than `m`. -/
theorem sortedGet_val_lt_iff_le_rankCount (I : Finset (Fin n)) (r : Fin I.card) (m : ℕ) :
    (sortedGet I r).val < m ↔ r.val + 1 ≤ rankCount I m := by
  have hcard : rankCount I m =
      (Finset.univ.filter fun j : Fin I.card ↦ (sortedGet I j).val < m).card := by
    rw [rankCount_def]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ I rfl]
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard]
  constructor
  · intro hlt
    have hsub : Finset.Iic r ⊆ Finset.univ.filter fun j : Fin I.card ↦ (sortedGet I j).val < m := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        lt_of_le_of_lt ((sortedGet_le_iff I j r).mpr (Finset.mem_Iic.mp hj)) hlt⟩
    calc r.val + 1 = (Finset.Iic r).card := by rw [Fin.card_Iic]
      _ ≤ _ := Finset.card_le_card hsub
  · intro hle
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun j : Fin I.card ↦ (sortedGet I j).val < m) ⊆
        Finset.Iio r := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio, ← sortedGet_lt_iff I j r]
      exact Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hnot)
    have hle' := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle'
    omega

/-- The **column (Gale) partial order** on equicardinal subsets of `Fin n`: `ColLE I J` holds
when `I` and `J` have the same cardinality and the `r`-th smallest element of `I` is at most the
`r`-th smallest element of `J` for every `r`. -/
def ColLE (I J : Finset (Fin n)) : Prop :=
  ∃ h : I.card = J.card, ∀ r : Fin I.card, I.orderEmbOfFin rfl r ≤ J.orderEmbOfFin h.symm r

/-- Definitional unfolding of `ColLE`. -/
theorem colLE_def (I J : Finset (Fin n)) :
    ColLE I J ↔
      ∃ h : I.card = J.card,
        ∀ r : Fin I.card, I.orderEmbOfFin rfl r ≤ J.orderEmbOfFin h.symm r :=
  Iff.rfl

/-- Subsets comparable under `ColLE` have equal cardinality. -/
theorem ColLE.card_eq {I J : Finset (Fin n)} (h : ColLE I J) : I.card = J.card :=
  h.1

private theorem orderEmbOfFin_cast_eq (S : Finset (Fin n)) {k₁ k₂ : ℕ}
    (h₁ : S.card = k₁) (h₂ : S.card = k₂) (r : Fin k₁) :
    S.orderEmbOfFin h₁ r = S.orderEmbOfFin h₂ (r.cast (h₁.symm.trans h₂)) := by
  subst h₁; subst h₂; rfl

/-- On equicardinal subsets `I` and `J`, `ColLE I J` is the pointwise comparison of `sortedGet`. -/
theorem colLE_iff_sortedGet {I J : Finset (Fin n)} (hcard : I.card = J.card) :
    ColLE I J ↔ ∀ r : Fin I.card, sortedGet I r ≤ sortedGet J (r.cast hcard) := by
  rw [colLE_def]
  constructor
  · rintro ⟨_, h⟩ r
    simpa only [sortedGet_def, orderEmbOfFin_cast_eq J hcard.symm rfl r] using h r
  · intro h
    refine ⟨hcard, fun r ↦ ?_⟩
    simpa only [sortedGet_def, orderEmbOfFin_cast_eq J hcard.symm rfl r] using h r

/-- **Rank-count characterization of the column order**: for equicardinal subsets `I, J ⊆ Fin n`,
`ColLE I J` holds if and only if `rankCount J m ≤ rankCount I m` for every `m : ℕ`. -/
theorem colLE_iff_rankCount {I J : Finset (Fin n)} (hcard : I.card = J.card) :
    ColLE I J ↔ ∀ m : ℕ, rankCount J m ≤ rankCount I m := by
  rw [colLE_iff_sortedGet hcard]
  constructor
  · intro h m
    set c := rankCount J m
    rcases Nat.eq_zero_or_pos c with hc | hc
    · omega
    · have hcle : c ≤ I.card := hcard ▸ rankCount_le_card J m
      let r : Fin I.card := ⟨c - 1, by omega⟩
      have hJr : (sortedGet J (r.cast hcard)).val < m :=
        (sortedGet_val_lt_iff_le_rankCount J (r.cast hcard) m).mpr (by dsimp [r]; omega)
      have hIr : (sortedGet I r).val < m := lt_of_le_of_lt (h r) hJr
      have hle := (sortedGet_val_lt_iff_le_rankCount I r m).mp hIr
      dsimp [r] at hle
      omega
  · intro h r
    have hJr : (sortedGet J (r.cast hcard)).val < (sortedGet J (r.cast hcard)).val + 1 :=
      Nat.lt_succ_self _
    have hle := (sortedGet_val_lt_iff_le_rankCount J (r.cast hcard) _).mp hJr
    have hIr := (sortedGet_val_lt_iff_le_rankCount I r _).mpr (hle.trans (h _))
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hIr)

/-- The column order `ColLE` is reflexive. -/
@[refl]
theorem colLE_refl (I : Finset (Fin n)) : ColLE I I :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- The column order `ColLE` is transitive. -/
@[trans]
theorem ColLE.trans {I J K : Finset (Fin n)} (hIJ : ColLE I J) (hJK : ColLE J K) :
    ColLE I K := by
  have h1 := hIJ.card_eq
  have h2 := hJK.card_eq
  rw [colLE_iff_rankCount (h1.trans h2)]
  intro m
  exact ((colLE_iff_rankCount h2).mp hJK m).trans ((colLE_iff_rankCount h1).mp hIJ m)

/-- The column order `ColLE` is antisymmetric. -/
theorem ColLE.antisymm {I J : Finset (Fin n)} (hIJ : ColLE I J) (hJI : ColLE J I) : I = J := by
  have hcard := hIJ.card_eq
  have h1 := (colLE_iff_sortedGet hcard).mp hIJ
  have h2 := (colLE_iff_sortedGet hcard.symm).mp hJI
  have heq : I.orderEmbOfFin rfl = J.orderEmbOfFin hcard.symm := by
    ext r
    have hge : sortedGet J (r.cast hcard) ≤ sortedGet I r := by
      simpa using h2 (r.cast hcard)
    have hle' : sortedGet I r = sortedGet J (r.cast hcard) := le_antisymm (h1 r) hge
    simpa only [sortedGet_def, orderEmbOfFin_cast_eq J hcard.symm rfl r] using
      congrArg Fin.val hle'
  rw [← Finset.map_orderEmbOfFin_univ I rfl, ← Finset.map_orderEmbOfFin_univ J hcard.symm, heq]

/-- The column partial order on `k`-element subsets of `Fin n`, packaged as a `PartialOrder`
value rather than a global instance. -/
@[instance_reducible]
def colPartialOrder (n k : ℕ) : PartialOrder {I : Finset (Fin n) // I.card = k} where
  le I J := ColLE I.val J.val
  lt I J := ColLE I.val J.val ∧ ¬ ColLE J.val I.val
  le_refl I := colLE_refl I.val
  le_trans _ _ _ := ColLE.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := Subtype.ext (h₁.antisymm h₂)

@[simp]
theorem colPartialOrder_le (n k : ℕ) (I J : {S : Finset (Fin n) // S.card = k}) :
    (colPartialOrder n k).le I J ↔ ColLE I.val J.val :=
  Iff.rfl

end ColumnOrder

/-! ### Permutation rank matrix and prefix sets -/

section RankMatrix

variable {n : ℕ}

/-- The image of the initial segment `{a : Fin n | a < k}` under a permutation `w`. -/
def prefixImage (w : Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ a.val < k).image w

/-- Definitional unfolding of `prefixImage`. -/
theorem prefixImage_def (w : Perm (Fin n)) (k : ℕ) :
    prefixImage w k = (Finset.univ.filter fun a : Fin n ↦ a.val < k).image w :=
  (rfl)

/-- Membership in `prefixImage w k` characterizes elements with preimage index below `k`. -/
theorem mem_prefixImage {w : Perm (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ prefixImage w k ↔ (w⁻¹ x).val < k := by
  rw [prefixImage_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using (Finset.mem_filter.mp ha).2
  · intro hx
    exact ⟨w⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, by simp⟩

@[simp]
theorem card_prefixImage (w : Perm (Fin n)) (k : ℕ) : (prefixImage w k).card = min k n := by
  rw [prefixImage_def, Finset.card_image_of_injective _ w.injective, min_comm,
    ← (1 : Perm (Fin n)).card_filter_val_lt (m := k)]
  congr 1

@[simp]
theorem prefixImage_zero (w : Perm (Fin n)) : prefixImage w 0 = ∅ := by
  simp [prefixImage_def]

/-- Once `n ≤ k`, the prefix image of `w` is all of `Fin n`. -/
theorem prefixImage_of_le (w : Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    prefixImage w k = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true, mem_prefixImage]
  exact lt_of_lt_of_le (w⁻¹ x).isLt hk

/-- The **permutation rank matrix** entry `rankMatrix w k m` counts positions `a < k` whose
image `w a` satisfies `w a < m`. -/
def rankMatrix (w : Perm (Fin n)) (k m : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n ↦ a.val < k ∧ (w a).val < m).card

/-- Definitional unfolding of `rankMatrix`. -/
theorem rankMatrix_def (w : Perm (Fin n)) (k m : ℕ) :
    rankMatrix w k m = (Finset.univ.filter fun a : Fin n ↦ a.val < k ∧ (w a).val < m).card :=
  (rfl)

@[simp]
theorem rankCount_prefixImage (w : Perm (Fin n)) (k m : ℕ) :
    rankCount (prefixImage w k) m = rankMatrix w k m := by
  rw [rankCount_def, prefixImage_def, Finset.filter_image,
    Finset.card_image_of_injective _ w.injective, rankMatrix_def, Finset.filter_filter]

@[simp]
theorem rankMatrix_zero_left (w : Perm (Fin n)) (m : ℕ) : rankMatrix w 0 m = 0 := by
  simp [rankMatrix_def]

@[simp]
theorem rankMatrix_zero_right (w : Perm (Fin n)) (k : ℕ) : rankMatrix w k 0 = 0 := by
  simp [rankMatrix_def]

/-- Truncating the row index `k` at `n` does not change `rankMatrix w k m`. -/
theorem rankMatrix_min_left (w : Perm (Fin n)) (k m : ℕ) :
    rankMatrix w k m = rankMatrix w (min k n) m := by
  rw [rankMatrix_def, rankMatrix_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The rank matrix of the identity permutation is `(k, m) ↦ min (min k m) n`. -/
theorem rankMatrix_one (k m : ℕ) :
    rankMatrix (1 : Perm (Fin n)) k m = min (min k m) n := by
  rw [rankMatrix_def, min_comm, ← (1 : Perm (Fin n)).card_filter_val_lt (m := min k m)]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, one_apply, lt_min_iff]

/-- Advancing the prefix cutoff by one step adds `1` if `(w ⟨k, hk⟩).1 < m` and `0` otherwise. -/
theorem rankMatrix_succ (w : Perm (Fin n)) {k : ℕ} (hk : k < n) (m : ℕ) :
    rankMatrix w (k + 1) m = rankMatrix w k m + if (w ⟨k, hk⟩).val < m then 1 else 0 := by
  rw [rankMatrix_def, rankMatrix_def]
  have hset : (Finset.univ.filter fun a : Fin n ↦ a.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun a : Fin n ↦ a.val < k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hfilter : ∀ t : ℕ, (Finset.univ.filter fun a : Fin n ↦ a.val < t ∧ (w a).val < m) =
      (Finset.univ.filter fun a : Fin n ↦ a.val < t).filter fun a ↦ (w a).val < m := fun _ ↦ by
    rw [Finset.filter_filter]
  rw [hfilter (k + 1), hfilter k, hset, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rw [add_zero]

private theorem rankMatrix_mul_swap_eq (u : Perm (Fin n)) {a b : Fin n} {k m : ℕ}
    (hlt : ∀ x : Fin n, (Equiv.swap a b x).val < k ↔ x.val < k) :
    rankMatrix (u * Equiv.swap a b) k m = rankMatrix u k m := by
  rw [rankMatrix_def, rankMatrix_def]
  refine Finset.card_bij (fun x _ ↦ Equiv.swap a b x)
    (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun y hy ↦ ⟨Equiv.swap a b y, ?_, Equiv.swap_apply_self a b y⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (hlt x).mpr hx.2.1, hx.2.2⟩
  · rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, (hlt y).mpr hy.2.1, ?_⟩
    rw [mul_apply, Equiv.swap_apply_self]
    exact hy.2.2

/-- Right multiplication by `transposition i` preserves `rankMatrix w k m` whenever `k ≠ i + 1`. -/
theorem rankMatrix_mul_transposition_of_ne (w : Perm (Fin n)) (i : Fin (n - 1)) {k : ℕ}
    (hk : k ≠ i.val + 1) (m : ℕ) :
    rankMatrix (w * transposition i) k m = rankMatrix w k m := by
  rw [transposition_eq_swap]
  refine rankMatrix_mul_swap_eq w fun a ↦ ?_
  rw [← transposition_eq_swap, val_transposition_apply]
  split_ifs <;> omega

/-- Right-descent rank-matrix formula: if `w (strandSucc i) < w (strand i)`, then row `i + 1` of
`rankMatrix (w * transposition i)` is `min (rankMatrix w i m + 1) (rankMatrix w (i + 2) m)`. -/
theorem rankMatrix_mul_transposition_of_lt (w : Perm (Fin n)) (i : Fin (n - 1))
    (h : w (strandSucc i) < w (strand i)) (m : ℕ) :
    rankMatrix (w * transposition i) (i.val + 1) m =
      min (rankMatrix w i.val m + 1) (rankMatrix w (i.val + 2) m) := by
  have hi1 : i.val < n := by omega
  have hi2 : i.val + 1 < n := by omega
  have hprev : rankMatrix (w * transposition i) i.val m = rankMatrix w i.val m :=
    rankMatrix_mul_transposition_of_ne w i (by omega) m
  have h1 := rankMatrix_succ (w * transposition i) hi1 m
  have h2 := rankMatrix_succ w hi1 m
  have h3 := rankMatrix_succ w hi2 m
  have hs1 : (⟨i.val, hi1⟩ : Fin n) = strand i := Fin.ext (by simp)
  have hs2 : (⟨i.val + 1, hi2⟩ : Fin n) = strandSucc i := Fin.ext (by simp)
  rw [hprev, hs1, mul_apply, transposition_apply_strand] at h1
  rw [hs1] at h2
  rw [hs2, h2] at h3
  rw [h1, h3]
  have : (w (strandSucc i)).val < (w (strand i)).val := h
  split_ifs <;> omega

/-- Right-ascent rank-matrix formula: if `w (strand i) < w (strandSucc i)`, then row `i + 1` of
`rankMatrix w` is `min (rankMatrix w i m + 1) (rankMatrix w (i + 2) m)`. -/
theorem rankMatrix_of_lt_strandSucc (w : Perm (Fin n)) (i : Fin (n - 1))
    (h : w (strand i) < w (strandSucc i)) (m : ℕ) :
    rankMatrix w (i.val + 1) m =
      min (rankMatrix w i.val m + 1) (rankMatrix w (i.val + 2) m) := by
  have h' := rankMatrix_mul_transposition_of_lt (w * transposition i) i (by simpa using h) m
  rw [mul_transposition_mul_self] at h'
  rw [rankMatrix_mul_transposition_of_ne w i (by omega) m,
    rankMatrix_mul_transposition_of_ne w i (by omega) m] at h'
  exact h'

/-- Multiplying on the right by an order-increasing transposition `Equiv.swap a b` (`a < b`,
`u a < u b`) does not increase any entry of the rank matrix. -/
theorem rankMatrix_mul_swap_le {u : Perm (Fin n)} {a b : Fin n} (hab : a < b) (hu : u a < u b)
    (k m : ℕ) :
    rankMatrix (u * Equiv.swap a b) k m ≤ rankMatrix u k m := by
  rcases le_or_gt k a.val with hka | hak
  · refine le_of_eq (rankMatrix_mul_swap_eq u fun x ↦ ?_)
    rw [Equiv.swap_apply_def]
    have : a.val < b.val := hab
    split_ifs <;> omega
  · rcases lt_or_ge b.val k with hbk | hkb
    · refine le_of_eq (rankMatrix_mul_swap_eq u fun x ↦ ?_)
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · rw [rankMatrix_def, rankMatrix_def]
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, hx.2.1, ?_⟩
      have hxm := hx.2.2
      rw [mul_apply] at hxm
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left] at hxm
        exact lt_trans hu hxm
      · have hxb : x ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
        rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hxm

end RankMatrix

end Equiv.Perm

/-! ### Tableau criterion for strong Bruhat order -/

namespace CoxeterSystem

section TableauCriterion

variable {n : ℕ}

private theorem conj_swap_eq (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    w * Equiv.swap a b * w⁻¹ = Equiv.swap (w a) (w b) := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- The reflections of `TauCeti.permCoxeterSystem n` are precisely the transpositions
`Equiv.swap x y` with `x < y`. -/
theorem isReflection_permCoxeterSystem_iff {t : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).IsReflection t ↔ ∃ x y : Fin n, x < y ∧ t = Equiv.swap x y := by
  constructor
  · rintro ⟨w, k, rfl⟩
    rw [permCoxeterSystem_simple, transposition_eq_swap, conj_swap_eq]
    rcases (w.injective.ne (strand_ne_strandSucc k)).lt_or_gt with h | h
    · exact ⟨w (strand k), w (strandSucc k), h, rfl⟩
    · exact ⟨w (strandSucc k), w (strand k), h, Equiv.swap_comm _ _⟩
  · rintro ⟨x, y, hxy, rfl⟩
    let k : Fin (n - 1) := ⟨x.val, by have := y.isLt; have : x.val < y.val := hxy; omega⟩
    have hkx : strand k = x := Fin.ext (by simp [k])
    let σ : Equiv.Perm (Fin n) := Equiv.swap (strandSucc k) y
    have hσx : σ (strand k) = x := by
      rw [hkx]
      refine Equiv.swap_apply_of_ne_of_ne ?_ hxy.ne
      exact fun h ↦ by have := congrArg Fin.val h; simp [k] at this
    have hσy : σ (strandSucc k) = y := Equiv.swap_apply_left _ _
    refine ⟨σ, k, ?_⟩
    rw [permCoxeterSystem_simple, transposition_eq_swap, conj_swap_eq, hσx, hσy]

private theorem length_lt_mul_swap_of_lt {u : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : a < b) (hu : u a < u b) :
    (permCoxeterSystem n).length u < (permCoxeterSystem n).length (u * Equiv.swap a b) := by
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion]
  set s : Equiv.Perm (Fin n) := Equiv.swap a b
  set w : Equiv.Perm (Fin n) := u * s
  set S₁ : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1
  set S₂ : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1
  -- Step 1: Exhibit `(a, b)` as a new inversion of `w = u * swap a b`.
  have hab_mem : (a, b) ∈ S₂ := by
    rw [Finset.mem_filter]
    simp [w, s, hab, hu]
  -- Step 2: Construct an involution `f` mapping `Inv(u)` into `Inv(w) \ {(a, b)}`.
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if p.1 < a ∧ (p.2 = a ∨ p.2 = b) then (p.1, s p.2)
    else if (p.1 = a ∨ p.1 = b) ∧ b < p.2 then (s p.1, p.2)
    else p
  have hf_maps : ∀ p ∈ S₁, f p ∈ S₂.erase (a, b) := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hxy, huyx⟩ := hp
    have hnotab : ¬ (x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩; exact lt_asymm hu huyx
    rw [Finset.mem_erase, Finset.mem_filter]
    by_cases h1 : x < a ∧ (y = a ∨ y = b)
    · have hfx : f (x, y) = (x, s y) := by simp [f, h1]
      rw [hfx]
      refine ⟨fun h ↦ h1.1.ne (congrArg Prod.fst h), Finset.mem_univ _, ?_, ?_⟩
      · rcases h1.2 with rfl | rfl
        · simpa [s] using h1.1.trans hab
        · simpa [s] using h1.1
      · have hxs : Equiv.swap a b x = x :=
          Equiv.swap_apply_of_ne_of_ne h1.1.ne (h1.1.trans hab).ne
        simp only [w, Equiv.Perm.mul_apply, s, Equiv.swap_apply_self, hxs]
        exact huyx
    · by_cases h2 : (x = a ∨ x = b) ∧ b < y
      · have hfx : f (x, y) = (s x, y) := by simp [f, h1, h2]
        rw [hfx]
        refine ⟨fun h ↦ h2.2.ne' (congrArg Prod.snd h), Finset.mem_univ _, ?_, ?_⟩
        · rcases h2.1 with rfl | rfl
          · simpa [s] using h2.2
          · simpa [s] using hab.trans h2.2
        · have hys : Equiv.swap a b y = y :=
            Equiv.swap_apply_of_ne_of_ne (hab.trans h2.2).ne' h2.2.ne'
          simp only [w, Equiv.Perm.mul_apply, s, Equiv.swap_apply_self, hys]
          exact huyx
      · have hfx : f (x, y) = (x, y) := by simp [f, h1, h2]
        rw [hfx]
        refine ⟨fun h ↦ hnotab (Prod.mk.inj h), Finset.mem_univ _, hxy, ?_⟩
        simp only [w, Equiv.Perm.mul_apply, s]
        by_cases hxa : x = a
        · subst hxa
          have hyb : y ≠ b := fun h ↦ hnotab ⟨rfl, h⟩
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.ne' hyb]
          exact huyx.trans hu
        · by_cases hxb : x = b
          · subst hxb
            exact absurd ⟨Or.inr rfl, hxy⟩ h2
          · by_cases hya : y = a
            · subst hya
              exact absurd ⟨hxy, Or.inl rfl⟩ h1
            · by_cases hyb : y = b
              · subst hyb
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb]
                exact hu.trans huyx
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
                exact huyx
  -- Step 3: Check `f` is an involution on `S₁`, hence injective, and compare cardinalities.
  have hf_inv : ∀ p ∈ S₁, f (f p) = p := by
    intro ⟨x, y⟩ _
    by_cases h1 : x < a ∧ (y = a ∨ y = b)
    · have hfx : f (x, y) = (x, s y) := by simp [f, h1]
      have h1' : x < a ∧ (s y = a ∨ s y = b) := ⟨h1.1, by rcases h1.2 with rfl | rfl <;> simp [s]⟩
      rw [hfx]
      simp [f, h1', s]
    · by_cases h2 : (x = a ∨ x = b) ∧ b < y
      · have hfx : f (x, y) = (s x, y) := by simp [f, h1, h2]
        have h1' : ¬ (s x < a ∧ (y = a ∨ y = b)) := fun h ↦ by
          rcases h.2 with rfl | rfl
          · exact lt_asymm hab h2.2
          · exact lt_irrefl _ h2.2
        have h2' : (s x = a ∨ s x = b) ∧ b < y :=
          ⟨by rcases h2.1 with rfl | rfl <;> simp [s], h2.2⟩
        rw [hfx]
        simp [f, h1', h2', s]
      · have hfx : f (x, y) = (x, y) := by simp [f, h1, h2]
        rw [hfx, hfx]
  have hle : S₁.card ≤ (S₂.erase (a, b)).card :=
    Finset.card_le_card_of_injOn f hf_maps fun p hp q hq hEq ↦ by
      rw [← hf_inv p hp, ← hf_inv q hq, hEq]
  have hcard_erase := Finset.card_erase_add_one hab_mem
  omega

/-- Right multiplication of a permutation `u` by `Equiv.swap a b` (`a < b`) increases its Coxeter
length if and only if `u a < u b`. -/
theorem length_lt_mul_swap_perm_iff {u : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a < b) :
    (permCoxeterSystem n).length u < (permCoxeterSystem n).length (u * Equiv.swap a b) ↔
      u a < u b := by
  refine ⟨fun hlt ↦ ?_, length_lt_mul_swap_of_lt hab⟩
  rcases (u.injective.ne hab.ne).lt_or_gt with hu | hu
  · exact hu
  · exfalso
    have hgt := length_lt_mul_swap_of_lt (u := u * Equiv.swap a b) hab (by simpa using hu)
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at hgt
    omega

/-- A Bruhat edge `u → w` in `TauCeti.permCoxeterSystem n` is right multiplication by an
order-increasing transposition `Equiv.swap a b` (`a < b` and `u a < u b`). -/
theorem bruhatStep_perm_iff_exists_mul_swap {u w : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).BruhatStep u w ↔
      ∃ a b : Fin n, a < b ∧ u a < u b ∧ w = u * Equiv.swap a b := by
  rw [bruhatStep_iff]
  constructor
  · rintro ⟨t, ht, rfl, hlt⟩
    obtain ⟨a, b, hab, hs⟩ := isReflection_permCoxeterSystem_iff.mp
      (by simpa using ht.conj u⁻¹ : (permCoxeterSystem n).IsReflection (u⁻¹ * t * u))
    have heq : t * u = u * Equiv.swap a b := by rw [← hs]; group
    rw [heq] at hlt
    exact ⟨a, b, hab, (length_lt_mul_swap_perm_iff hab).mp hlt, heq⟩
  · rintro ⟨a, b, hab, hu, rfl⟩
    refine ⟨u * Equiv.swap a b * u⁻¹,
      (isReflection_permCoxeterSystem_iff.mpr ⟨a, b, hab, rfl⟩).conj u,
      by group, (length_lt_mul_swap_perm_iff hab).mpr hu⟩

private theorem eq_one_of_forall_val_le {u : Equiv.Perm (Fin n)} (h : ∀ a : Fin n, (u a).val ≤
    a.val) :
    u = 1 := by
  suffices H : ∀ m : ℕ, ∀ hm : m < n, u ⟨m, hm⟩ = ⟨m, hm⟩ by
    ext a
    exact congrArg Fin.val (H a.val a.isLt)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hle := h ⟨m, hm⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hfix : u (u ⟨m, hm⟩) = u ⟨m, hm⟩ := ih (u ⟨m, hm⟩).val hlt (u ⟨m, hm⟩).isLt
      have hinj := u.injective hfix
      have := congrArg Fin.val hinj
      omega
    · exact Fin.ext heq

private theorem bruhatLE_of_rankMatrix_le :
    ∀ d : ℕ, ∀ u v : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length v = d →
      (∀ k m : ℕ, v.rankMatrix k m ≤ u.rankMatrix k m) →
      (permCoxeterSystem n).BruhatLE u v := by
  intro d
  induction d with
  | zero =>
    intro u v hv hle
    obtain rfl : v = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hv
    suffices hu : u = 1 by rw [hu]
    apply eq_one_of_forall_val_le
    intro a
    have h1 := hle (a.val + 1) (a.val + 1)
    rw [Equiv.Perm.rankMatrix_one, min_self, min_eq_left (by omega : a.val + 1 ≤ n)] at h1
    have hsub : (Finset.univ.filter fun x : Fin n ↦ x.val < a.val + 1 ∧ (u x).val < a.val + 1) ⊆
        Finset.univ.filter fun x : Fin n ↦ x.val < a.val + 1 := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2.1⟩
    have hcard : (Finset.univ.filter fun x : Fin n ↦ x.val < a.val + 1).card = a.val + 1 := by
      have h := Equiv.Perm.card_prefixImage (1 : Equiv.Perm (Fin n)) (a.val + 1)
      rw [Equiv.Perm.prefixImage_def,
        Finset.card_image_of_injective _ (1 : Equiv.Perm (Fin n)).injective,
        min_eq_left (by omega : a.val + 1 ≤ n)] at h
      exact h
    rw [Equiv.Perm.rankMatrix_def] at h1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have ha_mem : a ∈ Finset.univ.filter fun x : Fin n ↦ x.val < a.val + 1 ∧
      (u x).val < a.val + 1 := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
    have ha_lt := (Finset.mem_filter.mp ha_mem).2.2
    omega
  | succ d ih =>
    intro u v hv hle
    -- Step 1: Pick a right descent `i` of `v` so `v * transposition i` has length `d`.
    have hv1 : v ≠ 1 := fun h ↦ by simp [h] at hv
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hv1
    have hdesc_v : v (strandSucc i) < v (strand i) := isRightDescent_permCoxeterSystem_iff.mp hi
    have hlen_vs : (permCoxeterSystem n).length (v * transposition i) = d := by
      have h1 := (permCoxeterSystem n).isRightDescent_iff.mp hi
      rw [permCoxeterSystem_simple] at h1
      omega
    have hstep_v : (permCoxeterSystem n).BruhatStep (v * transposition i) v := by
      simpa only [permCoxeterSystem_simple] using
        (permCoxeterSystem n).bruhatStep_mul_simple_of_isRightDescent i hi
    -- Step 2: Case on whether `i` is a right ascent or right descent of `u`.
    rcases (u.injective.ne (strand_ne_strandSucc i)).lt_or_gt with hu_asc | hu_desc
    · have hle' : ∀ k m : ℕ, (v * transposition i).rankMatrix k m ≤ u.rankMatrix k m := by
        intro k m
        by_cases hk : k = i.val + 1
        · subst hk
          rw [Equiv.Perm.rankMatrix_mul_transposition_of_lt v i hdesc_v m,
            Equiv.Perm.rankMatrix_of_lt_strandSucc u i hu_asc m]
          exact min_le_min (Nat.add_le_add_right (hle i.val m) 1) (hle (i.val + 2) m)
        · rw [Equiv.Perm.rankMatrix_mul_transposition_of_ne v i hk m]
          exact hle k m
      exact (ih u (v * transposition i) hlen_vs hle').tail hstep_v
    · have hle' : ∀ k m : ℕ,
          (v * transposition i).rankMatrix k m ≤ (u * transposition i).rankMatrix k m := by
        intro k m
        by_cases hk : k = i.val + 1
        · subst hk
          rw [Equiv.Perm.rankMatrix_mul_transposition_of_lt v i hdesc_v m,
            Equiv.Perm.rankMatrix_mul_transposition_of_lt u i hu_desc m]
          exact min_le_min (Nat.add_le_add_right (hle i.val m) 1) (hle (i.val + 2) m)
        · rw [Equiv.Perm.rankMatrix_mul_transposition_of_ne v i hk m,
            Equiv.Perm.rankMatrix_mul_transposition_of_ne u i hk m]
          exact hle k m
      have hih := ih (u * transposition i) (v * transposition i) hlen_vs hle'
      have hnot_desc : ¬ (permCoxeterSystem n).IsRightDescent (v * transposition i) i := by
        simpa only [permCoxeterSystem_simple] using
          (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp hi
      have hlift := hih.mul_simple_of_not_isRightDescent i hnot_desc
      simpa only [permCoxeterSystem_simple, mul_transposition_mul_self] using hlift

/-- **Tableau criterion for strong Bruhat order (rank-matrix form)**: `u ≤ v` in
`TauCeti.permCoxeterSystem n` if and only if `v.rankMatrix k m ≤ u.rankMatrix k m` for all
`k, m : ℕ`. -/
theorem bruhatLE_perm_iff_rankMatrix {u v : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ k m : ℕ, v.rankMatrix k m ≤ u.rankMatrix k m := by
  constructor
  · intro huv
    rw [bruhatLE_iff_reflTransGen] at huv
    induction huv with
    | refl => intro k m; exact le_rfl
    | tail _ hstep ih =>
      obtain ⟨a, b, hab, hlt, rfl⟩ := bruhatStep_perm_iff_exists_mul_swap.mp hstep
      intro k m
      exact (Equiv.Perm.rankMatrix_mul_swap_le hab hlt k m).trans (ih k m)
  · exact bruhatLE_of_rankMatrix_le _ u v rfl

/-- **Tableau criterion for strong Bruhat order (sorted-column form)**: `u ≤ v` in
`TauCeti.permCoxeterSystem n` if and only if for every `k ≤ n`, the prefix image `u.prefixImage k`
lies below `v.prefixImage k` in the column partial order `Equiv.Perm.ColLE`. -/
theorem bruhatLE_perm_iff_colLE {u v : Equiv.Perm (Fin n)} :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ k : ℕ, k ≤ n → Equiv.Perm.ColLE (u.prefixImage k) (v.prefixImage k) := by
  rw [bruhatLE_perm_iff_rankMatrix]
  constructor
  · intro h k _
    have hcard : (u.prefixImage k).card = (v.prefixImage k).card := by simp
    rw [Equiv.Perm.colLE_iff_rankCount hcard]
    intro m
    simpa only [Equiv.Perm.rankCount_prefixImage] using h k m
  · intro h k m
    rw [Equiv.Perm.rankMatrix_min_left v k m, Equiv.Perm.rankMatrix_min_left u k m]
    have hk : min k n ≤ n := min_le_right k n
    have hcard : (u.prefixImage (min k n)).card = (v.prefixImage (min k n)).card := by simp
    simpa only [Equiv.Perm.rankCount_prefixImage] using
      (Equiv.Perm.colLE_iff_rankCount hcard).mp (h (min k n) hk) m

end TableauCriterion

end CoxeterSystem

/-! ### Grassmannian minimal coset representatives -/

namespace Equiv.Perm

section Grassmannian

variable {n : ℕ}

/-- The parabolic generator set `J_k = {i ∈ Fin (n - 1) | i + 1 ≠ k}` for the maximal parabolic
subgroup $S_k \times S_{n-k} \le S_n$. -/
def grassmannianGenSet (n k : ℕ) : Set (Fin (n - 1)) :=
  {i : Fin (n - 1) | i.val + 1 ≠ k}

@[simp]
theorem mem_grassmannianGenSet_iff {k : ℕ} {i : Fin (n - 1)} :
    i ∈ grassmannianGenSet n k ↔ i.val + 1 ≠ k :=
  Iff.rfl

private def grassmannianFun (I : Finset (Fin n)) (a : Fin n) : Fin n :=
  if ha : a.val < I.card then
    sortedGet I ⟨a.val, ha⟩
  else
    sortedGet Iᶜ ⟨a.val - I.card, by rw [Finset.card_compl, Fintype.card_fin]; omega⟩

private theorem grassmannianFun_injective (I : Finset (Fin n)) :
    Function.Injective (grassmannianFun I) := by
  intro a b hab
  by_cases ha : a.val < I.card <;> by_cases hb : b.val < I.card
  · simp only [grassmannianFun, ha, hb, ↓reduceDIte] at hab
    have h := (sortedGet_strictMono I).injective hab
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · simp only [grassmannianFun, ha, hb, ↓reduceDIte] at hab
    exact absurd (hab ▸ sortedGet_mem I ⟨a.val, ha⟩) (Finset.mem_compl.mp (sortedGet_mem Iᶜ _))
  · simp only [grassmannianFun, ha, hb, ↓reduceDIte] at hab
    exact absurd (hab.symm ▸ sortedGet_mem I ⟨b.val, hb⟩) (Finset.mem_compl.mp (sortedGet_mem Iᶜ _))
  · simp only [grassmannianFun, ha, hb, ↓reduceDIte] at hab
    have h := (sortedGet_strictMono Iᶜ).injective hab
    have hval : a.val - I.card = b.val - I.card := by simpa [Fin.ext_iff] using h
    exact Fin.ext (by omega)

/-- The **Grassmannian permutation** attached to `I : Finset (Fin n)`: the unique permutation
mapping `{0, …, I.card - 1}` increasingly onto `I` and `{I.card, …, n - 1}` increasingly onto
`Iᶜ`. -/
noncomputable def grassmannianPerm (I : Finset (Fin n)) : Perm (Fin n) :=
  Equiv.ofBijective (grassmannianFun I)
    (Finite.injective_iff_bijective.mp (grassmannianFun_injective I))

/-- Explicit value of `grassmannianPerm I` on indices strictly below `I.card`. -/
theorem grassmannianPerm_apply_lt (I : Finset (Fin n)) {a : Fin n} (ha : a.val < I.card) :
    grassmannianPerm I a = sortedGet I ⟨a.val, ha⟩ := by
  change grassmannianFun I a = _
  simp only [grassmannianFun, ha, ↓reduceDIte]

/-- Explicit value of `grassmannianPerm I` on indices at least `I.card`. -/
theorem grassmannianPerm_apply_ge (I : Finset (Fin n)) {a : Fin n} (ha : I.card ≤ a.val) :
    grassmannianPerm I a =
      sortedGet Iᶜ ⟨a.val - I.card, by rw [Finset.card_compl, Fintype.card_fin]; omega⟩ := by
  change grassmannianFun I a = _
  simp only [grassmannianFun, not_lt.mpr ha, ↓reduceDIte]

/-- `grassmannianPerm I` is strictly increasing on indices below `I.card`. -/
theorem grassmannianPerm_strictMono_lt (I : Finset (Fin n)) {a b : Fin n}
    (hab : a < b) (hb : b.val < I.card) :
    grassmannianPerm I a < grassmannianPerm I b := by
  have ha : a.val < I.card := lt_trans hab hb
  rw [grassmannianPerm_apply_lt I ha, grassmannianPerm_apply_lt I hb, sortedGet_lt_iff]
  exact hab

/-- `grassmannianPerm I` is strictly increasing on indices at least `I.card`. -/
theorem grassmannianPerm_strictMono_ge (I : Finset (Fin n)) {a b : Fin n}
    (hab : a < b) (ha : I.card ≤ a.val) :
    grassmannianPerm I a < grassmannianPerm I b := by
  have hb : I.card ≤ b.val := le_trans ha (le_of_lt hab)
  rw [grassmannianPerm_apply_ge I ha, grassmannianPerm_apply_ge I hb, sortedGet_lt_iff]
  refine Fin.lt_def.mpr ?_
  dsimp only
  have : a.val < b.val := hab
  omega

/-- The first `I.card` values of `grassmannianPerm I` form precisely the subset `I`. -/
@[simp]
theorem grassmannianPerm_prefixImage (I : Finset (Fin n)) :
    (grassmannianPerm I).prefixImage I.card = I := by
  ext x
  rw [prefixImage_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hlt : a.val < I.card := (Finset.mem_filter.mp ha).2
    rw [grassmannianPerm_apply_lt I hlt]
    exact sortedGet_mem I _
  · intro hx
    have hmem : x ∈ Finset.univ.map (I.orderEmbOfFin rfl).toEmbedding := by
      rwa [Finset.map_orderEmbOfFin_univ]
    rw [Finset.mem_map] at hmem
    obtain ⟨r, -, rfl⟩ := hmem
    have hrn : r.val < n := lt_of_lt_of_le r.isLt (by simpa using Finset.card_le_univ I)
    refine ⟨⟨r.val, hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, ?_⟩
    rw [grassmannianPerm_apply_lt I r.isLt, sortedGet_def]
    rfl

/-- `grassmannianPerm` is injective on subsets of `Fin n` of the same cardinality. -/
theorem grassmannianPerm_injective {I J : Finset (Fin n)} (hcard : I.card = J.card)
    (h : grassmannianPerm I = grassmannianPerm J) : I = J := by
  rw [← grassmannianPerm_prefixImage I, ← grassmannianPerm_prefixImage J, h, hcard]

/-- `grassmannianPerm I` is a minimal coset representative for `grassmannianGenSet n I.card`. -/
theorem isMinimalCosetRep_grassmannianPerm (I : Finset (Fin n)) :
    (permCoxeterSystem n).IsMinimalCosetRep (grassmannianGenSet n I.card) (grassmannianPerm I) := by
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  intro i hi hdesc
  rw [isRightDescent_permCoxeterSystem_iff] at hdesc
  rw [mem_grassmannianGenSet_iff] at hi
  have hlt : strand i < strandSucc i := Fin.lt_def.mpr (by simp)
  rcases lt_or_ge (i.val + 1) I.card with h | h
  · exact lt_asymm hdesc (grassmannianPerm_strictMono_lt I hlt (by simpa only [val_strandSucc]))
  · have hi_ge : I.card ≤ (strand i).val := by simp only [val_strand]; omega
    exact lt_asymm hdesc (grassmannianPerm_strictMono_ge I hlt hi_ge)

private theorem strictMono_of_forall_not_descent {u : Perm (Fin n)} {k : ℕ}
    (hu : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianGenSet n k) u)
    {a b : Fin n} (hab : a < b) (hseg : b.val < k ∨ k ≤ a.val) :
    u a < u b := by
  have hstep : ∀ i : Fin (n - 1), i.val + 1 ≠ k → u (strand i) < u (strandSucc i) := fun i hi ↦ by
    have hnot := (permCoxeterSystem n).isMinimalCosetRep_iff.mp hu i hi
    rw [isRightDescent_permCoxeterSystem_iff] at hnot
    exact lt_of_le_of_ne (not_lt.mp hnot) (u.injective.ne (strand_ne_strandSucc i))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val - a.val = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero =>
    have : a.val < b.val := hab
    omega
  | succ d ih =>
    let i : Fin (n - 1) := ⟨a.val, by have := b.isLt; have : a.val < b.val := hab; omega⟩
    have hi_ne : i.val + 1 ≠ k := by
      simp only [i]
      rcases hseg with h | h <;> omega
    have h1 : u a < u (strandSucc i) := by
      have ha : strand i = a := Fin.ext (by simp [i])
      simpa only [ha] using hstep i hi_ne
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hb : strandSucc i = b := Fin.ext (by simp only [val_strandSucc, i]; omega)
      rwa [hb] at h1
    · have hlt : strandSucc i < b := Fin.lt_def.mpr (by simp only [val_strandSucc, i]; omega)
      have hseg' : b.val < k ∨ k ≤ (strandSucc i).val := by
        rcases hseg with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [val_strandSucc, i]; omega)
      exact h1.trans (ih hlt hseg' (by simp only [val_strandSucc, i]; omega))

/-- Every minimal coset representative `u` for `grassmannianGenSet n k` (`k ≤ n`) equals the
Grassmannian permutation attached to `u.prefixImage k`. -/
theorem eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep {k : ℕ} (hk : k ≤ n)
    {u : Perm (Fin n)} (hu : (permCoxeterSystem n).IsMinimalCosetRep (grassmannianGenSet n k) u) :
    u = grassmannianPerm (u.prefixImage k) := by
  set I := u.prefixImage k
  have hIcard : I.card = k := by simp [I, hk]
  have hCcard : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hIcard]
  let f₁ : Fin I.card → Fin n := fun r ↦ u ⟨r.val, lt_of_lt_of_le r.isLt (by omega)⟩
  have hf₁_mem : ∀ r, f₁ r ∈ I := fun r ↦ by
    rw [mem_prefixImage]
    simp only [f₁, inv_def, Equiv.symm_apply_apply]
    omega
  have hf₁_mono : StrictMono f₁ := fun r₁ r₂ hr ↦
    strictMono_of_forall_not_descent hu hr (Or.inl (by dsimp only; omega))
  have hf₁_eq : f₁ = I.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hf₁_mem hf₁_mono
  let f₂ : Fin Iᶜ.card → Fin n := fun r ↦ u ⟨k + r.val, by omega⟩
  have hf₂_mem : ∀ r, f₂ r ∈ Iᶜ := fun r ↦ by
    rw [Finset.mem_compl, mem_prefixImage]
    simp only [f₂, inv_def, Equiv.symm_apply_apply]
    omega
  have hf₂_mono : StrictMono f₂ := fun r₁ r₂ hr ↦
    strictMono_of_forall_not_descent hu
      (Fin.lt_def.mpr (by dsimp only; have : r₁.val < r₂.val := hr; omega))
      (Or.inr (by dsimp only; omega))
  have hf₂_eq : f₂ = Iᶜ.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hf₂_mem hf₂_mono
  ext a
  by_cases ha : a.val < I.card
  · rw [grassmannianPerm_apply_lt I ha, sortedGet_def]
    have h := congrFun hf₁_eq ⟨a.val, ha⟩
    simpa only [f₁, Fin.eta] using congrArg Fin.val h
  · have ha_ge : I.card ≤ a.val := not_lt.mp ha
    rw [grassmannianPerm_apply_ge I ha_ge, sortedGet_def]
    let r : Fin Iᶜ.card := ⟨a.val - I.card, by rw [Finset.card_compl, Fintype.card_fin]; omega⟩
    have h := congrFun hf₂_eq r
    have hidx : (⟨k + r.val, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [r]; omega)
    have hval : u a = f₂ r := congrArg u hidx.symm
    rw [hval]
    exact congrArg Fin.val h

/-- Characterization of Grassmannian minimal coset representatives: for `k ≤ n`, `u` is a minimal
coset representative for `grassmannianGenSet n k` if and only if `u = grassmannianPerm I` for some
`k`-element subset `I ⊆ Fin n`. -/
theorem isMinimalCosetRep_grassmannian_iff {k : ℕ} (hk : k ≤ n) (u : Perm (Fin n)) :
    (permCoxeterSystem n).IsMinimalCosetRep (grassmannianGenSet n k) u ↔
      ∃ I : Finset (Fin n), I.card = k ∧ u = grassmannianPerm I := by
  constructor
  · intro hu
    exact ⟨u.prefixImage k, by simp [hk],
      eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep hk hu⟩
  · rintro ⟨I, rfl, rfl⟩
    exact isMinimalCosetRep_grassmannianPerm I

/-- The Grassmannian permutation of the initial `k`-element subset `{x | x < k}` (`k ≤ n`) is the
identity permutation. -/
theorem grassmannianPerm_Iio {k : ℕ} (hk : k ≤ n) :
    grassmannianPerm (Finset.univ.filter fun x : Fin n ↦ x.val < k) = 1 := by
  have h1 := eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep hk
    ((permCoxeterSystem n).isMinimalCosetRep_one (grassmannianGenSet n k))
  have hpre : (1 : Perm (Fin n)).prefixImage k = Finset.univ.filter fun x : Fin n ↦ x.val < k := by
    simp [prefixImage_def]
  rw [hpre] at h1
  exact h1.symm

private theorem card_filter_sortedGet_lt (S : Finset (Fin n)) {q : ℕ} (hq : q ≤ S.card)
    (m : ℕ) :
    (Finset.univ.filter fun r : Fin S.card ↦ r.val < q ∧ (sortedGet S r).val < m).card =
      min q (rankCount S m) := by
  have : rankCount S m ≤ S.card := rankCount_le_card S m
  have hbij : (Finset.univ.filter fun r : Fin S.card ↦ r.val < q ∧ (sortedGet S r).val < m).card =
      (Finset.univ : Finset (Fin (min q (rankCount S m)))).card := by
    refine Finset.card_bij
      (fun r hr ↦ ⟨r.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          sortedGet_val_lt_iff_le_rankCount] at hr
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          sortedGet_val_lt_iff_le_rankCount]
        omega, rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Closed-form rank matrix of a Grassmannian permutation `grassmannianPerm I`:
* for `p ≤ I.card`, `rankMatrix (grassmannianPerm I) p m = min p (rankCount I m)`;
* for `I.card ≤ p`,
  `rankMatrix (grassmannianPerm I) p m = min (rankCount I m + (p - I.card)) (min m n)`. -/
theorem rankMatrix_grassmannianPerm (I : Finset (Fin n)) (p m : ℕ) :
    rankMatrix (grassmannianPerm I) p m =
      if p ≤ I.card then min p (rankCount I m)
      else min (rankCount I m + (p - I.card)) (min m n) := by
  have hI_le : I.card ≤ n := by simpa using Finset.card_le_univ I
  split_ifs with hp
  · rw [rankMatrix_def]
    have hbij : (Finset.univ.filter fun a : Fin n ↦ a.val < p ∧
      (grassmannianPerm I a).val < m).card =
        (Finset.univ.filter fun r : Fin I.card ↦ r.val < p ∧ (sortedGet I r).val < m).card := by
      refine Finset.card_bij
        (fun a ha ↦ ⟨a.val, lt_of_lt_of_le (Finset.mem_filter.mp ha).2.1 hp⟩)
        (fun a ha ↦ ?_)
        (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun r hr ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hI_le⟩, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have halt : a.val < I.card := lt_of_lt_of_le ha.1 hp
        rw [grassmannianPerm_apply_lt I halt] at ha
        exact ha
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [grassmannianPerm_apply_lt I r.isLt]
        exact hr
    rw [hbij, card_filter_sortedGet_lt I hp m]
  · have : I.card ≤ p := Nat.le_of_not_le hp
    have hsplit : (Finset.univ.filter fun a : Fin n ↦ a.val < p ∧ (grassmannianPerm I a).val < m) =
        (Finset.univ.filter fun a : Fin n ↦ a.val < I.card ∧ (grassmannianPerm I a).val < m) ∪
        (Finset.univ.filter fun a : Fin n ↦
          I.card ≤ a.val ∧ a.val < p ∧ (grassmannianPerm I a).val < m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : _root_.Disjoint
        (Finset.univ.filter fun a : Fin n ↦ a.val < I.card ∧ (grassmannianPerm I a).val < m)
        (Finset.univ.filter fun a : Fin n ↦
          I.card ≤ a.val ∧ a.val < p ∧ (grassmannianPerm I a).val < m) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      omega
    rw [rankMatrix_def, hsplit, Finset.card_union_of_disjoint hdisj]
    have hpart1 : (Finset.univ.filter fun a : Fin n ↦
        a.val < I.card ∧ (grassmannianPerm I a).val < m).card = rankCount I m := by
      rw [← rankMatrix_def, ← rankCount_prefixImage, grassmannianPerm_prefixImage]
    have hpart2 : (Finset.univ.filter fun a : Fin n ↦
        I.card ≤ a.val ∧ a.val < p ∧ (grassmannianPerm I a).val < m).card =
        min (min (p - I.card) Iᶜ.card) (rankCount Iᶜ m) := by
      rw [← card_filter_sortedGet_lt Iᶜ (min_le_right _ _) m]
      refine Finset.card_bij
        (fun a ha ↦ ⟨a.val - I.card, by
          have := Finset.card_compl I; simp only [Fintype.card_fin] at this
          have := (Finset.mem_filter.mp ha).2.1
          omega⟩)
        (fun a ha ↦ ?_)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2.1
          have hb' := (Finset.mem_filter.mp hb).2.1
          have hval : a.val - I.card = b.val - I.card := by simpa [Fin.ext_iff] using h
          exact Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨I.card + r.val, by
          have := Finset.card_compl I; simp only [Fintype.card_fin] at this; omega⟩, ?_,
          Fin.ext (by simp)⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [grassmannianPerm_apply_ge I ha.1] at ha
        have hlt : a.val - I.card < Iᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        exact ⟨lt_min (by omega) hlt, ha.2.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hge : I.card ≤ I.card + r.val := Nat.le_add_right _ _
        refine ⟨hge, by omega, ?_⟩
        rw [grassmannianPerm_apply_ge I hge]
        have hsub : (⟨I.card + r.val - I.card, by have := r.isLt; omega⟩ :
            Fin Iᶜ.card) = r := Fin.ext (by simp)
        simpa only [hsub] using hr.2
    rw [hpart1, hpart2]
    have hrcC : rankCount Iᶜ m ≤ Iᶜ.card := rankCount_le_card Iᶜ m
    have hsum := rankCount_add_compl I m
    omega

/-- **Grassmannian Bruhat comparison**: for equicardinal subsets `I, J ⊆ Fin n`,
`grassmannianPerm I ≤ grassmannianPerm J` in strong Bruhat order if and only if `ColLE I J`. -/
theorem grassmannianPerm_bruhatLE_iff {I J : Finset (Fin n)} (hcard : I.card = J.card) :
    (permCoxeterSystem n).BruhatLE (grassmannianPerm I) (grassmannianPerm J) ↔ ColLE I J := by
  constructor
  · intro h
    have hI_le : I.card ≤ n := by simpa using Finset.card_le_univ I
    have hcol := (CoxeterSystem.bruhatLE_perm_iff_colLE.mp h) I.card hI_le
    rwa [grassmannianPerm_prefixImage, hcard, grassmannianPerm_prefixImage] at hcol
  · intro hcol
    have hrc := (colLE_iff_rankCount hcard).mp hcol
    rw [CoxeterSystem.bruhatLE_perm_iff_rankMatrix]
    intro p m
    rw [rankMatrix_grassmannianPerm I p m, rankMatrix_grassmannianPerm J p m, ← hcard]
    have hm := hrc m
    split_ifs <;> omega

/-- **Parabolic subgroup characterization**: a permutation `v` belongs to the maximal parabolic
subgroup generated by `grassmannianGenSet n k` if and only if it preserves the initial segment
`{a : Fin n | a < k}` setwise. -/
theorem mem_parabolic_grassmannianGenSet_iff {k : ℕ} {v : Perm (Fin n)} :
    v ∈ (permCoxeterSystem n).parabolic (grassmannianGenSet n k) ↔
      ∀ a : Fin n, a.val < k ↔ (v a).val < k := by
  let H : Subgroup (Perm (Fin n)) :=
    { carrier := {w | ∀ a : Fin n, a.val < k ↔ (w a).val < k}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun hw₁ hw₂ a ↦ (hw₂ a).trans (hw₁ _)
      inv_mem' := fun {w} hw a ↦ by simpa using (hw (w⁻¹ a)).symm }
  have hle : (permCoxeterSystem n).parabolic (grassmannianGenSet n k) ≤ H := by
    rw [CoxeterSystem.parabolic_le_iff]
    intro i hi a
    rw [permCoxeterSystem_simple, val_transposition_apply]
    rw [mem_grassmannianGenSet_iff] at hi
    split_ifs <;> omega
  constructor
  · exact fun hv ↦ hle hv
  · intro hv
    by_cases hkn : k ≤ n
    · set J := grassmannianGenSet n k
      set u := (permCoxeterSystem n).minimalCosetRep J v
      have hu_min : (permCoxeterSystem n).IsMinimalCosetRep J u :=
        (permCoxeterSystem n).isMinimalCosetRep_minimalCosetRep J v
      have hp_mem : u⁻¹ * v ∈ (permCoxeterSystem n).parabolic J := by
        simpa using inv_mem ((permCoxeterSystem n).inv_mul_minimalCosetRep_mem J v)
      have hp : ∀ a : Fin n, a.val < k ↔ ((u⁻¹ * v) a).val < k := hle hp_mem
      have hu_pres : ∀ a : Fin n, a.val < k ↔ (u a).val < k := fun a ↦ by
        have h1 := hp (v⁻¹ (u a))
        have h2 := hv (v⁻¹ (u a))
        simp only [mul_apply, inv_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1 h2
        exact h1.symm.trans h2
      have hpre : u.prefixImage k = Finset.univ.filter fun x : Fin n ↦ x.val < k := by
        ext x
        rw [mem_prefixImage, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        simpa using hu_pres (u⁻¹ x)
      have hu_eq : u = 1 := by
        rw [eq_grassmannianPerm_prefixImage_of_isMinimalCosetRep hkn hu_min, hpre,
          grassmannianPerm_Iio hkn]
      simpa [hu_eq] using hp_mem
    · have huniv : grassmannianGenSet n k = _root_.Set.univ := by
        ext i
        simp only [mem_grassmannianGenSet_iff, Set.mem_univ, iff_true]
        have := i.isLt
        omega
      rw [huniv, CoxeterSystem.parabolic_univ]
      exact Subgroup.mem_top v

end Grassmannian

end Equiv.Perm
