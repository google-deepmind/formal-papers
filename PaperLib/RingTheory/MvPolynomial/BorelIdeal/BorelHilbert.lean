/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.GotzmannIdeal
public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.PrefixSum

import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Eliahou–Kervaire Hilbert Functions and Gotzmann Criterion for Borel Ideals

This module develops the combinatorial Hilbert function theory for equigenerated strongly stable
(Borel-fixed) monomial ideals and characterizes when they are Gotzmann ideals:

1. **Last active variable index (`PaperLib.MvPolynomial.lastVarIdx`)**: the largest coordinate
   index `i` at which an exponent vector `α : Fin (n + 1) →₀ ℕ` is positive, together with full
   `@[simp]` and `finsuppSnoc` APIs.
2. **Degree-`d` Borel closure finsets (`PaperLib.MvPolynomial.borelExpFinset`)**: finite strongly
   stable generating sets spanning principal Borel closures
   `PaperLib.MvPolynomial.borelClosure K {u}`.
3. **Eliahou–Kervaire Hilbert function formula
   (`PaperLib.MvPolynomial.hilbertFun_borel_finset_add`)**: computes `hilbertFun K n I (d + t)`
   for `I = Ideal.span ((monomial · 1) '' B)` with `B` strongly stable of degree `d ≥ 1` as
   `∑ v ∈ monomialExpFinset n d \ B, (n - (lastVarIdx v).val + t).choose t`.
4. **Gotzmann criterion for equigenerated Borel ideals
   (`PaperLib.MvPolynomial.isGotzmannIdeal_borel_finset_iff`)**: proves via linear independence of
   Hilbert polynomials `Polynomial.preHilbertPoly ℚ (n - j) 0` that an equigenerated Borel-stable
   ideal is Gotzmann if and only if the `lastVarIdx` multiplicity distribution on `B` agrees with
   that of the upper lexicographic segment of cardinality `#B`.
5. **Non-vacuity witnesses**: explicit Gotzmann (`⟨X 0 * X 1⟩`) and non-Gotzmann (`⟨X 1 ^ 2⟩`)
   principal Borel ideals in three variables over `ℚ`.

## Main declarations

* `PaperLib.MvPolynomial.lastVarIdx`, `PaperLib.MvPolynomial.lastVarIdx_def`,
  `PaperLib.MvPolynomial.lastVarIdx_zero`, `PaperLib.MvPolynomial.apply_lastVarIdx_pos`,
  `PaperLib.MvPolynomial.apply_eq_zero_of_lastVarIdx_lt`,
  `PaperLib.MvPolynomial.le_lastVarIdx_of_apply_pos`, `PaperLib.MvPolynomial.lastVarIdx_single`,
  `PaperLib.MvPolynomial.lastVarIdx_snoc`, `PaperLib.MvPolynomial.lastVarIdx_snoc_zero`
* `PaperLib.MvPolynomial.borelExpFinset`, `PaperLib.MvPolynomial.borelExpFinset_def`,
  `PaperLib.MvPolynomial.mem_borelExpFinset`, `PaperLib.MvPolynomial.borelExpFinset_subset`,
  `PaperLib.MvPolynomial.self_mem_borelExpFinset`, `PaperLib.MvPolynomial.borelExpFinset_step`,
  `PaperLib.MvPolynomial.borelClosure_singleton_eq_span`
* `PaperLib.MvPolynomial.hilbertFun_borel_finset_add`,
  `PaperLib.MvPolynomial.isGotzmannIdeal_borel_finset_iff`
* `PaperLib.MvPolynomial.witnessGotzmannBorelIdeal`,
  `PaperLib.MvPolynomial.isGotzmannIdeal_witnessGotzmannBorelIdeal`,
  `PaperLib.MvPolynomial.witnessNotGotzmannBorelIdeal`,
  `PaperLib.MvPolynomial.not_isGotzmannIdeal_witnessNotGotzmannBorelIdeal`

## References

* Vittoria Bonanzinga, Shalom Eliahou, *On the Gotzmann threshold of monomials*,
  arXiv:2403.09497 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset

private lemma degree_eq_sum_univ_bh {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

/-! ### 1. Last variable index and Borel closure finsets -/

/-- The largest index `i : Fin (n + 1)` with `0 < α i` (defaulting to `0` when `α = 0`). -/
@[expose]
noncomputable def lastVarIdx {n : ℕ} (α : Fin (n + 1) →₀ ℕ) : Fin (n + 1) :=
  if h : α.support.Nonempty then α.support.max' h else 0

/-- Definitional expansion of `PaperLib.MvPolynomial.lastVarIdx`. -/
theorem lastVarIdx_def {n : ℕ} (α : Fin (n + 1) →₀ ℕ) :
    lastVarIdx α = if h : α.support.Nonempty then α.support.max' h else 0 := rfl

/-- The last variable index of the zero exponent vector is `0`. -/
@[simp]
theorem lastVarIdx_zero (n : ℕ) : lastVarIdx (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  simp [lastVarIdx_def]

/-- For every nonzero exponent vector `α`, `0 < α (lastVarIdx α)`. -/
theorem apply_lastVarIdx_pos {n : ℕ} {α : Fin (n + 1) →₀ ℕ} (hα : α ≠ 0) :
    0 < α (lastVarIdx α) := by
  have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
  rw [lastVarIdx_def]
  split_ifs
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (max'_mem _ hne))

/-- Every coordinate strictly beyond `lastVarIdx α` vanishes. -/
theorem apply_eq_zero_of_lastVarIdx_lt {n : ℕ} {α : Fin (n + 1) →₀ ℕ} {i : Fin (n + 1)}
    (hi : lastVarIdx α < i) : α i = 0 := by
  by_contra h0
  have hne : α.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr h0⟩
  rw [lastVarIdx_def] at hi
  split_ifs at hi
  exact (le_max' _ i (Finsupp.mem_support_iff.mpr h0)).not_gt hi

/-- If `0 < α i`, then `i ≤ lastVarIdx α`. -/
theorem le_lastVarIdx_of_apply_pos {n : ℕ} {α : Fin (n + 1) →₀ ℕ} {i : Fin (n + 1)}
    (hi : 0 < α i) : i ≤ lastVarIdx α := by
  have hne : α.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hi.ne'⟩
  rw [lastVarIdx_def]
  split_ifs
  exact le_max' _ i (Finsupp.mem_support_iff.mpr hi.ne')

/-- For `0 < k`, `lastVarIdx (Finsupp.single i k) = i`. -/
@[simp]
theorem lastVarIdx_single {n : ℕ} (i : Fin (n + 1)) {k : ℕ} (hk : 0 < k) :
    lastVarIdx (Finsupp.single i k) = i := by
  have hne : (Finsupp.single i k).support.Nonempty :=
    ⟨i, Finsupp.mem_support_iff.mpr (by simpa using hk.ne')⟩
  rw [lastVarIdx_def]
  split_ifs
  have hsup : (Finsupp.single i k).support = {i} := Finsupp.support_single i hk.ne'
  simp [hsup]

/-- For `0 < k`, appending `k` at the end via `finsuppSnoc` sets `lastVarIdx` to
`Fin.last (n + 1)`. -/
@[simp]
theorem lastVarIdx_snoc {n : ℕ} (u : Fin (n + 1) →₀ ℕ) {k : ℕ} (hk : 0 < k) :
    lastVarIdx (finsuppSnoc u k) = Fin.last (n + 1) := by
  refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos ?_)
  simpa using hk

/-- Appending `0` via `finsuppSnoc` embeds `lastVarIdx u` via `Fin.castSucc`. -/
@[simp]
theorem lastVarIdx_snoc_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lastVarIdx (finsuppSnoc u 0) = (lastVarIdx u).castSucc := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : finsuppSnoc (0 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
      ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
    simp [h0]
  · refine le_antisymm ?_ ?_
    · rw [← not_lt]
      intro hlt
      have hne0 : finsuppSnoc u 0 ≠ 0 := by
        intro h0
        have hinit0 : finsuppInit (0 : Fin (n + 2) →₀ ℕ) = 0 := by
          ext i; rw [finsuppInit_apply]; rfl
        have := congrArg finsuppInit h0
        rw [finsuppInit_snoc, hinit0] at this
        exact hu this
      have hpos := apply_lastVarIdx_pos hne0
      revert hpos hlt
      refine Fin.lastCases (fun _ hp ↦ by simp at hp) (fun j hlt hj ↦ ?_)
        (lastVarIdx (finsuppSnoc u 0))
      rw [finsuppSnoc_castSucc] at hj
      have hlt' : lastVarIdx u < j := Fin.castSucc_lt_castSucc_iff.mp hlt
      have hz := apply_eq_zero_of_lastVarIdx_lt hlt'
      omega
    · refine le_lastVarIdx_of_apply_pos ?_
      rw [finsuppSnoc_castSucc]
      exact apply_lastVarIdx_pos hu

/-- The finite set of degree-`u.degree` exponents in the Borel closure of `{u}`. -/
@[expose]
noncomputable def borelExpFinset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    Finset (Fin (n + 1) →₀ ℕ) :=
  {v ∈ monomialExpFinset n u.degree | ∀ i : Fin (n + 1), prefixSum u i ≤ prefixSum v i}

/-- Definitional expansion of `PaperLib.MvPolynomial.borelExpFinset`. -/
theorem borelExpFinset_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    borelExpFinset u =
      {v ∈ monomialExpFinset n u.degree | ∀ i : Fin (n + 1), prefixSum u i ≤ prefixSum v i} :=
  rfl

/-- Membership in `borelExpFinset u`: equal total degree and coordinatewise prefix-sum dominance. -/
theorem mem_borelExpFinset {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} :
    v ∈ borelExpFinset u ↔ v.degree = u.degree ∧ prefixSum u ≤ prefixSum v := by
  simp only [borelExpFinset_def, mem_filter, mem_monomialExpFinset]
  exact Iff.rfl

/-- `borelExpFinset u` is a subset of `monomialExpFinset n u.degree`. -/
theorem borelExpFinset_subset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    borelExpFinset u ⊆ monomialExpFinset n u.degree := filter_subset _ _

/-- `u` itself lies in `borelExpFinset u`. -/
@[simp]
theorem self_mem_borelExpFinset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : u ∈ borelExpFinset u :=
  mem_borelExpFinset.mpr ⟨rfl, le_rfl⟩

/-- `borelExpFinset u` is closed under elementary descending Borel steps. -/
theorem borelExpFinset_step {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} (hv : v ∈ borelExpFinset u)
    {i j : Fin (n + 1)} (hij : i < j) (hvj : 0 < v j) :
    v - Finsupp.single j 1 + Finsupp.single i 1 ∈ borelExpFinset u := by
  obtain ⟨hdeg, hps⟩ := mem_borelExpFinset.mp hv
  have hmove : BorelMove v (v - Finsupp.single j 1 + Finsupp.single i 1) :=
    BorelMove.step ⟨i, j, hij, hvj, rfl⟩
  obtain ⟨hdeg', hps'⟩ := borelMove_iff_degree_eq_and_prefixSum_le.mp hmove
  exact mem_borelExpFinset.mpr ⟨hdeg'.symm.trans hdeg, hps.trans hps'⟩

/-- Over any nontrivial commutative semiring, `borelClosure K {u}` is spanned by
`borelExpFinset u`. -/
theorem borelClosure_singleton_eq_span (K : Type*) [CommSemiring K] [Nontrivial K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    borelClosure K ({u} : Set (Fin (n + 1) →₀ ℕ)) =
      Ideal.span ((fun g ↦ monomial g (1 : K)) ''
        (borelExpFinset u : Set (Fin (n + 1) →₀ ℕ))) := by
  let J := Ideal.span ((fun g ↦ monomial g (1 : K)) ''
    (borelExpFinset u : Set (Fin (n + 1) →₀ ℕ)))
  have hJ_dss : IsDescStronglyStable J := by
    refine isDescStronglyStable_of_minimalMonomialExponents
      (isMonomialIdeal_span_monomial_image _) fun α hα i j hij hαj ↦ ?_
    have hαB : α ∈ borelExpFinset u :=
      IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span rfl hα
    exact Ideal.subset_span ⟨_, borelExpFinset_step hαB hij hαj, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [borelClosure_le_iff hJ_dss]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact Ideal.subset_span ⟨u, self_mem_borelExpFinset u, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, hps⟩ := mem_borelExpFinset.mp hv
    change monomial v (1 : K) ∈ borelClosure K ({u} : Set (Fin (n + 1) →₀ ℕ))
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_borelClosure_iff]
    exact ⟨u, rfl, hps⟩

/-! ### 2. Eliahou–Kervaire Hilbert function and Gotzmann criterion for Borel ideals -/

private noncomputable def prefixCut {n : ℕ} (d : ℕ) (w : Fin (n + 1) →₀ ℕ) :
    Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ min (w i) (d - ∑ j ∈ Iio i, w j)

private lemma prefixCut_apply {n : ℕ} (d : ℕ) (w : Fin (n + 1) →₀ ℕ) (i : Fin (n + 1)) :
    prefixCut d w i = min (w i) (d - ∑ j ∈ Iio i, w j) := rfl

private lemma prefixCut_le {n : ℕ} (d : ℕ) (w : Fin (n + 1) →₀ ℕ) : prefixCut d w ≤ w := fun i ↦ by
  rw [prefixCut_apply]; exact min_le_left _ _

private lemma prefixSum_prefixCut {n : ℕ} (d : ℕ) (w : Fin (n + 1) →₀ ℕ) (k : Fin (n + 1)) :
    prefixSum (prefixCut d w) k = min d (prefixSum w k) := by
  induction k using Fin.induction with
  | zero =>
    have hIic : Iic (0 : Fin (n + 1)) = {0} := by
      ext i; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega
    have hIio : Iio (0 : Fin (n + 1)) = ∅ := by
      ext i; simp only [mem_Iio, notMem_empty, iff_false]; exact Fin.not_lt_zero i
    simp only [prefixSum_apply, hIic, sum_singleton, prefixCut_apply, hIio, sum_empty,
      Nat.sub_zero]
    exact min_comm _ _
  | succ k ih =>
    have hIic_w : Iic k.succ = insert k.succ (Iic k.castSucc) := by
      ext i; simp only [mem_Iic, mem_insert, Fin.le_def]
      have hk1 : k.succ.val = k.val + 1 := rfl
      have hk2 : k.castSucc.val = k.val := rfl
      omega
    have hnot : k.succ ∉ Iic k.castSucc := by
      simp only [mem_Iic, Fin.le_def]
      have hk1 : k.succ.val = k.val + 1 := rfl
      have hk2 : k.castSucc.val = k.val := rfl
      omega
    have hIio : Iio k.succ = Iic k.castSucc := by
      ext i; simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def]
      have hk1 : k.succ.val = k.val + 1 := rfl
      have hk2 : k.castSucc.val = k.val := rfl
      omega
    rw [prefixSum_apply, hIic_w, sum_insert hnot, ← prefixSum_apply, ih, prefixCut_apply, hIio,
      ← prefixSum_apply]
    have hstep : prefixSum w k.succ = w k.succ + prefixSum w k.castSucc := by
      rw [prefixSum_apply, hIic_w, sum_insert hnot, ← prefixSum_apply]
    omega

private lemma degree_prefixCut {n : ℕ} (d : ℕ) (w : Fin (n + 1) →₀ ℕ) :
    (prefixCut d w).degree = min d w.degree := by
  rw [← prefixSum_last (Nat.succ_pos n), ← prefixSum_last (Nat.succ_pos n)]
  exact prefixSum_prefixCut d w ⟨n, Nat.lt_succ_self n⟩

private lemma tsub_prefixCut_eq_zero_of_lt {n d : ℕ} (_hd : 1 ≤ d) {w : Fin (n + 1) →₀ ℕ}
    (hw : d ≤ w.degree) {i : Fin (n + 1)} (hi : i < lastVarIdx (prefixCut d w)) :
    (w - prefixCut d w) i = 0 := by
  have hdeg : (prefixCut d w).degree = d := by rw [degree_prefixCut, min_eq_left hw]
  have hne : prefixCut d w ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
  have hpos := apply_lastVarIdx_pos hne
  rw [prefixCut_apply] at hpos
  have hsum_lt : ∑ j ∈ Iio (lastVarIdx (prefixCut d w)), w j < d := by omega
  have hIic_sub : Iic i ⊆ Iio (lastVarIdx (prefixCut d w)) := fun j hj ↦
    mem_Iio.mpr ((mem_Iic.mp hj).trans_lt hi)
  have hle_sum : ∑ j ∈ Iic i, w j < d := (sum_le_sum_of_subset hIic_sub).trans_lt hsum_lt
  have hIic_eq : Iic i = insert i (Iio i) := by
    ext j; simp only [mem_Iic, mem_insert, mem_Iio]; exact le_iff_eq_or_lt
  rw [hIic_eq, sum_insert (by simp)] at hle_sum
  rw [Finsupp.tsub_apply, prefixCut_apply]
  omega

private lemma prefixCut_add_of_support {n d : ℕ} (hd : 1 ≤ d) {v r : Fin (n + 1) →₀ ℕ}
    (hv : v.degree = d) (hzero : ∀ i < lastVarIdx v, r i = 0) :
    prefixCut d (v + r) = v := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv; omega
  have hkv_pos := apply_lastVarIdx_pos hv_ne
  ext i
  rw [prefixCut_apply, add_apply]
  have hsum_r : ∑ j ∈ Iio (lastVarIdx v), r j = 0 :=
    sum_eq_zero fun j hj ↦ hzero j (mem_Iio.mp hj)
  rcases lt_trichotomy i (lastVarIdx v) with hlt | rfl | hgt
  · have hri : r i = 0 := hzero i hlt
    have hsum_r_i : ∑ j ∈ Iio i, r j = 0 :=
      sum_eq_zero fun j hj ↦ hzero j ((mem_Iio.mp hj).trans hlt)
    have hsum_v : ∑ j ∈ Iio i, v j + v i + v (lastVarIdx v) ≤ v.degree := by
      have hsub : insert (lastVarIdx v) (insert i (Iio i)) ⊆ univ := subset_univ _
      have hsum_le := sum_le_sum_of_subset (f := fun j ↦ v j) hsub
      have hi1 : lastVarIdx v ∉ insert i (Iio i) := fun hm ↦ by
        rcases mem_insert.mp hm with rfl | hm'
        · exact lt_irrefl _ hlt
        · exact (mem_Iio.mp hm').not_gt hlt
      have hi2 : i ∉ Iio i := by simp
      rw [sum_insert hi1, sum_insert hi2] at hsum_le
      rw [degree_eq_sum_univ_bh]
      omega
    simp only [add_apply, sum_add_distrib, hsum_r_i, hri, add_zero]
    omega
  · have hsum_v_ge : ∑ j ∈ Iio (lastVarIdx v), v j + v (lastVarIdx v) = v.degree := by
      have hun : insert (lastVarIdx v) (Iio (lastVarIdx v)) = Iic (lastVarIdx v) := by
        ext j; simp only [mem_insert, mem_Iio, mem_Iic]; exact le_iff_eq_or_lt.symm
      have hsum_univ : ∑ j : Fin (n + 1), v j = ∑ j ∈ Iic (lastVarIdx v), v j := by
        refine (sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
        exact apply_eq_zero_of_lastVarIdx_lt (lt_of_not_ge (fun hle ↦ hj (mem_Iic.mpr hle)))
      rw [degree_eq_sum_univ_bh, hsum_univ, ← hun, sum_insert (by simp), add_comm]
    simp only [add_apply, sum_add_distrib, hsum_r, add_zero]
    omega
  · have hsum_ge : d ≤ ∑ j ∈ Iio i, (v + r) j := by
      have hIic_sub : Iic (lastVarIdx v) ⊆ Iio i := fun j hj ↦
        mem_Iio.mpr ((mem_Iic.mp hj).trans_lt hgt)
      have hsum_v_eq : ∑ j ∈ Iic (lastVarIdx v), v j = d := by
        have hsum_univ : ∑ j : Fin (n + 1), v j = ∑ j ∈ Iic (lastVarIdx v), v j := by
          refine (sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
          exact apply_eq_zero_of_lastVarIdx_lt (lt_of_not_ge (fun hle ↦ hj (mem_Iic.mpr hle)))
        rw [← degree_eq_sum_univ_bh, hv] at hsum_univ
        exact hsum_univ.symm
      calc
        d = ∑ j ∈ Iic (lastVarIdx v), v j := hsum_v_eq.symm
        _ ≤ ∑ j ∈ Iio i, v j := sum_le_sum_of_subset hIic_sub
        _ ≤ ∑ j ∈ Iio i, (v + r) j := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [add_apply]; exact Nat.le_add_right _ _
    have hvi : v i = 0 := apply_eq_zero_of_lastVarIdx_lt hgt
    rw [hvi, zero_add, Nat.sub_eq_zero_of_le hsum_ge, _root_.min_zero]

private lemma card_exp_ge_lastVarIdx (n : ℕ) (k : Fin (n + 1)) (t : ℕ) :
    #{r ∈ monomialExpFinset n t | ∀ i : Fin (n + 1), i < k → r i = 0} =
      (n - k.val + t).choose t := by
  rw [← card_monomialExpFinset (n - k.val) t]
  refine card_bij
    (fun r _ ↦ Finsupp.equivFunOnFinite.symm fun j : Fin (n - k.val + 1) ↦
      r ⟨k.val + j.val, by omega⟩)
    (fun r hr ↦ ?_)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · obtain ⟨hrM, hr0⟩ := mem_filter.mp hr
    rw [mem_monomialExpFinset, degree_eq_sum_univ_bh]
    have hsum_r : ∑ i : Fin (n + 1), r i =
        ∑ j : Fin (n - k.val + 1), r ⟨k.val + j.val, by omega⟩ := by
      have hsplit : (univ : Finset (Fin (n + 1))) = Iio k ∪ Ici k := by
        ext i; simp only [mem_univ, mem_union, mem_Iio, mem_Ici, true_iff]; exact lt_or_ge i k
      have hdisj : Disjoint (Iio k) (Ici k) := disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [mem_Iio, mem_Ici] at h1 h2; exact h1.not_ge h2
      rw [hsplit, sum_union hdisj, sum_eq_zero (fun i hi ↦ hr0 i (mem_Iio.mp hi)), zero_add]
      exact (sum_bij (fun (j : Fin (n - k.val + 1)) _ ↦
          (⟨k.val + j.val, by omega⟩ : Fin (n + 1)))
        (fun j _ ↦ mem_Ici.mpr (Fin.le_def.mpr (by simp)))
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        (fun i hi ↦ ⟨⟨i.val - k.val,
            by have := Fin.le_def.mp (mem_Ici.mp hi); omega⟩,
          mem_univ _, by ext; have := Fin.le_def.mp (mem_Ici.mp hi); simp; omega⟩)
        (fun _ _ ↦ rfl)).symm
    simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact hsum_r.symm.trans (degree_eq_sum_univ_bh r ▸ mem_monomialExpFinset.mp hrM)
  · have hr1 := (mem_filter.mp hr₁).2
    have hr2 := (mem_filter.mp hr₂).2
    ext i
    by_cases hik : i < k
    · rw [hr1 i hik, hr2 i hik]
    · have hik' : k.val ≤ i.val := Fin.le_def.mp (not_lt.mp hik)
      let j : Fin (n - k.val + 1) := ⟨i.val - k.val, by omega⟩
      have hj_val : k.val + j.val = i.val := Nat.add_sub_cancel' hik'
      have hval := DFunLike.congr_fun heq j
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hval
      have hid : (⟨k.val + j.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext hj_val
      rwa [hid] at hval
  · refine ⟨Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) ↦
        if h : k.val ≤ i.val then s ⟨i.val - k.val, by omega⟩ else 0,
      mem_filter.mpr ⟨?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [mem_monomialExpFinset, degree_eq_sum_univ_bh]
      have hsplit : (univ : Finset (Fin (n + 1))) = Iio k ∪ Ici k := by
        ext i; simp only [mem_univ, mem_union, mem_Iio, mem_Ici, true_iff]; exact lt_or_ge i k
      have hdisj : Disjoint (Iio k) (Ici k) := disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [mem_Iio, mem_Ici] at h1 h2; exact h1.not_ge h2
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [hsplit, sum_union hdisj,
        sum_eq_zero (fun i hi ↦ by
          have hge : ¬ k.val ≤ i.val := (Fin.lt_def.mp (mem_Iio.mp hi)).not_ge
          split_ifs; rfl),
        zero_add]
      have hbij : ∑ i ∈ Ici k, (if h : k.val ≤ i.val then s ⟨i.val - k.val, by omega⟩ else 0) =
          ∑ j : Fin (n - k.val + 1), s j :=
        sum_bij (fun i hi ↦ (⟨i.val - k.val, by
            have := Fin.le_def.mp (mem_Ici.mp hi); omega⟩ : Fin (n - k.val + 1)))
          (fun _ _ ↦ mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := Fin.le_def.mp (mem_Ici.mp hi₁)
            have h2 := Fin.le_def.mp (mem_Ici.mp hi₂)
            have hv := congrArg Fin.val h; simp at hv; omega))
          (fun j _ ↦ ⟨⟨k.val + j.val, by omega⟩, mem_Ici.mpr (Fin.le_def.mpr (by simp)),
            by ext; simp⟩)
          (fun i hi ↦ by
            have hik : k.val ≤ i.val := Fin.le_def.mp (mem_Ici.mp hi)
            split_ifs; rfl)
      rw [hbij, ← degree_eq_sum_univ_bh]
      exact mem_monomialExpFinset.mp hs
    · have hik : ¬ k.val ≤ i.val := (Fin.lt_def.mp hi).not_ge
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs; rfl
    · ext j
      have hkj : k.val ≤ k.val + j.val := Nat.le_add_right _ _
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs
      exact congrArg s (Fin.ext (Nat.add_sub_cancel_left k.val j.val))

/-- **Eliahou–Kervaire Hilbert function formula**: for any strongly stable set
`B ⊆ monomialExpFinset n d` (`1 ≤ d`) generating `I = Ideal.span ((monomial · 1) '' B)`,
`hilbertFun K n I (d + t)` equals
`∑ v ∈ monomialExpFinset n d \ B, (n - (lastVarIdx v).val + t).choose t`. -/
theorem hilbertFun_borel_finset_add (K : Type*) [Field K] {n d : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin (n + 1) →₀ ℕ)} (hB_sub : B ⊆ monomialExpFinset n d)
    (hB_closed : ∀ α ∈ B, ∀ i j : Fin (n + 1), i < j → 0 < α j →
      α - Finsupp.single j 1 + Finsupp.single i 1 ∈ B)
    (t : ℕ) :
    hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
        (B : Set (Fin (n + 1) →₀ ℕ)))) (d + t) =
      ∑ v ∈ monomialExpFinset n d \ B, (n - (lastVarIdx v).val + t).choose t := by
  rw [hilbertFun_span_monomial_finset]
  have hB_move : ∀ g ∈ B, ∀ v : Fin (n + 1) →₀ ℕ, BorelMove g v → v ∈ B := by
    intro g hg v hmove
    induction hmove with
    | refl => exact hg
    | tail _ hstep ih =>
      obtain ⟨i, j, hij, hpos, rfl⟩ := hstep
      exact hB_closed _ ih i j hij hpos
  have hmem_iff : ∀ w ∈ monomialExpFinset n (d + t),
      (∃ g ∈ B, ∀ i : Fin (n + 1), g i ≤ w i) ↔ prefixCut d w ∈ B := by
    intro w hw
    have hw_deg : w.degree = d + t := mem_monomialExpFinset.mp hw
    refine ⟨fun ⟨g, hgB, hgle⟩ ↦ ?_, fun hcut ↦ ⟨prefixCut d w, hcut, prefixCut_le d w⟩⟩
    have hg_deg : g.degree = d := mem_monomialExpFinset.mp (hB_sub hgB)
    have hcut_deg : (prefixCut d w).degree = d := by rw [degree_prefixCut, hw_deg]; omega
    have hps_le : prefixSum g ≤ prefixSum (prefixCut d w) := fun k ↦ by
      rw [prefixSum_prefixCut d w k, le_min_iff]
      refine ⟨?_, prefixSum_mono hgle k⟩
      calc
        prefixSum g k ≤ prefixSum g ⟨n, Nat.lt_succ_self n⟩ :=
          monotone_prefixSum g (Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt))
        _ = g.degree := prefixSum_last (Nat.succ_pos n) g
        _ = d := hg_deg
    exact hB_move g hgB (prefixCut d w)
      (borelMove_iff_degree_eq_and_prefixSum_le.mpr ⟨hg_deg.trans hcut_deg.symm, hps_le⟩)
  let W := {w ∈ monomialExpFinset n (d + t) | ¬ ∃ g ∈ B, ∀ i : Fin (n + 1), g i ≤ w i}
  have hmaps : ∀ w ∈ W, prefixCut d w ∈ monomialExpFinset n d \ B := by
    intro w hw
    obtain ⟨hwM, hwNot⟩ := mem_filter.mp hw
    have hw_deg : w.degree = d + t := mem_monomialExpFinset.mp hwM
    refine mem_sdiff.mpr
      ⟨mem_monomialExpFinset.mpr ?_, fun hcut ↦ hwNot ((hmem_iff w hwM).mpr hcut)⟩
    rw [degree_prefixCut, hw_deg]; omega
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps fun _ ↦ (1 : ℕ)]
  refine sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hvM, hvB⟩ := mem_sdiff.mp hv
  have hv_deg : v.degree = d := mem_monomialExpFinset.mp hvM
  rw [← card_eq_sum_ones, ← card_exp_ge_lastVarIdx n (lastVarIdx v) t]
  refine card_bij (fun w _ ↦ w - prefixCut d w) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (fun r hr ↦ ?_)
  · obtain ⟨hwW, hcut_eq⟩ := mem_filter.mp hw
    have hwM : w ∈ monomialExpFinset n (d + t) := (mem_filter.mp hwW).1
    have hw_deg : w.degree = d + t := mem_monomialExpFinset.mp hwM
    refine mem_filter.mpr ⟨mem_monomialExpFinset.mpr ?_, fun i hi ↦ ?_⟩
    · have hcut_deg : (prefixCut d w).degree = d := by rw [hcut_eq, hv_deg]
      have hadd : prefixCut d w + (w - prefixCut d w) = w :=
        add_tsub_cancel_of_le (prefixCut_le d w)
      have hdeg := congrArg Finsupp.degree hadd
      rw [map_add, hcut_deg, hw_deg] at hdeg
      omega
    · exact tsub_prefixCut_eq_zero_of_lt hd (by omega) (hcut_eq.symm ▸ hi)
  · have hcut1 := (mem_filter.mp hw₁).2
    have hcut2 := (mem_filter.mp hw₂).2
    exact (add_tsub_cancel_of_le (prefixCut_le d w₁)).symm.trans
      (by
        rw [congrArg₂ (· + ·) (hcut1.trans hcut2.symm) heq]
        exact add_tsub_cancel_of_le (prefixCut_le d w₂))
  · obtain ⟨hrM, hr0⟩ := mem_filter.mp hr
    have hr_deg : r.degree = t := mem_monomialExpFinset.mp hrM
    have hvrM : v + r ∈ monomialExpFinset n (d + t) := by
      rw [mem_monomialExpFinset, map_add, hv_deg, hr_deg]
    have hcut_vr : prefixCut d (v + r) = v := prefixCut_add_of_support hd hv_deg hr0
    refine ⟨v + r, mem_filter.mpr ⟨mem_filter.mpr ⟨hvrM, ?_⟩, hcut_vr⟩, ?_⟩
    · rw [hmem_iff _ hvrM, hcut_vr]; exact hvB
    · ext i; simp [hcut_vr]

private lemma lexSeg_compl_closed {n d c : ℕ} (hc : c ≤ (n + d).choose d)
    {α : Fin (n + 1) →₀ ℕ} (hα : α ∈ monomialExpFinset n d \ lexSeg n d c)
    {i j : Fin (n + 1)} (hij : i < j) (hαj : 0 < α j) :
    α - Finsupp.single j 1 + Finsupp.single i 1 ∈ monomialExpFinset n d \ lexSeg n d c := by
  obtain ⟨hαM, hαL⟩ := mem_sdiff.mp hα
  let β := α - Finsupp.single j 1 + Finsupp.single i 1
  have hβM : β ∈ monomialExpFinset n d := by
    rw [mem_monomialExpFinset]
    have hstep := (borelMove_iff_degree_eq_and_prefixSum_le.mp
      (BorelMove.step ⟨i, j, hij, hαj, rfl⟩)).1
    exact hstep.symm.trans (mem_monomialExpFinset.mp hαM)
  refine mem_sdiff.mpr ⟨hβM, fun hβL ↦ hαL ?_⟩
  have hlt : toLex α < toLex β := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨i, fun k hk ↦ ?_, ?_⟩
    · have hki : k ≠ i := hk.ne
      have hkj : k ≠ j := (hk.trans hij).ne
      simp only [β, ofLex_toLex, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        hkj, hki, ↓reduceIte, Nat.sub_zero, add_zero]
    · simp only [β, ofLex_toLex, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        hij.ne, ↓reduceIte, Nat.sub_zero]
      omega
  exact (lexSeg_props n d c hc).2.2 α hαM β hβL hlt.le

private lemma poly_finset_sum_coeff {ι : Type*} {R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  Polynomial.finsetSum_coeff s f k

/-- **Gotzmann criterion for equigenerated Borel-stable ideals**: for a strongly stable finset
`B ⊆ monomialExpFinset n d` (`1 ≤ d`), `Ideal.span ((monomial · 1) '' B)` is Gotzmann if and only if
the distribution of `lastVarIdx` on `B` equals that on the upper lexicographic segment
`monomialExpFinset n d \ lexSeg n d (#(monomialExpFinset n d) - #B)`. -/
theorem isGotzmannIdeal_borel_finset_iff (K : Type*) [Field K] {n d : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin (n + 1) →₀ ℕ)} (hB_sub : B ⊆ monomialExpFinset n d)
    (hB_closed : ∀ α ∈ B, ∀ i j : Fin (n + 1), i < j → 0 < α j →
      α - Finsupp.single j 1 + Finsupp.single i 1 ∈ B) :
    IsGotzmannIdeal K (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
        (B : Set (Fin (n + 1) →₀ ℕ)))) ↔
      ∀ j : Fin (n + 1),
        #{v ∈ B | lastVarIdx v = j} =
          #{v ∈ monomialExpFinset n d \ lexSeg n d (#(monomialExpFinset n d) - #B) |
            lastVarIdx v = j} := by
  set L := monomialExpFinset n d \ lexSeg n d (#(monomialExpFinset n d) - #B)
  have : #B ≤ #(monomialExpFinset n d) := card_le_card hB_sub
  set c := #(monomialExpFinset n d) - #B
  have hc : c ≤ (n + d).choose d := by
    rw [← card_monomialExpFinset n d]; exact Nat.sub_le _ _
  have hL_sub : L ⊆ monomialExpFinset n d := sdiff_subset
  have hL_closed : ∀ α ∈ L, ∀ i j : Fin (n + 1), i < j → 0 < α j →
      α - Finsupp.single j 1 + Finsupp.single i 1 ∈ L := fun α hα i j hij hαj ↦
    lexSeg_compl_closed hc hα hij hαj
  have hsdiff_L : monomialExpFinset n d \ L = lexSeg n d c := by
    obtain ⟨hlex_sub, _, _⟩ := lexSeg_props n d c hc
    ext e; simp only [L, mem_sdiff]; tauto
  have hhf_B : ∀ t : ℕ,
      hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
          (B : Set (Fin (n + 1) →₀ ℕ)))) (d + t) =
        ∑ j : Fin (n + 1),
          #{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} * (n - j.val + t).choose t := by
    intro t
    rw [hilbertFun_borel_finset_add K hd hB_sub hB_closed t]
    have hmaps : ∀ v ∈ monomialExpFinset n d \ B, lastVarIdx v ∈ (univ : Finset (Fin (n + 1))) :=
      fun _ _ ↦ mem_univ _
    calc
      ∑ v ∈ monomialExpFinset n d \ B, (n - (lastVarIdx v).val + t).choose t
        = ∑ j : Fin (n + 1),
            ∑ v ∈ {v ∈ monomialExpFinset n d \ B | lastVarIdx v = j},
              (n - (lastVarIdx v).val + t).choose t :=
          (sum_fiberwise_of_maps_to hmaps fun v ↦ (n - (lastVarIdx v).val + t).choose t).symm
      _ = ∑ j : Fin (n + 1),
            #{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} * (n - j.val + t).choose t := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
  have hhf_L : ∀ t : ℕ,
      hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
          (L : Set (Fin (n + 1) →₀ ℕ)))) (d + t) =
        ∑ j : Fin (n + 1),
          #{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j} * (n - j.val + t).choose t := by
    intro t
    rw [hilbertFun_borel_finset_add K hd hL_sub hL_closed t]
    have hmaps : ∀ v ∈ monomialExpFinset n d \ L, lastVarIdx v ∈ (univ : Finset (Fin (n + 1))) :=
      fun _ _ ↦ mem_univ _
    calc
      ∑ v ∈ monomialExpFinset n d \ L, (n - (lastVarIdx v).val + t).choose t
        = ∑ j : Fin (n + 1),
            ∑ v ∈ {v ∈ monomialExpFinset n d \ L | lastVarIdx v = j},
              (n - (lastVarIdx v).val + t).choose t :=
          (sum_fiberwise_of_maps_to hmaps fun v ↦ (n - (lastVarIdx v).val + t).choose t).symm
      _ = ∑ j : Fin (n + 1),
            #{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j} * (n - j.val + t).choose t := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
  have hsplit_count : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)), S ⊆ monomialExpFinset n d →
      ∀ j : Fin (n + 1),
        #{v ∈ S | lastVarIdx v = j} + #{v ∈ monomialExpFinset n d \ S | lastVarIdx v = j} =
          #{v ∈ monomialExpFinset n d | lastVarIdx v = j} := by
    intro S hS j
    rw [← card_union_of_disjoint (disjoint_left.mpr fun v hv1 hv2 ↦
      (mem_sdiff.mp (mem_filter.mp hv2).1).2 (mem_filter.mp hv1).1)]
    congr 1; ext v; simp only [mem_union, mem_filter, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hvS, hj⟩ ↦ ⟨hS hvS, hj⟩) (fun ⟨⟨hvM, _⟩, hj⟩ ↦ ⟨hvM, hj⟩),
      fun ⟨hvM, hj⟩ ↦ by
        by_cases hvS : v ∈ S <;> [exact Or.inl ⟨hvS, hj⟩; exact Or.inr ⟨⟨hvM, hvS⟩, hj⟩]⟩
  have hiff_sdiff :
      (∀ j : Fin (n + 1), #{v ∈ B | lastVarIdx v = j} = #{v ∈ L | lastVarIdx v = j}) ↔
      (∀ j : Fin (n + 1),
        #{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} =
          #{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j}) := by
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · have h1 := hsplit_count B hB_sub j
      have h2 := hsplit_count L hL_sub j
      have hj := h j
      omega
    · have h1 := hsplit_count B hB_sub j
      have h2 := hsplit_count L hL_sub j
      have hj := h j
      omega
  rw [hiff_sdiff]
  constructor
  · intro hIB
    have hIB_ge := (isGotzmannIdeal_span_deg_iff hd hB_sub).mp hIB
    have heq_hf : ∀ t : ℕ,
        hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
            (B : Set (Fin (n + 1) →₀ ℕ)))) (d + t) =
          hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
            (L : Set (Fin (n + 1) →₀ ℕ)))) (d + t) := by
      intro t
      induction t with
      | zero =>
        rw [add_zero, hilbertFun_span_monomial_finset, hilbertFun_span_monomial_finset]
        have hB_std : {e ∈ monomialExpFinset n d | ¬ ∃ g ∈ B, ∀ i : Fin (n + 1), g i ≤ e i} =
            monomialExpFinset n d \ B := by
          ext e; simp only [mem_filter, mem_sdiff, and_congr_right_iff]; intro heM
          refine ⟨fun hnot heB ↦ hnot ⟨e, heB, fun _ ↦ le_rfl⟩, fun heB ⟨g, hgB, hgle⟩ ↦ ?_⟩
          have heq : g = e := by
            have hdg := mem_monomialExpFinset.mp (hB_sub hgB)
            have hde := mem_monomialExpFinset.mp heM
            ext i; by_contra hne
            have hlt : g.degree < e.degree := by
              rw [degree_eq_sum_univ_bh, degree_eq_sum_univ_bh]
              exact sum_lt_sum (fun j _ ↦ hgle j) ⟨i, mem_univ i, lt_of_le_of_ne (hgle i) hne⟩
            omega
          exact heB (heq ▸ hgB)
        have hL_std : {e ∈ monomialExpFinset n d | ¬ ∃ g ∈ L, ∀ i : Fin (n + 1), g i ≤ e i} =
            lexSeg n d c := by
          rw [← hsdiff_L]
          ext e; simp only [mem_filter, mem_sdiff, and_congr_right_iff]; intro heM
          refine ⟨fun hnot heL ↦ hnot ⟨e, heL, fun _ ↦ le_rfl⟩, fun heL ⟨g, hgL, hgle⟩ ↦ ?_⟩
          have heq : g = e := by
            have hdg := mem_monomialExpFinset.mp (hL_sub hgL)
            have hde := mem_monomialExpFinset.mp heM
            ext i; by_contra hne
            have hlt : g.degree < e.degree := by
              rw [degree_eq_sum_univ_bh, degree_eq_sum_univ_bh]
              exact sum_lt_sum (fun j _ ↦ hgle j) ⟨i, mem_univ i, lt_of_le_of_ne (hgle i) hne⟩
            omega
          exact heL (heq ▸ hgL)
        rw [hB_std, hL_std, card_sdiff_of_subset hB_sub, (lexSeg_props n d c hc).2.1]
      | succ t ih =>
        rw [← add_assoc, hIB_ge (d + t) (Nat.le_add_right d t), ih]
        have hIL := hilbertFun_lexSeg_compl_add_one K hd hc (Nat.le_add_right d t)
        simpa [L, c] using hIL.symm
    let P : Polynomial ℚ := ∑ j : Fin (n + 1),
      Polynomial.C (((#{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} : ℤ) -
        (#{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j} : ℤ) : ℚ)) *
        Polynomial.preHilbertPoly ℚ (n - j.val) 0
    have hP_eval : ∀ t : ℕ, P.eval (t : ℚ) = 0 := by
      intro t
      have ht := congrArg (Nat.cast (R := ℚ)) (heq_hf t)
      rw [hhf_B t, hhf_L t] at ht
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _), Nat.sub_zero]
      simp only [sub_mul, sum_sub_distrib, Int.cast_natCast]
      have hcomm : ∀ j : Fin (n + 1),
          (n - j.val + t).choose t = (t + (n - j.val)).choose (n - j.val) :=
        fun j ↦ by rw [add_comm, Nat.choose_symm_add]
      simp_rw [hcomm] at ht
      push_cast at ht
      exact sub_eq_zero.mpr ht
    have hP0 : P = 0 := by
      by_contra hne
      have hfin : (Set.range (Nat.cast : ℕ → ℚ)).Finite := by
        refine (P.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨t, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval t))
      exact Set.infinite_range_of_injective Nat.cast_injective hfin
    by_contra! hdiff
    let S_nz := univ.filter fun j : Fin (n + 1) ↦
      #{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} ≠
        #{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j}
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨j, hj⟩ := hdiff; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let j₀ := S_nz.min' hS_ne
    have hj₀_mem := min'_mem S_nz hS_ne
    have hj₀_ne := (mem_filter.mp hj₀_mem).2
    have hcoeff0 : P.coeff (n - j₀.val) = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P = ∑ j : Fin (n + 1),
        Polynomial.C (((#{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} : ℤ) -
          (#{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j} : ℤ) : ℚ)) *
          Polynomial.preHilbertPoly ℚ (n - j.val) 0 from rfl,
      poly_finset_sum_coeff] at hcoeff0
    have hsum_single : ∑ j : Fin (n + 1),
        (Polynomial.C (((#{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j} : ℤ) -
          (#{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j} : ℤ) : ℚ)) *
          Polynomial.preHilbertPoly ℚ (n - j.val) 0).coeff (n - j₀.val) =
        (((#{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j₀} : ℤ) -
          (#{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j₀} : ℤ) : ℚ)) *
          (Nat.factorial (n - j₀.val) : ℚ)⁻¹ := by
      rw [sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_preHilbertPoly_self]
      · intro j _ hne
        rw [Polynomial.coeff_C_mul]
        by_cases hjS : j ∈ S_nz
        · have hj₀_le : j₀ ≤ j := min'_le S_nz j hjS
          have hlt_j : j₀.val < j.val := lt_of_le_of_ne hj₀_le (Fin.val_injective.ne hne.symm)
          have hdeg_lt : (Polynomial.preHilbertPoly ℚ (n - j.val) 0).natDegree < n - j₀.val := by
            rw [Polynomial.natDegree_preHilbertPoly]
            have := j.isLt
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
        · simp only [S_nz, mem_filter, mem_univ, true_and, not_not] at hjS
          simp [hjS]
      · intro h; exact (h (mem_univ _)).elim
    rw [hsum_single, mul_eq_zero] at hcoeff0
    rcases hcoeff0 with hsub0 | hfac0
    · apply hj₀_ne
      have : (#{v ∈ monomialExpFinset n d \ B | lastVarIdx v = j₀} : ℚ) =
          #{v ∈ monomialExpFinset n d \ L | lastVarIdx v = j₀} :=
        sub_eq_zero.mp (by push_cast at hsub0; exact hsub0)
      exact Nat.cast_injective this
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hfac0
  · intro hcount
    rw [isGotzmannIdeal_span_deg_iff hd hB_sub]
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    have heq : ∀ s : ℕ,
        hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
            (B : Set (Fin (n + 1) →₀ ℕ)))) (d + s) =
          hilbertFun K n (Ideal.span ((fun g ↦ monomial g (1 : K)) ''
            (L : Set (Fin (n + 1) →₀ ℕ)))) (d + s) := fun s ↦ by
      rw [hhf_B s, hhf_L s]
      refine sum_congr rfl fun j _ ↦ by rw [hcount j]
    rw [add_assoc, heq (t + 1), ← add_assoc, heq t]
    simpa [L, c] using hilbertFun_lexSeg_compl_add_one K hd hc (Nat.le_add_right d t)

/-! ### 3. Non-vacuity witnesses -/

/-- The principal Borel ideal `⟨X 0 * X 1⟩` in `MvPolynomial (Fin 3) ℚ`, which is Gotzmann. -/
@[expose]
noncomputable def witnessGotzmannBorelIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  borelClosure ℚ ({Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1} :
    Set (Fin 3 →₀ ℕ))

/-- Definitional expansion of `PaperLib.MvPolynomial.witnessGotzmannBorelIdeal`. -/
theorem witnessGotzmannBorelIdeal_def :
    witnessGotzmannBorelIdeal =
      borelClosure ℚ ({Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1} :
        Set (Fin 3 →₀ ℕ)) := rfl

private lemma borelExpFinset_witnessGotzmann_eq :
    borelExpFinset (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1) =
      {Finsupp.single (0 : Fin 3) 2,
        Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1} := by
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  ext v
  simp only [mem_borelExpFinset, mem_insert, mem_singleton]
  have hu_deg : u.degree = 2 := by
    dsimp only [u]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hu_ps0 : prefixSum u 0 = 1 := by
    rw [prefixSum_add, add_apply, prefixSum_single, prefixSum_single]; decide
  have hu_ps1 : prefixSum u 1 = 2 := by
    rw [prefixSum_add, add_apply, prefixSum_single, prefixSum_single]; decide
  constructor
  · rintro ⟨hv_deg, hps⟩
    have hv_sum : v 0 + v 1 + v 2 = 2 := by
      have hs := degree_eq_sum_univ_bh v
      rw [hv_deg, hu_deg, Fin.sum_univ_three] at hs; omega
    have hv0 : 1 ≤ v 0 := by
      have h0 := hps 0
      rw [hu_ps0, prefixSum_apply] at h0
      have hIic : Iic (0 : Fin 3) = {0} := by
        ext i; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega
      rwa [hIic, sum_singleton] at h0
    have hv01 : 2 ≤ v 0 + v 1 := by
      have h1 := hps 1
      rw [hu_ps1, prefixSum_apply] at h1
      have hIic : Iic (1 : Fin 3) = {0, 1} := by
        ext i; simp only [mem_Iic, mem_insert, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
      rw [hIic, sum_pair (by decide)] at h1
      exact h1
    have hv2 : v 2 = 0 := by omega
    have hcases : (v 0 = 2 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [h0, h1, hv2]
    · right; ext i; fin_cases i <;> simp [h0, h1, hv2]
  · rintro (rfl | rfl)
    · refine ⟨by rw [hu_deg, Finsupp.degree_single], fun i ↦ ?_⟩
      rw [prefixSum_add, add_apply, prefixSum_single, prefixSum_single, prefixSum_single]
      fin_cases i <;> decide
    · exact ⟨rfl, le_rfl⟩

/-- `witnessGotzmannBorelIdeal` is a Gotzmann ideal. -/
theorem isGotzmannIdeal_witnessGotzmannBorelIdeal :
    IsGotzmannIdeal ℚ witnessGotzmannBorelIdeal := by
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hu_deg : u.degree = 2 := by
    dsimp only [u]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  rw [witnessGotzmannBorelIdeal_def, borelClosure_singleton_eq_span,
    isGotzmannIdeal_borel_finset_iff ℚ (by omega : 1 ≤ u.degree)
      (borelExpFinset_subset u) (fun α hα i j hij hαj ↦ borelExpFinset_step hα hij hαj)]
  set B := borelExpFinset u
  have hB_card : #B = 2 := by
    rw [show B = borelExpFinset u from rfl, borelExpFinset_witnessGotzmann_eq,
      card_pair (by
        intro h
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        simp at h0)]
  have hM_card : #(monomialExpFinset 2 u.degree) = 6 := by
    rw [hu_deg, card_monomialExpFinset]; decide
  set c := #(monomialExpFinset 2 u.degree) - #B
  have hc_eq : c = 4 := by simp [c, hM_card, hB_card]
  have hc_le : c ≤ (2 + u.degree).choose u.degree := by rw [hu_deg, hc_eq]; decide
  have hL_eq : monomialExpFinset 2 u.degree \ lexSeg 2 u.degree c = B := by
    obtain ⟨hlex_sub, hlex_card, hlex_lower⟩ := lexSeg_props 2 u.degree c hc_le
    set L := monomialExpFinset 2 u.degree \ lexSeg 2 u.degree c
    have hL_card : #L = 2 := by
      rw [card_sdiff_of_subset hlex_sub, hM_card, hlex_card, hc_eq]
    by_contra hne
    have hnot_sub : ¬ B ⊆ L := fun hsub ↦
      hne (eq_of_subset_of_card_le hsub (by rw [hL_card, hB_card])).symm
    obtain ⟨y, hyB, hyL⟩ := not_subset.mp hnot_sub
    have hyM : y ∈ monomialExpFinset 2 u.degree := borelExpFinset_subset u hyB
    have hy_lex : y ∈ lexSeg 2 u.degree c := by
      by_contra hn
      exact hyL (mem_sdiff.mpr ⟨hyM, hn⟩)
    have hnot_sub2 : ¬ L ⊆ B := fun hsub ↦
      hne (eq_of_subset_of_card_le hsub (by rw [hL_card, hB_card]))
    obtain ⟨x, hxL, hxB⟩ := not_subset.mp hnot_sub2
    obtain ⟨hxM, hx_not_lex⟩ := mem_sdiff.mp hxL
    have hlt_xy : toLex x < toLex y := by
      have hx_sum : x 0 + x 1 + x 2 = 2 := by
        have hs := degree_eq_sum_univ_bh x
        rw [Fin.sum_univ_three] at hs
        exact hs.symm.trans ((mem_monomialExpFinset.mp hxM).trans hu_deg)
      have hxy : x ≠ Finsupp.single 0 2 ∧ x ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        rwa [show B = {Finsupp.single (0 : Fin 3) 2,
          Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1} from
            borelExpFinset_witnessGotzmann_eq,
          mem_insert, mem_singleton, not_or] at hxB
      have hy_cases : y = Finsupp.single 0 2 ∨ y = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        have hy' := hyB
        rw [show B = borelExpFinset u from rfl, borelExpFinset_witnessGotzmann_eq,
          mem_insert, mem_singleton] at hy'
        exact hy'
      have hx_upper : x 0 ≤ 1 ∧ (x 0 = 1 → x 1 = 0) := by
        refine ⟨by by_contra! hgt; apply hxy.1; ext i; fin_cases i <;> simp <;> omega,
          fun hx0 ↦ by by_contra! hgt; apply hxy.2; ext i; fin_cases i <;> simp <;> omega⟩
      rcases hy_cases with rfl | rfl
      · rw [Finsupp.Lex.lt_iff]
        refine ⟨0, fun k hk ↦ absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _), ?_⟩
        simp [hx_upper.1]
      · rw [Finsupp.Lex.lt_iff]
        by_cases hx0 : x 0 = 1
        · refine ⟨1, fun k hk ↦ ?_, ?_⟩
          · have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hk))
            subst hk0; simp [hx0]
          · simp [hx_upper.2 hx0]
        · refine ⟨0, fun k hk ↦ absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _), ?_⟩
          have : x 0 < 1 := Nat.lt_of_le_of_ne hx_upper.1 hx0
          simpa using this
    exact hx_not_lex (hlex_lower x hxM y hy_lex hlt_xy.le)
  intro j
  rw [hL_eq]

/-- The principal Borel ideal `⟨X 1 ^ 2⟩` in `MvPolynomial (Fin 3) ℚ`, which is not Gotzmann. -/
@[expose]
noncomputable def witnessNotGotzmannBorelIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  borelClosure ℚ ({Finsupp.single (1 : Fin 3) 2} : Set (Fin 3 →₀ ℕ))

/-- Definitional expansion of `PaperLib.MvPolynomial.witnessNotGotzmannBorelIdeal`. -/
theorem witnessNotGotzmannBorelIdeal_def :
    witnessNotGotzmannBorelIdeal =
      borelClosure ℚ ({Finsupp.single (1 : Fin 3) 2} : Set (Fin 3 →₀ ℕ)) := rfl

/-- `witnessNotGotzmannBorelIdeal` is not a Gotzmann ideal. -/
theorem not_isGotzmannIdeal_witnessNotGotzmannBorelIdeal :
    ¬ IsGotzmannIdeal ℚ witnessNotGotzmannBorelIdeal := by
  let u : Fin 3 →₀ ℕ := Finsupp.single 1 2
  have hu_deg : u.degree = 2 := by dsimp only [u]; rw [Finsupp.degree_single]
  rw [witnessNotGotzmannBorelIdeal_def, borelClosure_singleton_eq_span,
    isGotzmannIdeal_borel_finset_iff ℚ (by omega : 1 ≤ u.degree)
      (borelExpFinset_subset u) (fun α hα i j hij hαj ↦ borelExpFinset_step hα hij hαj)]
  intro hcount
  set B := borelExpFinset u
  have hB_eq : B = {Finsupp.single (0 : Fin 3) 2,
      Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1,
      Finsupp.single (1 : Fin 3) 2} := by
    ext v
    simp only [B, mem_borelExpFinset, mem_insert, mem_singleton]
    have hu_ps1 : prefixSum u 1 = 2 := by
      dsimp only [u]; rw [prefixSum_single]; decide
    constructor
    · rintro ⟨hv_deg, hps⟩
      have hv_sum : v 0 + v 1 + v 2 = 2 := by
        have hs := degree_eq_sum_univ_bh v
        rw [Fin.sum_univ_three] at hs; omega
      have hv01 : 2 ≤ v 0 + v 1 := by
        have h1 := hps 1
        rw [hu_ps1, prefixSum_apply] at h1
        have hIic : Iic (1 : Fin 3) = {0, 1} := by
          ext i; simp only [mem_Iic, mem_insert, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
        rw [hIic, sum_pair (by decide)] at h1
        exact h1
      have hv2 : v 2 = 0 := by omega
      have hv0_cases : v 0 = 2 ∨ v 0 = 1 ∨ v 0 = 0 := by omega
      rcases hv0_cases with h0 | h0 | h0
      · left; ext i; fin_cases i <;> simp [h0, hv2]; omega
      · right; left; ext i; fin_cases i <;> simp [h0, hv2]; omega
      · right; right; ext i; fin_cases i <;> simp [h0, hv2]; omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨by rw [hu_deg, Finsupp.degree_single], fun i ↦ ?_⟩
        rw [prefixSum_single, prefixSum_single]
        fin_cases i <;> decide
      · refine ⟨by rw [hu_deg, map_add, Finsupp.degree_single, Finsupp.degree_single], fun i ↦ ?_⟩
        rw [prefixSum_add, add_apply, prefixSum_single, prefixSum_single, prefixSum_single]
        fin_cases i <;> decide
      · exact ⟨rfl, le_rfl⟩
  have hB_card : #B = 3 := by
    rw [hB_eq, card_insert_of_notMem, card_pair]
    · intro h; have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at h0
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at h0
      · have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at h0
  have hB_last2 : #{v ∈ B | lastVarIdx v = 2} = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvB, hlv⟩ := mem_filter.mp hv
    have hv2 : v 2 = 0 := by
      rw [hB_eq, mem_insert, mem_insert, mem_singleton] at hvB
      rcases hvB with rfl | rfl | rfl <;> simp
    have hne : v ≠ 0 := fun h0 ↦ by
      have hd := mem_borelExpFinset.mp hvB
      simp [h0, hu_deg] at hd
    have hpos := apply_lastVarIdx_pos hne
    rw [hlv, hv2] at hpos
    omega
  have hM_card : #(monomialExpFinset 2 u.degree) = 6 := by
    rw [hu_deg, card_monomialExpFinset]; decide
  set c := #(monomialExpFinset 2 u.degree) - #B
  have hc_eq : c = 3 := by simp [c, hM_card, hB_card]
  have hc_le : c ≤ (2 + u.degree).choose u.degree := by rw [hu_deg, hc_eq]; decide
  obtain ⟨_, hlex_card, hlex_lower⟩ := lexSeg_props 2 u.degree c hc_le
  let w : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hwM : w ∈ monomialExpFinset 2 u.degree := by
    rw [mem_monomialExpFinset, hu_deg]; dsimp only [w]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hw_not_lex : w ∉ lexSeg 2 u.degree c := by
    intro hwL
    let S0 : Finset (Fin 3 →₀ ℕ) :=
      {Finsupp.single (1 : Fin 3) 2,
        Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1,
        Finsupp.single (2 : Fin 3) 2}
    have hS0_sub : insert w S0 ⊆ lexSeg 2 u.degree c := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hyS
      · exact hwL
      · have hyM : y ∈ monomialExpFinset 2 u.degree := by
          rw [mem_monomialExpFinset, hu_deg]
          simp only [S0, mem_insert, mem_singleton] at hyS
          rcases hyS with rfl | rfl | rfl <;>
            simp [Finsupp.degree_single, map_add]
        have hlt : toLex y < toLex w := by
          rw [Finsupp.Lex.lt_iff]
          refine ⟨0, fun k hk ↦ absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _), ?_⟩
          simp only [S0, mem_insert, mem_singleton] at hyS
          rcases hyS with rfl | rfl | rfl <;> simp [w]
        exact hlex_lower y hyM w hwL hlt.le
    have hS0_card : #(insert w S0) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h; have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at h1
      · simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at h1
        · have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at h1
      · simp only [S0, mem_insert, mem_singleton, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [w] at h0)
    have hle_card := card_le_card hS0_sub
    rw [hS0_card, hlex_card, hc_eq] at hle_card
    omega
  have hwL : w ∈ monomialExpFinset 2 u.degree \ lexSeg 2 u.degree c :=
    mem_sdiff.mpr ⟨hwM, hw_not_lex⟩
  have hlw : lastVarIdx w = 2 := by
    refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos ?_)
    simp [w]
  have hpos_L : 0 < #{v ∈ monomialExpFinset 2 u.degree \ lexSeg 2 u.degree c | lastVarIdx v = 2} :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hlw⟩⟩
  have hc2 := hcount 2
  rw [hB_last2] at hc2
  omega

end PaperLib.MvPolynomial
