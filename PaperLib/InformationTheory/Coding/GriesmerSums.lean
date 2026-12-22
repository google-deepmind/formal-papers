/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.Algebra.Order.Floor.Div

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import TauCeti.Algebra.Order.Floor.Div

/-!
# Base-$q$ Ceiling-Division and Griesmer Power-Sum Identities

This module develops elementary base-$q$ power-sum bounds and closed-form Griesmer and
$r$-Griesmer ceiling-division sum evaluations, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Geometric sums and strict-monotone power-sum bounds**: natural-number telescoping
   `(q - 1) * ∑ a ∈ Finset.range n, q ^ a = q ^ n - 1`, together with strict-monotone geometric
   upper bounds `sum_pow_lt_of_strictMono` and `sum_pow_lt_of_strictMono_pos`.
2. **Base-$q$ tail-splitting identities**: exact remainder bounds and telescoping identities for
   `t * q ^ m - ∑ i ∈ I, q ^ g i` (`qAdicTailSplit`), evaluating Griesmer and $r$-Griesmer
   ceiling-division sums (`qAdicTailSplit_ceilDiv_sum`, `qAdicTailSplit_griesmerBound_eq`).
3. **Linear-remainder Griesmer sums**: closed-form evaluation of `griesmerBound q k (c * q ^ (k - 1)
   - m)` for `m < q` and at the boundary `m = q`.

## Main results

* `InformationTheory.sub_one_mul_sum_range_pow`,
  `InformationTheory.sum_pow_lt_of_strictMono`,
  `InformationTheory.sum_pow_lt_of_strictMono_pos`:
  geometric-series telescoping and strict-monotone $q$-power sum upper bounds.
* `InformationTheory.qAdicTailSplit`,
  `InformationTheory.qAdicTailSplit_ceilDiv_sum`,
  `InformationTheory.griesmerBound_eq_add_sum_ceilDiv`,
  `InformationTheory.qAdicTailSplit_griesmerBound_eq`:
  base-$q$ tail-splitting identity and exact Griesmer / $r$-Griesmer ceiling-sum evaluations.
* `InformationTheory.sum_ceilDiv_mul_pow_sub_of_lt`,
  `InformationTheory.griesmerBound_mul_pow_sub_of_lt`,
  `InformationTheory.griesmerBound_mul_pow_sub_self`:
  linear-remainder ceiling-division sums and Griesmer bounds.
* `InformationTheory.griesmerBound_ceilingSum_witnesses`:
  joint concrete evaluation witness.

## References

* J. H. Griesmer, *A Bound for Error-Correcting Codes*, IBM J. Res. Dev. **4** (1960), no. 5,
  532–542, `doi:10.1147/rd.45.0532`.
* R. Hill and H. N. Ward, *A geometric approach to classifying Griesmer codes*, Des. Codes Cryptogr.
  **44** (2007), 169–196, `doi:10.1007/s10623-007-9086-1`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, `ISBN 978-0-521-78280-7`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `doi:10.1016/s0924-6509(08)x7030-8`, `ISBN 0-444-85193-3`.
* Xu Pan, Hao Chen, Hongwei Liu, Shengwei Liu, *Optimal Few-GHW Linear Codes and Their Subcode
  Support Weight Distributions*, arXiv:2408.10005 (2024) (source licensed under CC0 1.0).

## Tags

coding theory, Griesmer bound, ceiling division, geometric sum, tail splitting
-/

public section

namespace InformationTheory

open TauCeti

section CeilingAndPowerSums

/-- Geometric-series telescoping identity in `ℕ`:
`(q - 1) * ∑ a ∈ Finset.range n, q ^ a = q ^ n - 1`. -/
theorem sub_one_mul_sum_range_pow (q n : ℕ) :
    (q - 1) * ∑ a ∈ Finset.range n, q ^ a = q ^ n - 1 := by
  rw [← qBinom_one_right, mul_comm]
  exact qBinom_one_right_mul_sub_one q n

private lemma sum_finset_pow_lt_of_strictMonoOn {q j : ℕ} (hq : 2 ≤ q) (S : Finset ℕ)
    {f : ℕ → ℕ} (hf : StrictMonoOn f S) (hfj : ∀ i ∈ S, f i < j) :
    ∑ i ∈ S, q ^ f i ≤ q ^ j - 1 := by
  have hsub : S.image f ⊆ Finset.range j := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (hfj i hi)
  have himg : ∑ i ∈ S, q ^ f i = ∑ a ∈ S.image f, q ^ a :=
    (Finset.sum_image fun x hx y hy h ↦ hf.injOn hx hy h).symm
  have hle_sum : ∑ a ∈ S.image f, q ^ a ≤ ∑ a ∈ Finset.range j, q ^ a :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom := sub_one_mul_sum_range_pow q j
  have hmul : ∑ a ∈ Finset.range j, q ^ a ≤ (q - 1) * ∑ a ∈ Finset.range j, q ^ a :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- For `2 ≤ q`, any strictly monotone sequence `f : Fin m → ℕ` bounded above by `j` satisfies
`∑ i, q ^ f i ≤ q ^ j - 1`. -/
theorem sum_pow_lt_of_strictMono {q : ℕ} (hq : 2 ≤ q) {m j : ℕ} (f : Fin m → ℕ)
    (hf : StrictMono f) (hfj : ∀ i, f i < j) :
    ∑ i, q ^ f i ≤ q ^ j - 1 := by
  have hle_img :
      (Finset.univ : Finset (Fin m)).sum (fun i ↦ q ^ f i) =
        ∑ a ∈ (Finset.univ : Finset (Fin m)).image f, q ^ a :=
    (Finset.sum_image fun x _ y _ h ↦ hf.injective h).symm
  rw [hle_img]
  refine sum_finset_pow_lt_of_strictMonoOn hq _ (fun _ _ _ _ h ↦ h) fun a ha ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact hfj i

/-- For `2 ≤ q` and `1 ≤ j`, any strictly monotone sequence `f : Fin m → ℕ` with `1 ≤ f i < j`
satisfies `∑ i, q ^ f i ≤ q ^ j - 2`. -/
theorem sum_pow_lt_of_strictMono_pos {q : ℕ} (hq : 2 ≤ q) {m j : ℕ} (hj : 1 ≤ j)
    (f : Fin m → ℕ) (hf : StrictMono f) (hf1 : ∀ i, 1 ≤ f i) (hfj : ∀ i, f i < j) :
    ∑ i, q ^ f i ≤ q ^ j - 2 := by
  have hsub : (Finset.univ : Finset (Fin m)).image f ⊆ (Finset.range j).erase 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_erase.mpr ⟨by have := hf1 i; omega, Finset.mem_range.mpr (hfj i)⟩
  have hle_erase : ∑ a ∈ (Finset.univ : Finset (Fin m)).image f, q ^ a ≤
      ∑ a ∈ (Finset.range j).erase 0, q ^ a :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_image (fun x _ y _ h ↦ hf.injective h)] at hle_erase
  have herase_add : (∑ a ∈ (Finset.range j).erase 0, q ^ a) + 1 =
      ∑ a ∈ Finset.range j, q ^ a := by
    have hadd := Finset.add_sum_erase (Finset.range j) (fun a ↦ q ^ a) (Finset.mem_range.mpr hj)
    simp only [pow_zero] at hadd
    omega
  have hgeom := sub_one_mul_sum_range_pow q j
  have hmul : ∑ a ∈ Finset.range j, q ^ a ≤ (q - 1) * ∑ a ∈ Finset.range j, q ^ a :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma sum_Icc_pow_sub (q a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, q ^ (b - j) = ∑ i ∈ Finset.range (b + 1 - a), q ^ i := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) from rfl, Finset.sum_Ico_eq_sum_range]
  have hcon : ∀ j ∈ Finset.range (b + 1 - a),
      q ^ (b - (a + j)) = q ^ ((b + 1 - a) - 1 - j) := by
    intro j _
    rw [show b - (a + j) = (b + 1 - a) - 1 - j by omega]
  rw [Finset.sum_congr rfl hcon, Finset.sum_range_reflect (fun i ↦ q ^ i) (b + 1 - a)]

private lemma sum_Ico_add_tail_eq_pow_mul_sum_Ico (q m r : ℕ) (hr1 : 1 ≤ r) :
    ∑ a ∈ Finset.Ico (m + 1) (m + r), q ^ a = q ^ m * ∑ b ∈ Finset.Ico 1 r, q ^ b := by
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    show m + r - (m + 1) = r - 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← pow_add, show m + (1 + b) = m + 1 + b by omega]

private lemma sum_Ico_tail_eq_pow_mul_sum_Ico {q n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∑ a ∈ Finset.Ico (n - r + 1) n, q ^ a = q ^ (n - r) * ∑ b ∈ Finset.Ico 1 r, q ^ b := by
  have h := sum_Ico_add_tail_eq_pow_mul_sum_Ico q (n - r) r hr1
  rwa [show n - r + r = n by omega] at h

/-- **Base-$q$ Tail-Splitting Identity**: for `2 ≤ q`, `1 ≤ t`, a finite index set
`I : Finset ℕ`, and `g : ℕ → ℕ` strictly increasing on `I` with `∀ i ∈ I, g i < m`, setting
`D₀ := t * q ^ m - ∑ i ∈ I, q ^ g i`,
`c j := t * q ^ (m - j) - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)`, and
`R j := ∑ i ∈ I.filter (fun i ↦ g i < j), q ^ g i`, one has:
1. `D₀ = c j * q ^ j - R j`, `R j ≤ q ^ j - 1`, and `1 ≤ c j` for all `1 ≤ j ≤ m`;
2. `D₀ + ∑ j ∈ Finset.Icc 1 m, c j = t * ∑ a ∈ Finset.range (m + 1), q ^ a -
    ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a`;
3. `(∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a) ≤ t * ∑ a ∈ Finset.range (m + 1), q ^ a`. -/
theorem qAdicTailSplit {q t m : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (I : Finset ℕ) {g : ℕ → ℕ} (hg_mono : StrictMonoOn g I) (hg_lt : ∀ i ∈ I, g i < m) :
    let D₀ := t * q ^ m - ∑ i ∈ I, q ^ g i
    let c := fun j ↦ t * q ^ (m - j) - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)
    let R := fun j ↦ ∑ i ∈ I.filter (fun i ↦ g i < j), q ^ g i
    (∀ j ∈ Finset.Icc 1 m, D₀ = c j * q ^ j - R j ∧ R j ≤ q ^ j - 1 ∧ 1 ≤ c j) ∧
      (D₀ + ∑ j ∈ Finset.Icc 1 m, c j =
        t * ∑ a ∈ Finset.range (m + 1), q ^ a -
          ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a) ∧
      ((∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a) ≤
        t * ∑ a ∈ Finset.range (m + 1), q ^ a) := by
  intro D₀ c R
  have hq_pos : 0 < q := by omega
  -- Step 1: Bound the truncated tail sums `∑ i ∈ I, j ≤ g i ↦ q ^ (g i - j)` above by
  -- `q ^ (m - j) - 1` for every `j ≤ m`.
  have hB_bound : ∀ j ≤ m,
      (∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) ≤ q ^ (m - j) - 1 := by
    intro j hjm
    refine sum_finset_pow_lt_of_strictMonoOn hq _ ?_ fun i hi ↦ ?_
    · intro a ha b hb hab
      obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, hjb⟩ := Finset.mem_filter.mp hb
      change g a - j < g b - j
      have hlt := hg_mono haI hbI hab
      omega
    · obtain ⟨hiI, _⟩ := Finset.mem_filter.mp hi
      have hlt := hg_lt i hiI
      omega
  -- Step 2: Establish the single-level remainder identity `D₀ = c j * q ^ j - R j` and bounds
  -- for all `1 ≤ j ≤ m`.
  have hsplit : ∀ j ∈ Finset.Icc 1 m, D₀ = c j * q ^ j - R j ∧ R j ≤ q ^ j - 1 ∧ 1 ≤ c j := by
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hpart : ∑ i ∈ I, q ^ g i =
        (∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ g i) + R j := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ j ≤ g i) (fun i ↦ q ^ g i)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, not_le]
    have hhigh : ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ g i =
        q ^ j * ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hi).2]
    have hpow_m : q ^ m = q ^ (m - j) * q ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    have hB_le := hB_bound j hjm
    have hpow_mj_pos : 1 ≤ q ^ (m - j) := Nat.one_le_pow _ _ hq_pos
    have ht_mj : q ^ (m - j) ≤ t * q ^ (m - j) := Nat.le_mul_of_pos_left _ ht
    have hc_pos : 1 ≤ c j := by
      dsimp only [c]
      omega
    have hc_mul : c j * q ^ j =
        t * q ^ m - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ g i := by
      dsimp only [c]
      rw [Nat.mul_sub_right_distrib, mul_assoc t (q ^ (m - j)) (q ^ j), ← hpow_m,
        mul_comm _ (q ^ j), ← hhigh]
    have hR_le : R j ≤ q ^ j - 1 := by
      refine sum_finset_pow_lt_of_strictMonoOn hq _
        (hg_mono.mono (Finset.filter_subset _ _)) fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨?_, hR_le, hc_pos⟩
    dsimp only [D₀]
    omega
  refine ⟨hsplit, ?_⟩
  -- Step 3: Sum `c j` over `0 ≤ j ≤ m` (using `c 0 = D₀`) and exchange the double sum to obtain
  -- the geometric-series telescoping identity and domination inequality.
  have hc0 : c 0 = D₀ := by
    dsimp only [c, D₀]
    simp
  have hsum_range : D₀ + ∑ j ∈ Finset.Icc 1 m, c j = ∑ j ∈ Finset.range (m + 1), c j := by
    rw [← hc0, Finset.range_eq_Ico, show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl]
    exact (Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m) c).symm
  have hterm_le : ∀ j ∈ Finset.range (m + 1),
      (∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) ≤ t * q ^ (m - j) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hB_le := hB_bound j hjm
    have hpow_pos : 1 ≤ q ^ (m - j) := Nat.one_le_pow _ _ hq_pos
    have ht_le : q ^ (m - j) ≤ t * q ^ (m - j) := Nat.le_mul_of_pos_left _ ht
    omega
  have hsub_sum : ∑ j ∈ Finset.range (m + 1), c j =
      (∑ j ∈ Finset.range (m + 1), t * q ^ (m - j)) -
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j) := by
    have hadd : (∑ j ∈ Finset.range (m + 1), c j) +
        (∑ j ∈ Finset.range (m + 1), ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) =
        ∑ j ∈ Finset.range (m + 1), t * q ^ (m - j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hterm_le j hj)
    omega
  have hfirst : ∑ j ∈ Finset.range (m + 1), t * q ^ (m - j) =
      t * ∑ a ∈ Finset.range (m + 1), q ^ a := by
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_range_reflect (fun a ↦ q ^ a) (m + 1)
  have hsecond : (∑ j ∈ Finset.range (m + 1),
      ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) =
      ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a := by
    have hswap : (∑ j ∈ Finset.range (m + 1),
        ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ I,
          if j ≤ g i then q ^ (g i - j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : g i + 1 ≤ m + 1 := Nat.succ_le_succ (hg_lt i hi).le
    have hflt : (Finset.range (m + 1)).filter (fun j ↦ j ≤ g i) = Finset.range (g i + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hflt]
    exact Finset.sum_range_reflect (fun a ↦ q ^ a) (g i + 1)
  refine ⟨?_, ?_⟩
  · rw [hsum_range, hsub_sum, hfirst, hsecond]
  · rw [← hfirst, ← hsecond]
    exact Finset.sum_le_sum hterm_le

/-- **General $q$-Adic Tail-Splitting Ceiling-Division Sum**: for `2 ≤ q`, `1 ≤ t`, `1 ≤ r ≤ k`,
a finite index set `I : Finset ℕ`, `g : ℕ → ℕ` strictly increasing on `I` with
`∀ i ∈ I, g i < k - r`, and `δ ≤ 1` satisfying `δ = 1 → ∃ i₀ ∈ I, g i₀ = 0`, setting
`D₀ := t * q ^ (k - r) - ∑ i ∈ I, q ^ g i` and
`d_r := D₀ * (∑ b ∈ Finset.range r, q ^ b) + δ`, one has
`d_r + ∑ j ∈ Finset.Icc 1 (k - r), CeilDiv.ceilDiv ((q - 1) * d_r) (q ^ j * (q ^ r - 1)) =
  t * (∑ a ∈ Finset.range k, q ^ a) - (∑ i ∈ I, ∑ a ∈ Finset.range (g i + r), q ^ a) + δ`. -/
theorem qAdicTailSplit_ceilDiv_sum {q t k r δ : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (I : Finset ℕ) {g : ℕ → ℕ}
    (hg_mono : StrictMonoOn g I) (hg_lt : ∀ i ∈ I, g i < k - r)
    (hδ1 : δ ≤ 1) (hδ_zero : δ = 1 → ∃ i₀ ∈ I, g i₀ = 0) :
    let D₀ := t * q ^ (k - r) - ∑ i ∈ I, q ^ g i
    let d_r := D₀ * (∑ b ∈ Finset.range r, q ^ b) + δ
    d_r + ∑ j ∈ Finset.Icc 1 (k - r),
      CeilDiv.ceilDiv ((q - 1) * d_r) (q ^ j * (q ^ r - 1)) =
      t * (∑ a ∈ Finset.range k, q ^ a) -
        (∑ i ∈ I, ∑ a ∈ Finset.range (g i + r), q ^ a) + δ := by
  intro D₀ d_r
  obtain ⟨hsplit, hsum, _⟩ := qAdicTailSplit hq ht I hg_mono hg_lt
  set P : ℕ := ∑ b ∈ Finset.range r, q ^ b
  have hP_mul : (q - 1) * P = q ^ r - 1 := sub_one_mul_sum_range_pow q r
  have hqr_pos : 1 ≤ q ^ r - 1 := by
    have hq_le : q ≤ q ^ r := Nat.le_self_pow (by omega) q
    omega
  -- Step 1: Evaluate each ceiling summand `⌈(q - 1) d_r / (q ^ j (q ^ r - 1))⌉` as `c j` via
  -- `Nat.ceilDiv_mul_sub_of_lt`.
  have hceil : ∑ j ∈ Finset.Icc 1 (k - r),
      CeilDiv.ceilDiv ((q - 1) * d_r) (q ^ j * (q ^ r - 1)) =
      ∑ j ∈ Finset.Icc 1 (k - r),
        (t * q ^ (k - r - j) - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hD_eq, hR_le, hc_pos⟩ := hsplit j hj
    dsimp only at hD_eq hR_le hc_pos
    set c_j : ℕ := t * q ^ (k - r - j) - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j)
    set R_j : ℕ := ∑ i ∈ I.filter (fun i ↦ g i < j), q ^ g i
    have hR_lt : R_j < q ^ j := by
      have hqj1 : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
      omega
    have hhmul_eq : (q - 1) * d_r =
        (q ^ j * (q ^ r - 1)) * c_j - (R_j * (q ^ r - 1) - δ * (q - 1)) := by
      have hD_rw : D₀ * (q ^ r - 1) + δ * (q - 1) =
          (c_j * q ^ j - R_j) * (q ^ r - 1) + δ * (q - 1) := by
        rw [show D₀ = t * q ^ (k - r) - ∑ i ∈ I, q ^ g i from rfl, hD_eq]
      calc (q - 1) * d_r
          = (q - 1) * (D₀ * P + δ) := rfl
        _ = D₀ * ((q - 1) * P) + δ * (q - 1) := by ring
        _ = D₀ * (q ^ r - 1) + δ * (q - 1) := by rw [hP_mul]
        _ = (c_j * q ^ j - R_j) * (q ^ r - 1) + δ * (q - 1) := hD_rw
        _ = c_j * (q ^ j * (q ^ r - 1)) - R_j * (q ^ r - 1) + δ * (q - 1) := by
            rw [Nat.mul_sub_right_distrib, mul_assoc]
        _ = (q ^ j * (q ^ r - 1)) * c_j - (R_j * (q ^ r - 1) - δ * (q - 1)) := by
            have hR_le_prod : R_j ≤ c_j * q ^ j :=
              hR_lt.le.trans (Nat.le_mul_of_pos_left _ hc_pos)
            have h1 : R_j * (q ^ r - 1) ≤ c_j * (q ^ j * (q ^ r - 1)) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ hR_le_prod
            have h2 : δ * (q - 1) ≤ R_j * (q ^ r - 1) := by
              rcases Nat.eq_zero_or_pos δ with rfl | hδ_pos
              · simp
              · have hδ_one : δ = 1 := by omega
                obtain ⟨i₀, hi₀I, hi₀0⟩ := hδ_zero hδ_one
                have hi₀_mem : i₀ ∈ I.filter (fun i ↦ g i < j) := by
                  rw [Finset.mem_filter]
                  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                  exact ⟨hi₀I, by omega⟩
                have hR_ge : 1 ≤ R_j := by
                  have hle := Finset.single_le_sum (f := fun i ↦ q ^ g i)
                    (fun _ _ ↦ Nat.zero_le _) hi₀_mem
                  rw [hi₀0, pow_zero] at hle
                  exact hle
                have hq_le_qr : q - 1 ≤ q ^ r - 1 := by
                  have hq_le : q ≤ q ^ r := Nat.le_self_pow (by omega) q
                  omega
                calc δ * (q - 1) = q - 1 := by rw [hδ_one, one_mul]
                  _ ≤ q ^ r - 1 := hq_le_qr
                  _ = 1 * (q ^ r - 1) := (one_mul _).symm
                  _ ≤ R_j * (q ^ r - 1) := Nat.mul_le_mul_right _ hR_ge
            rw [mul_comm c_j (q ^ j * (q ^ r - 1))]
            set M : ℕ := q ^ j * (q ^ r - 1) * c_j
            set A : ℕ := R_j * (q ^ r - 1)
            have hAM : A ≤ M := by simpa [M, A, mul_comm] using h1
            omega
    have hrem_lt : R_j * (q ^ r - 1) - δ * (q - 1) < q ^ j * (q ^ r - 1) := by
      have h1 : R_j * (q ^ r - 1) < q ^ j * (q ^ r - 1) :=
        Nat.mul_lt_mul_of_pos_right hR_lt hqr_pos
      exact lt_of_le_of_lt (Nat.sub_le _ _) h1
    rw [hhmul_eq]
    exact Nat.ceilDiv_mul_sub_of_lt hrem_lt c_j
  -- Step 2: Split `D₀ * P = D₀ + D₀ * (P - 1)`, combine `D₀ + S_ceils` with the tail contribution
  -- `D₀ * (P - 1)`, and merge the disjoint `Finset.range` / `Finset.Ico` ranges.
  rw [hceil]
  change D₀ * P + δ + _ = _
  set S_ceils : ℕ := ∑ j ∈ Finset.Icc 1 (k - r),
    (t * q ^ (k - r - j) - ∑ i ∈ I.filter (fun i ↦ j ≤ g i), q ^ (g i - j))
  have hP_pos : 1 ≤ P := by
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr1
    have hle := Finset.single_le_sum (f := fun b ↦ q ^ b) (fun _ _ ↦ Nat.zero_le _) h0
    simpa [P] using hle
  have hsplit_P : D₀ * P = D₀ + D₀ * (P - 1) := by
    calc D₀ * P = D₀ * (1 + (P - 1)) := by rw [Nat.add_sub_of_le hP_pos]
      _ = D₀ + D₀ * (P - 1) := by ring
  have hP_sub : P - 1 = ∑ b ∈ Finset.Ico 1 r, q ^ b := by
    have hrange : P = 1 + ∑ b ∈ Finset.Ico 1 r, q ^ b := by
      simpa [P] using Finset.sum_eq_sum_Ico_succ_bot hr1 (fun b ↦ q ^ b)
    omega
  have hD_tail : D₀ * (P - 1) =
      t * (∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a) -
        ∑ i ∈ I, ∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a := by
    rw [hP_sub]
    dsimp only [D₀]
    rw [Nat.mul_sub_right_distrib, mul_assoc t (q ^ (k - r)) _,
      ← sum_Ico_tail_eq_pow_mul_sum_Ico hr1 hrk, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (sum_Ico_add_tail_eq_pow_mul_sum_Ico q (g i) r hr1).symm
  have hmerge_k : (∑ a ∈ Finset.range (k - r + 1), q ^ a) +
      (∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a) = ∑ a ∈ Finset.range k, q ^ a :=
    Finset.sum_range_add_sum_Ico (fun a ↦ q ^ a) (by omega : k - r + 1 ≤ k)
  have hmerge_u : ∀ i ∈ I, (∑ a ∈ Finset.range (g i + 1), q ^ a) +
      (∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a) = ∑ a ∈ Finset.range (g i + r), q ^ a := by
    intro i _
    exact Finset.sum_range_add_sum_Ico (fun a ↦ q ^ a) (by omega : g i + 1 ≤ g i + r)
  have hle_tail : (∑ i ∈ I, ∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a) ≤
      t * ∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a := by
    have hG_le : (∑ i ∈ I, q ^ g i) ≤ q ^ (k - r) - 1 :=
      sum_finset_pow_lt_of_strictMonoOn hq I hg_mono hg_lt
    have hG_le_t : (∑ i ∈ I, q ^ g i) ≤ t * q ^ (k - r) :=
      hG_le.trans ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ ht))
    calc (∑ i ∈ I, ∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a)
        = (∑ i ∈ I, q ^ g i) * ∑ b ∈ Finset.Ico 1 r, q ^ b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦
            sum_Ico_add_tail_eq_pow_mul_sum_Ico q (g i) r hr1
      _ ≤ (t * q ^ (k - r)) * ∑ b ∈ Finset.Ico 1 r, q ^ b :=
          Nat.mul_le_mul_right _ hG_le_t
      _ = t * ∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a := by
          rw [mul_assoc, ← sum_Ico_tail_eq_pow_mul_sum_Ico hr1 hrk]
  calc D₀ * P + δ + S_ceils
      = (D₀ + S_ceils) + D₀ * (P - 1) + δ := by rw [hsplit_P]; omega
    _ = (t * ∑ a ∈ Finset.range (k - r + 1), q ^ a -
          ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a) +
          (t * ∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a -
          ∑ i ∈ I, ∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a) + δ := by
        rw [hsum, hD_tail]
    _ = t * ∑ a ∈ Finset.range k, q ^ a -
          (∑ i ∈ I, ∑ a ∈ Finset.range (g i + r), q ^ a) + δ := by
        have hadd_u : (∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a) +
            (∑ i ∈ I, ∑ a ∈ Finset.Ico (g i + 1) (g i + r), q ^ a) =
            ∑ i ∈ I, ∑ a ∈ Finset.range (g i + r), q ^ a := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hmerge_u
        have hadd_t : t * ∑ a ∈ Finset.range (k - r + 1), q ^ a +
            t * ∑ a ∈ Finset.Ico (k - r + 1) k, q ^ a =
            t * ∑ a ∈ Finset.range k, q ^ a := by
          rw [← mul_add, hmerge_k]
        omega

/-- Rewriting `griesmerBound q k d` for `1 ≤ k` in terms of `CeilDiv.ceilDiv` over
`Finset.Icc 1 (k - 1)`. -/
theorem griesmerBound_eq_add_sum_ceilDiv (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    griesmerBound q k d = d + ∑ j ∈ Finset.Icc 1 (k - 1), CeilDiv.ceilDiv d (q ^ j) := by
  rw [griesmerBound_def]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq, Finset.range_eq_Ico]
  change (∑ j ∈ Finset.Ico 0 ((k - 1) + 1), (d + q ^ j - 1) / q ^ j) =
    d + ∑ j ∈ Finset.Ico 1 ((k - 1) + 1), CeilDiv.ceilDiv d (q ^ j)
  rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (k - 1))]
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- **Classical Griesmer Bound via $q$-Adic Tail Splitting**: for `2 ≤ q`, `1 ≤ t`, `1 ≤ k`, a
finite index set `I : Finset ℕ`, and `g : ℕ → ℕ` strictly increasing on `I` with
`∀ i ∈ I, g i < k - 1`, setting `d := t * q ^ (k - 1) - ∑ i ∈ I, q ^ g i` gives
`griesmerBound q k d = t * (∑ a ∈ Finset.range k, q ^ a) -
  ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a`. -/
theorem qAdicTailSplit_griesmerBound_eq {q t k : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hk : 1 ≤ k) (I : Finset ℕ) {g : ℕ → ℕ}
    (hg_mono : StrictMonoOn g I) (hg_lt : ∀ i ∈ I, g i < k - 1) :
    let d := t * q ^ (k - 1) - ∑ i ∈ I, q ^ g i
    griesmerBound q k d =
      t * (∑ a ∈ Finset.range k, q ^ a) -
        ∑ i ∈ I, ∑ a ∈ Finset.range (g i + 1), q ^ a := by
  intro d
  have h := qAdicTailSplit_ceilDiv_sum hq ht (r := 1) le_rfl hk I hg_mono hg_lt
    (Nat.zero_le 1) (fun h0 ↦ absurd h0 (by omega))
  have hq1 : 0 < q - 1 := by omega
  have hP1 : ∑ b ∈ Finset.range 1, q ^ b = 1 := by simp
  have hceil_eq : ∀ j : ℕ,
      CeilDiv.ceilDiv ((q - 1) * d) (q ^ j * (q ^ 1 - 1)) = CeilDiv.ceilDiv d (q ^ j) := by
    intro j
    have hqj : 0 < q ^ j := Nat.pow_pos (by omega)
    rw [pow_one]
    apply le_antisymm
    · rw [ceilDiv_le_iff_le_mul (Nat.mul_pos hqj hq1), mul_comm (q ^ j) (q - 1),
        mul_assoc (q - 1)]
      exact Nat.mul_le_mul_left (q - 1) ((ceilDiv_le_iff_le_mul hqj).mp le_rfl)
    · rw [ceilDiv_le_iff_le_mul hqj]
      refine Nat.le_of_mul_le_mul_left ?_ hq1
      rw [← mul_assoc (q - 1), mul_comm (q - 1) (q ^ j)]
      exact (ceilDiv_le_iff_le_mul (Nat.mul_pos hqj hq1)).mp le_rfl
  dsimp only at h
  rw [hP1, mul_one, add_zero] at h
  simp only [add_zero] at h
  rw [griesmerBound_eq_add_sum_ceilDiv q hk]
  dsimp only [d]
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hceil_eq j).symm

/-- **Linear-Remainder Ceiling-Division Sum**: for `r < q * b`,
`∑ j ∈ Finset.Icc 1 n, CeilDiv.ceilDiv (c * q ^ n * b - r) (q ^ j * b) =
  c * ∑ a ∈ Finset.range n, q ^ a`. -/
theorem sum_ceilDiv_mul_pow_sub_of_lt {q b r : ℕ} (c n : ℕ) (hr : r < q * b) :
    ∑ j ∈ Finset.Icc 1 n, CeilDiv.ceilDiv (c * q ^ n * b - r) (q ^ j * b) =
      c * ∑ a ∈ Finset.range n, q ^ a := by
  have hceil : ∑ j ∈ Finset.Icc 1 n, CeilDiv.ceilDiv (c * q ^ n * b - r) (q ^ j * b) =
      ∑ j ∈ Finset.Icc 1 n, c * q ^ (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    have hpow_split : q ^ n = q ^ (n - j) * q ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hdecomp : c * q ^ n * b - r = (q ^ j * b) * (c * q ^ (n - j)) - r := by
      rw [hpow_split]
      ring_nf
    have hrem_lt : r < q ^ j * b := by
      have hqj : q ≤ q ^ j := Nat.le_self_pow (by omega) q
      exact hr.trans_le (Nat.mul_le_mul_right b hqj)
    rw [hdecomp]
    exact Nat.ceilDiv_mul_sub_of_lt hrem_lt (c * q ^ (n - j))
  rw [hceil, ← Finset.mul_sum]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa [Nat.sub_add_cancel hn] using sum_Icc_pow_sub q 1 n

/-- **Griesmer Bound for Linear Subtractions `c * q ^ (k - 1) - m` (`m < q`)**:
for `2 ≤ k`, `1 ≤ c`, and `m < q`,
`griesmerBound q k (c * q ^ (k - 1) - m) = c * ∑ a ∈ Finset.range k, q ^ a - m`. -/
theorem griesmerBound_mul_pow_sub_of_lt {q k c m : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hmq : m < q) :
    griesmerBound q k (c * q ^ (k - 1) - m) = c * ∑ a ∈ Finset.range k, q ^ a - m := by
  have hq_le_pow : q ≤ c * q ^ (k - 1) :=
    (Nat.le_self_pow (by omega) q).trans (Nat.le_mul_of_pos_left _ hc)
  have hm_le : m ≤ c * q ^ (k - 1) := hmq.le.trans hq_le_pow
  rw [griesmerBound_eq_add_sum_ceilDiv q (by omega)]
  have hsum := sum_ceilDiv_mul_pow_sub_of_lt (q := q) (b := 1) (r := m) c (k - 1)
    (by simpa using hmq)
  simp only [mul_one] at hsum
  have hrange_k : ∑ a ∈ Finset.range k, q ^ a =
      (∑ a ∈ Finset.range (k - 1), q ^ a) + q ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    conv_lhs => rw [hk_eq, Finset.sum_range_succ]
  rw [hsum, hrange_k, mul_add]
  omega

/-- **Griesmer Bound at Boundary Subtraction `c * q ^ (k - 1) - q`**:
for `2 ≤ q`, `2 ≤ k`, and `1 ≤ c`,
`griesmerBound q k (c * q ^ (k - 1) - q) = c * ∑ a ∈ Finset.range k, q ^ a - q - 1`. -/
theorem griesmerBound_mul_pow_sub_self {q k c : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    griesmerBound q k (c * q ^ (k - 1) - q) = c * ∑ a ∈ Finset.range k, q ^ a - q - 1 := by
  have hq_pos : 0 < q := by omega
  have hk_sub : (k - 2) + 1 = k - 1 := by omega
  have h1_pred : 1 ≤ c * q ^ (k - 2) := Nat.mul_pos hc (Nat.pow_pos hq_pos)
  have hq_le_pred : q ≤ c * q ^ (k - 2) * q := Nat.le_mul_of_pos_left q h1_pred
  have hq_le_pow : q ≤ c * q ^ (k - 1) := by
    rwa [mul_assoc, ← pow_succ, hk_sub] at hq_le_pred
  set d := c * q ^ (k - 1) - q
  rw [griesmerBound_eq_add_sum_ceilDiv q (by omega)]
  have hIcc_split : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 (k - 1) := by simp
  have hj1 : CeilDiv.ceilDiv d (q ^ 1) = c * q ^ (k - 2) - 1 := by
    have hdecomp : d = (c * q ^ (k - 2) - 1) * q := by
      dsimp only [d]
      rw [← hk_sub, pow_succ, ← mul_assoc, Nat.mul_sub_right_distrib, one_mul]
    rw [pow_one, hdecomp, Nat.ceilDiv_eq_add_pred_div]
    rw [show (c * q ^ (k - 2) - 1) * q + q - 1 = (q - 1) + (c * q ^ (k - 2) - 1) * q by omega,
      Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (by omega), zero_add]
  have htail : ∑ j ∈ Finset.Icc 2 (k - 1), CeilDiv.ceilDiv d (q ^ j) =
      ∑ j ∈ Finset.Icc 2 (k - 1), c * q ^ (k - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj2, hjk⟩ := Finset.mem_Icc.mp hj
    have hpow_split : q ^ (k - 1) = q ^ (k - 1 - j) * q ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    have hdecomp : d = q ^ j * (c * q ^ (k - 1 - j)) - q := by
      dsimp only [d]
      rw [hpow_split]
      ring_nf
    have hqj : q < q ^ j := by
      have hq2 : q < q ^ 2 := by nlinarith
      exact hq2.trans_le (Nat.pow_le_pow_right hq_pos hj2)
    rw [hdecomp]
    exact Nat.ceilDiv_mul_sub_of_lt hqj (c * q ^ (k - 1 - j))
  have hsum_icc : ∑ j ∈ Finset.Icc 2 (k - 1), c * q ^ (k - 1 - j) =
      c * ∑ a ∈ Finset.range (k - 2), q ^ a := by
    rw [← Finset.mul_sum]
    congr 1
    simpa [show k - 1 + 1 - 2 = k - 2 by omega] using sum_Icc_pow_sub q 2 (k - 1)
  have hrange_k : ∑ a ∈ Finset.range k, q ^ a =
      (∑ a ∈ Finset.range (k - 2), q ^ a) + q ^ (k - 2) + q ^ (k - 1) := by
    have hk_eq : k = (k - 2) + 1 + 1 := by omega
    conv_lhs => rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← hk_sub]
  rw [hIcc_split, Finset.sum_insert h1_not, hj1, htail, hsum_icc, hrange_k, mul_add, mul_add]
  dsimp only [d]
  omega

end CeilingAndPowerSums

section ConcreteWitnesses

/-- Joint non-vacuity and concrete evaluation witness for `qAdicTailSplit_griesmerBound_eq`,
`qAdicTailSplit_ceilDiv_sum`, `sum_ceilDiv_mul_pow_sub_of_lt`,
`griesmerBound_mul_pow_sub_of_lt`, and `griesmerBound_mul_pow_sub_self`. -/
theorem griesmerBound_ceilingSum_witnesses :
    (griesmerBound 2 4 (2 * 2 ^ 3 - ∑ i ∈ Finset.Icc 1 2, 2 ^ i) = 20) ∧
      (let D₀ := 2 * 2 ^ 2 - ∑ i ∈ ({2} : Finset ℕ), 2 ^ (i - 2)
       let d₂ := D₀ * (∑ b ∈ Finset.range 2, 2 ^ b) + 1
       d₂ + ∑ j ∈ Finset.Icc 1 2, CeilDiv.ceilDiv ((2 - 1) * d₂) (2 ^ j * (2 ^ 2 - 1)) = 28) ∧
      ((4 ^ 2 * 3 - 3) + ∑ j ∈ Finset.Icc 1 2,
        CeilDiv.ceilDiv (4 ^ 2 * 3 - 3) (4 ^ j * 3) = 50) ∧
      (griesmerBound 4 3 (1 * 4 ^ 2 - 3) = 18 ∧ griesmerBound 3 3 (1 * 3 ^ 2 - 3) = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := qAdicTailSplit_griesmerBound_eq (q := 2) (t := 2) (k := 4) le_rfl (by decide)
      (by decide) (Finset.Icc 1 2) (g := id)
      (fun _ _ _ _ hab ↦ hab) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; change i < 4 - 1; omega)
    exact h.trans (by decide)
  · dsimp only
    have h := qAdicTailSplit_ceilDiv_sum (q := 2) (t := 2) (k := 4) (r := 2) (δ := 1)
      le_rfl (by decide) (by decide) (by decide) ({2} : Finset ℕ) (g := fun i ↦ i - 2)
      (fun a ha b hb hab ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        omega)
      (fun i hi ↦ by rw [Finset.mem_singleton] at hi; omega)
      le_rfl (fun _ ↦ ⟨2, Finset.mem_singleton_self 2, rfl⟩)
    exact h.trans (by decide)
  · have h := sum_ceilDiv_mul_pow_sub_of_lt (q := 4) (b := 3) (r := 3) 1 2 (by decide)
    rw [one_mul] at h
    rw [h]
    decide
  · exact (griesmerBound_mul_pow_sub_of_lt (q := 4) (k := 3) (c := 1) (m := 3)
      (by decide) le_rfl (by decide)).trans (by decide)
  · exact (griesmerBound_mul_pow_sub_self (q := 3) (k := 3) (c := 1)
      (by decide) (by decide) le_rfl).trans (by decide)

end ConcreteWitnesses

end InformationTheory
