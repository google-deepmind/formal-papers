/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Nat.Popcount
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.Combinatorics.Additive.ProgressionDensity

/-!
# Binary Carry-Stop Periodicity, Natural Density, and Cusick's Digit-Sum Conjecture

For `t : ℕ`, let `Nat.cusickSet t` denote `{n : ℕ | n.popcount ≤ (n + t).popcount}`. Building on
`PaperLib.Data.Nat.Popcount`, `AsymptoticDensity`, and `ProgressionDensity`, this module proves
carry-stop dyadic periodicity for `Nat.cusickSet t`, establishes existence of its asymptotic natural
density `Nat.cusickDensity t` for all `t : ℕ` with `O(t / 2 ^ k)` dyadic prefix convergence, derives
closed forms at `0` and `2 ^ k` via dyadic shift invariance, and defines `Nat.CusickConjecture`
unconditionally under standard Lean axioms.

## Main definitions

* `Nat.cusickSet`: the set `{n : ℕ | n.popcount ≤ (n + t).popcount}` of natural numbers whose
  binary Hamming weight does not decrease upon adding `t`.
* `Nat.cusickDensity`: the asymptotic natural density `c_t` of `Nat.cusickSet t`.
* `Nat.CusickConjecture`: Cusick's conjecture `∀ t : ℕ, 1 / 2 < Nat.cusickDensity t`.

## Main results

* `Nat.popcount_two_pow_mul_add`, `Nat.mem_cusickSet_of_add_lt_two_pow`: disjoint dyadic block
  Hamming weight and carry-stop dyadic periodicity.
* `Nat.exists_hasAsymptoticDensity_cusickSet`, `Nat.hasAsymptoticDensity_cusickSet`,
  `Nat.abs_cusickDensity_sub_natInitialDensity_two_pow_le`: existence of `c_t` (Bésineau, 1972;
  Drmota, Kauers, and Spiegelhofer, 2016) and dyadic prefix bound `|c_t - D(2 ^ k)| ≤ t / 2 ^ k`.
* `Nat.mem_cusickSet_two_mul`, `Nat.mem_cusickSet_one`, `Nat.cusickSet_one`: doubling pullback and
  characterization at `t = 1`.
* `Nat.cusickDensity_zero`, `Nat.cusickDensity_two_mul`, `Nat.cusickDensity_two_pow_mul`,
  `Nat.cusickDensity_one`, `Nat.cusickDensity_two_pow`, `Nat.half_lt_cusickDensity_zero`,
  `Nat.half_lt_cusickDensity_two_pow`: dyadic scale invariance `c_{2t} = c_t` and closed forms
  `c_0 = 1` and `c_{2^k} = 3 / 4`.
* `Nat.cusickConjecture_iff_exists_hasAsymptoticDensity`, `Nat.cusickConjecture_iff_odd`,
  `Nat.CusickConjecture.cusickDensity_pos`, `Nat.CusickConjecture.infinite_cusickSet`,
  `Nat.CusickConjecture.cusickDensity_compl_lt_half`: odd-shift reduction and conditional density
  consequences of `Nat.CusickConjecture`.

## References

* J. Bésineau, *Indépendance statistique d'ensembles liés à la fonction "somme des chiffres"*,
  Acta Arithmetica **20** (1972), 401–416, doi:10.4064/aa-20-4-401-416.
* M. Drmota, M. Kauers, and L. Spiegelhofer, *On a conjecture of Cusick concerning the sum of digits
  of $n$ and $n+t$*, SIAM J. Discrete Math. **30** (2016), no. 2, 621–649,
  doi:10.1137/15m1041857.
* Bartosz Sobolewski, *On the behavior of binary block-counting functions under addition*,
  arXiv:2412.15851 (2024) (source licensed under CC BY 4.0).

## Tags

binary Hamming weight, popcount, sum of digits, natural density, Cusick conjecture
-/

public section

namespace Nat

open Set ProbabilityTheory

/-! ### Dyadic block decomposition and Cusick's non-decreasing Hamming-weight set -/

/-- When `r < 2 ^ k`, `(2 ^ k * q + r).popcount = q.popcount + r.popcount`. -/
theorem popcount_two_pow_mul_add {k q r : ℕ} (hr : r < 2 ^ k) :
    (2 ^ k * q + r).popcount = q.popcount + r.popcount := by
  have hland : (2 ^ k * q) &&& r = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hik : i < k
    · simp [Nat.testBit_two_pow_mul, Nat.not_le_of_gt hik]
    · have hri : r < 2 ^ i := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
      simp [Nat.testBit_lt_two_pow hri]
  rw [popcount_add_eq_iff_land_eq_zero.mpr hland, popcount_two_pow_mul]

/-- The set `{n : ℕ | n.popcount ≤ (n + t).popcount}` of integers with non-decreasing binary
Hamming weight upon adding `t`. -/
@[expose]
def cusickSet (t : ℕ) : Set ℕ := {n : ℕ | n.popcount ≤ (n + t).popcount}

/-- Definitional expansion of `Nat.cusickSet`. -/
theorem cusickSet_def (t : ℕ) : cusickSet t = {n : ℕ | n.popcount ≤ (n + t).popcount} := by rfl

/-- Membership characterization for `Nat.cusickSet`. -/
@[simp, grind =]
theorem mem_cusickSet {t n : ℕ} : n ∈ cusickSet t ↔ n.popcount ≤ (n + t).popcount := by rfl

/-- At shift `t = 0`, every natural number belongs to `Nat.cusickSet 0`. -/
@[simp, grind =]
theorem cusickSet_zero : cusickSet 0 = Set.univ := by ext n; simp

/-- Zero belongs to `Nat.cusickSet t` for every shift `t : ℕ`. -/
theorem zero_mem_cusickSet (t : ℕ) : 0 ∈ cusickSet t := by simp

/-- **Carry-stop dyadic periodicity**: if `n % 2 ^ k + t < 2 ^ k`, no binary carry propagates past
bit `k - 1` when adding `t` to `n`, so membership in `Nat.cusickSet t` depends only on `n % 2 ^ k`.
-/
theorem mem_cusickSet_of_add_lt_two_pow {t k n : ℕ} (h : n % 2 ^ k + t < 2 ^ k) :
    n ∈ cusickSet t ↔ n % 2 ^ k ∈ cusickSet t := by
  have hr : n % 2 ^ k < 2 ^ k := lt_of_le_of_lt (Nat.le_add_right _ t) h
  have hn : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have hnt : n + t = 2 ^ k * (n / 2 ^ k) + (n % 2 ^ k + t) := by omega
  have hp1 : n.popcount = (n / 2 ^ k).popcount + (n % 2 ^ k).popcount :=
    (congrArg popcount hn).trans (popcount_two_pow_mul_add hr)
  have hp2 : (n + t).popcount = (n / 2 ^ k).popcount + (n % 2 ^ k + t).popcount :=
    (congrArg popcount hnt).trans (popcount_two_pow_mul_add h)
  simp only [mem_cusickSet, hp1, hp2]
  omega

/-! ### Existence of the asymptotic natural density of `cusickSet t` -/

private theorem dyadic_density_bounds_cusickSet (t k : ℕ) :
    ∃ a : ℝ, a ≤ lowerAsymptoticDensity (cusickSet t) ∧
      Dynamics.upperNaturalDensity (cusickSet t) ≤ a + (t : ℝ) / (2 : ℝ) ^ k ∧
      a ≤ natInitialDensity (cusickSet t) (2 ^ k) ∧
      natInitialDensity (cusickSet t) (2 ^ k) ≤ a + (t : ℝ) / (2 : ℝ) ^ k := by
  classical
  -- Step 1: Partition residues modulo `M = 2 ^ k` into good (`r.val + t < M`) and bad (`≥ M`).
  let M : ℕ := 2 ^ k
  have hM_pos : 0 < M := Nat.two_pow_pos k
  have hM0 : M ≠ 0 := Nat.pos_iff_ne_zero.mp hM_pos
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have : NeZero M := ⟨hM0⟩
  let Rgood : Finset (ZMod M) := Finset.univ.filter fun r : ZMod M ↦ r.val + t < M
  let Rbad : Finset (ZMod M) := Finset.univ.filter fun r : ZMod M ↦ ¬ (r.val + t < M)
  let Rpos : Finset (ZMod M) := Rgood.filter fun r : ZMod M ↦ r.val ∈ cusickSet t
  let Rneg : Finset (ZMod M) := Rgood.filter fun r : ZMod M ↦ r.val ∉ cusickSet t
  have hpart_good : Rpos.card + Rneg.card = Rgood.card :=
    Finset.card_filter_add_card_filter_not (s := Rgood) (fun r : ZMod M ↦ r.val ∈ cusickSet t)
  have hpart_univ : Rgood.card + Rbad.card = M := by
    simpa [Rgood, Rbad, ZMod.card] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod M))) (fun r : ZMod M ↦ r.val + t < M)
  have hbad_le : Rbad.card ≤ t := by
    have hmaps : ∀ r ∈ Rbad, M - 1 - r.val ∈ Finset.range t := fun r hr ↦ by
      have hnot := (Finset.mem_filter.mp hr).2
      have hlt := ZMod.val_lt r
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun r : ZMod M ↦ M - 1 - r.val) Rbad := fun r₁ _ r₂ _ heq ↦ by
      dsimp only at heq
      have hr₁ := ZMod.val_lt r₁
      have hr₂ := ZMod.val_lt r₂
      exact ZMod.val_injective M (by omega)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range t)
  -- Step 2: Compare periodic residue classes against lower and upper asymptotic densities.
  have hsub_pos : {n : ℕ | (n : ZMod M) ∈ Rpos} ⊆ cusickSet t := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn
    have hlt : n % M + t < M := by simpa [ZMod.val_natCast] using (Finset.mem_filter.mp hn'.1).2
    exact (mem_cusickSet_of_add_lt_two_pow hlt).mpr (by simpa [ZMod.val_natCast] using hn'.2)
  have hsub_neg : {n : ℕ | (n : ZMod M) ∈ Rneg} ⊆ (cusickSet t)ᶜ := fun n hn hmem_n ↦ by
    have hn' := Finset.mem_filter.mp hn
    have hlt : n % M + t < M := by simpa [ZMod.val_natCast] using (Finset.mem_filter.mp hn'.1).2
    have hnot : n % M ∉ cusickSet t := by simpa [ZMod.val_natCast] using hn'.2
    exact hnot ((mem_cusickSet_of_add_lt_two_pow hlt).mp hmem_n)
  have hd_pos : (Rpos.card : ℝ) / (M : ℝ) ≤ lowerAsymptoticDensity (cusickSet t) :=
    (hasAsymptoticDensity_setOf_natCast_mem hM0 Rpos).le_lowerAsymptoticDensity_of_subset hsub_pos
  have hd_neg : (Rneg.card : ℝ) / (M : ℝ) ≤ 1 - Dynamics.upperNaturalDensity (cusickSet t) := by
    rw [← lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity]
    exact (hasAsymptoticDensity_setOf_natCast_mem hM0
      Rneg).le_lowerAsymptoticDensity_of_subset hsub_neg
  have hupper_le : Dynamics.upperNaturalDensity (cusickSet t) ≤
      (Rpos.card : ℝ) / (M : ℝ) + (t : ℝ) / (M : ℝ) := by
    have hsum_real : (Rpos.card : ℝ) + (Rneg.card : ℝ) + (Rbad.card : ℝ) = (M : ℝ) := by
      exact_mod_cast (show Rpos.card + Rneg.card + Rbad.card = M by omega)
    have hpos_add_bad : (Rpos.card : ℝ) / (M : ℝ) + (Rbad.card : ℝ) / (M : ℝ) =
        1 - (Rneg.card : ℝ) / (M : ℝ) := by
      rw [← add_div, show (Rpos.card : ℝ) + (Rbad.card : ℝ) = (M : ℝ) - (Rneg.card : ℝ) by
        linarith [hsum_real], sub_div, div_self hM_real.ne']
    have hbad_div_le : (Rbad.card : ℝ) / (M : ℝ) ≤ (t : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbad_le) hM_real.le
    linarith [hd_neg, hpos_add_bad, hbad_div_le]
  -- Step 3: Sandwich the prefix count on `[0, 2 ^ k)` between `Rpos.card` and `Rpos.card + t`.
  have hcount_lo : Rpos.card ≤ natInitialCount (cusickSet t) M := by
    rw [natInitialCount_eq_card_filter]
    refine Finset.card_le_card_of_injOn ZMod.val (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt r), (Finset.mem_filter.mp hr).2⟩)
      fun _ _ _ _ h ↦ ZMod.val_injective M h
  have hcount_hi : natInitialCount (cusickSet t) M ≤ Rpos.card + t := by
    rw [natInitialCount_eq_card_filter]
    have hmaps : ∀ m ∈ (Finset.range M).filter (· ∈ cusickSet t), (m : ZMod M) ∈ Rpos ∪ Rbad :=
      fun m hm ↦ by
        obtain ⟨hm_lt, hm_mem⟩ := Finset.mem_filter.mp hm
        have hval : ((m : ZMod M)).val = m := ZMod.val_natCast_of_lt (Finset.mem_range.mp hm_lt)
        by_cases hlt : m + t < M
        · have hlt' : ((m : ZMod M)).val + t < M := by rwa [hval]
          have hm_mem' : ((m : ZMod M)).val ∈ cusickSet t := by rwa [hval]
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, hm_mem'⟩)
        · have hlt' : ¬ (((m : ZMod M)).val + t < M) := by rwa [hval]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
    have hinj : Set.InjOn (fun m : ℕ ↦ (m : ZMod M))
        ((Finset.range M).filter (· ∈ cusickSet t)) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      dsimp only at heq
      have hv₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1)
      have hv₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1)
      rw [← hv₁, ← hv₂, heq]
    have hle_union := (Finset.card_le_card_of_injOn _ hmaps hinj).trans (Finset.card_union_le _ _)
    omega
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ k := by dsimp [M]; push_cast; rfl
  have hpow_cast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  refine ⟨(Rpos.card : ℝ) / (2 : ℝ) ^ k, by rwa [← hM_cast], by rwa [← hM_cast], ?_, ?_⟩
  · rw [natInitialDensity_def, hpow_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount_lo) (by positivity)
  · rw [natInitialDensity_def, hpow_cast, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount_hi) (by positivity)

private theorem le_zero_of_forall_le_div_two_pow {c Δ : ℝ} (h : ∀ k : ℕ, Δ ≤ c / (2 : ℝ) ^ k) :
    Δ ≤ 0 := by
  by_contra! hΔ
  obtain ⟨k, hk⟩ := exists_nat_gt (c / Δ)
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hc_lt : c < (k : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hk
  have hdiv_lt : c / (2 : ℝ) ^ k < Δ :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hk_lt_pow, hc_lt, hΔ])
  exact absurd (h k) (not_le_of_gt hdiv_lt)

/-- **Existence of Cusick's asymptotic natural density** (Bésineau, 1972; Drmota, Kauers, and
Spiegelhofer, 2016): for every shift `t : ℕ`, `Nat.cusickSet t` admits an asymptotic density. -/
theorem exists_hasAsymptoticDensity_cusickSet (t : ℕ) :
    ∃ c : ℝ, HasAsymptoticDensity (cusickSet t) c := by
  rw [exists_hasAsymptoticDensity_iff_lower_eq_upper]
  refine le_antisymm (lowerAsymptoticDensity_le_upperNaturalDensity _) ?_
  rw [← sub_nonpos]
  refine le_zero_of_forall_le_div_two_pow (c := (t : ℝ)) fun k ↦ ?_
  obtain ⟨_, ha_lo, ha_hi, -, -⟩ := dyadic_density_bounds_cusickSet t k
  linarith [ha_lo, ha_hi]

/-- The asymptotic natural density `c_t` of `{n : ℕ | n.popcount ≤ (n + t).popcount}`. -/
@[expose]
noncomputable def cusickDensity (t : ℕ) : ℝ := setAsymptoticDensity (cusickSet t)

/-- Definitional expansion of `Nat.cusickDensity`. -/
theorem cusickDensity_def (t : ℕ) :
    cusickDensity t = setAsymptoticDensity (cusickSet t) := by rfl

/-- For every `t : ℕ`, `Nat.cusickSet t` has asymptotic natural density `Nat.cusickDensity t`. -/
theorem hasAsymptoticDensity_cusickSet (t : ℕ) :
    HasAsymptoticDensity (cusickSet t) (cusickDensity t) := by
  obtain ⟨c, hc⟩ := exists_hasAsymptoticDensity_cusickSet t
  rwa [cusickDensity_def, hc.setAsymptoticDensity_eq]

/-- For every `t : ℕ`, `(Nat.cusickSet t)ᶜ` has asymptotic natural density `1 - cusickDensity t`. -/
theorem hasAsymptoticDensity_cusickSet_compl (t : ℕ) :
    HasAsymptoticDensity (cusickSet t)ᶜ (1 - cusickDensity t) :=
  (hasAsymptoticDensity_cusickSet t).compl

/-- Totalized asymptotic density of `(Nat.cusickSet t)ᶜ`. -/
theorem setAsymptoticDensity_cusickSet_compl (t : ℕ) :
    setAsymptoticDensity (cusickSet t)ᶜ = 1 - cusickDensity t :=
  (hasAsymptoticDensity_cusickSet_compl t).setAsymptoticDensity_eq

/-- For every shift `t : ℕ`, `0 ≤ Nat.cusickDensity t`. -/
theorem cusickDensity_nonneg (t : ℕ) : 0 ≤ cusickDensity t :=
  (hasAsymptoticDensity_cusickSet t).nonneg

/-- For every shift `t : ℕ`, `Nat.cusickDensity t ≤ 1`. -/
theorem cusickDensity_le_one (t : ℕ) : cusickDensity t ≤ 1 :=
  (hasAsymptoticDensity_cusickSet t).le_one

/-- **Quantitative dyadic prefix bound**: for all `t, k : ℕ`, the empirical density of
`Nat.cusickSet t` on `{0, ..., 2 ^ k - 1}` approximates `Nat.cusickDensity t` within `t / 2 ^ k`. -/
theorem abs_cusickDensity_sub_natInitialDensity_two_pow_le (t k : ℕ) :
    |cusickDensity t - natInitialDensity (cusickSet t) (2 ^ k)| ≤ (t : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨a, ha_lo, ha_hi, hn_lo, hn_hi⟩ := dyadic_density_bounds_cusickSet t k
  have hc_lo : a ≤ cusickDensity t := by
    rwa [← (hasAsymptoticDensity_cusickSet t).lowerAsymptoticDensity_eq]
  have hc_hi : cusickDensity t ≤ a + (t : ℝ) / (2 : ℝ) ^ k := by
    rwa [← (hasAsymptoticDensity_cusickSet t).upperNaturalDensity_eq]
  exact abs_le.mpr ⟨by linarith [hc_hi, hn_lo], by linarith [hc_lo, hn_hi]⟩

/-! ### Dyadic scale invariance and unconditional closed-form evaluations -/

/-- Doubling the shift `t` pulls back `Nat.cusickSet` along integer halving. -/
theorem mem_cusickSet_two_mul {t n : ℕ} : n ∈ cusickSet (2 * t) ↔ n / 2 ∈ cusickSet t := by
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · have hn : n = 2 * (n / 2) := by omega
    have hnt : n + 2 * t = 2 * (n / 2 + t) := by omega
    have hp1 : n.popcount = (n / 2).popcount := (congrArg popcount hn).trans (popcount_two_mul _)
    have hp2 : (n + 2 * t).popcount = (n / 2 + t).popcount :=
      (congrArg popcount hnt).trans (popcount_two_mul _)
    simp only [mem_cusickSet, hp1, hp2]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hnt : n + 2 * t = 2 * (n / 2 + t) + 1 := by omega
    have hp1 : n.popcount = (n / 2).popcount + 1 :=
      (congrArg popcount hn).trans (popcount_two_mul_add_one _)
    have hp2 : (n + 2 * t).popcount = (n / 2 + t).popcount + 1 :=
      (congrArg popcount hnt).trans (popcount_two_mul_add_one _)
    simp only [mem_cusickSet, hp1, hp2]
    omega

private theorem natInitialCount_cusickSet_two_mul (t m : ℕ) :
    natInitialCount (cusickSet (2 * t)) (2 * m) = 2 * natInitialCount (cusickSet t) m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, natInitialCount_def, Finset.sum_range_succ,
      Finset.sum_range_succ, ← natInitialCount_def, ih, natInitialCount_def (cusickSet t) (m + 1),
      Finset.sum_range_succ, ← natInitialCount_def]
    have hm0 : 2 * m ∈ cusickSet (2 * t) ↔ m ∈ cusickSet t := by
      rw [mem_cusickSet_two_mul, Nat.mul_div_right m (by decide)]
    have hm1 : 2 * m + 1 ∈ cusickSet (2 * t) ↔ m ∈ cusickSet t := by
      rw [mem_cusickSet_two_mul, show (2 * m + 1) / 2 = m by omega]
    have hi0 : (cusickSet (2 * t)).indicator (1 : ℕ → ℕ) (2 * m) = (cusickSet t).indicator 1 m := by
      simp only [Set.indicator_apply, hm0, Pi.one_apply]
    have hi1 : (cusickSet (2 * t)).indicator (1 : ℕ → ℕ) (2 * m + 1) =
        (cusickSet t).indicator 1 m := by simp only [Set.indicator_apply, hm1, Pi.one_apply]
    rw [hi0, hi1]
    ring

/-- At shift `t = 0`, `Nat.cusickDensity 0 = 1`. -/
@[simp, grind =]
theorem cusickDensity_zero : cusickDensity 0 = 1 := by
  rw [cusickDensity_def, cusickSet_zero, setAsymptoticDensity_univ]

/-- **Dyadic scale invariance**: `cusickDensity (2 * t) = cusickDensity t`. -/
theorem cusickDensity_two_mul (t : ℕ) : cusickDensity (2 * t) = cusickDensity t := by
  suffices hzero : |cusickDensity (2 * t) - cusickDensity t| ≤ 0 from
    sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  refine le_zero_of_forall_le_div_two_pow (c := 2 * (t : ℝ)) fun k ↦ ?_
  have hd_eq : natInitialDensity (cusickSet (2 * t)) (2 ^ (k + 1)) =
      natInitialDensity (cusickSet t) (2 ^ k) := by
    rw [natInitialDensity_def, natInitialDensity_def, _root_.pow_succ',
      natInitialCount_cusickSet_two_mul]
    push_cast
    exact mul_div_mul_left _ _ two_ne_zero
  have hb1 := abs_cusickDensity_sub_natInitialDensity_two_pow_le (2 * t) (k + 1)
  rw [hd_eq, Nat.cast_mul, Nat.cast_ofNat, _root_.pow_succ',
    mul_div_mul_left _ _ two_ne_zero] at hb1
  have hb2 := abs_cusickDensity_sub_natInitialDensity_two_pow_le t k
  rw [abs_sub_comm] at hb2
  calc |cusickDensity (2 * t) - cusickDensity t|
      ≤ |cusickDensity (2 * t) - natInitialDensity (cusickSet t) (2 ^ k)| +
          |natInitialDensity (cusickSet t) (2 ^ k) - cusickDensity t| :=
        abs_sub_le _ _ _
    _ ≤ (t : ℝ) / (2 : ℝ) ^ k + (t : ℝ) / (2 : ℝ) ^ k := by linarith [hb1, hb2]
    _ = 2 * (t : ℝ) / (2 : ℝ) ^ k := by ring

/-- Multiplying the shift `t` by any power `2 ^ k` preserves `Nat.cusickDensity`. -/
theorem cusickDensity_two_pow_mul (k t : ℕ) : cusickDensity (2 ^ k * t) = cusickDensity t := by
  induction k with
  | zero => simp
  | succ k ih => rw [_root_.pow_succ', mul_assoc, cusickDensity_two_mul, ih]

/-- Exact characterization of `Nat.cusickSet 1`: `n ∈ cusickSet 1 ↔ n % 4 ≠ 3`. -/
theorem mem_cusickSet_one {n : ℕ} : n ∈ cusickSet 1 ↔ n % 4 ≠ 3 := by
  have h22 : (2 : ℕ) ^ 2 = 4 := rfl
  have hp2 : popcount 2 = 1 := popcount_two_pow 1
  have hp3 : popcount 3 = 2 := by
    simpa using popcount_two_pow_sub_one 2
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
    hmod0 | hmod1 | hmod2 | hmod3
  · rw [mem_cusickSet_of_add_lt_two_pow (k := 2) (by rw [h22, hmod0]; decide), h22, hmod0]
    simp
  · rw [mem_cusickSet_of_add_lt_two_pow (k := 2) (by rw [h22, hmod1]; decide), h22, hmod1]
    simp [hp2]
  · rw [mem_cusickSet_of_add_lt_two_pow (k := 2) (by rw [h22, hmod2]; decide), h22, hmod2]
    simp [hp2, hp3]
  · rw [mem_cusickSet, hmod3]
    set q : ℕ := n / 4
    have hn : n = 2 ^ 2 * q + 3 := by dsimp [q]; omega
    have hp_n : n.popcount = q.popcount + 2 := by
      rw [hn, popcount_two_pow_mul_add (by decide : 3 < 2 ^ 2), hp3]
    have hp_n1 : (n + 1).popcount = (q + 1).popcount := by
      rw [show n + 1 = 2 ^ 2 * (q + 1) by dsimp [q]; omega, popcount_two_pow_mul]
    have hsub : (q + 1).popcount ≤ q.popcount + 1 := by simpa using popcount_add_le q 1
    omega

/-- Set identity `Nat.cusickSet 1 = {n : ℕ | n % 4 ≠ 3}`. -/
theorem cusickSet_one : cusickSet 1 = {n : ℕ | n % 4 ≠ 3} := Set.ext fun _ ↦ mem_cusickSet_one

/-- At shift `t = 1`, `Nat.cusickDensity 1 = 3 / 4`. -/
theorem cusickDensity_one : cusickDensity 1 = 3 / 4 := by
  have hset : cusickSet 1 = {n : ℕ | n % 4 = 3 % 4}ᶜ := by
    ext n; rw [Set.mem_compl_iff, mem_cusickSet_one]; rfl
  have hd : HasAsymptoticDensity (cusickSet 1) (1 - 1 / (4 : ℝ)) := by
    rw [hset]; exact (hasAsymptoticDensity_mod (by decide : 4 ≠ 0) 3).compl
  rw [cusickDensity_def, hd.setAsymptoticDensity_eq]; norm_num

/-- For every `k : ℕ`, `Nat.cusickDensity (2 ^ k) = 3 / 4`. -/
@[simp, grind =]
theorem cusickDensity_two_pow (k : ℕ) : cusickDensity (2 ^ k) = 3 / 4 := by
  rw [← mul_one (2 ^ k), cusickDensity_two_pow_mul, cusickDensity_one]

/-- Unconditional verification at `t = 0`: `1 / 2 < cusickDensity 0`. -/
theorem half_lt_cusickDensity_zero : (1 : ℝ) / 2 < cusickDensity 0 := by
  rw [cusickDensity_zero]; norm_num

/-- Unconditional verification at every power of `2`: `1 / 2 < cusickDensity (2 ^ k)`. -/
theorem half_lt_cusickDensity_two_pow (k : ℕ) : (1 : ℝ) / 2 < cusickDensity (2 ^ k) := by
  rw [cusickDensity_two_pow]; norm_num

/-! ### Cusick's binary sum-of-digits conjecture -/

/-- **Cusick's binary sum-of-digits conjecture** (Cusick, 2011; see Drmota, Kauers, and
Spiegelhofer, *SIAM J. Discrete Math.* 30(2), 2016, 621–649): for every natural number `t`, the
asymptotic natural density `c_t` of `{n : ℕ | n.popcount ≤ (n + t).popcount}` satisfies
`1 / 2 < c_t`. -/
@[expose]
def CusickConjecture : Prop := ∀ t : ℕ, (1 : ℝ) / 2 < cusickDensity t

/-- Definitional expansion of `Nat.CusickConjecture`. -/
theorem cusickConjecture_def : CusickConjecture = ∀ t : ℕ, (1 : ℝ) / 2 < cusickDensity t := by rfl

/-- Unfolding equivalence for `Nat.CusickConjecture`. -/
theorem cusickConjecture_iff : CusickConjecture ↔ ∀ t : ℕ, (1 : ℝ) / 2 < cusickDensity t := by rfl

/-- Characterization of `Nat.CusickConjecture` via `ProbabilityTheory.HasAsymptoticDensity`. -/
theorem cusickConjecture_iff_exists_hasAsymptoticDensity :
    CusickConjecture ↔ ∀ t : ℕ, ∃ c : ℝ,
      HasAsymptoticDensity (cusickSet t) c ∧ (1 : ℝ) / 2 < c := by
  rw [cusickConjecture_iff]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ⟨cusickDensity t, hasAsymptoticDensity_cusickSet t, h⟩, ?_⟩
  rintro ⟨c, hc, hlt⟩; rwa [(hasAsymptoticDensity_cusickSet t).unique hc]

/-- Reduction of `Nat.CusickConjecture` to odd shifts `2 * m + 1`. -/
theorem cusickConjecture_iff_odd :
    CusickConjecture ↔ ∀ m : ℕ, (1 : ℝ) / 2 < cusickDensity (2 * m + 1) := by
  rw [cusickConjecture_iff]
  refine ⟨fun h m ↦ h (2 * m + 1), fun hodd t ↦ ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · exact half_lt_cusickDensity_zero
    · rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
      · rw [show t = 2 * (t / 2) by omega, cusickDensity_two_mul]; exact ih (t / 2) (by omega)
      · rw [show t = 2 * (t / 2) + 1 by omega]; exact hodd (t / 2)

/-- Under `Nat.CusickConjecture`, `Nat.cusickDensity t` is strictly positive for every `t : ℕ`. -/
theorem CusickConjecture.cusickDensity_pos (h : CusickConjecture) (t : ℕ) :
    0 < cusickDensity t := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (h t)

/-- Under `Nat.CusickConjecture`, `Nat.cusickSet t` is infinite for every `t : ℕ`. -/
theorem CusickConjecture.infinite_cusickSet (h : CusickConjecture) (t : ℕ) :
    (cusickSet t).Infinite :=
  (hasAsymptoticDensity_cusickSet t).infinite_of_pos (h.cusickDensity_pos t)

/-- Under `Nat.CusickConjecture`, `(Nat.cusickSet t)ᶜ` has asymptotic density `< 1 / 2`. -/
theorem CusickConjecture.cusickDensity_compl_lt_half (h : CusickConjecture) (t : ℕ) :
    setAsymptoticDensity (cusickSet t)ᶜ < 1 / 2 := by
  rw [setAsymptoticDensity_cusickSet_compl]; linarith [h t]

end Nat
