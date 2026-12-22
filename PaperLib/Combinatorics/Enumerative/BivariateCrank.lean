module

public import PaperLib.Combinatorics.Enumerative.RankCrank

import Mathlib.Algebra.DualNumber

/-!
# Bivariate Crank Generating Function and Dual-Number $\omega$-Weighted Extraction

Proves the bivariate crank generating function for $(w, z) \in (R^\times)^2$ over any Hausdorff
topological commutative ring $R$, and extracts the $\omega$-weighted crank generating series via
dual-number specialization $w = 1 + \varepsilon \in R[\varepsilon]^\times$:

1. **Bivariate crank generating series (`PowerSeries`)**:
   Defines `PowerSeries.bivariateCrankSeries` and establishes both the cleared-product identity
   `PowerSeries.bivariateCrankSeries_mul_tprod` and the quotient identity
   `PowerSeries.bivariateCrankSeries_eq` by decomposing partitions by $k = \omega(p)$ and applying
   `PowerSeries.genFun_restricted_pow_eq_tprod` and `PowerSeries.hasSum_qBinomialSeries`.
2. **Dual-number specialization (`PowerSeries`, `DualNumber`)**:
   Defines the auxiliary Lambert series `PowerSeries.crankS` and the $\omega$-weighted series
   `PowerSeries.crankNumOnesSeries`, and evaluates `PowerSeries.crankNumOnesSeries_eq` by
   extracting the $\varepsilon$-component of the bivariate crank identity over $R[\varepsilon]$.

## Main declarations

* `PowerSeries.bivariateCrankSeries`, `PowerSeries.bivariateCrankSeries_def`,
  `PowerSeries.coeff_bivariateCrankSeries`, `PowerSeries.constantCoeff_bivariateCrankSeries`,
  `PowerSeries.bivariateCrankSeries_mul_tprod`, `PowerSeries.bivariateCrankSeries_eq`:
  bivariate crank generating series and product/quotient identities.
* `PowerSeries.crankS`, `PowerSeries.crankS_def`, `PowerSeries.crankNumOnesSeries`,
  `PowerSeries.crankNumOnesSeries_def`, `PowerSeries.coeff_crankNumOnesSeries`,
  `PowerSeries.constantCoeff_crankNumOnesSeries`, `PowerSeries.crankNumOnesSeries_eq`:
  auxiliary Lambert series and $\omega$-weighted crank generating identity.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace PowerSeries

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open TauCeti (qPochhammer qPochhammer_def qPochhammer_zero qPochhammer_zero_left
  qPochhammer_one qPochhammer_succ')

section BivariateCrank

variable {R : Type*} [CommRing R]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma dvd_cancel_unit {a b : R⟦X⟧} (ha : constantCoeff a = 1) {d : ℕ}
    (h : X ^ (d + 1) ∣ a * b) : X ^ (d + 1) ∣ b := by
  obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)
  rw [← hu] at h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    dvd_mul_of_dvd_right h (u⁻¹ : (R⟦X⟧)ˣ).val

private lemma hasSum_of_X_pow_dvd_sum_sub [TopologicalSpace R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (B : ℕ → ℕ) (hsupp : ∀ d m, B d ≤ m → X ^ (d + 1) ∣ f m)
    (heq : ∀ d, coeff d (∑ m ∈ Finset.range (B d), f m) = coeff d g) : HasSum f g := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

private lemma X_pow_dvd_sum_sub_of_hasSum [TopologicalSpace R] [T2Space R] {f : ℕ → R⟦X⟧}
    {g : R⟦X⟧} (hf : HasSum f g) {d B : ℕ} (hB : ∀ m, B ≤ m → X ^ (d + 1) ∣ f m) :
    X ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [X_pow_dvd_iff]
  intro e he
  rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

private lemma X_pow_dvd_tprod_sub_prod_range [TopologicalSpace R] [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma invOfUnit_mul_invOfUnit {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hcc : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc,
    show a * b * (invOfUnit a 1 * invOfUnit b 1) =
      (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma invOfUnit_prod_eq_prod_invOfUnit {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    invOfUnit (∏ i ∈ s, f i) 1 = ∏ i ∈ s, invOfUnit (f i) 1 := by
  have hcc : constantCoeff (∏ i ∈ s, f i) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one hf
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc, ← Finset.prod_mul_distrib]
  exact (Finset.prod_eq_one fun i hi ↦ mul_invOfUnit _ 1 (hf i hi)).symm

private lemma cc_tprod_one_sub_C_mul_X_pow_succ [TopologicalSpace R] [T2Space R] (z : R) :
    constantCoeff (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) = 1 := by
  have heq : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (n + 1))) =
      fun n : ℕ ↦ 1 - (C z * X) * (X : R⟦X⟧) ^ n := by
    funext n; rw [mul_assoc, ← pow_succ']
  rw [heq, constantCoeff_tprod_one_sub_mul_pow _ constantCoeff_X]
  simp

private lemma qPochhammer_self_eq_one_sub_mul_Icc (m : ℕ) (hm : 1 ≤ m) :
    qPochhammer (X : R⟦X⟧) X m =
      (1 - X) * ∏ j ∈ Finset.Icc 2 m, (1 - (X : R⟦X⟧) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [qPochhammer_succ', qPochhammer_def]
  congr 1
  refine Finset.prod_nbij (· + 2)
    (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun r hr ↦ ⟨r - 2, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by rw [Finset.mem_coe, Finset.mem_Icc] at hr; omega)),
      by rw [Finset.mem_coe, Finset.mem_Icc] at hr; dsimp; omega⟩)
    (fun j _ ↦ by rw [show (X : R⟦X⟧) * X * X ^ j = X ^ (j + 2) by ring])

private lemma genFun_Icc_two [TopologicalSpace R] [T2Space R] (m : ℕ) :
    Nat.Partition.genFun (fun i c ↦ if 2 ≤ i ∧ i ≤ m then (1 : R) ^ c else 0) =
      invOfUnit (∏ j ∈ Finset.Icc 2 m, (1 - (X : R⟦X⟧) ^ j)) 1 := by
  rw [genFun_restricted_pow_eq_tprod]
  have hfinite : (∏' i : ℕ, (if 2 ≤ i + 1 ∧ i + 1 ≤ m
      then invOfUnit (1 - C (1 : R) * (X : R⟦X⟧) ^ (i + 1)) 1 else 1)) =
      ∏ i ∈ Finset.range m, (if 2 ≤ i + 1 ∧ i + 1 ≤ m
        then invOfUnit (1 - (X : R⟦X⟧) ^ (i + 1)) 1 else 1) := by
    refine (tprod_eq_prod (s := Finset.range m) fun i hi ↦ ?_).trans ?_
    · rw [Finset.mem_range, not_lt] at hi
      simp [hi]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
  rw [hfinite]
  have hcc : ∀ j ∈ Finset.Icc 2 m, constantCoeff (1 - (X : R⟦X⟧) ^ j) = 1 := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [show j ≠ 0 by omega]
  rw [invOfUnit_prod_eq_prod_invOfUnit (Finset.Icc 2 m) _ hcc, ← Finset.prod_filter]
  symm
  refine Finset.prod_nbij (fun j ↦ j - 1)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
       by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)
      have := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)
      dsimp at h; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr hi.2), by dsimp⟩)
    (fun j hj ↦ by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [Nat.sub_add_cancel (by omega)])

private lemma genFun_gt [TopologicalSpace R] [T2Space R] (k : ℕ) (z : R) :
    Nat.Partition.genFun (fun i c ↦ if k < i then z ^ c else 0) =
      invOfUnit (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) 1 := by
  rw [genFun_restricted_pow_eq_tprod]
  set P : R⟦X⟧ :=
    ∏' i : ℕ, (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1)
  set Q : R⟦X⟧ := ∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))
  have hQcc : constantCoeff Q = 1 := by
    have heq : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) =
        fun n : ℕ ↦ 1 - (C z * (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ n := by
      funext n; rw [mul_assoc, ← pow_add]
    change constantCoeff (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) = 1
    rw [heq, constantCoeff_tprod_one_sub_mul_pow _ constantCoeff_X]
    simp
  have hP_term : ∀ d i : ℕ, d ≤ i →
      X ^ (d + 1) ∣
        (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1) - 1 := by
    intro d i hi
    split_ifs with hk
    · have hcc : constantCoeff (1 - C z * (X : R⟦X⟧) ^ (i + 1)) = 1 := by simp
      have hmul : (1 - C z * (X : R⟦X⟧) ^ (i + 1)) *
          (invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 - 1) = C z * (X : R⟦X⟧) ^ (i + 1) := by
        rw [mul_sub, mul_invOfUnit _ 1 hcc, mul_one]; ring
      refine dvd_cancel_unit hcc ?_
      rw [hmul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
    · simp
  have hPQ : P * Q = 1 := by
    ext d
    refine coeff_eq_of_X_pow_dvd_sub ?_
    set N := d + 1
    have hp1 : X ^ (d + 1) ∣ P - ∏ i ∈ Finset.range (k + N),
        (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1) :=
      X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨e, hP_term e⟩) d (k + N)
        fun i hi ↦ hP_term d i (by omega)
    have hp2 : X ^ (d + 1) ∣ Q - ∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n)) := by
      have heq : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) =
          fun n : ℕ ↦ 1 - (C z * (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ n := by
        funext n; rw [mul_assoc, ← pow_add]
      change X ^ (d + 1) ∣ (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) -
        ∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))
      rw [heq]
      refine X_pow_dvd_tprod_sub_prod_range
        (fun e ↦ ⟨e + 1, fun i hi ↦ by
          rw [sub_sub_cancel_left]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hi) _)⟩)
        d N fun i hi ↦ by
          rw [sub_sub_cancel_left]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hi) _)
    have hprod_id : (∏ i ∈ Finset.range (k + N),
          (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1)) *
        (∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) = 1 := by
      rw [Finset.prod_range_add]
      have h1 : ∏ i ∈ Finset.range k,
          (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hnot : ¬ k < i + 1 := by rw [Finset.mem_range] at hi; omega
          simp [hnot]
      have h2 : ∏ n ∈ Finset.range N,
          (if k < k + n + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (k + n + 1)) 1 else 1) =
          ∏ n ∈ Finset.range N, invOfUnit (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n)) 1 := by
        refine Finset.prod_congr rfl fun n _ ↦ ?_
        rw [show k + n + 1 = k + 1 + n by omega]
        simp only [show k < k + 1 + n by omega, ↓reduceIte]
      rw [h1, one_mul, h2, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun n _ ↦ by rw [mul_comm]; exact mul_invOfUnit _ 1 (by simp)
    set A := ∏ i ∈ Finset.range (k + N),
      (if k < i + 1 then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1)
    set B := ∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))
    have hcomb : P * Q - 1 = (P - A) * Q + A * (Q - B) := by
      calc P * Q - 1 = P * Q - A * B := by rw [hprod_id]
        _ = (P - A) * Q + A * (Q - B) := by ring
    rw [hcomb]
    exact dvd_add (dvd_mul_of_dvd_left hp1 Q) (dvd_mul_of_dvd_right hp2 A)
  exact (isUnit_iff_constantCoeff.mpr (hQcc ▸ isUnit_one)).mul_right_cancel
    (by rw [hPQ, mul_comm (invOfUnit Q 1) Q, mul_invOfUnit _ 1 hQcc])

/-- Bivariate crank generating formal power series over a commutative ring `R` for units
`w z : Rˣ`, given by
$\sum_{n=0}^\infty (\sum_{p \vdash n} w^{\omega(p)} z^{\mathrm{crank}(p)}) X^n$. -/
noncomputable def bivariateCrankSeries (w z : Rˣ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R)

/-- Definitional unfolding of `PowerSeries.bivariateCrankSeries`. -/
theorem bivariateCrankSeries_def (w z : Rˣ) :
    bivariateCrankSeries w z =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) :=
  rfl

/-- The `n`-th coefficient of `bivariateCrankSeries w z`. -/
@[simp, grind =]
theorem coeff_bivariateCrankSeries (w z : Rˣ) (n : ℕ) :
    coeff n (bivariateCrankSeries w z) =
      ∑ p : n.Partition, (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) :=
  coeff_mk n _

/-- The constant coefficient of `bivariateCrankSeries w z` is `1`. -/
@[simp, grind =]
theorem constantCoeff_bivariateCrankSeries (w z : Rˣ) :
    constantCoeff (bivariateCrankSeries w z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_bivariateCrankSeries]
  simp

private def noOnesLargestEquiv (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    {p : n.Partition // p.numOnes = 0 ∧ p.largestPart = m} ≃
      ↥(Nat.Partition.restricted (n - m) (fun i ↦ 2 ≤ i ∧ i ≤ m)) where
  toFun p :=
    have hm_mem : m ∈ p.val.parts :=
      (Nat.Partition.largestPart_eq_iff (by omega)).mp p.property.2 |>.1
    have hmax : ∀ a ∈ p.val.parts, a ≤ m :=
      (Nat.Partition.largestPart_eq_iff (by omega)).mp p.property.2 |>.2
    have hno1 : 1 ∉ p.val.parts := by rw [← Multiset.count_eq_zero]; exact p.property.1
    let q := Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m) hmn ⟨p.val, hm_mem⟩
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ by
      have ha_p : a ∈ p.val.parts := by
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at ha
        exact p.val.parts.erase_subset m ha
      have ha_ne1 : a ≠ 1 := fun h1 ↦ hno1 (h1 ▸ ha_p)
      have ha_pos : 0 < a := p.val.parts_pos ha_p
      exact ⟨by omega, hmax a ha_p⟩⟩⟩
  invFun q :=
    let p := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m) hmn).symm q.val
    have hq : ∀ a ∈ q.val.parts, 2 ≤ a ∧ a ≤ m := (Finset.mem_filter.mp q.property).2
    have hp_parts : p.val.parts = m ::ₘ q.val.parts := rfl
    ⟨p.val,
     by
       rw [Nat.Partition.numOnes_def, hp_parts, Multiset.count_cons]
       split_ifs with h1m
       · omega
       · rw [add_zero, Multiset.count_eq_zero]
         intro h1
         exact absurd (hq 1 h1).1 (by omega),
     by
       rw [Nat.Partition.largestPart_eq_iff (by omega), hp_parts]
       refine ⟨Multiset.mem_cons_self m _, fun a ha ↦ ?_⟩
       rcases Multiset.mem_cons.mp ha with rfl | haq
       · exact le_rfl
       · exact (hq a haq).2⟩
  left_inv := by
    rintro ⟨p, hp1, hp2⟩
    ext1
    dsimp only
    exact congrArg Subtype.val
      ((Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m) hmn).left_inv
        ⟨p, (Nat.Partition.largestPart_eq_iff (by omega)).mp hp2 |>.1⟩)
  right_inv := by
    rintro ⟨q, hq⟩
    ext1
    exact (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m) hmn).right_inv q

private lemma parts_eq_add_of_numOnes {n m : ℕ} {p : n.Partition} (hm : 1 ≤ m)
    (hones : p.numOnes = m) :
    p.parts = Multiset.replicate m 1 + p.parts.filter (fun i ↦ 2 ≤ i ∧ i ≤ m) +
      p.parts.filter (m < ·) := by
  rw [Multiset.ext]
  intro a
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha1
  · have ha0' : a = 0 := by omega
    subst ha0'
    simp [Nat.Partition.count_parts_zero]
  · simp [show ¬ (m < 1) by omega, ← Nat.Partition.numOnes_def, hones]
  · by_cases ham : a ≤ m
    · simp [show 1 ≠ a by omega, show 2 ≤ a ∧ a ≤ m by omega, show ¬ (m < a) by omega]
    · simp [show 1 ≠ a by omega, show ¬ (2 ≤ a ∧ a ≤ m) by omega, show m < a by omega]

private lemma sum_withOnes_fiber (n m a b : ℕ) (hm : 1 ≤ m) (hab : a + b = n - m) (hmn : m ≤ n)
    (z : R) :
    ∑ p ∈ ((Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = m)).filter
          (fun p ↦ ((p.parts.filter (fun i ↦ 2 ≤ i ∧ i ≤ m)).sum,
            (p.parts.filter (m < ·)).sum) = (a, b)), z ^ p.numPartsGtOnes =
      (#(Nat.Partition.restricted a (fun i ↦ 2 ≤ i ∧ i ≤ m)) : R) *
        ∑ r ∈ Nat.Partition.restricted b (m < ·), z ^ r.parts.card := by
  have hprod_sum : (#(Nat.Partition.restricted a (fun i ↦ 2 ≤ i ∧ i ≤ m)) : R) *
        ∑ r ∈ Nat.Partition.restricted b (m < ·), z ^ r.parts.card =
      ∑ qr ∈ Nat.Partition.restricted a (fun i ↦ 2 ≤ i ∧ i ≤ m) ×ˢ
          Nat.Partition.restricted b (m < ·), z ^ qr.2.parts.card := by
    rw [Finset.sum_product]
    dsimp only
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  rw [hprod_sum]
  refine Finset.sum_bij
    (fun p hp ↦
      have hp' := Finset.mem_filter.mp hp
      have hsums := Prod.mk.inj hp'.2
      (⟨p.parts.filter (fun i ↦ 2 ≤ i ∧ i ≤ m),
          fun h ↦ p.parts_pos (Multiset.mem_of_mem_filter h), hsums.1⟩,
       ⟨p.parts.filter (m < ·),
          fun h ↦ p.parts_pos (Multiset.mem_of_mem_filter h), hsums.2⟩))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun i hi ↦ (Multiset.mem_filter.mp hi).2, fun i hi ↦ (Multiset.mem_filter.mp hi).2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hq := congrArg (fun qr : _ × _ ↦ qr.1.parts) h
    have hr := congrArg (fun qr : _ × _ ↦ qr.2.parts) h
    ext1
    rw [parts_eq_add_of_numOnes hm h1, parts_eq_add_of_numOnes hm h2]
    dsimp only at hq hr
    rw [hq, hr]
  · rintro ⟨q, r⟩ hqr
    simp only [Finset.mem_product, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hqr
    let parts := Multiset.replicate m 1 + q.parts + r.parts
    have hpos : ∀ {i}, i ∈ parts → 0 < i := fun {i} hi ↦ by
      simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at hi
      rcases hi with (⟨_, rfl⟩ | hiq) | hir
      · omega
      · exact q.parts_pos hiq
      · exact r.parts_pos hir
    have hsum : parts.sum = n := by
      simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        q.parts_sum, r.parts_sum]
      omega
    let p : n.Partition := ⟨parts, hpos, hsum⟩
    have hones : p.numOnes = m := by
      rw [Nat.Partition.numOnes_def]
      simp only [p, parts, Multiset.count_add, Multiset.count_replicate, ↓reduceIte]
      have hq1 : q.parts.count 1 = 0 := Multiset.count_eq_zero.mpr fun h1 ↦ by
        have := hqr.1 1 h1; omega
      have hr1 : r.parts.count 1 = 0 := Multiset.count_eq_zero.mpr fun h1 ↦ by
        have := hqr.2 1 h1; omega
      rw [hq1, hr1, add_zero, add_zero]
    have hq_filt : p.parts.filter (fun i ↦ 2 ≤ i ∧ i ≤ m) = q.parts := by
      simp only [p, parts]
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun i hi ↦ by
          rw [(Multiset.mem_replicate.mp hi).2]; omega),
        Multiset.zero_add,
        Multiset.filter_eq_self.mpr (fun i hi ↦ hqr.1 i hi),
        Multiset.filter_eq_nil.mpr (fun i hi ↦ by have := hqr.2 i hi; omega), add_zero]
    have hr_filt : p.parts.filter (m < ·) = r.parts := by
      simp only [p, parts]
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun i hi ↦ by
          rw [(Multiset.mem_replicate.mp hi).2]; omega),
        Multiset.zero_add,
        Multiset.filter_eq_nil.mpr (fun i hi ↦ by have := hqr.1 i hi; omega),
        Multiset.zero_add, Multiset.filter_eq_self.mpr (fun i hi ↦ hqr.2 i hi)]
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hones, Prod.ext (by rw [hq_filt, q.parts_sum]) (by rw [hr_filt, r.parts_sum])⟩
    · exact Prod.ext (Nat.Partition.ext hq_filt) (Nat.Partition.ext hr_filt)
  · intro p hp
    have hones := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [Nat.Partition.numPartsGtOnes_def, hones]

private lemma coeff_C_mul_X (c : R) (n : ℕ) :
    coeff n (C c * (X : R⟦X⟧)) = if n = 1 then c else 0 := by
  rw [← pow_one (X : R⟦X⟧), coeff_C_mul_X_pow]

private lemma coeff_noOnes_crank_eq [TopologicalSpace R] [T2Space R] (z : Rˣ) (n : ℕ) :
    (if n = 1 then (z : R) - 1 else 0) +
        ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0),
          ((z ^ p.crank' : Rˣ) : R) =
      coeff n ((1 - X) * invOfUnit (∏' m : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1))) 1) := by
  have hqb := hasSum_qBinomialSeries (0 : R⟦X⟧) (q := (X : R⟦X⟧)) (t := C (z : R) * X)
    constantCoeff_X (by simp)
  simp only [qPochhammer_zero_left, one_mul, zero_mul, sub_zero, tprod_one] at hqb
  have h1inv : invOfUnit (1 : R⟦X⟧) 1 = 1 :=
    (isUnit_one (M := R⟦X⟧)).mul_left_cancel (by rw [mul_invOfUnit _ 1 (by simp), mul_one])
  have hprod_eq : (∏' m : ℕ, (1 - (C (z : R) * X) * (X : R⟦X⟧) ^ m)) =
      ∏' m : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1)) := by
    congr 1; funext m; rw [mul_assoc, ← pow_succ']
  rw [hprod_eq] at hqb
  have hdvd := X_pow_dvd_sum_sub_of_hasSum hqb (d := n) (B := n + 2) fun m hm ↦
    dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ m)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) m)) _
  have hdvd_mul := dvd_mul_of_dvd_right hdvd (1 - (X : R⟦X⟧))
  rw [mul_sub] at hdvd_mul
  have hce := coeff_eq_of_X_pow_dvd_sub hdvd_mul
  rw [← hce]
  rw [Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum0 : (∑ m ∈ Finset.range 2, (1 - (X : R⟦X⟧)) *
        (invOfUnit (qPochhammer X X m) 1 * (C (z : R) * X) ^ m)).coeff 0 = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [qPochhammer_zero, h1inv]
    rw [hsum0]; simp
  · have hn0 : n ≠ 0 := hn.ne'
    have hsplit : ∑ m ∈ Finset.range (n + 2), (1 - (X : R⟦X⟧)) *
          (invOfUnit (qPochhammer X X m) 1 * (C (z : R) * X) ^ m) =
        ((1 - X) + C (z : R) * X) + ∑ m ∈ Finset.Ico 2 (n + 2),
          C (z : R) ^ m * X ^ m * invOfUnit (∏ j ∈ Finset.Icc 2 m, (1 - (X : R⟦X⟧) ^ j)) 1 := by
      rw [show n + 2 = 2 + n by omega, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_one]
      have h0 : (1 - (X : R⟦X⟧)) * (invOfUnit (qPochhammer X X 0) 1 * (C (z : R) * X) ^ 0) =
          1 - X := by rw [qPochhammer_zero, h1inv, pow_zero, mul_one, mul_one]
      have h1 : (1 - (X : R⟦X⟧)) * (invOfUnit (qPochhammer X X 1) 1 * (C (z : R) * X) ^ 1) =
          C (z : R) * X := by
        rw [qPochhammer_one, pow_one, ← mul_assoc, mul_invOfUnit _ 1 (by simp), one_mul]
      rw [h0, h1]
      congr 1
      refine Finset.sum_nbij (· + 2)
        (fun i hi ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun m hm ↦ ⟨m - 2, Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by rw [Finset.mem_coe, Finset.mem_Ico] at hm; omega)),
          by rw [Finset.mem_coe, Finset.mem_Ico] at hm; dsimp; omega⟩)
        (fun i _ ↦ by
          have hqfac := qPochhammer_self_eq_one_sub_mul_Icc (R := R) (i + 2) (by omega)
          have hcc2 : constantCoeff (∏ j ∈ Finset.Icc 2 (i + 2), (1 - (X : R⟦X⟧) ^ j)) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun j hj ↦ by
              have := (Finset.mem_Icc.mp hj).1; simp [show j ≠ 0 by omega]
          rw [add_comm 2 i, hqfac, ← invOfUnit_mul_invOfUnit (by simp) hcc2, mul_pow]
          calc (1 - (X : R⟦X⟧)) *
                (invOfUnit (1 - X) 1 * invOfUnit (∏ j ∈ Finset.Icc 2 (i + 2), (1 - X ^ j)) 1 *
                  (C (z : R) ^ (i + 2) * X ^ (i + 2)))
              = ((1 - X) * invOfUnit (1 - X) 1) *
                  (C (z : R) ^ (i + 2) * X ^ (i + 2) *
                    invOfUnit (∏ j ∈ Finset.Icc 2 (i + 2), (1 - X ^ j)) 1) := by ring
            _ = _ := by rw [mul_invOfUnit _ 1 (by simp), one_mul])
    rw [hsplit, map_add, map_sum]
    have hfront : ((1 - (X : R⟦X⟧)) + C (z : R) * X).coeff n =
        if n = 1 then (z : R) - 1 else 0 := by
      rw [show (1 - (X : R⟦X⟧)) + C (z : R) * X = 1 + C ((z : R) - 1) * X by
        rw [map_sub, map_one]; ring, map_add, coeff_one]
      have h0 : (if n = 0 then (1 : R) else 0) = 0 := by simp [hn0]
      rw [h0, zero_add, coeff_C_mul_X]
    rw [hfront]
    congr 1
    have hfib : ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0),
          ((z ^ p.crank' : Rˣ) : R) =
        ∑ m ∈ Finset.Icc 2 n, (z : R) ^ m *
          (#(Nat.Partition.restricted (n - m) (fun i ↦ 2 ≤ i ∧ i ≤ m)) : R) := by
      have hmap : ∀ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0),
          p.largestPart ∈ Finset.Icc 2 n := fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Icc]
        have hmem := Nat.Partition.largestPart_mem_parts hn p
        have hne1 : p.largestPart ≠ 1 := fun h1 ↦ by
          rw [Nat.Partition.numOnes_def, Multiset.count_eq_zero] at hp; exact hp (h1 ▸ hmem)
        have hpos := Nat.Partition.largestPart_pos hn p
        exact ⟨by omega, p.largestPart_le⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap
        (fun p : n.Partition ↦ ((z ^ p.crank' : Rˣ) : R))]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      have hconst : ∑ x ∈ ((Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0)).filter
            (fun p ↦ p.largestPart = m), ((z ^ x.crank' : Rˣ) : R) =
          (#(((Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0)).filter
            (fun p ↦ p.largestPart = m)) : R) * (z : R) ^ m := by
        rw [Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Nat.Partition.crank_of_numOnes_eq_zero hp.1, hp.2, zpow_natCast,
          Units.val_pow_eq_pow_val]
      rw [hconst, mul_comm]
      congr 1
      have hcard : #(((Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0)).filter
            (fun p ↦ p.largestPart = m)) =
          Fintype.card {p : n.Partition // p.numOnes = 0 ∧ p.largestPart = m} := by
        rw [Fintype.card_subtype]; congr 1; ext p; simp
      rw [hcard, Fintype.card_congr (noOnesLargestEquiv n m hm2 hmn), Fintype.card_coe]
    rw [hfib, show n + 2 = (n + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 1)]
    have hlast : (C (z : R) ^ (n + 1) * (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (∏ j ∈ Finset.Icc 2 (n + 1), (1 - (X : R⟦X⟧) ^ j)) 1).coeff n = 0 :=
      X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _)
        n (Nat.lt_succ_self n)
    have hIco : Finset.Ico 2 (n + 1) = Finset.Icc 2 n := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hlast, add_zero, hIco]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [← genFun_Icc_two m, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    rw [coeff_genFun_restricted_pow]; simp

/-- **Cleared-denominator bivariate crank generating identity**: over any Hausdorff topological
commutative ring `R` and any units `w z : Rˣ`,
`((z - 1) * X + G_R(w, z; X)) * (z X; X)_∞ * (w z⁻¹ X; X)_∞ = (1 - X) * (w X^2; X)_∞`. -/
theorem bivariateCrankSeries_mul_tprod [TopologicalSpace R] [T2Space R] (w z : Rˣ) :
    (C ((z : R) - 1) * X + bivariateCrankSeries w z) *
        (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) =
      (1 - X) * ∏' n : ℕ, (1 - C (w : R) * (X : R⟦X⟧) ^ (n + 2)) := by
  have hqb := hasSum_qBinomialSeries (C (z : R) * X) (q := (X : R⟦X⟧))
    (t := C ((w * z⁻¹ : Rˣ) : R) * X) constantCoeff_X (by simp)
  have h1prod : (∏' n : ℕ, (1 - (C ((w * z⁻¹ : Rˣ) : R) * X) * (X : R⟦X⟧) ^ n)) =
      ∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) := by
    congr 1; funext n; rw [mul_assoc, ← pow_succ']
  have h2prod : (∏' n : ℕ, (1 - (C (z : R) * X) * (C ((w * z⁻¹ : Rˣ) : R) * X) *
      (X : R⟦X⟧) ^ n)) = ∏' n : ℕ, (1 - C (w : R) * (X : R⟦X⟧) ^ (n + 2)) := by
    congr 1; funext n
    have hwz : (z : R) * ((w * z⁻¹ : Rˣ) : R) = (w : R) := by
      calc (z : R) * ((w * z⁻¹ : Rˣ) : R) = ((z * (w * z⁻¹) : Rˣ) : R) := rfl
        _ = (w : R) := by rw [mul_comm w z⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    calc 1 - C (z : R) * X * (C ((w * z⁻¹ : Rˣ) : R) * X) * (X : R⟦X⟧) ^ n
        = 1 - C ((z : R) * ((w * z⁻¹ : Rˣ) : R)) * (X ^ 2 * X ^ n) := by rw [map_mul]; ring
      _ = 1 - C (w : R) * (X : R⟦X⟧) ^ (n + 2) := by rw [hwz, ← pow_add, add_comm 2 n]
  rw [h1prod, h2prod] at hqb
  have hLHS : C ((z : R) - 1) * X + bivariateCrankSeries w z =
      (1 - X) * invOfUnit (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
        ((∏' n : ℕ, (1 - C (w : R) * (X : R⟦X⟧) ^ (n + 2))) *
          invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) 1) := by
    ext n
    have hdvd := X_pow_dvd_sum_sub_of_hasSum hqb (d := n) (B := n + 1) fun k hk ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) hk).trans
        (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) k)) _
    have hdvd' := dvd_mul_of_dvd_right hdvd
      ((1 - X) * invOfUnit (∏' m : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1))) 1)
    rw [mul_sub] at hdvd'
    rw [← coeff_eq_of_X_pow_dvd_sub hdvd', Finset.mul_sum, map_sum, Finset.sum_range_succ']
    have hcoeff0 : coeff n ((1 - X) *
          invOfUnit (∏' m : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1))) 1 *
          (qPochhammer (C (z : R) * X) X 0 * invOfUnit (qPochhammer X X 0) 1 *
            (C ((w * z⁻¹ : Rˣ) : R) * X) ^ 0)) =
        (if n = 1 then (z : R) - 1 else 0) +
          ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = 0),
            (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) := by
      have h1_inv : invOfUnit (1 : R⟦X⟧) 1 = 1 :=
        (isUnit_one (M := R⟦X⟧)).mul_left_cancel
          (by rw [mul_invOfUnit _ 1 (by simp), mul_one])
      have h1 : qPochhammer (C (z : R) * X) X 0 * invOfUnit (qPochhammer X X 0) 1 *
          (C ((w * z⁻¹ : Rˣ) : R) * X) ^ 0 = 1 := by
        rw [qPochhammer_zero, qPochhammer_zero, h1_inv, pow_zero, one_mul, mul_one]
      rw [h1, mul_one, ← coeff_noOnes_crank_eq z n]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    have hcoeff_pos : ∀ k ∈ Finset.range n,
        coeff n ((1 - X) * invOfUnit (∏' m : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1))) 1 *
          (qPochhammer (C (z : R) * X) X (k + 1) * invOfUnit (qPochhammer X X (k + 1)) 1 *
            (C ((w * z⁻¹ : Rˣ) : R) * X) ^ (k + 1))) =
          ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = k + 1),
            (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) := by
      intro k hk
      have hk1_le : k + 1 ≤ n := Finset.mem_range.mp hk
      set m := k + 1
      have hqfac := qPochhammer_self_eq_one_sub_mul_Icc (R := R) m (by omega)
      have hcc_Icc : constantCoeff (∏ j ∈ Finset.Icc 2 m, (1 - (X : R⟦X⟧) ^ j)) = 1 := by
        rw [map_prod]; exact Finset.prod_eq_one fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).1; simp [show j ≠ 0 by omega]
      have hprod_split := tprod_one_sub_shift_eq_qPochhammer_mul (z : R) m
      have hQ_cc : constantCoeff (∏' r : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1 + r))) = 1 := by
        have heq : (fun r : ℕ ↦ (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1 + r))) =
            fun r : ℕ ↦ 1 - (C (z : R) * X ^ (m + 1)) * (X : R⟦X⟧) ^ r := by
          funext r; rw [mul_assoc, ← pow_add]
        rw [heq, constantCoeff_tprod_one_sub_mul_pow _ constantCoeff_X]; simp
      have hqP_cc : constantCoeff (qPochhammer (C (z : R) * X) X m) = 1 := by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
      have hinv_split : invOfUnit (∏' r : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (r + 1))) 1 *
            qPochhammer (C (z : R) * X) X m =
          invOfUnit (∏' r : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (m + 1 + r))) 1 := by
        rw [hprod_split, ← invOfUnit_mul_invOfUnit hqP_cc hQ_cc]
        calc (invOfUnit (qPochhammer (C (z : R) * X) X m) 1 *
                invOfUnit (∏' r : ℕ, (1 - C (z : R) * X ^ (m + 1 + r))) 1) *
              qPochhammer (C (z : R) * X) X m
            = invOfUnit (∏' r : ℕ, (1 - C (z : R) * X ^ (m + 1 + r))) 1 *
                (qPochhammer (C (z : R) * X) X m *
                  invOfUnit (qPochhammer (C (z : R) * X) X m) 1) := by ring
          _ = _ := by rw [mul_invOfUnit _ 1 hqP_cc, mul_one]
      have hterm_eq : (1 - X) * invOfUnit (∏' r : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (r + 1))) 1 *
          (qPochhammer (C (z : R) * X) X m * invOfUnit (qPochhammer X X m) 1 *
            (C ((w * z⁻¹ : Rˣ) : R) * X) ^ m) =
          C (((w * z⁻¹ : Rˣ) : R) ^ m) * X ^ m *
            (Nat.Partition.genFun (fun i c ↦ if 2 ≤ i ∧ i ≤ m then (1 : R) ^ c else 0) *
            Nat.Partition.genFun (fun i c ↦ if m < i then (z : R) ^ c else 0)) := by
        rw [genFun_Icc_two m, genFun_gt m (z : R), hqfac,
          ← invOfUnit_mul_invOfUnit (by simp) hcc_Icc]
        calc (1 - X) * invOfUnit (∏' r : ℕ, (1 - C (z : R) * X ^ (r + 1))) 1 *
              (qPochhammer (C (z : R) * X) X m *
                (invOfUnit (1 - X) 1 * invOfUnit (∏ j ∈ Finset.Icc 2 m, (1 - X ^ j)) 1) *
                (C ((w * z⁻¹ : Rˣ) : R) * X) ^ m)
            = ((1 - X) * invOfUnit (1 - X) 1) *
                (invOfUnit (∏' r : ℕ, (1 - C (z : R) * X ^ (r + 1))) 1 *
                  qPochhammer (C (z : R) * X) X m) *
                (C (((w * z⁻¹ : Rˣ) : R) ^ m) * X ^ m) *
                invOfUnit (∏ j ∈ Finset.Icc 2 m, (1 - X ^ j)) 1 := by
              rw [mul_pow, ← map_pow]; ring
          _ = _ := by rw [mul_invOfUnit _ 1 (by simp), one_mul, hinv_split]; ring
      rw [hterm_eq, mul_assoc (C (((w * z⁻¹ : Rˣ) : R) ^ m)), coeff_C_mul, coeff_X_pow_mul']
      split_ifs
      rw [coeff_mul]
      simp_rw [coeff_genFun_restricted_pow, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hconst : ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = m),
            (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) =
          ((w * z⁻¹ : Rˣ) : R) ^ m *
            ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = m),
              (z : R) ^ p.numPartsGtOnes := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hcrank_z : ((z ^ p.crank' : Rˣ) : R) =
            (z : R) ^ p.numPartsGtOnes * ((z⁻¹ : Rˣ) : R) ^ m := by
          have heq : z ^ p.crank' = z ^ p.numPartsGtOnes * z⁻¹ ^ m := by
            rw [Nat.Partition.crank_of_numOnes_pos (by omega), hp, sub_eq_add_neg, zpow_add,
              zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
          rw [heq, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        rw [hp, hcrank_z, Units.val_mul, mul_pow]
        ring
      rw [hconst]
      symm
      congr 1
      have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = m),
          ((p.parts.filter (fun i ↦ 2 ≤ i ∧ i ≤ m)).sum, (p.parts.filter (m < ·)).sum) ∈
            Finset.antidiagonal (n - m) := fun p hp ↦ by
        have hones := (Finset.mem_filter.mp hp).2
        have hdecomp := parts_eq_add_of_numOnes (by omega : 1 ≤ m) hones
        have hsum := congrArg Multiset.sum hdecomp
        simp only [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          at hsum
        rw [Finset.mem_antidiagonal]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun p : n.Partition ↦ (z : R) ^ p.numPartsGtOnes)]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      exact sum_withOnes_fiber n m a b (by omega) hab hk1_le (z : R)
    rw [hcoeff0, Finset.sum_congr rfl hcoeff_pos]
    have hsplit_univ : ∑ p : n.Partition, (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.numOnes = k),
            (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R) :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
        (g := fun p : n.Partition ↦ p.numOnes)
        (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le p.numOnes_le))
        (fun p : n.Partition ↦ (w : R) ^ p.numOnes * ((z ^ p.crank' : Rˣ) : R))).symm
    rw [map_add, coeff_C_mul_X, coeff_bivariateCrankSeries, hsplit_univ, Finset.sum_range_succ']
    ring
  rw [hLHS]
  have hcc1 := cc_tprod_one_sub_C_mul_X_pow_succ (z : R)
  have hcc2 := cc_tprod_one_sub_C_mul_X_pow_succ ((w * z⁻¹ : Rˣ) : R)
  calc (1 - X) * invOfUnit (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) 1 *
        ((∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2))) *
          invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) 1) *
        (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1)))
      = (1 - X) * (∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2))) *
          (invOfUnit (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) 1 *
            (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1)))) *
          (invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) 1 *
            (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1)))) := by ring
    _ = _ := by rw [invOfUnit_mul _ 1 hcc1, invOfUnit_mul _ 1 hcc2, mul_one, mul_one]

/-- **Quotient form of the bivariate crank generating series** over any Hausdorff topological
commutative ring `R` and units `w z : Rˣ`. -/
theorem bivariateCrankSeries_eq [TopologicalSpace R] [T2Space R] (w z : Rˣ) :
    C ((z : R) - 1) * X + bivariateCrankSeries w z =
      (1 - X) * (∏' n : ℕ, (1 - C (w : R) * (X : R⟦X⟧) ^ (n + 2))) *
        invOfUnit (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
        invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) 1 := by
  have hcc1 := cc_tprod_one_sub_C_mul_X_pow_succ (z : R)
  have hcc2 := cc_tprod_one_sub_C_mul_X_pow_succ ((w * z⁻¹ : Rˣ) : R)
  have hu : IsUnit ((∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)))) := by
    rw [isUnit_iff_constantCoeff, map_mul, hcc1, hcc2, mul_one]; exact isUnit_one
  refine hu.mul_right_cancel ?_
  calc (C ((z : R) - 1) * X + bivariateCrankSeries w z) *
        ((∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) *
          (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))))
      = (C ((z : R) - 1) * X + bivariateCrankSeries w z) *
          (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) *
          (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) := by ring
    _ = (1 - X) * ∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2)) := bivariateCrankSeries_mul_tprod w z
    _ = (1 - X) * (∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2))) *
          invOfUnit (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) 1 *
          invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) 1 *
          ((∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) *
            (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1)))) := by
        rw [show (1 - X) * (∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2))) *
            invOfUnit (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) 1 *
            invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) 1 *
            ((∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) *
              (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1)))) =
            (1 - X) * (∏' n : ℕ, (1 - C (w : R) * X ^ (n + 2))) *
            (invOfUnit (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1))) 1 *
              (∏' n : ℕ, (1 - C (z : R) * X ^ (n + 1)))) *
            (invOfUnit (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1))) 1 *
              (∏' n : ℕ, (1 - C ((w * z⁻¹ : Rˣ) : R) * X ^ (n + 1)))) by ring,
          invOfUnit_mul _ 1 hcc1, invOfUnit_mul _ 1 hcc2, mul_one, mul_one]

end BivariateCrank

section DualExtraction

open DualNumber

/-- The Lambert-type auxiliary series $S(X) = \sum_{n=1}^\infty \frac{X^{n+1}}{1 - X^{n+1}}$
in `R⟦X⟧`. -/
noncomputable def crankS (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 2) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 2)) 1

/-- Definitional unfolding of `PowerSeries.crankS`. -/
theorem crankS_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    crankS R = ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 2) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 2)) 1 :=
  rfl

/-- Generating series $\sum_{n=0}^\infty (\sum_{p \vdash n} \omega(p) z^{\mathrm{crank}(p)}) X^n$
weighted by the number of ones in `p`. -/
noncomputable def crankNumOnesSeries {R : Type*} [CommRing R] (z : Rˣ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, (p.numOnes : R) * ((z ^ p.crank' : Rˣ) : R)

/-- Definitional unfolding of `PowerSeries.crankNumOnesSeries`. -/
theorem crankNumOnesSeries_def {R : Type*} [CommRing R] (z : Rˣ) :
    crankNumOnesSeries z =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, (p.numOnes : R) * ((z ^ p.crank' : Rˣ) : R) :=
  rfl

/-- The `n`-th coefficient of `crankNumOnesSeries z`. -/
@[simp, grind =]
theorem coeff_crankNumOnesSeries {R : Type*} [CommRing R] (z : Rˣ) (n : ℕ) :
    coeff n (crankNumOnesSeries z) =
      ∑ p : n.Partition, (p.numOnes : R) * ((z ^ p.crank' : Rˣ) : R) :=
  coeff_mk n _

/-- The constant coefficient of `crankNumOnesSeries z` is `0`. -/
@[simp, grind =]
theorem constantCoeff_crankNumOnesSeries {R : Type*} [CommRing R] (z : Rˣ) :
    constantCoeff (crankNumOnesSeries z) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_crankNumOnesSeries]
  simp

private noncomputable def dualFstSeries (R : Type*) [CommRing R] : (DualNumber R)⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom

private noncomputable def dualSndSeries (R : Type*) [CommRing R] : (DualNumber R)⟦X⟧ →+ R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ (coeff n f).snd
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private lemma coeff_dualFstSeries {R : Type*} [CommRing R] (f : (DualNumber R)⟦X⟧) (n : ℕ) :
    coeff n (dualFstSeries R f) = (coeff n f).fst := rfl

private lemma coeff_dualSndSeries {R : Type*} [CommRing R] (f : (DualNumber R)⟦X⟧) (n : ℕ) :
    coeff n (dualSndSeries R f) = (coeff n f).snd := by
  dsimp [dualSndSeries]
  exact coeff_mk n _

private lemma dualSndSeries_mul {R : Type*} [CommRing R] (f g : (DualNumber R)⟦X⟧) :
    dualSndSeries R (f * g) =
      dualFstSeries R f * dualSndSeries R g + dualSndSeries R f * dualFstSeries R g := by
  ext n
  rw [coeff_dualSndSeries, coeff_mul, map_add, coeff_mul, coeff_mul]
  change (TrivSqZeroExt.sndHom R R) (∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g) = _
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_dualFstSeries, coeff_dualFstSeries, coeff_dualSndSeries, coeff_dualSndSeries]
  exact DualNumber.snd_mul (coeff p.1 f) (coeff p.2 g)

private lemma dualSndSeries_sub {R : Type*} [CommRing R] (f g : (DualNumber R)⟦X⟧) :
    dualSndSeries R (f - g) = dualSndSeries R f - dualSndSeries R g :=
  map_sub (dualSndSeries R) f g

private lemma X_pow_dvd_dualFst_and_dualSnd {R : Type*} [CommRing R] {d : ℕ}
    {f g : (DualNumber R)⟦X⟧} (h : (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣ f - g) :
    X ^ (d + 1) ∣ dualFstSeries R f - dualFstSeries R g ∧
      X ^ (d + 1) ∣ dualSndSeries R f - dualSndSeries R g := by
  constructor <;> rw [X_pow_dvd_iff] <;> intro k hk <;> have hk' := X_pow_dvd_iff.mp h k hk
  · simpa [coeff_dualFstSeries] using congrArg TrivSqZeroExt.fst hk'
  · simpa [coeff_dualSndSeries] using congrArg TrivSqZeroExt.snd hk'

private lemma map_inl_tprod_one_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [TopologicalSpace (DualNumber R)] [DiscreteTopology (DualNumber R)] (c : R) :
    (∏' n : ℕ, (1 - C (TrivSqZeroExt.inl c : DualNumber R) *
        (X : (DualNumber R)⟦X⟧) ^ (n + 1))) =
      PowerSeries.map (TrivSqZeroExt.inlHom R R)
        (∏' n : ℕ, (1 - C c * (X : R⟦X⟧) ^ (n + 1))) := by
  let inlS : R⟦X⟧ →+* (DualNumber R)⟦X⟧ := PowerSeries.map (TrivSqZeroExt.inlHom R R)
  have hA_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣
        (1 - C (TrivSqZeroExt.inl c : DualNumber R) * X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
  have hA_dvdR : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - C c * X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
  apply PowerSeries.ext
  intro d
  obtain ⟨B1, hB1⟩ := hA_dvd d
  obtain ⟨B2, hB2⟩ := hA_dvdR d
  set N := max B1 B2
  have hd1 := X_pow_dvd_tprod_sub_prod_range hA_dvd d N fun i hi ↦ hB1 i (le_of_max_le_left hi)
  have hd2 := X_pow_dvd_tprod_sub_prod_range hA_dvdR d N fun i hi ↦ hB2 i (le_of_max_le_right hi)
  have hprod_map : inlS (∏ i ∈ Finset.range N, (1 - C c * (X : R⟦X⟧) ^ (i + 1))) =
      ∏ i ∈ Finset.range N, (1 - C (TrivSqZeroExt.inl c : DualNumber R) *
        (X : (DualNumber R)⟦X⟧) ^ (i + 1)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, map_mul, map_C, map_pow, PowerSeries.map_X]
    rfl
  rw [coeff_eq_of_X_pow_dvd_sub hd1, coeff_map, coeff_eq_of_X_pow_dvd_sub hd2, ← coeff_map,
    hprod_map]

private lemma dual_tprod_one_sub_deriv {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [TopologicalSpace (DualNumber R)] [DiscreteTopology (DualNumber R)]
    (f : ℕ → R⟦X⟧) (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i)
    (hcc : ∀ i, constantCoeff (f i) = 0) :
    dualFstSeries R (∏' n : ℕ, (1 - C (1 + ε : DualNumber R) *
        PowerSeries.map (TrivSqZeroExt.inlHom R R) (f n))) = ∏' n : ℕ, (1 - f n) ∧
      dualSndSeries R (∏' n : ℕ, (1 - C (1 + ε : DualNumber R) *
          PowerSeries.map (TrivSqZeroExt.inlHom R R) (f n))) =
        -(∏' n : ℕ, (1 - f n)) * ∑' n : ℕ, f n * invOfUnit (1 - f n) 1 := by
  let inlS : R⟦X⟧ →+* (DualNumber R)⟦X⟧ := PowerSeries.map (TrivSqZeroExt.inlHom R R)
  let w : DualNumber R := 1 + ε
  have hCw_fst : dualFstSeries R (C w) = 1 := by
    ext k; simp [dualFstSeries, w]
  have hCw_snd : dualSndSeries R (C w) = 1 := by
    ext k
    rw [coeff_dualSndSeries, coeff_C, coeff_one]
    split_ifs <;> simp [w]
  have hinl_fst : ∀ g : R⟦X⟧, dualFstSeries R (inlS g) = g := fun g ↦ by
    ext k; simp [coeff_dualFstSeries, inlS, TrivSqZeroExt.inlHom]
  have hinl_snd : ∀ g : R⟦X⟧, dualSndSeries R (inlS g) = 0 := fun g ↦ by
    ext k; simp [coeff_dualSndSeries, inlS, TrivSqZeroExt.inlHom]
  have h1_snd : dualSndSeries R (1 : (DualNumber R)⟦X⟧) = 0 := by
    ext k; simp [coeff_dualSndSeries, coeff_one]; split_ifs <;> simp
  have hfinite : ∀ N : ℕ,
      dualFstSeries R (∏ n ∈ Finset.range N, (1 - C w * inlS (f n))) =
          ∏ n ∈ Finset.range N, (1 - f n) ∧
        dualSndSeries R (∏ n ∈ Finset.range N, (1 - C w * inlS (f n))) =
          -(∏ n ∈ Finset.range N, (1 - f n)) *
            ∑ n ∈ Finset.range N, f n * invOfUnit (1 - f n) 1 := by
    intro N
    induction N with
    | zero => simp [h1_snd]
    | succ N ih =>
      have hfactor_fst : dualFstSeries R (1 - C w * inlS (f N)) = 1 - f N := by
        rw [map_sub, map_one, map_mul, hCw_fst, hinl_fst, one_mul]
      have hfactor_snd : dualSndSeries R (1 - C w * inlS (f N)) = -f N := by
        rw [dualSndSeries_sub, h1_snd, zero_sub, dualSndSeries_mul, hCw_fst, hCw_snd, hinl_fst,
          hinl_snd, mul_zero, zero_add, one_mul]
      rw [Finset.prod_range_succ, map_mul, ih.1, hfactor_fst, ← Finset.prod_range_succ]
      refine ⟨rfl, ?_⟩
      rw [dualSndSeries_mul, ih.1, ih.2, hfactor_fst, hfactor_snd, Finset.prod_range_succ,
        Finset.sum_range_succ]
      have hccN : constantCoeff (1 - f N) = 1 := by simp [hcc N]
      have hcancel : (1 - f N) * invOfUnit (1 - f N) 1 = 1 := mul_invOfUnit _ 1 hccN
      have hterm : (1 - f N) * (f N * invOfUnit (1 - f N) 1) = f N := by
        rw [mul_left_comm, hcancel, mul_one]
      linear_combination (∏ n ∈ Finset.range N, (1 - f n)) * hterm
  have hg_dual : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : (DualNumber R)⟦X⟧) ^ (d + 1) ∣ (1 - C w * inlS (f i)) - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hf d
    refine ⟨B, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]
    obtain ⟨q, hq⟩ := hB i hi
    refine dvd_neg.mpr (dvd_mul_of_dvd_right ⟨inlS q, ?_⟩ _)
    simpa [inlS] using congrArg inlS hq
  have hQ_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - f i) - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hf d
    exact ⟨B, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (hB i hi)⟩
  have hS_sum : HasSum (fun n : ℕ ↦ f n * invOfUnit (1 - f n) 1)
      (∑' n : ℕ, f n * invOfUnit (1 - f n) 1) := by
    refine (WithPiTopology.hasSum_iff_hasSum_coeff R).mpr fun d ↦ ?_
    obtain ⟨B, hB⟩ := hf d
    have hfin : HasSum (fun n ↦ coeff d (f n * invOfUnit (1 - f n) 1))
        (∑ n ∈ Finset.range B, coeff d (f n * invOfUnit (1 - f n) 1)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
        (dvd_mul_of_dvd_left (hB n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) _)
        d (Nat.lt_succ_self d)
    have ht : (∑' n : ℕ, f n * invOfUnit (1 - f n) 1) =
        mk fun e ↦ ∑ n ∈ Finset.range (Classical.choose (hf e)),
          coeff e (f n * invOfUnit (1 - f n) 1) := by
      refine (hasSum_of_X_pow_dvd_sum_sub (fun e ↦ Classical.choose (hf e))
        (fun e n hn ↦ dvd_mul_of_dvd_left (Classical.choose_spec (hf e) n hn) _)
        fun e ↦ by simp).tsum_eq
    have hcoeff : coeff d (∑' n : ℕ, f n * invOfUnit (1 - f n) 1) =
        ∑ n ∈ Finset.range B, coeff d (f n * invOfUnit (1 - f n) 1) := by
      rw [ht, coeff_mk]
      let B0 := Classical.choose (hf d)
      have h0 : ∀ n, B0 ≤ n → coeff d (f n * invOfUnit (1 - f n) 1) = 0 := fun n hn ↦
        X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (Classical.choose_spec (hf d) n hn) _)
          d (Nat.lt_succ_self d)
      have h1 : ∀ n, B ≤ n → coeff d (f n * invOfUnit (1 - f n) 1) = 0 := fun n hn ↦
        X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hB n hn) _) d (Nat.lt_succ_self d)
      calc ∑ n ∈ Finset.range B0, coeff d (f n * invOfUnit (1 - f n) 1)
          = ∑ n ∈ Finset.range (max B0 B), coeff d (f n * invOfUnit (1 - f n) 1) :=
            Finset.sum_subset (Finset.range_mono (le_max_left B0 B)) fun n _ hn ↦
              h0 n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
        _ = ∑ n ∈ Finset.range B, coeff d (f n * invOfUnit (1 - f n) 1) :=
            (Finset.sum_subset (Finset.range_mono (le_max_right B0 B)) fun n _ hn ↦
              h1 n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))).symm
    rw [hcoeff]
    exact hfin
  constructor
  · ext d
    obtain ⟨B1, hB1⟩ := hg_dual d
    obtain ⟨B2, hB2⟩ := hQ_dvd d
    set N := max B1 B2
    have hd1 := (X_pow_dvd_dualFst_and_dualSnd (X_pow_dvd_tprod_sub_prod_range hg_dual d N
      fun i hi ↦ hB1 i (le_of_max_le_left hi))).1
    have hd2 := X_pow_dvd_tprod_sub_prod_range hQ_dvd d N fun i hi ↦ hB2 i (le_of_max_le_right hi)
    rw [coeff_eq_of_X_pow_dvd_sub hd1, (hfinite N).1, coeff_eq_of_X_pow_dvd_sub hd2]
  · ext d
    obtain ⟨B1, hB1⟩ := hg_dual d
    obtain ⟨B2, hB2⟩ := hQ_dvd d
    obtain ⟨B3, hB3⟩ := hf d
    set N := max (max B1 B2) B3
    have hd1 := (X_pow_dvd_dualFst_and_dualSnd (X_pow_dvd_tprod_sub_prod_range hg_dual d N
      fun i hi ↦ hB1 i (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hi))).2
    have hd2 := X_pow_dvd_tprod_sub_prod_range hQ_dvd d N fun i hi ↦
      hB2 i (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hi)
    have hd3 := X_pow_dvd_sum_sub_of_hasSum hS_sum (d := d) (B := N) fun i hi ↦
      dvd_mul_of_dvd_left (hB3 i ((le_max_right _ _).trans hi)) _
    have hprod_dvd : X ^ (d + 1) ∣
        -(∏ n ∈ Finset.range N, (1 - f n)) * (∑ n ∈ Finset.range N, f n * invOfUnit (1 - f n) 1) -
          -(∏' n : ℕ, (1 - f n)) * ∑' n : ℕ, f n * invOfUnit (1 - f n) 1 := by
      rw [show -(∏ n ∈ Finset.range N, (1 - f n)) *
              (∑ n ∈ Finset.range N, f n * invOfUnit (1 - f n) 1) -
            -(∏' n : ℕ, (1 - f n)) * ∑' n : ℕ, f n * invOfUnit (1 - f n) 1 =
          ((∏' n : ℕ, (1 - f n)) - ∏ n ∈ Finset.range N, (1 - f n)) *
            (∑ n ∈ Finset.range N, f n * invOfUnit (1 - f n) 1) -
          (∏' n : ℕ, (1 - f n)) *
            ((∑ n ∈ Finset.range N, f n * invOfUnit (1 - f n) 1) -
              ∑' n : ℕ, f n * invOfUnit (1 - f n) 1) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hd2 _) (dvd_mul_of_dvd_right hd3 _)
    rw [coeff_eq_of_X_pow_dvd_sub hd1, (hfinite N).2, coeff_eq_of_X_pow_dvd_sub hprod_dvd]

/-- **Dual-number $\omega$-weighted crank generating function**: over any Hausdorff topological
commutative ring `R` and any unit `z : Rˣ`, `crankNumOnesSeries z` equals
`pentagonalSeries R * (z X; X)_∞⁻¹ * (z⁻¹ X; X)_∞⁻¹` times
`(∑_{n ≥ 1} z⁻¹ X^n / (1 - z⁻¹ X^n) - crankS R)`. -/
theorem crankNumOnesSeries_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (z : Rˣ) :
    crankNumOnesSeries z =
      pentagonalSeries R *
        invOfUnit (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
        invOfUnit (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
        ((∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
            invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) - crankS R) := by
  let : TopologicalSpace (DualNumber R) := ⊥
  have : DiscreteTopology (DualNumber R) := ⟨rfl⟩
  let wD : (DualNumber R)ˣ := ⟨1 + ε, 1 - ε, by ext <;> simp, by ext <;> simp⟩
  let inlM : R →* DualNumber R := (TrivSqZeroExt.inlHom R R).toMonoidHom
  let zD : (DualNumber R)ˣ := Units.map inlM z
  have hzD_val : (zD : DualNumber R) = TrivSqZeroExt.inl (z : R) := rfl
  have hzD_inv : ((zD⁻¹ : (DualNumber R)ˣ) : DualNumber R) = TrivSqZeroExt.inl ((z⁻¹ : Rˣ) : R) :=
    rfl
  have hbi := bivariateCrankSeries_mul_tprod wD zD
  have hSnd_bi := congrArg (dualSndSeries R) hbi
  have hFst_bi := congrArg (dualFstSeries R) hbi
  have hwD_pow : ∀ k : ℕ,
      ((wD : DualNumber R) ^ k).fst = 1 ∧ ((wD : DualNumber R) ^ k).snd = (k : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; constructor <;> [simp [wD, ih.1]; (simp [wD, ih.1, ih.2]; ring)]
  have hzD_zpow : ∀ m : ℤ, ((zD ^ m : (DualNumber R)ˣ) : DualNumber R) =
      TrivSqZeroExt.inl ((z ^ m : Rˣ) : R) := fun m ↦ by
    have hz : zD ^ m = Units.map inlM (z ^ m) := (map_zpow (Units.map inlM) z m).symm
    change ((zD ^ m : (DualNumber R)ˣ) : DualNumber R) = _
    rw [hz]; rfl
  have hLHS_fst : dualFstSeries R (C ((zD : DualNumber R) - 1) * X + bivariateCrankSeries wD zD) =
      C ((z : R) - 1) * X + bivariateCrankSeries 1 z := by
    ext n
    rw [coeff_dualFstSeries, map_add, map_add, coeff_C_mul_X, coeff_C_mul_X,
      coeff_bivariateCrankSeries, coeff_bivariateCrankSeries, TrivSqZeroExt.fst_add]
    congr 1
    · split_ifs <;> simp [hzD_val]
    · change (TrivSqZeroExt.fstHom R R R) (∑ p : n.Partition, (wD : DualNumber R) ^ p.numOnes *
          ((zD ^ p.crank' : (DualNumber R)ˣ) : DualNumber R)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change ((wD : DualNumber R) ^ p.numOnes *
        ((zD ^ p.crank' : (DualNumber R)ˣ) : DualNumber R)).fst = _
      rw [TrivSqZeroExt.fst_mul, (hwD_pow p.numOnes).1, hzD_zpow, TrivSqZeroExt.fst_inl,
        Units.val_one, one_pow, one_mul]
  have hLHS_snd : dualSndSeries R (C ((zD : DualNumber R) - 1) * X + bivariateCrankSeries wD zD) =
      crankNumOnesSeries z := by
    ext n
    rw [coeff_dualSndSeries, map_add, coeff_C_mul_X, coeff_bivariateCrankSeries,
      coeff_crankNumOnesSeries, TrivSqZeroExt.snd_add]
    have hfront : (if n = 1 then (zD : DualNumber R) - 1 else 0).snd = 0 := by
      split_ifs <;> simp [hzD_val]
    rw [hfront, zero_add]
    change (TrivSqZeroExt.sndHom R R) (∑ p : n.Partition, (wD : DualNumber R) ^ p.numOnes *
        ((zD ^ p.crank' : (DualNumber R)ˣ) : DualNumber R)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((wD : DualNumber R) ^ p.numOnes *
      ((zD ^ p.crank' : (DualNumber R)ˣ) : DualNumber R)).snd = _
    rw [DualNumber.snd_mul, (hwD_pow p.numOnes).1, (hwD_pow p.numOnes).2, hzD_zpow,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add]
  let inlS : R⟦X⟧ →+* (DualNumber R)⟦X⟧ := PowerSeries.map (TrivSqZeroExt.inlHom R R)
  have hA_eq : (∏' n : ℕ, (1 - C (zD : DualNumber R) * (X : (DualNumber R)⟦X⟧) ^ (n + 1))) =
      inlS (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) := by
    rw [hzD_val]; exact map_inl_tprod_one_sub (z : R)
  have hA_fst : dualFstSeries R (∏' n : ℕ,
        (1 - C (zD : DualNumber R) * (X : (DualNumber R)⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1)) := by
    rw [hA_eq]; ext k; simp [coeff_dualFstSeries, inlS, TrivSqZeroExt.inlHom]
  have hA_snd : dualSndSeries R (∏' n : ℕ,
        (1 - C (zD : DualNumber R) * (X : (DualNumber R)⟦X⟧) ^ (n + 1))) = 0 := by
    rw [hA_eq]; ext k; simp [coeff_dualSndSeries, inlS, TrivSqZeroExt.inlHom]
  have hRHS_deriv := dual_tprod_one_sub_deriv (R := R) (fun n ↦ (X : R⟦X⟧) ^ (n + 2))
    (fun d ↦ ⟨d, fun i hi ↦ pow_dvd_pow _ (by omega)⟩) (fun i ↦ by simp)
  have hB_deriv := dual_tprod_one_sub_deriv (R := R)
    (fun n ↦ C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))
    (fun d ↦ ⟨d, fun i hi ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩)
    (fun i ↦ by simp)
  have hRHS_tprod_eq : (∏' n : ℕ, (1 - C (wD : DualNumber R) * (X : (DualNumber R)⟦X⟧) ^ (n + 2))) =
      ∏' n : ℕ, (1 - C (1 + ε : DualNumber R) * inlS ((X : R⟦X⟧) ^ (n + 2))) := by
    congr 1; funext n; simp [inlS, wD]
  have hB_tprod_eq : (∏' n : ℕ, (1 - C ((wD * zD⁻¹ : (DualNumber R)ˣ) : DualNumber R) *
        (X : (DualNumber R)⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - C (1 + ε : DualNumber R) *
        inlS (C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) := by
    congr 1; funext n
    rw [Units.val_mul, hzD_inv, map_mul, map_mul, map_pow, PowerSeries.map_X, map_C, mul_assoc]
    simp [wD, TrivSqZeroExt.inlHom]
  have h1X_fst : dualFstSeries R (1 - (X : (DualNumber R)⟦X⟧)) = 1 - (X : R⟦X⟧) := by
    simp [dualFstSeries]
  have h1X_snd : dualSndSeries R (1 - (X : (DualNumber R)⟦X⟧)) = 0 := by
    ext k; simp [coeff_dualSndSeries, coeff_one, coeff_X]; split_ifs <;> simp
  have hJ1_prod : (1 - (X : R⟦X⟧)) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 2))) =
      pentagonalSeries R := by
    rw [← WithPiTopology.tprod_one_sub_X_pow R]
    have hsplit := tprod_one_sub_shift_eq_qPochhammer_mul (1 : R) 1
    simp only [map_one, one_mul, qPochhammer_one,
      show ∀ n, 1 + 1 + n = n + 2 from fun n ↦ by omega] at hsplit
    exact hsplit.symm
  rw [map_mul, map_mul, hLHS_fst, hA_fst, hB_tprod_eq, hB_deriv.1, map_mul, h1X_fst, hRHS_tprod_eq,
    hRHS_deriv.1, hJ1_prod] at hFst_bi
  rw [dualSndSeries_mul, dualSndSeries_mul, map_mul (dualFstSeries R), hLHS_snd, hLHS_fst,
    hA_snd, hA_fst, hB_tprod_eq, hB_deriv.1, hB_deriv.2, dualSndSeries_mul, h1X_fst, h1X_snd,
    hRHS_tprod_eq, hRHS_deriv.1, hRHS_deriv.2] at hSnd_bi
  have hRHS_simp : (1 - (X : R⟦X⟧)) * (-(∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 2))) * crankS R) +
      0 * ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 2)) =
      -(pentagonalSeries R * crankS R) := by
    rw [zero_mul, add_zero, ← mul_assoc, mul_neg, hJ1_prod, neg_mul]
  have hcrankS_eq : (∑' n : ℕ, (X : R⟦X⟧) ^ (n + 2) * invOfUnit (1 - (X : R⟦X⟧) ^ (n + 2)) 1) =
      crankS R := rfl
  rw [hcrankS_eq, hRHS_simp] at hSnd_bi
  have hsum_eq : crankNumOnesSeries z * (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) =
      pentagonalSeries R * ((∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) - crankS R) := by
    have hrearr : crankNumOnesSeries z * (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) =
        (C ((z : R) - 1) * X + bivariateCrankSeries 1 z) *
          (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
          ((∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
            ∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) -
        pentagonalSeries R * crankS R := by
      linear_combination hSnd_bi
    rw [hrearr]
    calc (C ((z : R) - 1) * X + bivariateCrankSeries 1 z) *
          (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
          ((∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
            ∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) -
          pentagonalSeries R * crankS R
        = ((C ((z : R) - 1) * X + bivariateCrankSeries 1 z) *
            (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
            (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)))) *
            (∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) -
          pentagonalSeries R * crankS R := by ring
      _ = _ := by rw [hFst_bi]; ring
  have hcc1 := cc_tprod_one_sub_C_mul_X_pow_succ (z : R)
  have hcc2 := cc_tprod_one_sub_C_mul_X_pow_succ ((z⁻¹ : Rˣ) : R)
  have hu : IsUnit ((∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)))) := by
    rw [isUnit_iff_constantCoeff, map_mul, hcc1, hcc2, mul_one]; exact isUnit_one
  refine hu.mul_right_cancel ?_
  calc crankNumOnesSeries z *
        ((∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
          (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))))
      = crankNumOnesSeries z * (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
          (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) := by ring
    _ = pentagonalSeries R * ((∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
            invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) - crankS R) := hsum_eq
    _ = _ := by
        rw [show pentagonalSeries R *
            invOfUnit (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
            invOfUnit (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
            ((∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) - crankS R) *
            ((∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
              (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)))) =
            pentagonalSeries R * ((∑' n : ℕ, C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1) *
              invOfUnit (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) 1) - crankS R) *
            (invOfUnit (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
              (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1)))) *
            (invOfUnit (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) 1 *
              (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)))) by ring,
          invOfUnit_mul _ 1 hcc1, invOfUnit_mul _ 1 hcc2, mul_one, mul_one]

end DualExtraction

end PowerSeries

