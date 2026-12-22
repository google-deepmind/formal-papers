/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.PiTopology

import PaperLib.NumberTheory.QSeries.QuintupleProduct
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.Algebra.DualNumber

/-!
# Watson's Quintuple Product Identity and First Differential Specialization

Formalization of Watson's quintuple product identity over an arbitrary commutative ring `R`
equipped with a Hausdorff topology under standard Lean axioms, together with its differential
specialization at $z = 1$ via dual numbers.

## Main definitions

* `PaperLib.PowerSeries.quintupleOneSeries`: the differential specialization series
  $Q_1(X) = \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ in `R⟦X⟧`.

## Main results

* `PaperLib.PowerSeries.quintuple_product`: Watson's quintuple product identity
  $(z - 1) (X; X)_\infty (z X; X)_\infty (z^{-1} X; X)_\infty (z^2 X; X^2)_\infty
  (z^{-2} X; X^2)_\infty = \sum_{k \in \mathbb{Z}} (z^{1 - 3k} - z^{3k}) X^{k(3k-1)/2}$
  in `R⟦X⟧` under `PowerSeries.WithPiTopology` for any `z : Rˣ`.
* `PaperLib.PowerSeries.quintupleOneSeries_def`, `PaperLib.PowerSeries.coeff_quintupleOneSeries`,
  `PaperLib.PowerSeries.coeff_quintupleOneSeries_pentagonal`,
  `PaperLib.PowerSeries.constantCoeff_quintupleOneSeries`,
  `PaperLib.PowerSeries.coeff_quintupleOneSeries_eq_zero`,
  `PaperLib.PowerSeries.map_quintupleOneSeries`,
  `PaperLib.PowerSeries.hasSum_quintupleOneSeries`,
  `PaperLib.PowerSeries.quintupleOneSeries_eq_tsum`,
  `PaperLib.PowerSeries.isUnit_quintupleOneSeries`: API for `quintupleOneSeries`.
* `PaperLib.PowerSeries.quintupleOneSeries_mul_expand_two_sq`: differential specialization
  $Q_1(X) (X^2; X^2)_\infty^2 = (X; X)_\infty^5$ over any commutative ring `R`.

## References

* G. N. Watson, *Theorems Stated by Ramanujan (VII): Theorems on Continued Fractions*,
  J. London Math. Soc. s1-4 (1929), 39–48, `doi:10.1112/jlms/s1-4.1.39`.
* L. Carlitz and M. V. Subbarao, *A Simple Proof of the Quintuple Product Identity*,
  Proc. Amer. Math. Soc. 32 (1972), 42–44, `doi:10.1090/s0002-9939-1972-0289316-2`.
* S. Cooper, *The quintuple product identity*, Int. J. Number Theory 2 (2006), 115–161,
  `doi:10.1142/s1793042106000401`.
* B. C. Berndt, *Number Theory in the Spirit of Ramanujan*, AMS Student Mathematical Library 34,
  2006, `doi:10.1090/stml/034`.
* M. D. Hirschhorn, *The Power of q*, Developments in Mathematics 49, Springer, 2017,
  `doi:10.1007/978-3-319-57762-3`.
* James A. Sellers, *Elementary Proofs and Generalizations of Recent Congruences of Thejitha and
  Fathima*, arXiv:2510.01572 (2025) (source licensed under CC BY 4.0).
-/

public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace PaperLib.PowerSeries

private lemma triZ_recover_pent (k : ℤ) :
    (let n := pentagonal k
     let s := Nat.sqrt (24 * n + 1)
     if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)) = k := by
  dsimp only
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    rcases m with _ | m'
    · have h0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
      simp [h0]
    · have hp' := two_mul_natCast_pentagonal (m' + 1 : ℕ)
      have hsq : 24 * pentagonal (m' + 1 : ℕ) + 1 = (6 * m' + 5) * (6 * m' + 5) := by
        zify; push_cast at hp' ⊢; linarith
      rw [hsq, Nat.sqrt_eq]
      have hmod : (6 * m' + 5) % 6 = 5 := by omega
      simp only [hmod, ↓reduceIte]; omega
  | negSucc m =>
    have hp := two_mul_natCast_pentagonal (Int.negSucc m)
    have hsq : 24 * pentagonal (Int.negSucc m) + 1 = (6 * m + 7) * (6 * m + 7) := by
      zify; rw [Int.negSucc_eq] at hp ⊢; linarith
    rw [hsq, Nat.sqrt_eq]
    have hmod : (6 * m + 7) % 6 ≠ 5 := by omega
    simp only [hmod, ↓reduceIte, Int.negSucc_eq]; omega

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1)
    (d N : ℕ) (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma tprod_eq_zero_mul_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    (∏' n : ℕ, g n) = g 0 * ∏' n : ℕ, g (n + 1) := by
  have hg1 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g (i + 1) - 1 := fun d ↦
    let ⟨B, hB⟩ := hg d; ⟨B, fun i hi ↦ hB (i + 1) (Nat.le_trans hi (Nat.le_succ i))⟩
  choose B hB using hg
  ext d
  have h1 := X_pow_dvd_tprod_sub_prod_range (fun k ↦ ⟨B k, hB k⟩) d (B d + 1)
    fun i hi ↦ hB d i (by omega)
  have h2 := X_pow_dvd_tprod_sub_prod_range hg1 d (B d)
    fun i hi ↦ hB d (i + 1) (by omega)
  have h2' : X ^ (d + 1) ∣ g 0 * (∏' i : ℕ, g (i + 1)) -
      (g 0 * ∏ i ∈ Finset.range (B d), g (i + 1)) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h2 _
  rw [coeff_eq_of_X_pow_dvd_sub h1, coeff_eq_of_X_pow_dvd_sub h2', Finset.prod_range_succ']
  ring_nf

/-- **Watson's quintuple product identity** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over
any commutative ring `R` equipped with a Hausdorff topology and any unit `z : Rˣ`. -/
theorem quintuple_product {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (z : Rˣ) :
    (C (z : R) - 1) * pentagonalSeries R *
        (∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∑' k : ℤ, ((((z⁻¹ : Rˣ) ^ (3 * k - 1) : Rˣ) : R) - (((z : Rˣ) ^ (3 * k) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ (pentagonal k) := by
  have hX : constantCoeff (X : R⟦X⟧) = 0 := constantCoeff_X
  have hqp := congrArg (C (z : R) * ·) (_root_.PowerSeries.quintupleProduct z hX)
  have hsplit : (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ n)) =
      (1 - C ((z⁻¹ : Rˣ) : R)) *
        ∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1)) := by
    have h := tprod_eq_zero_mul_shift
      (g := fun n : ℕ ↦ 1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ n) fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hi) _)⟩
    simpa only [pow_zero, mul_one] using h
  have hcz : C (z : R) * (1 - C ((z⁻¹ : Rˣ) : R)) = C (z : R) - 1 := by
    rw [mul_sub, mul_one, ← map_mul, Units.mul_inv, map_one]
  set P0 : R⟦X⟧ := pentagonalSeries R
  set P1 : R⟦X⟧ := ∏' n : ℕ, (1 - C (z : R) * (X : R⟦X⟧) ^ (n + 1))
  set P2 : R⟦X⟧ := ∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))
  set P3 : R⟦X⟧ := ∏' n : ℕ, (1 - C ((z : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))
  set P4 : R⟦X⟧ := ∏' n : ℕ, (1 - C (((z⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))
  have hLHS : C (z : R) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) * P1 *
        (∏' n : ℕ, (1 - C ((z⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ n)) * P3 * P4) =
      (C (z : R) - 1) * P0 * P1 * P2 * P3 * P4 := by
    rw [WithPiTopology.tprod_one_sub_X_pow, hsplit]
    calc C (z : R) * (P0 * P1 * ((1 - C ((z⁻¹ : Rˣ) : R)) * P2) * P3 * P4)
        = (C (z : R) * (1 - C ((z⁻¹ : Rˣ) : R))) * P0 * P1 * P2 * P3 * P4 := by ring
      _ = (C (z : R) - 1) * P0 * P1 * P2 * P3 * P4 := by rw [hcz]
  rw [hLHS] at hqp
  refine hqp.trans ?_
  let g : ℤ → R⟦X⟧ := fun k ↦
    ((((z⁻¹ : Rˣ) ^ (3 * k - 1) : Rˣ) : R) - (((z : Rˣ) ^ (3 * k) : Rˣ) : R)) •
      (X : R⟦X⟧) ^ pentagonal k
  have hterm : ∀ k : ℤ, C (z : R) * quintupleTerm z (X : R⟦X⟧) (-k) = g k := fun k ↦ by
    dsimp only [g]
    rw [quintupleTerm_def, ← mul_assoc, ← map_mul, mul_sub, ← Units.val_mul, ← Units.val_mul,
      ← zpow_one_add, ← zpow_one_add, show 1 + 3 * -k = -(3 * k - 1) by ring, zpow_neg,
      ← inv_zpow, show 1 + (-3 * -k - 1) = 3 * k by ring, smul_eq_C_mul]
    congr 2
    rw [show (-k) * (3 * (-k) + 1) / 2 = k * (3 * k - 1) / 2 by ring_nf]
    have hnn : 0 ≤ k * (3 * k - 1) / 2 := by
      rcases le_or_gt k 0 with hk | hk
      · exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos hk (by omega)) (by norm_num)
      · exact Int.ediv_nonneg (mul_nonneg hk.le (by omega)) (by norm_num)
    rw [← Int.ofNat_inj, Int.natAbs_of_nonneg hnn, natCast_pentagonal]
  have hle_pent : ∀ k : ℤ, k.natAbs ≤ pentagonal k := fun k ↦ by
    have h2 := two_mul_natCast_pentagonal k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : (1 : ℤ) ≤ k.natAbs :=
        Int.ofNat_le.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
      have hsq : (k.natAbs : ℤ) * (3 * k.natAbs - 1) ≤ k * (3 * k - 1) := by
        rcases le_or_gt 0 k with h | h
        · rw [Int.natAbs_of_nonneg h]
        · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith
      exact Int.ofNat_le.mp (by nlinarith)
  have hhas : HasSum g (mk fun d ↦ coeff d (∑ k ∈ Finset.Icc (-(d : ℤ)) d, g k)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    dsimp only [g]; rw [map_smul, coeff_X_pow]
    have hk_abs : d < k.natAbs := by rw [Finset.mem_Icc] at hk; omega
    have hpen : d < pentagonal k := lt_of_lt_of_le hk_abs (hle_pent k)
    simp [Nat.ne_of_lt hpen]
  ext n
  change coeff n (C (z : R) * ∑' k : ℤ, quintupleTerm z (X : R⟦X⟧) k) =
    coeff n (∑' k : ℤ, g k)
  rw [coeff_C_mul, _root_.PowerSeries.coeff_tsum_quintupleTerm z hX n, hhas.tsum_eq, coeff_mk,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_nbij' Neg.neg Neg.neg
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k) fun k _ ↦ by
      have h' := hterm (-k); rw [neg_neg] at h'; rw [← coeff_C_mul, h']

private lemma C_eps_mul_tprod {K : Type*} [CommRing K] [TopologicalSpace K] [T2Space K]
    (eps : K) (g h : ℕ → K⟦X⟧)
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1)
    (hh : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ h i - 1)
    (heq : ∀ i, C eps * g i = C eps * h i) :
    C eps * (∏' i : ℕ, g i) = C eps * (∏' i : ℕ, h i) := by
  ext d
  choose Bg hBg using hg
  choose Bh hBh using hh
  let N := max (Bg d) (Bh d)
  have h1 := X_pow_dvd_tprod_sub_prod_range (fun k ↦ ⟨Bg k, hBg k⟩) d N
    fun i hi ↦ hBg d i (le_trans (le_max_left _ _) hi)
  have h2 := X_pow_dvd_tprod_sub_prod_range (fun k ↦ ⟨Bh k, hBh k⟩) d N
    fun i hi ↦ hBh d i (le_trans (le_max_right _ _) hi)
  have h1' : X ^ (d + 1) ∣ C eps * (∏' i : ℕ, g i) - C eps * (∏ i ∈ Finset.range N, g i) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _
  have h2' : X ^ (d + 1) ∣ C eps * (∏' i : ℕ, h i) - C eps * (∏ i ∈ Finset.range N, h i) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h2 _
  rw [coeff_eq_of_X_pow_dvd_sub h1', coeff_eq_of_X_pow_dvd_sub h2']
  congr 1
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc,
      mul_comm (∏ i ∈ Finset.range m, h i), ← mul_assoc, heq m, mul_assoc, mul_comm (h m)]

private lemma C_eps_mul_tprod_one_sub {K : Type*} [CommRing K] [TopologicalSpace K] [T2Space K]
    (eps : K) (c : ℕ) (hc : c ≠ 0) (b : ℕ) (u v : K) (huv : eps * u = eps * v) :
    C eps * (∏' n : ℕ, (1 - C u * (X : K⟦X⟧) ^ (c * n + b))) =
      C eps * (∏' n : ℕ, (1 - C v * (X : K⟦X⟧) ^ (c * n + b))) := by
  have hdvd : ∀ w : K, ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : K⟦X⟧) ^ (d + 1) ∣ (1 - C w * (X : K⟦X⟧) ^ (c * i + b)) - 1 := fun w d ↦
    ⟨d + 1, fun i hi ↦ by
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : K⟦X⟧) (by omega)) _)⟩
  exact C_eps_mul_tprod eps _ _ (hdvd u) (hdvd v) fun n ↦ by
    rw [mul_sub, mul_one, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, huv]

section QuintupleOneDefs
variable (R : Type*) [CommRing R]

/-- Series $Q_1(X) = \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ arising from the
differential specialization $z = 1 + \varepsilon$ of Watson's quintuple product identity. -/
@[expose] noncomputable def quintupleOneSeries : R⟦X⟧ :=
  mk fun n ↦
    let s := Nat.sqrt (24 * n + 1)
    let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
    if pentagonal k = n then 1 - 6 * (k : R) else 0

/-- Defining coefficient formula for `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma quintupleOneSeries_def :
    quintupleOneSeries R = mk fun n ↦
      let s := Nat.sqrt (24 * n + 1)
      let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
      if pentagonal k = n then 1 - 6 * (k : R) else 0 := rfl

/-- Coefficient extraction for `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma coeff_quintupleOneSeries (n : ℕ) :
    coeff n (quintupleOneSeries R) =
      let s := Nat.sqrt (24 * n + 1)
      let k : ℤ := if s % 6 = 5 then (((s + 1) / 6 : ℕ) : ℤ) else -(((s - 1) / 6 : ℕ) : ℤ)
      if pentagonal k = n then 1 - 6 * (k : R) else 0 := coeff_mk n _

/-- Coefficient of `quintupleOneSeries R` at `pentagonal k` for `k : ℤ`. -/
@[simp, grind =] lemma coeff_quintupleOneSeries_pentagonal (k : ℤ) :
    coeff (pentagonal k) (quintupleOneSeries R) = 1 - 6 * (k : R) := by
  rw [coeff_quintupleOneSeries]; dsimp only; rw [triZ_recover_pent]; simp

/-- Constant coefficient of `quintupleOneSeries R`. -/
@[simp, grind =] lemma constantCoeff_quintupleOneSeries :
    constantCoeff (quintupleOneSeries R) = 1 := by
  have h0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
  simpa [h0] using coeff_quintupleOneSeries_pentagonal R 0

/-- Vanishing of coefficients of `quintupleOneSeries R` outside `Set.range pentagonal`. -/
lemma coeff_quintupleOneSeries_eq_zero {n : ℕ} (hn : n ∉ Set.range pentagonal) :
    coeff n (quintupleOneSeries R) = 0 := by
  rw [coeff_quintupleOneSeries]; dsimp only
  split_ifs with _ h2 h2
  · exact absurd ⟨_, h2⟩ hn
  · rfl
  · exact absurd ⟨_, h2⟩ hn
  · rfl

/-- Bilateral series expansion of `quintupleOneSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_quintupleOneSeries [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (1 - 6 * (k : R)) • (X : R⟦X⟧) ^ pentagonal k)
      (quintupleOneSeries R) := by
  simpa [smul_eq_C_mul] using hasSum_of_injective_coeff
    (f := quintupleOneSeries R) pentagonal_injective
    fun n hn ↦ coeff_quintupleOneSeries_eq_zero R hn

/-- Bilateral `tsum` representation of `quintupleOneSeries R` in `PowerSeries.WithPiTopology`. -/
theorem quintupleOneSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    quintupleOneSeries R = ∑' k : ℤ, (1 - 6 * (k : R)) • (X : R⟦X⟧) ^ pentagonal k :=
  (hasSum_quintupleOneSeries R).tsum_eq.symm

/-- `quintupleOneSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_quintupleOneSeries : IsUnit (quintupleOneSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_quintupleOneSeries]; exact isUnit_one

end QuintupleOneDefs

/-- Ring homomorphisms preserve `PaperLib.PowerSeries.quintupleOneSeries`. -/
lemma map_quintupleOneSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (quintupleOneSeries R) = quintupleOneSeries S := by
  ext n; rw [coeff_map, coeff_quintupleOneSeries, coeff_quintupleOneSeries]; dsimp only
  split_ifs <;> simp [map_sub, map_mul, map_ofNat, map_intCast]

private lemma dual_add_eps_mul (a₁ b₁ a₂ b₂ : ℤ) :
    (TrivSqZeroExt.inl a₁ + TrivSqZeroExt.inl b₁ * (DualNumber.eps : DualNumber ℤ)) *
      (TrivSqZeroExt.inl a₂ + TrivSqZeroExt.inl b₂ * DualNumber.eps) =
      TrivSqZeroExt.inl (a₁ * a₂) +
        TrivSqZeroExt.inl (a₁ * b₂ + b₁ * a₂) * DualNumber.eps := by
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps,
      DualNumber.snd_eps, zsmul_eq_mul, op_smul_eq_mul, Int.cast_id, smul_zero, add_zero,
      zero_add] <;>
    ring

private lemma dual_one_add_eps_pow (a : ℤ) (m : ℕ) :
    (1 + TrivSqZeroExt.inl a * (DualNumber.eps : DualNumber ℤ)) ^ m =
      1 + TrivSqZeroExt.inl (m * a) * DualNumber.eps := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← TrivSqZeroExt.inl_one, dual_add_eps_mul]
    congr 1; congr 2; push_cast; ring

private lemma dual_eps_sq : (DualNumber.eps : DualNumber ℤ) ^ 2 = 0 := by
  rw [sq, DualNumber.eps_mul_eps]

private lemma snd_coeff_eps_mul_map (n : ℕ) (f : ℤ⟦X⟧) :
    TrivSqZeroExt.snd (coeff n (C (DualNumber.eps : DualNumber ℤ) *
      map (TrivSqZeroExt.inlHom ℤ ℤ) f)) = coeff n f := by
  rw [coeff_C_mul, coeff_map, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl]
  simp

private lemma quintupleOneSeries_mul_expand_two_sq_int :
    quintupleOneSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 =
      pentagonalSeries ℤ ^ 5 := by
  let D := DualNumber ℤ
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let eps : D := DualNumber.eps
  have huv : (1 + eps) * (1 - eps) = 1 := by
    rw [← sq_sub_sq, one_pow, dual_eps_sq, sub_zero]
  let z : Dˣ := ⟨1 + eps, 1 - eps, huv, mul_comm (1 + eps) (1 - eps) ▸ huv⟩
  have hz_val : (z : D) = 1 + eps := rfl
  have hz_inv : ((z⁻¹ : Dˣ) : D) = 1 - eps := rfl
  have hz_zpow : ∀ m : ℤ, (((z : Dˣ) ^ m : Dˣ) : D) = 1 + TrivSqZeroExt.inl m * eps := fun m ↦ by
    cases m with
    | ofNat n => simpa [z] using dual_one_add_eps_pow 1 n
    | negSucc n =>
      rw [Int.negSucc_eq, ← Nat.cast_succ, ← neg_one_mul ((n + 1 : ℕ) : ℤ), zpow_mul, zpow_neg_one,
        zpow_natCast, Units.val_pow_eq_pow_val, hz_inv, sub_eq_add_neg,
        show -(eps : D) = TrivSqZeroExt.inl (-1) * eps by
          rw [TrivSqZeroExt.inl_neg, TrivSqZeroExt.inl_one, neg_one_mul]]
      simpa [Int.negSucc_eq] using dual_one_add_eps_pow (-1) (n + 1)
  have hqtp := quintuple_product z
  have hRHS : (∑' k : ℤ, ((((z⁻¹ : Dˣ) ^ (3 * k - 1) : Dˣ) : D) -
      (((z : Dˣ) ^ (3 * k) : Dˣ) : D)) • (X : D⟦X⟧) ^ pentagonal k) =
      C eps * quintupleOneSeries D := by
    rw [quintupleOneSeries_eq_tsum, ← (hasSum_quintupleOneSeries D).summable.tsum_mul_left (C eps)]
    refine tsum_congr fun k ↦ ?_
    have hz1 : (((z⁻¹ : Dˣ) ^ (3 * k - 1) : Dˣ) : D) = 1 + TrivSqZeroExt.inl (1 - 3 * k) * eps := by
      rw [inv_zpow, ← zpow_neg, show -(3 * k - 1) = 1 - 3 * k by ring]; exact hz_zpow (1 - 3 * k)
    have hz2 : (((z : Dˣ) ^ (3 * k) : Dˣ) : D) = 1 + TrivSqZeroExt.inl (3 * k) * eps :=
      hz_zpow (3 * k)
    rw [hz1, hz2, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← TrivSqZeroExt.inl_sub,
      show (1 - 3 * k) - 3 * k = 1 - 6 * k by ring]
    have hinl : (1 - 6 * (k : D)) = TrivSqZeroExt.inl (1 - 6 * k) := by
      rw [← TrivSqZeroExt.inl_one, show (6 : D) = TrivSqZeroExt.inl 6 from rfl,
        show (k : D) = TrivSqZeroExt.inl k from rfl, ← TrivSqZeroExt.inl_mul,
        ← TrivSqZeroExt.inl_sub]
    rw [hinl, mul_comm]
  have hLHS : (C (z : D) - 1) * pentagonalSeries D *
      (∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
      C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
    have hcz : C (z : D) - 1 = C eps := by rw [hz_val, map_add, map_one, add_sub_cancel_left]
    have heps_p0 : eps * (1 + eps) = eps := by
      rw [mul_add, mul_one, ← sq, dual_eps_sq, add_zero]
    have heps_m0 : eps * (1 - eps) = eps := by
      rw [mul_sub, mul_one, ← sq, dual_eps_sq, sub_zero]
    have heps_p : eps * (1 + eps) = eps * 1 := heps_p0.trans (mul_one eps).symm
    have heps_m : eps * (1 - eps) = eps * 1 := heps_m0.trans (mul_one eps).symm
    have heps_p2 : eps * (1 + eps) ^ 2 = eps * 1 := by
      rw [sq, ← mul_assoc, heps_p0, heps_p]
    have heps_m2 : eps * (1 - eps) ^ 2 = eps * 1 := by
      rw [sq, ← mul_assoc, heps_m0, heps_m]
    have hp1 : C eps * (∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))) =
        C eps * pentagonalSeries D := by
      simpa only [one_mul, map_one, WithPiTopology.tprod_one_sub_X_pow] using
        C_eps_mul_tprod_one_sub eps 1 one_ne_zero 1 (z : D) 1 (hz_val ▸ heps_p)
    have hp2 : C eps * (∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))) =
        C eps * pentagonalSeries D := by
      simpa only [one_mul, map_one, WithPiTopology.tprod_one_sub_X_pow] using
        C_eps_mul_tprod_one_sub eps 1 one_ne_zero 1 ((z⁻¹ : Dˣ) : D) 1 (hz_inv ▸ heps_m)
    have hp3 : C eps * (∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
        C eps * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) := by
      simpa only [map_one, one_mul] using
        C_eps_mul_tprod_one_sub eps 2 (NeZero.ne 2) 1 ((z : D) ^ 2) 1 (hz_val ▸ heps_p2)
    have hp4 : C eps * (∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))) =
        C eps * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) := by
      simpa only [map_one, one_mul] using
        C_eps_mul_tprod_one_sub eps 2 (NeZero.ne 2) 1 (((z⁻¹ : Dˣ) : D) ^ 2) 1 (hz_inv ▸ heps_m2)
    set P0 := pentagonalSeries D
    set P1 := ∏' n : ℕ, (1 - C (z : D) * (X : D⟦X⟧) ^ (n + 1))
    set P2 := ∏' n : ℕ, (1 - C ((z⁻¹ : Dˣ) : D) * (X : D⟦X⟧) ^ (n + 1))
    set P3 := ∏' n : ℕ, (1 - C ((z : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))
    set P4 := ∏' n : ℕ, (1 - C (((z⁻¹ : Dˣ) : D) ^ 2) * (X : D⟦X⟧) ^ (2 * n + 1))
    set Q := ∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))
    calc (C (z : D) - 1) * P0 * P1 * P2 * P3 * P4
        = P0 * (C eps * P1) * P2 * P3 * P4 := by rw [hcz]; ring
      _ = P0 ^ 2 * (C eps * P2) * P3 * P4 := by rw [hp1]; ring
      _ = P0 ^ 3 * (C eps * P3) * P4 := by rw [hp2]; ring
      _ = P0 ^ 3 * Q * (C eps * P4) := by rw [hp3]; ring
      _ = C eps * P0 ^ 3 * Q ^ 2 := by rw [hp4]; ring
  rw [hLHS, hRHS] at hqtp
  have hmul := congrArg (· * expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2) hqtp
  have hL2 : (C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2) *
      expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2 = C eps * pentagonalSeries D ^ 5 := by
    calc (C eps * pentagonalSeries D ^ 3 * (∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) ^ 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries D) ^ 2
        = C eps * pentagonalSeries D ^ 3 *
            ((∏' n : ℕ, (1 - (X : D⟦X⟧) ^ (2 * n + 1))) *
              expand 2 (NeZero.ne 2) (pentagonalSeries D)) ^ 2 := by ring
      _ = C eps * pentagonalSeries D ^ 5 := by
          rw [tprod_one_sub_odd_mul_expand_two]; ring
  rw [hL2] at hmul
  ext n
  let φ : ℤ →+* D := TrivSqZeroExt.inlHom ℤ ℤ
  have hn := congrArg (fun f : D⟦X⟧ ↦ TrivSqZeroExt.snd (coeff n f)) hmul
  have hmapP : pentagonalSeries D = map φ (pentagonalSeries ℤ) :=
    (map_pentagonalSeries φ).symm
  have hmapQ : quintupleOneSeries D = map φ (quintupleOneSeries ℤ) :=
    (map_quintupleOneSeries φ).symm
  rw [mul_assoc (C eps), hmapP, hmapQ, ← map_expand, ← map_pow (map φ) _ 2,
    ← map_mul, ← map_pow (map φ) _ 5, snd_coeff_eps_mul_map,
    snd_coeff_eps_mul_map] at hn
  exact hn.symm

/-- Differential specialization of Watson's quintuple product identity at $z = 1$:
$Q_1(X) (X^2; X^2)_\infty^2 = (X; X)_\infty^5$ over any commutative ring `R`. -/
theorem quintupleOneSeries_mul_expand_two_sq (R : Type*) [CommRing R] :
    quintupleOneSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      pentagonalSeries R ^ 5 := by
  have h := congrArg (map (Int.castRingHom R)) quintupleOneSeries_mul_expand_two_sq_int
  simpa only [map_mul, map_pow, map_expand, map_quintupleOneSeries,
    map_pentagonalSeries] using h

end PaperLib.PowerSeries
