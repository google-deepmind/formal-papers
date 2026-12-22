/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.BivariateCrank
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Mao–Xia Generating Functions for Beck's Crank Moment Statistics $M_\omega$

Derives Mao–Xia's general generating function for Beck's residual one-count crank statistic
$M_\omega(a, k, n)$ over arbitrary Hausdorff topological fields with a primitive $k$-th root of
unity, together with the modulo-$4$ difference identity for $M_\omega(1, 4, n) - M_\omega(3, 4, n)$
over $\mathbb{Z}\llbracket X \rrbracket$, $\mathbb{Q}\llbracket X \rrbracket$, and
$\mathbb{Q}\llparenthesis X \rrparenthesis$, proved unconditionally under standard Lean axioms:

1. **General $M_\omega(a, k, n)$ generating function (`PowerSeries`)**:
   Defines `PaperLib.PowerSeries.beckMOmegaSeries` and proves
   `PaperLib.PowerSeries.beckMOmegaSeries_eq_sum_range` and
   `PaperLib.PowerSeries.beckMOmegaSeries_eq_add_sum_Ico` by root-of-unity orthogonality applied to
   `PowerSeries.crankNumOnesSeries_eq`.
2. **Modulo-$4$ difference identity (`PowerSeries`, `LaurentSeries`)**:
   Specializes `PowerSeries.crankNumOnesSeries_eq` to the Gaussian integer unit
   $i \in \mathbb{Z}[i]^\times$ and takes imaginary parts to prove
   `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_int`, pushing it forward to
   `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_rat` and
   `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_laurent`.

## Main definitions

* `PaperLib.PowerSeries.beckMOmegaSeries`: generating series
  $\sum_{n=0}^\infty M_\omega(r, m, n) X^n$ over any semiring `R`.

## Main results

* `PaperLib.PowerSeries.beckMOmegaSeries_def`, `PaperLib.PowerSeries.coeff_beckMOmegaSeries`,
  `PaperLib.PowerSeries.constantCoeff_beckMOmegaSeries`: definitional and coefficient API for
  `beckMOmegaSeries`.
* `PaperLib.PowerSeries.beckMOmegaSeries_eq_sum_range`,
  `PaperLib.PowerSeries.beckMOmegaSeries_eq_add_sum_Ico`: Mao–Xia's general generating function for
  $M_\omega(a, k, n)$ (full sum and $T(X)$-separated form).
* `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_int`,
  `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_rat`,
  `PaperLib.PowerSeries.beckMOmegaSeries_sub_mod_four_laurent`: modulo-$4$ difference identities
  for $M_\omega(1, 4, n) - M_\omega(3, 4, n)$ over $\mathbb{Z}\llbracket X \rrbracket$,
  $\mathbb{Q}\llbracket X \rrbracket$, and $\mathbb{Q}\llparenthesis X \rrparenthesis$.

## References

* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* S. H. Chan, R. Mao, and R. Osburn, *Variations of Andrews–Beck type congruences*,
  J. Math. Anal. Appl. **495** (2020), no. 2, 124771, `doi:10.1016/j.jmaa.2020.124771`.
* S. Chern, *Weighted partition rank and crank moments. III. A list of Andrews–Beck type
  congruences modulo 5, 7, 11 and 13*, Int. J. Number Theory **18** (2022), no. 1, 141–163,
  `doi:10.1142/s1793042122500117`.
* L. X. Jin, E. H. Liu, and E. X. W. Xia, *Proofs of some conjectures of Chan–Mao–Osburn on Beck's
  partition statistics*, Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. RACSAM **116** (2022),
  no. 3, `doi:10.1007/s13398-022-01278-6`.
* B. L. S. Lin, L. Peng, and P. C. Toh, *Weighted generalized crank moments for k-colored
  partitions and Andrews–Beck type congruences*, Discrete Math. **344** (2021), no. 8, 112450,
  `doi:10.1016/j.disc.2021.112450`.
* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology LaurentSeries

section Helpers

private lemma coeff_tsum_eq_sum_range {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d m, d + 1 ≤ m → X ^ (d + 1) ∣ f m) (d : ℕ) :
    coeff d (∑' n : ℕ, f n) = coeff d (∑ n ∈ Finset.range (d + 1), f n) := by
  have hs : HasSum f (mk fun e ↦ coeff e (∑ m ∈ Finset.range (e + 1), f m)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro e
    rw [coeff_mk, map_sum]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
      (hf e m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e (Nat.lt_succ_self e)
  rw [hs.tsum_eq, coeff_mk]

private lemma map_tsum_of_X_pow_dvd {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S]
    (φ : R →+* S) {f : ℕ → R⟦X⟧} {g : ℕ → S⟦X⟧}
    (hf : ∀ d m, d + 1 ≤ m → X ^ (d + 1) ∣ f m)
    (hg : ∀ d m, d + 1 ≤ m → X ^ (d + 1) ∣ g m)
    (hfg : ∀ n, map φ (f n) = g n) :
    map φ (∑' n : ℕ, f n) = ∑' n : ℕ, g n := by
  ext d
  rw [coeff_map, coeff_tsum_eq_sum_range hf d, coeff_tsum_eq_sum_range hg d,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← hfg n, coeff_map]

private lemma cc_tprod_one_sub_C_mul_X_pow_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (z : R) :
    constantCoeff (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) = 1 := by
  have heq : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (n + 1))) =
      fun n : ℕ ↦ 1 - (C z * X) * (X : R⟦X⟧) ^ n := by
    funext n; rw [mul_assoc, ← pow_succ']
  rw [heq, constantCoeff_tprod_one_sub_mul_pow _ constantCoeff_X]; simp

end Helpers

section MaoXiaGeneral

/-- Generating series $\sum_{n=0}^\infty M_\omega(r, m, n) X^n$ over a semiring `R`. -/
@[expose] noncomputable def beckMOmegaSeries (R : Type*) [Semiring R] (r : ℤ) (m : ℕ) : R⟦X⟧ :=
  mk fun n ↦ (Nat.Partition.beckMOmega r m n : R)

/-- Definitional unfolding of `PaperLib.PowerSeries.beckMOmegaSeries`. -/
theorem beckMOmegaSeries_def (R : Type*) [Semiring R] (r : ℤ) (m : ℕ) :
    beckMOmegaSeries R r m = mk fun n ↦ (Nat.Partition.beckMOmega r m n : R) :=
  rfl

/-- The `n`-th coefficient of `beckMOmegaSeries R r m` is `Nat.Partition.beckMOmega r m n`. -/
@[simp, grind =]
theorem coeff_beckMOmegaSeries (R : Type*) [Semiring R] (r : ℤ) (m n : ℕ) :
    coeff n (beckMOmegaSeries R r m) = (Nat.Partition.beckMOmega r m n : R) :=
  coeff_mk n _

/-- The constant coefficient of `beckMOmegaSeries R r m` is `0`. -/
@[simp, grind =]
theorem constantCoeff_beckMOmegaSeries (R : Type*) [Semiring R] (r : ℤ) (m : ℕ) :
    constantCoeff (beckMOmegaSeries R r m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_beckMOmegaSeries]
  simp

private lemma crankS_field_eq {K : Type*} [Field K] [TopologicalSpace K] :
    crankS K = ∑' n : ℕ, (X : K⟦X⟧) ^ (n + 2) * (1 - (X : K⟦X⟧) ^ (n + 2))⁻¹ := by
  rw [crankS_def]
  congr 1
  funext n
  rw [invOfUnit_eq' _ 1 (by simp)]

/-- **Mao–Xia generating function for $M_\omega(a, k, n)$ (full sum over $0 \le j < k$)** over any
Hausdorff topological field `K`, for `1 ≤ k` invertible in `K`, primitive `k`-th root of unity
`ζ : K`, and residue `a : ℤ`. -/
theorem beckMOmegaSeries_eq_sum_range {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    {k : ℕ} (hk : 1 ≤ k) (hkK : (k : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ k) (a : ℤ) :
    beckMOmegaSeries K a k =
      (k : K)⁻¹ • ∑ j ∈ Finset.range k,
        C (ζ ^ (-a * (j : ℤ))) * pentagonalSeries K *
          (∏' n : ℕ, (1 - C (ζ ^ j) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
          (∏' n : ℕ, (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
          ((∑' n : ℕ, C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1) *
              (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1))⁻¹) - crankS K) := by
  -- Step 1: Express each `j`-th summand via `crankNumOnesSeries (ζu ^ j)`.
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let ζu : Kˣ := Units.mk0 ζ hζ0
  have hζu_prim : IsPrimitiveRoot ζu k :=
    ⟨Units.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Units.val hl)⟩
  have hunit_j : ∀ j : ℕ, ((ζu ^ j : Kˣ) : K) = ζ ^ j := fun j ↦ rfl
  have hunit_j_inv : ∀ j : ℕ, (((ζu ^ j)⁻¹ : Kˣ) : K) = (ζ ^ j)⁻¹ := fun j ↦ by simp [ζu]
  have hspec : ∀ j : ℕ,
      C (ζ ^ (-a * (j : ℤ))) * crankNumOnesSeries (ζu ^ j) =
        C (ζ ^ (-a * (j : ℤ))) * pentagonalSeries K *
          (∏' n : ℕ, (1 - C (ζ ^ j) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
          (∏' n : ℕ, (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
          ((∑' n : ℕ, C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1) *
              (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1))⁻¹) - crankS K) := fun j ↦ by
    rw [crankNumOnesSeries_eq (ζu ^ j)]
    have h1 : invOfUnit (∏' n : ℕ, (1 - C ((ζu ^ j : Kˣ) : K) * (X : K⟦X⟧) ^ (n + 1))) 1 =
        (∏' n : ℕ, (1 - C (ζ ^ j) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ := by
      rw [invOfUnit_eq' _ 1 (cc_tprod_one_sub_C_mul_X_pow_succ _), hunit_j]
    have h2 : invOfUnit (∏' n : ℕ, (1 - C (((ζu ^ j)⁻¹ : Kˣ) : K) * (X : K⟦X⟧) ^ (n + 1))) 1 =
        (∏' n : ℕ, (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ := by
      rw [invOfUnit_eq' _ 1 (cc_tprod_one_sub_C_mul_X_pow_succ _), hunit_j_inv]
    have h3 : (∑' n : ℕ, C (((ζu ^ j)⁻¹ : Kˣ) : K) * (X : K⟦X⟧) ^ (n + 1) *
          invOfUnit (1 - C (((ζu ^ j)⁻¹ : Kˣ) : K) * (X : K⟦X⟧) ^ (n + 1)) 1) =
        ∑' n : ℕ, C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1) *
          (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1))⁻¹ := by
      congr 1; funext n; rw [hunit_j_inv, invOfUnit_eq' _ 1 (by simp)]
    rw [h1, h2, h3]; ring
  -- Step 2: Compare coefficients and evaluate the geometric sum by root-of-unity orthogonality.
  simp_rw [← hspec]
  ext n
  rw [coeff_beckMOmegaSeries, map_smul, map_sum, Nat.Partition.beckMOmega_def, Nat.cast_sum,
    Finset.sum_filter]
  simp only [smul_eq_mul, coeff_C_mul, coeff_crankNumOnesSeries, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hind : (∑ j ∈ Finset.range k, ζ ^ (-a * (j : ℤ)) * ((p.numOnes : K) *
        ((((ζu ^ j) ^ p.crank' : Kˣ) : K)))) =
      (p.numOnes : K) * ∑ j ∈ Finset.range k, (ζ ^ (p.crank' - a)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzpow : (((ζu ^ j) ^ p.crank' : Kˣ) : K) = ζ ^ (p.crank' * (j : ℤ)) := by
      have : (ζu ^ j) ^ p.crank' = ζu ^ (p.crank' * (j : ℤ)) := by
        rw [← zpow_natCast ζu j, ← zpow_mul, mul_comm]
      rw [this, Units.val_zpow_eq_zpow_val]; rfl
    rw [hzpow, ← zpow_natCast (ζ ^ (p.crank' - a)) j, ← zpow_mul]
    have hcomb : ζ ^ (-a * (j : ℤ)) * ζ ^ (p.crank' * (j : ℤ)) =
        ζ ^ ((p.crank' - a) * (j : ℤ)) := by
      rw [← zpow_add₀ hζ0]; congr 1; ring
    linear_combination (p.numOnes : K) * hcomb
  rw [← Finset.mul_sum, hind]
  have hsum_j : ∑ j ∈ Finset.range k, (ζ ^ (p.crank' - a)) ^ j =
      if p.crank' ≡ a [ZMOD (k : ℤ)] then (k : K) else 0 := by
    have hmod_dvd : p.crank' ≡ a [ZMOD (k : ℤ)] ↔ (k : ℤ) ∣ p.crank' - a := by
      rw [Int.modEq_iff_dvd, dvd_sub_comm]
    have hz1 : ζ ^ (p.crank' - a) = 1 ↔ (k : ℤ) ∣ p.crank' - a := by
      have := hζu_prim.zpow_eq_one_iff_dvd (p.crank' - a)
      simpa [← Units.val_inj, ζu] using this
    split_ifs with h1
    · have h_one : ζ ^ (p.crank' - a) = 1 := hz1.mpr (hmod_dvd.mp h1)
      simp [h_one]
    · have h_ne : ζ ^ (p.crank' - a) ≠ 1 := fun h_one ↦ h1 (hmod_dvd.mpr (hz1.mp h_one))
      have hkpow : (ζ ^ (p.crank' - a)) ^ k = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h_ne)) (by
        rw [geom_sum_mul_neg, hkpow, sub_self, zero_mul])
  rw [hsum_j]
  split_ifs with h
  · rw [mul_comm (p.numOnes : K), inv_mul_cancel_left₀ hkK]
  · simp

/-- **Mao–Xia generating function for $M_\omega(a, k, n)$ (separated $j = 0$ term $T(X)$)** over
any Hausdorff topological field `K`, for `1 ≤ k` invertible in `K` and primitive `k`-th root `ζ`. -/
theorem beckMOmegaSeries_eq_add_sum_Ico {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    {k : ℕ} (hk : 1 ≤ k) (hkK : (k : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ k) (a : ℤ) :
    beckMOmegaSeries K a k =
      (k : K)⁻¹ • (X * ((1 - X) * pentagonalSeries K)⁻¹) +
        (k : K)⁻¹ • ∑ j ∈ Finset.Ico 1 k,
          C (ζ ^ (-a * (j : ℤ))) * pentagonalSeries K *
            (∏' n : ℕ, (1 - C (ζ ^ j) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
            (∏' n : ℕ, (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1)))⁻¹ *
            ((∑' n : ℕ, C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1) *
                (1 - C ((ζ ^ j)⁻¹) * (X : K⟦X⟧) ^ (n + 1))⁻¹) - crankS K) := by
  rw [beckMOmegaSeries_eq_sum_range hk hkK hζ a, ← smul_add]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
  have herase : (Finset.range k).erase 0 = Finset.Ico 1 k := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [herase]
  congr 1
  simp only [pow_zero, inv_one, map_one, one_mul]
  rw [show ζ ^ (-a * ((0 : ℕ) : ℤ)) = 1 by simp, map_one, one_mul,
    WithPiTopology.tprod_one_sub_X_pow K]
  have htele : (∑' n : ℕ, (X : K⟦X⟧) ^ (n + 1) * (1 - (X : K⟦X⟧) ^ (n + 1))⁻¹) - crankS K =
      X * (1 - X)⁻¹ := by
    let t : ℕ → K⟦X⟧ := fun n ↦ (X : K⟦X⟧) ^ (n + 1) * (1 - (X : K⟦X⟧) ^ (n + 1))⁻¹
    have ht_dvd : ∀ d m : ℕ, d + 1 ≤ m → X ^ (d + 1) ∣ t m := fun d m hm ↦
      dvd_mul_of_dvd_left (pow_dvd_pow (X : K⟦X⟧) (by omega)) _
    rw [crankS_field_eq]
    change (∑' n : ℕ, t n) - (∑' n : ℕ, t (n + 1)) = X * (1 - X)⁻¹
    ext d
    rw [map_sub, coeff_tsum_eq_sum_range ht_dvd d,
      coeff_tsum_eq_sum_range (fun e m hm ↦ ht_dvd e (m + 1) (by omega)) d,
      ← map_sub, Finset.sum_range_succ' t d, Finset.sum_range_succ (fun n ↦ t (n + 1)) d,
      show (∑ n ∈ Finset.range d, t (n + 1) + t 0) -
          (∑ n ∈ Finset.range d, t (n + 1) + t (d + 1)) = t 0 - t (d + 1) by abel,
      map_sub]
    have hlast : coeff d (t (d + 1)) = 0 :=
      X_pow_dvd_iff.mp (ht_dvd d (d + 1) le_rfl) d (Nat.lt_succ_self d)
    simp [t, hlast]
  rw [htele, _root_.PowerSeries.mul_inv_rev]
  have hp : pentagonalSeries K * (pentagonalSeries K)⁻¹ = 1 :=
    _root_.PowerSeries.mul_inv_cancel _ (by simp)
  calc pentagonalSeries K * (pentagonalSeries K)⁻¹ * (pentagonalSeries K)⁻¹ *
        (X * (1 - X)⁻¹)
      = (pentagonalSeries K * (pentagonalSeries K)⁻¹) *
          (X * ((pentagonalSeries K)⁻¹ * (1 - X)⁻¹)) := by ring
    _ = _ := by rw [hp, one_mul]

end MaoXiaGeneral

section ModFourGaussianInt

private def gaussImHom : GaussianInt →+ ℤ :=
  AddMonoidHom.mk' Zsqrtd.im fun _ _ ↦ rfl

private noncomputable def gaussImSeries : (GaussianInt)⟦X⟧ →+ ℤ⟦X⟧ where
  toFun f := mk fun n ↦ (coeff n f).im
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private lemma coeff_gaussImSeries (f : (GaussianInt)⟦X⟧) (n : ℕ) :
    coeff n (gaussImSeries f) = (coeff n f).im := by
  dsimp [gaussImSeries]
  exact coeff_mk n _

private lemma gaussImSeries_map_intCast_mul (a : ℤ⟦X⟧) (b : (GaussianInt)⟦X⟧) :
    gaussImSeries (map (Int.castRingHom GaussianInt) a * b) = a * gaussImSeries b := by
  ext n
  rw [coeff_gaussImSeries, coeff_mul, coeff_mul]
  change gaussImHom (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    coeff p.1 (map (Int.castRingHom GaussianInt) a) * coeff p.2 b) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_map, Int.coe_castRingHom, coeff_gaussImSeries]
  change ((a.coeff p.1 : GaussianInt) * b.coeff p.2).im = a.coeff p.1 * (b.coeff p.2).im
  rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]

private lemma gaussImSeries_map_intCast (a : ℤ⟦X⟧) :
    gaussImSeries (map (Int.castRingHom GaussianInt) a) = 0 := by
  ext n
  simp [coeff_gaussImSeries]

private lemma tprod_one_add_two_mul_succ_mul_J2 {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] :
    (∏' n : ℕ, (1 + (X : A⟦X⟧) ^ (2 * (n + 1)))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries A) =
      expand 4 (NeZero.ne 4) (pentagonalSeries A) := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (tprod_one_add_succ_mul_pentagonalSeries (R := A))
  have hmulti : Multipliable fun n : ℕ ↦ (1 + (X : A⟦X⟧) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ (1 + (X : A⟦X⟧) ^ (n + 1))) =
        fun n : ℕ ↦ 1 + (X : A⟦X⟧) * (X : A⟦X⟧) ^ n := by
      funext n; rw [← pow_succ']
    rw [heq]
    exact multipliable_one_add_mul_pow X constantCoeff_X
  rw [map_mul, expand_tprod hmulti, ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)] at h
  rw [← h]
  congr 2
  funext n
  rw [map_add, map_one, map_pow, expand_X, ← pow_mul]

private lemma map_intCast_pentagonal (R : Type*) [CommRing R] :
    map (Int.castRingHom R) (pentagonalSeries ℤ) = pentagonalSeries R := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
    simp
  · rw [coeff_pentagonalSeries_eq_zero ℤ hn, coeff_pentagonalSeries_eq_zero R hn, map_zero]

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R⟦X⟧)
    (ha : constantCoeff a = 1) :
    map f (invOfUnit a 1) = invOfUnit (map f a) 1 := by
  have hfa : constantCoeff (map f a) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha,
      map_one]
  refine (isUnit_iff_constantCoeff.mpr (hfa ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hfa, ← map_mul, mul_invOfUnit _ 1 ha, map_one]

private def gaussIUnit : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩

private lemma gaussImSeries_crankNumOnes_iUnit :
    gaussImSeries (crankNumOnesSeries gaussIUnit) =
      beckMOmegaSeries ℤ 1 4 - beckMOmegaSeries ℤ 3 4 := by
  ext n
  rw [coeff_gaussImSeries, coeff_crankNumOnesSeries, map_sub, coeff_beckMOmegaSeries,
    coeff_beckMOmegaSeries, Nat.Partition.beckMOmega_def, Nat.Partition.beckMOmega_def,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  change gaussImHom (∑ p : n.Partition, (p.numOnes : GaussianInt) *
    ((gaussIUnit ^ p.crank' : GaussianIntˣ) : GaussianInt)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hi_pow4 : gaussIUnit ^ (4 : ℤ) = 1 := Units.ext (by ext <;> decide)
  have him_zpow : ∀ c : ℤ, ((gaussIUnit ^ c : GaussianIntˣ) : GaussianInt).im =
      (if c % 4 = 1 then 1 else 0) - (if c % 4 = 3 then 1 else 0) := fun c ↦ by
    have hrem : c = 4 * (c / 4) + c % 4 := (Int.mul_ediv_add_emod c 4).symm
    have hi_mod : gaussIUnit ^ c = gaussIUnit ^ (c % 4) := by
      calc gaussIUnit ^ c = gaussIUnit ^ (4 * (c / 4) + c % 4) := by rw [← hrem]
        _ = (gaussIUnit ^ (4 : ℤ)) ^ (c / 4) * gaussIUnit ^ (c % 4) := by rw [zpow_add, zpow_mul]
        _ = gaussIUnit ^ (c % 4) := by rw [hi_pow4, one_zpow, one_mul]
    rw [hi_mod]
    have := Int.emod_nonneg c (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos c (by decide : (0 : ℤ) < 4)
    rcases show c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 by omega with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  change ((p.numOnes : GaussianInt) *
    ((gaussIUnit ^ p.crank' : GaussianIntˣ) : GaussianInt)).im = _
  rw [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero, him_zpow p.crank']
  have hmod1 : p.crank' ≡ 1 [ZMOD (4 : ℕ)] ↔ p.crank' % 4 = 1 := by simp [Int.ModEq]
  have hmod3 : p.crank' ≡ 3 [ZMOD (4 : ℕ)] ↔ p.crank' % 4 = 3 := by simp [Int.ModEq]
  split_ifs with ha1 ha3 hb1 hb3 <;> simp_all

private lemma gaussImSeries_iUnit_inv_lambert :
    let : TopologicalSpace GaussianInt := ⊥
    gaussImSeries (∑' n : ℕ, C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
        (X : (GaussianInt)⟦X⟧) ^ (n + 1) *
        invOfUnit (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
          (X : (GaussianInt)⟦X⟧) ^ (n + 1)) 1) =
      -∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n + 1) * invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1 := by
  let : TopologicalSpace GaussianInt := ⊥
  have : DiscreteTopology GaussianInt := ⟨rfl⟩
  let emb : ℤ⟦X⟧ →+* (GaussianInt)⟦X⟧ := map (Int.castRingHom GaussianInt)
  let termG : ℕ → (GaussianInt)⟦X⟧ := fun n ↦
    C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : (GaussianInt)⟦X⟧) ^ (n + 1) *
      invOfUnit (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
        (X : (GaussianInt)⟦X⟧) ^ (n + 1)) 1
  let termZ : ℕ → ℤ⟦X⟧ := fun n ↦
    (X : ℤ⟦X⟧) ^ (n + 1) * invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1
  have hterm_im : ∀ n : ℕ, gaussImSeries (termG n) = -termZ n := fun n ↦ by
    let u : (GaussianInt)⟦X⟧ :=
      C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : (GaussianInt)⟦X⟧) ^ (n + 1)
    have hi2 : ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) ^ 2 = -1 := by ext <;> decide
    have hu2 : u ^ 2 = -(X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)) := by
      dsimp [u]
      rw [mul_pow, ← map_pow, hi2, map_neg, map_one, ← pow_mul, mul_comm (n + 1) 2]
      ring
    have h1u2 : (1 - u) * (1 + u) = emb (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by
      calc (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
        _ = 1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)) := by rw [hu2, sub_neg_eq_add]
        _ = emb (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by simp [emb]
    have hrat : termG n = (u + u ^ 2) *
        emb (invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1) := by
      have hcc_u : constantCoeff (1 - u) = 1 := by simp [u]
      have hcc_x : constantCoeff (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) = 1 := by simp
      refine (isUnit_iff_constantCoeff.mpr (hcc_u ▸ isUnit_one)).mul_left_cancel ?_
      dsimp [termG]
      change (1 - u) * (u * invOfUnit (1 - u) 1) =
        (1 - u) * ((u + u ^ 2) * emb (invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1))
      rw [mul_left_comm (1 - u) u, mul_invOfUnit _ 1 hcc_u, mul_one]
      calc u = u * 1 := (mul_one u).symm
        _ = u * emb ((1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) *
              invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1) := by
            rw [mul_invOfUnit _ 1 hcc_x, map_one]
        _ = u * ((1 - u) * (1 + u)) * emb (invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1) := by
            rw [map_mul, ← h1u2, ← mul_assoc]
        _ = (1 - u) * ((u + u ^ 2) * emb (invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1)) := by
            ring
    rw [hrat, mul_comm, gaussImSeries_map_intCast_mul]
    have him_u : gaussImSeries (u + u ^ 2) = -(X : ℤ⟦X⟧) ^ (n + 1) := by
      ext m
      rw [coeff_gaussImSeries, map_add, hu2, map_neg, coeff_X_pow]
      dsimp [u]
      rw [coeff_C_mul_X_pow]
      split_ifs with h1 h2
      · exfalso; omega
      · simp [gaussIUnit, h1]
      · simp [h1]
      · simp [h1]
    rw [him_u]
    dsimp [termZ]
    ring
  have hG_dvd : ∀ d m, d + 1 ≤ m → (X : (GaussianInt)⟦X⟧) ^ (d + 1) ∣ termG m := fun d m hm ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have hZ_dvd : ∀ d m, d + 1 ≤ m → (X : ℤ⟦X⟧) ^ (d + 1) ∣ termZ m := fun d m hm ↦
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  ext d
  rw [coeff_gaussImSeries, map_neg, coeff_tsum_eq_sum_range hG_dvd d,
    coeff_tsum_eq_sum_range hZ_dvd d]
  change gaussImHom (coeff d (∑ n ∈ Finset.range (d + 1), termG n)) = _
  rw [map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change gaussImHom (coeff d (termG n)) = -coeff d (termZ n)
  have ht_im := congrArg (coeff d) (hterm_im n)
  rwa [coeff_gaussImSeries, map_neg] at ht_im

/-- **Modulo-$4$ Beck $M_\omega$ difference identity** in $\mathbb{Z}\llbracket X \rrbracket$:
$\sum_{n=0}^\infty (M_\omega(1, 4, n) - M_\omega(3, 4, n)) X^n =
-\frac{J_1 J_2}{J_4} \sum_{n=1}^\infty \frac{X^n}{1 + X^{2n}}$. -/
theorem beckMOmegaSeries_sub_mod_four_int :
    beckMOmegaSeries ℤ 1 4 - beckMOmegaSeries ℤ 3 4 =
      -(pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) 1 *
          ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n + 1) * invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1) := by
  let : TopologicalSpace GaussianInt := ⊥
  have : DiscreteTopology GaussianInt := ⟨rfl⟩
  let emb : ℤ⟦X⟧ →+* (GaussianInt)⟦X⟧ := map (Int.castRingHom GaussianInt)
  -- Step 1: Identify the real prefactor `J₁ / ((-iX; X)_∞ (iX; X)_∞) = J₁ J₂ / J₄`.
  have hP1 : pentagonalSeries GaussianInt = emb (pentagonalSeries ℤ) :=
    (map_intCast_pentagonal GaussianInt).symm
  have hP2 : expand 2 (NeZero.ne 2) (pentagonalSeries GaussianInt) =
      emb (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) := by
    rw [map_expand, map_intCast_pentagonal]
  have hP4 : expand 4 (NeZero.ne 4) (pentagonalSeries GaussianInt) =
      emb (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) := by
    rw [map_expand, map_intCast_pentagonal]
  set Pi := ∏' n : ℕ, (1 - C (gaussIUnit : GaussianInt) * (X : (GaussianInt)⟦X⟧) ^ (n + 1))
  set Pni := ∏' n : ℕ,
    (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : (GaussianInt)⟦X⟧) ^ (n + 1))
  have hden : Pi * Pni = ∏' n : ℕ, (1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1))) := by
    have hd_sub : ∀ c : GaussianInt, ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : (GaussianInt)⟦X⟧) ^ (d + 1) ∣ (1 - C c * X ^ (i + 1)) - 1 := fun c d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
    dsimp [Pi, Pni]
    rw [tprod_mul_tprod (hd_sub _) (hd_sub _)]
    congr 1; funext n
    have hmul : (gaussIUnit : GaussianInt) * ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
      ext <;> simp [gaussIUnit]
    have hadd : (gaussIUnit : GaussianInt) + ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 0 := by
      ext <;> simp [gaussIUnit]
    calc (1 - C (gaussIUnit : GaussianInt) * X ^ (n + 1)) *
          (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) * X ^ (n + 1))
        = 1 - C ((gaussIUnit : GaussianInt) + ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt)) *
            X ^ (n + 1) +
            C ((gaussIUnit : GaussianInt) * ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt)) *
              (X ^ (n + 1) * X ^ (n + 1)) := by rw [map_add, map_mul]; ring
      _ = 1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)) := by
          rw [hadd, hmul, map_zero, map_one, zero_mul, sub_zero, one_mul, ← pow_add,
            show n + 1 + (n + 1) = 2 * (n + 1) by omega]
  have hpref : pentagonalSeries GaussianInt * invOfUnit Pi 1 * invOfUnit Pni 1 =
      emb (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) 1) := by
    have hcc1 : constantCoeff Pi = 1 := cc_tprod_one_sub_C_mul_X_pow_succ (gaussIUnit : GaussianInt)
    have hcc2 : constantCoeff Pni = 1 :=
      cc_tprod_one_sub_C_mul_X_pow_succ ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt)
    have hcc_prod : constantCoeff (Pi * Pni) = 1 := by rw [map_mul, hcc1, hcc2, mul_one]
    have hinv_mul : invOfUnit Pi 1 * invOfUnit Pni 1 = invOfUnit (Pi * Pni) 1 := by
      refine (isUnit_iff_constantCoeff.mpr (hcc_prod ▸ isUnit_one)).mul_left_cancel ?_
      rw [mul_invOfUnit _ 1 hcc_prod,
        show Pi * Pni * (invOfUnit Pi 1 * invOfUnit Pni 1) =
          (Pi * invOfUnit Pi 1) * (Pni * invOfUnit Pni 1) by ring,
        mul_invOfUnit _ 1 hcc1, mul_invOfUnit _ 1 hcc2, mul_one]
    rw [mul_assoc (pentagonalSeries GaussianInt), hinv_mul, hden]
    have hJ4_eq := tprod_one_add_two_mul_succ_mul_J2 (A := GaussianInt)
    have hccJ4 : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries GaussianInt)) = 1 := by
      simp [constantCoeff_expand]
    have hccJ4_Z : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) = 1 := by
      simp [constantCoeff_expand]
    have hcc_add : constantCoeff (∏' n : ℕ, (1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)))) = 1 := by
      have heq : (fun n : ℕ ↦ (1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)))) =
          fun n : ℕ ↦ 1 + (X : (GaussianInt)⟦X⟧) ^ 2 * ((X : (GaussianInt)⟦X⟧) ^ 2) ^ n := by
        funext n; rw [← pow_mul, show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      rw [heq, constantCoeff_tprod_one_add_mul_pow _ (by simp)]; simp
    have hinv_add : invOfUnit (∏' n : ℕ, (1 + (X : (GaussianInt)⟦X⟧) ^ (2 * (n + 1)))) 1 =
        expand 2 (NeZero.ne 2) (pentagonalSeries GaussianInt) *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries GaussianInt)) 1 := by
      refine (isUnit_iff_constantCoeff.mpr (hcc_add ▸ isUnit_one)).mul_left_cancel ?_
      rw [mul_invOfUnit _ 1 hcc_add, ← mul_assoc, hJ4_eq, mul_invOfUnit _ 1 hccJ4]
    rw [hinv_add, ← mul_assoc, map_mul, map_mul, ← hP1, ← hP2,
      map_invOfUnit_one _ _ hccJ4_Z, ← hP4]
  -- Step 2: Embed `crankS ℤ` into `(GaussianInt)⟦X⟧` and take imaginary parts.
  have hS_emb : emb (crankS ℤ) = crankS GaussianInt := by
    rw [crankS_def, crankS_def]
    refine map_tsum_of_X_pow_dvd (Int.castRingHom GaussianInt)
      (fun d m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (fun d m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      fun n ↦ ?_
    rw [map_mul, map_pow, map_X, map_invOfUnit_one _ _ (by simp), map_sub, map_one,
      map_pow, map_X]
  rw [← gaussImSeries_crankNumOnes_iUnit, crankNumOnesSeries_eq gaussIUnit, hpref, ← hS_emb]
  have hIm_total := gaussImSeries_map_intCast_mul
    (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
      invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) 1)
    ((∑' n : ℕ, C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
        (X : (GaussianInt)⟦X⟧) ^ (n + 1) *
        invOfUnit (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
          (X : (GaussianInt)⟦X⟧) ^ (n + 1)) 1) - emb (crankS ℤ))
  have hsub_map : gaussImSeries
      ((∑' n : ℕ, C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
          (X : (GaussianInt)⟦X⟧) ^ (n + 1) *
          invOfUnit (1 - C ((gaussIUnit⁻¹ : GaussianIntˣ) : GaussianInt) *
            (X : (GaussianInt)⟦X⟧) ^ (n + 1)) 1) - emb (crankS ℤ)) =
      -∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n + 1) * invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1 := by
    rw [map_sub, gaussImSeries_iUnit_inv_lambert, gaussImSeries_map_intCast, sub_zero]
  rw [hIm_total, hsub_map]
  ring

/-- **Modulo-$4$ Beck $M_\omega$ difference identity** in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem beckMOmegaSeries_sub_mod_four_rat :
    beckMOmegaSeries ℚ 1 4 - beckMOmegaSeries ℚ 3 4 =
      -(pentagonalSeries ℚ * expand 2 (NeZero.ne 2) (pentagonalSeries ℚ) *
          (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ))⁻¹ *
          ∑' n : ℕ, (X : ℚ⟦X⟧) ^ (n + 1) * (1 + (X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹) := by
  let emb : ℤ⟦X⟧ →+* ℚ⟦X⟧ := map (Int.castRingHom ℚ)
  have h := congrArg emb beckMOmegaSeries_sub_mod_four_int
  have hLHS : ∀ r : ℤ, emb (beckMOmegaSeries ℤ r 4) = beckMOmegaSeries ℚ r 4 := fun r ↦ by
    ext n; simp [emb]
  have hsum : emb (∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n + 1) *
        invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) 1) =
      ∑' n : ℕ, (X : ℚ⟦X⟧) ^ (n + 1) * (1 + (X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹ := by
    refine map_tsum_of_X_pow_dvd (Int.castRingHom ℚ)
      (fun d m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (fun d m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      fun n ↦ ?_
    rw [map_mul, map_pow, map_X, map_invOfUnit_one _ _ (by simp), map_add,
      map_one, map_pow, map_X, invOfUnit_eq' _ 1 (by simp)]
  have hccJ4_Z : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) = 1 := by
    simp [constantCoeff_expand]
  have hccJ4_Q : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ)) = 1 := by
    simp [constantCoeff_expand]
  rw [map_sub, hLHS 1, hLHS 3, map_neg, map_mul, map_mul, map_mul, map_intCast_pentagonal,
    map_expand, map_intCast_pentagonal, map_invOfUnit_one _ _ hccJ4_Z,
    map_expand, map_intCast_pentagonal, invOfUnit_eq' _ 1 hccJ4_Q, hsum] at h
  exact h

/-- **Modulo-$4$ Beck $M_\omega$ difference identity** in
$\mathbb{Q}\llparenthesis X \rrparenthesis$. -/
theorem beckMOmegaSeries_sub_mod_four_laurent :
    (beckMOmegaSeries ℚ 1 4 : ℚ⸨X⸩) - (beckMOmegaSeries ℚ 3 4 : ℚ⸨X⸩) =
      -((pentagonalSeries ℚ : ℚ⸨X⸩) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries ℚ) : ℚ⸨X⸩) *
          (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ) : ℚ⸨X⸩)⁻¹ *
          ((∑' n : ℕ, (X : ℚ⟦X⟧) ^ (n + 1) *
            (1 + (X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) beckMOmegaSeries_sub_mod_four_rat
  have hccJ4 : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ)) ≠ 0 := by
    simp [constantCoeff_expand]
  have hinv : HahnSeries.ofPowerSeries ℤ ℚ (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ))⁻¹ =
      (HahnSeries.ofPowerSeries ℤ ℚ (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ)))⁻¹ := by
    have hmul : HahnSeries.ofPowerSeries ℤ ℚ (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ)) *
        HahnSeries.ofPowerSeries ℤ ℚ (expand 4 (NeZero.ne 4) (pentagonalSeries ℚ))⁻¹ = 1 := by
      rw [← map_mul, _root_.PowerSeries.mul_inv_cancel _ hccJ4, map_one]
    exact eq_inv_of_mul_eq_one_right hmul
  simpa only [map_sub, map_neg, map_mul, hinv] using h

end ModFourGaussianInt

end PaperLib.PowerSeries
