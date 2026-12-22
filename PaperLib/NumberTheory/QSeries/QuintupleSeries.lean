/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QSeries.QuintupleProductExt
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.QSeries.QuintupleProduct
import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Watson's Quintuple Product Identity, Euler's Fifth Power Identity, and Congruences

This module develops Watson's quintuple product identity, Euler's pentagonal fifth-power identity,
auxiliary theta-pentagonal product identities, and prime-power Freshman's Dream congruences for
`PowerSeries.pentagonalSeries`:

1. **Quintic theta series** (`PowerSeries.quinticThetaSeries`):
   defined as `PaperLib.PowerSeries.quintupleOneSeries R`, i.e.
   $\sum_{m \in \mathbb{Z}} (6m + 1) X^{m(3m+1)/2} =
   \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ over any commutative ring `R`, with full
   coefficient, `HasSum`/`tsum`, base-change, and unit APIs.
2. **Watson's quintuple product identity and Euler's fifth-power identity**:
   deduced from `PowerSeries.quintupleProduct` (`PaperLib.NumberTheory.QSeries.QuintupleProduct`)
   and `PowerSeries.quintupleOneSeries_mul_expand_two_sq` (`QuintupleProductExt`), yielding
   `PowerSeries.quintuple_tprod_eq_tsum` for any unit `u : Rˣ` and
   `PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries` over any
   commutative ring `R`.
3. **Signed pentagonal and theta identities**:
   `PowerSeries.signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four`,
   `PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two`, and
   `PowerSeries.expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four`, factored via
   `PaperLib.NumberTheory.QSeries.TwoDissection`.
4. **Prime-power Freshman's Dream congruences**:
   `PowerSeries.expand_pentagonalSeries_pow_prime_mod`,
   `PowerSeries.map_intCastRingHom_zmod_pow_prime_of_eq`,
   `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mod`, and
   `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mul_mod`.
5. **Low-degree coefficient evaluations**:
   `PowerSeries.quinticThetaSeries_low_coeffs`.

## Main declarations

* `PowerSeries.quinticThetaSeries`, `PowerSeries.quinticThetaSeries_def`,
  `PowerSeries.coeff_quinticThetaSeries`, `PowerSeries.coeff_quinticThetaSeries_pentagonal`,
  `PowerSeries.coeff_quinticThetaSeries_pentagonal_neg`,
  `PowerSeries.constantCoeff_quinticThetaSeries`, `PowerSeries.coeff_quinticThetaSeries_eq_zero`,
  `PowerSeries.map_quinticThetaSeries`, `PowerSeries.hasSum_quinticThetaSeries`,
  `PowerSeries.quinticThetaSeries_eq_tsum`, `PowerSeries.isUnit_quinticThetaSeries`.
* `PowerSeries.quintuple_tprod_eq_tsum`,
  `PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries`.
* `PowerSeries.signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four`,
  `PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two`,
  `PowerSeries.expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four`.
* `PowerSeries.expand_pentagonalSeries_pow_prime_mod`,
  `PowerSeries.map_intCastRingHom_zmod_pow_prime_of_eq`,
  `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mod`,
  `PowerSeries.expand_pentagonalSeries_pow_prime_pow_mul_mod`.
* `PowerSeries.quinticThetaSeries_low_coeffs`.

## References

* Bishnu Paudel, James A. Sellers, Haiyang Wang, *Extending recent work of Nath, Saikia, and
  Sarma on $k$-tuple $\ell$-regular partitions*, arXiv:2503.12583 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

private lemma expand_congr_arg {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst hab; rfl

private lemma pentagonal_le_self_abs (k : ℤ) : k.natAbs ≤ pentagonal k := by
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

/-! ### Part 1: Quintic Theta Series -/

section QuinticTheta
variable (R : Type*) [CommRing R]

/-- Quintic theta series $\sum_{m \in \mathbb{Z}} (6m + 1) X^{m(3m+1)/2} =
\sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$ in `R⟦X⟧`. -/
@[expose] noncomputable def quinticThetaSeries : R⟦X⟧ :=
  PaperLib.PowerSeries.quintupleOneSeries R

/-- Coefficient extraction for `PowerSeries.quinticThetaSeries`. -/
lemma coeff_quinticThetaSeries (n : ℕ) :
    coeff n (quinticThetaSeries R) =
      let s := Nat.sqrt (24 * n + 1)
      if s * s = 24 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := by
  dsimp only
  by_cases hsq : Nat.sqrt (24 * n + 1) * Nat.sqrt (24 * n + 1) = 24 * n + 1
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hsq hne]
    set s := Nat.sqrt (24 * n + 1)
    have h2 : s % 2 = 1 := by
      by_contra h0
      have hd2 : 2 ∣ s * s := (Nat.dvd_of_mod_eq_zero (by omega)).mul_right s
      rw [hsq] at hd2; omega
    have h3 : s % 3 ≠ 0 := fun h0 ↦ by
      have hd2 : 3 ∣ s * s := (Nat.dvd_of_mod_eq_zero h0).mul_right s
      rw [hsq] at hd2; omega
    have hmod6 : s % 6 = 1 ∨ s % 6 = 5 := by omega
    rcases hmod6 with hm1 | hm5
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hm1 hne]
      set m : ℕ := s / 6
      have hs : s = 6 * m + 1 := by omega
      have hp := two_mul_natCast_pentagonal_neg (m : ℤ)
      have hn : (n : ℤ) = pentagonal (-(m : ℤ)) := by
        have hsqz : ((s * s : ℕ) : ℤ) = 24 * (n : ℤ) + 1 := by exact_mod_cast hsq
        rw [hs] at hsqz; push_cast at hsqz; linarith
      have hne : n = pentagonal (-(m : ℤ)) := by exact_mod_cast hn
      rw [hne, quinticThetaSeries, PaperLib.PowerSeries.coeff_quintupleOneSeries_pentagonal]
      have hcast : (s : R) = ((s : ℤ) : R) := by norm_cast
      rw [hcast, hs]; push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega)]
      set k : ℕ := s / 6 + 1
      have hs : (s : ℤ) = 6 * (k : ℤ) - 1 := by omega
      have hp := two_mul_natCast_pentagonal (k : ℤ)
      have hn : (n : ℤ) = pentagonal (k : ℤ) := by
        have hsqz : ((s * s : ℕ) : ℤ) = 24 * (n : ℤ) + 1 := by exact_mod_cast hsq
        rw [Nat.cast_mul, hs] at hsqz; linarith
      have hne : n = pentagonal (k : ℤ) := by exact_mod_cast hn
      rw [hne, quinticThetaSeries, PaperLib.PowerSeries.coeff_quintupleOneSeries_pentagonal]
      have hcast : (s : R) = ((s : ℤ) : R) := by norm_cast
      rw [hcast, hs]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsq]
    refine PaperLib.PowerSeries.coeff_quintupleOneSeries_eq_zero R fun ⟨k, hk⟩ ↦ hsq ?_
    have h2 := two_mul_natCast_pentagonal k
    have hsqz : ((24 * n + 1 : ℕ) : ℤ) = (6 * k - 1) ^ 2 := by
      rw [← hk]; push_cast; linear_combination 12 * h2
    have hnat : 24 * n + 1 = (6 * k - 1).natAbs * (6 * k - 1).natAbs := by
      rw [← Int.ofNat_inj, hsqz, Nat.cast_mul, Int.natCast_natAbs, ← sq, sq_abs]
    rw [hnat, Nat.sqrt_eq]

/-- Defining coefficient formula for `PowerSeries.quinticThetaSeries`. -/
lemma quinticThetaSeries_def :
    quinticThetaSeries R = mk fun n ↦
      let s := Nat.sqrt (24 * n + 1)
      if s * s = 24 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := by
  ext n; rw [coeff_quinticThetaSeries, coeff_mk]

/-- Coefficient of `quinticThetaSeries R` at `pentagonal k = k * (3 * k - 1) / 2`. -/
@[simp, grind =] lemma coeff_quinticThetaSeries_pentagonal (k : ℤ) :
    coeff (pentagonal k) (quinticThetaSeries R) = (1 - 6 * k : R) := by
  rw [quinticThetaSeries, PaperLib.PowerSeries.coeff_quintupleOneSeries_pentagonal]

/-- Coefficient of `quinticThetaSeries R` at `pentagonal (-m) = m * (3 * m + 1) / 2`. -/
lemma coeff_quinticThetaSeries_pentagonal_neg (m : ℤ) :
    coeff (pentagonal (-m)) (quinticThetaSeries R) = (6 * m + 1 : R) := by
  rw [coeff_quinticThetaSeries_pentagonal]; push_cast; ring

/-- Constant coefficient of `quinticThetaSeries R`. -/
@[simp, grind =] lemma constantCoeff_quinticThetaSeries :
    constantCoeff (quinticThetaSeries R) = 1 :=
  PaperLib.PowerSeries.constantCoeff_quintupleOneSeries R

/-- Vanishing of non-pentagonal coefficients of `quinticThetaSeries R`. -/
lemma coeff_quinticThetaSeries_eq_zero {n : ℕ} (h : n ∉ Set.range pentagonal) :
    coeff n (quinticThetaSeries R) = 0 :=
  PaperLib.PowerSeries.coeff_quintupleOneSeries_eq_zero R h

/-- Bilateral series expansion of `quinticThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_quinticThetaSeries [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m))
      (quinticThetaSeries R) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (PaperLib.PowerSeries.hasSum_quintupleOneSeries R)
  refine h.congr_fun fun m ↦ ?_
  simp only [Equiv.neg_apply, Function.comp_apply]
  congr 1; push_cast; ring

/-- `tsum` representation of `quinticThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem quinticThetaSeries_eq_tsum [TopologicalSpace R] [T2Space R] :
    quinticThetaSeries R =
      ∑' m : ℤ, (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m) :=
  (hasSum_quinticThetaSeries R).tsum_eq.symm

/-- `quinticThetaSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_quinticThetaSeries : IsUnit (quinticThetaSeries R) :=
  PaperLib.PowerSeries.isUnit_quintupleOneSeries R

end QuinticTheta

/-- Base-change compatibility for `PowerSeries.quinticThetaSeries`. -/
@[simp] theorem map_quinticThetaSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (quinticThetaSeries R) = quinticThetaSeries S :=
  PaperLib.PowerSeries.map_quintupleOneSeries φ

/-! ### Part 2: Watson's Quintuple Product Identity and Euler's Fifth-Power Identity -/

section QuintupleProof

/-- **Formal Watson quintuple product identity** in `R⟦X⟧` for any unit `u : Rˣ`. -/
theorem quintuple_tprod_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (u : Rˣ) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C (u : R) * (X : R⟦X⟧) ^ n)) *
      (∏' n : ℕ, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∑' k : ℤ, (((u ^ (3 * k) : Rˣ) : R) - ((u ^ (1 - 3 * k) : Rˣ) : R)) •
        (X : R⟦X⟧) ^ pentagonal k := by
  have hq := quintupleProduct (u⁻¹) (constantCoeff_X (R := R))
  simp only [inv_inv] at hq
  have hLHS :
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (u : R) * (X : R⟦X⟧) ^ n)) *
        (∏' n : ℕ, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C ((u⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - C (u : R) * (X : R⟦X⟧) ^ n)) *
        (∏' n : ℕ, (1 - C (((u⁻¹ : Rˣ) : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - C ((u : R) ^ 2) * (X : R⟦X⟧) ^ (2 * n + 1))) := by ring
  rw [hLHS, hq, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply, smul_eq_C_mul]
  congr 1
  · congr 1
    rw [show 3 * -k = -(3 * k) by ring, inv_zpow, zpow_neg, inv_inv,
      show -3 * -k - 1 = -(1 - 3 * k) by ring, inv_zpow, zpow_neg, inv_inv]
  · congr 1
    rw [show (-k) * (3 * (-k) + 1) / 2 = k * (3 * k - 1) / 2 by ring_nf]
    have hnn : 0 ≤ k * (3 * k - 1) / 2 := by
      rcases le_or_gt k 0 with hk | hk
      · exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos hk (by omega)) (by norm_num)
      · exact Int.ediv_nonneg (mul_nonneg hk.le (by omega)) (by norm_num)
    rw [← Int.ofNat_inj, Int.natAbs_of_nonneg hnn, natCast_pentagonal]

/-- **Euler's pentagonal fifth-power identity**: over any commutative ring `R`,
$(X; X)_\infty^5 = (X^2; X^2)_\infty^2 \sum_{k \in \mathbb{Z}} (1 - 6k) X^{k(3k-1)/2}$. -/
theorem pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 5 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * quinticThetaSeries R := by
  rw [quinticThetaSeries, mul_comm, PaperLib.PowerSeries.quintupleOneSeries_mul_expand_two_sq]

end QuintupleProof

/-! ### Part 3: Signed Pentagonal and Theta Identities -/

section ClassicalThetaIdentities

/-- Signed pentagonal product identity:
`signedPentagonalSeries R * pentagonalSeries R * expand 4 _ (pentagonalSeries R) =
  expand 2 _ (pentagonalSeries R) ^ 3`. -/
theorem signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four
    (R : Type*) [CommRing R] :
    signedPentagonalSeries R * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  rw [signedPentagonalSeries_def]
  exact rescale_neg_one_pentagonalSeries_mul

/-- Quadratic pentagonal identity $(X; X)_\infty^2 = \varphi(-X) (X^2; X^2)_\infty$ in `R⟦X⟧`. -/
theorem pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) :=
  (rescale_neg_one_ramanujanPhi_mul (R := R)).symm

/-- Dilated pentagonal identity $(X^2; X^2)_\infty^2 = \varphi(-X^2) (X^4; X^4)_\infty$ in
`R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four
    (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := congrArg (expand 2 (NeZero.ne 2))
    (pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two R)
  rw [map_pow, map_mul, ← expand_mul] at h
  exact h

end ClassicalThetaIdentities

/-! ### Part 4: Freshman's Dream Prime-Power Congruences -/

section FreshmanCongruences

/-- Freshman's Dream congruence modulo prime `p`:
`expand l (pentagonalSeries ℤ) ^ p ≡ expand (l * p) (pentagonalSeries ℤ) (mod p)`. -/
theorem expand_pentagonalSeries_pow_prime_mod {p l : ℕ} (hp : p.Prime) (hl : l ≠ 0) :
    map (Int.castRingHom (ZMod p)) (expand l hl (pentagonalSeries ℤ) ^ p) =
      map (Int.castRingHom (ZMod p))
        (expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries ℤ)) := by
  rw [map_pow, map_expand, map_expand, map_pentagonalSeries, ← map_pow,
    pentagonalSeries_pow_prime_zmod hp, ← expand_mul]

/-- Lifting a congruence modulo `m` to a `p`-th power congruence modulo `m * p` when `p` is prime
and `p ∣ m`. -/
theorem map_intCastRingHom_zmod_pow_prime_of_eq {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod m)) f = map (Int.castRingHom (ZMod m)) g) :
    map (Int.castRingHom (ZMod (m * p))) (f ^ p) =
      map (Int.castRingHom (ZMod (m * p))) (g ^ p) := by
  have hdvd : ∀ n : ℕ, (m : ℤ) ∣ coeff n (f - g) := fun n ↦ by
    have hn := congrArg (coeff n) h; rw [coeff_map, coeff_map] at hn
    simp only [eq_intCast] at hn; rw [map_sub]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hn.symm
  let q : ℤ⟦X⟧ := mk fun n ↦ coeff n (f - g) / (m : ℤ)
  have hfg : f - g = C (m : ℤ) * q := by
    ext n; rw [coeff_C_mul, coeff_mk]; exact (Int.mul_ediv_cancel' (hdvd n)).symm
  have hdvd_pow : (m * p : ℤ) ∣ (m : ℤ) ^ p := by
    have hmp : m * p ∣ m ^ p := calc
      m * p ∣ m * m := mul_dvd_mul_left m hpm
      _ = m ^ 2 := (sq m).symm
      _ ∣ m ^ p := pow_dvd_pow m hp.two_le
    exact_mod_cast hmp
  have h1 : C ((m * p : ℕ) : ℤ) ∣ (f - g) ^ p := by
    rw [hfg, mul_pow, ← map_pow]; obtain ⟨c, hc⟩ := hdvd_pow
    exact ⟨C c * q ^ p, by push_cast; rw [hc, map_mul]; ring⟩
  have h2 : C ((m * p : ℕ) : ℤ) ∣ (p : ℤ⟦X⟧) * (f - g) := by
    rw [hfg]; refine ⟨q, ?_⟩
    rw [← map_natCast C p, ← mul_assoc, ← map_mul]; simp [mul_comm]
  have hdvd_diff := hp.dvd_add_pow_sub_pow_of_dvd (f - g) g h1 h2
  rw [sub_add_cancel] at hdvd_diff
  ext n; rw [coeff_map, coeff_map]; simp only [eq_intCast]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨r, hr⟩ := hdvd_diff; have hrn := congrArg (coeff n) hr
  rw [map_sub, coeff_C_mul] at hrn; push_cast at hrn ⊢
  exact ⟨-(coeff n r), by linarith⟩

private lemma map_intCastRingHom_zmod_of_dvd {a b : ℕ} (hab : a ∣ b) {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod b)) f = map (Int.castRingHom (ZMod b)) g) :
    map (Int.castRingHom (ZMod a)) f = map (Int.castRingHom (ZMod a)) g := by
  ext n; have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at hn ⊢; simp only [eq_intCast] at hn ⊢
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hn ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hab) hn

/-- Prime-power Freshman's Dream congruence modulo `p ^ k` (`1 ≤ k`):
`expand l (pentagonalSeries ℤ) ^ p ^ k ≡ expand (l * p) (pentagonalSeries ℤ) ^ p ^ (k - 1)
(mod p ^ k)`. -/
theorem expand_pentagonalSeries_pow_prime_pow_mod {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hl : l ≠ 0) :
    map (Int.castRingHom (ZMod (p ^ k))) (expand l hl (pentagonalSeries ℤ) ^ p ^ k) =
      map (Int.castRingHom (ZMod (p ^ k)))
        (expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries ℤ) ^ p ^ (k - 1)) := by
  have h := expand_pentagonalSeries_pow_prime_pow_zmod hp hk hl 1
  simp only [mul_one] at h
  have h' : expand l hl (pentagonalSeries (ZMod (p ^ k))) ^ p ^ k =
      expand (l * p) (mul_ne_zero hl hp.ne_zero) (pentagonalSeries (ZMod (p ^ k))) ^
        p ^ (k - 1) := by
    refine h.trans ?_
    congr 1
    exact expand_congr_arg _ _ (mul_comm p l) _
  simpa only [map_pow, map_expand, map_pentagonalSeries] using h'

/-- Iterated prime-power Freshman's Dream congruence modulo `p ^ (k - s + 1)` (`s ≤ k`):
`expand l (pentagonalSeries ℤ) ^ (p ^ k * m) ≡
  expand (l * p ^ s) (pentagonalSeries ℤ) ^ (p ^ (k - s) * m) (mod p ^ (k - s + 1))`. -/
theorem expand_pentagonalSeries_pow_prime_pow_mul_mod {p k l s : ℕ} (m : ℕ) (hp : p.Prime)
    (hl : l ≠ 0) (hsk : s ≤ k) :
    map (Int.castRingHom (ZMod (p ^ (k - s + 1))))
        (expand l hl (pentagonalSeries ℤ) ^ (p ^ k * m)) =
      map (Int.castRingHom (ZMod (p ^ (k - s + 1))))
        (expand (l * p ^ s) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero))
          (pentagonalSeries ℤ) ^ (p ^ (k - s) * m)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hih := map_intCastRingHom_zmod_of_dvd
      (pow_dvd_pow p (by omega : k - (s + 1) + 1 ≤ k - s + 1)) (ih (by omega))
    have hstep := expand_pentagonalSeries_pow_prime_pow_mod (l := l * p ^ s) hp
      (by omega : 1 ≤ k - (s + 1) + 1) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero))
    have hpow := congrArg (· ^ m) hstep
    rw [← RingHom.map_pow, ← RingHom.map_pow, ← pow_mul, ← pow_mul] at hpow
    have he1 : p ^ (k - (s + 1) + 1) * m = p ^ (k - s) * m := by
      rw [show k - (s + 1) + 1 = k - s by omega]
    have he2 : p ^ (k - (s + 1) + 1 - 1) * m = p ^ (k - (s + 1)) * m := by
      rw [show k - (s + 1) + 1 - 1 = k - (s + 1) by omega]
    rw [he1, he2] at hpow
    refine hih.trans (hpow.trans ?_)
    congr 2
    exact expand_congr_arg _ _ (by ring) _

end FreshmanCongruences

/-! ### Part 5: Concrete Low-Coefficient Witness -/

section Witnesses

/-- Non-vacuity witness: the first four coefficients of `PowerSeries.quinticThetaSeries R` are
`1, -5, 7, 0`. -/
theorem quinticThetaSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (quinticThetaSeries R) = 1 ∧ coeff 1 (quinticThetaSeries R) = -5 ∧
      coeff 2 (quinticThetaSeries R) = 7 ∧ coeff 3 (quinticThetaSeries R) = 0 := by
  refine ⟨by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_quinticThetaSeries], ?_, ?_, ?_⟩
  · have h := coeff_quinticThetaSeries_pentagonal R 1
    rw [show pentagonal 1 = 1 by rw [pentagonal_def]; norm_num] at h
    rw [h]; push_cast; ring
  · have h := coeff_quinticThetaSeries_pentagonal_neg R 1
    rw [show pentagonal (-1) = 2 by rw [pentagonal_def]; norm_num] at h
    rw [h]; push_cast; ring
  · refine coeff_quinticThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_
    have h2 := two_mul_natCast_pentagonal k; rw [hk] at h2
    have hk4 : k.natAbs ≤ 3 := (pentagonal_le_self_abs k).trans_eq hk
    rcases Int.natAbs_eq k with hpos | hneg <;>
      · have : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Witnesses

end PowerSeries
