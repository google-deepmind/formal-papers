module

public import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries
public import PaperLib.NumberTheory.ModularForms.EtaPartition
public import PaperLib.NumberTheory.ModularForms.RamanujanTau

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Level-One Modular Forms and Partition Congruences Modulo 11 and 17

This module bridges Euler's pentagonal power series `PowerSeries.pentagonalSeries` and
`Nat.Partition.partitionSeries` with the level-one modular discriminant `ModularForm.discriminant`,
connects the integral Eisenstein series with `PaperLib.PowerSeries.eisensteinSeriesQ` and
Ramanujan's differential identities, develops Sturm-bound Eisenstein congruences modulo $11$ and
$17$, and establishes the level-one congruences for $p(n)$ modulo $11$ and $p_{-3}(n)$ modulo $11$
and $17$.

## Main declarations

- `PowerSeries.X_mul_derivative_pentagonalSeries`: formal logarithmic derivative
  $X E_R'(X) = -\bigl(\sum_{n=1}^{\infty} \sigma_1(n) X^n\bigr) E_R(X)$ over every commutative ring.
- `ModularForm.pentagonalSeries_pow_mul_yauZaslowSeriesComplex`,
  `ModularForm.shiftedDiscriminantPowerSeries_eq_pentagonal_pow`,
  `ModularForm.yauZaslowSeries_eq_partitionSeries_pow`,
  `ModularForm.qExpansion_discriminant_eq_X_mul_pentagonal_pow`,
  `ModularForm.ramanujanTau_succ_eq_coeff_pentagonalSeries_pow`:
  bridge $\widetilde{\Delta}(q) = E_{\mathbb{C}}(q)^{24}$ and
  $\sum_{g=0}^{\infty} N_{\mathrm{YZ}}(g) q^g = P_{\mathbb{Q}}(q)^{24}$.
- `ModularForm.discriminantSeries_complex_eq_X_mul_shifted`,
  `ModularForm.eisensteinTwoSeries_eq_eisensteinSeriesQ`,
  `ModularForm.eisensteinFourSeries_eq_eisensteinSeriesQ`,
  `ModularForm.eisensteinSixSeries_eq_eisensteinSeriesQ`,
  `ModularForm.qExpansion_E2_eq_eisensteinSeriesQ`,
  `ModularForm.qExpansion_E4_eq_eisensteinSeriesQ`,
  `ModularForm.qExpansion_E6_eq_eisensteinSeriesQ`,
  `PowerSeries.X_mul_derivative_eisensteinSeriesQ_one`,
  `PowerSeries.X_mul_derivative_eisensteinSeriesQ_two`,
  `ModularForm.discriminantSeries_eq_X_mul_pentagonalSeries_pow`,
  `ModularForm.eisensteinFourSeries_mul_eisensteinSixSeries`:
  bridges between the integral $q$-expansions of $E_2, E_4, E_6, \Delta$ (re-exported from
  `PaperLib.NumberTheory.ModularForms.RamanujanTau`), `PaperLib.PowerSeries.eisensteinSeriesQ`,
  `ModularForm.shiftedDiscriminantPowerSeries`, and `PowerSeries.pentagonalSeries`, together with
  the weight-$10$ identity $Q_R R_R = 1 - 264\,S_{9, R}$.
- `ModularForm.eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven`,
  `ModularForm.eisensteinTwoSeries_mod_eleven`,
  `ModularForm.discriminantSeries_pow_five_mod_eleven`,
  `ModularForm.discriminantSeries_pow_four_mod_eleven`,
  `ModularForm.eisensteinFourSeries_eisensteinSixSeries_rel_mod_seventeen`,
  `ModularForm.eisensteinTwoSeries_mod_seventeen`,
  `ModularForm.discriminantSeries_sq_mod_seventeen`:
  Sturm-bound Eisenstein congruences and $\theta$-derivative identities for $\Delta^5, \Delta^4$
  modulo $11$ and $\Delta^2$ modulo $17$.
- `Nat.Partition.dissect_eleven_six_partitionSeries_zmod11`,
  `Nat.Partition.card_partition_eleven_mul_add_six_mod_eleven`,
  `PowerSeries.dissect_eleven_seven_weightedPartitionSeries_three`,
  `Combinatorics.weightedPartitionCount_const_three_eleven_mul_add_seven_mod_eleven`,
  `PowerSeries.dissect_seventeen_fifteen_weightedPartitionSeries_three`,
  `Combinatorics.weightedPartitionCount_const_three_seventeen_mul_add_fifteen_mod_seventeen`:
  Ramanujan's congruence $p(11 N + 6) \equiv 0 \pmod{11}$ and the congruences
  $p_{-3}(11 N + 7) \equiv 0 \pmod{11}$ and $p_{-3}(17 N + 15) \equiv 0 \pmod{17}$.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ArithmeticFunction.sigma Finset MatrixGroups ModularForm PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Logarithmic Derivative of `pentagonalSeries` -/

namespace PowerSeries

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_divisorSumSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ) :
    map φ (TauCeti.divisorSumSeries (R := R) k) = TauCeti.divisorSumSeries (R := S) k := by
  ext n; simp

private lemma X_pow_dvd_prod_one_sub_X_pow_sub_one (n : ℕ) (t : Finset ℕ)
    (ht : ∀ i ∈ t, n + 1 ≤ i) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ (∏ i ∈ t, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ih' := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have ha_le : n + 1 ≤ a := ht a (Finset.mem_insert_self a t)
    rw [show (1 - (X : ℤ⟦X⟧) ^ (a + 1)) * (∏ i ∈ t, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) - 1 =
      -((X : ℤ⟦X⟧) ^ (a + 1) * ∏ i ∈ t, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) +
        ((∏ i ∈ t, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) - 1) by ring]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _)) ih'

private lemma coeff_prod_range_one_sub_X_pow_eq (n k : ℕ) (hk : k ≤ n) :
    coeff k (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) =
      coeff k (pentagonalSeries ℤ) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq (R := ℤ) k)
  let s : Finset ℕ := Finset.range (n + 1) ∪ s₀
  have hs_eq : s = Finset.range (n + 1) ∪ (s \ Finset.range (n + 1)) := by ext i; simp [s]
  have hprod : ∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ (i + 1)) =
      (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ s \ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) := by
    conv_lhs => rw [hs_eq]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hdvd : (X : ℤ⟦X⟧) ^ (n + 1) ∣
      (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) -
        (∏ i ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) := by
    rw [hprod, ← mul_sub_one]
    refine dvd_mul_of_dvd_right (X_pow_dvd_prod_one_sub_X_pow_sub_one n _ fun i hi ↦ ?_) _
    rw [Finset.mem_sdiff, Finset.mem_range] at hi; omega
  have hcoeff0 := X_pow_dvd_iff.mp hdvd k (by omega)
  rw [map_sub, sub_eq_zero] at hcoeff0
  rw [← hcoeff0, hs₀ s Finset.subset_union_right]

private lemma X_mul_derivative_prod_one_sub (s : Finset ℕ) :
    X * derivative (∏ m ∈ s, (1 - (X : ℤ⟦X⟧) ^ (m + 1))) =
      (∏ m ∈ s, (1 - (X : ℤ⟦X⟧) ^ (m + 1))) *
        -(∑ m ∈ s, ((m + 1 : ℤ) : ℤ⟦X⟧) *
          (X ^ (m + 1) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set u : ℤ⟦X⟧ := 1 - X ^ (a + 1)
    set v : ℤ⟦X⟧ := invOfUnit u 1
    set P : ℤ⟦X⟧ := ∏ m ∈ s, (1 - (X : ℤ⟦X⟧) ^ (m + 1))
    set L : ℤ⟦X⟧ :=
      ∑ m ∈ s, ((m + 1 : ℤ) : ℤ⟦X⟧) * (X ^ (m + 1) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1)
    have hu0 : constantCoeff u = ((1 : ℤˣ) : ℤ) := by simp [u]
    have huv : u * v = 1 := mul_invOfUnit u 1 hu0
    have hdu : X * derivative u = -(((a + 1 : ℤ) : ℤ⟦X⟧) * X ^ (a + 1)) := by
      have h1 : derivative u = -(↑(a + 1) * (X : ℤ⟦X⟧) ^ a) := by simp [u]
      rw [h1, mul_neg, ← mul_assoc, mul_comm X, mul_assoc, ← pow_succ']; push_cast; rfl
    have hleib : derivative (u * P) = derivative u * P + u * derivative P := by
      rw [(derivative : Derivation ℤ ℤ⟦X⟧ ℤ⟦X⟧).leibniz u P, smul_eq_mul, smul_eq_mul,
        mul_comm P, add_comm]
    rw [hleib, mul_add, ← mul_assoc X (derivative u) P, hdu,
      show X * (u * derivative P) = u * (X * derivative P) by ring, ih]
    calc -(((a + 1 : ℤ) : ℤ⟦X⟧) * X ^ (a + 1)) * P + u * (P * -L)
        = -(((a + 1 : ℤ) : ℤ⟦X⟧) * X ^ (a + 1)) * (u * v) * P + u * (P * -L) := by rw [huv, mul_one]
      _ = (u * P) * -(((a + 1 : ℤ) : ℤ⟦X⟧) * (X ^ (a + 1) * v) + L) := by ring

private lemma X_pow_mul_invOfUnit_one_sub_X_pow (m : ℕ) :
    (X : ℤ⟦X⟧) ^ (m + 1) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1 =
      mk fun k ↦ if k ≠ 0 ∧ m + 1 ∣ k then (1 : ℤ) else 0 := by
  let G : ℤ⟦X⟧ := mk fun k ↦ if k ≠ 0 ∧ m + 1 ∣ k then (1 : ℤ) else 0
  have hu0 : constantCoeff (1 - (X : ℤ⟦X⟧) ^ (m + 1)) = ((1 : ℤˣ) : ℤ) := by simp
  have hmul : (1 - (X : ℤ⟦X⟧) ^ (m + 1)) * G = X ^ (m + 1) := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
    rcases lt_trichotomy k (m + 1) with hlt | rfl | hgt
    · rw [ite_eq_right (by omega), sub_zero, ite_eq_right (by omega)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [G]
      · simp [G, hk0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hlt]
    · simp [G]
    · rw [ite_eq_left hgt.le, ite_eq_right hgt.ne']
      simp only [G, coeff_mk, ne_eq, show k ≠ 0 by omega, not_false_eq_true, true_and,
        show k - (m + 1) ≠ 0 by omega]
      have hdvd : m + 1 ∣ k - (m + 1) ↔ m + 1 ∣ k :=
        ⟨fun h ↦ by simpa [Nat.sub_add_cancel hgt.le] using dvd_add h dvd_rfl,
          fun h ↦ Nat.dvd_sub h dvd_rfl⟩
      simp [hdvd]
  calc (X : ℤ⟦X⟧) ^ (m + 1) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1
      = ((1 - (X : ℤ⟦X⟧) ^ (m + 1)) * G) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1 := by rw [hmul]
    _ = G * ((1 - (X : ℤ⟦X⟧) ^ (m + 1)) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1) := by ring
    _ = G := by rw [mul_invOfUnit _ 1 hu0, mul_one]

private lemma X_mul_derivative_pentagonalSeries_int :
    (X : ℤ⟦X⟧) * derivative (pentagonalSeries ℤ) =
      -(TauCeti.divisorSumSeries (R := ℤ) 1) * pentagonalSeries ℤ := by
  ext n
  let P_n : ℤ⟦X⟧ := ∏ m ∈ Finset.range (n + 1), (1 - (X : ℤ⟦X⟧) ^ (m + 1))
  let L_n : ℤ⟦X⟧ := ∑ m ∈ Finset.range (n + 1),
    C ((m : ℤ) + 1) * (X ^ (m + 1) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (m + 1)) 1)
  have hP_eq : ∀ k ≤ n, coeff k P_n = coeff k (pentagonalSeries ℤ) :=
    fun k hk ↦ coeff_prod_range_one_sub_X_pow_eq n k hk
  have hL_eq : ∀ k ≤ n, coeff k L_n = coeff k (TauCeti.divisorSumSeries (R := ℤ) 1) := by
    intro k hk
    simp only [L_n, map_sum, coeff_C_mul]
    simp_rw [X_pow_mul_invOfUnit_one_sub_X_pow, coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply]
      simp only [pow_one, Nat.cast_sum]
      have hbij : ∑ m ∈ Finset.range (n + 1),
          (((m : ℤ) + 1) * if k ≠ 0 ∧ m + 1 ∣ k then 1 else 0) =
          ∑ d ∈ Finset.Icc 1 (n + 1), if d ∣ k then (d : ℤ) else 0 :=
        Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hm; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega),
            by rw [Finset.mem_Icc] at hd; omega⟩)
          (fun m _ ↦ by simp [hk0])
      rw [hbij, ← Finset.sum_filter]
      refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, hk0, ne_eq,
        not_false_eq_true, and_true]
      exact ⟨fun hd ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd).trans (by omega)⟩, hd⟩, fun h ↦ h.2⟩
  have hLHS : coeff n ((X : ℤ⟦X⟧) * derivative (pentagonalSeries ℤ)) =
      coeff n (X * derivative P_n) := by
    rcases n with _ | m
    · simp [coeff_zero_X_mul]
    · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
        hP_eq (m + 1) le_rfl]
  have hRHS : coeff n (-(TauCeti.divisorSumSeries (R := ℤ) 1) * pentagonalSeries ℤ) =
      coeff n (P_n * -L_n) := by
    rw [mul_comm P_n (-L_n), coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [map_neg, map_neg, hL_eq ab.1 (by omega), hP_eq ab.2 (by omega)]
  rw [hLHS, hRHS]
  simpa [P_n, L_n] using
    PowerSeries.ext_iff.mp (X_mul_derivative_prod_one_sub (Finset.range (n + 1))) n

/-- **Logarithmic-derivative differential equation for Euler's pentagonal series**: over every
commutative ring `R`,
$X E_R'(X) = -\bigl(\sum_{n=1}^{\infty} \sigma_1(n) X^n\bigr) E_R(X)$. -/
theorem X_mul_derivative_pentagonalSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * derivative (pentagonalSeries R) =
      -(TauCeti.divisorSumSeries (R := R) 1) * pentagonalSeries R := by
  have h := congrArg (map (Int.castRingHom R)) X_mul_derivative_pentagonalSeries_int
  rwa [map_mul, map_mul, map_neg, map_X, ← derivative_map, map_pentagonalSeries,
    map_divisorSumSeries] at h

end PowerSeries

/-! ### Part 2: Discriminant–Pentagonal Bridge and Integral Ramanujan Identities -/

namespace ModularForm

open UpperHalfPlane

/-- In $\mathbb{C}\llbracket q \rrbracket$, the $24$-th power of Euler's pentagonal series is the
multiplicative inverse of the K3 Yau–Zaslow generating series. -/
theorem pentagonalSeries_pow_mul_yauZaslowSeriesComplex :
    PowerSeries.pentagonalSeries ℂ ^ 24 * yauZaslowSeriesComplex = 1 := by
  have hP24 : PowerSeries.X * PowerSeries.derivative (PowerSeries.pentagonalSeries ℂ ^ 24) =
      (-24 * TauCeti.divisorSumSeries (R := ℂ) 1) * PowerSeries.pentagonalSeries ℂ ^ 24 := by
    rw [PowerSeries.derivative_pow, show (24 - 1 : ℕ) = 23 by rfl]
    calc PowerSeries.X * (↑(24 : ℕ) * PowerSeries.pentagonalSeries ℂ ^ 23 *
            PowerSeries.derivative (PowerSeries.pentagonalSeries ℂ))
        = (24 : PowerSeries ℂ) * PowerSeries.pentagonalSeries ℂ ^ 23 *
            (PowerSeries.X * PowerSeries.derivative (PowerSeries.pentagonalSeries ℂ)) := by ring
      _ = (24 : PowerSeries ℂ) * PowerSeries.pentagonalSeries ℂ ^ 23 *
            (-(TauCeti.divisorSumSeries (R := ℂ) 1) * PowerSeries.pentagonalSeries ℂ) := by
          rw [PowerSeries.X_mul_derivative_pentagonalSeries ℂ]
      _ = (-24 * TauCeti.divisorSumSeries (R := ℂ) 1) * PowerSeries.pentagonalSeries ℂ ^ 24 := by
          ring
  have hderiv : PowerSeries.derivative
      (PowerSeries.pentagonalSeries ℂ ^ 24 * yauZaslowSeriesComplex) = 0 := by
    have hX : PowerSeries.X * PowerSeries.derivative
        (PowerSeries.pentagonalSeries ℂ ^ 24 * yauZaslowSeriesComplex) = 0 := by
      have hleib := (PowerSeries.derivative : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧).leibniz
        (PowerSeries.pentagonalSeries ℂ ^ 24) yauZaslowSeriesComplex
      simp only [smul_eq_mul] at hleib
      rw [hleib, mul_add]
      calc PowerSeries.X * (PowerSeries.pentagonalSeries ℂ ^ 24 *
              PowerSeries.derivative yauZaslowSeriesComplex) +
            PowerSeries.X * (yauZaslowSeriesComplex *
              PowerSeries.derivative (PowerSeries.pentagonalSeries ℂ ^ 24))
          = PowerSeries.pentagonalSeries ℂ ^ 24 *
              (PowerSeries.X * PowerSeries.derivative yauZaslowSeriesComplex) +
            yauZaslowSeriesComplex *
              (PowerSeries.X * PowerSeries.derivative (PowerSeries.pentagonalSeries ℂ ^ 24)) := by
            ring
        _ = 0 := by rw [X_mul_derivative_yauZaslowSeriesComplex, hP24]; ring
    ext n
    simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hd := congrArg (PowerSeries.coeff m) hderiv
    rw [PowerSeries.coeff_derivative, map_zero] at hd
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hc := (mul_eq_zero.mp (by rwa [mul_comm])).resolve_left hm
    rw [hc, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

/-- Identification of the shifted modular discriminant series with the $24$-th power of Euler's
pentagonal series: $\widetilde{\Delta}(q) = \Delta(q)/q = E_{\mathbb{C}}(q)^{24}$. -/
theorem shiftedDiscriminantPowerSeries_eq_pentagonal_pow :
    shiftedDiscriminantPowerSeries = PowerSeries.pentagonalSeries ℂ ^ 24 := by
  calc shiftedDiscriminantPowerSeries
      = shiftedDiscriminantPowerSeries *
          (yauZaslowSeriesComplex * PowerSeries.pentagonalSeries ℂ ^ 24) := by
        rw [mul_comm yauZaslowSeriesComplex, pentagonalSeries_pow_mul_yauZaslowSeriesComplex,
          mul_one]
    _ = (shiftedDiscriminantPowerSeries * yauZaslowSeriesComplex) *
          PowerSeries.pentagonalSeries ℂ ^ 24 := by ring
    _ = PowerSeries.pentagonalSeries ℂ ^ 24 := by
        rw [shiftedDiscriminantPowerSeries_mul_yauZaslowSeriesComplex, one_mul]

/-- The K3 Yau–Zaslow generating power series equals `Nat.Partition.partitionSeries ℚ ^ 24`. -/
theorem yauZaslowSeries_eq_partitionSeries_pow :
    yauZaslowSeries = Nat.Partition.partitionSeries ℚ ^ 24 := by
  have hinv_Q : PowerSeries.pentagonalSeries ℚ ^ 24 * yauZaslowSeries = 1 := by
    have hmap : PowerSeries.map (algebraMap ℚ ℂ)
        (PowerSeries.pentagonalSeries ℚ ^ 24 * yauZaslowSeries) =
        PowerSeries.map (algebraMap ℚ ℂ) 1 := by
      rw [map_mul, map_pow, PowerSeries.map_pentagonalSeries, map_yauZaslowSeries_eq_complex,
        map_one, pentagonalSeries_pow_mul_yauZaslowSeriesComplex]
    ext n
    have hn := PowerSeries.ext_iff.mp hmap n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
    exact (algebraMap ℚ ℂ).injective hn
  calc yauZaslowSeries
      = (Nat.Partition.partitionSeries ℚ * PowerSeries.pentagonalSeries ℚ) ^ 24 *
          yauZaslowSeries := by
        rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow, one_mul]
    _ = Nat.Partition.partitionSeries ℚ ^ 24 *
          (PowerSeries.pentagonalSeries ℚ ^ 24 * yauZaslowSeries) := by ring
    _ = Nat.Partition.partitionSeries ℚ ^ 24 := by rw [hinv_Q, mul_one]

/-- The width-$1$ $q$-expansion of `ModularForm.discriminant` equals
$q \prod_{m=1}^{\infty} (1 - q^m)^{24} = X E_{\mathbb{C}}(X)^{24}$. -/
theorem qExpansion_discriminant_eq_X_mul_pentagonal_pow :
    qExpansion 1 discriminant = PowerSeries.X * PowerSeries.pentagonalSeries ℂ ^ 24 := by
  rw [qExpansion_discriminant_eq_X_mul_shifted,
    shiftedDiscriminantPowerSeries_eq_pentagonal_pow]

/-- Exact integer equality $\tau(n + 1) = [X^n]\bigl(E_{\mathbb{Z}}(X)^{24}\bigr)$ for every
$n \in \mathbb{N}$. -/
theorem ramanujanTau_succ_eq_coeff_pentagonalSeries_pow (n : ℕ) :
    ramanujanTau (n + 1) = (PowerSeries.pentagonalSeries ℤ ^ 24).coeff n := by
  apply Int.cast_injective (α := ℂ)
  rw [← coeff_shiftedDiscriminantPowerSeries n,
    shiftedDiscriminantPowerSeries_eq_pentagonal_pow,
    ← PowerSeries.map_pentagonalSeries (Int.castRingHom ℂ), ← map_pow, PowerSeries.coeff_map,
    eq_intCast]

/-- Over $\mathbb{C}$, `discriminantSeries ℂ` equals
`PowerSeries.X * shiftedDiscriminantPowerSeries`. -/
theorem discriminantSeries_complex_eq_X_mul_shifted :
    discriminantSeries ℂ = PowerSeries.X * shiftedDiscriminantPowerSeries := by
  rw [discriminantSeries_complex_eq, qExpansion_discriminant_eq_X_mul_shifted]

private lemma bernoulli_even_of_sum (m : ℕ) (hm : 1 ≤ m) (g : ℕ → ℚ) (val : ℚ)
    (hg : ∀ k < 2 * m, bernoulli k = g k)
    (hsum : (∑ k ∈ Finset.range (2 * m),
      (((2 * m + 1).descFactorial k : ℚ) / (k.factorial : ℚ)) * g k) +
      ((2 * m + 1 : ℕ) : ℚ) * val = 0) :
    bernoulli (2 * m) = val := by
  have hb := sum_bernoulli (2 * m + 1)
  rw [ite_eq_right (by omega), Finset.sum_range_succ, Nat.choose_succ_self_right] at hb
  have hcongr : ∑ k ∈ Finset.range (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k =
      ∑ k ∈ Finset.range (2 * m),
        (((2 * m + 1).descFactorial k : ℚ) / (k.factorial : ℚ)) * g k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hg k (Finset.mem_range.mp hk), Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial (2 * m + 1) k)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hcongr] at hb
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((2 * m + 1 : ℕ) : ℚ) ≠ 0) (by linarith)

private def bernoulliSmall : ℕ → ℚ
  | 0 => 1 | 1 => -1 / 2 | 2 => 1 / 6 | 4 => -1 / 30 | 6 => 1 / 42 | 8 => -1 / 30
  | 10 => 5 / 66 | 12 => -691 / 2730 | 14 => 7 / 6 | 16 => -3617 / 510 | 18 => 43867 / 798
  | _ => 0

private lemma bernoulli_eq_bernoulliSmall : ∀ k ≤ 18, bernoulli k = bernoulliSmall k := by
  intro k hk
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul] at hk ih ⊢
    rcases show m = 0 ∨ m = 1 ∨ m ∈ Finset.Icc 2 9 by rw [Finset.mem_Icc]; omega with
      rfl | rfl | hm
    · simp [bernoulliSmall]
    · simp [bernoulliSmall]
    · refine bernoulli_even_of_sum m (by have := (Finset.mem_Icc.mp hm).1; omega) bernoulliSmall
        (bernoulliSmall (2 * m)) (fun j hj ↦ ih j hj (by omega)) ?_
      fin_cases hm <;>
        norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.factorial_succ,
          bernoulliSmall]
  · rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by
      omega with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [bernoulliSmall]
    all_goals rw [bernoulli_eq_zero_of_odd ⟨_, rfl⟩ (by decide)]; rfl

private lemma bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 :=
  bernoulli_eq_bernoulliSmall 12 (by decide)

private lemma bernoulli_sixteen_eq : bernoulli 16 = -3617 / 510 :=
  bernoulli_eq_bernoulliSmall 16 (by decide)

private lemma bernoulli_eighteen_eq : bernoulli 18 = 43867 / 798 :=
  bernoulli_eq_bernoulliSmall 18 (by decide)

/-- Over any $\mathbb{Q}$-algebra `R`, `eisensteinTwoSeries R` coincides with
`PaperLib.PowerSeries.eisensteinSeriesQ R 1`. -/
theorem eisensteinTwoSeries_eq_eisensteinSeriesQ (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinTwoSeries R = PaperLib.PowerSeries.eisensteinSeriesQ R 1 := by
  rw [eisensteinTwoSeries_def, PaperLib.PowerSeries.eisensteinSeriesQ_of_pos R one_pos,
    show (2 * 1 : ℕ) = 2 by rfl, show 2 * 1 - 1 = 1 by rfl, bernoulli_two]
  have hq : (4 * ((1 : ℕ) : ℚ) / 6⁻¹) = (24 : ℚ) := by norm_num
  rw [hq, map_ofNat (algebraMap ℚ R) 24, map_ofNat PowerSeries.C 24]

/-- Over any $\mathbb{Q}$-algebra `R`, `eisensteinFourSeries R` coincides with
`PaperLib.PowerSeries.eisensteinSeriesQ R 2`. -/
theorem eisensteinFourSeries_eq_eisensteinSeriesQ (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinFourSeries R = PaperLib.PowerSeries.eisensteinSeriesQ R 2 := by
  rw [eisensteinFourSeries_def, PaperLib.PowerSeries.eisensteinSeriesQ_of_pos R two_pos,
    show (2 * 2 : ℕ) = 4 by rfl, show 2 * 2 - 1 = 3 by rfl,
    bernoulli_eq_bernoulliSmall 4 (by decide)]
  have hq : (4 * ((2 : ℕ) : ℚ) / bernoulliSmall 4) = -(240 : ℚ) := by norm_num [bernoulliSmall]
  rw [hq, map_neg, map_ofNat (algebraMap ℚ R) 240, map_neg, map_ofNat PowerSeries.C 240,
    neg_mul, sub_neg_eq_add]

/-- Over any $\mathbb{Q}$-algebra `R`, `eisensteinSixSeries R` coincides with
`PaperLib.PowerSeries.eisensteinSeriesQ R 3`. -/
theorem eisensteinSixSeries_eq_eisensteinSeriesQ (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinSixSeries R = PaperLib.PowerSeries.eisensteinSeriesQ R 3 := by
  rw [eisensteinSixSeries_def, PaperLib.PowerSeries.eisensteinSeriesQ_of_pos R (by decide),
    show (2 * 3 : ℕ) = 6 by rfl, show 2 * 3 - 1 = 5 by rfl,
    bernoulli_eq_bernoulliSmall 6 (by decide)]
  have hq : (4 * ((3 : ℕ) : ℚ) / bernoulliSmall 6) = (504 : ℚ) := by norm_num [bernoulliSmall]
  rw [hq, map_ofNat (algebraMap ℚ R) 504, map_ofNat PowerSeries.C 504]

/-- The width-$1$ $q$-expansion of `EisensteinSeries.E2` equals
`PaperLib.PowerSeries.eisensteinSeriesQ ℂ 1`. -/
theorem qExpansion_E2_eq_eisensteinSeriesQ :
    qExpansion 1 EisensteinSeries.E2 = PaperLib.PowerSeries.eisensteinSeriesQ ℂ 1 := by
  rw [← eisensteinTwoSeries_complex_eq, eisensteinTwoSeries_eq_eisensteinSeriesQ]

/-- The width-$1$ $q$-expansion of `ModularForm.E₄` equals
`PaperLib.PowerSeries.eisensteinSeriesQ ℂ 2`. -/
theorem qExpansion_E4_eq_eisensteinSeriesQ :
    qExpansion 1 E₄ = PaperLib.PowerSeries.eisensteinSeriesQ ℂ 2 := by
  rw [← eisensteinFourSeries_complex_eq, eisensteinFourSeries_eq_eisensteinSeriesQ]

/-- The width-$1$ $q$-expansion of `ModularForm.E₆` equals
`PaperLib.PowerSeries.eisensteinSeriesQ ℂ 3`. -/
theorem qExpansion_E6_eq_eisensteinSeriesQ :
    qExpansion 1 E₆ = PaperLib.PowerSeries.eisensteinSeriesQ ℂ 3 := by
  rw [← eisensteinSixSeries_complex_eq, eisensteinSixSeries_eq_eisensteinSeriesQ]

private lemma intCast_eq_of_complex_qExpansion {f g : PowerSeries ℤ}
    (hC : PowerSeries.map (Int.castRingHom ℂ) f = PowerSeries.map (Int.castRingHom ℂ) g) :
    f = g := by
  ext n
  exact Int.cast_injective (α := ℂ)
    (by simpa [PowerSeries.coeff_map] using PowerSeries.ext_iff.mp hC n)

/-- Over every commutative ring `R`, $\Delta_R(X) = X E_R(X)^{24}$. -/
theorem discriminantSeries_eq_X_mul_pentagonalSeries_pow (R : Type*) [CommRing R] :
    discriminantSeries R = PowerSeries.X * PowerSeries.pentagonalSeries R ^ 24 := by
  have hint : discriminantSeries ℤ = PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24 := by
    ext n; rcases n with _ | m
    · simp
    · rw [coeff_discriminantSeries, PowerSeries.coeff_succ_X_mul,
        ramanujanTau_succ_eq_coeff_pentagonalSeries_pow, Int.cast_id]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  rwa [map_discriminantSeries, map_mul, PowerSeries.map_X, map_pow,
    PowerSeries.map_pentagonalSeries] at hmap

private lemma analyticAt_cuspFunction_E4 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private lemma analyticAt_cuspFunction_E6 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

/-- Over every commutative ring `R`, $Q_R(X) R_R(X) = 1 - 264 \sum_{n=1}^{\infty} \sigma_9(n) X^n$.
In particular, $Q_{\mathbb{Z}/11\mathbb{Z}}(X) R_{\mathbb{Z}/11\mathbb{Z}}(X) = 1$. -/
theorem eisensteinFourSeries_mul_eisensteinSixSeries (R : Type*) [CommRing R] :
    eisensteinFourSeries R * eisensteinSixSeries R =
      1 - 264 * TauCeti.divisorSumSeries (R := R) 9 := by
  have hint : eisensteinFourSeries ℤ * eisensteinSixSeries ℤ =
      1 - 264 * TauCeti.divisorSumSeries (R := ℤ) 9 := by
    have hprod : eisensteinFourSeries ℂ * eisensteinSixSeries ℂ =
        qExpansion 1 (fun τ ↦ E₄ τ * E₆ τ) := by
      rw [eisensteinFourSeries_complex_eq, eisensteinSixSeries_complex_eq,
        ← UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E4 analyticAt_cuspFunction_E6]
      rfl
    ext n; apply Int.cast_injective (α := ℂ)
    have hc := PowerSeries.ext_iff.mp hprod n
    rw [← coe_e4MulE6IntCoeff n, ← map_eisensteinFourSeries (Int.castRingHom ℂ),
      ← map_eisensteinSixSeries (Int.castRingHom ℂ), ← map_mul, PowerSeries.coeff_map,
      eq_intCast] at hc
    rw [hc]
    rcases eq_or_ne n 0 with rfl | hn <;>
      simp [e4MulE6IntCoeff_def, *, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul]
  simpa [map_mul, map_sub, map_one, map_ofNat, PowerSeries.map_divisorSumSeries] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hint

end ModularForm

namespace PowerSeries

/-- Ramanujan's formal differential identity for `PaperLib.PowerSeries.eisensteinSeriesQ R 1` over
any $\mathbb{Q}$-algebra `R`:
$X E_2'(X) = \frac{1}{12} \bigl(E_2(X)^2 - E_4(X)\bigr)$. -/
theorem X_mul_derivative_eisensteinSeriesQ_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    (X : R⟦X⟧) * derivative (PaperLib.PowerSeries.eisensteinSeriesQ R 1) =
      C (algebraMap ℚ R (12⁻¹ : ℚ)) *
        (PaperLib.PowerSeries.eisensteinSeriesQ R 1 ^ 2 -
          PaperLib.PowerSeries.eisensteinSeriesQ R 2) := by
  have h := congrArg (C (algebraMap ℚ R (12⁻¹ : ℚ)) * ·)
    (ModularForm.twelve_mul_X_mul_derivative_eisensteinTwoSeries R)
  have h12 : C (algebraMap ℚ R (12⁻¹ : ℚ)) * (12 : R⟦X⟧) = 1 := by
    rw [← map_ofNat C 12, ← map_ofNat (algebraMap ℚ R) 12, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one, map_one]
  rw [← mul_assoc, h12, one_mul, ModularForm.eisensteinTwoSeries_eq_eisensteinSeriesQ,
    ModularForm.eisensteinFourSeries_eq_eisensteinSeriesQ] at h
  exact h

/-- Ramanujan's formal differential identity for `PaperLib.PowerSeries.eisensteinSeriesQ R 2` over
any $\mathbb{Q}$-algebra `R`:
$X E_4'(X) = \frac{1}{3} \bigl(E_2(X) E_4(X) - E_6(X)\bigr)$. -/
theorem X_mul_derivative_eisensteinSeriesQ_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    (X : R⟦X⟧) * derivative (PaperLib.PowerSeries.eisensteinSeriesQ R 2) =
      C (algebraMap ℚ R (3⁻¹ : ℚ)) *
        (PaperLib.PowerSeries.eisensteinSeriesQ R 1 *
          PaperLib.PowerSeries.eisensteinSeriesQ R 2 -
          PaperLib.PowerSeries.eisensteinSeriesQ R 3) := by
  have h := congrArg (C (algebraMap ℚ R (3⁻¹ : ℚ)) * ·)
    (ModularForm.three_mul_X_mul_derivative_eisensteinFourSeries R)
  have h3 : C (algebraMap ℚ R (3⁻¹ : ℚ)) * (3 : R⟦X⟧) = 1 := by
    rw [← map_ofNat C 3, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one, map_one]
  rw [← mul_assoc, h3, one_mul, ModularForm.eisensteinTwoSeries_eq_eisensteinSeriesQ,
    ModularForm.eisensteinFourSeries_eq_eisensteinSeriesQ,
    ModularForm.eisensteinSixSeries_eq_eisensteinSeriesQ] at h
  exact h

end PowerSeries

/-! ### Part 2b: Sturm-Bound Eisenstein Identities and Theta-Derivative Congruences -/

namespace ModularForm

open UpperHalfPlane

private lemma eq_of_qExpansion_coeff_zero_one {k : ℤ} (hk : k.toNat / 12 ≤ 1)
    (f g : ModularForm 𝒮ℒ k)
    (h0 : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0)
    (h1 : (qExpansion 1 f).coeff 1 = (qExpansion 1 g).coeff 1) : f = g := by
  rw [← sub_eq_zero]
  refine sturm_bound_levelOne (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : k.toNat / 12 < 2)) ?_)
  rw [PowerSeries.nat_le_order_iff]
  intro i hi
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
    sub_eq_zero]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> assumption

private lemma coeff_zero_E₄ : (qExpansion 1 E₄).coeff 0 = 1 := by
  rw [← eisensteinFourSeries_complex_eq, coeff_eisensteinFourSeries, ite_eq_left rfl]

private lemma coeff_one_E₄ : (qExpansion 1 E₄).coeff 1 = 240 := by
  rw [← eisensteinFourSeries_complex_eq, coeff_eisensteinFourSeries, ite_eq_right one_ne_zero]; simp

private lemma coeff_zero_E₆ : (qExpansion 1 E₆).coeff 0 = 1 := by
  rw [← eisensteinSixSeries_complex_eq, coeff_eisensteinSixSeries, ite_eq_left rfl]

private lemma coeff_one_E₆ : (qExpansion 1 E₆).coeff 1 = -504 := by
  rw [← eisensteinSixSeries_complex_eq, coeff_eisensteinSixSeries, ite_eq_right one_ne_zero]; simp

private lemma qExpansion_sturm_eisenstein {k : ℕ} (hk3 : 3 ≤ k) (hk2 : Even k)
    (hk12 : ((k : ℤ).toNat) / 12 ≤ 1) (c₁ c₂ c₃ : ℕ) (d : ℤ)
    (f₁ f₂ : ModularForm 𝒮ℒ k) {F₁ F₂ : PowerSeries ℤ}
    (hf₁0 : (qExpansion 1 f₁).coeff 0 = 1) (hf₂0 : (qExpansion 1 f₂).coeff 0 = 1)
    (hF₁ : PowerSeries.map (Int.castRingHom ℂ) F₁ = qExpansion 1 f₁)
    (hF₂ : PowerSeries.map (Int.castRingHom ℂ) F₂ = qExpansion 1 f₂)
    (hc0 : c₁ + c₂ = c₃)
    (hc1 : (c₁ : ℂ) * (qExpansion 1 f₁).coeff 1 + (c₂ : ℂ) * (qExpansion 1 f₂).coeff 1 =
      -(c₃ : ℂ) * (2 * (k : ℂ) / bernoulli k))
    (hd : (d : ℂ) = -(c₃ : ℂ) * (2 * (k : ℂ) / bernoulli k)) :
    (c₁ : PowerSeries ℤ) * F₁ + (c₂ : PowerSeries ℤ) * F₂ =
      (c₃ : PowerSeries ℤ) + (d : PowerSeries ℤ) * TauCeti.divisorSumSeries (R := ℤ) (k - 1) := by
  let L : ModularForm 𝒮ℒ k := (c₁ : ℂ) • f₁ + (c₂ : ℂ) • f₂
  let R : ModularForm 𝒮ℒ k := (c₃ : ℂ) • E hk3
  have hLq : qExpansion 1 L = (c₁ : ℂ) • qExpansion 1 f₁ + (c₂ : ℂ) • qExpansion 1 f₂ := by
    dsimp only [L]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have hRq : qExpansion 1 R = (c₃ : ℂ) • qExpansion 1 (E hk3) := by
    dsimp only [R]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have hLR : L = R := eq_of_qExpansion_coeff_zero_one hk12 L R
    (by
      rw [hLq, hRq, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        PowerSeries.coeff_smul, hf₁0, hf₂0, EisensteinSeries.E_qExpansion_coeff_zero hk3 hk2]
      simp only [smul_eq_mul, mul_one]; exact_mod_cast hc0)
    (by
      rw [hLq, hRq, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        PowerSeries.coeff_smul, EisensteinSeries.E_qExpansion_coeff hk3 hk2 1,
        ite_eq_right one_ne_zero]
      simpa [smul_eq_mul, mul_assoc] using hc1)
  have hq : (c₁ : ℂ) • qExpansion 1 f₁ + (c₂ : ℂ) • qExpansion 1 f₂ =
      (c₃ : ℂ) • qExpansion 1 (E hk3) := by rw [← hLq, ← hRq, hLR]
  refine intCast_eq_of_complex_qExpansion ?_
  simp only [map_add, map_mul, map_natCast, map_intCast, hF₁, hF₂,
    PowerSeries.map_divisorSumSeries]
  have hsmul : (c₁ : ℂ⟦X⟧) * qExpansion 1 f₁ + (c₂ : ℂ⟦X⟧) * qExpansion 1 f₂ =
      (c₁ : ℂ) • qExpansion 1 f₁ + (c₂ : ℂ) • qExpansion 1 f₂ := by
    simp [PowerSeries.smul_eq_C_mul]
  rw [hsmul, hq]
  ext m
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_add, ← map_natCast (PowerSeries.C (R := ℂ)) c₃,
    ← map_intCast (PowerSeries.C (R := ℂ)) d, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries, EisensteinSeries.E_qExpansion_coeff hk3 hk2 m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [ite_eq_right hm, hd]; ring

private lemma weight12_sturm_identity :
    441 * eisensteinFourSeries ℤ ^ 3 + 250 * eisensteinSixSeries ℤ ^ 2 =
      691 + 65520 * TauCeti.divisorSumSeries (R := ℤ) 11 := by
  have hf1 : qExpansion 1 (ModularForm.mcast (by decide : (3 * 4 : ℤ) = 12) (E₄.pow 3)) =
      qExpansion 1 E₄ ^ 3 := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hf2 : qExpansion 1 (ModularForm.mcast (by decide : (2 * 6 : ℤ) = 12) (E₆.pow 2)) =
      qExpansion 1 E₆ ^ 2 := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simpa using qExpansion_sturm_eisenstein (k := 12) (by decide) ⟨6, rfl⟩ (by decide) 441 250 691
    65520 (ModularForm.mcast (by decide) (E₄.pow 3)) (ModularForm.mcast (by decide) (E₆.pow 2))
    (F₁ := eisensteinFourSeries ℤ ^ 3) (F₂ := eisensteinSixSeries ℤ ^ 2)
    (by rw [hf1, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₄, one_pow])
    (by rw [hf2, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₆, one_pow])
    (by rw [hf1]; simp [eisensteinFourSeries_complex_eq])
    (by rw [hf2]; simp [eisensteinSixSeries_complex_eq])
    rfl
    (by rw [hf1, hf2]; simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
          coeff_zero_E₄, coeff_one_E₄, coeff_zero_E₆, coeff_one_E₆, bernoulli_twelve_eq]; norm_num)
    (by norm_num [bernoulli_twelve_eq])

private lemma weight16_sturm_identity :
    1617 * eisensteinFourSeries ℤ ^ 4 +
        2000 * (eisensteinFourSeries ℤ * eisensteinSixSeries ℤ ^ 2) =
      3617 + 16320 * TauCeti.divisorSumSeries (R := ℤ) 15 := by
  have hf1 : qExpansion 1 (ModularForm.mcast (by decide : (4 * 4 : ℤ) = 16) (E₄.pow 4)) =
      qExpansion 1 E₄ ^ 4 := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hf2 : qExpansion 1
      (ModularForm.mcast (by decide : (4 : ℤ) + 2 * 6 = 16) (E₄.mul (E₆.pow 2))) =
      qExpansion 1 E₄ * qExpansion 1 E₆ ^ 2 := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simpa using qExpansion_sturm_eisenstein (k := 16) (by decide) ⟨8, rfl⟩ (by decide) 1617 2000 3617
    16320 (ModularForm.mcast (by decide) (E₄.pow 4))
    (ModularForm.mcast (by decide) (E₄.mul (E₆.pow 2)))
    (F₁ := eisensteinFourSeries ℤ ^ 4) (F₂ := eisensteinFourSeries ℤ * eisensteinSixSeries ℤ ^ 2)
    (by rw [hf1, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₄, one_pow])
    (by rw [hf2, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₄, coeff_zero_E₆]; norm_num)
    (by rw [hf1]; simp [eisensteinFourSeries_complex_eq])
    (by rw [hf2]; simp [eisensteinFourSeries_complex_eq, eisensteinSixSeries_complex_eq])
    rfl
    (by rw [hf1, hf2]; simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
          coeff_zero_E₄, coeff_one_E₄, coeff_zero_E₆, coeff_one_E₆, bernoulli_sixteen_eq]; norm_num)
    (by norm_num [bernoulli_sixteen_eq])

private lemma weight18_sturm_identity :
    38367 * (eisensteinFourSeries ℤ ^ 3 * eisensteinSixSeries ℤ) +
        5500 * eisensteinSixSeries ℤ ^ 3 =
      43867 + (-28728 : ℤ) * TauCeti.divisorSumSeries (R := ℤ) 17 := by
  have hf1 : qExpansion 1
      (ModularForm.mcast (by decide : (3 * 4 : ℤ) + 6 = 18) ((E₄.pow 3).mul E₆)) =
      qExpansion 1 E₄ ^ 3 * qExpansion 1 E₆ := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hf2 : qExpansion 1 (ModularForm.mcast (by decide : (3 * 6 : ℤ) = 18) (E₆.pow 3)) =
      qExpansion 1 E₆ ^ 3 := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simpa using qExpansion_sturm_eisenstein (k := 18) (by decide) ⟨9, rfl⟩ (by decide) 38367 5500
    43867 (-28728) (ModularForm.mcast (by decide) ((E₄.pow 3).mul E₆))
    (ModularForm.mcast (by decide) (E₆.pow 3))
    (F₁ := eisensteinFourSeries ℤ ^ 3 * eisensteinSixSeries ℤ) (F₂ := eisensteinSixSeries ℤ ^ 3)
    (by rw [hf1, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₄, coeff_zero_E₆]; norm_num)
    (by rw [hf2, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_E₆, one_pow])
    (by rw [hf1]; simp [eisensteinFourSeries_complex_eq, eisensteinSixSeries_complex_eq])
    (by rw [hf2]; simp [eisensteinSixSeries_complex_eq])
    rfl
    (by rw [hf1, hf2]; simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
          coeff_zero_E₄, coeff_one_E₄, coeff_zero_E₆, coeff_one_E₆, bernoulli_eighteen_eq]
        norm_num)
    (by norm_num [bernoulli_eighteen_eq])

private lemma divisorSumSeries_prime_eq_one (p : ℕ) [Fact p.Prime] :
    TauCeti.divisorSumSeries (R := ZMod p) p = TauCeti.divisorSumSeries (R := ZMod p) 1 := by
  ext n
  simp only [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply, pow_one,
    Nat.cast_sum, Nat.cast_pow]
  exact Finset.sum_congr rfl fun d _ ↦ ZMod.pow_card (d : ZMod p)

private lemma natCast_eq_zero_powerSeries (p : ℕ) : ((p : ℕ) : (ZMod p)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod p)) p]; simp

private lemma theta_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative (f ^ n) =
      (n : R⟦X⟧) * f ^ (n - 1) * (PowerSeries.X * PowerSeries.derivative f) := by
  rw [PowerSeries.derivative_pow]; ring

private lemma theta_add {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (f + g) =
      PowerSeries.X * PowerSeries.derivative f + PowerSeries.X * PowerSeries.derivative g :=
  by rw [map_add, mul_add]

private lemma theta_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (f * g) =
      (PowerSeries.X * PowerSeries.derivative f) * g +
        f * (PowerSeries.X * PowerSeries.derivative g) := by
  rw [(PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧).leibniz f g, smul_eq_mul, smul_eq_mul]; ring

private lemma theta_ofNat_mul {R : Type*} [CommRing R] (c : ℕ) [c.AtLeastTwo] (f : R⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (ofNat(c) * f) =
      ofNat(c) * (PowerSeries.X * PowerSeries.derivative f) := by
  rw [theta_mul, ← Nat.cast_ofNat, ← map_natCast (PowerSeries.C (R := R)),
    PowerSeries.derivative_C, mul_zero, zero_mul, zero_add]

/-- In $(\mathbb{Z}/11\mathbb{Z})\llbracket X \rrbracket$, $Q_{11}(X) R_{11}(X) = 1$. -/
theorem eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven :
    eisensteinFourSeries (ZMod 11) * eisensteinSixSeries (ZMod 11) = 1 := by
  have h := eisensteinFourSeries_mul_eisensteinSixSeries (ZMod 11)
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  linear_combination h - 24 * TauCeti.divisorSumSeries (R := ZMod 11) 9 * h11

/-- In $(\mathbb{Z}/11\mathbb{Z})\llbracket X \rrbracket$,
$P_{11}(X) = 5 Q_{11}(X)^3 + 7 R_{11}(X)^2$. -/
theorem eisensteinTwoSeries_mod_eleven :
    eisensteinTwoSeries (ZMod 11) =
      5 * eisensteinFourSeries (ZMod 11) ^ 3 + 7 * eisensteinSixSeries (ZMod 11) ^ 2 := by
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h12 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 11))) weight12_sturm_identity
  simp only [map_add, map_mul, map_pow, map_ofNat, map_eisensteinFourSeries,
    map_eisensteinSixSeries, PowerSeries.map_divisorSumSeries] at h12
  rw [divisorSumSeries_prime_eq_one 11] at h12
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hPdef := eisensteinTwoSeries_def (ZMod 11)
  linear_combination 6 * h12 + hPdef +
    (-241 * eisensteinFourSeries (ZMod 11) ^ 3 - 137 * eisensteinSixSeries (ZMod 11) ^ 2 +
      377 + 35736 * TauCeti.divisorSumSeries (R := ZMod 11) 1) * h11

private lemma deriv_eisenstein_mod_eleven :
    let Q := eisensteinFourSeries (ZMod 11)
    let R := eisensteinSixSeries (ZMod 11)
    PowerSeries.X * PowerSeries.derivative Q = 9 * Q ^ 4 + 2 * R ∧
      PowerSeries.X * PowerSeries.derivative R = 2 * Q ^ 2 + 9 * R ^ 3 := by
  intro Q R
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hQR := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  have hP := eisensteinTwoSeries_mod_eleven
  have hQ3 := three_mul_X_mul_derivative_eisensteinFourSeries (ZMod 11)
  have hR2 := two_mul_X_mul_derivative_eisensteinSixSeries (ZMod 11)
  exact ⟨by linear_combination 4 * hQ3 + 4 * Q * hP + 28 * R * hQR -
              (PowerSeries.X * PowerSeries.derivative Q - Q ^ 4 - 2 * R) * h11,
         by linear_combination 6 * hR2 + 6 * R * hP + 30 * Q ^ 2 * hQR -
              (PowerSeries.X * PowerSeries.derivative R - 2 * Q ^ 2 - 3 * R ^ 3) * h11⟩

private lemma theta_Q_pow_mod_eleven (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.X * PowerSeries.derivative (eisensteinFourSeries (ZMod 11) ^ n) =
      (9 * (n : (ZMod 11)⟦X⟧)) * eisensteinFourSeries (ZMod 11) ^ (n + 3) +
        (2 * (n : (ZMod 11)⟦X⟧)) * eisensteinFourSeries (ZMod 11) ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [theta_pow, deriv_eisenstein_mod_eleven.1, show k + 2 - 1 = k + 1 by omega,
    show k + 2 + 3 = k + 5 by omega, show k + 2 - 2 = k by omega]
  linear_combination 2 * ↑(k + 2) * eisensteinFourSeries (ZMod 11) ^ k *
    eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven

private lemma theta_R_pow_mod_eleven (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.X * PowerSeries.derivative (eisensteinSixSeries (ZMod 11) ^ n) =
      (2 * (n : (ZMod 11)⟦X⟧)) * eisensteinSixSeries (ZMod 11) ^ (n - 3) +
        (9 * (n : (ZMod 11)⟦X⟧)) * eisensteinSixSeries (ZMod 11) ^ (n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [theta_pow, deriv_eisenstein_mod_eleven.2, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 3 = k by omega, show k + 3 + 2 = k + 5 by omega]
  have hQR := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  linear_combination 2 * ↑(k + 3) * eisensteinSixSeries (ZMod 11) ^ k *
    (eisensteinFourSeries (ZMod 11) * eisensteinSixSeries (ZMod 11) + 1) * hQR

private lemma discriminant_mod_eleven_factor :
    discriminantSeries (ZMod 11) =
      eisensteinSixSeries (ZMod 11) ^ 2 * (eisensteinFourSeries (ZMod 11) ^ 5 - 1) := by
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hQR := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  have h := mul_discriminantSeries_eq (ZMod 11)
  linear_combination h - 157 * discriminantSeries (ZMod 11) * h11 -
    eisensteinFourSeries (ZMod 11) ^ 3 *
      (eisensteinFourSeries (ZMod 11) * eisensteinSixSeries (ZMod 11) + 1) * hQR

private lemma eisensteinTwoSeries_sq_mod_eleven :
    eisensteinTwoSeries (ZMod 11) ^ 2 =
      3 * eisensteinFourSeries (ZMod 11) ^ 6 + 4 * eisensteinFourSeries (ZMod 11) +
        5 * eisensteinSixSeries (ZMod 11) ^ 4 := by
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hQR := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  have hP := eisensteinTwoSeries_mod_eleven
  linear_combination
    (eisensteinTwoSeries (ZMod 11) + 5 * eisensteinFourSeries (ZMod 11) ^ 3 +
      7 * eisensteinSixSeries (ZMod 11) ^ 2) * hP +
    (70 * eisensteinFourSeries (ZMod 11) ^ 2 * eisensteinSixSeries (ZMod 11) +
      70 * eisensteinFourSeries (ZMod 11)) * hQR +
    (2 * eisensteinFourSeries (ZMod 11) ^ 6 + 6 * eisensteinFourSeries (ZMod 11) +
      4 * eisensteinSixSeries (ZMod 11) ^ 4) * h11

private lemma Q_pow_mul_R_pow_mod_eleven (a : ℕ) :
    eisensteinFourSeries (ZMod 11) ^ a * eisensteinSixSeries (ZMod 11) ^ a = 1 := by
  rw [← mul_pow, eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven, one_pow]

/-- Modulo $11$, $\Delta_{11}(X)^5$ lies in the image of $\theta = X \frac{d}{dX}$. -/
theorem discriminantSeries_pow_five_mod_eleven :
    discriminantSeries (ZMod 11) ^ 5 = PowerSeries.X * PowerSeries.derivative
      (5 * eisensteinTwoSeries (ZMod 11) * eisensteinSixSeries (ZMod 11) +
        7 * eisensteinTwoSeries (ZMod 11) ^ 2 * eisensteinFourSeries (ZMod 11) +
        3 * eisensteinTwoSeries (ZMod 11) ^ 4) := by
  let P := eisensteinTwoSeries (ZMod 11)
  let Q := eisensteinFourSeries (ZMod 11)
  let R := eisensteinSixSeries (ZMod 11)
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hQR : Q * R = 1 := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  have hPR : P * R = 5 * Q ^ 2 + 7 * R ^ 3 := by
    linear_combination R * eisensteinTwoSeries_mod_eleven + 5 * Q ^ 2 * hQR
  have hP2Q : P ^ 2 * Q = 3 * Q ^ 7 + 4 * Q ^ 2 + 5 * R ^ 3 := by
    linear_combination Q * eisensteinTwoSeries_sq_mod_eleven + 5 * R ^ 3 * hQR
  have hP4 : P ^ 4 = 9 * Q ^ 12 + 2 * Q ^ 7 + 2 * Q ^ 2 + 7 * R ^ 3 + 3 * R ^ 8 := by
    linear_combination (P ^ 2 + 3 * Q ^ 6 + 4 * Q + 5 * R ^ 4) * eisensteinTwoSeries_sq_mod_eleven +
      (30 * Q ^ 5 * R ^ 3 + 30 * Q ^ 4 * R ^ 2 + 30 * Q ^ 3 * R + 30 * Q ^ 2 + 40 * R ^ 3) * hQR +
      (2 * Q ^ 7 + 4 * Q ^ 2 + 3 * R ^ 3 + 2 * R ^ 8) * h11
  have hF : 5 * P * R + 7 * P ^ 2 * Q + 3 * P ^ 4 =
      9 * R ^ 8 + 3 * R ^ 3 + 4 * Q ^ 2 + 5 * Q ^ 7 + 5 * Q ^ 12 := by
    linear_combination 5 * hPR + 7 * hP2Q + 3 * hP4 +
      (2 * Q ^ 12 + 2 * Q ^ 7 + 5 * Q ^ 2 + 8 * R ^ 3) * h11
  change discriminantSeries (ZMod 11) ^ 5 =
    PowerSeries.X * PowerSeries.derivative (5 * P * R + 7 * P ^ 2 * Q + 3 * P ^ 4)
  rw [hF]
  simp only [Q, R, theta_add, theta_ofNat_mul, theta_R_pow_mod_eleven 8 (by decide),
    theta_R_pow_mod_eleven 3 (by decide), theta_Q_pow_mod_eleven 2 (by decide),
    theta_Q_pow_mod_eleven 7 (by decide), theta_Q_pow_mod_eleven 12 (by decide)]
  norm_num only
  have hQ5R5 : Q ^ 5 * R ^ 5 = 1 := Q_pow_mul_R_pow_mod_eleven 5
  have hΔ5 : discriminantSeries (ZMod 11) ^ 5 =
      10 * R ^ 10 + 5 * R ^ 5 + 1 + 10 * Q ^ 5 + 6 * Q ^ 10 + Q ^ 15 := by
    have hpow := congrArg (· ^ 5) discriminant_mod_eleven_factor
    rw [mul_pow, ← pow_mul] at hpow
    linear_combination hpow +
      (Q ^ 20 * R ^ 5 + Q ^ 15 - 5 * Q ^ 15 * R ^ 5 - 5 * Q ^ 10 + 10 * Q ^ 10 * R ^ 5 +
        10 * Q ^ 5 - 10 * Q ^ 5 * R ^ 5 - 10 + 5 * R ^ 5) * hQ5R5 -
      (Q ^ 10 + R ^ 10 + 1) * h11
  rw [hΔ5]
  linear_combination -(49 * Q ^ 15 + 39 * Q ^ 10 + 12 * Q ^ 5 + 3 + 20 * R ^ 5 + 58 * R ^ 10) * h11

/-- Modulo $11$, $\Delta_{11}(X)^4$ lies in the image of $\theta = X \frac{d}{dX}$. -/
theorem discriminantSeries_pow_four_mod_eleven :
    discriminantSeries (ZMod 11) ^ 4 = PowerSeries.X * PowerSeries.derivative
      (5 * eisensteinSixSeries (ZMod 11) + 9 * eisensteinTwoSeries (ZMod 11) ^ 3 +
        5 * eisensteinTwoSeries (ZMod 11) ^ 2 * eisensteinSixSeries (ZMod 11) ^ 2) := by
  let Q := eisensteinFourSeries (ZMod 11)
  let R := eisensteinSixSeries (ZMod 11)
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 11
  have hQR : Q * R = 1 := eisensteinFourSeries_mul_eisensteinSixSeries_mod_eleven
  have hP3 : eisensteinTwoSeries (ZMod 11) ^ 3 = 4 * Q ^ 9 + 8 * Q ^ 4 + 9 * R + 2 * R ^ 6 := by
    linear_combination eisensteinTwoSeries (ZMod 11) * eisensteinTwoSeries_sq_mod_eleven +
      (3 * Q ^ 6 + 4 * Q + 5 * R ^ 4) * eisensteinTwoSeries_mod_eleven +
      (21 * Q ^ 5 * R + 21 * Q ^ 4 + 25 * Q ^ 2 * R ^ 3 + 25 * Q * R ^ 2 + 53 * R) * hQR +
      (Q ^ 9 + 3 * Q ^ 4 + 4 * R + 3 * R ^ 6) * h11
  have hP2R2 : eisensteinTwoSeries (ZMod 11) ^ 2 * R ^ 2 = 3 * Q ^ 4 + 4 * R + 5 * R ^ 6 := by
    linear_combination R ^ 2 * eisensteinTwoSeries_sq_mod_eleven +
      (3 * Q ^ 5 * R + 3 * Q ^ 4 + 4 * R) * hQR
  have hF : 5 * R + 9 * eisensteinTwoSeries (ZMod 11) ^ 3 +
      5 * eisensteinTwoSeries (ZMod 11) ^ 2 * R ^ 2 =
      10 * R ^ 6 + 7 * R + 10 * Q ^ 4 + 3 * Q ^ 9 := by
    linear_combination 9 * hP3 + 5 * hP2R2 + (3 * Q ^ 9 + 7 * Q ^ 4 + 9 * R + 3 * R ^ 6) * h11
  change discriminantSeries (ZMod 11) ^ 4 = PowerSeries.X * PowerSeries.derivative
    (5 * R + 9 * eisensteinTwoSeries (ZMod 11) ^ 3 +
      5 * eisensteinTwoSeries (ZMod 11) ^ 2 * R ^ 2)
  rw [hF]
  simp only [Q, R, theta_add, theta_ofNat_mul, theta_R_pow_mod_eleven 6 (by decide),
    deriv_eisenstein_mod_eleven.2, theta_Q_pow_mod_eleven 4 (by decide),
    theta_Q_pow_mod_eleven 9 (by decide)]
  norm_num only
  have hQ8R8 : Q ^ 8 * R ^ 8 = 1 := Q_pow_mul_R_pow_mod_eleven 8
  have hQ5R5 : Q ^ 5 * R ^ 5 = 1 := Q_pow_mul_R_pow_mod_eleven 5
  have hΔ4 : discriminantSeries (ZMod 11) ^ 4 =
      R ^ 8 + 7 * R ^ 3 + 6 * Q ^ 2 + 7 * Q ^ 7 + Q ^ 12 := by
    have hpow := congrArg (· ^ 4) discriminant_mod_eleven_factor
    rw [mul_pow, ← pow_mul] at hpow
    linear_combination hpow + (Q ^ 12 - 4 * Q ^ 7 + 6 * Q ^ 2) * hQ8R8 - 4 * R ^ 3 * hQ5R5 -
      (Q ^ 7 + R ^ 3) * h11
  rw [hΔ4]
  linear_combination -(22 * Q ^ 12 + 37 * Q ^ 7 + 8 * Q ^ 2 + 16 * R ^ 3 + 49 * R ^ 8) * h11

/-- In $(\mathbb{Z}/17\mathbb{Z})\llbracket X \rrbracket$,
$8 Q_{17}(X)^4 + 10 Q_{17}(X) R_{17}(X)^2 = 1$. -/
theorem eisensteinFourSeries_eisensteinSixSeries_rel_mod_seventeen :
    8 * eisensteinFourSeries (ZMod 17) ^ 4 +
      10 * eisensteinFourSeries (ZMod 17) * eisensteinSixSeries (ZMod 17) ^ 2 = 1 := by
  have h16 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 17))) weight16_sturm_identity
  simp only [map_add, map_mul, map_pow, map_ofNat, map_eisensteinFourSeries,
    map_eisensteinSixSeries, PowerSeries.map_divisorSumSeries] at h16
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  linear_combination 4 * h16 -
    (380 * eisensteinFourSeries (ZMod 17) ^ 4 +
      470 * eisensteinFourSeries (ZMod 17) * eisensteinSixSeries (ZMod 17) ^ 2 -
      851 - 3840 * TauCeti.divisorSumSeries (R := ZMod 17) 15) * h17

/-- In $(\mathbb{Z}/17\mathbb{Z})\llbracket X \rrbracket$,
$P_{17}(X) = 7 Q_{17}(X)^3 R_{17}(X) + 11 R_{17}(X)^3$. -/
theorem eisensteinTwoSeries_mod_seventeen :
    eisensteinTwoSeries (ZMod 17) =
      7 * eisensteinFourSeries (ZMod 17) ^ 3 * eisensteinSixSeries (ZMod 17) +
        11 * eisensteinSixSeries (ZMod 17) ^ 3 := by
  have hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h18 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 17))) weight18_sturm_identity
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_eisensteinFourSeries,
    map_eisensteinSixSeries, PowerSeries.map_divisorSumSeries] at h18
  rw [divisorSumSeries_prime_eq_one 17] at h18
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  have hPdef := eisensteinTwoSeries_def (ZMod 17)
  linear_combination -5 * h18 + 35 * hPdef +
    (11284 * eisensteinFourSeries (ZMod 17) ^ 3 * eisensteinSixSeries (ZMod 17) +
      1617 * eisensteinSixSeries (ZMod 17) ^ 3 - 2 * eisensteinTwoSeries (ZMod 17) - 12900 +
      8400 * TauCeti.divisorSumSeries (R := ZMod 17) 1) * h17

private lemma Q_mul_R_sq_mod_seventeen :
    eisensteinFourSeries (ZMod 17) * eisensteinSixSeries (ZMod 17) ^ 2 =
      12 + 6 * eisensteinFourSeries (ZMod 17) ^ 4 := by
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  linear_combination 12 * eisensteinFourSeries_eisensteinSixSeries_rel_mod_seventeen -
    (6 * eisensteinFourSeries (ZMod 17) ^ 4 +
      7 * eisensteinFourSeries (ZMod 17) * eisensteinSixSeries (ZMod 17) ^ 2) * h17

private lemma deriv_eisenstein_mod_seventeen :
    let Q := eisensteinFourSeries (ZMod 17)
    let R := eisensteinSixSeries (ZMod 17)
    PowerSeries.X * PowerSeries.derivative Q = (13 * Q ^ 4 + 4) * R ∧
      PowerSeries.X * PowerSeries.derivative R = Q ^ 2 * (16 + 4 * Q ^ 4) + 14 * R ^ 4 := by
  intro Q R
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  have hP := eisensteinTwoSeries_mod_seventeen
  have hQR2 := Q_mul_R_sq_mod_seventeen
  have hQ3 := three_mul_X_mul_derivative_eisensteinFourSeries (ZMod 17)
  have hR2 := two_mul_X_mul_derivative_eisensteinSixSeries (ZMod 17)
  exact ⟨by linear_combination 6 * hQ3 + 6 * Q * hP + 66 * R * hQR2 -
              (PowerSeries.X * PowerSeries.derivative Q - 25 * Q ^ 4 * R - 46 * R) * h17,
         by linear_combination 9 * hR2 + 9 * R * hP + 63 * Q ^ 2 * hQR2 -
              (PowerSeries.X * PowerSeries.derivative R - 22 * Q ^ 6 - 43 * Q ^ 2 -
                5 * R ^ 4) * h17⟩

private lemma theta_R_mul_Q4_pow_succ_mod_seventeen (d : ℕ) :
    let Q := eisensteinFourSeries (ZMod 17)
    let R := eisensteinSixSeries (ZMod 17)
    let u := Q ^ 4
    PowerSeries.X * PowerSeries.derivative (R * u ^ (d + 1)) =
      Q ^ 2 * u ^ d * ((10 + 9 * u + 15 * u ^ 2) +
        ((d + 1 : ℕ) : (ZMod 17)⟦X⟧) * (5 + 6 * u + 6 * u ^ 2)) := by
  intro Q R u
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  have hQR2 := Q_mul_R_sq_mod_seventeen
  have hdQ := deriv_eisenstein_mod_seventeen.1
  have hdR := deriv_eisenstein_mod_seventeen.2
  rw [theta_mul, theta_pow, hdR, Nat.add_sub_cancel]
  have hdu_split : PowerSeries.X * PowerSeries.derivative u = 4 * Q ^ 3 * ((13 * u + 4) * R) := by
    simp only [u]; rw [theta_pow, hdQ]; push_cast; ring
  rw [hdu_split]
  have hR4u : R ^ 4 * u = Q ^ 2 * (12 + 6 * u) ^ 2 := by
    calc R ^ 4 * u = Q ^ 2 * (Q * R ^ 2) ^ 2 := by simp only [u]; ring
      _ = Q ^ 2 * (12 + 6 * u) ^ 2 := by rw [hQR2]
  have hRQ4R : R * Q ^ 3 * R = Q ^ 2 * (12 + 6 * u) := by
    calc R * Q ^ 3 * R = Q ^ 2 * (Q * R ^ 2) := by ring
      _ = Q ^ 2 * (12 + 6 * u) := by rw [hQR2]
  have hu : u ^ (d + 1) = u * u ^ d := by ring
  linear_combination 14 * u ^ d * hR4u + 4 * ↑(d + 1) * u ^ d * (13 * u + 4) * hRQ4R +
    (Q ^ 2 * (16 + 4 * u) + 14 * R ^ 4) * hu +
    Q ^ 2 * u ^ d * ((118 + 119 * u + 29 * u ^ 2) + ↑(d + 1) * (11 + 42 * u + 18 * u ^ 2)) * h17

/-- Modulo $17$, $\Delta_{17}(X)^2$ lies in the image of $\theta = X \frac{d}{dX}$. -/
theorem discriminantSeries_sq_mod_seventeen :
    discriminantSeries (ZMod 17) ^ 2 = PowerSeries.X * PowerSeries.derivative
      (8 * eisensteinFourSeries (ZMod 17) ^ 24 * eisensteinSixSeries (ZMod 17) +
        14 * eisensteinFourSeries (ZMod 17) ^ 21 * eisensteinSixSeries (ZMod 17) ^ 3 +
        15 * eisensteinFourSeries (ZMod 17) ^ 18 * eisensteinSixSeries (ZMod 17) ^ 5 +
        16 * eisensteinFourSeries (ZMod 17) ^ 15 * eisensteinSixSeries (ZMod 17) ^ 7 +
        5 * eisensteinFourSeries (ZMod 17) ^ 12 * eisensteinSixSeries (ZMod 17) ^ 9 +
        14 * eisensteinFourSeries (ZMod 17) ^ 9 * eisensteinSixSeries (ZMod 17) ^ 11 +
        7 * eisensteinFourSeries (ZMod 17) ^ 6 * eisensteinSixSeries (ZMod 17) ^ 13) := by
  set Q := eisensteinFourSeries (ZMod 17)
  set R := eisensteinSixSeries (ZMod 17)
  set Δ := discriminantSeries (ZMod 17)
  set u := Q ^ 4
  set v := Q * R ^ 2
  have h17 : (17 : (ZMod 17)⟦X⟧) = 0 := natCast_eq_zero_powerSeries 17
  have hQR2 : v = 12 + 6 * u := Q_mul_R_sq_mod_seventeen
  have hΔ : Δ = 14 * (Q ^ 3 - R ^ 2) := by
    linear_combination 14 * mul_discriminantSeries_eq (ZMod 17) - 1423 * Δ * h17
  have hF_horner :
      8 * Q ^ 24 * R + 14 * Q ^ 21 * R ^ 3 + 15 * Q ^ 18 * R ^ 5 + 16 * Q ^ 15 * R ^ 7 +
          5 * Q ^ 12 * R ^ 9 + 14 * Q ^ 9 * R ^ 11 + 7 * Q ^ 6 * R ^ 13 =
        R * ((((((7 * v + 14 * u) * v + 5 * u ^ 2) * v + 16 * u ^ 3) * v + 15 * u ^ 4) * v +
          14 * u ^ 5) * v + 8 * u ^ 6) := by simp only [u, v]; ring
  have hs1 : 7 * v + 14 * u = 16 + 5 * u := by linear_combination 7 * hQR2 + (4 + 3 * u) * h17
  have hs2 : (16 + 5 * u) * v + 5 * u ^ 2 = 5 + 3 * u + u ^ 2 := by
    linear_combination (16 + 5 * u) * hQR2 + (11 + 9 * u + 2 * u ^ 2) * h17
  have hs3 : (5 + 3 * u + u ^ 2) * v + 16 * u ^ 3 = 9 + 15 * u + 13 * u ^ 2 + 5 * u ^ 3 := by
    linear_combination (5 + 3 * u + u ^ 2) * hQR2 + (3 + 3 * u + u ^ 2 + u ^ 3) * h17
  have hs4 : (9 + 15 * u + 13 * u ^ 2 + 5 * u ^ 3) * v + 15 * u ^ 4 =
      6 + 13 * u + 8 * u ^ 2 + 2 * u ^ 3 + 11 * u ^ 4 := by
    linear_combination (9 + 15 * u + 13 * u ^ 2 + 5 * u ^ 3) * hQR2 +
      (6 + 13 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * h17
  have hs5 : (6 + 13 * u + 8 * u ^ 2 + 2 * u ^ 3 + 11 * u ^ 4) * v + 14 * u ^ 5 =
      4 + 5 * u + 4 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 12 * u ^ 5 := by
    linear_combination (6 + 13 * u + 8 * u ^ 2 + 2 * u ^ 3 + 11 * u ^ 4) * hQR2 +
      (4 + 11 * u + 10 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 4 * u ^ 5) * h17
  have hs6 : (4 + 5 * u + 4 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 12 * u ^ 5) * v + 8 * u ^ 6 =
      14 + 16 * u + 10 * u ^ 2 + 4 * u ^ 3 + u ^ 4 + 5 * u ^ 5 + 12 * u ^ 6 := by
    linear_combination (4 + 5 * u + 4 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 12 * u ^ 5) * hQR2 +
      (2 + 4 * u + 4 * u ^ 2 + 4 * u ^ 3 + 7 * u ^ 4 + 11 * u ^ 5 + 4 * u ^ 6) * h17
  have hF_eq :
      8 * Q ^ 24 * R + 14 * Q ^ 21 * R ^ 3 + 15 * Q ^ 18 * R ^ 5 + 16 * Q ^ 15 * R ^ 7 +
          5 * Q ^ 12 * R ^ 9 + 14 * Q ^ 9 * R ^ 11 + 7 * Q ^ 6 * R ^ 13 =
        14 * R + 16 * (R * u ^ 1) + 10 * (R * u ^ 2) + 4 * (R * u ^ 3) +
          (R * u ^ 4) + 5 * (R * u ^ 5) + 12 * (R * u ^ 6) := by
    rw [hF_horner, hs1, hs2, hs3, hs4, hs5, hs6]; ring
  rw [hF_eq]
  simp only [Q, R, u, theta_add, theta_ofNat_mul, deriv_eisenstein_mod_seventeen.2,
    theta_R_mul_Q4_pow_succ_mod_seventeen]
  have hΔ2 : Δ ^ 2 = Q ^ 2 * (5 + 3 * u) + 9 * R ^ 4 := by
    have hsq := congrArg (· ^ 2) hΔ
    have hQ6 : Q ^ 6 = Q ^ 2 * u := by simp only [u]; ring
    have hQ3R2 : Q ^ 3 * R ^ 2 = Q ^ 2 * v := by simp only [v]; ring
    linear_combination hsq + 196 * hQ6 - 392 * hQ3R2 - 392 * Q ^ 2 * hQR2 +
      (11 * R ^ 4 - 127 * Q ^ 2 * u - 277 * Q ^ 2) * h17
  rw [hΔ2]
  simp only [u]; norm_num only
  linear_combination -(Q ^ 2 * (27 + 29 * Q ^ 4 + 38 * (Q ^ 4) ^ 2 + 24 * (Q ^ 4) ^ 3 +
    20 * (Q ^ 4) ^ 4 + 42 * (Q ^ 4) ^ 5 + 45 * (Q ^ 4) ^ 6 + 36 * (Q ^ 4) ^ 7) +
    11 * R ^ 4) * h17

end ModularForm

/-! ### Part 3: Level-One Congruences for $p(n)$ and $p_{-3}(n)$ Modulo 11 and 17 -/

namespace PowerSeries

private lemma coeff_X_mul_derivative_eq_zero_of_dvd {p : ℕ} {F : (ZMod p)⟦X⟧} {k : ℕ}
    (hk : p ∣ k) : coeff k (X * derivative F) = 0 := by
  rcases k with _ | m
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_derivative, ← Nat.cast_add_one]
    obtain ⟨t, ht⟩ := hk
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero]

private lemma dissect_weightedPartitionSeries_eq_zero_of_theta {p c l m r : ℕ} [Fact p.Prime]
    (hcm : c + 24 * l = p * m) (hlr : l + r = p) (hl : 0 < l)
    (hθ : ∃ F : (ZMod p)⟦X⟧,
      ModularForm.discriminantSeries (ZMod p) ^ l = X * derivative F) :
    dissect p r (weightedPartitionSeries (ZMod p) (fun _ ↦ c)) = 0 := by
  obtain ⟨F, hF⟩ := hθ
  set E := pentagonalSeries (ZMod p)
  set P := weightedPartitionSeries (ZMod p) (fun _ ↦ c)
  have hrec := weightedPartitionSeries_const_mul_pentagonalSeries_pow c (ZMod p)
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hprod : X ^ l * (P * expand p hp0 (E ^ m)) =
      ModularForm.discriminantSeries (ZMod p) ^ l := by
    rw [map_pow, ← pentagonalSeries_pow_prime_eq_expand p, ← pow_mul,
      ModularForm.discriminantSeries_eq_X_mul_pentagonalSeries_pow, mul_pow, ← pow_mul]
    calc X ^ l * (P * E ^ (p * m))
        = X ^ l * ((P * E ^ c) * E ^ (24 * l)) := by rw [← hcm, pow_add]; ring
      _ = X ^ l * E ^ (24 * l) := by rw [hrec, one_mul]
  have hzero : dissect p r (P * expand p hp0 (E ^ m)) = 0 := by
    ext N
    rw [coeff_dissect, map_zero]
    have hadd : p * (N + 1) = p * N + l + r := by rw [mul_add, mul_one, ← hlr, add_assoc]
    have hc := congrArg (coeff (p * (N + 1))) hprod
    rw [coeff_X_pow_mul', ite_eq_left (by omega), show p * (N + 1) - l = p * N + r by
      omega, hF] at hc
    exact hc.trans (coeff_X_mul_derivative_eq_zero_of_dvd (dvd_mul_right p (N + 1)))
  rw [dissect_mul_expand hp0 (by omega)] at hzero
  exact ((isUnit_pentagonalSeries (ZMod p)).pow m).mul_left_eq_zero.mp hzero

/-- The $(11, 7)$-dissection of `weightedPartitionSeries (ZMod 11) (fun _ ↦ 3)` vanishes
identically. -/
theorem dissect_eleven_seven_weightedPartitionSeries_three :
    dissect 11 7 (weightedPartitionSeries (ZMod 11) (fun _ ↦ 3)) = 0 := by
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact dissect_weightedPartitionSeries_eq_zero_of_theta (p := 11) (c := 3) (l := 4) (m := 9)
    (r := 7) (by decide) (by decide) (by decide)
    ⟨_, ModularForm.discriminantSeries_pow_four_mod_eleven⟩

/-- The $(17, 15)$-dissection of `weightedPartitionSeries (ZMod 17) (fun _ ↦ 3)` vanishes
identically. -/
theorem dissect_seventeen_fifteen_weightedPartitionSeries_three :
    dissect 17 15 (weightedPartitionSeries (ZMod 17) (fun _ ↦ 3)) = 0 := by
  have hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact dissect_weightedPartitionSeries_eq_zero_of_theta (p := 17) (c := 3) (l := 2) (m := 3)
    (r := 15) (by decide) (by decide) (by decide)
    ⟨_, ModularForm.discriminantSeries_sq_mod_seventeen⟩

private lemma dissect_eleven_six_weightedPartitionSeries_one :
    dissect 11 6 (weightedPartitionSeries (ZMod 11) (fun _ ↦ 1)) = 0 := by
  have hp11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact dissect_weightedPartitionSeries_eq_zero_of_theta (p := 11) (c := 1) (l := 5) (m := 11)
    (r := 6) (by decide) (by decide) (by decide)
    ⟨_, ModularForm.discriminantSeries_pow_five_mod_eleven⟩

end PowerSeries

namespace Nat.Partition

/-- The $(11, 6)$-dissection of `partitionSeries (ZMod 11)` vanishes identically. -/
theorem dissect_eleven_six_partitionSeries_zmod11 :
    PowerSeries.dissect 11 6 (partitionSeries (ZMod 11)) = 0 := by
  rw [← PowerSeries.weightedPartitionSeries_const_one (ZMod 11)]
  exact PowerSeries.dissect_eleven_six_weightedPartitionSeries_one

/-- **Ramanujan's congruence modulo 11**: `p(11 * N + 6) ≡ 0 [MOD 11]` for every `N : ℕ`. -/
theorem card_partition_eleven_mul_add_six_mod_eleven (N : ℕ) :
    Fintype.card (Nat.Partition (11 * N + 6)) ≡ 0 [MOD 11] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, ← coeff_partitionSeries,
    ← PowerSeries.coeff_dissect 11 6, dissect_eleven_six_partitionSeries_zmod11, map_zero]

end Nat.Partition

namespace Combinatorics

/-- **Mod-11 congruence for `p_{-3}(n)`**:
`weightedPartitionCount (fun _ ↦ 3) (11 * N + 7) ≡ 0 [MOD 11]` for every `N : ℕ`. -/
theorem weightedPartitionCount_const_three_eleven_mul_add_seven_mod_eleven (N : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (11 * N + 7) ≡ 0 [MOD 11] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ← PowerSeries.coeff_weightedPartitionSeries (ZMod 11) (fun _ ↦ 3),
    ← PowerSeries.coeff_dissect 11 7,
    PowerSeries.dissect_eleven_seven_weightedPartitionSeries_three, map_zero]

/-- **Mod-17 congruence for `p_{-3}(n)`**:
`weightedPartitionCount (fun _ ↦ 3) (17 * N + 15) ≡ 0 [MOD 17]` for every `N : ℕ`. -/
theorem weightedPartitionCount_const_three_seventeen_mul_add_fifteen_mod_seventeen (N : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (17 * N + 15) ≡ 0 [MOD 17] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ← PowerSeries.coeff_weightedPartitionSeries (ZMod 17) (fun _ ↦ 3),
    ← PowerSeries.coeff_dissect 17 15,
    PowerSeries.dissect_seventeen_fifteen_weightedPartitionSeries_three, map_zero]

end Combinatorics
