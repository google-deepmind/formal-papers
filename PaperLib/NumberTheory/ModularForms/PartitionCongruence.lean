module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.ModularForms.EtaPartition
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Ramanujan's Partition Congruences Modulo $5$, $7$, and $11$

This module establishes Ramanujan's congruence modulo $11$ for the integer partition function
$p(n) = \mathrm{Fintype.card}\,(\mathrm{Nat.Partition}\ n)$,
$$
  p(11n + 6) \equiv 0 \pmod{11},
$$
together with the dissection and modular-congruence forms of Ramanujan's congruences modulo $5$
and $7$ (whose divisibility forms are provided upstream in `TauCeti`), the formal $q$-expansion
identification `qExpansion 1 discriminant = X * pentagonalSeries ℂ ^ 24`, the level-one
weight-$12$ Eisenstein identity $691\,E_{12} = 441\,E_4^3 + 250\,E_6^2$, and sharpness witnesses
showing that the congruences fail at unshifted indices ($p(0) = 1$, $p(3) = 3$).

The proofs modulo $5$ and $7$ use Euler's pentagonal reciprocity
`partitionSeries * pentagonalSeries = 1` over $\mathbb{F}_5$ and $\mathbb{F}_7$, Frobenius
expansion `expand p _ (pentagonalSeries (ZMod p)) = pentagonalSeries (ZMod p) ^ p`, Jacobi's cube
identity `pentagonalSeries ^ 3 = jacobiCubeSeries`, and quadratic-residue elimination on
antidiagonal sums. The proof modulo $11$ connects $q$-expansions of $E_{12}$, $E_4$, $E_6$, $E_2$,
and $\Delta$ via Ramanujan's differential equations, lifts to $\mathbb{Z}\llbracket q\rrbracket$,
reduces modulo $11$ where $E_4 E_6 \equiv 1$ and $E_2 \equiv 5 E_4^3 + 7 E_6^2$, and verifies
$(q \frac{d}{dq})^{10} \Delta^5 \equiv \Delta^5 \pmod{11}$ via a finite recurrence over
$\mathrm{Fin}\ 11 \times \mathrm{Fin}\ 16$.

## Main declarations

* `ModularForm.qExpansion_discriminant_eq_X_mul_pentagonalSeries_pow`,
  `ModularForm.shiftedDiscriminantPowerSeries_eq_pentagonalSeries_pow`,
  `ModularForm.six_nine_one_smul_E_twelve`,
  `ModularForm.six_nine_one_smul_qExpansion_E_twelve`: modular $q$-expansion bridges for $\Delta$
  and $E_{12}$.
* `Nat.Partition.dissect_five_four_partitionSeries`,
  `Nat.Partition.card_partition_five_mul_add_four_modEq_zero`: dissection and `ModEq` forms of
  Ramanujan's mod-$5$ congruence.
* `Nat.Partition.dissect_seven_five_partitionSeries`,
  `Nat.Partition.card_partition_seven_mul_add_five_modEq_zero`: dissection and `ModEq` forms of
  Ramanujan's mod-$7$ congruence.
* `Nat.Partition.dissect_eleven_six_partitionSeries`,
  `Nat.Partition.eleven_dvd_card_partition_eleven_mul_add_six`,
  `Nat.Partition.card_partition_eleven_mul_add_six_modEq_zero`: Ramanujan's mod-$11$ congruence.
* `Nat.Partition.not_five_dvd_card_partition_zero`,
  `Nat.Partition.not_five_dvd_card_partition_three`,
  `Nat.Partition.not_seven_dvd_card_partition_zero`,
  `Nat.Partition.not_eleven_dvd_card_partition_zero`: sharpness witnesses.

## References

* Robson da Silva, James A. Sellers, *Arithmetic Properties Satisfied by a Recent Integer
  Partition Function of Dombos*, arXiv:2606.17440 (2026) (source licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane EisensteinSeries
open scoped ArithmeticFunction.sigma MatrixGroups PowerSeries

/-! ### 1. Shared Power-Series and Congruence Helpers -/

section Helpers

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma expand_prime_eq_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 0)
    (F : PowerSeries (ZMod p)) :
    PowerSeries.expand p hp F = F ^ p := by
  have hexp : PowerSeries.expand p hp F =
      PowerSeries.expand (Fintype.card (ZMod p)) Fintype.card_ne_zero F := by
    simp only [ZMod.card]
  rw [hexp, FiniteField.PowerSeries.expand_card, ZMod.card]

private lemma two_mul_tri_nat (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma dissect_partitionSeries_eq_zero_of_mul_expand {R : Type*} [CommRing R]
    {p r : ℕ} (hp : p ≠ 0) (hr : r < p)
    (h : PowerSeries.dissect p r
      (Nat.Partition.partitionSeries R *
        PowerSeries.expand p hp (PowerSeries.pentagonalSeries R)) = 0) :
    PowerSeries.dissect p r (Nat.Partition.partitionSeries R) = 0 := by
  rw [PowerSeries.dissect_mul_expand hp hr] at h
  have hmul := congrArg (· * Nat.Partition.partitionSeries R) h
  simpa [mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries] using hmul

private lemma dvd_card_partition_of_dissect_eq_zero {p r : ℕ}
    (h : PowerSeries.dissect p r (Nat.Partition.partitionSeries (ZMod p)) = 0) (n : ℕ) :
    p ∣ Fintype.card (Nat.Partition (p * n + r)) := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, Nat.Partition.coeff_partitionSeries, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff (Fintype.card (Nat.Partition (p * n + r))) p).mp hc

end Helpers

/-! ### 2. Modular $q$-Expansion Bridges for $\Delta$ and $E_{12}$ -/

namespace ModularForm

private lemma isRestricted_pentagonalSeries {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (PowerSeries.pentagonalSeries ℂ).IsRestricted r := by
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hnorm : ‖(PowerSeries.pentagonalSeries ℂ).coeff n‖ ≤ 1 := by
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, norm_pow, norm_neg,
        norm_one, one_pow]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn, norm_zero]
      exact zero_le_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr0 n)

private lemma isRestricted_pentagonalSeries_pow (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (PowerSeries.pentagonalSeries ℂ ^ k).IsRestricted r := by
  induction k generalizing r with
  | zero => simpa using PowerSeries.isRestricted_one r
  | succ k ih =>
    obtain ⟨s, hrs, hs1⟩ := exists_between hr1
    rw [pow_succ]
    exact (ih (hr0.trans hrs.le) hs1).mul_of_abs_lt
      (isRestricted_pentagonalSeries (hr0.trans hrs.le) hs1)
      (by rw [abs_of_nonneg hr0, abs_of_pos (hr0.trans_lt hrs)]; exact hrs)

private lemma hasSum_pentagonalSeries_pow_qParam (τ : ℍ) (k : ℕ) :
    HasSum (fun n ↦ (PowerSeries.pentagonalSeries ℂ ^ k).coeff n *
        Function.Periodic.qParam 1 τ ^ n)
      (eulerFunction (Function.Periodic.qParam 1 τ) ^ k) := by
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hqabs : ‖q‖ < (‖q‖ + 1) / 2 := by linarith
  have hr1 : (‖q‖ + 1) / 2 < 1 := by linarith
  have hr0 : 0 ≤ (‖q‖ + 1) / 2 := by positivity
  have hsumm : ∀ m : ℕ, Summable fun n ↦
      ‖(PowerSeries.pentagonalSeries ℂ ^ m).coeff n * q ^ n‖ := fun m ↦ by
    have hs := (isRestricted_pentagonalSeries_pow m hr0 hr1).summable_norm_coeff_mul_pow
      (t := ‖q‖) (by rw [abs_norm, abs_of_nonneg hr0]; exact hqabs)
    simpa only [norm_mul, norm_pow] using hs
  induction k with
  | zero =>
    simp only [pow_zero]
    convert hasSum_ite_eq 0 (1 : ℂ) with n
    rw [PowerSeries.coeff_one]
    split_ifs with hn <;> simp [hn]
  | succ k ih =>
    have hprod := hasSum_sum_range_mul_of_summable_norm (hsumm k) (hsumm 1)
    simp only [pow_one] at hprod
    rw [ih.tsum_eq, (hasSum_eulerFunction_pentagonalSeries hq).tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (PowerSeries.pentagonalSeries ℂ ^ k).coeff j *
          (PowerSeries.pentagonalSeries ℂ).coeff (n - j) * q ^ n
        = (PowerSeries.pentagonalSeries ℂ ^ k).coeff j *
            (PowerSeries.pentagonalSeries ℂ).coeff (n - j) * (q ^ j * q ^ (n - j)) := by
          rw [← pow_add, Nat.add_sub_of_le hjn]
      _ = (PowerSeries.pentagonalSeries ℂ ^ k).coeff j * q ^ j *
            ((PowerSeries.pentagonalSeries ℂ).coeff (n - j) * q ^ (n - j)) := by ring

/-- The $q$-expansion of the level-one modular discriminant equals
$X \left(\sum_{k \in \mathbb{Z}} (-1)^k X^{k(3k-1)/2}\right)^{24}$. -/
theorem qExpansion_discriminant_eq_X_mul_pentagonalSeries_pow :
    qExpansion 1 discriminant = PowerSeries.X * PowerSeries.pentagonalSeries ℂ ^ 24 := by
  have hΔan : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hsum : ∀ τ : ℍ,
      HasSum (fun m ↦ (PowerSeries.X * PowerSeries.pentagonalSeries ℂ ^ 24).coeff m •
        Function.Periodic.qParam 1 τ ^ m) (discriminant τ) := fun τ ↦ by
    set q : ℂ := Function.Periodic.qParam 1 τ
    have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have h24 := (hasSum_pentagonalSeries_pow_qParam τ 24).mul_left q
    have hmult : Multipliable fun n : ℕ ↦ 1 - eta_q n (τ : ℂ) :=
      multipliableLocallyUniformlyOn_eta.multipliable τ.coe_im_pos
    have heta : (∏' n : ℕ, (1 - q ^ (n + 1))) = ∏' n : ℕ, (1 - eta_q n (τ : ℂ)) := by
      refine tprod_congr fun n ↦ ?_
      simp [eta_q, Function.Periodic.qParam, ← Complex.exp_natCast_mul, q]
    have hval : q * eulerFunction q ^ 24 = discriminant τ := by
      rw [eulerFunction_eq_tprod hq, heta, ← hmult.tprod_pow 24, ← discriminant_eq_q_prod τ]
    rw [hval] at h24
    have hshift : HasSum (fun m ↦ (PowerSeries.X * PowerSeries.pentagonalSeries ℂ ^ 24).coeff
        (m + 1) • q ^ (m + 1)) (discriminant τ) := by
      refine h24.congr_fun fun m ↦ ?_
      rw [PowerSeries.coeff_succ_X_mul, smul_eq_mul, pow_succ']
      ring
    have h0 : (PowerSeries.X * PowerSeries.pentagonalSeries ℂ ^ 24).coeff 0 • q ^ 0 = 0 := by
      simp [PowerSeries.coeff_zero_X_mul]
    exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one, h0] using hshift)
  ext m
  exact (UpperHalfPlane.qExpansion_coeff_unique one_pos hΔan hsum m).symm

/-- The shifted discriminant series `ModularForm.shiftedDiscriminantPowerSeries` equals
`PowerSeries.pentagonalSeries ℂ ^ 24`. -/
theorem shiftedDiscriminantPowerSeries_eq_pentagonalSeries_pow :
    shiftedDiscriminantPowerSeries = PowerSeries.pentagonalSeries ℂ ^ 24 := by
  have h := qExpansion_discriminant_eq_X_mul_pentagonalSeries_pow
  rw [qExpansion_discriminant_eq_X_mul_shifted] at h
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

/-- Level-one weight-$12$ Eisenstein relation $691\,E_{12} = 441\,E_4^3 + 250\,E_6^2$ in
`ModularForm 𝒮ℒ 12`. -/
theorem six_nine_one_smul_E_twelve :
    (691 : ℂ) • E (by norm_num : 3 ≤ 12) =
      (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) +
        (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2) := by
  let F : ModularForm 𝒮ℒ 12 :=
    (691 : ℂ) • E (by norm_num : 3 ≤ 12) -
      ((441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) +
        (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2))
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL 12
  have hL (f : ModularForm 𝒮ℒ 12) : qExpansion 1 ⇑f = L f :=
    (TauCeti.ModularForm.qExpansionLinearMap_apply one_pos one_mem_strictPeriods_SL f).symm
  have hFq : qExpansion 1 ⇑F =
      (691 : ℂ) • qExpansion 1 (E (by norm_num : 3 ≤ 12)) -
        ((441 : ℂ) • qExpansion 1 E₄ ^ 3 + (250 : ℂ) • qExpansion 1 E₆ ^ 2) := by
    rw [hL, map_sub, map_add, map_smul, map_smul, map_smul, ← hL, ← hL, ← hL]
    simp only [coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hF0 : (qExpansion 1 F).coeff 0 = 0 := by
    rw [hFq]
    simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul,
      TauCeti.ModularForm.E_twelve_qExpansion_coeff 0, ite_true]
    simp_rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
      E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
    norm_num
  have hcusp := isCuspForm_iff_coeffZero_eq_zero F |>.mpr hF0
  obtain ⟨g, hg⟩ := hcusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hE6_sq_one : (qExpansion 1 E₆ ^ 2).coeff 1 = -1008 := by
    norm_num [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      E₆_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  have hF1 : (qExpansion 1 F).coeff 1 = 0 := by
    rw [hFq]
    simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul,
      TauCeti.ModularForm.E_twelve_qExpansion_coeff 1,
      TauCeti.ModularForm.E₄_cube_qExpansion_coeff_one, hE6_sq_one]
    norm_num [ArithmeticFunction.sigma_one]
  have hc0 : c = 0 := by
    have hgcoe : (⇑g : ℍ → ℂ) = ⇑F := congrArg DFunLike.coe hg
    have hcoeff := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ (qExpansion 1 ⇑f).coeff 1) hc
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, CuspForm.coe_discriminant, discriminant_qExpansion_coeff_one,
      smul_eq_mul, mul_one, hgcoe, hF1] at hcoeff
    exact hcoeff
  have hFzero : F = 0 := by
    ext z
    have hz := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f z) hc
    rw [hc0, zero_smul, FunLike.coe_zero, Pi.zero_apply] at hz
    have hgz := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦ f z) hg
    exact (hgz.symm.trans hz.symm)
  exact sub_eq_zero.mp hFzero

/-- Formal $q$-expansion identity $691\,E_{12}(q) = 441\,E_4(q)^3 + 250\,E_6(q)^2$. -/
theorem six_nine_one_smul_qExpansion_E_twelve :
    691 • qExpansion 1 (E (by norm_num : 3 ≤ 12)) =
      441 • qExpansion 1 E₄ ^ 3 + 250 • qExpansion 1 E₆ ^ 2 := by
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL 12
  have hL (f : ModularForm 𝒮ℒ 12) : qExpansion 1 ⇑f = L f :=
    (TauCeti.ModularForm.qExpansionLinearMap_apply one_pos one_mem_strictPeriods_SL f).symm
  have hq := congrArg L six_nine_one_smul_E_twelve
  rw [map_add, map_smul, map_smul, map_smul, ← hL, ← hL, ← hL] at hq
  simp only [coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at hq
  simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using hq

end ModularForm

/-! ### 3. Dissection and Modular-Congruence Forms Modulo $5$ and $7$ -/

namespace Nat.Partition

private lemma zmod5_two_mul_sq_add_sq :
    ∀ x y : ZMod 5, 2 * x ^ 2 + y ^ 2 = 0 → y = 0 := by decide

private lemma zmod7_sq_add_sq :
    ∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → x = 0 := by decide

/-- In $(\mathbb{Z}/5\mathbb{Z})\llbracket X\rrbracket$, the $(5, 4)$-dissection of
`partitionSeries (ZMod 5)` vanishes identically. -/
theorem dissect_five_four_partitionSeries :
    PowerSeries.dissect 5 4 (partitionSeries (ZMod 5)) = 0 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hexp5 : PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 5)) =
      PowerSeries.pentagonalSeries (ZMod 5) ^ 5 := expand_prime_eq_pow (by decide) _
  have hpow5 (f : PowerSeries (ZMod 5)) : f ^ 5 = f * f ^ 4 := by ring
  have hpow4 (f : PowerSeries (ZMod 5)) : f ^ 4 = f * f ^ 3 := by ring
  have hF : partitionSeries (ZMod 5) *
      PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 5)) =
      PowerSeries.pentagonalSeries (ZMod 5) * PowerSeries.jacobiCubeSeries (ZMod 5) := by
    rw [hexp5, hpow5, ← mul_assoc, partitionSeries_mul_pentagonalSeries, one_mul, hpow4,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  refine dissect_partitionSeries_eq_zero_of_mul_expand (by decide) (by decide) ?_
  rw [hF]
  ext n
  rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  replace hab : ab.1 + ab.2 = 5 * n + 4 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rcases ab with ⟨a, b⟩
  dsimp only at hab ⊢
  by_cases ha : a ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := ha
    rw [PowerSeries.coeff_jacobiCubeSeries]
    dsimp only
    split_ifs with hb
    · set m := (Nat.sqrt (8 * b + 1) - 1) / 2
      have h2a : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k
      have h2b : (2 * b : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        exact_mod_cast (hb ▸ two_mul_tri_nat m)
      have hid : 2 * (k - 1) ^ 2 + (2 * (m : ℤ) + 1) ^ 2 =
          5 * (8 * (n : ℤ) + 7 - 2 * k ^ 2) := by
        have hab' : (pentagonal k : ℤ) + (b : ℤ) = 5 * (n : ℤ) + 4 := by exact_mod_cast hab
        linear_combination -4 * h2a - 4 * h2b + 8 * hab'
      have hmod : 2 * ((k : ZMod 5) - 1) ^ 2 + (2 * (m : ZMod 5) + 1) ^ 2 = 0 := by
        have hcast := congrArg (Int.cast : ℤ → ZMod 5) hid
        push_cast at hcast
        have h50 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
        rw [h50, zero_mul] at hcast
        exact hcast
      have hm : (2 * (m : ZMod 5) + 1) = 0 := zmod5_two_mul_sq_add_sq _ _ hmod
      simp [hm]
    · rw [mul_zero]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 5) ha, zero_mul]

/-- Modular congruence form of Ramanujan's modulo-$5$ theorem: $p(5n + 4) \equiv 0 \pmod{5}$. -/
theorem card_partition_five_mul_add_four_modEq_zero (n : ℕ) :
    Fintype.card (Nat.Partition (5 * n + 4)) ≡ 0 [MOD 5] :=
  Nat.modEq_zero_iff_dvd.mpr
    (dvd_card_partition_of_dissect_eq_zero dissect_five_four_partitionSeries n)

/-- In $(\mathbb{Z}/7\mathbb{Z})\llbracket X\rrbracket$, the $(7, 5)$-dissection of
`partitionSeries (ZMod 7)` vanishes identically. -/
theorem dissect_seven_five_partitionSeries :
    PowerSeries.dissect 7 5 (partitionSeries (ZMod 7)) = 0 := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hexp7 : PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries (ZMod 7)) =
      PowerSeries.pentagonalSeries (ZMod 7) ^ 7 := expand_prime_eq_pow (by decide) _
  have hpow7 (f : PowerSeries (ZMod 7)) : f ^ 7 = f * (f ^ 3) ^ 2 := by ring
  have hF : partitionSeries (ZMod 7) *
      PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries (ZMod 7)) =
      PowerSeries.jacobiCubeSeries (ZMod 7) ^ 2 := by
    rw [hexp7, hpow7, ← mul_assoc, partitionSeries_mul_pentagonalSeries, one_mul,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  refine dissect_partitionSeries_eq_zero_of_mul_expand (by decide) (by decide) ?_
  rw [hF, sq]
  ext n
  rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  replace hab : ab.1 + ab.2 = 7 * n + 5 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rcases ab with ⟨a, b⟩
  dsimp only at hab ⊢
  rw [PowerSeries.coeff_jacobiCubeSeries, PowerSeries.coeff_jacobiCubeSeries]
  dsimp only
  split_ifs with ha hb
  · set j := (Nat.sqrt (8 * a + 1) - 1) / 2
    set k := (Nat.sqrt (8 * b + 1) - 1) / 2
    have h2a : 2 * a = j * (j + 1) := ha ▸ two_mul_tri_nat j
    have h2b : 2 * b = k * (k + 1) := hb ▸ two_mul_tri_nat k
    have hid : (2 * j + 1) ^ 2 + (2 * k + 1) ^ 2 = 7 * (8 * n + 6) := by
      nlinarith
    have hmod : ((2 * j + 1 : ℕ) : ZMod 7) ^ 2 + ((2 * k + 1 : ℕ) : ZMod 7) ^ 2 = 0 := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod 7) hid
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        at hcast
      exact hcast
    have hj : (2 * (j : ZMod 7) + 1) = 0 := by
      simpa using zmod7_sq_add_sq _ _ hmod
    simp [hj]
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- Modular congruence form of Ramanujan's modulo-$7$ theorem: $p(7n + 5) \equiv 0 \pmod{7}$. -/
theorem card_partition_seven_mul_add_five_modEq_zero (n : ℕ) :
    Fintype.card (Nat.Partition (7 * n + 5)) ≡ 0 [MOD 7] :=
  Nat.modEq_zero_iff_dvd.mpr
    (dvd_card_partition_of_dissect_eq_zero dissect_seven_five_partitionSeries n)

end Nat.Partition

/-! ### 4. Integral Modular Differential Relations and Ramanujan's Mod-$11$ Congruence -/

section ModEleven

open ModularForm

private noncomputable def e4SeriesInt : PowerSeries ℤ :=
  1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3

private noncomputable def e6SeriesInt : PowerSeries ℤ :=
  1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5

private noncomputable def e2SeriesInt : PowerSeries ℤ :=
  1 - 24 * TauCeti.divisorSumSeries (R := ℤ) 1

private noncomputable def deltaSeriesInt : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24

private lemma map_intCast_complex_injective :
    Function.Injective (PowerSeries.map (Int.castRingHom ℂ)) := by
  intro f g h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
  exact Int.cast_injective hn

private lemma map_e4SeriesInt :
    PowerSeries.map (Int.castRingHom ℂ) e4SeriesInt = qExpansion 1 E₄ :=
  TauCeti.ModularForm.qExpansion_E₄_eq.symm

private lemma map_e6SeriesInt :
    PowerSeries.map (Int.castRingHom ℂ) e6SeriesInt = qExpansion 1 E₆ :=
  TauCeti.ModularForm.qExpansion_E₆_eq.symm

private lemma map_e2SeriesInt :
    PowerSeries.map (Int.castRingHom ℂ) e2SeriesInt = qExpansion 1 EisensteinSeries.E2 := by
  rw [e2SeriesInt, ModularForm.qExpansion_E2]
  ext n
  simp [map_sub, map_one, map_mul, map_ofNat, PowerSeries.coeff_ofNat_mul]

private lemma map_deltaSeriesInt :
    PowerSeries.map (Int.castRingHom ℂ) deltaSeriesInt = qExpansion 1 discriminant := by
  rw [deltaSeriesInt, map_mul, PowerSeries.map_X, map_pow, map_pentagonalSeries,
    ModularForm.qExpansion_discriminant_eq_X_mul_pentagonalSeries_pow]

private lemma periodic_E2_comp_ofComplex' :
    Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  simp only [EisensteinSeries.E2_eq_tsum_cexp, coe_vadd, Complex.ofReal_one, hexp]

private lemma analyticAt_cuspFunction_E2' :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex' E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2

private lemma int_discriminant_eq :
    1728 * deltaSeriesInt = e4SeriesInt ^ 3 - e6SeriesInt ^ 2 := by
  apply map_intCast_complex_injective
  rw [map_mul, map_ofNat, map_sub, map_pow, map_pow, map_deltaSeriesInt, map_e4SeriesInt,
    map_e6SeriesInt, TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_smul, smul_eq_mul]
  ring

private lemma int_theta_e4 :
    3 * (PowerSeries.X * PowerSeries.derivative e4SeriesInt) =
      e2SeriesInt * e4SeriesInt - e6SeriesInt := by
  apply map_intCast_complex_injective
  simp only [map_mul, map_ofNat, map_sub, PowerSeries.map_X, ← PowerSeries.derivative_map,
    map_e4SeriesInt, map_e2SeriesInt, map_e6SeriesInt]
  have hD := ModularForm.qExpansion_normalizedDerivOfComplex
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    E₄.holo' (ModularFormClass.bdd_at_infty E₄)
  rw [← hD, Derivative.normalizedDerivOfComplex_E₄]
  have hE4an : AnalyticAt ℂ (cuspFunction 1 ⇑E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hE6an : AnalyticAt ℂ (cuspFunction 1 ⇑E₆) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hprod : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2'.continuousAt
      hE4an.continuousAt]
    exact analyticAt_cuspFunction_E2'.mul hE4an
  have hsub : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄ - ⇑E₆)) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hprod.continuousAt hE6an.continuousAt]
    exact hprod.sub hE6an
  rw [qExpansion_smul hsub, qExpansion_sub hprod hE6an,
    qExpansion_mul analyticAt_cuspFunction_E2' hE4an]
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_smul, smul_eq_mul]
  ring

private lemma int_e4_mul_e6_coeff (n : ℕ) :
    (e4SeriesInt * e6SeriesInt).coeff n = ModularForm.e4MulE6IntCoeff n := by
  apply Int.cast_injective (α := ℂ)
  have hE4an : AnalyticAt ℂ (cuspFunction 1 ⇑E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hE6an : AnalyticAt ℂ (cuspFunction 1 ⇑E₆) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hq : PowerSeries.map (Int.castRingHom ℂ) (e4SeriesInt * e6SeriesInt) =
      qExpansion 1 (fun τ ↦ E₄ τ * E₆ τ) := by
    rw [map_mul, map_e4SeriesInt, map_e6SeriesInt,
      show (fun τ ↦ E₄ τ * E₆ τ) = ⇑E₄ * ⇑E₆ from rfl, qExpansion_mul hE4an hE6an]
  have h := congrArg (PowerSeries.coeff n) hq
  rw [PowerSeries.coeff_map, Int.coe_castRingHom, ← ModularForm.coe_e4MulE6IntCoeff] at h
  exact h

private noncomputable def e12ScaledInt : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ if m = 0 then 691 else 65520 * (σ 11 m : ℤ)

private lemma int_e12_eq :
    e12ScaledInt = 441 * e4SeriesInt ^ 3 + 250 * e6SeriesInt ^ 2 := by
  apply map_intCast_complex_injective
  have h691 : PowerSeries.map (Int.castRingHom ℂ) e12ScaledInt =
      691 • qExpansion 1 (E (by norm_num : 3 ≤ 12)) := by
    ext m
    rw [PowerSeries.coeff_map, e12ScaledInt, PowerSeries.coeff_mk, map_nsmul,
      TauCeti.ModularForm.E_twelve_qExpansion_coeff m, nsmul_eq_mul]
    split_ifs with hm
    · norm_num
    · rw [Int.coe_castRingHom]
      push_cast
      ring
  rw [h691, ModularForm.six_nine_one_smul_qExpansion_E_twelve]
  simp only [map_add, map_mul, map_ofNat, map_pow, map_e4SeriesInt, map_e6SeriesInt]
  ext m
  simp only [map_add, PowerSeries.coeff_ofNat_mul, nsmul_eq_mul, Nat.cast_ofNat]

private noncomputable def e4_11 : PowerSeries (ZMod 11) :=
  PowerSeries.map (Int.castRingHom (ZMod 11)) e4SeriesInt

private noncomputable def e6_11 : PowerSeries (ZMod 11) :=
  PowerSeries.map (Int.castRingHom (ZMod 11)) e6SeriesInt

private noncomputable def e2_11 : PowerSeries (ZMod 11) :=
  PowerSeries.map (Int.castRingHom (ZMod 11)) e2SeriesInt

private noncomputable def delta_11 : PowerSeries (ZMod 11) :=
  PowerSeries.map (Int.castRingHom (ZMod 11)) deltaSeriesInt

private lemma zmod11_sigma_eleven (m : ℕ) :
    ((σ 11 m : ℕ) : ZMod 11) = (σ 1 m : ZMod 11) := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, pow_one]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simpa only [ZMod.card] using FiniteField.pow_card (d : ZMod 11)

private lemma e4_11_mul_e6_11 : e4_11 * e6_11 = 1 := by
  ext n
  rw [e4_11, e6_11, ← map_mul, PowerSeries.coeff_map, int_e4_mul_e6_coeff,
    ModularForm.e4MulE6IntCoeff_def, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    have h264 : (264 : ZMod 11) = 0 := by decide
    rw [h264, neg_zero, zero_mul]

private lemma e2_11_eq : e2_11 = 5 * e4_11 ^ 3 + 7 * e6_11 ^ 2 := by
  have h441 : (441 : PowerSeries (ZMod 11)) = 1 := by
    simpa only [map_ofNat, map_one] using congrArg PowerSeries.C (by decide : (441 : ZMod 11) = 1)
  have h250 : (250 : PowerSeries (ZMod 11)) = 8 := by
    simpa only [map_ofNat] using congrArg PowerSeries.C (by decide : (250 : ZMod 11) = 8)
  have he12 : PowerSeries.map (Int.castRingHom (ZMod 11)) e12ScaledInt =
      e4_11 ^ 3 + 8 * e6_11 ^ 2 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 11))) int_e12_eq
    rw [map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_pow, map_pow, h441, h250, one_mul]
      at h
    exact h
  have h5e12 : 5 * PowerSeries.map (Int.castRingHom (ZMod 11)) e12ScaledInt = e2_11 := by
    ext m
    rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map, e12ScaledInt, PowerSeries.coeff_mk,
      e2_11, e2SeriesInt, PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_ofNat, ArithmeticFunction.sigma_apply,
        Nat.divisors_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, sub_zero]
      decide
    · simp only [hm, ↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, zero_sub]
      rw [zmod11_sigma_eleven m]
      have hc : (5 : ZMod 11) * (65520 : ZMod 11) = -(24 : ZMod 11) := by decide
      rw [← mul_assoc, hc, neg_mul]
      push_cast
      rfl
  have h40 : (5 : PowerSeries (ZMod 11)) * 8 = 7 := by
    simpa only [map_mul, map_ofNat] using
      congrArg PowerSeries.C (by decide : (5 : ZMod 11) * 8 = 7)
  rw [← h5e12, he12, mul_add, ← mul_assoc, h40]

private lemma delta_11_eq : delta_11 = e4_11 ^ 3 - e6_11 ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 11))) int_discriminant_eq
  have h1728 : (1728 : PowerSeries (ZMod 11)) = 1 := by
    simpa only [map_ofNat, map_one] using
      congrArg PowerSeries.C (by decide : (1728 : ZMod 11) = 1)
  rw [map_mul, map_ofNat, map_sub, map_pow, map_pow, h1728, one_mul] at h
  exact h

private lemma X_mul_derivative_e4_11 :
    PowerSeries.X * PowerSeries.derivative e4_11 = 9 * e4_11 ^ 4 + 2 * e6_11 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 11))) int_theta_e4
  simp only [map_mul, map_ofNat, map_sub, PowerSeries.map_X, ← PowerSeries.derivative_map] at h
  change 3 * (PowerSeries.X * PowerSeries.derivative e4_11) = e2_11 * e4_11 - e6_11 at h
  have h4 := congrArg (4 * ·) h
  have h12 : (4 : PowerSeries (ZMod 11)) * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg PowerSeries.C (by decide : (4 : ZMod 11) * 3 = 1)
  rw [← mul_assoc, h12, one_mul, e2_11_eq] at h4
  have h20 : (4 : PowerSeries (ZMod 11)) * 5 = 9 := by
    simpa only [map_mul, map_ofNat] using
      congrArg PowerSeries.C (by decide : (4 : ZMod 11) * 5 = 9)
  have h24 : (4 : PowerSeries (ZMod 11)) * 6 = 2 := by
    simpa only [map_mul, map_ofNat] using
      congrArg PowerSeries.C (by decide : (4 : ZMod 11) * 6 = 2)
  calc PowerSeries.X * PowerSeries.derivative e4_11
      = 4 * ((5 * e4_11 ^ 3 + 7 * e6_11 ^ 2) * e4_11 - e6_11) := h4
    _ = 4 * (5 * e4_11 ^ 4 + 7 * e6_11 * (e4_11 * e6_11) - e6_11) := by ring
    _ = 4 * (5 * e4_11 ^ 4 + 6 * e6_11) := by
        rw [e4_11_mul_e6_11, mul_one]
        ring
    _ = (4 * 5) * e4_11 ^ 4 + (4 * 6) * e6_11 := by ring
    _ = 9 * e4_11 ^ 4 + 2 * e6_11 := by rw [h20, h24]

private noncomputable def u11 : (PowerSeries (ZMod 11))ˣ :=
  ⟨e4_11, e6_11, e4_11_mul_e6_11, mul_comm e4_11 e6_11 ▸ e4_11_mul_e6_11⟩

private noncomputable def uPow11 (z : ℤ) : PowerSeries (ZMod 11) :=
  ((u11 ^ z : (PowerSeries (ZMod 11))ˣ) : PowerSeries (ZMod 11))

private lemma uPow11_zero : uPow11 0 = 1 := by simp [uPow11]

private lemma uPow11_neg_one : uPow11 (-1) = e6_11 := by simp [uPow11, u11]

private lemma uPow11_add (a b : ℤ) : uPow11 (a + b) = uPow11 a * uPow11 b := by
  simp [uPow11, zpow_add]

private lemma uPow11_natCast (n : ℕ) : uPow11 n = e4_11 ^ n := by simp [uPow11, u11]

private lemma uPow11_neg_natCast (n : ℕ) : uPow11 (-n) = e6_11 ^ n := by simp [uPow11, u11]

private noncomputable def theta11 :
    PowerSeries (ZMod 11) →ₗ[ZMod 11] PowerSeries (ZMod 11) where
  toFun f := PowerSeries.X * PowerSeries.derivative f
  map_add' f g := by simp [mul_add]
  map_smul' a f := by simp [PowerSeries.smul_eq_C_mul]; ring

private lemma theta11_mul (f g : PowerSeries (ZMod 11)) :
    theta11 (f * g) = theta11 f * g + f * theta11 g := by
  simp only [theta11, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul]
  ring

private lemma theta11_pow (f : PowerSeries (ZMod 11)) (n : ℕ) :
    theta11 (f ^ n) = (n : ZMod 11) • (f ^ (n - 1) * theta11 f) := by
  simp only [theta11, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.derivative_pow,
    PowerSeries.smul_eq_C_mul, map_natCast]
  ring

private lemma theta11_e6_11 :
    theta11 e6_11 = (-9 : ZMod 11) • uPow11 2 + (-2 : ZMod 11) • uPow11 (-3) := by
  have h0 : theta11 (e4_11 * e6_11) = 0 := by
    rw [e4_11_mul_e6_11]
    simp [theta11]
  rw [theta11_mul] at h0
  have hneg := congrArg (e6_11 * ·) h0
  simp only [mul_zero, mul_add] at hneg
  have h1 : e6_11 * (theta11 e4_11 * e6_11) + e6_11 * (e4_11 * theta11 e6_11) =
      e6_11 ^ 2 * theta11 e4_11 + (e4_11 * e6_11) * theta11 e6_11 := by ring
  rw [h1, e4_11_mul_e6_11, one_mul] at hneg
  have hsolve : theta11 e6_11 = -(e6_11 ^ 2 * theta11 e4_11) := eq_neg_of_add_eq_zero_right hneg
  rw [hsolve]
  have hth4 : theta11 e4_11 = (9 : ZMod 11) • uPow11 4 + (2 : ZMod 11) • uPow11 (-1) := by
    change PowerSeries.X * PowerSeries.derivative e4_11 = _
    rw [X_mul_derivative_e4_11, ← uPow11_natCast 4, uPow11_neg_one]
    simp [PowerSeries.smul_eq_C_mul, map_ofNat]
  rw [hth4, ← uPow11_neg_natCast 2, mul_add, mul_smul_comm, mul_smul_comm, ← uPow11_add,
    ← uPow11_add, show (-((2 : ℕ) : ℤ) + 4) = 2 by norm_num,
    show (-((2 : ℕ) : ℤ) + -1) = -3 by norm_num]
  simp only [PowerSeries.smul_eq_C_mul, map_neg]
  ring

private lemma theta11_uPow11 (z : ℤ) :
    theta11 (uPow11 z) = (9 * (z : ZMod 11)) • uPow11 (z + 3) +
      (2 * (z : ZMod 11)) • uPow11 (z - 2) := by
  have h9 : (9 : PowerSeries (ZMod 11)) * uPow11 4 = (9 : ZMod 11) • uPow11 4 := by
    simp [PowerSeries.smul_eq_C_mul, map_ofNat]
  have h2 : (2 : PowerSeries (ZMod 11)) * uPow11 (-1) = (2 : ZMod 11) • uPow11 (-1) := by
    simp [PowerSeries.smul_eq_C_mul, map_ofNat]
  have hpos : ∀ n : ℕ, theta11 (uPow11 n) =
      (9 * (n : ZMod 11)) • uPow11 ((n : ℤ) + 3) +
      (2 * (n : ZMod 11)) • uPow11 ((n : ℤ) - 2) := fun n ↦ by
    rcases n with _ | m
    · simp [uPow11_zero, theta11]
    · rw [uPow11_natCast, theta11_pow, show (m + 1) - 1 = m by omega, ← uPow11_natCast m]
      change ((m + 1 : ℕ) : ZMod 11) • (uPow11 m * (PowerSeries.X * PowerSeries.derivative e4_11)) =
        _
      rw [X_mul_derivative_e4_11, ← uPow11_natCast 4, Nat.cast_ofNat, ← uPow11_neg_one, h9, h2,
        mul_add, mul_smul_comm, mul_smul_comm, ← uPow11_add, ← uPow11_add, smul_add, smul_smul,
        smul_smul]
      rw [show ((m + 1 : ℕ) : ZMod 11) * 9 = 9 * ((m + 1 : ℕ) : ZMod 11) by ring,
        show ((m + 1 : ℕ) : ZMod 11) * 2 = 2 * ((m + 1 : ℕ) : ZMod 11) by ring,
        show (m : ℤ) + 4 = ((m + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
        show (m : ℤ) + -1 = ((m + 1 : ℕ) : ℤ) - 2 by push_cast; ring]
  cases z with
  | ofNat n => exact hpos n
  | negSucc n =>
    rw [Int.negSucc_eq, show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      uPow11_neg_natCast, theta11_pow, show (n + 1) - 1 = n by omega,
      ← uPow11_neg_natCast n, theta11_e6_11, mul_add, mul_smul_comm, mul_smul_comm, ← uPow11_add,
      ← uPow11_add, smul_add, smul_smul, smul_smul, Int.cast_neg, Int.cast_natCast]
    rw [show ((n + 1 : ℕ) : ZMod 11) * (-9 : ZMod 11) = 9 * -((n + 1 : ℕ) : ZMod 11) by ring,
      show ((n + 1 : ℕ) : ZMod 11) * (-2 : ZMod 11) = 2 * -((n + 1 : ℕ) : ZMod 11) by ring,
      show -(n : ℤ) + 2 = -((n + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
      show -(n : ℤ) + -3 = -((n + 1 : ℕ) : ℤ) - 2 by push_cast; ring]

private def mod11Exp (s i : ℕ) : ℤ := 5 * ((i : ℤ) - 12) + 3 * (s : ℤ)

private def mod11Row : ℕ → Fin 16 → ZMod 11
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 5, 1, 10, 6, 1]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 7, 6, 1, 9, 9, 3]
  | 2 => ![0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 8, 8, 6, 2, 6, 2]
  | 3 => ![0, 0, 0, 0, 0, 0, 0, 9, 1, 3, 3, 1, 5, 5, 2, 4]
  | 4 => ![0, 0, 0, 0, 0, 0, 9, 2, 8, 8, 3, 5, 6, 2, 6, 6]
  | 5 => ![0, 0, 0, 0, 0, 6, 8, 1, 3, 5, 3, 8, 1, 9, 5, 6]
  | 6 => ![0, 0, 0, 0, 2, 0, 0, 1, 8, 8, 9, 2, 0, 0, 0, 3]
  | 7 => ![0, 0, 0, 0, 0, 0, 8, 4, 3, 8, 7, 3, 0, 0, 0, 0]
  | 8 => ![0, 0, 0, 0, 0, 10, 2, 5, 2, 3, 8, 3, 0, 0, 0, 0]
  | 9 => ![0, 0, 0, 0, 0, 9, 3, 4, 5, 5, 0, 7, 0, 0, 0, 0]
  | _ => ![0, 0, 0, 0, 10, 5, 1, 10, 6, 1, 0, 0, 0, 0, 0, 0]

private lemma mod11Row_zero_at_zero :
    ∀ s : Fin 10, mod11Row s.val 0 = 0 := by decide

private lemma mod11Row_succ :
    ∀ s : Fin 10, ∀ i : Fin 16, mod11Row (s.val + 1) i =
      9 * (5 * ((i.val : ZMod 11) - 12) + 3 * (s.val : ZMod 11)) * mod11Row s.val i +
        if h : i.val + 1 < 16 then
          2 * (5 * (((i.val + 1 : ℕ) : ZMod 11) - 12) + 3 * (s.val : ZMod 11)) *
            mod11Row s.val ⟨i.val + 1, h⟩
        else 0 := by decide

private lemma mod11Row_ten :
    ∀ i : Fin 16, mod11Row 10 i =
      if i = 4 then -1 else if i = 5 then 5 else if i = 6 then -10
      else if i = 7 then 10 else if i = 8 then -5 else if i = 9 then 1 else 0 := by decide

private lemma delta_11_pow_five :
    delta_11 ^ 5 =
      (-1 : ZMod 11) • uPow11 (-10) + (5 : ZMod 11) • uPow11 (-5) +
        (-10 : ZMod 11) • uPow11 0 + (10 : ZMod 11) • uPow11 5 +
        (-5 : ZMod 11) • uPow11 10 + (1 : ZMod 11) • uPow11 15 := by
  have hd : delta_11 = uPow11 3 - uPow11 (-2) := by
    rw [delta_11_eq, ← uPow11_natCast 3, ← uPow11_neg_natCast 2]
    norm_cast
  rw [hd]
  have hmul : ∀ a b : ℤ, uPow11 a * uPow11 b = uPow11 (a + b) := fun a b ↦ (uPow11_add a b).symm
  have hsub : (uPow11 3 - uPow11 (-2)) ^ 5 =
      uPow11 3 ^ 5 - 5 * uPow11 3 ^ 4 * uPow11 (-2) + 10 * uPow11 3 ^ 3 * uPow11 (-2) ^ 2 -
        10 * uPow11 3 ^ 2 * uPow11 (-2) ^ 3 + 5 * uPow11 3 * uPow11 (-2) ^ 4 -
        uPow11 (-2) ^ 5 := by ring
  rw [hsub]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, hmul]
  norm_num
  simp only [PowerSeries.smul_eq_C_mul, map_ofNat]
  ring

private lemma iterate_theta11_delta_11_pow_five (s : ℕ) (hs : s < 11) :
    theta11^[s] (delta_11 ^ 5) =
      ∑ i : Fin 16, mod11Row s i • uPow11 (mod11Exp s i.val) := by
  induction s with
  | zero =>
    rw [Function.iterate_zero_apply, delta_11_pow_five,
      show (-1 : ZMod 11) = 10 by decide, show (-10 : ZMod 11) = 1 by decide,
      show (-5 : ZMod 11) = 6 by decide]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mod11Row, mod11Exp, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
    simp only [PowerSeries.smul_eq_C_mul]
    ring
  | succ s ih =>
    have hs' : s < 11 := by omega
    rw [Function.iterate_succ_apply', ih hs', map_sum]
    simp_rw [map_smul, theta11_uPow11, smul_add, Finset.sum_add_distrib, smul_smul]
    have hsplit : ∑ i : Fin 16, (mod11Row s i * (2 * (mod11Exp s i.val : ZMod 11))) •
        uPow11 (mod11Exp s i.val - 2) =
        ∑ i : Fin 16, (if h : i.val + 1 < 16 then
          2 * (5 * (((i.val + 1 : ℕ) : ZMod 11) - 12) + 3 * (s : ZMod 11)) *
            mod11Row s ⟨i.val + 1, h⟩ else 0) • uPow11 (mod11Exp (s + 1) i.val) := by
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have h0 : mod11Row s 0 = 0 := mod11Row_zero_at_zero ⟨s, by omega⟩
      rw [h0, zero_mul, zero_smul, zero_add]
      have hlast : (if h : (Fin.last 15 : Fin 16).val + 1 < 16 then
          2 * (5 * ((((Fin.last 15 : Fin 16).val + 1 : ℕ) : ZMod 11) - 12) + 3 * (s : ZMod 11)) *
            mod11Row s ⟨(Fin.last 15 : Fin 16).val + 1, h⟩ else 0) = 0 := by
        simp [Fin.last]
      rw [hlast, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j.castSucc : Fin 16).val + 1 < 16 := by simp only [Fin.val_castSucc]; omega
      simp only [hj, ↓reduceDIte]
      have hidx : (⟨(j.castSucc : Fin 16).val + 1, hj⟩ : Fin 16) = j.succ := by
        ext; simp
      rw [hidx]
      have hexp : mod11Exp s j.succ.val - 2 = mod11Exp (s + 1) j.castSucc.val := by
        simp only [mod11Exp, Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
      rw [hexp]
      congr 1
      simp only [mod11Exp, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : mod11Exp s i.val + 3 = mod11Exp (s + 1) i.val := by
      simp only [mod11Exp]
      push_cast
      ring
    rw [hexp, ← add_smul]
    congr 1
    rw [mod11Row_succ ⟨s, by omega⟩ i]
    simp only [mod11Exp]
    push_cast
    ring

private lemma iterate_ten_theta11_delta_11_pow_five :
    theta11^[10] (delta_11 ^ 5) = delta_11 ^ 5 := by
  rw [iterate_theta11_delta_11_pow_five 10 (by omega), delta_11_pow_five]
  simp_rw [mod11Row_ten]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mod11Exp]
  norm_num
  simp only [PowerSeries.smul_eq_C_mul]
  ring

private lemma coeff_iterate_theta11 (f : PowerSeries (ZMod 11)) (t k : ℕ) :
    (theta11^[t] f).coeff k = (k : ZMod 11) ^ t * f.coeff k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    rcases k with _ | m
    · simp [theta11, PowerSeries.coeff_zero_X_mul]
    · simp only [theta11, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring

private lemma coeff_eleven_mul_delta_11_pow_five (m : ℕ) :
    (delta_11 ^ 5).coeff (11 * m) = 0 := by
  have h := congrArg (PowerSeries.coeff (11 * m)) iterate_ten_theta11_delta_11_pow_five
  rw [coeff_iterate_theta11] at h
  have h0 : ((11 * m : ℕ) : ZMod 11) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [h0, zero_pow (by decide : 10 ≠ 0), zero_mul] at h
  exact h.symm

end ModEleven

namespace Nat.Partition

/-- In $(\mathbb{Z}/11\mathbb{Z})\llbracket X\rrbracket$, the $(11, 6)$-dissection of
`partitionSeries (ZMod 11)` vanishes identically. -/
theorem dissect_eleven_six_partitionSeries :
    PowerSeries.dissect 11 6 (partitionSeries (ZMod 11)) = 0 := by
  have h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hexp1 : PowerSeries.expand 11 (by decide) (PowerSeries.pentagonalSeries (ZMod 11)) =
      PowerSeries.pentagonalSeries (ZMod 11) ^ 11 := expand_prime_eq_pow (by decide) _
  have hexp10 : PowerSeries.expand 11 (by decide) (PowerSeries.pentagonalSeries (ZMod 11) ^ 10) =
      (PowerSeries.pentagonalSeries (ZMod 11) ^ 10) ^ 11 := expand_prime_eq_pow (by decide) _
  have hpow11 (f : PowerSeries (ZMod 11)) : f ^ 11 = f * f ^ 10 := by ring
  have hΔ : delta_11 = PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 11) ^ 24 := by
    rw [delta_11, deltaSeriesInt, map_mul, PowerSeries.map_X, map_pow, map_pentagonalSeries]
  have hΔ5 : delta_11 ^ 5 =
      PowerSeries.X ^ 5 * (PowerSeries.pentagonalSeries (ZMod 11) ^ 10 *
        PowerSeries.expand 11 (by decide) (PowerSeries.pentagonalSeries (ZMod 11) ^ 10)) := by
    rw [hΔ, mul_pow, ← pow_mul, hexp10, ← pow_mul, ← pow_add]
  have hdis : PowerSeries.dissect 11 6 (PowerSeries.pentagonalSeries (ZMod 11) ^ 10 *
      PowerSeries.expand 11 (by decide) (PowerSeries.pentagonalSeries (ZMod 11) ^ 10)) = 0 := by
    ext n
    rw [PowerSeries.coeff_dissect, map_zero]
    have hc := coeff_eleven_mul_delta_11_pow_five (n + 1)
    rw [hΔ5, show 11 * (n + 1) = (11 * n + 6) + 5 by omega, PowerSeries.coeff_X_pow_mul] at hc
    exact hc
  rw [PowerSeries.dissect_mul_expand (by decide) (by decide)] at hdis
  have hpow : PowerSeries.dissect 11 6 (PowerSeries.pentagonalSeries (ZMod 11) ^ 10) = 0 := by
    have hmul := congrArg (· * partitionSeries (ZMod 11) ^ 10) hdis
    simpa [mul_assoc, ← mul_pow, pentagonalSeries_mul_partitionSeries] using hmul
  refine dissect_partitionSeries_eq_zero_of_mul_expand (by decide) (by decide) ?_
  rw [hexp1, hpow11, ← mul_assoc, partitionSeries_mul_pentagonalSeries, one_mul]
  exact hpow

/-- **Ramanujan's partition congruence modulo $11$**: $11 \mid p(11n + 6)$ for every
$n \in \mathbb{N}$. -/
theorem eleven_dvd_card_partition_eleven_mul_add_six (n : ℕ) :
    11 ∣ Fintype.card (Nat.Partition (11 * n + 6)) :=
  dvd_card_partition_of_dissect_eq_zero dissect_eleven_six_partitionSeries n

/-- Modular congruence form of Ramanujan's modulo-$11$ theorem:
$p(11n + 6) \equiv 0 \pmod{11}$. -/
theorem card_partition_eleven_mul_add_six_modEq_zero (n : ℕ) :
    Fintype.card (Nat.Partition (11 * n + 6)) ≡ 0 [MOD 11] :=
  Nat.modEq_zero_iff_dvd.mpr (eleven_dvd_card_partition_eleven_mul_add_six n)

/-! ### 5. Sharpness Witnesses -/

private lemma card_partition_one_two_three :
    Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 := by
  have hmem (n : ℕ) (hn : n ≤ 3) (k : ℤ) :
      k ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun k ↦ pentagonal k ≤ n) ↔
        (k = -1 ∧ 2 ≤ n) ∨ k = 0 ∨ (k = 1 ∧ 1 ≤ n) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hpk⟩
      have hb1 : -3 ≤ k := by omega
      have hb2 : k ≤ 3 := by omega
      interval_cases k <;> simp_all [pentagonal_def] <;> omega
    · rintro (⟨rfl, h2⟩ | rfl | ⟨rfl, h1⟩) <;> simp [pentagonal_def] <;> omega
  have hf1 : (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).filter
      (fun k ↦ pentagonal k ≤ 1) = {0, 1} := by ext k; rw [hmem 1 (by decide) k]; simp
  have hf2 : (Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)).filter
      (fun k ↦ pentagonal k ≤ 2) = {-1, 0, 1} := by ext k; rw [hmem 2 (by decide) k]; simp
  have hf3 : (Finset.Icc (-((3 : ℕ) : ℤ)) ((3 : ℕ) : ℤ)).filter
      (fun k ↦ pentagonal k ≤ 3) = {-1, 0, 1} := by ext k; rw [hmem 3 (by decide) k]; simp
  have h1 := sum_Icc_pentagonal_card_partition 1
  have h2 := sum_Icc_pentagonal_card_partition 2
  have h3 := sum_Icc_pentagonal_card_partition 3
  have hp0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hpm1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hs0 : (Int.negOnePow 0 : ℤ) = 1 := by simp
  have hs1 : (Int.negOnePow 1 : ℤ) = -1 := by simp
  have hsm1 : (Int.negOnePow (-1) : ℤ) = -1 := by simp
  have hc0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  rw [hf1, Finset.sum_pair (by decide), hp0, hp1, hs0, hs1] at h1
  rw [hf2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hpm1, hp0, hp1,
    hsm1, hs0, hs1] at h2
  rw [hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hpm1, hp0, hp1,
    hsm1, hs0, hs1] at h3
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, hc0,
    Nat.cast_one, one_mul, neg_one_mul, ite_eq_right (by decide : 1 ≠ 0),
    ite_eq_right (by decide : 2 ≠ 0), ite_eq_right (by decide : 3 ≠ 0)] at h1 h2 h3
  omega

/-- Sharpness witness for the modulo-$5$ congruence: $5 \nmid p(0) = 1$. -/
theorem not_five_dvd_card_partition_zero : ¬ 5 ∣ Fintype.card (Nat.Partition 0) := by simp

/-- Sharpness witness for the modulo-$5$ congruence: $5 \nmid p(3) = 3$. -/
theorem not_five_dvd_card_partition_three : ¬ 5 ∣ Fintype.card (Nat.Partition 3) := by
  rw [card_partition_one_two_three.2.2]; decide

/-- Sharpness witness for the modulo-$7$ congruence: $7 \nmid p(0) = 1$. -/
theorem not_seven_dvd_card_partition_zero : ¬ 7 ∣ Fintype.card (Nat.Partition 0) := by simp

/-- Sharpness witness for the modulo-$11$ congruence: $11 \nmid p(0) = 1$. -/
theorem not_eleven_dvd_card_partition_zero : ¬ 11 ∣ Fintype.card (Nat.Partition 0) := by simp

end Nat.Partition
