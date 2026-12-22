module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.LandauPageZeros

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.LandauPageTwisted
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Landau–Page Asymptotics in Arithmetic Progressions

This module establishes the uniform exponential-saving asymptotics up to `q ≤ exp (c₁ √(log x))`
(the Landau–Page range) for:
1. Progression Chebyshev sums `Chebyshev.thetaIntMod`
   (`Chebyshev.exists_thetaIntMod_exp_bound_landauPage`).
2. Prime counts in arithmetic progressions `Nat.primeCountingMod`
   (`Nat.exists_primeCountingMod_landauPage` and `Nat.exists_primeCountingMod_landauPage_complex`).

## Main declarations

- `Chebyshev.exists_thetaIntMod_exp_bound_landauPage`: Chebyshev `θ(x; q, b)` asymptotic up to
  `q ≤ exp (c₁ √(log x))`.
- `Nat.exists_primeCountingMod_landauPage`, `Nat.exists_primeCountingMod_landauPage_complex`:
  unconditional prime-counting asymptotic in arithmetic progressions up to `q ≤ exp (c₁ √(log x))`.

## References

* JinHua Fei, *Hardy-Littlewood Conjecture and Exceptional real Zero*, arXiv:1407.7289 (2014)
  (source licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped ComplexConjugate

section ThetaAndPrimeCountingLandauPage

open MeasureTheory.PolynomialSiegelWalfisz

private lemma isUnit_zmod_of_isCoprime {q : ℕ} {b : ℤ} (hc : IsCoprime b (q : ℤ)) :
    IsUnit (b : ZMod q) := by
  rcases hc with ⟨u, v, huv⟩
  have h := congr_arg (Int.cast : ℤ → ZMod q) huv; push_cast at h
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h
  exact IsUnit.of_mul_eq_one (u : ZMod q) h

private lemma sum_Icc_vonMangoldt_not_coprime_le (N q : ℕ) [NeZero q] :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n ≤
      2 * Real.log (q : ℝ) * Real.log (N : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Finset.Icc_eq_empty_of_lt]
  have hsub : (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hΛ
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd
      exact hncop ((hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_q, NeZero.ne q⟩,
      Finset.mem_filter.mpr ⟨hnI, dvd_pow_self p hk_pos.ne'⟩⟩
  have heq : (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hbiUnion_le : ∀ (S : Finset ℕ),
      (∑ n ∈ S.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n) ≤
        ∑ p ∈ S, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n))) (f := vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      linarith
  rw [heq]
  calc ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n
      ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n :=
        hbiUnion_le q.primeFactors
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (N : ℝ) := Finset.sum_le_sum fun p hp ↦
        Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ = (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (q : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.log_natCast_nonneg N)

private lemma thetaIntMod_unified_bound {c₁ C₁ C_pnt c_pnt : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_pnt : c₁ ≤ c_pnt) (hc₁_4 : c₁ ≤ 1 / 4) (hC₁_pos : 0 < C₁)
    (hPNT : ∀ x : ℝ, 3 ≤ x →
      |Chebyshev.psi x - x| ≤ C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x))) :
    ∃ C₂ > 0, ∀ (q : ℕ) [NeZero q] [DecidableEq (DirichletCharacter ℂ q)]
      (b : ℤ), IsCoprime b (q : ℤ) →
      ∀ (β sgn x : ℝ), 3 / 4 ≤ β → β ≤ 1 → |sgn| ≤ 1 → 3 ≤ x →
        (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
        ‖(∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x) +
            ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
          (q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) →
        |Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)| ≤
          C₂ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := rpow_log_mul_exp_neg_sqrt_le (2 * c₁) 2 (by positivity)
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := rpow_log_mul_exp_neg_sqrt_le (1 / 4 : ℝ) 1 (by norm_num)
  have hC_pnt_nn : 0 ≤ C_pnt := by
    have h0 := hPNT 3 le_rfl
    have hpos : 0 < 3 * Real.exp (-c_pnt * Real.sqrt (Real.log 3)) := by positivity
    nlinarith [abs_nonneg (Chebyshev.psi 3 - 3)]
  refine ⟨C₁ + 2 * K₂ + C_pnt + 2 * K₃, by positivity,
    fun q _ _ b hb β sgn x hβ34 hβ1 hsgn hx3 hq_le hsum ↦ ?_⟩
  let a : ZMod q := (b : ZMod q)
  have ha : IsUnit a := isUnit_zmod_of_isCoprime hb
  have horth := Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha x
  rw [← Chebyshev.psiIntMod_eq_psiMod] at horth
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ q, star (χ a) * Chebyshev.psiTwist χ x) =
      Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x +
        ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha, star_one, one_mul]
  let N : ℕ := ⌊x⌋₊
  have hone_sum : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x =
      (Chebyshev.psi x : ℂ) -
        ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) := by
    rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum,
      show Ioc 0 N = Icc 1 N by ext n; simp [mem_Ioc, mem_Icc]; omega,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [hcop, MulChar.map_nonunit _ hnu]
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have htot_ge1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdiff_c :
      ((Chebyshev.psiIntMod x q b - (Chebyshev.psi x - sgn * (x ^ β / β)) / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        (-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)) +
          ((∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x) +
            ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, horth, hsplit_chi, hone_sum]; ring
  have hnorm_diff :
      |Chebyshev.psiIntMod x q b - (Chebyshev.psi x - sgn * (x ^ β / β)) / q.totient| ≤
      (q.totient : ℝ)⁻¹ * (2 * Real.log q * Real.log N) +
        C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    have hn := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hn
    have hnotcop : ‖-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ))‖ ≤
        2 * Real.log q * Real.log N := by
      rw [norm_neg, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
      exact sum_Icc_vonMangoldt_not_coprime_le N q
    have htri := (norm_add_le _ _).trans (add_le_add hnotcop hsum)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (q.totient : ℝ)⁻¹)
    rw [← hn, mul_add] at hmul
    have hcancel : (q.totient : ℝ)⁻¹ *
        ((q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) =
        C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by field_simp [htot_pos.ne']
    linarith
  have hlogx1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
    have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlogq : Real.log q ≤ Real.log x := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq_le
    rw [Real.log_exp] at h1; nlinarith
  have hlogN : Real.log N ≤ Real.log x := by
    rcases eq_or_ne N 0 with hN0 | hN0
    · simp [hN0]; linarith
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) (Nat.floor_le (by linarith))
  have hcop_bd : (q.totient : ℝ)⁻¹ * (2 * Real.log q * Real.log N) ≤
      2 * K₂ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    have hinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htot_ge1
    have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
    have h2 : 2 * Real.log q * Real.log N ≤ 2 * (Real.log x) ^ 2 := by nlinarith
    have h1 : (q.totient : ℝ)⁻¹ * (2 * Real.log q * Real.log N) ≤ 2 * (Real.log x) ^ 2 :=
      (mul_le_of_le_one_left (by positivity) hinv1).trans h2
    have hK := hK₂ x hx3
    rw [Real.rpow_ofNat] at hK
    have hexp_x : Real.exp ((3 * c₁) * Real.sqrt (Real.log x)) ≤ x := by
      have hle : (3 * c₁) * Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith
      exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by linarith))
    have hlog_sq_bd : (Real.log x) ^ 2 * Real.exp (c₁ * Real.sqrt (Real.log x)) ≤ K₂ * x := by
      calc (Real.log x) ^ 2 * Real.exp (c₁ * Real.sqrt (Real.log x))
          = ((Real.log x) ^ 2 * Real.exp (-(2 * c₁) * Real.sqrt (Real.log x))) *
              Real.exp ((3 * c₁) * Real.sqrt (Real.log x)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ K₂ * x := mul_le_mul hK hexp_x (Real.exp_pos _).le hK₂_pos.le
    have hlog_sq_exp : (Real.log x) ^ 2 ≤ K₂ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      calc (Real.log x) ^ 2
          = ((Real.log x) ^ 2 * Real.exp (c₁ * Real.sqrt (Real.log x))) *
              Real.exp (-c₁ * Real.sqrt (Real.log x)) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (K₂ * x) * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
            mul_le_mul_of_nonneg_right hlog_sq_bd (Real.exp_pos _).le
        _ = K₂ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
    linarith
  have hpnt_bd : |(Chebyshev.psi x - sgn * (x ^ β / β)) / q.totient -
      (x - sgn * (x ^ β / β)) / q.totient| ≤
      C_pnt * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rw [← sub_div, abs_div, abs_of_pos htot_pos, show Chebyshev.psi x - sgn * (x ^ β / β) -
      (x - sgn * (x ^ β / β)) = Chebyshev.psi x - x by ring]
    have h1 : |Chebyshev.psi x - x| / q.totient ≤ |Chebyshev.psi x - x| :=
      div_le_self (abs_nonneg _) htot_ge1
    have h2 := hPNT x hx3
    have hexp : Real.exp (-c_pnt * Real.sqrt (Real.log x)) ≤
        Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    have h3 : C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)) ≤
        C_pnt * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC_pnt_nn (by linarith))
    linarith
  have hpt_bd : |Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b| ≤
      2 * K₃ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod x q b))]
    have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith),
        show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
        Real.exp_add, Real.exp_log (by linarith)]
    have hexp_split : Real.exp (-(1 / 2 : ℝ) * Real.log x) ≤
        Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
          Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    have hK_x : Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) ≤ K₃ := by
      simpa [Real.rpow_one] using hK₃ x hx3
    calc Chebyshev.psiIntMod x q b - Chebyshev.thetaIntMod x q b
        ≤ Chebyshev.psi x - Chebyshev.theta x :=
          Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x q b
      _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le (by linarith)
      _ = 2 * x * (Real.log x * Real.exp (-(1 / 2 : ℝ) * Real.log x)) := by rw [hsqrt_x]; ring
      _ ≤ 2 * x * (Real.log x * (Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) *
            Real.exp (-c₁ * Real.sqrt (Real.log x)))) := by gcongr
      _ = 2 * x * (Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) *
            Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
      _ ≤ 2 * x * K₃ * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by gcongr
      _ = 2 * K₃ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
  have htri1 := abs_sub_le (Chebyshev.thetaIntMod x q b) (Chebyshev.psiIntMod x q b)
    ((Chebyshev.psi x - sgn * (x ^ β / β)) / q.totient)
  have htri2 := abs_sub_le (Chebyshev.thetaIntMod x q b)
    ((Chebyshev.psi x - sgn * (x ^ β / β)) / q.totient) ((x - sgn * (x ^ β / β)) / q.totient)
  rw [abs_sub_comm (Chebyshev.thetaIntMod x q b) (Chebyshev.psiIntMod x q b)] at htri1
  linarith

private lemma thetaIntMod_exp_bound_with_rate :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (x : ℝ), 3 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          |Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)| ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ (x : ℝ), 3 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              |Chebyshev.thetaIntMod x q b -
                  (x - (χ (b : ZMod q)).re * (x ^ β / β)) / (q.totient : ℝ)| ≤
                C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨C_pnt, c_pnt, _, hc_pnt, hPNT⟩ := exists_pnt_psi_exp_error
  obtain ⟨c₀, c₁, C₁, hc₀, hc₀_40, hc₁, hc₁_pnt, hc₁_4, hC₁, hLP, hunif⟩ :=
    psiTwist_exp_bound_with_rate hc_pnt
  obtain ⟨C₂, hC₂, htheta⟩ := thetaIntMod_unified_bound hc₁ hc₁_pnt hc₁_4 hC₁ hPNT
  refine ⟨c₀, c₁, C₂, hc₀, hc₀_40, hc₁, hc₁_4, hC₂, hLP, ?_, ?_⟩
  · intro q _ b hb x hx3 hq_le hno
    classical
    let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
    have hcard : (nonprinc.card : ℝ) ≤ q.totient := by
      have h1 := Finset.card_le_univ nonprinc
      have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact_mod_cast h1.trans_eq h2
    have hsum : ‖(∑ χ ∈ nonprinc, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x) +
        ((0 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)‖ ≤
        (q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      simp only [Complex.ofReal_zero, zero_mul, zero_div, add_zero]
      calc ‖∑ χ ∈ nonprinc, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖
          ≤ ∑ χ ∈ nonprinc, ‖star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ := Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
        _ ≤ ∑ _χ ∈ nonprinc, C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
            Finset.sum_le_sum fun χ hχ ↦ by
              have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
              simpa using hunif q χ hχ1 1 0 x (Or.inl ⟨rfl, rfl, hno χ hχ1⟩) (by linarith) hq_le
        _ = (nonprinc.card : ℝ) * (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
            simp [nonprinc]
        _ ≤ (q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
            have hnn : 0 ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by positivity
            nlinarith
    simpa using htheta q b hb 1 0 x (by norm_num) le_rfl (by norm_num) hx3 hq_le hsum
  · intro q _ b hb χ₁ hχ₁ β hβ_lo hβ_lt hLβ x hx3 hq_le
    obtain ⟨hquad, _, _, huniq_χ⟩ := hLP q χ₁ hχ₁ β hβ_lo hβ_lt hLβ
    have hβ34 : (3 / 4 : ℝ) ≤ β := by
      have : c₀ / (Real.log q + 2) ≤ 1 / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.log_nonneg (by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q)]
      linarith
    have ha_unit : IsUnit (b : ZMod q) := isUnit_zmod_of_isCoprime hb
    let sgn : ℝ := (χ₁ (b : ZMod q)).re
    have hsgn_star : star (χ₁ (b : ZMod q)) = (sgn : ℂ) ∧ |sgn| ≤ 1 := by
      rcases hquad (b : ZMod q) with h | h | h
      · exact absurd h (ha_unit.map χ₁).ne_zero
      · simp [sgn, h]
      · simp [sgn, h]
    classical
    let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
    have hmem : χ₁ ∈ nonprinc := Finset.mem_erase.mpr ⟨hχ₁, Finset.mem_univ χ₁⟩
    have hcard : ((nonprinc.erase χ₁).card : ℝ) + 1 ≤ q.totient := by
      have h1 : (nonprinc.erase χ₁).card + 1 = nonprinc.card := Finset.card_erase_add_one hmem
      have h2 := Finset.card_le_univ nonprinc
      have h3 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact_mod_cast h1 ▸ h2.trans_eq h3
    have hsum : ‖(∑ χ ∈ nonprinc, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x) +
        ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
        (q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      rw [← Finset.add_sum_erase nonprinc _ hmem,
        show star (χ₁ (b : ZMod q)) * Chebyshev.psiTwist χ₁ x +
            (∑ χ ∈ nonprinc.erase χ₁, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x) +
            ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)) =
          (sgn : ℂ) * (Chebyshev.psiTwist χ₁ x + ((x ^ β : ℝ) : ℂ) / (β : ℂ)) +
            ∑ χ ∈ nonprinc.erase χ₁, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x by
          rw [hsgn_star.1]; ring]
      have h1 : ‖(sgn : ℂ) * (Chebyshev.psiTwist χ₁ x + ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
          C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hmain := hunif q χ₁ hχ₁ β 1 x (Or.inr ⟨rfl, hβ_lo, hβ_lt, hLβ⟩) (by linarith) hq_le
        simp only [Complex.ofReal_one, one_mul] at hmain
        exact (mul_le_mul hsgn_star.2 hmain (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖∑ χ ∈ nonprinc.erase χ₁, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖ ≤
          ((nonprinc.erase χ₁).card : ℝ) * (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
        calc ‖∑ χ ∈ nonprinc.erase χ₁, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖
            ≤ ∑ χ ∈ nonprinc.erase χ₁, ‖star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ χ ∈ nonprinc.erase χ₁, ‖Chebyshev.psiTwist χ x‖ := Finset.sum_le_sum fun χ _ ↦ by
              rw [norm_mul, norm_star]
              exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
          _ ≤ ∑ _χ ∈ nonprinc.erase χ₁, C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
              Finset.sum_le_sum fun χ hχ ↦ by
                have hne : χ ≠ χ₁ := (Finset.mem_erase.mp hχ).1
                have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hχ).2).1
                have hno : ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                    χ.LFunction (β' : ℂ) ≠ 0 :=
                  fun β' hlo hlt h0 ↦ hne (huniq_χ χ hχ1 β' hlo hlt h0)
                simpa using hunif q χ hχ1 1 0 x (Or.inl ⟨rfl, rfl, hno⟩) (by linarith) hq_le
          _ = ((nonprinc.erase χ₁).card : ℝ) *
                (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by simp
      have hnn : 0 ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by positivity
      calc ‖(sgn : ℂ) * (Chebyshev.psiTwist χ₁ x + ((x ^ β : ℝ) : ℂ) / (β : ℂ)) +
              ∑ χ ∈ nonprinc.erase χ₁, star (χ (b : ZMod q)) * Chebyshev.psiTwist χ x‖
          ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) +
              ((nonprinc.erase χ₁).card : ℝ) * (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (((nonprinc.erase χ₁).card : ℝ) + 1) *
              (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
        _ ≤ (q.totient : ℝ) * C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by nlinarith
    exact htheta q b hb β sgn x hβ34 hβ_lt.le hsgn_star.2 hx3 hq_le hsum

/-- **Chebyshev `θ(x; q, b)` asymptotic up to `q ≤ exp (c₁ √(log x))` (Landau–Page range).** -/
theorem Chebyshev.exists_thetaIntMod_exp_bound_landauPage :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (x : ℝ), 3 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          |Chebyshev.thetaIntMod x q b - x / (q.totient : ℝ)| ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ (x : ℝ), 3 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              |Chebyshev.thetaIntMod x q b -
                  (x - (χ (b : ZMod q)).re * (x ^ β / β)) / (q.totient : ℝ)| ≤
                C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, _, hC, hLP, h1, h2⟩ := thetaIntMod_exp_bound_with_rate
  exact ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, hC, hLP, h1, h2⟩

private lemma intervalIntegrable_thetaIntMod_div_id_mul_log_sq {x : ℝ} (hx : 2 ≤ x) (q : ℕ)
    (b : ℤ) :
    IntervalIntegrable (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) volume 2 x := by
  let coeff : ℕ → ℝ := fun n ↦ if n.Prime ∧ (n : ℤ) ≡ b [ZMOD (q : ℤ)] then Real.log n else 0
  have hsum_eq : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, coeff k = Chebyshev.thetaIntMod t q b := fun t ↦ by
    rw [Chebyshev.thetaIntMod_def]
    have hc0 : coeff 0 = 0 := by simp [coeff, Nat.not_prime_zero]
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hc0, zero_add, Finset.sum_filter]
  have heq : (fun t ↦ Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) =
      fun t ↦ (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, coeff k := by
    ext t; rw [hsum_eq, div_eq_mul_inv, mul_comm]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx, heq]
  refine integrableOn_mul_sum_Icc coeff (by norm_num)
    (ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_)
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ (mul_ne_zero ht0 hlog2)

private lemma thetaIntMod_le_two_mul {t : ℝ} (ht : 0 ≤ t) (q : ℕ) (b : ℤ) :
    Chebyshev.thetaIntMod t q b ≤ 2 * t := by
  have h1 : Chebyshev.thetaIntMod t q b ≤ Chebyshev.theta t := by
    rw [Chebyshev.thetaIntMod_def, Chebyshev.theta]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      fun _ _ _ ↦ Real.log_natCast_nonneg _
  have h2 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hlog4 ht))

private lemma intervalIntegrable_rpow_mul_inv_log' {γ x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (γ - 1) * (Real.log t)⁻¹) volume 2 x := by
  have hmin : (1 : ℝ) < min 2 x := lt_min one_lt_two hx
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht1 : 1 < t := hmin.trans_le ht.1
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).mul
    ((Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos ht1).ne'))

private lemma intervalIntegrable_rpow_div_log_sq' {γ x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (γ - 1) / Real.log t ^ 2) volume 2 x := by
  have hmin : (1 : ℝ) < min 2 x := lt_min one_lt_two hx
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht1 : 1 < t := hmin.trans_le ht.1
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).div
    ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero 2 (Real.log_pos ht1).ne'))

private lemma primeCountingMod_unified_sub_eq {x β sgn : ℝ} (hx : 2 ≤ x) (hβ : 0 < β)
    {q : ℕ} (hq : 1 ≤ q) (b : ℤ) :
    (Nat.primeCountingMod x q b : ℝ) -
        (TauCeti.Real.logIntegral x - sgn * Real.logIntegralPow β x) / (q.totient : ℝ) =
      (Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)) / Real.log x +
        (2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))) / (q.totient : ℝ) +
        ∫ t in (2 : ℝ)..x,
          (Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / (q.totient : ℝ)) /
            (t * Real.log t ^ 2) := by
  have htot0 : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hint1 := intervalIntegrable_thetaIntMod_div_id_mul_log_sq hx q b
  have hint2 : IntervalIntegrable (fun t ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ)) volume 2 x :=
    (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
  have hint3 : IntervalIntegrable
      (fun t ↦ (sgn * β⁻¹ / (q.totient : ℝ)) * (t ^ (β - 1) / Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_rpow_div_log_sq' (by linarith)).const_mul _
  rw [Nat.primeCountingMod_eq_thetaIntMod_div_log_add_integral hx q b,
    TauCeti.Real.logIntegral_eq_div_log_sub_add hx,
    Real.logIntegralPow_eq_div_log_sub_add hβ.ne' (by linarith),
    ← intervalIntegral.integral_of_le hx]
  have hint_comb : (∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t q b / (t * Real.log t ^ 2)) -
      ((∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹ / (q.totient : ℝ)) -
        ∫ t in (2 : ℝ)..x, (sgn * β⁻¹ / (q.totient : ℝ)) * (t ^ (β - 1) / Real.log t ^ 2)) =
      ∫ t in (2 : ℝ)..x,
        (Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / (q.totient : ℝ)) /
          (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub hint2 hint3,
      ← intervalIntegral.integral_sub hint1 (hint2.sub hint3)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hpow : t ^ (β - 1) = t ^ β / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow]; field_simp [ht0, htot0, hβ.ne']
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hint_comb
  linear_combination hint_comb

private lemma intervalIntegral_inv_mul_log_sq_le {b : ℝ} (hb : 2 ≤ b) :
    ∫ t in (2 : ℝ)..b, (t * Real.log t ^ 2)⁻¹ ≤ 2 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) volume 2 b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ (mul_ne_zero ht0 hlog2)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht; rw [Set.uIcc_of_le hb] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    refine ((Real.hasDerivAt_log ht0).inv hlog0).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hinv2 : (Real.log 2)⁻¹ ≤ 2 :=
    (inv_le_comm₀ (Real.log_pos one_lt_two) zero_lt_two).mpr (by linarith [Real.log_two_gt_d9])
  have hinvb : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by linarith))
  linarith

private lemma primeCountingMod_unified_bound {c_theta C_theta : ℝ}
    (hc_theta_pos : 0 < c_theta) (hc_theta_le : c_theta ≤ 1 / 4) (hC_theta_pos : 0 < C_theta)
    (q : ℕ) (b : ℤ) (hq : 1 ≤ q) (β sgn : ℝ) (hβ34 : 3 / 4 ≤ β) (hβ1 : β ≤ 1) (hsgn : |sgn| ≤ 1)
    (htheta_bd : ∀ x : ℝ, 3 ≤ x → (q : ℝ) ≤ Real.exp (c_theta * Real.sqrt (Real.log x)) →
      |Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)| ≤
        C_theta * x * Real.exp (-c_theta * Real.sqrt (Real.log x)))
    {x : ℝ} (hx2 : 2 ≤ x) (hq_le : (q : ℝ) ≤ Real.exp ((c_theta / 2) * Real.sqrt (Real.log x))) :
    |(Nat.primeCountingMod x q b : ℝ) -
        (TauCeti.Real.logIntegral x - sgn * Real.logIntegralPow β x) / (q.totient : ℝ)| ≤
      max (5 * Real.exp 4 * Real.exp 2) (2 * C_theta + 20) * x *
        Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
  let C_small : ℝ := 5 * Real.exp 4 * Real.exp 2; let C_pi : ℝ := max C_small (2 * C_theta + 20)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have htot_pos : (0 : ℝ) < q.totient := by linarith
  by_cases hx_small : x ≤ Real.exp 4
  · have hpi_le : (Nat.primeCountingMod x q b : ℝ) ≤ x := by
      rw [Nat.primeCountingMod_def]
      have hcard : ((Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ b [ZMOD (q : ℤ)])).card ≤ ⌊x⌋₊ :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg (by linarith)
    have hli_le : TauCeti.Real.logIntegral x ≤ 2 * x := by
      have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
        rw [TauCeti.Real.logIntegral_def]
        simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx2
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : (x - 2) / Real.log 2 ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
      exact h1.trans h2
    have hlip_nn : 0 ≤ Real.logIntegralPow β x := Real.logIntegralPow_nonneg β (by linarith)
    have hlip_le : Real.logIntegralPow β x ≤ 2 * x := by
      have hle_li : Real.logIntegralPow β x ≤ TauCeti.Real.logIntegral x := by
        rw [Real.logIntegralPow_def, TauCeti.Real.logIntegral_def]
        refine intervalIntegral.integral_mono_on hx2
          (intervalIntegrable_rpow_mul_inv_log' (by linarith))
          (ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt (by
            rw [Set.uIcc_of_le hx2] at ht
            exact (Real.continuousAt_log (by linarith [ht.1])).inv₀
              (Real.log_pos (by linarith [ht.1])).ne'))
          fun t ht ↦ by
            have ht1 : (1 : ℝ) ≤ t := by linarith only [ht.1]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.log_nonneg ht1))
              (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith only [hβ1]))
      exact hle_li.trans hli_le
    have hdiff_le :
        |(Nat.primeCountingMod x q b : ℝ) -
          (TauCeti.Real.logIntegral x - sgn * Real.logIntegralPow β x) / (q.totient : ℝ)| ≤
        5 * x := by
      have hdiv1 : TauCeti.Real.logIntegral x / (q.totient : ℝ) ≤ 2 * x :=
        (div_le_self hli_nn htot1).trans hli_le
      have hdiv2 : |sgn * Real.logIntegralPow β x / (q.totient : ℝ)| ≤ 2 * x := by
        rw [abs_div, abs_mul, abs_of_pos htot_pos, abs_of_nonneg hlip_nn]
        have h1 : |sgn| * Real.logIntegralPow β x ≤ 1 * (2 * x) :=
          mul_le_mul hsgn hlip_le hlip_nn zero_le_one
        exact (div_le_self (by positivity) htot1).trans (by linarith)
      have habs2 := abs_le.mp hdiv2
      have hpi_nn : (0 : ℝ) ≤ Nat.primeCountingMod x q b := Nat.cast_nonneg _
      rw [sub_div, abs_le]
      constructor <;> linarith [hpi_nn, div_nonneg hli_nn htot_pos.le]
    have hexp_ge : 1 ≤ Real.exp 2 * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hsqrt_le : Real.sqrt (Real.log x) ≤ 2 := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h4]; exact Real.sqrt_le_sqrt
          (by simpa [Real.log_exp] using Real.log_le_log (by linarith) hx_small)
      have hc_pi_1 : c_theta / 2 ≤ 1 := by linarith
      nlinarith
    have h1e : (1 : ℝ) ≤
        Real.exp 4 * (Real.exp 2 * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hexp_ge
    calc |(Nat.primeCountingMod x q b : ℝ) -
            (TauCeti.Real.logIntegral x - sgn * Real.logIntegralPow β x) / (q.totient : ℝ)|
        ≤ 5 * x := hdiff_le
      _ = (5 * x) * 1 := (mul_one _).symm
      _ ≤ (5 * x) *
            (Real.exp 4 * (Real.exp 2 * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)))) :=
          mul_le_mul_of_nonneg_left h1e (by positivity)
      _ = C_small * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ C_pi * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _
  · push Not at hx_small
    have hlogx_gt4 : 4 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hx_small
    have hexp_ge1 : (1 : ℝ) ≤ x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
        have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hlogx_pos.le] at this
      have hcexp : (c_theta / 2) * Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith
      have hx_ge : Real.exp ((c_theta / 2) * Real.sqrt (Real.log x)) ≤ x :=
        (Real.exp_le_exp.mpr hcexp).trans_eq (Real.exp_log (by linarith))
      calc (1 : ℝ) = Real.exp ((c_theta / 2) * Real.sqrt (Real.log x)) *
            Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
        _ ≤ x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) :=
            mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le
    have hx3 : 3 ≤ x := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hq_theta : (q : ℝ) ≤ Real.exp (c_theta * Real.sqrt (Real.log x)) :=
      hq_le.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
    have hexp_theta : Real.exp (-c_theta * Real.sqrt (Real.log x)) ≤
        Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hterm1 :
        |(Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)) / Real.log x| ≤
        C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      rw [abs_div, abs_of_pos hlogx_pos]
      calc |Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)| / Real.log x
          ≤ |Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)| :=
            div_le_self (abs_nonneg _) (by linarith)
        _ ≤ C_theta * x * Real.exp (-c_theta * Real.sqrt (Real.log x)) := htheta_bd x hx3 hq_theta
        _ ≤ C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) :=
            mul_le_mul_of_nonneg_left hexp_theta (by positivity)
    have hterm2 : |(2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))) / (q.totient : ℝ)| ≤
        10 * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2_le : 2 / Real.log 2 ≤ 4 :=
        (div_le_div₀ (by norm_num) le_rfl (by norm_num) hlog2_lo).trans_eq (by norm_num)
      have h2β : (2 : ℝ) ^ β ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2)
      have hden : (3 / 8 : ℝ) ≤ β * Real.log 2 := by nlinarith
      have h2_bd : |sgn * (2 ^ β / (β * Real.log 2))| ≤ 6 := by
        have hpos : 0 < 2 ^ β / (β * Real.log 2) :=
          div_pos (Real.rpow_pos_of_pos zero_lt_two β)
            (mul_pos (by linarith only [hβ34]) (Real.log_pos one_lt_two))
        rw [abs_mul, abs_of_pos hpos]
        have hdiv : 2 ^ β / (β * Real.log 2) ≤ 6 :=
          (div_le_div₀ (by norm_num) h2β (by norm_num) hden).trans (by norm_num)
        exact (mul_le_mul hsgn hdiv hpos.le zero_le_one).trans_eq (one_mul _)
      have hnum : |2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))| ≤ 10 := by
        have h2_nn : 0 ≤ 2 / Real.log 2 := by positivity
        rw [abs_le]; constructor <;> linarith [abs_le.mp h2_bd, h2_nn]
      rw [abs_div, abs_of_pos htot_pos]
      have h1 : |2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))| / q.totient ≤ 10 :=
        (div_le_self (abs_nonneg _) htot1).trans hnum
      calc |2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))| / (q.totient : ℝ) ≤ 10 := h1
        _ = 10 * 1 := (mul_one 10).symm
        _ ≤ 10 * (x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by norm_num)
        _ = 10 * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by ring
    have hsqrt2 : 2 ≤ Real.sqrt x := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]; exact Real.sqrt_le_sqrt (by linarith [hx_small, Real.add_one_le_exp (4 : ℝ)])
    have hsqrtx_le : Real.sqrt x ≤ x := (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
    let g : ℝ → ℝ := fun t ↦
      (Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / (q.totient : ℝ)) /
        (t * Real.log t ^ 2)
    have hg_int : IntervalIntegrable g volume 2 x := by
      have hint1 := intervalIntegrable_thetaIntMod_div_id_mul_log_sq hx2 q b
      have hint2 : IntervalIntegrable (fun t ↦ (Real.log t ^ 2)⁻¹ / (q.totient : ℝ)) volume 2 x :=
        (TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).div_const _
      have hint3 : IntervalIntegrable
          (fun t ↦ (sgn * β⁻¹ / (q.totient : ℝ)) * (t ^ (β - 1) / Real.log t ^ 2)) volume 2 x :=
        (intervalIntegrable_rpow_div_log_sq' (by linarith)).const_mul _
      refine ((hint1.sub hint2).add hint3).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hx2] at ht
      have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := ht_pos.ne'; have htot0 : (q.totient : ℝ) ≠ 0 := by positivity
      have hpow : t ^ (β - 1) = t ^ β / t := by
        rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]
      dsimp only [g]; rw [hpow]; field_simp [ht0, htot0, (by linarith : β ≠ 0)]; ring
    have hsplit : ∫ t in (2 : ℝ)..x, g t =
        (∫ t in (2 : ℝ)..Real.sqrt x, g t) + ∫ t in Real.sqrt x..x, g t := by
      have hmem_s : Real.sqrt x ∈ Set.uIcc (2 : ℝ) x := by
        rw [Set.uIcc_of_le hx2]; exact ⟨hsqrt2, hsqrtx_le⟩
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (Set.uIcc_subset_uIcc_left hmem_s))
        (hg_int.mono_set (Set.uIcc_subset_uIcc_right hmem_s))).symm
    have hterm3 : |∫ t in (2 : ℝ)..Real.sqrt x, g t| ≤
        10 * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      have hint_w : IntervalIntegrable (fun t : ℝ ↦ (5 * Real.sqrt x) * (t * Real.log t ^ 2)⁻¹)
          volume 2 (Real.sqrt x) :=
        (ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt (by
          rw [Set.uIcc_of_le hsqrt2] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
          exact (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
            (mul_ne_zero ht0 hlog2))).const_mul _
      have hmono : ‖∫ t in (2 : ℝ)..Real.sqrt x, g t‖ ≤
          ∫ t in (2 : ℝ)..Real.sqrt x, (5 * Real.sqrt x) * (t * Real.log t ^ 2)⁻¹ :=
        intervalIntegral.norm_integral_le_of_norm_le hsqrt2
          (ae_of_all _ fun t ht ↦ by
            have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
            have hden_pos : 0 < t * Real.log t ^ 2 :=
              mul_pos ht_pos (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
            have hth_nn : 0 ≤ Chebyshev.thetaIntMod t q b := by
              rw [Chebyshev.thetaIntMod_def]
              exact Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
            have hth_le : Chebyshev.thetaIntMod t q b ≤ 2 * Real.sqrt x :=
              (thetaIntMod_le_two_mul ht_pos.le q b).trans (by linarith [ht.2])
            have htβ_nn : 0 ≤ t ^ β := Real.rpow_nonneg ht_pos.le β
            have htβ_le : t ^ β ≤ Real.sqrt x :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hβ1).trans
                (by simpa using ht.2)
            have hnum : |Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / q.totient| ≤
                5 * Real.sqrt x := by
              have h1 : |sgn * (t ^ β / β) / q.totient| ≤ (4 / 3) * Real.sqrt x := by
                rw [abs_div, abs_mul, abs_of_nonneg (div_nonneg htβ_nn (by linarith)),
                  abs_of_pos htot_pos]
                have hdiv1 : |sgn| * (t ^ β / β) / q.totient ≤ |sgn| * (t ^ β / β) :=
                  div_le_self (by positivity) htot1
                have hβ43 : (1 : ℝ) ≤ (4 / 3 : ℝ) * β := by linarith
                have hdiv2 : t ^ β / β ≤ (4 / 3) * Real.sqrt x := by
                  rw [div_le_iff₀ (by linarith)]
                  calc t ^ β ≤ Real.sqrt x := htβ_le
                    _ = 1 * Real.sqrt x := (one_mul _).symm
                    _ ≤ ((4 / 3 : ℝ) * β) * Real.sqrt x :=
                        mul_le_mul_of_nonneg_right hβ43 (Real.sqrt_nonneg x)
                    _ = (4 / 3) * Real.sqrt x * β := by ring
                calc |sgn| * (t ^ β / β) / (q.totient : ℝ) ≤ |sgn| * (t ^ β / β) := hdiv1
                  _ ≤ 1 * ((4 / 3) * Real.sqrt x) :=
                      mul_le_mul hsgn hdiv2 (by positivity) zero_le_one
                  _ = (4 / 3) * Real.sqrt x := one_mul _
              have hdiv_nn : 0 ≤ t / (q.totient : ℝ) := div_nonneg ht_pos.le htot_pos.le
              have hdiv_t : t / (q.totient : ℝ) ≤ t := div_le_self ht_pos.le htot1
              have habs1 := abs_le.mp h1
              rw [sub_div, abs_le]; constructor <;> linarith [ht.2, Real.sqrt_nonneg x]
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden_pos.le)).trans_eq (by ring))
          hint_w
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hmono
      have hint2 := intervalIntegral_inv_mul_log_sq_le hsqrt2
      have h5_le : (5 * Real.sqrt x) * ∫ t in (2 : ℝ)..Real.sqrt x, (t * Real.log t ^ 2)⁻¹ ≤
          10 * Real.sqrt x := (mul_le_mul_of_nonneg_left hint2 (by positivity)).trans_eq (by ring)
      have hsqrtx_exp : Real.sqrt x ≤ x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
        have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith),
            show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
            Real.exp_add, Real.exp_log (by linarith)]
        rw [hsqrt_x]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
          have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq hlogx_pos.le] at this
        have h1 : (c_theta / 2) * Real.sqrt (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x :=
          mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by norm_num)
        linarith
      exact (hmono.trans h5_le).trans
        ((mul_le_mul_of_nonneg_left hsqrtx_exp (by norm_num)).trans_eq (by ring))
    have hterm4 : |∫ t in Real.sqrt x..x, g t| ≤
        C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
      have hlog_sqrt : 2 < Real.log (Real.sqrt x) := by rw [Real.log_sqrt (by linarith)]; linarith
      have hexp2 : Real.exp 2 < Real.sqrt x :=
        (Real.exp_lt_exp.mpr hlog_sqrt).trans_eq (Real.exp_log (by positivity))
      have hmono : ‖∫ t in Real.sqrt x..x, g t‖ ≤
          (C_theta * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) * |x - Real.sqrt x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hsqrtx_le] at ht
          have ht_pos : (0 : ℝ) < t := by linarith [Real.exp_pos 2, ht.1]
          have ht3 : 3 ≤ t := by linarith [Real.add_one_le_exp (2 : ℝ), ht.1]
          have hlogt_ge : Real.log x / 2 ≤ Real.log t := by
            rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log (by linarith) ht.1.le
          have hlogt2 : 2 ≤ Real.log t := by linarith
          have hsqrt_t : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log t) := by
            have h2 := Real.sqrt_le_sqrt (by linarith : Real.log x / 4 ≤ Real.log t)
            rwa [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
          have hq_t : (q : ℝ) ≤ Real.exp (c_theta * Real.sqrt (Real.log t)) :=
            hq_le.trans (Real.exp_le_exp.mpr (by
              have h1 : (c_theta / 2) * Real.sqrt (Real.log x) =
                  c_theta * (Real.sqrt (Real.log x) / 2) := by ring
              rw [h1]; exact mul_le_mul_of_nonneg_left hsqrt_t hc_theta_pos.le))
          have hexp_t : Real.exp (-c_theta * Real.sqrt (Real.log t)) ≤
              Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) :=
            Real.exp_le_exp.mpr (by
              have h1 : c_theta * (Real.sqrt (Real.log x) / 2) ≤ c_theta * Real.sqrt (Real.log t) :=
                mul_le_mul_of_nonneg_left hsqrt_t hc_theta_pos.le
              linarith)
          have hnum_t : |Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / q.totient| ≤
              C_theta * t * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) :=
            (htheta_bd t ht3 hq_t).trans (mul_le_mul_of_nonneg_left hexp_t (by positivity))
          have hden : t ≤ t * Real.log t ^ 2 := le_mul_of_one_le_right ht_pos.le (by nlinarith)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (pow_pos (by linarith) 2))]
          calc |Chebyshev.thetaIntMod t q b - (t - sgn * (t ^ β / β)) / q.totient| /
                (t * Real.log t ^ 2)
              ≤ (C_theta * t * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) /
                  (t * Real.log t ^ 2) := div_le_div_of_nonneg_right hnum_t (by positivity)
            _ ≤ (C_theta * t * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) / t :=
                div_le_div_of_nonneg_left (by positivity) ht_pos hden
            _ = C_theta * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by
                field_simp [ht_pos.ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsqrtx_le)] at hmono
      have hlen : x - Real.sqrt x ≤ x := by linarith [Real.sqrt_nonneg x]
      calc |∫ t in Real.sqrt x..x, g t|
          ≤ C_theta * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) * (x - Real.sqrt x) :=
            hmono
        _ ≤ C_theta * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) * x :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by ring
    rw [primeCountingMod_unified_sub_eq hx2 (by linarith) hq b, hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
      ((abs_add_le _ _).trans (add_le_add hterm3 hterm4)))
    have hcb : 2 * C_theta + 20 ≤ C_pi := le_max_right _ _
    have hsum_le : C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) +
        10 * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) +
        (10 * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) +
          C_theta * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) =
        (2 * C_theta + 20) * (x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) := by ring
    calc |(Chebyshev.thetaIntMod x q b - (x - sgn * (x ^ β / β)) / (q.totient : ℝ)) / Real.log x +
            (2 / Real.log 2 - sgn * (2 ^ β / (β * Real.log 2))) / (q.totient : ℝ) +
            ((∫ t in (2 : ℝ)..Real.sqrt x, g t) + ∫ t in Real.sqrt x..x, g t)|
        ≤ (2 * C_theta + 20) * (x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) :=
          htri.trans_eq hsum_le
      _ ≤ C_pi * (x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_right hcb (by positivity)
      _ = C_pi * x * Real.exp (-(c_theta / 2) * Real.sqrt (Real.log x)) := by ring

/-- **Landau–Page prime-counting asymptotic in arithmetic progressions**
(Montgomery–Vaughan, *Multiplicative Number Theory I*, Corollary 11.20): there exist absolute
constants `c₀, c₁, C > 0` with `c₀ ≤ 1 / 40` such that for every modulus `q ≥ 1` and residue `b`
coprime to `q`:
1. at most one nonprincipal character `χ` modulo `q` has a real zero
   `β ∈ [1 - c₀ / (log q + 2), 1)`, and any such `χ` is quadratic and `β` is unique and simple;
2. if no nonprincipal character modulo `q` has a real zero in `[1 - c₀ / (log q + 2), 1)`, then
   `|(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / q.totient| ≤
     C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))`
   for all `x ≥ 2` with `(q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x))`;
3. if a nonprincipal character `χ` modulo `q` has a real zero `β ∈ [1 - c₀ / (log q + 2), 1)`,
   then
   `|(Nat.primeCountingMod x q b : ℝ) -
       (TauCeti.Real.logIntegral x - (χ (b : ZMod q)).re * Real.logIntegralPow β x) /
         q.totient| ≤ C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))`
   for all `x ≥ 2` with `(q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x))`. -/
theorem Nat.exists_primeCountingMod_landauPage :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              |(Nat.primeCountingMod x q b : ℝ) - (TauCeti.Real.logIntegral x -
                  (χ (b : ZMod q)).re * Real.logIntegralPow β x) / (q.totient : ℝ)| ≤
                C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, c_th, C_th, hc₀, hc₀_40, hc_th, hc_th_le, hC_th, hLP, hno_th, hzero_th⟩ :=
    thetaIntMod_exp_bound_with_rate
  refine ⟨c₀, c_th / 2, max (5 * Real.exp 4 * Real.exp 2) (2 * C_th + 20),
    hc₀, hc₀_40, by positivity, lt_max_of_lt_left (by positivity), hLP, ?_, ?_⟩
  · intro q _ b hb x hx2 hq_le hno
    simpa using primeCountingMod_unified_bound hc_th hc_th_le hC_th q b (NeZero.pos q) 1 0
      (by norm_num) le_rfl (by norm_num)
      (fun t ht3 hqt ↦ by simpa using hno_th q b hb t ht3 hqt hno) hx2 hq_le
  · intro q _ b hb χ hχ β hβ_lo hβ_lt hLβ x hx2 hq_le
    have hβ34 : (3 / 4 : ℝ) ≤ β := by
      have : c₀ / (Real.log q + 2) ≤ 1 / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.log_nonneg (by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q)]
      linarith
    have hsgn : |(χ (b : ZMod q)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    exact primeCountingMod_unified_bound hc_th hc_th_le hC_th q b (NeZero.pos q)
      β (χ (b : ZMod q)).re hβ34 hβ_lt.le hsgn
      (fun t ht3 hqt ↦ hzero_th q b hb χ hχ β hβ_lo hβ_lt hLβ t ht3 hqt) hx2 hq_le

/-- Complex-norm companion to `Nat.exists_primeCountingMod_landauPage`: since the exceptional
character `χ` is quadratic, `(χ (b : ZMod q)).re = χ (b : ZMod q)` for `(b, q) = 1`. -/
theorem Nat.exists_primeCountingMod_landauPage_complex :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (b : ℤ), IsCoprime b (q : ℤ) →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              ‖(Nat.primeCountingMod x q b : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
                  χ (b : ZMod q) * (Real.logIntegralPow β x : ℂ)) / (q.totient : ℂ)‖ ≤
                C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, hC, hLP, hno, hzero⟩ :=
    Nat.exists_primeCountingMod_landauPage
  refine ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, hC, hLP, hno,
    fun q _ b hb χ hχ β hβ_lo hβ_lt hLβ x hx2 hq ↦ ?_⟩
  obtain ⟨hquad, _⟩ := hLP q χ hχ β hβ_lo hβ_lt hLβ
  have ha_unit : IsUnit (b : ZMod q) := isUnit_zmod_of_isCoprime hb
  have hre_eq : ((χ (b : ZMod q)).re : ℂ) = χ (b : ZMod q) := by
    rcases hquad (b : ZMod q) with h | h | h
    · exact absurd h (ha_unit.map χ).ne_zero
    · simp [h]
    · simp [h]
  let diff_r : ℝ := (Nat.primeCountingMod x q b : ℝ) -
    (TauCeti.Real.logIntegral x - (χ (b : ZMod q)).re * Real.logIntegralPow β x) / (q.totient : ℝ)
  have hcast : (diff_r : ℂ) = (Nat.primeCountingMod x q b : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
      χ (b : ZMod q) * (Real.logIntegralPow β x : ℂ)) / (q.totient : ℂ) := by
    dsimp only [diff_r]; push_cast; rw [hre_eq]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  exact hzero q b hb χ hχ β hβ_lo hβ_lt hLβ x hx2 hq

end ThetaAndPrimeCountingLandauPage
