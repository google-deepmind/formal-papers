module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaIntervalBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzGaussianSmoothing
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpCharFun

/-!
# Certified Subinterval Quadrature for Shevtsova's Berry–Esseen Error Integral

This module defines `evalI1I3Step` and `evalI1I3Loop` for the small-frequency characteristic
function error (`I₁`) and smoothing residual (`I₃`) over partitioned `t`-subintervals, and
proves their soundness under standard Lean axioms (`evalI1I3Step_sound`, `evalI1I3Loop_sound`).

## Main definitions

* `evalI1I3Step`: single-subinterval fixed-point accumulator for the `I₁ / ε` and
  `t`-coordinate `I₃` bounds on `[sc ta, sc tb]`.
* `evalI1I3Loop`: recursive `16`-subinterval partition accumulator over `[0, sc tCap]`.

## Main results

* `evalI1I3Step_sound`: certified upper bounds on the low-frequency `I₁` and `I₃` integrals
  over `(min (sc ta) (T * u₀), min (sc tb) (T * u₀))`.
* `evalI1I3Loop_sound`: inductive `16`-step partition bound for `evalI1I3Loop` over
  `(0, min (sc ((tCap * k) / 16)) (T * u₀))` for `k ≤ 16`.

## References

* H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
  domain*, Scand. Actuar. J. 1972(2), 138–154.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711, DOI `10.1137/s0040585x97985716`.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381, DOI `10.1134/s1064562414030338`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-- Single-subinterval accumulator for `(I₁ / ε, I₃ / (1 / T))` in `t`-coordinates on
`[ta/S, tb/S]`. -/
@[expose] def evalI1I3Step (nMin : ℕ) (isFixedN : Bool)
    (tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo : ℕ)
    (ta tb : ℕ) : ℕ × ℕ :=
  let uLo := divLo ta tHi
  let uHi := min (divHi tb tLo) u0S
  let uk := uKHiOn uLo uHi
  let kd := kDiffHi uLo uHi
  let i3 := mulHi kd (intExpNegHalfSqHi ta tb)
  let intGt2 := intT2ExpNegASqHi agLo ta tb
  let intGt3 := intT3ExpNegASqHi agLo ta tb
  let tauTb := min (mulHi tauHi tb) (mulHi twoPiHi u0S)
  let pen1 := mulHi 198340 tauTb
  let aPhi1 := if pen1 < fpScale then mulLo agLo (fpScale - pen1) else 0
  let aPhiLo :=
    if tb ≤ mulLo 1414213 snLo then
      let pen2 := (mulHi epsHi tb + 2) / 3
      if pen2 < fpScale then max aPhi1 (mulLo agLo (fpScale - pen2)) else aPhi1
    else aPhi1
  let intPhiT2Base := intT2ExpNegASqHi aPhiLo ta tb
  let intPhiT3Base := intT3ExpNegASqHi aPhiLo ta tb
  let (intPhiT2, intPhiT3) :=
    if isFixedN ∧ 1 < nMin ∧ 0 < snLo then
      let sLo := divLo ta snHi
      let sHi := divHi tb snLo
      let rRad := radModHi sLo sHi b1Hi b3m1Hi
      if rRad < fpScale then
        let rPow := powHi rRad (nMin - 1)
        (min intPhiT2Base (mulHi rPow (intT2ExpNegASqHi 0 ta tb)),
          min intPhiT3Base (mulHi rPow (intT3ExpNegASqHi 0 ta tb)))
      else (intPhiT2Base, intPhiT3Base)
    else (intPhiT2Base, intPhiT3Base)
  let sumT2 := intPhiT2 + intGt2
  let sumT3 := intPhiT3 + intGt3
  let hArg := mulHi 750000 (mulHi invB3SnHi tb)
  let hyp := (mulHi (fastSqrtHi (fpScale + mulHi hArg hArg)) sumT2 + 11) / 12
  let rad :=
    (mulHi radFacHi sumT2 + 11) / 12 + (mulHi invB3SnHi sumT3 + 23) / 24
  (mulHi uk (min hyp rad), i3)

/-- Recursive partition sum of `(I₁ / ε, I₃ / (1 / T))` over `16` equal subintervals of
`[0, tCap]`. -/
@[expose] def evalI1I3Loop (nMin : ℕ) (isFixedN : Bool)
    (tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo tCap : ℕ) :
    ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo tCap k
    let ta := (tCap * k) / 16
    let tb := (tCap * (k + 1)) / 16
    let cur := evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo ta tb
    (prev.1 + cur.1, prev.2 + cur.2)

private lemma norm_charFun_sub_exp_tele_step {μ ν : Measure ℝ} {nMin n : ℕ} {isFixedN : Bool}
    (hn : if isFixedN then n = nMin else nMin ≤ n) (hnMin : 1 ≤ nMin)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n) (t : ℝ) :
    ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      ((n : ℝ) / 2) *
        (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) *
        ‖charFun μ (t / Real.sqrt (n : ℝ)) -
          Complex.exp (-(((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 / 2))‖ := by
  have hn_pos : 1 ≤ n := by split_ifs at hn <;> omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set s : ℝ := t / Real.sqrt (n : ℝ)
  have hwn : Complex.exp (-((s : ℂ) ^ 2 / 2)) ^ n = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_natCast_mul]; congr 1
    have hsq : (s : ℂ) ^ 2 = (t : ℂ) ^ 2 / (n : ℂ) := by
      dsimp only [s]; push_cast; rw [div_pow]
      have : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
        exact_mod_cast Real.sq_sqrt hnR_pos.le
      rw [this]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hnR_pos.ne'
    rw [hsq]; field_simp [hn_ne]
  have hnw : ‖Complex.exp (-((s : ℂ) ^ 2 / 2))‖ = Real.exp (-(s ^ 2 / 2)) := by
    rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [hcf t, ← hwn, ← hnw]
  exact norm_pow_sub_pow_le_am (charFun μ s) (Complex.exp (-((s : ℂ) ^ 2 / 2))) hn_pos

private lemma evalI1I3_decay_sound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n tauHi u0S snLo epsHi agLo ta tb : ℕ} {τ T ε u₀ : ℝ}
    (hn_pos : 0 < n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (htau_hi : τ ≤ sc tauHi) (hu0_le : u₀ ≤ sc u0S)
    (hsnLo : sc snLo ≤ Real.sqrt (n : ℝ)) (hepsHi : ε ≤ sc epsHi)
    (hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ))) :
    let tauTb := min (mulHi tauHi tb) (mulHi twoPiHi u0S)
    let pen1 := mulHi 198340 tauTb
    let aPhi1 := if pen1 < fpScale then mulLo agLo (fpScale - pen1) else 0
    let aPhiLo :=
      if tb ≤ mulLo 1414213 snLo then
        let pen2 := (mulHi epsHi tb + 2) / 3
        if pen2 < fpScale then max aPhi1 (mulLo agLo (fpScale - pen2)) else aPhi1
      else aPhi1
    ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) (min (sc tb) (T * u₀)) →
      ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ Real.exp (-(sc aPhiLo * t ^ 2)) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hτ_pos : 0 < τ := by rw [← hτ_rel]; exact div_pos (by linarith) hsqn_pos
  have hT_pos : 0 < T := by rw [← hT_rel]; exact div_pos (by linarith [Real.pi_pos]) hτ_pos
  have hnm1_nn : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) :=
    div_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_pos]) (by positivity)
  intro tauTb pen1 aPhi1 aPhiLo t ht
  have ht_pos : 0 < t := (sc_nonneg ta).trans_lt ht.1
  have ht_lt_tb : t < sc tb := ht.2.trans_le (min_le_left _ _)
  have ht_lt_Tu0 : t < T * u₀ := ht.2.trans_le (min_le_right _ _)
  have hu0_pos : 0 < u₀ := by
    have : 0 < T * u₀ := ht_pos.trans ht_lt_Tu0
    exact pos_of_mul_pos_right this hT_pos.le
  set s := t / Real.sqrt (n : ℝ)
  have hs0 : 0 ≤ s := div_nonneg ht_pos.le hsqn_pos.le
  have hexp_a1 : ‖charFun μ s‖ ^ (n - 1) ≤ Real.exp (-(sc aPhi1 * t ^ 2)) := by
    dsimp only [aPhi1]
    split_ifs with hpen1
    · have hτt_le : τ * t ≤ sc tauTb := by
        rw [sc_min]
        refine le_min ((mul_le_mul htau_hi ht_lt_tb.le ht_pos.le (sc_nonneg tauHi)).trans
          (le_mulHi _ _)) ?_
        have h2pu : τ * t ≤ 2 * Real.pi * u₀ := by
          have : τ * (T * u₀) = 2 * Real.pi * u₀ := by
            rw [← hT_rel]; field_simp [hτ_pos.ne']
          linarith [mul_le_mul_of_nonneg_left ht_lt_Tu0.le hτ_pos.le]
        exact h2pu.trans ((mul_le_mul twoPi_lt_twoPiHi.le hu0_le hu0_pos.le
          (sc_nonneg twoPiHi)).trans (le_mulHi _ _))
      have hcf_cstar := norm_charFun_sq_le_cstar hint hmean hvar hs0
      have hcstar_eq : 2 * (9917 / 100000 : ℝ) * (β3 + 1) * s ^ 3 =
          (19834 / 100000 : ℝ) * (τ * t) * s ^ 2 := by
        dsimp [s]; rw [← hτ_rel]
        field_simp [hsqn_pos.ne']; ring
      have hpen1_ge : (19834 / 100000 : ℝ) * (τ * t) ≤ sc pen1 := by
        have h198 : (19834 / 100000 : ℝ) = sc 198340 := by norm_num [sc_eq_div]
        rw [h198]
        exact (mul_le_mul_of_nonneg_left hτt_le (sc_nonneg _)).trans (le_mulHi _ _)
      have hsq_le : ‖charFun μ s‖ ^ 2 ≤ Real.exp (-(s ^ 2 * (1 - sc pen1))) := by
        have h1 : ‖charFun μ s‖ ^ 2 ≤ 1 - s ^ 2 * (1 - sc pen1) := by
          rw [hcstar_eq] at hcf_cstar
          nlinarith [sq_nonneg s]
        exact h1.trans (by linarith [Real.add_one_le_exp (-(s ^ 2 * (1 - sc pen1)))])
      have h1 : ‖charFun μ s‖ ≤ Real.exp (-(s ^ 2 * (1 - sc pen1) / 2)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (by rw [← Real.exp_half]; congr 1; ring)
      have hpow : ‖charFun μ s‖ ^ (n - 1) ≤
          Real.exp (-(((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - sc pen1) * t ^ 2)) := by
        have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        calc ‖charFun μ s‖ ^ (n - 1)
            ≤ Real.exp (-(s ^ 2 * (1 - sc pen1) / 2)) ^ (n - 1) :=
              pow_le_pow_left₀ (norm_nonneg _) h1 (n - 1)
          _ = Real.exp (-(((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - sc pen1) * t ^ 2)) := by
            rw [← Real.exp_natCast_mul, hnm1]; congr 1
            dsimp [s]; rw [div_pow, Real.sq_sqrt hnR_pos.le]; field_simp [hnR_pos.ne']
      have hag_mul : sc (mulLo agLo (fpScale - pen1)) ≤
          ((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - sc pen1) := by
        have hsub : sc (fpScale - pen1) = 1 - sc pen1 := by rw [sc_sub hpen1.le, sc_fpScale]
        refine (mulLo_le _ _).trans ?_
        rw [hsub]
        exact mul_le_mul hagLo le_rfl (by rw [← hsub]; exact sc_nonneg _) hnm1_nn
      exact hpow.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
    · rw [sc_zero, zero_mul, neg_zero, Real.exp_zero]
      exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  dsimp only [aPhiLo]
  split_ifs with htb_sq hpen2
  · have hs_le_rt2 : |s| ≤ Real.sqrt 2 := by
      rw [abs_of_nonneg hs0]
      have htb_le : t ≤ sc (mulLo 1414213 snLo) := ht_lt_tb.le.trans (sc_mono htb_sq)
      have htb_le2 : t ≤ (1414213 / 1000000 : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : (1414213 / 1000000 : ℝ) = sc 1414213 := by norm_num [sc_eq_div]
        exact htb_le.trans ((mulLo_le 1414213 snLo).trans
          (by rw [h1]; exact mul_le_mul_of_nonneg_left hsnLo (sc_nonneg 1414213)))
      have hs_le : s ≤ 1414213 / 1000000 := (div_le_iff₀ hsqn_pos).mpr htb_le2
      exact hs_le.trans (Real.le_sqrt_of_sq_le (by norm_num))
    have hcf_rt2 := norm_charFun_le_exp_of_abs_le_sqrt_two hint hmean hvar hs_le_rt2
    rw [abs_of_nonneg hs0] at hcf_rt2
    have hpen2_ge : (1 / 3 : ℝ) * β3 * s ≤ sc ((mulHi epsHi tb + 2) / 3) := by
      have heps_t : β3 * s = ε * t := by
        dsimp [s]; rw [← hε_rel]; field_simp [hsqn_pos.ne']
      have hmul : ε * t ≤ sc (mulHi epsHi tb) :=
        (mul_le_mul hepsHi ht_lt_tb.le ht_pos.le (sc_nonneg epsHi)).trans (le_mulHi _ _)
      have hdiv := sc_div_le_nat_ceil (mulHi epsHi tb) 3 (by norm_num)
      rw [show mulHi epsHi tb + 3 - 1 = mulHi epsHi tb + 2 by omega] at hdiv
      have hdiv' : sc (mulHi epsHi tb) / 3 ≤ sc ((mulHi epsHi tb + 2) / 3) := by
        simpa using hdiv
      linarith [hdiv']
    have h1_le : ‖charFun μ s‖ ≤
        Real.exp (-((1 / 2 : ℝ) * (1 - sc ((mulHi epsHi tb + 2) / 3)) * s ^ 2)) := by
      refine hcf_rt2.trans (Real.exp_le_exp.mpr ?_)
      have hid : -(s ^ 2 / 2) + (1 / 6 : ℝ) * β3 * s ^ 3 =
          -((1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) * β3 * s) * s ^ 2) := by ring
      rw [hid]; nlinarith [sq_nonneg s]
    have hpow : ‖charFun μ s‖ ^ (n - 1) ≤ Real.exp (-(sc (mulLo agLo (fpScale -
        (mulHi epsHi tb + 2) / 3)) * t ^ 2)) := by
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1 : ‖charFun μ s‖ ^ (n - 1) ≤
          Real.exp (-(((n : ℝ) - 1) / (2 * (n : ℝ)) *
            (1 - sc ((mulHi epsHi tb + 2) / 3)) * t ^ 2)) := by
        calc ‖charFun μ s‖ ^ (n - 1)
            ≤ Real.exp (-((1 / 2 : ℝ) * (1 - sc ((mulHi epsHi tb + 2) / 3)) * s ^ 2)) ^
                (n - 1) := pow_le_pow_left₀ (norm_nonneg _) h1_le (n - 1)
          _ = Real.exp (-(((n : ℝ) - 1) / (2 * (n : ℝ)) *
                (1 - sc ((mulHi epsHi tb + 2) / 3)) * t ^ 2)) := by
            rw [← Real.exp_natCast_mul, hnm1]; congr 1
            dsimp [s]; rw [div_pow, Real.sq_sqrt hnR_pos.le]; field_simp [hnR_pos.ne']
      have hsub : sc (fpScale - (mulHi epsHi tb + 2) / 3) =
          1 - sc ((mulHi epsHi tb + 2) / 3) := by rw [sc_sub hpen2.le, sc_fpScale]
      have hag_mul : sc (mulLo agLo (fpScale - (mulHi epsHi tb + 2) / 3)) ≤
          ((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - sc ((mulHi epsHi tb + 2) / 3)) := by
        refine (mulLo_le _ _).trans ?_
        rw [hsub]
        exact mul_le_mul hagLo le_rfl (by rw [← hsub]; exact sc_nonneg _) hnm1_nn
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
    rw [sc_max]
    rcases le_total (sc aPhi1) (sc (mulLo agLo (fpScale - (mulHi epsHi tb + 2) / 3))) with
      hm | hm
    · rw [max_eq_right hm]; exact hpow
    · rw [max_eq_left hm]; exact hexp_a1
  · exact hexp_a1
  · exact hexp_a1

private lemma evalI1_hyp_step {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {nMin n u0S tLo tHi invB3SnHi ta tb sumT2 : ℕ}
    {isFixedN : Bool} {T ε u₀ : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hT_pos : 0 < T) (hε_pos : 0 < ε)
    (hu_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) (min (sc tb) (T * u₀)) →
      0 < t / T ∧ t / T < 1 ∧ sc (divLo ta tHi) ≤ t / T ∧
        t / T ≤ sc (min (divHi tb tLo) u0S))
    (hI1_int : IntegrableOn (fun t : ℝ ↦ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
      ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
      (Set.Ioo (sc ta) (min (sc tb) (T * u₀))))
    (hsumT2_int : IntegrableOn (fun t : ℝ ↦
      t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
      (Set.Ioo (sc ta) (min (sc tb) (T * u₀))))
    (hsumT2 : ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤ sc sumT2) :
    let uLo := divLo ta tHi
    let uHi := min (divHi tb tLo) u0S
    let uk := uKHiOn uLo uHi
    let hArg := mulHi 750000 (mulHi invB3SnHi tb)
    let hyp := (mulHi (fastSqrtHi (fpScale + mulHi hArg hArg)) sumT2 + 11) / 12
    ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ sc uk * sc hyp * ε := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  intro uLo uHi uk hArg hyp
  set rtFac := fastSqrtHi (fpScale + mulHi hArg hArg)
  have h1 := setIntegral_mono_on hI1_int ((hsumT2_int.const_mul (sc uk * (sc rtFac / 12) * ε)))
    measurableSet_Ioo fun t ht ↦ by
      rcases hu_mem ht with ⟨hu0, hu1, huLo, huHi⟩
      have ht0 : 0 ≤ t := (sc_nonneg ta).trans ht.1.le
      have htb : t ≤ sc tb := ht.2.le.trans (min_le_left _ _)
      have hs0 : 0 ≤ t / Real.sqrt (n : ℝ) := div_nonneg ht0 hsqn_pos.le
      have hK := mul_norm_prawitzComplexWeight_le_uKHiOn hu0 hu1 huLo huHi
      have htele := norm_charFun_sub_exp_tele_step hn hnMin hcf t
      have hstep := norm_charFun_sub_exp_le_hypot hint hmean hvar hs0
      have harg_le : (3 / 4 : ℝ) * (t / Real.sqrt (n : ℝ)) / β3 ≤ sc hArg := by
        have h1 : (3 / 4 : ℝ) * (t / Real.sqrt (n : ℝ)) / β3 =
            (75 / 100 : ℝ) * ((1 / (β3 * Real.sqrt (n : ℝ))) * t) := by ring
        have h2 : (1 / (β3 * Real.sqrt (n : ℝ))) * t ≤ sc (mulHi invB3SnHi tb) :=
          (mul_le_mul hinvB3Sn htb ht0 (sc_nonneg invB3SnHi)).trans (le_mulHi _ _)
        have h75 : (75 / 100 : ℝ) = sc 750000 := by norm_num [sc_eq_div]
        rw [h1, h75]
        exact (mul_le_mul_of_nonneg_left h2 (sc_nonneg _)).trans (le_mulHi _ _)
      have hrt_le : Real.sqrt (((1 / 6 : ℝ) * β3 * (t / Real.sqrt (n : ℝ)) ^ 3) ^ 2 +
          ((t / Real.sqrt (n : ℝ)) ^ 4 / 8) ^ 2) ≤
          (1 / 6 : ℝ) * β3 * (t / Real.sqrt (n : ℝ)) ^ 3 * sc rtFac := by
        have hid : ((1 / 6 : ℝ) * β3 * (t / Real.sqrt (n : ℝ)) ^ 3) ^ 2 +
            ((t / Real.sqrt (n : ℝ)) ^ 4 / 8) ^ 2 =
            ((1 / 6 : ℝ) * β3 * (t / Real.sqrt (n : ℝ)) ^ 3) ^ 2 *
              (1 + ((3 / 4 : ℝ) * (t / Real.sqrt (n : ℝ)) / β3) ^ 2) := by
          field_simp [hsqn_pos.ne', (by linarith : β3 ≠ 0)]; ring
        rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        refine mul_le_mul_of_nonneg_left (sqrt_le_fastSqrtHi ?_) (by positivity)
        rw [sc_add, sc_fpScale]
        have hsq := (pow_le_pow_left₀ (by positivity) harg_le 2).trans
          (by simpa [sq] using le_mulHi hArg hArg)
        linarith
      have hcomb : (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
          ((t / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖) *
            ((1 / 12 : ℝ) * ε * sc rtFac) *
            (t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by
        have hK_nn : 0 ≤ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ :=
          mul_nonneg (by positivity) (norm_nonneg _)
        have htele' := (mul_le_mul_of_nonneg_left (htele.trans
          (mul_le_mul_of_nonneg_left (hstep.trans hrt_le) (by positivity))) hK_nn)
        refine htele'.trans_eq ?_
        have hid2 : ((n : ℝ) / 2) * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) *
            ((1 / 6 : ℝ) * β3 * (t / Real.sqrt (n : ℝ)) ^ 3 * sc rtFac) =
            ((1 / 12 : ℝ) * ε * sc rtFac) * t ^ 3 *
              (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
                Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) := by
          rw [div_pow t _ 3, show Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) by
            rw [pow_succ, Real.sq_sqrt hnR_pos.le], ← hε_rel]
          field_simp [hnR_pos.ne', hsqn_pos.ne']; ring
        rw [hid2]; field_simp [hT_pos.ne']
      refine hcomb.trans ?_
      have h_eq : sc uk * (sc rtFac / 12) * ε *
          (t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) =
          sc uk * ((1 / 12 : ℝ) * ε * sc rtFac) *
            (t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg (by norm_num) hε_pos.le)
          (sc_nonneg rtFac))) (mul_nonneg (sq_nonneg t) (by positivity))
  rw [integral_const_mul] at h1
  have hhyp_sc : sc rtFac * sc sumT2 / 12 ≤ sc hyp := by
    have h12 := sc_div_le_nat_ceil (mulHi rtFac sumT2) 12 (by norm_num)
    rw [show mulHi rtFac sumT2 + 12 - 1 = mulHi rtFac sumT2 + 11 by omega] at h12
    have h12' : sc (mulHi rtFac sumT2) / 12 ≤ sc ((mulHi rtFac sumT2 + 11) / 12) := by
      simpa using h12
    exact (div_le_div_of_nonneg_right (le_mulHi rtFac sumT2) (by norm_num)).trans h12'
  refine h1.trans ?_
  calc sc uk * (sc rtFac / 12) * ε * ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
        t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))
      ≤ sc uk * (sc rtFac / 12) * ε * sc sumT2 :=
        mul_le_mul_of_nonneg_left hsumT2 (mul_nonneg (mul_nonneg (sc_nonneg uk)
          (div_nonneg (sc_nonneg rtFac) (by norm_num))) hε_pos.le)
    _ = sc uk * (sc rtFac * sc sumT2 / 12) * ε := by ring
    _ ≤ sc uk * sc hyp * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhyp_sc (sc_nonneg uk)) hε_pos.le

private lemma evalI1_rad_step {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {nMin n u0S tLo tHi invB3SnHi radFacHi ta tb sumT2 sumT3 : ℕ}
    {isFixedN : Bool} {T ε u₀ : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hradFac : Real.sqrt ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) *
      Real.sqrt (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ sc radFacHi)
    (hT_pos : 0 < T) (hε_pos : 0 < ε)
    (hu_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) (min (sc tb) (T * u₀)) →
      0 < t / T ∧ t / T < 1 ∧ sc (divLo ta tHi) ≤ t / T ∧
        t / T ≤ sc (min (divHi tb tLo) u0S))
    (hI1_int : IntegrableOn (fun t : ℝ ↦ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
      ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
      (Set.Ioo (sc ta) (min (sc tb) (T * u₀))))
    (hsumT2_int : IntegrableOn (fun t : ℝ ↦
      t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
      (Set.Ioo (sc ta) (min (sc tb) (T * u₀))))
    (hsumT3_int : IntegrableOn (fun t : ℝ ↦
      t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
      (Set.Ioo (sc ta) (min (sc tb) (T * u₀))))
    (hsumT2 : ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤ sc sumT2)
    (hsumT3 : ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤ sc sumT3) :
    let uLo := divLo ta tHi
    let uHi := min (divHi tb tLo) u0S
    let uk := uKHiOn uLo uHi
    let rad := (mulHi radFacHi sumT2 + 11) / 12 + (mulHi invB3SnHi sumT3 + 23) / 24
    ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ sc uk * sc rad * ε := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  intro uLo uHi uk rad
  have h1 := setIntegral_mono_on hI1_int
    ((hsumT2_int.const_mul (sc uk * (sc radFacHi / 12) * ε)).add
      (hsumT3_int.const_mul (sc uk * (sc invB3SnHi / 24) * ε)))
    measurableSet_Ioo fun t ht ↦ by
      rcases hu_mem ht with ⟨hu0, hu1, huLo, huHi⟩
      have ht0 : 0 ≤ t := (sc_nonneg ta).trans ht.1.le
      have hs0 : 0 ≤ t / Real.sqrt (n : ℝ) := div_nonneg ht0 hsqn_pos.le
      have hK := mul_norm_prawitzComplexWeight_le_uKHiOn hu0 hu1 huLo huHi
      have htele := norm_charFun_sub_exp_tele_step hn hnMin hcf t
      have hstep := norm_charFun_sub_exp_le_rademacher hint hmean hvar hs0
      have hfac_le : Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3 ≤ sc radFacHi := by
        rwa [Real.sqrt_mul (by linarith)]
      have hK_nn : 0 ≤ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ :=
        mul_nonneg (by positivity) (norm_nonneg _)
      have hcomb := (mul_le_mul_of_nonneg_left (htele.trans
        (mul_le_mul_of_nonneg_left hstep (by positivity))) hK_nn)
      have h_al : ((n : ℝ) / 2) * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) *
            ((t / Real.sqrt (n : ℝ)) ^ 3 / 6 * Real.sqrt ((β3 - 1) * (2 * β3 + 1)) +
              (t / Real.sqrt (n : ℝ)) ^ 4 / 12) =
          ((1 / 12 : ℝ) * (Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) * ε * t ^ 3 +
            (1 / 24 : ℝ) * (1 / (β3 * Real.sqrt (n : ℝ))) * ε * t ^ 4) *
            (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) := by
        have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
        have hsq3 : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [pow_succ, hsq2]
        have hsq4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
        rw [div_pow t _ 3, div_pow t _ 4, hsq3, hsq4, ← hε_rel]
        field_simp [hnR_pos.ne', hsqn_pos.ne', (by linarith : β3 ≠ 0)]
        ring_nf; rw [hsq2]
      refine hcomb.trans ?_
      rw [h_al]
      dsimp only [Pi.add_apply]
      have hmul1 : (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ((1 / 12 : ℝ) * (Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) * ε * t ^ 3 *
            (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) ≤
          sc uk * (sc radFacHi / 12) * ε *
            (t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by
        have hid : (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
            ((1 / 12 : ℝ) * (Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) * ε * t ^ 3 *
              (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
                Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) =
            ((t / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖) *
              ((Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) / 12) * ε *
              (t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
                Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by
          field_simp [hT_pos.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hK
          (div_le_div_of_nonneg_right hfac_le (by norm_num)) (by positivity) (sc_nonneg uk))
          hε_pos.le) (mul_nonneg (sq_nonneg t) (by positivity))
      have hmul2 : (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ((1 / 24 : ℝ) * (1 / (β3 * Real.sqrt (n : ℝ))) * ε * t ^ 4 *
            (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) ≤
          sc uk * (sc invB3SnHi / 24) * ε *
            (t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
              Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by
        have hid : (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
            ((1 / 24 : ℝ) * (1 / (β3 * Real.sqrt (n : ℝ))) * ε * t ^ 4 *
              (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
                Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) =
            ((t / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖) *
              ((1 / (β3 * Real.sqrt (n : ℝ))) / 24) * ε *
              (t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
                Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) := by
          field_simp [hT_pos.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hK
          (div_le_div_of_nonneg_right hinvB3Sn (by norm_num)) (by positivity) (sc_nonneg uk))
          hε_pos.le) (mul_nonneg (pow_nonneg ht0 3) (by positivity))
      linarith
  dsimp only [Pi.add_apply] at h1
  rw [integral_add (hsumT2_int.const_mul _) (hsumT3_int.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have h12 : sc radFacHi * sc sumT2 / 12 ≤ sc ((mulHi radFacHi sumT2 + 11) / 12) := by
    have hd := sc_div_le_nat_ceil (mulHi radFacHi sumT2) 12 (by norm_num)
    rw [show mulHi radFacHi sumT2 + 12 - 1 = mulHi radFacHi sumT2 + 11 by omega] at hd
    have hd' : sc (mulHi radFacHi sumT2) / 12 ≤ sc ((mulHi radFacHi sumT2 + 11) / 12) := by
      simpa using hd
    exact (div_le_div_of_nonneg_right (le_mulHi radFacHi sumT2) (by norm_num)).trans hd'
  have h24 : sc invB3SnHi * sc sumT3 / 24 ≤ sc ((mulHi invB3SnHi sumT3 + 23) / 24) := by
    have hd := sc_div_le_nat_ceil (mulHi invB3SnHi sumT3) 24 (by norm_num)
    rw [show mulHi invB3SnHi sumT3 + 24 - 1 = mulHi invB3SnHi sumT3 + 23 by omega] at hd
    have hd' : sc (mulHi invB3SnHi sumT3) / 24 ≤ sc ((mulHi invB3SnHi sumT3 + 23) / 24) := by
      simpa using hd
    exact (div_le_div_of_nonneg_right (le_mulHi invB3SnHi sumT3) (by norm_num)).trans hd'
  have hrad_sc : (sc radFacHi / 12) * sc sumT2 + (sc invB3SnHi / 24) * sc sumT3 ≤ sc rad := by
    rw [show rad = (mulHi radFacHi sumT2 + 11) / 12 + (mulHi invB3SnHi sumT3 + 23) / 24 from rfl,
      sc_add]
    linarith
  have hp1 : sc uk * (sc radFacHi / 12) * ε * ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤
      sc uk * (sc radFacHi / 12) * ε * sc sumT2 :=
    mul_le_mul_of_nonneg_left hsumT2 (mul_nonneg (mul_nonneg (sc_nonneg uk)
      (div_nonneg (sc_nonneg radFacHi) (by norm_num))) hε_pos.le)
  have hp2 : sc uk * (sc invB3SnHi / 24) * ε * ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
      t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤
      sc uk * (sc invB3SnHi / 24) * ε * sc sumT3 :=
    mul_le_mul_of_nonneg_left hsumT3 (mul_nonneg (mul_nonneg (sc_nonneg uk)
      (div_nonneg (sc_nonneg invB3SnHi) (by norm_num))) hε_pos.le)
  calc ∫ t in Set.Ioo (sc ta) (min (sc tb) (T * u₀)),
        (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ sc uk * (sc radFacHi / 12) * ε * sc sumT2 +
          sc uk * (sc invB3SnHi / 24) * ε * sc sumT3 := h1.trans (add_le_add hp1 hp2)
    _ = sc uk * ((sc radFacHi / 12) * sc sumT2 + (sc invB3SnHi / 24) * sc sumT3) * ε := by ring
    _ ≤ sc uk * sc rad * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad_sc (sc_nonneg uk)) hε_pos.le

/-- Soundness of `evalI1I3Step`: for a probability measure `μ` with zero mean, unit variance, and
finite third absolute moment `β₃ = ∫ |x| ^ 3 ∂μ`, a measure `ν` satisfying
`charFun ν t = (charFun μ (t / √n)) ^ n` (`n = nMin` if `isFixedN = true` else `nMin ≤ n`, with
`1 ≤ nMin`), parameters `τ = (β₃ + 1) / √n`, `T = 2 * π / τ`, and `ε = β₃ / √n` satisfying
the fixed-point enclosures (`u0S < fpScale`, and `snHi`, `b1Hi`, `b3m1Hi` active when
`isFixedN = true`), and `ta ≤ tb` with both integrands `IntegrableOn`
`Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀))`, `sc step.1 * ε` bounds the `I₁`
integral and `sc step.2` bounds the `t`-coordinate `I₃` residual integral on that interval. -/
lemma evalI1I3Step_sound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {nMin n tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo ta tb : ℕ}
    {isFixedN : Bool} {τ T ε u₀ : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (htau_hi : τ ≤ sc tauHi)
    (hu0_le : u₀ ≤ sc u0S) (hu0S_lt : u0S < fpScale)
    (htLo : sc tLo ≤ T) (htHi : T ≤ sc tHi)
    (hsnLo : sc snLo ≤ Real.sqrt (n : ℝ)) (hsnHi : isFixedN = true → Real.sqrt (n : ℝ) ≤ sc snHi)
    (hb1 : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1 : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hepsHi : ε ≤ sc epsHi)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hradFac : Real.sqrt ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) *
      Real.sqrt (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ sc radFacHi)
    (hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)))
    (hab : ta ≤ tb)
    (hI1_int : IntegrableOn (fun t : ℝ ↦ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
      ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖)
      (Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀))))
    (hI3_int : IntegrableOn (fun t : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight (t / T) - Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
        Real.exp (-(t ^ 2 / 2)))
      (Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀)))) :
    let step := evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo ta tb
    (∫ t in Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀)),
      (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ sc step.1 * ε) ∧
    (∫ t in Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀)),
      ‖PrawitzSmoothing.prawitzComplexWeight (t / T) - Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
        Real.exp (-(t ^ 2 / 2)) ≤ sc step.2) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ1_pos : 0 < β3 + 1 := by linarith
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hτ_pos : 0 < τ := by rw [← hτ_rel]; exact div_pos hβ1_pos hsqn_pos
  have hT_pos : 0 < T := by rw [← hT_rel]; exact div_pos (by linarith [Real.pi_pos]) hτ_pos
  have hε_pos : 0 < ε := by rw [← hε_rel]; exact div_pos (by linarith) hsqn_pos
  have htHi_pos : 0 < tHi := by
    have hpos : 0 < sc tHi := hT_pos.trans_le htHi
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
  simp only [evalI1I3Step]
  by_cases htu0_le_ta : T * u₀ ≤ sc ta
  · have h1 : min (sc ta) (T * u₀) = T * u₀ := min_eq_right htu0_le_ta
    have h2 : min (sc tb) (T * u₀) = T * u₀ :=
      min_eq_right (htu0_le_ta.trans (sc_mono hab))
    rw [h1, h2, Set.Ioo_self, setIntegral_empty, setIntegral_empty]
    exact ⟨mul_nonneg (sc_nonneg _) hε_pos.le, sc_nonneg _⟩
  · push Not at htu0_le_ta
    have haL_eq : min (sc ta) (T * u₀) = sc ta := min_eq_left htu0_le_ta.le
    rw [haL_eq] at hI1_int hI3_int ⊢
    set uLo := divLo ta tHi; set uHi := min (divHi tb tLo) u0S
    set uk := uKHiOn uLo uHi; set kd := kDiffHi uLo uHi
    set bR := min (sc tb) (T * u₀)
    have hu_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) bR →
        0 < t / T ∧ t / T < 1 ∧ sc uLo ≤ t / T ∧ t / T ≤ sc uHi := by
      intro t ht
      have ht_gt : sc ta < t := ht.1
      have ht_pos : 0 < t := (sc_nonneg ta).trans_lt ht_gt
      have ht_lt_tb : t < sc tb := ht.2.trans_le (min_le_left _ _)
      have ht_lt_Tu0 : t < T * u₀ := ht.2.trans_le (min_le_right _ _)
      have hu_pos : 0 < t / T := div_pos ht_pos hT_pos
      have hu_lt_u0 : t / T < u₀ := (div_lt_iff₀ hT_pos).mpr (by linarith)
      have hu_lt1 : t / T < 1 :=
        hu_lt_u0.trans_le (hu0_le.trans (by rw [← sc_fpScale]; exact sc_mono hu0S_lt.le))
      have huLo_le : sc uLo ≤ t / T :=
        (divLo_le ta htHi_pos).trans (div_le_div₀ ht_pos.le ht_gt.le hT_pos htHi)
      have huHi_ge : t / T ≤ sc uHi := by
        rw [sc_min]
        refine le_min ?_ (hu_lt_u0.le.trans hu0_le)
        by_cases htLo_pos : 0 < tLo
        · exact (div_le_div₀ (sc_nonneg tb) ht_lt_tb.le (sc_pos htLo_pos) htLo).trans
            (le_divHi tb htLo_pos)
        · have : tLo = 0 := by omega
          rw [this, divHi_zero]
          have h1 : t / T < sc (fpScale * 10000) := by
            refine hu_lt1.trans ?_; rw [sc_eq_div, fpScale_eq]; norm_num
          exact h1.le
      exact ⟨hu_pos, hu_lt1, huLo_le, huHi_ge⟩
    have hI3 : ∫ t in Set.Ioo (sc ta) bR,
        ‖PrawitzSmoothing.prawitzComplexWeight (t / T) -
          Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
          Real.exp (-(t ^ 2 / 2)) ≤ sc (mulHi kd (intExpNegHalfSqHi ta tb)) := by
      have hint_exp : IntegrableOn (fun t : ℝ ↦ sc kd * Real.exp (-(t ^ 2 / 2)))
          (Set.Ioo (sc ta) bR) :=
        (by fun_prop : Continuous fun t : ℝ ↦ sc kd * Real.exp (-(t ^ 2 / 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h1 := setIntegral_mono_on hI3_int hint_exp measurableSet_Ioo fun t ht ↦ by
        rcases hu_mem ht with ⟨hu0, hu1, huLo, huHi⟩
        exact mul_le_mul_of_nonneg_right
          (norm_prawitzComplexWeight_sub_I_div_le_kDiffHi hu0 hu1 huLo huHi) (Real.exp_pos _).le
      rw [integral_const_mul] at h1
      have hsub : Set.Ioo (sc ta) bR ⊆ Set.Ioo (sc ta) (sc tb) :=
        Set.Ioo_subset_Ioo_right (min_le_left _ _)
      have hint_full : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
          (Set.Ioo (sc ta) (sc tb)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h2 : ∫ t in Set.Ioo (sc ta) bR, Real.exp (-(t ^ 2 / 2)) ≤
          ∫ t in Set.Ioo (sc ta) (sc tb), Real.exp (-(t ^ 2 / 2)) :=
        setIntegral_mono_set hint_full (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ h ↦ hsub h)
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (h2.trans (setIntegral_exp_neg_half_sq_le_intExpNegHalfSqHi hab)) (sc_nonneg kd)).trans
        (le_mulHi _ _))
    set tauTb := min (mulHi tauHi tb) (mulHi twoPiHi u0S)
    set pen1 := mulHi 198340 tauTb
    set aPhi1 := if pen1 < fpScale then mulLo agLo (fpScale - pen1) else 0
    set aPhiLo :=
      if tb ≤ mulLo 1414213 snLo then
        let pen2 := (mulHi epsHi tb + 2) / 3
        if pen2 < fpScale then max aPhi1 (mulLo agLo (fpScale - pen2)) else aPhi1
      else aPhi1
    have haPhiLo_0 : 0 ≤ sc aPhiLo := sc_nonneg _
    have hcf_decay : ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) bR →
        ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ Real.exp (-(sc aPhiLo * t ^ 2)) :=
      evalI1I3_decay_sound hn_pos hint hmean hvar hτ_rel hT_rel hε_rel htau_hi hu0_le hsnLo
        hepsHi hagLo
    have hgauss_decay : ∀ {t : ℝ},
        Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤
          Real.exp (-(sc agLo * t ^ 2)) := by
      intro t
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← Real.exp_natCast_mul, hnm1, div_pow, Real.sq_sqrt hnR_pos.le]
      refine Real.exp_le_exp.mpr ?_
      have hmul : ((n : ℝ) - 1) * -(t ^ 2 / (n : ℝ) / 2) =
          -(((n : ℝ) - 1) / (2 * (n : ℝ)) * t ^ 2) := by
        field_simp [hnR_pos.ne']
      rw [hmul]; nlinarith [sq_nonneg t]
    set intGt2 := intT2ExpNegASqHi agLo ta tb
    set intGt3 := intT3ExpNegASqHi agLo ta tb
    set intPhiT2Base := intT2ExpNegASqHi aPhiLo ta tb
    set intPhiT3Base := intT3ExpNegASqHi aPhiLo ta tb
    have hsub_t : Set.Ioo (sc ta) bR ⊆ Set.Ioo (sc ta) (sc tb) :=
      Set.Ioo_subset_Ioo_right (min_le_left _ _)
    have hint_gt2 : ∫ t in Set.Ioo (sc ta) bR,
      t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^
        (n - 1) ≤ sc intGt2 := by
      have hint_ag2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc agLo * t ^ 2)))
          (Set.Ioo (sc ta) bR) :=
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc agLo * t ^ 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on
        ((by fun_prop : Continuous fun t : ℝ ↦
          t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        hint_ag2 measurableSet_Ioo fun t _ ↦ mul_le_mul_of_nonneg_left hgauss_decay (sq_nonneg t)
      have hset : ∫ t in Set.Ioo (sc ta) bR, t ^ 2 * Real.exp (-(sc agLo * t ^ 2)) ≤
          ∫ t in Set.Ioo (sc ta) (sc tb), t ^ 2 * Real.exp (-(sc agLo * t ^ 2)) :=
        setIntegral_mono_set
          ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc agLo * t ^ 2))
            ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ h ↦ hsub_t h)
      exact (hmono.trans hset).trans (setIntegral_sq_mul_exp_neg_le_intT2ExpNegASqHi (sc_nonneg _)
        le_rfl hab)
    have hint_gt3 : ∫ t in Set.Ioo (sc ta) bR,
      t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^
        (n - 1) ≤ sc intGt3 := by
      have hint_f : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc agLo * t ^ 2)))
          (Set.Ioo (sc ta) (sc tb)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc agLo * t ^ 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on
        ((by fun_prop : Continuous fun t : ℝ ↦
          t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (hint_f.mono_set hsub_t) measurableSet_Ioo fun t ht ↦
          mul_le_mul_of_nonneg_left hgauss_decay
            (pow_nonneg ((sc_nonneg ta).trans ht.1.le) 3)
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (sc ta) (sc tb))),
          0 ≤ t ^ 3 * Real.exp (-(sc agLo * t ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (pow_nonneg ((sc_nonneg ta).trans ht.1.le) 3) (Real.exp_pos _).le
      have hset := setIntegral_mono_set hint_f hae (Eventually.of_forall fun _ h ↦ hsub_t h)
      exact (hmono.trans hset).trans (setIntegral_cube_mul_exp_neg_le_intT3ExpNegASqHi (sc_nonneg _)
        le_rfl hab)
    have hint_phi_int2 : IntegrableOn (fun t : ℝ ↦
        t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)) (Set.Ioo (sc ta) bR) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := sc tb ^ 2)).mono'
        ((continuous_pow 2).aestronglyMeasurable.mul
          ((continuous_norm.measurable.comp (stronglyMeasurable_charFun.measurable.comp
            (measurable_id.div_const _))).pow_const _).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have ht0 : 0 ≤ t := (sc_nonneg ta).trans ht.1.le
            have htb : t ≤ sc tb := ht.2.le.trans (min_le_left _ _)
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg (norm_nonneg _) _))]
            calc t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)
                ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)) (sq_nonneg t)
              _ ≤ sc tb ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ ht0 htb 2)
    have hint_phi_int3 : IntegrableOn (fun t : ℝ ↦
        t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)) (Set.Ioo (sc ta) bR) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := sc tb ^ 3)).mono'
        ((continuous_pow 3).aestronglyMeasurable.mul
          ((continuous_norm.measurable.comp (stronglyMeasurable_charFun.measurable.comp
            (measurable_id.div_const _))).pow_const _).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have ht0 : 0 ≤ t := (sc_nonneg ta).trans ht.1.le
            have htb : t ≤ sc tb := ht.2.le.trans (min_le_left _ _)
            rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 3) (pow_nonneg (norm_nonneg _) _))]
            calc t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)
                ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)) (pow_nonneg ht0 3)
              _ ≤ sc tb ^ 3 := by rw [mul_one]; exact pow_le_pow_left₀ ht0 htb 3)
    have hint_phi_t2_base : ∫ t in Set.Ioo (sc ta) bR,
        t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ sc intPhiT2Base := by
      have hmono := setIntegral_mono_on hint_phi_int2
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc aPhiLo * t ^ 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_left (hcf_decay ht) (sq_nonneg t)
      have hset : ∫ t in Set.Ioo (sc ta) bR, t ^ 2 * Real.exp (-(sc aPhiLo * t ^ 2)) ≤
          ∫ t in Set.Ioo (sc ta) (sc tb), t ^ 2 * Real.exp (-(sc aPhiLo * t ^ 2)) :=
        setIntegral_mono_set
          ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc aPhiLo * t ^ 2))
            ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ h ↦ hsub_t h)
      exact (hmono.trans hset).trans (setIntegral_sq_mul_exp_neg_le_intT2ExpNegASqHi haPhiLo_0
        le_rfl hab)
    have hint_phi_t3_base : ∫ t in Set.Ioo (sc ta) bR,
        t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ sc intPhiT3Base := by
      have hint_f : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc aPhiLo * t ^ 2)))
          (Set.Ioo (sc ta) (sc tb)) :=
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc aPhiLo * t ^ 2))
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hmono := setIntegral_mono_on hint_phi_int3 (hint_f.mono_set hsub_t) measurableSet_Ioo
        fun t ht ↦ mul_le_mul_of_nonneg_left (hcf_decay ht)
          (pow_nonneg ((sc_nonneg ta).trans ht.1.le) 3)
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (sc ta) (sc tb))),
          0 ≤ t ^ 3 * Real.exp (-(sc aPhiLo * t ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (pow_nonneg ((sc_nonneg ta).trans ht.1.le) 3) (Real.exp_pos _).le
      have hset := setIntegral_mono_set hint_f hae (Eventually.of_forall fun _ h ↦ hsub_t h)
      exact (hmono.trans hset).trans (setIntegral_cube_mul_exp_neg_le_intT3ExpNegASqHi haPhiLo_0
        le_rfl hab)
    set intPhiT2 := (if isFixedN ∧ 1 < nMin ∧ 0 < snLo then
      let sLo := divLo ta snHi; let sHi := divHi tb snLo; let rRad := radModHi sLo sHi b1Hi b3m1Hi
      if rRad < fpScale then
        let rPow := powHi rRad (nMin - 1)
        (min intPhiT2Base (mulHi rPow (intT2ExpNegASqHi 0 ta tb)),
          min intPhiT3Base (mulHi rPow (intT3ExpNegASqHi 0 ta tb)))
      else (intPhiT2Base, intPhiT3Base)
    else (intPhiT2Base, intPhiT3Base)).1
    set intPhiT3 := (if isFixedN ∧ 1 < nMin ∧ 0 < snLo then
      let sLo := divLo ta snHi; let sHi := divHi tb snLo; let rRad := radModHi sLo sHi b1Hi b3m1Hi
      if rRad < fpScale then
        let rPow := powHi rRad (nMin - 1)
        (min intPhiT2Base (mulHi rPow (intT2ExpNegASqHi 0 ta tb)),
          min intPhiT3Base (mulHi rPow (intT3ExpNegASqHi 0 ta tb)))
      else (intPhiT2Base, intPhiT3Base)
    else (intPhiT2Base, intPhiT3Base)).2
    have hphi_t23 : (∫ t in Set.Ioo (sc ta) bR,
        t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ sc intPhiT2) ∧
        (∫ t in Set.Ioo (sc ta) bR,
          t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ sc intPhiT3) := by
      dsimp only [intPhiT2, intPhiT3]
      by_cases hcond : isFixedN = true ∧ 1 < nMin ∧ 0 < snLo
      · simp only [hcond, and_self, ↓reduceIte]
        rcases hcond with ⟨hfix, _, hsn_pos⟩
        have hfix_n : n = nMin := by simpa [hfix] using hn
        have hsnHi_pos : 0 < snHi := by
          have hpos : 0 < sc snHi := hsqn_pos.trans_le (hsnHi hfix)
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
        by_cases hrad : radModHi (divLo ta snHi) (divHi tb snLo) b1Hi b3m1Hi < fpScale
        · simp only [hrad, ↓reduceIte]
          set sLo := divLo ta snHi; set sHi := divHi tb snLo
          set rRad := radModHi sLo sHi b1Hi b3m1Hi
          set rPow := powHi rRad (nMin - 1)
          have hrPow : ∀ {t : ℝ}, t ∈ Set.Ioo (sc ta) bR →
              ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ sc rPow := fun {t} ht ↦ by
            have ht_gt : sc ta < t := ht.1
            have ht_lt : t < sc tb := ht.2.trans_le (min_le_left _ _)
            have hsLo : sc sLo ≤ t / Real.sqrt (n : ℝ) :=
              (divLo_le ta hsnHi_pos).trans
                (div_le_div₀ ((sc_nonneg ta).trans ht_gt.le) ht_gt.le hsqn_pos (hsnHi hfix))
            have hsHi : t / Real.sqrt (n : ℝ) ≤ sc sHi :=
              (div_le_div₀ (sc_nonneg tb) ht_lt.le (sc_pos hsn_pos) hsnLo).trans
                (le_divHi tb hsn_pos)
            have hrm := norm_charFun_le_radModHi hint hmean hvar hsLo hsHi (hb1 hfix) (hb3m1 hfix)
            dsimp only [rPow]
            rw [← hfix_n]
            exact pow_le_powHi (norm_nonneg _) hrm
          have h2_rad : ∫ t in Set.Ioo (sc ta) bR,
              t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
              sc (mulHi rPow (intT2ExpNegASqHi 0 ta tb)) := by
            have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc 0 * t ^ 2)))
                (Set.Ioo (sc ta) (sc tb)) :=
              (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(sc 0 * t ^ 2))
                ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
            have hmono := setIntegral_mono_on hint_phi_int2
              ((hint0.mono_set hsub_t).const_mul (sc rPow)) measurableSet_Ioo fun t ht ↦ by
                have h1 : t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
                    sc rPow * (t ^ 2 * Real.exp (-(sc 0 * t ^ 2))) := by
                  rw [sc_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_comm (sc rPow)]
                  exact mul_le_mul_of_nonneg_left (hrPow ht) (sq_nonneg t)
                exact h1
            rw [integral_const_mul] at hmono
            have hset := setIntegral_mono_set hint0 (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall fun _ h ↦ hsub_t h)
            exact hmono.trans ((mul_le_mul_of_nonneg_left (hset.trans
              (setIntegral_sq_mul_exp_neg_le_intT2ExpNegASqHi (sc_nonneg 0) le_rfl hab))
              (sc_nonneg rPow)).trans (le_mulHi _ _))
          have h3_rad : ∫ t in Set.Ioo (sc ta) bR,
              t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
              sc (mulHi rPow (intT3ExpNegASqHi 0 ta tb)) := by
            have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc 0 * t ^ 2)))
                (Set.Ioo (sc ta) (sc tb)) :=
              (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * Real.exp (-(sc 0 * t ^ 2))
                ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
            have hmono := setIntegral_mono_on hint_phi_int3
              ((hint0.mono_set hsub_t).const_mul (sc rPow)) measurableSet_Ioo fun t ht ↦ by
                have ht0 : 0 ≤ t := (sc_nonneg ta).trans ht.1.le
                have h1 : t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
                    sc rPow * (t ^ 3 * Real.exp (-(sc 0 * t ^ 2))) := by
                  rw [sc_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_comm (sc rPow)]
                  exact mul_le_mul_of_nonneg_left (hrPow ht) (pow_nonneg ht0 3)
                exact h1
            rw [integral_const_mul] at hmono
            have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (sc ta) (sc tb))),
                0 ≤ t ^ 3 * Real.exp (-(sc 0 * t ^ 2)) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact mul_nonneg (pow_nonneg ((sc_nonneg ta).trans ht.1.le) 3) (Real.exp_pos _).le
            have hset := setIntegral_mono_set hint0 hae (Eventually.of_forall fun _ h ↦ hsub_t h)
            exact hmono.trans ((mul_le_mul_of_nonneg_left (hset.trans
              (setIntegral_cube_mul_exp_neg_le_intT3ExpNegASqHi (sc_nonneg 0) le_rfl hab))
              (sc_nonneg rPow)).trans (le_mulHi _ _))
          rw [sc_min, sc_min]
          exact ⟨le_min hint_phi_t2_base h2_rad, le_min hint_phi_t3_base h3_rad⟩
        · simp only [hrad, ↓reduceIte]
          exact ⟨hint_phi_t2_base, hint_phi_t3_base⟩
      · simp only [hcond, ↓reduceIte]
        exact ⟨hint_phi_t2_base, hint_phi_t3_base⟩
    set sumT2 := intPhiT2 + intGt2; set sumT3 := intPhiT3 + intGt3
    set hArg := mulHi 750000 (mulHi invB3SnHi tb)
    set hyp := (mulHi (fastSqrtHi (fpScale + mulHi hArg hArg)) sumT2 + 11) / 12
    set rad := (mulHi radFacHi sumT2 + 11) / 12 + (mulHi invB3SnHi sumT3 + 23) / 24
    have hsumT2 : ∫ t in Set.Ioo (sc ta) bR,
        t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤ sc sumT2 := by
      have hg : IntegrableOn (fun t : ℝ ↦
          t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) (Set.Ioo (sc ta) bR) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have heq : ∫ t in Set.Ioo (sc ta) bR,
          t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) =
          (∫ t in Set.Ioo (sc ta) bR, t ^ 2 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)) +
          (∫ t in Set.Ioo (sc ta) bR,
            t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) := by
        rw [← integral_add hint_phi_int2 hg]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
      rw [heq, show sumT2 = intPhiT2 + intGt2 from rfl, sc_add]
      exact add_le_add hphi_t23.1 hint_gt2
    have hsumT3 : ∫ t in Set.Ioo (sc ta) bR,
        t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤ sc sumT3 := by
      have hg : IntegrableOn (fun t : ℝ ↦
          t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) (Set.Ioo (sc ta) bR) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have heq : ∫ t in Set.Ioo (sc ta) bR,
          t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) =
          (∫ t in Set.Ioo (sc ta) bR, t ^ 3 * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)) +
          (∫ t in Set.Ioo (sc ta) bR,
            t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) := by
        rw [← integral_add hint_phi_int3 hg]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
      rw [heq, show sumT3 = intPhiT3 + intGt3 from rfl, sc_add]
      exact add_le_add hphi_t23.2 hint_gt3
    have hsumT2_int : IntegrableOn (fun t : ℝ ↦
        t ^ 2 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) (Set.Ioo (sc ta) bR) :=
      (hint_phi_int2.add ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ 2 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).congr_fun
        (fun t _ ↦ by dsimp; ring) measurableSet_Ioo
    have hsumT3_int : IntegrableOn (fun t : ℝ ↦
        t ^ 3 * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))) (Set.Ioo (sc ta) bR) :=
      (hint_phi_int3.add ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ 3 * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).congr_fun
        (fun t _ ↦ by dsimp; ring) measurableSet_Ioo
    have hhyp := evalI1_hyp_step hnMin hn hint hmean hvar hcf hε_rel hinvB3Sn hT_pos hε_pos
      hu_mem hI1_int hsumT2_int hsumT2
    have hrad := evalI1_rad_step hnMin hn hint hmean hvar hcf hε_rel hinvB3Sn hradFac hT_pos
      hε_pos hu_mem hI1_int hsumT2_int hsumT3_int hsumT2 hsumT3
    have hI1 : ∫ t in Set.Ioo (sc ta) bR,
        (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ sc (mulHi uk (min hyp rad)) * ε := by
      have hm : sc uk * min (sc hyp) (sc rad) ≤ sc (mulHi uk (min hyp rad)) := by
        rw [← sc_min]; exact le_mulHi uk (min hyp rad)
      have hmin : ∫ t in Set.Ioo (sc ta) bR,
          (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
            ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
              sc uk * min (sc hyp) (sc rad) * ε := by
        rcases le_total (sc hyp) (sc rad) with h | h
        · rw [min_eq_left h]; exact hhyp
        · rw [min_eq_right h]; exact hrad
      exact hmin.trans (mul_le_mul_of_nonneg_right hm hε_pos.le)
    exact ⟨hI1, hI3⟩

/-- Soundness of `evalI1I3Loop`: under the same moment, characteristic-function, and fixed-point
enclosure hypotheses as `evalI1I3Step_sound` together with `0 < u₀` and `IntegrableOn` for both
integrands on `Set.Ioo 0 (T * u₀)`, for every `k ≤ 16` the `k`-step output `loop` of
`evalI1I3Loop` yields `sc loop.1 * ε` as an upper bound on the `I₁` integral and `sc loop.2` as an
upper bound on the `t`-coordinate `I₃` residual integral over
`Set.Ioo 0 (min (sc ((tCap * k) / 16)) (T * u₀))`. -/
lemma evalI1I3Loop_sound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {nMin n tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo tCap : ℕ}
    {isFixedN : Bool} {τ T ε u₀ : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (htau_hi : τ ≤ sc tauHi)
    (hu0_le : u₀ ≤ sc u0S) (hu0S_lt : u0S < fpScale)
    (htLo : sc tLo ≤ T) (htHi : T ≤ sc tHi)
    (hsnLo : sc snLo ≤ Real.sqrt (n : ℝ)) (hsnHi : isFixedN = true → Real.sqrt (n : ℝ) ≤ sc snHi)
    (hb1 : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1 : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hepsHi : ε ≤ sc epsHi)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hradFac : Real.sqrt ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) *
      Real.sqrt (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ sc radFacHi)
    (hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)))
    (hu0_pos : 0 < u₀)
    (hI1_int : IntegrableOn (fun t : ℝ ↦ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
      ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖) (Set.Ioo 0 (T * u₀)))
    (hI3_int : IntegrableOn (fun t : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight (t / T) - Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
        Real.exp (-(t ^ 2 / 2))) (Set.Ioo 0 (T * u₀))) :
    ∀ k ≤ 16,
      let loop := evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
        epsHi invB3SnHi radFacHi agLo tCap k
      (∫ t in Set.Ioo 0 (min (sc ((tCap * k) / 16)) (T * u₀)),
        (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
          ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ sc loop.1 * ε) ∧
      (∫ t in Set.Ioo 0 (min (sc ((tCap * k) / 16)) (T * u₀)),
        ‖PrawitzSmoothing.prawitzComplexWeight (t / T) -
          Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
          Real.exp (-(t ^ 2 / 2)) ≤ sc loop.2) := by
  have hβ3 : 1 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := one_le_integral_abs_cube hint hvar
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
  have hτ_pos : 0 < τ := by rw [← hτ_rel]; exact div_pos (by linarith) hsqn_pos
  have hT_pos : 0 < T := by rw [← hT_rel]; exact div_pos (by linarith [Real.pi_pos]) hτ_pos
  have hTu0_pos : 0 ≤ T * u₀ := mul_nonneg hT_pos.le hu0_pos.le
  intro k
  induction k with
  | zero =>
    intro _; simp [evalI1I3Loop, sc_zero, min_eq_left hTu0_pos]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ 16 := by omega
    set ta := (tCap * k) / 16; set tb := (tCap * (k + 1)) / 16
    have hab : ta ≤ tb := Nat.div_le_div_right (Nat.mul_le_mul_left tCap (by omega))
    have h0_ta : 0 ≤ min (sc ta) (T * u₀) := le_min (sc_nonneg ta) hTu0_pos
    have hta_tb : min (sc ta) (T * u₀) ≤ min (sc tb) (T * u₀) :=
      min_le_min (sc_mono hab) le_rfl
    have hsub : Set.Ioo 0 (min (sc tb) (T * u₀)) ⊆ Set.Ioo 0 (T * u₀) :=
      Set.Ioo_subset_Ioo_right (min_le_right _ _)
    have hsub_step : Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀)) ⊆ Set.Ioo 0 (T * u₀) :=
      Set.Ioo_subset_Ioo h0_ta (min_le_right _ _)
    have hstep := evalI1I3Step_sound hnMin hn hint hmean hvar hcf hτ_rel hT_rel hε_rel
      htau_hi hu0_le hu0S_lt htLo htHi hsnLo hsnHi hb1 hb3m1 hepsHi hinvB3Sn hradFac hagLo hab
      (hI1_int.mono_set hsub_step) (hI3_int.mono_set hsub_step)
    have hprev := ih hk_le
    dsimp only [evalI1I3Loop] at hprev ⊢
    have hsplit : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Ioo 0 (min (sc tb) (T * u₀))) →
        ∫ t in Set.Ioo 0 (min (sc tb) (T * u₀)), g t =
          (∫ t in Set.Ioo 0 (min (sc ta) (T * u₀)), g t) +
            ∫ t in Set.Ioo (min (sc ta) (T * u₀)) (min (sc tb) (T * u₀)), g t := by
      intro g hg
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (h0_ta.trans hta_tb),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0_ta).mpr
            (hg.mono_set (Set.Ioo_subset_Ioo_right hta_tb)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hta_tb).mpr
            (hg.mono_set (Set.Ioo_subset_Ioo_left h0_ta))),
        intervalIntegral.integral_of_le h0_ta, intervalIntegral.integral_of_le hta_tb,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [hsplit (hI1_int.mono_set hsub), hsplit (hI3_int.mono_set hsub), sc_add, sc_add]
    exact ⟨by linarith [hprev.1, hstep.1], by linarith [hprev.2, hstep.2]⟩

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
