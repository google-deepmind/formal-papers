module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sub-Weibull Polynomial Moments and Exponential Orlicz Quasi-Norms

Universe-polymorphic probability foundations establishing the two-sided quantitative equivalence
between polynomial $L^p$ moment growth and exponential $\psi_\alpha$ Orlicz quasi-norms on
probability spaces, together with $L^p$ centering and sharpness witnesses under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.integrable_abs_rpow_of_memOrliczPsi`: integrability of $|X|^p$ ($p \ge 0$)
  for $X \in L^{\psi_\alpha}(\mu)$ ($\alpha > 0$).
- `ProbabilityTheory.rpow_integral_abs_rpow_le_of_memOrliczPsi`: quantitative $L^p$ moment bound
  $(\int |X|^p\,d\mu)^{1/p} \le 2 \alpha^{-1/\alpha} \|X\|_{\psi_\alpha} p^{1/\alpha}$ ($p \ge 1$).
- `ProbabilityTheory.memOrliczPsi_inv_nat_of_lp_moment_le`: membership $X \in L^{\psi_{1/d}}(\mu)$
  from polynomial moment bounds $(\int |X|^p\,d\mu)^{1/p} \le M p^d$ ($d \ge 1$).
- `ProbabilityTheory.psiOrliczNorm_inv_nat_le_of_lp_moment_le`: quantitative Orlicz quasi-norm
  bound $\|X\|_{\psi_{1/d}} \le (2 e)^d M$.
- `ProbabilityTheory.rpow_integral_abs_sub_integral_rpow_le`: $L^p$ centering bound
  $(\int |Z - \int Z\,d\mu|^p\,d\mu)^{1/p} \le 2 (\int |Z|^p\,d\mu)^{1/p}$ ($p \ge 1$).
- `ProbabilityTheory.subWeibullMoments_rademacher_witness`: non-vacuity witness on the symmetric
  Rademacher distribution.
- `ProbabilityTheory.rpow_integral_abs_sub_integral_one_const_two_sharp`: asymptotic sharpness of
  the constant `2` in the $L^p$ centering inequality at $p = 1$.

## References

* Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, et
  al., *Adaptive Randomized Tensor Train Rounding Using Khatri–Rao Products*, arXiv:2511.03598
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma rpow_cancel_one_div_le {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ b) : a ≤ b ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

section SubWeibullMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every random variable in $L^{\psi_\alpha}(\mu)$ ($\alpha > 0$) on a probability space has
integrable $|X|^p$ for all $p \ge 0$. -/
theorem integrable_abs_rpow_of_memOrliczPsi {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    Integrable (fun ω ↦ |X ω| ^ p) μ := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · let pNN : ℝ≥0 := ⟨p, hp_pos.le⟩
    exact ((hmem.memLp hα hX pNN).integrable_norm_rpow
      (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp_pos.ne')) ENNReal.coe_ne_top).congr
      (ae_of_all _ fun ω ↦ by
        change ‖X ω‖ ^ (pNN : ℝ≥0∞).toReal = |X ω| ^ p
        rw [ENNReal.coe_toReal, Real.norm_eq_abs]; rfl)

/-- **Sub-Weibull $L^p$ moment growth from $\psi_\alpha$ norm**: for $\alpha > 0$,
a.e.-strongly-measurable $X \in L^{\psi_\alpha}(\mu)$ on a probability space, and $p \ge 1$,
$(\int |X|^p\,d\mu)^{1/p} \le 2 \alpha^{-1/\alpha} \|X\|_{\psi_\alpha} p^{1/\alpha}$. -/
theorem rpow_integral_abs_rpow_le_of_memOrliczPsi {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤
      2 * α ^ (-1 / α) * psiOrliczNorm α X μ * p ^ (1 / α) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K : ℝ := psiOrliczNorm α X μ
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α X μ) with hKeq | hKpos
  · have hae0 : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff hα hX).mp
      ((ENNReal.toReal_eq_zero_iff _).mp hKeq.symm |>.resolve_right hmem)
    rw [integral_congr_ae (hae0.mono fun ω hω ↦ show |X ω| ^ p = 0 by simp [hω, hp0.ne']),
      integral_zero, Real.zero_rpow (one_div_pos.mpr hp0).ne']
    positivity
  · have hexp_le2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) ∂μ ≤ 2 := by
      simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / K) ^ α)) =
        ENNReal.ofReal (psiOrlicz α (|X ω| / K)) + 1 from fun ω ↦ by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOrlicz_nonneg α (by positivity))
            zero_le_one, psiOrlicz_def, sub_add_cancel]]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact (add_le_add_left (lintegral_psiOrlicz_div_psiOrliczNorm_le_one hα hX hmem hKpos) 1
        ).trans_eq one_add_one_eq_two
    have hint_exp : Integrable (fun ω ↦ Real.exp ((|X ω| / K) ^ α)) μ :=
      ⟨Real.continuous_exp.comp_aestronglyMeasurable
        ((hX.norm.aemeasurable.div_const K).pow_const α).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
          (hexp_le2.trans_lt ENNReal.ofNat_lt_top)⟩
    have hboch_exp : ∫ ω, Real.exp ((|X ω| / K) ^ α) ∂μ ≤ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        hint_exp.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hexp_le2)
    set q : ℝ := p / α
    have hq : 0 < q := div_pos hp0 hα
    have hpt : ∀ ω, |X ω| ^ p ≤ K ^ p * q ^ q * Real.exp ((|X ω| / K) ^ α) := fun ω ↦ by
      have hu0 : 0 ≤ |X ω| / K := div_nonneg (abs_nonneg _) hKpos.le
      have hle_exp : (|X ω| / K) ^ α / q ≤ Real.exp ((|X ω| / K) ^ α / q) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hpow := (Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hu0 α) hq.le) hle_exp hq.le
        ).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ _ hq.ne'])
      rw [Real.div_rpow (Real.rpow_nonneg hu0 α) hq.le, ← Real.rpow_mul hu0,
        show α * q = p by dsimp [q]; exact mul_div_cancel₀ p hα.ne',
        Real.div_rpow (abs_nonneg _) hKpos.le] at hpow
      change |X ω| ^ p / K ^ p / q ^ q ≤ Real.exp ((|X ω| / K) ^ α) at hpow
      have hKpos' : 0 < K := hKpos
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ K ^ p * q ^ q)
      rwa [show K ^ p * q ^ q * (|X ω| ^ p / K ^ p / q ^ q) = |X ω| ^ p by
        field_simp [(Real.rpow_pos_of_pos hKpos' p).ne', (Real.rpow_pos_of_pos hq q).ne']] at hmul
    have hint_le : ∫ ω, |X ω| ^ p ∂μ ≤ 2 * (K ^ p * q ^ q) := by
      have h1 := (integral_mono (integrable_abs_rpow_of_memOrliczPsi hα hp0.le hX hmem)
        (hint_exp.const_mul _) hpt).trans_eq (integral_const_mul _ _)
      nlinarith [show 0 ≤ K ^ p * q ^ q by positivity]
    have hKq : (K ^ p * q ^ q) ^ (1 / p) = α ^ (-1 / α) * K * p ^ (1 / α) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hKpos.le,
        mul_one_div_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hq.le,
        show q * (1 / p) = 1 / α by dsimp [q]; field_simp [hp0.ne', hα.ne'],
        show q = p * α⁻¹ by dsimp [q]; rw [div_eq_mul_inv],
        Real.mul_rpow hp0.le (inv_nonneg.mpr hα.le), Real.inv_rpow hα.le,
        show -1 / α = -(1 / α) by ring, Real.rpow_neg hα.le]
      ring
    exact ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
      (by positivity)).trans_eq (Real.mul_rpow zero_le_two (by positivity))).trans
      ((mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ hp hp0.le)).trans_eq (Real.rpow_one 2)) (by positivity)).trans_eq
          (by rw [hKq]; ring))

private lemma eOrliczPsiNorm_inv_nat_le_of_lp_moment_le {d : ℕ} (hd : 1 ≤ d)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    {M : ℝ} (hM : 0 ≤ M) (hint : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ M * p ^ d) :
    eOrliczPsiNorm (1 / (d : ℝ)) X μ ≤ ENNReal.ofReal ((2 * Real.exp 1) ^ d * M) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hae_abs : (fun ω ↦ |X ω|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (by simpa using hint 1 le_rfl)).mp (le_antisymm (by simpa using hmom 1 le_rfl)
          (integral_nonneg fun _ ↦ abs_nonneg _))
    rw [(eOrliczPsiNorm_eq_zero_iff hα hX).mpr (hae_abs.mono fun _ h ↦ abs_eq_zero.mp h)]
    exact bot_le
  · set c : ℝ := (2 * Real.exp 1) ^ d * M
    have hc : 0 < c := by positivity
    let cNN : ℝ≥0 := ⟨c, hc.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hc.le]
    change eOrliczPsiNorm (1 / (d : ℝ)) X μ ≤ (cNN : ℝ≥0∞)
    rw [eOrliczPsiNorm_le_coe_iff hα hX (by exact_mod_cast hc)]
    have hX1_int : Integrable (fun ω ↦ |X ω| / M) μ := by
      simpa only [Real.rpow_one] using (hint 1 le_rfl).div_const M
    have hX1_le : ∫ ω, |X ω| / M ∂μ ≤ 1 := by
      rw [integral_div]; exact (div_le_one hMpos).mpr (by simpa using hmom 1 le_rfl)
    have habs : AEMeasurable (fun ω ↦ |X ω|) μ := by
      simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable
    have hpsi_eq : (fun ω ↦ ENNReal.ofReal (psiOrlicz (1 / (d : ℝ)) (|X ω| / (cNN : ℝ)))) =
        fun ω ↦ ∑' k : ℕ, ENNReal.ofReal ((|X ω| / M) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) /
          ((2 * Real.exp 1) ^ (k + 1) * ((k + 1).factorial : ℝ))) := funext fun ω ↦ by
      set u : ℝ := (|X ω| / c) ^ (1 / (d : ℝ))
      have hu_eq : u = (|X ω| / M) ^ (1 / (d : ℝ)) / (2 * Real.exp 1) := by
        dsimp [u, c]
        rw [div_mul_eq_div_div_swap, Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 * Real.exp 1) d, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      have hshift : HasSum (fun k : ℕ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ))
          (Real.exp u - 1) := by
        have h0 := (hasSum_nat_add_iff' 1).mpr
          (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp u)
        rwa [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
      rw [show (cNN : ℝ) = c from rfl, psiOrlicz_def, ← hshift.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [u]; positivity) hshift.summable]
      congr 1; ext k; congr 1
      rw [hu_eq, div_pow, ← Real.rpow_natCast ((|X ω| / M) ^ _) (k + 1),
        ← Real.rpow_mul (by positivity), one_div_mul_eq_div, div_div]
    rw [hpsi_eq, lintegral_tsum fun k ↦
      (((habs.div_const M).pow_const _).div_const _).ennreal_ofReal]
    have hterm_le : ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((|X ω| / M) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) /
          ((2 * Real.exp 1) ^ (k + 1) * ((k + 1).factorial : ℝ))) ∂μ ≤
          (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
      intro k
      set rk : ℝ := ((k + 1 : ℕ) : ℝ) / (d : ℝ)
      set den : ℝ := (2 * Real.exp 1) ^ (k + 1) * ((k + 1).factorial : ℝ)
      have hrk_pos : 0 < rk := by positivity
      have hhalf : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [show (fun ω ↦ ENNReal.ofReal ((|X ω| / M) ^ rk / den)) = fun ω ↦
          ENNReal.ofReal (1 / den) * ENNReal.ofReal ((|X ω| / M) ^ rk) from funext fun ω ↦ by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / den), one_div_mul_eq_div],
        lintegral_const_mul'' _ ((habs.div_const M).pow_const rk).ennreal_ofReal]
      by_cases hkd : k + 1 < d
      · have hrk_lt1 : rk < 1 := (div_lt_one hd_pos).mpr (mod_cast hkd)
        have hI_le1 : ∫⁻ ω, ENNReal.ofReal ((|X ω| / M) ^ rk) ∂μ ≤ 1 := by
          have hy : ∀ ω, (|X ω| / M) ^ rk ≤ (1 - rk) + rk * (|X ω| / M) := fun ω ↦ by
            simpa only [Real.one_rpow, one_mul, mul_one] using
              Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hrk_lt1.le) hrk_pos.le
                zero_le_one (by positivity) (sub_add_cancel 1 rk)
          have hadd_int : Integrable (fun x : Ω ↦ (1 - rk) + rk * (|X x| / M)) μ :=
            (integrable_const (1 - rk)).add (hX1_int.const_mul rk)
          exact ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hy ω)).trans_eq
            (ofReal_integral_eq_lintegral_ofReal hadd_int
              (ae_of_all _ fun ω ↦ add_nonneg (sub_nonneg.mpr hrk_lt1.le) (by positivity))).symm
            ).trans (ENNReal.ofReal_le_one.mpr (by
              rw [integral_add (integrable_const (1 - rk)) (hX1_int.const_mul rk),
                integral_const, probReal_univ, one_smul, integral_const_mul]
              nlinarith))
        have hden_ge : (2 : ℝ) ^ (k + 1) ≤ den := (mul_one _).symm.trans_le
          (mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.one_le_exp zero_le_one]) _)
            (mod_cast Nat.factorial_pos (k + 1)) zero_le_one (by positivity))
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (one_div_le_one_div_of_le (by positivity) hden_ge)) hI_le1).trans_eq
          (by rw [mul_one, ← one_div_pow, hhalf])
      · push Not at hkd
        have hrk_ge1 : 1 ≤ rk := (one_le_div hd_pos).mpr (mod_cast hkd)
        have hint_rk : Integrable (fun ω ↦ (|X ω| / M) ^ rk) μ := by
          simp_rw [Real.div_rpow (abs_nonneg _) hMpos.le]
          exact (hint rk hrk_ge1).div_const _
        have hmom_rk : ∫ ω, (|X ω| / M) ^ rk ∂μ ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
          have h1 := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity) hrk_pos
            (hmom rk hrk_ge1)
          rw [Real.mul_rpow hMpos.le (pow_nonneg hrk_pos.le d), ← Real.rpow_natCast rk d,
            ← Real.rpow_mul hrk_pos.le, show (d : ℝ) * rk = ((k + 1 : ℕ) : ℝ) by
              dsimp [rk]; exact mul_div_cancel₀ _ hd_pos.ne', Real.rpow_natCast] at h1
          rw [show ∫ ω, (|X ω| / M) ^ rk ∂μ = (∫ ω, |X ω| ^ rk ∂μ) / M ^ rk by
            simp_rw [Real.div_rpow (abs_nonneg _) hMpos.le]; exact integral_div _ _,
            div_le_iff₀' (Real.rpow_pos_of_pos hMpos rk)]
          exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrk_pos.le
            (div_le_self (by positivity) (mod_cast hd)) (k + 1)) (by positivity))
        have hstirling : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / den ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          have hexp_bd : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
              (Real.exp 1) ^ (k + 1) :=
            (Real.pow_div_factorial_le_exp _ (by positivity) (k + 1)).trans_eq
              (by rw [← exp_natCast_mul, mul_one])
          dsimp [den]
          rw [mul_pow 2 (Real.exp 1) (k + 1), div_le_iff₀ (by positivity), one_div_pow]
          exact ((div_le_iff₀ (by positivity)).mp hexp_bd).trans_eq (by field_simp)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_rk (ae_of_all _ fun _ ↦ by positivity)]
        exact ((mul_le_mul_right (ENNReal.ofReal_le_ofReal hmom_rk) _).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div])).trans
          ((ENNReal.ofReal_le_ofReal hstirling).trans_eq hhalf)
    calc ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((|X ω| / M) ^ (((k + 1 : ℕ) : ℝ) / (d : ℝ)) /
            ((2 * Real.exp 1) ^ (k + 1) * ((k + 1).factorial : ℝ))) ∂μ
        ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) := tsum_le_tsum hterm_le
      _ = (1 / 2 : ℝ≥0∞) * ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ = 1 := by
          rw [ENNReal.tsum_geometric, one_div,
            show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
                ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_sub _ (by norm_num)]
              norm_num, inv_inv]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Sub-Weibull $\psi_{1/d}$ membership from polynomial $L^p$ moment bounds**: if $d \ge 1$,
$M \ge 0$, and $(\int |X|^p\,d\mu)^{1/p} \le M p^d$ for all real $p \ge 1$ on a probability
space, then $X \in L^{\psi_{1/d}}(\mu)$. -/
theorem memOrliczPsi_inv_nat_of_lp_moment_le {d : ℕ} (hd : 1 ≤ d)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    {M : ℝ} (hM : 0 ≤ M) (hint : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ M * p ^ d) :
    MemOrliczPsi (1 / (d : ℝ)) X μ :=
  memOrliczPsi_iff_lt_top.mpr <|
    (eOrliczPsiNorm_inv_nat_le_of_lp_moment_le hd hX hM hint hmom).trans_lt ENNReal.ofReal_lt_top

/-- **Quantitative $\psi_{1/d}$ Orlicz norm bound from polynomial $L^p$ moments**: if $d \ge 1$,
$M \ge 0$, and $(\int |X|^p\,d\mu)^{1/p} \le M p^d$ for all real $p \ge 1$ on a probability
space, then $\|X\|_{\psi_{1/d}} \le (2 e)^d M$. -/
theorem psiOrliczNorm_inv_nat_le_of_lp_moment_le {d : ℕ} (hd : 1 ≤ d)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    {M : ℝ} (hM : 0 ≤ M) (hint : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ M * p ^ d) :
    psiOrliczNorm (1 / (d : ℝ)) X μ ≤ (2 * Real.exp 1) ^ d * M := by
  rw [psiOrliczNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eOrliczPsiNorm_inv_nat_le_of_lp_moment_le hd hX hM hint hmom)

/-- **Centering $L^p$ bound on a probability space**: for $p \ge 1$ and $Z \in L^p(\mu)$,
$(\int |Z - \mathbb{E}Z|^p\,d\mu)^{1/p} \le 2 (\int |Z|^p\,d\mu)^{1/p}$. -/
theorem rpow_integral_abs_sub_integral_rpow_le {p : ℝ} (hp : 1 ≤ p)
    {Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : MemLp Z (ENNReal.ofReal p) μ) :
    (∫ ω, |Z ω - ∫ x, Z x ∂μ| ^ p ∂μ) ^ (1 / p) ≤ 2 * (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by simp [q, hp0]
  set c : ℝ := ∫ x, Z x ∂μ
  have htoReal : lpNorm (Z - fun _ : Ω ↦ c) q μ ≤ lpNorm Z q μ + lpNorm (fun _ : Ω ↦ c) q μ :=
    lpNorm_sub_le hZ (ENNReal.one_le_ofReal.mpr hp)
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top
      (hZ.sub (memLp_const c)).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hZ.aestronglyMeasurable,
    lpNorm_const hq0 (IsProbabilityMeasure.ne_zero μ) c, probReal_univ, Real.one_rpow, mul_one,
    ENNReal.toReal_ofReal hp0.le] at htoReal
  have hjensen : |c| ≤ (∫ ω, |Z ω| ^ p ∂μ) ^ (1 / p) :=
    (norm_integral_le_integral_norm Z).trans <|
      (by simp : ∫ x, |Z x| ∂μ = (∫ x, |Z x| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ))) ▸
        rpow_integral_abs_rpow_le_of_le zero_lt_one hp hZ
  simp only [Pi.sub_apply, Real.norm_eq_abs, one_div] at htoReal hjensen ⊢
  linarith

end SubWeibullMoments

section Witnesses

/-- **Non-vacuity witness on the symmetric Rademacher distribution**: for every integer $d \ge 1$,
the identity random variable under `TauCeti.Probability.rademacherMeasure` has unit $L^p$ moments
for all $p \ge 1$, belongs to $L^{\psi_{1/d}}$, and satisfies
$0 < \|X\|_{\psi_{1/d}} = (\log 2)^{-d} \le (2 e)^d$. -/
theorem subWeibullMoments_rademacher_witness (d : ℕ) (hd : 1 ≤ d) :
    let μ := TauCeti.Probability.rademacherMeasure
    MemOrliczPsi (1 / (d : ℝ)) (id : ℝ → ℝ) μ ∧
      psiOrliczNorm (1 / (d : ℝ)) (id : ℝ → ℝ) μ = 1 / (Real.log 2) ^ d ∧
      0 < psiOrliczNorm (1 / (d : ℝ)) (id : ℝ → ℝ) μ ∧
      (∀ p : ℝ, 1 ≤ p → (∫ x : ℝ, |x| ^ p ∂μ) ^ (1 / p) = 1) ∧
      1 / (Real.log 2) ^ d ≤ (2 * Real.exp 1) ^ d := by
  dsimp only
  set μ := TauCeti.Probability.rademacherMeasure
  have hd_pos : (0 : ℝ) < (d : ℝ) := mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hrad := memOrliczPsi_id_rademacherMeasure hα
  have hpsi : psiOrliczNorm (1 / (d : ℝ)) (id : ℝ → ℝ) μ = 1 / (Real.log 2) ^ d := by
    rw [hrad.2, one_div_one_div, Real.rpow_natCast]
  have hpos : 0 < psiOrliczNorm (1 / (d : ℝ)) (id : ℝ → ℝ) μ := by
    rw [hpsi]; exact div_pos one_pos (pow_pos (Real.log_pos one_lt_two) d)
  have hlp : ∀ p : ℝ, 1 ≤ p → (∫ x : ℝ, |x| ^ p ∂μ) ^ (1 / p) = 1 := fun p _ ↦ by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num [Real.one_rpow]
  have hbound : 1 / (Real.log 2) ^ d ≤ (2 * Real.exp 1) ^ d := by
    have h1 := psiOrliczNorm_inv_nat_le_of_lp_moment_le hd (μ := μ)
      measurable_id.aestronglyMeasurable zero_le_one
      (fun p _ ↦ TauCeti.Probability.integrable_rademacherMeasure _)
      (fun p hp ↦ by
        dsimp only [id_eq]
        rw [hlp p hp, one_mul]
        exact one_le_pow₀ hp)
    rwa [hpsi, mul_one] at h1
  exact ⟨hrad.1, hpsi, hpos, hlp, hbound⟩

/-- **Sharpness witness for the centering constant `2` at $p = 1$**: for every constant $C < 2$,
there exists a two-point Bernoulli probability measure $\mu$ on $\mathbb{R}$ such that the
identity map $Z(x) = x$ belongs to $L^1(\mu)$, satisfies $\int |Z|\,d\mu > 0$, and violates
$\int |Z - \int Z\,d\mu|\,d\mu \le C \int |Z|\,d\mu$. -/
theorem rpow_integral_abs_sub_integral_one_const_two_sharp {C : ℝ} (hC : C < 2) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ MemLp (id : ℝ → ℝ) 1 μ ∧
      0 < ∫ x : ℝ, |x| ∂μ ∧
      C * ∫ x : ℝ, |x| ∂μ < ∫ x : ℝ, |x - ∫ y : ℝ, y ∂μ| ∂μ := by
  set q : ℝ := min (1 / 2) ((2 - max C 0) / 4)
  have hmax : max C 0 < 2 := max_lt hC zero_lt_two
  have hq_pos : 0 < q := lt_min (by norm_num) (by linarith)
  have hq_half : q ≤ 1 / 2 := min_le_left _ _
  have hq_lt1 : q < 1 := hq_half.trans_lt (by norm_num)
  let qNN : ℝ≥0 := ⟨q, hq_pos.le⟩
  let rNN : ℝ≥0 := ⟨1 - q, (sub_pos.mpr hq_lt1).le⟩
  let μ : Measure ℝ :=
    (qNN : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (rNN : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have hqr : qNN + rNN = 1 := by ext; change q + (1 - q) = 1; ring
    rw [← ENNReal.coe_add, hqr, ENNReal.coe_one]
  have hint_dirac : ∀ (f : ℝ → ℝ) (a : ℝ) (c : ℝ≥0),
      Integrable f ((c : ℝ≥0∞) • Measure.dirac a) :=
    fun f a c ↦ (integrable_dirac (a := a) (f := f) ENNReal.coe_lt_top).smul_measure
      ENNReal.coe_ne_top
  have hint : ∀ f : ℝ → ℝ, Integrable f μ :=
    fun f ↦ (hint_dirac f 1 qNN).add_measure (hint_dirac f 0 rNN)
  have heval : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = q * f 1 + (1 - q) * f 0 := fun f ↦ by
    rw [integral_add_measure (hint_dirac f 1 qNN) (hint_dirac f 0 rNN),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
    rfl
  have hmem1 : MemLp (id : ℝ → ℝ) 1 μ := (memLp_one_iff_integrable).mpr (hint id)
  have habs : ∫ x : ℝ, |x| ∂μ = q := by
    rw [heval]; norm_num
  have hmean : ∫ y : ℝ, y ∂μ = q := by
    rw [heval]; ring
  have hcent : ∫ x : ℝ, |x - ∫ y : ℝ, y ∂μ| ∂μ = 2 * q * (1 - q) := by
    rw [hmean, heval, abs_of_pos (sub_pos.mpr hq_lt1), zero_sub, abs_neg, abs_of_pos hq_pos]
    ring
  refine ⟨μ, hprob, hmem1, habs ▸ hq_pos, ?_⟩
  rw [habs, hcent]
  have hq_ub : q ≤ (2 - max C 0) / 4 := min_le_right _ _
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hgt : C < 2 * (1 - q) := by linarith
  nlinarith

end Witnesses

end ProbabilityTheory

end
