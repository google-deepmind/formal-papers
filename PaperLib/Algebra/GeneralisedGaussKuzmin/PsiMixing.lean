module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantitative Khinchin–Lévy Concentration and Classical Gauss–Kuzmin Mixing

This module re-exports `PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing` (absolute
continuity equivalence, exponential $\psi$-mixing of cylinders and $\mathcal{F}_0^n$ events,
tail-$\sigma$-algebra total-variation convergence, `gaussMap^[2]` ergodicity, and the
single-digit tail bound) and establishes the quantitative Khinchin–Lévy theorem for regular
continued-fraction convergent denominators `Dynamics.convDen x k`:

1. **Exact Khinchin–Lévy logarithmic moment**: via the geometric expansion of `(1 + x)⁻¹` and
   term-by-term integration of `x ^ n * (-Real.log x)` on `[0, 1]`, we prove
   `∫ x in Icc 0 1, (-Real.log x) / (1 + x) = Real.pi ^ 2 / 12` and deduce
   `∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2)`.
2. **Exact Gauss-orbit product identity**: for every irrational `x ∈ [0, 1)` and `k : ℕ`,
   `∏ j ∈ Finset.range k, gaussMap^[j] x = 1 / (q_k(x) + T^k(x) * q_{k-1}(x))`, yielding the
   uniform logarithmic discrepancy bound
   `|Real.log (Dynamics.convDen x k) - ∑ j < k, (-Real.log (gaussMap^[j] x))| ≤ Real.log 2`.
3. **Quantitative Khinchin–Lévy concentration**: truncating `-Real.log x` at `δ_k = (k + 2)⁻²` and
   bounding the `L^2(gaussMeasure)` variance of the centered Birkhoff sum via exponential
   correlation decay (`abs_integral_comp_iterate_genGaussMap_mul_sub_le`), we prove that for every
   finite Borel measure `μ ≪ volume.restrict (Icc 0 1)` (or `μ ≪ gaussMeasure`),
   `μ.real {x ∈ Ico 0 1 | (k : ℝ) ^ (3 / 4) < |log q_k(x) - (π ^ 2 / (12 * log 2)) * k|} → 0`
   as `k → ∞`.
4. **Domain-authentic non-vacuity and sharpness witnesses**: concrete separation witnesses for
   `digitSigmaAlgebra`, `tailSigmaAlgebra`, and `μ ≪ volume.restrict (Icc 0 1)`.

## Main declarations

- `GenContFract.hasSum_alternating_inv_sq`, `GenContFract.setIntegral_neg_log_div_one_add_unit`,
  `GenContFract.integrable_neg_log_gaussMeasure`, `GenContFract.integral_neg_log_gaussMeasure`:
  exact Khinchin–Lévy logarithmic moment `π ^ 2 / (12 * log 2)`.
- `GenContFract.abs_cfDenSeq_mul_sub_cfNumSeq_eq_prod`,
  `GenContFract.mul_cfDenSeq_add_iterate_gaussMap_mul_cfDenPrev`,
  `GenContFract.abs_log_convDen_sub_sum_neg_log_le`: exact Gauss-orbit product identity and
  `log 2` discrepancy bound for `Dynamics.convDen x k`.
- `GenContFract.tendsto_gaussMeasure_real_abs_log_convDen_sub_gt`,
  `GenContFract.tendsto_measureReal_abs_log_convDen_sub_gt_of_ac`,
  `GenContFract.tendsto_measureReal_abs_log_convDen_sub_gt`: quantitative Khinchin–Lévy
  concentration at scale `k ^ (3 / 4)` for `gaussMeasure`, `μ ≪ gaussMeasure`, and
  `μ ≪ volume.restrict (Icc 0 1)`.
- `GenContFract.exists_digitSigmaAlgebra_measurable_and_not`,
  `GenContFract.exists_measure_ac_volume_and_not`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### 1. Exact Khinchin–Lévy Logarithmic Moment -/

section KhinchinLevyMoment

private lemma intervalIntegrable_pow_mul_neg_log (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n * (-Real.log x)) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, ← integrableOn_Icc_iff_integrableOn_Ioc]
  have hlog : IntegrableOn Real.log (Icc 0 b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      intervalIntegral.intervalIntegrable_log'
  have hmul : IntegrableOn (fun x : ℝ ↦ Real.log x * (-(x ^ n))) (Icc 0 b) :=
    hlog.mul_continuousOn ((continuous_pow n).neg.continuousOn) isCompact_Icc
  exact hmul.congr_fun (fun x _ ↦ by ring) measurableSet_Icc

private lemma integral_pow_mul_neg_log_zero_to (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in (0 : ℝ)..b, x ^ n * (-Real.log x) =
      b ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - (b ^ (n + 1) * Real.log b) / ((n : ℝ) + 1) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt F (x ^ n * (-Real.log x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
      have hp := hasDerivAt_pow (n + 1) x
      rwa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
    have hmul : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * Real.log t)
        (((n : ℝ) + 1) * x ^ n * Real.log x + x ^ (n + 1) * x⁻¹) x :=
      hpow.mul (Real.hasDerivAt_log hx0)
    have hF : HasDerivAt F
        ((((n : ℝ) + 1) * x ^ n) / ((n : ℝ) + 1) ^ 2 -
          (((n : ℝ) + 1) * x ^ n * Real.log x + x ^ (n + 1) * x⁻¹) / ((n : ℝ) + 1)) x :=
      (hpow.div_const _).sub (hmul.div_const _)
    convert hF using 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ x n, mul_assoc (x ^ n) x x⁻¹, mul_inv_cancel₀ hx0, mul_one]
    field_simp [hn1]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) 0 := by fun_prop
      simpa only [zero_pow (Nat.succ_ne_zero n), zero_div] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hpow0 : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[>] 0) (𝓝 (0 ^ n)) :=
        ((continuous_pow n).tendsto 0).mono_left nhdsWithin_le_nhds
      have hml := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hprod : Tendsto (fun x : ℝ ↦ x ^ n * (Real.log x * x)) (𝓝[>] 0) (𝓝 (0 ^ n * 0)) :=
        hpow0.mul (by simpa only [Real.rpow_one] using hml)
      have heq : (fun x : ℝ ↦ (x ^ (n + 1) * Real.log x) / ((n : ℝ) + 1)) =
          fun x : ℝ ↦ (x ^ n * (Real.log x * x)) / ((n : ℝ) + 1) := by
        ext x; rw [pow_succ]; ring
      rw [heq]
      simpa only [mul_zero, zero_div] using hprod.div_const ((n : ℝ) + 1)
    simpa only [sub_zero] using h1.sub h2
  have hlimb : Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
    have hc : ContinuousAt F b := by
      unfold F
      exact (((continuous_pow (n + 1)).div_const _).continuousAt).sub
        ((((continuous_pow (n + 1)).continuousAt.mul (Real.continuousAt_log hb.ne'))).div_const _)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    hF_deriv (intervalIntegrable_pow_mul_neg_log n hb.le) hlim0 hlimb

private lemma setIntegral_pow_mul_neg_log_unit (n : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ n * (-Real.log x) = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow_mul_neg_log_zero_to n zero_lt_one]
  simp

/-- Exact alternating Basel sum `∑_{n=0}^∞ (-1)^n / (n + 1)^2 = π^2 / 12`. -/
theorem hasSum_alternating_inv_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2
  have hpos : HasSum f (Real.pi ^ 2 / 6) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have heq : (fun x : ℕ ↦ (1 : ℝ) / ((x + 1 : ℕ) : ℝ) ^ 2) = f := by
      ext x; dsimp only [f]; rw [Nat.cast_add, Nat.cast_one]
    rw [heq] at hs
    simpa only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] using hs
  have hs_all : Summable f := hpos.summable
  have hs_alt : Summable g :=
    hs_all.of_norm_bounded fun n ↦ by
      dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity)]
  have hs_ev : Summable fun k : ℕ ↦ f (2 * k) := hs_all.comp_injective fun a b h ↦ by omega
  have hs_od : Summable fun k : ℕ ↦ f (2 * k + 1) := hs_all.comp_injective fun a b h ↦ by omega
  have hsum_split : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 6 := by
    rw [tsum_even_add_odd hs_ev hs_od, hpos.tsum_eq]
  have hod_eq : (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 24 := by
    have h4 : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * f k := by
      ext k; dsimp only [f]
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2k : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [h2k]
      field_simp [hne]
      ring
    rw [h4, tsum_mul_left, hpos.tsum_eq]
    ring
  have halt_ev : Summable fun k : ℕ ↦ g (2 * k) := hs_alt.comp_injective fun a b h ↦ by omega
  have halt_od : Summable fun k : ℕ ↦ g (2 * k + 1) := hs_alt.comp_injective fun a b h ↦ by omega
  have halt_sum : (∑' n : ℕ, g n) = Real.pi ^ 2 / 12 := by
    rw [← tsum_even_add_odd halt_ev halt_od]
    have h1 : (fun k : ℕ ↦ g (2 * k)) = fun k : ℕ ↦ f (2 * k) := by
      ext k; dsimp only [f, g]; rw [pow_mul, neg_one_sq, one_pow]
    have h2 : (fun k : ℕ ↦ g (2 * k + 1)) = fun k : ℕ ↦ -f (2 * k + 1) := by
      ext k; dsimp only [f, g]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    rw [h1, h2, tsum_neg]
    linarith
  exact halt_sum ▸ hs_alt.hasSum

/-- Exact integral `∫ x in [0, 1], (-Real.log x) / (1 + x) = π^2 / 12`. -/
theorem setIntegral_neg_log_div_one_add_unit :
    ∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x) = Real.pi ^ 2 / 12 := by
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
  let F : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * (x ^ n * (-Real.log x))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ₀ := fun n ↦ by
    have hi := intervalIntegrable_pow_mul_neg_log n zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_Icc_iff_integrableOn_Ioc] at hi
    exact hi.const_mul ((-1 : ℝ) ^ n)
  have hF_norm : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ₀ = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have h_ae : ∀ᵐ x ∂μ₀, ‖F n x‖ = x ^ n * (-Real.log x) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
      rcases hx.1.eq_or_lt with rfl | _
      · cases n <;> simp
      · exact mul_nonneg (pow_nonneg hx.1 n) (neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2))
    rw [integral_congr_ae h_ae]
    exact setIntegral_pow_mul_neg_log_unit n
  have hF_sum : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ₀ := by
    simp_rw [hF_norm]
    exact (hasSum_alternating_inv_sq.summable.abs).congr fun n ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have h_geom : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ F n x) ((-Real.log x) / (1 + x)) := by
    intro x hx
    have hnorm : ‖-x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]; exact hx.2
    have hsum : HasSum (fun n : ℕ ↦ (-x) ^ n) (1 / (1 + x)) := by
      simpa only [sub_neg_eq_add, one_div] using hasSum_geometric_of_norm_lt_one hnorm
    have hmul := hsum.mul_right (-Real.log x)
    rw [show (1 / (1 + x)) * (-Real.log x) = (-Real.log x) / (1 + x) by ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [F]; rw [neg_pow]; ring
  have h_hasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have h_ae_sum : (fun x : ℝ ↦ ∑' n : ℕ, F n x) =ᵐ[μ₀] fun x : ℝ ↦ (-Real.log x) / (1 + x) := by
    have hae_Ioo : ∀ᵐ x ∂μ₀, x ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hdiff : {x : ℝ | x ∉ Ioo (0 : ℝ) 1} ∩ Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
        intro x ⟨hnot, hIcc⟩
        by_contra hnot01
        apply hnot
        have h0 : x ≠ 0 := fun h ↦ hnot01 (Or.inl h)
        have h1 : x ≠ 1 := fun h ↦ hnot01 (Or.inr h)
        exact ⟨lt_of_le_of_ne hIcc.1 h0.symm, lt_of_le_of_ne hIcc.2 h1⟩
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null hdiff ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
    filter_upwards [hae_Ioo] with x hx
    exact (h_geom x hx).tsum_eq
  rw [integral_congr_ae h_ae_sum] at h_hasSum
  have h_lhs : (fun n : ℕ ↦ ∫ x, F n x ∂μ₀) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
    ext n
    dsimp only [F]
    rw [integral_const_mul, setIntegral_pow_mul_neg_log_unit n]
    ring
  rw [h_lhs] at h_hasSum
  change HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)
    (∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x)) at h_hasSum
  exact h_hasSum.unique hasSum_alternating_inv_sq

/-- Integrability of `x ↦ -Real.log x` against `gaussMeasure`. -/
theorem integrable_neg_log_gaussMeasure :
    Integrable (fun x : ℝ ↦ -Real.log x) gaussMeasure := by
  have hlog_int : IntegrableOn (fun x : ℝ ↦ -Real.log x) (Icc 0 1) := by
    have hi := intervalIntegrable_pow_mul_neg_log 0 zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_Icc_iff_integrableOn_Ioc] at hi
    simpa only [pow_zero, one_mul] using hi
  have hdens_int : IntegrableOn (fun x : ℝ ↦ (-Real.log x) * genGaussDensity 1 x) (Icc 0 1) := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (-Real.log x) * genGaussDensity 1 x)
        (volume.restrict (Icc 0 1)) :=
      Real.measurable_log.neg.aestronglyMeasurable.mul
        (measurable_genGaussDensity 1).aestronglyMeasurable
    refine (hlog_int.const_mul 2).mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hgd_nn : 0 ≤ genGaussDensity 1 x := genGaussDensity_nonneg zero_lt_one hx.1
    have hgd_le : genGaussDensity 1 x ≤ (Real.log 2)⁻¹ := by
      rw [← gaussDensity_def, gaussDensity_eq,
        inv_le_inv₀ (mul_pos hlog_pos (by linarith [hx.1])) hlog_pos]
      nlinarith [hx.1]
    have hlog_lt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hgd_le2 : genGaussDensity 1 x ≤ 2 := hgd_le.trans (by
      rw [inv_le_comm₀ hlog_pos (by norm_num)]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd_nn]
    rcases hx.1.eq_or_lt with rfl | hpos
    · simp
    · have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hpos.le hx.2)
      rw [abs_of_nonneg hnl]
      nlinarith
  rw [gaussMeasure_def, genGaussMeasure_def]
  refine (integrable_withDensity_iff ((measurable_genGaussDensity 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  refine hdens_int.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  dsimp only
  rw [ENNReal.toReal_ofReal (genGaussDensity_nonneg zero_lt_one hx.1), mul_comm]

/-- **Exact Khinchin–Lévy logarithmic moment**:
`∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2)`. -/
theorem integral_neg_log_gaussMeasure :
    ∫ x : ℝ, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := by
  rw [integral_gaussMeasure_real]
  have heq : (∫ x in Icc (0 : ℝ) 1, (-Real.log x) * gaussDensity x) =
      (Real.log 2)⁻¹ * ∫ x in Icc (0 : ℝ) 1, (-Real.log x) / (1 + x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [gaussDensity_eq, mul_inv]
    ring
  rw [heq, setIntegral_neg_log_div_one_add_unit]
  ring

end KhinchinLevyMoment

/-! ### 2. Exact Gauss-Orbit Product Identity and `log q_k` Discrepancy -/

section ConvergentProductIdentity

private lemma cfDenSeq_mul_sub_cfNumSeq_eq_prod {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) :
    ∀ k : ℕ,
      (cfDenSeq (cfDigit x) k : ℝ) * x - (cfNumSeq (cfDigit x) k : ℝ) =
        (-1 : ℝ) ^ k * ∏ j ∈ Finset.range (k + 1), gaussMap^[j] x := by
  have hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | m
    · simp [Finset.range_one]
    · simp only [cfDenSeq_one, cfNumSeq_one, cfDigit_zero, zero_mul, zero_add, Nat.cast_one,
        pow_one, neg_one_mul, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
        Function.iterate_zero, id_eq, Function.iterate_one]
      have hx_pos : 0 < x := by
        simpa only [Function.iterate_zero, id_eq] using
          (one_le_cfDigit_succ_iff hx 0).mp (hd 1 le_rfl)
      have hgm := gaussDigit_add_gaussMap x
      rw [← Function.iterate_zero_apply gaussMap x, ← cfDigit_succ_cast_real hx 0,
        Function.iterate_zero_apply] at hgm
      have hmul : ((cfDigit x 1 : ℝ) + gaussMap x) * x = x⁻¹ * x := congrArg (· * x) hgm
      rw [inv_mul_cancel₀ hx_pos.ne'] at hmul
      linarith
    · have ihm1 := ih (m + 1) (by omega)
      have ihm := ih m (by omega)
      rw [cfDenSeq_add_two, cfNumSeq_add_two]
      push_cast
      have hlin :
          (((cfDigit x (m + 2) : ℝ) * cfDenSeq (cfDigit x) (m + 1) + cfDenSeq (cfDigit x) m) * x -
            ((cfDigit x (m + 2) : ℝ) * cfNumSeq (cfDigit x) (m + 1) + cfNumSeq (cfDigit x) m)) =
          (cfDigit x (m + 2) : ℝ) *
            ((cfDenSeq (cfDigit x) (m + 1) : ℝ) * x - cfNumSeq (cfDigit x) (m + 1)) +
            ((cfDenSeq (cfDigit x) m : ℝ) * x - cfNumSeq (cfDigit x) m) := by ring
      rw [hlin, ihm1, ihm]
      let P : ℝ := ∏ j ∈ Finset.range (m + 1), gaussMap^[j] x
      let y : ℝ := gaussMap^[m + 1] x
      have hy_pos : 0 < y := (one_le_cfDigit_succ_iff hx (m + 1)).mp (hd (m + 2) (by omega))
      have hgm := gaussDigit_add_gaussMap y
      rw [← cfDigit_succ_cast_real hx (m + 1)] at hgm
      have hmul : ((cfDigit x (m + 2) : ℝ) + gaussMap y) * y = y⁻¹ * y := congrArg (· * y) hgm
      rw [inv_mul_cancel₀ hy_pos.ne'] at hmul
      have hP1 : (∏ j ∈ Finset.range (m + 1 + 1), gaussMap^[j] x) = P * y :=
        Finset.prod_range_succ _ (m + 1)
      have hP2 : (∏ j ∈ Finset.range (m + 2 + 1), gaussMap^[j] x) = P * y * gaussMap y := by
        rw [Finset.prod_range_succ, hP1, Function.iterate_succ_apply']
      rw [hP1, hP2]
      have hy_rel : (cfDigit x (m + 2) : ℝ) * y - 1 = -(y * gaussMap y) := by linarith
      calc (cfDigit x (m + 2) : ℝ) * ((-1 : ℝ) ^ (m + 1) * (P * y)) + (-1 : ℝ) ^ m * P
          = (-1 : ℝ) ^ (m + 1) * P * ((cfDigit x (m + 2) : ℝ) * y - 1) := by
            rw [pow_succ (-1 : ℝ) m]; ring
        _ = (-1 : ℝ) ^ (m + 1) * P * (-(y * gaussMap y)) := by rw [hy_rel]
        _ = (-1 : ℝ) ^ (m + 2) * (P * y * gaussMap y) := by
            rw [pow_succ (-1 : ℝ) (m + 1)]; ring

/-- Exact error identity `|q_k(x) * x - p_k(x)| = ∏_{j=0}^k T^j(x)` for irrational
`x ∈ [0, 1)`. -/
theorem abs_cfDenSeq_mul_sub_cfNumSeq_eq_prod {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    |(cfDenSeq (cfDigit x) k : ℝ) * x - (cfNumSeq (cfDigit x) k : ℝ)| =
      ∏ j ∈ Finset.range (k + 1), gaussMap^[j] x := by
  rw [cfDenSeq_mul_sub_cfNumSeq_eq_prod hx hirr k, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg]
  exact Finset.prod_nonneg fun j _ ↦ (iterate_gaussMap_mem_Ico hx j).1

/-- **Exact Gauss-orbit product identity**: for irrational `x ∈ [0, 1)` and every `k : ℕ`,
`∏_{j < k} T^j(x) = 1 / (q_k(x) + T^k(x) * q_{k-1}(x))`. -/
theorem mul_cfDenSeq_add_iterate_gaussMap_mul_cfDenPrev {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    (∏ j ∈ Finset.range k, gaussMap^[j] x) =
      1 / ((cfDenSeq (cfDigit x) k : ℝ) + gaussMap^[k] x * (cfDenPrev (cfDigit x) k : ℝ)) := by
  rcases k with _ | m
  · simp
  · have hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
    have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (m + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have hy_pos : 0 < gaussMap^[m + 1] x :=
      (one_le_cfDigit_succ_iff hx (m + 1)).mp (hd (m + 2) (by omega))
    have herr := sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx (by omega : 1 ≤ m + 1)
      fun j hj _ ↦ hd j hj
    rw [Nat.add_sub_cancel] at herr
    have hmul : (cfDenSeq (cfDigit x) (m + 1) : ℝ) *
        (x - (cfNumSeq (cfDigit x) (m + 1) : ℝ) / cfDenSeq (cfDigit x) (m + 1)) =
        (cfDenSeq (cfDigit x) (m + 1) : ℝ) * x - cfNumSeq (cfDigit x) (m + 1) := by
      field_simp [hq_pos.ne']
    rw [herr] at hmul
    have hdiv : (cfDenSeq (cfDigit x) (m + 1) : ℝ) *
        ((-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x / ((cfDenSeq (cfDigit x) (m + 1) : ℝ) *
          ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x *
            (cfDenSeq (cfDigit x) m : ℝ)))) =
        (-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x /
          ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x *
            (cfDenSeq (cfDigit x) m : ℝ)) := by
      have hden_pos : 0 < (cfDenSeq (cfDigit x) (m + 1) : ℝ) +
          gaussMap^[m + 1] x * (cfDenSeq (cfDigit x) m : ℝ) := by positivity
      field_simp [hq_pos.ne', hden_pos.ne']
    rw [hdiv] at hmul
    have hprod := cfDenSeq_mul_sub_cfNumSeq_eq_prod hx hirr (m + 1)
    rw [Finset.prod_range_succ] at hprod
    have heq : (-1 : ℝ) ^ (m + 1) *
        ((∏ j ∈ Finset.range (m + 1), gaussMap^[j] x) * gaussMap^[m + 1] x) =
        (-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x /
          ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x *
            (cfDenSeq (cfDigit x) m : ℝ)) := by
      rw [← hprod, ← hmul]
    have hcanc : (-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hy_pos.ne'
    have heq' : ((-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x) *
        (∏ j ∈ Finset.range (m + 1), gaussMap^[j] x) =
        ((-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x) *
          (1 / ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x *
            (cfDenSeq (cfDigit x) m : ℝ))) := by
      calc _ = (-1 : ℝ) ^ (m + 1) *
            ((∏ j ∈ Finset.range (m + 1), gaussMap^[j] x) * gaussMap^[m + 1] x) := by ring
        _ = (-1 : ℝ) ^ (m + 1) * gaussMap^[m + 1] x /
            ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x *
              (cfDenSeq (cfDigit x) m : ℝ)) := heq
        _ = _ := by ring
    rw [cfDenPrev_succ]
    exact mul_left_cancel₀ hcanc heq'

/-- **Exact logarithmic discrepancy bound**: for every irrational `x ∈ [0, 1)` and `k : ℕ`,
`|Real.log (Dynamics.convDen x k) - ∑ j ∈ Finset.range k, (-Real.log (gaussMap^[j] x))| ≤
  Real.log 2`. -/
theorem abs_log_convDen_sub_sum_neg_log_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    |Real.log (Dynamics.convDen x k : ℝ) -
        ∑ j ∈ Finset.range k, (-Real.log (gaussMap^[j] x))| ≤ Real.log 2 := by
  have hd : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  rw [← cfDenSeq_cfDigit_eq_convDen hx k]
  have hprod := mul_cfDenSeq_add_iterate_gaussMap_mul_cfDenPrev hx hirr k
  have hj_pos : ∀ j ∈ Finset.range k, gaussMap^[j] x ≠ 0 := fun j _ ↦
    ((one_le_cfDigit_succ_iff hx j).mp (hd (j + 1) (by omega))).ne'
  have hlog_prod :
      Real.log (∏ j ∈ Finset.range k, gaussMap^[j] x) =
        ∑ j ∈ Finset.range k, Real.log (gaussMap^[j] x) :=
    Real.log_prod hj_pos
  let q : ℝ := cfDenSeq (cfDigit x) k
  let q' : ℝ := cfDenPrev (cfDigit x) k
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ hd j hj)
  have hqp : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq fun j hj _ ↦ hd j hj)
  have hiter := iterate_gaussMap_mem_Ico hx k
  have hD_lo : q ≤ q + gaussMap^[k] x * q' :=
    le_add_of_nonneg_right (mul_nonneg hiter.1 hqp)
  have hD_hi : q + gaussMap^[k] x * q' ≤ 2 * q := by
    have h1 : gaussMap^[k] x * q' ≤ 1 * q :=
      mul_le_mul hiter.2.le hq_le hqp zero_le_one
    linarith
  have hD_pos : 0 < q + gaussMap^[k] x * q' := lt_of_lt_of_le hq hD_lo
  have hsum_eq : ∑ j ∈ Finset.range k, (-Real.log (gaussMap^[j] x)) =
      Real.log (q + gaussMap^[k] x * q') := by
    rw [Finset.sum_neg_distrib, ← hlog_prod, hprod, one_div, Real.log_inv]
    ring
  rw [hsum_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq hD_lo))]
  have hlog_hi : Real.log (q + gaussMap^[k] x * q') ≤ Real.log 2 + Real.log q := by
    rw [← Real.log_mul (by norm_num) hq.ne']
    exact Real.log_le_log hD_pos hD_hi
  linarith

end ConvergentProductIdentity

/-! ### 3. Quantitative Khinchin–Lévy Concentration -/

section KhinchinLevyConcentration

private noncomputable def truncNegLog (δ x : ℝ) : ℝ := -Real.log (max x δ)

private lemma truncNegLog_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ truncNegLog δ x ∧ truncNegLog δ x ≤ -Real.log δ := by
  have hmax_ge : δ ≤ max x δ := le_max_right x δ
  have hmax_le : max x δ ≤ 1 := max_le hx.2 hδ1
  have hmax_pos : 0 < max x δ := lt_of_lt_of_le hδ0 hmax_ge
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hmax_pos.le hmax_le),
    neg_le_neg (Real.log_le_log hδ0 hmax_ge)⟩

private lemma lipschitzOnWith_truncNegLog {δ : ℝ} (hδ0 : 0 < δ) :
    LipschitzOnWith (Real.toNNReal δ⁻¹) (truncNegLog δ) (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hδ0.le)]
  have hlog_pair : ∀ u v : ℝ, δ ≤ u → u ≤ v → |Real.log u - Real.log v| ≤ δ⁻¹ * |u - v| := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv), ← Real.log_div hv_pos.ne' hu_pos.ne']
    have h1 : Real.log (v / u) ≤ (v - u) / u :=
      (Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)).trans_eq (by field_simp [hu_pos.ne'])
    calc Real.log (v / u) ≤ (v - u) / u := h1
      _ = u⁻¹ * (v - u) := by rw [div_eq_inv_mul, mul_comm]
      _ ≤ δ⁻¹ * (v - u) := mul_le_mul_of_nonneg_right (inv_anti₀ hδ0 hu) (sub_nonneg.mpr huv)
  have hmax_lip : |max x δ - max y δ| ≤ |x - y| := by
    rcases le_total x δ with hx | hx <;> rcases le_total y δ with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy]
  dsimp only [truncNegLog]
  rw [neg_sub_neg, abs_sub_comm]
  have h_abs : |Real.log (max x δ) - Real.log (max y δ)| ≤ δ⁻¹ * |max x δ - max y δ| := by
    rcases le_total (max x δ) (max y δ) with hxy | hyx
    · exact hlog_pair _ _ (le_max_right _ _) hxy
    · rw [abs_sub_comm, abs_sub_comm (max x δ) (max y δ)]
      exact hlog_pair _ _ (le_max_right _ _) hyx
  exact h_abs.trans (mul_le_mul_of_nonneg_left hmax_lip (inv_nonneg.mpr hδ0.le))

private lemma integral_neg_log_sub_truncNegLog_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |(∫ x, (-Real.log x) ∂gaussMeasure) - ∫ x, truncNegLog δ x ∂gaussMeasure| ≤
      2 * (δ - δ * Real.log δ) := by
  have htrunc_cont : ContinuousOn (truncNegLog δ) (Icc 0 1) :=
    (lipschitzOnWith_truncNegLog hδ0).continuousOn
  have htrunc_int : Integrable (truncNegLog δ) gaussMeasure := by
    rw [gaussMeasure_def]; exact integrable_genGaussMeasure_of_continuousOn zero_lt_one htrunc_cont
  have hlog_int : Integrable (fun x : ℝ ↦ -Real.log x) gaussMeasure :=
    integrable_neg_log_gaussMeasure
  rw [← integral_sub hlog_int htrunc_int, integral_gaussMeasure_real]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdens_le2 : ∀ x ∈ Icc (0 : ℝ) 1, gaussDensity x ≤ 2 := fun x hx ↦ by
    rw [gaussDensity_eq]
    have h1 : (2 : ℝ)⁻¹ ≤ Real.log 2 * (1 + x) := by nlinarith [hx.1]
    rw [inv_le_comm₀ (mul_pos hlog_pos (by linarith [hx.1])) (by norm_num)]
    exact h1
  have h_integrable_diff :
      IntegrableOn (fun x ↦ (-Real.log x - truncNegLog δ x) * gaussDensity x) (Icc 0 1) := by
    have h_eq := hlog_int.sub htrunc_int
    rw [gaussMeasure_def, genGaussMeasure_def] at h_eq
    have h' := (integrable_withDensity_iff ((measurable_genGaussDensity 1).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h_eq
    refine IntegrableOn.congr_fun h' (fun x hx ↦ ?_) measurableSet_Icc
    dsimp only [Pi.sub_apply]
    rw [ENNReal.toReal_ofReal (genGaussDensity_nonneg zero_lt_one hx.1), gaussDensity_def, mul_comm]
  have h_split : (∫ x in Icc (0 : ℝ) 1, (-Real.log x - truncNegLog δ x) * gaussDensity x) =
      (∫ x in Ioc (0 : ℝ) δ, (-Real.log x - truncNegLog δ x) * gaussDensity x) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := δ)]
    · have hzero : ∫ x in δ..1, (-Real.log x - truncNegLog δ x) * gaussDensity x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hδ1] at hx
        simp [truncNegLog, max_eq_left hx.1]
      rw [hzero, add_zero, intervalIntegral.integral_of_le hδ0.le]
    · have hfull : IntervalIntegrable (fun x ↦ (-Real.log x - truncNegLog δ x) * gaussDensity x)
          volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
          ← integrableOn_Icc_iff_integrableOn_Ioc]
        exact h_integrable_diff
      exact hfull.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hδ0.le, hδ1⟩))
    · have hcont : ContinuousOn (fun x ↦ (-Real.log x - truncNegLog δ x) * gaussDensity x)
          (uIcc δ 1) := by
        rw [uIcc_of_le hδ1]
        refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
        simp [truncNegLog, max_eq_left hx.1]
      exact hcont.intervalIntegrable
  have hnonneg : ∀ x ∈ Ioc (0 : ℝ) δ,
      0 ≤ (-Real.log x - truncNegLog δ x) * gaussDensity x := fun x hx ↦ by
    have h1 : x ≤ max x δ := le_max_left x δ
    have h2 : Real.log x ≤ Real.log (max x δ) := Real.log_le_log hx.1 h1
    have h3 : 0 ≤ -Real.log x - truncNegLog δ x := by dsimp only [truncNegLog]; linarith
    have h4 : 0 ≤ gaussDensity x := by
      rw [gaussDensity_def]; exact genGaussDensity_nonneg zero_lt_one hx.1.le
    exact mul_nonneg h3 h4
  have hle_2log : ∀ x ∈ Ioc (0 : ℝ) δ,
      (-Real.log x - truncNegLog δ x) * gaussDensity x ≤ 2 * (-Real.log x) := fun x hx ↦ by
    have hIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hδ1⟩
    have hgd_nn : 0 ≤ gaussDensity x := by
      rw [gaussDensity_def]; exact genGaussDensity_nonneg zero_lt_one hIcc.1
    have hdiff_le : -Real.log x - truncNegLog δ x ≤ -Real.log x := by
      linarith [(truncNegLog_bounds hδ0 hδ1 hIcc).1]
    have h1 : (-Real.log x - truncNegLog δ x) * gaussDensity x ≤ (-Real.log x) * gaussDensity x :=
      mul_le_mul_of_nonneg_right hdiff_le hgd_nn
    have hneg_log_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hIcc.1 hIcc.2)
    have h2 : (-Real.log x) * gaussDensity x ≤ (-Real.log x) * 2 :=
      mul_le_mul_of_nonneg_left (hdens_le2 x hIcc) hneg_log_nn
    linarith
  have hint_2log : ∫ x in Ioc (0 : ℝ) δ, (2 * (-Real.log x)) = 2 * (δ - δ * Real.log δ) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ0.le]
    have hi := integral_pow_mul_neg_log_zero_to 0 hδ0
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, one_pow, div_one] at hi
    rw [hi]
  have hint_lhs : IntegrableOn (fun x ↦ (-Real.log x - truncNegLog δ x) * gaussDensity x)
      (Ioc 0 δ) :=
    h_integrable_diff.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hδ1))
  have hint_rhs : IntegrableOn (fun x ↦ 2 * (-Real.log x)) (Ioc 0 δ) := by
    have hi := intervalIntegrable_pow_mul_neg_log 0 hδ0.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le] at hi
    change Integrable (fun x ↦ 2 * (-Real.log x)) (volume.restrict (Ioc 0 δ))
    simpa only [pow_zero, one_mul] using hi.const_mul 2
  rw [h_split, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc hnonneg)]
  calc ∫ x in Ioc (0 : ℝ) δ, (-Real.log x - truncNegLog δ x) * gaussDensity x
      ≤ ∫ x in Ioc (0 : ℝ) δ, 2 * (-Real.log x) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hle_2log
    _ = 2 * (δ - δ * Real.log δ) := hint_2log

private lemma tendsto_pow_mul_cast_pow_nhds_zero (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (23 / 24 : ℝ) ^ m * ((m : ℝ) + 1) ^ d) atTop (𝓝 0) := by
  have h1 : (1 : ℝ) < (24 / 23 : ℝ) := by norm_num
  have hshift := (tendsto_pow_const_div_const_pow_of_one_lt d h1).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto
      (fun m : ℕ ↦ (24 / 23 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ d / (24 / 23 : ℝ) ^ (m + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using hshift.const_mul (24 / 23 : ℝ)
  refine hlim.congr fun m ↦ ?_
  push_cast
  rw [pow_succ (24 / 23 : ℝ) m]
  have hinv : (23 / 24 : ℝ) ^ m = ((24 / 23 : ℝ) ^ m)⁻¹ := by rw [← inv_pow]; norm_num
  rw [hinv]
  field_simp

private lemma gaussMeasure_real_Ico_zero_le (δ : ℝ) (hδ0 : 0 ≤ δ) :
    gaussMeasure.real (Ico 0 δ) ≤ 2 * δ := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one measurableSet_Ico]
  calc ∫ x in Ico 0 δ ∩ Icc 0 1, genGaussDensity 1 x
      ≤ ∫ _ in Ico 0 δ ∩ Icc 0 1, (2 : ℝ) := by
        refine setIntegral_mono_on
          ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set inter_subset_right)
          (integrableOn_const (measure_mono inter_subset_right |>.trans_lt measure_Icc_lt_top).ne)
          (measurableSet_Ico.inter measurableSet_Icc) fun x hx ↦ ?_
        rw [genGaussDensity_def, genGaussNormConst_one, div_eq_mul_inv]
        have h1 : (2 : ℝ)⁻¹ ≤ Real.log 2 * (1 + x) := by nlinarith [hx.2.1]
        rw [← mul_inv, inv_le_comm₀ (mul_pos hlog_pos (by linarith [hx.2.1])) (by norm_num)]
        simpa only [inv_inv] using h1
    _ = 2 * volume.real (Ico 0 δ ∩ Icc 0 1) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * volume.real (Ico 0 δ) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact measureReal_mono inter_subset_left
          (h₂ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    _ = 2 * δ := by
        rw [measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hδ0]

private lemma l2_centered_truncNegLog_bound (k : ℕ) :
    let δ : ℝ := 1 / ((k : ℝ) + 2) ^ 2
    let g : ℝ → ℝ := fun x ↦ truncNegLog δ x - ∫ y, truncNegLog δ y ∂gaussMeasure
    ∫ x, (∑ j ∈ Finset.range k, g (gaussMap^[j] x)) ^ 2 ∂gaussMeasure ≤
      (k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
          (2 * Real.log ((k : ℝ) + 2)) ^ 2 +
        (k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ))) *
          ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2))) := by
  intro δ g
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hg_lip : LipschitzOnWith (Real.toNNReal δ⁻¹) g (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using
      (lipschitzOnWith_truncNegLog hδ0).dist_le_mul x hx y hy
  have hg_int : Integrable g gaussMeasure := by
    rw [gaussMeasure_def]
    exact integrable_genGaussMeasure_of_continuousOn zero_lt_one hg_lip.continuousOn
  have hg_mean : ∫ y, g y ∂gaussMeasure = 0 := by
    dsimp only [g]
    have ht_int : Integrable (truncNegLog δ) gaussMeasure := by
      rw [gaussMeasure_def]
      exact integrable_genGaussMeasure_of_continuousOn zero_lt_one
        (lipschitzOnWith_truncNegLog hδ0).continuousOn
    rw [integral_sub ht_int (integrable_const _)]
    simp
  have hg_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ 2 * Real.log ((k : ℝ) + 2) := by
    intro y hy
    have h_logδ : -Real.log δ = 2 * Real.log ((k : ℝ) + 2) := by
      dsimp only [δ]; rw [one_div, Real.log_inv, neg_neg, Real.log_pow]; norm_num
    have hy_b := truncNegLog_bounds hδ0 hδ1 hy
    have hae01 : ∀ᵐ z ∂gaussMeasure, z ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact gaussMeasure_compl_Icc
    have ht_int : Integrable (truncNegLog δ) gaussMeasure := by
      rw [gaussMeasure_def]
      exact integrable_genGaussMeasure_of_continuousOn zero_lt_one
        (lipschitzOnWith_truncNegLog hδ0).continuousOn
    have hm_nn : 0 ≤ ∫ z, truncNegLog δ z ∂gaussMeasure :=
      integral_nonneg_of_ae (hae01.mono fun z hz ↦ (truncNegLog_bounds hδ0 hδ1 hz).1)
    have hm_le : ∫ z, truncNegLog δ z ∂gaussMeasure ≤ -Real.log δ := by
      calc ∫ z, truncNegLog δ z ∂gaussMeasure
          ≤ ∫ _ : ℝ, (-Real.log δ) ∂gaussMeasure :=
            integral_mono_ae ht_int (integrable_const _)
              (hae01.mono fun z hz ↦ (truncNegLog_bounds hδ0 hδ1 hz).2)
        _ = -Real.log δ := by simp
    rw [← h_logδ, abs_le]
    constructor <;> linarith
  have hg_comp : ∀ j : ℕ, Integrable (fun x ↦ g (gaussMap^[j] x)) gaussMeasure := fun j ↦
    (measurePreserving_gaussMap.iterate j).integrable_comp_of_integrable hg_int
  have hg_prod_int : ∀ i j : ℕ,
      Integrable (fun x ↦ g (gaussMap^[i] x) * g (gaussMap^[j] x)) gaussMeasure := fun i j ↦ by
    have hae01 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact gaussMeasure_compl_Icc
    have h_bdd_i : ∀ᵐ x ∂gaussMeasure, ‖g (gaussMap^[i] x)‖ ≤ 2 * Real.log ((k : ℝ) + 2) := by
      filter_upwards [hae01] with x hx
      have hi : gaussMap^[i] x ∈ Icc (0 : ℝ) 1 := by
        rcases i with _ | i'
        · exact hx
        · rw [Function.iterate_succ_apply']; exact Ico_subset_Icc_self (gaussMap_mem_Ico _)
      simpa only [Real.norm_eq_abs] using hg_bdd _ hi
    exact (hg_comp j).bdd_mul (hg_comp i).aestronglyMeasurable h_bdd_i
  have hS_sq : (fun x ↦ (∑ j ∈ Finset.range k, g (gaussMap^[j] x)) ^ 2) = fun x ↦
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, g (gaussMap^[i] x) * g (gaussMap^[j] x) := by
    ext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hS_sq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hg_prod_int i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hg_prod_int _ j]
  let m : ℕ := Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ))
  have hpair_near : ∀ i j : ℕ, max i j - min i j < m →
      ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure ≤
        (2 * Real.log ((k : ℝ) + 2)) ^ 2 := by
    intro i j _
    have hae01 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact gaussMeasure_compl_Icc
    have hle_ae : ∀ᵐ x ∂gaussMeasure,
        g (gaussMap^[i] x) * g (gaussMap^[j] x) ≤ (2 * Real.log ((k : ℝ) + 2)) ^ 2 := by
      filter_upwards [hae01] with x hx
      have hi : gaussMap^[i] x ∈ Icc (0 : ℝ) 1 := by
        rcases i with _ | i'
        · exact hx
        · rw [Function.iterate_succ_apply']; exact Ico_subset_Icc_self (gaussMap_mem_Ico _)
      have hj : gaussMap^[j] x ∈ Icc (0 : ℝ) 1 := by
        rcases j with _ | j'
        · exact hx
        · rw [Function.iterate_succ_apply']; exact Ico_subset_Icc_self (gaussMap_mem_Ico _)
      calc g (gaussMap^[i] x) * g (gaussMap^[j] x)
          ≤ |g (gaussMap^[i] x) * g (gaussMap^[j] x)| := le_abs_self _
        _ = |g (gaussMap^[i] x)| * |g (gaussMap^[j] x)| := abs_mul _ _
        _ ≤ (2 * Real.log ((k : ℝ) + 2)) * (2 * Real.log ((k : ℝ) + 2)) :=
            mul_le_mul (hg_bdd _ hi) (hg_bdd _ hj) (abs_nonneg _)
              (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        _ = (2 * Real.log ((k : ℝ) + 2)) ^ 2 := (sq _).symm
    calc ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure
        ≤ ∫ _ : ℝ, (2 * Real.log ((k : ℝ) + 2)) ^ 2 ∂gaussMeasure :=
          integral_mono_ae (hg_prod_int i j) (integrable_const _) hle_ae
      _ = (2 * Real.log ((k : ℝ) + 2)) ^ 2 := by simp
  have hpair_far : ∀ i j : ℕ, m ≤ max i j - min i j →
      ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure ≤
        (23 / 24 : ℝ) ^ m * ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)) := by
    intro i j hfar
    have h_symm : ∀ a b : ℕ, a ≤ b → m ≤ b - a →
        ∫ x, g (gaussMap^[a] x) * g (gaussMap^[b] x) ∂gaussMeasure ≤
          (23 / 24 : ℝ) ^ m * ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)) := by
      intro a b hab hdiff
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hg_meas : Measurable g :=
        ((Real.measurable_log.comp (measurable_id.max measurable_const)).neg).sub measurable_const
      have h_shift : (∫ x, g (gaussMap^[a] x) * g (gaussMap^[a + d] x) ∂gaussMeasure) =
          ∫ y, g (gaussMap^[d] y) * g y ∂gaussMeasure := by
        have heq : (fun x ↦ g (gaussMap^[a] x) * g (gaussMap^[a + d] x)) =
            fun x ↦ (fun y ↦ g (gaussMap^[d] y) * g y) ((gaussMap^[a]) x) := by
          ext x
          dsimp only
          rw [Nat.add_comm a d, Function.iterate_add_apply, mul_comm]
        have hmp := (measurePreserving_gaussMap.iterate a).map_eq
        conv_rhs => rw [← hmp]
        rw [heq]
        exact (integral_map (measurable_gaussMap.iterate a).aemeasurable
          ((hg_meas.comp (measurable_gaussMap.iterate d)).mul hg_meas).aestronglyMeasurable).symm
      rw [h_shift]
      have hcor := abs_integral_comp_iterate_genGaussMap_mul_sub_le (N := 1) le_rfl d
        hg_lip hg_meas hg_bdd
      have hm1 : (genGaussMap (1 : ℕ) : ℝ → ℝ) = gaussMap := by
        ext x; rw [Nat.cast_one, gaussMap_def]
      have hμ1 : genGaussMeasure (1 : ℕ) = gaussMeasure := by
        rw [Nat.cast_one, gaussMeasure_def]
      rw [hm1, hμ1, hg_mean, mul_zero, sub_zero, genKuzminRate_one] at hcor
      have hK_eq : (Real.toNNReal δ⁻¹ : ℝ) = ((k : ℝ) + 2) ^ 2 := by
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ0.le)]
        dsimp only [δ]; rw [one_div, inv_inv]
      rw [hK_eq] at hcor
      have hpow_mono : (23 / 24 : ℝ) ^ d ≤ (23 / 24 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hlog_nn : 0 ≤ 2 * Real.log ((k : ℝ) + 2) :=
        mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      have hint_abs_le : ∫ x, |g x| ∂gaussMeasure ≤ 2 * Real.log ((k : ℝ) + 2) := by
        have hae01 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
          rw [ae_iff]; exact gaussMeasure_compl_Icc
        calc ∫ x, |g x| ∂gaussMeasure
            ≤ ∫ _ : ℝ, (2 * Real.log ((k : ℝ) + 2)) ∂gaussMeasure :=
              integral_mono_ae hg_int.abs (integrable_const _) (hae01.mono fun x hx ↦ hg_bdd x hx)
          _ = 2 * Real.log ((k : ℝ) + 2) := by simp
      have hrhs_le : (23 / 24 : ℝ) ^ d * ((k : ℝ) + 2) ^ 2 * ∫ x, |g x| ∂gaussMeasure ≤
          (23 / 24 : ℝ) ^ m * ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) hint_abs_le
          (integral_nonneg fun _ ↦ abs_nonneg _)
          (mul_nonneg (pow_nonneg (by norm_num) m) (by positivity))
      exact (le_abs_self _).trans (hcor.trans hrhs_le)
    rcases le_total i j with hij | hji
    · exact h_symm i j hij (by simpa [max_eq_right hij, min_eq_left hij] using hfar)
    · have h := h_symm j i hji (by simpa [max_eq_left hji, min_eq_right hji] using hfar)
      simpa only [mul_comm] using h
  let D : ℝ := (2 * Real.log ((k : ℝ) + 2)) ^ 2
  let F : ℝ := (23 / 24 : ℝ) ^ m * ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2))
  have hD_nn : 0 ≤ D := sq_nonneg _
  have hF_nn : 0 ≤ F := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) m) (by positivity))
    (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have h_each_i : ∀ i ∈ Finset.range k,
      (∑ j ∈ Finset.range k, ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) ≤
        (2 * (m : ℝ) + 1) * D + (k : ℝ) * F := by
    intro i _
    have hsplit : (∑ j ∈ Finset.range k,
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) =
        (∑ j ∈ (Finset.range k).filter (fun j ↦ max i j - min i j < m),
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) +
        (∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ max i j - min i j),
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j ↦ max i j - min i j < m)]
      congr 2; ext j; simp [not_lt]
    have h1 : (∑ j ∈ (Finset.range k).filter (fun j ↦ max i j - min i j < m),
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) ≤
        (2 * (m : ℝ) + 1) * D := by
      have h_sum_le := Finset.sum_le_sum
        (s := (Finset.range k).filter (fun j ↦ max i j - min i j < m))
        fun j hj ↦ hpair_near i j (Finset.mem_filter.mp hj).2
      simp only [Finset.sum_const, nsmul_eq_mul] at h_sum_le
      have hcard : ((Finset.range k).filter (fun j ↦ max i j - min i j < m)).card ≤ 2 * m + 1 := by
        have hsub : (Finset.range k).filter (fun j ↦ max i j - min i j < m) ⊆
            Finset.Icc (i - m) (i + m) := by
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc]; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact h_sum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD_nn)
    have h2 : (∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ max i j - min i j),
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure) ≤
        (k : ℝ) * F := by
      have h_sum_le := Finset.sum_le_sum
        (s := (Finset.range k).filter (fun j ↦ m ≤ max i j - min i j))
        fun j hj ↦ hpair_far i j (Finset.mem_filter.mp hj).2
      simp only [Finset.sum_const, nsmul_eq_mul] at h_sum_le
      have hcard : ((Finset.range k).filter (fun j ↦ m ≤ max i j - min i j)).card ≤ k :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
      exact h_sum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hF_nn)
    exact hsplit ▸ add_le_add h1 h2
  have htot := Finset.sum_le_sum h_each_i
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  calc ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          ∫ x, g (gaussMap^[i] x) * g (gaussMap^[j] x) ∂gaussMeasure
      ≤ (k : ℝ) * ((2 * (m : ℝ) + 1) * D + (k : ℝ) * F) := htot
    _ = (k : ℝ) * (2 * (m : ℝ) + 1) * D + (k : ℝ) ^ 2 * F := by ring

private lemma tendsto_cheb_bad_event :
    Tendsto
      (fun k : ℕ ↦ gaussMeasure.real
        {x ∈ Ico (0 : ℝ) 1 | (k : ℝ) ^ (3 / 4 : ℝ) / 2 <
          |∑ j ∈ Finset.range k,
            (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) -
              ∫ y, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) y ∂gaussMeasure)|})
      atTop (𝓝 0) := by
  let S_tail : ℕ → ℝ → ℝ := fun k x ↦
    ∑ j ∈ Finset.range k,
      (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) -
        ∫ y, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) y ∂gaussMeasure)
  let B_cheb : ℕ → Set ℝ := fun k ↦
    {x ∈ Ico (0 : ℝ) 1 | (k : ℝ) ^ (3 / 4 : ℝ) / 2 < |S_tail k x|}
  have h_cheb_le : ∀ k : ℕ, 1 ≤ k →
      gaussMeasure.real (B_cheb k) ≤
        4 * ((k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
            (2 * Real.log ((k : ℝ) + 2)) ^ 2 +
          (k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ))) *
            ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k hk1
    let δ : ℝ := 1 / ((k : ℝ) + 2) ^ 2
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let thresh : ℝ := (k : ℝ) ^ (3 / 2 : ℝ) / 4
    have hthresh : 0 < thresh := by positivity
    have hS_int : Integrable (fun x ↦ (S_tail k x) ^ 2) gaussMeasure := by
      let m0 : ℝ := ∫ y, truncNegLog δ y ∂gaussMeasure
      have h_cont : ContinuousOn (fun x ↦ truncNegLog δ x - m0) (Icc 0 1) :=
        (lipschitzOnWith_truncNegLog hδ0).continuousOn.sub continuousOn_const
      have h_base : Integrable (fun x ↦ truncNegLog δ x - m0) gaussMeasure := by
        rw [gaussMeasure_def]
        exact integrable_genGaussMeasure_of_continuousOn zero_lt_one h_cont
      have h_bdd : ∀ j : ℕ, ∀ᵐ x ∂gaussMeasure,
          ‖truncNegLog δ (gaussMap^[j] x) - ∫ y, truncNegLog δ y ∂gaussMeasure‖ ≤
            2 * Real.log ((k : ℝ) + 2) := by
        intro j
        have hae01 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
          rw [ae_iff]; exact gaussMeasure_compl_Icc
        filter_upwards [hae01] with x hx
        have hj : gaussMap^[j] x ∈ Icc (0 : ℝ) 1 := by
          rcases j with _ | j'
          · exact hx
          · rw [Function.iterate_succ_apply']; exact Ico_subset_Icc_self (gaussMap_mem_Ico _)
        have h_logδ : -Real.log δ = 2 * Real.log ((k : ℝ) + 2) := by
          dsimp only [δ]; rw [one_div, Real.log_inv, neg_neg, Real.log_pow]; norm_num
        have htb := truncNegLog_bounds hδ0 hδ1 hj
        have ht_int : Integrable (truncNegLog δ) gaussMeasure := by
          rw [gaussMeasure_def]
          exact integrable_genGaussMeasure_of_continuousOn zero_lt_one
            (lipschitzOnWith_truncNegLog hδ0).continuousOn
        have hm_nn : 0 ≤ ∫ y, truncNegLog δ y ∂gaussMeasure :=
          integral_nonneg_of_ae (hae01.mono fun z hz ↦ (truncNegLog_bounds hδ0 hδ1 hz).1)
        have hm_le : ∫ y, truncNegLog δ y ∂gaussMeasure ≤ -Real.log δ := by
          calc ∫ y, truncNegLog δ y ∂gaussMeasure
              ≤ ∫ _ : ℝ, (-Real.log δ) ∂gaussMeasure :=
                integral_mono_ae ht_int (integrable_const _)
                  (hae01.mono fun z hz ↦ (truncNegLog_bounds hδ0 hδ1 hz).2)
            _ = -Real.log δ := by simp
        rw [Real.norm_eq_abs, ← h_logδ, abs_le]
        constructor <;> linarith
      have h_sum_int : Integrable (S_tail k) gaussMeasure :=
        integrable_finsetSum _ fun j _ ↦
          (measurePreserving_gaussMap.iterate j).integrable_comp_of_integrable h_base
      have h_sum_bdd :
          ∀ᵐ x ∂gaussMeasure, ‖S_tail k x‖ ≤ (k : ℝ) * (2 * Real.log ((k : ℝ) + 2)) := by
        have hae := ae_all_iff.mpr fun j : Fin k ↦ h_bdd j.val
        filter_upwards [hae] with x hx
        rw [Real.norm_eq_abs]
        dsimp only [S_tail]
        calc |∑ j ∈ Finset.range k, _|
            ≤ ∑ j ∈ Finset.range k, |truncNegLog δ (gaussMap^[j] x) -
                ∫ y, truncNegLog δ y ∂gaussMeasure| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range k, (2 * Real.log ((k : ℝ) + 2)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              exact hx ⟨j, Finset.mem_range.mp hj⟩
          _ = (k : ℝ) * (2 * Real.log ((k : ℝ) + 2)) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simpa only [sq] using h_sum_int.bdd_mul h_sum_int.aestronglyMeasurable h_sum_bdd
    have hmarkov :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hS_int thresh
    have hsub : B_cheb k ⊆ {x : ℝ | thresh ≤ (S_tail k x) ^ 2} := by
      intro x ⟨_, hgt⟩
      have hsq : ((k : ℝ) ^ (3 / 4 : ℝ) / 2) ^ 2 < (S_tail k x) ^ 2 := by
        nlinarith [sq_abs (S_tail k x), hgt,
          show (0 : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) / 2 by positivity]
      have hpow_eq : ((k : ℝ) ^ (3 / 4 : ℝ) / 2) ^ 2 = thresh := by
        dsimp only [thresh]
        rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hkpos.le]
        norm_num
      rw [hpow_eq] at hsq
      exact hsq.le
    have hm1 := (measureReal_mono hsub (h₂ := measure_ne_top gaussMeasure _)).trans
      ((le_div_iff₀' hthresh).mpr hmarkov)
    have hm2 := hm1.trans (div_le_div_of_nonneg_right (l2_centered_truncNegLog_bound k) hthresh.le)
    refine hm2.trans_eq ?_
    dsimp only [thresh]; ring
  have h_term1 : Tendsto (fun k : ℕ ↦
      4 * ((k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
        (2 * Real.log ((k : ℝ) + 2)) ^ 2) / (k : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have h_le : ∀ᶠ k : ℕ in atTop,
        4 * ((k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
          (2 * Real.log ((k : ℝ) + 2)) ^ 2) / (k : ℝ) ^ (3 / 2 : ℝ) ≤
        49152 * (k : ℝ) ^ (-1 / 8 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with k hk2
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hfloor : (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
        Nat.floor_le (by positivity)
      have h1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
      have h2m1 : 2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1 ≤ 3 * (k : ℝ) ^ (1 / 4 : ℝ) := by
        linarith
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      have hk2_le : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hk2_rpow : ((k : ℝ) + 2) ^ (1 / 16 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hk2_le (by norm_num)
      have h2rpow : (2 * (k : ℝ)) ^ (1 / 16 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 16 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hkpos.le]
        have : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hlog_k : Real.log ((k : ℝ) + 2) ≤ 32 * (k : ℝ) ^ (1 / 16 : ℝ) := by
        calc Real.log ((k : ℝ) + 2)
            ≤ 16 * ((k : ℝ) + 2) ^ (1 / 16 : ℝ) := by linarith
          _ ≤ 16 * (2 * (k : ℝ) ^ (1 / 16 : ℝ)) := by gcongr; exact hk2_rpow.trans h2rpow
          _ = 32 * (k : ℝ) ^ (1 / 16 : ℝ) := by ring
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_nonneg (by linarith : 1 ≤ (k : ℝ) + 2)
      have hlog_sq : (2 * Real.log ((k : ℝ) + 2)) ^ 2 ≤ 4096 * (k : ℝ) ^ (1 / 8 : ℝ) := by
        have h_sq : (2 * Real.log ((k : ℝ) + 2)) ^ 2 ≤ (64 * (k : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by
          nlinarith
        have h_rpow : ((k : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (k : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
        calc (2 * Real.log ((k : ℝ) + 2)) ^ 2
            ≤ (64 * (k : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := h_sq
          _ = 4096 * ((k : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by ring
          _ = 4096 * (k : ℝ) ^ (1 / 8 : ℝ) := by rw [h_rpow]
      have h_pow_comb :
          ((k : ℝ) * ((k : ℝ) ^ (1 / 4 : ℝ)) * ((k : ℝ) ^ (1 / 8 : ℝ))) / (k : ℝ) ^ (3 / 2 : ℝ) =
            (k : ℝ) ^ (-1 / 8 : ℝ) := by
        have h1k : (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        calc ((k : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ)
            = ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ)) /
                (k : ℝ) ^ (3 / 2 : ℝ) := by rw [← h1k]
          _ = (k : ℝ) ^ (1 + 1 / 4 + 1 / 8 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Real.rpow_add hkpos, Real.rpow_add hkpos, Real.rpow_one]
          _ = (k : ℝ) ^ (1 + 1 / 4 + 1 / 8 - 3 / 2 : ℝ) := by rw [← Real.rpow_sub hkpos]
          _ = (k : ℝ) ^ (-1 / 8 : ℝ) := by norm_num
      have h_num : 4 * ((k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
          (2 * Real.log ((k : ℝ) + 2)) ^ 2) ≤
          49152 * ((k : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul h2m1 hlog_sq (sq_nonneg _) (by positivity))
          hkpos.le
        linarith
      calc 4 * ((k : ℝ) * (2 * (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) *
            (2 * Real.log ((k : ℝ) + 2)) ^ 2) / (k : ℝ) ^ (3 / 2 : ℝ)
          ≤ (49152 * ((k : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ))) /
              (k : ℝ) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right h_num (by positivity)
        _ = 49152 * (k : ℝ) ^ (-1 / 8 : ℝ) := by rw [mul_div_assoc, h_pow_comb]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) h_le ?_
    have h_rpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 8 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num]
    simpa only [mul_zero] using h_rpow.const_mul 49152
  have h_term2 : Tendsto (fun k : ℕ ↦
      4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ))) *
        ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) / (k : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 0) := by
    let m : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) ^ (1 / 4 : ℝ))
    have h_le : ∀ᶠ k : ℕ in atTop,
        4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
          ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) / (k : ℝ) ^ (3 / 2 : ℝ) ≤
        200 * ((23 / 24 : ℝ) ^ (m k) * ((m k : ℝ) + 1) ^ 20) := by
      filter_upwards [eventually_ge_atTop 2] with k hk2
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hlt : (k : ℝ) ^ (1 / 4 : ℝ) < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_lt_m : (k : ℝ) ≤ ((m k : ℝ) + 1) ^ 4 := by
        have h4 := pow_le_pow_left₀ (by positivity) hlt.le 4
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
      have hk2_le : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by
        have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 2 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hkrpow : (1 : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
      have hm1_ge : (1 : ℝ) ≤ (m k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m k)]
      have h_num : 4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
          ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) ≤
          200 * ((23 / 24 : ℝ) ^ (m k) * (k : ℝ) ^ 5) := by
        have h1 : ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)) ≤ 16 * (k : ℝ) ^ 3 := by
          have ha : ((k : ℝ) + 2) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
          have hb : 2 * Real.log ((k : ℝ) + 2) ≤ 4 * (k : ℝ) := by linarith
          nlinarith [sq_nonneg ((k : ℝ) + 2)]
        have h2 : (k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
            ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2))) ≤
            16 * ((23 / 24 : ℝ) ^ (m k) * (k : ℝ) ^ 5) := by
          have hmul :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 24) (m k))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg (k : ℝ))
          linarith
        have h_nn : 0 ≤ (23 / 24 : ℝ) ^ (m k) * (k : ℝ) ^ 5 := by positivity
        linarith
      have h_k5 : (k : ℝ) ^ 5 ≤ ((m k : ℝ) + 1) ^ 20 := by
        calc (k : ℝ) ^ 5 ≤ (((m k : ℝ) + 1) ^ 4) ^ 5 := pow_le_pow_left₀ hkpos.le hk_lt_m 5
          _ = ((m k : ℝ) + 1) ^ 20 := by ring
      have hnum_nn : 0 ≤ 4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
          ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) :=
        mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg
          (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))
          (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])))))
      calc 4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
            ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) / (k : ℝ) ^ (3 / 2 : ℝ)
          ≤ 4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
              ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) / 1 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_one hkrpow
        _ = 4 * ((k : ℝ) ^ 2 * ((23 / 24 : ℝ) ^ (m k) *
              ((k : ℝ) + 2) ^ 2 * (2 * Real.log ((k : ℝ) + 2)))) := div_one _
        _ ≤ 200 * ((23 / 24 : ℝ) ^ (m k) * (k : ℝ) ^ 5) := h_num
        _ ≤ 200 * ((23 / 24 : ℝ) ^ (m k) * ((m k : ℝ) + 1) ^ 20) := by gcongr
    have hm_tendsto : Tendsto m atTop atTop :=
      tendsto_nat_floor_atTop.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    have h_rhs : Tendsto (fun k : ℕ ↦ 200 * ((23 / 24 : ℝ) ^ (m k) * ((m k : ℝ) + 1) ^ 20))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_pow_mul_cast_pow_nhds_zero 20).comp hm_tendsto).const_mul 200
    refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) h_le h_rhs
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))
      (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))))))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have h_sum_lim := h_term1.add h_term2
  rw [add_zero] at h_sum_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_lim
  filter_upwards [eventually_ge_atTop 1] with k hk1
  refine (h_cheb_le k hk1).trans_eq ?_
  ring

/-- **Quantitative Khinchin–Lévy concentration under `gaussMeasure`**:
for `c₀ = π ^ 2 / (12 * log 2)`,
`gaussMeasure.real {x ∈ [0, 1) | k ^ (3 / 4) < |log (Dynamics.convDen x k) - c₀ * k|} → 0`
as `k → ∞`. -/
theorem tendsto_gaussMeasure_real_abs_log_convDen_sub_gt :
    Tendsto
      (fun k : ℕ ↦ gaussMeasure.real
        {x ∈ Ico (0 : ℝ) 1 |
          (k : ℝ) ^ (3 / 4 : ℝ) <
            |Real.log (Dynamics.convDen x k : ℝ) - (Real.pi ^ 2 / (12 * Real.log 2)) * (k : ℝ)|})
      atTop (𝓝 0) := by
  let c₀ : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  have hc₀ : c₀ = ∫ x : ℝ, (-Real.log x) ∂gaussMeasure := integral_neg_log_gaussMeasure.symm
  let E : ℕ → Set ℝ := fun k ↦
    {x ∈ Ico (0 : ℝ) 1 |
      (k : ℝ) ^ (3 / 4 : ℝ) < |Real.log (Dynamics.convDen x k : ℝ) - c₀ * (k : ℝ)|}
  let B_bad : ℕ → Set ℝ := fun k ↦
    {x ∈ Ico (0 : ℝ) 1 | ∃ j ∈ Finset.range k, gaussMap^[j] x < 1 / ((k : ℝ) + 2) ^ 2}
  let B_cheb : ℕ → Set ℝ := fun k ↦
    {x ∈ Ico (0 : ℝ) 1 | (k : ℝ) ^ (3 / 4 : ℝ) / 2 <
      |∑ j ∈ Finset.range k,
        (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) -
          ∫ y, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) y ∂gaussMeasure)|}
  have hB_bad_tendsto : Tendsto (fun k : ℕ ↦ gaussMeasure.real (B_bad k)) atTop (𝓝 0) := by
    have h_le : ∀ k : ℕ, gaussMeasure.real (B_bad k) ≤ 2 * (k : ℝ) / ((k : ℝ) + 2) ^ 2 := by
      intro k
      let δ : ℝ := 1 / ((k : ℝ) + 2) ^ 2
      have hsub : B_bad k ⊆ ⋃ j ∈ Finset.range k, (gaussMap^[j] ⁻¹' Ico 0 δ) := by
        intro x ⟨hx, j, hj, hlt⟩
        exact mem_biUnion hj ⟨(iterate_gaussMap_mem_Ico hx j).1, hlt⟩
      have h_union := (measureReal_mono hsub (h₂ := measure_ne_top gaussMeasure _)).trans
        (measureReal_biUnion_finset_le (Finset.range k) (fun j ↦ gaussMap^[j] ⁻¹' Ico 0 δ))
      have h_each : ∀ j ∈ Finset.range k, gaussMeasure.real (gaussMap^[j] ⁻¹' Ico 0 δ) ≤ 2 * δ := by
        intro j _
        rw [measureReal_def,
          (measurePreserving_gaussMap.iterate j).measure_preimage
            measurableSet_Ico.nullMeasurableSet,
          ← measureReal_def]
        exact gaussMeasure_real_Ico_zero_le δ (by positivity)
      have h_sum := Finset.sum_le_sum h_each
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_sum
      calc gaussMeasure.real (B_bad k)
          ≤ (k : ℝ) * (2 * δ) := h_union.trans h_sum
        _ = 2 * (k : ℝ) / ((k : ℝ) + 2) ^ 2 := by dsimp only [δ]; ring
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) h_le ?_
    have h_dom : ∀ k : ℕ, 2 * (k : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 2 / ((k : ℝ) + 2) := fun k ↦ by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    refine squeeze_zero (fun k ↦ by positivity) h_dom ?_
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_def]; push_cast; ring_nf
    simpa only [mul_zero, mul_one_div] using ht.const_mul 2
  have h_mean_shift :
      Tendsto (fun k : ℕ ↦
        (k : ℝ) * |(∫ x, (-Real.log x) ∂gaussMeasure) -
          ∫ x, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) x ∂gaussMeasure|) atTop (𝓝 0) := by
    have h_le : ∀ k : ℕ,
        (k : ℝ) * |(∫ x, (-Real.log x) ∂gaussMeasure) -
          ∫ x, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) x ∂gaussMeasure| ≤
        2 * (k : ℝ) * (1 / ((k : ℝ) + 2) ^ 2 +
          (2 * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2) := by
      intro k
      let δ : ℝ := 1 / ((k : ℝ) + 2) ^ 2
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 := integral_neg_log_sub_truncNegLog_le hδ0 hδ1
      have hlogδ : -Real.log δ = 2 * Real.log ((k : ℝ) + 2) := by
        dsimp only [δ]; rw [one_div, Real.log_inv, neg_neg, Real.log_pow]; norm_num
      have h2 : 2 * (δ - δ * Real.log δ) = 2 * (δ + (-Real.log δ) * δ) := by ring
      rw [h2, hlogδ] at h1
      calc (k : ℝ) * |(∫ x, (-Real.log x) ∂gaussMeasure) - ∫ x, truncNegLog δ x ∂gaussMeasure|
          ≤ (k : ℝ) * (2 * (δ + 2 * Real.log ((k : ℝ) + 2) * δ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = 2 * (k : ℝ) * (1 / ((k : ℝ) + 2) ^ 2 +
              (2 * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2) := by dsimp only [δ]; ring
    have h_dom : ∀ k : ℕ,
        2 * (k : ℝ) * (1 / ((k : ℝ) + 2) ^ 2 +
          (2 * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2) ≤
        10 * ((k : ℝ) + 2) ^ (-1 / 2 : ℝ) := by
      intro k
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      have h1_le : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have h_num : 1 + 2 * Real.log ((k : ℝ) + 2) ≤ 5 * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) := by linarith
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have h_rpow : ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) / ((k : ℝ) + 2) ^ 2 =
          ((k : ℝ) + 2) ^ (-1 / 2 : ℝ) := by
        have hp : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1k : (k : ℝ) + 2 = ((k : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        have h2k : ((k : ℝ) + 2) ^ (2 : ℕ) = ((k : ℝ) + 2) ^ (2 : ℝ) :=
          (Real.rpow_natCast _ 2).symm
        calc ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) / ((k : ℝ) + 2) ^ (2 : ℕ)
            = ((k : ℝ) + 2) ^ (1 : ℝ) * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) /
                ((k : ℝ) + 2) ^ (2 : ℝ) := by rw [← h1k, ← h2k]
          _ = ((k : ℝ) + 2) ^ (1 + 1 / 2 : ℝ) / ((k : ℝ) + 2) ^ (2 : ℝ) := by
              rw [Real.rpow_add hp]
          _ = ((k : ℝ) + 2) ^ (1 + 1 / 2 - 2 : ℝ) := by rw [← Real.rpow_sub hp]
          _ = ((k : ℝ) + 2) ^ (-1 / 2 : ℝ) := by norm_num
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      calc 2 * (k : ℝ) * (1 / ((k : ℝ) + 2) ^ 2 +
            (2 * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2)
          = 2 * (k : ℝ) * ((1 + 2 * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 2) ^ 2) := by ring
        _ ≤ 2 * ((k : ℝ) + 2) * (5 * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
            refine mul_le_mul (by linarith) (div_le_div_of_nonneg_right h_num (by positivity))
              (div_nonneg (by linarith) (by positivity)) (by positivity)
        _ = 10 * (((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) / ((k : ℝ) + 2) ^ 2) := by ring
        _ = 10 * ((k : ℝ) + 2) ^ (-1 / 2 : ℝ) := by rw [h_rpow]
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ (h_le k).trans (h_dom k)) ?_
    have h_shift : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      refine hr.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    simpa only [mul_zero] using h_shift.const_mul 10
  have hev_shift : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * |(∫ x, (-Real.log x) ∂gaussMeasure) -
        ∫ x, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) x ∂gaussMeasure| < 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_mean_shift 1 one_pos
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hd := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hev_thresh : ∀ᶠ k : ℕ in atTop, Real.log 2 + 1 ≤ (k : ℝ) ^ (3 / 4 : ℝ) / 2 := by
    have hr : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (3 / 4 : ℝ) / 2) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    exact hr.eventually_ge_atTop (Real.log 2 + 1)
  have hev_sub : ∀ᶠ k : ℕ in atTop,
      E k ⊆ Set.range (Rat.cast : ℚ → ℝ) ∪ B_bad k ∪ B_cheb k := by
    filter_upwards [hev_shift, hev_thresh] with k hk_shift hk_thr x hxE
    by_cases hrat : x ∈ Set.range (Rat.cast : ℚ → ℝ)
    · exact Or.inl (Or.inl hrat)
    by_cases hbad : x ∈ B_bad k
    · exact Or.inl (Or.inr hbad)
    right
    have hirr : Irrational x := (irrational_iff_ne_rational x).mpr fun a b hb heq ↦
      hrat ⟨(a : ℚ) / b, by push_cast; exact heq.symm⟩
    have hxIco : x ∈ Ico (0 : ℝ) 1 := hxE.1
    refine ⟨hxIco, ?_⟩
    have hgood : ∀ j ∈ Finset.range k, 1 / ((k : ℝ) + 2) ^ 2 ≤ gaussMap^[j] x := by
      intro j hj
      by_contra hlt
      exact hbad ⟨hxIco, j, hj, lt_of_not_ge hlt⟩
    have hsum_eq :
        ∑ j ∈ Finset.range k, (-Real.log (gaussMap^[j] x)) =
          ∑ j ∈ Finset.range k, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [truncNegLog]
      rw [max_eq_left (hgood j hj)]
    have hdisc := abs_log_convDen_sub_sum_neg_log_le hxIco hirr k
    rw [hsum_eq] at hdisc
    let m_k : ℝ := ∫ y, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) y ∂gaussMeasure
    have hsplit :
        Real.log (Dynamics.convDen x k : ℝ) - c₀ * (k : ℝ) =
          (Real.log (Dynamics.convDen x k : ℝ) -
            ∑ j ∈ Finset.range k, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x)) +
          (∑ j ∈ Finset.range k, (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) - m_k)) +
          (k : ℝ) * (m_k - c₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h1 := abs_add_le
      (Real.log (Dynamics.convDen x k : ℝ) -
        ∑ j ∈ Finset.range k, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x))
      (∑ j ∈ Finset.range k, (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) - m_k))
    have h2 := abs_add_le
      ((Real.log (Dynamics.convDen x k : ℝ) -
        ∑ j ∈ Finset.range k, truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x)) +
        (∑ j ∈ Finset.range k, (truncNegLog (1 / ((k : ℝ) + 2) ^ 2) (gaussMap^[j] x) - m_k)))
      ((k : ℝ) * (m_k - c₀))
    rw [← hsplit] at h2
    have h3 : |(k : ℝ) * (m_k - c₀)| < 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      simpa only [hc₀] using hk_shift
    have hx_gt : (k : ℝ) ^ (3 / 4 : ℝ) < |Real.log (Dynamics.convDen x k : ℝ) - c₀ * (k : ℝ)| :=
      hxE.2
    linarith
  have hev_meas : ∀ᶠ k : ℕ in atTop,
      gaussMeasure.real (E k) ≤ gaussMeasure.real (B_bad k) + gaussMeasure.real (B_cheb k) := by
    filter_upwards [hev_sub] with k hk
    have hrat_zero : gaussMeasure.real (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
      have hm : gaussMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
        apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)
      simp [measureReal_def, hm]
    calc gaussMeasure.real (E k)
        ≤ gaussMeasure.real (Set.range (Rat.cast : ℚ → ℝ) ∪ B_bad k ∪ B_cheb k) :=
          measureReal_mono hk (h₂ := measure_ne_top gaussMeasure _)
      _ ≤ gaussMeasure.real (Set.range (Rat.cast : ℚ → ℝ) ∪ B_bad k) +
            gaussMeasure.real (B_cheb k) := measureReal_union_le _ _
      _ ≤ gaussMeasure.real (Set.range (Rat.cast : ℚ → ℝ)) + gaussMeasure.real (B_bad k) +
            gaussMeasure.real (B_cheb k) := by
          gcongr
          exact measureReal_union_le _ _
      _ = gaussMeasure.real (B_bad k) + gaussMeasure.real (B_cheb k) := by rw [hrat_zero, zero_add]
  have hsum_lim : Tendsto (fun k : ℕ ↦ gaussMeasure.real (B_bad k) + gaussMeasure.real (B_cheb k))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hB_bad_tendsto.add tendsto_cheb_bad_event
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_meas hsum_lim

/-- **Quantitative Khinchin–Lévy concentration under `μ ≪ gaussMeasure`**: for every finite Borel
measure `μ` on `ℝ` with `μ ≪ gaussMeasure`,
`μ.real {x ∈ [0, 1) | k ^ (3 / 4) < |log (Dynamics.convDen x k) - (π ^ 2 / (12 * log 2)) * k|} → 0`
as `k → ∞`. -/
theorem tendsto_measureReal_abs_log_convDen_sub_gt_of_ac {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ gaussMeasure) :
    Tendsto
      (fun k : ℕ ↦ μ.real
        {x ∈ Ico (0 : ℝ) 1 |
          (k : ℝ) ^ (3 / 4 : ℝ) <
            |Real.log (Dynamics.convDen x k : ℝ) - (Real.pi ^ 2 / (12 * Real.log 2)) * (k : ℝ)|})
      atTop (𝓝 0) := by
  have hmeas_cfDen : ∀ n : ℕ, Measurable (fun x : ℝ ↦ cfDenSeq (cfDigit x) n) := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
      rcases n with _ | _ | m
      · have heq : (fun x : ℝ ↦ cfDenSeq (cfDigit x) 0) = fun _ ↦ 1 :=
          funext fun _ ↦ cfDenSeq_zero _
        rw [heq]; exact measurable_const
      · have heq : (fun x : ℝ ↦ cfDenSeq (cfDigit x) 1) = fun x ↦ cfDigit x 1 :=
          funext fun _ ↦ cfDenSeq_one _
        rw [heq]; exact measurable_cfDigit 1
      · have heq : (fun x : ℝ ↦ cfDenSeq (cfDigit x) (m + 2)) =
            fun x ↦ cfDigit x (m + 2) * cfDenSeq (cfDigit x) (m + 1) +
              cfDenSeq (cfDigit x) m :=
          funext fun _ ↦ cfDenSeq_add_two _ _
        rw [heq]
        exact ((measurable_cfDigit (m + 2)).mul (ih (m + 1) (by omega))).add (ih m (by omega))
  refine tendsto_measureReal_of_absolutelyContinuous hμ (fun k ↦ ?_)
    tendsto_gaussMeasure_real_abs_log_convDen_sub_gt
  have heq :
      {x ∈ Ico (0 : ℝ) 1 |
        (k : ℝ) ^ (3 / 4 : ℝ) <
          |Real.log (Dynamics.convDen x k : ℝ) - (Real.pi ^ 2 / (12 * Real.log 2)) * (k : ℝ)|} =
      Ico (0 : ℝ) 1 ∩ {x : ℝ |
        (k : ℝ) ^ (3 / 4 : ℝ) <
          |Real.log (cfDenSeq (cfDigit x) k : ℝ) -
            (Real.pi ^ 2 / (12 * Real.log 2)) * (k : ℝ)|} := by
    ext x
    change (x ∈ Ico (0 : ℝ) 1 ∧ _) ↔ (x ∈ Ico (0 : ℝ) 1 ∧ _)
    refine and_congr_right fun hx ↦ ?_
    rw [← cfDenSeq_cfDigit_eq_convDen hx k]
    rfl
  rw [heq]
  exact measurableSet_Ico.inter (measurableSet_Ioi.preimage
    (((Real.measurable_log.comp
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hmeas_cfDen k))).sub
        measurable_const).norm))

/-- **Quantitative Khinchin–Lévy concentration under Lebesgue absolute continuity**: for every
finite Borel measure `μ` on `ℝ` with `μ ≪ volume.restrict (Icc 0 1)`,
`μ.real {x ∈ [0, 1) | k ^ (3 / 4) < |log (Dynamics.convDen x k) - (π ^ 2 / (12 * log 2)) * k|} → 0`
as `k → ∞`. -/
theorem tendsto_measureReal_abs_log_convDen_sub_gt {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) :
    Tendsto
      (fun k : ℕ ↦ μ.real
        {x ∈ Ico (0 : ℝ) 1 |
          (k : ℝ) ^ (3 / 4 : ℝ) <
            |Real.log (Dynamics.convDen x k : ℝ) - (Real.pi ^ 2 / (12 * Real.log 2)) * (k : ℝ)|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_log_convDen_sub_gt_of_ac
    ((absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc μ).mpr hμ)

end KhinchinLevyConcentration

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma cfDigit_golden_ratio_one : cfDigit ((Real.sqrt 5 - 1) / 2) 1 = 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
  have hlt1 : (Real.sqrt 5 - 1) / 2 < 1 := by linarith
  have hmul : ((Real.sqrt 5 - 1) / 2) * (1 + (Real.sqrt 5 - 1) / 2) = 1 := by linarith
  have hgm : ((Real.sqrt 5 - 1) / 2)⁻¹ = 1 + (Real.sqrt 5 - 1) / 2 :=
    inv_eq_of_mul_eq_one_right hmul
  have hfl : Int.floor ((Real.sqrt 5 - 1) / 2)⁻¹ = 1 := by
    rw [hgm, Int.floor_eq_iff]; constructor <;> linarith
  rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv, hfl]
  rfl

/-- **Non-vacuity and separation witness for `digitSigmaAlgebra` and `tailSigmaAlgebra`**:
the cylinder `{x : ℝ | cfDigit x 1 = 1}` is nonempty (containing `(√5 - 1) / 2`) and measurable
in both `digitSigmaAlgebra 1` and `tailSigmaAlgebra 1`, yet not measurable in
`digitSigmaAlgebra 0 = ⊥` (since `cfDigit (1 / 2) 1 = 2 ≠ 1`). -/
theorem exists_digitSigmaAlgebra_measurable_and_not :
    (∃ A : Set ℝ, MeasurableSet[digitSigmaAlgebra 1] A ∧
      MeasurableSet[tailSigmaAlgebra 1] A ∧ A.Nonempty) ∧
    (∃ B : Set ℝ, ¬ MeasurableSet[digitSigmaAlgebra 0] B) := by
  refine ⟨⟨{x : ℝ | cfDigit x 1 = 1}, ?_, ?_, ?_⟩, ⟨{x : ℝ | cfDigit x 1 = 1}, ?_⟩⟩
  · exact (measurableSet_singleton 1).preimage
      (measurable_cfDigit_digitSigmaAlgebra (n := 1) (j := 1) le_rfl le_rfl)
  · exact (measurableSet_singleton 1).preimage
      (Measurable.mono (measurable_iff_comap_le.mpr (le_iSup (fun m : ℕ ↦
        MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (1 + m)) inferInstance) 0)) le_rfl le_rfl)
  · exact ⟨(Real.sqrt 5 - 1) / 2, cfDigit_golden_ratio_one⟩
  · intro hmeas
    rw [digitSigmaAlgebra_zero, MeasurableSpace.measurableSet_bot_iff] at hmeas
    have hd2 : cfDigit (1 / 2 : ℝ) 1 = 2 := by
      rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv]
      norm_num
    rcases hmeas with hbot | huniv
    · have hmem' : (Real.sqrt 5 - 1) / 2 ∈ ({x : ℝ | cfDigit x 1 = 1} : Set ℝ) :=
        cfDigit_golden_ratio_one
      rw [hbot] at hmem'
      exact hmem'
    · have h12 : (1 / 2 : ℝ) ∈ ({x : ℝ | cfDigit x 1 = 1} : Set ℝ) :=
        huniv.symm ▸ mem_univ (1 / 2 : ℝ)
      change cfDigit (1 / 2 : ℝ) 1 = 1 at h12
      omega

/-- **Absolute continuity witness and counterexample**: `gaussMeasure ≪ volume.restrict (Icc 0 1)`
holds, whereas the Dirac measure at `0` fails to be absolutely continuous with respect to
`volume.restrict (Icc 0 1)` (and hence fails to be absolutely continuous with respect to
`gaussMeasure`). -/
theorem exists_measure_ac_volume_and_not :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict (Icc (0 : ℝ) 1)) ∧
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬ ν ≪ volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨⟨gaussMeasure, inferInstance, gaussMeasure_absolutelyContinuous_volume_restrict_Icc⟩,
   ⟨Measure.dirac 0, inferInstance, fun h ↦ by
     have h0 : Measure.dirac (0 : ℝ) {0} = 0 := by
       apply h
       rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
       exact measure_mono_null inter_subset_left (measure_singleton (0 : ℝ))
     simp at h0⟩⟩

end Witnesses

end GenContFract
