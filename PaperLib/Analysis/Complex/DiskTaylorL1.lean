module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Disk Taylor Coefficients, $\ell^1(\mathbb{N})$ Fourier Decay, and Causal Convolution $c_0$

This module develops Cauchy/Taylor coefficient representations for functions in the disk algebra
class `DiffContOnCl ℂ f (Metric.ball 0 1)` together with $\ell^1(\mathbb{N})$ integrability
criteria and causal convolution vanishing results:

1. **Taylor coefficients and boundary Fourier integrals (`Complex.taylorCoeff`)**:
   defining `taylorCoeff f n = (n ! : ℂ)⁻¹ * iteratedDeriv n f 0`, establishing Taylor expansion
   `Complex.hasSum_taylorCoeff_ball` on `Metric.ball 0 1`, and identifying `taylorCoeff f n` with
   the $r = 1$ boundary Fourier integral `Complex.taylorCoeff_eq_circleIntegral`.
2. **$\ell^1(\mathbb{N})$ decay under singular boundary derivative bounds**:
   proving $O(n^{-1 - \lambda})$ Fourier decay
   (`Complex.summable_norm_fourierCoeff_of_deriv_bounds`)
   and $\ell^1(\mathbb{N})$ Taylor-coefficient summability of $(w \mapsto (\Psi w)^{-1})$ on the
   unit disk (`Complex.summable_norm_taylorCoeff_of_deriv_bounds`) under
   $\min(\theta, 2\pi - \theta)^{\lambda - 1}$ / $\min(\theta, 2\pi - \theta)^{\lambda - 2}$
   boundary derivative bounds ($0 < \lambda < 1$).
3. **Convolution $c_0(\mathbb{N})$ preservation and Abel means**:
   proving that discrete causal convolution with an $\ell^1(\mathbb{N})$ sequence maps
   $c_0(\mathbb{N})$ into $c_0(\mathbb{N})$ (`Complex.tendsto_discreteConv_zero_of_summable`), and
   establishing the Abel-mean vanishing lemma
   `Complex.tendsto_one_sub_mul_tsum_pow_zero_of_tendsto_zero`.
4. **Non-vacuity and sharpness witnesses**:
   explicit evaluation `Complex.taylorCoeff_shift_witness` on $(2 - w)^{-1}$ and sharpness
   counterexample `Complex.not_tendsto_discreteConv_zero_const` when $g \notin c_0(\mathbb{N})$.

## Main declarations

* `Complex.taylorCoeff`, `Complex.taylorCoeff_def`, `Complex.taylorCoeff_zero`,
  `Complex.hasSum_taylorCoeff_ball`, `Complex.taylorCoeff_eq_circleIntegral`.
* `Complex.summable_norm_fourierCoeff_of_deriv_bounds`,
  `Complex.summable_norm_taylorCoeff_of_deriv_bounds`.
* `Complex.tendsto_discreteConv_zero_of_summable`,
  `Complex.tendsto_one_sub_mul_tsum_pow_zero_of_tendsto_zero`.
* `Complex.taylorCoeff_shift_witness`, `Complex.not_tendsto_discreteConv_zero_const`.

## References

* Janardhan Chevala, Sachin Bhalekar, *Stability Regions and Bifurcations for Higher-Order
  Fractional Difference Equations*, arXiv:2603.23090 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

section TaylorAndFourier

/-- `n`-th Taylor coefficient of `f : ℂ → ℂ` at `0`: `(n ! : ℂ)⁻¹ * iteratedDeriv n f 0`. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Unfolding identity for `Complex.taylorCoeff`. -/
theorem taylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff f n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

@[simp, grind =]
theorem taylorCoeff_zero_fun (n : ℕ) : taylorCoeff (0 : ℂ → ℂ) n = 0 := by
  simp [taylorCoeff_def]

@[simp, grind =]
theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff_def]

/-- For `f` continuous on `closedBall 0 1` and differentiable on `ball 0 1`, its Taylor series
`∑' n, taylorCoeff f n * w ^ n` converges to `f w` for every `w ∈ ball 0 1`. -/
theorem hasSum_taylorCoeff_ball {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    {w : ℂ} (hw : w ∈ ball 0 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * w ^ n) (f w) := by
  have hps := hf.hasFPowerSeriesOnBall one_pos
  have hw_eball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hw)
  have hs := hps.hasSum_iteratedFDeriv hw_eball
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [taylorCoeff_def, iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]
  have hsmul : (iteratedFDeriv ℂ n f 0) (fun _ ↦ w) =
      w ^ n * (iteratedFDeriv ℂ n f 0) (fun _ ↦ 1) := by
    have h1 : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by ext _; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
      smul_eq_mul]
  rw [hsmul]
  ring

/-- Identification of `Complex.taylorCoeff f n` with the boundary Fourier coefficient at `r = 1`
for `DiffContOnCl ℂ f (ball 0 1)`. -/
theorem taylorCoeff_eq_circleIntegral {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (n : ℕ) :
    taylorCoeff f n = (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (circleMap 0 1 θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hc := hf.circleIntegral_one_div_sub_center_pow_smul one_pos n
  rw [circleIntegral] at hc
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ • (1 / (circleMap 0 1 θ - 0) ^ (n + 1)) • f (circleMap 0 1 θ)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (circleMap 0 1 θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, sub_zero]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [pow_succ', ← exp_natCast_mul]
      congr 1
      ring_nf
    rw [one_div, hpow]
    calc (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
          ((Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)))
        = Complex.I * (f (Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
              (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))⁻¹)) := by
          rw [mul_inv]; ring_nf
      _ = Complex.I * (f (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [mul_inv_cancel₀ hexp, one_mul, ← Complex.exp_neg,
            show -((n : ℂ) * (θ : ℂ) * Complex.I) = -(n : ℂ) * (θ : ℂ) * Complex.I by ring]
  rw [hint_eq, smul_eq_mul] at hc
  rw [taylorCoeff_def]
  calc (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n f 0) := by
        field_simp [h2piI, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (circleMap 0 1 θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by
        rw [← hc]
    _ = (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (circleMap 0 1 θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
        field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

private lemma norm_exp_neg_nat_mul_I (n : ℕ) (θ : ℝ) :
    ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma ae_mem_Ioo_of_mem_uIoc {a b : ℝ} (hab : a < b) :
    ∀ᵐ θ ∂volume, θ ∈ uIoc a b → θ ∈ Ioo a b := by
  have hcompl : ({b} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton b
  filter_upwards [hcompl] with θ hne hmem
  rw [uIoc_of_le hab.le] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

private lemma ibp_compact_exp {g g' : ℝ → ℂ} {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (hdiff : ∀ θ ∈ Icc a b, HasDerivAt g (g' θ) θ)
    (hg'_int : IntervalIntegrable g' volume a b) (hn : 1 ≤ n) :
    ∫ θ in a..b, g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
      (g a * Complex.exp (-(n : ℂ) * (a : ℂ) * Complex.I) -
          g b * Complex.exp (-(n : ℂ) * (b : ℂ) * Complex.I)) / ((n : ℂ) * Complex.I) +
        (1 / ((n : ℂ) * Complex.I)) *
          ∫ θ in a..b, g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hni : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero hn0 Complex.I_ne_zero
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun θ ↦ -(e θ / ((n : ℂ) * Complex.I))
  have he_diff : ∀ θ : ℝ, HasDerivAt E (e θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ -(n : ℂ) * z * Complex.I) (-(n : ℂ) * Complex.I) (θ : ℂ) := by
      simpa [mul_assoc, mul_comm] using
        (((hasDerivAt_id (θ : ℂ)).const_mul (-(n : ℂ))).mul_const Complex.I)
    have he : HasDerivAt e (-(n : ℂ) * Complex.I * e θ) θ := by
      simpa [e, mul_comm] using h1.cexp.comp_ofReal
    convert (he.div_const ((n : ℂ) * Complex.I)).neg using 1
    field_simp [hni, hn0]
  have hcont_e : Continuous e :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (u' := g') (v := E) (v' := e)
    (fun θ hθ ↦ hdiff θ (by rwa [uIcc_of_le hab] at hθ))
    (fun θ _ ↦ he_diff θ)
    hg'_int (hcont_e.continuousOn.intervalIntegrable)
  rw [hibp]
  have heq : ∫ θ in a..b, g' θ * E θ =
      (-1 / ((n : ℂ) * Complex.I)) * ∫ θ in a..b, g' θ * e θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [E]
    ring
  rw [heq]
  simp only [E, e]
  ring

private lemma intervalIntegrable_of_norm_le_min_rpow {g : ℝ → ℂ} {C β : ℝ}
    (hβ : -1 < β) (hC : 0 ≤ C) (hcont : ContinuousOn g (Ioo 0 (2 * Real.pi)))
    (hbd : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖g θ‖ ≤ C * (min θ (2 * Real.pi - θ)) ^ β) :
    IntervalIntegrable g volume 0 (2 * Real.pi) := by
  have hint_half : ∀ {f : ℝ → ℂ}, ContinuousOn f (Ioo 0 Real.pi) →
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi, ‖f θ‖ ≤ C * θ ^ β) →
      IntervalIntegrable f volume 0 Real.pi := by
    intro f hf_cont hf_bd
    have hdom : IntervalIntegrable (fun θ : ℝ ↦ C * θ ^ β) volume 0 Real.pi :=
      (intervalIntegral.intervalIntegrable_rpow' hβ).const_mul C
    have hmeas : AEStronglyMeasurable f (volume.restrict (uIoc 0 Real.pi)) := by
      have h1 : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi)) :=
        hf_cont.aestronglyMeasurable measurableSet_Ioo
      have hrest : volume.restrict (uIoc 0 Real.pi) = volume.restrict (Ioo 0 Real.pi) := by
        rw [uIoc_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      rwa [hrest]
    refine hdom.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_mem_Ioo_of_mem_uIoc Real.pi_pos)] with θ hθ_ioc hθ_ioo
    have hθ : θ ∈ Ioo (0 : ℝ) Real.pi := hθ_ioo hθ_ioc
    have hnonneg : 0 ≤ C * θ ^ β := mul_nonneg hC (Real.rpow_nonneg hθ.1.le _)
    simpa [Real.norm_of_nonneg hnonneg] using hf_bd θ hθ
  have hint_l : IntervalIntegrable g volume 0 Real.pi :=
    hint_half (hcont.mono (Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))) fun θ hθ ↦ by
      have h := hbd θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      rwa [min_eq_left (by linarith [hθ.2, Real.pi_pos])] at h
  have hint_r : IntervalIntegrable g volume Real.pi (2 * Real.pi) := by
    have hr := (hint_half (f := fun u : ℝ ↦ g (2 * Real.pi - u))
        (hcont.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦
          ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩) fun u hu ↦ by
        have h := hbd (2 * Real.pi - u)
          ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
        rwa [show 2 * Real.pi - (2 * Real.pi - u) = u by ring,
          min_eq_right (by linarith [hu.2, Real.pi_pos])] at h).comp_sub_left (2 * Real.pi)
    simpa [show (2 * Real.pi - Real.pi) = Real.pi by ring, sub_zero] using hr.symm
  exact hint_l.trans hint_r

private lemma tendsto_integral_shrink {h : ℝ → ℂ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(2 * Real.pi - ε), h θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_on : IntegrableOn h (uIcc (0 : ℝ) (2 * Real.pi)) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_nn).mp hh).congr_set_ae
      (by rw [uIcc_of_le h2pi_nn])
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..x, h θ) (Icc (0 : ℝ) (2 * Real.pi)) := by
    simpa [uIcc_of_le h2pi_nn] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 2 * Real.pi) hint_on
  have hleft : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..ε, h θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) (2 * Real.pi)] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have h0 : (∫ θ in (0 : ℝ)..(0 : ℝ), h θ) = 0 := intervalIntegral.integral_same
    exact h0 ▸ (hprim 0 ⟨le_rfl, h2pi_nn⟩).tendsto.comp ht
  have htwo_pi : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := 2 * Real.pi)).sub hid
  have hright : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi - ε), h θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := by
    have ht : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ))
        (𝓝[Icc (0 : ℝ) (2 * Real.pi)] (2 * Real.pi)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htwo_pi, by
        filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
    exact (hprim (2 * Real.pi) ⟨h2pi_nn, le_rfl⟩).tendsto.comp ht
  have hev : (fun ε : ℝ ↦ ∫ θ in ε..(2 * Real.pi - ε), h θ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi - ε), h θ) - (∫ θ in (0 : ℝ)..ε, h θ) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have h1 : IntervalIntegrable h volume 0 ε := hh.mono_set (uIcc_subset_uIcc_left
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)))
    have h2 : IntervalIntegrable h volume ε (2 * Real.pi - ε) := hh.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
      (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)))
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
  simpa using (hright.sub hleft).congr' hev.symm

private lemma periodic_ibp_step {g g' : ℝ → ℂ} {L : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi))) (hg0 : g 0 = L) (hg2 : g (2 * Real.pi) = L)
    (hd : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' θ) θ)
    (hg'_int : IntervalIntegrable g' volume 0 (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
      (1 / ((n : ℂ) * Complex.I)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hcont_e : Continuous (fun θ : ℝ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  let F : ℝ → ℂ := fun θ ↦ g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun θ ↦ g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) :=
    ((hg_cont.mono (by rw [uIcc_of_le (by positivity)])).mul
      hcont_e.continuousOn).intervalIntegrable
  have hG_int : IntervalIntegrable G volume 0 (2 * Real.pi) :=
    hg'_int.mul_continuousOn hcont_e.continuousOn
  have hlhs := tendsto_integral_shrink hF_int
  have hrhs_int := (tendsto_integral_shrink hG_int).const_mul (1 / ((n : ℂ) * Complex.I))
  have hbdy : Tendsto (fun ε : ℝ ↦
      (F ε - F (2 * Real.pi - ε)) / ((n : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hF_cont : ContinuousOn F (Icc 0 (2 * Real.pi)) :=
      hg_cont.mul hcont_e.continuousOn
    have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have hc := hF_cont 0 (left_mem_Icc.mpr (by positivity))
      have h0 : F 0 = L := by simp [F, hg0]
      have hmem : Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝[>] (0 : ℝ) :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi))
          Ioo_subset_Icc_self
      have hct := hc.tendsto
      rw [h0] at hct
      exact hct.mono_left (nhdsWithin_le_of_mem hmem)
    have hF2 : Tendsto (fun ε : ℝ ↦ F (2 * Real.pi - ε)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have hc := hF_cont (2 * Real.pi) (right_mem_Icc.mpr (by positivity))
      have h2 : F (2 * Real.pi) = L := by
        have hexp : Complex.exp (-(n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          have hexp' := Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
          rwa [Int.cast_neg, Int.cast_natCast, show -(n : ℂ) * (2 * Real.pi * Complex.I) =
            -(n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
              rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring] at hexp'
        simp only [F, hg2]
        rw [show -(n : ℂ) * (↑(2 * Real.pi) : ℂ) * Complex.I =
            -(n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I from rfl, hexp, mul_one]
      have hmem : Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝[<] (2 * Real.pi) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * Real.pi))
          Ioo_subset_Icc_self
      have hsub : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (2 * Real.pi)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa using (tendsto_const_nhds (x := 2 * Real.pi)).sub hid
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using sub_lt_self _ hε
      have hct := hc.tendsto
      rw [h2] at hct
      exact (hct.mono_left (nhdsWithin_le_of_mem hmem)).comp hsub
    simpa using (hF0.sub hF2).div_const ((n : ℂ) * Complex.I)
  have hrhs := hbdy.add hrhs_int
  rw [zero_add] at hrhs
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hsub_icc : Icc ε (2 * Real.pi - ε) ⊆ Ioo 0 (2 * Real.pi) := fun θ hθ ↦
    ⟨lt_of_lt_of_le hε.1 hθ.1, lt_of_le_of_lt hθ.2 (by linarith [hε.1])⟩
  have hG_sub : IntervalIntegrable g' volume ε (2 * Real.pi - ε) :=
    hg'_int.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
      (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)))
  exact (ibp_compact_exp (by linarith [hε.2]) (fun θ hθ ↦ hd θ (hsub_icc hθ)) hG_sub hn).symm

/-- **Fourier coefficient $O(n^{-1 - \lambda})$ decay and $\ell^1(\mathbb{N})$ summability** under
two-derivative singular bounds on $(0, 2\pi)$: if `g` has equal limits at `0⁺` and `(2π)⁻`, is
$C^2$ on `(0, 2π)` with `‖g' θ‖ ≤ A * (min θ (2π - θ)) ^ (lam - 1)` and
`‖g'' θ‖ ≤ B * (min θ (2π - θ)) ^ (lam - 2)` for some `0 < lam < 1`, then its Fourier
coefficients are absolutely summable. -/
theorem summable_norm_fourierCoeff_of_deriv_bounds {g g' g'' : ℝ → ℂ} {L : ℂ}
    {lam A B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hg0 : g 0 = L) (hg2 : g (2 * Real.pi) = L)
    (hd1 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' θ) θ)
    (hd2 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt g' (g'' θ) θ)
    (hg''_cont : ContinuousOn g'' (Ioo (0 : ℝ) (2 * Real.pi)))
    (hb1 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖g' θ‖ ≤ A * (min θ (2 * Real.pi - θ)) ^ (lam - 1))
    (hb2 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖g'' θ‖ ≤ B * (min θ (2 * Real.pi - θ)) ^ (lam - 2)) :
    Summable (fun n : ℕ ↦ ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖) := by
  have hg'_cont : ContinuousOn g' (Ioo 0 (2 * Real.pi)) :=
    fun θ hθ ↦ (hd2 θ hθ).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_norm_le_min_rpow (by linarith : -1 < lam - 1) hA hg'_cont hb1
  let α : ℝ := lam - 1
  have hα_lo : -1 < α := by linarith
  have hα_hi : α < 0 := by linarith
  let C₀ : ℝ := (2 * A / (α + 1)) * (Real.pi / 2) ^ (α + 1) +
    (2 * A + 2 * B / (-α)) * (Real.pi / 2) ^ α
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        C₀ * (n : ℝ) ^ (-1 - lam) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [periodic_ibp_step hn hg_cont hg0 hg2 hd1 hg'_int, norm_mul, norm_div, norm_one, norm_mul,
      Complex.norm_natCast, Complex.norm_I, mul_one]
    set δ : ℝ := Real.pi / (2 * (n : ℝ)) with hδ_def
    have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
    have hδ_lt_pi : δ < Real.pi := by
      rw [hδ_def, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      nlinarith [Real.pi_pos, show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    let f : ℝ → ℂ := fun θ ↦ g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
    have hcont_e : Continuous (fun θ : ℝ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
      hg'_int.mul_continuousOn hcont_e.continuousOn
    have hf_0δ : IntervalIntegrable f volume 0 δ := hf_int.mono_set (uIcc_subset_uIcc_left
      (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, by linarith⟩)))
    have hf_mid : IntervalIntegrable f volume δ (2 * Real.pi - δ) :=
      hf_int.mono_set (uIcc_subset_uIcc
        (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, by linarith⟩))
        (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have hf_r : IntervalIntegrable f volume (2 * Real.pi - δ) (2 * Real.pi) :=
      hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have htail_val : ∫ u in (0 : ℝ)..δ, u ^ α = δ ^ (α + 1) / (α + 1) := by
      rw [integral_rpow (Or.inl hα_lo), Real.zero_rpow (by linarith), sub_zero]
    have hI1 : ‖∫ θ in (0 : ℝ)..δ, f θ‖ ≤ A * (δ ^ (α + 1) / (α + 1)) := by
      rw [← htail_val, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hδ_pos.le ?_
        ((intervalIntegral.intervalIntegrable_rpow' hα_lo).const_mul A)
      filter_upwards [ae_mem_Ioo_of_mem_uIoc hδ_pos] with θ hθ_ioo hθ_ioc
      have hθ := hθ_ioo (uIoc_of_le hδ_pos.le ▸ hθ_ioc)
      have hbd := hb1 θ ⟨hθ.1, by linarith [hθ.2]⟩
      rw [min_eq_left (by linarith [hθ.2])] at hbd
      dsimp [f]
      rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]
      exact hbd
    have hI3 : ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ‖ ≤
        A * (δ ^ (α + 1) / (α + 1)) := by
      have hcomp := intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := δ)
      rw [sub_zero] at hcomp
      rw [← hcomp, ← htail_val, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hδ_pos.le ?_
        ((intervalIntegral.intervalIntegrable_rpow' hα_lo).const_mul A)
      filter_upwards [ae_mem_Ioo_of_mem_uIoc hδ_pos] with u hu_ioo hu_ioc
      have hu := hu_ioo (uIoc_of_le hδ_pos.le ▸ hu_ioc)
      have hbd := hb1 (2 * Real.pi - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [show 2 * Real.pi - (2 * Real.pi - u) = u by ring,
        min_eq_right (by linarith [hu.2])] at hbd
      dsimp [f]
      rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]
      exact hbd
    have hsub_mid : ∀ θ ∈ Icc δ (2 * Real.pi - δ), θ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
      fun θ hθ ↦ ⟨lt_of_lt_of_le hδ_pos hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
    have hg''_mid : ContinuousOn g'' (uIcc δ (2 * Real.pi - δ)) :=
      hg''_cont.mono fun θ hθ ↦ hsub_mid θ (by rwa [uIcc_of_le (by linarith)] at hθ)
    have hibp_mid := ibp_compact_exp (by linarith : δ ≤ 2 * Real.pi - δ)
      (fun θ hθ ↦ hd2 θ (hsub_mid θ hθ)) hg''_mid.intervalIntegrable hn
    have hni_norm : ‖(n : ℂ) * Complex.I‖ = (n : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    have hg'δ : ‖g' δ‖ ≤ A * δ ^ α := by
      have h := hb1 δ ⟨hδ_pos, by linarith⟩; rwa [min_eq_left (by linarith)] at h
    have hg'2δ : ‖g' (2 * Real.pi - δ)‖ ≤ A * δ ^ α := by
      have h := hb1 (2 * Real.pi - δ) ⟨by linarith, by linarith⟩
      rwa [show 2 * Real.pi - (2 * Real.pi - δ) = δ by ring, min_eq_right (by linarith)] at h
    have hbdy_mid : ‖(g' δ * Complex.exp (-(n : ℂ) * (δ : ℂ) * Complex.I) -
        g' (2 * Real.pi - δ) * Complex.exp (-(n : ℂ) * ((2 * Real.pi - δ : ℝ) : ℂ) * Complex.I)) /
        ((n : ℂ) * Complex.I)‖ ≤ 2 * A * δ ^ α / (n : ℝ) := by
      rw [norm_div, hni_norm]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      calc ‖_ - _‖ ≤ ‖g' δ * _‖ + ‖g' (2 * Real.pi - δ) * _‖ := norm_sub_le _ _
        _ = ‖g' δ‖ + ‖g' (2 * Real.pi - δ)‖ := by
            rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one,
              norm_mul, norm_exp_neg_nat_mul_I, mul_one]
        _ ≤ 2 * A * δ ^ α := by linarith
    let G₂ : ℝ → ℂ := fun θ ↦ g'' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
    have hG₂_int : IntervalIntegrable G₂ volume δ (2 * Real.pi - δ) :=
      (hg''_mid.mul hcont_e.continuousOn).intervalIntegrable
    have hG₂l : IntervalIntegrable G₂ volume δ Real.pi :=
      hG₂_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hδ_lt_pi.le, by linarith⟩)))
    have hG₂r : IntervalIntegrable G₂ volume Real.pi (2 * Real.pi - δ) :=
      hG₂_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hδ_lt_pi.le, by linarith⟩)))
    have hr_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume δ Real.pi :=
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
        rw [uIcc_of_le hδ_lt_pi.le] at hu
        exact Or.inl (lt_of_lt_of_le hδ_pos hu.1).ne').intervalIntegrable
    have hI_rpow : ∫ θ in δ..Real.pi, θ ^ (α - 1) ≤ δ ^ α / (-α) := by
      have h0_nmem : (0 : ℝ) ∉ uIcc δ Real.pi := by
        rw [uIcc_of_le hδ_lt_pi.le, mem_Icc, not_and_or]; left; linarith
      rw [integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩), show α - 1 + 1 = α by ring]
      have hpi_pos : 0 < Real.pi ^ α := Real.rpow_pos_of_pos Real.pi_pos α
      rw [show (Real.pi ^ α - δ ^ α) / α = (δ ^ α - Real.pi ^ α) / (-α) by
        field_simp [hα_hi.ne]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hM1 : ‖∫ θ in δ..Real.pi, G₂ θ‖ ≤ B * (δ ^ α / (-α)) := by
      calc ‖∫ θ in δ..Real.pi, G₂ θ‖
          ≤ ∫ u in δ..Real.pi, B * u ^ (α - 1) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hδ_lt_pi.le ?_ (hr_int.const_mul B)
            filter_upwards [ae_mem_Ioo_of_mem_uIoc hδ_lt_pi] with u hu_ioo hu_ioc
            have hu := hu_ioo (uIoc_of_le hδ_lt_pi.le ▸ hu_ioc)
            have h := hb2 u ⟨lt_trans hδ_pos hu.1, by linarith [hu.2]⟩
            rw [min_eq_left (by linarith [hu.2])] at h
            dsimp [G₂]
            rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]
            simpa [α, show lam - 1 - 1 = lam - 2 by ring] using h
        _ = B * ∫ u in δ..Real.pi, u ^ (α - 1) := intervalIntegral.integral_const_mul _ _
        _ ≤ B * (δ ^ α / (-α)) := mul_le_mul_of_nonneg_left hI_rpow hB
    have hM2 : ‖∫ θ in Real.pi..(2 * Real.pi - δ), G₂ θ‖ ≤ B * (δ ^ α / (-α)) := by
      have hcomp := intervalIntegral.integral_comp_sub_left G₂ (2 * Real.pi) (a := δ) (b := Real.pi)
      rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      rw [← hcomp]
      calc ‖∫ u in δ..Real.pi, G₂ (2 * Real.pi - u)‖
          ≤ ∫ u in δ..Real.pi, B * u ^ (α - 1) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hδ_lt_pi.le ?_ (hr_int.const_mul B)
            filter_upwards [ae_mem_Ioo_of_mem_uIoc hδ_lt_pi] with u hu_ioo hu_ioc
            have hu := hu_ioo (uIoc_of_le hδ_lt_pi.le ▸ hu_ioc)
            have h := hb2 (2 * Real.pi - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
            rw [show 2 * Real.pi - (2 * Real.pi - u) = u by ring,
              min_eq_right (by linarith [hu.2])] at h
            dsimp [G₂]
            rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]
            simpa [α, show lam - 1 - 1 = lam - 2 by ring] using h
        _ = B * ∫ u in δ..Real.pi, u ^ (α - 1) := intervalIntegral.integral_const_mul _ _
        _ ≤ B * (δ ^ α / (-α)) := mul_le_mul_of_nonneg_left hI_rpow hB
    have hI2 : ‖∫ θ in δ..(2 * Real.pi - δ), f θ‖ ≤
        (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) := by
      have hf_eq : ∫ θ in δ..(2 * Real.pi - δ), f θ =
          ∫ θ in δ..(2 * Real.pi - δ), g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := rfl
      rw [hf_eq, hibp_mid]
      have hM : ‖∫ θ in δ..(2 * Real.pi - δ), G₂ θ‖ ≤ 2 * B * (δ ^ α / (-α)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hG₂l hG₂r]
        calc ‖_ + _‖ ≤ ‖∫ θ in δ..Real.pi, G₂ θ‖ + ‖∫ θ in Real.pi..(2 * Real.pi - δ), G₂ θ‖ :=
              norm_add_le _ _
          _ ≤ B * (δ ^ α / (-α)) + B * (δ ^ α / (-α)) := add_le_add hM1 hM2
          _ = 2 * B * (δ ^ α / (-α)) := by ring
      have hint : ‖(1 / ((n : ℂ) * Complex.I)) * ∫ θ in δ..(2 * Real.pi - δ), G₂ θ‖ ≤
          (2 * B / (-α)) * δ ^ α / (n : ℝ) := by
        rw [norm_mul, norm_div, norm_one, hni_norm, one_div]
        calc (n : ℝ)⁻¹ * ‖∫ θ in δ..(2 * Real.pi - δ), G₂ θ‖
            ≤ (n : ℝ)⁻¹ * (2 * B * (δ ^ α / (-α))) := mul_le_mul_of_nonneg_left hM (by positivity)
          _ = (2 * B / (-α)) * δ ^ α / (n : ℝ) := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 2 * A * δ ^ α / (n : ℝ) + (2 * B / (-α)) * δ ^ α / (n : ℝ) := add_le_add hbdy_mid hint
        _ = (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) := by ring
    have hδ_pow1 : δ ^ (α + 1) = (Real.pi / 2) ^ (α + 1) * (n : ℝ) ^ (-(α + 1)) := by
      rw [hδ_def, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
        Real.div_rpow (half_pos Real.pi_pos).le hn_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hn_pos.le]
    have hδ_pow2 : δ ^ α / (n : ℝ) = (Real.pi / 2) ^ α * (n : ℝ) ^ (-(α + 1)) := by
      rw [hδ_def, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
        Real.div_rpow (half_pos Real.pi_pos).le hn_pos.le, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 2; ring
    have htotal : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ C₀ * (n : ℝ) ^ (-(α + 1)) := by
      have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
          ((∫ θ in (0 : ℝ)..δ, f θ) + ∫ θ in δ..(2 * Real.pi - δ), f θ) +
            ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ := by
        rw [intervalIntegral.integral_add_adjacent_intervals hf_0δ hf_mid,
          intervalIntegral.integral_add_adjacent_intervals (hf_0δ.trans hf_mid) hf_r]
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖
          ≤ ‖(∫ θ in (0 : ℝ)..δ, f θ) + ∫ θ in δ..(2 * Real.pi - δ), f θ‖ +
              ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖∫ θ in (0 : ℝ)..δ, f θ‖ + ‖∫ θ in δ..(2 * Real.pi - δ), f θ‖ +
              ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ A * (δ ^ (α + 1) / (α + 1)) + (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) +
              A * (δ ^ (α + 1) / (α + 1)) := add_le_add (add_le_add hI1 hI2) hI3
        _ = C₀ * (n : ℝ) ^ (-(α + 1)) := by
            dsimp [C₀]; rw [mul_div_assoc (2 * A + 2 * B / (-α)), hδ_pow1, hδ_pow2]; ring
    have hcomb : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(α + 1)) = (n : ℝ) ^ (-1 - lam) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 1; dsimp [α]; ring
    calc (1 / (n : ℝ)) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖
        ≤ (1 / (n : ℝ)) * (C₀ * (n : ℝ) ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = C₀ * (n : ℝ) ^ (-1 - lam) := by rw [one_div, ← hcomb]; ring
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun n : ℕ ↦
      (‖(1 / (2 * Real.pi : ℂ))‖ * C₀) * ((n + 1 : ℕ) : ℝ) ^ (-1 - lam)) := by
    have hsum := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + lam)
    refine (((summable_nat_add_iff 1).mpr hsum).mul_left
      (‖(1 / (2 * Real.pi : ℂ))‖ * C₀)).congr fun n ↦ ?_
    congr 1; rw [← Real.rpow_neg (Nat.cast_nonneg (n + 1))]; congr 1; ring
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hbound (n + 1) (by omega)) (norm_nonneg _)).trans_eq (by ring)

/-- **$\ell^1(\mathbb{N})$ Taylor-coefficient inverse theorem on the unit disk**: if `Ψ` is
continuous and nonvanishing on `closedBall 0 1`, differentiable on `ball 0 1`, and the boundary
reciprocal `θ ↦ (Ψ (circleMap 0 1 θ))⁻¹` satisfies the `(lam, A, B)` two-derivative singular bounds
on `(0, 2π)` (`0 < lam < 1`), then the Taylor coefficients `h := taylorCoeff (fun w ↦ (Ψ w)⁻¹)`
satisfy `Summable (fun n ↦ ‖h n‖)` and `HasSum (fun n ↦ h n * w ^ n) (Ψ w)⁻¹` on `ball 0 1`. -/
theorem summable_norm_taylorCoeff_of_deriv_bounds {Ψ : ℂ → ℂ} {g' g'' : ℝ → ℂ}
    {lam A B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcont : ContinuousOn Ψ (closedBall 0 1))
    (hdiff : DifferentiableOn ℂ Ψ (ball 0 1))
    (hne : ∀ w ∈ closedBall 0 1, Ψ w ≠ 0)
    (hd1 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ (Ψ (circleMap 0 1 t))⁻¹) (g' θ) θ)
    (hd2 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt g' (g'' θ) θ)
    (hg''_cont : ContinuousOn g'' (Ioo (0 : ℝ) (2 * Real.pi)))
    (hb1 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖g' θ‖ ≤ A * (min θ (2 * Real.pi - θ)) ^ (lam - 1))
    (hb2 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖g'' θ‖ ≤ B * (min θ (2 * Real.pi - θ)) ^ (lam - 2)) :
    Summable (fun n : ℕ ↦ ‖taylorCoeff (fun w ↦ (Ψ w)⁻¹) n‖) ∧
      ∀ w ∈ ball 0 1, HasSum (fun n : ℕ ↦ taylorCoeff (fun w ↦ (Ψ w)⁻¹) n * w ^ n) (Ψ w)⁻¹ := by
  have hinv_diff : DiffContOnCl ℂ (fun w ↦ (Ψ w)⁻¹) (ball 0 1) := by
    refine ⟨(hdiff.inv fun w hw ↦ hne w (ball_subset_closedBall hw)), ?_⟩
    rw [closure_ball 0 one_ne_zero]
    exact hcont.inv₀ hne
  refine ⟨?_, fun w hw ↦ hasSum_taylorCoeff_ball hinv_diff hw⟩
  have hg_cont : ContinuousOn (fun θ ↦ (Ψ (circleMap 0 1 θ))⁻¹) (Icc 0 (2 * Real.pi)) :=
    (hcont.mono sphere_subset_closedBall).inv₀ (fun z hz ↦ hne z (sphere_subset_closedBall hz))
      |>.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ
  have hper : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
    simpa [zero_add] using periodic_circleMap 0 1 0
  have hsum := summable_norm_fourierCoeff_of_deriv_bounds hlam0 hlam1 hA hB hg_cont
    rfl (by rw [hper]) hd1 hd2 hg''_cont hb1 hb2
  refine hsum.congr fun n ↦ ?_
  rw [taylorCoeff_eq_circleIntegral hinv_diff n]

/-- Discrete causal convolution of an $\ell^1(\mathbb{N})$ sequence with a $c_0(\mathbb{N})$
sequence converges to `0`. -/
theorem tendsto_discreteConv_zero_of_summable {h g : ℕ → ℂ}
    (hh : Summable (fun n : ℕ ↦ ‖h n‖)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), h (n - k) * g k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  have hbd : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖g k‖ ≤ M := by
    obtain ⟨K, hK⟩ := hg 1 zero_lt_one
    let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
      (fun k ↦ ‖g k‖) + 1
    refine ⟨max M 1, by positivity, fun k ↦ ?_⟩
    rcases le_or_gt K k with hk | hk
    · have hk1 := hK k hk
      simp only [dist_zero_right] at hk1
      exact le_trans hk1.le (le_max_right M 1)
    · have hle := Finset.le_sup' (fun j ↦ ‖g j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
      exact le_trans (by linarith) (le_max_left M 1)
  obtain ⟨M, hM_pos, hM⟩ := hbd
  let S : ℝ := ∑' n : ℕ, ‖h n‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have htail : ∃ N₁ : ℕ, ∑' m : ℕ, ‖h (m + N₁)‖ < ε / (2 * M) := by
    have ht := tendsto_sum_nat_add (fun n ↦ ‖h n‖)
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N₁, hN₁⟩ := ht (ε / (2 * M)) (div_pos hε (mul_pos two_pos hM_pos))
    refine ⟨N₁, ?_⟩
    have h := hN₁ N₁ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h
    exact h
  obtain ⟨N₁, hN₁⟩ := htail
  obtain ⟨N₂, hN₂⟩ := hg (ε / (2 * (S + 1))) (div_pos hε (mul_pos two_pos (by linarith)))
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hsplit : ∑ k ∈ Finset.range (n + 1), h (n - k) * g k =
      (∑ k ∈ Finset.range (n - N₁), h (n - k) * g k) +
        ∑ k ∈ Finset.Ico (n - N₁) (n + 1), h (n - k) * g k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n - N₁ ≤ n + 1)]
  have hpart1 : ‖∑ k ∈ Finset.range (n - N₁), h (n - k) * g k‖ < ε / 2 := by
    have hsum_h : ∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖ ≤ ∑' m : ℕ, ‖h (m + N₁)‖ := by
      have h_le_fin : ∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖ ≤
          ∑ m ∈ Finset.range (n + 1), ‖h (m + N₁)‖ := by
        calc ∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖
            = ∑ k ∈ Finset.range (n - N₁), ‖h ((n - k - N₁) + N₁)‖ := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              rw [show n - k - N₁ + N₁ = n - k by omega]
          _ = ∑ m ∈ (Finset.range (n - N₁)).image (fun k ↦ n - k - N₁), ‖h (m + N₁)‖ := by
              rw [Finset.sum_image]
              intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
              dsimp only at heq
              omega
          _ ≤ ∑ m ∈ Finset.range (n + 1), ‖h (m + N₁)‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
                (fun _ _ _ ↦ norm_nonneg _)
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk ⊢
              omega
      have h_sum_tsum := ((summable_nat_add_iff N₁).mpr hh).sum_le_tsum (Finset.range (n + 1))
        (fun _ _ ↦ norm_nonneg _)
      exact h_le_fin.trans h_sum_tsum
    calc ‖∑ k ∈ Finset.range (n - N₁), h (n - k) * g k‖
        ≤ ∑ k ∈ Finset.range (n - N₁), ‖h (n - k) * g k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖ * ‖g k‖ := by
          refine Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      _ ≤ ∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖ * M :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range (n - N₁), ‖h (n - k)‖) * M := by rw [← Finset.sum_mul]
      _ ≤ (∑' m : ℕ, ‖h (m + N₁)‖) * M := mul_le_mul_of_nonneg_right hsum_h hM_pos.le
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hN₁ hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have hpart2 : ‖∑ k ∈ Finset.Ico (n - N₁) (n + 1), h (n - k) * g k‖ ≤
      S * (ε / (2 * (S + 1))) := by
    have hsum_h2 : ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖ ≤ S := by
      have h_le_fin : ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖ ≤
          ∑ m ∈ Finset.range (n + 1), ‖h m‖ := by
        calc ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖
            = ∑ m ∈ (Finset.Ico (n - N₁) (n + 1)).image (fun k ↦ n - k), ‖h m‖ := by
              rw [Finset.sum_image]
              intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
              dsimp only at heq
              omega
          _ ≤ ∑ m ∈ Finset.range (n + 1), ‖h m‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
                (fun _ _ _ ↦ norm_nonneg _)
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              rw [Finset.mem_Ico] at hk
              exact Finset.mem_range.mpr (by omega)
      exact h_le_fin.trans (hh.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
    calc ‖∑ k ∈ Finset.Ico (n - N₁) (n + 1), h (n - k) * g k‖
        ≤ ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k) * g k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖ * ‖g k‖ := by
          refine Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      _ ≤ ∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖ * (ε / (2 * (S + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Finset.mem_Ico] at hk
          have hk_ge : N₂ ≤ k := by omega
          simpa [dist_zero_right] using (hN₂ k hk_ge).le
      _ = (∑ k ∈ Finset.Ico (n - N₁) (n + 1), ‖h (n - k)‖) * (ε / (2 * (S + 1))) := by
          rw [← Finset.sum_mul]
      _ ≤ S * (ε / (2 * (S + 1))) :=
          mul_le_mul_of_nonneg_right hsum_h2 (by positivity)
  have hpart2_lt : S * (ε / (2 * (S + 1))) < ε / 2 := by
    have hS1 : 0 < S + 1 := by linarith
    calc S * (ε / (2 * (S + 1))) = (S / (S + 1)) * (ε / 2) := by
          field_simp [hS1.ne']
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hS1).mpr (by linarith)) (half_pos hε)
      _ = ε / 2 := one_mul _
  calc ‖∑ k ∈ Finset.range (n + 1), h (n - k) * g k‖
      ≤ ‖∑ k ∈ Finset.range (n - N₁), h (n - k) * g k‖ +
          ‖∑ k ∈ Finset.Ico (n - N₁) (n + 1), h (n - k) * g k‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 (lt_of_le_of_lt hpart2 hpart2_lt)
    _ = ε := add_halves ε

/-- **Abel-mean vanishing lemma**: if `x : ℕ → ℂ` satisfies `Tendsto x atTop (𝓝 0)`, then
`Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, ‖x n‖ * r ^ n) (𝓝[<] 1) (𝓝 0)`. -/
theorem tendsto_one_sub_mul_tsum_pow_zero_of_tendsto_zero {x : ℕ → ℂ}
    (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, ‖x n‖ * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
  have hbd : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖x n‖ ≤ M := by
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k ↦ ‖x k‖) + 1
    refine ⟨max M (ε / 2 + 1), by positivity, fun n ↦ ?_⟩
    rcases le_or_gt N n with hn | hn
    · have := hN n hn
      rw [dist_zero_right] at this
      exact le_trans this.le (le_trans (by linarith) (le_max_right M _))
    · have hle := Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
      exact le_trans (by linarith) (le_max_left M _)
  obtain ⟨M, _, hM⟩ := hbd
  let B : ℝ := ∑ n ∈ Finset.range N, ‖x n‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ : ℝ := min (1 / 2) (ε / (3 * (B + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, fun r hr_lt hr_dist ↦ ?_⟩
  have hr_pos : 0 < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)] at hr_dist
    linarith [min_le_left (1 / 2) (ε / (3 * (B + 1)))]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1r_lt : 1 - r < ε / (3 * (B + 1)) := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)] at hr_dist
    exact lt_of_lt_of_le (by linarith) (min_le_right (1 / 2) (ε / (3 * (B + 1))))
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ * r ^ n) := by
    have hgeom : Summable (fun n : ℕ ↦ M * r ^ n) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left M
    exact hgeom.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))
      fun n ↦ mul_le_mul_of_nonneg_right (hM n) (pow_nonneg hr_pos.le _)
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hpart1 : (1 - r) * ∑ n ∈ Finset.range N, ‖x n‖ * r ^ n ≤ (1 - r) * B := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) h1r_pos.le
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr_pos.le hr_lt.le)
  have hpart1_lt : (1 - r) * B < ε / 2 := by
    calc (1 - r) * B ≤ (1 - r) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) h1r_pos.le
      _ < (ε / (3 * (B + 1))) * (B + 1) := mul_lt_mul_of_pos_right h1r_lt (by linarith)
      _ = ε / 3 := by field_simp [show B + 1 ≠ 0 by linarith]
      _ < ε / 2 := by linarith
  have hpart2 : (1 - r) * ∑' k : ℕ, ‖x (k + N)‖ * r ^ (k + N) ≤ ε / 2 := by
    have hsum_tail := (summable_nat_add_iff N).mpr hsum
    have hgeom_N : Summable (fun k : ℕ ↦ (ε / 2) * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (ε / 2)
    have hle_tail : ∑' k : ℕ, ‖x (k + N)‖ * r ^ (k + N) ≤ ∑' k : ℕ, (ε / 2) * r ^ k := by
      refine hsum_tail.tsum_le_tsum (fun k ↦ ?_) hgeom_N
      have hk := hN (k + N) (Nat.le_add_left N k)
      rw [dist_zero_right] at hk
      calc ‖x (k + N)‖ * r ^ (k + N)
          ≤ ‖x (k + N)‖ * r ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hr_pos.le hr_lt.le (Nat.le_add_right k N)) (norm_nonneg _)
        _ ≤ (ε / 2) * r ^ k := mul_le_mul_of_nonneg_right hk.le (pow_nonneg hr_pos.le _)
    have hgeom_val : ∑' k : ℕ, (ε / 2) * r ^ k = (ε / 2) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    calc (1 - r) * ∑' k : ℕ, ‖x (k + N)‖ * r ^ (k + N)
        ≤ (1 - r) * ((ε / 2) * (1 - r)⁻¹) :=
          mul_le_mul_of_nonneg_left (hle_tail.trans_eq hgeom_val) h1r_pos.le
      _ = ε / 2 := by field_simp [h1r_pos.ne']
  have htsum_nn : 0 ≤ ∑' n : ℕ, ‖x n‖ * r ^ n :=
    tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h1r_pos.le htsum_nn), ← hsplit, mul_add]
  linarith

end TaylorAndFourier

section Witnesses

/-- Positive Taylor-series witness on `ball 0 1`: for `f w = (2 - w)⁻¹`, `taylorCoeff f 0 = 1/2`
and `taylorCoeff f` is absolutely summable (`‖taylorCoeff f n‖ = 2⁻¹^(n+1)`), represented by its
geometric Taylor expansion. -/
theorem taylorCoeff_shift_witness :
    taylorCoeff (fun w : ℂ ↦ (2 - w)⁻¹) 0 = 1 / 2 ∧
      HasSum (fun n : ℕ ↦ taylorCoeff (fun w : ℂ ↦ (2 - w)⁻¹) n * (1 / 2 : ℂ) ^ n) (2 / 3) := by
  have hdiff : DiffContOnCl ℂ (fun w : ℂ ↦ (2 - w)⁻¹) (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · refine ((differentiableOn_const 2).sub differentiableOn_id).inv fun w hw ↦ ?_
      intro heq
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h2 : w = 2 := (sub_eq_zero.mp heq).symm
      rw [h2, Complex.norm_ofNat] at h1
      linarith
    · rw [closure_ball 0 one_ne_zero]
      refine (continuousOn_const.sub continuousOn_id).inv₀ fun w hw heq ↦ ?_
      have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      have h2 : w = 2 := (sub_eq_zero.mp heq).symm
      rw [h2, Complex.norm_ofNat] at h1
      linarith
  have h0 : taylorCoeff (fun w : ℂ ↦ (2 - w)⁻¹) 0 = 1 / 2 := by
    simp [taylorCoeff_zero]
  have hs := hasSum_taylorCoeff_ball hdiff (w := (1 / 2 : ℂ)) (by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num)
  have hval : ((2 - (1 / 2 : ℂ))⁻¹ : ℂ) = 2 / 3 := by norm_num
  exact ⟨h0, hval ▸ hs⟩

/-- Sharpness witness for `tendsto_discreteConv_zero_of_summable`: taking `h 0 = 1` (`0` for
`n > 0`) is in `ℓ¹(ℕ)`, yet convolving with the constant sequence `g = 1 ∉ c₀(ℕ)` does not converge
to `0`. -/
theorem not_tendsto_discreteConv_zero_const :
    let h : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    Summable (fun n : ℕ ↦ ‖h n‖) ∧
      ¬ Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), h (n - k) * (1 : ℂ)) atTop (𝓝 0) := by
  intro h
  refine ⟨(summable_nat_add_iff 1).mp ?_, fun ht ↦ ?_⟩
  · simp [h]
  · have hconst : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), h (n - k) * (1 : ℂ)) = fun _ ↦ 1 := by
      ext n
      rw [Finset.sum_eq_single n]
      · simp [h]
      · intro k hk hne
        have hlt : k < n := by rw [Finset.mem_range] at hk; omega
        have hnz : n - k ≠ 0 := by omega
        simp [h, hnz]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    rw [hconst] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Witnesses

end Complex
