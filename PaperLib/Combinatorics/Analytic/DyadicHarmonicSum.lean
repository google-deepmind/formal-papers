module

public import PaperLib.Combinatorics.Analytic.DyadicLambertSeries
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Dyadic Harmonic Mellin Asymptotics

Building on `PaperLib.Combinatorics.Analytic.DyadicLambertSeries`, this module proves the
sectorial Mellin asymptotic expansion of $H_2(w) = L_2(e^{-w})$ on open subsectors of the right
half-plane together with the Fourier identity for its imaginary Mellin residues and their
sectorial exponential decay.

## Main declarations

- `Combinatorics.Analytic.dyadicMellinPole`,
  `Combinatorics.Analytic.dyadicMellinPole_def`,
  `Combinatorics.Analytic.dyadicOscillatorySum`.
- `Combinatorics.Analytic.gamma_mul_riemannZeta_dyadicMellinPole_eq`,
  `Combinatorics.Analytic.summable_norm_dyadicOscillatoryTerm_of_arg_le`,
  `Combinatorics.Analytic.differentiableOn_dyadicOscillatorySum`.
- `Combinatorics.Analytic.flajolet_prodinger_dyadic_harmonic_asymptotic`,
  `Combinatorics.Analytic.flajolet_prodinger_two_mul_dyadicHarmonicSum`.

## References

* Helmut Prodinger, *Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
  structures*, arXiv:2106.14782 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real Interval

namespace Combinatorics.Analytic

/-! ### Mellin identity, sectorial residue summability, and Flajolet–Prodinger expansion -/

/-- Imaginary Mellin pole $\chi_k = \frac{2\pi i k}{\log 2}$ for $k \in \mathbb{Z}$. -/
noncomputable def dyadicMellinPole (k : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * (k : ℂ) / Real.log 2

/-- Definitional expansion of `dyadicMellinPole`. -/
theorem dyadicMellinPole_def (k : ℤ) :
    dyadicMellinPole k = 2 * Real.pi * Complex.I * (k : ℂ) / Real.log 2 := by
  rfl

/-- Oscillatory Mellin residue series $\Phi_2(w) = \sum_{k \ne 0} \Gamma(\chi_k)\zeta(\chi_k)
w^{-\chi_k}$. -/
noncomputable def dyadicOscillatorySum (w : ℂ) : ℂ :=
  ∑' k : {k : ℤ // k ≠ 0},
    Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
      w ^ (-dyadicMellinPole k.val)

/-- Definitional expansion of `dyadicOscillatorySum`. -/
theorem dyadicOscillatorySum_def (w : ℂ) :
    dyadicOscillatorySum w =
      ∑' k : {k : ℤ // k ≠ 0},
        Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
          w ^ (-dyadicMellinPole k.val) := by
  rfl

private lemma summable_int_exp_neg_abs {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℤ ↦ Real.exp (-κ * |(n : ℝ)|) := by
  have hnat : Summable fun m : ℕ ↦ Real.exp (-κ * (m : ℝ)) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-κ)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).congr
      fun m ↦ by rw [← Real.exp_natCast_mul]; ring_nf
  exact Summable.of_nat_of_neg
    (hnat.congr fun m ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
    (hnat.congr fun m ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])

private lemma dslope_two_cpow_zero :
    dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0 0 = Real.log 2 := by
  rw [dslope_same]
  have hd : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ z) ((2 : ℂ) ^ (0 : ℂ) * Complex.log 2 * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_cpow (c := (2 : ℂ)) (Or.inl two_ne_zero)
  have hval : (2 : ℂ) ^ (0 : ℂ) * Complex.log 2 * 1 = Real.log 2 := by
    rw [Complex.cpow_zero, one_mul, mul_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_log zero_le_two]
  exact (hval ▸ hd).deriv

private lemma differentiable_two_cpow : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) :=
  fun _ ↦ differentiableAt_id.const_cpow (Or.inl two_ne_zero)

private lemma differentiable_dslope_two_cpow :
    Differentiable ℂ (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  exact differentiable_two_cpow.differentiableOn

private lemma differentiable_dslope_dslope_two_cpow :
    Differentiable ℂ (dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  exact differentiable_dslope_two_cpow.differentiableOn

private lemma differentiableOn_gamma_add_one :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) {s : ℂ | -1 < s.re} := by
  intro z hz
  have hz_re : -1 < z.re := hz
  refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z
    (differentiableAt_id.add (differentiableAt_const 1)) |>.differentiableWithinAt
  change z + 1 = -(m : ℂ) at hm
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma dslope_dslope_two_cpow_zero :
    dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0 0 = (Real.log 2 : ℂ) ^ 2 / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let E₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0
  let E₂ : ℂ → ℂ := dslope E₁ 0
  have hE₂_diff : Differentiable ℂ E₂ := differentiable_dslope_dslope_two_cpow
  have ht1 : Tendsto E₂ (𝓝[≠] 0) (𝓝 (E₂ 0)) :=
    hE₂_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto E₂ (𝓝[≠] 0) (𝓝 ((Real.log 2 : ℂ) ^ 2 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
          fun z hz ↦ ?_⟩)
      (g := fun z : ℂ ↦ (Real.log 2) ^ 3 * Real.exp (Real.log 2) * ‖z‖) ?_
    · change ‖E₂ z - (Real.log 2 : ℂ) ^ 2 / 2‖ ≤
        (Real.log 2) ^ 3 * Real.exp (Real.log 2) * ‖z‖
      have hz0 : z ≠ 0 := hz.2
      have hz_lt : ‖z‖ < 1 := by simpa using hz.1
      have hE₂_z : E₂ z = ((2 : ℂ) ^ z - 1 - z * Real.log 2) / z ^ 2 := by
        dsimp only [E₂, E₁]
        rw [dslope_of_ne _ hz0, slope_def_field, dslope_two_cpow_zero, dslope_of_ne _ hz0,
          slope_def_field]
        simp only [Complex.cpow_zero, sub_zero]; field_simp
      rw [hE₂_z]
      have h2z : (2 : ℂ) ^ z = Complex.exp (z * Real.log 2) := by
        rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat,
          ← Complex.ofReal_log zero_le_two, mul_comm]
      have hdiff : ((2 : ℂ) ^ z - 1 - z * Real.log 2) / z ^ 2 - (Real.log 2 : ℂ) ^ 2 / 2 =
          (Complex.exp (z * Real.log 2) -
            ∑ m ∈ Finset.range 3, (z * Real.log 2) ^ m / (m.factorial : ℂ)) / z ^ 2 := by
        rw [h2z]; simp [Finset.sum_range_succ, Nat.factorial]; field_simp; ring
      rw [hdiff, norm_div, norm_pow]
      have hcub := Complex.norm_exp_sub_sum_le_norm_mul_exp (z * Real.log 2) 3
      have hnorm_zl : ‖z * (Real.log 2 : ℂ)‖ = ‖z‖ * Real.log 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2_pos]
      have hexp_le : Real.exp ‖z * (Real.log 2 : ℂ)‖ ≤ Real.exp (Real.log 2) := by
        rw [hnorm_zl]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖Complex.exp (z * Real.log 2) -
            ∑ m ∈ Finset.range 3, (z * Real.log 2) ^ m / (m.factorial : ℂ)‖ / ‖z‖ ^ 2
        _ ≤ ((‖z‖ * Real.log 2) ^ 3 * Real.exp (Real.log 2)) / ‖z‖ ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc _ ≤ ‖z * (Real.log 2 : ℂ)‖ ^ 3 * Real.exp ‖z * (Real.log 2 : ℂ)‖ := hcub
              _ ≤ (‖z‖ * Real.log 2) ^ 3 * Real.exp (Real.log 2) := by
                  rw [← hnorm_zl]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.log 2) ^ 3 * Real.exp (Real.log 2) * ‖z‖ := by
            have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
            field_simp
    · have h0 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝 0) :=
        (continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul ((Real.log 2) ^ 3 * Real.exp (Real.log 2))
  exact tendsto_nhds_unique ht1 ht2

private lemma mellin_dyadicHarmonicSum_eq {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ dyadicHarmonicSum (t : ℂ)) s =
      Complex.Gamma s * riemannZeta s / ((2 : ℂ) ^ s - 1) := by
  let p : ℕ × ℕ → ℝ := fun jk ↦ (jk.2 + 1 : ℝ) * (2 : ℝ) ^ (jk.1 + 1)
  have hp : ∀ jk : ℕ × ℕ, (1 : ℂ) = 0 ∨ 0 < p jk := fun _ ↦ Or.inr (by dsimp [p]; positivity)
  have hs0 : 0 < s.re := by linarith
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun jk : ℕ × ℕ ↦ (1 : ℂ) * Real.exp (-p jk * t)) (dyadicHarmonicSum (t : ℂ)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hu_lt : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]; linarith
    let f : ℕ × ℕ → ℂ := fun jk ↦ (Complex.exp (-(t : ℂ))) ^ ((jk.2 + 1) * 2 ^ (jk.1 + 1))
    have hf_eq : (fun jk : ℕ × ℕ ↦ (1 : ℂ) * (Real.exp (-p jk * t) : ℂ)) = f := by
      ext ⟨j, k⟩; dsimp [f, p]
      rw [one_mul, ← Complex.exp_natCast_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hf_eq]
    have hmaj : Summable fun jk : ℕ × ℕ ↦
        ‖Complex.exp (-(t : ℂ))‖ ^ jk.1 * ‖Complex.exp (-(t : ℂ))‖ ^ jk.2 :=
      (summable_geometric_of_lt_one (norm_nonneg _) hu_lt).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) hu_lt)
        (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    have hf_sum : Summable f := .of_norm_bounded hmaj fun ⟨j, k⟩ ↦ by
      rw [← pow_add]
      have hexp : j + k ≤ (k + 1) * 2 ^ (j + 1) := by
        have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self; nlinarith
      simpa [f, norm_pow] using pow_le_pow_of_le_one (norm_nonneg _) hu_lt.le hexp
    have htsum : (∑' jk : ℕ × ℕ, f jk) = dyadicHarmonicSum (t : ℂ) := by
      rw [hf_sum.tsum_prod, dyadicHarmonicSum_def, dyadicLambertSeries_def]
      refine tsum_congr fun j ↦ ?_
      have huj : ‖Complex.exp (-(t : ℂ)) ^ (2 ^ (j + 1))‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu_lt (by positivity)
      rw [div_eq_mul_inv, ← ((hasSum_geometric_of_norm_lt_one huj).mul_left _).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      dsimp [f]; rw [← pow_mul, ← pow_add]; congr 1; ring
    exact htsum ▸ hf_sum.hasSum
  have h_sum_real : Summable fun jk : ℕ × ℕ ↦ ‖(1 : ℂ)‖ / (p jk) ^ s.re := by
    have h1 : Summable fun j : ℕ ↦ (1 / (2 : ℝ) ^ s.re) ^ (j + 1) := by
      have hlt : 1 / (2 : ℝ) ^ s.re < 1 :=
        (div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by linarith))
      exact (summable_geometric_of_lt_one (by positivity) hlt).comp_injective
        (add_left_injective 1)
    have h2 : Summable fun k : ℕ ↦ 1 / (k + 1 : ℝ) ^ s.re :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)).congr
        fun k ↦ by push_cast; rfl
    refine (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr
      fun ⟨j, k⟩ ↦ ?_
    dsimp [p]
    rw [norm_one, Real.mul_rpow (by positivity) (by positivity), one_div_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ s.re), ← Real.rpow_mul zero_le_two, mul_comm s.re,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
    ring
  have hm := hasSum_mellin hp hs0 hF h_sum_real
  rw [← hm.tsum_eq, hm.summable.tsum_prod]
  have h2s_lt : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2c, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2s_ne_one : (2 : ℂ) ^ s - 1 ≠ 0 := by
    intro h0
    have hn : ‖(2 : ℂ) ^ (-s)‖ = 1 := by
      rw [Complex.cpow_neg, sub_eq_zero.mp h0, inv_one, norm_one]
    linarith
  have hinner : ∀ j : ℕ,
      (∑' k : ℕ, Complex.Gamma s * 1 / (p (j, k) : ℂ) ^ s) =
        Complex.Gamma s * riemannZeta s * ((2 : ℂ) ^ (-s)) ^ (j + 1) := by
    intro j
    have hterm : ∀ k : ℕ,
        Complex.Gamma s * 1 / (p (j, k) : ℂ) ^ s =
          (Complex.Gamma s * ((2 : ℂ) ^ (-s)) ^ (j + 1)) * (1 / (k + 1 : ℂ) ^ s) := by
      intro k
      dsimp [p]
      have hk_nn : (0 : ℝ) ≤ k + 1 := by positivity
      have hj_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hk_nn]
      have hpow2 : (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ) ^ s = ((2 : ℂ) ^ s) ^ (j + 1) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hj_pos.ne'),
          ← Complex.ofReal_log hj_pos.le, Real.log_pow, Complex.cpow_def_of_ne_zero two_ne_zero,
          ← Complex.exp_natCast_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_log zero_le_two]
        congr 1; push_cast; ring
      have hinv2 : (((2 : ℂ) ^ s) ^ (j + 1))⁻¹ = ((2 : ℂ) ^ (-s)) ^ (j + 1) := by
        rw [← inv_pow, ← Complex.cpow_neg]
      rw [hpow2, div_eq_mul_inv, mul_inv, hinv2]
      push_cast; ring
    simp_rw [hterm, tsum_mul_left, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    ring
  simp_rw [hinner, tsum_mul_left]
  have hgeom := (hasSum_geometric_of_norm_lt_one h2s_lt).mul_left ((2 : ℂ) ^ (-s))
  simp_rw [← pow_succ'] at hgeom
  rw [hgeom.tsum_eq, Complex.cpow_neg]
  have h2s_ne_zero : (2 : ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have h1_sub : 1 - ((2 : ℂ) ^ s)⁻¹ ≠ 0 := by
    intro h0; apply h2s_ne_one
    have hm' := congrArg ((2 : ℂ) ^ s * ·) h0
    rw [mul_sub, mul_one, mul_inv_cancel₀ h2s_ne_zero, mul_zero] at hm'
    exact hm'
  field_simp

private lemma integral_Ioc_inv_cpow {s : ℂ} (hs : 1 < s.re) :
    (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * (1 / (t : ℂ))) = 1 / (s - 1) := by
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 / (t : ℂ)))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2)) (Ioc 0 1) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    dsimp only
    rw [show s - 1 = (s - 2) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith))]
  have hs1 : s - 2 + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.sub_re] at hre
    linarith
  rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hs1]
  ring_nf

private lemma integral_Ioc_log_cpow {s : ℂ} (hs : 1 < s.re) :
    (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * Complex.log t) = -1 / s ^ 2 := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  let G : ℝ → ℂ := fun x ↦ if x ≤ 0 then 0 else (x : ℂ) ^ s * (Complex.log x / s - 1 / s ^ 2)
  have hlog_bound : ∀ x ∈ Ioc (0 : ℝ) 1, ‖Complex.log x‖ ≤ x⁻¹ := by
    intro x hx
    rw [← Complex.ofReal_log hx.1.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hx.1.le hx.2), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hx.1)).trans (by linarith)
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio 1, isOpen_Iio.mem_nhds zero_lt_one, fun x hx ↦ ?_⟩)
      (g := fun x : ℝ ↦ x ^ (s.re - 1) / ‖s‖ + x ^ s.re / ‖s‖ ^ 2) ?_
    · change ‖G x‖ ≤ x ^ (s.re - 1) / ‖s‖ + x ^ s.re / ‖s‖ ^ 2
      have hx_pos : 0 < x := hx.2
      have hx1 : x ≤ 1 := hx.1.le
      simp only [G, not_le.mpr hx_pos, ↓reduceIte, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have htri := norm_sub_le (Complex.log x / s) (1 / s ^ 2)
      have h1 : ‖Complex.log x / s‖ ≤ x⁻¹ / ‖s‖ := by
        rw [norm_div]
        exact div_le_div_of_nonneg_right (hlog_bound x ⟨hx_pos, hx1⟩) (norm_nonneg s)
      have h2 : ‖(1 : ℂ) / s ^ 2‖ = 1 / ‖s‖ ^ 2 := by simp
      have hxr : x ^ s.re * x⁻¹ = x ^ (s.re - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; ring_nf
      calc x ^ s.re * ‖Complex.log x / s - 1 / s ^ 2‖
        _ ≤ x ^ s.re * (x⁻¹ / ‖s‖ + 1 / ‖s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (by positivity)
        _ = x ^ (s.re - 1) / ‖s‖ + x ^ s.re / ‖s‖ ^ 2 := by
            rw [mul_add, mul_div_assoc', hxr, mul_one_div]
    · have hrpow0 : ∀ p : ℝ, 0 < p → Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
        fun p hp ↦ by
          simpa [Real.zero_rpow hp.ne'] using
            (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h_a := (hrpow0 (s.re - 1) (by linarith)).div_const ‖s‖
      have h_b := (hrpow0 s.re (by linarith)).div_const (‖s‖ ^ 2)
      simpa using h_a.add h_b
  have hG_cont : ContinuousOn G [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_lim ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp [G, hε]
      · simpa [G] using h hy_pos hdist
    · have hfun_eq : G =ᶠ[𝓝 x] fun y : ℝ ↦ (y : ℂ) ^ s * (Complex.log y / s - 1 / s ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y hy; simp [G, not_le.mpr hy]
      refine (ContinuousAt.congr ?_ hfun_eq.symm).continuousWithinAt
      have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx_pos)
      exact (Complex.continuousAt_ofReal_cpow_const x s (Or.inr hx_pos.ne')).mul
        ((((Complex.hasDerivAt_log hx_slit).continuousAt).comp
          Complex.continuous_ofReal.continuousAt).div_const s |>.sub continuousAt_const)
  have hG_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivWithinAt G ((x : ℂ) ^ (s - 1) * Complex.log x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hx_pos : 0 < x := hx.1
    have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx_pos)
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx_pos.ne' hs0
    have hd2 : HasDerivAt (fun y : ℝ ↦ Complex.log y / s - 1 / s ^ 2) (1 / ((x : ℂ) * s)) x := by
      have hlog : HasDerivAt (fun y : ℝ ↦ Complex.log y) ((x : ℂ)⁻¹) x := by
        simpa using (Complex.hasDerivAt_log hx_slit).comp_ofReal
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        (hlog.div_const s).sub_const (1 / s ^ 2)
    have hprod : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s * (Complex.log y / s - 1 / s ^ 2))
        ((x : ℂ) ^ (s - 1) * Complex.log x) x :=
      (hd1.mul hd2).congr_deriv (by
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have hpow : (x : ℂ) ^ s = (x : ℂ) ^ (s - 1) * x := by
          conv_lhs => rw [show s = (s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
        rw [hpow]; field_simp; ring)
    have heq : G =ᶠ[𝓝 x] fun y : ℝ ↦ (y : ℂ) ^ s * (Complex.log y / s - 1 / s ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y hy; simp [G, not_le.mpr hy]
    exact (hprod.congr_of_eventuallyEq heq).hasDerivWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.log t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 2)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht
      have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.1.ne')).mul
        (((Complex.hasDerivAt_log ht_slit).continuousAt).comp
          Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      calc t ^ (s - 1).re * ‖Complex.log t‖
        _ ≤ t ^ (s.re - 1) * t⁻¹ := by
            simp only [Complex.sub_re, Complex.one_re]
            exact mul_le_mul_of_nonneg_left (hlog_bound t ht) (Real.rpow_nonneg ht.1.le _)
        _ = t ^ (s.re - 2) := by rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]; ring_nf
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hG_cont hG_deriv hint]
  simp only [G, not_le.mpr zero_lt_one, ↓reduceIte, le_refl, Complex.ofReal_one, Complex.one_cpow,
    Complex.log_one, zero_div, zero_sub, one_mul, sub_zero]
  ring

private lemma two_cpow_mul_integral_Ioc_half_one (s : ℂ) :
    (2 : ℂ) ^ s * (∫ u : ℝ in Ioc (1 / 2) 1, (u : ℂ) ^ (s - 1) * dyadicPeriodicCore u) =
      (Real.log 2 : ℂ) * ∫ x : ℝ in (0 : ℝ)..1,
        dyadicStripFunc x * Complex.exp (s * x * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (x * Real.log 2)
  let φ' : ℝ → ℝ := fun x ↦ Real.log 2 * φ x
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s - 1) * dyadicPeriodicCore u
  have hφ_deriv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt φ (φ' x) x := by
    intro x _
    have hd := ((hasDerivAt_id x).mul_const (Real.log 2)).exp.const_mul (1 / 2 : ℝ)
    simpa [φ, φ', mul_comm, mul_left_comm, mul_assoc] using hd
  have hφ0 : φ 0 = 1 / 2 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hg_cont : ContinuousOn g (φ '' [[(0 : ℝ), 1]]) := by
    have hg_Icc : ContinuousOn g (Icc (1 / 2 : ℝ) 1) := fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1]
      exact ((Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu_pos.ne')).mul
        ((differentiableOn_dyadicPeriodicCore.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show 0 < (u : ℂ).re by simp [hu_pos]))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    refine hg_Icc.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le zero_le_one] at hx
    refine ⟨?_, ?_⟩
    · rw [← hφ0]; dsimp [φ]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hx.1])) (by positivity)
    · rw [← hφ1]; dsimp [φ]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity)
  have hcomp := intervalIntegral.integral_deriv_smul_comp' hφ_deriv
    (Continuous.continuousOn (by unfold φ' φ; fun_prop)) hg_cont
  rw [hφ0, hφ1] at hcomp
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), ← hcomp,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hφ_pos : 0 < φ x := by dsimp [φ]; positivity
  have h2φ : (2 : ℂ) * (φ x : ℂ) = Complex.exp ((x : ℂ) * Real.log 2) := by
    dsimp [φ]; rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring_nf
  have hcore : dyadicPeriodicCore (φ x) = dyadicStripFunc x := by
    rw [← dyadicPeriodicCore_two_mul (by simp [hφ_pos]), h2φ, ← dyadicStripFunc_def]
  have hpow : (2 : ℂ) ^ s * ((φ x : ℝ) : ℂ) * ((φ x : ℝ) : ℂ) ^ (s - 1) =
      Complex.exp (s * (x : ℂ) * Real.log 2) := by
    have hφ_ne : (φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_pos.ne'
    have h1 : (φ x : ℂ) * (φ x : ℂ) ^ (s - 1) = (φ x : ℂ) ^ s := by
      conv_rhs => rw [show s = 1 + (s - 1) by ring, Complex.cpow_add _ _ hφ_ne, Complex.cpow_one]
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [mul_assoc ((2 : ℂ) ^ s), h1, h2c,
      ← Complex.ofReal_mul_cpow zero_le_two,
      ← Complex.ofReal_mul, show ((2 * φ x : ℝ) : ℂ) = (2 : ℂ) * (φ x : ℂ) by push_cast; rfl,
      h2φ, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have hlog_exp : Complex.log (Complex.exp ((x : ℂ) * Real.log 2)) = (x : ℂ) * Real.log 2 := by
      apply Complex.log_exp
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        linarith [Real.pi_pos]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        linarith [Real.pi_pos]
    rw [hlog_exp]; congr 1; ring
  dsimp only [Function.comp_apply, φ', g]
  rw [Complex.real_smul, Complex.ofReal_mul, hcore]
  linear_combination (Real.log 2 : ℂ) * dyadicStripFunc x * hpow

private lemma isBigO_atTop_dyadicHarmonic_indicator :
    ((Ioi (1 : ℝ)).indicator fun t : ℝ ↦ dyadicHarmonicSum t) =O[atTop]
      fun t : ℝ ↦ Real.exp (-1 * t) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (1 - Real.exp (-1)) ^ 2, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp only [mem_Ioi.mpr ht, indicator_of_mem, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [dyadicHarmonicSum_def, dyadicLambertSeries_def]
  set r := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hr1 : r < 1 := hr_le.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hu : ‖Complex.exp (-(t : ℂ))‖ ≤ r := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hgeom := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).div_const (1 - r)
  simp_rw [← pow_succ', mul_div_assoc] at hgeom
  have hsum_le := (norm_tsum_le_tsum_norm (summable_dyadicLambertTerm (hu.trans_lt hr1)).norm).trans
    ((summable_dyadicLambertTerm (hu.trans_lt hr1)).norm.tsum_le_tsum
      (fun p ↦ norm_dyadicLambertTerm_le hr0 hr1 hu p) hgeom.summable)
  rw [hgeom.tsum_eq] at hsum_le
  refine hsum_le.trans ?_
  have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden : (1 - Real.exp (-1)) ^ 2 ≤ (1 - r) * (1 - r) :=
    (sq (1 - Real.exp (-1))).symm ▸ mul_le_mul (by linarith) (by linarith) he1.le (by linarith)
  have hlhs : r * ((1 - r)⁻¹ / (1 - r)) = r / ((1 - r) * (1 - r)) := by
    rw [div_eq_mul_inv, ← mul_inv, div_eq_mul_inv]
  have hrhs : 1 / (1 - Real.exp (-1)) ^ 2 * Real.exp (-1 * t) = r / (1 - Real.exp (-1)) ^ 2 := by
    dsimp [r]; rw [neg_one_mul, one_div_mul_eq_div]
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_left hr0 (by positivity) hden

private lemma mellin_indicator_eq {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioi 0)
    (g : ℝ → ℂ) (s : ℂ) :
    mellin (S.indicator g) s = ∫ t : ℝ in S, (t : ℂ) ^ (s - 1) * g t := by
  simp only [mellin, smul_eq_mul]
  have h1 : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * S.indicator g t)
      (S.indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * g t) (Ioi 0) := by
    intro t _; by_cases ht : t ∈ S <;> simp [ht]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator hS_meas,
    inter_eq_self_of_subset_right hS_sub]

private lemma locallyIntegrableOn_indicator_Ioi {S : Set ℝ} (hS : MeasurableSet S)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    LocallyIntegrableOn (S.indicator g) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hKsub hK
  exact ((hg.mono hKsub).integrableOn_compact hK).indicator hS

private lemma dyadicStripFunc_fract (x : ℝ) :
    dyadicStripFunc ((Int.fract x : ℝ) : ℂ) = dyadicStripFunc (x : ℂ) := by
  have hper : Function.Periodic (fun y : ℝ ↦ dyadicStripFunc y) 1 := fun y ↦ by
    simpa using dyadicStripFunc_add_one (z := (y : ℂ))
      (by simp [Real.pi_pos, Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hstep := hper.int_mul (-⌊x⌋) x
  have harg : ((Int.fract x : ℝ) : ℂ) = ((x + (-⌊x⌋ : ℤ) * 1 : ℝ) : ℂ) := by
    congr 1; simp [Int.fract, sub_eq_add_neg]
  rw [harg]
  exact hstep

private lemma exists_bound_dyadicPeriodicCore_ofReal :
    ∃ Bp : ℝ, ∀ t : ℝ, 0 < t → ‖dyadicPeriodicCore (t : ℂ)‖ ≤ Bp := by
  have hcont_s : ContinuousOn (fun x : ℝ ↦ dyadicStripFunc x) (Icc 0 1) := fun x _ ↦
    ((differentiableOn_dyadicStripFunc.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (show |(x : ℂ).im| < Real.pi / (2 * Real.log 2) by
          rw [Complex.ofReal_im, abs_zero]
          exact div_pos Real.pi_pos (mul_pos zero_lt_two (Real.log_pos (by norm_num)))))
      ).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_s
  refine ⟨B₀, fun t ht ↦ ?_⟩
  set x := Real.log t / Real.log 2
  have htx : (t : ℂ) = Complex.exp ((x : ℂ) * Real.log 2) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      ← Complex.ofReal_exp, Real.exp_log ht]
  rw [htx, ← dyadicStripFunc_def, ← dyadicStripFunc_fract x]
  exact hB₀ (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma dslope_lhs_eq_gamma_zeta_gt_one {s : ℂ} (hs : 1 < s.re) :
    dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1 s +
      dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0 s +
      dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0 s / (2 * Real.log 2) =
    Complex.Gamma s * riemannZeta s - ((2 : ℂ) ^ s - 1) / (s - 1) +
      ((2 : ℂ) ^ s - 1) / (2 * Real.log 2 * s ^ 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hG2 : Complex.Gamma (1 + 1) = 1 := by
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
  have hz₀_0 : riemannZeta₀ 0 = 1 / 2 := by
    have h := riemannZeta_eq_inv_sub_add (s := 0) zero_ne_one
    rw [riemannZeta_zero] at h; linear_combination -h
  rw [dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, slope_def_field,
    dslope_of_ne _ hs0, slope_def_field, dslope_two_cpow_zero, dslope_of_ne _ hs0,
    slope_def_field]
  simp only [hG2, Complex.cpow_one, zero_add, Complex.Gamma_one, hz₀_0, sub_zero,
    Complex.cpow_zero]
  rw [Complex.Gamma_add_one s hs0, riemannZeta_eq_inv_sub_add hs1]
  have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  have h2_1 : (2 : ℂ) - 1 = 1 := by norm_num
  rw [h2_1]; ring

private lemma periodicCore_dyadic_integral_eq {s : ℂ}
    (hint_P : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) (Ioc 0 1)) :
    ((2 : ℂ) ^ s - 1) * (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) =
      (2 : ℂ) ^ s *
        mellin ((Ioc (1 / 2) 1).indicator fun u : ℝ ↦ dyadicPeriodicCore u) s := by
  have hhalf_sub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioi 0 :=
    fun _ hu ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu.1
  rw [mellin_indicator_eq measurableSet_Ioc hhalf_sub]
  have hint_iv : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_P
  have hsub1 : [[(0 : ℝ), 1 / 2]] ⊆ [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsub2 : [[(1 / 2 : ℝ), 1]] ⊆ [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint_iv.mono_set hsub1) (hint_iv.mono_set hsub2)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hhalf : (2 : ℂ) ^ s *
      (∫ t : ℝ in (0 : ℝ)..2⁻¹, (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) =
      ∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) ^ (s - 1) * dyadicPeriodicCore u := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t)
      (a := (0 : ℝ)) (b := 1) (c := (2⁻¹ : ℝ)) (by norm_num)
    simp only [mul_zero, mul_one, inv_inv] at hcomp
    rw [Complex.real_smul, Complex.ofReal_ofNat] at hcomp
    have hlhs : (2 : ℂ) ^ (s - 1) * (∫ x : ℝ in (0 : ℝ)..1,
        ((2⁻¹ * x : ℝ) : ℂ) ^ (s - 1) * dyadicPeriodicCore ((2⁻¹ * x : ℝ) : ℂ)) =
        ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * dyadicPeriodicCore x := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hx2_pos : 0 < (2⁻¹ : ℝ) * x := by positivity [hx.1]
      have h2x_eq : (2 : ℂ) * ((2⁻¹ * x : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
      have hcore : dyadicPeriodicCore ((2⁻¹ * x : ℝ) : ℂ) = dyadicPeriodicCore (x : ℂ) := by
        rw [← dyadicPeriodicCore_two_mul (by simp [hx2_pos]), h2x_eq]
      have hpow : (2 : ℂ) ^ (s - 1) * ((2⁻¹ * x : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 1) := by
        have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
        rw [h2c, ← Complex.ofReal_mul_cpow zero_le_two,
          ← Complex.ofReal_mul, show ((2 * (2⁻¹ * x) : ℝ) : ℂ) = (x : ℂ) by push_cast; ring]
      rw [← mul_assoc, hpow, hcore]
    have hmul := congrArg ((2 : ℂ) ^ (s - 1) * ·) hcomp
    rw [hlhs] at hmul
    have hs_split : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by ring, Complex.cpow_add _ _ two_ne_zero,
        Complex.cpow_one]
    rw [← mul_assoc, hs_split] at hmul
    exact hmul.symm
  simp only [one_div] at hadd ⊢
  linear_combination -(2 : ℂ) ^ s * hadd + hhalf

private lemma mellin_analytic_continuation_gt_one {s : ℂ} (hs : 1 < s.re) :
    dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1 s +
      dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0 s +
      dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0 s / (2 * Real.log 2) =
    (2 : ℂ) ^ s * mellin ((Ioc (1 / 2) 1).indicator fun u : ℝ ↦ dyadicPeriodicCore u) s +
      ((2 : ℂ) ^ s - 1) *
        (mellin ((Ioi 1).indicator fun t : ℝ ↦ dyadicHarmonicSum t) s -
          mellin ((Ioc 0 1).indicator fun t : ℝ ↦ dyadicRemainderTail t) s) := by
  let fH : ℝ → ℂ := (Ioi 1).indicator fun t ↦ dyadicHarmonicSum t
  let fT : ℝ → ℂ := (Ioc 0 1).indicator fun t ↦ dyadicRemainderTail t
  have h2s_ne_one : (2 : ℂ) ^ s - 1 ≠ 0 := by
    intro h0
    have hn : ‖(2 : ℂ) ^ s‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2c, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < s.re)]
  obtain ⟨Bp, hBp⟩ := exists_bound_dyadicPeriodicCore_ofReal
  have hint_P :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ Bp * t ^ (s.re - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Bp
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.1.ne')).mul
        ((differentiableOn_dyadicPeriodicCore.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [ht.1]))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hBp t ht.1) (Real.rpow_nonneg ht.1.le (s.re - 1))
  have hint_inv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 / (t : ℂ))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 2)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.1.ne')).mul
        (continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr ht.1.ne'))).continuousWithinAt
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, norm_div, norm_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, one_div, ← Real.rpow_neg_one,
        ← Real.rpow_add ht.1, Complex.sub_re, Complex.one_re]
      exact le_of_eq (by ring_nf)
  have hint_log : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Complex.log t / (2 * Real.log 2))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 2) / (2 * Real.log 2)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
      have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.1.ne')).mul
        ((((Complex.hasDerivAt_log ht_slit).continuousAt).comp
          Complex.continuous_ofReal.continuousAt).div_const _)).continuousWithinAt
    · have hlog_le : ‖Complex.log t‖ ≤ t⁻¹ := by
        rw [← Complex.ofReal_log ht.1.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (Real.log_nonpos ht.1.le ht.2), ← Real.log_inv]
        exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht.1)).trans (by linarith)
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, norm_mul, hnorm2,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num)),
        mul_div_assoc', Complex.sub_re, Complex.one_re]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc t ^ (s.re - 1) * ‖Complex.log t‖
        _ ≤ t ^ (s.re - 1) * t⁻¹ :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht.1.le _)
        _ = t ^ (s.re - 2) := by rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]; ring_nf
  have hfT_loc : LocallyIntegrableOn fT (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi measurableSet_Ioc fun t ht ↦
      ((differentiableOn_dyadicRemainderTail.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [ht.out]))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hfT_bot : fT =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(-1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨12, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_mem : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    change ‖(Ioc 0 1).indicator (fun t : ℝ ↦ dyadicRemainderTail t) x‖ ≤ _
    rw [indicator_of_mem hx_mem]
    simp only [neg_neg, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx.1]
    simpa [abs_of_pos hx.1] using norm_dyadicRemainderTail_le (w := (x : ℂ))
      (by simp [hx.1]) (by simpa [abs_of_pos hx.1] using hx.2.le)
  have hint_T :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicRemainderTail t) (Ioc 0 1) := by
    have hm_conv : MellinConvergent fT s :=
      mellinConvergent_of_isBigO_rpow (a := s.re + 1) hfT_loc
        ((Asymptotics.isBigO_zero _ _).congr'
          ((eventually_gt_atTop 1).mono fun x hx ↦ by simp [fT, not_le.mpr hx]) EventuallyEq.rfl)
        (by linarith) hfT_bot (by linarith)
    exact (hm_conv.mono_set Ioc_subset_Ioi_self).congr_fun
      (fun t ht ↦ by simp [fT, smul_eq_mul, ht]) measurableSet_Ioc
  have hdecomp : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicHarmonicSum t)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 / (t : ℂ)) +
        (t : ℂ) ^ (s - 1) * (Complex.log t / (2 * Real.log 2)) +
        (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t -
        (t : ℂ) ^ (s - 1) * dyadicRemainderTail t) (Ioc 0 1) := by
    intro t _; dsimp only; rw [dyadicPeriodicCore_def]; ring
  have hint_H_Ioc :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicHarmonicSum t) (Ioc 0 1) :=
    (((hint_inv.add hint_log).add hint_P).sub hint_T).congr_fun hdecomp.symm measurableSet_Ioc
  have hfH_loc : LocallyIntegrableOn fH (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi measurableSet_Ioi fun t ht ↦
      ((differentiableOn_dyadicHarmonicSum.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [ht.out]))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_H_Ioi :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * dyadicHarmonicSum t) (Ioi 1) := by
    have hbot : fH =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(s.re - 1)) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      simp [fH, not_lt.mpr hx.2.le]
    have hm_conv : MellinConvergent fH s :=
      mellinConvergent_of_isBigO_rpow_exp zero_lt_one hfH_loc
        isBigO_atTop_dyadicHarmonic_indicator hbot (by linarith)
    exact (hm_conv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht ↦ by simp [fH, smul_eq_mul, ht.out]) measurableSet_Ioi
  have hm_split : mellin (fun t : ℝ ↦ dyadicHarmonicSum t) s =
      (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * dyadicHarmonicSum t) + mellin fH s := by
    rw [mellin_indicator_eq measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)]
    simp only [mellin, smul_eq_mul]
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_H_Ioc hint_H_Ioi]
  have hIoc_split : (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * dyadicHarmonicSum t) =
      1 / (s - 1) - 1 / (2 * Real.log 2 * s ^ 2) +
        (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) - mellin fT s := by
    have hi1 := integral_add hint_inv hint_log
    have hi2 := integral_add (hint_inv.add hint_log) hint_P
    have hi3 := integral_sub ((hint_inv.add hint_log).add hint_P) hint_T
    dsimp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2 hi3
    rw [setIntegral_congr_fun measurableSet_Ioc hdecomp, hi3, hi2, hi1,
      integral_Ioc_inv_cpow hs, mellin_indicator_eq measurableSet_Ioc Ioc_subset_Ioi_self]
    have hlog_div : (∫ t : ℝ in Ioc 0 1,
        (t : ℂ) ^ (s - 1) * (Complex.log t / (2 * Real.log 2))) =
        -1 / (2 * Real.log 2 * s ^ 2) := by
      have hrew : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Complex.log t / (2 * Real.log 2))) =
          fun t : ℝ ↦ ((t : ℂ) ^ (s - 1) * Complex.log t) / (2 * Real.log 2) := by
        ext t; ring
      rw [hrew, integral_div, integral_Ioc_log_cpow hs]; field_simp
    rw [hlog_div]; ring
  have hm_eq := mellin_dyadicHarmonicSum_eq hs
  rw [hm_split, hIoc_split] at hm_eq
  have hmul : (((2 : ℂ) ^ s - 1) / (s - 1) -
      ((2 : ℂ) ^ s - 1) / (2 * Real.log 2 * s ^ 2) +
      ((2 : ℂ) ^ s - 1) * (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) * dyadicPeriodicCore t) -
      ((2 : ℂ) ^ s - 1) * mellin fT s) +
      ((2 : ℂ) ^ s - 1) * mellin fH s = Complex.Gamma s * riemannZeta s := by
    have hm1 := congrArg (((2 : ℂ) ^ s - 1) * ·) hm_eq
    rw [mul_div_cancel₀ _ h2s_ne_one] at hm1
    linear_combination hm1
  rw [dslope_lhs_eq_gamma_zeta_gt_one hs]
  linear_combination -hmul + periodicCore_dyadic_integral_eq hint_P

private lemma mellin_analytic_continuation :
    let E₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0
    let E₂ : ℂ → ℂ := dslope E₁ 0
    let A₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1
    let A₀ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0
    ∀ ⦃s : ℂ⦄, -1 < s.re →
      A₁ s + A₀ s + E₂ s / (2 * Real.log 2) =
        (Real.log 2 : ℂ) * (∫ x : ℝ in (0 : ℝ)..1,
          dyadicStripFunc x * Complex.exp (s * x * Real.log 2)) +
        ((2 : ℂ) ^ s - 1) *
          (mellin ((Ioi 1).indicator fun t : ℝ ↦ dyadicHarmonicSum t) s -
            mellin ((Ioc 0 1).indicator fun t : ℝ ↦ dyadicRemainderTail t) s) := by
  intro E₁ E₂ A₁ A₀
  set U : Set ℂ := {s : ℂ | -1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reCLM.isLinear (-1)).isPreconnected
  have h2_diff : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) := differentiable_two_cpow
  have hE₂_diff : Differentiable ℂ E₂ := differentiable_dslope_dslope_two_cpow
  have hGamma_shift : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) U :=
    differentiableOn_gamma_add_one
  have hA₁_diff : DifferentiableOn ℂ A₁ U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds (by simp [U]))).mpr
      (hGamma_shift.sub (h2_diff.differentiableOn.sub (differentiableOn_const 1)))
  have hA₀_diff : DifferentiableOn ℂ A₀ U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds (by simp [U]))).mpr
      (hGamma_shift.mul
        (differentiable_riemannZeta₀.differentiableOn.sub (differentiableOn_const 1)))
  let LHS : ℂ → ℂ := fun s ↦ A₁ s + A₀ s + E₂ s / (2 * Real.log 2)
  have hLHS_an : AnalyticOnNhd ℂ LHS U :=
    ((hA₁_diff.add hA₀_diff).add (hE₂_diff.differentiableOn.div_const _)).analyticOnNhd hU_open
  let fP : ℝ → ℂ := (Ioc (1 / 2) 1).indicator fun u ↦ dyadicPeriodicCore u
  let fH : ℝ → ℂ := (Ioi 1).indicator fun t ↦ dyadicHarmonicSum t
  let fT : ℝ → ℂ := (Ioc 0 1).indicator fun t ↦ dyadicRemainderTail t
  have hfP_loc : LocallyIntegrableOn fP (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi measurableSet_Ioc fun u hu ↦
      ((differentiableOn_dyadicPeriodicCore.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [hu.out]))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hfP_diff : Differentiable ℂ (mellin fP) := by
    intro s
    have htop : fP =O[atTop] fun x : ℝ ↦ x ^ (-(s.re + 1)) :=
      (Asymptotics.isBigO_zero _ _).congr'
        ((eventually_gt_atTop 1).mono fun x hx ↦ by simp [fP, not_le.mpr hx]) EventuallyEq.rfl
    have hbot : fP =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(s.re - 1)) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      change 0 = (Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ ↦ dyadicPeriodicCore (u : ℂ)) x
      exact (indicator_of_notMem (fun h ↦ by linarith [hx.2, h.1]) _).symm
    exact mellin_differentiableAt_of_isBigO_rpow hfP_loc htop (by linarith) hbot (by linarith)
  have hfH_loc : LocallyIntegrableOn fH (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi measurableSet_Ioi fun t ht ↦
      ((differentiableOn_dyadicHarmonicSum.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [ht.out]))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hfH_diff : Differentiable ℂ (mellin fH) := fun s ↦ by
    have hbot : fH =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(s.re - 1)) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      simp [fH, not_lt.mpr hx.2.le]
    exact mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hfH_loc
      isBigO_atTop_dyadicHarmonic_indicator hbot (by linarith)
  have hfT_loc : LocallyIntegrableOn fT (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi measurableSet_Ioc fun t ht ↦
      ((differentiableOn_dyadicRemainderTail.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [ht.out]))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hfT_bot : fT =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(-1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨12, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_mem : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    change ‖(Ioc 0 1).indicator (fun t : ℝ ↦ dyadicRemainderTail t) x‖ ≤ _
    rw [indicator_of_mem hx_mem]
    simp only [neg_neg, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx.1]
    simpa [abs_of_pos hx.1] using norm_dyadicRemainderTail_le (w := (x : ℂ))
      (by simp [hx.1]) (by simpa [abs_of_pos hx.1] using hx.2.le)
  have hfT_diff : DifferentiableOn ℂ (mellin fT) U := fun s hs ↦
    (mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) hfT_loc
      ((Asymptotics.isBigO_zero _ _).congr'
        ((eventually_gt_atTop 1).mono fun x hx ↦ by simp [fT, not_le.mpr hx]) EventuallyEq.rfl)
      (by linarith) hfT_bot hs).differentiableWithinAt
  let RHS : ℂ → ℂ := fun s ↦
    (2 : ℂ) ^ s * mellin fP s + ((2 : ℂ) ^ s - 1) * (mellin fH s - mellin fT s)
  have hRHS_an : AnalyticOnNhd ℂ RHS U :=
    (((h2_diff.differentiableOn.mul hfP_diff.differentiableOn).add
      ((h2_diff.differentiableOn.sub (differentiableOn_const 1)).mul
        (hfH_diff.differentiableOn.sub hfT_diff)))).analyticOnNhd hU_open
  have heq_on : EqOn LHS RHS U := by
    refine hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_pre
      (show (2 : ℂ) ∈ U by simp [U]; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with s hs
    exact mellin_analytic_continuation_gt_one hs
  intro s hs
  have h := heq_on hs
  dsimp [LHS, RHS, fP] at h
  have hhalf_sub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioi 0 :=
    fun _ hu ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu.1
  rw [mellin_indicator_eq measurableSet_Ioc hhalf_sub (fun u ↦ dyadicPeriodicCore u),
    two_cpow_mul_integral_Ioc_half_one] at h
  exact h

/-- Mellin residue identity: for every `k ≠ 0`, `Γ(χ_k) ζ(χ_k) = (log 2) * ĝ(-k)`. -/
theorem gamma_mul_riemannZeta_dyadicMellinPole_eq {k : ℤ} (hk : k ≠ 0) :
    Complex.Gamma (dyadicMellinPole k) * riemannZeta (dyadicMellinPole k) =
      (Real.log 2 : ℂ) * dyadicStripFourierCoeff (-k) := by
  set s := dyadicMellinPole k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  have hs_re : s.re = 0 := by
    have hs_eq : s = ((2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [s, dyadicMellinPole]; push_cast; field_simp
    rw [hs_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self]
  have hs0 : s ≠ 0 := by
    dsimp [s, dyadicMellinPole]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk))
      hlog2_ne
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hs_re; norm_num at hs_re
  have h2s : (2 : ℂ) ^ s = 1 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_log zero_le_two]
    dsimp [s, dyadicMellinPole]
    have hexp : (Real.log 2 : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / Real.log 2) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hcont := mellin_analytic_continuation (s := s) (by rw [hs_re]; norm_num)
  have hz₀_0 : riemannZeta₀ 0 = 1 / 2 := by
    have h := riemannZeta_eq_inv_sub_add (s := 0) zero_ne_one
    rw [riemannZeta_zero] at h; linear_combination -h
  have hG2 : Complex.Gamma (1 + 1) = 1 := by
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
  have hLHS : dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1 s +
      dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0 s +
      dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0 s / (2 * Real.log 2) =
      Complex.Gamma s * riemannZeta s := by
    rw [dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, slope_def_field,
      dslope_of_ne _ hs0, slope_def_field, dslope_two_cpow_zero, dslope_of_ne _ hs0,
      slope_def_field]
    simp only [hG2, h2s, sub_self, Complex.cpow_one, zero_add, Complex.Gamma_one, hz₀_0,
      sub_zero, Complex.cpow_zero]
    rw [Complex.Gamma_add_one s hs0, riemannZeta_eq_inv_sub_add hs1]
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
    have h2_1 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h2_1]; ring
  rw [hLHS, h2s, sub_self, zero_mul, add_zero] at hcont
  rw [hcont, dyadicStripFourierCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2
  dsimp [s, dyadicMellinPole]
  push_cast
  field_simp

/-- Sectorial exponential decay and absolute summability of the Mellin residue terms on closed
subsectors `|w.arg| ≤ θ₀ < π / 2` of `{w : ℂ | 0 < w.re}`. -/
theorem summable_norm_dyadicOscillatoryTerm_of_arg_le {θ₀ : ℝ}
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) :
    ∃ C > 0, ∃ κ > 0, ∀ ⦃w : ℂ⦄, 0 < w.re → |w.arg| ≤ θ₀ →
      (∀ k : {k : ℤ // k ≠ 0},
        ‖Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
          w ^ (-dyadicMellinPole k.val)‖ ≤ C * Real.exp (-κ * |(k.val : ℝ)|)) ∧
      Summable fun k : {k : ℤ // k ≠ 0} ↦
        ‖Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
          w ^ (-dyadicMellinPole k.val)‖ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set θ₁ := (θ₀ + Real.pi / 2) / 2
  set Y := θ₁ / Real.log 2
  have hY0 : 0 ≤ Y := by dsimp [Y, θ₁]; positivity
  have hY_lt : Y < Real.pi / (2 * Real.log 2) := by
    dsimp [Y, θ₁]
    rw [div_lt_div_iff₀ hlog2_pos (by positivity)]
    nlinarith
  obtain ⟨M, hM_pos, hM_bound⟩ := norm_dyadicStripFourierCoeff_le hY0 hY_lt
  set κ := 2 * Real.pi * (θ₁ - θ₀) / Real.log 2
  have hκ_pos : 0 < κ := by
    dsimp [κ, θ₁]; refine div_pos ?_ hlog2_pos; nlinarith [Real.pi_pos]
  have hsum_exp : Summable fun k : {k : ℤ // k ≠ 0} ↦
      (Real.log 2 * M) * Real.exp (-κ * |(k.val : ℝ)|) :=
    ((summable_int_exp_neg_abs hκ_pos).mul_left (Real.log 2 * M)).subtype _
  refine ⟨Real.log 2 * M, by positivity, κ, hκ_pos, fun w hw harg ↦ ?_⟩
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hterm_le : ∀ k : {k : ℤ // k ≠ 0},
      ‖Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
        w ^ (-dyadicMellinPole k.val)‖ ≤ (Real.log 2 * M) * Real.exp (-κ * |(k.val : ℝ)|) := by
    intro k
    rw [norm_mul, gamma_mul_riemannZeta_dyadicMellinPole_eq k.property, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlog2_pos]
    have hc_le := hM_bound (-k.val)
    rw [Int.cast_neg, abs_neg] at hc_le
    have hw_pow : ‖w ^ (-dyadicMellinPole k.val)‖ ≤
        Real.exp (2 * Real.pi * θ₀ * |(k.val : ℝ)| / Real.log 2) := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hlog_w : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
        rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
      have hre_calc : (Complex.log w * (-dyadicMellinPole k.val)).re =
          2 * Real.pi * (k.val : ℝ) * w.arg / Real.log 2 := by
        have hpole : -dyadicMellinPole k.val =
            -((2 * Real.pi * (k.val : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I := by
          dsimp [dyadicMellinPole]; push_cast; ring
        rw [hlog_w, hpole]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre_calc]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      have habs : (k.val : ℝ) * w.arg ≤ |(k.val : ℝ)| * |w.arg| := by
        rw [← abs_mul]; exact le_abs_self _
      have hmul_arg : |(k.val : ℝ)| * |w.arg| ≤ θ₀ * |(k.val : ℝ)| := by
        nlinarith [abs_nonneg (k.val : ℝ)]
      nlinarith [Real.pi_pos]
    calc Real.log 2 * ‖dyadicStripFourierCoeff (-k.val)‖ * ‖w ^ (-dyadicMellinPole k.val)‖
      _ ≤ Real.log 2 * (M * Real.exp (-2 * Real.pi * |(k.val : ℝ)| * Y)) *
            Real.exp (2 * Real.pi * θ₀ * |(k.val : ℝ)| / Real.log 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_le hlog2_pos.le) hw_pow
            (norm_nonneg _) (by positivity)
      _ = (Real.log 2 * M) *
            (Real.exp (-2 * Real.pi * |(k.val : ℝ)| * Y) *
              Real.exp (2 * Real.pi * θ₀ * |(k.val : ℝ)| / Real.log 2)) := by ring
      _ = (Real.log 2 * M) * Real.exp (-κ * |(k.val : ℝ)|) := by
          rw [← Real.exp_add]
          congr 2; dsimp [Y, κ]; field_simp; ring
  exact ⟨hterm_le, .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_exp⟩

/-- Holomorphicity of `dyadicOscillatorySum` on `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_dyadicOscillatorySum :
    DifferentiableOn ℂ dyadicOscillatorySum {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  have hw₀_re : 0 < w₀.re := hw₀
  set r := w₀.re / 2
  have hr_pos : 0 < r := half_pos hw₀_re
  have hcb_re : ∀ w ∈ Metric.closedBall w₀ r, 0 < w.re := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - w₀)).trans hw
    rw [Complex.sub_re] at hre
    linarith [abs_le.mp hre, show r = w₀.re / 2 from rfl]
  have hcb_slit : ∀ w ∈ Metric.closedBall w₀ r, w ∈ Complex.slitPlane :=
    fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hcb_re w hw))
  have hcont_arg : ContinuousOn (fun w : ℂ ↦ |w.arg|) (Metric.closedBall w₀ r) :=
    continuous_abs.comp_continuousOn fun w hw ↦
      (Complex.continuousAt_arg (hcb_slit w hw)).continuousWithinAt
  obtain ⟨w_max, hw_max_in, hw_max⟩ := (isCompact_closedBall w₀ r).exists_isMaxOn
    ⟨w₀, Metric.mem_closedBall_self hr_pos.le⟩ hcont_arg
  set θ₀ := |w_max.arg|
  have hθ₀_lt : θ₀ < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hcb_re w_max hw_max_in))
  obtain ⟨C, _, κ, hκ_pos, hsec⟩ :=
    summable_norm_dyadicOscillatoryTerm_of_arg_le (abs_nonneg _) hθ₀_lt
  have hmaj : Summable fun k : {k : ℤ // k ≠ 0} ↦ C * Real.exp (-κ * |(k.val : ℝ)|) :=
    ((summable_int_exp_neg_abs hκ_pos).mul_left C).subtype _
  have hball_diff : DifferentiableOn ℂ dyadicOscillatorySum (Metric.ball w₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun k w hw ↦ ?_) Metric.isOpen_ball (fun k w hw ↦ ?_)
    · exact ((differentiableAt_id.cpow_const
        (hcb_slit w (Metric.ball_subset_closedBall hw))).const_mul _).differentiableWithinAt
    · exact (hsec (hcb_re w (Metric.ball_subset_closedBall hw))
        (hw_max (Metric.ball_subset_closedBall hw))).1 k
  exact (hball_diff.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

private lemma dslope_two_pi_sub_cos_zero :
    dslope (fun z : ℂ ↦ (2 * Real.pi : ℂ) ^ z - Complex.cos (Real.pi * z / 2)) 0 0 =
      Real.log (2 * Real.pi) := by
  let f₁ : ℂ → ℂ := fun z ↦ (2 * Real.pi : ℂ) ^ z
  let Fg : ℂ → ℂ := fun z ↦ (2 * Real.pi : ℂ) ^ z - Complex.cos (Real.pi * z / 2)
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hf₁_diff : Differentiable ℂ f₁ := fun _ ↦ differentiableAt_id.const_cpow (Or.inl h2pi_ne)
  have hcos_lin_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.cos (Real.pi * z / 2)) :=
    Complex.differentiable_cos.comp
      (((differentiable_id (𝕜 := ℂ)).const_mul (Real.pi : ℂ)).div_const 2)
  have hFg_diff : Differentiable ℂ Fg := hf₁_diff.fun_sub hcos_lin_diff
  have hG_diff : Differentiable ℂ (dslope Fg 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact hFg_diff.differentiableOn
  have hd₁_diff : Differentiable ℂ (dslope f₁ 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact hf₁_diff.differentiableOn
  have hdcos_diff : Differentiable ℂ (dslope Complex.cos 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact Complex.differentiable_cos.differentiableOn
  have hd₁_0 : dslope f₁ 0 0 = Real.log (2 * Real.pi) := by
    rw [dslope_same]
    have hd : HasDerivAt f₁
        ((2 * Real.pi : ℂ) ^ (0 : ℂ) * Complex.log (2 * Real.pi : ℂ) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_cpow (c := (2 * Real.pi : ℂ)) (Or.inl h2pi_ne)
    have hval : (2 * Real.pi : ℂ) ^ (0 : ℂ) * Complex.log (2 * Real.pi : ℂ) * 1 =
        Real.log (2 * Real.pi) := by
      rw [Complex.cpow_zero, one_mul, mul_one,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log Real.two_pi_pos.le]
    exact (hval ▸ hd).deriv
  have hdcos_0 : dslope Complex.cos 0 0 = 0 := by
    rw [dslope_same, Complex.deriv_cos, Complex.sin_zero, neg_zero]
  have ht1 : Tendsto (dslope Fg 0) (𝓝[≠] 0) (𝓝 (dslope Fg 0 0)) :=
    hG_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcongr : dslope Fg 0 =ᶠ[𝓝[≠] 0] fun z : ℂ ↦
      dslope f₁ 0 z - (Real.pi / 2 : ℂ) * dslope Complex.cos 0 (Real.pi * z / 2) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hw0 : (Real.pi : ℂ) * z / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hpi_ne hz0) two_ne_zero
    rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, dslope_of_ne _ hw0,
      slope_def_field, slope_def_field, slope_def_field]
    simp only [Fg, f₁, Complex.cpow_zero, mul_zero, zero_div, Complex.cos_zero, sub_zero]
    field_simp; ring
  have ht2 : Tendsto (dslope Fg 0) (𝓝[≠] 0) (𝓝 (Real.log (2 * Real.pi))) := by
    refine Tendsto.congr' hcongr.symm ?_
    have hcont : Continuous fun z : ℂ ↦
        dslope f₁ 0 z - (Real.pi / 2 : ℂ) * dslope Complex.cos 0 (Real.pi * z / 2) :=
      hd₁_diff.continuous.sub (continuous_const.mul
        (hdcos_diff.continuous.comp ((continuous_const.mul continuous_id).div_const 2)))
    have ht0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    rwa [mul_zero, zero_div, hd₁_0, hdcos_0, mul_zero, sub_zero] at ht0
  exact tendsto_nhds_unique ht1 ht2

private lemma continuousAt_mellin_lhs_zero :
    ContinuousAt (fun s : ℂ ↦
      dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1 s +
        dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0 s +
        dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0 s / (2 * Real.log 2)) 0 := by
  set U : Set ℂ := {s : ℂ | -1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2_diff : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) := differentiable_two_cpow
  have hE₂_diff : Differentiable ℂ (dslope (dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0) 0) :=
    differentiable_dslope_dslope_two_cpow
  have hGamma_shift : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) U :=
    differentiableOn_gamma_add_one
  have hA₁_diff : DifferentiableOn ℂ
      (dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1) U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds (by simp [U]))).mpr
      (hGamma_shift.sub (h2_diff.differentiableOn.sub (differentiableOn_const 1)))
  have hA₀_diff : DifferentiableOn ℂ
      (dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0) U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds (by simp [U]))).mpr
      (hGamma_shift.mul
        (differentiable_riemannZeta₀.differentiableOn.sub (differentiableOn_const 1)))
  exact (((hA₁_diff.add hA₀_diff).add
    (hE₂_diff.differentiableOn.div_const _)).differentiableAt
    (hU_open.mem_nhds (by simp [U]))).continuousAt

private lemma dyadicStripFourierCoeff_zero :
    dyadicStripFourierCoeff 0 =
      ((Real.eulerMascheroniConstant - Real.log Real.pi) / (2 * Real.log 2) - 1 / 4 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  let E₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ (2 : ℂ) ^ z) 0
  let E₂ : ℂ → ℂ := dslope E₁ 0
  let A₁ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) - ((2 : ℂ) ^ z - 1)) 1
  let A₀ : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.Gamma (z + 1) * (riemannZeta₀ z - 1)) 0
  let LHS : ℂ → ℂ := fun s ↦ A₁ s + A₀ s + E₂ s / (2 * Real.log 2)
  have hcont0 := mellin_analytic_continuation (s := 0) (by simp)
  simp only [Complex.cpow_zero, sub_self, zero_mul, add_zero, Complex.exp_zero, mul_one] at hcont0
  have hc0 : (Real.log 2 : ℂ) * dyadicStripFourierCoeff 0 = LHS 0 := by
    rw [dyadicStripFourierCoeff_def]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact hcont0.symm
  have h2_diff : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) := differentiable_two_cpow
  have hE₂_diff : Differentiable ℂ E₂ := differentiable_dslope_dslope_two_cpow
  have hLHS_cont : ContinuousAt LHS 0 := continuousAt_mellin_lhs_zero
  have hlim1 : Tendsto (fun x : ℝ ↦ LHS x) (𝓝[>] 0) (𝓝 (LHS 0)) :=
    (hLHS_cont.tendsto.comp Complex.continuous_ofReal.continuousAt).mono_left
      (by simp [nhdsWithin_le_nhds])
  have hlim2 : Tendsto (fun x : ℝ ↦ LHS x) (𝓝[>] 0)
      (𝓝 (((Real.eulerMascheroniConstant - Real.log Real.pi) / 2 - Real.log 2 / 4 : ℝ) : ℂ)) := by
    let Fg : ℂ → ℂ := fun z ↦ (2 * Real.pi : ℂ) ^ z - Complex.cos (Real.pi * z / 2)
    let G : ℂ → ℂ := dslope Fg 0
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have hFg_diff : Differentiable ℂ Fg :=
      Differentiable.fun_sub (fun _ ↦ differentiableAt_id.const_cpow (Or.inl h2pi_ne))
        (Complex.differentiable_cos.comp
          (((differentiable_id (𝕜 := ℂ)).const_mul (Real.pi : ℂ)).div_const 2))
    have hG_diff : Differentiable ℂ G := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
      exact hFg_diff.differentiableOn
    have hG_zero : G 0 = Real.log (2 * Real.pi) := dslope_two_pi_sub_cos_zero
    have hcongr : (fun x : ℝ ↦ LHS x) =ᶠ[𝓝[>] 0] fun x : ℝ ↦
        (1 / (2 * Complex.cos (Real.pi * (x : ℂ) / 2))) *
          (-G x + (2 * Real.pi : ℂ) ^ (x : ℂ) * riemannZeta₀ (1 - (x : ℂ))) +
        E₂ x / (2 * Real.log 2) - ((2 : ℂ) ^ (x : ℂ) - 1) / ((x : ℂ) - 1) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hx1 : (x : ℂ) ≠ 1 := by
        intro h; have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at hre; linarith [hx.2]
      have h1x_ne : 1 - (x : ℂ) ≠ 1 := by intro h; apply hx0; linear_combination -h
      have hx_not_neg : ∀ n : ℕ, (x : ℂ) ≠ -n := by
        intro n h; have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hcos_ne : Complex.cos (Real.pi * (x : ℂ) / 2) ≠ 0 := by
        have harg : (Real.pi : ℂ) * (x : ℂ) / 2 = ((Real.pi * x / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
        exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hx.1],
          by nlinarith [Real.pi_pos, hx.2]⟩).ne'
      have hfe := riemannZeta_one_sub hx_not_neg hx1
      rw [riemannZeta_eq_inv_sub_add h1x_ne] at hfe
      have hGx : G x =
          ((2 * Real.pi : ℂ) ^ (x : ℂ) - Complex.cos (Real.pi * (x : ℂ) / 2)) / (x : ℂ) := by
        dsimp only [G, Fg]
        rw [dslope_of_ne _ hx0, slope_def_field]; simp
      have hz₀_0 : riemannZeta₀ 0 = 1 / 2 := by
        have h := riemannZeta_eq_inv_sub_add (s := 0) zero_ne_one
        rw [riemannZeta_zero] at h; linear_combination -h
      have hG2 : Complex.Gamma (1 + 1) = 1 := by
        rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
      have hLHS_x : LHS x =
          Complex.Gamma x * riemannZeta x - ((2 : ℂ) ^ (x : ℂ) - 1) / ((x : ℂ) - 1) +
            (1 / (2 * (x : ℂ))) + E₂ x / (2 * Real.log 2) := by
        dsimp only [LHS, A₁, A₀]
        rw [dslope_of_ne _ hx1, slope_def_field, dslope_of_ne _ hx0, slope_def_field,
          hG2, zero_add, Complex.Gamma_one, hz₀_0, sub_zero, Complex.cpow_one,
          Complex.Gamma_add_one (x : ℂ) hx0, riemannZeta_eq_inv_sub_add hx1]
        have : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hx1
        field_simp
        norm_num; ring
      rw [hLHS_x, hGx]
      have hgz : Complex.Gamma x * riemannZeta x =
          ((2 * Real.pi : ℂ) ^ (x : ℂ) / (2 * Complex.cos (Real.pi * (x : ℂ) / 2))) *
            ((1 - (x : ℂ) - 1)⁻¹ + riemannZeta₀ (1 - (x : ℂ))) := by
        have hm := congrArg ((2 * Real.pi : ℂ) ^ (x : ℂ) /
          (2 * Complex.cos (Real.pi * (x : ℂ) / 2)) * ·) hfe
        have hrhs : ((2 * Real.pi : ℂ) ^ (x : ℂ) / (2 * Complex.cos (Real.pi * (x : ℂ) / 2))) *
            (2 * (2 * Real.pi : ℂ) ^ (-(x : ℂ)) * Complex.Gamma x *
              Complex.cos (Real.pi * (x : ℂ) / 2) * riemannZeta x) =
            Complex.Gamma x * riemannZeta x := by
          have hrew : (2 * Real.pi : ℂ) ^ (-(x : ℂ)) = ((2 * Real.pi : ℂ) ^ (x : ℂ))⁻¹ :=
            Complex.cpow_neg _ _
          have h2pi_ne' : (2 * Real.pi : ℂ) ^ (x : ℂ) ≠ 0 := by
            rw [Ne, Complex.cpow_eq_zero_iff]; simp
          rw [hrew]; field_simp
        rw [hrhs] at hm
        exact hm.symm
      rw [hgz]; field_simp; ring
    refine Tendsto.congr' hcongr.symm ?_
    have hcont_rhs : ContinuousAt (fun z : ℂ ↦
        (1 / (2 * Complex.cos (Real.pi * z / 2))) *
          (-G z + (2 * Real.pi : ℂ) ^ z * riemannZeta₀ (1 - z)) +
        E₂ z / (2 * Real.log 2) - ((2 : ℂ) ^ z - 1) / (z - 1)) 0 := by
      have hcos0 : 2 * Complex.cos (Real.pi * (0 : ℂ) / 2) ≠ 0 := by simp
      have hsub1 : (0 : ℂ) - 1 ≠ 0 := by norm_num
      have hcos_cont : ContinuousAt (fun z : ℂ ↦ 2 * Complex.cos (Real.pi * z / 2)) 0 :=
        ((Complex.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const 2)).const_mul 2).continuousAt
      have hnum_cont : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) 0 :=
        (h2_diff.continuous.sub continuous_const).continuousAt
      have hden_cont : ContinuousAt (fun z : ℂ ↦ z - 1) 0 :=
        (continuous_id.sub continuous_const).continuousAt
      have hmid_cont : ContinuousAt
          (fun z : ℂ ↦ -G z + (2 * Real.pi : ℂ) ^ z * riemannZeta₀ (1 - z)) 0 :=
        hG_diff.continuous.continuousAt.neg.add
          (((differentiableAt_id (x := (0 : ℂ))).const_cpow (Or.inl h2pi_ne)).continuousAt.mul
            ((differentiable_riemannZeta₀.continuous.comp
              (continuous_const.sub continuous_id)).continuousAt))
      exact ((((continuous_const.continuousAt.div hcos_cont hcos0).mul hmid_cont).add
        (hE₂_diff.continuous.continuousAt.div_const _)).sub
        (hnum_cont.div hden_cont hsub1))
    have ht := (hcont_rhs.tendsto.comp Complex.continuous_ofReal.continuousAt).mono_left
      (by simp [nhdsWithin_le_nhds] : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine ht.trans (le_of_eq (congrArg 𝓝 ?_))
    have hE₂_zero : E₂ 0 = (Real.log 2 : ℂ) ^ 2 / 2 := dslope_dslope_two_cpow_zero
    change (1 / (2 * Complex.cos (Real.pi * ((0 : ℝ) : ℂ) / 2))) *
        (-G ((0 : ℝ) : ℂ) +
          (2 * Real.pi : ℂ) ^ ((0 : ℝ) : ℂ) * riemannZeta₀ (1 - ((0 : ℝ) : ℂ))) +
      E₂ ((0 : ℝ) : ℂ) / (2 * Real.log 2) -
        ((2 : ℂ) ^ ((0 : ℝ) : ℂ) - 1) / (((0 : ℝ) : ℂ) - 1) = _
    rw [Complex.ofReal_zero]
    simp only [mul_zero, zero_div, Complex.cos_zero, mul_one, hG_zero, Complex.cpow_zero, sub_zero,
      riemannZeta₀_one, one_mul, hE₂_zero, sub_self, zero_sub]
    rw [Real.log_mul two_ne_zero Real.pi_pos.ne']
    push_cast; field_simp; ring
  have hLHS_eq := tendsto_nhds_unique hlim1 hlim2
  rw [hLHS_eq] at hc0
  apply mul_left_cancel₀ hlog2_ne
  rw [hc0]; push_cast; field_simp

private def negNonzeroIntEquiv : {k : ℤ // k ≠ 0} ≃ {k : ℤ // k ≠ 0} where
  toFun k := ⟨-k.val, neg_ne_zero.mpr k.property⟩
  invFun k := ⟨-k.val, neg_ne_zero.mpr k.property⟩
  left_inv k := by ext; simp
  right_inv k := by ext; simp

/-- **Flajolet–Prodinger sectorial Mellin asymptotic expansion**: on any closed subsector
`|w.arg| ≤ θ₀ < π / 2` of `{w : ℂ | 0 < w.re}`, `H_2(w)` equals
$\frac{1}{w} + \frac{\log w}{2\log 2} + \frac{\gamma - \log\pi}{2\log 2} - \frac{1}{4}
+ \frac{1}{\log 2}\Phi_2(w) + O(|w|)$ as $w \to 0$. -/
theorem flajolet_prodinger_dyadic_harmonic_asymptotic {θ₀ : ℝ}
    (_hθ₀_nonneg : 0 ≤ θ₀) (_hθ₀_lt : θ₀ < Real.pi / 2) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃w : ℂ⦄,
      0 < w.re → |w.arg| ≤ θ₀ → ‖w‖ ≤ δ →
        ‖dyadicHarmonicSum w -
          (1 / w + Complex.log w / (2 * Real.log 2) +
            ((Real.eulerMascheroniConstant - Real.log Real.pi) / (2 * Real.log 2) - 1 / 4 : ℝ) +
            (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w)‖ ≤ C * ‖w‖ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hper : Function.Periodic (fun x : ℝ ↦ dyadicStripFunc x) 1 := fun x ↦ by
    simpa using dyadicStripFunc_add_one (z := (x : ℂ)) (by simp [Real.pi_pos, hlog2_pos])
  have hstrip_real_cont : Continuous (fun x : ℝ ↦ dyadicStripFunc x) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (differentiableOn_dyadicStripFunc.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (show |(x : ℂ).im| < Real.pi / (2 * Real.log 2) by
          rw [Complex.ofReal_im, abs_zero]
          exact div_pos Real.pi_pos (mul_pos zero_lt_two hlog2_pos)))
      ).continuousAt.comp Complex.continuous_ofReal.continuousAt
  let gCircle : C(UnitAddCircle, ℂ) :=
    ⟨AddCircle.liftIco 1 0 (fun x : ℝ ↦ dyadicStripFunc x),
      AddCircle.liftIco_zero_continuous (by simpa using (hper 0).symm)
        hstrip_real_cont.continuousOn⟩
  have hgCircle_coe : ∀ x : ℝ, gCircle (x : UnitAddCircle) = dyadicStripFunc x := by
    intro x
    have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) :=
      (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨-⌊x⌋, by rw [Int.fract, zsmul_eq_mul]; push_cast; ring⟩)
    rw [hcoe]
    change AddCircle.liftIco 1 0 (fun y : ℝ ↦ dyadicStripFunc y)
      ((Int.fract x : ℝ) : UnitAddCircle) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
    exact dyadicStripFunc_fract x
  have hfc_eq : ∀ n : ℤ, AddCircle.fourierCoeff gCircle n = dyadicStripFourierCoeff n := by
    intro n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral gCircle n 0, div_one, one_smul, zero_add,
      dyadicStripFourierCoeff_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hgCircle_coe x, AddCircle.fourier_coe_apply]
    simp only [Int.cast_neg, Complex.ofReal_one, div_one, mul_comm]
    congr 2; ring
  have hfc_sum : Summable (AddCircle.fourierCoeff gCircle) := by
    set Y := Real.pi / (4 * Real.log 2)
    obtain ⟨M, _, hM⟩ := norm_dyadicStripFourierCoeff_le (Y := Y) (by positivity)
      (by dsimp [Y]; exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
    have hY_pos : 0 < 2 * Real.pi * Y := by dsimp [Y]; positivity
    have hint : Summable fun n : ℤ ↦ M * Real.exp (-2 * Real.pi * |(n : ℝ)| * Y) :=
      ((summable_int_exp_neg_abs hY_pos).mul_left M).congr fun n ↦ by ring_nf
    exact .of_norm_bounded hint fun n ↦ (hfc_eq n).symm ▸ hM n
  set c₀ : ℂ :=
    (((Real.eulerMascheroniConstant - Real.log Real.pi) / (2 * Real.log 2) - 1 / 4 : ℝ) : ℂ)
  have hreal_id : ∀ t : ℝ, 0 < t →
      dyadicPeriodicCore t = c₀ + (1 / Real.log 2 : ℝ) * dyadicOscillatorySum t := by
    intro t ht
    set x := Real.log t / Real.log 2
    have htx : (t : ℂ) = Complex.exp ((x : ℂ) * Real.log 2) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hlog2_pos.ne', ← Complex.ofReal_exp,
        Real.exp_log ht]
    have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hfc_sum (x : UnitAddCircle)
    rw [hgCircle_coe x, dyadicStripFunc_def, ← htx] at hpt
    have hsplit_zero := hasSum_ite_sub_hasSum hpt 0
    have hzero_term : AddCircle.fourierCoeff gCircle 0 • AddCircle.fourier 0
        (x : UnitAddCircle) = c₀ := by
      rw [hfc_eq 0, dyadicStripFourierCoeff_zero, AddCircle.fourier_zero, smul_eq_mul, mul_one]
    rw [hzero_term] at hsplit_zero
    have hind : (fun n : ℤ ↦ if n = 0 then (0 : ℂ) else
        AddCircle.fourierCoeff gCircle n • AddCircle.fourier n (x : UnitAddCircle)) =
        ({k : ℤ | k ≠ 0}).indicator fun n ↦
          AddCircle.fourierCoeff gCircle n • AddCircle.fourier n (x : UnitAddCircle) := by
      ext n; by_cases hn : n = 0 <;> simp [hn]
    rw [hind] at hsplit_zero
    have hsub_sum : HasSum
        (fun k : {k : ℤ // k ≠ 0} ↦
          AddCircle.fourierCoeff gCircle k.val • AddCircle.fourier k.val (x : UnitAddCircle))
        (dyadicPeriodicCore t - c₀) :=
      hasSum_subtype_iff_indicator.mpr hsplit_zero
    have hneg_sum := (negNonzeroIntEquiv.hasSum_iff).mpr hsub_sum
    have hterm_eq : ∀ k : {k : ℤ // k ≠ 0},
        ((1 / Real.log 2 : ℝ) : ℂ) *
          (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) *
            (t : ℂ) ^ (-dyadicMellinPole k.val)) =
        ((fun j : {k : ℤ // k ≠ 0} ↦
          AddCircle.fourierCoeff gCircle j.val •
            AddCircle.fourier j.val (x : UnitAddCircle)) ∘ negNonzeroIntEquiv) k := by
      intro k
      change _ =
        AddCircle.fourierCoeff gCircle (-k.val) • AddCircle.fourier (-k.val) (x : UnitAddCircle)
      rw [smul_eq_mul, hfc_eq (-k.val), AddCircle.fourier_coe_apply]
      have hgz := gamma_mul_riemannZeta_dyadicMellinPole_eq k.property
      have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
      have hfc_val : dyadicStripFourierCoeff (-k.val) =
          ((1 / Real.log 2 : ℝ) : ℂ) *
            (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val)) := by
        rw [hgz]; push_cast; field_simp
      have ht_pow : (t : ℂ) ^ (-dyadicMellinPole k.val) =
          Complex.exp (2 * Real.pi * Complex.I * ((-k.val : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
          ← Complex.ofReal_log ht.le]
        congr 1; dsimp [dyadicMellinPole, x]; push_cast; field_simp
      rw [hfc_val, ht_pow, Complex.ofReal_one]; ring
    have hosc_eq := (hneg_sum.congr_fun hterm_eq).tsum_eq
    rw [tsum_mul_left] at hosc_eq
    dsimp [dyadicOscillatorySum]
    linear_combination -hosc_eq
  set V : Set ℂ := {w : ℂ | 0 < w.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hV_pre : IsPreconnected V :=
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
  have hP_an : AnalyticOnNhd ℂ dyadicPeriodicCore V :=
    differentiableOn_dyadicPeriodicCore.analyticOnNhd hV_open
  have hR_an : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ c₀ + (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w) V :=
    ((differentiableOn_const c₀).add
      (differentiableOn_dyadicOscillatorySum.const_mul _)).analyticOnNhd hV_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      dyadicPeriodicCore w = c₀ + (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / (n + 1 : ℝ) : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto 1).comp h1
      · intro h
        have hre := congrArg Complex.re h
        simp only [seq, Complex.ofReal_re, Complex.one_re] at hre
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    exact hseq.frequently ((Eventually.of_forall fun n : ℕ ↦
      hreal_id (1 + 1 / (n + 1 : ℝ)) (by positivity)).frequently)
  have hV_eq : EqOn dyadicPeriodicCore
      (fun w : ℂ ↦ c₀ + (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w) V :=
    hP_an.eqOn_of_preconnected_of_frequently_eq hR_an hV_pre (by simp [V]) hfreq
  refine ⟨1 / 2, by norm_num, 12, by norm_num, fun w hw _ hw_le ↦ ?_⟩
  have hid := hV_eq hw
  dsimp at hid
  rw [dyadicPeriodicCore_def] at hid
  have hsub : dyadicHarmonicSum w -
      (1 / w + Complex.log w / (2 * Real.log 2) + c₀ +
        (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w) = -dyadicRemainderTail w := by
    linear_combination hid
  rw [hsub, norm_neg]
  exact norm_dyadicRemainderTail_le hw hw_le

/-- Weighted corollary for $2w\, H_2(w)$ on closed subsectors `|w.arg| ≤ θ₀ < π / 2`. -/
theorem flajolet_prodinger_two_mul_dyadicHarmonicSum {θ₀ : ℝ}
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃w : ℂ⦄,
      0 < w.re → |w.arg| ≤ θ₀ → ‖w‖ ≤ δ →
        ‖2 * w * dyadicHarmonicSum w -
          (2 + w * Complex.log w / Real.log 2 +
            (((Real.eulerMascheroniConstant - Real.log Real.pi) / Real.log 2 - 1 / 2 : ℝ) : ℂ) * w +
            (2 * w / Real.log 2) * dyadicOscillatorySum w)‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨δ, hδ, C, hC, hasymp⟩ :=
    flajolet_prodinger_dyadic_harmonic_asymptotic hθ₀_nonneg hθ₀_lt
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  refine ⟨δ, hδ, 2 * C, by positivity, fun w hw harg hw_le ↦ ?_⟩
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hfactor : 2 * w * dyadicHarmonicSum w -
      (2 + w * Complex.log w / Real.log 2 +
        (((Real.eulerMascheroniConstant - Real.log Real.pi) / Real.log 2 - 1 / 2 : ℝ) : ℂ) * w +
        (2 * w / Real.log 2) * dyadicOscillatorySum w) =
      (2 * w) * (dyadicHarmonicSum w -
        (1 / w + Complex.log w / (2 * Real.log 2) +
          ((Real.eulerMascheroniConstant - Real.log Real.pi) / (2 * Real.log 2) - 1 / 4 : ℝ) +
          (1 / Real.log 2 : ℝ) * dyadicOscillatorySum w)) := by
    push_cast; field_simp; ring
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hfactor, norm_mul, norm_mul, hnorm2]
  calc 2 * ‖w‖ * _
    _ ≤ 2 * ‖w‖ * (C * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hasymp hw harg hw_le) (by positivity)
    _ = 2 * C * ‖w‖ ^ 2 := by ring

end Combinatorics.Analytic
