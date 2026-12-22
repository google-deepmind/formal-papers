module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Exponent Necessity for $L^p \to L^q$ Fourier Boundedness

This module proves the necessity of the Hausdorff--Young exponent constraints $p \le 2$ and
$q = p'$ for $L^p \to L^q$ Fourier boundedness on Schwartz space over any nontrivial
finite-dimensional real inner product space $E$ under standard Lean axioms, using the complex
Schwartz Gaussians $\varphi_b(x) = e^{-b \|x\|^2}$ ($\mathrm{Re}(b) > 0$) from
`SchwartzMap.gaussian`.

## Main declarations

* `MeasureTheory.exponent_necessity_of_eLpNorm_fourier_le`: if $\|\mathcal{F}\varphi\|_{L^q(E)} \le
  C \|\varphi\|_{L^p(E)}$ for all $\varphi \in \mathcal{S}(E, \mathbb{C})$ with
  $1 \le p, q \le \infty$ on a nontrivial finite-dimensional real inner product space $E$, then
  $p \le 2$ and $q = p'$.
* `MeasureTheory.plancherel_schwartz_eLpNorm_two`: non-vacuity witness via Plancherel's theorem on
  Schwartz space at $p = q = 2$ with $C = 1$.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace MeasureTheory

private def gaussianLpConst (d : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else (Real.pi / r.toReal) ^ ((d : ℝ) / (2 * r.toReal))

private lemma gaussianLpConst_pos (d : ℕ) {r : ℝ≥0∞} (hr1 : 1 ≤ r) :
    0 < gaussianLpConst d r := by
  dsimp only [gaussianLpConst]
  split_ifs with htop
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos
      (div_pos Real.pi_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' htop)) _

private lemma integrable_rexp_neg_mul_sq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E ↦ Real.exp (-c * ‖x‖ ^ 2)) volume :=
  (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (c : ℂ))
    (by simpa using hc) 0 0).norm.congr (.of_forall fun x ↦ by simp [Complex.norm_exp, sq])

private lemma eLpNorm_cexp_neg_real_mul_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) {r : ℝ≥0∞} (hr1 : 1 ≤ r) :
    eLpNorm (fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) r volume =
      ENNReal.ofReal (gaussianLpConst (Module.finrank ℝ E) r *
        a ^ (-((Module.finrank ℝ E : ℝ) / 2) * (r.toReal)⁻¹)) := by
  by_cases htop : r = ⊤
  · subst htop
    rw [eLpNorm_exponent_top (Continuous.aestronglyMeasurable (by fun_prop))]
    dsimp only [eLpNormEssSup]
    simp only [gaussianLpConst, ↓reduceIte, ENNReal.toReal_top, inv_zero, mul_zero,
      Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le 1 (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← ofReal_norm, Complex.norm_exp]
      have hre : (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re ≤ 0 := by
        simp only [neg_mul, neg_re, ← ofReal_pow, ← ofReal_mul, ofReal_re]
        exact neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _))
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr hre)
    · rw [essSup_eq_sInf]
      refine le_sInf fun c hc ↦ ?_
      by_contra hlt; push Not at hlt
      have hc_top : c ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
      have hopen : IsOpen {x : E | c < ‖Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)‖ₑ} := by
        have heq : {x : E | c < ‖Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)‖ₑ} =
            {x : E | c.toReal < Real.exp (-a * ‖x‖ ^ 2)} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          rw [← ofReal_norm, Complex.norm_exp, ← ENNReal.ofReal_toReal hc_top,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          simp only [neg_mul, neg_re, ← ofReal_pow, ← ofReal_mul, ofReal_re]
        rw [heq]; exact isOpen_lt continuous_const (by fun_prop)
      have hmem0 : (0 : E) ∈ {x : E | c < ‖Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)‖ₑ} := by
        simpa using hlt
      exact (hopen.measure_pos volume ⟨0, hmem0⟩).ne' hc
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 htop
    have hcont : Continuous (fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) := by fun_prop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 htop hcont.aestronglyMeasurable]
    have h_enorm : ∀ x : E,
        ‖Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)‖ₑ ^ r.toReal =
          ENNReal.ofReal (Real.exp (-(r.toReal * a) * ‖x‖ ^ 2)) := by
      intro x
      simp only [← ofReal_norm, Complex.norm_exp, neg_mul, neg_re, ← ofReal_pow,
        ← ofReal_mul, ofReal_re]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    simp_rw [h_enorm]
    have hbase_pos : 0 < (Real.pi / (r.toReal * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
      Real.rpow_pos_of_pos (div_pos Real.pi_pos (mul_pos hr_pos ha)) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_rexp_neg_mul_sq_norm (mul_pos hr_pos ha))
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
      GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos hr_pos ha),
      ENNReal.ofReal_rpow_of_pos hbase_pos,
      ← Real.rpow_mul (div_pos Real.pi_pos (mul_pos hr_pos ha)).le]
    congr 1
    dsimp only [gaussianLpConst]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
      ← mul_assoc,
      Real.mul_rpow (mul_nonneg Real.pi_pos.le (inv_nonneg.mpr hr_pos.le))
        (inv_nonneg.mpr ha.le),
      ← Real.rpow_neg_one a, ← Real.rpow_mul ha.le]
    congr 2 <;> ring

private lemma conjExponent_of_inv_toReal_add_eq_one {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hsum : (p.toReal)⁻¹ + (q.toReal)⁻¹ = 1) :
    q = p.conjExponent := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [ENNReal.toReal_top, inv_zero, zero_add, inv_eq_one] at hsum
    have hq_top : q ≠ ⊤ := by intro h; subst h; simp at hsum
    rw [← ENNReal.ofReal_toReal hq_top, hsum, ENNReal.ofReal_one]
    exact ENNReal.HolderConjugate.top_one.conjExponent_eq.symm
  · by_cases hq_top : q = ⊤
    · subst hq_top
      simp only [ENNReal.toReal_top, inv_zero, add_zero, inv_eq_one] at hsum
      rw [← ENNReal.ofReal_toReal hp_top, hsum, ENNReal.ofReal_one]
      exact ENNReal.HolderConjugate.one_top.conjExponent_eq.symm
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
      refine (ENNReal.HolderConjugate.conjExponent_eq (h := ⟨?_⟩)).symm
      rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hq_top, inv_one,
        ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le), hsum,
        ENNReal.ofReal_one]

/-- Necessary condition on Lebesgue exponents for `L^p → L^q` boundedness of the Fourier
transform on Schwartz functions over a nontrivial finite-dimensional real inner product space
`E`: if `‖𝓕 φ‖_{L^q} ≤ C ‖φ‖_{L^p}` holds for all `φ : 𝓢(E, ℂ)` with `1 ≤ p, q ≤ ∞`, then
`p ≤ 2` and `q = p.conjExponent`. -/
theorem exponent_necessity_of_eLpNorm_fourier_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : 𝓢(E, ℂ), eLpNorm (𝓕 ⇑φ) q volume ≤ ENNReal.ofReal C * eLpNorm ⇑φ p volume) :
    p ≤ 2 ∧ q = p.conjExponent := by
  obtain ⟨C, hC0, hC⟩ := hbound
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let Kp := gaussianLpConst (Module.finrank ℝ E) p
  let Kq := gaussianLpConst (Module.finrank ℝ E) q
  have hKp : 0 < Kp := gaussianLpConst_pos (Module.finrank ℝ E) hp1
  have hKq : 0 < Kq := gaussianLpConst_pos (Module.finrank ℝ E) hq1
  let α : ℝ := (p.toReal)⁻¹
  let β : ℝ := (q.toReal)⁻¹
  have h_eval_b : ∀ (b : ℂ) (hb : 0 < b.re),
      (‖(Real.pi : ℂ) / b‖ ^ (d / 2) *
        (Kq * (Real.pi ^ 2 * ((1 : ℂ) / b).re) ^ (-(d / 2) * β))) ≤
        C * (Kp * b.re ^ (-(d / 2) * α)) := by
    intro b hb
    let φ : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
    have hb0 : b ≠ 0 := by intro h; rw [h, zero_re] at hb; exact lt_irrefl 0 hb
    have hzb0 : (Real.pi : ℂ) / b ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hb0
    have hre_inv : 0 < ((1 : ℂ) / b).re := by
      rw [one_div, inv_re]; exact div_pos hb (Complex.normSq_pos.mpr hb0)
    have hφ_norm : eLpNorm ⇑φ p volume = ENNReal.ofReal (Kp * b.re ^ (-(d / 2) * α)) := by
      have hcongr : ∀ᵐ x : E ∂volume,
          ‖φ x‖ = ‖Complex.exp (-(b.re : ℂ) * (‖x‖ : ℂ) ^ 2)‖ := by
        filter_upwards with x
        dsimp only [φ]
        rw [SchwartzMap.gaussian_apply hb, Complex.norm_exp, Complex.norm_exp]
        congr 1
        simp only [neg_mul, neg_re, ← ofReal_pow, mul_re, ofReal_re, ofReal_im]; ring
      rw [eLpNorm_congr_norm_ae φ.continuous.aestronglyMeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)) hcongr,
        eLpNorm_cexp_neg_real_mul_sq hb hp1]
    have hFφ_fn : ∀ ξ : E, (𝓕 ⇑φ) ξ =
        ((Real.pi : ℂ) / b) ^ (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) := by
      intro ξ
      dsimp only [φ]
      rw [SchwartzMap.coe_gaussian hb]
      exact fourier_gaussian_innerProductSpace hb ξ
    have hnorm_pref : ‖((Real.pi : ℂ) / b) ^ (Module.finrank ℝ E / 2 : ℂ)‖ =
        ‖(Real.pi : ℂ) / b‖ ^ (d / 2) := by
      rw [cpow_def_of_ne_zero hzb0, Complex.norm_exp, mul_re, Complex.log_re,
        div_ofNat_re, natCast_re, div_ofNat_im, natCast_im, zero_div, mul_zero, sub_zero,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hzb0)]
    have hFφ_norm : eLpNorm (𝓕 ⇑φ) q volume =
        ENNReal.ofReal (‖(Real.pi : ℂ) / b‖ ^ (d / 2) *
          (Kq * (Real.pi ^ 2 * ((1 : ℂ) / b).re) ^ (-(d / 2) * β))) := by
      have hcongr : ∀ᵐ ξ : E ∂volume,
          ‖(𝓕 ⇑φ) ξ‖ = ‖((‖(Real.pi : ℂ) / b‖ ^ (d / 2)) •
            fun y : E ↦ Complex.exp (-((Real.pi ^ 2 * ((1 : ℂ) / b).re : ℝ) : ℂ) *
              (‖y‖ : ℂ) ^ 2)) ξ‖ := by
        filter_upwards with ξ
        rw [hFφ_fn ξ, norm_mul, Pi.smul_apply, real_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          hnorm_pref, Complex.norm_exp, Complex.norm_exp]
        congr 2
        simp only [neg_mul, neg_re, ← ofReal_pow, mul_re, mul_im, ofReal_re, ofReal_im,
          div_eq_mul_inv, one_mul]
        ring
      rw [eLpNorm_congr_norm_ae (𝓕 φ).continuous.aestronglyMeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)) hcongr]
      change eLpNorm ((‖(Real.pi : ℂ) / b‖ ^ (d / 2)) •
        fun y : E ↦ Complex.exp (-((Real.pi ^ 2 * ((1 : ℂ) / b).re : ℝ) : ℂ) *
          (‖y‖ : ℂ) ^ 2)) q volume = _
      rw [eLpNorm_const_smul,
        eLpNorm_cexp_neg_real_mul_sq (mul_pos (sq_pos_of_pos Real.pi_pos) hre_inv) hq1,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    have hstep := hC φ
    rw [hFφ_norm, hφ_norm, ← ENNReal.ofReal_mul hC0] at hstep
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
  have hC_pos : 0 < C := by
    have h1 := h_eval_b (Real.pi : ℂ) (by simpa using Real.pi_pos)
    have hlhs_pos : 0 < ‖(Real.pi : ℂ) / (Real.pi : ℂ)‖ ^ (d / 2) *
        (Kq * (Real.pi ^ 2 * ((1 : ℂ) / (Real.pi : ℂ)).re) ^ (-(d / 2) * β)) := by
      have hre1 : ((1 : ℂ) / (Real.pi : ℂ)).re = Real.pi⁻¹ := by simp
      rw [div_self (ofReal_ne_zero.mpr Real.pi_ne_zero), norm_one, Real.one_rpow, one_mul, hre1]
      exact mul_pos hKq
        (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (inv_pos.mpr Real.pi_pos)) _)
    have hrhs_pos : 0 < Kp * ((Real.pi : ℂ).re) ^ (-(d / 2) * α) := by
      simp only [ofReal_re]; exact mul_pos hKp (Real.rpow_pos_of_pos Real.pi_pos _)
    by_contra hC_le; push Not at hC_le
    rw [le_antisymm hC_le hC0, zero_mul] at h1; linarith
  have hscale : ∀ lam : ℝ, 0 < lam → lam ^ ((d / 2) * (α + β - 1)) ≤
      (C * Kp * Real.pi ^ (-(d / 2) * α)) / (Kq * Real.pi ^ (-(d / 2) * β)) := by
    intro lam hlam
    have hb_re : 0 < ((Real.pi * lam : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos hlam
    have h1 := h_eval_b ((Real.pi * lam : ℝ) : ℂ) hb_re
    have hdiv_norm : ‖(Real.pi : ℂ) / ((Real.pi * lam : ℝ) : ℂ)‖ = lam⁻¹ := by
      have : (Real.pi : ℂ) / ((Real.pi * lam : ℝ) : ℂ) = ((lam⁻¹ : ℝ) : ℂ) := by
        push_cast; field_simp [Real.pi_ne_zero, hlam.ne']
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hre_inv : ((1 : ℂ) / ((Real.pi * lam : ℝ) : ℂ)).re = (Real.pi * lam)⁻¹ := by
      have : (1 : ℂ) / ((Real.pi * lam : ℝ) : ℂ) = (((Real.pi * lam)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [one_div]
      rw [this, ofReal_re]
    rw [hdiv_norm, hre_inv, ofReal_re,
      show Real.pi ^ 2 * (Real.pi * lam)⁻¹ = Real.pi * lam⁻¹ by field_simp [Real.pi_ne_zero],
      show (lam⁻¹) ^ (d / 2) = lam ^ (-(d / 2)) by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hlam.le, neg_one_mul],
      show (Real.pi * lam⁻¹) ^ (-(d / 2) * β) =
        Real.pi ^ (-(d / 2) * β) * lam ^ ((d / 2) * β) by
          rw [Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr hlam.le),
            ← Real.rpow_neg_one, ← Real.rpow_mul hlam.le, neg_one_mul, neg_mul, neg_neg],
      Real.mul_rpow Real.pi_pos.le hlam.le] at h1
    have hden_pos : 0 < Kq * Real.pi ^ (-(d / 2) * β) :=
      mul_pos hKq (Real.rpow_pos_of_pos Real.pi_pos _)
    have hcombine : lam ^ ((d / 2) * (α + β - 1)) * (Kq * Real.pi ^ (-(d / 2) * β)) =
        (lam ^ (-(d / 2)) * (Kq * (Real.pi ^ (-(d / 2) * β) * lam ^ ((d / 2) * β)))) *
          lam ^ ((d / 2) * α) := by
      have hexp : lam ^ ((d / 2) * (α + β - 1)) =
          lam ^ (-(d / 2)) * lam ^ ((d / 2) * β) * lam ^ ((d / 2) * α) := by
        rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
      rw [hexp]; ring
    rw [le_div_iff₀ hden_pos, hcombine]
    have h1' := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hlam ((d / 2) * α)).le
    refine h1'.trans_eq ?_
    calc (C * (Kp * (Real.pi ^ (-(d / 2) * α) * lam ^ (-(d / 2) * α)))) * lam ^ ((d / 2) * α)
        = C * Kp * Real.pi ^ (-(d / 2) * α) *
            (lam ^ (-(d / 2) * α) * lam ^ ((d / 2) * α)) := by ring
      _ = C * Kp * Real.pi ^ (-(d / 2) * α) := by
          rw [← Real.rpow_add hlam, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
  have h_unbdd : ∀ (g : ℝ → ℝ) (B : ℝ),
      Tendsto g atTop atTop → ∃ u : ℝ, 0 < u ∧ B + 1 ≤ g u := by
    intro g B hg
    obtain ⟨u, hu⟩ := eventually_atTop.mp ((tendsto_atTop.mp hg) (B + 1))
    exact ⟨max u 1, lt_of_lt_of_le zero_lt_one (le_max_right u 1), hu (max u 1) (le_max_left u 1)⟩
  let B₁ : ℝ := (C * Kp * Real.pi ^ (-(d / 2) * α)) / (Kq * Real.pi ^ (-(d / 2) * β))
  have hsum : α + β = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp_neg : (d / 2) * (α + β - 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have ht' : Tendsto (fun u : ℝ ↦ u⁻¹ ^ ((d / 2) * (α + β - 1))) atTop atTop := by
        convert tendsto_rpow_atTop (neg_pos.mpr hexp_neg) using 1
        ext u
        by_cases hu : 0 ≤ u
        · rw [← Real.rpow_neg_one, ← Real.rpow_mul hu, neg_one_mul]
        · push Not at hu
          simp [Real.rpow_def_of_neg hu, Real.rpow_def_of_neg (inv_lt_zero.mpr hu)]
      obtain ⟨u, hu_pos, hu⟩ := h_unbdd _ B₁ ht'
      linarith [hscale u⁻¹ (inv_pos.mpr hu_pos)]
    · have hexp_pos : 0 < (d / 2) * (α + β - 1) := mul_pos (by positivity) (by linarith)
      obtain ⟨u, hu_pos, hu⟩ := h_unbdd _ B₁ (tendsto_rpow_atTop hexp_pos)
      linarith [hscale u hu_pos]
  have hchirp : ∀ t : ℝ, (1 + t ^ 2) ^ ((d / 2) * (β - 1 / 2)) ≤ B₁ := by
    intro t
    let b : ℂ := (Real.pi : ℂ) * (1 + (t : ℂ) * Complex.I)
    have hb_re : b.re = Real.pi := by simp [b]
    have h1 := h_eval_b b (by rw [hb_re]; exact Real.pi_pos)
    have ht_pos : 0 < 1 + t ^ 2 := by positivity
    have hnorm_b : ‖b‖ = Real.pi * (1 + t ^ 2).sqrt := by
      dsimp only [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    have hdiv_norm : ‖(Real.pi : ℂ) / b‖ = ((1 + t ^ 2).sqrt)⁻¹ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hnorm_b,
        div_eq_mul_inv, mul_inv, mul_inv_cancel_left₀ Real.pi_ne_zero]
    have hre_inv : ((1 : ℂ) / b).re = (Real.pi * (1 + t ^ 2))⁻¹ := by
      rw [one_div, inv_re, hb_re, show Complex.normSq b = Real.pi ^ 2 * (1 + t ^ 2) by
        rw [Complex.normSq_eq_norm_sq, hnorm_b, mul_pow, Real.sq_sqrt ht_pos.le]]
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    rw [hdiv_norm, hre_inv, hb_re] at h1
    have hcancel_pi : Real.pi ^ 2 * (Real.pi * (1 + t ^ 2))⁻¹ = Real.pi * (1 + t ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero]
    have hpow_sqrt : (((1 + t ^ 2).sqrt)⁻¹) ^ (d / 2) = (1 + t ^ 2) ^ (-(d / 4)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    have hpow_inv : (Real.pi * (1 + t ^ 2)⁻¹) ^ (-(d / 2) * β) =
        Real.pi ^ (-(d / 2) * β) * (1 + t ^ 2) ^ ((d / 2) * β) := by
      rw [Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr ht_pos.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul ht_pos.le, neg_one_mul, neg_mul, neg_neg]
    rw [hcancel_pi, hpow_sqrt, hpow_inv] at h1
    dsimp only [B₁]
    rw [le_div_iff₀ (mul_pos hKq (Real.rpow_pos_of_pos Real.pi_pos _))]
    have hcombine : (1 + t ^ 2) ^ ((d / 2) * (β - 1 / 2)) * (Kq * Real.pi ^ (-(d / 2) * β)) =
        (1 + t ^ 2) ^ (-(d / 4)) *
          (Kq * (Real.pi ^ (-(d / 2) * β) * (1 + t ^ 2) ^ ((d / 2) * β))) := by
      rw [show (1 + t ^ 2) ^ ((d / 2) * (β - 1 / 2)) =
          (1 + t ^ 2) ^ (-(d / 4)) * (1 + t ^ 2) ^ ((d / 2) * β) by
        rw [← Real.rpow_add ht_pos]; congr 1; ring]; ring
    rw [hcombine]; simpa only [mul_assoc] using h1
  have hβ_le : β ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨t, _, ht⟩ := h_unbdd (fun u : ℝ ↦ (1 + u ^ 2) ^ ((d / 2) * (β - 1 / 2))) B₁
      ((tendsto_rpow_atTop (mul_pos (by positivity) (by linarith))).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
    linarith [hchirp t]
  have hα_ge : 1 / 2 ≤ α := by linarith
  have hp_ne_top : p ≠ ⊤ := by intro htop; subst htop; simp [α] at hα_ge; linarith
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_ne_top
  have hp_toReal_le : p.toReal ≤ 2 := by
    dsimp only [α] at hα_ge; rwa [one_div, inv_le_inv₀ (by norm_num) hp_pos] at hα_ge
  refine ⟨?_, conjExponent_of_inv_toReal_add_eq_one hp1 hq1 hsum⟩
  rw [← ENNReal.ofReal_toReal hp_ne_top]
  simpa using (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mpr hp_toReal_le

/-- Non-vacuity witness for `exponent_necessity_of_eLpNorm_fourier_le`: by Plancherel's theorem on
Schwartz space, the `L^2 → L^2` Fourier transform bound holds with constant `C = 1` on every
finite-dimensional real inner product space `E`, where `2 ≤ 2` and `2 = (2 : ℝ≥0∞).conjExponent`. -/
theorem plancherel_schwartz_eLpNorm_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (∀ φ : 𝓢(E, ℂ), eLpNorm (𝓕 ⇑φ) 2 volume ≤ ENNReal.ofReal 1 * eLpNorm ⇑φ 2 volume) ∧
      (2 : ℝ≥0∞) ≤ 2 ∧ (2 : ℝ≥0∞) = (2 : ℝ≥0∞).conjExponent := by
  refine ⟨fun φ ↦ ?_, le_rfl, (ENNReal.HolderConjugate.conjExponent_eq
    (h := ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩)).symm⟩
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hint_sq : ∀ ψ : 𝓢(E, ℂ), Integrable (fun x : E ↦ ‖ψ x‖ ^ 2) volume := fun ψ ↦ by
    simpa [ENNReal.toReal_ofNat] using (ψ.memLp 2 h20 volume).integrable_norm_rpow h20 h2t
  rw [ENNReal.ofReal_one, one_mul,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t (𝓕 φ).continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t φ.continuous.aestronglyMeasurable]
  simp_rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  change (∫⁻ x : E, ENNReal.ofReal (‖(𝓕 φ) x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
    (∫⁻ x : E, ENNReal.ofReal (‖φ x‖ ^ 2)) ^ (1 / 2 : ℝ)
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq (𝓕 φ)) (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hint_sq φ) (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (SchwartzMap.integral_norm_sq_fourier φ).le

end MeasureTheory
