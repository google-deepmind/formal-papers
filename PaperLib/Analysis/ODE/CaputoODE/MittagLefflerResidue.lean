module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import Mathlib.Analysis.Complex.Arg

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import TauCeti.Analysis.Complex.Sector.Bounds

/-!
# Hankel Contour Residue Asymptotics for Unstable-Sector Mittag-Leffler Kernels

Deforms the Hankel log-polar contour representation of $E_{m, \beta}(\xi)$ past the simple
pole at $w_0 = m^{-1} \log \xi$ in the sector $|\arg(\xi)| \le m \pi / 2$ ($m \in (0, 1]$),
yielding uniform residue remainder bounds, exponential lower bounds on the open unstable
sector $|\arg(\mu)| < m \pi / 2$, and sector-wide exponential upper bounds controlled by
`ODE.modePoleRe`.

## Main declarations

* `PaperLib.ODE.modePoleRe`, `PaperLib.ODE.modePoleRe_def`, `PaperLib.ODE.modePoleRe_pos_iff`
* `PaperLib.ODE.exists_ml_residue_error_bounds`
* `PaperLib.ODE.exists_unstable_ml_bounds`
* `PaperLib.ODE.exists_ml_upper_bounds_of_poleRe_le`

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace PaperLib.ODE

public section

private lemma integrableOn_hankelNum_ray {φ : ℝ} (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi)
    (a : ℝ) (c : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * Complex.I) +
        c * ((u : ℂ) + (σ : ℂ) * Complex.I))) (Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hdom : ∀ᶠ u : ℝ in atTop,
      Real.exp (Real.cos φ * Real.exp u + c.re * u) ≤ Real.exp (-u) := by
    have hzero : Tendsto (fun u : ℝ ↦ (c.re + 1) * (u / Real.exp u)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c.re + 1)).mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by
          simp [Real.exp_neg, div_eq_mul_inv])
    have hbot : Tendsto (fun u : ℝ ↦ Real.cos φ * Real.exp u + (c.re + 1) * u) atTop atBot :=
      (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop
        (by simpa using tendsto_const_nhds.add hzero)).congr fun u ↦ by
          have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'; field_simp [hexp]
    filter_upwards [hbot.eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a R
  let f_re : ℝ → ℝ := fun u ↦ Real.exp (Real.cos φ * Real.exp u + c.re * u)
  have hf_cont : Continuous f_re := by dsimp [f_re]; fun_prop
  have hreal : IntegrableOn f_re (Ioi a) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a R)]
    refine (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [f_re, neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
  refine (hreal.const_mul (Real.exp (-c.im * σ))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Complex.norm_exp, Complex.add_re, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [hcos, ← Real.exp_add]; exact le_of_eq (congrArg Real.exp (by ring))

private lemma ml_series_eq_hankel_of_re_ge {m a : ℝ} (hm0 : 0 < m) (ha0 : 0 ≤ a)
    {φ : ℝ} (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi) (β ξ : ℂ)
    (ha : ‖ξ‖ * Real.exp (-m * a) < 1) :
    Complex.mittagLeffler (m : ℂ) β ξ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (m : ℂ) - β) * w) /
          (Complex.exp ((m : ℂ) * w) - ξ)) := by
  let q₀ : ℝ := ‖ξ‖ * Real.exp (-m * a)
  have hpiece : ∀ {s : Set ℝ} (hs : MeasurableSet s) {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hγ_re : ∀ t ∈ s, a ≤ (γ t).re)
      (hbase : IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s),
      (Summable fun k : ℕ ↦ ξ ^ k * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)) ∧
      (∑' k : ℕ, ξ ^ k * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)) =
        ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (m : ℂ) - β) * γ t) /
          (Complex.exp ((m : ℂ) * γ t) - ξ) := by
    intro s hs γ _ hγ_re hbase
    let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)
    let g : ℕ → ℝ → ℂ := fun k t ↦ ξ ^ k *
      Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)
    have hshift : ∀ k : ℕ, ∀ t ∈ s,
        ‖Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)‖ ≤
          Real.exp (-m * a) ^ k * ‖base t‖ := fun k t ht ↦ by
      have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t) =
          base t * Complex.exp (-((m : ℂ) * (k : ℂ) * γ t)) := by
        dsimp [base]; rw [← Complex.exp_add]; congr 1; ring
      have hre : (-((m : ℂ) * (k : ℂ) * γ t)).re = (k : ℝ) * (-m * (γ t).re) := by
        simp [Complex.mul_re]; ring
      rw [hfac, norm_mul, Complex.norm_exp (-((m : ℂ) * (k : ℂ) * γ t)), hre, Real.exp_natCast_mul,
        mul_comm ‖base t‖]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by nlinarith [hγ_re t ht])) k) (norm_nonneg _)
    have hpiece_int : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦
        Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)) s := fun k ↦
      hbase.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.eventually_of_mem (ae_restrict_mem hs) fun t ht ↦
          (hshift k t ht).trans (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)))))
    have hsum_nn : Summable fun k : ℕ ↦ q₀ ^ k := summable_geometric_of_lt_one (by positivity) ha
    have hsum : Summable fun k : ℕ ↦ ξ ^ k * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ q₀ ^ k * ∫ t in s, ‖base t‖)
        (hsum_nn.mul_right _) fun k ↦ ?_
      rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hpiece_int k).norm (hbase.norm.const_mul _) hs
          fun t ht ↦ hshift k t ht)) (by positivity)).trans_eq ?_
      rw [integral_const_mul]; dsimp [q₀]; rw [mul_pow]; ring
    refine ⟨hsum, ?_⟩
    have hlint : (∑' k : ℕ, ∫⁻ t in s, ‖g k t‖ₑ) ≠ ⊤ := by
      have hle : (∑' k : ℕ, ∫⁻ t in s, ‖g k t‖ₑ) ≤
          ENNReal.ofReal (∑' k : ℕ, q₀ ^ k) * ∫⁻ t in s, ‖base t‖ₑ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn, ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun k ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (Filter.eventually_of_mem (ae_restrict_mem hs) fun t ht ↦ ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [g, q₀]; rw [norm_mul, norm_pow, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hshift k t ht) (by positivity)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
    have htsum := MeasureTheory.integral_tsum (μ := volume.restrict s) (f := g)
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) hlint
    have hlhs : (∑' k : ℕ, ξ ^ k * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)) =
        ∑' k : ℕ, ∫ t in s, g k t := by congr 1; ext k; rw [← integral_const_mul]
    rw [hlhs, ← htsum]; refine setIntegral_congr_fun hs fun t ht ↦ ?_
    let q : ℂ := ξ * Complex.exp (-((m : ℂ) * γ t))
    have hq : ‖q‖ < 1 := by
      have hre : (-((m : ℂ) * γ t)).re = -(m * (γ t).re) := by simp [Complex.mul_re]
      rw [show ‖q‖ = ‖ξ‖ * Real.exp (-(m * (γ t).re)) by
        dsimp [q]; rw [norm_mul, Complex.norm_exp, hre]]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hγ_re t ht]))
        (norm_nonneg _)).trans_lt ha
    have hterm : ∀ k : ℕ, g k t = base t * q ^ k := fun k ↦ by
      dsimp [g, base, q]; rw [mul_pow, ← Complex.exp_natCast_mul]
      calc ξ ^ k * Complex.exp (Complex.exp (γ t) + (1 - ((m : ℂ) * k + β)) * γ t)
          = ξ ^ k * (base t * Complex.exp (k * -((m : ℂ) * γ t))) := by
              dsimp [base]; rw [← Complex.exp_add]; congr 2; ring
        _ = _ := by ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
    have h1q : 1 - q = (Complex.exp ((m : ℂ) * γ t) - ξ) * Complex.exp (-((m : ℂ) * γ t)) := by
      dsimp [q]; rw [sub_mul, ← Complex.exp_add]; simp
    have hnum : Complex.exp (Complex.exp (γ t) + (1 + (m : ℂ) - β) * γ t) =
        base t * Complex.exp ((m : ℂ) * γ t) := by
      dsimp [base]; rw [← Complex.exp_add]; congr 1; ring
    rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]; ring
  have hml : Complex.mittagLeffler (m : ℂ) β ξ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑' k : ℕ, ξ ^ k * Complex.hankelLogPolarIntegral a φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((m : ℂ) * k + β)) * w)) := by
    rw [Complex.mittagLeffler_def, ← tsum_mul_left]; congr 1; ext k
    rw [div_eq_mul_inv, Complex.inv_Gamma_eq_hankelLogPolarIntegral a hφ₁ hφ₂ ((m : ℂ) * k + β)]
    ring
  rw [hml]; congr 1
  have hpos := hpiece measurableSet_Ioi (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * Complex.I)
    (by fun_prop) (fun u hu ↦ by simpa using hu.le)
    (integrableOn_hankelNum_ray hφ₁ hφ₂ a (1 - β) φ (Or.inl rfl))
  have hneg := hpiece measurableSet_Ioi (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * Complex.I)
    (by fun_prop) (fun u hu ↦ by simpa using hu.le)
    ((integrableOn_hankelNum_ray hφ₁ hφ₂ a (1 - β) (-φ) (Or.inr rfl)).congr_fun
      (fun u _ ↦ by simp [sub_eq_add_neg]) measurableSet_Ioi)
  have harc := hpiece (s := Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (a : ℂ) + (θ : ℂ) * Complex.I) (by fun_prop) (fun _ _ ↦ by simp)
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hsplit : ∀ k : ℕ, ξ ^ k * Complex.hankelLogPolarIntegral a φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((m : ℂ) * k + β)) * w)) =
      (ξ ^ k * ∫ u in Ioi a, Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
        (1 - ((m : ℂ) * k + β)) * ((u : ℂ) + (φ : ℂ) * Complex.I))) -
      (ξ ^ k * ∫ u in Ioi a, Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
        (1 - ((m : ℂ) * k + β)) * ((u : ℂ) - (φ : ℂ) * Complex.I))) +
      Complex.I * (ξ ^ k * ∫ θ in Ioc (-φ) φ,
        Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) +
          (1 - ((m : ℂ) * k + β)) * ((a : ℂ) + (θ : ℂ) * Complex.I))) := fun k ↦ by
    rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]; ring
  simp_rw [hsplit]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left Complex.I), hpos.1.tsum_sub hneg.1,
    tsum_mul_left, hpos.2, hneg.2, harc.2, Complex.hankelLogPolarIntegral_def,
    intervalIntegral.integral_of_le hle]

private lemma ray_denom_lower_bound {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ξ : ℂ} (hξ_pos : 0 < ‖ξ‖) (hξ_arg : |ξ.arg| ≤ m * Real.pi / 2)
    {σ : ℝ} (hσ : σ = 3 * Real.pi / 4 ∨ σ = -(3 * Real.pi / 4)) (u : ℝ) :
    ((1 - Real.cos (m * Real.pi / 4)) / 2) * ‖ξ‖ ≤
      ‖Complex.exp ((m : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) - ξ‖ := by
  let rot : ℂ := Complex.exp (((-(m * σ) : ℝ) : ℂ) * Complex.I)
  have hrot_norm : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hexp_split : Complex.exp ((m : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) =
      ((Real.exp (m * u) : ℝ) : ℂ) * Complex.exp (((m * σ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let s : ℂ := -(ξ * rot)
  have hnorm_eq : ‖Complex.exp ((m : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) - ξ‖ =
      ‖s + ((Real.exp (m * u) : ℝ) : ℂ)‖ := by
    have hfac : (Complex.exp ((m : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) - ξ) * rot =
        s + ((Real.exp (m * u) : ℝ) : ℂ) := by
      rw [hexp_split, sub_mul, mul_assoc, ← Complex.exp_add]
      dsimp [s, rot]; push_cast; simp; ring
    rw [← hfac, norm_mul, hrot_norm, mul_one]
  have hs_norm : ‖s‖ = ‖ξ‖ := by simp [s, hrot_norm]
  have hs_re : s.re = -‖ξ‖ * Real.cos (ξ.arg - m * σ) := by
    simp only [s, rot, Complex.neg_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    rw [← Complex.norm_mul_cos_arg ξ, ← Complex.norm_mul_sin_arg ξ, Real.cos_sub]; ring
  have hσ_abs : |m * σ| = 3 * m * Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hm0]
    rcases hσ with rfl | rfl <;>
      simp [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] <;> ring
  have hψ_lo : m * Real.pi / 4 ≤ |ξ.arg - m * σ| := by
    have := abs_sub_abs_le_abs_sub (m * σ) ξ.arg; rw [abs_sub_comm] at this
    linarith [hξ_arg, hσ_abs]
  have hψ_hi : |ξ.arg - m * σ| ≤ 5 * Real.pi / 4 := by
    have := abs_sub ξ.arg (m * σ); nlinarith [Real.pi_pos, hξ_arg, hσ_abs]
  have hcos_le : Real.cos (ξ.arg - m * σ) ≤ Real.cos (m * Real.pi / 4) := by
    rw [← Real.cos_abs]; rcases le_or_gt |ξ.arg - m * σ| Real.pi with hq | hq
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hq hψ_lo
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
        (by nlinarith [Real.pi_pos])
  let c : ℝ := (1 - Real.cos (m * Real.pi / 4)) / 2
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [Real.cos_le_one (m * Real.pi / 4)]
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [Real.neg_one_le_cos (m * Real.pi / 4)]
  have hre_cond : (2 * c - 1) * ‖s‖ ≤ s.re := by
    rw [hs_norm, hs_re, show 2 * c - 1 = -Real.cos (m * Real.pi / 4) by dsimp [c]; ring]
    nlinarith [hξ_pos]
  rw [hnorm_eq]
  exact (mul_le_mul_of_nonneg_left (by linarith [hs_norm, Real.exp_pos (m * u)]) hc0).trans
    (Complex.mul_norm_add_le_norm_add_ofReal hc0 hc1 hre_cond)

private lemma mittagLeffler_eq_residue_add_hankel {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (β ξ : ℂ) (hξ_norm : 2 ≤ ‖ξ‖) (hξ_arg : |ξ.arg| ≤ m * Real.pi / 2) :
    let w₀ : ℂ := ((Real.log ‖ξ‖ / m : ℝ) : ℂ) + ((ξ.arg / m : ℝ) : ℂ) * Complex.I
    Complex.mittagLeffler (m : ℂ) β ξ =
      Complex.exp (Complex.exp w₀ + (1 + (m : ℂ) - β) * w₀) / ((m : ℂ) * ξ) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.hankelLogPolarIntegral 0 (3 * Real.pi / 4) (fun w ↦
            Complex.exp (Complex.exp w + (1 + (m : ℂ) - β) * w) /
              (Complex.exp ((m : ℂ) * w) - ξ)) := by
  intro w₀; let φ : ℝ := 3 * Real.pi / 4
  have hφ₁ : Real.pi / 2 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < Real.pi := by dsimp [φ]; linarith [Real.pi_pos]
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  let a : ℝ := Real.log ‖ξ‖ / m + 1
  have ha_pos : 0 < a := by dsimp [a]; have := Real.log_pos (by linarith : 1 < ‖ξ‖); positivity
  have hw₀_re : w₀.re = Real.log ‖ξ‖ / m := by simp [w₀]
  have hw₀_im : w₀.im = ξ.arg / m := by simp [w₀]
  have ha_lo : 0 < w₀.re := by rw [hw₀_re]; have := Real.log_pos (by linarith : 1 < ‖ξ‖); positivity
  have ha_hi : w₀.re < a := by rw [hw₀_re]; dsimp [a]; linarith
  have hc_lo : -φ < w₀.im := by
    rw [hw₀_im]; dsimp [φ]; rw [abs_le] at hξ_arg
    have : -(Real.pi / 2) ≤ ξ.arg / m := by rw [le_div_iff₀ hm0]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hc_hi : w₀.im < φ := by
    rw [hw₀_im]; dsimp [φ]; rw [abs_le] at hξ_arg
    have : ξ.arg / m ≤ Real.pi / 2 := by rw [div_le_iff₀ hm0]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hexp_w₀ : Complex.exp ((m : ℂ) * w₀) = ξ := by
    have hlog_eq : (m : ℂ) * w₀ = Complex.log ξ := by
      apply Complex.ext <;> simp [w₀, Complex.mul_re, Complex.mul_im, Complex.log_re,
        Complex.log_im, mul_div_cancel₀ _ hm0.ne']
    rw [hlog_eq, Complex.exp_log hξ_ne]
  have hunique : ∀ w : ℂ, |w.im| ≤ φ → Complex.exp ((m : ℂ) * w) = ξ → w = w₀ :=
      fun w hw_im hw_eq ↦ by
    have hre_eq : w.re = w₀.re := by
      have hn : ‖Complex.exp ((m : ℂ) * w)‖ = ‖Complex.exp ((m : ℂ) * w₀)‖ := by rw [hw_eq, hexp_w₀]
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hn
      exact mul_left_cancel₀ hm0.ne' (Real.exp_injective hn)
    have him_eq : w.im = w₀.im := by
      have h1 : Complex.exp ((m : ℂ) * (w - w₀)) = 1 := by
        rw [mul_sub, Complex.exp_sub, hw_eq, hexp_w₀, div_self hξ_ne]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hk_im := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.sub_im, Complex.intCast_re, Complex.intCast_im, Complex.I_im, mul_one,
        Complex.I_re, mul_zero] at hk_im
      have hbound : |m * (w.im - w₀.im)| < 2 * Real.pi := by
        rw [abs_mul, abs_of_pos hm0]
        have hw₀_abs : |w₀.im| ≤ Real.pi / 2 := by
          rw [hw₀_im, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]; linarith
        have hdiff : |w.im - w₀.im| ≤ 5 * Real.pi / 4 := by
          have := abs_sub w.im w₀.im; dsimp [φ] at hw_im; linarith
        nlinarith [Real.pi_pos]
      have h2pi_re : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
      rw [hk_im, h2pi_re, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
        abs_of_pos Real.pi_pos] at hbound
      have hk_int : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
      have hk0 : k = 0 := by
        have h1 := (abs_lt.mp hk_int).1; have h2 := (abs_lt.mp hk_int).2; omega
      rw [hk0] at hk_im; simp at hk_im; exact sub_eq_zero.mp (hk_im.resolve_left hm0.ne')
    exact Complex.ext hre_eq him_eq
  let N : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (m : ℂ) - β) * w)
  let D : ℂ → ℂ := fun w ↦ Complex.exp ((m : ℂ) * w) - ξ
  let F : ℂ → ℂ := fun w ↦ N w * (dslope D w₀ w)⁻¹
  have hD_deriv : HasDerivAt D ((m : ℂ) * ξ) w₀ :=
    (((Complex.hasDerivAt_exp ((m : ℂ) * w₀)).scomp w₀
      ((hasDerivAt_id w₀).const_mul (m : ℂ))).sub_const ξ).congr_deriv
      (by rw [hexp_w₀, smul_eq_mul, mul_one, mul_comm])
  have hmξ_ne : (m : ℂ) * ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm0.ne') hξ_ne
  have hDw₀ : D w₀ = 0 := by dsimp [D]; rw [hexp_w₀, sub_self]
  have hF_diff : ∀ z ∈ (Icc 0 a) ×ℂ (Icc (-φ) φ), DifferentiableAt ℂ F z := fun z hz ↦ by
    have hdslope_diff : DifferentiableAt ℂ (dslope D w₀) z :=
      ((by dsimp [D]; fun_prop : AnalyticAt ℂ D z).dslope w₀).differentiableAt
    have hdslope_ne : dslope D w₀ z ≠ 0 := by
      by_cases hzw : z = w₀
      · subst hzw; rw [dslope_same, hD_deriv.deriv]; exact hmξ_ne
      · rw [dslope_of_ne _ hzw, slope_def_field, hDw₀, sub_zero]
        exact div_ne_zero (fun hDz ↦ hzw (hunique z (abs_le.mpr hz.2) (sub_eq_zero.mp hDz)))
          (sub_ne_zero.mpr hzw)
    exact (by dsimp [N]; fun_prop : DifferentiableAt ℂ N z).mul (hdslope_diff.inv hdslope_ne)
  have hcauchy := Complex.integral_boundary_rect_sub_inv_smul ha_lo ha_hi hc_lo hc_hi hF_diff
  have hcongr : ∀ z : ℂ, z ≠ w₀ → (z - w₀)⁻¹ • F z = N z / D z := fun z hne ↦ by
    change (z - w₀)⁻¹ * F z = N z / D z
    dsimp [F]; rw [dslope_of_ne _ hne, slope_def_field, hDw₀, sub_zero, inv_div]
    field_simp [sub_ne_zero.mpr hne]
  have hh : ∀ y₀ : ℝ, y₀ ≠ w₀.im →
      (∫ x : ℝ in 0..a, (↑x + ↑y₀ * Complex.I - w₀)⁻¹ • F (↑x + ↑y₀ * Complex.I)) =
        ∫ x : ℝ in 0..a, N (↑x + ↑y₀ * Complex.I) / D (↑x + ↑y₀ * Complex.I) := fun y₀ hy₀ ↦
    intervalIntegral.integral_congr fun _ _ ↦
      hcongr _ (fun h ↦ hy₀ (by simpa using congrArg Complex.im h))
  have hv : ∀ x₀ : ℝ, x₀ ≠ w₀.re →
      (∫ y : ℝ in (-φ)..φ, (↑x₀ + ↑y * Complex.I - w₀)⁻¹ • F (↑x₀ + ↑y * Complex.I)) =
        ∫ y : ℝ in (-φ)..φ, N (↑x₀ + ↑y * Complex.I) / D (↑x₀ + ↑y * Complex.I) := fun x₀ hx₀ ↦
    intervalIntegral.integral_congr fun _ _ ↦
      hcongr _ (fun h ↦ hx₀ (by simpa using congrArg Complex.re h))
  rw [hh (-φ) hc_lo.ne, hh φ hc_hi.ne', hv a ha_hi.ne', hv 0 ha_lo.ne,
    show F w₀ = N w₀ / ((m : ℂ) * ξ) by dsimp [F]; rw [dslope_same, hD_deriv.deriv, div_eq_mul_inv],
    smul_eq_mul] at hcauchy
  have ha_cond : ‖ξ‖ * Real.exp (-m * a) < 1 := by
    have hexp_a : Real.exp (-m * a) = ‖ξ‖⁻¹ * Real.exp (-m) := by
      rw [show -m * a = -Real.log ‖ξ‖ + -m by dsimp [a]; field_simp [hm0.ne']; ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hξ_pos]
    rw [hexp_a, ← mul_assoc, mul_inv_cancel₀ hξ_pos.ne', one_mul]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  rw [ml_series_eq_hankel_of_re_ge hm0 ha_pos.le hφ₁ hφ₂ β ξ ha_cond]
  have h_int_ray : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
      IntegrableOn (fun u : ℝ ↦ N ((u : ℂ) + (σ : ℂ) * Complex.I) /
        D ((u : ℂ) + (σ : ℂ) * Complex.I)) (Ioi 0) := fun σ hσ ↦ by
    let c_ray : ℝ := (1 - Real.cos (m * Real.pi / 4)) / 2
    have hc_ray : 0 < c_ray := by
      have h1 : Real.cos (m * Real.pi / 4) < 1 :=
        (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          (by positivity)).trans_eq Real.cos_zero
      dsimp [c_ray]; linarith
    refine ((integrableOn_hankelNum_ray hφ₁ hφ₂ 0 (1 + (m : ℂ) - β) σ hσ).norm.div_const
      (c_ray * ‖ξ‖)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u _ ↦ ?_) measurableSet_Ioi
      have hD_ne : ∀ x : ℝ, D ((x : ℂ) + (σ : ℂ) * Complex.I) ≠ 0 := fun x h0 ↦ by
        have him : |((x : ℂ) + (σ : ℂ) * Complex.I).im| ≤ φ := by
          rcases hσ with rfl | rfl <;> simp [abs_of_pos (by linarith : 0 < φ)]
        have him0 := congrArg Complex.im (hunique _ him (sub_eq_zero.mp h0))
        simp at him0; rcases hσ with rfl | rfl <;> linarith
      exact ((by dsimp [N]; fun_prop : Continuous fun x : ℝ ↦ N (↑x + ↑σ * Complex.I)).div
        (by dsimp [D]; fun_prop : Continuous fun x : ℝ ↦ D (↑x + ↑σ * Complex.I))
        hD_ne).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (ray_denom_lower_bound hm0 hm1 hξ_pos hξ_arg hσ u)
  have hsplit_ray : ∀ (g : ℝ → ℂ), IntegrableOn g (Ioi 0) →
      (∫ u in Ioi a, g u) - (∫ u in Ioi 0, g u) = -(∫ u in 0..a, g u) := fun g hg ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi ha_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self)
        (hg.mono_set (Ioi_subset_Ioi ha_pos.le)), intervalIntegral.integral_of_le ha_pos.le]
    ring
  have hpos_eq := hsplit_ray _ (h_int_ray φ (Or.inl rfl))
  have hneg_eq := hsplit_ray (fun u : ℝ ↦ N ((u : ℂ) - (φ : ℂ) * Complex.I) /
      D ((u : ℂ) - (φ : ℂ) * Complex.I))
    (by simpa [sub_eq_add_neg] using h_int_ray (-φ) (Or.inr rfl))
  have hneg_horiz : (∫ x : ℝ in 0..a, N (↑x + ↑(-φ) * Complex.I) / D (↑x + ↑(-φ) * Complex.I)) =
      ∫ x : ℝ in 0..a, N (↑x - ↑φ * Complex.I) / D (↑x - ↑φ * Complex.I) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [sub_eq_add_neg]
  have hcomb : Complex.hankelLogPolarIntegral a φ (fun w ↦ N w / D w) =
      2 * (Real.pi : ℂ) * Complex.I * (N w₀ / ((m : ℂ) * ξ)) +
        Complex.hankelLogPolarIntegral 0 φ (fun w ↦ N w / D w) := by
    rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def]
    rw [hneg_horiz] at hcauchy; linear_combination hcauchy + hpos_eq - hneg_eq
  rw [hcomb, mul_add, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
    one_mul]

private lemma exists_norm_hankel_remainder_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (β : ℂ) :
    ∃ C_rem > 0, ∀ ξ : ℂ, 2 ≤ ‖ξ‖ → |ξ.arg| ≤ m * Real.pi / 2 →
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.hankelLogPolarIntegral 0 (3 * Real.pi / 4) (fun w ↦
          Complex.exp (Complex.exp w + (1 + (m : ℂ) - β) * w) /
            (Complex.exp ((m : ℂ) * w) - ξ))‖ ≤ C_rem / ‖ξ‖ := by
  let φ : ℝ := 3 * Real.pi / 4
  have hφ₁ : Real.pi / 2 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < Real.pi := by dsimp [φ]; linarith [Real.pi_pos]
  let c_ray : ℝ := (1 - Real.cos (m * Real.pi / 4)) / 2
  have hc_ray : 0 < c_ray := by
    have h1 : Real.cos (m * Real.pi / 4) < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        (by positivity)).trans_eq Real.cos_zero
    dsimp [c_ray]; linarith
  let c_low : ℝ := min c_ray (1 / 2)
  have hc_low : 0 < c_low := by positivity
  let H : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (m : ℂ) - β) * w)
  let I_pos : ℝ := ∫ u in Ioi (0 : ℝ), ‖H ((u : ℂ) + (φ : ℂ) * Complex.I)‖
  let I_neg : ℝ := ∫ u in Ioi (0 : ℝ), ‖H ((u : ℂ) - (φ : ℂ) * Complex.I)‖
  let I_arc : ℝ := ∫ θ in (-φ)..φ, ‖H ((0 : ℂ) + (θ : ℂ) * Complex.I)‖
  have hI_pos_nn : 0 ≤ I_pos := integral_nonneg fun _ ↦ norm_nonneg _
  have hI_neg_nn : 0 ≤ I_neg := integral_nonneg fun _ ↦ norm_nonneg _
  have hI_arc_nn : 0 ≤ I_arc :=
    intervalIntegral.integral_nonneg (by dsimp [φ]; linarith [Real.pi_pos]) fun _ _ ↦ norm_nonneg _
  let C_rem : ℝ := ((I_pos + I_neg + I_arc) / c_low + 1) / (2 * Real.pi)
  refine ⟨C_rem, by positivity, fun ξ hξ_norm hξ_arg ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  have hray_bd : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
      ‖∫ u in Ioi (0 : ℝ), H ((u : ℂ) + (σ : ℂ) * Complex.I) /
          (Complex.exp ((m : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) - ξ)‖ ≤
        (∫ u in Ioi (0 : ℝ), ‖H ((u : ℂ) + (σ : ℂ) * Complex.I)‖) / (c_low * ‖ξ‖) := fun σ hσ ↦ by
    refine (norm_integral_le_of_norm_le ((integrableOn_hankelNum_ray hφ₁ hφ₂ 0 (1 + (m : ℂ) - β)
      σ hσ).norm.div_const (c_low * ‖ξ‖)) ?_).trans_eq (integral_div _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hξ_pos.le).trans
        (ray_denom_lower_bound hm0 hm1 hξ_pos hξ_arg hσ u))
  have harc_bd : ‖Complex.I * ∫ θ in (-φ)..φ, H ((0 : ℂ) + (θ : ℂ) * Complex.I) /
      (Complex.exp ((m : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I)) - ξ)‖ ≤
      I_arc / (c_low * ‖ξ‖) := by
    have hle : -φ ≤ φ := by dsimp [φ]; linarith [Real.pi_pos]
    rw [norm_mul, Complex.norm_I, one_mul]
    dsimp [I_arc]; rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    have hint_arc : IntegrableOn (fun θ : ℝ ↦ ‖H ((0 : ℂ) + (θ : ℂ) * Complex.I)‖) (Ioc (-φ) φ) :=
      (Continuous.continuousOn (by dsimp [H]; fun_prop)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine (norm_integral_le_of_norm_le (hint_arc.div_const (c_low * ‖ξ‖)) ?_).trans_eq
      (integral_div _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
    rw [norm_div]; refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    have hexp_1 : ‖Complex.exp ((m : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hrev := norm_sub_norm_le ξ (Complex.exp ((m : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I)))
    rw [norm_sub_rev, hexp_1] at hrev
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hξ_pos.le).trans (by linarith)
  have h1 := hray_bd φ (Or.inl rfl)
  have h2 : ‖∫ u in Ioi (0 : ℝ), H ((u : ℂ) - (φ : ℂ) * Complex.I) /
        (Complex.exp ((m : ℂ) * ((u : ℂ) - (φ : ℂ) * Complex.I)) - ξ)‖ ≤
      I_neg / (c_low * ‖ξ‖) := by simpa [sub_eq_add_neg, I_neg] using hray_bd (-φ) (Or.inr rfl)
  rw [norm_mul, norm_inv, Complex.hankelLogPolarIntegral_def]
  have h2pi_norm : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [h2pi_norm]
  calc (2 * Real.pi)⁻¹ *
      ‖(∫ u in Ioi (0 : ℝ), H ((u : ℂ) + (φ : ℂ) * Complex.I) /
          (Complex.exp ((m : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)) - ξ)) -
        (∫ u in Ioi (0 : ℝ), H ((u : ℂ) - (φ : ℂ) * Complex.I) /
          (Complex.exp ((m : ℂ) * ((u : ℂ) - (φ : ℂ) * Complex.I)) - ξ)) +
        Complex.I * ∫ θ in (-φ)..φ, H ((0 : ℂ) + (θ : ℂ) * Complex.I) /
          (Complex.exp ((m : ℂ) * ((0 : ℂ) + (θ : ℂ) * Complex.I)) - ξ)‖
      ≤ (2 * Real.pi)⁻¹ * ((I_pos + I_neg + I_arc) / (c_low * ‖ξ‖)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add h1 h2)) harc_bd) |>.trans_eq (by ring)) (by positivity)
    _ = ((I_pos + I_neg + I_arc) / c_low) / (2 * Real.pi) / ‖ξ‖ := by ring
    _ ≤ C_rem / ‖ξ‖ := by dsimp [C_rem]; gcongr; linarith

/-- Hankel contour residue error bounds for $E_m(\mu r^m)$ and
$r^{m - 1} E_{m, m}(\mu r^m)$ when $\mu \ne 0$ and $|\arg(\mu)| \le m\pi / 2$. -/
public theorem exists_ml_residue_error_bounds {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {μ : ℂ} (hμ : μ ≠ 0) (harg : |μ.arg| ≤ m * Real.pi / 2) :
    let s₀ : ℂ := Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))
    (∃ C₁ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖Complex.mittagLefflerOne (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
        (1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ))‖ ≤ C₁) ∧
    (∃ C₂ > 0, ∀ r : ℝ, 0 < r →
      ‖((r ^ (m - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
        (s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ))‖ ≤ C₂ * (r ^ (m - 1) + 1)) := by
  intro s₀; have hm_re : 0 < (m : ℂ).re := by simpa using hm0
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  obtain ⟨C₁_rem, hC₁_rem, hrem1⟩ := exists_norm_hankel_remainder_le hm0 hm1 (1 : ℂ)
  obtain ⟨C₂_rem, hC₂_rem, hrem2⟩ := exists_norm_hankel_remainder_le hm0 hm1 (m : ℂ)
  let R_th : ℝ := max 1 ((2 / ‖μ‖) ^ (1 / m))
  have hR_th_pos : 0 < R_th := by positivity
  have hthresh : ∀ r : ℝ, R_th ≤ r →
      2 ≤ ‖μ * ((r ^ m : ℝ) : ℂ)‖ ∧ |(μ * ((r ^ m : ℝ) : ℂ)).arg| ≤ m * Real.pi / 2 := fun r hr ↦ by
    have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos (lt_of_lt_of_le hR_th_pos hr) m
    refine ⟨?_, by rw [mul_comm, Complex.arg_ofReal_mul hrm_pos μ]; exact harg⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrm_pos.le]
    have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hr) hm0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at h2
    exact (div_le_iff₀ hμ_pos).mp h2 |>.trans_eq (mul_comm _ _)
  let w₀_fn : ℝ → ℂ := fun r ↦ ((Real.log ‖μ * ((r ^ m : ℝ) : ℂ)‖ / m : ℝ) : ℂ) +
    (((μ * ((r ^ m : ℝ) : ℂ)).arg / m : ℝ) : ℂ) * Complex.I
  have hw₀_exp : ∀ r : ℝ, 0 < r → Complex.exp (w₀_fn r) = s₀ * (r : ℂ) := fun r hr ↦ by
    have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos hr m
    dsimp [w₀_fn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrm_pos.le, mul_comm μ,
      Complex.arg_ofReal_mul hrm_pos μ, Real.log_mul hμ_pos.ne' hrm_pos.ne', Real.log_rpow hr]
    have hlog_r : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hr]
    dsimp [s₀]; rw [← hlog_r, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> (simp [Complex.log_re, Complex.log_im]; field_simp [hm0.ne'])
  have hlog_eq : ∀ r : ℝ, 0 < r → (m : ℂ) * w₀_fn r = Complex.log (μ * ((r ^ m : ℝ) : ℂ)) :=
    fun r _ ↦ by
      apply Complex.ext <;> simp [w₀_fn, Complex.mul_re, Complex.mul_im, Complex.log_re,
        Complex.log_im, mul_div_cancel₀ _ hm0.ne']
  refine ⟨?_, ?_⟩
  · have hcont1 : Continuous fun r : ℝ ↦
        ‖Complex.mittagLefflerOne (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
          (1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ))‖ := by
      simp_rw [Complex.mittagLefflerOne_def]
      exact (((Complex.differentiable_mittagLeffler hm_re 1).continuous.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.rpow_const fun _ ↦ Or.inr hm0.le)))).sub
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).norm
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
    refine ⟨max (max B₁ 1) C₁_rem, by positivity, fun r hr ↦ ?_⟩
    rcases le_or_gt r R_th with hr_le | hr_gt
    · have hb := hB₁ r ⟨hr, hr_le⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hr_pos : 0 < r := lt_of_lt_of_le hR_th_pos hr_gt.le
      have hr_th := hthresh r hr_gt.le
      have hξ_ne : μ * ((r ^ m : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hr_th.1])
      have hdecomp := mittagLeffler_eq_residue_add_hankel hm0 hm1 (1 : ℂ)
        (μ * ((r ^ m : ℝ) : ℂ)) hr_th.1 hr_th.2
      rw [← Complex.mittagLefflerOne_def] at hdecomp
      have hres_eq : Complex.exp (Complex.exp (w₀_fn r) + (1 + (m : ℂ) - (1 : ℂ)) * w₀_fn r) /
          ((m : ℂ) * (μ * ((r ^ m : ℝ) : ℂ))) = (1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ)) := by
        rw [show 1 + (m : ℂ) - (1 : ℂ) = (m : ℂ) by ring, Complex.exp_add, hw₀_exp r hr_pos,
          hlog_eq r hr_pos, Complex.exp_log hξ_ne]
        calc Complex.exp (s₀ * (r : ℂ)) * (μ * ((r ^ m : ℝ) : ℂ)) /
              ((m : ℂ) * (μ * ((r ^ m : ℝ) : ℂ)))
            = ((1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ))) *
                ((μ * ((r ^ m : ℝ) : ℂ)) / (μ * ((r ^ m : ℝ) : ℂ))) := by ring
          _ = _ := by rw [div_self hξ_ne, mul_one]
      dsimp only [w₀_fn] at hres_eq
      rw [hdecomp]
      rw [hres_eq, add_sub_cancel_left]
      exact ((hrem1 (μ * ((r ^ m : ℝ) : ℂ)) hr_th.1 hr_th.2).trans
        (div_le_self hC₁_rem.le (by linarith [hr_th.1]))).trans (le_max_right _ _)
  · have hcont2 : Continuous fun r : ℝ ↦
        ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ))‖ :=
      ((Complex.differentiable_mittagLeffler hm_re (m : ℂ)).continuous.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.rpow_const fun _ ↦ Or.inr hm0.le)))).norm
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
    let K_cpt : ℝ := max B₂ 1 + ‖s₀ / ((m : ℂ) * μ)‖ * Real.exp (|s₀.re| * R_th) + 1
    refine ⟨max K_cpt (C₂_rem / ‖μ‖ + 1), by positivity, fun r hr ↦ ?_⟩
    have hrm1_pos : 0 < r ^ (m - 1) := Real.rpow_pos_of_pos hr (m - 1)
    rcases le_or_gt r R_th with hr_le | hr_gt
    · have hb : ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ))‖ ≤ max B₂ 1 := by
        have h1 := hB₂ r ⟨hr.le, hr_le⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hres_cpt : ‖(s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ))‖ ≤
          ‖s₀ / ((m : ℂ) * μ)‖ * Real.exp (|s₀.re| * R_th) := by
        rw [norm_mul, Complex.norm_exp]; simp only [Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [le_abs_self s₀.re, abs_nonneg s₀.re])) (norm_nonneg _)
      have htri : ‖((r ^ (m - 1) : ℝ) : ℂ) *
            Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
            (s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ))‖ ≤
          max B₂ 1 * r ^ (m - 1) + ‖s₀ / ((m : ℂ) * μ)‖ * Real.exp (|s₀.re| * R_th) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hres_cpt)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrm1_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hb hrm1_pos.le
      have hK_le : K_cpt ≤ max K_cpt (C₂_rem / ‖μ‖ + 1) := le_max_left _ _
      have hB₂_le : max B₂ 1 ≤ K_cpt := by
        dsimp [K_cpt]; linarith [mul_nonneg (norm_nonneg (s₀ / ((m : ℂ) * μ)))
          (Real.exp_pos (|s₀.re| * R_th)).le]
      have hres_le : ‖s₀ / ((m : ℂ) * μ)‖ * Real.exp (|s₀.re| * R_th) ≤ K_cpt := by
        dsimp [K_cpt]; linarith [le_max_right B₂ 1]
      nlinarith
    · have hr_th := hthresh r hr_gt.le
      have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos hr m
      have hr_gt1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
      have hdecomp := mittagLeffler_eq_residue_add_hankel hm0 hm1 (m : ℂ)
        (μ * ((r ^ m : ℝ) : ℂ)) hr_th.1 hr_th.2
      have hres_eq : ((r ^ (m - 1) : ℝ) : ℂ) *
          (Complex.exp (Complex.exp (w₀_fn r) + (1 + (m : ℂ) - (m : ℂ)) * w₀_fn r) /
            ((m : ℂ) * (μ * ((r ^ m : ℝ) : ℂ)))) =
          (s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ)) := by
        rw [show 1 + (m : ℂ) - (m : ℂ) = 1 by ring, one_mul, Complex.exp_add, hw₀_exp r hr]
        have hrpow_id : ((r ^ (m - 1) : ℝ) : ℂ) * ((r : ℂ) / ((r ^ m : ℝ) : ℂ)) = 1 := by
          have hreal : r ^ (m - 1) * (r / r ^ m) = 1 := by
            rw [mul_div_assoc', div_eq_one_iff_eq (Real.rpow_pos_of_pos hr m).ne',
              ← Real.rpow_add_one hr.ne', sub_add_cancel]
          exact_mod_cast hreal
        calc ((r ^ (m - 1) : ℝ) : ℂ) * (Complex.exp (s₀ * (r : ℂ)) * (s₀ * (r : ℂ)) /
              ((m : ℂ) * (μ * ((r ^ m : ℝ) : ℂ))))
            = (s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ)) *
                (((r ^ (m - 1) : ℝ) : ℂ) * ((r : ℂ) / ((r ^ m : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hrpow_id, mul_one]
      dsimp only [w₀_fn] at hres_eq
      rw [hdecomp, mul_add, hres_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrm1_pos.le]
      let F_rem : ℂ → ℂ := fun w ↦
        Complex.exp (Complex.exp w + (1 + (m : ℂ) - (m : ℂ)) * w) /
          (Complex.exp ((m : ℂ) * w) - μ * ((r ^ m : ℝ) : ℂ))
      have hrem_bd : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.hankelLogPolarIntegral 0 (3 * Real.pi / 4) F_rem‖ ≤
          (C₂_rem / ‖μ‖) / r ^ m := by
        refine (hrem2 (μ * ((r ^ m : ℝ) : ℂ)) hr_th.1 hr_th.2).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrm_pos.le, div_div]
      have hcancel : r ^ (m - 1) * ((C₂_rem / ‖μ‖) / r ^ m) = (C₂_rem / ‖μ‖) * r⁻¹ := by
        calc r ^ (m - 1) * ((C₂_rem / ‖μ‖) / r ^ m)
            = (C₂_rem / ‖μ‖) * (r ^ (m - 1) / r ^ m) := by ring
          _ = (C₂_rem / ‖μ‖) * r⁻¹ := by
              rw [← Real.rpow_sub hr, show m - 1 - m = -1 by ring, Real.rpow_neg_one]
      have h1 : r ^ (m - 1) * ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.hankelLogPolarIntegral 0 (3 * Real.pi / 4) F_rem‖ ≤ C₂_rem / ‖μ‖ :=
        (mul_le_mul_of_nonneg_left hrem_bd hrm1_pos.le).trans_eq hcancel |>.trans
          (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hr_gt1.le))
      have h2 : C₂_rem / ‖μ‖ ≤ max K_cpt (C₂_rem / ‖μ‖ + 1) :=
        le_trans (by linarith) (le_max_right _ _)
      nlinarith [show 0 < max K_cpt (C₂_rem / ‖μ‖ + 1) by positivity]

/-- Exponential lower and upper bounds for Mittag-Leffler kernels on the open unstable
sector $\mu \ne 0$, $|\arg(\mu)| < m\pi / 2$. -/
public theorem exists_unstable_ml_bounds {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {lam : ℂ} (hlam : lam ≠ 0) (harg : |lam.arg| < m * Real.pi / 2) :
    let s₀ : ℂ := Complex.exp (Complex.log lam * ((1 / m : ℝ) : ℂ))
    0 < s₀.re ∧
      (∃ R₀ ≥ 1, ∃ c₀ > 0, ∀ r : ℝ, R₀ ≤ r →
        c₀ * Real.exp (s₀.re * r) ≤
          ‖Complex.mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖) ∧
      (∃ C_K > 0, ∀ r : ℝ, 0 < r →
        r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
          C_K * (r ^ (m - 1) + Real.exp (s₀.re * r))) := by
  intro s₀
  have hs₀_re : 0 < s₀.re := by
    dsimp [s₀]; simp only [Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_add, Complex.log_im]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (one_div_pos.mpr hm0), mul_one_div,
      div_lt_iff₀ hm0]
    linarith
  obtain ⟨⟨C₁, hC₁, hE₁⟩, ⟨C₂, hC₂, hE₂⟩⟩ := exists_ml_residue_error_bounds hm0 hm1 hlam harg.le
  refine ⟨hs₀_re, ?_, ?_⟩
  · obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hs₀_re tendsto_id)).eventually_ge_atTop
        (2 * m * C₁))
    refine ⟨max R₁ 1, le_max_right _ _, 1 / (2 * m), by positivity, fun r hr ↦ ?_⟩
    have htri := norm_sub_norm_le ((1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ)))
      ((1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ)) -
        Complex.mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ)))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hres_n : ‖(1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ))‖ =
        (1 / m) * Real.exp (s₀.re * r) := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le,
        Complex.norm_exp, ← one_div]; simp [Complex.mul_re]
    have h1 := hE₁ r (le_trans zero_le_one ((le_max_right R₁ 1).trans hr))
    have h2 : 2 * m * C₁ ≤ Real.exp (s₀.re * r) := hR₁ r ((le_max_left R₁ 1).trans hr)
    have h3 : C₁ ≤ (1 / (2 * m)) * Real.exp (s₀.re * r) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    have hhalf : 2 * ((1 / (2 * m)) * Real.exp (s₀.re * r)) = (1 / m) * Real.exp (s₀.re * r) := by
      field_simp [hm0.ne']
    rw [hres_n] at htri; dsimp only [s₀] at htri h3 hhalf ⊢; linarith
  · refine ⟨‖s₀ / ((m : ℂ) * lam)‖ + C₂, by positivity, fun r hr ↦ ?_⟩
    have htri := (norm_add_le _
      ((s₀ / ((m : ℂ) * lam)) * Complex.exp (s₀ * (r : ℂ)))).trans
      (add_le_add (hE₂ r hr) le_rfl)
    rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_pos_of_pos hr (m - 1)).le, norm_mul, Complex.norm_exp] at htri
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at htri
    have h1 : 1 ≤ Real.exp (s₀.re * r) := Real.one_le_exp (by positivity)
    nlinarith [hC₂, norm_nonneg (s₀ / ((m : ℂ) * lam)), Real.rpow_pos_of_pos hr (m - 1)]

/-- Real growth exponent $\mathrm{Re}(\mu^{1/m})$ of a scalar Mittag-Leffler mode in the
closed unstable sector $|\arg(\mu)| \le m\pi / 2$, cut off at $0$ outside the sector. -/
public noncomputable def modePoleRe (m : ℝ) (μ : ℂ) : ℝ :=
  if μ ≠ 0 ∧ |μ.arg| ≤ m * Real.pi / 2 then
    (Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))).re
  else 0

/-- Definitional unfolding of `ODE.modePoleRe`. -/
public lemma modePoleRe_def (m : ℝ) (μ : ℂ) :
    modePoleRe m μ =
      if μ ≠ 0 ∧ |μ.arg| ≤ m * Real.pi / 2 then
        (Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))).re
      else 0 := by
  unfold modePoleRe; rfl

/-- Positivity characterization of `ODE.modePoleRe`: strictly positive iff $\mu$ lies in
the open unstable sector $\mu \ne 0$ and $|\arg(\mu)| < m\pi / 2$. -/
public theorem modePoleRe_pos_iff {m : ℝ} (hm0 : 0 < m) {μ : ℂ} :
    0 < modePoleRe m μ ↔ μ ≠ 0 ∧ |μ.arg| < m * Real.pi / 2 := by
  dsimp [modePoleRe]; split_ifs with h
  · simp only [Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_add, Complex.log_im,
      mul_pos_iff_of_pos_left (Real.exp_pos _)]
    constructor
    · intro hcos; refine ⟨h.1, lt_of_le_of_ne h.2 fun heq ↦ ?_⟩
      rcases abs_eq (by positivity : 0 ≤ m * Real.pi / 2) |>.mp heq with hp | hn
      · have : μ.arg * (1 / m) = Real.pi / 2 := by rw [hp]; field_simp [hm0.ne']
        rw [this, Real.cos_pi_div_two] at hcos; exact lt_irrefl 0 hcos
      · have : μ.arg * (1 / m) = -(Real.pi / 2) := by rw [hn]; field_simp [hm0.ne']
        rw [this, Real.cos_neg, Real.cos_pi_div_two] at hcos; exact lt_irrefl 0 hcos
    · intro hlt; refine Real.cos_pos_of_mem_Ioo ?_
      rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (one_div_pos.mpr hm0), mul_one_div,
        div_lt_iff₀ hm0]
      linarith [hlt.2]
  · simp only [lt_irrefl, false_iff, not_and_or, not_lt]
    by_cases hμ : μ = 0
    · exact Or.inl (not_not.mpr hμ)
    · push Not at h; exact Or.inr (h hμ).le

/-- Uniform exponential upper bounds for $E_m(\mu r^m)$ and $r^{m - 1} E_{m, m}(\mu r^m)$
with growth rate $s^* > 0$ whenever `ODE.modePoleRe m μ ≤ s*`. -/
public theorem exists_ml_upper_bounds_of_poleRe_le {m s_star : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hs_star : 0 < s_star) (μ : ℂ) (hμ_le : modePoleRe m μ ≤ s_star) :
    (∃ C_E > 0, ∀ r : ℝ, 0 ≤ r →
      ‖Complex.mittagLefflerOne (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ))‖ ≤
        C_E * Real.exp (s_star * r)) ∧
    (∃ C_K > 0, ∀ r : ℝ, 0 < r →
      r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ))‖ ≤
        C_K * (r ^ (m - 1) + Real.exp (s_star * r))) := by
  by_cases hcase : μ ≠ 0 ∧ |μ.arg| ≤ m * Real.pi / 2
  · let s₀ : ℂ := Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))
    have hs₀_le : s₀.re ≤ s_star := by
      dsimp [modePoleRe] at hμ_le
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd hcase h] at hμ_le
    obtain ⟨⟨C₁, hC₁, hE₁⟩, ⟨C₂, hC₂, hE₂⟩⟩ :=
      exists_ml_residue_error_bounds hm0 hm1 hcase.1 hcase.2
    refine ⟨⟨1 / m + C₁, by positivity, fun r hr ↦ ?_⟩,
      ⟨‖s₀ / ((m : ℂ) * μ)‖ + C₂, by positivity, fun r hr ↦ ?_⟩⟩
    · have hexp_le : Real.exp (s₀.re * r) ≤ Real.exp (s_star * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs₀_le hr)
      have h1_le : 1 ≤ Real.exp (s_star * r) := Real.one_le_exp (by positivity)
      have htri := (norm_add_le _ ((1 / (m : ℂ)) * Complex.exp (s₀ * (r : ℂ)))).trans
        (add_le_add (hE₁ r hr) le_rfl)
      rw [sub_add_cancel, norm_mul, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hm0.le, Complex.norm_exp, ← one_div] at htri
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at htri
      nlinarith [hC₁, show 0 < 1 / m from by positivity]
    · have hexp_le : Real.exp (s₀.re * r) ≤ Real.exp (s_star * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs₀_le hr.le)
      have h1_le : 1 ≤ Real.exp (s_star * r) := Real.one_le_exp (by positivity)
      have htri := (norm_add_le _ ((s₀ / ((m : ℂ) * μ)) * Complex.exp (s₀ * (r : ℂ)))).trans
        (add_le_add (hE₂ r hr) le_rfl)
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_pos_of_pos hr (m - 1)).le, norm_mul, Complex.norm_exp] at htri
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at htri
      nlinarith [hC₂, norm_nonneg (s₀ / ((m : ℂ) * μ)), Real.rpow_pos_of_pos hr (m - 1)]
  · push Not at hcase; rcases eq_or_ne μ 0 with rfl | hμ_ne
    · refine ⟨⟨1, zero_lt_one, fun r _ ↦ ?_⟩,
        ⟨‖(Complex.Gamma (m : ℂ))⁻¹‖ + 1, by positivity, fun r hr ↦ ?_⟩⟩
      · rw [zero_mul, Complex.mittagLefflerOne_zero, norm_one, one_mul]
        exact Real.one_le_exp (by positivity)
      · rw [zero_mul, Complex.mittagLeffler_zero]
        nlinarith [Real.exp_pos (s_star * r), Real.rpow_pos_of_pos hr (m - 1),
          norm_nonneg (Complex.Gamma (m : ℂ))⁻¹]
    · have harg_gt : Real.pi * m / 2 < |μ.arg| := by linarith [hcase hμ_ne]
      let θ : ℝ := min ((Real.pi * m / 2 + |μ.arg|) / 2)
        ((Real.pi * m / 2 + min Real.pi (Real.pi * m)) / 2)
      have hlt_min : Real.pi * m / 2 < min Real.pi (Real.pi * m) :=
        lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hθ₁ : Real.pi * m / 2 < θ := lt_min (by linarith) (by linarith)
      have hθ₂ : θ < min Real.pi (Real.pi * m) := (min_le_right _ _).trans_lt (by linarith)
      obtain ⟨C₁, hC₁, hML₁⟩ :=
        Complex.exists_norm_mittagLeffler_le_div_one_add_norm hm0 (1 : ℂ) hθ₁ hθ₂
      obtain ⟨C₂, hC₂, hML₂⟩ :=
        Complex.exists_norm_mittagLeffler_le_div_one_add_norm hm0 (m : ℂ) hθ₁ hθ₂
      have hsect : ∀ r : ℝ, 0 < r → θ ≤ |(μ * ((r ^ m : ℝ) : ℂ)).arg| := fun r hr ↦ by
        rw [mul_comm, Complex.arg_ofReal_mul (Real.rpow_pos_of_pos hr m) μ]
        exact (min_le_left _ _).trans (by linarith)
      refine ⟨⟨max C₁ 1, by positivity, fun r hr ↦ ?_⟩, ⟨C₂, hC₂, fun r hr ↦ ?_⟩⟩
      · rcases hr.eq_or_lt with rfl | hr_pos
        · simp [Real.zero_rpow hm0.ne']
        · rw [Complex.mittagLefflerOne_def]
          have h1 := (hML₁ _ (hsect r hr_pos)).trans
            (div_le_self hC₁.le (by linarith [norm_nonneg (μ * ((r ^ m : ℝ) : ℂ))]))
          exact (h1.trans (le_max_left _ _)).trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      · have h1 := (hML₂ _ (hsect r hr)).trans
          (div_le_self hC₂.le (by linarith [norm_nonneg (μ * ((r ^ m : ℝ) : ℂ))]))
        have hrm1_pos : 0 < r ^ (m - 1) := Real.rpow_pos_of_pos hr (m - 1)
        nlinarith [Real.exp_pos (s_star * r), hC₂]


end

end PaperLib.ODE
