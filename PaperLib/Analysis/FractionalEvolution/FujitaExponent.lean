module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Fractional Heat Kernels, Fujita Critical Exponents, and Semilinear Evolution Dichotomies

This module develops the Fourier-transform fractional heat kernel
$G_{\alpha}(t, x) = \mathrm{Re}\!\int_{\mathbb{R}^m} e^{2\pi i \langle x, \xi \rangle}
e^{-t (2\pi \|\xi\|)^{2\alpha}} \, d\xi$ on $\mathbb{R}^m$ (`EuclideanSpace ℝ (Fin m)`), its
self-similar scaling, dispersive $L^1 \to L^\infty$ decay, and Gaussian specialization at
$\alpha = 1$; the Fujita–Hayakawa–Sugitani critical exponent $p_{\mathrm{F}}(m, \alpha) =
1 + 2\alpha / m$ and its improper-integral dichotomy; supercritical dispersive convolution bounds
and a Banach-contraction small-data global mild solution theorem on arbitrary Banach spaces for
strongly continuous semigroups; and the Sugitani integral-inequality blow-up bound yielding
subcritical, supercritical large-data, and critical blow-up criteria.

## Main declarations

* `FractionalEvolution.fractionalHeatSymbol`, `FractionalEvolution.fractionalHeatKernel`,
  `FractionalEvolution.fractionalHeatSemigroup`: Fourier multiplier symbol, fractional heat
  kernel $G_\alpha(t, x)$ on `EuclideanSpace ℝ (Fin m)`, and convolution semigroup.
* `FractionalEvolution.integrable_fractionalHeatSymbol`,
  `FractionalEvolution.fractionalHeatKernel_self_similar`,
  `FractionalEvolution.fractionalHeatKernel_zero_pos`,
  `FractionalEvolution.abs_fractionalHeatKernel_le`,
  `FractionalEvolution.fractionalHeatKernel_even`,
  `FractionalEvolution.fractionalHeatKernel_one_eq_gaussian`,
  `FractionalEvolution.abs_fractionalHeatSemigroup_le`: integrability, scaling, positivity,
  $L^\infty$ decay, parity, Gaussian specialization, and $L^1 \to L^\infty$ dispersive bound.
* `FractionalEvolution.fujitaExponent`, `FractionalEvolution.fujita_integrability_dichotomy`:
  the Fujita exponent $p_{\mathrm{F}}(m, \alpha) = 1 + 2\alpha / m$ and its sharp
  integrability dichotomy.
* `FractionalEvolution.integral_fujita_supercritical_le`,
  `FractionalEvolution.integral_dispersive_conv_le`,
  `FractionalEvolution.exists_global_dispersive_mild_solution`: supercritical time-integrability,
  dispersive Duhamel convolution bound, and Banach-contraction small-data global existence.
* `FractionalEvolution.sugitani_integral_blowup_bound`,
  `FractionalEvolution.fujita_subcritical_blowup`,
  `FractionalEvolution.fujita_supercritical_large_data_blowup`,
  `FractionalEvolution.fujita_critical_blowup_of_gt_threshold`,
  `FractionalEvolution.fujita_critical_blowup_of_unbounded_rescaled`: Sugitani integral
  inequality lifespan bound and blow-up criteria with concrete non-vacuity witnesses.

## References

* Chien-Hong Cho, Hisashi Okamoto, *A discretization for the nonlinear parabolic evolution
  equation of fractional order in space*, arXiv:2603.28155 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

namespace FractionalEvolution

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

/-! ### Fourier-transform fractional heat kernel on `ℝ^m` -/

section FractionalHeatKernel

/-- Fourier multiplier symbol $e^{-t (2 \pi \|\xi\|)^{2 \alpha}}$ of the fractional heat
semigroup $e^{-t (-\Delta)^\alpha}$ on $\mathbb{R}^m$. -/
def fractionalHeatSymbol (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * α))

theorem fractionalHeatSymbol_def (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSymbol m α t ξ = Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * α)) := rfl

@[simp, grind =]
theorem fractionalHeatSymbol_apply (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSymbol m α t ξ = Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ (2 * α)) := rfl

/-- Strict positivity of the fractional heat Fourier symbol. -/
theorem fractionalHeatSymbol_pos (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 < fractionalHeatSymbol m α t ξ :=
  Real.exp_pos _

/-- Nonnegativity of the fractional heat Fourier symbol. -/
theorem fractionalHeatSymbol_nonneg (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fractionalHeatSymbol m α t ξ :=
  (fractionalHeatSymbol_pos m α t ξ).le

/-- Upper bound `fractionalHeatSymbol m α t ξ ≤ 1` for nonnegative time `t ≥ 0`. -/
theorem fractionalHeatSymbol_le_one (m : ℕ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSymbol m α t ξ ≤ 1 := by
  rw [fractionalHeatSymbol_apply, Real.exp_le_one_iff]
  have hbase : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * α) :=
    Real.rpow_nonneg (by positivity [Real.pi_pos, norm_nonneg ξ]) (2 * α)
  nlinarith

/-- Parity of the fractional heat symbol: $m_\alpha(t, -\xi) = m_\alpha(t, \xi)$. -/
theorem fractionalHeatSymbol_neg (m : ℕ) (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSymbol m α t (-ξ) = fractionalHeatSymbol m α t ξ := by
  simp [fractionalHeatSymbol_apply, norm_neg]

/-- Continuity of the fractional heat symbol in frequency for $\alpha \ge 0$. -/
theorem continuous_fractionalHeatSymbol (m : ℕ) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    Continuous (fractionalHeatSymbol m α t) :=
  Real.continuous_exp.comp <| continuous_const.mul <|
    (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Frequency scaling law: $m_\alpha(t, c \xi) = m_\alpha(t |c|^{2\alpha}, \xi)$. -/
theorem fractionalHeatSymbol_smul (m : ℕ) (α t c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSymbol m α t (c • ξ) =
      fractionalHeatSymbol m α (t * |c| ^ (2 * α)) ξ := by
  rw [fractionalHeatSymbol_apply, fractionalHeatSymbol_apply]
  congr 1
  rw [norm_smul, Real.norm_eq_abs,
    show 2 * Real.pi * (|c| * ‖ξ‖) = |c| * (2 * Real.pi * ‖ξ‖) by ring,
    Real.mul_rpow (abs_nonneg c) (by positivity [Real.pi_pos, norm_nonneg ξ])]
  ring

private lemma integrable_exp_neg_mul_abs_rpow {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x| ^ β)) := by
  set k : ℕ := max 1 ⌈2 / β⌉₊
  have hk_pos : (0 : ℝ) < k := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hkβ : (2 : ℝ) ≤ (k : ℝ) * β := by
    have hle : (⌈2 / β⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 ⌈2 / β⌉₊
    exact (div_le_iff₀ hβ).mp ((Nat.le_ceil (2 / β)).trans hle)
  set C : ℝ := max 2 (2 * (k : ℝ) ^ k / a ^ k)
  have hmeas : Continuous (fun x : ℝ ↦ Real.exp (-a * |x| ^ β)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hβ.le))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have hexp : Real.exp (-a * |x| ^ β) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg x) β])
    have hinv : (1 : ℝ) ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    exact (hexp.trans hinv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hx
    set u : ℝ := a * |x| ^ β
    have hu_pos : 0 < u := mul_pos ha (Real.rpow_pos_of_pos (by linarith) β)
    have hpow_le : u ^ k / (k : ℝ) ^ k ≤ Real.exp u := by
      rw [← div_pow]
      calc (u / k) ^ k ≤ (Real.exp (u / k)) ^ k :=
            pow_le_pow_left₀ (by positivity)
              (le_trans (by linarith) (Real.add_one_le_exp (u / k))) k
        _ = Real.exp ((k : ℝ) * (u / k)) := (Real.exp_natCast_mul k _).symm
        _ = Real.exp u := by rw [mul_div_cancel₀ u hk_pos.ne']
    have hexp_bound : Real.exp (-u) ≤ (k : ℝ) ^ k / u ^ k := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos k)]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (Real.exp_pos u).le))
        (pow_nonneg hk_pos.le k)
      rw [inv_mul_cancel₀ (Real.exp_pos u).ne', one_mul, mul_assoc,
        div_mul_cancel₀ _ (pow_pos hk_pos k).ne'] at hmul
      linarith
    have hxpow : x ^ 2 ≤ (|x| ^ β) ^ k := by
      rw [← Real.rpow_natCast (|x| ^ β) k, ← Real.rpow_mul (abs_nonneg x), mul_comm β (k : ℝ),
        show x ^ 2 = |x| ^ (2 : ℝ) by
          rw [← sq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hkβ
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; linarith
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by rw [← sq_abs] at hx2_pos ⊢; nlinarith
    rw [show -a * |x| ^ β = -u by dsimp [u]; ring]
    calc Real.exp (-u) ≤ (k : ℝ) ^ k / u ^ k := hexp_bound
      _ ≤ (k : ℝ) ^ k / (a ^ k * x ^ 2) :=
          div_le_div_of_nonneg_left (pow_nonneg hk_pos.le k) (mul_pos (pow_pos ha k) hx2_pos)
            (by dsimp [u]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left hxpow (pow_nonneg ha.le k))
      _ ≤ (2 * (k : ℝ) ^ k / a ^ k) * (1 + x ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          have hstep : (k : ℝ) ^ k / (a ^ k * x ^ 2) * (1 + x ^ 2) ≤
              (k : ℝ) ^ k / (a ^ k * x ^ 2) * (2 * x ^ 2) :=
            mul_le_mul_of_nonneg_left h1x (by positivity)
          have hsimp : (k : ℝ) ^ k / (a ^ k * x ^ 2) * (2 * x ^ 2) = 2 * (k : ℝ) ^ k / a ^ k := by
            field_simp [ha.ne', hx_ne]
          linarith
      _ ≤ C * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- For every dimension $m \in \mathbb{N}$, order $\alpha > 0$, and time $t > 0$, the fractional
heat symbol $\xi \mapsto e^{-t (2 \pi \|\xi\|)^{2 \alpha}}$ is integrable on $\mathbb{R}^m$. -/
theorem integrable_fractionalHeatSymbol (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fractionalHeatSymbol m α t) := by
  have hcont := continuous_fractionalHeatSymbol m hα.le t
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hmeas : Integrable (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding]
      have h1 : ((fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) ∘ WithLp.toLp 2) =
          fun v : Fin 0 → ℝ ↦ ∏ i : Fin 0, (fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℝ)) i (v i) := by
        ext; simp
      rw [h1]
      exact Integrable.fintype_prod (f := fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℝ)) fun i ↦ Fin.elim0 i
    exact hmeas.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (fractionalHeatSymbol_pos 0 α t ξ)]
      exact fractionalHeatSymbol_le_one 0 α ht.le ξ)
  · set c : ℝ := t * (2 * Real.pi) ^ (2 * α)
    have hc : 0 < c := mul_pos ht (Real.rpow_pos_of_pos (by positivity [Real.pi_pos]) _)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let dom : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun ξ ↦ ∏ i : Fin m, Real.exp (-(c / m) * |ξ i| ^ (2 * α))
    have hdom_int : Integrable dom := by
      rw [← (PiLp.volume_preserving_toLp (Fin m)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding]
      exact Integrable.fintype_prod fun _ ↦
        integrable_exp_neg_mul_abs_rpow (div_pos hc hm_pos) (by positivity)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (fractionalHeatSymbol_pos m α t ξ),
      fractionalHeatSymbol_apply]
    have hsum : ∑ i : Fin m, |ξ i| ^ (2 * α) ≤ (m : ℝ) * ‖ξ‖ ^ (2 * α) := by
      calc ∑ i : Fin m, |ξ i| ^ (2 * α)
          ≤ ∑ _i : Fin m, ‖ξ‖ ^ (2 * α) := Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i) (by positivity)
        _ = (m : ℝ) * ‖ξ‖ ^ (2 * α) := by simp
    have hexp_arg : -t * (2 * Real.pi * ‖ξ‖) ^ (2 * α) ≤
        ∑ i : Fin m, (-(c / m) * |ξ i| ^ (2 * α)) := by
      rw [Real.mul_rpow (by positivity [Real.pi_pos]) (norm_nonneg ξ), ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hsum (div_nonneg hc.le hm_pos.le)
      have h2 : c / m * ((m : ℝ) * ‖ξ‖ ^ (2 * α)) = c * ‖ξ‖ ^ (2 * α) := by
        field_simp [hm_pos.ne']
      have hlhs : -t * ((2 * Real.pi) ^ (2 * α) * ‖ξ‖ ^ (2 * α)) = -c * ‖ξ‖ ^ (2 * α) := by
        dsimp [c]; ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_sum _ _)

/-- The fractional heat kernel $G_\alpha(t, x)$ on $\mathbb{R}^m$, defined as the inverse Fourier
transform (real part of the Fourier integral) of the fractional heat symbol:
$$G_\alpha(t, x) = \mathrm{Re} \int_{\mathbb{R}^m} e^{2 \pi i \langle x, \xi \rangle}
e^{-t (2 \pi \|\xi\|)^{2 \alpha}} \, d\xi.$$ -/
def fractionalHeatKernel (m : ℕ) (α t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∫ ξ : EuclideanSpace ℝ (Fin m),
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
      (fractionalHeatSymbol m α t ξ : ℂ)).re

theorem fractionalHeatKernel_def (m : ℕ) (α t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m α t x =
      (∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
          (fractionalHeatSymbol m α t ξ : ℂ)).re := rfl

@[simp, grind =]
theorem fractionalHeatKernel_apply (m : ℕ) (α t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m α t x =
      (∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
          (fractionalHeatSymbol m α t ξ : ℂ)).re := rfl

private lemma norm_fourier_integrand (m : ℕ) (α t : ℝ) (x ξ : EuclideanSpace ℝ (Fin m)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
      (fractionalHeatSymbol m α t ξ : ℂ)‖ = fractionalHeatSymbol m α t ξ := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fractionalHeatSymbol_pos m α t ξ)]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℂ)).re = 0 := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℂ)) =
        (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero, one_mul]

/-- Continuity of the fractional heat kernel $x \mapsto G_\alpha(t, x)$ for $\alpha > 0, t > 0$. -/
theorem continuous_fractionalHeatKernel (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Continuous (fractionalHeatKernel m α t) := by
  have hint := integrable_fractionalHeatSymbol m hα ht
  refine Complex.continuous_re.comp <| continuous_of_dominated
    (bound := fractionalHeatSymbol m α t) ?_ ?_ hint ?_
  · intro x
    exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp
      (continuous_fractionalHeatSymbol m hα.le t))).aestronglyMeasurable
  · exact fun x ↦ Eventually.of_forall fun ξ ↦ (norm_fourier_integrand m α t x ξ).le
  · exact Eventually.of_forall fun ξ ↦ (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul continuous_const

/-- Self-similar scaling law for the fractional heat kernel:
$$G_\alpha(t, x) = t^{-m / (2 \alpha)} G_\alpha(1, t^{-1 / (2 \alpha)} x)$$
for all $\alpha > 0$, $t > 0$, and $x \in \mathbb{R}^m$. -/
theorem fractionalHeatKernel_self_similar (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m α t x =
      t ^ (-(m : ℝ) / (2 * α)) *
        fractionalHeatKernel m α 1 (t ^ (-(1 : ℝ) / (2 * α)) • x) := by
  set c : ℝ := t ^ (-(1 : ℝ) / (2 * α))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
  have hc_pow : t * |c| ^ (2 * α) = 1 := by
    rw [abs_of_pos hc_pos, ← Real.rpow_mul ht.le,
      show -(1 : ℝ) / (2 * α) * (2 * α) = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  have hc_fin : c ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) = t ^ (-(m : ℝ) / (2 * α)) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  let f : EuclideanSpace ℝ (Fin m) → ℂ := fun ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
      (fractionalHeatSymbol m α t ξ : ℂ)
  have hchange := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume) f
    (R := c⁻¹) (inv_nonneg.mpr hc_pos.le)
  rw [inv_inv] at hchange
  have hscale : ∫ ξ, f ξ = (c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) •
      ∫ η, f (c • η) := by
    rw [hchange, inv_pow, smul_smul, mul_inv_cancel₀ (pow_pos hc_pos _).ne', one_smul]
  have hf_eq : (fun η ↦ f (c • η)) = fun η ↦
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (c • x) η : ℂ)) *
        (fractionalHeatSymbol m α 1 η : ℂ) := by
    ext η; dsimp only [f]
    rw [fractionalHeatSymbol_smul m α t c η, hc_pow, inner_smul_right, real_inner_smul_left]
  rw [fractionalHeatKernel_apply, fractionalHeatKernel_apply]
  change (∫ ξ, f ξ).re = t ^ (-(m : ℝ) / (2 * α)) * _
  rw [hscale, hf_eq, hc_fin, Complex.real_smul, Complex.re_ofReal_mul]

/-- At $x = 0$, the fractional heat kernel equals the integral of its Fourier symbol:
$G_\alpha(t, 0) = \int_{\mathbb{R}^m} m_\alpha(t, \xi) \, d\xi$. -/
theorem fractionalHeatKernel_zero_eq_integral (m : ℕ) (α t : ℝ) :
    fractionalHeatKernel m α t 0 =
      ∫ ξ : EuclideanSpace ℝ (Fin m), fractionalHeatSymbol m α t ξ := by
  rw [fractionalHeatKernel_apply]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  change (∫ ξ, Complex.ofRealLI (fractionalHeatSymbol m α t ξ)).re = _
  rw [Complex.ofRealLI.integral_comp_comm]
  rfl

/-- Strict positivity of the fractional heat kernel at the spatial origin:
$G_\alpha(t, 0) > 0$ for all $\alpha > 0$ and $t > 0$. -/
theorem fractionalHeatKernel_zero_pos (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < fractionalHeatKernel m α t 0 := by
  rw [fractionalHeatKernel_zero_eq_integral]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (continuous_fractionalHeatSymbol m hα.le t)
    (integrable_fractionalHeatSymbol m hα ht)
    (fractionalHeatSymbol_nonneg m α t)
    (fractionalHeatSymbol_pos m α t 0).ne'

/-- Pointwise dispersive decay bound for the fractional heat kernel:
$|G_\alpha(t, x)| \le G_\alpha(1, 0) t^{-m / (2 \alpha)}$ for all $\alpha > 0, t > 0$. -/
theorem abs_fractionalHeatKernel_le (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    |fractionalHeatKernel m α t x| ≤
      fractionalHeatKernel m α 1 0 * t ^ (-(m : ℝ) / (2 * α)) := by
  have h1 : |fractionalHeatKernel m α t x| ≤
      ∫ ξ : EuclideanSpace ℝ (Fin m), fractionalHeatSymbol m α t ξ := by
    rw [fractionalHeatKernel_apply]
    calc |(∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
              (fractionalHeatSymbol m α t ξ : ℂ)).re|
        ≤ ‖∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
              (fractionalHeatSymbol m α t ξ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ ξ, ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
              (fractionalHeatSymbol m α t ξ : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ, fractionalHeatSymbol m α t ξ := by simp_rw [norm_fourier_integrand]
  refine h1.trans_eq ?_
  rw [← fractionalHeatKernel_zero_eq_integral,
    fractionalHeatKernel_self_similar m hα ht 0, smul_zero, mul_comm]

/-- Spatial evenness $G_\alpha(t, -x) = G_\alpha(t, x)$ of the fractional heat kernel. -/
theorem fractionalHeatKernel_even (m : ℕ) (α t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m α t (-x) = fractionalHeatKernel m α t x := by
  rw [fractionalHeatKernel_apply, fractionalHeatKernel_apply]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_neg_left, inner_neg_right, neg_neg, fractionalHeatSymbol_neg]

/-- Exact classical heat kernel identity at $\alpha = 1$:
$$G_1(t, x) = (4 \pi t)^{-m / 2} \exp\!\left(-\frac{\|x\|^2}{4 t}\right)$$
for all $m \in \mathbb{N}$, $t > 0$, and $x \in \mathbb{R}^m$. -/
theorem fractionalHeatKernel_one_eq_gaussian (m : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m 1 t x =
      (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [fractionalHeatKernel_apply]
  set b : ℂ := ((4 * Real.pi ^ 2 * t : ℝ) : ℂ)
  have hb_pos : 0 < b.re := by dsimp [b]; positivity [Real.pi_pos, ht]
  have hint_eq : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) *
        (fractionalHeatSymbol m 1 t ξ : ℂ)) =
      fun ξ ↦ Complex.exp (-b * (‖ξ‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (inner ℝ x ξ : ℂ)) := by
    ext ξ
    rw [fractionalHeatSymbol_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [show (2 * Real.pi * ‖ξ‖) ^ (2 * (1 : ℝ)) = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by
      rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    dsimp [b]; push_cast; ring
  rw [hint_eq, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb_pos (2 * Real.pi * Complex.I) x,
    finrank_euclideanSpace_fin]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) / b = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) := by
    dsimp [b]; push_cast; field_simp [hpi0, ht0]
  have hpow : ((Real.pi : ℂ) / b) ^ ((m : ℂ) / 2) =
      (((4 * Real.pi * t) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hpi]
    have hpos4 : 0 < 4 * Real.pi * t := by positivity [Real.pi_pos, ht]
    rw [show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (inv_nonneg.mpr hpos4.le),
      Real.inv_rpow hpos4.le, ← Real.rpow_neg hpos4.le, neg_div]
  have hexp : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * b) =
      ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
    dsimp [b]; push_cast
    rw [show (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) by
      rw [mul_pow, Complex.I_sq]; ring]
    field_simp [hpi0, ht0]
  rw [hpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The fractional heat semigroup action by spatial convolution:
$$(e^{-t (-\Delta)^\alpha} u)(x) = \int_{\mathbb{R}^m} G_\alpha(t, x - y) u(y) \, dy.$$ -/
def fractionalHeatSemigroup (m : ℕ) (α t : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t (x - y) * u y

theorem fractionalHeatSemigroup_def (m : ℕ) (α t : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t u x =
      ∫ y : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t (x - y) * u y := rfl

@[simp, grind =]
theorem fractionalHeatSemigroup_apply (m : ℕ) (α t : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t u x =
      ∫ y : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t (x - y) * u y := rfl

/-- Dispersive $L^1 \to L^\infty$ decay estimate for the fractional heat semigroup:
$$|(e^{-t (-\Delta)^\alpha} u)(x)| \le G_\alpha(1, 0) t^{-m / (2 \alpha)}
\int_{\mathbb{R}^m} |u(y)| \, dy$$
for all $\alpha > 0$, $t > 0$, integrable $u$, and $x \in \mathbb{R}^m$. -/
theorem abs_fractionalHeatSemigroup_le (m : ℕ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Integrable u) (x : EuclideanSpace ℝ (Fin m)) :
    |fractionalHeatSemigroup m α t u x| ≤
      fractionalHeatKernel m α 1 0 * t ^ (-(m : ℝ) / (2 * α)) * ∫ y, |u y| := by
  set M : ℝ := fractionalHeatKernel m α 1 0 * t ^ (-(m : ℝ) / (2 * α))
  have hK_cont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦
      fractionalHeatKernel m α t (x - y)) :=
    (continuous_fractionalHeatKernel m hα ht).comp (continuous_const.sub continuous_id)
  have habs_int : Integrable (fun y ↦ |fractionalHeatKernel m α t (x - y) * u y|) := by
    refine (hu.norm.const_mul M).mono'
      (hK_cont.aestronglyMeasurable.mul hu.aestronglyMeasurable).norm
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_fractionalHeatKernel_le m hα ht (x - y)) (abs_nonneg _)
  rw [fractionalHeatSemigroup_apply]
  calc |∫ y, fractionalHeatKernel m α t (x - y) * u y|
      ≤ ∫ y, |fractionalHeatKernel m α t (x - y) * u y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |u y| := integral_mono habs_int (hu.abs.const_mul M) fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_fractionalHeatKernel_le m hα ht (x - y)) (abs_nonneg _)
    _ = M * ∫ y, |u y| := integral_const_mul M _

end FractionalHeatKernel

/-! ### Fujita–Hayakawa–Sugitani critical exponent and integrability dichotomy -/

section FujitaExponent

/-- The Fujita–Hayakawa–Sugitani critical exponent
$p_{\mathrm{F}}(m, \alpha) = 1 + 2 \alpha / m$ for the semilinear fractional heat equation
$\partial_t u + (-\Delta)^\alpha u = |u|^p$ on $\mathbb{R}^m$. -/
def fujitaExponent (m : ℕ) (α : ℝ) : ℝ :=
  1 + 2 * α / (m : ℝ)

theorem fujitaExponent_def (m : ℕ) (α : ℝ) :
    fujitaExponent m α = 1 + 2 * α / (m : ℝ) := rfl

@[simp, grind =]
theorem fujitaExponent_apply (m : ℕ) (α : ℝ) :
    fujitaExponent m α = 1 + 2 * α / (m : ℝ) := rfl

/-- For positive dimension $m > 0$ and order $\alpha > 0$, $p_{\mathrm{F}}(m, \alpha) > 1$. -/
theorem fujitaExponent_gt_one {m : ℕ} {α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    1 < fujitaExponent m α := by
  rw [fujitaExponent_apply]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hα) hm']

/-- Classical Fujita exponent at $\alpha = 1$: $p_{\mathrm{F}}(m, 1) = 1 + 2 / m$. -/
theorem fujitaExponent_one_right (m : ℕ) :
    fujitaExponent m 1 = 1 + 2 / (m : ℝ) := by
  simp [fujitaExponent_apply]

/-- One-dimensional Fujita exponent at $m = 1$: $p_{\mathrm{F}}(1, \alpha) = 1 + 2 \alpha$. -/
theorem fujitaExponent_one_left (α : ℝ) :
    fujitaExponent 1 α = 1 + 2 * α := by
  simp [fujitaExponent_apply]

/-- Supercriticality characterization:
$p_{\mathrm{F}}(m, \alpha) < p \iff 1 < (p - 1) m / (2 \alpha)$ for $m > 0, \alpha > 0$. -/
theorem gt_fujitaExponent_iff {m : ℕ} {α p : ℝ} (hm : 0 < m) (hα : 0 < α) :
    fujitaExponent m α < p ↔ 1 < (p - 1) * (m : ℝ) / (2 * α) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [fujitaExponent_apply, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * α), one_mul]
  constructor <;> intro h
  · exact (div_lt_iff₀ hm').mp (by linarith)
  · linarith [(div_lt_iff₀ hm').mpr h]

/-- Subcritical-or-critical characterization:
$p \le p_{\mathrm{F}}(m, \alpha) \iff (p - 1) m / (2 \alpha) \le 1$ for $m > 0, \alpha > 0$. -/
theorem le_fujitaExponent_iff {m : ℕ} {α p : ℝ} (hm : 0 < m) (hα : 0 < α) :
    p ≤ fujitaExponent m α ↔ (p - 1) * (m : ℝ) / (2 * α) ≤ 1 := by
  rw [← not_lt, ← not_lt, gt_fujitaExponent_iff hm hα]

/-- Strict subcriticality characterization:
$p < p_{\mathrm{F}}(m, \alpha) \iff (p - 1) m / (2 \alpha) < 1$ for $m > 0, \alpha > 0$. -/
theorem lt_fujitaExponent_iff {m : ℕ} {α p : ℝ} (hm : 0 < m) (hα : 0 < α) :
    p < fujitaExponent m α ↔ (p - 1) * (m : ℝ) / (2 * α) < 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [fujitaExponent_apply, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * α), one_mul]
  constructor <;> intro h
  · exact (lt_div_iff₀ hm').mp (by linarith)
  · linarith [(lt_div_iff₀ hm').mpr h]

/-- **Fujita integrability dichotomy.** For $m > 0$, $\alpha > 0$, $t_0 > 0$, and any
$p \in \mathbb{R}$, the dispersive scaling factor $(t + t_0)^{-(p - 1) m / (2 \alpha)}$ is
integrable on $(0, \infty)$ if and only if $p > p_{\mathrm{F}}(m, \alpha)$. -/
theorem fujita_integrability_dichotomy {m : ℕ} {α p t₀ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t : ℝ ↦ (t + t₀) ^ (-((p - 1) * (m : ℝ) / (2 * α)))) (Set.Ioi 0) ↔
      fujitaExponent m α < p := by
  have hshift :
      IntegrableOn (fun t : ℝ ↦ (t + t₀) ^ (-((p - 1) * (m : ℝ) / (2 * α)))) (Set.Ioi 0) ↔
        IntegrableOn (fun s : ℝ ↦ s ^ (-((p - 1) * (m : ℝ) / (2 * α)))) (Set.Ioi t₀) := by
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ) t₀).integrableOn_comp_preimage
      (measurableEmbedding_addRight t₀)
      (f := fun s : ℝ ↦ s ^ (-((p - 1) * (m : ℝ) / (2 * α)))) (s := Set.Ioi t₀)
    have hpre : (fun t : ℝ ↦ t + t₀) ⁻¹' Set.Ioi t₀ = Set.Ioi 0 := by ext t; simp
    simpa only [Function.comp_def, hpre] using hcomp
  rw [hshift, integrableOn_Ioi_rpow_iff ht₀, neg_lt_neg_iff, gt_fujitaExponent_iff hm hα]

end FujitaExponent

/-! ### Supercritical dispersive convolution bounds and small-data global mild solutions -/

section SupercriticalGlobal

private lemma rpow_neg_div_two {a r : ℝ} (ha : 0 < a) :
    (a / 2) ^ (-r) = 2 ^ r * a ^ (-r) := by
  rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

private lemma integral_one_add_rpow_neg_le {q t : ℝ} (hq : 1 < q) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) ^ (-q) ≤ (q - 1)⁻¹ := by
  have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-q)) (1 : ℝ)
    (a := 0) (b := t)
  rw [add_zero] at hcomp; rw [hcomp]
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + t) := by
    rw [uIcc_of_le (by linarith)]; intro hmem; linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow]
  have hpos : 0 < (1 + t) ^ (-q + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hqm : 0 < q - 1 := by linarith
  have hrew : ((1 + t) ^ (-q + 1) - 1) / (-q + 1) = (1 - (1 + t) ^ (-q + 1)) / (q - 1) := by
    field_simp [hqm.ne', (by linarith : (-q + 1 : ℝ) ≠ 0)]; ring
  rw [hrew, div_eq_mul_inv]
  nlinarith [inv_pos.mpr hqm]

/-- Uniform supercritical time-integral bound: for $m > 0$, $\alpha > 0$,
$p > p_{\mathrm{F}}(m, \alpha)$, and all $t \ge 0$, letting $\gamma = m / (2 \alpha)$,
$$\int_0^t (1 + s)^{-(p - 1) \gamma} \, ds \le ((p - 1) \gamma - 1)^{-1}.$$ -/
theorem integral_fujita_supercritical_le {m : ℕ} {α p t : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hp : fujitaExponent m α < p) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) ^ (-((p - 1) * ((m : ℝ) / (2 * α)))) ≤
      ((p - 1) * ((m : ℝ) / (2 * α)) - 1)⁻¹ := by
  have hq : 1 < (p - 1) * ((m : ℝ) / (2 * α)) := by
    have h := (gt_fujitaExponent_iff hm hα).mp hp; rwa [mul_div_assoc] at h
  exact integral_one_add_rpow_neg_le hq ht

private lemma continuousOn_dispersive_integrand {γ q t : ℝ} :
    ContinuousOn (fun s : ℝ ↦ (1 + t - s) ^ (-γ) * (1 + s) ^ (-q)) (Set.Icc 0 t) :=
  ((continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (show 1 + t - s ≠ 0 by linarith [hs.2])).mul
    ((continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (show 1 + s ≠ 0 by linarith [hs.1]))

/-- Explicit dispersive Duhamel convolution bound when $q \ge \gamma + 1$:
for $\gamma > 0$, $\gamma + 1 \le q$, and all $t \ge 0$,
$$\int_0^t (1 + t - s)^{-\gamma} (1 + s)^{-q} \, ds \le
\left(\frac{2^\gamma}{q - 1} + 2^q\right) (1 + t)^{-\gamma}.$$ -/
theorem integral_dispersive_conv_le {γ q t : ℝ} (hγ : 0 < γ) (hq : γ + 1 ≤ q) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-γ) * (1 + s) ^ (-q) ≤
      (2 ^ γ / (q - 1) + 2 ^ q) * (1 + t) ^ (-γ) := by
  have hq1 : 1 < q := by linarith
  have hhalf_mem : t / 2 ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact ⟨by linarith, by linarith⟩
  have hfull : IntervalIntegrable (fun s : ℝ ↦ (1 + t - s) ^ (-γ) * (1 + s) ^ (-q)) volume 0 t :=
    (uIcc_of_le ht ▸ continuousOn_dispersive_integrand).intervalIntegrable
  have hleft : IntervalIntegrable (fun s : ℝ ↦ (1 + t - s) ^ (-γ) * (1 + s) ^ (-q))
      volume 0 (t / 2) := hfull.mono_set (uIcc_subset_uIcc_left hhalf_mem)
  have hright : IntervalIntegrable (fun s : ℝ ↦ (1 + t - s) ^ (-γ) * (1 + s) ^ (-q))
      volume (t / 2) t := hfull.mono_set (uIcc_subset_uIcc_right hhalf_mem)
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  have h1 : ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-γ) * (1 + s) ^ (-q) ≤
      (2 ^ γ / (q - 1)) * (1 + t) ^ (-γ) := by
    have hcont_rhs : ContinuousOn (fun s : ℝ ↦ (2 ^ γ * (1 + t) ^ (-γ)) * (1 + s) ^ (-q))
        (Set.Icc 0 (t / 2)) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (show 1 + s ≠ 0 by linarith [hs.1]))
    have hhalf : 0 ≤ t / 2 := by linarith
    calc ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-γ) * (1 + s) ^ (-q)
        ≤ ∫ s in (0 : ℝ)..(t / 2), (2 ^ γ * (1 + t) ^ (-γ)) * (1 + s) ^ (-q) :=
          intervalIntegral.integral_mono_on hhalf hleft
            (uIcc_of_le hhalf ▸ hcont_rhs).intervalIntegrable fun s hs ↦
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2])
                (by linarith)).trans_eq (rpow_neg_div_two (by linarith)))
              (Real.rpow_nonneg (by linarith [hs.1]) _)
      _ = (2 ^ γ * (1 + t) ^ (-γ)) * ∫ s in (0 : ℝ)..(t / 2), (1 + s) ^ (-q) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 ^ γ * (1 + t) ^ (-γ)) * (q - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_one_add_rpow_neg_le hq1 (by linarith))
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
      _ = (2 ^ γ / (q - 1)) * (1 + t) ^ (-γ) := by ring
  have h2 : ∫ s in (t / 2)..t, (1 + t - s) ^ (-γ) * (1 + s) ^ (-q) ≤ 2 ^ q * (1 + t) ^ (-γ) := by
    calc ∫ s in (t / 2)..t, (1 + t - s) ^ (-γ) * (1 + s) ^ (-q)
        ≤ ∫ _s in (t / 2)..t, (2 ^ q * (1 + t) ^ (-q)) :=
          intervalIntegral.integral_mono_on (by linarith) hright intervalIntegrable_const
            fun s hs ↦ by
              have hts : (1 + t - s) ^ (-γ) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.2]) (by linarith)
              have hsq : (1 + s) ^ (-q) ≤ 2 ^ q * (1 + t) ^ (-q) :=
                (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.1])
                  (by linarith)).trans_eq (rpow_neg_div_two (by linarith))
              simpa [one_mul] using
                mul_le_mul hts hsq (Real.rpow_nonneg (by linarith [hs.1]) _) zero_le_one
      _ = (t - t / 2) * (2 ^ q * (1 + t) ^ (-q)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (1 + t) * (2 ^ q * (1 + t) ^ (-q)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
      _ = 2 ^ q * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-q)) := by rw [Real.rpow_one]; ring
      _ = 2 ^ q * (1 + t) ^ (1 - q) := by rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
      _ ≤ 2 ^ q * (1 + t) ^ (-γ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (Real.rpow_nonneg (by norm_num) _)
  linarith

private lemma continuousOn_duhamelIntegral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {f : ℝ → X} (hf : Continuous f) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s)) (Set.Ici 0) := by
  intro t₀ ht₀
  set T : ℝ := t₀ + 1
  have h1T : (-1 : ℝ) ≤ T := by linarith [mem_Ici.mp ht₀]
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (f p.2))
      (Icc (-1) T ×ˢ Icc (-1) T) :=
    S.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
      (hf.comp continuous_snd).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
  let G : ℝ → ℝ → X := fun t s ↦ S.realOperator (t - s) (f s)
  have hdom : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 s) (t₀, t₀) :=
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (μ := volume)
      (F := G) (fun _ ↦ B) (-1) T (a₀ := 0) (b₀ := t₀) (x₀ := t₀)
      (fun t ↦
        ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          hf.continuousOn).mono (uIoc_of_le h1T ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (Eventually.mono (Icc_mem_nhds (by linarith [mem_Ici.mp ht₀]) (by linarith))
        fun t ht ↦ ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦
          hB (t, s) ⟨ht, (uIoc_of_le h1T ▸ hs).1.le, (uIoc_of_le h1T ▸ hs).2⟩)
      intervalIntegrable_const
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s _ ↦
        ((S.continuous_realOperator_apply (f s)).comp
          (continuous_id.sub continuous_const)).continuousAt)
      ⟨by linarith, by linarith [mem_Ici.mp ht₀]⟩
      ⟨by linarith [mem_Ici.mp ht₀], by linarith⟩
      Real.volume_singleton
  exact (ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 s)
    (f := fun t : ℝ ↦ (t, t)) hdom
    (continuous_id.prodMk continuous_id).continuousAt).continuousWithinAt

private lemma continuous_of_local_rpow_lipschitz {X : Type*} [NormedAddCommGroup X]
    {F : X → X} {p L_F : ℝ} (hp1 : 0 < p - 1) (hL : 0 ≤ L_F)
    (hLip : ∀ x y : X, ‖F x - F y‖ ≤ L_F * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1)) * ‖x - y‖) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro x δ hδ
  set M : ℝ := L_F * (‖x‖ ^ (p - 1) + (‖x‖ + 1) ^ (p - 1)) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (δ / M), lt_min zero_lt_one (div_pos hδ hM_pos), fun y hy ↦ ?_⟩
  have hy1 : dist y x < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyδ : dist y x < δ / M := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    have := norm_sub_norm_le y x; rw [← dist_eq_norm] at this; linarith
  rw [dist_eq_norm] at hyδ ⊢
  calc ‖F y - F x‖
      ≤ L_F * (‖y‖ ^ (p - 1) + ‖x‖ ^ (p - 1)) * ‖y - x‖ := hLip y x
    _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right
        (by
          have := Real.rpow_le_rpow (norm_nonneg y) hy_norm hp1.le
          have := mul_le_mul_of_nonneg_left (show ‖y‖ ^ (p - 1) + ‖x‖ ^ (p - 1) ≤
            ‖x‖ ^ (p - 1) + (‖x‖ + 1) ^ (p - 1) by linarith) hL
          linarith) (norm_nonneg _)
    _ < M * (δ / M) := mul_lt_mul_of_pos_left hyδ hM_pos
    _ = δ := mul_div_cancel₀ δ hM_pos.ne'

private lemma rpow_decay_power {r a s γ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a * (1 + s) ^ (-γ)) :
    x ^ r ≤ a ^ r * (1 + s) ^ (-(r * γ)) := by
  calc x ^ r ≤ (a * (1 + s) ^ (-γ)) ^ r := Real.rpow_le_rpow hx0 hx hr
    _ = a ^ r * ((1 + s) ^ (-γ)) ^ r := Real.mul_rpow ha (Real.rpow_nonneg (by linarith) _)
    _ = a ^ r * (1 + s) ^ (-(r * γ)) := by
        rw [← Real.rpow_mul (by linarith)]; congr 2; ring

private lemma dispersive_duhamel_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {A γ q t : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hq : γ + 1 ≤ q) (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Set.Icc 0 t))
    (hg_bound : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ A * ((1 + t - s) ^ (-γ) * (1 + s) ^ (-q))) :
    (1 + t) ^ γ * ‖∫ s in (0 : ℝ)..t, g s‖ ≤ A * (2 ^ γ / (q - 1) + 2 ^ q) := by
  have h1 : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ A * (2 ^ γ / (q - 1) + 2 ^ q) * (1 + t) ^ (-γ) := by
    calc ‖∫ s in (0 : ℝ)..t, g s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, A * ((1 + t - s) ^ (-γ) * (1 + s) ^ (-q)) :=
          intervalIntegral.integral_mono_on ht
            (uIcc_of_le ht ▸ hg_cont.norm).intervalIntegrable
            (uIcc_of_le ht ▸ continuousOn_const.mul
              continuousOn_dispersive_integrand).intervalIntegrable hg_bound
      _ = A * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-γ) * (1 + s) ^ (-q) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ A * ((2 ^ γ / (q - 1) + 2 ^ q) * (1 + t) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left (integral_dispersive_conv_le hγ hq ht) hA
      _ = A * (2 ^ γ / (q - 1) + 2 ^ q) * (1 + t) ^ (-γ) := by ring
  have hwt : (1 + t) ^ γ * (1 + t) ^ (-γ) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  calc (1 + t) ^ γ * ‖∫ s in (0 : ℝ)..t, g s‖
      ≤ (1 + t) ^ γ * (A * (2 ^ γ / (q - 1) + 2 ^ q) * (1 + t) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
    _ = A * (2 ^ γ / (q - 1) + 2 ^ q) * ((1 + t) ^ γ * (1 + t) ^ (-γ)) := by ring
    _ = A * (2 ^ γ / (q - 1) + 2 ^ q) := by rw [hwt, mul_one]

private def weightedProfile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (γ : ℝ) (v : BoundedContinuousFunction (Set.Ici (0 : ℝ)) X) (t : ℝ) : X :=
  (1 + max t 0) ^ (-γ) • v ⟨max t 0, le_max_right t 0⟩

private lemma weightedProfile_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (γ : ℝ) (v : BoundedContinuousFunction (Set.Ici (0 : ℝ)) X) {s : ℝ} (hs : 0 ≤ s) :
    weightedProfile γ v s = (1 + s) ^ (-γ) • v ⟨s, hs⟩ := by
  dsimp only [weightedProfile]
  have hmk : (⟨max s 0, le_max_right s 0⟩ : Set.Ici (0 : ℝ)) = ⟨s, hs⟩ :=
    Subtype.ext (max_eq_left hs)
  rw [hmk, max_eq_left hs]

private lemma continuous_weightedProfile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (γ : ℝ) (v : BoundedContinuousFunction (Set.Ici (0 : ℝ)) X) :
    Continuous (weightedProfile γ v) :=
  ((continuous_const.add (continuous_id.max continuous_const)).rpow_const fun t ↦
    Or.inl (show 1 + max t 0 ≠ 0 by linarith [le_max_right t 0])).smul
    (v.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))

private lemma norm_weightedProfile_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (γ : ℝ) (v : BoundedContinuousFunction (Set.Ici (0 : ℝ)) X) {s : ℝ} (hs : 0 ≤ s) :
    ‖weightedProfile γ v s‖ ≤ ‖v‖ * (1 + s) ^ (-γ) := by
  rw [weightedProfile_eq γ v hs, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm _) (Real.rpow_nonneg (by linarith) _)

private lemma norm_weightedProfile_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (γ : ℝ) (v w : BoundedContinuousFunction (Set.Ici (0 : ℝ)) X) {s : ℝ} (hs : 0 ≤ s) :
    ‖weightedProfile γ v s - weightedProfile γ w s‖ ≤ ‖v - w‖ * (1 + s) ^ (-γ) := by
  rw [weightedProfile_eq γ v hs, weightedProfile_eq γ w hs, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa using (v - w).norm_coe_le_norm ⟨s, hs⟩) (Real.rpow_nonneg (by linarith) _)

private lemma exists_dispersive_mild_solution_of_small
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {F : X → X} {u₀ : X} {γ p L_F ε : ℝ}
    (hγ : 0 < γ) (hp1 : 1 < p) (hq_ge : γ + 1 ≤ p * γ) (hL : 0 ≤ L_F) (hε : 0 < ε)
    (hF_cont : Continuous F)
    (hF_bound : ∀ t ≥ 0, ∀ x : X, ‖S.realOperator t (F x)‖ ≤ L_F * (1 + t) ^ (-γ) * ‖x‖ ^ p)
    (hFlip : ∀ t ≥ 0, ∀ x y : X, ‖S.realOperator t (F x - F y)‖ ≤
      L_F * (1 + t) ^ (-γ) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1)) * ‖x - y‖)
    (hu₀ : ∀ t ≥ 0, ‖S.realOperator t u₀‖ ≤ ε * (1 + t) ^ (-γ))
    (hsmall : 2 * L_F * (2 ^ γ / (p * γ - 1) + 2 ^ (p * γ)) * (2 * ε) ^ (p - 1) ≤ 1 / 2) :
    ∃ u : ℝ → X,
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = S.realOperator t u₀ +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s))) ∧
      (∀ t ≥ 0, ‖u t‖ ≤ 2 * ε * (1 + t) ^ (-γ)) := by
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p * γ
  set K : ℝ := 2 ^ γ / (q - 1) + 2 ^ q
  let E := BoundedContinuousFunction (Set.Ici (0 : ℝ)) X
  let B : Set E := Metric.closedBall (0 : E) (2 * ε)
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let rawMap : E → Set.Ici (0 : ℝ) → X := fun v t ↦
    (1 + (t : ℝ)) ^ γ • (S.realOperator (t : ℝ) u₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F (weightedProfile γ v s)))
  have hrawMap_cont : ∀ v : E, Continuous (rawMap v) := fun v ↦
    ((continuous_const.add continuous_subtypeVal).rpow_const fun t ↦
      Or.inl (show 1 + (t : ℝ) ≠ 0 by linarith [mem_Ici.mp t.property])).smul
      (((S.continuous_realOperator_apply u₀).comp continuous_subtypeVal).add
        ((continuousOn_duhamelIntegral S
          (hF_cont.comp (continuous_weightedProfile γ v))).comp_continuous
          continuous_subtypeVal fun t ↦ t.property))
  have hrawMap_bound : ∀ v : E, v ∈ B → ∀ t : Set.Ici (0 : ℝ), ‖rawMap v t‖ ≤ 2 * ε := by
    intro v hv t
    have hv_norm : ‖v‖ ≤ 2 * ε := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp hv
    have ht : 0 ≤ (t : ℝ) := t.property
    have hint_le := dispersive_duhamel_norm_le (A := L_F * (2 * ε) ^ p) (by positivity) hγ hq_ge ht
      (S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hF_cont.comp (continuous_weightedProfile γ v)).continuousOn) fun s hs ↦ by
        have h1 := hF_bound ((t : ℝ) - s) (sub_nonneg.mpr hs.2) (weightedProfile γ v s)
        rw [show 1 + ((t : ℝ) - s) = 1 + (t : ℝ) - s by ring] at h1
        have h2 := rpow_decay_power (by positivity : 0 ≤ 2 * ε) hs.1 (by linarith : 0 ≤ p)
          (norm_nonneg _) ((norm_weightedProfile_le γ v hs.1).trans
            (mul_le_mul_of_nonneg_right hv_norm (Real.rpow_nonneg (by linarith [hs.1]) _)))
        calc ‖S.realOperator ((t : ℝ) - s) (F (weightedProfile γ v s))‖
            ≤ L_F * (1 + (t : ℝ) - s) ^ (-γ) * ((2 * ε) ^ p * (1 + s) ^ (-q)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2
                (mul_nonneg hL (Real.rpow_nonneg (by linarith [hs.2]) _)))
          _ = L_F * (2 * ε) ^ p * ((1 + (t : ℝ) - s) ^ (-γ) * (1 + s) ^ (-q)) := by ring
    dsimp only [rawMap]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    have hwt : (1 + (t : ℝ)) ^ γ * (1 + (t : ℝ)) ^ (-γ) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    have hu_wt : (1 + (t : ℝ)) ^ γ * ‖S.realOperator (t : ℝ) u₀‖ ≤ ε := by
      calc (1 + (t : ℝ)) ^ γ * ‖S.realOperator (t : ℝ) u₀‖
          ≤ (1 + (t : ℝ)) ^ γ * (ε * (1 + (t : ℝ)) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left (hu₀ (t : ℝ) ht) (Real.rpow_nonneg (by linarith) _)
        _ = ε * ((1 + (t : ℝ)) ^ γ * (1 + (t : ℝ)) ^ (-γ)) := by ring
        _ = ε := by rw [hwt, mul_one]
    have h2εp : (2 * ε) ^ p = (2 * ε) ^ (p - 1) * (2 * ε) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (S.realOperator (t : ℝ) u₀)
      (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F (weightedProfile γ v s))))
      (Real.rpow_nonneg (show 0 ≤ 1 + (t : ℝ) by linarith) γ)
    rw [mul_add] at htri
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at hint_le
    have hnl : L_F * (2 * ε) ^ p * K ≤ ε := by rw [h2εp]; nlinarith [hsmall, hε]
    linarith
  let Φ : B → B := fun v ↦
    ⟨BoundedContinuousFunction.mkOfBound ⟨rawMap v.val, hrawMap_cont v.val⟩ (4 * ε) fun t₁ t₂ ↦ by
        rw [dist_eq_norm]; dsimp only [ContinuousMap.coe_mk]
        linarith [norm_sub_le (rawMap v.val t₁) (rawMap v.val t₂),
          hrawMap_bound v.val v.property t₁, hrawMap_bound v.val v.property t₂],
      by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦
          hrawMap_bound v.val v.property t⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; push_cast
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    have ht : 0 ≤ (t : ℝ) := t.property
    have hv_norm : ‖v.val‖ ≤ 2 * ε := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp v.property
    have hw_norm : ‖w.val‖ ≤ 2 * ε := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.property
    have hcont_v : ContinuousOn
        (fun s ↦ S.realOperator ((t : ℝ) - s) (F (weightedProfile γ v.val s)))
        (Set.Icc 0 (t : ℝ)) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hF_cont.comp (continuous_weightedProfile γ v.val)).continuousOn
    have hcont_w : ContinuousOn
        (fun s ↦ S.realOperator ((t : ℝ) - s) (F (weightedProfile γ w.val s)))
        (Set.Icc 0 (t : ℝ)) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hF_cont.comp (continuous_weightedProfile γ w.val)).continuousOn
    have hdiff_eq : ((Φ v).val - (Φ w).val) t =
        (1 + (t : ℝ)) ^ γ • ∫ s in (0 : ℝ)..(t : ℝ),
          S.realOperator ((t : ℝ) - s)
            (F (weightedProfile γ v.val s) - F (weightedProfile γ w.val s)) := by
      change rawMap v.val t - rawMap w.val t = _
      dsimp only [rawMap]
      rw [← smul_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (uIcc_of_le ht ▸ hcont_v).intervalIntegrable
          (uIcc_of_le ht ▸ hcont_w).intervalIntegrable]
      exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm)
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    have hA_nn : 0 ≤ 2 * L_F * (2 * ε) ^ (p - 1) * ‖v.val - w.val‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL)
        (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
    have hdiff_cont : ContinuousOn
        (fun s ↦ S.realOperator ((t : ℝ) - s)
          (F (weightedProfile γ v.val s) - F (weightedProfile γ w.val s)))
        (Set.Icc 0 (t : ℝ)) :=
      (hcont_v.sub hcont_w).congr fun s _ ↦ map_sub _ _ _
    have hdiff_le := dispersive_duhamel_norm_le hA_nn hγ hq_ge ht hdiff_cont fun s hs ↦ by
      have h1 := hFlip ((t : ℝ) - s) (sub_nonneg.mpr hs.2)
        (weightedProfile γ v.val s) (weightedProfile γ w.val s)
      rw [show 1 + ((t : ℝ) - s) = 1 + (t : ℝ) - s by ring] at h1
      have hvn := rpow_decay_power (by positivity : 0 ≤ 2 * ε) hs.1 hp1_pos.le (norm_nonneg _)
        ((norm_weightedProfile_le γ v.val hs.1).trans
          (mul_le_mul_of_nonneg_right hv_norm (Real.rpow_nonneg (by linarith [hs.1]) _)))
      have hwn := rpow_decay_power (by positivity : 0 ≤ 2 * ε) hs.1 hp1_pos.le (norm_nonneg _)
        ((norm_weightedProfile_le γ w.val hs.1).trans
          (mul_le_mul_of_nonneg_right hw_norm (Real.rpow_nonneg (by linarith [hs.1]) _)))
      have hcomb : (1 + s) ^ (-((p - 1) * γ)) * (1 + s) ^ (-γ) = (1 + s) ^ (-q) := by
        rw [← Real.rpow_add (by linarith [hs.1])]; congr 1; dsimp [q]; ring
      have hcoeff_nn : 0 ≤ L_F * (1 + (t : ℝ) - s) ^ (-γ) *
          (2 * (2 * ε) ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) :=
        mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (by linarith [hs.2]) _))
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (by linarith [hs.1]) _))
      calc ‖S.realOperator ((t : ℝ) - s)
              (F (weightedProfile γ v.val s) - F (weightedProfile γ w.val s))‖
          ≤ L_F * (1 + (t : ℝ) - s) ^ (-γ) *
              (2 * (2 * ε) ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) *
              (‖v.val - w.val‖ * (1 + s) ^ (-γ)) :=
            h1.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg hL (Real.rpow_nonneg (by linarith [hs.2]) _)))
              (norm_weightedProfile_sub_le γ v.val w.val hs.1) (norm_nonneg _) hcoeff_nn)
        _ = (2 * L_F * (2 * ε) ^ (p - 1) * ‖v.val - w.val‖) *
              ((1 + (t : ℝ) - s) ^ (-γ) * (1 + s) ^ (-q)) := by rw [← hcomb]; ring
    have hmul_le := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (v.val - w.val))
    linarith
  obtain ⟨vstar, hvstar_fix, _, _⟩ :=
    hcontract.exists_fixedPoint ⟨0, Metric.mem_closedBall_self (by positivity)⟩ (edist_ne_top _ _)
  refine ⟨weightedProfile γ vstar.val, (continuous_weightedProfile γ vstar.val).continuousOn,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hraw : (1 + t) ^ γ • (S.realOperator t u₀ +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (weightedProfile γ vstar.val s))) =
        vstar.val ⟨t, ht⟩ :=
      congrArg (fun z : B ↦ z.val ⟨t, ht⟩) hvstar_fix
    rw [weightedProfile_eq γ vstar.val ht, ← hraw, smul_smul, ← Real.rpow_add (by linarith),
      neg_add_cancel, Real.rpow_zero, one_smul]
  · have hv_norm : ‖vstar.val‖ ≤ 2 * ε := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp vstar.property
    exact (norm_weightedProfile_le γ vstar.val ht).trans
      (mul_le_mul_of_nonneg_right hv_norm (Real.rpow_nonneg (by linarith) _))

/-- **Supercritical small-data global mild solution theorem.** On any real Banach space $X$ with
a strongly continuous semigroup $S$, let $m > 0$, $\alpha > 0$, $p > p_{\mathrm{F}}(m, \alpha)$,
and $\gamma = m / (2\alpha)$. Suppose $F : X \to X$ satisfies $F(0) = 0$ and the dispersive
local Lipschitz estimate
$$\|S(t)(F(x) - F(y))\| \le L_F (1 + t)^{-\gamma} (\|x\|^{p - 1} + \|y\|^{p - 1}) \|x - y\|$$
for all $t \ge 0$ and $x, y \in X$. Then there exists $\varepsilon_0 > 0$ such that for every
$0 < \varepsilon \le \varepsilon_0$ and initial datum $u_0 \in X$ satisfying
$\|S(t) u_0\| \le \varepsilon (1 + t)^{-\gamma}$ for all $t \ge 0$, there exists a global
continuous mild solution $u : \mathbb{R} \to X$ on $[0, \infty)$ obeying Duhamel's formula
$$u(t) = S(t) u_0 + \int_0^t S(t - s) F(u(s)) \, ds$$
and the global dispersive decay $\|u(t)\| \le 2 \varepsilon (1 + t)^{-\gamma}$ for all
$t \ge 0$. -/
theorem exists_global_dispersive_mild_solution
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {F : X → X} {m : ℕ} {α p L_F : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hp : fujitaExponent m α < p) (hL : 0 ≤ L_F)
    (hF0 : F 0 = 0)
    (hFlip : ∀ t ≥ 0, ∀ x y : X,
      ‖S.realOperator t (F x - F y)‖ ≤
        L_F * (1 + t) ^ (-((m : ℝ) / (2 * α))) *
          (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1)) * ‖x - y‖) :
    ∃ ε₀ > 0, ∀ {u₀ : X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (∀ t ≥ 0, ‖S.realOperator t u₀‖ ≤ ε * (1 + t) ^ (-((m : ℝ) / (2 * α)))) →
      ∃ u : ℝ → X,
        ContinuousOn u (Set.Ici 0) ∧
        (∀ t ≥ 0, u t = S.realOperator t u₀ +
          ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (u s))) ∧
        (∀ t ≥ 0, ‖u t‖ ≤ 2 * ε * (1 + t) ^ (-((m : ℝ) / (2 * α)))) := by
  set γ : ℝ := (m : ℝ) / (2 * α)
  have hγ : 0 < γ := by positivity
  have hp1 : 1 < p := lt_trans (fujitaExponent_gt_one hm hα) hp
  have hp1_pos : 0 < p - 1 := by linarith
  have hpγ_sub : 1 < (p - 1) * γ := by
    have h := (gt_fujitaExponent_iff hm hα).mp hp; rwa [mul_div_assoc] at h
  have hq_ge : γ + 1 ≤ p * γ := by nlinarith
  set K : ℝ := 2 ^ γ / (p * γ - 1) + 2 ^ (p * γ)
  have hK_pos : 0 < K := by
    have h2γ : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have h2q : 0 < (2 : ℝ) ^ (p * γ) := Real.rpow_pos_of_pos (by norm_num) (p * γ)
    have hqm : 0 < p * γ - 1 := by linarith
    positivity
  have hF_cont : Continuous F := continuous_of_local_rpow_lipschitz hp1_pos hL fun x y ↦ by
    simpa [S.realOperator_zero_apply] using hFlip 0 le_rfl x y
  have hF_bound : ∀ t ≥ 0, ∀ x : X,
      ‖S.realOperator t (F x)‖ ≤ L_F * (1 + t) ^ (-γ) * ‖x‖ ^ p := fun t ht x ↦ by
    have h0 := hFlip t ht x 0
    rw [hF0, sub_zero, norm_zero, Real.zero_rpow hp1_pos.ne', add_zero, sub_zero] at h0
    have hrp : ‖x‖ ^ (p - 1) * ‖x‖ = ‖x‖ ^ p := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
      · rw [← hx0, Real.zero_rpow hp1_pos.ne', zero_mul, Real.zero_rpow (by linarith)]
      · conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hxpos, Real.rpow_one]
    calc ‖S.realOperator t (F x)‖
        ≤ L_F * (1 + t) ^ (-γ) * ‖x‖ ^ (p - 1) * ‖x‖ := h0
      _ = L_F * (1 + t) ^ (-γ) * ‖x‖ ^ p := by rw [mul_assoc, hrp]
  set ε₀ : ℝ := (1 / 2) * (1 / (4 * (L_F + 1) * K)) ^ ((p - 1)⁻¹)
  have hε₀_pos : 0 < ε₀ := by
    have hbase : 0 < 1 / (4 * (L_F + 1) * K) := by positivity
    have hr := Real.rpow_pos_of_pos hbase (p - 1)⁻¹
    positivity
  refine ⟨ε₀, hε₀_pos, fun {u₀ ε} hε hε_le hu₀ ↦ ?_⟩
  have hsmall : 2 * L_F * K * (2 * ε) ^ (p - 1) ≤ 1 / 2 := by
    have h2ε : 2 * ε ≤ (1 / (4 * (L_F + 1) * K)) ^ (p - 1)⁻¹ := by dsimp [ε₀] at hε_le; linarith
    have hpow : (2 * ε) ^ (p - 1) ≤ 1 / (4 * (L_F + 1) * K) :=
      (Real.rpow_le_rpow (by positivity) h2ε hp1_pos.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one])
    have h1 : 2 * L_F * K * (2 * ε) ^ (p - 1) ≤ 2 * (L_F + 1) * K * (1 / (4 * (L_F + 1) * K)) :=
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (by positivity) _)).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    have h2 : 2 * (L_F + 1) * K * (1 / (4 * (L_F + 1) * K)) = 1 / 2 := by
      field_simp [(by linarith : (L_F + 1 : ℝ) ≠ 0), hK_pos.ne']; ring
    linarith
  exact exists_dispersive_mild_solution_of_small S hγ hp1 hq_ge hL hε hF_cont hF_bound hFlip hu₀
    hsmall

end SupercriticalGlobal

/-! ### Sugitani integral inequality and subcritical, critical, and large-data blow-up -/

section BlowUp

/-- **Sugitani integral-inequality lifespan bound.** If $p > 1$, $T > 0$, $a > 0$, and
$\varphi : \mathbb{R} \to \mathbb{R}$ is continuous and nonnegative on $[0, T]$ satisfying
$$\varphi(t) \ge a + \int_0^t \varphi(s)^p \, ds \qquad \forall t \in [0, T],$$
then $(p - 1) T a^{p - 1} \le 1$. -/
theorem sugitani_integral_blowup_bound {p T a : ℝ} {φ : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (ha : 0 < a)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hφ_ineq : ∀ t ∈ Set.Icc 0 T, a + ∫ s in (0 : ℝ)..t, (φ s) ^ p ≤ φ t) :
    (p - 1) * T * a ^ (p - 1) ≤ 1 := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1p_ne : (1 - p : ℝ) ≠ 0 := by linarith
  have hφp_cont : ContinuousOn (fun s : ℝ ↦ (φ s) ^ p) (Set.Icc 0 T) :=
    hφ_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le
  let g : ℝ → ℝ := fun t ↦ a + ∫ s in (0 : ℝ)..t, (φ s) ^ p
  have hg_pos : ∀ t ∈ Set.Icc 0 T, 0 < g t := fun t ht ↦ by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (φ s) ^ p :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        Real.rpow_nonneg (hφ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) p
    dsimp [g]; linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    refine continuousOn_const.add ?_
    have hint_on : IntegrableOn (fun s : ℝ ↦ (φ s) ^ p) (uIcc 0 T) volume :=
      (uIcc_of_le hT.le ▸ hφp_cont).integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hint_on).mono (by rw [uIcc_of_le hT.le])
  let h : ℝ → ℝ := fun t ↦ (g t) ^ (1 - p) / (1 - p)
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    (hg_cont.rpow_const fun t ht ↦ Or.inl (hg_pos t ht).ne').div_const (1 - p)
  have hh_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt h ((g t) ^ (-p) * (φ t) ^ p) t := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hcont_at : ContinuousAt (fun s : ℝ ↦ (φ s) ^ p) t :=
      hφp_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hint_t : IntervalIntegrable (fun s : ℝ ↦ (φ s) ^ p) volume 0 t :=
      (uIcc_of_le ht.1.le ▸ hφp_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (φ s) ^ p) (𝓝 t) volume :=
      (hφp_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hg_d : HasDerivAt g ((φ t) ^ p) t := by
      simpa [g] using (intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at).const_add a
    have hdiv_d := ((Real.hasDerivAt_rpow_const (p := 1 - p)
      (Or.inl (hg_pos t ht_icc).ne')).comp t hg_d).div_const (1 - p)
    have hsimp : (1 - p) * (g t) ^ ((1 - p) - 1) * (φ t) ^ p / (1 - p) =
        (g t) ^ (-p) * (φ t) ^ p := by
      rw [show (1 - p) - 1 = -p by ring]; field_simp [h1p_ne]
    rwa [hsimp] at hdiv_d
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ (g t) ^ (-p) * (φ t) ^ p)
    hT hh_cont hh_deriv
  have hc_icc : c ∈ Set.Icc 0 T := ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hslope_ge : 1 ≤ (g c) ^ (-p) * (φ c) ^ p := by
    calc (1 : ℝ) = (g c) ^ (-p) * (g c) ^ p := by
          rw [← Real.rpow_add (hg_pos c hc_icc), neg_add_cancel, Real.rpow_zero]
      _ ≤ (g c) ^ (-p) * (φ c) ^ p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hg_pos c hc_icc).le (hφ_ineq c hc_icc) hp_pos.le)
            (Real.rpow_nonneg (hg_pos c hc_icc).le _)
  have hdiff : T ≤ h T - h 0 := by rw [hc_eq, sub_zero, le_div_iff₀ hT] at hslope_ge; linarith
  have hh_diff : h T - h 0 = (a ^ (1 - p) - (g T) ^ (1 - p)) / (p - 1) := by
    dsimp [h]; rw [show g 0 = a by simp [g]]; field_simp [h1p_ne, hp1_pos.ne']; ring
  have hT_le : T ≤ a ^ (1 - p) / (p - 1) := by
    have hgT_pos : 0 < (g T) ^ (1 - p) :=
      Real.rpow_pos_of_pos (hg_pos T ⟨hT.le, le_rfl⟩) _
    rw [hh_diff] at hdiff
    exact hdiff.trans (div_le_div_of_nonneg_right (by linarith) hp1_pos.le)
  have hmul : (p - 1) * T ≤ a ^ (1 - p) := by rwa [le_div_iff₀ hp1_pos, mul_comm] at hT_le
  calc (p - 1) * T * a ^ (p - 1)
      ≤ a ^ (1 - p) * a ^ (p - 1) := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ha.le _)
    _ = 1 := by rw [← Real.rpow_add ha, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]

/-- **Subcritical Fujita–Sugitani blow-up criterion.** If $m > 0$, $\alpha > 0$,
$1 < p < p_{\mathrm{F}}(m, \alpha)$, and $c_0 > 0$, then no family of continuous nonnegative
profiles $\varphi_T$ on $[0, T]$ ($T \ge 1$) can satisfy the rescaled Sugitani integral
inequality $\varphi_T(t) \ge c_0 T^{-m/(2\alpha)} + \int_0^t \varphi_T(s)^p \, ds$ on
$[0, T]$ for all $T \ge 1$. -/
theorem fujita_subcritical_blowup {m : ℕ} {α p c₀ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hp1 : 1 < p) (hp : p < fujitaExponent m α) (hc₀ : 0 < c₀) :
    ¬ ∃ φ : ℝ → ℝ → ℝ, ∀ T ≥ 1,
      ContinuousOn (φ T) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ φ T t) ∧
      (∀ t ∈ Set.Icc 0 T,
        c₀ * T ^ (-((m : ℝ) / (2 * α))) + ∫ s in (0 : ℝ)..t, (φ T s) ^ p ≤ φ T t) := by
  rintro ⟨φ, hφ⟩
  set γ : ℝ := (m : ℝ) / (2 * α)
  have hδ : 0 < 1 - (p - 1) * γ := by
    have hlt := (lt_fujitaExponent_iff hm hα).mp hp; rw [mul_div_assoc] at hlt; linarith
  set C : ℝ := (p - 1) * c₀ ^ (p - 1)
  have hC_pos : 0 < C := mul_pos (by linarith) (Real.rpow_pos_of_pos hc₀ _)
  set T : ℝ := max 1 ((2 / C) ^ ((1 - (p - 1) * γ)⁻¹))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hcont, hnn, hineq⟩ := hφ T (le_max_left _ _)
  have hbound := sugitani_integral_blowup_bound hp1 hT_pos
    (mul_pos hc₀ (Real.rpow_pos_of_pos hT_pos _)) hcont hnn hineq
  have hlhs : (p - 1) * T * (c₀ * T ^ (-γ)) ^ (p - 1) = C * T ^ (1 - (p - 1) * γ) := by
    rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
    have hTpow : T * T ^ (-γ * (p - 1)) = T ^ (1 - (p - 1) * γ) := by
      rw [show 1 - (p - 1) * γ = 1 + (-γ * (p - 1)) by ring, Real.rpow_add hT_pos, Real.rpow_one]
    calc (p - 1) * T * (c₀ ^ (p - 1) * T ^ (-γ * (p - 1)))
        = C * (T * T ^ (-γ * (p - 1))) := by dsimp [C]; ring
      _ = C * T ^ (1 - (p - 1) * γ) := by rw [hTpow]
  have hT_big : 2 ≤ C * T ^ (1 - (p - 1) * γ) := by
    have hpow : 2 / C ≤ T ^ (1 - (p - 1) * γ) := by
      calc 2 / C = ((2 / C) ^ ((1 - (p - 1) * γ)⁻¹)) ^ (1 - (p - 1) * γ) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ T ^ (1 - (p - 1) * γ) :=
            Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ.le
    have := mul_le_mul_of_nonneg_left hpow hC_pos.le
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
  linarith

/-- **Supercritical large-data finite-time blow-up.** For any $p > 1$, $T > 0$, and $a > 0$
exceeding $((p - 1) T)^{-1/(p - 1)}$, no continuous nonnegative function $\varphi$ on $[0, T]$
can satisfy $\varphi(t) \ge a + \int_0^t \varphi(s)^p \, ds$ on $[0, T]$. -/
theorem fujita_supercritical_large_data_blowup {p T a : ℝ}
    (hp : 1 < p) (hT : 0 < T) (ha : 0 < a)
    (hlarge : ((p - 1) * T) ^ (-(1 / (p - 1))) < a) :
    ¬ ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ φ t) ∧
      (∀ t ∈ Set.Icc 0 T, a + ∫ s in (0 : ℝ)..t, (φ s) ^ p ≤ φ t) := by
  rintro ⟨φ, hcont, hnn, hineq⟩
  have hbound := sugitani_integral_blowup_bound hp hT ha hcont hnn hineq
  have hp1_pos : 0 < p - 1 := by linarith
  have hpT_pos : 0 < (p - 1) * T := mul_pos hp1_pos hT
  have hpow : ((p - 1) * T)⁻¹ < a ^ (p - 1) := by
    calc ((p - 1) * T)⁻¹
        = (((p - 1) * T) ^ (-(1 / (p - 1)))) ^ (p - 1) := by
          rw [← Real.rpow_mul hpT_pos.le,
            show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1_pos.ne'], Real.rpow_neg_one]
      _ < a ^ (p - 1) := Real.rpow_lt_rpow (Real.rpow_nonneg hpT_pos.le _) hlarge hp1_pos
  have := mul_lt_mul_of_pos_left hpow hpT_pos
  rw [mul_inv_cancel₀ hpT_pos.ne'] at this
  linarith

/-- **Critical Fujita fixed-time blow-up above the sharp threshold.** At the critical exponent
$p = p_{\mathrm{F}}(m, \alpha)$ ($m > 0, \alpha > 0$), if $T > 0$ and
$T^{m/(2\alpha)} a > (p - 1)^{-1/(p - 1)}$, then no continuous nonnegative function $\varphi$ on
$[0, T]$ can satisfy $\varphi(t) \ge a + \int_0^t \varphi(s)^p \, ds$ on $[0, T]$. -/
theorem fujita_critical_blowup_of_gt_threshold {m : ℕ} {α T a : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hT : 0 < T)
    (hgt : (fujitaExponent m α - 1) ^ (-(1 / (fujitaExponent m α - 1))) <
      T ^ ((m : ℝ) / (2 * α)) * a) :
    ¬ ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ φ t) ∧
      (∀ t ∈ Icc 0 T, a + ∫ s in (0 : ℝ)..t, (φ s) ^ fujitaExponent m α ≤ φ t) := by
  rintro ⟨φ, hcont, hnn, hineq⟩
  set p : ℝ := fujitaExponent m α
  have hp1 : 1 < p := fujitaExponent_gt_one hm hα
  have hp1_pos : 0 < p - 1 := by linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcrit : ((m : ℝ) / (2 * α)) * (p - 1) = 1 := by
    change ((m : ℝ) / (2 * α)) * (fujitaExponent m α - 1) = 1
    rw [fujitaExponent_apply]; field_simp [hm'.ne', hα.ne']; ring
  have ha_pos : 0 < a :=
    pos_of_mul_pos_right (lt_trans (Real.rpow_pos_of_pos hp1_pos _) hgt)
      (Real.rpow_nonneg hT.le _)
  have hbound := sugitani_integral_blowup_bound hp1 hT ha_pos hcont hnn hineq
  have hpow : (p - 1)⁻¹ < T * a ^ (p - 1) := by
    calc (p - 1)⁻¹
        = ((p - 1) ^ (-(1 / (p - 1)))) ^ (p - 1) := by
          rw [← Real.rpow_mul hp1_pos.le,
            show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1_pos.ne'], Real.rpow_neg_one]
      _ < (T ^ ((m : ℝ) / (2 * α)) * a) ^ (p - 1) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hp1_pos.le _) hgt hp1_pos
      _ = T * a ^ (p - 1) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hT.le _) ha_pos.le,
            ← Real.rpow_mul hT.le, hcrit, Real.rpow_one]
  have := mul_lt_mul_of_pos_left hpow hp1_pos
  rw [mul_inv_cancel₀ hp1_pos.ne'] at this
  linarith

/-- **Critical Fujita blow-up under unbounded rescaled data.** At the critical exponent
$p = p_{\mathrm{F}}(m, \alpha)$ ($m > 0, \alpha > 0$), if $T^{m/(2\alpha)} a(T)$ eventually
exceeds $(p - 1)^{-1/(p - 1)}$ as $T \to \infty$, then no family of continuous nonnegative
profiles $\varphi_T$ on $[0, T]$ ($T > 0$) can satisfy
$\varphi_T(t) \ge a(T) + \int_0^t \varphi_T(s)^p \, ds$ on $[0, T]$ for all $T > 0$. -/
theorem fujita_critical_blowup_of_unbounded_rescaled {m : ℕ} {α : ℝ} {a : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 < α)
    (hevent : ∀ᶠ T in Filter.atTop,
      (fujitaExponent m α - 1) ^ (-(1 / (fujitaExponent m α - 1))) <
        T ^ ((m : ℝ) / (2 * α)) * a T) :
    ¬ ∃ φ : ℝ → ℝ → ℝ, ∀ T > 0,
      ContinuousOn (φ T) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ φ T t) ∧
      (∀ t ∈ Set.Icc 0 T,
        a T + ∫ s in (0 : ℝ)..t, (φ T s) ^ (fujitaExponent m α) ≤ φ T t) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨T, hT_gt, hT_pos⟩ := (hevent.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  exact fujita_critical_blowup_of_gt_threshold hm hα hT_pos hT_gt ⟨φ T, hφ T hT_pos⟩

end BlowUp

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Exact value of the one-dimensional classical Fujita exponent: $p_{\mathrm{F}}(1, 1) = 3$. -/
theorem fujitaExponent_one_one : fujitaExponent 1 1 = 3 := by
  simp [fujitaExponent_apply]; norm_num

/-- Concrete subcritical witness ($m = 1, \alpha = 1, p = 2 < 3 = p_{\mathrm{F}}(1, 1)$):
$p$ lies strictly in $(1, p_{\mathrm{F}}(1, 1))$ and the Fujita scaling factor is non-integrable
on $(0, \infty)$. -/
theorem witness_fujita_subcritical_one_one :
    (1 : ℝ) < 2 ∧ (2 : ℝ) < fujitaExponent 1 1 ∧
      ¬ IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-((2 - 1) * (1 : ℝ) / (2 * 1)))) (Set.Ioi 0) := by
  refine ⟨by norm_num, by rw [fujitaExponent_one_one]; norm_num, ?_⟩
  have h := fujita_integrability_dichotomy (m := 1) (α := 1) (p := 2) (t₀ := 1)
    Nat.zero_lt_one zero_lt_one zero_lt_one
  rw [fujitaExponent_one_one] at h
  simpa using h.not.mpr (by norm_num)

/-- Concrete supercritical witness ($m = 1, \alpha = 1, p = 4 > 3 = p_{\mathrm{F}}(1, 1)$):
$p > p_{\mathrm{F}}(1, 1)$ and the Fujita scaling factor is integrable on $(0, \infty)$. -/
theorem witness_fujita_supercritical_one_one :
    fujitaExponent 1 1 < (4 : ℝ) ∧
      IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-((4 - 1) * (1 : ℝ) / (2 * 1)))) (Set.Ioi 0) := by
  refine ⟨by rw [fujitaExponent_one_one]; norm_num, ?_⟩
  have h := fujita_integrability_dichotomy (m := 1) (α := 1) (p := 4) (t₀ := 1)
    Nat.zero_lt_one zero_lt_one zero_lt_one
  rw [fujitaExponent_one_one] at h
  simpa using h.mpr (by norm_num)

/-- Active non-vacuity witness on $\mathbb{R}$ for `exists_global_dispersive_mild_solution` with
$m = 1$, $\alpha = 1$, $p = 4 > 3 = p_{\mathrm{F}}(1, 1)$, exponential decay semigroup
$S(t) x = e^{-t} x$, and quartic nonlinearity $F(x) = x^4$. -/
theorem exists_witness_global_dispersive_mild_solution :
    ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup ℝ) (u₀ : ℝ) (u : ℝ → ℝ),
      u₀ ≠ 0 ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = S.realOperator t u₀ +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) ((u s) ^ 4)) ∧
      (∀ t ≥ 0, ‖u t‖ ≤ 2 * ‖u₀‖ * (1 + t) ^ (-((1 : ℝ) / (2 * 1)))) := by
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
    { toFun := fun t ↦ Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ
      map_zero' := by ext; simp
      map_add' := fun s t ↦ by
        ext
        simp only [NNReal.coe_add, neg_add, Real.exp_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
        ring
      continuousAt_zero' := fun x ↦ by
        have h : Continuous (fun t : NNReal ↦ Real.exp (-(t : ℝ)) * x) :=
          (Real.continuous_exp.comp NNReal.continuous_coe.neg).mul continuous_const
        simpa using h.continuousAt }
  have hS_apply : ∀ t ≥ 0, ∀ x : ℝ, S.realOperator t x = Real.exp (-t) * x := fun t ht x ↦ by
    rw [S.realOperator_def]
    change Real.exp (-(t.toNNReal : ℝ)) * x = Real.exp (-t) * x
    rw [Real.coe_toNNReal t ht]
  have hexp_decay : ∀ t ≥ 0, Real.exp (-t) ≤ (1 + t) ^ (-((1 : ℝ) / (2 * 1))) := fun t ht ↦ by
    have hle1 : (1 + t) ^ ((1 : ℝ) / (2 * 1)) ≤ 1 + t :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by norm_num : (1 : ℝ) / (2 * 1) ≤ 1)).trans_eq (Real.rpow_one _)
    have h2 : (1 + t) ^ ((1 : ℝ) / (2 * 1)) ≤ Real.exp t :=
      hle1.trans (by linarith [Real.add_one_le_exp t])
    rw [Real.exp_neg, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h2
  have hFlip : ∀ t ≥ 0, ∀ x y : ℝ,
      ‖S.realOperator t (x ^ 4 - y ^ 4)‖ ≤
        4 * (1 + t) ^ (-(((1 : ℕ) : ℝ) / (2 * 1))) *
          (‖x‖ ^ ((4 : ℝ) - 1) + ‖y‖ ^ ((4 : ℝ) - 1)) * ‖x - y‖ := fun t ht x y ↦ by
    rw [hS_apply t ht, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcub : |x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3| ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
      have ha := abs_add_le (x ^ 3 + x ^ 2 * y + x * y ^ 2) (y ^ 3)
      have hb := abs_add_le (x ^ 3 + x ^ 2 * y) (x * y ^ 2)
      have hc := abs_add_le (x ^ 3) (x ^ 2 * y)
      simp only [abs_pow, abs_mul] at ha hb hc
      have hsq : 0 ≤ (|x| - |y|) ^ 2 * (|x| + |y|) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg x) (abs_nonneg y))
      nlinarith [pow_nonneg (abs_nonneg x) 3, pow_nonneg (abs_nonneg y) 3]
    have hpow3 : ∀ z : ℝ, ‖z‖ ^ ((4 : ℝ) - 1) = |z| ^ 3 := fun z ↦ by
      rw [Real.norm_eq_abs, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow3 x, hpow3 y, Real.norm_eq_abs,
      show x ^ 4 - y ^ 4 = (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) * (x - y) by ring, abs_mul,
      show (((1 : ℕ) : ℝ) / (2 * 1)) = (1 : ℝ) / (2 * 1) by norm_num]
    calc Real.exp (-t) * (|x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3| * |x - y|)
        ≤ (1 + t) ^ (-((1 : ℝ) / (2 * 1))) * ((4 * (|x| ^ 3 + |y| ^ 3)) * |x - y|) :=
          mul_le_mul (hexp_decay t ht) (mul_le_mul_of_nonneg_right hcub (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg (by linarith) _)
      _ = 4 * (1 + t) ^ (-((1 : ℝ) / (2 * 1))) * (|x| ^ 3 + |y| ^ 3) * |x - y| := by ring
  obtain ⟨ε₀, hε₀_pos, hsol⟩ := exists_global_dispersive_mild_solution S
    (F := fun x : ℝ ↦ x ^ 4) (m := 1) (α := 1) (p := 4) (L_F := 4)
    Nat.zero_lt_one zero_lt_one (by rw [fujitaExponent_one_one]; norm_num) (by norm_num)
    (by norm_num) hFlip
  obtain ⟨u, hu_cont, hu_eq, hu_bound⟩ := hsol (u₀ := ε₀) (ε := ε₀) hε₀_pos le_rfl (fun t ht ↦ by
    rw [hS_apply t ht, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hε₀_pos, mul_comm]
    simpa using mul_le_mul_of_nonneg_left (hexp_decay t ht) hε₀_pos.le)
  refine ⟨S, ε₀, u, hε₀_pos.ne', hu_cont, hu_eq, fun t ht ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_of_pos hε₀_pos] using hu_bound t ht

end Witnesses

end FractionalEvolution

end
