module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ornstein–Uhlenbeck Transition Lévy Triplets and Markov Kernels

Constructs the analytical Ornstein–Uhlenbeck transition Lévy triplets, innovation probability
measures, and Markov transition kernels on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) associated
with an arbitrary infinitely divisible background driving law $\mu$, together with their
characteristic functions and the Chapman–Kolmogorov semigroup identity:

1. **Transition Lévy triplet** (`levyOUTransitionTriplet`,
   `levyKhintchineExponent_levyOUTransitionTriplet`): integrates the dilated triplet
   $s \mapsto (e^{-\lambda s})_* \tau$ over $[0, t]$, yielding
   $\Psi_{\tau_{\lambda, t}}(z) = \int_0^t \Psi_\tau(e^{-\lambda s} z)\,ds$.
2. **Ornstein–Uhlenbeck innovation law** (`levyOUInnovationMeasure`,
   `charFun_levyOUInnovationMeasure`): infinitely divisible probability measure with Fourier
   transform $\exp\bigl(\int_0^t \psi_\mu(e^{-\lambda s} z)\,ds\bigr)$.
3. **Ornstein–Uhlenbeck Markov transition kernel** (`levyOUTransitionKernel`,
   `bind_levyOUTransitionKernel`, `charFun_levyOUTransitionKernel`, `levyOUTransitionKernel_add`):
   Markov kernel sending $y \in \mathbb{R}^d$ to the pushforward of `levyOUInnovationMeasure` under
   $w \mapsto e^{-\lambda t} y + w$, satisfying $\kappa_{s + t} = \kappa_t \circ \kappa_s$.

## Main declarations

* `ProbabilityTheory.levyOUTransitionTriplet`: horizon-$t$ Ornstein–Uhlenbeck transition triplet.
* `ProbabilityTheory.levyKhintchineExponent_levyOUTransitionTriplet`: integral formula for
  `levyKhintchineExponent (levyOUTransitionTriplet lam τ t) z`.
* `ProbabilityTheory.levyOUInnovationMeasure`: horizon-$t$ innovation probability measure.
* `ProbabilityTheory.charFun_levyOUInnovationMeasure`: characteristic function of
  `levyOUInnovationMeasure`.
* `ProbabilityTheory.levyOUTransitionKernel`: Ornstein–Uhlenbeck Markov transition kernel.
* `ProbabilityTheory.bind_levyOUTransitionKernel`: one-step evolution formula
  $\rho \kappa_t = (e^{-\lambda t})_* \rho \ast \eta_t$ for finite measures $\rho$.
* `ProbabilityTheory.charFun_levyOUTransitionKernel`: transition characteristic function.
* `ProbabilityTheory.levyOUTransitionKernel_add`: Chapman–Kolmogorov semigroup identity.

## References

* Michael Grabchak, Piergiacomo Sabino, *Efficient Simulation of $p$-Tempered $\alpha$-Stable OU
  Processes*, arXiv:2203.00635 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Transition `LevyTriplet`, innovation law, and Markov transition kernel -/

section TransitionTripletAndKernel

variable {d : ℕ}

private lemma levyKhintchineExponent_mapLinear_smul_id (τ : LevyTriplet d) (c : ℝ) (z : Euc d) :
    levyKhintchineExponent (τ.mapLinear (c • LinearMap.id)) z =
      levyKhintchineExponent τ (c • z) := by
  rw [levyKhintchineExponent_mapLinear]; congr 1; ext i
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

private lemma isLevyMeasure_ouTransition {lam t : ℝ} (hlam : 0 < lam)
    (ν : Measure (Euc d)) (hν : IsLevyMeasure ν) :
    IsLevyMeasure (((volume.restrict (Ioo 0 t)).prod ν).map
      (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2)) := by
  have := hν.sigmaFinite
  have hm : Measurable (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply hm isClosed_singleton.measurableSet,
      show (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2) ⁻¹' {0} =
        univ ×ˢ {0} by ext ⟨s, y⟩; simp [Real.exp_ne_zero],
      Measure.prod_prod, hν.measure_singleton_zero, mul_zero]
  · rw [lintegral_map (by fun_prop) hm, lintegral_prod _ (by fun_prop)]
    have hle : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        (∫⁻ y, ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) ∂ν) ≤
          ∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂ν := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun s hs ↦ lintegral_mono fun y ↦
        ENNReal.ofReal_le_ofReal <| min_le_min (by
          have hexp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
          have : Real.exp (-lam * s) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-lam * s)]
          nlinarith [sq_nonneg ‖y‖]) le_rfl
    calc _ ≤ ∫⁻ _, (∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂ν) ∂volume.restrict (Ioo 0 t) :=
            lintegral_mono_ae hle
      _ < ⊤ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          exact ENNReal.mul_lt_top hν.2 ENNReal.ofReal_lt_top

private lemma norm_ouDrift_integrand_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) (y : Euc d) :
    ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
      (Real.exp (-lam * s) • y)‖ ≤ 2 * min 1 (‖y‖ ^ 2) := by
  set c := Real.exp (-lam * s)
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 < 1 + ‖c • y‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hcy : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc0.le]
  have hdiff_nonneg : 0 ≤ 1 / (1 + ‖c • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2) := by
    rw [sub_nonneg]; refine one_div_le_one_div_of_le h1 ?_
    rw [hcy, mul_pow]; have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖y‖]
  rw [norm_smul, Real.norm_of_nonneg hdiff_nonneg, hcy]
  have h1' : 0 < 1 + (c * ‖y‖) ^ 2 := by positivity
  by_cases hy : ‖y‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg y])]
    have hrew : (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖) =
        (1 - c ^ 2) * ‖y‖ ^ 2 * (c * ‖y‖) / ((1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2)) := by
      field_simp [h1'.ne', h2.ne']; ring
    rw [hrew, div_le_iff₀ (mul_pos h1' h2)]
    have hcy1 : c * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have h1c2 : 1 - c ^ 2 ≤ 1 := by nlinarith
    calc (1 - c ^ 2) * ‖y‖ ^ 2 * (c * ‖y‖)
        ≤ 1 * ‖y‖ ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h1c2 (sq_nonneg _)) hcy1
          (by positivity) (by nlinarith)
      _ ≤ 2 * ‖y‖ ^ 2 * ((1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2)) := by
          have : 1 ≤ (1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2) := by
            nlinarith [sq_nonneg (c * ‖y‖), sq_nonneg ‖y‖]
          nlinarith [sq_nonneg ‖y‖]
  · rw [min_eq_left (by nlinarith [not_le.mp hy]), mul_one]
    calc (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖)
        ≤ (1 / (1 + (c * ‖y‖) ^ 2)) * (c * ‖y‖) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ h1']; nlinarith [sq_nonneg (c * ‖y‖ - 1)]

/-- Transition Lévy triplet at horizon `t` for the Ornstein–Uhlenbeck process with damping `lam`
and background triplet `τ` (for `0 < lam` and `0 < t`; defaults to the zero triplet otherwise). -/
def levyOUTransitionTriplet (lam : ℝ) (τ : LevyTriplet d) (t : ℝ) : LevyTriplet d := by
  classical
  exact if h : 0 < lam ∧ 0 < t then
    { drift := ∫ s in (0 : ℝ)..t, (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift
      cov := (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s)) • τ.cov
      cov_posSemidef := τ.cov_posSemidef.smul
        (intervalIntegral.integral_nonneg h.2.le fun _ _ ↦ (Real.exp_pos _).le)
      levyMeasure := ((volume.restrict (Ioo 0 t)).prod τ.levyMeasure).map
        (fun p ↦ Real.exp (-lam * p.1) • p.2)
      isLevyMeasure := isLevyMeasure_ouTransition h.1 τ.levyMeasure τ.isLevyMeasure }
  else LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero

theorem levyOUTransitionTriplet_of_not_pos {lam : ℝ} (τ : LevyTriplet d) {t : ℝ}
    (h : ¬ (0 < lam ∧ 0 < t)) :
    levyOUTransitionTriplet lam τ t = LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero := by
  classical simp [levyOUTransitionTriplet, h]

theorem levyOUTransitionTriplet_drift_of_pos {lam : ℝ} (hlam : 0 < lam) (τ : LevyTriplet d)
    {t : ℝ} (ht : 0 < t) :
    (levyOUTransitionTriplet lam τ t).drift =
      ∫ s in (0 : ℝ)..t, (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift := by
  classical simp [levyOUTransitionTriplet, hlam, ht]

theorem levyOUTransitionTriplet_cov_of_pos {lam : ℝ} (hlam : 0 < lam) (τ : LevyTriplet d)
    {t : ℝ} (ht : 0 < t) :
    (levyOUTransitionTriplet lam τ t).cov =
      (∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s)) • τ.cov := by
  classical simp [levyOUTransitionTriplet, hlam, ht]

theorem levyOUTransitionTriplet_levyMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) (τ : LevyTriplet d)
    {t : ℝ} (ht : 0 < t) :
    (levyOUTransitionTriplet lam τ t).levyMeasure =
      ((volume.restrict (Ioo 0 t)).prod τ.levyMeasure).map
        (fun p ↦ Real.exp (-lam * p.1) • p.2) := by
  classical simp [levyOUTransitionTriplet, hlam, ht]

private lemma continuous_levyKhintchineKernel_aux (z : Euc d) :
    Continuous (levyKhintchineKernel z) := by
  rw [show levyKhintchineKernel z = fun y ↦ Complex.exp ((⟪y, z⟫ : ℂ) * Complex.I) - 1 -
      (((⟪y, z⟫ / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) from funext (levyKhintchineKernel_def z)]
  fun_prop (disch := intro y; exact (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')

/-- Characteristic exponent of `levyOUTransitionTriplet`:
$\Psi_{\tau_t}(z) = \int_0^t \Psi_\tau(e^{-\lambda s} z)\,ds$ for $\lambda > 0$ and $t \ge 0$. -/
theorem levyKhintchineExponent_levyOUTransitionTriplet {lam : ℝ} (hlam : 0 < lam)
    (τ : LevyTriplet d) {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (levyOUTransitionTriplet lam τ t) z =
      ∫ s in (0 : ℝ)..t, levyKhintchineExponent τ (Real.exp (-lam * s) • z) := by
  rcases ht.eq_or_lt with rfl | htp
  · rw [levyOUTransitionTriplet_of_not_pos τ (by simp), levyKhintchineExponent_gaussian]; simp
  · have := τ.isLevyMeasure.sigmaFinite
    let g_drift : ℝ × Euc d → Euc d := fun p ↦
      (1 / (1 + ‖Real.exp (-lam * p.1) • p.2‖ ^ 2) - 1 / (1 + ‖p.2‖ ^ 2)) •
        (Real.exp (-lam * p.1) • p.2)
    have hg_cont : Continuous g_drift := by
      have h1 : Continuous (fun p : ℝ × Euc d ↦ 1 + ‖Real.exp (-lam * p.1) • p.2‖ ^ 2) := by
        fun_prop
      have h2 : Continuous (fun p : ℝ × Euc d ↦ 1 + ‖p.2‖ ^ 2) := by fun_prop
      exact ((continuous_const.div h1 fun p ↦ ne_of_gt (by positivity)).sub
        (continuous_const.div h2 fun p ↦ ne_of_gt (by positivity))).smul (by fun_prop)
    have hg_prod : Integrable g_drift ((volume.restrict (Ioc 0 t)).prod τ.levyMeasure) := by
      rw [integrable_prod_iff hg_cont.aestronglyMeasurable]
      have hae_s : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 ≤ s :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hs.1.le)
      refine ⟨?_, ?_⟩
      · filter_upwards [hae_s] with s hs
        exact (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul 2).mono'
          (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ norm_ouDrift_integrand_le hlam hs y)
      · refine (integrableOn_const (s := Ioc 0 t)
          (C := ∫ y, 2 * min 1 (‖y‖ ^ 2) ∂τ.levyMeasure) (by simp)).mono'
          hg_cont.norm.aestronglyMeasurable.integral_prod_right' ?_
        filter_upwards [hae_s] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact integral_mono ((τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul 2).mono'
          (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ norm_ouDrift_integrand_le hlam hs y)).norm
          (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul 2)
          (fun y ↦ norm_ouDrift_integrand_le hlam hs y)
    have hi_drift : IntervalIntegrable
        (fun s ↦ (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift) volume 0 t := by
      have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) • τ.drift) volume 0 t :=
        ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * s)).smul
          continuous_const).intervalIntegrable 0 t
      have hi2 : IntervalIntegrable (fun s ↦ ∫ y, g_drift (s, y) ∂τ.levyMeasure) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htp.le).mpr hg_prod.integral_prod_left
      exact (hi1.add hi2).congr fun s _ ↦ by simp [LevyTriplet.mapLinear_drift, g_drift]
    have hinner_drift : ⟪∫ s in (0 : ℝ)..t,
        (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ =
        ∫ s in (0 : ℝ)..t, ⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ (E := Euc d) z).intervalIntegral_comp_comm hi_drift).symm
    let g_jump : ℝ × Euc d → ℂ := fun p ↦ levyKhintchineKernel z (Real.exp (-lam * p.1) • p.2)
    have hker : Continuous (levyKhintchineKernel z) := continuous_levyKhintchineKernel_aux z
    have hgj_cont : Continuous g_jump :=
      hker.comp ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).smul continuous_snd)
    have hgj_bound : ∀ {s : ℝ}, 0 ≤ s → ∀ y,
        ‖g_jump (s, y)‖ ≤ (2 + ‖z‖ + 3 * ‖z‖ ^ 2) * min 1 (‖y‖ ^ 2) := fun {s} hs y ↦ by
      refine (norm_levyKhintchineKernel_le z _).trans
        (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by positivity))
      have hexp : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have : Real.exp (-lam * s) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-lam * s)]
      nlinarith [sq_nonneg ‖y‖]
    have hgj_prod : Integrable g_jump ((volume.restrict (Ioo 0 t)).prod τ.levyMeasure) := by
      rw [integrable_prod_iff hgj_cont.aestronglyMeasurable]
      have hae_s : ∀ᵐ s ∂volume.restrict (Ioo 0 t), 0 ≤ s :=
        (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ hs ↦ hs.1.le)
      set C := 2 + ‖z‖ + 3 * ‖z‖ ^ 2
      refine ⟨?_, ?_⟩
      · filter_upwards [hae_s] with s hs
        exact (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul C).mono'
          (hgj_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ (hgj_bound hs))
      · refine (integrableOn_const (s := Ioo 0 t)
          (C := ∫ y, C * min 1 (‖y‖ ^ 2) ∂τ.levyMeasure) (by simp)).mono'
          hgj_cont.norm.aestronglyMeasurable.integral_prod_right' ?_
        filter_upwards [hae_s] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact integral_mono ((τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul C).mono'
          (hgj_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ (hgj_bound hs))).norm
          (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul C) (hgj_bound hs)
    have hmap_jump : ∀ s : ℝ,
        (∫ y, levyKhintchineKernel z y
          ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure) =
          ∫ y, g_jump (s, y) ∂τ.levyMeasure := fun s ↦ by
      set L_s : Euc d →ₗ[ℝ] Euc d := Real.exp (-lam * s) • LinearMap.id
      have hLm : Measurable L_s := L_s.continuous_of_finiteDimensional.measurable
      have hrest : ((τ.levyMeasure.map L_s).restrict {(0 : Euc d)}ᶜ) = τ.levyMeasure.map L_s := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff, show {a : Euc d | a ∉ ({0} : Set _)ᶜ} = {0} by ext; simp,
          Measure.map_apply hLm isClosed_singleton.measurableSet,
          show L_s ⁻¹' {0} = {0} by ext y; simp [L_s, Real.exp_ne_zero],
          τ.isLevyMeasure.measure_singleton_zero]
      rw [LevyTriplet.mapLinear_levyMeasure, hrest,
        integral_map hLm.aemeasurable hker.aestronglyMeasurable]; rfl
    have hi_jump : IntervalIntegrable
        (fun s ↦ ∫ y, levyKhintchineKernel z y
          ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure) volume 0 t := by
      simp_rw [hmap_jump]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htp.le, IntegrableOn,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hgj_prod.integral_prod_left
    have hjump_eq : (∫ y, levyKhintchineKernel z y
        ∂(levyOUTransitionTriplet lam τ t).levyMeasure) =
        ∫ s in (0 : ℝ)..t, ∫ y, levyKhintchineKernel z y
          ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure := by
      rw [levyOUTransitionTriplet_levyMeasure_of_pos hlam τ htp,
        integral_map (by fun_prop) hker.aestronglyMeasurable, integral_prod _ hgj_prod,
        intervalIntegral.integral_of_le htp.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      simp_rw [hmap_jump]
    have hcov_s : ∀ s : ℝ, z.ofLp ⬝ᵥ
        (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp =
        Real.exp (-2 * lam * s) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) := fun s ↦ by
      have hmat : (Matrix.of fun i j : Fin d ↦
          (Real.exp (-lam * s) • (LinearMap.id : Euc d →ₗ[ℝ] Euc d))
            (EuclideanSpace.single j (1 : ℝ)) i) =
          Real.exp (-lam * s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j; simp [EuclideanSpace.single, Matrix.one_apply]
      rw [LevyTriplet.mapLinear_cov, hmat, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← Real.exp_add, show -lam * s + -lam * s = -2 * lam * s by ring,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hi_dr_c : IntervalIntegrable
        (fun s ↦ ((⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ : ℂ) *
          Complex.I)) volume 0 t := by
      rw [intervalIntegrable_iff] at hi_drift ⊢
      have hi_in : Integrable
          (fun s ↦ ⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫)
          (volume.restrict (uIoc 0 t)) := by
        simpa [innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ (E := Euc d) z).integrable_comp hi_drift
      exact hi_in.ofReal.mul_const Complex.I
    have hi_cov_c : IntervalIntegrable
        (fun s ↦ ((((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ
          (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp) : ℝ) : ℂ)))
        volume 0 t := by
      simp_rw [hcov_s]; exact (by fun_prop : Continuous _).intervalIntegrable 0 t
    rw [levyKhintchineExponent_def, levyOUTransitionTriplet_drift_of_pos hlam τ htp,
      levyOUTransitionTriplet_cov_of_pos hlam τ htp, hinner_drift, hjump_eq,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : (((∫ s in (0 : ℝ)..t,
        ⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ : ℝ) : ℂ) * Complex.I) =
        ∫ s in (0 : ℝ)..t,
          (⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ : ℂ) * Complex.I := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    have h2 : (((1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..t, Real.exp (-2 * lam * s)) *
        (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp)) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..t,
          (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ
            (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp) : ℝ) : ℂ) := by
      simp_rw [hcov_s]
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (∫ s in (0 : ℝ)..t, _), mul_assoc,
        ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun s _ ↦ by push_cast; ring
    rw [h1, h2, ← intervalIntegral.integral_sub hi_dr_c hi_cov_c,
      ← intervalIntegral.integral_add (hi_dr_c.sub hi_cov_c) hi_jump]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← levyKhintchineExponent_def, levyKhintchineExponent_mapLinear_smul_id]

/-- Innovation probability measure at horizon `t` associated with damping `lam` and unit-time
driving distribution `μ` (equal to the time-1 law of `levyOUTransitionTriplet` when `μ` is
infinitely divisible, and `Measure.dirac 0` otherwise). -/
def levyOUInnovationMeasure (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if hμ : IsInfinitelyDivisible μ then
    levyKhintchineSemigroup
      (levyOUTransitionTriplet lam (LevyTriplet.ofInfinitelyDivisible hμ) t) 1
  else Measure.dirac 0

/-- Defining equation for `ProbabilityTheory.levyOUInnovationMeasure`. -/
theorem levyOUInnovationMeasure_def (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    levyOUInnovationMeasure lam μ t =
      (by
        classical
        exact if hμ : IsInfinitelyDivisible μ then
          levyKhintchineSemigroup
            (levyOUTransitionTriplet lam (LevyTriplet.ofInfinitelyDivisible hμ) t) 1
        else Measure.dirac 0) := by
  rfl

theorem levyOUInnovationMeasure_of_isInfinitelyDivisible (lam : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) (t : ℝ) :
    levyOUInnovationMeasure lam μ t =
      levyKhintchineSemigroup
        (levyOUTransitionTriplet lam (LevyTriplet.ofInfinitelyDivisible hμ) t) 1 := by
  rw [levyOUInnovationMeasure_def]; classical exact dite_eq_left_of_eq_true (eq_true hμ)

theorem levyOUInnovationMeasure_of_not_isInfinitelyDivisible (lam : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : ¬ IsInfinitelyDivisible μ) (t : ℝ) :
    levyOUInnovationMeasure lam μ t = Measure.dirac 0 := by
  rw [levyOUInnovationMeasure_def]; classical exact dite_eq_right_of_eq_false (eq_false hμ)

/-- `levyOUInnovationMeasure` is always a probability measure. -/
instance isProbabilityMeasure_levyOUInnovationMeasure (lam : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    IsProbabilityMeasure (levyOUInnovationMeasure lam μ t) := by
  by_cases hμ : IsInfinitelyDivisible μ
  · rw [levyOUInnovationMeasure_of_isInfinitelyDivisible lam hμ t]; infer_instance
  · rw [levyOUInnovationMeasure_of_not_isInfinitelyDivisible lam hμ t]; infer_instance

/-- Every `levyOUInnovationMeasure` is infinitely divisible. -/
theorem isInfinitelyDivisible_levyOUInnovationMeasure (lam : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    IsInfinitelyDivisible (levyOUInnovationMeasure lam μ t) := by
  by_cases hμ : IsInfinitelyDivisible μ
  · rw [levyOUInnovationMeasure_of_isInfinitelyDivisible lam hμ t]
    exact isInfinitelyDivisible_levyKhintchineSemigroup _ 1
  · rw [levyOUInnovationMeasure_of_not_isInfinitelyDivisible lam hμ t]
    exact isInfinitelyDivisible_dirac_zero

/-- Characteristic function of `levyOUInnovationMeasure`:
$\widehat{\nu_t}(z) = \exp\bigl(\int_0^t \psi_\mu(e^{-\lambda s} z)\,ds\bigr)$ for $\lambda > 0$
and $t \ge 0$. -/
theorem charFun_levyOUInnovationMeasure {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    charFun (levyOUInnovationMeasure lam μ t) z =
      Complex.exp (∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • z)) := by
  rw [levyOUInnovationMeasure_of_isInfinitelyDivisible lam hμ t, charFun_levyKhintchineSemigroup]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul,
    levyKhintchineExponent_levyOUTransitionTriplet hlam _ ht,
    levyKhintchineExponent_ofInfinitelyDivisible hμ]

/-- Markov transition kernel of the Ornstein–Uhlenbeck process on $\mathbb{R}^d$ with damping
`lam` and unit-time driving law `μ`, sending `y` to the law of `exp (-lam * t) • y + W_t`. -/
def levyOUTransitionKernel (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (levyOUInnovationMeasure lam μ t)).map
    (fun p ↦ Real.exp (-lam * t) • p.1 + p.2)

/-- Defining equation for `ProbabilityTheory.levyOUTransitionKernel`. -/
theorem levyOUTransitionKernel_def (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    levyOUTransitionKernel lam μ t =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (levyOUInnovationMeasure lam μ t)).map
        (fun p ↦ Real.exp (-lam * t) • p.1 + p.2) := by
  rfl

/-- `levyOUTransitionKernel` is a Markov kernel. -/
instance isMarkovKernel_levyOUTransitionKernel (lam : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    IsMarkovKernel (levyOUTransitionKernel lam μ t) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp, grind =]
theorem levyOUTransitionKernel_apply (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    levyOUTransitionKernel lam μ t y =
      (levyOUInnovationMeasure lam μ t).map (fun w ↦ Real.exp (-lam * t) • y + w) := by
  rw [levyOUTransitionKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- One-step evolution of a finite measure `ρ` along `levyOUTransitionKernel lam μ t`:
`ρ.bind (levyOUTransitionKernel lam μ t)` equals `(ρ.map (exp (-lam * t) • ·)) ∗ η_t`. -/
theorem bind_levyOUTransitionKernel (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    ρ.bind (levyOUTransitionKernel lam μ t) =
      (ρ.map (Real.exp (-lam * t) • ·)) ∗ levyOUInnovationMeasure lam μ t := by
  have hm_smul : Measurable (fun y : Euc d ↦ Real.exp (-lam * t) • y) := by fun_prop
  have : IsFiniteMeasure (ρ.map (Real.exp (-lam * t) • ·)) :=
    ⟨by rw [Measure.map_apply hm_smul .univ]; exact measure_lt_top ρ _⟩
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), ← lintegral_indicator_one hA,
    Measure.lintegral_conv (measurable_one.indicator hA), lintegral_map (by fun_prop) hm_smul]
  refine lintegral_congr fun y ↦ ?_
  rw [levyOUTransitionKernel_apply, Measure.map_apply (by fun_prop) hA,
    ← lintegral_indicator_one (by measurability)]
  rfl

/-- Characteristic function of the transition law `levyOUTransitionKernel lam μ t y`:
$\exp\bigl(i\langle e^{-\lambda t} y, z\rangle + \int_0^t \psi_\mu(e^{-\lambda s} z)\,ds\bigr)$. -/
theorem charFun_levyOUTransitionKernel {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) {t : ℝ} (ht : 0 ≤ t)
    (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (levyOUTransitionKernel lam μ t y) z =
      Complex.exp ((⟪Real.exp (-lam * t) • y, z⟫ : ℂ) * Complex.I +
        ∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • z)) := by
  rw [levyOUTransitionKernel_apply,
    show (fun w : Euc d ↦ Real.exp (-lam * t) • y + w) = (Real.exp (-lam * t) • y + ·) from rfl,
    charFun_map_const_add, charFun_levyOUInnovationMeasure hlam hμ ht, ← Complex.exp_add, add_comm]

/-- Chapman–Kolmogorov semigroup identity for `levyOUTransitionKernel`:
`κ (s + t) = κ t ∘ₖ κ s` for `0 < lam`, `0 ≤ s`, `0 ≤ t`, and infinitely divisible `μ`. -/
theorem levyOUTransitionKernel_add {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    levyOUTransitionKernel lam μ (s + t) =
      levyOUTransitionKernel lam μ t ∘ₖ levyOUTransitionKernel lam μ s := by
  ext y : 1
  rw [Kernel.comp_apply]
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rw [bind_levyOUTransitionKernel, charFun_conv, charFun_map_smul,
    charFun_levyOUTransitionKernel hlam hμ (add_nonneg hs ht),
    charFun_levyOUTransitionKernel hlam hμ hs,
    charFun_levyOUInnovationMeasure hlam hμ ht, ← Complex.exp_add]
  congr 1
  have hinner : ⟪Real.exp (-lam * (s + t)) • y, z⟫ =
      ⟪Real.exp (-lam * s) • y, Real.exp (-lam * t) • z⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      ← Real.exp_add]; congr 2; ring
  have hint_s : (∫ u in (0 : ℝ)..s,
      hμ.logCharFun (Real.exp (-lam * u) • (Real.exp (-lam * t) • z))) =
      ∫ u in t..(s + t), hμ.logCharFun (Real.exp (-lam * u) • z) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ hμ.logCharFun (Real.exp (-lam * u) • z)) t (a := 0) (b := s)
    rw [zero_add] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [smul_smul, ← Real.exp_add]; congr 3; ring
  have hcont_ψ : Continuous (fun u : ℝ ↦ hμ.logCharFun (Real.exp (-lam * u) • z)) :=
    hμ.continuous_logCharFun.comp ((by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).smul
      continuous_const)
  rw [hinner, hint_s, add_assoc, add_comm (∫ u in t..(s + t), _),
    intervalIntegral.integral_add_adjacent_intervals (hcont_ψ.intervalIntegrable 0 t)
      (hcont_ψ.intervalIntegrable t (s + t))]

end TransitionTripletAndKernel

end ProbabilityTheory
