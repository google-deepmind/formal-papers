module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Theorem
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complete Monotonicity of Mittag-Leffler Functions

Establishes the complete monotonicity theory for the real one- and two-parameter Mittag-Leffler
functions $E_\alpha$ and $E_{\alpha, \beta}$ on the negative real half-line, following Pollard
(1948), Schneider (1996), and Mainardi (2000):

1. **Higher derivatives at the origin**: for $\alpha > 0$, $\beta \in \mathbb{R}$, and
   $n \in \mathbb{N}$,
   $$E_{\alpha, \beta}^{(n)}(0) = \frac{n!}{\Gamma(\alpha n + \beta)}.$$
2. **Schneider's complete monotonicity characterization**: for $\alpha > 0$ and $\beta > 0$,
   the function $x \mapsto E_{\alpha, \beta}(-x)$ is completely monotone on $[0, \infty)$ if and
   only if $\alpha \le 1$ and $\alpha \le \beta$. In particular (Pollard's theorem),
   $x \mapsto E_\alpha(-x)$ is completely monotone on $[0, \infty)$ if and only if
   $0 < \alpha \le 1$.
3. **Mainardi's complete monotonicity for fractional relaxation kernels**: for $0 < \alpha \le 1$
   and $\alpha \le \beta$, composing $x \mapsto E_{\alpha, \beta}(-x)$ with the Bernstein function
   $t \mapsto t^\alpha$ shows that $t \mapsto E_{\alpha, \beta}(-t^\alpha)$ (and in particular
   $t \mapsto E_\alpha(-t^\alpha)$) is continuous on $[0, \infty)$ and completely monotone on
   $(0, \infty)$, with alternating derivative signs
   $(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}t^n} E_\alpha(-t^\alpha) \ge 0$ for all $t > 0$.
4. **Concrete positive and sharpness witnesses**: explicit verification at $(\alpha, \beta) =
   (1, 1)$, refutation at $(2, 1)$ and $(1, 1 / 2)$, and the $\alpha = 3$ boundary kernel
   evaluation showing the failure of the cosine integral representation beyond $\alpha = 2$.

## Main declarations

* `Real.iteratedDeriv_mittagLeffler_zero`: exact value $n! / \Gamma(\alpha n + \beta)$ of the
  $n$-th derivative of $E_{\alpha, \beta}$ at $0$.
* `Real.isCompletelyMonotone_mittagLeffler_neg_of_le`: sufficiency of $0 < \alpha \le 1$ and
  $\alpha \le \beta$ for complete monotonicity of $x \mapsto E_{\alpha, \beta}(-x)$.
* `Real.isCompletelyMonotone_mittagLeffler_neg_iff`: Schneider's iff characterization for
  $x \mapsto E_{\alpha, \beta}(-x)$ with $\alpha, \beta > 0$.
* `Real.isCompletelyMonotone_mittagLefflerOne_neg_iff`: Pollard's iff characterization for
  $x \mapsto E_\alpha(-x)$ with $\alpha > 0$.
* `Real.isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg_rpow`,
  `Real.isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg_rpow`,
  `Real.neg_one_pow_mul_iteratedDeriv_mittagLefflerOne_neg_rpow_nonneg`: Mainardi's complete
  monotonicity and alternating derivative signs for $t \mapsto E_{\alpha, \beta}(-t^\alpha)$ and
  $t \mapsto E_\alpha(-t^\alpha)$.
* `Real.isCompletelyMonotone_mittagLeffler_one_one_neg`,
  `Real.not_isCompletelyMonotone_mittagLeffler_two_one_neg`,
  `Real.not_isCompletelyMonotone_mittagLeffler_one_half_neg`,
  `Real.integral_mittagLeffler_kernel_three_zero`: concrete positive and sharpness witnesses.

## References

* H. Pollard, *The completely monotonic character of the Mittag-Leffler function $E_a(-x)$*,
  Bull. Amer. Math. Soc. 54 (1948), 1115--1116.
* W. R. Schneider, *Completely monotone generalized Mittag-Leffler functions*,
  Exposition. Math. 14 (1996), 3--16.
* F. Mainardi and R. Gorenflo, *On Mittag-Leffler-type functions in fractional evolution
  processes*, J. Comput. Appl. Math. 118 (2000), 283--299.
* Hanaa Zitane, Ali Boutoulout, Delfim F. M. Torres, *The Stability and Stabilization of
  Infinite Dimensional Caputo-Time Fractional Differential Linear Systems*, arXiv:2003.03085
  (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Real Topology

namespace Real

/-! ### Smooth Extension from `(0, ∞)` and Higher Derivatives at `0` -/

private lemma isCompletelyMonotone_of_contDiff_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hcd : ContDiff ℝ ∞ f) (hioi : TauCeti.IsCompletelyMonotoneOnIoi f) :
    TauCeti.IsCompletelyMonotone f := by
  rw [TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn]
  refine TauCeti.CompletelyMonotoneOn.of_contDiff hcd fun n x hx ↦ ?_
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hxpos
  · have hcont : Continuous (fun t : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) :=
      continuous_const.mul (hcd.continuous_iteratedDeriv n (by simp))
    have htend : Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (𝓝[>] 0)
        (𝓝 ((-1 : ℝ) ^ n * iteratedDeriv n f 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hioi.neg_one_pow_mul_iteratedDeriv_nonneg n ht)
  · exact hioi.neg_one_pow_mul_iteratedDeriv_nonneg n hxpos

private lemma iteratedDeriv_prabhakar {α : ℝ} (hα : 0 < α) (n : ℕ) (β γ x : ℝ) :
    iteratedDeriv n (prabhakar α β γ) x =
      (ascPochhammer ℝ n).eval γ * prabhakar α (α * n + β) (γ + n) x := by
  induction n generalizing β γ with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (prabhakar α β γ) = fun y : ℝ ↦ γ * prabhakar α (α + β) (γ + 1) y :=
      funext fun y ↦ (hasDerivAt_prabhakar hα β γ y).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih (α + β) (γ + 1),
      ← mul_assoc, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    congr 2 <;> push_cast <;> ring

/-- Exact $n$-th derivative of $E_{\alpha, \beta}$ at the origin: for $\alpha > 0$,
$\beta \in \mathbb{R}$, and $n \in \mathbb{N}$,
$$E_{\alpha, \beta}^{(n)}(0) = \frac{n!}{\Gamma(\alpha n + \beta)}.$$ -/
theorem iteratedDeriv_mittagLeffler_zero {α : ℝ} (hα : 0 < α) (β : ℝ) (n : ℕ) :
    iteratedDeriv n (mittagLeffler α β) 0 = (n.factorial : ℝ) / Real.Gamma (α * n + β) := by
  have hfun : mittagLeffler α β = prabhakar α β 1 :=
    funext fun y ↦ (prabhakar_one_gamma α β y).symm
  rw [hfun, iteratedDeriv_prabhakar hα n β 1 0, ascPochhammer_eval_one, prabhakar_zero,
    div_eq_mul_inv]

/-! ### Part 1: Sufficiency (Schneider's Theorem) -/

private lemma isCompletelyMonotone_mittagLeffler_self_neg {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler α α (-x)) := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · exact (TauCeti.isCompletelyMonotone_exp_neg_mul zero_le_one).congr fun x _ ↦ by
      simp [mittagLeffler_one_one]
  · let ρ : ℝ → ℝ := fun u ↦ ProbabilityTheory.stableSubDensity (2 * α) u 1
    have hρ_meas : Measurable ρ :=
      (ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
        (measurable_id.prodMk measurable_const)
    have hρ_nn : ∀ u : ℝ, 0 ≤ ρ u := fun u ↦ ProbabilityTheory.stableSubDensity_nonneg _ _ _
    have hint : ∀ ξ : ℝ, 0 < ξ → IntegrableOn (fun u : ℝ ↦ Real.exp (-ξ * u) * ρ u) (Ioi 0) := by
      intro ξ hξ
      by_contra hnot
      have hzero : ∫ u in Ioi (0 : ℝ), Real.exp (-ξ * u) * ρ u = 0 := integral_undef hnot
      rw [← mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hαlt hξ] at hzero
      exact (mittagLeffler_neg_pos hα0 hαlt.le le_rfl hξ.le).ne' hzero
    let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (ρ u))
    let μ : Measure ℝ≥0 := ν.map Real.toNNReal
    have hlint : ∀ ξ : ℝ, 0 < ξ →
        (∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(ξ * (p : ℝ)))) ∂μ) =
          ENNReal.ofReal (mittagLeffler α α (-ξ)) := fun ξ hξ ↦ by
      have hm_exp : Measurable (fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(ξ * (p : ℝ))))) :=
        (TauCeti.continuous_exp_neg_mul ξ).measurable.ennreal_ofReal
      have hm_comp :
          Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(ξ * (u.toNNReal : ℝ))))) :=
        hm_exp.comp continuous_real_toNNReal.measurable
      rw [lintegral_map hm_exp continuous_real_toNNReal.measurable]
      dsimp only [ν]
      rw [lintegral_withDensity_eq_lintegral_mul _ hρ_meas.ennreal_ofReal hm_comp]
      simp only [Pi.mul_apply]
      have hcongr : (∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (ρ u) * ENNReal.ofReal (Real.exp (-(ξ * (u.toNNReal : ℝ))))) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ξ * u) * ρ u) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [Real.coe_toNNReal u (mem_Ioi.mp hu).le, ← ENNReal.ofReal_mul (hρ_nn u), mul_comm,
          neg_mul]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint ξ hξ)
          (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hρ_nn u)),
        ← mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hαlt hξ]
    have hrep : TauCeti.RepresentsLaplaceOnIoi μ (fun ξ : ℝ ↦ mittagLeffler α α (-ξ)) := by
      refine TauCeti.representsLaplaceOnIoi_iff.mpr
        ⟨fun ξ hξ ↦ ⟨(TauCeti.continuous_exp_neg_mul ξ).aestronglyMeasurable, ?_⟩,
        fun ξ hξ ↦ ?_⟩
      · rw [HasFiniteIntegral]
        simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
        rw [hlint ξ hξ]
        exact ENNReal.ofReal_lt_top
      · let t : ℝ≥0 := ⟨ξ, hξ.le⟩
        have ht : (t : ℝ) = ξ := rfl
        rw [← ht, ← TauCeti.toReal_laplaceTransformENN μ t, TauCeti.laplaceTransformENN_apply]
        simp_rw [neg_mul]
        rw [ht, hlint ξ hξ,
          ENNReal.toReal_ofReal (mittagLeffler_neg_pos hα0 hαlt.le le_rfl hξ.le).le]
    exact isCompletelyMonotone_of_contDiff_of_isCompletelyMonotoneOnIoi
      ((contDiff_mittagLeffler hα0 α).comp contDiff_neg) hrep.isCompletelyMonotoneOnIoi

/-- Sufficiency half of Schneider's complete monotonicity theorem: for $0 < \alpha \le 1$ and
$\alpha \le \beta$, the function $x \mapsto E_{\alpha, \beta}(-x)$ is completely monotone on
$[0, \infty)$. -/
theorem isCompletelyMonotone_mittagLeffler_neg_of_le {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler α β (-x)) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact isCompletelyMonotone_mittagLeffler_self_neg hα0 hα1
  · obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplace_of_isCompletelyMonotone
      (isCompletelyMonotone_mittagLeffler_self_neg hα0 hα1)
    have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
    let w : ℝ → ℝ := fun s ↦
      (Real.Gamma (β - α))⁻¹ * ((1 - s) ^ (β - α - 1) * s ^ (α - 1))
    have hΓ : 0 < Real.Gamma (β - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hlt)
    have hw_meas : Measurable w := by fun_prop
    have hw_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (inv_nonneg.mpr hΓ.le) (mul_nonneg
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    have hw_int : IntegrableOn w (Ioo 0 1) := by
      have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ ((β - α) - 1)) (Ioo 0 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, sub_pos.mpr hlt⟩
      exact IntegrableOn.congr_fun (hbase.const_mul (Real.Gamma (β - α))⁻¹)
        (fun s _ ↦ by dsimp only [w]; ring) measurableSet_Ioo
    let βm : Measure ℝ :=
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (w s))
    have hβm_fin : IsFiniteMeasure βm := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn]
      exact ENNReal.ofReal_lt_top
    let Φ : ℝ × ℝ≥0 → ℝ≥0 := fun p ↦ Real.toNNReal (p.1 ^ α) * p.2
    have hΦ_meas : Measurable Φ :=
      ((measurable_fst.pow_const α).real_toNNReal).mul measurable_snd
    let ν : Measure ℝ≥0 := (βm.prod μ).map Φ
    have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (βm.prod μ) Φ
    have hrep : TauCeti.RepresentsLaplace ν (fun x : ℝ ↦ mittagLeffler α β (-x)) := by
      refine TauCeti.representsLaplace_iff.mpr ⟨hν_fin, fun ξ hξ ↦ ?_⟩
      let t : ℝ≥0 := ⟨ξ, hξ⟩
      have ht : (t : ℝ) = ξ := rfl
      have hm_exp :
          Measurable (fun q : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(t : ℝ) * (q : ℝ)))) := by
        fun_prop
      have hm_comp :
          Measurable (fun p : ℝ × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(t : ℝ) * (Φ p : ℝ)))) :=
        hm_exp.comp hΦ_meas
      have hprod_eq :
          TauCeti.laplaceTransformENN ν t = ENNReal.ofReal (mittagLeffler α β (-ξ)) := by
        rw [TauCeti.laplaceTransformENN_apply, lintegral_map hm_exp hΦ_meas,
          lintegral_prod _ hm_comp.aemeasurable]
        have hm_inner : Measurable (fun s : ℝ ↦
            ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(t : ℝ) * (Φ (s, u) : ℝ))) ∂μ) :=
          hm_comp.lintegral_prod_right'
        dsimp only [βm]
        rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas.ennreal_ofReal hm_inner]
        simp only [Pi.mul_apply]
        have hcongr : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (w s) *
              ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(t : ℝ) * (Φ (s, u) : ℝ))) ∂μ) =
            ∫⁻ s in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (w s * mittagLeffler α α (-ξ * s ^ α)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hsα : 0 ≤ s ^ α := Real.rpow_nonneg hs.1.le α
          let ts : ℝ≥0 := ⟨ξ * s ^ α, mul_nonneg hξ hsα⟩
          have hts : (ts : ℝ) = ξ * s ^ α := rfl
          have hinner :
              (∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(t : ℝ) * (Φ (s, u) : ℝ))) ∂μ) =
                TauCeti.laplaceTransformENN μ ts := by
            rw [TauCeti.laplaceTransformENN_apply]
            refine lintegral_congr fun u ↦ ?_
            dsimp only [Φ]
            rw [NNReal.coe_mul, Real.coe_toNNReal _ hsα, ht, hts]
            congr 2; ring
          have hw_s : 0 ≤ w s := mul_nonneg (inv_nonneg.mpr hΓ.le) (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
          rw [hinner, hμ.laplaceTransformENN_eq ts, ← ENNReal.ofReal_mul hw_s, hts, neg_mul]
        have hprod_int : IntegrableOn (fun s : ℝ ↦ w s * mittagLeffler α α (-ξ * s ^ α))
            (Ioo 0 1) := by
          have hml_cont : Continuous (fun s : ℝ ↦ mittagLeffler α α (-ξ * s ^ α)) :=
            (contDiff_mittagLeffler hα0 α).continuous.comp
              (continuous_const.mul (Real.continuous_rpow_const hα0.le))
          refine (hw_int.const_mul (Real.Gamma α)⁻¹).mono'
            (hw_meas.aestronglyMeasurable.mul hml_cont.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsα : 0 ≤ s ^ α := Real.rpow_nonneg hs.1.le α
          have hw_s : 0 ≤ w s := mul_nonneg (inv_nonneg.mpr hΓ.le) (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
          have hml_pos : 0 < mittagLeffler α α (-(ξ * s ^ α)) :=
            mittagLeffler_neg_pos hα0 hα1 le_rfl (mul_nonneg hξ hsα)
          have hml_le : mittagLeffler α α (-(ξ * s ^ α)) ≤ (Real.Gamma α)⁻¹ :=
            mittagLeffler_neg_le_inv_Gamma hα0 hα1 le_rfl (mul_nonneg hξ hsα)
          rw [neg_mul, Real.norm_of_nonneg (mul_nonneg hw_s hml_pos.le), mul_comm (Real.Gamma α)⁻¹]
          exact mul_le_mul_of_nonneg_left hml_le hw_s
        have hprod_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun s : ℝ ↦ w s * mittagLeffler α α (-ξ * s ^ α) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hw_s : 0 ≤ w s := mul_nonneg (inv_nonneg.mpr hΓ.le) (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
          rw [neg_mul]
          exact mul_nonneg hw_s
            (mittagLeffler_neg_pos hα0 hα1 le_rfl (mul_nonneg hξ (Real.rpow_nonneg hs.1.le α))).le
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
        congr 1
        rw [mittagLeffler_eq_integral_beta hα0 hlt (-ξ),
          intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp only [w]; ring
      rw [← ht, ← TauCeti.toReal_laplaceTransformENN ν t, hprod_eq,
        ENNReal.toReal_ofReal (mittagLeffler_neg_pos hα0 hα1 hlt.le hξ).le, ht]
    exact isCompletelyMonotone_of_contDiff_of_isCompletelyMonotoneOnIoi
      ((contDiff_mittagLeffler hα0 β).comp contDiff_neg)
      hrep.isContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi

/-! ### Part 2: Necessity and Schneider's Full Characterization -/

private lemma one_le_Gamma_of_two_le {u : ℝ} (hu : 2 ≤ u) : 1 ≤ Real.Gamma u := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  rcases hu.eq_or_lt with rfl | hgt
  · exact hG2.ge
  · have hu1 : 0 < u - 1 := by linarith
    have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr (by linarith : (0 : ℝ) < u))
      (mem_Ioi.mpr one_pos) (inv_nonneg.mpr hu1.le) (div_nonneg (by linarith : 0 ≤ u - 2) hu1.le)
      (by field_simp [hu1.ne']; ring)
    have hcomb : (u - 1)⁻¹ * u + (u - 2) / (u - 1) = 2 := by field_simp [hu1.ne']; ring
    simp only [smul_eq_mul, Real.Gamma_one, mul_one] at hconv
    rw [hcomb, hG2] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hu1.le
    have hrhs : (u - 1) * ((u - 1)⁻¹ * Real.Gamma u + (u - 2) / (u - 1)) =
        Real.Gamma u + (u - 2) := by field_simp [hu1.ne']
    linarith

private lemma factorial_mul_Gamma_le_Gamma_add {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma u ≤ Real.Gamma (u + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hum : 0 < u + (m : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hum.ne', Nat.factorial_succ,
      Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by push_cast; linarith) ih (by positivity) hum.le

private lemma pow_mul_factorial_le_factorial_add (n k : ℕ) :
    (n : ℝ) ^ k * (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← add_assoc, Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul (by push_cast; linarith) ih (by positivity) (by positivity)

private lemma measure_Icc_eq_zero_of_moment_bound {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hmom : ∀ n : ℕ, (∫ p : ℝ≥0, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ) ≤
      (n.factorial : ℝ) / Real.Gamma (α * n + β))
    {ε M : ℝ≥0} (hε : 0 < ε) :
    μ (Icc ε M) = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / (α - 1))
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0; simp at hd; linarith [div_pos two_pos (sub_pos.mpr hα)]
  have hdα : (2 : ℝ) ≤ (d : ℝ) * (α - 1) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hα)).mp hd
    linarith
  have hle_half : ∀ᶠ k : ℕ in atTop, μ.real (Icc ε M) ≤ Real.exp (M : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
    have hεd_pos : (0 : ℝ) < (ε : ℝ) ^ d := pow_pos hε_pos d
    filter_upwards [eventually_ge_atTop 2,
      eventually_ge_atTop (Nat.ceil (2 / (ε : ℝ) ^ d))] with k hk2 hk_big
    let n : ℕ := d * k
    have hint_n : Integrable (fun p : ℝ≥0 ↦ (p : ℝ) ^ n * Real.exp (-(p : ℝ))) μ := by
      refine (integrable_const (n.factorial : ℝ)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p ↦ ?_)
      have hnn : 0 ≤ (p : ℝ) ^ n * Real.exp (-(p : ℝ)) :=
        mul_nonneg (pow_nonneg p.val_nonneg n) (Real.exp_pos (-(p : ℝ))).le
      rw [Real.norm_of_nonneg hnn]
      have hfac := Real.pow_div_factorial_le_exp (p : ℝ) p.val_nonneg n
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ))).mp hfac
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hlow : (ε : ℝ) ^ n * Real.exp (-(M : ℝ)) * μ.real (Icc ε M) ≤
        ∫ p : ℝ≥0, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ := by
      calc (ε : ℝ) ^ n * Real.exp (-(M : ℝ)) * μ.real (Icc ε M)
          = ∫ _ in Icc ε M, ((ε : ℝ) ^ n * Real.exp (-(M : ℝ))) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ p in Icc ε M, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint_n.integrableOn
              measurableSet_Icc fun p hp ↦ mul_le_mul (pow_le_pow_left₀ hε_pos.le hp.1 n)
                (Real.exp_le_exp.mpr (neg_le_neg hp.2)) (Real.exp_pos _).le
                    (pow_nonneg p.val_nonneg n)
        _ ≤ ∫ p : ℝ≥0, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ :=
            setIntegral_le_integral hint_n (ae_of_all _ fun p ↦
              mul_nonneg (pow_nonneg p.val_nonneg n) (Real.exp_pos _).le)
    have hu_ge : (2 : ℝ) ≤ α * (n : ℝ) + β - ((n + k : ℕ) : ℝ) := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h1 : (2 : ℝ) * (k : ℝ) ≤ (d : ℝ) * (α - 1) * (k : ℝ) := by nlinarith
      dsimp only [n]; push_cast; linarith
    have hG_ge : ((n + k).factorial : ℝ) ≤ Real.Gamma (α * (n : ℝ) + β) := by
      have hsplit : α * (n : ℝ) + β =
          (α * (n : ℝ) + β - ((n + k : ℕ) : ℝ)) + ((n + k : ℕ) : ℝ) := by ring
      rw [hsplit]
      calc ((n + k).factorial : ℝ)
          = ((n + k).factorial : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((n + k).factorial : ℝ) * Real.Gamma (α * (n : ℝ) + β - ((n + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_le_Gamma_of_two_le hu_ge) (by positivity)
        _ ≤ Real.Gamma ((α * (n : ℝ) + β - ((n + k : ℕ) : ℝ)) + ((n + k : ℕ) : ℝ)) :=
            factorial_mul_Gamma_le_Gamma_add (by linarith) (n + k)
    have hkn : (k : ℝ) ≤ (n : ℝ) := by
      have h1 : 1 * k ≤ d * k := Nat.mul_le_mul_right k hd_pos
      simpa [n] using (Nat.cast_le (α := ℝ)).mpr h1
    have hfac_ge : (k : ℝ) ^ k * (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hkn k) (by positivity)).trans
        (pow_mul_factorial_le_factorial_add n k)
    have hratio : (n.factorial : ℝ) / ((ε : ℝ) ^ n * Real.Gamma (α * (n : ℝ) + β)) ≤
        (1 / 2 : ℝ) ^ k := by
      have h2le : (2 : ℝ) ≤ (ε : ℝ) ^ d * (k : ℝ) := by
        have hk_ge : 2 / (ε : ℝ) ^ d ≤ (k : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hk_big)
        exact (div_le_iff₀ hεd_pos).mp hk_ge |>.trans_eq (mul_comm _ _)
      have hden_ge : (2 : ℝ) ^ k * (n.factorial : ℝ) ≤
          (ε : ℝ) ^ n * Real.Gamma (α * (n : ℝ) + β) := by
        have hpow_n : (ε : ℝ) ^ n = ((ε : ℝ) ^ d) ^ k := by dsimp only [n]; rw [pow_mul]
        calc (2 : ℝ) ^ k * (n.factorial : ℝ)
            ≤ ((ε : ℝ) ^ d * (k : ℝ)) ^ k * (n.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2le k) (by positivity)
          _ = (ε : ℝ) ^ n * ((k : ℝ) ^ k * (n.factorial : ℝ)) := by
              rw [hpow_n, mul_pow, mul_assoc]
          _ ≤ (ε : ℝ) ^ n * ((n + k).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hfac_ge (by positivity)
          _ ≤ (ε : ℝ) ^ n * Real.Gamma (α * (n : ℝ) + β) :=
              mul_le_mul_of_nonneg_left hG_ge (by positivity)
      rw [div_le_iff₀ (mul_pos (pow_pos hε_pos n) (Real.Gamma_pos_of_pos (by positivity))),
        one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have hcomb := hlow.trans (hmom n)
    have hstep : μ.real (Icc ε M) ≤ Real.exp (M : ℝ) *
        ((n.factorial : ℝ) / ((ε : ℝ) ^ n * Real.Gamma (α * (n : ℝ) + β))) := by
      have hpos_c : 0 < (ε : ℝ) ^ n * Real.exp (-(M : ℝ)) :=
        mul_pos (pow_pos hε_pos n) (Real.exp_pos _)
      rw [← le_div_iff₀' hpos_c] at hcomb
      refine hcomb.trans_eq ?_
      rw [Real.exp_neg]
      field_simp [(pow_pos hε_pos n).ne', (Real.exp_pos (M : ℝ)).ne']
    exact hstep.trans (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le)
  have htend : Tendsto (fun k : ℕ ↦ Real.exp (M : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_zero] using hhalf.const_mul (Real.exp (M : ℝ))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_half

private lemma le_one_of_isCompletelyMonotone_mittagLeffler_neg {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hcm : TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler α β (-x))) :
    α ≤ 1 := by
  by_contra hlt
  push Not at hlt
  let f : ℝ → ℝ := fun x ↦ mittagLeffler α β (-x)
  have hf_cd : ContDiff ℝ ∞ f := (contDiff_mittagLeffler hα β).comp contDiff_neg
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplace_of_isCompletelyMonotone hcm
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hmem_int : (1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun p : ℝ≥0 ↦ -(p : ℝ)) μ) := by
    have hsub : Ioi (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet (fun p : ℝ≥0 ↦ -(p : ℝ)) μ := by
      intro t ht
      simpa [ProbabilityTheory.integrableExpSet, mul_neg] using
        TauCeti.integrable_exp_neg_mul μ (mem_Ioi.mp ht).le
    exact interior_mono hsub (by rw [interior_Ioi]; exact mem_Ioi.mpr one_pos)
  have hmom_bound : ∀ n : ℕ,
      (∫ p : ℝ≥0, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ) ≤
        (n.factorial : ℝ) / Real.Gamma (α * n + β) := fun n ↦ by
    have hfeq : f =ᶠ[𝓝 (1 : ℝ)] TauCeti.laplaceTransform μ := by
      filter_upwards [Ici_mem_nhds one_pos] with t ht
      exact hμ.eq_laplaceTransform ht
    have hder1 : (-1 : ℝ) ^ n * iteratedDeriv n f 1 =
        ∫ p : ℝ≥0, (p : ℝ) ^ n * Real.exp (-(p : ℝ)) ∂μ := by
      rw [hfeq.iteratedDeriv_eq n, TauCeti.laplaceTransform_eq_mgf,
        ProbabilityTheory.iteratedDeriv_mgf hmem_int n, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [one_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
    have hder0 : (-1 : ℝ) ^ n * iteratedDeriv n f 0 =
        (n.factorial : ℝ) / Real.Gamma (α * n + β) := by
      dsimp only [f]
      rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul,
        neg_neg, one_pow, one_mul, iteratedDeriv_mittagLeffler_zero hα β n]
    have hanti : AntitoneOn (fun x : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f x) (Ici 0) := by
      have hcont : Continuous (fun x : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f x) :=
        continuous_const.mul (hf_cd.continuous_iteratedDeriv n (by simp))
      have hdiff : Differentiable ℝ (fun x : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f x) :=
        (hf_cd.differentiable_iteratedDeriv n (mod_cast ENat.natCast_lt_top n)).const_mul _
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn
        hdiff.differentiableOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [deriv_const_mul_field', ← iteratedDeriv_succ]
      have hpos := hcm.neg_one_pow_mul_iteratedDeriv_nonneg (n + 1) hx
      rw [pow_succ'] at hpos
      linarith
    rw [← hder1, ← hder0]
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  have hIoi_zero : μ (Ioi (0 : ℝ≥0)) = 0 := by
    have hcov : Ioi (0 : ℝ≥0) = ⋃ k : ℕ, Icc ((k + 1 : ℝ≥0)⁻¹) (k + 1 : ℝ≥0) := by
      ext p
      simp only [mem_Ioi, mem_iUnion, mem_Icc]
      constructor
      · intro hp
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt (p⁻¹ : ℝ≥0)
        obtain ⟨k₂, hk₂⟩ := exists_nat_ge p
        refine ⟨max k₁ k₂, ?_, ?_⟩
        · have h1 : (p⁻¹ : ℝ≥0) < ((max k₁ k₂ : ℕ) : ℝ≥0) + 1 :=
            lt_of_lt_of_le hk₁ (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_succ _))
          have hkpos : (0 : ℝ≥0) < ((max k₁ k₂ : ℕ) : ℝ≥0) + 1 := by positivity
          exact (inv_le_comm₀ hkpos hp).mpr h1.le
        · exact hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _))
      · rintro ⟨k, h1, _⟩
        exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) h1
    rw [hcov]
    exact measure_iUnion_null fun k ↦
      measure_Icc_eq_zero_of_moment_bound hlt hβ hmom_bound (inv_pos.mpr (by positivity))
  have hae_zero : ∀ᵐ p : ℝ≥0 ∂μ, p = 0 := by
    rw [ae_iff]
    have hset : {p : ℝ≥0 | ¬ p = 0} = Ioi (0 : ℝ≥0) := by ext p; simp [pos_iff_ne_zero]
    rwa [hset]
  have hconst : ∀ t : ℝ, 0 ≤ t → f t = f 0 := fun t ht ↦ by
    dsimp only [f]
    rw [hμ.eq_laplaceTransform ht, hμ.eq_laplaceTransform le_rfl,
      TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae_zero] with p hp
    simp [hp]
  have hd_within : derivWithin f (Ici 0) 0 = 0 := by
    have hEq : EqOn f (fun _ : ℝ ↦ f 0) (Ici 0) := fun t ht ↦ hconst t (mem_Ici.mp ht)
    rw [derivWithin_congr hEq (hconst 0 le_rfl)]
    exact (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (f 0)).derivWithin
      (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
  have hhas : HasDerivAt f (-(Real.Gamma (α + β))⁻¹) 0 := by
    have h1 := (hasDerivAt_mittagLeffler hα β (-0)).comp 0 (hasDerivAt_neg (0 : ℝ))
    simpa [f, Function.comp_def, neg_zero, prabhakar_zero] using h1
  have hd_val : derivWithin f (Ici 0) 0 = -(Real.Gamma (α + β))⁻¹ :=
    hhas.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
  rw [hd_within] at hd_val
  exact (neg_ne_zero.mpr (inv_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne')) hd_val.symm

private lemma le_of_isCompletelyMonotone_mittagLeffler_neg {α β : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hcm : TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler α β (-x))) :
    α ≤ β := by
  by_contra hlt
  push Not at hlt
  set γ : ℝ := β - α
  have hγ_neg : γ < 0 := sub_neg.mpr hlt
  have hγ1_pos : 0 < γ + 1 := by dsimp only [γ]; linarith
  have hGγ_neg : Real.Gamma γ < 0 := by
    have h1 := Real.Gamma_add_one hγ_neg.ne
    have hpos : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos hγ1_pos
    nlinarith
  set L : ℝ := -(Real.Gamma γ)⁻¹
  have hL_pos : 0 < L := neg_pos.mpr (inv_neg_iff.mpr hGγ_neg)
  obtain ⟨C, hC_pos, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα (by linarith) γ
  set x : ℝ := 2 * C / L
  have hx_pos : 0 < x := div_pos (by positivity) hL_pos
  have hshift := mul_mittagLeffler_add_left hα γ (-x)
  rw [show α + γ = β by dsimp only [γ]; ring] at hshift
  have hmul_eq : x * mittagLeffler α β (-x) = -L - mittagLeffler α γ (-x) := by
    dsimp only [L]; linarith
  have habs_lt : |mittagLeffler α γ (-x)| < L / 2 := by
    have hle := hbd x hx_pos.le
    have h1 : C / (1 + x) < C / x :=
      div_lt_div_of_pos_left hC_pos hx_pos (by linarith)
    have h2 : C / x = L / 2 := by dsimp only [x]; field_simp [hC_pos.ne', hL_pos.ne']
    linarith
  have hneg : x * mittagLeffler α β (-x) < 0 := by
    have hlow := (abs_lt.mp habs_lt).1
    linarith
  have hnn : 0 ≤ x * mittagLeffler α β (-x) :=
    mul_nonneg hx_pos.le (hcm.nonneg hx_pos.le)
  linarith

/-- **Schneider's complete monotonicity theorem**: for $\alpha > 0$ and $\beta > 0$, the function
$x \mapsto E_{\alpha, \beta}(-x)$ is completely monotone on $[0, \infty)$ if and only if
$\alpha \le 1$ and $\alpha \le \beta$. -/
theorem isCompletelyMonotone_mittagLeffler_neg_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler α β (-x)) ↔ α ≤ 1 ∧ α ≤ β := by
  refine ⟨fun hcm ↦ ?_, fun ⟨hα1, hαβ⟩ ↦ isCompletelyMonotone_mittagLeffler_neg_of_le hα hα1 hαβ⟩
  have hα1 := le_one_of_isCompletelyMonotone_mittagLeffler_neg hα hβ hcm
  exact ⟨hα1, le_of_isCompletelyMonotone_mittagLeffler_neg hα hα1 hβ hcm⟩

/-- **Pollard's complete monotonicity theorem**: for $\alpha > 0$, the one-parameter Mittag-Leffler
function $x \mapsto E_\alpha(-x)$ is completely monotone on $[0, \infty)$ if and only if
$\alpha \le 1$. -/
theorem isCompletelyMonotone_mittagLefflerOne_neg_iff {α : ℝ} (hα : 0 < α) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLefflerOne α (-x)) ↔ α ≤ 1 := by
  simp only [mittagLefflerOne_def, isCompletelyMonotone_mittagLeffler_neg_iff hα one_pos, and_self]

/-! ### Part 3: Mainardi's Complete Monotonicity for Fractional Relaxation Functions -/

/-- Two-parameter Mainardi complete monotonicity: for $0 < \alpha \le 1$ and $\alpha \le \beta$,
the function $t \mapsto E_{\alpha, \beta}(-t^\alpha)$ is continuous on $[0, \infty)$ and completely
monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg_rpow {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ mittagLeffler α β (-t ^ α)) :=
  (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (isCompletelyMonotone_mittagLeffler_neg_of_le hα0 hα1 hαβ)).comp_isBernsteinFunction
    (TauCeti.isBernsteinFunction_rpow hα0.le hα1)

/-- **Mainardi's complete monotonicity theorem**: for $0 < \alpha \le 1$, the fractional relaxation
function $t \mapsto E_\alpha(-t^\alpha)$ is continuous on $[0, \infty)$ and completely monotone on
$(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg_rpow {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ mittagLefflerOne α (-t ^ α)) :=
  isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg_rpow hα0 hα1 hα1

/-- Alternating derivative signs of Mainardi's fractional relaxation function: for
$0 < \alpha \le 1$, every $n \in \mathbb{N}$, and every $t > 0$,
$$(-1)^n \frac{\mathrm{d}^n}{\mathrm{d}t^n} E_\alpha(-t^\alpha) \ge 0.$$ -/
theorem neg_one_pow_mul_iteratedDeriv_mittagLefflerOne_neg_rpow_nonneg {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun s : ℝ ↦ mittagLefflerOne α (-s ^ α)) t :=
  (isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg_rpow hα0 hα1
    |>.isCompletelyMonotoneOnIoi).neg_one_pow_mul_iteratedDeriv_nonneg n ht

/-! ### Part 4: Concrete Positive and Sharpness Witnesses -/

/-- Concrete positive witness at $\alpha = \beta = 1$: $x \mapsto E_{1, 1}(-x) = e^{-x}$ is
completely monotone on $[0, \infty)$. -/
theorem isCompletelyMonotone_mittagLeffler_one_one_neg :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler 1 1 (-x)) :=
  isCompletelyMonotone_mittagLeffler_neg_of_le one_pos le_rfl le_rfl

/-- Concrete sharpness witness for $\alpha \le 1$: $x \mapsto E_{2, 1}(-x)$ is not completely
monotone on $[0, \infty)$. -/
theorem not_isCompletelyMonotone_mittagLeffler_two_one_neg :
    ¬ TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler 2 1 (-x)) := by
  rw [isCompletelyMonotone_mittagLeffler_neg_iff two_pos one_pos]
  norm_num

/-- Concrete sharpness witness for $\alpha \le \beta$: $x \mapsto E_{1, 1 / 2}(-x)$ is not
completely monotone on $[0, \infty)$. -/
theorem not_isCompletelyMonotone_mittagLeffler_one_half_neg :
    ¬ TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ mittagLeffler 1 (1 / 2) (-x)) := by
  rw [isCompletelyMonotone_mittagLeffler_neg_iff one_pos (by norm_num)]
  norm_num

/-- Boundary kernel evaluation at $\alpha = 3$ and $x = 0$: the formal cosine integral evaluates
to $-1/3 \neq 1 = E_3(0)$, illustrating that the cosine integral representation fails beyond
$\alpha = 2$. -/
theorem integral_mittagLeffler_kernel_three_zero :
    (2 / Real.pi) * Real.sin (Real.pi * 3 / 2) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) /
        (1 + 2 * t ^ (3 : ℝ) * Real.cos (Real.pi * 3 / 2) + t ^ (2 * (3 : ℝ))) = -(1 / 3) := by
  have hsin : Real.sin (Real.pi * 3 / 2) = -1 := by
    rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * 3 / 2) = 0 := by
    rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  rw [hsin, hcos]
  have hfun : EqOn
      (fun t : ℝ ↦ t ^ ((3 : ℝ) - 1) / (1 + 2 * t ^ (3 : ℝ) * 0 + t ^ (2 * (3 : ℝ))))
      (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [mul_zero, add_zero, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show 2 * (3 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Icc 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioc 0 1) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + (t ^ 3) ^ 2)) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (show (-4 : ℝ) < -1 by norm_num) zero_lt_one).mono'
        (ContinuousOn.aestronglyMeasurable
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity) measurableSet_Ioi)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc t ^ 2 / (1 + (t ^ 3) ^ 2) ≤ t ^ 2 / (t ^ 3) ^ 2 := by
            gcongr; linarith
        _ = t ^ (-4 : ℝ) := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
              Real.rpow_natCast]
            field_simp [ht0.ne']
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hval : (∫ t in Ioi (0 : ℝ), t ^ 2 / (1 + (t ^ 3) ^ 2)) = Real.pi / 6 := by
    have hd : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ (1 / 3) * Real.arctan (x ^ 3))
          (t ^ 2 / (1 + (t ^ 3) ^ 2)) t := by
      intro t _
      have h1 := ((Real.hasDerivAt_arctan (t ^ 3)).comp t (hasDerivAt_pow 3 t)).const_mul (1 / 3)
      refine h1.congr_deriv ?_
      ring
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 3) * Real.arctan (x ^ 3)) atTop
        (𝓝 ((1 / 3) * (Real.pi / 2))) :=
      (tendsto_const_nhds.mul
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_pow_atTop (by decide : 3 ≠ 0))))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (Continuous.continuousWithinAt (by fun_prop)) hd hint hlim
    simp only [zero_pow (by decide : 3 ≠ 0), Real.arctan_zero, mul_zero, sub_zero] at hftc
    linarith
  rw [hval]
  field_simp [Real.pi_ne_zero]
  ring

end Real
