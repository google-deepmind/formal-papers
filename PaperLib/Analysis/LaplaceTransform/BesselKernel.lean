module

public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
public import Mathlib.Analysis.RCLike.Sqrt

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Bessel Kernel Laplace Transforms, First Shifting, and Causal Convolution

Develops the regularized Bessel kernel $t \mapsto J_1(a t) / t$ together with general
right-half-plane first-shifting and Volterra causal-convolution rules for the one-sided complex
Laplace transform `LaplaceTransform.complexLaplace`:

1. **Regularized kernel `Real.besselJOneDiv`**: continuous extension of $t \mapsto J_1(a t) / t$
   on $\mathbb{R}$ taking the limiting value $a / 2$ at $t = 0$, continuity on $\mathbb{R}$,
   right limit at $0^+$, and uniform $O((1 + a t)^{-3/2})$ integrability bound on $(0, \infty)$
   for $a > 0$.
2. **Shifting and causal convolution**: first shifting identity $\mathcal{L}[\mathrm{e}^{-\alpha t}
   f](s) = \mathcal{L}[f](s + \alpha)$ and Volterra convolution identity
   $\mathcal{L}[K * f](s) = \mathcal{L}[K](s)\,\mathcal{L}[f](s)$ for integrable Laplace tails on
   $(0, \infty)$.
3. **Bessel kernel Laplace pair and imaginary-axis limit**: for $a > 0$ and $\mathrm{Re}(s) > 0$,
   $\mathcal{L}[J_1(a t)/t](s) = (-s + \sqrt{s^2 + a^2})/a$, proved via Poisson's integral
   representation on $(0, \infty)$ and extended holomorphically to $\{\mathrm{Re}(s) > 0\}$,
   together with the dominated convergence boundary limit
   $\int_0^\infty \mathrm{e}^{-\mathrm{i} u} J_1(u)/u\,\mathrm{d}u = -\mathrm{i}$.

## Main declarations

- `Real.besselJOneDiv`, `Real.besselJOneDiv_def`, `Real.besselJOneDiv_zero`,
  `Real.besselJOneDiv_of_ne_zero`, `Real.besselJOneDiv_zero_left`,
  `Real.tendsto_besselJ_one_div_nhdsGT_zero`, `Real.continuous_besselJOneDiv`,
  `Real.exists_abs_besselJOneDiv_le`, `Real.integrableOn_besselJOneDiv_Ioi`
- `LaplaceTransform.complexLaplace_shift`, `LaplaceTransform.integrableOn_causalConvolution`,
  `LaplaceTransform.complexLaplace_causalConvolution`
- `LaplaceTransform.integrableOn_cexp_neg_mul_besselJOneDiv`,
  `LaplaceTransform.complexLaplace_besselJOneDiv`,
  `LaplaceTransform.complexLaplace_besselJ_one_div`,
  `LaplaceTransform.integral_cexp_neg_I_mul_besselJ_one_div`

## References

* Mashrab E. Akramov, Jambul R. Yusupov, Matthias Ehrhardt, Davron U. Matrasulov, *Transparent
  boundary conditions for the spatially discrete Schrödinger equation: Reflectionless quantum
  transport in 1D lattices*, arXiv:2608.05338 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Regularized Bessel kernel $J_1(a t) / t$ -/

/-- Continuous extension of $t \mapsto J_1(a t) / t$ to $\mathbb{R}$, equal to $a / 2$ at
$t = 0$. -/
@[expose] noncomputable def besselJOneDiv (a t : ℝ) : ℝ :=
  if t = 0 then a / 2 else besselJ 1 (a * t) / t

/-- Unfolding lemma for `Real.besselJOneDiv`. -/
lemma besselJOneDiv_def (a t : ℝ) :
    besselJOneDiv a t = if t = 0 then a / 2 else besselJ 1 (a * t) / t := rfl

/-- Value at $t = 0$: `Real.besselJOneDiv a 0 = a / 2`. -/
@[simp, grind =]
lemma besselJOneDiv_zero (a : ℝ) : besselJOneDiv a 0 = a / 2 := by
  simp [besselJOneDiv_def]

/-- Off the origin $t \ne 0$, `Real.besselJOneDiv a t = Real.besselJ 1 (a * t) / t`. -/
lemma besselJOneDiv_of_ne_zero (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    besselJOneDiv a t = besselJ 1 (a * t) / t := by
  simp [besselJOneDiv_def, ht]

/-- At $a = 0$, `Real.besselJOneDiv 0 t = 0` for all $t \in \mathbb{R}$. -/
@[simp, grind =]
lemma besselJOneDiv_zero_left (t : ℝ) : besselJOneDiv 0 t = 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · simp [besselJOneDiv_of_ne_zero 0 ht, besselJ_zero]

/-- Right limit $\lim_{t \to 0^+} J_1(a t) / t = a / 2$ for every $a > 0$. -/
theorem tendsto_besselJ_one_div_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ besselJ 1 (a * t) / t) (𝓝[>] 0) (𝓝 (a / 2)) := by
  have hbase : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ)) * besselJ 1 x) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (1 : ℝ) * Gamma ((1 : ℝ) + 1))⁻¹) :=
    PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero 1
  have hlim0 : (2 ^ (1 : ℝ) * Gamma ((1 : ℝ) + 1))⁻¹ = 1 / 2 := by
    rw [rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, mul_one, one_div]
  rw [hlim0] at hbase
  have hscale : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ a * t) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos ha (mem_Ioi.mp ht)
  have hcomp := (hbase.comp hscale).const_mul a
  rw [show a * (1 / 2 : ℝ) = a / 2 by ring] at hcomp
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hat0 : 0 < a * t := mul_pos ha ht0
  dsimp only [Function.comp_apply]
  rw [rpow_neg hat0.le, rpow_one]
  field_simp [ha.ne', ht0.ne']

/-- Global continuity of $t \mapsto \mathrm{besselJOneDiv}\,a\,t$ on $\mathbb{R}$ for every
$a \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_besselJOneDiv (a : ℝ) : Continuous (besselJOneDiv a) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha0 : a = 0
    · subst ha0
      have hconst : besselJOneDiv 0 = fun _ ↦ 0 := funext besselJOneDiv_zero_left
      rw [hconst]
      exact continuousAt_const
    have hpos_lim : Tendsto (fun u : ℝ ↦ besselJ 1 (a * u) / u) (𝓝[>] 0) (𝓝 (a / 2)) := by
      rcases lt_or_gt_of_ne ha0 with ha | ha
      · have hp := (tendsto_besselJ_one_div_nhdsGT_zero (neg_pos.mpr ha)).neg
        rw [show -(-a / 2) = a / 2 by ring] at hp
        refine hp.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
        have h1 : besselJ (1 : ℤ) (-(a * u)) = (-1 : ℝ) ^ (1 : ℤ) * besselJ (1 : ℤ) (a * u) :=
          besselJ_int_neg 1 (a * u)
        simp only [Int.cast_one, zpow_one, neg_one_mul] at h1
        rw [show -a * u = -(a * u) by ring, h1]
        ring
      · exact tendsto_besselJ_one_div_nhdsGT_zero ha
    have hneg_lim : Tendsto (fun u : ℝ ↦ besselJ 1 (a * u) / u) (𝓝[<] 0) (𝓝 (a / 2)) := by
      have hmap : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun u hu ↦ neg_pos.mpr (mem_Iio.mp hu)
      refine (hpos_lim.comp hmap).congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hu0 : u ≠ 0 := (mem_Iio.mp hu).ne
      have h1 : besselJ (1 : ℤ) (-(a * u)) = (-1 : ℝ) ^ (1 : ℤ) * besselJ (1 : ℤ) (a * u) :=
        besselJ_int_neg 1 (a * u)
      simp only [Int.cast_one, zpow_one, neg_one_mul] at h1
      dsimp only [Function.comp_apply]
      rw [show a * -u = -(a * u) by ring, h1]
      field_simp [hu0]
    have hpos : Tendsto (besselJOneDiv a) (𝓝[>] 0) (𝓝 (a / 2)) :=
      hpos_lim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (besselJOneDiv_of_ne_zero a (mem_Ioi.mp hu).ne').symm)
    have hneg : Tendsto (besselJOneDiv a) (𝓝[<] 0) (𝓝 (a / 2)) :=
      hneg_lim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (besselJOneDiv_of_ne_zero a (mem_Iio.mp hu).ne).symm)
    have heq : Tendsto (besselJOneDiv a) (𝓝[({0} : Set ℝ)] 0) (𝓝 (a / 2)) := by
      rw [nhdsWithin_singleton, tendsto_pure_left]
      intro s hs
      rw [besselJOneDiv_zero]
      exact mem_of_mem_nhds hs
    have hcomb : Tendsto (besselJOneDiv a) (𝓝[(Iio 0 ∪ {0}) ∪ Ioi 0] 0) (𝓝 (a / 2)) := by
      rw [nhdsWithin_union, nhdsWithin_union]
      exact (hneg.sup heq).sup hpos
    have huniv : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
      ext x; simp
    rw [huniv, nhdsWithin_univ] at hcomb
    simpa [ContinuousAt, besselJOneDiv_zero] using hcomb
  · have hcongr : besselJOneDiv a =ᶠ[𝓝 t] fun u ↦ besselJ 1 (a * u) / u := by
      filter_upwards [eventually_ne_nhds ht] with u hu using besselJOneDiv_of_ne_zero a hu
    have hnum : Continuous fun u : ℝ ↦ besselJ 1 (a * u) := by
      simpa only [Function.comp_def, Int.cast_one] using
        (continuous_besselJ_int 1).comp (continuous_const_mul a)
    exact (hnum.continuousAt.div continuousAt_id ht).congr_of_eventuallyEq hcongr

/-- Global decay bound: for every $a > 0$, there exists $C > 0$ such that
$|J_1(a t) / t| \le C (1 + a t)^{-3/2}$ for all $t \ge 0$. -/
theorem exists_abs_besselJOneDiv_le {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |besselJOneDiv a t| ≤ C * (1 + a * t) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le (ν := 1) (by norm_num)
  refine ⟨max (a * C₁) (a / 2 + 1), by positivity, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [besselJOneDiv_zero, mul_zero, add_zero, one_rpow, mul_one, abs_of_pos (half_pos ha)]
    exact (by linarith : a / 2 ≤ a / 2 + 1).trans (le_max_right _ _)
  · have hat : 0 < a * t := mul_pos ha ht_pos
    have h1 : |besselJOneDiv a t| = a * |(a * t) ^ (-(1 : ℝ)) * besselJ 1 (a * t)| := by
      rw [besselJOneDiv_of_ne_zero a ht_pos.ne', rpow_neg hat.le, rpow_one, abs_mul, abs_div,
        abs_inv, abs_mul, abs_of_pos ha, abs_of_pos ht_pos]
      field_simp [ha.ne', ht_pos.ne']
    have h2 := hbd (a * t) hat
    rw [show -(1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by ring] at h2
    rw [h1]
    calc a * |(a * t) ^ (-(1 : ℝ)) * besselJ 1 (a * t)|
        ≤ a * (C₁ * (1 + a * t) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h2 ha.le
      _ = (a * C₁) * (1 + a * t) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ max (a * C₁) (a / 2 + 1) * (1 + a * t) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by positivity) _)

/-- The Bessel kernel $t \mapsto J_1(a t) / t$ is integrable on $(0, \infty)$ for every $a > 0$. -/
theorem integrableOn_besselJOneDiv_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (besselJOneDiv a) (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJOneDiv_le ha
  have hpow : IntegrableOn (fun t : ℝ ↦ (1 + a * t) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hIoc : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ))) (Ioc 0 1) :=
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
        Or.inl (by linarith [hu.1])).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi1 : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ))) (Ioi 1) := by
      have hmeas1 : AEStronglyMeasurable (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ)))
          (volume.restrict (Ioi 1)) :=
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
          Or.inl (by linarith [mem_Ioi.mp hu])).aestronglyMeasurable measurableSet_Ioi
      refine h0.mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := mem_Ioi.mp hu
      have hpos : 0 < 1 + u := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hpos.le _)]
      exact rpow_le_rpow_of_nonpos (zero_lt_one.trans hu1) (by linarith) (by norm_num)
    have hshift : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hIoc.union hIoi1
    exact (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ (1 + u) ^ (-(3 / 2 : ℝ))) 0 ha).mpr
      (by simpa using hshift)
  refine (hpow.const_mul C).mono' (continuous_besselJOneDiv a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa [Real.norm_eq_abs] using hbd t (mem_Ioi.mp ht).le

end Real

namespace LaplaceTransform

/-! ### First shifting and Volterra causal convolution for `complexLaplace` -/

/-- **First shifting rule** for `LaplaceTransform.complexLaplace`:
$\mathcal{L}[\mathrm{e}^{-\alpha t} f(t)](s) = \mathcal{L}[f](s + \alpha)$. -/
theorem complexLaplace_shift (α : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    complexLaplace (fun t : ℝ ↦ Complex.exp (-α * t) * f t) s = complexLaplace f (s + α) := by
  simp only [complexLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private noncomputable def shearSubEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := fun p ↦ (p.1 - p.2, p.2)
  invFun := fun q ↦ (q.1 + q.2, q.2)
  left_inv := fun ⟨t, τ⟩ ↦ Prod.ext (sub_add_cancel t τ) rfl
  right_inv := fun ⟨u, τ⟩ ↦ Prod.ext (add_sub_cancel_right u τ) rfl
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma causalConvolution_integrable_prod {K f : ℝ → ℂ} {s : ℂ}
    (hK : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * K t) (Ioi 0))
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0)) :
    Integrable
      (fun p : ℝ × ℝ ↦
        Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * K u) (p.1 - p.2) *
          Set.indicator (Ioi (0 : ℝ)) (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * f τ) p.2)
      (volume.prod volume) := by
  let g₁ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * K u)
  let g₂ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * f τ)
  have hg₁ : Integrable g₁ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hK
  have hg₂ : Integrable g₂ volume := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hprod : Integrable (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (volume.prod volume) :=
    hg₁.mul_prod hg₂
  have hmp : MeasurePreserving shearSubEquiv (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  exact hmp.integrable_comp_of_integrable hprod

private lemma causalConvolution_inner_eq (K f : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    (∫ τ : ℝ,
        Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * K u) (t - τ) *
          Set.indicator (Ioi (0 : ℝ)) (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * f τ) τ) =
      if 0 < t then Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * f τ
      else 0 := by
  let g₁ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * K u)
  let g₂ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * f τ)
  change (∫ τ : ℝ, g₁ (t - τ) * g₂ τ) = _
  split_ifs with ht
  · have hsupp : ∀ τ : ℝ, g₁ (t - τ) * g₂ τ =
        Set.indicator (Ioo (0 : ℝ) t)
          (fun τ ↦ Complex.exp (-s * (t : ℂ)) * (K (t - τ) * f τ)) τ := by
      intro τ
      by_cases hτ : τ ∈ Ioo (0 : ℝ) t
      · have h1 : t - τ ∈ Ioi (0 : ℝ) := sub_pos.mpr hτ.2
        have h2 : τ ∈ Ioi (0 : ℝ) := hτ.1
        rw [Set.indicator_of_mem hτ]
        simp only [g₁, g₂, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        have hexp : Complex.exp (-s * ((t - τ : ℝ) : ℂ)) * Complex.exp (-s * (τ : ℂ)) =
            Complex.exp (-s * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc (Complex.exp (-s * ((t - τ : ℝ) : ℂ)) * K (t - τ)) *
              (Complex.exp (-s * (τ : ℂ)) * f τ)
            = (Complex.exp (-s * ((t - τ : ℝ) : ℂ)) * Complex.exp (-s * (τ : ℂ))) *
                (K (t - τ) * f τ) := by ring
          _ = Complex.exp (-s * (t : ℂ)) * (K (t - τ) * f τ) := by rw [hexp]
      · rw [Set.indicator_of_notMem hτ]
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτ
        rcases hτ with hτ0 | htτ
        · have h2 : τ ∉ Ioi (0 : ℝ) := by simp [hτ0]
          simp [g₂, h2]
        · have h1 : t - τ ∉ Ioi (0 : ℝ) := by simp; linarith
          simp [g₁, h1]
    simp_rw [hsupp]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ : 0 < τ
    · have h1 : t - τ ∉ Ioi (0 : ℝ) := by simp; linarith
      simp [g₁, h1]
    · have h2 : τ ∉ Ioi (0 : ℝ) := by simpa using hτ
      simp [g₂, h2]

/-- Exponential-tail integrability of Volterra causal convolution $t \mapsto \int_0^t K(t - \tau)
f(\tau)\,\mathrm{d}\tau$ on $(0, \infty)$. -/
theorem integrableOn_causalConvolution {K f : ℝ → ℂ} {s : ℂ}
    (hK : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * K t) (Ioi 0))
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) * ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * f τ) (Ioi 0) := by
  have hint := (causalConvolution_integrable_prod hK hf).integral_prod_left.integrableOn
    (s := Ioi (0 : ℝ))
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [causalConvolution_inner_eq]
  simp [mem_Ioi.mp ht]

/-- **Volterra causal convolution rule** for `LaplaceTransform.complexLaplace`:
$\mathcal{L}\bigl[t \mapsto \int_0^t K(t - \tau) f(\tau)\,\mathrm{d}\tau\bigr](s) =
\mathcal{L}[K](s)\,\mathcal{L}[f](s)$. -/
theorem complexLaplace_causalConvolution {K f : ℝ → ℂ} {s : ℂ}
    (hK : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * K t) (Ioi 0))
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0)) :
    complexLaplace (fun t ↦ ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * f τ) s =
      complexLaplace K s * complexLaplace f s := by
  let g₁ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * K u)
  let g₂ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * f τ)
  have hprod_comp := causalConvolution_integrable_prod hK hf
  have hmp : MeasurePreserving shearSubEquiv (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  calc complexLaplace (fun t ↦ ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * f τ) s
      = ∫ t in Ioi (0 : ℝ), ∫ τ : ℝ, g₁ (t - τ) * g₂ τ := by
        rw [complexLaplace_def]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [causalConvolution_inner_eq]
        simp [mem_Ioi.mp ht]
    _ = ∫ t : ℝ, ∫ τ : ℝ, g₁ (t - τ) * g₂ τ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        rw [mem_Ioi] at ht
        rw [causalConvolution_inner_eq]
        simp [ht]
    _ = ∫ p : ℝ × ℝ, g₁ (p.1 - p.2) * g₂ p.2 ∂(volume.prod volume) :=
        (integral_prod _ hprod_comp).symm
    _ = ∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 ∂(volume.prod volume) :=
        hmp.integral_comp' (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2)
    _ = (∫ u : ℝ, g₁ u) * (∫ τ : ℝ, g₂ τ) := integral_prod_mul g₁ g₂
    _ = complexLaplace K s * complexLaplace f s := by
        rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
          complexLaplace_def, complexLaplace_def]

/-! ### Bessel kernel Laplace transform pair and imaginary-axis limit -/

/-- For $a > 0$ and $\mathrm{Re}(s) \ge 0$, $t \mapsto \mathrm{e}^{-s t} J_1(a t) / t$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_cexp_neg_mul_besselJOneDiv {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ))
      (Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_besselJOneDiv a))
  refine (Real.integrableOn_besselJOneDiv_Ioi ha).norm.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp,
    Complex.norm_real, Real.norm_eq_abs]
  have hexp : Real.exp (-s.re * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc Real.exp (-s.re * t) * |Real.besselJOneDiv a t|
      ≤ 1 * |Real.besselJOneDiv a t| :=
        mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    _ = ‖Real.besselJOneDiv a t‖ := by rw [one_mul, Real.norm_eq_abs]

private lemma integral_Icc_sqrt_one_sub_sq_div {r : ℝ} (hr : 0 < r) :
    ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2)) =
      Real.pi * (-r + √(r ^ 2 + 1)) := by
  have hr1 : 0 < √(r ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  let A : ℝ := √(r ^ 2 + 1)
  let G : ℝ → ℝ := fun x ↦ -r * Real.arcsin x + A * Real.arctan (A * x / (r * √(1 - x ^ 2)))
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt G (√(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2))) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr h1x
    have hrxs : r * √(1 - x ^ 2) ≠ 0 := mul_ne_zero hr.ne' hs.ne'
    have harcsin : HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x :=
      Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-x / √(1 - x ^ 2)) x := by
      refine ((Real.hasDerivAt_sqrt h1x.ne').comp x hsq).congr_deriv ?_
      field_simp [hs.ne']
    have hnum : HasDerivAt (fun y : ℝ ↦ A * y) A x := by
      simpa using (hasDerivAt_id' x).const_mul A
    have hden : HasDerivAt (fun y : ℝ ↦ r * √(1 - y ^ 2)) (r * (-x / √(1 - x ^ 2))) x :=
      hsqrt.const_mul r
    have hquot : HasDerivAt (fun y : ℝ ↦ A * y / (r * √(1 - y ^ 2)))
        (A / (r * (1 - x ^ 2) * √(1 - x ^ 2))) x := by
      refine (hnum.div hden hrxs).congr_deriv ?_
      have hsq_s : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
      field_simp [hr.ne', hs.ne', h1x.ne']
      rw [hsq_s]
      ring
    have harctan : HasDerivAt (fun y : ℝ ↦ Real.arctan (A * y / (r * √(1 - y ^ 2))))
        (1 / (1 + (A * x / (r * √(1 - x ^ 2))) ^ 2) *
          (A / (r * (1 - x ^ 2) * √(1 - x ^ 2)))) x :=
      (Real.hasDerivAt_arctan _).comp x hquot
    refine ((harcsin.const_mul (-r)).add (harctan.const_mul A)).congr_deriv ?_
    have hA2 : A ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsq_s : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
    have hrx2 : r ^ 2 + x ^ 2 ≠ 0 := by positivity
    have hdenom : 1 + (A * x / (r * √(1 - x ^ 2))) ^ 2 =
        (r ^ 2 + x ^ 2) / (r ^ 2 * (1 - x ^ 2)) := by
      rw [div_pow, mul_pow, mul_pow, hA2, hsq_s]
      field_simp [hr.ne', h1x.ne']
      ring
    rw [hdenom]
    have h_alg : (-r * (1 / √(1 - x ^ 2)) +
          A * (1 / ((r ^ 2 + x ^ 2) / (r ^ 2 * (1 - x ^ 2))) *
            (A / (r * (1 - x ^ 2) * √(1 - x ^ 2))))) * ((r ^ 2 + x ^ 2) * √(1 - x ^ 2)) =
        (-r * (r ^ 2 + x ^ 2) + A ^ 2 * r) := by
      field_simp [hr.ne', hs.ne', h1x.ne', hrx2]
    have h_num : -r * (r ^ 2 + x ^ 2) + A ^ 2 * r = r * (1 - x ^ 2) := by
      rw [hA2]; ring
    have h_rhs : (√(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2))) * ((r ^ 2 + x ^ 2) * √(1 - x ^ 2)) =
        r * (1 - x ^ 2) := by
      calc (√(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2))) * ((r ^ 2 + x ^ 2) * √(1 - x ^ 2))
          = r * √(1 - x ^ 2) ^ 2 * ((r ^ 2 + x ^ 2) / (r ^ 2 + x ^ 2)) := by ring
        _ = r * (1 - x ^ 2) := by rw [hsq_s, div_self hrx2, mul_one]
    exact mul_right_cancel₀ (mul_ne_zero hrx2 hs.ne') (h_alg.trans (h_num.trans h_rhs.symm))
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ √(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2))) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) ?_)
    refine continuousOn_const.div (by fun_prop) fun x _ ↦ by positivity
  have hten_top : Tendsto (fun x : ℝ ↦ A * x / (r * √(1 - x ^ 2))) (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun x : ℝ ↦ A * x) (𝓝[<] 1) (𝓝 A) := by
      have hc : Continuous (fun x : ℝ ↦ A * x) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hden_pos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < r * √(1 - x ^ 2) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact mul_pos hr (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    have hden_lim : Tendsto (fun x : ℝ ↦ r * √(1 - x ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hden_pos⟩
      have h0 : Tendsto (fun x : ℝ ↦ r * √(1 - x ^ 2)) (𝓝 1) (𝓝 (r * √(1 - 1 ^ 2))) :=
        (by fun_prop : Continuous fun x : ℝ ↦ r * √(1 - x ^ 2)).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop hr1 (tendsto_inv_nhdsGT_zero.comp hden_lim)
  have hten_bot : Tendsto (fun x : ℝ ↦ A * x / (r * √(1 - x ^ 2))) (𝓝[>] (-1)) atBot := by
    have hnum : Tendsto (fun x : ℝ ↦ -(A * x)) (𝓝[>] (-1)) (𝓝 A) := by
      have hc : Continuous (fun x : ℝ ↦ -(A * x)) := (continuous_const.mul continuous_id).neg
      simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
    have hden_pos : ∀ᶠ x in 𝓝[>] (-1 : ℝ), 0 < r * √(1 - x ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact mul_pos hr (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    have hden_lim : Tendsto (fun x : ℝ ↦ r * √(1 - x ^ 2)) (𝓝[>] (-1)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hden_pos⟩
      have h0 : Tendsto (fun x : ℝ ↦ r * √(1 - x ^ 2)) (𝓝 (-1))
          (𝓝 (r * √(1 - (-1) ^ 2))) :=
        (by fun_prop : Continuous fun x : ℝ ↦ r * √(1 - x ^ 2)).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hinv := tendsto_neg_atTop_atBot.comp
      (hnum.pos_mul_atTop hr1 (tendsto_inv_nhdsGT_zero.comp hden_lim))
    simpa [div_eq_mul_inv, Function.comp_def] using hinv
  have hGb : Tendsto G (𝓝[<] 1) (𝓝 (Real.pi / 2 * (-r + A))) := by
    have ha1 : Tendsto Real.arcsin (𝓝[<] 1) (𝓝 (Real.pi / 2)) :=
      (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [Real.arcsin_one])
    have ha2 : Tendsto (fun x ↦ Real.arctan (A * x / (r * √(1 - x ^ 2)))) (𝓝[<] 1)
        (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hten_top
    convert (ha1.const_mul (-r)).add (ha2.const_mul A) using 2
    ring
  have hGa : Tendsto G (𝓝[>] (-1)) (𝓝 (-(Real.pi / 2) * (-r + A))) := by
    have ha1 : Tendsto Real.arcsin (𝓝[>] (-1)) (𝓝 (-(Real.pi / 2))) :=
      (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [Real.arcsin_neg_one])
    have ha2 : Tendsto (fun x ↦ Real.arctan (A * x / (r * √(1 - x ^ 2)))) (𝓝[>] (-1))
        (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hten_bot
    convert (ha1.const_mul (-r)).add (ha2.const_mul A) using 2
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint hGa hGb]
  ring

private lemma integral_exp_neg_mul_besselJOneDiv_one {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.besselJOneDiv 1 t = -r + √(r ^ 2 + 1) := by
  have hGamma32 : Real.Gamma ((1 : ℝ) + 1 / 2) = √Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpois : ∀ t ∈ Ioi (0 : ℝ), Real.besselJOneDiv 1 t =
      Real.pi⁻¹ * ∫ x in Ioc (-1 : ℝ) 1, √(1 - x ^ 2) * Real.cos (t * x) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.besselJOneDiv_of_ne_zero 1 ht0.ne', one_mul,
      Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 1) ht0,
      Real.rpow_one, hGamma32, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpre : ((t / 2) / (√Real.pi * (√Real.pi / 2))) / t = Real.pi⁻¹ := by
      have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [ht0.ne', hpi]
      rw [Real.sq_sqrt Real.pi_pos.le]
    have hcongr : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (t * x) =
        ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.cos (t * x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hcongr]
    calc (t / 2 / (√Real.pi * (√Real.pi / 2)) *
          ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.cos (t * x)) / t
        = ((t / 2 / (√Real.pi * (√Real.pi / 2))) / t) *
            ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.cos (t * x) := by ring
      _ = Real.pi⁻¹ * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.cos (t * x) := by rw [hpre]
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (-1 : ℝ) 1)
  have : SFinite μ := inferInstance
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-r * t) * (√(1 - x ^ 2) * Real.cos (t * x))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-r * t)) μ := by
    simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hexp_int.comp_fst (ν := ν)).mono' hF_meas ?_
    filter_upwards with p
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_le : √(1 - p.2 ^ 2) ≤ 1 := by
      calc √(1 - p.2 ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
        _ = 1 := Real.sqrt_one
    have hcos_le : |Real.cos (p.1 * p.2)| ≤ 1 := Real.abs_cos_le_one _
    calc Real.exp (-r * p.1) * (√(1 - p.2 ^ 2) * |Real.cos (p.1 * p.2)|)
        ≤ Real.exp (-r * p.1) * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_le hcos_le (abs_nonneg _) zero_le_one)
            (Real.exp_pos _).le
      _ = Real.exp (-r * p.1) := by ring
  have hlhs : ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.besselJOneDiv 1 t =
      Real.pi⁻¹ * ∫ t, ∫ x, F t x ∂ν ∂μ := by
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.besselJOneDiv 1 t
        = ∫ t in Ioi (0 : ℝ), Real.pi⁻¹ * ∫ x in Ioc (-1 : ℝ) 1, F t x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [hpois t ht, show Real.exp (-r * t) *
              (Real.pi⁻¹ * ∫ x in Ioc (-1 : ℝ) 1, √(1 - x ^ 2) * Real.cos (t * x)) =
              Real.pi⁻¹ * (Real.exp (-r * t) *
                ∫ x in Ioc (-1 : ℝ) 1, √(1 - x ^ 2) * Real.cos (t * x)) by ring,
            ← integral_const_mul]
      _ = Real.pi⁻¹ * ∫ t, ∫ x, F t x ∂ν ∂μ := by rw [integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : ∫ x, ∫ t, F t x ∂μ ∂ν =
      ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * (r / (r ^ 2 + x ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hmul : (fun t : ℝ ↦ F t x) =
        fun t ↦ √(1 - x ^ 2) * (Real.exp (-(t * r)) * Real.cos (x * t)) := by
      ext t
      simp only [F]
      rw [show -(t * r) = -r * t by ring, show x * t = t * x by ring]
      ring
    rw [hmul, integral_const_mul, TauCeti.integral_Ioi_exp_neg_mul_mul_cos hr x]
  rw [hrhs, integral_Icc_sqrt_one_sub_sq_div hr, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero,
    one_mul]

private lemma integral_exp_neg_mul_besselJOneDiv {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.besselJOneDiv a t =
      (-r + √(r ^ 2 + a ^ 2)) / a := by
  have heq : (fun t : ℝ ↦ Real.exp (-r * t) * Real.besselJOneDiv a t) =
      fun t ↦ a * (Real.exp (-(r / a) * (a * t)) * Real.besselJOneDiv 1 (a * t)) := by
    ext t
    by_cases ht : t = 0
    · subst ht; simp; ring
    · have hat : a * t ≠ 0 := mul_ne_zero ha.ne' ht
      rw [Real.besselJOneDiv_of_ne_zero a ht, Real.besselJOneDiv_of_ne_zero 1 hat, one_mul]
      have hexp : -(r / a) * (a * t) = -r * t := by field_simp [ha.ne']
      rw [hexp]
      field_simp [ha.ne', ht]
  rw [heq, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-(r / a) * u) * Real.besselJOneDiv 1 u)
      0 ha, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    integral_exp_neg_mul_besselJOneDiv_one (div_pos hr ha)]
  have hsqrt : √((r / a) ^ 2 + 1) = √(r ^ 2 + a ^ 2) / a := by
    have h1 : (r / a) ^ 2 + 1 = (r ^ 2 + a ^ 2) / a ^ 2 := by field_simp [ha.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  rw [hsqrt]
  ring

private lemma slitPlane_sq_add_ofReal_sq {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    s ^ 2 + (a : ℂ) ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : s.im = 0
  · left
    have hsre : s ^ 2 + (a : ℂ) ^ 2 = ((s.re ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [sq, Complex.mul_re, him]
      · simp [sq, Complex.mul_im, him]
    rw [hsre, Complex.ofReal_re]
    positivity
  · right
    have him' : (s ^ 2 + (a : ℂ) ^ 2).im = 2 * s.re * s.im := by
      simp [sq, Complex.mul_im]
      ring
    rw [him']
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') him

open scoped ComplexOrder in
private lemma complexLaplace_besselJOneDiv_ofReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) (r : ℂ) =
      (-(r : ℂ) + Complex.sqrt ((r : ℂ) ^ 2 + (a : ℂ) ^ 2)) / (a : ℂ) := by
  have hL : complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) (r : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * Real.besselJOneDiv a t : ℝ) : ℂ) := by
    rw [complexLaplace_def]
    have heq : (fun t : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-r * t) * Real.besselJOneDiv a t : ℝ) : ℂ) := by
      ext t
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [heq]
    exact integral_complex_ofReal
  rw [hL, integral_exp_neg_mul_besselJOneDiv ha hr]
  have hsqrt : Complex.sqrt ((r : ℂ) ^ 2 + (a : ℂ) ^ 2) = (√(r ^ 2 + a ^ 2) : ℂ) := by
    have heq : (r : ℂ) ^ 2 + (a : ℂ) ^ 2 = ((r ^ 2 + a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hnonneg : (0 : ℂ) ≤ ((r ^ 2 + a ^ 2 : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (by positivity)
    rw [heq, Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re]
  rw [hsqrt]
  push_cast
  rfl

private lemma differentiableOn_complexLaplace_besselJOneDiv {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) s)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := half_pos hre0
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_besselJOneDiv_le ha
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ))
      (volume.restrict (Ioi 0)) := fun s ↦
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ)).aestronglyMeasurable)
  let F : ℂ → ℝ → ℂ := fun s t ↦ Complex.exp (-s * (t : ℂ)) * (Real.besselJOneDiv a t : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun s t ↦ -((t : ℂ) * Complex.exp (-s * (t : ℂ))) * (Real.besselJOneDiv a t : ℂ)
  let bound : ℝ → ℝ := fun t ↦ C * (t * Real.exp (-ε * t))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have hpow := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hε
    simp only [pow_one] at hpow
    simpa [bound, neg_mul] using hpow.const_mul C
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
    have hlin : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using ((hasDerivAt_id' s).neg.mul_const (t : ℂ))
    refine ((hlin.cexp).mul_const (Real.besselJOneDiv a t : ℂ)).congr_deriv ?_
    simp only [F']
    ring
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
    have hball : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hsre : ε ≤ s.re := by
      dsimp only [ε] at *
      linarith [(abs_le.mp (hdist.trans hball.le)).1]
    have hJ : |Real.besselJOneDiv a t| ≤ C := by
      have hpow1 : (1 + a * t) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos ha ht0]) (by norm_num)
      exact (hbd t ht0.le).trans (mul_le_of_le_one_right hC.le hpow1)
    rw [show F' s t = -((t : ℂ) * Complex.exp (-s * (t : ℂ)) *
        (Real.besselJOneDiv a t : ℂ)) by simp only [F']; ring,
      norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp,
      Complex.norm_real, Real.norm_eq_abs]
    have hexp : Real.exp (-s.re * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc t * Real.exp (-s.re * t) * |Real.besselJOneDiv a t|
        ≤ t * Real.exp (-ε * t) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp ht0.le) hJ (abs_nonneg _) (by positivity)
      _ = bound t := by simp only [bound]; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall hmeas)
    (integrableOn_cexp_neg_mul_besselJOneDiv ha hre0.le)
    ((by fun_prop : Continuous fun t : ℝ ↦ F' s₀ t).aestronglyMeasurable)
    h_bound hbound_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

/-- **Bessel kernel Laplace transform pair**: for $a > 0$ and $\mathrm{Re}(s) > 0$,
$\mathcal{L}[t \mapsto \mathrm{besselJOneDiv}\,a\,t](s) = (-s + \sqrt{s^2 + a^2}) / a$. -/
theorem complexLaplace_besselJOneDiv {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) s =
      (-s + Complex.sqrt (s ^ 2 + (a : ℂ) ^ 2)) / (a : ℂ) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let L : ℂ → ℂ := fun z ↦ complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) z
  let R : ℂ → ℂ := fun z ↦ (-z + Complex.sqrt (z ^ 2 + (a : ℂ) ^ 2)) / (a : ℂ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL_diff : DifferentiableOn ℂ L U := differentiableOn_complexLaplace_besselJOneDiv ha
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 + (a : ℂ) ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_pow 2 z).add_const ((a : ℂ) ^ 2))
    have hrt : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (w ^ 2 + (a : ℂ) ^ 2)) z := by
      change DifferentiableAt ℂ (Complex.sqrt ∘ fun w : ℂ ↦ w ^ 2 + (a : ℂ) ^ 2) z
      exact ((Complex.hasDerivAt_sqrt
        (slitPlane_sq_add_ofReal_sq ha hz)).comp z hsq).differentiableAt
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ -w + Complex.sqrt (w ^ 2 + (a : ℂ) ^ 2)) z :=
      (differentiableAt_id.neg).add hrt
    exact (hnum.div_const (a : ℂ)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy c d hc hd hcd
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (c • x + d • y).re
      have hre : (c • x + d • y).re = c * x.re + d * y.re := by simp
      rw [hre]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        subst hd1; simpa using hy'
      · nlinarith
    exact hconv.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hT
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by positivity
    have hmem_ball : (r : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (r : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast [r]; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hne1 : (r : ℂ) ≠ 1 := by
      intro h
      have h1 := congrArg Complex.re h
      simp [r] at h1
      linarith
    refine ⟨(r : ℂ), hTS ⟨hball hmem_ball, hne1⟩, ?_⟩
    exact complexLaplace_besselJOneDiv_ofReal ha hr_pos
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_conn (by simp [U]) hfreq hs

/-- **Bessel kernel Laplace transform pair** for $t \mapsto J_1(a t) / t$: for $a > 0$ and
$\mathrm{Re}(s) > 0$,
$\mathcal{L}[t \mapsto J_1(a t) / t](s) = (-s + \sqrt{s^2 + a^2}) / a$. -/
theorem complexLaplace_besselJ_one_div {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t : ℝ ↦ (Real.besselJ 1 (a * t) / t : ℂ)) s =
      (-s + Complex.sqrt (s ^ 2 + (a : ℂ) ^ 2)) / (a : ℂ) := by
  have heq : complexLaplace (fun t : ℝ ↦ (Real.besselJ 1 (a * t) / t : ℂ)) s =
      complexLaplace (fun t : ℝ ↦ (Real.besselJOneDiv a t : ℂ)) s :=
    complexLaplace_congr_Ioi fun t ht ↦ by
      rw [← Complex.ofReal_div, Real.besselJOneDiv_of_ne_zero a (mem_Ioi.mp ht).ne']
  rw [heq, complexLaplace_besselJOneDiv ha hs]

/-- Boundary Laplace value on the imaginary axis:
$\int_0^\infty \mathrm{e}^{-\mathrm{i} u} \frac{J_1(u)}{u}\,\mathrm{d}u = -\mathrm{i}$. -/
theorem integral_cexp_neg_I_mul_besselJ_one_div :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) =
      -Complex.I := by
  have hcongr : ∫ u in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ) =
      ∫ u in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJOneDiv 1 u : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← Complex.ofReal_div, Real.besselJOneDiv_of_ne_zero 1 (mem_Ioi.mp hu).ne', one_mul]
  rw [hcongr]
  let F : ℝ → ℝ → ℂ :=
    fun r u ↦ Complex.exp (-((r : ℂ) + Complex.I) * (u : ℂ)) * (Real.besselJOneDiv 1 u : ℂ)
  let F₀ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJOneDiv 1 u : ℂ)
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun r ↦
      (by fun_prop : Continuous fun u : ℝ ↦ F r u).aestronglyMeasurable
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      ‖F r u‖ ≤ |Real.besselJOneDiv 1 u| := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [show F r u = Complex.exp (-((r : ℂ) + Complex.I) * (u : ℂ)) *
        (Real.besselJOneDiv 1 u : ℂ) from rfl,
      norm_mul, Complex.norm_exp, show (-((r : ℂ) + Complex.I) * (u : ℂ)).re = -r * u by simp,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hdom : Integrable (fun u : ℝ ↦ |Real.besselJOneDiv 1 u|) (volume.restrict (Ioi 0)) :=
    (Real.integrableOn_besselJOneDiv_Ioi one_pos).norm
  have hlim : ∀ᵐ u ∂(volume.restrict (Ioi 0)), Tendsto (fun r : ℝ ↦ F r u) (𝓝[>] 0) (𝓝 (F₀ u)) := by
    filter_upwards with u
    have hcont : Continuous fun r : ℝ ↦ F r u := by fun_prop
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp [F, F₀])
  have hlhs : Tendsto (fun r : ℝ ↦ ∫ u in Ioi (0 : ℝ), F r u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), F₀ u)) :=
    tendsto_integral_filter_of_dominated_convergence (fun u ↦ |Real.besselJOneDiv 1 u|)
      hmeas hbound hdom hlim
  have hrhs_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), F r u) =
        -((r : ℂ) + Complex.I) + Complex.sqrt (((r : ℂ) + Complex.I) ^ 2 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hre : 0 < ((r : ℂ) + Complex.I).re := by simpa using mem_Ioi.mp hr
    simpa [F, complexLaplace_def] using complexLaplace_besselJOneDiv one_pos hre
  have hrhs_lim : Tendsto (fun r : ℝ ↦
      -((r : ℂ) + Complex.I) + Complex.sqrt (((r : ℂ) + Complex.I) ^ 2 + 1)) (𝓝[>] 0)
      (𝓝 (-Complex.I)) := by
    have hlin : Tendsto (fun r : ℝ ↦ -((r : ℂ) + Complex.I)) (𝓝[>] 0) (𝓝 (-Complex.I)) :=
      ((by fun_prop : Continuous fun r : ℝ ↦ -((r : ℂ) + Complex.I)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have harg : Tendsto (fun r : ℝ ↦ ((r : ℂ) + Complex.I) ^ 2 + 1) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun r : ℝ ↦ ((r : ℂ) + Complex.I) ^ 2 + 1).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds).trans (by simp [Complex.I_sq])
    have hrt : Tendsto (fun r : ℝ ↦ Complex.sqrt (((r : ℂ) + Complex.I) ^ 2 + 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ Complex.sqrt z) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.continuousAt_sqrt (z := 0) (Or.inl le_rfl)).tendsto
      exact h0.comp harg
    simpa using hlin.add hrt
  exact tendsto_nhds_unique hlhs (hrhs_lim.congr' (hrhs_eq.mono fun _ h ↦ h.symm))

end LaplaceTransform
