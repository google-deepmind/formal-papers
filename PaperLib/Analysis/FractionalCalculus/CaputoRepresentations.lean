module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Desingularized Integral and Power-Series Representations of Caputo Fractional Derivatives

Establishes interval-integral bridges, desingularized integral representations, arbitrary-order
shifted-power and monomial formulas, and analytic power-series expansions for the higher-order
left-sided Caputo fractional derivative `MeasureTheory.caputoDerivOrder`:

- interval-integral bridges expressing `caputoDerivOrder n α a f t` for $a \le t$ in multiplicative
  form $(t - x)^{n - \alpha - 1} f^{(n)}(x)$ and quotient form
  $f^{(n)}(x) / (t - x)^{\alpha - n + 1}$;
- the desingularized power-substitution formula under $u = (t - x)^{n - \alpha}$ for continuous
  $f^{(n)}$ on $[a, t]$ and the integration-by-parts representation separating the initial jet term
  $f^{(n)}(a)(t - a)^{n - \alpha} / \Gamma(n + 1 - \alpha)$ from the nonsingular integral against
  $f^{(n + 1)}$;
- arbitrary-order Caputo power rules on $(t - a)^\beta$ ($\beta > n - 1$), endpoint extensions to
  $a \le x$ when $\alpha < \beta$, annihilation of shifted monomials $(t - a)^k$ of degree $k < n$,
  and factorial-Gamma formulas for $(t - a)^k$ of degree $k \ge n$;
- term-by-term fractional integration and fractional Taylor series expansion of
  `caputoDerivOrder n α a f x` on $[a, a + R)$ for functions admitting a scalar power series on the
  open ball $B(a, R)$, together with positive geometric-series evaluations, polynomial annihilation,
  and boundary-divergence sharpness witnesses at $x - a = R$.

## Main declarations

- `MeasureTheory.caputoDerivOrder_eq_intervalIntegral`,
  `MeasureTheory.caputoDerivOrder_eq_intervalIntegral_div`: interval-integral representations of
  `caputoDerivOrder`.
- `MeasureTheory.caputoDerivOrder_eq_power_subst`, `MeasureTheory.caputoDerivOrder_eq_ibp`:
  desingularized power-substitution and integration-by-parts representations.
- `MeasureTheory.caputoDerivOrder_sub_rpow`, `MeasureTheory.caputoDerivOrder_sub_rpow_of_le`,
  `MeasureTheory.caputoDerivOrder_sub_pow_of_lt`, `MeasureTheory.caputoDerivOrder_sub_pow_of_le`:
  arbitrary-order Caputo power and monomial rules.
- `HasFPowerSeriesOnBall.iteratedDeriv_ofScalars`,
  `MeasureTheory.hasSum_caputoDerivOrder_integral_of_hasFPowerSeriesOnBall`,
  `MeasureTheory.hasSum_caputoDerivOrder_of_hasFPowerSeriesOnBall`,
  `MeasureTheory.caputoDerivOrder_eq_tsum_of_hasFPowerSeriesOnBall`: Taylor power series of
  iterated derivatives and term-by-term analytic series representations of `caputoDerivOrder`.
- `MeasureTheory.hasSum_caputoDerivOrder_one_div_one_sub`,
  `MeasureTheory.caputoDerivOrder_one_div_one_sub`,
  `MeasureTheory.caputoDerivOrder_one_div_one_sub_pos`,
  `MeasureTheory.caputoDerivOrder_sum_sub_pow_of_lt`,
  `MeasureTheory.not_summable_caputoDerivOrder_series_one_div_one_add_at_one`: concrete positive,
  annihilation, and radius-sharpness witnesses.

## References

* P. B. Dubovski, J. A. Slepoi, *Dual Approach as Empirical Reliability for Fractional
  Differential Equations*, arXiv:2112.09258 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

private lemma hasFPowerSeriesOnBall_eq_ofScalars {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {f : 𝕜 → 𝕜} {a : 𝕜}
    {R : ENNReal} (hf : HasFPowerSeriesOnBall f p a R) :
    p = FormalMultilinearSeries.ofScalars 𝕜
      (fun j ↦ iteratedDeriv j f a / (j.factorial : 𝕜)) := by
  ext j
  have hfact := hf.factorial_smul 1 j
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul] at hfact
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  congr 1
  have hne : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [eq_div_iff hne, mul_comm, hfact, ← iteratedDeriv_eq_iteratedFDeriv]

private lemma exists_hasFPowerSeriesOnBall_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {f : 𝕜 → 𝕜} {a : 𝕜} {R : ENNReal}
    (hf : HasFPowerSeriesOnBall f p a R) :
    ∀ n : ℕ, ∃ q : FormalMultilinearSeries 𝕜 𝕜 𝕜,
      HasFPowerSeriesOnBall (iteratedDeriv n f) q a R
  | 0 => ⟨p, by simpa only [iteratedDeriv_zero] using hf⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := exists_hasFPowerSeriesOnBall_iteratedDeriv hf n
    let L : (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 1
    refine ⟨L.compFormalMultilinearSeries q.derivSeries, ?_⟩
    have hcomp := L.comp_hasFPowerSeriesOnBall hq.fderiv
    have heq : L ∘ fderiv 𝕜 (iteratedDeriv n f) = iteratedDeriv (n + 1) f := by
      ext x
      rw [iteratedDeriv_succ]
      rfl
    rwa [heq] at hcomp

/-- If $f : \mathbb{K} \to \mathbb{K}$ over a complete nontrivially normed field $\mathbb{K}$ of
characteristic zero admits a formal power series on the open ball $B(a, R)$, then for every
$n \in \mathbb{N}$ its $n$-th iterated derivative $f^{(n)}$ admits the scalar Taylor series
$\sum_{j = 0}^\infty \frac{f^{(n + j)}(a)}{j!} (x - a)^j$ on the same ball $B(a, R)$. -/
theorem HasFPowerSeriesOnBall.iteratedDeriv_ofScalars {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {f : 𝕜 → 𝕜} {a : 𝕜}
    {R : ENNReal} (hf : HasFPowerSeriesOnBall f p a R) (n : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv n f)
      (FormalMultilinearSeries.ofScalars 𝕜
        (fun j ↦ iteratedDeriv (n + j) f a / (j.factorial : 𝕜))) a R := by
  obtain ⟨q, hq⟩ := exists_hasFPowerSeriesOnBall_iteratedDeriv hf n
  have hq_eq := hasFPowerSeriesOnBall_eq_ofScalars hq
  have hiter : ∀ j : ℕ, iteratedDeriv j (iteratedDeriv n f) a = iteratedDeriv (n + j) f a := by
    intro j
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      add_comm, ← iteratedDeriv_eq_iterate]
  simp_rw [hiter] at hq_eq
  rwa [← hq_eq]

namespace MeasureTheory

/-! ### Interval-Integral Bridges for `caputoDerivOrder` -/

/-- Multiplicative interval-integral representation of `caputoDerivOrder`: for $a \le t$,
$({}^C D_{a^+}^{n, \alpha} f)(t) = \Gamma(n - \alpha)^{-1}
\int_a^t (t - x)^{n - \alpha - 1} f^{(n)}(x)\,\mathrm{d}x$. -/
theorem caputoDerivOrder_eq_intervalIntegral (n : ℕ) (α : ℝ) {a t : ℝ} (hat : a ≤ t)
    (f : ℝ → ℝ) :
    caputoDerivOrder n α a f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ x in a..t, (t - x) ^ ((n : ℝ) - α - 1) * iteratedDeriv n f x := by
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Quotient interval-integral representation of `caputoDerivOrder`: for $a \le t$,
$({}^C D_{a^+}^{n, \alpha} f)(t) = \Gamma(n - \alpha)^{-1}
\int_a^t f^{(n)}(x) / (t - x)^{\alpha - n + 1}\,\mathrm{d}x$. -/
theorem caputoDerivOrder_eq_intervalIntegral_div (n : ℕ) (α : ℝ) {a t : ℝ} (hat : a ≤ t)
    (f : ℝ → ℝ) :
    caputoDerivOrder n α a f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ x in a..t, iteratedDeriv n f x / (t - x) ^ (α - (n : ℝ) + 1) := by
  rw [caputoDerivOrder_eq_intervalIntegral n α hat f, intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have htx : 0 ≤ t - x := (sub_pos.mpr hx.2).le
  rw [show (n : ℝ) - α - 1 = -(α - (n : ℝ) + 1) by ring, Real.rpow_neg htx, div_eq_mul_inv,
    mul_comm]

/-! ### Desingularized Power-Substitution and Integration-by-Parts Representations -/

/-- **Desingularized power-substitution representation of `caputoDerivOrder`**: for $a \le t$,
$\alpha < n$, and $f^{(n)}$ continuous on $[a, t]$, substituting $u = (t - x)^{n - \alpha}$ removes
the kernel singularity and yields
$({}^C D_{a^+}^{n, \alpha} f)(t) = \Gamma(n + 1 - \alpha)^{-1}
\int_0^{(t - a)^{n - \alpha}} f^{(n)}(t - u^{(n - \alpha)^{-1}})\,\mathrm{d}u$. -/
theorem caputoDerivOrder_eq_power_subst {n : ℕ} {α a t : ℝ} {f : ℝ → ℝ} (hat : a ≤ t)
    (hα : α < (n : ℝ)) (hf : ContinuousOn (iteratedDeriv n f) (Icc a t)) :
    caputoDerivOrder n α a f t =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        ∫ u in (0 : ℝ)..(t - a) ^ ((n : ℝ) - α),
          iteratedDeriv n f (t - u ^ (((n : ℝ) - α)⁻¹)) := by
  set μ : ℝ := (n : ℝ) - α
  have hμ : 0 < μ := sub_pos.mpr hα
  have hGμ : Real.Gamma ((n : ℝ) + 1 - α) = μ * Real.Gamma μ := by
    rw [show (n : ℝ) + 1 - α = μ + 1 by dsimp [μ]; ring, Real.Gamma_add_one hμ.ne']
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [μ, Real.zero_rpow hμ.ne']
  · set L : ℝ := (t - a) ^ μ
    have hta : 0 < t - a := sub_pos.mpr hlt
    let ψ : ℝ → ℝ := fun x ↦ (t - x) ^ μ
    let ψ' : ℝ → ℝ := fun x ↦ -μ * (t - x) ^ (μ - 1)
    let g : ℝ → ℝ := fun u ↦ iteratedDeriv n f (t - u ^ (μ⁻¹))
    have hψ_maps : MapsTo ψ (uIcc a t) (Icc 0 L) := by
      rw [uIcc_of_le hat]
      intro x hx
      refine ⟨Real.rpow_nonneg (sub_nonneg.mpr hx.2) μ, ?_⟩
      exact Real.rpow_le_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1]) hμ.le
    have hφ_maps : MapsTo (fun u : ℝ ↦ t - u ^ (μ⁻¹)) (Icc 0 L) (Icc a t) := by
      intro u hu
      have hu_hi : u ^ (μ⁻¹) ≤ t - a := by
        calc u ^ (μ⁻¹) ≤ L ^ (μ⁻¹) := Real.rpow_le_rpow hu.1 hu.2 (inv_pos.mpr hμ).le
          _ = t - a := by
            dsimp [L]
            rw [← Real.rpow_mul hta.le, mul_inv_cancel₀ hμ.ne', Real.rpow_one]
      exact ⟨by linarith, by linarith [Real.rpow_nonneg hu.1 (μ⁻¹)]⟩
    have hg_Icc : ContinuousOn g (Icc 0 L) :=
      hf.comp (continuousOn_const.sub (Real.continuous_rpow_const (inv_pos.mpr hμ).le).continuousOn)
        hφ_maps
    have hψ_cont : ContinuousOn ψ (uIcc a t) :=
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hμ.le).continuousOn
    have hψ_deriv : ∀ x ∈ Ioo (min a t) (max a t), HasDerivWithinAt ψ (ψ' x) (Ioi x) x := by
      rw [min_eq_left hat, max_eq_right hat]
      intro x hx
      have hd := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).rpow_const (p := μ)
        (Or.inl (sub_pos.mpr hx.2).ne')
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp [ψ']
      ring
    have hg_cont : ContinuousOn g (ψ '' Ioo (min a t) (max a t)) :=
      hg_Icc.mono ((image_mono (Ioo_subset_Icc_self.trans (by rw [min_eq_left hat, max_eq_right hat,
        ← uIcc_of_le hat]))).trans hψ_maps.image_subset)
    have hg1 : IntegrableOn g (ψ '' uIcc a t) :=
      hg_Icc.integrableOn_Icc.mono_set hψ_maps.image_subset
    have hcongr_Ioo : EqOn (fun x ↦ (g ∘ ψ) x * ψ' x)
        (fun x ↦ (-μ * Real.Gamma μ) *
          (((t - x) ^ (μ - 1) / Real.Gamma μ) * iteratedDeriv n f x)) (Ioo a t) := by
      intro x hx
      have htx : 0 < t - x := sub_pos.mpr hx.2
      have hGpos : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
      dsimp [g, ψ, ψ']
      rw [← Real.rpow_mul htx.le, mul_inv_cancel₀ hμ.ne', Real.rpow_one, sub_sub_cancel]
      field_simp [hGpos.ne']
    have hg2 : IntegrableOn (fun x ↦ (g ∘ ψ) x * ψ' x) (uIcc a t) := by
      rw [uIcc_of_le hat, integrableOn_Icc_iff_integrableOn_Ioo]
      have hrl : IntegrableOn
          (fun x ↦ ((t - x) ^ (μ - 1) / Real.Gamma μ) * iteratedDeriv n f x) (Ioo a t) := by
        simpa only [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
          ContinuousOn.riemannLiouvilleIntegrable hμ hf
      exact IntegrableOn.congr_fun (hrl.const_mul (-μ * Real.Gamma μ))
        hcongr_Ioo.symm measurableSet_Ioo
    have hsubst := intervalIntegral.integral_comp_mul_deriv''' hψ_cont hψ_deriv hg_cont hg1 hg2
    have hψa : ψ a = L := rfl
    have hψt : ψ t = 0 := by simp [ψ, Real.zero_rpow hμ.ne']
    rw [hψa, hψt, intervalIntegral.integral_symm 0 L] at hsubst
    have hlhs : (∫ x in a..t, (g ∘ ψ) x * ψ' x) =
        -μ * ∫ x in a..t, (t - x) ^ (μ - 1) * iteratedDeriv n f x := by
      rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have htx : 0 < t - x := sub_pos.mpr hx.2
      dsimp [g, ψ, ψ']
      rw [← Real.rpow_mul htx.le, mul_inv_cancel₀ hμ.ne', Real.rpow_one, sub_sub_cancel]
      ring
    rw [hlhs] at hsubst
    have hint_eq : (∫ u in (0 : ℝ)..L, g u) =
        μ * ∫ x in a..t, (t - x) ^ (μ - 1) * iteratedDeriv n f x := by linarith
    rw [caputoDerivOrder_eq_intervalIntegral n α hat f, hGμ, show (n : ℝ) - α = μ from rfl]
    change (Real.Gamma μ)⁻¹ * ∫ x in a..t, (t - x) ^ (μ - 1) * iteratedDeriv n f x =
      (μ * Real.Gamma μ)⁻¹ * ∫ u in (0 : ℝ)..L, g u
    rw [hint_eq]
    field_simp [hμ.ne']

private lemma riemannLiouvilleIntegral_setIntegral_Ioo {μ a t : ℝ} {h : ℝ → ℝ}
    (hμ : 0 < μ) (hlt : a < t) (hh : IntegrableOn h (Ioo a t)) :
    riemannLiouvilleIntegral μ a (fun x ↦ ∫ s in Ioo a x, h s) t =
      (Real.Gamma (μ + 1))⁻¹ * ∫ s in a..t, (t - s) ^ μ * h s := by
  let ν : Measure ℝ := volume.restrict (Ioo a t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let Φ (x : ℝ) : ℝ := (t - x) ^ (μ - 1) / Real.Gamma μ
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ Φ p.1 * h p.2
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hres {s : ℝ} (hs : s ∈ Ioo a t) : ν.restrict (Ioo s t) = volume.restrict (Ioo s t) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
  have hK_meas : AEStronglyMeasurable K (ν.prod ν) :=
    AEStronglyMeasurable.indicator
      ((((measurable_const.sub measurable_fst).pow_const _).div_const _).aestronglyMeasurable.mul
        hh.aestronglyMeasurable.comp_snd)
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hΦ_int : ∀ s ∈ Ioo a t, IntegrableOn Φ (Ioo s t) := fun s hs ↦ by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (μ - 1)) volume 0 (t - s) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (μ - 1)) volume s t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp h1).div_const _
  have hinner : ∀ s ∈ Ioo a t, ∫ x in Ioo s t, Φ x = (t - s) ^ μ / Real.Gamma (μ + 1) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsub : (∫ x in Ioo s t, (t - x) ^ (μ - 1)) = (t - s) ^ μ / μ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (μ - 1)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hμ.ne', sub_zero]
    dsimp [Φ]
    rw [integral_div, hsub, Real.Gamma_add_one hμ.ne']
    field_simp [hμ.ne', hGμ.ne']
  have hK_s : ∀ s ∈ Ioo a t, ∀ x ∈ Ioo a t,
      K (x, s) = (Ioo s t).indicator (fun x ↦ Φ x * h s) x := fun s _ x hx ↦ by
    by_cases hsx : s < x <;> simp [K, S, hsx, indicator_of_mem, hx.2]
  let C : ℝ := (t - a) ^ μ / Real.Gamma (μ + 1)
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (ν.prod ν) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hh.norm.const_mul C).mono' hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine Integrable.congr (by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres hs]
        exact (hΦ_int s hs).mul_const (h s)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [Prod.swap]
      rw [hK_s s hs x hx]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hae : ∫ x, ‖K (x, s)‖ ∂ν = ∫ x, (Ioo s t).indicator (fun x ↦ Φ x * |h s|) x ∂ν :=
        integral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [hK_s s hs x hx]
          by_cases hmem : x ∈ Ioo s t
          · have htx : 0 < t - x := sub_pos.mpr hmem.2
            rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
              abs_of_pos (div_pos (Real.rpow_pos_of_pos htx _) hGμ)]
          · simp [hmem]
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
        integral_indicator measurableSet_Ioo, hres hs, integral_mul_const, hinner s hs,
        Real.norm_eq_abs]
      have hGμ1 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hle : (t - s) ^ μ / Real.Gamma (μ + 1) ≤ C := by
        dsimp [C]
        gcongr
        · exact (sub_pos.mpr hs.2).le
        · linarith [hs.1]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hlhs : riemannLiouvilleIntegral μ a (fun x ↦ ∫ s in Ioo a x, h s) t =
      ∫ x, (∫ s, K (x, s) ∂ν) ∂ν := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hslice : ∫ s, K (x, s) ∂ν =
        ∫ s, (Ioo a x).indicator (fun s ↦ Φ x * h s) s ∂ν :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        by_cases hsx : s < x <;> simp [K, S, hsx, hs.1]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
      integral_const_mul, smul_eq_mul]
  rw [hlhs, integral_integral_swap (f := fun x s ↦ K (x, s)) hK_swap.swap,
    intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioo (hK_s s hs), integral_indicator measurableSet_Ioo,
    hres hs, integral_mul_const, hinner s hs]
  ring

/-- **Integration-by-parts representation of `caputoDerivOrder`**: if $a \le t$, $\alpha < n$,
$f^{(n)}$ has derivative $f^{(n + 1)}$ everywhere on $[a, t]$, and $f^{(n + 1)}$ is interval
integrable on $[a, t]$, then
$({}^C D_{a^+}^{n, \alpha} f)(t) = \Gamma(n + 1 - \alpha)^{-1}
\bigl(f^{(n)}(a)(t - a)^{n - \alpha} +
\int_a^t (t - x)^{n - \alpha} f^{(n + 1)}(x)\,\mathrm{d}x\bigr)$. -/
theorem caputoDerivOrder_eq_ibp {n : ℕ} {α a t : ℝ} {f : ℝ → ℝ} (hat : a ≤ t)
    (hα : α < (n : ℝ))
    (hf : ∀ x ∈ Icc a t, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x)
    (hf' : IntervalIntegrable (iteratedDeriv (n + 1) f) volume a t) :
    caputoDerivOrder n α a f t =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        (iteratedDeriv n f a * (t - a) ^ ((n : ℝ) - α) +
          ∫ x in a..t, (t - x) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f x) := by
  set μ : ℝ := (n : ℝ) - α
  have hμ : 0 < μ := sub_pos.mpr hα
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [μ, Real.zero_rpow hμ.ne']
  · let g : ℝ → ℝ := iteratedDeriv n f
    let g' : ℝ → ℝ := iteratedDeriv (n + 1) f
    let H : ℝ → ℝ := fun x ↦ ∫ s in Ioo a x, g' s
    have hg_cont : ContinuousOn g (Icc a t) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    have hg_eq : EqOn g ((fun _ ↦ g a) + H) (Ioo a t) := by
      intro x hx
      have hsub : uIcc a x ⊆ Icc a t := by
        rw [uIcc_of_le hx.1.le]
        exact Icc_subset_Icc_right hx.2.le
      have hint_ax : IntervalIntegrable g' volume a x :=
        hf'.mono_set (by rwa [uIcc_of_le hat])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hf s (hsub hs)) hint_ax
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo] at hftc
      dsimp [H, Pi.add_apply]
      linarith
    have hg_rl : RiemannLiouvilleIntegrable μ a g t :=
      ContinuousOn.riemannLiouvilleIntegrable hμ hg_cont
    have hc_rl : RiemannLiouvilleIntegrable μ a (fun _ ↦ g a) t :=
      ContinuousOn.riemannLiouvilleIntegrable hμ continuousOn_const
    have hH_rl : RiemannLiouvilleIntegrable μ a H t := by
      have hdiff := hg_rl.sub hc_rl
      rw [riemannLiouvilleIntegrable_iff] at hdiff ⊢
      refine hdiff.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hgx := hg_eq hx
      simp only [Pi.sub_apply, Pi.add_apply] at hgx ⊢
      rw [hgx, add_sub_cancel_left]
    have hg'_Ioo : IntegrableOn g' (Ioo a t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp hf'
    rw [caputoDerivOrder_def, show (n : ℝ) - α = μ from rfl,
      riemannLiouvilleIntegral_congr hg_eq, riemannLiouvilleIntegral_add hc_rl hH_rl,
      riemannLiouvilleIntegral_const hμ hat (g a),
      riemannLiouvilleIntegral_setIntegral_Ioo hμ hlt hg'_Ioo,
      show (n : ℝ) + 1 - α = μ + 1 by dsimp [μ]; ring, smul_eq_mul]
    dsimp [g, g']
    ring

/-! ### Arbitrary-Order Caputo Power and Monomial Rules -/

private lemma gamma_eq_prod_sub_mul_gamma (n : ℕ) {β : ℝ} (hβ : (n : ℝ) - 1 < β) :
    Real.Gamma (β + 1) =
      (∏ k ∈ Finset.range n, (β - (k : ℝ))) * Real.Gamma (β - (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hβ' : (n : ℝ) - 1 < β := by linarith [show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by norm_cast; omega]
    have hpos : 0 < β - (n : ℝ) := by
      push_cast at hβ
      linarith
    rw [ih hβ', show β - (n : ℝ) + 1 = (β - (n : ℝ)) + 1 by ring, Real.Gamma_add_one hpos.ne',
      Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show β - ((n : ℝ) + 1) + 1 = β - (n : ℝ) by ring]
    ring

/-- **Power rule for arbitrary-order left-sided Caputo fractional derivatives**: for $\alpha < n$,
$\beta > n - 1$, and $a < x$,
$({}^C D_{a^+}^{n, \alpha} (t \mapsto (t - a)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \alpha)} (x - a)^{\beta - \alpha}$. -/
theorem caputoDerivOrder_sub_rpow {n : ℕ} {α β a x : ℝ} (hα : α < (n : ℝ))
    (hβ : (n : ℝ) - 1 < β) (hax : a < x) :
    caputoDerivOrder n α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (x - a) ^ (β - α) := by
  rw [caputoDerivOrder_def]
  have hcongr : EqOn (iteratedDeriv n fun t : ℝ ↦ (t - a) ^ β)
      ((∏ k ∈ Finset.range n, (β - (k : ℝ))) • fun t : ℝ ↦ (t - a) ^ (β - (n : ℝ))) (Ioo a x) := by
    intro t ht
    simpa only [Pi.smul_apply, smul_eq_mul] using iteratedDeriv_sub_rpow n β ht.1
  rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα) (by linarith) hax,
    gamma_eq_prod_sub_mul_gamma n hβ,
    show (n : ℝ) - α + (β - (n : ℝ)) + 1 = β + 1 - α by ring,
    show (n : ℝ) - α + (β - (n : ℝ)) = β - α by ring]
  ring

/-- Endpoint-inclusive Caputo power rule on $[a, +\infty)$: when $\alpha < n$, $\beta > n - 1$,
$\alpha < \beta$, and $a \le x$, the shifted-power identity holds for all $a \le x$ (both sides
vanishing at $x = a$). -/
theorem caputoDerivOrder_sub_rpow_of_le {n : ℕ} {α β a x : ℝ} (hα : α < (n : ℝ))
    (hβ : (n : ℝ) - 1 < β) (hαβ : α < β) (hax : a ≤ x) :
    caputoDerivOrder n α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (x - a) ^ (β - α) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow (sub_pos.mpr hαβ).ne']
  · exact caputoDerivOrder_sub_rpow hα hβ hlt

/-- **Low-degree monomial annihilation for `caputoDerivOrder`**: for every natural exponent
$k < n$, $({}^C D_{a^+}^{n, \alpha} (t \mapsto (t - a)^k))(x) = 0$. -/
theorem caputoDerivOrder_sub_pow_of_lt {n k : ℕ} (hkn : k < n) (α a x : ℝ) :
    caputoDerivOrder n α a (fun t ↦ (t - a) ^ k) x = 0 := by
  rw [caputoDerivOrder_def]
  have hzero : iteratedDeriv n (fun t : ℝ ↦ (t - a) ^ k) = 0 := by
    ext t
    have hcomp := congrFun (iteratedDeriv_comp_sub_const n (fun s : ℝ ↦ s ^ k) a) t
    rw [hcomp, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero,
      zero_mul, Pi.zero_apply]
  rw [hzero, riemannLiouvilleIntegral_zero]

/-- **Monomial power rule for `caputoDerivOrder`**: for $n \le k$, $\alpha < n$, and $a \le x$,
$({}^C D_{a^+}^{n, \alpha} (t \mapsto (t - a)^k))(x) =
\frac{k!}{\Gamma(k + 1 - \alpha)} (x - a)^{k - \alpha}$. -/
theorem caputoDerivOrder_sub_pow_of_le {n k : ℕ} {α a x : ℝ} (hnk : n ≤ k) (hα : α < (n : ℝ))
    (hax : a ≤ x) :
    caputoDerivOrder n α a (fun t ↦ (t - a) ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * (x - a) ^ ((k : ℝ) - α) := by
  have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
  rw [caputoDerivOrder_congr (fun t _ ↦ (Real.rpow_natCast (t - a) k).symm),
    caputoDerivOrder_sub_rpow_of_le hα (by linarith) (hα.trans_le hnk_real) hax,
    Real.Gamma_nat_eq_factorial]

/-! ### Analytic Taylor / Power-Series Expansion of `caputoDerivOrder` -/

/-- **Term-by-term integral series representation of `caputoDerivOrder`**: if $f : \mathbb{R} \to
\mathbb{R}$ admits a formal power series on $B(a, R)$, $\alpha < n$, $a \le x$, and
$\mathrm{ofReal}(x - a) < R$, then the Caputo fractional derivative of $f$ at $x$ is the sum of the
term-by-term fractional integrals of the Taylor series of $f^{(n)}$ about $a$. -/
theorem hasSum_caputoDerivOrder_integral_of_hasFPowerSeriesOnBall {n : ℕ} {α a x : ℝ}
    {R : ENNReal} {p : FormalMultilinearSeries ℝ ℝ ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f p a R) (hα : α < (n : ℝ)) (hax : a ≤ x)
    (hxR : ENNReal.ofReal (x - a) < R) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma ((n : ℝ) - α))⁻¹ *
          ∫ s in a..x,
            iteratedDeriv (n + j) f a * (s - a) ^ j / (j.factorial : ℝ) *
              (x - s) ^ ((n : ℝ) - α - 1))
      (caputoDerivOrder n α a f x) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · set μ : ℝ := (n : ℝ) - α
    have hμ : 0 < μ := sub_pos.mpr hα
    let c : ℕ → ℝ := fun j ↦ iteratedDeriv (n + j) f a / (j.factorial : ℝ)
    let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
    have hq : HasFPowerSeriesOnBall (iteratedDeriv n f) q a R := hf.iteratedDeriv_ofScalars n
    let rNN : ℝ≥0 := ⟨x - a, (sub_pos.mpr hlt).le⟩
    have hr_lt : (rNN : ℝ≥0∞) < q.radius := by
      have hcoe : (rNN : ℝ≥0∞) = ENNReal.ofReal (x - a) :=
        (ENNReal.ofReal_eq_coe_nnreal (sub_pos.mpr hlt).le).symm
      exact (hcoe.trans_lt hxR).trans_le hq.r_le
    have hsum_norm : Summable fun j : ℕ ↦ ‖c j‖ * (x - a) ^ j := by
      convert q.summable_norm_mul_pow hr_lt using 2 with j
      rw [FormalMultilinearSeries.ofScalars_norm]
      rfl
    let ν : Measure ℝ := volume.restrict (Ioo a x)
    let F : ℕ → ℝ → ℝ := fun j s ↦ c j * (s - a) ^ j * (x - s) ^ (μ - 1)
    let bound : ℕ → ℝ → ℝ := fun j s ↦ (‖c j‖ * (x - a) ^ j) * (x - s) ^ (μ - 1)
    have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) ν := fun j ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow j)).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_ne_zero.mpr hs.2.ne')))
    have h_bound : ∀ j : ℕ, ∀ᵐ s ∂ν, ‖F j s‖ ≤ bound j s := fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsa : 0 ≤ s - a := (sub_pos.mpr hs.1).le
      have hxs : 0 < x - s := sub_pos.mpr hs.2
      dsimp [F, bound]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hsa j), abs_of_pos (Real.rpow_pos_of_pos hxs _)]
      gcongr
      linarith [hs.2]
    have bound_summable : ∀ᵐ s ∂ν, Summable fun j : ℕ ↦ bound j s :=
      Eventually.of_forall fun s ↦ hsum_norm.mul_right ((x - s) ^ (μ - 1))
    have bound_integrable : Integrable (fun s : ℝ ↦ ∑' j : ℕ, bound j s) ν := by
      have htsum : (fun s : ℝ ↦ ∑' j : ℕ, bound j s) =
          fun s : ℝ ↦ (∑' j : ℕ, ‖c j‖ * (x - a) ^ j) * (x - s) ^ (μ - 1) := by
        ext s; exact tsum_mul_right
      rw [htsum]
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (μ - 1)) volume 0 (x - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (μ - 1)) volume a x := by
        simpa [sub_self] using (h0.comp_sub_left x).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1).const_mul _
    have h_lim : ∀ᵐ s ∂ν, HasSum (fun j : ℕ ↦ F j s) ((x - s) ^ (μ - 1) * iteratedDeriv n f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hmem : s - a ∈ Metric.eball (0 : ℝ) R := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal (sub_pos.mpr hs.1).le]
        exact (ENNReal.ofReal_le_ofReal (by linarith [hs.2])).trans_lt hxR
      have hpt := hq.hasSum hmem
      simp only [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        add_sub_cancel] at hpt
      simpa only [F, mul_comm ((x - s) ^ (μ - 1))] using hpt.mul_right ((x - s) ^ (μ - 1))
    have hdct := hasSum_integral_of_dominated_convergence bound hF_meas h_bound bound_summable
      bound_integrable h_lim
    have hmul := hdct.mul_left (Real.Gamma μ)⁻¹
    rw [caputoDerivOrder_eq_intervalIntegral n α hax f, intervalIntegral.integral_of_le hax,
      integral_Ioc_eq_integral_Ioo]
    refine hmul.congr_fun fun j ↦ ?_
    rw [intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp [F, c, μ]
    ring

/-- **Analytic power-series representation of `caputoDerivOrder` (`HasSum` form)**: if
$f : \mathbb{R} \to \mathbb{R}$ admits a formal power series on $B(a, R)$, $\alpha < n$,
$a \le x$, and $\mathrm{ofReal}(x - a) < R$, then
$\sum_{j = 0}^\infty \frac{f^{(n + j)}(a)}{\Gamma(n + j + 1 - \alpha)} (x - a)^{n + j - \alpha}$
converges to $({}^C D_{a^+}^{n, \alpha} f)(x)$. -/
theorem hasSum_caputoDerivOrder_of_hasFPowerSeriesOnBall {n : ℕ} {α a x : ℝ} {R : ENNReal}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f p a R)
    (hα : α < (n : ℝ)) (hax : a ≤ x) (hxR : ENNReal.ofReal (x - a) < R) :
    HasSum
      (fun j : ℕ ↦
        iteratedDeriv (n + j) f a * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
          Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α))
      (caputoDerivOrder n α a f x) := by
  refine (hasSum_caputoDerivOrder_integral_of_hasFPowerSeriesOnBall hf hα hax hxR).congr_fun
    fun j ↦ ?_
  have hj_pos : 0 < ((n + j : ℕ) : ℝ) - α := by
    have hnj : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by norm_cast; omega
    linarith
  rcases eq_or_lt_of_le hax with rfl | hlt
  · rw [intervalIntegral.integral_same, mul_zero, sub_self, Real.zero_rpow hj_pos.ne',
      mul_zero, zero_div]
  · have hrl : (Real.Gamma ((n : ℝ) - α))⁻¹ *
        (∫ s in a..x, (x - s) ^ ((n : ℝ) - α - 1) * (s - a) ^ (j : ℝ)) =
        (j.factorial : ℝ) / Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) *
          (x - a) ^ (((n + j : ℕ) : ℝ) - α) := by
      have hpull : (Real.Gamma ((n : ℝ) - α))⁻¹ *
          (∫ s in a..x, (x - s) ^ ((n : ℝ) - α - 1) * (s - a) ^ (j : ℝ)) =
          riemannLiouvilleIntegral ((n : ℝ) - α) a (fun s ↦ (s - a) ^ (j : ℝ)) x := by
        rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hax,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_eq_mul]
        ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα)
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) hlt, Real.Gamma_nat_eq_factorial,
        show (n : ℝ) - α + (j : ℝ) + 1 = ((n + j : ℕ) : ℝ) + 1 - α by push_cast; ring,
        show (n : ℝ) - α + (j : ℝ) = ((n + j : ℕ) : ℝ) - α by push_cast; ring]
    have hrewrite : (∫ s in a..x,
          iteratedDeriv (n + j) f a * (s - a) ^ j / (j.factorial : ℝ) *
            (x - s) ^ ((n : ℝ) - α - 1)) =
        (iteratedDeriv (n + j) f a / (j.factorial : ℝ)) *
          ∫ s in a..x, (x - s) ^ ((n : ℝ) - α - 1) * (s - a) ^ (j : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Real.rpow_natCast]
      ring
    have hfact_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [hrewrite, ← mul_assoc, mul_comm (Real.Gamma ((n : ℝ) - α))⁻¹, mul_assoc, hrl]
    field_simp [hfact_ne]

/-- **Analytic power-series representation of `caputoDerivOrder` (`tsum` form)**: if
$f : \mathbb{R} \to \mathbb{R}$ admits a formal power series on $B(a, R)$, $\alpha < n$,
$a \le x$, and $\mathrm{ofReal}(x - a) < R$, then
$({}^C D_{a^+}^{n, \alpha} f)(x) = \sum_{j = 0}^\infty
\frac{f^{(n + j)}(a)}{\Gamma(n + j + 1 - \alpha)} (x - a)^{n + j - \alpha}$. -/
theorem caputoDerivOrder_eq_tsum_of_hasFPowerSeriesOnBall {n : ℕ} {α a x : ℝ} {R : ENNReal}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f p a R)
    (hα : α < (n : ℝ)) (hax : a ≤ x) (hxR : ENNReal.ofReal (x - a) < R) :
    caputoDerivOrder n α a f x =
      ∑' j : ℕ,
        iteratedDeriv (n + j) f a * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
          Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) :=
  (hasSum_caputoDerivOrder_of_hasFPowerSeriesOnBall hf hα hax hxR).tsum_eq.symm

/-! ### Concrete Positive, Polynomial-Annihilation, and Radius-Sharpness Witnesses -/

private lemma hasFPowerSeriesOnBall_one_div_one_sub_shift (a : ℝ) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ 1 / (1 - (t - a)))
      (FormalMultilinearSeries.ofScalars (𝕜 := ℝ) ℝ 1) a 1 := by
  simpa only [Function.comp_def, zero_add] using
    Real.one_div_one_sub_hasFPowerSeriesOnBall_zero.comp_sub a

private lemma iteratedDeriv_one_div_one_sub_shift_self (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ 1 / (1 - (t - a))) a = (k.factorial : ℝ) := by
  have hf := hasFPowerSeriesOnBall_one_div_one_sub_shift a
  have heq := hasFPowerSeriesOnBall_eq_ofScalars hf
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff k) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars, Pi.one_apply] at hcoeff
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  exact (eq_div_iff hne).mp hcoeff |>.symm.trans (one_mul _)

/-- Concrete positive analytic witness (`HasSum` form): on $[a, a + 1)$ for $\alpha < n$, the
shifted geometric kernel $t \mapsto (1 - (t - a))^{-1}$ has Caputo fractional series
$\sum_{j = 0}^\infty \frac{(n + j)!}{\Gamma(n + j + 1 - \alpha)} (x - a)^{n + j - \alpha}$. -/
theorem hasSum_caputoDerivOrder_one_div_one_sub {n : ℕ} {α a x : ℝ} (hα : α < (n : ℝ))
    (hax : a ≤ x) (hx1 : x - a < 1) :
    HasSum
      (fun j : ℕ ↦
        ((n + j).factorial : ℝ) * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
          Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α))
      (caputoDerivOrder n α a (fun t ↦ 1 / (1 - (t - a))) x) := by
  have hxR : ENNReal.ofReal (x - a) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hx1
  refine (hasSum_caputoDerivOrder_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_one_div_one_sub_shift a) hα hax hxR).congr_fun fun j ↦ ?_
  rw [iteratedDeriv_one_div_one_sub_shift_self]

/-- Concrete positive analytic witness (`tsum` form): for $\alpha < n$, $a \le x$, and
$x - a < 1$,
$({}^C D_{a^+}^{n, \alpha} (t \mapsto (1 - (t - a))^{-1}))(x) =
\sum_{j = 0}^\infty \frac{(n + j)!}{\Gamma(n + j + 1 - \alpha)} (x - a)^{n + j - \alpha}$. -/
theorem caputoDerivOrder_one_div_one_sub {n : ℕ} {α a x : ℝ} (hα : α < (n : ℝ))
    (hax : a ≤ x) (hx1 : x - a < 1) :
    caputoDerivOrder n α a (fun t ↦ 1 / (1 - (t - a))) x =
      ∑' j : ℕ,
        ((n + j).factorial : ℝ) * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
          Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) :=
  (hasSum_caputoDerivOrder_one_div_one_sub hα hax hx1).tsum_eq.symm

/-- Strict positivity witness on the interior $(a, a + 1)$: for $\alpha < n$ and
$x \in (a, a + 1)$, $({}^C D_{a^+}^{n, \alpha} (t \mapsto (1 - (t - a))^{-1}))(x) > 0$. -/
theorem caputoDerivOrder_one_div_one_sub_pos {n : ℕ} {α a x : ℝ} (hα : α < (n : ℝ))
    (hax : a < x) (hx1 : x - a < 1) :
    0 < caputoDerivOrder n α a (fun t ↦ 1 / (1 - (t - a))) x := by
  have hhs := hasSum_caputoDerivOrder_one_div_one_sub (n := n) hα hax.le hx1
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hterm_pos : ∀ j : ℕ, 0 < ((n + j).factorial : ℝ) * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
      Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) := fun j ↦ by
    have hnj : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by norm_cast; omega
    have hG : 0 < Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hfac : 0 < ((n + j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hrpow : 0 < (x - a) ^ (((n + j : ℕ) : ℝ) - α) := Real.rpow_pos_of_pos hxa _
    positivity
  let term : ℕ → ℝ := fun j ↦
    ((n + j).factorial : ℝ) * (x - a) ^ (((n + j : ℕ) : ℝ) - α) /
      Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α)
  have hle : (fun j : ℕ ↦ if j = 0 then term 0 else 0) ≤ term := fun j ↦ by
    dsimp only
    split_ifs with hj
    · exact hj ▸ le_rfl
    · exact (hterm_pos j).le
  exact (hterm_pos 0).trans_le (hasSum_le hle (hasSum_ite_eq 0 (term 0)) hhs)

/-- **Polynomial annihilation witness**: for any natural bound $m \le n$ and coefficients
$c : \mathbb{N} \to \mathbb{R}$, the degree-$< n$ polynomial
$t \mapsto \sum_{k = 0}^{m - 1} c_k (t - a)^k$ is annihilated by `caputoDerivOrder n α a`. -/
theorem caputoDerivOrder_sum_sub_pow_of_lt {n m : ℕ} (hmn : m ≤ n) (c : ℕ → ℝ) (α a x : ℝ) :
    caputoDerivOrder n α a (fun t ↦ ∑ k ∈ Finset.range m, c k * (t - a) ^ k) x = 0 := by
  rw [caputoDerivOrder_def]
  have hzero : iteratedDeriv n (fun t : ℝ ↦ ∑ k ∈ Finset.range m, c k * (t - a) ^ k) = 0 := by
    ext t
    rw [iteratedDeriv_fun_sum fun k _ ↦ by fun_prop, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := (Finset.mem_range.mp hk).trans_le hmn
    have hcomp := congrFun (iteratedDeriv_comp_sub_const n (fun s : ℝ ↦ s ^ k) a) t
    rw [iteratedDeriv_const_mul_field, hcomp, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul, mul_zero]
  rw [hzero, riemannLiouvilleIntegral_zero]

private lemma gamma_add_three_div_two_le_factorial (j : ℕ) :
    Real.Gamma ((j : ℝ) + 3 / 2) ≤ ((j + 1).factorial : ℝ) := by
  induction j with
  | zero =>
    simpa using Real.Gamma_three_div_two_lt_one.le
  | succ j ih =>
    have hpos : (0 : ℝ) < (j : ℝ) + 3 / 2 := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 + 3 / 2 = ((j : ℝ) + 3 / 2) + 1 by ring,
      Real.Gamma_add_one hpos.ne', Nat.factorial_succ, Nat.cast_mul]
    have hG_nn : 0 ≤ Real.Gamma ((j : ℝ) + 3 / 2) := (Real.Gamma_pos_of_pos hpos).le
    have h1 : (j : ℝ) + 3 / 2 ≤ ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul h1 ih hG_nn (by positivity)

/-- **Radius-boundary sharpness witness**: $f(t) = (1 + t)^{-1}$ is smooth on $[0, 1]$ and admits
a convergent Taylor series at $a = 0$ of radius $R = 1$, with a convergent, strictly negative
order-$1/2$ Caputo derivative at $x = 1$, yet at the boundary point $x = 1$ ($\mathrm{ofReal}(1) =
R$) its formal Caputo series diverges (`¬ Summable`). -/
theorem not_summable_caputoDerivOrder_series_one_div_one_add_at_one :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ 1 / (1 + t))
      (FormalMultilinearSeries.ofScalars ℝ (fun j ↦ (-1 : ℝ) ^ j)) 0 1 ∧
    caputoDerivOrder 1 (1 / 2) 0 (fun t : ℝ ↦ 1 / (1 + t)) 1 < 0 ∧
    ¬ Summable (fun j : ℕ ↦
        iteratedDeriv (1 + j) (fun t : ℝ ↦ 1 / (1 + t)) 0 *
          (1 - (0 : ℝ)) ^ (((1 + j : ℕ) : ℝ) - 1 / 2) /
          Real.Gamma (((1 + j : ℕ) : ℝ) + 1 - 1 / 2)) := by
  have hfps : HasFPowerSeriesOnBall (fun t : ℝ ↦ 1 / (1 + t))
      (FormalMultilinearSeries.ofScalars ℝ (fun j ↦ (-1 : ℝ) ^ j)) 0 1 := by
    let u : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    have h0 := Real.one_div_one_sub_hasFPowerSeriesOnBall_zero
    rw [← map_zero u] at h0
    have hcomp := h0.compContinuousLinearMap
    have hu_norm : (1 : ℝ≥0∞) / ‖u‖ₑ = 1 := by
      have hn : ‖u‖ = 1 := by simp [u]
      simp [eNorm_eq_nnNorm, ← norm_toNNReal, hn]
    have hser : (FormalMultilinearSeries.ofScalars (𝕜 := ℝ) ℝ 1).compContinuousLinearMap u =
        FormalMultilinearSeries.ofScalars ℝ (fun j ↦ (-1 : ℝ) ^ j) := by
      simpa [u] using FormalMultilinearSeries.ofScalars_comp_neg_id (E := ℝ) (c := (1 : ℕ → ℝ))
    rw [hu_norm, hser] at hcomp
    refine hcomp.congr fun t _ ↦ ?_
    simp [u, sub_neg_eq_add]
  refine ⟨hfps, ?_, ?_⟩
  · have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 1 / (1 + s)) (-((1 + t) ^ 2)⁻¹) t := by
      intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      have hd := ((hasDerivAt_id' t).const_add (1 : ℝ)).inv hpos
      have heq : (fun s : ℝ ↦ 1 / (1 + s)) = fun s ↦ (1 + s)⁻¹ := by
        ext s; exact one_div (1 + s)
      rw [heq]
      exact hd.congr_deriv (by ring)
    have hneg : caputoDerivOrder 1 (1 / 2) 0 (fun t : ℝ ↦ 1 / (1 + t)) 1 =
        -riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹) 1 := by
      rw [caputoDerivOrder_def, Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        iteratedDeriv_one, ← riemannLiouvilleIntegral_neg]
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [Pi.neg_apply]
      exact (hder t (Ioo_subset_Icc_self ht)).deriv
    rw [hneg, neg_lt_zero]
    have hcont : ContinuousOn (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹) (Icc 0 1) := by
      refine ContinuousOn.inv₀ ?_ fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
      exact ((continuous_const.add continuous_id).pow 2).continuousOn
    have hmono : riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ (4 : ℝ)⁻¹) 1 ≤
        riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹) 1 := by
      refine riemannLiouvilleIntegral_mono_on (by norm_num)
        (ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const)
        (ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hcont) fun t ht ↦ ?_
      have h1t : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith [ht.1])
      rw [inv_le_inv₀ (by norm_num) h1t]
      nlinarith [ht.1, ht.2]
    have hpos_const : 0 < riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ (4 : ℝ)⁻¹) 1 := by
      rw [riemannLiouvilleIntegral_const (by norm_num) zero_le_one ((4 : ℝ)⁻¹), smul_eq_mul]
      have hG : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    exact hpos_const.trans_le hmono
  · intro hsum
    have hnorm := hsum.norm
    have hlim := hnorm.tendsto_atTop_zero
    have hge_one : ∀ j : ℕ, 1 ≤ ‖iteratedDeriv (1 + j) (fun t : ℝ ↦ 1 / (1 + t)) 0 *
        (1 - (0 : ℝ)) ^ (((1 + j : ℕ) : ℝ) - 1 / 2) /
        Real.Gamma (((1 + j : ℕ) : ℝ) + 1 - 1 / 2)‖ := by
      intro j
      have heq := hasFPowerSeriesOnBall_eq_ofScalars hfps
      have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff (1 + j)) heq
      simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
      have hne : ((1 + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hiter : iteratedDeriv (1 + j) (fun t : ℝ ↦ 1 / (1 + t)) 0 =
          (-1 : ℝ) ^ (1 + j) * ((1 + j).factorial : ℝ) :=
        ((eq_div_iff hne).mp hcoeff).symm
      have hG_arg : ((1 + j : ℕ) : ℝ) + 1 - 1 / 2 = (j : ℝ) + 3 / 2 := by push_cast; ring
      have hG_pos : 0 < Real.Gamma ((j : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
      rw [hiter, sub_zero, Real.one_rpow, mul_one, hG_arg, Real.norm_eq_abs, abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), abs_of_pos hG_pos,
        one_le_div hG_pos, add_comm 1 j]
      exact gamma_add_three_div_two_le_factorial j
    have hev := hlim.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨j, hj⟩ := hev.exists
    linarith [hge_one j, mem_Iio.mp hj]

end MeasureTheory
