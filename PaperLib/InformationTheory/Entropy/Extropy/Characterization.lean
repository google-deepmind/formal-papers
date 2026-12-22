module

public import PaperLib.InformationTheory.Entropy.Extropy.OrderStatistics

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf.Density
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.Probability.Quantile

/-!
# Characterization of Distributions by Order-Statistic Extropy and Past Extropy

This module establishes uniqueness and shift-uniqueness characterizations of absolutely continuous
probability distributions on `ℝ` via the extropy and past extropy of their sample maxima:

- `PaperLib.InformationTheory.extropy_maxOrderStatMeasure_eq_integral_quantile`:
  quantile-integral representation
  $J(X_{n:n}) = -\frac{n^2}{2} \int_0^1 u^{2n-2} f(F^{-1}(u))\,\mathrm{d}u$;
- `PaperLib.InformationTheory.ae_eq_zero_Ioo_of_forall_integral_even_pow_mul_eq_zero`:
  even-moment completeness lemma on $(0, 1)$ via the $v = u^2$ Jacobian change of variables and
  exponential moment determinacy;
- `PaperLib.InformationTheory.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq` and
  `PaperLib.InformationTheory.eq_of_forall_extropy_maxOrderStatMeasure_eq`: equality of
  $J(X_{n:n})$ for all $n \ge 1$ determines a smooth open-interval density law up to translation,
  and uniquely when the lower support endpoints coincide;
- `PaperLib.InformationTheory.eq_of_forall_pastExtropy_maxOrderStatMeasure_eq` and
  `PaperLib.InformationTheory.eq_of_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg`:
  equality of $J({}_t X_{n:n})$ for all $n \ge 1$ and all $t$ (assuming bounded-below support, or
  nonnegativity with $t \ge 0$) determines the distribution uniquely.

The `Witnesses` section supplies closed-form maximum order-statistic extropy formulas for uniform
laws (`extropy_maxOrderStatMeasure_uniformMeasure`,
`pastExtropy_maxOrderStatMeasure_uniformMeasure_le`,
`pastExtropy_maxOrderStatMeasure_uniformMeasure_Ioc`,
`pastExtropy_maxOrderStatMeasure_uniformMeasure_ge`) and explicit separating witnesses demonstrating
why common lower support bounds (for extropy) and bounded-below support (for past extropy) are
essential.

## Main results

- `PaperLib.InformationTheory.extropy_maxOrderStatMeasure_eq_integral_quantile`
- `PaperLib.InformationTheory.ae_eq_zero_Ioo_of_forall_integral_even_pow_mul_eq_zero`
- `PaperLib.InformationTheory.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq`
- `PaperLib.InformationTheory.eq_of_forall_extropy_maxOrderStatMeasure_eq`
- `PaperLib.InformationTheory.eq_of_forall_pastExtropy_maxOrderStatMeasure_eq`
- `PaperLib.InformationTheory.eq_of_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg`

## References

- Guoxin Qiu, *The extropy of order statistics and record values*, Statistics & Probability Letters
  120 (2017), 107–115, DOI `10.1016/j.spl.2016.09.016`.
- Shilpa Bansal and Nitin Gupta, *Weighted extropies and past extropy of order statistics and
  $k$-record values*, Communications in Statistics - Theory and Methods (2021),
  DOI `10.1080/03610926.2020.1853773`.
- Herbert A. David and Haikady N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons (2003),
  DOI `10.1002/0471722162`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York (2007),
  DOI `10.1007/978-0-387-34675-5`.
* Osman Kamari, Francesco Buono, *On extropy of past lifetime distribution*, arXiv:2009.02056
  (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Quantile Representation and Even-Moment Completeness on `(0, 1)` -/

section QuantileCompleteness

/-- **Quantile-integral formula for extropy of the sample maximum.** For `1 ≤ n` and any
probability law `μ` presented by a nonnegative density `f`,
`extropy (maxOrderStatMeasure n μ) = -(n^2 / 2) * ∫ u in Ioo 0 1, u^(2*n - 2) * f (μ.quantile u)`.
-/
theorem extropy_maxOrderStatMeasure_eq_integral_quantile {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    extropy (maxOrderStatMeasure n μ) =
      -((n : ℝ) ^ 2 / 2) * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * n - 2) * f (μ.quantile u) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  rw [extropy_maxOrderStatMeasure_eq_integral hn hμ hfm hnn]
  congr 1
  let g : ℝ → ℝ := fun x ↦ cdf μ x ^ (2 * n - 2) * f x
  have h1 : ∫ x, f x ^ 2 * cdf μ x ^ (2 * n - 2) = ∫ x, g x ∂μ := by
    rw [hμ, TauCeti.MeasureTheory.integral_withDensity_ofReal hfm hnn]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [g]
    rw [← hμ]
    ring
  have hmp : MeasurePreserving μ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ :=
    Measure.measurePreserving_quantile μ
  have hgm_vol : AEMeasurable g volume :=
    (((monotone_cdf μ).measurable.aemeasurable).pow_const _).mul hfm
  have hgm_μ : AEStronglyMeasurable g ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
    rw [hmp.map_eq]
    exact hgm_vol.aestronglyMeasurable.mono_ac (hμ ▸ withDensity_absolutelyContinuous _ _)
  have h2 : ∫ x, g x ∂μ = ∫ u in Set.Ioo (0 : ℝ) 1, g (μ.quantile u) := by
    calc ∫ x, g x ∂μ
        = ∫ x, g x ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
          rw [hmp.map_eq]
      _ = ∫ u in Set.Ioo (0 : ℝ) 1, g (μ.quantile u) :=
          integral_map hmp.measurable.aemeasurable hgm_μ
  have h3 : ∫ u in Set.Ioo (0 : ℝ) 1, g (μ.quantile u) =
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * n - 2) * f (μ.quantile u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp [g]
    rw [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2]
  rw [h1, h2, h3]

/-- **Even-moment completeness on `(0, 1)`.** An integrable function `h` on `Ioo 0 1` whose even
polynomial moments `∫ u in Ioo 0 1, u^(2 * m) * h u` vanish for all `m : ℕ` vanishes almost
everywhere on `Ioo 0 1`. -/
theorem ae_eq_zero_Ioo_of_forall_integral_even_pow_mul_eq_zero {h : ℝ → ℝ}
    (hint : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume)
    (hmom : ∀ m : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * m) * h u = 0) :
    h =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
  let s : Set ℝ := Set.Ioo (0 : ℝ) 1
  let φ : ℝ → ℝ := fun u ↦ u ^ 2
  have himage : φ '' s = s := by
    ext v
    simp only [mem_image, mem_Ioo, s, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨Real.sqrt v, ⟨Real.sqrt_pos.mpr hv0, ?_⟩, Real.sq_sqrt hv0.le⟩
      simpa using Real.sqrt_lt_sqrt hv0.le hv1
  have hinj : InjOn φ s := fun u₁ hu₁ u₂ hu₂ heq ↦
    (sq_eq_sq₀ hu₁.1.le hu₂.1.le).mp heq
  have hφ_deriv : ∀ u ∈ s, HasDerivWithinAt φ (2 * u) s u := fun u _ ↦
    (hasDerivAt_pow 2 u).hasDerivWithinAt.congr_deriv (by simp)
  let k : ℝ → ℝ := fun v ↦ if 0 < v then h (Real.sqrt v) / (2 * Real.sqrt v) else 0
  have hk_comp : s.EqOn (fun u ↦ |(2 : ℝ) * u| • k (φ u)) h := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hsq0 : 0 < u ^ 2 := sq_pos_of_pos hu0
    have h2u : (2 : ℝ) * u ≠ 0 := by linarith
    dsimp [φ, k]
    rw [ite_eq_left hsq0, Real.sqrt_sq hu0.le,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * u)]
    field_simp
  have hint_k_comp : IntegrableOn (fun u ↦ |(2 : ℝ) * u| • k (φ u)) s volume :=
    hint.congr_fun hk_comp.symm measurableSet_Ioo
  have hint_k : IntegrableOn k s volume := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hinj k
    rw [himage] at hiff
    exact hiff.mpr hint_k_comp
  have hexp_k : Integrable (fun v ↦ Real.exp (1 * |v|) * k v) (volume.restrict s) := by
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ Real.exp (1 * |v|) * k v)
        (volume.restrict s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hint_k.aestronglyMeasurable
    refine (hint_k.norm.const_mul (Real.exp 1)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_abs : |v| ≤ 1 := by
      rw [abs_of_pos hv.1]
      exact hv.2.le
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  have hmom_k : ∀ m : ℕ, ∫ v in s, v ^ m * k v = 0 := by
    intro m
    have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hinj (fun v ↦ v ^ m * k v)
    rw [himage] at heq
    rw [heq]
    have hcongr : s.EqOn (fun u ↦ |(2 : ℝ) * u| • (φ u ^ m * k (φ u)))
        (fun u ↦ u ^ (2 * m) * h u) := by
      intro u hu
      have hku : |(2 : ℝ) * u| * k (u ^ 2) = h u := by
        simpa [φ, smul_eq_mul] using hk_comp hu
      dsimp [φ]
      calc |(2 : ℝ) * u| * ((u ^ 2) ^ m * k (u ^ 2))
          = (u ^ 2) ^ m * (|(2 : ℝ) * u| * k (u ^ 2)) := by ring
        _ = (u ^ 2) ^ m * h u := by rw [hku]
        _ = u ^ (2 * m) * h u := by rw [← pow_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    exact hmom m
  have hk_ae0 : k =ᵐ[volume.restrict s] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero k ⟨1, zero_lt_one, hexp_k⟩ hmom_k
  have hint_abs_k : ∫ v in s, |k v| = 0 := by
    have hae : (fun v ↦ |k v|) =ᵐ[volume.restrict s] fun _ ↦ (0 : ℝ) :=
      hk_ae0.mono fun v hv ↦ by simp [hv]
    rw [integral_congr_ae hae, integral_zero]
  have hint_abs_h : ∫ u in s, |h u| = 0 := by
    have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hinj (fun v ↦ |k v|)
    rw [himage] at heq
    have hcongr : s.EqOn (fun u ↦ |(2 : ℝ) * u| • |k (φ u)|) (fun u ↦ |h u|) := by
      intro u hu
      have hku : |(2 : ℝ) * u| * k (φ u) = h u := by
        simpa [smul_eq_mul] using hk_comp hu
      have h2u_pos : 0 < (2 : ℝ) * u := by linarith [hu.1]
      rw [abs_of_pos h2u_pos] at hku
      dsimp only
      rw [smul_eq_mul, ← abs_mul, hku]
    rw [← setIntegral_congr_fun measurableSet_Ioo hcongr, ← heq]
    exact hint_abs_k
  have hae_abs : (fun u ↦ |h u|) =ᵐ[volume.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint.abs).mp hint_abs_h
  filter_upwards [hae_abs] with u hu
  exact abs_eq_zero.mp hu

end QuantileCompleteness

/-! ### Uniqueness Theorems for Smooth Open-Interval Densities -/

section Uniqueness

private lemma strictMonoOn_cdf_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {I : Set ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (hI_ord : I.OrdConnected)
    (hf_pos : ∀ x ∈ I, 0 < f x) : StrictMonoOn (cdf μ) I := by
  intro x hx y hy hxy
  have hf_int : Integrable f volume := TauCeti.MeasureTheory.integrable_of_eq_withDensity hμ hfm hnn
  have hsub : cdf μ y - cdf μ x = ∫ t in Set.Ioc x y, f t := by
    rw [TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn x y,
      intervalIntegral.integral_of_le hxy.le]
  have hIoc_sub : Set.Ioc x y ⊆ I :=
    Set.Ioc_subset_Icc_self.trans (hI_ord.out hx hy)
  have hpos_int : 0 < ∫ t in Set.Ioc x y, f t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn) hf_int.integrableOn]
    have hinter : Set.Ioc x y ⊆ Function.support f ∩ Set.Ioc x y := fun z hz ↦
      ⟨Function.mem_support.mpr (hf_pos z (hIoc_sub hz)).ne', hz⟩
    refine lt_of_lt_of_le ?_ (measure_mono hinter)
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hxy
  linarith

private lemma ae_sInf_le_of_ae_mem {μ : Measure ℝ} {I : Set ℝ} (hμ_I : ∀ᵐ x ∂μ, x ∈ I)
    (hI_bdd : BddBelow I) : ∀ᵐ x ∂μ, sInf I ≤ x := by
  filter_upwards [hμ_I] with x hx
  exact csInf_le hI_bdd hx

private lemma exists_Ioo_subset_of_sInf_lt {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) {t : ℝ} (hc : sInf I < t) :
    ∃ y w : ℝ, y < w ∧ w < t ∧ Set.Ioo y w ⊆ I ∩ Set.Iio t := by
  obtain ⟨y, hyI, hyt⟩ := exists_lt_of_csInf_lt hI_ne hc
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hI_open y hyI
  let w : ℝ := min ((y + t) / 2) (y + δ / 2)
  have hyw : y < w := lt_min (by linarith) (by linarith)
  have hwt : w < t := (min_le_left _ _).trans_lt (by linarith)
  have hw_ball : w ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyw)]
    exact (sub_le_sub_right (min_le_right _ _) y).trans_lt (by linarith)
  have hwI : w ∈ I := hball hw_ball
  refine ⟨y, w, hyw, hwt, fun z hz ↦ ⟨?_, hz.2.trans hwt⟩⟩
  exact (hI_ord.out hyI hwI) ⟨hz.1.le, hz.2.le⟩

private lemma cdf_pos_of_sInf_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {I : Set ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (hf_pos : ∀ x ∈ I, 0 < f x) {t : ℝ} (hc : sInf I < t) : 0 < cdf μ t := by
  obtain ⟨y, w, hyw, hwt, hsub⟩ := exists_Ioo_subset_of_sInf_lt hI_open hI_ord hI_ne hc
  have hmono := strictMonoOn_cdf_of_eq_withDensity hμ hfm hnn hI_ord hf_pos
  let a : ℝ := (2 * y + w) / 3
  let b : ℝ := (y + 2 * w) / 3
  have ha_mem : a ∈ Set.Ioo y w := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_mem : b ∈ Set.Ioo y w := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hab : a < b := by dsimp [a, b]; linarith
  have hbt : b < t := (hsub hb_mem).2
  have hcdf_lt : cdf μ a < cdf μ b := hmono (hsub ha_mem).1 (hsub hb_mem).1 hab
  exact ((cdf_nonneg μ a).trans_lt hcdf_lt).trans_le (monotone_cdf μ hbt.le)

private lemma measure_Iio_eq_zero_of_le_sInf {μ : Measure ℝ} {I : Set ℝ}
    (hμ_I : ∀ᵐ x ∂μ, x ∈ I) (hI_bdd : BddBelow I) {t : ℝ} (ht : t ≤ sInf I) :
    μ (Set.Iio t) = 0 := by
  have hsub : Set.Iio t ⊆ Iᶜ := fun x hxt hxI ↦
    not_lt_of_ge (csInf_le hI_bdd hxI) (hxt.trans_le ht)
  exact measure_mono_null hsub (ae_iff.mp hμ_I)

private lemma pastExtropy_lt_zero_of_sInf_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {I : Set ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (hf_pos : ∀ x ∈ I, 0 < f x) {t : ℝ}
    (hsq_t : IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume) (hc : sInf I < t) :
    pastExtropy μ t < 0 := by
  have htF : 0 < cdf μ t := cdf_pos_of_sInf_lt hμ hfm hnn hI_open hI_ord hI_ne hf_pos hc
  obtain ⟨y, w, hyw, _, hsub⟩ := exists_Ioo_subset_of_sInf_lt hI_open hI_ord hI_ne hc
  have hint_pos : 0 < ∫ x in Set.Iio t, f x ^ 2 := by
    have hnn_sq : 0 ≤ᵐ[volume.restrict (Set.Iio t)] fun x ↦ f x ^ 2 :=
      ae_restrict_of_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_sq hsq_t]
    have hinter : Set.Ioo y w ⊆ Function.support (fun x ↦ f x ^ 2) ∩ Set.Iio t := fun z hz ↦
      ⟨Function.mem_support.mpr (pow_ne_zero 2 (hf_pos z (hsub hz).1).ne'), (hsub hz).2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hinter)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hyw
  rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t]
  have hcoef_neg : -(1 / (2 * cdf μ t ^ 2)) < 0 := neg_neg_of_pos (by positivity)
  exact mul_neg_of_neg_of_pos hcoef_neg hint_pos

private lemma pastExtropy_lt_zero_iff_sInf_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {I : Set ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (hμ_I : ∀ᵐ x ∂μ, x ∈ I) (hf_pos : ∀ x ∈ I, 0 < f x) (hI_bdd : BddBelow I) {t : ℝ}
    (hsq_t : IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume) :
    pastExtropy μ t < 0 ↔ sInf I < t := by
  constructor
  · intro hlt
    by_contra! ht
    have hμ0 : μ (Set.Iio t) = 0 := measure_Iio_eq_zero_of_le_sInf hμ_I hI_bdd ht
    rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero hμ0] at hlt
    simp at hlt
  · exact pastExtropy_lt_zero_of_sInf_lt hμ hfm hnn hI_open hI_ord hI_ne hf_pos hsq_t

private lemma integrableOn_comp_quantile_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) :
    IntegrableOn (fun u ↦ f (μ.quantile u)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hf_int : Integrable f μ := by
    rw [hμ, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hfm hnn]
    simpa [smul_eq_mul, sq] using hsq
  have hmp := Measure.measurePreserving_quantile μ
  exact (hmp.integrable_comp hf_int.aestronglyMeasurable).2 hf_int

private lemma exists_eqOn_Ioo_quantile_add_const_of_forall_extropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : Integrable (fun x ↦ f x ^ 2) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : Integrable (fun x ↦ g x ^ 2) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) :
    ∃ C : ℝ, (Set.Ioo (0 : ℝ) 1).EqOn ν.quantile (fun u ↦ μ.quantile u + C) := by
  have hmono₁ : StrictMonoOn (cdf μ) I₁ :=
    strictMonoOn_cdf_of_eq_withDensity hμ hfm hnn hI₁_ord hf_pos
  have hmono₂ : StrictMonoOn (cdf ν) I₂ :=
    strictMonoOn_cdf_of_eq_withDensity hν hgm gnn hI₂_ord hg_pos
  have hmaps₁ : MapsTo μ.quantile (Set.Ioo 0 1) I₁ := fun _ hu ↦
    hI₁_ord.quantile_mem hμ_I₁ hu.1 hu.2
  have hmaps₂ : MapsTo ν.quantile (Set.Ioo 0 1) I₂ := fun _ hu ↦
    hI₂_ord.quantile_mem hν_I₂ hu.1 hu.2
  have hcont_q₁ : ContinuousOn μ.quantile (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile_of_strictMonoOn μ hI₁_ord hmono₁ hmaps₁
  have hcont_q₂ : ContinuousOn ν.quantile (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile_of_strictMonoOn ν hI₂_ord hmono₂ hmaps₂
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hderiv_q₁ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ.quantile (f (μ.quantile u))⁻¹ u := by
    intro u hu
    refine HasDerivAt.of_local_left_inverse (hcont_q₁.continuousAt (isOpen_Ioo.mem_nhds hu))
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn
        (hf_cont.continuousAt (hI₁_open.mem_nhds (hmaps₁ hu))))
      (hf_pos _ (hmaps₁ hu)).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact Measure.cdf_quantile_of_noAtoms μ hv.1 hv.2
  have hderiv_q₂ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ν.quantile (g (ν.quantile u))⁻¹ u := by
    intro u hu
    refine HasDerivAt.of_local_left_inverse (hcont_q₂.continuousAt (isOpen_Ioo.mem_nhds hu))
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hν hgm gnn
        (hg_cont.continuousAt (hI₂_open.mem_nhds (hmaps₂ hu))))
      (hg_pos _ (hmaps₂ hu)).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact Measure.cdf_quantile_of_noAtoms ν hv.1 hv.2
  have hint₁ : IntegrableOn (fun u ↦ f (μ.quantile u)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_comp_quantile_Ioo hμ hfm hnn hsq₁
  have hint₂ : IntegrableOn (fun u ↦ g (ν.quantile u)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_comp_quantile_Ioo hν hgm gnn hsq₂
  let h : ℝ → ℝ := fun u ↦ f (μ.quantile u) - g (ν.quantile u)
  have hmom : ∀ m : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * m) * h u = 0 := by
    intro m
    have hJn := hJ (m + 1) (by omega)
    rw [extropy_maxOrderStatMeasure_eq_integral_quantile (by omega) hμ hfm hnn,
      extropy_maxOrderStatMeasure_eq_integral_quantile (by omega) hν hgm gnn] at hJn
    have hpow_eq : 2 * (m + 1) - 2 = 2 * m := by omega
    have hcoeff : -(((m + 1 : ℕ) : ℝ) ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have hint_eq : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * m) * f (μ.quantile u) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 * m) * g (ν.quantile u) := by
      rw [hpow_eq] at hJn
      exact mul_left_cancel₀ hcoeff hJn
    have hpow_bdd : ∀ {k : ℝ → ℝ}, IntegrableOn k (Set.Ioo (0 : ℝ) 1) volume →
        IntegrableOn (fun u ↦ u ^ (2 * m) * k u) (Set.Ioo (0 : ℝ) 1) volume := by
      intro k hk
      refine hk.norm.mono'
        (((continuous_pow (2 * m)).aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          hk.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_abs : |u| ≤ 1 := by
        rw [abs_of_pos hu.1]
        exact hu.2.le
      rw [norm_mul, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg u) hu_abs)
    have hint_f := hpow_bdd hint₁
    have hint_g := hpow_bdd hint₂
    have hsub : (fun u ↦ u ^ (2 * m) * h u) =
        (fun u ↦ u ^ (2 * m) * f (μ.quantile u) - u ^ (2 * m) * g (ν.quantile u)) := by
      funext u; dsimp [h]; ring
    rw [hsub, integral_sub hint_f hint_g, hint_eq, sub_self]
  have hae_fg : (fun u ↦ f (μ.quantile u)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ g (ν.quantile u) := by
    have hae0 := ae_eq_zero_Ioo_of_forall_integral_even_pow_mul_eq_zero (hint₁.sub hint₂) hmom
    filter_upwards [hae0] with u hu
    exact sub_eq_zero.mp hu
  have hEqOn_fg : (Set.Ioo (0 : ℝ) 1).EqOn (fun u ↦ f (μ.quantile u)) (fun u ↦ g (ν.quantile u)) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_fg isOpen_Ioo
      (hf_cont.comp hcont_q₁ hmaps₁) (hg_cont.comp hcont_q₂ hmaps₂)
  have hdiff₁ : DifferentiableOn ℝ μ.quantile (Set.Ioo 0 1) := fun u hu ↦
    (hderiv_q₁ u hu).differentiableAt.differentiableWithinAt
  have hdiff₂ : DifferentiableOn ℝ ν.quantile (Set.Ioo 0 1) := fun u hu ↦
    (hderiv_q₂ u hu).differentiableAt.differentiableWithinAt
  have hderiv_eq : (Set.Ioo (0 : ℝ) 1).EqOn (deriv ν.quantile) (deriv μ.quantile) := by
    intro u hu
    have hequ : f (μ.quantile u) = g (ν.quantile u) := hEqOn_fg hu
    rw [(hderiv_q₂ u hu).deriv, (hderiv_q₁ u hu).deriv, ← hequ]
  exact isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo hdiff₂ hdiff₁ hderiv_eq

/-- **Location-shift characterization via extropy of the sample maximum.** Suppose probability
laws `μ` and `ν` on `ℝ` are presented by square-integrable nonnegative densities `f` and `g` that
are strictly positive and continuous on open intervals `I₁` and `I₂` of full measure. If
`extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)` for all `n ≥ 1`, then
`ν = μ.map (· + C)` for some translation constant `C : ℝ`. -/
theorem eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : Integrable (fun x ↦ f x ^ 2) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : Integrable (fun x ↦ g x ^ 2) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) :
    ∃ C : ℝ, ν = μ.map (· + C) := by
  obtain ⟨C, hC⟩ :=
    exists_eqOn_Ioo_quantile_add_const_of_forall_extropy_maxOrderStatMeasure_eq
      hμ hfm hnn hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos
      hν hgm gnn hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos hJ
  refine ⟨C, ?_⟩
  have hae : ν.quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u ↦ μ.quantile u + C :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hC)
  calc ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map ν.quantile :=
        (Measure.map_quantile_volume_Ioo ν).symm
    _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ μ.quantile u + C) :=
        Measure.map_congr hae
    _ = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile).map (· + C) :=
        (Measure.map_map (measurable_add_const C) (Measure.measurable_quantile μ)).symm
    _ = μ.map (· + C) := by rw [Measure.map_quantile_volume_Ioo μ]

/-- **Uniqueness characterization via extropy of the sample maximum.** Under the hypotheses of
`eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq`, if in addition `I₁` and `I₂` are
bounded below with common infimum `sInf I₁ = sInf I₂`, then `μ = ν`. -/
theorem eq_of_forall_extropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : Integrable (fun x ↦ f x ^ 2) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hI₁_bdd : BddBelow I₁)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : Integrable (fun x ↦ g x ^ 2) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hI₂_bdd : BddBelow I₂)
    (hsInf : sInf I₁ = sInf I₂)
    (hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) :
    μ = ν := by
  obtain ⟨C, hC⟩ :=
    exists_eqOn_Ioo_quantile_add_const_of_forall_extropy_maxOrderStatMeasure_eq
      hμ hfm hnn hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos
      hν hgm gnn hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos hJ
  have hI₁_ne : I₁.Nonempty := hμ_I₁.exists
  have hI₂_ne : I₂.Nonempty := hν_I₂.exists
  have hlim₁ : Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[>] 0) (𝓝 ((sInf I₁ : ℝ) : EReal)) :=
    Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos μ
      (ae_sInf_le_of_ae_mem hμ_I₁ hI₁_bdd)
      fun x hx ↦ cdf_pos_of_sInf_lt hμ hfm hnn hI₁_open hI₁_ord hI₁_ne hf_pos hx
  have hlim₂ : Tendsto (fun u ↦ (ν.quantile u : EReal)) (𝓝[>] 0) (𝓝 ((sInf I₂ : ℝ) : EReal)) :=
    Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos ν
      (ae_sInf_le_of_ae_mem hν_I₂ hI₂_bdd)
      fun x hx ↦ cdf_pos_of_sInf_lt hν hgm gnn hI₂_open hI₂_ord hI₂_ne hg_pos hx
  have hlim₁_real : Tendsto μ.quantile (𝓝[>] 0) (𝓝 (sInf I₁)) :=
    EReal.tendsto_coe.mp hlim₁
  have hlim₂_real : Tendsto ν.quantile (𝓝[>] 0) (𝓝 (sInf I₂)) :=
    EReal.tendsto_coe.mp hlim₂
  have hlim_shift : Tendsto ν.quantile (𝓝[>] 0) (𝓝 (sInf I₁ + C)) := by
    refine (hlim₁_real.add_const C).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact (hC hu).symm
  have hC0 : C = 0 := by
    have heq := tendsto_nhds_unique hlim₂_real hlim_shift
    linarith
  have hae : ν.quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] μ.quantile :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ by simp [hC hu, hC0])
  calc μ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile :=
        (Measure.map_quantile_volume_Ioo μ).symm
    _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map ν.quantile :=
        Measure.map_congr hae.symm
    _ = ν := Measure.map_quantile_volume_Ioo ν

private lemma cond_Iio_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    ProbabilityTheory.cond μ (Set.Iio t) = volume.withDensity
      fun x ↦ ENNReal.ofReal ((Set.Iio t).indicator (fun x ↦ f x / cdf μ t) x) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hmeas_Iio : μ (Set.Iio t) = ENNReal.ofReal (cdf μ t) := by
    rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton t)), ← ofReal_cdf μ t]
  have hcond : ProbabilityTheory.cond μ (Set.Iio t) =
      volume.withDensity ((ENNReal.ofReal (cdf μ t))⁻¹ •
        (Set.Iio t).indicator fun x ↦ ENNReal.ofReal (f x)) := by
    calc ProbabilityTheory.cond μ (Set.Iio t)
        = (ENNReal.ofReal (cdf μ t))⁻¹ • μ.restrict (Set.Iio t) := by
            rw [ProbabilityTheory.cond, hmeas_Iio]
      _ = (ENNReal.ofReal (cdf μ t))⁻¹ •
            ((volume.restrict (Set.Iio t)).withDensity fun x ↦ ENNReal.ofReal (f x)) := by
            rw [hμ, restrict_withDensity measurableSet_Iio]
      _ = (ENNReal.ofReal (cdf μ t))⁻¹ •
            volume.withDensity ((Set.Iio t).indicator fun x ↦ ENNReal.ofReal (f x)) := by
            rw [← withDensity_indicator measurableSet_Iio]
      _ = volume.withDensity ((ENNReal.ofReal (cdf μ t))⁻¹ •
            (Set.Iio t).indicator fun x ↦ ENNReal.ofReal (f x)) :=
            (withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr htF).ne')).symm
  rw [hcond]
  refine withDensity_congr_ae ?_
  filter_upwards [hnn] with x hfx
  by_cases hxt : x < t
  · rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxt, Set.indicator_of_mem hxt,
      div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr htF.le),
      ENNReal.ofReal_inv_of_pos htF]
  · simp [hxt]

private lemma sInf_inter_Iio_eq {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_bdd : BddBelow I) {t : ℝ} (ht : sInf I < t) :
    sInf (I ∩ Set.Iio t) = sInf I := by
  have hne : (I ∩ Set.Iio t).Nonempty := by
    obtain ⟨y, hyI, hyt⟩ := exists_lt_of_csInf_lt hI_ne ht
    exact ⟨y, hyI, hyt⟩
  refine le_antisymm ?_ (csInf_le_csInf hI_bdd hne Set.inter_subset_left)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : sInf I < min (sInf I + ε) t := lt_min (by linarith) ht
  obtain ⟨y, hyI, hy_lt⟩ := exists_lt_of_csInf_lt hI_ne hlt
  exact (csInf_le (hI_bdd.mono Set.inter_subset_left)
    ⟨hyI, hy_lt.trans_le (min_le_right _ _)⟩).trans_lt (hy_lt.trans_le (min_le_left _ _))

/-- **Uniqueness characterization via past extropy of the sample maximum.** Suppose probability
laws `μ` and `ν` on `ℝ` are presented by nonnegative densities `f` and `g` that are strictly
positive and continuous on bounded-below open intervals `I₁` and `I₂` of full measure, with `f^2`
and `g^2` integrable on every left ray `Iio t`. If
`pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t` for all
`t : ℝ` and `n ≥ 1`, then `μ = ν`. -/
theorem eq_of_forall_pastExtropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : ∀ t : ℝ, IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hI₁_bdd : BddBelow I₁)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : ∀ t : ℝ, IntegrableOn (fun x ↦ g x ^ 2) (Set.Iio t) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hI₂_bdd : BddBelow I₂)
    (hJ : ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t) :
    μ = ν := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hI₁_ne : I₁.Nonempty := hμ_I₁.exists
  have hI₂_ne : I₂.Nonempty := hν_I₂.exists
  have hsInf_eq : sInf I₁ = sInf I₂ := by
    have hlt_iff : ∀ t : ℝ, sInf I₁ < t ↔ sInf I₂ < t := fun t ↦ by
      rw [← pastExtropy_lt_zero_iff_sInf_lt hμ hfm hnn hI₁_open hI₁_ord hI₁_ne hμ_I₁ hf_pos hI₁_bdd
          (hsq₁ t),
        ← pastExtropy_lt_zero_iff_sInf_lt hν hgm gnn hI₂_open hI₂_ord hI₂_ne hν_I₂ hg_pos hI₂_bdd
          (hsq₂ t)]
      have h1 := hJ t 1 le_rfl
      simpa using congrArg (· < 0) h1
    rcases lt_trichotomy (sInf I₁) (sInf I₂) with hlt | heq | hgt
    · exact absurd ((hlt_iff (sInf I₂)).mp hlt) (lt_irrefl _)
    · exact heq
    · exact absurd ((hlt_iff (sInf I₁)).mpr hgt) (lt_irrefl _)
  have hcond_eq : ∀ t : ℝ, sInf I₁ < t →
      ProbabilityTheory.cond μ (Set.Iio t) = ProbabilityTheory.cond ν (Set.Iio t) := by
    intro t ht
    have ht' : sInf I₂ < t := hsInf_eq ▸ ht
    have htF₁ : 0 < cdf μ t := cdf_pos_of_sInf_lt hμ hfm hnn hI₁_open hI₁_ord hI₁_ne hf_pos ht
    have htF₂ : 0 < cdf ν t := cdf_pos_of_sInf_lt hν hgm gnn hI₂_open hI₂_ord hI₂_ne hg_pos ht'
    have htμ0 : μ (Set.Iio t) ≠ 0 := by
      rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton t)), ← ofReal_cdf μ t]
      exact (ENNReal.ofReal_pos.mpr htF₁).ne'
    have htν0 : ν (Set.Iio t) ≠ 0 := by
      rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton t)), ← ofReal_cdf ν t]
      exact (ENNReal.ofReal_pos.mpr htF₂).ne'
    let μt := ProbabilityTheory.cond μ (Set.Iio t)
    let νt := ProbabilityTheory.cond ν (Set.Iio t)
    have _ : IsProbabilityMeasure μt := cond_isProbabilityMeasure htμ0
    have _ : IsProbabilityMeasure νt := cond_isProbabilityMeasure htν0
    let ft : ℝ → ℝ := (Set.Iio t).indicator fun x ↦ f x / cdf μ t
    let gt : ℝ → ℝ := (Set.Iio t).indicator fun x ↦ g x / cdf ν t
    have hμt : μt = volume.withDensity fun x ↦ ENNReal.ofReal (ft x) :=
      cond_Iio_eq_withDensity hμ hnn htF₁
    have hνt : νt = volume.withDensity fun x ↦ ENNReal.ofReal (gt x) :=
      cond_Iio_eq_withDensity hν gnn htF₂
    have hftm : AEMeasurable ft := (hfm.div_const _).indicator measurableSet_Iio
    have hgtm : AEMeasurable gt := (hgm.div_const _).indicator measurableSet_Iio
    have hft_nn : 0 ≤ᵐ[volume] ft := by
      filter_upwards [hnn] with x hx
      by_cases hxt : x < t
      · simp [ft, hxt, div_nonneg hx htF₁.le]
      · simp [ft, hxt]
    have hgt_nn : 0 ≤ᵐ[volume] gt := by
      filter_upwards [gnn] with x hx
      by_cases hxt : x < t
      · simp [gt, hxt, div_nonneg hx htF₂.le]
      · simp [gt, hxt]
    have hsqt₁ : Integrable (fun x ↦ ft x ^ 2) volume := by
      have hfun : (fun x ↦ ft x ^ 2) = (Set.Iio t).indicator (fun x ↦ f x ^ 2 / cdf μ t ^ 2) := by
        funext x
        by_cases hxt : x < t
        · simp [ft, hxt, div_pow]
        · simp [ft, hxt]
      rw [hfun]
      exact (integrable_indicator_iff measurableSet_Iio).mpr ((hsq₁ t).div_const _)
    have hsqt₂ : Integrable (fun x ↦ gt x ^ 2) volume := by
      have hfun : (fun x ↦ gt x ^ 2) = (Set.Iio t).indicator (fun x ↦ g x ^ 2 / cdf ν t ^ 2) := by
        funext x
        by_cases hxt : x < t
        · simp [gt, hxt, div_pow]
        · simp [gt, hxt]
      rw [hfun]
      exact (integrable_indicator_iff measurableSet_Iio).mpr ((hsq₂ t).div_const _)
    have hμt_I : ∀ᵐ x ∂μt, x ∈ I₁ ∩ Set.Iio t := by
      rw [ae_iff]
      have hsub : (I₁ ∩ Set.Iio t)ᶜ ∩ Set.Iio t ⊆ I₁ᶜ := fun x ⟨hx1, hx2⟩ hxI ↦ hx1 ⟨hxI, hx2⟩
      have hnull : μ ((I₁ ∩ Set.Iio t)ᶜ ∩ Set.Iio t) = 0 :=
        measure_mono_null hsub (ae_iff.mp hμ_I₁)
      change ProbabilityTheory.cond μ (Set.Iio t) (I₁ ∩ Set.Iio t)ᶜ = 0
      rw [ProbabilityTheory.cond_apply measurableSet_Iio μ _, Set.inter_comm (Set.Iio t) _, hnull,
        mul_zero]
    have hνt_I : ∀ᵐ x ∂νt, x ∈ I₂ ∩ Set.Iio t := by
      rw [ae_iff]
      have hsub : (I₂ ∩ Set.Iio t)ᶜ ∩ Set.Iio t ⊆ I₂ᶜ := fun x ⟨hx1, hx2⟩ hxI ↦ hx1 ⟨hxI, hx2⟩
      have hnull : ν ((I₂ ∩ Set.Iio t)ᶜ ∩ Set.Iio t) = 0 :=
        measure_mono_null hsub (ae_iff.mp hν_I₂)
      change ProbabilityTheory.cond ν (Set.Iio t) (I₂ ∩ Set.Iio t)ᶜ = 0
      rw [ProbabilityTheory.cond_apply measurableSet_Iio ν _, Set.inter_comm (Set.Iio t) _, hnull,
        mul_zero]
    have hft_cont : ContinuousOn ft (I₁ ∩ Set.Iio t) := by
      refine (hf_cont.mono Set.inter_subset_left |>.div_const (cdf μ t)).congr fun x hx ↦ ?_
      simp [ft, hx.2]
    have hgt_cont : ContinuousOn gt (I₂ ∩ Set.Iio t) := by
      refine (hg_cont.mono Set.inter_subset_left |>.div_const (cdf ν t)).congr fun x hx ↦ ?_
      simp [gt, hx.2]
    have hft_pos : ∀ x ∈ I₁ ∩ Set.Iio t, 0 < ft x := fun x hx ↦ by
      simp [ft, hx.2, div_pos (hf_pos x hx.1) htF₁]
    have hgt_pos : ∀ x ∈ I₂ ∩ Set.Iio t, 0 < gt x := fun x hx ↦ by
      simp [gt, hx.2, div_pos (hg_pos x hx.1) htF₂]
    have hsInf_inter : sInf (I₁ ∩ Set.Iio t) = sInf (I₂ ∩ Set.Iio t) := by
      rw [sInf_inter_Iio_eq hI₁_ne hI₁_bdd ht,
        sInf_inter_Iio_eq hI₂_ne hI₂_bdd ht', hsInf_eq]
    refine eq_of_forall_extropy_maxOrderStatMeasure_eq
      hμt hftm hft_nn hsqt₁ (hI₁_open.inter isOpen_Iio) (hI₁_ord.inter ordConnected_Iio) hμt_I
      hft_cont hft_pos (hI₁_bdd.mono Set.inter_subset_left)
      hνt hgtm hgt_nn hsqt₂ (hI₂_open.inter isOpen_Iio) (hI₂_ord.inter ordConnected_Iio) hνt_I
      hgt_cont hgt_pos (hI₂_bdd.mono Set.inter_subset_left) hsInf_inter fun n hn ↦ ?_
    rw [← pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn μ htμ0,
      ← pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn ν htν0]
    exact hJ t n hn
  refine (Measure.cdf_eq_iff μ ν).mp (StieltjesFunction.ext fun x ↦ ?_)
  rcases le_or_gt x (sInf I₁) with hxs | hsx
  · have hμx : μ (Set.Iic x) = 0 := by
      have h1 : μ (Set.Iio x) = 0 := measure_Iio_eq_zero_of_le_sInf hμ_I₁ hI₁_bdd hxs
      rw [← measure_congr (Iio_ae_eq_Iic' (measure_singleton x))]
      exact h1
    have hνx : ν (Set.Iic x) = 0 := by
      have h1 : ν (Set.Iio x) = 0 :=
        measure_Iio_eq_zero_of_le_sInf hν_I₂ hI₂_bdd (hsInf_eq ▸ hxs)
      rw [← measure_congr (Iio_ae_eq_Iic' (measure_singleton x))]
      exact h1
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, hμx, hνx]
  · have hratio : ∀ᶠ t in atTop, cdf μ x / cdf μ t = cdf ν x / cdf ν t := by
      filter_upwards [Ioi_mem_atTop (max x (sInf I₁))] with t (ht : max x (sInf I₁) < t)
      have hxt : x < t := (le_max_left _ _).trans_lt ht
      have hst : sInf I₁ < t := (le_max_right _ _).trans_lt ht
      have hceq := congrArg (fun M : Measure ℝ ↦ M.real (Set.Iic x)) (hcond_eq t hst)
      have hsub : Set.Iio t ∩ Set.Iic x = Set.Iic x :=
        Set.inter_eq_right.mpr fun _ hz ↦ hz.trans_lt hxt
      have hreal_μ :
          (ProbabilityTheory.cond μ (Set.Iio t)).real (Set.Iic x) = cdf μ x / cdf μ t := by
        rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Iio μ _, hsub,
          ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ← measureReal_def, ← measureReal_def, cdf_eq_real, cdf_eq_real,
          measureReal_congr (Iio_ae_eq_Iic' (measure_singleton t))]
      have hreal_ν :
          (ProbabilityTheory.cond ν (Set.Iio t)).real (Set.Iic x) = cdf ν x / cdf ν t := by
        rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Iio ν _, hsub,
          ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ← measureReal_def, ← measureReal_def, cdf_eq_real, cdf_eq_real,
          measureReal_congr (Iio_ae_eq_Iic' (measure_singleton t))]
      rwa [hreal_μ, hreal_ν] at hceq
    have hlim₁ : Tendsto (fun t ↦ cdf μ x / cdf μ t) atTop (𝓝 (cdf μ x / 1)) :=
      tendsto_const_nhds.div (tendsto_cdf_atTop μ) one_ne_zero
    have hlim₂ : Tendsto (fun t ↦ cdf ν x / cdf ν t) atTop (𝓝 (cdf ν x / 1)) :=
      tendsto_const_nhds.div (tendsto_cdf_atTop ν) one_ne_zero
    have heq_div := tendsto_nhds_unique (hlim₁.congr' hratio) hlim₂
    simpa only [div_one] using heq_div

private lemma subset_Ici_zero_of_measure_Iio_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (h0 : μ (Set.Iio 0) = 0) (hI_open : IsOpen I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    I ⊆ Set.Ici 0 := by
  intro x hx
  by_contra hx0
  have hx_lt : x ∈ Set.Iio 0 := not_le.mp hx0
  have hU_open : IsOpen (I ∩ Set.Iio 0) := hI_open.inter isOpen_Iio
  have hU_pos : 0 < volume (I ∩ Set.Iio 0) := hU_open.measure_pos volume ⟨x, hx, hx_lt⟩
  have hμ_pos : 0 < μ (I ∩ Set.Iio 0) := by
    rw [hμ, withDensity_apply _ hU_open.measurableSet, pos_iff_ne_zero]
    intro hzero
    have hae0 := (setLIntegral_eq_zero_iff' hU_open.measurableSet
      hfm.ennreal_ofReal.restrict).mp hzero
    have hae_pos : ∀ᵐ y ∂volume, y ∈ I ∩ Set.Iio 0 → ENNReal.ofReal (f y) ≠ 0 :=
      ae_of_all _ fun y hy ↦ (ENNReal.ofReal_pos.mpr (hf_pos y hy.1)).ne'
    have hnull : ∀ᵐ y ∂volume, y ∉ I ∩ Set.Iio 0 := by
      filter_upwards [hae0, hae_pos] with y h1 h2 hy
      exact h2 hy (h1 hy)
    have hvol0 : volume (I ∩ Set.Iio 0) = 0 := by
      rw [show (I ∩ Set.Iio 0) = {y | ¬y ∉ I ∩ Set.Iio 0} from by ext y; simp]
      exact ae_iff.mp hnull
    exact hU_pos.ne' hvol0
  have hμ_le : μ (I ∩ Set.Iio 0) ≤ μ (Set.Iio 0) := measure_mono Set.inter_subset_right
  rw [h0] at hμ_le
  exact (not_le_of_gt hμ_pos) hμ_le

/-- **Nonnegative uniqueness characterization via past extropy of the sample maximum.** If `μ` and
`ν` assign no mass to `(-∞, 0)` and satisfy the regularity hypotheses on open intervals `I₁, I₂`,
then `I₁ ⊆ Ici 0` and `I₂ ⊆ Ici 0` hold automatically (no explicit `BddBelow` needed) and equality
of `pastExtropy (maxOrderStatMeasure n _) t` for all `t ≥ 0` and `n ≥ 1` forces `μ = ν`. -/
theorem eq_of_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hsq₁ : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hsq₂ : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x ↦ g x ^ 2) (Set.Iio t) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hJ : ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t) :
    μ = ν := by
  have hI₁_sub : I₁ ⊆ Set.Ici 0 := subset_Ici_zero_of_measure_Iio_zero hμ hfm hμ0 hI₁_open hf_pos
  have hI₂_sub : I₂ ⊆ Set.Ici 0 := subset_Ici_zero_of_measure_Iio_zero hν hgm hν0 hI₂_open hg_pos
  have hI₁_bdd : BddBelow I₁ := ⟨0, fun _ hx ↦ hI₁_sub hx⟩
  have hI₂_bdd : BddBelow I₂ := ⟨0, fun _ hx ↦ hI₂_sub hx⟩
  have hsq₁_all : ∀ t : ℝ, IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume := fun t ↦ by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hsq₁ t ht0
    · exact (hsq₁ 0 le_rfl).mono_set (Set.Iio_subset_Iio ht0.le)
  have hsq₂_all : ∀ t : ℝ, IntegrableOn (fun x ↦ g x ^ 2) (Set.Iio t) volume := fun t ↦ by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hsq₂ t ht0
    · exact (hsq₂ 0 le_rfl).mono_set (Set.Iio_subset_Iio ht0.le)
  have hJ_all : ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t := by
    intro t n hn
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hJ t ht0 n hn
    · have hmaxμ0 : maxOrderStatMeasure n μ (Set.Iio t) = 0 := by
        rw [maxOrderStatMeasure_Iio hn, measure_mono_null (Set.Iio_subset_Iio ht0.le) hμ0,
          zero_pow (by omega)]
      have hmaxν0 : maxOrderStatMeasure n ν (Set.Iio t) = 0 := by
        rw [maxOrderStatMeasure_Iio hn, measure_mono_null (Set.Iio_subset_Iio ht0.le) hν0,
          zero_pow (by omega)]
      rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero hmaxμ0,
        pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero hmaxν0]
  exact eq_of_forall_pastExtropy_maxOrderStatMeasure_eq
    hμ hfm hnn hsq₁_all hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos hI₁_bdd
    hν hgm gnn hsq₂_all hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos hI₂_bdd hJ_all

end Uniqueness

/-! ### Closed-Form Uniform Examples and Sharpness Witnesses -/

section Witnesses

/-- Closed-form extropy of the `n`-sample maximum of `uniformMeasure a b` (`a < b`, `n ≥ 1`):
`-(n^2 / (2 * (2 * n - 1) * (b - a)))`. -/
theorem extropy_maxOrderStatMeasure_uniformMeasure {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) :
    extropy (maxOrderStatMeasure n (TauCeti.Probability.uniformMeasure a b)) =
      -((n : ℝ) ^ 2 / (2 * (2 * (n : ℝ) - 1) * (b - a))) := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hμ : μ = volume.withDensity
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal a b x) := by
    dsimp [μ]
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; funext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal a b :=
    ae_of_all _ fun x ↦ by
      change 0 ≤ TauCeti.Probability.uniformPDFReal a b x
      by_cases hx : x ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
        exact inv_nonneg.mpr (sub_pos.mpr hab).le
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
  have hμ_Ioc : ∀ᵐ x ∂μ, x ∈ Set.Ioc a b := by
    rw [ae_iff]
    dsimp [μ]
    have hempty : {a_1 | a_1 ∉ Set.Ioc a b} ∩ Set.Ioc a b = ∅ := by ext x; simp
    rw [TauCeti.Probability.uniformMeasure_apply, hempty, measure_empty, mul_zero]
  rw [extropy_maxOrderStatMeasure_eq_integral_quantile hn hμ
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable hnn]
  have hcongr : (Set.Ioo (0 : ℝ) 1).EqOn
      (fun u ↦ u ^ (2 * n - 2) * TauCeti.Probability.uniformPDFReal a b (μ.quantile u))
      fun u ↦ u ^ (2 * n - 2) * (b - a)⁻¹ := fun u hu ↦ by
    dsimp only
    rw [TauCeti.Probability.uniformPDFReal_of_mem (ordConnected_Ioc.quantile_mem hμ_Ioc hu.1 hu.2)]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero]
  have h_nat : ((2 * n - 2 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [h_nat]
  field_simp

private lemma cond_Iio_uniformMeasure {a b t : ℝ} (hab : a < b) (hat : a < t) (htb : t ≤ b) :
    ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure a b) (Set.Iio t) =
      TauCeti.Probability.uniformMeasure a t := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have ht_pos : (TauCeti.Probability.uniformMeasure a b) (Set.Iio t) ≠ 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio hab htb]
    exact (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hat) (sub_pos.mpr hab))).ne'
  have _ : IsProbabilityMeasure
      (ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure a b) (Set.Iio t)) :=
    cond_isProbabilityMeasure ht_pos
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hat
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio _ (Set.Iic s),
    TauCeti.Probability.uniformMeasure_Iio hab htb,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have hvol_eq :
      volume (Set.Iio t ∩ (Set.Iic s ∩ Set.Ioc a b)) = volume (Set.Iic s ∩ Set.Ioc a t) := by
    by_cases hst : s < t
    · have hinter : Set.Iio t ∩ (Set.Iic s ∩ Set.Ioc a b) = Set.Iic s ∩ Set.Ioc a t := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨_, hxs, hax, _⟩ ↦ ⟨hxs, hax, hxs.trans hst.le⟩,
          fun ⟨hxs, hax, hxt⟩ ↦ ⟨hxs.trans_lt hst, hxs, hax, hxt.trans htb⟩⟩
      rw [hinter]
    · have hts : t ≤ s := not_lt.mp hst
      have hinter1 : Set.Iio t ∩ (Set.Iic s ∩ Set.Ioc a b) = Set.Ioo a t := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Iic, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨hxt, _, hax, _⟩ ↦ ⟨hax, hxt⟩,
          fun ⟨hax, hxt⟩ ↦ ⟨hxt, hxt.le.trans hts, hax, hxt.le.trans htb⟩⟩
      have hinter2 : Set.Iic s ∩ Set.Ioc a t = Set.Ioc a t :=
        Set.inter_eq_right.mpr fun _ hx ↦ hx.2.trans hts
      rw [hinter1, hinter2, Real.volume_Ioo, Real.volume_Ioc]
  rw [Set.inter_assoc, hvol_eq]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : ENNReal.ofReal ((t - a) / (b - a)) =
      ENNReal.ofReal (t - a) * (ENNReal.ofReal (b - a))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hba, div_eq_mul_inv]
  rw [hdiv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hba).ne'))
    (Or.inl ENNReal.ofReal_lt_top.ne), inv_inv, ← mul_assoc,
    mul_assoc (ENNReal.ofReal (t - a))⁻¹,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_lt_top.ne, mul_one]

/-- For `t ≤ a`, past extropy of the `n`-sample maximum of `uniformMeasure a b` vanishes. -/
theorem pastExtropy_maxOrderStatMeasure_uniformMeasure_le {n : ℕ} (hn : 1 ≤ n) {a b t : ℝ}
    (hab : a < b) (hta : t ≤ a) :
    pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.uniformMeasure a b)) t = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have h0 : TauCeti.Probability.uniformMeasure a b (Set.Iio t) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio hab (hta.trans hab.le)]
    exact ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta)
      (sub_pos.mpr hab).le)
  have hmax0 : maxOrderStatMeasure n (TauCeti.Probability.uniformMeasure a b) (Set.Iio t) = 0 := by
    rw [maxOrderStatMeasure_Iio hn, h0, zero_pow (by omega)]
  rw [pastExtropy_def, pastLifetimeMeasure_def, cond_eq_zero_of_meas_eq_zero hmax0]
  simp

/-- For `a < t ≤ b`, past extropy of the `n`-sample maximum of `uniformMeasure a b` equals
`-(n^2 / (2 * (2 * n - 1) * (t - a)))`. -/
theorem pastExtropy_maxOrderStatMeasure_uniformMeasure_Ioc {n : ℕ} (hn : 1 ≤ n) {a b t : ℝ}
    (hab : a < b) (hat : a < t) (htb : t ≤ b) :
    pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.uniformMeasure a b)) t =
      -((n : ℝ) ^ 2 / (2 * (2 * (n : ℝ) - 1) * (t - a))) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have ht_pos : (TauCeti.Probability.uniformMeasure a b) (Set.Iio t) ≠ 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio hab htb]
    exact (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hat) (sub_pos.mpr hab))).ne'
  rw [pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn _ ht_pos,
    cond_Iio_uniformMeasure hab hat htb, extropy_maxOrderStatMeasure_uniformMeasure hn hat]

/-- For `b ≤ t`, past extropy of the `n`-sample maximum of `uniformMeasure a b` stabilizes at
`-(n^2 / (2 * (2 * n - 1) * (b - a)))`. -/
theorem pastExtropy_maxOrderStatMeasure_uniformMeasure_ge {n : ℕ} (hn : 1 ≤ n) {a b t : ℝ}
    (hab : a < b) (hbt : b ≤ t) :
    pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.uniformMeasure a b)) t =
      -((n : ℝ) ^ 2 / (2 * (2 * (n : ℝ) - 1) * (b - a))) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    infer_instance
  have h_one : TauCeti.Probability.uniformMeasure a b (Set.Iio t) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = TauCeti.Probability.uniformMeasure a b (Set.Ioc a b) := by
          rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
              ENNReal.ofReal_lt_top.ne]
      _ ≤ TauCeti.Probability.uniformMeasure a b (Set.Iic b) := measure_mono Set.Ioc_subset_Iic_self
      _ = TauCeti.Probability.uniformMeasure a b (Set.Iio b) := by
          rw [← measure_congr (Iio_ae_eq_Iic' (measure_singleton b))]
      _ ≤ TauCeti.Probability.uniformMeasure a b (Set.Iio t) :=
          measure_mono (Set.Iio_subset_Iio hbt)
  have hcond_eq : ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure a b) (Set.Iio t) =
      TauCeti.Probability.uniformMeasure a b := by
    have hnull : TauCeti.Probability.uniformMeasure a b (Set.Iio t)ᶜ = 0 := by
      rw [measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, h_one, tsub_self]
    rw [ProbabilityTheory.cond, h_one, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr hnull)]
  rw [pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn _ (by simp [h_one]), hcond_eq,
    extropy_maxOrderStatMeasure_uniformMeasure hn hab]

/-- **Sharpness witness for equal-infimum condition.** Two distinct probability distributions
on `[0, ∞)` (`uniformMeasure 0 1` and `uniformMeasure 1 2`) can have identical maximum
order-statistic extropies for all `n ≥ 1` while differing globally; hence matching lower support
endpoints (`sInf I₁ = sInf I₂`) cannot be omitted from
`eq_of_forall_extropy_maxOrderStatMeasure_eq`. -/
theorem exists_ne_forall_extropy_maxOrderStatMeasure_eq :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (Set.Iio 0) = 0 ∧ ν (Set.Iio 0) = 0 ∧ μ ≠ ν ∧
      ∀ n : ℕ, 1 ≤ n → extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν) := by
  refine ⟨TauCeti.Probability.uniformMeasure 0 1, TauCeti.Probability.uniformMeasure 1 2,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure one_lt_two,
    ?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
    simp
  · rw [TauCeti.Probability.uniformMeasure_Iio one_lt_two (by norm_num)]
    simp; norm_num
  · intro h
    have hcdf : cdf (TauCeti.Probability.uniformMeasure 0 1) 1 =
        cdf (TauCeti.Probability.uniformMeasure 1 2) 1 := by rw [h]
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
      TauCeti.Probability.cdf_uniformMeasure one_lt_two 1] at hcdf
    norm_num at hcdf
  · rw [extropy_maxOrderStatMeasure_uniformMeasure hn zero_lt_one,
      extropy_maxOrderStatMeasure_uniformMeasure hn one_lt_two]
    norm_num

private lemma maxOrderStatMeasure_map_add_const {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (c : ℝ) :
    maxOrderStatMeasure n (μ.map (· + c)) = (maxOrderStatMeasure n μ).map (· + c) := by
  have _ : IsProbabilityMeasure (μ.map (· + c)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const c).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (maxOrderStatMeasure n (μ.map (· + c))) :=
    isProbabilityMeasure_maxOrderStatMeasure hn _
  have _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  have _ : IsProbabilityMeasure ((maxOrderStatMeasure n μ).map (· + c)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const c).aemeasurable).mpr inferInstance
  refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun x ↦ ?_)
  have hcdf_shift : ∀ (ν : Measure ℝ), IsProbabilityMeasure ν →
      cdf (ν.map (· + c)) x = cdf ν (x - c) := by
    intro ν _
    have hpre : (fun y : ℝ ↦ y + c) ⁻¹' Set.Iic x = Set.Iic (x - c) := by
      ext y; simp only [mem_preimage, mem_Iic]; exact le_sub_iff_add_le.symm
    rw [cdf_eq_real, map_measureReal_apply (measurable_add_const c) measurableSet_Iic,
      hpre, cdf_eq_real]
  rw [cdf_maxOrderStatMeasure hn, hcdf_shift μ inferInstance, hcdf_shift _ inferInstance,
    cdf_maxOrderStatMeasure hn]

/-- **Sharpness witness for bounded-below support in past-extropy characterization.** The
reflected exponential law `(expMeasure 1).map (-·)` and its translate
`((expMeasure 1).map (-·)).map (· + 1)` have unbounded-below support, identical past extropies
`pastExtropy (maxOrderStatMeasure n _) t` for all `t : ℝ` and `n ≥ 1`, yet are distinct
distributions. -/
theorem exists_ne_forall_pastExtropy_maxOrderStatMeasure_eq_of_not_bddBelow :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
        pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t := by
  let μ : Measure ℝ := (expMeasure 1).map (-·)
  let ν : Measure ℝ := μ.map (· + 1)
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const 1).aemeasurable).mpr inferInstance
  have hμ_Iio0 : μ (Set.Iio 0) = 1 := by
    have hneg_pre : (-· : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext x; simp
    rw [Measure.map_apply measurable_neg measurableSet_Iio, hneg_pre]
    have h0 : expMeasure (1 : ℝ) (Set.Ioi 0)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
    have hadd := measure_add_measure_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
      (μ := expMeasure (1 : ℝ))
    rw [h0, add_zero, measure_univ] at hadd
    exact hadd
  have hcond_μ_nonneg : ∀ t : ℝ, 0 ≤ t → ProbabilityTheory.cond μ (Set.Iio t) = μ := by
    intro t ht
    have h1 : μ (Set.Iio t) = 1 := le_antisymm prob_le_one
      (hμ_Iio0 ▸ measure_mono (Set.Iio_subset_Iio ht))
    have h0 : μ (Set.Iio t)ᶜ = 0 := by
      rw [measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, h1, tsub_self]
    rw [ProbabilityTheory.cond, h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr h0)]
  have hcond_μ_neg : ∀ t : ℝ, t < 0 → ProbabilityTheory.cond μ (Set.Iio t) = μ.map (· + t) := by
    intro t ht
    have hneg_pre : (-· : ℝ → ℝ) ⁻¹' Set.Iio t = Set.Ioi (-t) := by
      ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; exact neg_lt
    have hcomp : ProbabilityTheory.cond μ (Set.Iio t) =
        (ProbabilityTheory.cond (expMeasure 1) (Set.Ioi (-t))).map (-·) := by
      ext s hs
      rw [Measure.map_apply measurable_neg hs,
        ProbabilityTheory.cond_apply measurableSet_Iio μ s,
        ProbabilityTheory.cond_apply measurableSet_Ioi (expMeasure 1) ((-·) ⁻¹' s),
        Measure.map_apply measurable_neg measurableSet_Iio,
        Measure.map_apply measurable_neg (measurableSet_Iio.inter hs),
        Set.preimage_inter, hneg_pre]
    have hmem := TauCeti.Probability.map_sub_cond_expMeasure (r := (1 : ℝ)) one_pos
      (by linarith : 0 ≤ -t)
    have hfun1 : (fun x : ℝ ↦ x - -t) = fun x ↦ x + t := by funext x; ring
    rw [hfun1] at hmem
    have hcomp2 : μ.map (· + t) =
        ((ProbabilityTheory.cond (expMeasure 1) (Set.Ioi (-t))).map (· + t)).map
          (fun x ↦ -x + t) := by
      rw [hmem]
      dsimp [μ]
      rw [Measure.map_map (measurable_add_const t) measurable_neg]
      rfl
    rw [Measure.map_map (measurable_neg.add_const t) (measurable_add_const t)] at hcomp2
    have hfun2 : ((fun x : ℝ ↦ -x + t) ∘ (fun x : ℝ ↦ x + t)) = (-·) := by
      funext x; simp only [Function.comp_apply]; ring
    rw [hfun2] at hcomp2
    exact hcomp.trans hcomp2.symm
  have hμ_Iio_pos : ∀ t : ℝ, μ (Set.Iio t) ≠ 0 := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · have h1 : μ (Set.Iio t) = 1 := le_antisymm prob_le_one
        (hμ_Iio0 ▸ measure_mono (Set.Iio_subset_Iio ht))
      simp [h1]
    · have hneg_pre : (-· : ℝ → ℝ) ⁻¹' Set.Iio t = Set.Ioi (-t) := by
        ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; exact neg_lt
      rw [Measure.map_apply measurable_neg measurableSet_Iio, hneg_pre,
        TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left (by linarith : 0 ≤ -t)]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hpast_μ : ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = extropy (maxOrderStatMeasure n μ) := by
    intro t n hn
    rw [pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn μ (hμ_Iio_pos t)]
    rcases le_or_gt 0 t with ht | ht
    · rw [hcond_μ_nonneg t ht]
    · rw [hcond_μ_neg t ht, maxOrderStatMeasure_map_add_const hn μ t]
      let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
        isProbabilityMeasure_maxOrderStatMeasure hn μ
      exact extropy_map_add_const (maxOrderStatMeasure n μ) t
  have hcond_ν : ∀ t : ℝ, ProbabilityTheory.cond ν (Set.Iio t) =
      (ProbabilityTheory.cond μ (Set.Iio (t - 1))).map (· + 1) := by
    intro t
    have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Iio t = Set.Iio (t - 1) := by
      ext x; simp only [mem_preimage, mem_Iio]; exact lt_sub_iff_add_lt.symm
    ext s hs
    rw [Measure.map_apply (measurable_add_const 1) hs,
      ProbabilityTheory.cond_apply measurableSet_Iio ν s,
      ProbabilityTheory.cond_apply measurableSet_Iio μ ((fun x ↦ x + 1) ⁻¹' s),
      Measure.map_apply (measurable_add_const 1) measurableSet_Iio,
      Measure.map_apply (measurable_add_const 1) (measurableSet_Iio.inter hs),
      Set.preimage_inter, hpre]
  have hν_Iio_pos : ∀ t : ℝ, ν (Set.Iio t) ≠ 0 := fun t ↦ by
    have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Iio t = Set.Iio (t - 1) := by
      ext x; simp only [mem_preimage, mem_Iio]; exact lt_sub_iff_add_lt.symm
    dsimp [ν]
    rw [Measure.map_apply (measurable_add_const 1) measurableSet_Iio, hpre]
    exact hμ_Iio_pos (t - 1)
  have hpast_ν : ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n ν) t = extropy (maxOrderStatMeasure n μ) := by
    intro t n hn
    rw [pastExtropy_maxOrderStatMeasure_eq_extropy_cond hn ν (hν_Iio_pos t), hcond_ν t]
    rcases le_or_gt 0 (t - 1) with ht1 | ht1
    · rw [hcond_μ_nonneg (t - 1) ht1, maxOrderStatMeasure_map_add_const hn μ 1]
      let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
        isProbabilityMeasure_maxOrderStatMeasure hn μ
      exact extropy_map_add_const (maxOrderStatMeasure n μ) 1
    · have hfun : ((fun x : ℝ ↦ x + 1) ∘ fun x : ℝ ↦ x + (t - 1)) = (· + t) := by
        funext x; simp only [Function.comp_apply]; ring
      rw [hcond_μ_neg (t - 1) ht1,
        Measure.map_map (measurable_add_const 1) (measurable_add_const (t - 1)),
        hfun, maxOrderStatMeasure_map_add_const hn μ t]
      let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
        isProbabilityMeasure_maxOrderStatMeasure hn μ
      exact extropy_map_add_const (maxOrderStatMeasure n μ) t
  refine ⟨μ, ν, inferInstance, inferInstance, ?_,
    fun t n hn ↦ by rw [hpast_μ t n hn, hpast_ν t n hn]⟩
  intro h
  have heq0 : μ (Set.Iio 0) = ν (Set.Iio 0) := by rw [h]
  have hpre0 : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Iio 0 = Set.Iio (-1) := by
    ext x; simp only [mem_preimage, mem_Iio]; constructor <;> intro hx <;> linarith
  have hneg_pre1 : (-· : ℝ → ℝ) ⁻¹' Set.Iio (-1) = Set.Ioi 1 := by
    ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro hx <;> linarith
  dsimp [ν] at heq0
  rw [Measure.map_apply (measurable_add_const 1) measurableSet_Iio, hpre0] at heq0
  have heq_exp : (1 : ℝ≥0∞) = expMeasure (1 : ℝ) (Set.Ioi 1) := by
    calc (1 : ℝ≥0∞) = μ (Set.Iio 0) := hμ_Iio0.symm
      _ = μ (Set.Iio (-1)) := heq0
      _ = expMeasure (1 : ℝ) ((-· : ℝ → ℝ) ⁻¹' Set.Iio (-1)) :=
          Measure.map_apply measurable_neg measurableSet_Iio
      _ = expMeasure (1 : ℝ) (Set.Ioi 1) := by rw [hneg_pre1]
  rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    at heq_exp
  have hlt1 : Real.exp (-(1 * (1 : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt_enn : ENNReal.ofReal (Real.exp (-(1 * (1 : ℝ)))) < 1 := ENNReal.ofReal_lt_one.mpr hlt1
  exact hlt_enn.ne heq_exp.symm

end Witnesses

end PaperLib.InformationTheory
