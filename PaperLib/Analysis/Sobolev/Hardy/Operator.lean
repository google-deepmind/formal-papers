module

public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# Bounded Linear Hardy Operators on `W^{1,p}_0(Ω, μ)` and `D^{1,p}_0(Ω, μ)`

This module establishes the sharp multidimensional Hardy inequality for smooth compactly supported
functions via polar coordinates (`TauCeti.MeasureTheory.Constructions.HaarToSphere`) and the
one-dimensional weighted tail Hardy inequality (`TauCeti.MeasureTheory.Integral.Hardy`), extends it
by density and lower semicontinuity to the Sobolev spaces `W^{1,p}_0(Ω, μ)` and
`D^{1,p}_0(Ω, μ)`, and packages the resulting inverse-distance division maps as bounded linear
operators `W1p0.hardyL` and `D1p0.hardyL` with explicit sharp operator norm bounds
`p / (finrank ℝ E - p)`.

## Main declarations

* `TauCeti.W1p.eLpNorm_value_div_norm_sub_le`, `TauCeti.W1p.memLp_value_div_norm_sub`:
  extended-norm Hardy inequality and `Lᵖ` integrability of `u / ‖· - x₀‖` on `W^{1,p}_0(Ω, μ)`.
* `TauCeti.W1p0.hardyL`, `TauCeti.W1p0.hardyL_def`, `TauCeti.W1p0.hardyL_apply_ae`,
  `TauCeti.W1p0.norm_hardyL_le`, `TauCeti.W1p0.opNorm_hardyL_le`:
  bounded linear Hardy operator on `W^{1,p}_0(Ω, μ)` and its sharp gradient and operator norm
  bounds.
* `TauCeti.D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le`,
  `TauCeti.D1p0.memLp_sobolevEmbeddingL_div_norm_sub`:
  extended-norm Hardy inequality and `Lᵖ` integrability on `D^{1,p}_0(Ω, μ)`.
* `TauCeti.D1p0.hardyL`, `TauCeti.D1p0.hardyL_def`, `TauCeti.D1p0.hardyL_apply_ae`,
  `TauCeti.D1p0.norm_hardyL_le`, `TauCeti.D1p0.opNorm_hardyL_le`:
  bounded linear Hardy operator on `D^{1,p}_0(Ω, μ)` and its sharp operator norm bound.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Hardy inequalities on `W^{1,p}_0(Ω)` and `D^{1,p}_0(Ω)` -/

section ExponentHelper

private theorem toReal_lt_finrank_of_inv_add_inv_eq_inv {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) :
    p.toReal < n := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne'
  have hrel := natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (ne_zero_of_inv_add_inv_eq_inv hp0 hexp))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpstar_pos : 0 < pstar.toReal := ENNReal.toReal_pos hpstar0 hpstar
  have hgt1 : 1 < (n : ℝ) / p.toReal := by rw [← hrel]; linarith [div_pos hn_pos hpstar_pos]
  rwa [one_lt_div hp_pos] at hgt1

end ExponentHelper

section SobolevHardy

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem aestronglyMeasurable_div_norm_sub {ν : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) (x₀ : E) :
    AEStronglyMeasurable (fun x ↦ f x / ‖x - x₀‖) ν := by
  have hm : Measurable (fun x : E ↦ (‖x - x₀‖)⁻¹) :=
    ((measurable_id.sub measurable_const).norm).inv
  exact (hf.mul hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) ‖x - x₀‖).symm)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem eNorm_le_lintegral_Ici_fderiv (x₀ : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (u : Metric.sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    ‖f (x₀ + r • (u : E))‖ₑ ≤ ∫⁻ t in Ici r, ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ := by
  have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.property
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall x₀
  set M : ℝ := max r R + 1
  have hrM : r < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hRM : R < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hM0 : 0 < M := hr.trans hrM
  have hfM : f (x₀ + M • (u : E)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hle : dist (x₀ + M • (u : E)) x₀ ≤ R := hR hmem
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hM0.le, hu1, mul_one]
      at hle
    linarith
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (x₀ + s • (u : E)))
      (fderiv ℝ f (x₀ + t • (u : E)) (u : E)) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • (u : E)) (u : E) t := by
      simpa using ((hasDerivAt_id t).smul_const (u : E)).const_add x₀
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_deriv : Continuous fun t : ℝ ↦ fderiv ℝ f (x₀ + t • (u : E)) (u : E) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : ∫ t in r..M, fderiv ℝ f (x₀ + t • (u : E)) (u : E) = -f (x₀ + r • (u : E)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_deriv.intervalIntegrable r M), hfM, zero_sub]
  have hbound : ‖f (x₀ + r • (u : E))‖ ≤
      ∫ t in Ioc r M, ‖fderiv ℝ f (x₀ + t • (u : E)) (u : E)‖ := by
    rw [← norm_neg, ← hftc, ← intervalIntegral.integral_of_le hrM.le]
    exact intervalIntegral.norm_integral_le_integral_norm hrM.le
  calc ‖f (x₀ + r • (u : E))‖ₑ
      = ENNReal.ofReal ‖f (x₀ + r • (u : E))‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∫ t in Ioc r M, ‖fderiv ℝ f (x₀ + t • (u : E)) (u : E)‖) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = ∫⁻ t in Ioc r M, ‖fderiv ℝ f (x₀ + t • (u : E)) (u : E)‖ₑ :=
        ofReal_integral_norm_eq_lintegral_eNorm hcont_deriv.integrableOn_Ioc
    _ ≤ ∫⁻ t in Ioc r M, ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ :=
        lintegral_mono fun t ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (by simpa [hu1] using (fderiv ℝ f (x₀ + t • (u : E))).le_opNorm (u : E))
    _ ≤ ∫⁻ t in Ici r, ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ :=
        lintegral_mono_set fun t ht ↦ ht.1.le

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_div_norm_sub_le (x₀ : E) (hp1 : (1 : ℝ≥0∞) ≤ p) (hp : p ≠ ∞)
    (hpn : p.toReal < finrank ℝ E) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    eLpNorm (fun x ↦ f x / ‖x - x₀‖) p mu ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) *
        eLpNorm (fderiv ℝ f) p mu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set q : ℝ := p.toReal
  set n : ℕ := finrank ℝ E
  have hq1 : 1 ≤ q := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hnq : 0 < (n : ℝ) - q := sub_pos.2 hpn
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := hq1.trans_lt hpn
    exact_mod_cast this.le
  have : Nontrivial E := Module.finrank_pos_iff.1 (Nat.zero_lt_of_lt (by omega : 0 < n))
  have hC0 : 0 ≤ q / ((n : ℝ) - q) := div_nonneg hq0.le hnq.le
  set ε : ℝ := ((n : ℝ) - 1) / q
  have hε : 1 - q⁻¹ < ε := by
    have hsub : 1 - q⁻¹ = (q - 1) / q := by field_simp [hq0.ne']
    rw [hsub]
    exact div_lt_div_of_pos_right (by linarith) hq0
  have hpow_le : ∫⁻ x, ‖f x / ‖x - x₀‖‖ₑ ^ q ∂mu ≤
      ENNReal.ofReal ((q / ((n : ℝ) - q)) ^ q) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂mu := by
    have hshift1 : ∫⁻ x, ‖f x / ‖x - x₀‖‖ₑ ^ q ∂mu =
        ∫⁻ y, ‖f (x₀ + y) / ‖y‖‖ₑ ^ q ∂mu := by
      have h := MeasureTheory.lintegral_add_left_eq_self (μ := mu)
        (fun x ↦ ‖f x / ‖x - x₀‖‖ₑ ^ q) x₀
      simpa only [add_sub_cancel_left] using h.symm
    have hshift2 : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂mu =
        ∫⁻ y, ‖fderiv ℝ f (x₀ + y)‖ₑ ^ q ∂mu :=
      (MeasureTheory.lintegral_add_left_eq_self (μ := mu)
        (fun x ↦ ‖fderiv ℝ f x‖ₑ ^ q) x₀).symm
    have hmeas1 : Measurable fun y : E ↦ ‖f (x₀ + y) / ‖y‖‖ₑ ^ q := by
      have h1 : Measurable fun y : E ↦ f (x₀ + y) / ‖y‖ :=
        (hf.continuous.comp (continuous_const.add continuous_id)).measurable.div
          continuous_norm.measurable
      exact (continuous_eNorm.measurable.comp h1).pow_const q
    have hmeas2 : Measurable fun y : E ↦ ‖fderiv ℝ f (x₀ + y)‖ₑ ^ q :=
      (continuous_eNorm.comp ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id))).measurable.pow_const q
    rw [hshift1, hshift2,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas1,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u ↦ ?_
    have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.property
    have hhardy := TauCeti.hardy_tail_rpow_weight_le hq1 hε
      (f := fun t ↦ ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ)
      (continuous_eNorm.comp ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).measurable.aemeasurable
    have hconst : (ε - 1 + q⁻¹) ^ (-q) = (q / ((n : ℝ) - q)) ^ q := by
      have hbase : ε - 1 + q⁻¹ = (q / ((n : ℝ) - q))⁻¹ := by
        dsimp only [ε]; field_simp [hq0.ne', hnq.ne']; ring
      rw [hbase, Real.rpow_neg (inv_nonneg.2 hC0), Real.inv_rpow hC0, inv_inv]
    have hqε1 : q * (ε - 1) = ((n - 1 : ℕ) : ℝ) - q := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; dsimp only [ε]; field_simp [hq0.ne']
    have hεq : ε * q = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; dsimp only [ε]; exact div_mul_cancel₀ _ hq0.ne'
    have hlhs : ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (n - 1)) * ‖f (x₀ + r • (u : E)) / ‖r • (u : E)‖‖ₑ ^ q ≤
        ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ t in Ici r, ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ) ^ q *
            ENNReal.ofReal (r ^ (q * (ε - 1))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm_ru : ‖r • (u : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
      have hdiv : ‖f (x₀ + r • (u : E)) / ‖r • (u : E)‖‖ₑ ^ q =
          ‖f (x₀ + r • (u : E))‖ₑ ^ q * ENNReal.ofReal (r ^ (-q)) := by
        rw [hnorm_ru, ← ofReal_norm, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_eq_mul_inv,
          ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm,
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hr.le) hq0.le,
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
      have hweight : ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (r ^ (-q)) =
          ENNReal.ofReal (r ^ (q * (ε - 1))) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← Real.rpow_natCast,
          ← Real.rpow_add hr, ← sub_eq_add_neg, ← hqε1]
      rw [hdiv, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (n - 1))), mul_assoc, hweight]
      gcongr
      exact eNorm_le_lintegral_Ici_fderiv x₀ hf hfc u hr
    have hrhs : ∫⁻ r in Ioi (0 : ℝ),
          ‖fderiv ℝ f (x₀ + r • (u : E))‖ₑ ^ q * ENNReal.ofReal (r ^ (ε * q)) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (n - 1)) * ‖fderiv ℝ f (x₀ + r • (u : E))‖ₑ ^ q := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [hεq, Real.rpow_natCast, mul_comm]
    calc ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (n - 1)) * ‖f (x₀ + r • (u : E)) / ‖r • (u : E)‖‖ₑ ^ q
        ≤ ∫⁻ r in Ioi (0 : ℝ),
            (∫⁻ t in Ici r, ‖fderiv ℝ f (x₀ + t • (u : E))‖ₑ) ^ q *
              ENNReal.ofReal (r ^ (q * (ε - 1))) := hlhs
      _ ≤ ENNReal.ofReal ((ε - 1 + q⁻¹) ^ (-q)) *
            ∫⁻ r in Ioi (0 : ℝ),
              ‖fderiv ℝ f (x₀ + r • (u : E))‖ₑ ^ q * ENNReal.ofReal (r ^ (ε * q)) := hhardy
      _ = ENNReal.ofReal ((q / ((n : ℝ) - q)) ^ q) *
            ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (n - 1)) * ‖fderiv ℝ f (x₀ + r • (u : E))‖ₑ ^ q := by
          rw [hconst, hrhs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (aestronglyMeasurable_div_norm_sub hf.continuous.aestronglyMeasurable x₀),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  calc (∫⁻ x, ‖f x / ‖x - x₀‖‖ₑ ^ q ∂mu) ^ (1 / q)
      ≤ (ENNReal.ofReal ((q / ((n : ℝ) - q)) ^ q) *
          ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂mu) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hpow_le (by positivity)
    _ = ENNReal.ofReal ((q / ((n : ℝ) - q)) ^ q) ^ (1 / q) *
          (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂mu) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (q / ((n : ℝ) - q)) *
          (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ q ∂mu) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC0 _) (by positivity),
          ← Real.rpow_mul hC0, mul_one_div_cancel hq0.ne', Real.rpow_one]

private theorem isClosed_setOf_eLpNorm_div_norm_sub_le (x₀ : E) (C : ℝ≥0) :
    IsClosed {u : W1p mu Omega p |
      eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
        C * ‖W1p.gradient u‖ₑ} := by
  refine IsSeqClosed.isClosed fun v u hv hvu ↦ ?_
  have hvalue : Tendsto (fun k ↦ W1p.value (v k)) atTop (𝓝 (W1p.value u)) :=
    ((map_continuous (W1p.value (mu := mu) (Omega := Omega) (p := p))).tendsto u).comp hvu
  have hgradient : Tendsto (fun k ↦ W1p.gradient (v k)) atTop (𝓝 (W1p.gradient u)) :=
    ((map_continuous (W1p.gradient (mu := mu) (Omega := Omega) (p := p))).tendsto u).comp hvu
  have hbound : Tendsto (fun k ↦ (C : ℝ≥0∞) * ‖W1p.gradient (v k)‖ₑ) atTop
      (𝓝 ((C : ℝ≥0∞) * ‖W1p.gradient u‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hgradient)
      (Or.inr ENNReal.coe_ne_top)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hvalue).exists_seq_tendsto_ae
  have hmeas_div (w : W1p mu Omega p) :
      AEStronglyMeasurable (fun x ↦ W1p.value w x / ‖x - x₀‖) (mu.restrict Omega) :=
    aestronglyMeasurable_div_norm_sub (Lp.aestronglyMeasurable _) x₀
  have hae_div : ∀ᵐ x ∂mu.restrict Omega,
      Tendsto (fun i ↦ W1p.value (v (ns i)) x / ‖x - x₀‖) atTop
        (𝓝 (W1p.value u x / ‖x - x₀‖)) := by
    filter_upwards [hae] with x hx
    simpa only [div_eq_mul_inv] using hx.mul_const (‖x - x₀‖)⁻¹
  calc eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega)
      ≤ atTop.liminf fun i ↦
          eLpNorm (fun x ↦ W1p.value (v (ns i)) x / ‖x - x₀‖) p (mu.restrict Omega) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ hmeas_div (v (ns i))) _ (hmeas_div u) hae_div
    _ ≤ atTop.liminf fun i ↦ (C : ℝ≥0∞) * ‖W1p.gradient (v (ns i))‖ₑ :=
        liminf_le_liminf (.of_forall fun i ↦ hv (ns i))
    _ = (C : ℝ≥0∞) * ‖W1p.gradient u‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq

/-- **Hardy inequality on `W^{1,p}_0(Ω, μ)` in extended-norm form.** For `1 ≤ p < ∞`,
`p.toReal < finrank ℝ E`, and `u ∈ w1p0Submodule mu Omega p`,
`‖x ↦ u(x) / ‖x - x₀‖‖_{Lᵖ(Ω, μ)} ≤ (p / (finrank ℝ E - p)) * ‖∇u‖_{Lᵖ(Ω, μ)}`. -/
theorem W1p.eLpNorm_value_div_norm_sub_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient u‖ₑ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  set C : ℝ≥0 := ⟨p.toReal / ((finrank ℝ E : ℝ) - p.toReal), hC0⟩
  have hC : ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) = C :=
    ENNReal.ofReal_eq_coe_nnreal hC0
  rw [hC]
  refine w1p0Submodule_subset_of_isClosed (isClosed_setOf_eLpNorm_div_norm_sub_le x₀ C)
    (fun phi ↦ ?_) hu
  have hval : eLpNorm (fun x ↦ W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) x / ‖x - x₀‖) p
      (mu.restrict Omega) =
      eLpNorm (fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖) p mu := by
    have hae : (fun x ↦ W1p.value (W1p.ofTestFunctionₗ mu Omega p phi) x / ‖x - x₀‖)
        =ᵐ[mu.restrict Omega] fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖ := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) phi] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_div_norm_sub
        phi.aestronglyMeasurable x₀)
      fun x hx ↦ phi.tsupport_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  have hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi)‖ₑ =
      eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  simp only [Set.mem_ofPred_eq, hval, hgrad, ← hC]
  exact eLpNorm_div_norm_sub_le x₀ hp1 hp hpn (phi.contDiff.of_le (by simp)) phi.hasCompactSupport

/-- For `1 ≤ p < ∞`, `p.toReal < finrank ℝ E`, and `u ∈ w1p0Submodule mu Omega p`, the inverse
distance quotient `x ↦ u(x) / ‖x - x₀‖` belongs to `Lᵖ(Ω, μ)`. -/
theorem W1p.memLp_value_div_norm_sub (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    MemLp (fun x ↦ W1p.value u x / ‖x - x₀‖) p (mu.restrict Omega) := by
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm Fact.out]
  exact (W1p.eLpNorm_value_div_norm_sub_le x₀ hp hpn hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private def W1p0.hardyₗ (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    W1p0 mu Omega p →ₗ[ℝ] Lp ℝ p (mu.restrict Omega) where
  toFun u :=
    (W1p.memLp_value_div_norm_sub x₀ hp hpn
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (W1p.value (u : W1p mu Omega p)) (W1p.value (v : W1p mu Omega p))]
      with x hx
    change W1p.value ((u + v : W1p0 mu Omega p) : W1p mu Omega p) x / ‖x - x₀‖ =
      W1p.value (u : W1p mu Omega p) x / ‖x - x₀‖ + W1p.value (v : W1p mu Omega p) x / ‖x - x₀‖
    rw [Submodule.coe_add, map_add, hx, Pi.add_apply, add_div]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c (W1p.value (u : W1p mu Omega p))] with x hx
    change W1p.value ((c • u : W1p0 mu Omega p) : W1p mu Omega p) x / ‖x - x₀‖ =
      (c • fun y ↦ W1p.value (u : W1p mu Omega p) y / ‖y - x₀‖) x
    rw [Submodule.coe_smul, map_smul, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

private theorem W1p0.norm_hardyₗ_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    ‖W1p0.hardyₗ x₀ hp hpn u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  rw [W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (norm_nonneg _)) ?_
  refine (W1p.eLpNorm_value_div_norm_sub_le x₀ hp hpn
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC0, ofReal_norm]

/-- **The bounded linear Hardy operator on `W^{1,p}_0(Ω, μ)`.** For `1 ≤ p < ∞` and
`p.toReal < finrank ℝ E`, sending `u ∈ W^{1,p}_0(Ω, μ)` to the `Lᵖ` class of
`x ↦ u(x) / ‖x - x₀‖` defines a continuous linear map into `Lᵖ(Ω, μ)`. -/
def W1p0.hardyL (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    W1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (W1p0.hardyₗ x₀ hp hpn).mkContinuous (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) fun u ↦
    (W1p0.norm_hardyₗ_le x₀ hp hpn u).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _)
        (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)))

/-- Almost everywhere on `Ω`, `W1p0.hardyL x₀ hp hpn u` evaluates to `u(x) / ‖x - x₀‖`. -/
theorem W1p0.hardyL_apply_ae (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    W1p0.hardyL x₀ hp hpn u =ᵐ[mu.restrict Omega]
      fun x ↦ W1p.value (u : W1p mu Omega p) x / ‖x - x₀‖ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply, W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]
  exact (W1p.memLp_value_div_norm_sub x₀ hp hpn
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).coeFn_toLp

/-- Unfolding characterization of `W1p0.hardyL` via its `MemLp.toLp` image. -/
theorem W1p0.hardyL_def (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    W1p0.hardyL x₀ hp hpn u =
      (W1p.memLp_value_div_norm_sub x₀ hp hpn
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)).toLp _ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply, W1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Sharp gradient bound for `W1p0.hardyL`.** The `Lᵖ(Ω, μ)` norm of `W1p0.hardyL x₀ hp hpn u`
is bounded by `(p / (finrank ℝ E - p)) * ‖∇u‖_{Lᵖ(Ω, μ)}`. -/
theorem W1p0.norm_hardyL_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E)
    (u : W1p0 mu Omega p) :
    ‖W1p0.hardyL x₀ hp hpn u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  rw [W1p0.hardyL, LinearMap.mkContinuous_apply]; exact W1p0.norm_hardyₗ_le x₀ hp hpn u

/-- The operator norm of `W1p0.hardyL` is at most `p.toReal / (finrank ℝ E - p.toReal)`. -/
theorem W1p0.opNorm_hardyL_le (x₀ : E) (hp : p ≠ ∞) (hpn : p.toReal < finrank ℝ E) :
    ‖W1p0.hardyL (mu := mu) (Omega := Omega) x₀ hp hpn‖ ≤
      p.toReal / ((finrank ℝ E : ℝ) - p.toReal) := by
  rw [W1p0.hardyL]
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)) _

/-! ### Hardy inequality on `D^{1,p}_0(Ω, μ)` -/

section D1p0Hardy

variable {pstar : ENNReal}

/-- **Hardy inequality on `D^{1,p}_0(Ω, μ)` in extended-norm form.** For `1 ≤ p` and Sobolev
conjugate `pstar ≠ ∞` with `pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, every `u ∈ D^{1,p}_0(Ω, μ)` obeys
`‖x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖‖_{Lᵖ(Ω, μ)} ≤ (p / (finrank ℝ E - p)) * ‖u‖_{D^{1,p}_0}`.
-/
theorem D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖) p (mu.restrict Omega) ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  set C : ℝ≥0 := ⟨p.toReal / ((finrank ℝ E : ℝ) - p.toReal), hC0⟩
  have hC : ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) = C :=
    ENNReal.ofReal_eq_coe_nnreal hC0
  rw [hC]
  have hclosed : IsClosed {v : D1p0 mu Omega p |
      eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp v x / ‖x - x₀‖) p (mu.restrict Omega) ≤
        C * ‖v‖ₑ} := by
    refine IsSeqClosed.isClosed fun v w hv hvw ↦ ?_
    have hemb : Tendsto (fun k ↦ D1p0.sobolevEmbeddingL hexp (v k)) atTop
        (𝓝 (D1p0.sobolevEmbeddingL hexp w)) :=
      ((D1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) hexp).continuous.tendsto w).comp hvw
    have hbound : Tendsto (fun k ↦ (C : ℝ≥0∞) * ‖v k‖ₑ) atTop (𝓝 ((C : ℝ≥0∞) * ‖w‖ₑ)) :=
      ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hvw)
        (Or.inr ENNReal.coe_ne_top)
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hemb).exists_seq_tendsto_ae
    have hmeas_div (z : D1p0 mu Omega p) :
        AEStronglyMeasurable (fun x ↦ D1p0.sobolevEmbeddingL hexp z x / ‖x - x₀‖)
          (mu.restrict Omega) :=
      aestronglyMeasurable_div_norm_sub (Lp.aestronglyMeasurable _) x₀
    have hae_div : ∀ᵐ x ∂mu.restrict Omega,
        Tendsto (fun i ↦ D1p0.sobolevEmbeddingL hexp (v (ns i)) x / ‖x - x₀‖) atTop
          (𝓝 (D1p0.sobolevEmbeddingL hexp w x / ‖x - x₀‖)) := by
      filter_upwards [hae] with x hx
      simpa only [div_eq_mul_inv] using hx.mul_const (‖x - x₀‖)⁻¹
    calc eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp w x / ‖x - x₀‖) p (mu.restrict Omega)
        ≤ atTop.liminf fun i ↦
            eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (v (ns i)) x / ‖x - x₀‖) p
              (mu.restrict Omega) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ hmeas_div (v (ns i))) _ (hmeas_div w) hae_div
      _ ≤ atTop.liminf fun i ↦ (C : ℝ≥0∞) * ‖v (ns i)‖ₑ :=
          liminf_le_liminf (.of_forall fun i ↦ hv (ns i))
      _ = (C : ℝ≥0∞) * ‖w‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p)).induction_on u
    hclosed fun phi ↦ ?_
  have hval :
      eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu Omega p phi) x /
          ‖x - x₀‖) p (mu.restrict Omega) =
        eLpNorm (fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖) p mu := by
    rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp phi]
    have hae : (fun x ↦ testFunctionLp (mu := mu) pstar phi x / ‖x - x₀‖)
        =ᵐ[mu.restrict Omega] fun x ↦ (phi : E → ℝ) x / ‖x - x₀‖ := by
      filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar phi] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae]
    refine eLpNorm_restrict_eq_of_support_subset (aestronglyMeasurable_div_norm_sub
        phi.aestronglyMeasurable x₀)
      fun x hx ↦ phi.tsupport_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  have hnorm : ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ₑ =
      eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [← ofReal_norm, ← Submodule.norm_coe, D1p0.coe_ofTestFunctionₗ, ofReal_norm,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  change eLpNorm (fun x ↦ D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu Omega p phi) x /
      ‖x - x₀‖) p (mu.restrict Omega) ≤ C * ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ₑ
  rw [hval, hnorm, ← hC]
  exact eLpNorm_div_norm_sub_le x₀ hp1 hp hpn (phi.contDiff.of_le (by simp)) phi.hasCompactSupport

/-- For `u ∈ D^{1,p}_0(Ω, μ)` in the subcritical regime `pstar ≠ ∞` with
`pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, the quotient `x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖` belongs
to `Lᵖ(Ω, μ)`. -/
theorem D1p0.memLp_sobolevEmbeddingL_div_norm_sub (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    MemLp (fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖) p (mu.restrict Omega) := by
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm Fact.out]
  exact (D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le x₀ hpstar hexp u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private def D1p0.hardyₗ (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 mu Omega p →ₗ[ℝ] Lp ℝ p (mu.restrict Omega) where
  toFun u := (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).toLp _
  map_add' u v := by
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp u) (D1p0.sobolevEmbeddingL hexp v)]
      with x hx
    change D1p0.sobolevEmbeddingL hexp (u + v) x / ‖x - x₀‖ =
      D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖ + D1p0.sobolevEmbeddingL hexp v x / ‖x - x₀‖
    rw [map_add, hx, Pi.add_apply, add_div]
  map_smul' c u := by
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp u)] with x hx
    change D1p0.sobolevEmbeddingL hexp (c • u) x / ‖x - x₀‖ =
      (c • fun y ↦ D1p0.sobolevEmbeddingL hexp u y / ‖y - x₀‖) x
    rw [map_smul, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]

private theorem D1p0.norm_hardyₗ_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    ‖D1p0.hardyₗ x₀ hpstar hexp u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  have hC0 : 0 ≤ p.toReal / ((finrank ℝ E : ℝ) - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)
  rw [D1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (norm_nonneg _)) ?_
  refine (D1p0.eLpNorm_sobolevEmbeddingL_div_norm_sub_le x₀ hpstar hexp u).trans_eq ?_
  rw [ENNReal.ofReal_mul hC0, ofReal_norm]

/-- **The bounded linear Hardy operator on `D^{1,p}_0(Ω, μ)`.** For `1 ≤ p` and `pstar ≠ ∞` with
`pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹`, sending `u ∈ D^{1,p}_0(Ω, μ)` to the `Lᵖ(Ω, μ)` class of
`x ↦ sobolevEmbeddingL(u)(x) / ‖x - x₀‖` is a bounded linear operator of norm at most
`p / (finrank ℝ E - p)`. -/
def D1p0.hardyL (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (D1p0.hardyₗ x₀ hpstar hexp).mkContinuous (p.toReal / ((finrank ℝ E : ℝ) - p.toReal))
    (D1p0.norm_hardyₗ_le x₀ hpstar hexp)

/-- Unfolding characterization of `D1p0.hardyL` via its `MemLp.toLp` image. -/
theorem D1p0.hardyL_def (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    D1p0.hardyL x₀ hpstar hexp u =
      (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).toLp _ := by
  rw [D1p0.hardyL, LinearMap.mkContinuous_apply, D1p0.hardyₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- Almost everywhere on `Ω`, `D1p0.hardyL x₀ hpstar hexp u` evaluates to
`sobolevEmbeddingL(u)(x) / ‖x - x₀‖`. -/
theorem D1p0.hardyL_apply_ae (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    D1p0.hardyL x₀ hpstar hexp u =ᵐ[mu.restrict Omega]
      fun x ↦ D1p0.sobolevEmbeddingL hexp u x / ‖x - x₀‖ := by
  rw [D1p0.hardyL_def]
  exact (D1p0.memLp_sobolevEmbeddingL_div_norm_sub x₀ hpstar hexp u).coeFn_toLp

/-- Pointwise operator norm bound for `D1p0.hardyL`. -/
theorem D1p0.norm_hardyL_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    ‖D1p0.hardyL x₀ hpstar hexp u‖ ≤
      (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) * ‖u‖ := by
  rw [D1p0.hardyL, LinearMap.mkContinuous_apply]; exact D1p0.norm_hardyₗ_le x₀ hpstar hexp u

/-- **Operator norm bound for `D1p0.hardyL`.** The operator norm of `D1p0.hardyL` is at most
`p.toReal / (finrank ℝ E - p.toReal)`. -/
theorem D1p0.opNorm_hardyL_le (x₀ : E) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ‖D1p0.hardyL (mu := mu) (Omega := Omega) x₀ hpstar hexp‖ ≤
      p.toReal / ((finrank ℝ E : ℝ) - p.toReal) := by
  have hpn : p.toReal < finrank ℝ E := toReal_lt_finrank_of_inv_add_inv_eq_inv hpstar hexp
  rw [D1p0.hardyL]
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hpn.le)) _

end D1p0Hardy

end SobolevHardy

end TauCeti
