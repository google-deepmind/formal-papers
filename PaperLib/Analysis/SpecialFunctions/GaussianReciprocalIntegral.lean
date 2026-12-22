module

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian-Reciprocal Integrals

Improper and definite integrals of the Gaussian-reciprocal kernel
$\exp(-a^2 u^2 - b^2 / u^2)$ on $(z, \infty)$, $(0, \infty)$, and $(0, 1]$ in terms of the
complementary error function `TauCeti.Real.erfc`, together with the degenerate $a = 0$ case
$\int_0^1 \exp(-b^2 / u^2)\,\mathrm{d}u$.

## Main declarations

- `Real.integrableOn_exp_neg_sq_sub_div_sq_Ioi`,
  `Real.integrableOn_exp_neg_sq_sub_div_sq_Ioi_zero`: Lebesgue integrability of
  $u \mapsto \exp(-a^2 u^2 - b^2 / u^2)$ on $(z, \infty)$ and $(0, \infty)$ for $a > 0$.
- `Real.integral_Ioi_exp_neg_sq_sub_div_sq`: closed-form evaluation of
  $\int_z^\infty \exp(-a^2 u^2 - b^2 / u^2)\,\mathrm{d}u$ for $a > 0$, $b \ge 0$, and $z > 0$.
- `Real.integral_Ioi_zero_exp_neg_sq_sub_div_sq`: half-line evaluation
  $\int_0^\infty \exp(-a^2 u^2 - b^2 / u^2)\,\mathrm{d}u = \frac{\sqrt{\pi}}{2a} e^{-2ab}$
  for $a > 0$ and $b \ge 0$.
- `Real.integral_Ioc_zero_one_exp_neg_sq_sub_div_sq`: unit-interval evaluation
  $\int_0^1 \exp(-a^2 u^2 - b^2 / u^2)\,\mathrm{d}u =
  \frac{\sqrt{\pi}}{4a}\bigl(e^{-2ab}\mathrm{erfc}(b - a) - e^{2ab}\mathrm{erfc}(a + b)\bigr)$
  for $a > 0$ and $b \ge 0$.
- `Real.integral_Ioc_zero_one_exp_neg_div_sq`: degenerate ($a = 0$) unit-interval evaluation
  $\int_0^1 \exp(-b^2 / u^2)\,\mathrm{d}u = e^{-b^2} - \sqrt{\pi}\,b\,\mathrm{erfc}(b)$ for
  $b \ge 0$.

## References

* Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, Yoshihiro Yamazaki, *Deformation of power law
  in the double Pareto distribution using uniformly distributed observation time*,
  arXiv:2403.12091 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Integrability on `(z, ∞)` and `(0, ∞)` -/

private lemma measurable_exp_neg_sq_sub_div_sq (a b : ℝ) :
    Measurable (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) := by
  fun_prop

private lemma exp_neg_sq_sub_div_sq_le_exp_neg_sq (a b u : ℝ) :
    Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) ≤ Real.exp (-a ^ 2 * u ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hb : 0 ≤ b ^ 2 / u ^ 2 := by positivity
  linarith

private lemma exp_neg_sq_sub_div_sq_le_one (a b u : ℝ) :
    Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  have ha : 0 ≤ a ^ 2 * u ^ 2 := by positivity
  have hb : 0 ≤ b ^ 2 / u ^ 2 := by positivity
  linarith

/-- For `a > 0` and any `z > 0`, `u ↦ exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)` is Lebesgue
integrable on `(z, ∞)`. -/
theorem integrableOn_exp_neg_sq_sub_div_sq_Ioi {a b z : ℝ} (ha : 0 < a) (_hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) (Set.Ioi z) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2)) (Set.Ioi z) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq (b := a ^ 2) (sq_pos_of_pos ha)).integrableOn
  refine hdom.mono' (measurable_exp_neg_sq_sub_div_sq a b).aestronglyMeasurable ?_
  refine ae_of_all _ fun u ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_sq_sub_div_sq_le_exp_neg_sq a b u

/-- For `a > 0` and any `b : ℝ`, `u ↦ exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)` is Lebesgue
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_sq_sub_div_sq_Ioi_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ (integrableOn_exp_neg_sq_sub_div_sq_Ioi ha zero_lt_one)
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (measurable_exp_neg_sq_sub_div_sq a b).aestronglyMeasurable ?_
  refine ae_of_all _ fun u ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_sq_sub_div_sq_le_one a b u

/-! ### Antiderivative and incomplete integral on `(z, ∞)` -/

private def griAntideriv (a b u : ℝ) : ℝ :=
  -(Real.sqrt Real.pi / (4 * a)) *
    (Real.exp (2 * a * b) * TauCeti.Real.erfc (a * u + b / u) +
      Real.exp (-2 * a * b) * TauCeti.Real.erfc (a * u - b / u))

private lemma hasDerivAt_griAntideriv {a b u : ℝ} (ha : 0 < a) (hu : u ≠ 0) :
    HasDerivAt (griAntideriv a b) (Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) u := by
  have haid : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
    simpa using (hasDerivAt_id' u).const_mul a
  have hdiv : HasDerivAt (fun t : ℝ ↦ b / t) (-b / u ^ 2) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu).const_mul b
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t + b / t) (a - b / u ^ 2) u := by
    convert haid.add hdiv using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ a * t - b / t) (a + b / u ^ 2) u := by
    convert haid.sub hdiv using 1
    ring
  have he1 := (TauCeti.Real.hasDerivAt_erfc (a * u + b / u)).comp u h1
  have he2 := (TauCeti.Real.hasDerivAt_erfc (a * u - b / u)).comp u h2
  have hsum := ((he1.const_mul (Real.exp (2 * a * b))).add
    (he2.const_mul (Real.exp (-2 * a * b)))).const_mul (-(Real.sqrt Real.pi / (4 * a)))
  refine hsum.congr_deriv ?_
  have hsq1 : -((a * u + b / u) ^ 2) = -a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2 - 2 * a * b := by
    field_simp [hu]; ring
  have hsq2 : -((a * u - b / u) ^ 2) = -a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2 + 2 * a * b := by
    field_simp [hu]; ring
  have hexp1 : Real.exp (2 * a * b) * Real.exp (-((a * u + b / u) ^ 2)) =
      Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) := by
    rw [hsq1, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-2 * a * b) * Real.exp (-((a * u - b / u) ^ 2)) =
      Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) := by
    rw [hsq2, ← Real.exp_add]; congr 1; ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    -(Real.sqrt Real.pi / (4 * a)) *
        (Real.exp (2 * a * b) * (-(2 / Real.sqrt Real.pi * Real.exp (-((a * u + b / u) ^ 2))) *
            (a - b / u ^ 2)) +
          Real.exp (-2 * a * b) * (-(2 / Real.sqrt Real.pi * Real.exp (-((a * u - b / u) ^ 2))) *
            (a + b / u ^ 2)))
      = (Real.sqrt Real.pi / (4 * a)) * (2 / Real.sqrt Real.pi) *
          (Real.exp (2 * a * b) * Real.exp (-((a * u + b / u) ^ 2)) * (a - b / u ^ 2) +
            Real.exp (-2 * a * b) * Real.exp (-((a * u - b / u) ^ 2)) * (a + b / u ^ 2)) := by
        ring
    _ = (Real.sqrt Real.pi / (4 * a)) * (2 / Real.sqrt Real.pi) *
          (Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) * (a - b / u ^ 2) +
            Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) * (a + b / u ^ 2)) := by
        rw [hexp1, hexp2]
    _ = Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) := by
        field_simp [ha.ne', hpi]; ring

private lemma tendsto_griAntideriv_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (griAntideriv a b) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun u : ℝ ↦ b / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hmul : Tendsto (fun u : ℝ ↦ a * u) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have hp : Tendsto (fun u : ℝ ↦ a * u + b / u) atTop atTop :=
    hmul.atTop_add hdiv
  have hm : Tendsto (fun u : ℝ ↦ a * u - b / u) atTop atTop := by
    simpa [sub_eq_add_neg] using hmul.atTop_add hdiv.neg
  have hlim : Tendsto (griAntideriv a b) atTop
      (𝓝 (-(Real.sqrt Real.pi / (4 * a)) *
        (Real.exp (2 * a * b) * 0 + Real.exp (-2 * a * b) * 0))) :=
    (((TauCeti.Real.tendsto_erfc_atTop.comp hp).const_mul (Real.exp (2 * a * b))).add
      ((TauCeti.Real.tendsto_erfc_atTop.comp hm).const_mul (Real.exp (-2 * a * b)))).const_mul
        (-(Real.sqrt Real.pi / (4 * a)))
  simpa using hlim

/-- Incomplete Gaussian-reciprocal integral on `(z, ∞)`: for `a > 0`, `b ≥ 0`, and `z > 0`,
$$\int_z^\infty \exp\left(-a^2 u^2 - \frac{b^2}{u^2}\right)\,\mathrm{d}u
= \frac{\sqrt{\pi}}{4a}\left[e^{2ab}\mathrm{erfc}\!\left(az + \frac{b}{z}\right)
+ e^{-2ab}\mathrm{erfc}\!\left(az - \frac{b}{z}\right)\right].$$ -/
theorem integral_Ioi_exp_neg_sq_sub_div_sq {a b z : ℝ} (ha : 0 < a) (_hb : 0 ≤ b) (hz : 0 < z) :
    ∫ u in Set.Ioi z, Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / (4 * a) *
        (Real.exp (2 * a * b) * TauCeti.Real.erfc (a * z + b / z) +
          Real.exp (-2 * a * b) * TauCeti.Real.erfc (a * z - b / z)) := by
  have hderiv : ∀ u ∈ Set.Ici z,
      HasDerivAt (griAntideriv a b) (Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) u := by
    intro u hu
    exact hasDerivAt_griAntideriv ha (lt_of_lt_of_le hz hu).ne'
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_sq_sub_div_sq_Ioi ha hz) (tendsto_griAntideriv_atTop ha b)]
  simp [griAntideriv]

/-! ### Half-line and unit-interval evaluations -/

private lemma tendsto_neg_griAntideriv_nhdsGT_zero {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ -griAntideriv a b z) (𝓝[>] 0)
      (𝓝 (Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b))) := by
  have haz : Tendsto (fun z : ℝ ↦ a * z) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ ↦ a * z) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hbz : Tendsto (fun z : ℝ ↦ b / z) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  have hp : Tendsto (fun z : ℝ ↦ a * z + b / z) (𝓝[>] 0) atTop :=
    Filter.Tendsto.add_atTop haz hbz
  have hm : Tendsto (fun z : ℝ ↦ a * z - b / z) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using
      Filter.Tendsto.add_atBot haz (tendsto_neg_atTop_atBot.comp hbz)
  have hlim : Tendsto (fun z : ℝ ↦
      Real.sqrt Real.pi / (4 * a) *
        (Real.exp (2 * a * b) * TauCeti.Real.erfc (a * z + b / z) +
          Real.exp (-2 * a * b) * TauCeti.Real.erfc (a * z - b / z))) (𝓝[>] 0)
      (𝓝 (Real.sqrt Real.pi / (4 * a) *
        (Real.exp (2 * a * b) * 0 + Real.exp (-2 * a * b) * 2))) :=
    (((TauCeti.Real.tendsto_erfc_atTop.comp hp).const_mul (Real.exp (2 * a * b))).add
      ((TauCeti.Real.tendsto_erfc_atBot.comp hm).const_mul (Real.exp (-2 * a * b)))).const_mul
        (Real.sqrt Real.pi / (4 * a))
  have heq : (fun z : ℝ ↦ -griAntideriv a b z) = fun z : ℝ ↦
      Real.sqrt Real.pi / (4 * a) *
        (Real.exp (2 * a * b) * TauCeti.Real.erfc (a * z + b / z) +
          Real.exp (-2 * a * b) * TauCeti.Real.erfc (a * z - b / z)) := by
    ext z; simp [griAntideriv]
  rw [heq]
  convert hlim using 2
  ring

/-- Half-line Gaussian-reciprocal integral: for `a > 0` and `b ≥ 0`,
$$\int_0^\infty \exp\left(-a^2 u^2 - \frac{b^2}{u^2}\right)\,\mathrm{d}u
= \frac{\sqrt{\pi}}{2a}\,e^{-2ab}.$$ -/
theorem integral_Ioi_zero_exp_neg_sq_sub_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in Set.Ioi 0, Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b) := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, mul_zero, Real.exp_zero, mul_one]
    have hsub : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a ^ 2 * u ^ 2) =
        a⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ Real.exp (-t ^ 2)) 0 ha
      simpa [mul_pow, neg_mul] using h1
    rw [hsub, TauCeti.Real.integral_Ioi_exp_neg_sq 0, TauCeti.Real.erfc_zero]
    field_simp [ha.ne']
  · let f : ℝ → ℝ := fun u ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)
    have hint : IntegrableOn f (Set.Ioi 0) := integrableOn_exp_neg_sq_sub_div_sq_Ioi_zero ha b
    have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ))
        (fun z : ℝ ↦ Set.Ioi z) :=
      aecover_Ioi_of_Ioi (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have ht1 : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioi z, f u) (𝓝[>] 0)
        (𝓝 (∫ u in Set.Ioi 0, f u)) := by
      refine (hcov.integral_tendsto_of_countably_generated hint).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hz.le)]
    have ht2 : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioi z, f u) (𝓝[>] 0)
        (𝓝 (Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b))) := by
      refine (tendsto_neg_griAntideriv_nhdsGT_zero ha hbpos).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [integral_Ioi_exp_neg_sq_sub_div_sq ha hbpos.le hz]
      simp [griAntideriv]
    exact tendsto_nhds_unique ht1 ht2

/-- Unit-interval Gaussian-reciprocal integral: for `a > 0` and `b ≥ 0`,
$$\int_0^1 \exp\left(-a^2 u^2 - \frac{b^2}{u^2}\right)\,\mathrm{d}u
= \frac{\sqrt{\pi}}{4a}\left[e^{-2ab}\mathrm{erfc}(b - a) - e^{2ab}\mathrm{erfc}(a + b)\right].$$ -/
theorem integral_Ioc_zero_one_exp_neg_sq_sub_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in Set.Ioc 0 1, Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / (4 * a) *
        (Real.exp (-2 * a * b) * TauCeti.Real.erfc (b - a) -
          Real.exp (2 * a * b) * TauCeti.Real.erfc (a + b)) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)
  have hint01 : IntegrableOn f (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (measurable_exp_neg_sq_sub_div_sq a b).aestronglyMeasurable ?_
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_neg_sq_sub_div_sq_le_one a b u
  have hint1 : IntegrableOn f (Set.Ioi 1) :=
    integrableOn_exp_neg_sq_sub_div_sq_Ioi ha zero_lt_one
  have hunion : ∫ u in Set.Ioi (0 : ℝ), f u =
      (∫ u in Set.Ioc 0 1, f u) + (∫ u in Set.Ioi 1, f u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint01 hint1]
  have h0 := integral_Ioi_zero_exp_neg_sq_sub_div_sq ha hb
  have h1 := integral_Ioi_exp_neg_sq_sub_div_sq ha hb zero_lt_one
  change ∫ u in Set.Ioi (0 : ℝ), f u = _ at h0
  change ∫ u in Set.Ioi (1 : ℝ), f u = _ at h1
  have hdiff : ∫ u in Set.Ioc 0 1, f u =
      (∫ u in Set.Ioi (0 : ℝ), f u) - (∫ u in Set.Ioi (1 : ℝ), f u) := by linarith
  rw [hdiff, h0, h1]
  have herfc : TauCeti.Real.erfc (a * 1 - b / 1) = 2 - TauCeti.Real.erfc (b - a) := by
    have : a * 1 - b / 1 = -(b - a) := by ring
    rw [this, TauCeti.Real.erfc_neg]
  rw [herfc]
  have hone1 : a * 1 + b / 1 = a + b := by ring
  rw [hone1]
  ring

/-! ### Degenerate (`a = 0`) unit-interval integral -/

private def griDegenAntideriv (b u : ℝ) : ℝ :=
  u * Real.exp (-b ^ 2 / u ^ 2) - Real.sqrt Real.pi * b * TauCeti.Real.erfc (b / u)

private lemma hasDerivAt_griDegenAntideriv (b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (griDegenAntideriv b) (Real.exp (-b ^ 2 / u ^ 2)) u := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ b / t) (-b / u ^ 2) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu).const_mul b
  have harg : HasDerivAt (fun t : ℝ ↦ -b ^ 2 / t ^ 2) (2 * b ^ 2 / u ^ 3) u := by
    convert ((hasDerivAt_inv hu).pow 2).const_mul (-b ^ 2) using 1
    · ext t; simp [div_eq_mul_inv, inv_pow]
    · norm_num; field_simp [hu]
  have hexp : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-b ^ 2 / t ^ 2))
      (1 * Real.exp (-b ^ 2 / u ^ 2) +
        u * (Real.exp (-b ^ 2 / u ^ 2) * (2 * b ^ 2 / u ^ 3))) u :=
    (hasDerivAt_id u).mul ((Real.hasDerivAt_exp _).comp u harg)
  have herfc :=
    ((TauCeti.Real.hasDerivAt_erfc (b / u)).comp u hdiv).const_mul (Real.sqrt Real.pi * b)
  refine (hexp.sub herfc).congr_deriv ?_
  have hsq : -((b / u) ^ 2) = -b ^ 2 / u ^ 2 := by ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsq]
  field_simp [hu, hpi]
  ring

private lemma tendsto_griDegenAntideriv_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (griDegenAntideriv b) (𝓝[>] 0) (𝓝 0) := by
  have hbz : Tendsto (fun u : ℝ ↦ b / u) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  have herfc : Tendsto (fun u : ℝ ↦ Real.sqrt Real.pi * b * TauCeti.Real.erfc (b / u))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hbz).const_mul (Real.sqrt Real.pi * b)
  have hexp_bound : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖u * Real.exp (-b ^ 2 / u ^ 2)‖ ≤ u := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_of_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le)]
    have hle : Real.exp (-b ^ 2 / u ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hpos : 0 ≤ b ^ 2 / u ^ 2 := by positivity
      have heq : -b ^ 2 / u ^ 2 = -(b ^ 2 / u ^ 2) := by ring
      linarith
    nlinarith
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hfirst : Tendsto (fun u : ℝ ↦ u * Real.exp (-b ^ 2 / u ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun u hu ↦ hexp_bound u hu) hid
  change Tendsto (fun u : ℝ ↦ u * Real.exp (-b ^ 2 / u ^ 2) -
    Real.sqrt Real.pi * b * TauCeti.Real.erfc (b / u)) (𝓝[>] 0) (𝓝 0)
  simpa using hfirst.sub herfc

/-- Degenerate (`a = 0`) unit-interval integral: for `b ≥ 0`,
$$\int_0^1 \exp\left(-\frac{b^2}{u^2}\right)\,\mathrm{d}u
= e^{-b^2} - \sqrt{\pi}\,b\,\mathrm{erfc}(b).$$ -/
theorem integral_Ioc_zero_one_exp_neg_div_sq {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Set.Ioc 0 1, Real.exp (-b ^ 2 / u ^ 2) =
      Real.exp (-b ^ 2) - Real.sqrt Real.pi * b * TauCeti.Real.erfc b := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · let f : ℝ → ℝ := fun u ↦ Real.exp (-b ^ 2 / u ^ 2)
    have hint : IntegrableOn f (Set.Ioc 0 1) := by
      have hmeas : Measurable f := by dsimp [f]; fun_prop
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hmeas.aestronglyMeasurable ?_
      refine ae_of_all _ fun u ↦ ?_
      dsimp [f]
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have hpos : 0 ≤ b ^ 2 / u ^ 2 := by positivity
      have heq : -b ^ 2 / u ^ 2 = -(b ^ 2 / u ^ 2) := by ring
      linarith
    have hcov : AECover (volume.restrict (Set.Ioc (0 : ℝ) 1)) (𝓝[>] (0 : ℝ))
        (fun z : ℝ ↦ Set.Ioc z 1) :=
      aecover_Ioc_of_Ioc (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds
    have ht1 : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioc z 1, f u) (𝓝[>] 0)
        (𝓝 (∫ u in Set.Ioc 0 1, f u)) := by
      refine (hcov.integral_tendsto_of_countably_generated hint).congr' ?_
      have hmem : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with z hz
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hz.1.le)]
    have ht2 : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioc z 1, f u) (𝓝[>] 0)
        (𝓝 (Real.exp (-b ^ 2) - Real.sqrt Real.pi * b * TauCeti.Real.erfc b)) := by
      have hsub : Tendsto (fun z : ℝ ↦ griDegenAntideriv b 1 - griDegenAntideriv b z) (𝓝[>] 0)
          (𝓝 (griDegenAntideriv b 1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_griDegenAntideriv_nhdsGT_zero hbpos)
      have hval : griDegenAntideriv b 1 - 0 =
          Real.exp (-b ^ 2) - Real.sqrt Real.pi * b * TauCeti.Real.erfc b := by
        simp [griDegenAntideriv]
      rw [hval] at hsub
      refine hsub.congr' ?_
      have hmem : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with z hz
      rw [← intervalIntegral.integral_of_le hz.2.le]
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
      · rw [Set.uIcc_of_le hz.2.le] at hu
        exact hasDerivAt_griDegenAntideriv b (lt_of_lt_of_le hz.1 hu.1).ne'
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.2.le]
        exact hint.mono_set (Set.Ioc_subset_Ioc_left hz.1.le)
    exact tendsto_nhds_unique ht1 ht2

end Real
