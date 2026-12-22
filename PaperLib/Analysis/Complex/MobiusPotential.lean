module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Möbius Logarithmic Potentials on the Riemann Sphere

This module develops the logarithmic potential theory of Möbius transformations on the Riemann
sphere $\widehat{\mathbb{C}} = \mathrm{OnePoint}\;\mathbb{C}$:

1. **Extended logarithmic parts on $\mathbb{R}_{\ge 0\infty}$**:
   `ENNReal.logMinus` ($\log_- x = |\log x|$ for $0 < x \le 1$, $\log_- 0 = \infty$, $0$ for
   $x \ge 1$) and `ENNReal.logPlus` ($\log_+ x = \log x$ for $1 \le x < \infty$, $\log_+ \infty =
   \infty$, $0$ for $x \le 1$), together with continuity on $\mathbb{R}_{\ge 0\infty}$, inversion
   symmetry, antitonicity, and the Fubini representation
   $\log_- (x / r) = \int_{(0, r)} \mathbf{1}_{x \le t}\,t^{-1}\,dt$.
2. **Modulus of a Möbius transformation on $\mathrm{OnePoint}\;\mathbb{C}$**:
   `Complex.mobiusModulus` assigns to $(a, b, c, d) \in \mathbb{C}^4$ and
   $z \in \mathrm{OnePoint}\;\mathbb{C}$ the extended modulus $|(az+b)/(cz+d)| \in
   \mathbb{R}_{\ge 0\infty}$ (with value $|a|/|c|$ at $\infty$), proved continuous on
   $\mathrm{OnePoint}\;\mathbb{C}$ whenever $ad - bc \ne 0$.
3. **Rational Jensen bound on Möbius preimages of the unit circle**:
   `Complex.circle_max_log_ratPoly_le` bounds the difference of $\log_-$ root potentials of
   $Q$ and $P$ under a Möbius map $\psi$ (with $\deg Q \le \deg P$) by
   $\log M - \log |(Q/P)(\psi^{-1}(0))|$ whenever $|(Q/P)(\psi^{-1}(w))| \le M$ on
   $|w| = 1$.

## Main declarations

- `ENNReal.logMinus`, `ENNReal.logPlus`, `ENNReal.continuous_logMinus`,
  `ENNReal.lintegral_indicator_mul_inv_eq_logMinus`: extended negative/positive logarithmic parts
  and their properties.
- `Complex.mobiusModulus`, `Complex.mobiusModulus_apply`, `Complex.mobiusModulus_infty`,
  `Complex.continuous_mobiusModulus`: extended modulus of a Möbius map on `OnePoint ℂ`.
- `Complex.circle_max_log_ratPoly_le`: Jensen potential inequality for rational functions
  $Q / P$ with $\deg Q \le \deg P$ composed with a Möbius transformation.

## References

* Marcus Michelen, Xuan-Truong Vu, *Almost sure behavior of the zeros of iterated derivatives of
  random polynomials*, arXiv:2307.06788 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Real

namespace ENNReal

/-- Extended negative logarithmic part $\log_- x$ on $\mathbb{R}_{\ge 0\infty}$:
$\log_- 0 = \infty$, $\log_- x = -\log x$ for $0 < x \le 1$, and $\log_- x = 0$ for $x \ge 1$. -/
@[expose] noncomputable def logMinus (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 then ⊤ else if x ≤ 1 then ENNReal.ofReal (-Real.log x.toReal) else 0

/-- Extended positive logarithmic part $\log_+ x$ on $\mathbb{R}_{\ge 0\infty}$:
$\log_+ \infty = \infty$, $\log_+ x = \log x$ for $1 \le x < \infty$, and $\log_+ x = 0$ for
$x \le 1$. -/
@[expose] noncomputable def logPlus (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if 1 ≤ x then ENNReal.ofReal (Real.log x.toReal) else 0

/-- Unfolding equation for `ENNReal.logMinus`. -/
theorem logMinus_def (x : ℝ≥0∞) :
    logMinus x = if x = 0 then ⊤ else if x ≤ 1 then ENNReal.ofReal (-Real.log x.toReal) else 0 :=
  rfl

/-- Unfolding equation for `ENNReal.logPlus`. -/
theorem logPlus_def (x : ℝ≥0∞) :
    logPlus x = if x = ⊤ then ⊤ else if 1 ≤ x then ENNReal.ofReal (Real.log x.toReal) else 0 :=
  rfl

@[simp]
theorem logMinus_zero : logMinus 0 = ⊤ := by
  simp [logMinus]

@[simp]
theorem logMinus_top : logMinus ⊤ = 0 := by
  simp [logMinus]

@[simp]
theorem logMinus_one : logMinus 1 = 0 := by
  simp [logMinus]

@[simp]
theorem logPlus_zero : logPlus 0 = 0 := by
  simp [logPlus]

@[simp]
theorem logPlus_top : logPlus ⊤ = ⊤ := by
  simp [logPlus]

@[simp]
theorem logPlus_one : logPlus 1 = 0 := by
  simp [logPlus]

/-- Value of `ENNReal.logMinus` on a finite positive `x ≤ 1`. -/
theorem logMinus_of_pos_le_one {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx1 : x ≤ 1) :
    logMinus x = ENNReal.ofReal (-Real.log x.toReal) := by
  simp [logMinus, hx0, hx1]

/-- Vanishing of `ENNReal.logMinus` for `1 ≤ x`. -/
theorem logMinus_eq_zero_of_one_le {x : ℝ≥0∞} (hx1 : 1 ≤ x) :
    logMinus x = 0 := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · exact logMinus_one
  · have hx0 : x ≠ 0 := (zero_lt_one.trans hgt).ne'
    have hnot : ¬ x ≤ 1 := not_le.mpr hgt
    simp [logMinus, hx0, hnot]

/-- Value of `ENNReal.logMinus` on `ENNReal.ofReal r` for `0 < r`. -/
theorem logMinus_ofReal {r : ℝ} (hr : 0 < r) :
    logMinus (ENNReal.ofReal r) = ENNReal.ofReal (-Real.log r) := by
  by_cases hr1 : r ≤ 1
  · have hx0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    have hx1 : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr1
    rw [logMinus_of_pos_le_one hx0 hx1, ENNReal.toReal_ofReal hr.le]
  · push Not at hr1
    have hx1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1.le
    rw [logMinus_eq_zero_of_one_le hx1]
    symm
    rw [ENNReal.ofReal_eq_zero]
    linarith [Real.log_pos hr1]

/-- Inversion relation `logMinus x⁻¹ = logPlus x` on `ℝ≥0∞`. -/
theorem logMinus_inv (x : ℝ≥0∞) : logMinus x⁻¹ = logPlus x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hxtop : x = ⊤
  · subst hxtop; simp
  have hinv0 : x⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hxtop
  by_cases hx1 : 1 ≤ x
  · have hinv1 : x⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hx1
    simp only [logMinus, hinv0, ↓reduceIte, hinv1, logPlus, hxtop, hx1, ENNReal.toReal_inv,
      Real.log_inv, neg_neg]
  · have hlt1 : x < 1 := not_le.mp hx1
    have hnot_inv : ¬ x⁻¹ ≤ 1 := not_le.mpr (ENNReal.one_lt_inv.mpr (by tauto))
    simp [logMinus, hinv0, hnot_inv, logPlus, hxtop, hx1]

/-- Inversion relation `logPlus x⁻¹ = logMinus x` on `ℝ≥0∞`. -/
theorem logPlus_inv (x : ℝ≥0∞) : logPlus x⁻¹ = logMinus x := by
  rw [← logMinus_inv, inv_inv]

/-- `ENNReal.logMinus` is antitone on `ℝ≥0∞`. -/
theorem logMinus_antitone : Antitone logMinus := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hy0 : y ≠ 0 := (pos_iff_ne_zero.mpr hx0 |>.trans_le hxy).ne'
  by_cases hy1 : y ≤ 1
  · have hx1 : x ≤ 1 := hxy.trans hy1
    rw [logMinus_of_pos_le_one hx0 hx1, logMinus_of_pos_le_one hy0 hy1]
    refine ENNReal.ofReal_le_ofReal (neg_le_neg ?_)
    exact Real.log_le_log (ENNReal.toReal_pos hx0 (hx1.trans_lt ENNReal.one_lt_top).ne)
      ((ENNReal.toReal_le_toReal (hx1.trans_lt ENNReal.one_lt_top).ne
        (hy1.trans_lt ENNReal.one_lt_top).ne).mpr hxy)
  · push Not at hy1
    rw [logMinus_eq_zero_of_one_le hy1.le]
    exact zero_le

/-- `ENNReal.logMinus` is continuous on `ℝ≥0∞`. -/
theorem continuous_logMinus : Continuous logMinus := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    rw [ContinuousAt, logMinus_zero, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    have hexp : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
    have hnhds : Set.Iio (ENNReal.ofReal (Real.exp (-(M : ℝ)))) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.ofReal_pos.mpr hexp)
    filter_upwards [hnhds] with y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_lt : y < ENNReal.ofReal (Real.exp (-(M : ℝ))) := hy
      have hy_le1 : y ≤ 1 := hy_lt.le.trans (ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (by linarith [M.coe_nonneg])))
      rw [logMinus_of_pos_le_one hy0 hy_le1]
      have hy_top : y ≠ ⊤ := (hy_le1.trans_lt ENNReal.one_lt_top).ne
      have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hy_top
      have htoReal_lt : y.toReal < Real.exp (-(M : ℝ)) := by
        have := (ENNReal.toReal_lt_toReal hy_top ENNReal.ofReal_ne_top).mpr hy_lt
        simpa [ENNReal.toReal_ofReal hexp.le] using this
      have hlog : Real.log y.toReal < -(M : ℝ) := (Real.log_lt_iff_lt_exp hy_pos).mpr htoReal_lt
      have hM_lt : (M : ℝ) < -Real.log y.toReal := by linarith
      calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ < ENNReal.ofReal (-Real.log y.toReal) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).mpr hM_lt
  · by_cases hlt1 : x < 1
    · have hx_top : x ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
      have hnhds : Set.Ioo 0 1 ∈ 𝓝 x := Ioo_mem_nhds (pos_iff_ne_zero.mpr hx0) hlt1
      have heq : logMinus =ᶠ[𝓝 x] fun y ↦ ENNReal.ofReal (-Real.log y.toReal) := by
        filter_upwards [hnhds] with y hy
        exact logMinus_of_pos_le_one hy.1.ne' hy.2.le
      rw [continuousAt_congr heq]
      have htoReal : ContinuousAt ENNReal.toReal x := ENNReal.continuousAt_toReal hx_top
      have hlog : ContinuousAt (fun y : ℝ≥0∞ ↦ Real.log y.toReal) x :=
        (Real.continuousAt_log (ENNReal.toReal_pos hx0 hx_top).ne').comp htoReal
      exact ENNReal.continuous_ofReal.continuousAt.comp hlog.neg
    · push Not at hlt1
      rcases eq_or_lt_of_le hlt1 with rfl | hgt1
      · rw [ContinuousAt, logMinus_one, ENNReal.tendsto_nhds_zero]
        intro ε hε
        by_cases hεtop : ε = ⊤
        · exact Filter.Eventually.of_forall fun _ ↦ hεtop ▸ le_top
        · have hexp : Real.exp (-ε.toReal) < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ENNReal.toReal_pos hε.ne' hεtop))
          have hnhds : Set.Ioi (ENNReal.ofReal (Real.exp (-ε.toReal))) ∈ 𝓝 (1 : ℝ≥0∞) :=
            Ioi_mem_nhds (ENNReal.ofReal_lt_one.mpr hexp)
          filter_upwards [hnhds] with y hy
          by_cases hy1 : 1 ≤ y
          · simp [logMinus_eq_zero_of_one_le hy1]
          · push Not at hy1
            have hy_top : y ≠ ⊤ := (hy1.trans ENNReal.one_lt_top).ne
            have hy0 : y ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans hy).ne'
            rw [logMinus_of_pos_le_one hy0 hy1.le]
            have hgt_toReal : Real.exp (-ε.toReal) < y.toReal := by
              have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy_top).mpr hy
              simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
            have hlog : -ε.toReal < Real.log y.toReal :=
              (Real.lt_log_iff_exp_lt (ENNReal.toReal_pos hy0 hy_top)).mpr hgt_toReal
            calc ENNReal.ofReal (-Real.log y.toReal)
                ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
              _ = ε := ENNReal.ofReal_toReal hεtop
      · have hnhds : Set.Ioi 1 ∈ 𝓝 x := Ioi_mem_nhds hgt1
        have heq : logMinus =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [hnhds] with y hy
          exact logMinus_eq_zero_of_one_le hy.le
        rw [continuousAt_congr heq]
        exact continuousAt_const

private lemma lintegral_inv_Ioc_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioc a b, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b :=
    (continuousOn_id.inv₀ fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact (ha.trans_le ht.1).ne').intervalIntegrable
  have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 ≤ t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (ha.trans ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

/-- Fubini/layer-cake representation of `ENNReal.logMinus (r⁻¹ * x)` for `r > 0`:
$\log_- (x / r) = \int_{(0, r)} \mathbf{1}_{x \le t}\, t^{-1}\,dt$. -/
theorem lintegral_indicator_mul_inv_eq_logMinus {r : ℝ} (hr : 0 < r) (x : ℝ≥0∞) :
    ∫⁻ t in Set.Ioo (0 : ℝ) r,
      ({z : ℝ≥0∞ | z ≤ ENNReal.ofReal t}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) x) *
        ENNReal.ofReal t⁻¹ =
      logMinus (ENNReal.ofReal r⁻¹ * x) := by
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr
  by_cases hx0 : x = 0
  · subst hx0
    simp only [mul_zero, logMinus_zero]
    have hset : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        ({z : ℝ≥0∞ | z ≤ ENNReal.ofReal t}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) 0) *
          ENNReal.ofReal t⁻¹ = ENNReal.ofReal t⁻¹ := fun t _ ↦ by simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hset, eq_top_iff]
    refine ENNReal.le_of_forall_nnreal_lt fun M _ ↦ ?_
    let ε : ℝ := min (r / 2) (r * Real.exp (-((M : ℝ) + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hr) (_root_.mul_pos hr (Real.exp_pos _))
    have hε_lt : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hsub : Set.Ioo ε r ⊆ Set.Ioo (0 : ℝ) r := fun t ht ↦ ⟨hε_pos.trans ht.1, ht.2⟩
    have hle_log : (M : ℝ) + 1 ≤ Real.log (r / ε) := by
      have hε_le : ε ≤ r * Real.exp (-((M : ℝ) + 1)) := min_le_right _ _
      have hdiv : Real.exp ((M : ℝ) + 1) ≤ r / ε := by
        rw [le_div_iff₀ hε_pos]
        calc Real.exp ((M : ℝ) + 1) * ε
            ≤ Real.exp ((M : ℝ) + 1) * (r * Real.exp (-((M : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hε_le (Real.exp_pos _).le
          _ = r * (Real.exp ((M : ℝ) + 1) * Real.exp (-((M : ℝ) + 1))) := by ring
          _ = r := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hlog := Real.log_le_log (Real.exp_pos _) hdiv
      rwa [Real.log_exp] at hlog
    have hlt1 : (M : ℝ≥0∞) < ENNReal.ofReal ((M : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).mpr (by linarith)
    refine (hlt1.trans_le ?_).le
    calc ENNReal.ofReal ((M : ℝ) + 1)
        ≤ ENNReal.ofReal (Real.log (r / ε)) := ENNReal.ofReal_le_ofReal hle_log
      _ = ∫⁻ t in Set.Ioc ε r, ENNReal.ofReal t⁻¹ := (lintegral_inv_Ioc_eq_log hε_pos hε_lt.le).symm
      _ = ∫⁻ t in Set.Ioo ε r, ENNReal.ofReal t⁻¹ := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal t⁻¹ := lintegral_mono_set hsub
  · by_cases hx_ge : ENNReal.ofReal r ≤ x
    · have hprod_ge : 1 ≤ ENNReal.ofReal r⁻¹ * x := by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_mul hrinv_pos.le, inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal r⁻¹ * x := by gcongr
      rw [logMinus_eq_zero_of_one_le hprod_ge]
      refine setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_
      have hnot_le : ¬ x ≤ ENNReal.ofReal t := not_le.mpr
        ((ENNReal.ofReal_lt_ofReal_iff hr).mpr ht.2 |>.trans_le hx_ge)
      simp [hnot_le]
    · push Not at hx_ge
      have hx_top : x ≠ ⊤ := (hx_ge.trans ENNReal.ofReal_lt_top).ne
      set a : ℝ := x.toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hx0 hx_top
      have ha_lt_r : a < r := by
        have := (ENNReal.toReal_lt_toReal hx_top ENNReal.ofReal_ne_top).mpr hx_ge
        simpa [a, ENNReal.toReal_ofReal hr.le] using this
      have hx_eq : x = ENNReal.ofReal a := (ENNReal.ofReal_toReal hx_top).symm
      have hcongr : Set.EqOn
          (fun t : ℝ ↦ ({z : ℝ≥0∞ | z ≤ ENNReal.ofReal t}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) x) *
            ENNReal.ofReal t⁻¹)
          ((Set.Ico a r).indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹))
          (Set.Ioo 0 r) := by
        intro t ht
        by_cases hta : a ≤ t
        · have hx_le_t : x ≤ ENNReal.ofReal t := hx_eq ▸ ENNReal.ofReal_le_ofReal hta
          have ht_ico : t ∈ Set.Ico a r := ⟨hta, ht.2⟩
          simp [hx_le_t, ht_ico]
        · have hlt : t < a := lt_of_not_ge hta
          have hnot_le : ¬ x ≤ ENNReal.ofReal t := by
            rw [hx_eq]
            exact not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hlt)
          have ht_not : t ∉ Set.Ico a r := fun h ↦ hta h.1
          simp [hnot_le, ht_not]
      have hsub_ico : Set.Ico a r ⊆ Set.Ioo 0 r :=
        fun t ht ↦ ⟨ha_pos.trans_le ht.1, ht.2⟩
      have hind_eq : (Set.Ioo (0 : ℝ) r).indicator
          ((Set.Ico a r).indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹)) =
          (Set.Ico a r).indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) := by
        ext t
        by_cases h1 : t ∈ Set.Ioo (0 : ℝ) r <;> by_cases h2 : t ∈ Set.Ico a r
        · simp [h1, h2]
        · simp [h1, h2]
        · exact False.elim (h1 (hsub_ico h2))
        · simp [h1, h2]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        ← lintegral_indicator measurableSet_Ioo,
        hind_eq,
        lintegral_indicator measurableSet_Ico,
        Measure.restrict_congr_set Ico_ae_eq_Ioc,
        lintegral_inv_Ioc_eq_log ha_pos ha_lt_r.le,
        hx_eq, ← ENNReal.ofReal_mul hrinv_pos.le,
        logMinus_ofReal (_root_.mul_pos hrinv_pos ha_pos)]
      congr 1
      rw [← div_eq_inv_mul, Real.log_div hr.ne' ha_pos.ne', Real.log_div ha_pos.ne' hr.ne',
        neg_sub]

end ENNReal

namespace Complex

/-- Extended modulus $|\psi(z)| \in \mathbb{R}_{\ge 0\infty}$ of the Möbius transformation
$\psi(z) = (az + b)/(cz + d)$ on the Riemann sphere $\mathrm{OnePoint}\;\mathbb{C}$ (taking value
$\|a\| / \|c\| \in \mathbb{R}_{\ge 0\infty}$ at $\infty$). -/
@[expose] noncomputable def mobiusModulus (a b c d : ℂ) : OnePoint ℂ → ℝ≥0∞
  | .some z => ENNReal.ofReal ‖a * z + b‖ / ENNReal.ofReal ‖c * z + d‖
  | .infty => ENNReal.ofReal ‖a‖ / ENNReal.ofReal ‖c‖

/-- Unfolding equation for `Complex.mobiusModulus`. -/
theorem mobiusModulus_def (a b c d : ℂ) :
    mobiusModulus a b c d = fun z : OnePoint ℂ ↦ match z with
      | .some w => ENNReal.ofReal ‖a * w + b‖ / ENNReal.ofReal ‖c * w + d‖
      | .infty => ENNReal.ofReal ‖a‖ / ENNReal.ofReal ‖c‖ := by
  ext z; cases z <;> rfl

@[simp]
theorem mobiusModulus_apply (a b c d z : ℂ) :
    mobiusModulus a b c d (z : OnePoint ℂ) =
      ENNReal.ofReal ‖a * z + b‖ / ENNReal.ofReal ‖c * z + d‖ :=
  rfl

@[simp]
theorem mobiusModulus_infty (a b c d : ℂ) :
    mobiusModulus a b c d OnePoint.infty = ENNReal.ofReal ‖a‖ / ENNReal.ofReal ‖c‖ :=
  rfl

/-- Reciprocal symmetry `mobiusModulus c d a b z = (mobiusModulus a b c d z)⁻¹` swapping
numerator and denominator of a Möbius transformation when `a * d - b * c ≠ 0`. -/
theorem mobiusModulus_recip {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (z : OnePoint ℂ) :
    mobiusModulus c d a b z = (mobiusModulus a b c d z)⁻¹ := by
  cases z with
  | coe w =>
    simp only [mobiusModulus_apply]
    have hne : ENNReal.ofReal ‖c * w + d‖ ≠ 0 ∨ ENNReal.ofReal ‖a * w + b‖ ≠ 0 := by
      by_contra! hboth
      have h2' : c * w + d = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.1) (norm_nonneg _))
      have h1' : a * w + b = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.2) (norm_nonneg _))
      apply hdet
      calc a * d - b * c = a * (c * w + d) - c * (a * w + b) := by ring
        _ = 0 := by rw [h1', h2']; ring
    exact (ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) hne).symm
  | infty =>
    simp only [mobiusModulus_infty]
    have hne : ENNReal.ofReal ‖c‖ ≠ 0 ∨ ENNReal.ofReal ‖a‖ ≠ 0 := by
      by_contra! hboth
      have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.1) (norm_nonneg _))
      have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.2) (norm_nonneg _))
      apply hdet
      simp [ha0, hc0]
    exact (ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) hne).symm

/-- Scaling the numerator of a Möbius map by `u` scales `mobiusModulus` by `‖u‖`. -/
theorem mobiusModulus_smul_num (u a b c d : ℂ) (z : OnePoint ℂ) :
    mobiusModulus (u * a) (u * b) c d z = ENNReal.ofReal ‖u‖ * mobiusModulus a b c d z := by
  cases z with
  | coe w =>
    simp only [mobiusModulus_apply]
    have hfac : ‖u * a * w + u * b‖ = ‖u‖ * ‖a * w + b‖ := by
      rw [← norm_mul]; congr 1; ring
    rw [hfac, ENNReal.ofReal_mul (norm_nonneg u), mul_div_assoc]
  | infty =>
    simp only [mobiusModulus_infty, norm_mul, ENNReal.ofReal_mul (norm_nonneg u), mul_div_assoc]

private lemma tendsto_inv_cocompact_complex :
    Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(isCompact_closedBall (0 : ℂ) ε⁻¹).compl_mem_cocompact] with z hz
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  rw [dist_zero_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hε hz

private lemma eventually_ne_zero_cocompact_complex :
    ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  simpa using hz

private lemma ennreal_div_div_cancel_right {u v r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) :
    (u / r) / (v / r) = u / v := by
  rw [div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.inv_div (Or.inl hrtop) (Or.inl hr0)]
  calc u * r⁻¹ * (r * v⁻¹) = u * v⁻¹ * (r⁻¹ * r) := by ring
    _ = u * v⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hr0 hrtop]
    _ = u / v := by rw [mul_one, div_eq_mul_inv]

/-- Continuity of `Complex.mobiusModulus a b c d` on `OnePoint ℂ` whenever `a * d - b * c ≠ 0`. -/
theorem continuous_mobiusModulus {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    Continuous (mobiusModulus a b c d) := by
  rw [continuous_iff_continuousAt]
  intro p
  cases p with
  | coe w =>
    rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
    have hne : ENNReal.ofReal ‖a * w + b‖ ≠ 0 ∨ ENNReal.ofReal ‖c * w + d‖ ≠ 0 := by
      by_contra! hboth
      have h1' : a * w + b = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.1) (norm_nonneg _))
      have h2' : c * w + d = 0 := norm_eq_zero.mp (le_antisymm
        (ENNReal.ofReal_eq_zero.mp hboth.2) (norm_nonneg _))
      apply hdet
      calc a * d - b * c = a * (c * w + d) - c * (a * w + b) := by ring
        _ = 0 := by rw [h1', h2']; ring
    have hnum : ContinuousAt (fun z : ℂ ↦ ENNReal.ofReal ‖a * z + b‖) w :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.comp (by fun_prop))
    have hden : ContinuousAt (fun z : ℂ ↦ ENNReal.ofReal ‖c * z + d‖) w :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.comp (by fun_prop))
    exact ENNReal.Tendsto.div hnum hne hden (Or.inl ENNReal.ofReal_ne_top)
  | infty =>
    rw [ContinuousAt, OnePoint.nhds_infty_eq, Filter.tendsto_sup]
    refine ⟨?_, ?_⟩
    · simp only [mobiusModulus_infty]
      have hne : ENNReal.ofReal ‖a‖ ≠ 0 ∨ ENNReal.ofReal ‖c‖ ≠ 0 := by
        by_contra! hboth
        have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm
          (ENNReal.ofReal_eq_zero.mp hboth.1) (norm_nonneg _))
        have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm
          (ENNReal.ofReal_eq_zero.mp hboth.2) (norm_nonneg _))
        apply hdet
        simp [ha0, hc0]
      have hnum : Tendsto (fun z : ℂ ↦ ENNReal.ofReal ‖a * z + b‖ / ENNReal.ofReal ‖z‖)
          (cocompact ℂ) (𝓝 (ENNReal.ofReal ‖a‖)) := by
        have hlim : Tendsto (fun z : ℂ ↦ ‖a + b * z⁻¹‖) (cocompact ℂ) (𝓝 ‖a‖) := by
          have hadd : Tendsto (fun z : ℂ ↦ a + b * z⁻¹) (cocompact ℂ) (𝓝 (a + b * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_cocompact_complex)
          rw [mul_zero, add_zero] at hadd
          exact continuous_norm.continuousAt.tendsto.comp hadd
        have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
        refine hofReal.congr' ?_
        filter_upwards [eventually_ne_zero_cocompact_complex] with z hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have heq : ‖a + b * z⁻¹‖ = ‖a * z + b‖ / ‖z‖ := by
          calc ‖a + b * z⁻¹‖ = ‖(a * z + b) * z⁻¹‖ := by
                congr 1; field_simp [hz]
            _ = ‖a * z + b‖ * ‖z‖⁻¹ := by rw [norm_mul, norm_inv]
            _ = ‖a * z + b‖ / ‖z‖ := div_eq_mul_inv _ _
        simp only [Function.comp_apply, heq, ENNReal.ofReal_div_of_pos hzn]
      have hden : Tendsto (fun z : ℂ ↦ ENNReal.ofReal ‖c * z + d‖ / ENNReal.ofReal ‖z‖)
          (cocompact ℂ) (𝓝 (ENNReal.ofReal ‖c‖)) := by
        have hlim : Tendsto (fun z : ℂ ↦ ‖c + d * z⁻¹‖) (cocompact ℂ) (𝓝 ‖c‖) := by
          have hadd : Tendsto (fun z : ℂ ↦ c + d * z⁻¹) (cocompact ℂ) (𝓝 (c + d * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_cocompact_complex)
          rw [mul_zero, add_zero] at hadd
          exact continuous_norm.continuousAt.tendsto.comp hadd
        have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
        refine hofReal.congr' ?_
        filter_upwards [eventually_ne_zero_cocompact_complex] with z hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have heq : ‖c + d * z⁻¹‖ = ‖c * z + d‖ / ‖z‖ := by
          calc ‖c + d * z⁻¹‖ = ‖(c * z + d) * z⁻¹‖ := by
                congr 1; field_simp [hz]
            _ = ‖c * z + d‖ * ‖z‖⁻¹ := by rw [norm_mul, norm_inv]
            _ = ‖c * z + d‖ / ‖z‖ := div_eq_mul_inv _ _
        simp only [Function.comp_apply, heq, ENNReal.ofReal_div_of_pos hzn]
      have hdiv := ENNReal.Tendsto.div hnum hne hden (Or.inl ENNReal.ofReal_ne_top)
      have htend : Tendsto (mobiusModulus a b c d ∘ OnePoint.some)
          (cocompact ℂ) (𝓝 (ENNReal.ofReal ‖a‖ / ENNReal.ofReal ‖c‖)) := by
        refine hdiv.congr' ?_
        filter_upwards [eventually_ne_zero_cocompact_complex] with z hz
        have hzn0 : ENNReal.ofReal ‖z‖ ≠ 0 := (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hz)).ne'
        simp only [Function.comp_apply, mobiusModulus_apply]
        exact ennreal_div_div_cancel_right hzn0 ENNReal.ofReal_ne_top
      rw [Filter.coclosedCompact_eq_cocompact]
      exact htend
    · exact tendsto_pure_nhds _ _

/-! ### 3. Rational Jensen bound on Möbius preimages of the unit circle -/

section RationalJensen

open Polynomial

private lemma blaschke_norm_eq_one_on_sphere {α w : ℂ} (hα : ‖α‖ < 1)
    (hw : w ∈ sphere (0 : ℂ) 1) :
    ‖(w - α) / (1 - starRingEnd ℂ α * w)‖ = 1 := by
  have hw1 : ‖w‖ = 1 := by simpa using hw
  have hden : 1 - starRingEnd ℂ α * w ≠ 0 := by
    intro h0
    have heq : starRingEnd ℂ α * w = 1 := (eq_of_sub_eq_zero h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_conj, hw1, mul_one, norm_one] at hnorm
    linarith
  have hsq1 : Complex.normSq (w - α) = 1 + Complex.normSq α - 2 * (w * starRingEnd ℂ α).re := by
    rw [Complex.normSq_sub, show Complex.normSq w = 1 by
      rw [Complex.normSq_eq_norm_sq, hw1, one_pow]]
  have hsq2 : Complex.normSq (1 - starRingEnd ℂ α * w) =
      1 + Complex.normSq α - 2 * (w * starRingEnd ℂ α).re := by
    rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul, Complex.normSq_conj,
      show Complex.normSq w = 1 by rw [Complex.normSq_eq_norm_sq, hw1, one_pow], mul_one]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [norm_div, Complex.norm_def, Complex.norm_def, hsq1, hsq2, div_self]
  exact Real.sqrt_ne_zero'.mpr (by rw [← hsq2]; exact Complex.normSq_pos.mpr hden)

private noncomputable def rootPsi (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

private lemma mobiusModulus_coe_eq_ofReal_norm_rootPsi {a b c d z : ℂ} (hden : c * z + d ≠ 0) :
    mobiusModulus a b c d (z : OnePoint ℂ) = ENNReal.ofReal ‖rootPsi a b c d z‖ := by
  rw [mobiusModulus_apply, rootPsi, norm_div, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hden)]

private lemma poly_homog_mobius_identity (P : ℂ[X]) (a b c d w : ℂ)
    (hden : a - c * w ≠ 0) :
    (a - c * w) ^ P.natDegree * P.eval ((d * w - b) / (a - c * w)) =
      P.leadingCoeff *
        (P.roots.map fun z : ℂ ↦ (c * z + d) * w - (a * z + b)).prod := by
  have hsplit := IsAlgClosed.splits P
  have hprod := hsplit.eval_eq_prod_roots ((d * w - b) / (a - c * w))
  have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
  rw [hprod]
  calc (a - c * w) ^ P.natDegree *
      (P.leadingCoeff * (P.roots.map (((d * w - b) / (a - c * w)) - ·)).prod)
      = P.leadingCoeff * ((a - c * w) ^ P.roots.card *
          (P.roots.map (((d * w - b) / (a - c * w)) - ·)).prod) := by
        rw [hcard]; ring
    _ = P.leadingCoeff *
          (P.roots.map fun z : ℂ ↦ (a - c * w) * (((d * w - b) / (a - c * w)) - z)).prod := by
        congr 1
        rw [← Multiset.prod_replicate, ← Multiset.map_const' P.roots (a - c * w),
          ← Multiset.prod_map_mul]
    _ = P.leadingCoeff *
          (P.roots.map fun z : ℂ ↦ (c * z + d) * w - (a * z + b)).prod := by
        congr 2
        refine Multiset.map_congr rfl fun z _ ↦ ?_
        rw [mul_sub, mul_div_cancel₀ _ hden]
        ring

private lemma linear_factor_nonvanishing_on_closedBall {u v w : ℂ}
    (huv : ‖v‖ < ‖u‖) (hw : w ∈ closedBall (0 : ℂ) 1) :
    u - v * w ≠ 0 := by
  intro h0
  have heq : u = v * w := eq_of_sub_eq_zero h0
  have hw1 : ‖w‖ ≤ 1 := by simpa using hw
  have hnorm : ‖u‖ = ‖v‖ * ‖w‖ := by rw [heq, norm_mul]
  have hle : ‖v‖ * ‖w‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hw1 (norm_nonneg v)
  linarith

private lemma prod_multiset_analyticOnNhd {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (s.map fun i ↦ f i w).prod) Set.univ := by
  induction s using Multiset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf a (Multiset.mem_cons_self _ _)).mul
      (ih fun i hi ↦ hf i (Multiset.mem_cons_of_mem hi))

private noncomputable def blaschkeDenomTerm (a b c d z w : ℂ) : ℂ :=
  if ‖a * z + b‖ < ‖c * z + d‖ then
    (c * z + d) * (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)
  else
    (c * z + d) * w - (a * z + b)

private lemma blaschkeDenomTerm_ne_zero {a b c d z w : ℂ} (hdet : a * d - b * c ≠ 0)
    (hcirc : mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    blaschkeDenomTerm a b c d z w ≠ 0 := by
  by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
  · have hden : c * z + d ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      exact (norm_nonneg _).not_gt hlt
    have hα : ‖(a * z + b) / (c * z + d)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
      exact hlt
    simp only [blaschkeDenomTerm, hlt, ↓reduceIte, mul_ne_zero_iff]
    refine ⟨hden, linear_factor_nonvanishing_on_closedBall (u := 1) ?_ hw⟩
    rw [norm_one, Complex.norm_conj]; exact hα
  · simp only [blaschkeDenomTerm, hlt, ↓reduceIte]
    have hgt : ‖c * z + d‖ < ‖a * z + b‖ := by
      rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | heq
      · exact hgt
      · exfalso
        have hden : c * z + d ≠ 0 := by
          intro h0
          have hnum : a * z + b = 0 := norm_eq_zero.mp (by rw [← heq, h0, norm_zero])
          apply hdet
          calc a * d - b * c = a * (c * z + d) - c * (a * z + b) := by ring
            _ = 0 := by rw [h0, hnum]; ring
        apply hcirc
        rw [mobiusModulus_apply, ← heq, ENNReal.div_self
          (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hden)).ne' ENNReal.ofReal_ne_top]
    have hgt' : ‖-(c * z + d)‖ < ‖-(a * z + b)‖ := by
      rw [norm_neg, norm_neg]
      exact hgt
    have hne : -(a * z + b) - (-(c * z + d)) * w ≠ 0 :=
      linear_factor_nonvanishing_on_closedBall (u := -(a * z + b)) (v := -(c * z + d)) hgt' hw
    convert hne using 1
    ring

private lemma norm_blaschkeDenomTerm_on_sphere {a b c d z w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeDenomTerm a b c d z w‖ = ‖(c * z + d) * w - (a * z + b)‖ := by
  by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
  · have hden : c * z + d ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      exact (norm_nonneg _).not_gt hlt
    have hα : ‖(a * z + b) / (c * z + d)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
      exact hlt
    have hfac_ne : 1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w ≠ 0 := by
      apply linear_factor_nonvanishing_on_closedBall (u := 1)
      · rw [norm_one, Complex.norm_conj]; exact hα
      · exact sphere_subset_closedBall hw
    have hid : (c * z + d) * w - (a * z + b) =
        ((c * z + d) * (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)) *
          ((w - (a * z + b) / (c * z + d)) /
            (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hfac_ne, mul_sub, mul_div_cancel₀ _ hden]
    simp only [blaschkeDenomTerm, hlt, ↓reduceIte]
    have hbw : ‖(w - (a * z + b) / (c * z + d)) /
        (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)‖ = 1 :=
      blaschke_norm_eq_one_on_sphere hα hw
    calc ‖(c * z + d) * (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)‖
        = ‖(c * z + d) * (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)‖ *
            ‖(w - (a * z + b) / (c * z + d)) /
              (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w)‖ := by
            rw [hbw, mul_one]
      _ = ‖(c * z + d) * w - (a * z + b)‖ := by rw [← norm_mul, ← hid]
  · simp [blaschkeDenomTerm, hlt]

private lemma norm_blaschkeDenomTerm_zero (a b c d z : ℂ) :
    ‖blaschkeDenomTerm a b c d z 0‖ =
      if ‖a * z + b‖ < ‖c * z + d‖ then ‖c * z + d‖ else ‖a * z + b‖ := by
  by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
  · simp [blaschkeDenomTerm, hlt]
  · simp only [blaschkeDenomTerm, hlt, ↓reduceIte, mul_zero, zero_sub]
    rw [norm_neg]

private lemma poly_homog_norm_on_sphere (P : ℂ[X]) {a b c d w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) (hden : a - c * w ≠ 0) :
    ‖(a - c * w) ^ P.natDegree * P.eval ((d * w - b) / (a - c * w))‖ =
      ‖P.leadingCoeff‖ *
        (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z w‖).prod := by
  rw [poly_homog_mobius_identity P a b c d w hden, norm_mul, Multiset.norm_prod]
  congr 1
  simp only [Multiset.map_map, Function.comp_def]
  congr 1
  exact Multiset.map_congr rfl fun z _ ↦ (norm_blaschkeDenomTerm_on_sphere hw).symm

private lemma poly_homog_norm_at_zero (P : ℂ[X]) {a b c d : ℂ} (ha0 : a ≠ 0) :
    ‖a ^ P.natDegree * P.eval (-b / a)‖ =
      ‖P.leadingCoeff‖ *
        (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod *
        (P.roots.map fun z ↦
          if ‖a * z + b‖ < ‖c * z + d‖ then ‖(a * z + b) / (c * z + d)‖ else 1).prod := by
  have hsplit := IsAlgClosed.splits P
  have hprod := hsplit.eval_eq_prod_roots (-b / a)
  have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hid : a ^ P.natDegree * P.eval (-b / a) =
      P.leadingCoeff * (P.roots.map fun z : ℂ ↦ -(a * z + b)).prod := by
    rw [hprod]
    calc a ^ P.natDegree * (P.leadingCoeff * (P.roots.map ((-b / a) - ·)).prod)
        = P.leadingCoeff * (a ^ P.roots.card * (P.roots.map ((-b / a) - ·)).prod) := by
          rw [hcard]; ring
      _ = P.leadingCoeff * (P.roots.map fun z : ℂ ↦ a * ((-b / a) - z)).prod := by
          congr 1
          rw [← Multiset.prod_replicate, ← Multiset.map_const' P.roots a, ← Multiset.prod_map_mul]
      _ = P.leadingCoeff * (P.roots.map fun z : ℂ ↦ -(a * z + b)).prod := by
          congr 2
          refine Multiset.map_congr rfl fun z _ ↦ ?_
          rw [mul_sub, mul_div_cancel₀ _ ha0]; ring
  rw [hid, norm_mul, Multiset.norm_prod, mul_assoc]
  congr 1
  simp only [Multiset.map_map, Function.comp_def, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  rw [norm_blaschkeDenomTerm_zero]
  by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
  · have hden : c * z + d ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlt; exact (norm_nonneg _).not_gt hlt
    simp only [hlt, ↓reduceIte, norm_neg, norm_div]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hden)]
  · simp only [hlt, ↓reduceIte, mul_one]
    rw [norm_neg]

private lemma blaschkeDenomTerm_analyticOnNhd (a b c d z : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ blaschkeDenomTerm a b c d z w) Set.univ := by
  by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
  · have heq : (fun w : ℂ ↦ blaschkeDenomTerm a b c d z w) =
        fun w : ℂ ↦ (c * z + d) * (1 - starRingEnd ℂ ((a * z + b) / (c * z + d)) * w) := by
      ext w; simp [blaschkeDenomTerm, hlt]
    rw [heq]; fun_prop
  · have heq : (fun w : ℂ ↦ blaschkeDenomTerm a b c d z w) =
        fun w : ℂ ↦ (c * z + d) * w - (a * z + b) := by
      ext w; simp [blaschkeDenomTerm, hlt]
    rw [heq]; fun_prop

private lemma log_prod_blaschkeDenomTerm_zero_identity (P : ℂ[X]) (hP0 : P ≠ 0)
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (ha0 : a ≠ 0) (hPa : P.eval (-b / a) ≠ 0)
    (hroots : ∀ z ∈ P.roots, mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1) :
    Real.log (‖P.leadingCoeff‖ *
        (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod) =
      Real.log ‖a ^ P.natDegree * P.eval (-b / a)‖ +
        (P.roots.map fun ζ : ℂ ↦
          (ENNReal.logMinus (mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum := by
  have hprod_ne : (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod ≠ 0 := by
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with y
    rcases Multiset.mem_map.mp y with ⟨z, hz, hzw⟩
    exact norm_ne_zero_iff.mpr (blaschkeDenomTerm_ne_zero hdet (hroots z hz) (by simp)) hzw
  have hterm : ∀ z ∈ P.roots,
      (if ‖a * z + b‖ < ‖c * z + d‖ then ‖(a * z + b) / (c * z + d)‖ else 1) ≠ 0 := by
    intro z hz
    by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
    · simp only [hlt, ↓reduceIte, norm_div, ne_eq, div_eq_zero_iff, norm_eq_zero]
      have hden : c * z + d ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact (norm_nonneg _).not_gt hlt
      refine not_or.mpr ⟨fun hnum ↦ hPa ?_, hden⟩
      have hz_eq : z = -b / a := by
        have : a * z = -b := eq_neg_of_add_eq_zero_left hnum
        field_simp [ha0]; linear_combination this
      rw [← hz_eq]; exact (Polynomial.mem_roots hP0).mp hz
    · simp [hlt]
  have hfac_ne : (P.roots.map fun z ↦
      if ‖a * z + b‖ < ‖c * z + d‖ then ‖(a * z + b) / (c * z + d)‖ else 1).prod ≠ 0 := by
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with y
    rcases Multiset.mem_map.mp y with ⟨z, hz, hzw⟩
    exact hterm z hz hzw
  have hnorm_eq := poly_homog_norm_at_zero P (b := b) (c := c) (d := d) ha0
  have hden_pos : 0 < ‖P.leadingCoeff‖ *
      (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod :=
    mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
      (lt_of_le_of_ne (Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact norm_nonneg _) (Ne.symm hprod_ne))
  have hfac_pos : 0 < (P.roots.map fun z ↦
      if ‖a * z + b‖ < ‖c * z + d‖ then ‖(a * z + b) / (c * z + d)‖ else 1).prod :=
    lt_of_le_of_ne (Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
      split_ifs <;> positivity) (Ne.symm hfac_ne)
  have hlog_homog := congrArg Real.log hnorm_eq
  rw [Real.log_mul hden_pos.ne' hfac_pos.ne'] at hlog_homog
  have hsum_log :
      Real.log (P.roots.map fun z ↦
        if ‖a * z + b‖ < ‖c * z + d‖ then ‖(a * z + b) / (c * z + d)‖ else 1).prod =
      -(P.roots.map fun ζ : ℂ ↦
        (ENNReal.logMinus (mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum := by
    rw [Real.log_multiset_prod, Multiset.map_map, Function.comp_def, ← Multiset.sum_map_neg]
    · congr 1
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      by_cases hlt : ‖a * z + b‖ < ‖c * z + d‖
      · have hden : c * z + d ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hlt; exact (norm_nonneg _).not_gt hlt
        have hpos : 0 < ‖(a * z + b) / (c * z + d)‖ :=
          norm_pos_iff.mpr (by simpa [hlt] using hterm z hz)
        have hle1 : ‖(a * z + b) / (c * z + d)‖ ≤ 1 := by
          rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]; exact hlt.le
        simp only [hlt, ↓reduceIte]
        rw [mobiusModulus_coe_eq_ofReal_norm_rootPsi hden, rootPsi,
          ENNReal.logMinus_ofReal hpos,
          ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)), neg_neg]
      · simp only [hlt, ↓reduceIte, Real.log_one]
        symm
        rw [neg_eq_zero, ENNReal.toReal_eq_zero_iff]
        left
        refine ENNReal.logMinus_eq_zero_of_one_le ?_
        rw [mobiusModulus_apply]
        by_cases hden : c * z + d = 0
        · have hnum : a * z + b ≠ 0 := by
            intro h0; apply hdet
            calc a * d - b * c = a * (c * z + d) - c * (a * z + b) := by ring
              _ = 0 := by rw [h0, hden]; ring
          rw [hden, norm_zero, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hnum)).ne']
          exact le_top
        · rw [← ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hden), ENNReal.one_le_ofReal,
            one_le_div (norm_pos_iff.mpr hden)]
          exact not_lt.mp hlt
    · intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact hterm z hz
  rw [hlog_homog, hsum_log]
  ring

/-- Rational Jensen inequality on Möbius preimages of the unit circle
(`lem:rational-mobius-jensen`).
Let `P, Q : ℂ[X]` be nonzero polynomials with `Q.natDegree ≤ P.natDegree`, and let `a, b, c, d : ℂ`
let `a, b, c, d : ℂ` satisfy `a * d - b * c ≠ 0`, `a ≠ 0`, `‖a‖ ≠ ‖c‖`,
`P.eval (-b / a) ≠ 0`, `Q.eval (-b / a) ≠ 0`, and `∀ z ∈ P.roots + Q.roots,
mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1`. Suppose `M : ℝ` satisfies `0 < M` and
`‖Q.eval ((d * w - b) / (a - c * w)) / P.eval ((d * w - b) / (a - c * w))‖ ≤ M` for all `w` on
the unit circle `sphere 0 1` with `a - c * w ≠ 0`. Then
```
(Q.roots.map fun ρ ↦ (ENNReal.logMinus (mobiusModulus a b c d ρ)).toReal).sum -
  (P.roots.map fun ζ ↦ (ENNReal.logMinus (mobiusModulus a b c d ζ)).toReal).sum
  ≤ Real.log M - Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖.
``` -/
theorem circle_max_log_ratPoly_le {P Q : ℂ[X]} (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hdeg : Q.natDegree ≤ P.natDegree) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (ha0 : a ≠ 0) (hac : ‖a‖ ≠ ‖c‖)
    (hPa : P.eval (-b / a) ≠ 0) (hQa : Q.eval (-b / a) ≠ 0)
    (hroots_circle : ∀ z : ℂ, z ∈ P.roots ∨ z ∈ Q.roots →
      mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1)
    {M : ℝ} (_hM : 0 < M)
    (hbound : ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
      ‖Q.eval ((d * w - b) / (a - c * w)) / P.eval ((d * w - b) / (a - c * w))‖ ≤ M) :
    (Q.roots.map fun ρ : ℂ ↦
        (ENNReal.logMinus (mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum -
      (P.roots.map fun ζ : ℂ ↦
        (ENNReal.logMinus (mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum ≤
      Real.log M - Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖ := by
  set n : ℕ := P.natDegree
  set m : ℕ := Q.natDegree
  set D : ℕ := n - m
  have hn_eq : m + D = n := Nat.add_sub_of_le hdeg
  let infDenom : ℂ → ℂ := fun w ↦
    if ‖c‖ < ‖a‖ then a - c * w else c * (1 - starRingEnd ℂ (a / c) * w)
  let gQ : ℂ → ℂ := fun w ↦
    Q.leadingCoeff * (Q.roots.map fun z ↦ blaschkeDenomTerm a b c d z w).prod * infDenom w ^ D
  let gP : ℂ → ℂ := fun w ↦
    P.leadingCoeff * (P.roots.map fun z ↦ blaschkeDenomTerm a b c d z w).prod
  have hinfDenom_an : AnalyticOnNhd ℂ infDenom Set.univ := by
    by_cases hlt : ‖c‖ < ‖a‖
    · have heq : infDenom = fun w ↦ a - c * w := by ext w; simp [infDenom, hlt]
      rw [heq]; fun_prop
    · have heq : infDenom = fun w ↦ c * (1 - starRingEnd ℂ (a / c) * w) := by
        ext w; simp [infDenom, hlt]
      rw [heq]; fun_prop
  have hinfDenom_ne : ∀ w ∈ closedBall (0 : ℂ) 1, infDenom w ≠ 0 := by
    intro w hw
    by_cases hlt : ‖c‖ < ‖a‖
    · simp only [infDenom, hlt, ↓reduceIte]
      exact linear_factor_nonvanishing_on_closedBall hlt hw
    · simp only [infDenom, hlt, ↓reduceIte, mul_ne_zero_iff]
      have hgt : ‖a‖ < ‖c‖ := lt_of_le_of_ne (not_lt.mp hlt) hac
      have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hgt)
      refine ⟨hc0, linear_factor_nonvanishing_on_closedBall (u := 1) ?_ hw⟩
      rw [norm_one, Complex.norm_conj, norm_div, div_lt_one (norm_pos_iff.mpr hc0)]
      exact hgt
  have hgQ_an : AnalyticOnNhd ℂ gQ (closedBall (0 : ℂ) 1) := by
    refine AnalyticOnNhd.mono ?_ (Set.subset_univ _)
    exact (AnalyticOnNhd.mul analyticOnNhd_const
      (prod_multiset_analyticOnNhd _ _ fun z _ ↦ blaschkeDenomTerm_analyticOnNhd a b c d z)).mul
      (hinfDenom_an.pow D)
  have hgP_an : AnalyticOnNhd ℂ gP (closedBall (0 : ℂ) 1) := by
    refine AnalyticOnNhd.mono ?_ (Set.subset_univ _)
    exact AnalyticOnNhd.mul analyticOnNhd_const
      (prod_multiset_analyticOnNhd _ _ fun z _ ↦ blaschkeDenomTerm_analyticOnNhd a b c d z)
  have hgQ_ne : ∀ w ∈ closedBall (0 : ℂ) 1, gQ w ≠ 0 := by
    intro w hw
    refine mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0) ?_)
      (pow_ne_zero D (hinfDenom_ne w hw))
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with y
    rcases Multiset.mem_map.mp y with ⟨z, hz, hzw⟩
    exact blaschkeDenomTerm_ne_zero hdet (hroots_circle z (Or.inr hz)) hw hzw
  have hgP_ne : ∀ w ∈ closedBall (0 : ℂ) 1, gP w ≠ 0 := by
    intro w hw
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) ?_
    intro h0
    rcases Multiset.prod_eq_zero_iff.mp h0 with y
    rcases Multiset.mem_map.mp y with ⟨z, hz, hzw⟩
    exact blaschkeDenomTerm_ne_zero hdet (hroots_circle z (Or.inl hz)) hw hzw
  have hg_an : AnalyticOnNhd ℂ (fun w ↦ gQ w / gP w) (closedBall (0 : ℂ) |1|) := by
    rw [abs_one]; exact hgQ_an.div hgP_an hgP_ne
  have hg_ne : ∀ w ∈ closedBall (0 : ℂ) |1|, gQ w / gP w ≠ 0 := by
    rw [abs_one]; exact fun w hw ↦ div_ne_zero (hgQ_ne w hw) (hgP_ne w hw)
  have hjensen := hg_an.circleAverage_log_norm_of_ne_zero hg_ne
  rw [abs_one] at hg_ne
  have hsphere_norm : ∀ w ∈ sphere (0 : ℂ) 1, ‖gQ w / gP w‖ ≤ M := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hden : a - c * w ≠ 0 := by
      intro h0
      have heq : a = c * w := eq_of_sub_eq_zero h0
      apply hac
      rw [heq, norm_mul, hw1, mul_one]
    have hnorm_inf : ‖infDenom w‖ = ‖a - c * w‖ := by
      by_cases hlt : ‖c‖ < ‖a‖
      · simp [infDenom, hlt]
      · simp only [infDenom, hlt, ↓reduceIte]
        have hgt : ‖a‖ < ‖c‖ := lt_of_le_of_ne (not_lt.mp hlt) hac
        have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hgt)
        have hα : ‖a / c‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hc0)]; exact hgt
        have hfac : 1 - starRingEnd ℂ (a / c) * w ≠ 0 :=
          linear_factor_nonvanishing_on_closedBall (u := 1)
            (by rw [norm_one, Complex.norm_conj]; exact hα) (sphere_subset_closedBall hw)
        have hid : c * w - a =
            (c * (1 - starRingEnd ℂ (a / c) * w)) *
              ((w - a / c) / (1 - starRingEnd ℂ (a / c) * w)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hfac, mul_sub, mul_div_cancel₀ _ hc0]
        have hneg : ‖c * w - a‖ = ‖a - c * w‖ := by
          rw [show c * w - a = -(a - c * w) by ring, norm_neg]
        have hbw := blaschke_norm_eq_one_on_sphere hα hw
        calc ‖c * (1 - starRingEnd ℂ (a / c) * w)‖
            = ‖c * (1 - starRingEnd ℂ (a / c) * w)‖ *
                ‖(w - a / c) / (1 - starRingEnd ℂ (a / c) * w)‖ := by rw [hbw, mul_one]
          _ = ‖c * w - a‖ := by rw [← norm_mul, ← hid]
          _ = ‖a - c * w‖ := hneg
    have hgQ_norm : ‖gQ w‖ =
        ‖(a - c * w) ^ m * Q.eval ((d * w - b) / (a - c * w))‖ * ‖a - c * w‖ ^ D := by
      calc ‖gQ w‖
          = (‖Q.leadingCoeff‖ *
              (Q.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z w‖).prod) *
              ‖infDenom w‖ ^ D := by
              simp [gQ, norm_pow, Multiset.norm_prod]
        _ = ‖(a - c * w) ^ m * Q.eval ((d * w - b) / (a - c * w))‖ * ‖a - c * w‖ ^ D := by
              rw [poly_homog_norm_on_sphere Q hw hden, hnorm_inf]
    have hgP_norm : ‖gP w‖ =
        ‖(a - c * w) ^ n * P.eval ((d * w - b) / (a - c * w))‖ := by
      calc ‖gP w‖
          = ‖P.leadingCoeff‖ *
              (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z w‖).prod := by
              simp [gP, Multiset.norm_prod]
        _ = ‖(a - c * w) ^ n * P.eval ((d * w - b) / (a - c * w))‖ :=
              (poly_homog_norm_on_sphere P hw hden).symm
    rw [norm_div, hgQ_norm, hgP_norm]
    have hpow : ‖a - c * w‖ ^ n = ‖a - c * w‖ ^ m * ‖a - c * w‖ ^ D := by
      rw [← pow_add, hn_eq]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hpow]
    have hm_ne : ‖a - c * w‖ ^ m ≠ 0 := pow_ne_zero m (norm_ne_zero_iff.mpr hden)
    have hD_ne : ‖a - c * w‖ ^ D ≠ 0 := pow_ne_zero D (norm_ne_zero_iff.mpr hden)
    calc (‖a - c * w‖ ^ m * ‖Q.eval ((d * w - b) / (a - c * w))‖ * ‖a - c * w‖ ^ D) /
          (‖a - c * w‖ ^ m * ‖a - c * w‖ ^ D * ‖P.eval ((d * w - b) / (a - c * w))‖)
        = ‖Q.eval ((d * w - b) / (a - c * w))‖ / ‖P.eval ((d * w - b) / (a - c * w))‖ := by
          field_simp [hm_ne, hD_ne]
      _ = ‖Q.eval ((d * w - b) / (a - c * w)) / P.eval ((d * w - b) / (a - c * w))‖ := by
          rw [norm_div]
      _ ≤ M := hbound w hw hden
  have hg_an' : AnalyticOnNhd ℂ (fun w ↦ gQ w / gP w) (closedBall 0 1) := by
    simpa using hg_an
  have havg_le : Real.circleAverage (fun w ↦ Real.log ‖gQ w / gP w‖) 0 1 ≤ Real.log M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ fun w hw ↦ ?_
    · have hw_sub : sphere (0 : ℂ) |1| ⊆ closedBall (0 : ℂ) 1 := by
        simpa using (sphere_subset_closedBall : sphere (0 : ℂ) 1 ⊆ closedBall 0 1)
      exact (hg_an'.mono hw_sub).meromorphicOn.circleIntegrable_log_norm
    · have hw' : w ∈ sphere (0 : ℂ) 1 := by simpa using hw
      exact Real.log_le_log (norm_pos_iff.mpr (hg_ne w (sphere_subset_closedBall hw')))
        (hsphere_norm w hw')
  rw [hjensen] at havg_le
  have hinf0_eq : ‖infDenom 0‖ = max ‖a‖ ‖c‖ := by
    by_cases hlt : ‖c‖ < ‖a‖
    · simp [infDenom, hlt, max_eq_left hlt.le]
    · simp [infDenom, hlt, max_eq_right (not_lt.mp hlt)]
  have hlog_inf0 : Real.log ‖a‖ ≤ Real.log ‖infDenom 0‖ := by
    rw [hinf0_eq]
    exact Real.log_le_log (norm_pos_iff.mpr ha0) (le_max_left _ _)
  have hdenQ_pos : 0 < ‖Q.leadingCoeff‖ *
      (Q.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod := by
    refine mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)) ?_
    refine lt_of_le_of_ne (Multiset.prod_nonneg fun x hx ↦ ?_) fun h0 ↦ ?_
    · rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact norm_nonneg _
    · rcases Multiset.prod_eq_zero_iff.mp h0.symm with y
      rcases Multiset.mem_map.mp y with ⟨z, hz, hzw⟩
      exact norm_ne_zero_iff.mpr
        (blaschkeDenomTerm_ne_zero hdet (hroots_circle z (Or.inr hz)) (by simp)) hzw
  have hgQ_0 : Real.log ‖gQ 0‖ =
      Real.log ‖a ^ m * Q.eval (-b / a)‖ +
        (Q.roots.map fun ρ : ℂ ↦
          (ENNReal.logMinus (mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum +
        D * Real.log ‖infDenom 0‖ := by
    have hnorm0 : ‖gQ 0‖ =
        (‖Q.leadingCoeff‖ * (Q.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod) *
          ‖infDenom 0‖ ^ D := by
      simp [gQ, norm_pow, Multiset.norm_prod]
    rw [hnorm0, Real.log_mul hdenQ_pos.ne'
      (pow_ne_zero D (norm_ne_zero_iff.mpr (hinfDenom_ne 0 (by simp)))), Real.log_pow,
      log_prod_blaschkeDenomTerm_zero_identity Q hQ0 hdet ha0 hQa
        (fun z hz ↦ hroots_circle z (Or.inr hz))]
  have hgP_0 : Real.log ‖gP 0‖ =
      Real.log ‖a ^ n * P.eval (-b / a)‖ +
        (P.roots.map fun ζ : ℂ ↦
          (ENNReal.logMinus (mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum := by
    have hnorm0 : ‖gP 0‖ =
        ‖P.leadingCoeff‖ * (P.roots.map fun z ↦ ‖blaschkeDenomTerm a b c d z 0‖).prod := by
      simp [gP, Multiset.norm_prod]
    rw [hnorm0, log_prod_blaschkeDenomTerm_zero_identity P hP0 hdet ha0 hPa
      (fun z hz ↦ hroots_circle z (Or.inl hz))]
  have hlog_quot : Real.log ‖gQ 0 / gP 0‖ = Real.log ‖gQ 0‖ - Real.log ‖gP 0‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (hgQ_ne 0 (by simp)))
      (norm_ne_zero_iff.mpr (hgP_ne 0 (by simp)))]
  have hlog_ratio :
      Real.log ‖a ^ m * Q.eval (-b / a)‖ + D * Real.log ‖a‖ - Real.log ‖a ^ n * P.eval (-b / a)‖ =
      Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖ := by
    have h1 : ‖a ^ m * Q.eval (-b / a)‖ = ‖a‖ ^ m * ‖Q.eval (-b / a)‖ := by
      rw [norm_mul, norm_pow]
    have h2 : ‖a ^ n * P.eval (-b / a)‖ = ‖a‖ ^ n * ‖P.eval (-b / a)‖ := by
      rw [norm_mul, norm_pow]
    rw [h1, h2, Real.log_mul (pow_ne_zero m (norm_ne_zero_iff.mpr ha0)) (norm_ne_zero_iff.mpr hQa),
      Real.log_mul (pow_ne_zero n (norm_ne_zero_iff.mpr ha0)) (norm_ne_zero_iff.mpr hPa),
      Real.log_pow, Real.log_pow, norm_div, Real.log_div (norm_ne_zero_iff.mpr hQa)
        (norm_ne_zero_iff.mpr hPa)]
    have hnat : (m : ℝ) + (D : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    rw [← hnat, add_mul]
    ring
  have hD_le : (D : ℝ) * Real.log ‖a‖ ≤ (D : ℝ) * Real.log ‖infDenom 0‖ :=
    mul_le_mul_of_nonneg_left hlog_inf0 (Nat.cast_nonneg D)
  calc (Q.roots.map fun ρ : ℂ ↦
        (ENNReal.logMinus (mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum -
      (P.roots.map fun ζ : ℂ ↦
        (ENNReal.logMinus (mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum
      = Real.log ‖gQ 0 / gP 0‖ -
          (Real.log ‖a ^ m * Q.eval (-b / a)‖ + D * Real.log ‖infDenom 0‖ -
            Real.log ‖a ^ n * P.eval (-b / a)‖) := by
          rw [hlog_quot, hgQ_0, hgP_0]; ring
    _ ≤ Real.log M -
          (Real.log ‖a ^ m * Q.eval (-b / a)‖ + D * Real.log ‖infDenom 0‖ -
            Real.log ‖a ^ n * P.eval (-b / a)‖) := by
          linarith
    _ ≤ Real.log M -
          (Real.log ‖a ^ m * Q.eval (-b / a)‖ + D * Real.log ‖a‖ -
            Real.log ‖a ^ n * P.eval (-b / a)‖) := by
          linarith
    _ = Real.log M - Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖ := by
          rw [hlog_ratio]

end RationalJensen

end Complex

end
