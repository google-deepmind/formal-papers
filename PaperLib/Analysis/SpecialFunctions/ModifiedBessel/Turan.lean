module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Order Monotonicity, Riccati Comparison, and Turán Inequalities for Modified Bessel Functions

Quantitative order monotonicity, asymptotic-free Riccati barrier comparison, Segura ratio bounds,
Baricz Turán inequalities, mixed `I_ν(a) K_ν(b)` product monotonicity, and discrete fourth-order
Turán lower bounds and positivity for modified Bessel functions on `(0, ∞)`.

## Main declarations

* `Real.besselK_abs_left`, `Real.besselK_lt_besselK_left`, `Real.strictMonoOn_besselK_left`,
  `Real.besselK_lt_besselK_of_abs_lt`, `Real.besselK_le_besselK_of_abs_le`,
  `Real.besselK_eq_zero_of_nonpos`, `Real.besselK_zero_right`, `Real.besselK_zero_eq_besselK_zero`,
  `Real.not_besselK_lt_besselK_of_nonpos`, `Real.not_besselK_lt_besselK_zero`: strict order
  monotonicity of `besselK` on `(0, ∞)` and sharpness at `x ≤ 0`.
* `Real.integrable_exp_neg_mul_cosh_add_mul`, `Real.integral_exp_neg_mul_cosh_add_mul`,
  `Real.sq_besselK_lt_mul`, `Real.sq_besselK_le_mul`: whole-line hyperbolic integral and strict
  Turán inequality `besselK ν x ^ 2 < besselK (ν - 1) x * besselK (ν + 1) x`.
* `Real.besselKLogDeriv`, `Real.besselKLogDeriv_def`, `Real.besselKLogDeriv_neg_left`,
  `Real.besselKLogDeriv_abs_left`, `Real.besselKLogDeriv_zero_right`,
  `Real.besselKLogDeriv_eq_add_one`, `Real.besselKLogDeriv_eq_sub_one`,
  `Real.abs_lt_besselKLogDeriv`, `Real.besselKLogDeriv_pos`,
  `Real.sq_mul_besselK_sub_one_mul_add_one_div_sq`, `Real.exists_besselKLogDeriv_le_mul`,
  `Real.hasDerivAt_besselKLogDeriv`, `Real.deriv_besselKLogDeriv`,
  `Real.besselKLogDeriv_lt_of_riccati_supersolution`,
  `Real.lt_besselKLogDeriv_of_riccati_subsolution`: scaled logarithmic derivative and Riccati
  supersolution and subsolution comparison principles.
* `Real.sqrt_sq_add_sq_lt_besselKLogDeriv`, `Real.sqrt_sq_add_sq_add_div_lt_besselKLogDeriv`,
  `Real.besselK_neg_one_half_div_besselK_one_half`, `Real.div_add_sqrt_lt_besselK_div_besselK`,
  `Real.div_add_sqrt_le_besselK_div_besselK`, `Real.besselKLogDeriv_one_half`,
  `Real.sq_besselK_one_half_div_mul`, `Real.besselKLogDeriv_lt_sqrt_sq_add_self_add_sq`,
  `Real.besselKLogDeriv_le_sqrt_sq_add_self_add_sq`, `Real.div_one_add_lt_sq_besselK_div_mul`,
  `Real.div_one_add_le_sq_besselK_div_mul`, `Real.sqrt_sq_add_self_lt_besselKLogDeriv_zero`,
  `Real.besselKLogDeriv_zero_lt_sqrt_sq_add_self_add_inv`,
  `Real.one_div_lt_sq_besselK_zero_div_mul`, `Real.sq_besselK_zero_div_mul_lt_div_add_one`,
  `Real.one_div_lt_sq_besselK_intCast_div_mul`: radical, Segura, and Baricz bounds.
* `Real.besselI_div_besselI_lt_div_add_sqrt`, `Real.besselI_div_lt_and_le_besselK_div`,
  `Real.besselI_add_one_mul_besselK_add_one_lt`, `Real.besselI_natCast_mul_besselK_natCast_lt`,
  `Real.besselI_natCast_mul_besselK_natCast_le`: Segura's `besselI` ratio bound and strict order
  decrease of `I_ν(a) K_ν(b)` for `0 < a ≤ b`.
* `Real.besselKTuranFourth`, `Real.besselKTuranFourth_def`, `Real.besselKTuranFourth_eq_rpow_div`,
  `Real.besselKTuranFourth_neg`, `Real.besselKTuranFourth_zero`,
  `Real.neg_two_mul_le_besselKTuranFourth`, `Real.besselKTuranFourth_one_pos`: discrete
  fourth-order Turán combination `Λ_δ(j, x)`, uniform lower bound, and strict positivity at `δ = 1`.

## References

* Aingeru Fernández-Bertolin, Luz Roncal, Diana Stan, *Landis-type results for discrete
  equations*, arXiv:2401.09066 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Strict order monotonicity and nonpositive degeneracy of `Real.besselK` -/

/-- Absolute-value order symmetry `K_{|ν|}(x) = K_ν(x)` for all `ν, x : ℝ`. -/
@[simp, grind =]
theorem besselK_abs_left (ν x : ℝ) : besselK |ν| x = besselK ν x := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν, besselK_neg_left]

private lemma cosh_sub_cosh_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ cosh v - cosh u := by
  have hdiff : cosh v - cosh u = (exp v - exp u) * (1 - exp (-(u + v))) / 2 := by
    have he1 : exp v * exp (-(u + v)) = exp (-u) := by rw [← exp_add]; congr 1; ring
    have he2 : exp u * exp (-(u + v)) = exp (-v) := by rw [← exp_add]; congr 1; ring
    rw [cosh_eq, cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]; ring
  rw [hdiff]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr huv))
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))) zero_le_two

/-- Strict order monotonicity of `Real.besselK` on `[0, ∞)`: for `0 ≤ ν < μ` and `0 < x`,
`besselK ν x < besselK μ x`. -/
theorem besselK_lt_besselK_left {ν μ x : ℝ} (hν : 0 ≤ ν) (hνμ : ν < μ) (hx : 0 < x) :
    besselK ν x < besselK μ x := by
  suffices hpos : 0 < besselK μ x - besselK ν x by linarith
  have hint_μ := integrableOn_exp_neg_mul_cosh_mul_cosh μ hx
  have hint_ν := integrableOn_exp_neg_mul_cosh_mul_cosh ν hx
  let f : ℝ → ℝ := fun t ↦ exp (-x * cosh t) * (cosh (μ * t) - cosh (ν * t))
  have hf_int : IntegrableOn f (Ioi 0) :=
    (hint_μ.sub hint_ν).congr_fun (fun t _ ↦ by dsimp [f]; ring) measurableSet_Ioi
  have hdiff : besselK μ x - besselK ν x = ∫ t in Ioi (0 : ℝ), f t := by
    rw [besselK_def, besselK_def, ← integral_sub hint_μ hint_ν]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [f]; ring
  rw [hdiff]
  have hset : ∫ t in Icc (1 : ℝ) 2, f t ≤ ∫ t in Ioi (0 : ℝ), f t := by
    refine setIntegral_mono_set hf_int ?_
      (Filter.EventuallySubset.of_subset ((Icc_subset_Ioi_iff (by norm_num)).mpr zero_lt_one))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (exp_pos _).le
      (cosh_sub_cosh_nonneg (mul_nonneg hν ht.le) (mul_le_mul_of_nonneg_right hνμ.le ht.le))
  have hmn : 0 < μ - ν := sub_pos.mpr hνμ
  have h1e : 0 < 1 - exp (-(μ - ν)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  let c : ℝ := exp (-x * cosh 2) * ((μ - ν) * (1 - exp (-(μ - ν))) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hconst : ∫ _ in Icc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  refine hc_pos.trans_le ((hconst ▸ setIntegral_mono_on
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (hf_int.mono_set ((Icc_subset_Ioi_iff (by norm_num)).mpr zero_lt_one))
    measurableSet_Icc fun t ht ↦ ?_).trans hset)
  have hexp_x : exp (-x * cosh 2) ≤ exp (-x * cosh t) := by
    have hct := cosh_sub_cosh_nonneg (zero_le_one.trans ht.1) ht.2
    exact exp_le_exp.mpr (by nlinarith)
  have hfac : cosh (μ * t) - cosh (ν * t) =
      exp (ν * t) * (exp ((μ - ν) * t) - 1) * (1 - exp (-(μ * t + ν * t))) / 2 := by
    have he1 : exp (ν * t) * exp ((μ - ν) * t) = exp (μ * t) := by rw [← exp_add]; congr 1; ring
    have he2 : exp (μ * t) * exp (-(μ * t + ν * t)) = exp (-(ν * t)) := by
      rw [← exp_add]; congr 1; ring
    have he3 : exp (ν * t) * exp (-(μ * t + ν * t)) = exp (-(μ * t)) := by
      rw [← exp_add]; congr 1; ring
    rw [cosh_eq, cosh_eq]
    linear_combination -(1 - exp (-(μ * t + ν * t))) / 2 * he1 + he2 / 2 - he3 / 2
  have h_emv : μ - ν ≤ exp ((μ - ν) * t) - 1 := by
    linarith [le_mul_of_one_le_right hmn.le ht.1, add_one_le_exp ((μ - ν) * t)]
  have h_eplus : 1 - exp (-(μ - ν)) ≤ 1 - exp (-(μ * t + ν * t)) := by
    linarith [exp_le_exp.mpr (by nlinarith [ht.1] : -(μ * t + ν * t) ≤ -(μ - ν))]
  have h_prod1 : μ - ν ≤ exp (ν * t) * (exp ((μ - ν) * t) - 1) := by
    simpa using mul_le_mul (one_le_exp (by nlinarith [ht.1])) h_emv hmn.le (exp_pos _).le
  have h_cd : (μ - ν) * (1 - exp (-(μ - ν))) / 2 ≤ cosh (μ * t) - cosh (ν * t) := by
    rw [hfac]
    exact div_le_div_of_nonneg_right (mul_le_mul h_prod1 h_eplus h1e.le (hmn.le.trans h_prod1))
      zero_le_two
  exact mul_le_mul hexp_x h_cd (by positivity) (exp_pos _).le

/-- For `0 < x`, `ν ↦ besselK ν x` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_besselK_left {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun ν ↦ besselK ν x) (Ici 0) :=
  fun _ hν _ _ hνμ ↦ besselK_lt_besselK_left hν hνμ hx

/-- Strict order monotonicity in absolute value: `|ν| < |μ| → 0 < x → besselK ν x < besselK μ x`. -/
theorem besselK_lt_besselK_of_abs_lt {ν μ x : ℝ} (h : |ν| < |μ|) (hx : 0 < x) :
    besselK ν x < besselK μ x := by
  rw [← besselK_abs_left ν x, ← besselK_abs_left μ x]
  exact besselK_lt_besselK_left (abs_nonneg ν) h hx

/-- Nonstrict order monotonicity in absolute value: `|ν| ≤ |μ| → 0 < x → besselK ν x ≤ besselK μ x`.
-/
theorem besselK_le_besselK_of_abs_le {ν μ x : ℝ} (h : |ν| ≤ |μ|) (hx : 0 < x) :
    besselK ν x ≤ besselK μ x := by
  rw [← besselK_abs_left ν x, ← besselK_abs_left μ x]
  exact besselK_mono_left hx (abs_nonneg ν) h

/-- For `x ≤ 0`, Schläfli's integral is non-integrable on `(0, ∞)`, so `besselK ν x = 0`. -/
theorem besselK_eq_zero_of_nonpos (ν : ℝ) {x : ℝ} (hx : x ≤ 0) : besselK ν x = 0 := by
  rw [besselK_def]
  exact integral_undef (not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν hx)

/-- Evaluation at `x = 0`: `besselK ν 0 = 0` for all `ν : ℝ`. -/
@[simp, grind =]
theorem besselK_zero_right (ν : ℝ) : besselK ν 0 = 0 := besselK_eq_zero_of_nonpos ν le_rfl

/-- Degeneracy at `x = 0`: `besselK ν 0 = besselK μ 0` for all `ν, μ : ℝ`. -/
theorem besselK_zero_eq_besselK_zero (ν μ : ℝ) : besselK ν 0 = besselK μ 0 := by simp

/-- Sharpness of `0 < x` in `besselK_lt_besselK_left`: fails for all `x ≤ 0`. -/
theorem not_besselK_lt_besselK_of_nonpos (ν μ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ¬ besselK ν x < besselK μ x := by
  rw [besselK_eq_zero_of_nonpos ν hx, besselK_eq_zero_of_nonpos μ hx]; exact lt_irrefl 0

/-- Sharpness witness at `x = 0`: `¬ besselK ν 0 < besselK μ 0`. -/
theorem not_besselK_lt_besselK_zero (ν μ : ℝ) : ¬ besselK ν 0 < besselK μ 0 :=
  not_besselK_lt_besselK_of_nonpos ν μ le_rfl

/-! ### Whole-line integral and strict Turán inequality for `Real.besselK` -/

private lemma integrable_exp_neg_mul_cosh_mul_cosh_univ (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ exp (-x * cosh t) * cosh (μ * t)) := by
  have hIoi := integrableOn_exp_neg_mul_cosh_mul_cosh μ hx
  have hIic : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (μ * t)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, cosh_neg, mul_neg] using hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- For `0 < x` and any `μ : ℝ`, `t ↦ exp (-x * cosh t + μ * t)` is integrable on `ℝ`. -/
theorem integrable_exp_neg_mul_cosh_add_mul (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ exp (-x * cosh t + μ * t)) := by
  refine ((integrable_exp_neg_mul_cosh_mul_cosh_univ μ hx).const_mul 2).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_add, cosh_eq (μ * t)]
  nlinarith [exp_pos (-(μ * t)), exp_pos (-x * cosh t)]

/-- Whole-line hyperbolic Laplace integral `∫ t : ℝ, exp (-x * cosh t + μ * t) = 2 * besselK μ x`
for `0 < x`. -/
theorem integral_exp_neg_mul_cosh_add_mul (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, exp (-x * cosh t + μ * t) = 2 * besselK μ x := by
  have hf := integrable_exp_neg_mul_cosh_add_mul μ hx
  have hf_neg := integrable_exp_neg_mul_cosh_add_mul (-μ) hx
  have hneg : (∫ t : ℝ, exp (-x * cosh t + (-μ) * t)) = ∫ t : ℝ, exp (-x * cosh t + μ * t) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [cosh_neg]; ring_nf)
  have hadd : (∫ t : ℝ, exp (-x * cosh t + μ * t)) + (∫ t : ℝ, exp (-x * cosh t + (-μ) * t)) =
      2 * ∫ t : ℝ, exp (-x * cosh t) * cosh (μ * t) := by
    rw [← integral_add hf hf_neg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [exp_add, exp_add, cosh_eq (μ * t)]; ring_nf)
  have heven : (∫ t : ℝ, exp (-x * cosh t) * cosh (μ * t)) = 2 * besselK μ x := by
    have habs := integral_comp_abs (f := fun t : ℝ ↦ exp (-x * cosh t) * cosh (μ * t))
    have hcongr : (fun t : ℝ ↦ exp (-x * cosh |t|) * cosh (μ * |t|)) =
        fun t : ℝ ↦ exp (-x * cosh t) * cosh (μ * t) := funext fun t ↦ by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, cosh_neg, mul_neg, cosh_neg]
    rwa [hcongr, ← besselK_def] at habs
  linarith

private lemma cosh_sub_one_eq (u : ℝ) : cosh u - 1 = (exp u - 1) ^ 2 * exp (-u) / 2 := by
  have hinv : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq]; linear_combination -(exp u - 2) / 2 * hinv

/-- **Strict Turán inequality for `Real.besselK`**: for every `ν : ℝ` and `0 < x`,
`besselK ν x ^ 2 < besselK (ν - 1) x * besselK (ν + 1) x`. -/
theorem sq_besselK_lt_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν x ^ 2 < besselK (ν - 1) x * besselK (ν + 1) x := by
  suffices hpos : 0 < 4 * (besselK (ν - 1) x * besselK (ν + 1) x - besselK ν x ^ 2) by linarith
  let gm : ℝ → ℝ := fun t ↦ exp (-x * cosh t + (ν - 1) * t)
  let gp : ℝ → ℝ := fun t ↦ exp (-x * cosh t + (ν + 1) * t)
  let g0 : ℝ → ℝ := fun t ↦ exp (-x * cosh t + ν * t)
  have hgm : Integrable gm := integrable_exp_neg_mul_cosh_add_mul (ν - 1) hx
  have hgp : Integrable gp := integrable_exp_neg_mul_cosh_add_mul (ν + 1) hx
  have hg0 : Integrable g0 := integrable_exp_neg_mul_cosh_add_mul ν hx
  let ker : ℝ → ℝ → ℝ := fun t s ↦ exp (-x * (cosh t + cosh s) + ν * (t + s)) * (cosh (t - s) - 1)
  have hker_eq (t s : ℝ) : ker t s = (gm t * gp s + gp t * gm s) / 2 - g0 t * g0 s := by
    dsimp [ker, gm, gp, g0]; rw [cosh_eq (t - s)]
    have h1 : exp (-x * cosh t + (ν - 1) * t) * exp (-x * cosh s + (ν + 1) * s) =
        exp (-x * (cosh t + cosh s) + ν * (t + s)) * exp (-(t - s)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (-x * cosh t + (ν + 1) * t) * exp (-x * cosh s + (ν - 1) * s) =
        exp (-x * (cosh t + cosh s) + ν * (t + s)) * exp (t - s) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h3 : exp (-x * cosh t + ν * t) * exp (-x * cosh s + ν * s) =
        exp (-x * (cosh t + cosh s) + ν * (t + s)) := by rw [← exp_add]; congr 1; ring
    rw [h1, h2, h3]; ring
  have hker_int_s (t : ℝ) : Integrable (ker t) :=
    ((((hgp.const_mul (gm t)).add (hgm.const_mul (gp t))).div_const 2).sub
      (hg0.const_mul (g0 t))).congr (Eventually.of_forall fun s ↦ (hker_eq t s).symm)
  let H : ℝ → ℝ := fun t ↦ ∫ s : ℝ, ker t s
  have hH_eq (t : ℝ) :
      H t = (gm t * ∫ s, gp s) / 2 + (gp t * ∫ s, gm s) / 2 - g0 t * ∫ s, g0 s := by
    have hi1 : Integrable (fun s ↦ (gm t * gp s + gp t * gm s) / 2) :=
      ((hgp.const_mul (gm t)).add (hgm.const_mul (gp t))).div_const 2
    calc H t = ∫ s : ℝ, ((gm t * gp s + gp t * gm s) / 2 - g0 t * g0 s) :=
          integral_congr_ae (Eventually.of_forall fun s ↦ hker_eq t s)
      _ = (gm t * ∫ s, gp s) / 2 + (gp t * ∫ s, gm s) / 2 - g0 t * ∫ s, g0 s := by
          rw [integral_sub hi1 (hg0.const_mul (g0 t)), integral_div,
            integral_add (hgp.const_mul (gm t)) (hgm.const_mul (gp t)),
            integral_const_mul, integral_const_mul, integral_const_mul, add_div]
  have ho1 : Integrable (fun t ↦ (gm t * ∫ s, gp s) / 2) := (hgm.mul_const _).div_const 2
  have ho2 : Integrable (fun t ↦ (gp t * ∫ s, gm s) / 2) := (hgp.mul_const _).div_const 2
  have ho12 : Integrable (fun t ↦ (gm t * ∫ s, gp s) / 2 + (gp t * ∫ s, gm s) / 2) := ho1.add ho2
  have ho3 : Integrable (fun t ↦ g0 t * ∫ s, g0 s) := hg0.mul_const _
  have hH_int : Integrable H :=
    (ho12.sub ho3).congr (Eventually.of_forall fun t ↦ (hH_eq t).symm)
  have hId : 4 * (besselK (ν - 1) x * besselK (ν + 1) x - besselK ν x ^ 2) = ∫ t : ℝ, H t := by
    have hcalc : ∫ t : ℝ, H t = ((∫ t, gm t) * ∫ s, gp s) / 2 + ((∫ t, gp t) * ∫ s, gm s) / 2 -
        (∫ t, g0 t) * ∫ s, g0 s := by
      rw [integral_congr_ae (Eventually.of_forall hH_eq), integral_sub ho12 ho3,
        integral_add ho1 ho2, integral_div, integral_div,
        integral_mul_const, integral_mul_const, integral_mul_const]
    rw [hcalc]; dsimp [gm, gp, g0]
    rw [integral_exp_neg_mul_cosh_add_mul (ν - 1) hx,
      integral_exp_neg_mul_cosh_add_mul (ν + 1) hx,
      integral_exp_neg_mul_cosh_add_mul ν hx]; ring
  rw [hId]
  have hker_nn (t s : ℝ) : 0 ≤ ker t s :=
    mul_nonneg (exp_pos _).le ((cosh_sub_one_eq (t - s)).symm ▸ by positivity)
  have houter : ∫ t in Icc (0 : ℝ) 1, H t ≤ ∫ t : ℝ, H t :=
    setIntegral_le_integral hH_int (Eventually.of_forall fun t ↦ integral_nonneg (hker_nn t))
  let c : ℝ := exp (-2 * x * cosh 3 - 4 * |ν|) * (cosh 1 - 1)
  have hc1 : 0 < cosh 1 - 1 := by
    rw [cosh_sub_one_eq 1]
    have : 0 < exp 1 - 1 := sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_one)
    positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hconst_t : ∫ _ in Icc (0 : ℝ) 1, c = c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]; ring
  refine hc_pos.trans_le ((hconst_t ▸ setIntegral_mono_on
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hH_int.integrableOn measurableSet_Icc
    fun t ht ↦ ?_).trans houter)
  have hconst_s : ∫ _ in Icc (2 : ℝ) 3, c = c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  refine (hconst_s ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (hker_int_s t).integrableOn measurableSet_Icc fun s hs ↦ ?_).trans
    (setIntegral_le_integral (hker_int_s t) (Eventually.of_forall (hker_nn t)))
  have hct : cosh t ≤ cosh 3 := by
    linarith [cosh_sub_cosh_nonneg ht.1 (ht.2.trans (by norm_num : (1 : ℝ) ≤ 3))]
  have hcs : cosh s ≤ cosh 3 := by
    linarith [cosh_sub_cosh_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s) hs.2]
  have hcdiff : cosh 1 - 1 ≤ cosh (t - s) - 1 := by
    rw [show t - s = -(s - t) by ring, cosh_neg]
    linarith [cosh_sub_cosh_nonneg zero_le_one (by linarith [ht.2, hs.1] : 1 ≤ s - t)]
  have hv : -4 * |ν| ≤ ν * (t + s) := by
    have habs : -(|ν| * (t + s)) ≤ ν * (t + s) := by
      simpa [abs_mul, abs_of_nonneg (by linarith [ht.1, hs.1] : 0 ≤ t + s)] using
        neg_abs_le (ν * (t + s))
    nlinarith [abs_nonneg ν, ht.2, hs.2]
  exact mul_le_mul (exp_le_exp.mpr (by nlinarith)) hcdiff hc1.le (exp_pos _).le

/-- Nonstrict Turán inequality `besselK ν x ^ 2 ≤ besselK (ν - 1) x * besselK (ν + 1) x`. -/
theorem sq_besselK_le_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν x ^ 2 ≤ besselK (ν - 1) x * besselK (ν + 1) x :=
  (sq_besselK_lt_mul ν hx).le

/-! ### Scaled logarithmic derivative `Real.besselKLogDeriv` and Riccati comparison -/

/-- Scaled logarithmic derivative `besselKLogDeriv ν x = -x * K_ν'(x) / K_ν(x)` of Macdonald's
modified Bessel function of the second kind. -/
@[pp_nodot]
def besselKLogDeriv (ν x : ℝ) : ℝ := -x * deriv (besselK ν) x / besselK ν x

/-- Unfolds `Real.besselKLogDeriv` to `-x * deriv (besselK ν) x / besselK ν x`. -/
theorem besselKLogDeriv_def (ν x : ℝ) :
    besselKLogDeriv ν x = -x * deriv (besselK ν) x / besselK ν x := by rfl

@[simp, grind =]
theorem besselKLogDeriv_neg_left (ν x : ℝ) : besselKLogDeriv (-ν) x = besselKLogDeriv ν x := by
  simp [besselKLogDeriv_def, funext (besselK_neg_left ν)]

@[simp, grind =]
theorem besselKLogDeriv_abs_left (ν x : ℝ) : besselKLogDeriv |ν| x = besselKLogDeriv ν x := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν, besselKLogDeriv_neg_left]

@[simp, grind =]
theorem besselKLogDeriv_zero_right (ν : ℝ) : besselKLogDeriv ν 0 = 0 := by
  simp [besselKLogDeriv_def]

/-- Order-raising contiguous formula `besselKLogDeriv ν x = x * besselK (ν + 1) x / besselK ν x - ν`
for `0 < x`. -/
theorem besselKLogDeriv_eq_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKLogDeriv ν x = x * besselK (ν + 1) x / besselK ν x - ν := by
  rw [besselKLogDeriv_def, deriv_besselK ν hx]
  field_simp [hx.ne', (besselK_pos ν hx).ne']; ring

/-- Order-lowering contiguous formula
`besselKLogDeriv ν x = x * besselK (ν - 1) x / besselK ν x + ν` for `0 < x`. -/
theorem besselKLogDeriv_eq_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKLogDeriv ν x = x * besselK (ν - 1) x / besselK ν x + ν := by
  rw [besselKLogDeriv_eq_add_one ν hx]
  have hrec := besselK_add_one_sub_besselK_sub_one ν hx
  field_simp [hx.ne', (besselK_pos ν hx).ne'] at hrec ⊢; linarith

/-- Strict lower bound `|ν| < besselKLogDeriv ν x` for `0 < x`. -/
theorem abs_lt_besselKLogDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) : |ν| < besselKLogDeriv ν x := by
  rw [abs_lt]
  have hk0 := besselK_pos ν hx
  have hk1 : 0 < x * besselK (ν + 1) x / besselK ν x := by
    have := besselK_pos (ν + 1) hx; positivity
  have hkm : 0 < x * besselK (ν - 1) x / besselK ν x := by
    have := besselK_pos (ν - 1) hx; positivity
  exact ⟨by linarith [besselKLogDeriv_eq_add_one ν hx],
    by linarith [besselKLogDeriv_eq_sub_one ν hx]⟩

/-- Strict positivity `0 < besselKLogDeriv ν x` for `0 < x`. -/
theorem besselKLogDeriv_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < besselKLogDeriv ν x :=
  (abs_nonneg ν).trans_lt (abs_lt_besselKLogDeriv ν hx)

/-- **Turán-product identity** for `besselKLogDeriv`: for `0 < x`,
`x ^ 2 * besselK (ν - 1) x * besselK (ν + 1) x / besselK ν x ^ 2 = besselKLogDeriv ν x ^ 2 - ν ^ 2`.
-/
theorem sq_mul_besselK_sub_one_mul_add_one_div_sq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * besselK (ν - 1) x * besselK (ν + 1) x / besselK ν x ^ 2 =
      besselKLogDeriv ν x ^ 2 - ν ^ 2 := by
  have hp : besselKLogDeriv ν x + ν = x * besselK (ν + 1) x / besselK ν x := by
    linarith [besselKLogDeriv_eq_add_one ν hx]
  have hm : besselKLogDeriv ν x - ν = x * besselK (ν - 1) x / besselK ν x := by
    linarith [besselKLogDeriv_eq_sub_one ν hx]
  calc x ^ 2 * besselK (ν - 1) x * besselK (ν + 1) x / besselK ν x ^ 2
      = (x * besselK (ν - 1) x / besselK ν x) * (x * besselK (ν + 1) x / besselK ν x) := by ring
    _ = (besselKLogDeriv ν x - ν) * (besselKLogDeriv ν x + ν) := by rw [← hm, ← hp]
    _ = besselKLogDeriv ν x ^ 2 - ν ^ 2 := by ring

/-- Linear growth upper bound on `[1, ∞)`: for every `ν : ℝ`, there exists `C > 0` such that
`besselKLogDeriv ν x ≤ C * x` for all `x ≥ 1`. -/
theorem exists_besselKLogDeriv_le_mul (ν : ℝ) :
    ∃ C > 0, ∀ x ≥ 1, besselKLogDeriv ν x ≤ C * x := by
  let C : ℝ := √(2 * π) * exp (1 + (ν + 1) ^ 2 / 2) + |ν| + 1
  have hC : 0 < C := by have := sqrt_pos.mpr (by positivity : 0 < 2 * π); dsimp [C]; positivity
  refine ⟨C, hC, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hsub : -x + (ν + 1) ^ 2 / (2 * x) ≤ -x + (ν + 1) ^ 2 / 2 := by gcongr; linarith
  have hub' : besselK (ν + 1) x ≤ √(2 * π / x) * exp (-x + (ν + 1) ^ 2 / 2) :=
    (besselK_le_sqrt_two_mul_pi_div_mul_exp (ν + 1) hx0).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsub) (sqrt_nonneg _))
  have hratio : besselK (ν + 1) x / besselK ν x ≤ √(2 * π) * exp (1 + (ν + 1) ^ 2 / 2) := by
    calc besselK (ν + 1) x / besselK ν x
        ≤ (√(2 * π / x) * exp (-x + (ν + 1) ^ 2 / 2)) / (exp (-(x + 1)) / √x) :=
          div_le_div₀ (by positivity) hub' (by positivity)
            (exp_neg_add_one_div_sqrt_le_besselK ν hx1)
      _ = √(2 * π) * exp (1 + (ν + 1) ^ 2 / 2) := by
          rw [sqrt_div (by positivity : (0 : ℝ) ≤ 2 * π),
            show -(x + 1) = -x - 1 by ring, exp_add, exp_sub, exp_add]
          field_simp [(sqrt_pos.mpr hx0).ne', (exp_pos (-x)).ne', (exp_pos 1).ne']
  rw [besselKLogDeriv_eq_add_one ν hx0, mul_div_assoc]
  have h1 := mul_le_mul_of_nonneg_left hratio hx0.le
  dsimp [C]; nlinarith [neg_le_abs ν, abs_nonneg ν]

/-- **Riccati differential equation** for `besselKLogDeriv ν` on `(0, ∞)`. -/
theorem hasDerivAt_besselKLogDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKLogDeriv ν) ((besselKLogDeriv ν x ^ 2 - (x ^ 2 + ν ^ 2)) / x) x := by
  have hk_pos : 0 < besselK ν x := besselK_pos ν hx
  have hd0 : HasDerivAt (besselK ν) (ν / x * besselK ν x - besselK (ν + 1) x) x :=
    (hasDerivAt_besselK ν hx).congr_deriv
      (by linear_combination (besselK_add_one_sub_besselK_sub_one ν hx) / 2)
  have hd1 : HasDerivAt (besselK (ν + 1)) (-((ν + 1) / x * besselK (ν + 1) x) - besselK ν x) x := by
    refine (hasDerivAt_besselK (ν + 1) hx).congr_deriv ?_
    have hrec := besselK_add_one_sub_besselK_sub_one (ν + 1) hx
    rw [add_sub_cancel_right] at hrec ⊢; linear_combination -hrec / 2
  have hev : (fun z ↦ z * besselK (ν + 1) z / besselK ν z - ν) =ᶠ[𝓝 x] besselKLogDeriv ν := by
    filter_upwards [eventually_gt_nhds hx] with z hz using (besselKLogDeriv_eq_add_one ν hz).symm
  refine (((((hasDerivAt_id' x).mul hd1).div hd0 hk_pos.ne').sub_const ν).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  rw [besselKLogDeriv_eq_add_one ν hx]; dsimp only [Pi.mul_apply]
  field_simp [hx.ne', hk_pos.ne']; ring

/-- Formula `deriv (besselKLogDeriv ν) x = (besselKLogDeriv ν x ^ 2 - (x ^ 2 + ν ^ 2)) / x`
for `0 < x`. -/
theorem deriv_besselKLogDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselKLogDeriv ν) x = (besselKLogDeriv ν x ^ 2 - (x ^ 2 + ν ^ 2)) / x :=
  (hasDerivAt_besselKLogDeriv ν hx).deriv

private lemma exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b)) (hga : g a < 0) (hgb : 0 ≤ g b)
    (hd : ∀ x ∈ Ioc a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ 0 ≤ g' c := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Ici 0
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨b, ⟨hab, le_rfl⟩, hgb⟩ hS_bdd
  have hac : a < c := lt_of_le_of_ne hc_mem.1.1 fun h ↦ by
    have hgc0 : 0 ≤ g c := hc_mem.2; rw [← h] at hgc0; linarith
  have hc_ioc : c ∈ Ioc a b := ⟨hac, hc_mem.1.2⟩
  have hlt : ∀ y ∈ Ico a c, g y < 0 := fun y hy ↦ by
    by_contra! hgy
    linarith [hy.2, csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hc_mem.1.2⟩, hgy⟩]
  have hgc : g c = 0 := by
    have htend : Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
      (hd c hc_ioc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto htend ?_) hc_mem.2
    filter_upwards [Ico_mem_nhdsLT hac] with y hy using (hlt y hy).le
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (c + t) - g c)) (𝓝[<] 0) (𝓝 (g' c)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd c hc_ioc)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  refine ⟨c, hc_ioc, hgc, ge_of_tendsto hslope ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hac)] with t ht
  rw [hgc, sub_zero, ← div_eq_inv_mul]
  exact div_nonneg_of_nonpos (hlt (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le ht.2.le

private lemma neg_of_riccati_diff_ineq {f f' s : ℝ → ℝ} {C : ℝ}
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x) (hdiff : ∀ x > 0, s x * f x < x * f' x)
    (hs_gt : ∀ x ≥ 1, x < s x) (hf_le : ∀ x ≥ 1, f x ≤ C * x) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    f x₀ < 0 := by
  by_contra! hfx₀
  obtain ⟨x₁, hx₁_ge, hfx₁⟩ : ∃ x₁ ≥ x₀, 0 < f x₁ := by
    rcases hfx₀.lt_or_eq with hpos | heq
    · exact ⟨x₀, le_rfl, hpos⟩
    · have hf'₀ : 0 < f' x₀ := by
        have h := hdiff x₀ hx₀; rw [← heq, mul_zero] at h; exact pos_of_mul_pos_right h hx₀.le
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t) - f x₀)) (𝓝[>] 0) (𝓝 (f' x₀)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hf_deriv x₀ hx₀)).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      obtain ⟨t, ht_pos : 0 < t, ht_gt⟩ :=
        ((eventually_mem_nhdsWithin).and (hslope.eventually (Ioi_mem_nhds hf'₀))).exists
      rw [← heq, sub_zero] at ht_gt
      exact ⟨x₀ + t, by linarith, pos_of_mul_pos_right ht_gt (inv_pos.mpr ht_pos).le⟩
  have hx₁ : 0 < x₁ := hx₀.trans_le hx₁_ge
  have hf_pos : ∀ x ≥ x₁, 0 < f x := fun z hz ↦ by
    by_contra! hfz
    obtain ⟨c, hc_ioc, hfc_neg, hfc'_neg⟩ :=
      exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg hz
        (fun y hy ↦ (hf_deriv y (hx₁.trans_le hy.1)).neg.continuousAt.continuousWithinAt)
        (neg_neg_of_pos hfx₁) (neg_nonneg.mpr hfz)
        (fun y hy ↦ (hf_deriv y (hx₁.trans hy.1)).neg)
    have hstrict := hdiff c (hx₁.trans hc_ioc.1)
    rw [neg_eq_zero.mp hfc_neg, mul_zero] at hstrict
    nlinarith [neg_nonneg.mp hfc'_neg, hx₁.trans hc_ioc.1]
  let x₂ : ℝ := max x₁ 1
  have hx₂_ge1 : 1 ≤ x₂ := le_max_right x₁ 1
  have hx₂_gex₁ : x₁ ≤ x₂ := le_max_left x₁ 1
  have hfx₂ : 0 < f x₂ := hf_pos x₂ hx₂_gex₁
  let g : ℝ → ℝ := fun x ↦ exp (-x) * f x
  have hg_mono : MonotoneOn g (Ici x₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₂)
      (fun x (hx : x₂ ≤ x) ↦
        ((hasDerivAt_neg x).exp.mul (hf_deriv x (zero_lt_one.trans_le (hx₂_ge1.trans hx))))
          |>.continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact ((hasDerivAt_neg x).exp.mul
        (hf_deriv x (zero_lt_one.trans_le (hx₂_ge1.trans hx.le)))).differentiableAt
          |>.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx1 : 1 ≤ x := hx₂_ge1.trans hx.le
      have hx0' : 0 < x := zero_lt_one.trans_le hx1
      have hxf' := (mul_lt_mul_of_pos_right (hs_gt x hx1) (hf_pos x (hx₂_gex₁.trans hx.le))).trans
        (hdiff x hx0')
      have hd : HasDerivAt g (exp (-x) * (f' x - f x)) x :=
        (((hasDerivAt_neg x).exp.mul (hf_deriv x hx0')).congr_deriv (by ring))
      rw [hd.deriv]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (lt_of_mul_lt_mul_left hxf' hx0'.le).le)
  let M : ℝ := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right C 1)
  let u : ℝ := max (2 * x₂) (4 * M / f x₂ + 1)
  have hu_pos : 0 < u := (by positivity : 0 < 2 * x₂).trans_le (le_max_left _ _)
  let z : ℝ := x₂ + u
  have hz_ge : x₂ ≤ z := by dsimp [z]; linarith
  have hgz : g x₂ ≤ g z := hg_mono (le_rfl : x₂ ∈ Ici x₂) hz_ge hz_ge
  have hexp_z : f x₂ * exp u ≤ f z := by
    dsimp [g, z] at hgz
    have hmul := mul_le_mul_of_nonneg_left hgz (exp_pos z).le
    have h1 : exp z * (exp (-x₂) * f x₂) = f x₂ * exp u := by
      dsimp [z]; rw [← mul_assoc, ← exp_add, show x₂ + u + -x₂ = u by ring, mul_comm]
    have h2 : exp z * (exp (-z) * f z) = f z := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    linarith
  have hu_sq : u ^ 2 / 2 ≤ exp u := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu_pos.le 2
  have hfz_ub : f z ≤ 2 * M * u := by
    calc f z ≤ C * z := hf_le z (hx₂_ge1.trans hz_ge)
      _ ≤ M * z := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ ≤ 2 * M * u := by dsimp [z]; nlinarith [le_max_left (2 * x₂) (4 * M / f x₂ + 1)]
  have hu_gt : 4 * M / f x₂ < u := by linarith [le_max_right (2 * x₂) (4 * M / f x₂ + 1)]
  have hfz_lb : 2 * M * u < f x₂ * (u ^ 2 / 2) := by nlinarith [(div_lt_iff₀ hfx₂).mp hu_gt]
  linarith [mul_le_mul_of_nonneg_left hu_sq hfx₂.le]

/-- **Riccati strict supersolution comparison**: if `b` is differentiable on `(0, ∞)` with
`x ≤ b x` for `x ≥ 1` and `x * b' x < b x ^ 2 - (x ^ 2 + ν ^ 2)` on `(0, ∞)`, then
`besselKLogDeriv ν x < b x` for all `0 < x`. -/
theorem besselKLogDeriv_lt_of_riccati_supersolution (ν : ℝ) {b b' : ℝ → ℝ}
    (hb_deriv : ∀ x > 0, HasDerivAt b (b' x) x) (hb_ge : ∀ x ≥ 1, x ≤ b x)
    (hb_super : ∀ x > 0, x * b' x < b x ^ 2 - (x ^ 2 + ν ^ 2)) {x : ℝ} (hx : 0 < x) :
    besselKLogDeriv ν x < b x := by
  obtain ⟨C, _, hC⟩ := exists_besselKLogDeriv_le_mul ν
  suffices h : besselKLogDeriv ν x - b x < 0 by linarith
  refine neg_of_riccati_diff_ineq (f := fun z ↦ besselKLogDeriv ν z - b z)
    (f' := fun z ↦ (besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) / z - b' z)
    (s := fun z ↦ besselKLogDeriv ν z + b z) (C := C)
    (fun z hz ↦ (hasDerivAt_besselKLogDeriv ν hz).sub (hb_deriv z hz)) (fun z hz ↦ ?_)
    (fun z hz ↦ by linarith [hb_ge z hz, besselKLogDeriv_pos ν (zero_lt_one.trans_le hz)])
    (fun z hz ↦ by linarith [hC z hz, hb_ge z hz]) hx
  have h1 : z * ((besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) / z - b' z) =
      (besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) - z * b' z := by field_simp [hz.ne']
  linarith [hb_super z hz, show (besselKLogDeriv ν z + b z) * (besselKLogDeriv ν z - b z) =
    besselKLogDeriv ν z ^ 2 - b z ^ 2 by ring]

/-- **Riccati strict subsolution comparison**: if `b` is differentiable on `(0, ∞)` with
`x ≤ b x ≤ C * x` for `x ≥ 1` and `b x ^ 2 - (x ^ 2 + ν ^ 2) < x * b' x` on `(0, ∞)`, then
`b x < besselKLogDeriv ν x` for all `0 < x`. -/
theorem lt_besselKLogDeriv_of_riccati_subsolution (ν : ℝ) {b b' : ℝ → ℝ} {C : ℝ}
    (hb_deriv : ∀ x > 0, HasDerivAt b (b' x) x) (hb_ge : ∀ x ≥ 1, x ≤ b x)
    (hb_le : ∀ x ≥ 1, b x ≤ C * x)
    (hb_sub : ∀ x > 0, b x ^ 2 - (x ^ 2 + ν ^ 2) < x * b' x) {x : ℝ} (hx : 0 < x) :
    b x < besselKLogDeriv ν x := by
  suffices h : b x - besselKLogDeriv ν x < 0 by linarith
  refine neg_of_riccati_diff_ineq (f := fun z ↦ b z - besselKLogDeriv ν z)
    (f' := fun z ↦ b' z - (besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) / z)
    (s := fun z ↦ b z + besselKLogDeriv ν z) (C := C)
    (fun z hz ↦ (hb_deriv z hz).sub (hasDerivAt_besselKLogDeriv ν hz)) (fun z hz ↦ ?_)
    (fun z hz ↦ by linarith [hb_ge z hz, besselKLogDeriv_pos ν (zero_lt_one.trans_le hz)])
    (fun z hz ↦ by linarith [hb_le z hz, besselKLogDeriv_pos ν (zero_lt_one.trans_le hz)]) hx
  have h1 : z * (b' z - (besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) / z) =
      z * b' z - (besselKLogDeriv ν z ^ 2 - (z ^ 2 + ν ^ 2)) := by field_simp [hz.ne']
  linarith [hb_sub z hz, show (b z + besselKLogDeriv ν z) * (b z - besselKLogDeriv ν z) =
    b z ^ 2 - besselKLogDeriv ν z ^ 2 by ring]

/-! ### Consequences of Riccati comparison: radical, Segura, and Baricz bounds -/

private lemma hasDerivAt_sqrt_sq_add_const (c z : ℝ) (hpos : 0 < z ^ 2 + c) :
    HasDerivAt (fun w ↦ √(w ^ 2 + c)) (z / √(z ^ 2 + c)) z := by
  refine (HasDerivAt.sqrt ((hasDerivAt_pow 2 z).add_const c) hpos.ne').congr_deriv ?_
  ring

/-- Radical lower bound `√(x ^ 2 + ν ^ 2) < besselKLogDeriv ν x` for all `ν : ℝ` and `0 < x`. -/
theorem sqrt_sq_add_sq_lt_besselKLogDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    √(x ^ 2 + ν ^ 2) < besselKLogDeriv ν x := by
  refine lt_besselKLogDeriv_of_riccati_subsolution ν (b := fun z ↦ √(z ^ 2 + ν ^ 2))
    (b' := fun z ↦ z / √(z ^ 2 + ν ^ 2)) (C := 1 + |ν|)
    (fun z hz ↦ hasDerivAt_sqrt_sq_add_const (ν ^ 2) z (by positivity))
    (fun z _ ↦ le_sqrt_of_sq_le (by linarith [sq_nonneg ν]))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx
  · have hle1 : √(z ^ 2 + ν ^ 2) ≤ z + |ν| := by
      refine (sqrt_le_left (by positivity)).mpr ?_
      rw [← sq_abs ν]; nlinarith [abs_nonneg ν, zero_le_one.trans hz]
    nlinarith [abs_nonneg ν]
  · rw [sq_sqrt (by positivity), sub_self]
    have := sqrt_pos.mpr (by positivity : 0 < z ^ 2 + ν ^ 2); positivity

/-- Refined Riccati subsolution lower bound for `1 ≤ |ν|` and `0 < x`:
`√(x ^ 2 + ν ^ 2 + x ^ 3 / (x ^ 2 + ν ^ 2 / 2)) < besselKLogDeriv ν x`. -/
theorem sqrt_sq_add_sq_add_div_lt_besselKLogDeriv {ν x : ℝ} (hν : 1 ≤ |ν|) (hx : 0 < x) :
    √(x ^ 2 + ν ^ 2 + x ^ 3 / (x ^ 2 + ν ^ 2 / 2)) < besselKLogDeriv ν x := by
  set c : ℝ := ν ^ 2
  have hc1 : 1 ≤ c := by dsimp [c]; rw [← sq_abs]; nlinarith
  set m : ℝ := c - 1
  have hm0 : 0 ≤ m := sub_nonneg.mpr hc1
  let Q : ℝ → ℝ := fun z ↦ z ^ 2 + c / 2
  let u : ℝ → ℝ := fun z ↦ z ^ 2 + c + z ^ 3 / Q z
  let u' : ℝ → ℝ := fun z ↦ 2 * z + z ^ 2 * (z ^ 2 + 3 * (c / 2)) / Q z ^ 2
  refine lt_besselKLogDeriv_of_riccati_subsolution ν (b := fun z ↦ √(u z))
    (b' := fun z ↦ u' z / (2 * √(u z))) (C := 2 + |ν|)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx
  · have hQ : 0 < Q z := by dsimp [Q]; positivity
    have hdQ : HasDerivAt Q (2 * z) z := by
      simpa [Q] using (hasDerivAt_pow 2 z).add_const (c / 2)
    have hdu : HasDerivAt u (u' z) z := by
      refine (((hasDerivAt_pow 2 z).add_const c).add
        ((hasDerivAt_pow 3 z).div hdQ hQ.ne')).congr_deriv ?_
      dsimp [u', Q]; field_simp [hQ.ne']; ring
    exact HasDerivAt.sqrt hdu (by dsimp [u]; positivity)
  · have hz0 : 0 ≤ z := zero_le_one.trans hz
    exact le_sqrt_of_sq_le
      (by dsimp [u, Q]; linarith [show 0 ≤ c + z ^ 3 / (z ^ 2 + c / 2) by positivity])
  · have hQ : z ^ 2 ≤ Q z := by dsimp [Q]; linarith
    have hfrac : z ^ 3 / Q z ≤ z := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hle1 : √(u z) ≤ z + |ν| + 1 := by
      refine (sqrt_le_left (by positivity)).mpr ?_
      have hv : c = |ν| ^ 2 := by dsimp [c]; exact (sq_abs ν).symm
      dsimp [u]; rw [hv]; nlinarith [abs_nonneg ν, zero_le_one.trans hz]
    nlinarith [abs_nonneg ν]
  · have hQ : 0 < Q z := by dsimp [Q]; positivity
    have hu_pos : 0 < u z := by dsimp [u]; positivity
    have hbu : √(u z) ^ 2 - (z ^ 2 + ν ^ 2) = z ^ 3 / Q z := by
      rw [sq_sqrt hu_pos.le]; dsimp [u, c]; ring
    rw [hbu, show z * (u' z / (2 * √(u z))) = z * u' z / (2 * √(u z)) by ring,
      lt_div_iff₀ (by have := sqrt_pos.mpr hu_pos; positivity)]
    have hlhs_nn : 0 ≤ z ^ 3 / Q z * (2 * √(u z)) := by positivity
    rw [← sq_lt_sq₀ hlhs_nn (by dsimp [u']; positivity)]
    have hlhs_sq : (z ^ 3 / Q z * (2 * √(u z))) ^ 2 = 4 * u z * z ^ 6 / Q z ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, sq_sqrt hu_pos.le]; ring
    rw [hlhs_sq]
    suffices hpos : 0 < (z * u' z) ^ 2 - 4 * u z * z ^ 6 / Q z ^ 2 by linarith
    have hcm : c = 1 + m := by dsimp [m]; ring
    have hident : (z * u' z) ^ 2 - 4 * u z * z ^ 6 / Q z ^ 2 =
        (4 * z ^ 10 + 32 * z ^ 9 * m + 32 * z ^ 9 + 4 * z ^ 8 * m ^ 2 + 20 * z ^ 8 * m +
          16 * z ^ 8 + 28 * z ^ 7 * m ^ 2 + 56 * z ^ 7 * m + 28 * z ^ 7 + 4 * z ^ 6 * m ^ 3 +
          21 * z ^ 6 * m ^ 2 + 30 * z ^ 6 * m + 13 * z ^ 6 + 6 * z ^ 5 * m ^ 3 +
          18 * z ^ 5 * m ^ 2 + 18 * z ^ 5 * m + 6 * z ^ 5 + z ^ 4 * m ^ 4 +
          4 * z ^ 4 * m ^ 3 + 6 * z ^ 4 * m ^ 2 + 4 * z ^ 4 * m + z ^ 4) /
          (4 * Q z ^ 4) := by
      dsimp [u, u', Q]; rw [hcm]; field_simp [hQ.ne']; ring
    rw [hident]; positivity

/-- Equality at `ν = 0` in Segura's `besselK` ratio bound:
`besselK (-1 / 2) x / besselK (1 / 2) x = 1`. -/
theorem besselK_neg_one_half_div_besselK_one_half {x : ℝ} (hx : 0 < x) :
    besselK (-1 / 2) x / besselK (1 / 2) x = 1 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, besselK_neg_left,
    div_self (besselK_pos (1 / 2) hx).ne']

/-- **Segura's strict `besselK` ratio bound**: for `0 < ν` and `0 < x`,
`x / (ν + √(ν ^ 2 + x ^ 2)) < besselK (ν - 1 / 2) x / besselK (ν + 1 / 2) x`. -/
theorem div_add_sqrt_lt_besselK_div_besselK {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    x / (ν + √(ν ^ 2 + x ^ 2)) < besselK (ν - 1 / 2) x / besselK (ν + 1 / 2) x := by
  have hsuper : besselKLogDeriv (ν - 1 / 2) x < 1 / 2 + √(x ^ 2 + ν ^ 2) := by
    refine besselKLogDeriv_lt_of_riccati_supersolution (ν - 1 / 2)
      (b := fun z ↦ 1 / 2 + √(z ^ 2 + ν ^ 2)) (b' := fun z ↦ z / √(z ^ 2 + ν ^ 2))
      (fun z hz ↦ (hasDerivAt_sqrt_sq_add_const (ν ^ 2) z (by positivity)).const_add (1 / 2))
      (fun z _ ↦ by linarith [le_sqrt_of_sq_le (by linarith [sq_nonneg ν] : z ^ 2 ≤ z ^ 2 + ν ^ 2)])
      (fun z hz ↦ ?_) hx
    have hs_pos : 0 < √(z ^ 2 + ν ^ 2) := sqrt_pos.mpr (by positivity)
    have hrhs : (1 / 2 + √(z ^ 2 + ν ^ 2)) ^ 2 - (z ^ 2 + (ν - 1 / 2) ^ 2) =
        √(z ^ 2 + ν ^ 2) + ν := by linear_combination sq_sqrt (by positivity : 0 ≤ z ^ 2 + ν ^ 2)
    rw [hrhs]
    have hlt1 : z * (z / √(z ^ 2 + ν ^ 2)) < √(z ^ 2 + ν ^ 2) := by
      rw [mul_div_assoc', div_lt_iff₀ hs_pos, mul_self_sqrt (by positivity)]
      linarith [sq_pos_of_pos hν]
    linarith
  have hcont := besselKLogDeriv_eq_add_one (ν - 1 / 2) hx
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring] at hcont
  have hratio : x * besselK (ν + 1 / 2) x / besselK (ν - 1 / 2) x < ν + √(ν ^ 2 + x ^ 2) := by
    rw [show ν ^ 2 + x ^ 2 = x ^ 2 + ν ^ 2 by ring]; linarith
  rw [div_lt_div_iff₀ (by positivity) (besselK_pos (ν + 1 / 2) hx)]
  linarith [(div_lt_iff₀ (besselK_pos (ν - 1 / 2) hx)).mp hratio]

/-- **Segura's `besselK` ratio bound**: for `0 ≤ ν` and `0 < x`,
`x / (ν + √(ν ^ 2 + x ^ 2)) ≤ besselK (ν - 1 / 2) x / besselK (ν + 1 / 2) x`. -/
theorem div_add_sqrt_le_besselK_div_besselK {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    x / (ν + √(ν ^ 2 + x ^ 2)) ≤ besselK (ν - 1 / 2) x / besselK (ν + 1 / 2) x := by
  rcases hν.eq_or_lt with rfl | hlt
  · rw [zero_sub, zero_pow two_ne_zero, zero_add, zero_add, zero_add, sqrt_sq hx.le,
      div_self hx.ne', besselK_neg_left, div_self (besselK_pos _ hx).ne']
  · exact (div_add_sqrt_lt_besselK_div_besselK hlt hx).le

/-- Exact half-integer value `besselKLogDeriv (1 / 2) x = x + 1 / 2` for `0 < x`. -/
theorem besselKLogDeriv_one_half {x : ℝ} (hx : 0 < x) :
    besselKLogDeriv (1 / 2) x = x + 1 / 2 := by
  rw [besselKLogDeriv_eq_add_one (1 / 2) hx, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    besselK_three_halves hx, besselK_one_half hx]
  have hne : √(π / (2 * x)) * exp (-x) ≠ 0 :=
    mul_ne_zero (sqrt_pos.mpr (by positivity)).ne' (exp_pos _).ne'
  field_simp [hx.ne', hne]; ring

/-- Equality witness for Baricz's Turán bound at `ν = 1 / 2`: for `0 < x`,
`besselK (1 / 2) x ^ 2 / (besselK (1 / 2 + 1) x * besselK (1 / 2 - 1) x) = x / (1 + x)`. -/
theorem sq_besselK_one_half_div_mul {x : ℝ} (hx : 0 < x) :
    besselK (1 / 2) x ^ 2 / (besselK (1 / 2 + 1) x * besselK (1 / 2 - 1) x) = x / (1 + x) := by
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
    besselK_neg_left, besselK_three_halves hx, besselK_one_half hx]
  have hne : √(π / (2 * x)) * exp (-x) ≠ 0 :=
    mul_ne_zero (sqrt_pos.mpr (by positivity)).ne' (exp_pos _).ne'
  field_simp [hx.ne', hne]; ring

/-- **Baricz's strict logarithmic-derivative upper bound**: for `1 / 2 < |ν|` and `0 < x`,
`besselKLogDeriv ν x < √(x ^ 2 + x + ν ^ 2)`. -/
theorem besselKLogDeriv_lt_sqrt_sq_add_self_add_sq {ν x : ℝ} (hν : 1 / 2 < |ν|) (hx : 0 < x) :
    besselKLogDeriv ν x < √(x ^ 2 + x + ν ^ 2) := by
  have h4ν : 1 < 4 * ν ^ 2 := by rw [← sq_abs]; nlinarith
  refine besselKLogDeriv_lt_of_riccati_supersolution ν
    (b := fun z ↦ √(z ^ 2 + z + ν ^ 2)) (b' := fun z ↦ (2 * z + 1) / (2 * √(z ^ 2 + z + ν ^ 2)))
    (fun z hz ↦ ?_)
    (fun z hz ↦ le_sqrt_of_sq_le (by linarith [sq_nonneg ν, zero_le_one.trans hz]))
    (fun z hz ↦ ?_) hx
  · have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 + w + ν ^ 2) (2 * z + 1) z := by
      simpa using ((hasDerivAt_pow 2 z).add (hasDerivAt_id' z)).add_const (ν ^ 2)
    exact HasDerivAt.sqrt hd (by positivity)
  · rw [sq_sqrt (by positivity), show z ^ 2 + z + ν ^ 2 - (z ^ 2 + ν ^ 2) = z by ring]
    have hs_pos : 0 < 2 * √(z ^ 2 + z + ν ^ 2) := by
      have := sqrt_pos.mpr (by positivity : 0 < z ^ 2 + z + ν ^ 2); positivity
    rw [mul_div_assoc', div_lt_iff₀ hs_pos]
    suffices hlt : 2 * z + 1 < 2 * √(z ^ 2 + z + ν ^ 2) by nlinarith
    rw [← sq_lt_sq₀ (by positivity) hs_pos.le, mul_pow, sq_sqrt (by positivity)]; nlinarith

/-- **Baricz's logarithmic-derivative upper bound**: for `1 / 2 ≤ |ν|` and `0 < x`,
`besselKLogDeriv ν x ≤ √(x ^ 2 + x + ν ^ 2)`. -/
theorem besselKLogDeriv_le_sqrt_sq_add_self_add_sq {ν x : ℝ} (hν : 1 / 2 ≤ |ν|) (hx : 0 < x) :
    besselKLogDeriv ν x ≤ √(x ^ 2 + x + ν ^ 2) := by
  rcases hν.eq_or_lt with heq | hlt
  · rw [← besselKLogDeriv_abs_left ν x, ← sq_abs ν, ← heq, besselKLogDeriv_one_half hx,
      show x ^ 2 + x + (1 / 2 : ℝ) ^ 2 = (x + 1 / 2) ^ 2 by ring, sqrt_sq (by positivity)]
  · exact (besselKLogDeriv_lt_sqrt_sq_add_self_add_sq hlt hx).le

/-- **Baricz's strict Turán lower bound**: for `1 / 2 < |ν|` and `0 < x`,
`x / (1 + x) < besselK ν x ^ 2 / (besselK (ν + 1) x * besselK (ν - 1) x)`. -/
theorem div_one_add_lt_sq_besselK_div_mul {ν x : ℝ} (hν : 1 / 2 < |ν|) (hx : 0 < x) :
    x / (1 + x) < besselK ν x ^ 2 / (besselK (ν + 1) x * besselK (ν - 1) x) := by
  have hub := besselKLogDeriv_lt_sqrt_sq_add_self_add_sq hν hx
  have hsq : besselKLogDeriv ν x ^ 2 < x ^ 2 + x + ν ^ 2 := by
    have := sq_lt_sq₀ (besselKLogDeriv_pos ν hx).le (sqrt_nonneg _) |>.mpr hub
    rwa [sq_sqrt (by positivity)] at this
  have hlt : x ^ 2 * besselK (ν - 1) x * besselK (ν + 1) x / besselK ν x ^ 2 < x ^ 2 + x := by
    linarith [sq_mul_besselK_sub_one_mul_add_one_div_sq ν hx]
  have hk0 : 0 < besselK ν x ^ 2 := sq_pos_of_pos (besselK_pos ν hx)
  rw [div_lt_div_iff₀ (by positivity) (mul_pos (besselK_pos (ν + 1) hx) (besselK_pos (ν - 1) hx))]
  nlinarith [(div_lt_iff₀ hk0).mp hlt]

/-- **Baricz's Turán lower bound**: for `1 / 2 ≤ |ν|` and `0 < x`,
`x / (1 + x) ≤ besselK ν x ^ 2 / (besselK (ν + 1) x * besselK (ν - 1) x)`. -/
theorem div_one_add_le_sq_besselK_div_mul {ν x : ℝ} (hν : 1 / 2 ≤ |ν|) (hx : 0 < x) :
    x / (1 + x) ≤ besselK ν x ^ 2 / (besselK (ν + 1) x * besselK (ν - 1) x) := by
  rcases hν.eq_or_lt with heq | hlt
  · rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
    · exact (sq_besselK_one_half_div_mul hx).symm.le
    · have h1 : besselK (-(1 / 2 : ℝ) + 1) x = besselK (1 / 2 - 1) x := by
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
          show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, besselK_neg_left]
      have h2 : besselK (-(1 / 2 : ℝ) - 1) x = besselK (1 / 2 + 1) x := by
        rw [show -(1 / 2 : ℝ) - 1 = -(1 / 2 + 1) by ring, besselK_neg_left]
      rw [besselK_neg_left, h1, h2, mul_comm]
      exact (sq_besselK_one_half_div_mul hx).symm.le
  · exact (div_one_add_lt_sq_besselK_div_mul hlt hx).le

/-- **Baricz's order-zero logarithmic-derivative lower bound**: for `0 < x`,
`√(x ^ 2 + x) < besselKLogDeriv 0 x`. -/
theorem sqrt_sq_add_self_lt_besselKLogDeriv_zero {x : ℝ} (hx : 0 < x) :
    √(x ^ 2 + x) < besselKLogDeriv 0 x := by
  refine lt_besselKLogDeriv_of_riccati_subsolution 0 (b := fun z ↦ √(z ^ 2 + z))
    (b' := fun z ↦ (2 * z + 1) / (2 * √(z ^ 2 + z))) (C := 2)
    (fun z hz ↦ ?_)
    (fun z hz ↦ le_sqrt_of_sq_le (by linarith [zero_le_one.trans hz]))
    (fun z hz ↦ (sqrt_le_left (by positivity)).mpr (by nlinarith))
    (fun z hz ↦ ?_) hx
  · have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 + w) (2 * z + 1) z := by
      simpa [Pi.add_def] using (hasDerivAt_pow 2 z).add (hasDerivAt_id' z)
    exact HasDerivAt.sqrt hd (by positivity)
  · rw [sq_sqrt (by positivity), zero_pow two_ne_zero, add_zero, add_sub_cancel_left]
    have hs_pos : 0 < 2 * √(z ^ 2 + z) := by
      have := sqrt_pos.mpr (by positivity : 0 < z ^ 2 + z); positivity
    rw [mul_div_assoc', lt_div_iff₀ hs_pos]
    suffices hlt : 2 * √(z ^ 2 + z) < 2 * z + 1 by nlinarith
    rw [← sq_lt_sq₀ hs_pos.le (by positivity), mul_pow, sq_sqrt (by positivity)]; nlinarith

/-- **Baricz's order-zero logarithmic-derivative upper bound**: for `0 < x`,
`besselKLogDeriv 0 x < √(x ^ 2 + x + 1 / (4 * x))`. -/
theorem besselKLogDeriv_zero_lt_sqrt_sq_add_self_add_inv {x : ℝ} (hx : 0 < x) :
    besselKLogDeriv 0 x < √(x ^ 2 + x + 1 / (4 * x)) := by
  let u : ℝ → ℝ := fun z ↦ z ^ 2 + z + 1 / (4 * z)
  let u' : ℝ → ℝ := fun z ↦ 2 * z + 1 - 1 / (4 * z ^ 2)
  refine besselKLogDeriv_lt_of_riccati_supersolution 0
    (b := fun z ↦ √(u z)) (b' := fun z ↦ u' z / (2 * √(u z)))
    (fun z hz ↦ ?_)
    (fun z hz ↦ by
      have hz0 : 0 ≤ z := zero_le_one.trans hz
      exact le_sqrt_of_sq_le (by dsimp [u]; linarith [show 0 ≤ z + 1 / (4 * z) by positivity]))
    (fun z hz ↦ ?_) hx
  · have hd4 : HasDerivAt (fun w : ℝ ↦ 4 * w) 4 z := by
      simpa using (hasDerivAt_id' z).const_mul 4
    have hinv : HasDerivAt (fun w : ℝ ↦ 1 / (4 * w)) (-1 / (4 * z ^ 2)) z := by
      refine ((hasDerivAt_const z 1).div hd4 (by positivity)).congr_deriv ?_
      field_simp [hz.ne']; ring
    have hdu : HasDerivAt u (u' z) z :=
      (((hasDerivAt_pow 2 z).add (hasDerivAt_id' z)).add hinv).congr_deriv (by dsimp [u']; ring)
    exact HasDerivAt.sqrt hdu (by dsimp [u]; positivity)
  · have hu_pos : 0 < u z := by dsimp [u]; positivity
    have hs_pos : 0 < 2 * √(u z) := by have := sqrt_pos.mpr hu_pos; positivity
    rw [sq_sqrt hu_pos.le, zero_pow two_ne_zero, add_zero,
      show u z - z ^ 2 = z + 1 / (4 * z) by dsimp [u]; ring, mul_div_assoc', div_lt_iff₀ hs_pos]
    rcases le_or_gt (u' z) 0 with hle | hgt
    · exact (mul_nonpos_of_nonneg_of_nonpos hz.le hle).trans_lt (by positivity)
    · rw [← sq_lt_sq₀ (by positivity) (by positivity)]
      have hrhs_sq : ((z + 1 / (4 * z)) * (2 * √(u z))) ^ 2 =
          4 * u z * (z + 1 / (4 * z)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt hu_pos.le]; ring
      rw [hrhs_sq]
      suffices hpos : 0 < 4 * u z * (z + 1 / (4 * z)) ^ 2 - (z * u' z) ^ 2 by linarith
      have hident : 4 * u z * (z + 1 / (4 * z)) ^ 2 - (z * u' z) ^ 2 =
          (16 * z ^ 5 + 64 * z ^ 4 + 12 * z ^ 3 + 11 * z ^ 2 + (z - 1 / 2) ^ 2 + 3 / 4) /
            (16 * z ^ 3) := by
        dsimp [u, u']; field_simp [hz.ne']; ring
      rw [hident]; positivity

/-- **Baricz's order-zero Turán lower bound**: for `0 < x`,
`1 / (1 + 1 / x + 1 / (4 * x ^ 3)) < besselK 0 x ^ 2 / (besselK (-1) x * besselK 1 x)`. -/
theorem one_div_lt_sq_besselK_zero_div_mul {x : ℝ} (hx : 0 < x) :
    1 / (1 + 1 / x + 1 / (4 * x ^ 3)) < besselK 0 x ^ 2 / (besselK (-1) x * besselK 1 x) := by
  have hub := besselKLogDeriv_zero_lt_sqrt_sq_add_self_add_inv hx
  have hsq : besselKLogDeriv 0 x ^ 2 < x ^ 2 + x + 1 / (4 * x) := by
    have := sq_lt_sq₀ (besselKLogDeriv_pos 0 hx).le (sqrt_nonneg _) |>.mpr hub
    rwa [sq_sqrt (by positivity)] at this
  have hprod := sq_mul_besselK_sub_one_mul_add_one_div_sq 0 hx
  rw [zero_sub, zero_add, zero_pow two_ne_zero, sub_zero] at hprod
  have hlt : x ^ 2 * besselK (-1) x * besselK 1 x / besselK 0 x ^ 2 <
      x ^ 2 * (1 + 1 / x + 1 / (4 * x ^ 3)) := by
    linarith [show x ^ 2 + x + 1 / (4 * x) = x ^ 2 * (1 + 1 / x + 1 / (4 * x ^ 3)) by
      field_simp [hx.ne']]
  have hk0 : 0 < besselK 0 x ^ 2 := sq_pos_of_pos (besselK_pos 0 hx)
  rw [div_lt_div_iff₀ (by positivity) (mul_pos (besselK_pos (-1) hx) (besselK_pos 1 hx)), one_mul]
  nlinarith [(div_lt_iff₀ hk0).mp hlt, sq_pos_of_pos hx]

/-- **Baricz's order-zero Turán upper bound**: for `0 < x`,
`besselK 0 x ^ 2 / (besselK (-1) x * besselK 1 x) < x / (x + 1)`. -/
theorem sq_besselK_zero_div_mul_lt_div_add_one {x : ℝ} (hx : 0 < x) :
    besselK 0 x ^ 2 / (besselK (-1) x * besselK 1 x) < x / (x + 1) := by
  have hlb := sqrt_sq_add_self_lt_besselKLogDeriv_zero hx
  have hsq : x ^ 2 + x < besselKLogDeriv 0 x ^ 2 := by
    have := sq_lt_sq₀ (sqrt_nonneg _) (besselKLogDeriv_pos 0 hx).le |>.mpr hlb
    rwa [sq_sqrt (by positivity)] at this
  have hprod := sq_mul_besselK_sub_one_mul_add_one_div_sq 0 hx
  rw [zero_sub, zero_add, zero_pow two_ne_zero, sub_zero] at hprod
  have hk0 : 0 < besselK 0 x ^ 2 := sq_pos_of_pos (besselK_pos 0 hx)
  rw [div_lt_div_iff₀ (mul_pos (besselK_pos (-1) hx) (besselK_pos 1 hx)) (by positivity)]
  nlinarith [(lt_div_iff₀ hk0).mp (by linarith : x ^ 2 + x <
    x ^ 2 * besselK (-1) x * besselK 1 x / besselK 0 x ^ 2)]

/-- Uniform strict Turán lower bound across all integer orders `m : ℤ`: for `0 < x`,
`1 / (1 + 1 / x + 1 / (4 * x ^ 3)) < besselK m x ^ 2 / (besselK (m - 1) x * besselK (m + 1) x)`. -/
theorem one_div_lt_sq_besselK_intCast_div_mul (m : ℤ) {x : ℝ} (hx : 0 < x) :
    1 / (1 + 1 / x + 1 / (4 * x ^ 3)) <
      besselK m x ^ 2 / (besselK ((m : ℝ) - 1) x * besselK ((m : ℝ) + 1) x) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using one_div_lt_sq_besselK_zero_div_mul hx
  · have hm_abs : (1 / 2 : ℝ) < |(m : ℝ)| := by
      have hcast : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      linarith
    have h := div_one_add_lt_sq_besselK_div_mul hm_abs hx
    have hlt1 : 1 / (1 + 1 / x + 1 / (4 * x ^ 3)) < x / (1 + x) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have heq : x * (1 + 1 / x + 1 / (4 * x ^ 3)) = (1 + x) + 1 / (4 * x ^ 2) := by
        field_simp [hx.ne']; ring
      linarith [show 0 < 1 / (4 * x ^ 2) by positivity]
    rw [mul_comm (besselK ((m : ℝ) - 1) x)]
    exact hlt1.trans h

/-! ### Segura's `besselI` ratio bound and order monotonicity of `I_ν(a) K_ν(b)` -/

/-- **Segura's `besselI` ratio bound**: for `0 ≤ ν` and `0 < x`,
`besselI (ν + 1 / 2) x / besselI (ν - 1 / 2) x < x / (ν + √(ν ^ 2 + x ^ 2))`. -/
theorem besselI_div_besselI_lt_div_add_sqrt {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    besselI (ν + 1 / 2) x / besselI (ν - 1 / 2) x < x / (ν + √(ν ^ 2 + x ^ 2)) := by
  rw [show besselI (ν + 1 / 2) x / besselI (ν - 1 / 2) x = besselIRatio (ν - 1 / 2) x by
    rw [besselIRatio_eq_div (ν - 1 / 2) hx, show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]]
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring, zero_pow two_ne_zero, zero_add, zero_add,
      sqrt_sq hx.le, div_self hx.ne']
    exact besselIRatio_lt_one le_rfl x
  · set μ : ℝ := ν - 1 / 2
    have hμ : -1 < μ := by dsimp [μ]; linarith
    let w : ℝ → ℝ := fun z ↦ μ + z * besselIRatio μ z
    let B : ℝ → ℝ := fun z ↦ √(z ^ 2 + ν ^ 2) - 1 / 2
    let q : ℝ → ℝ := fun z ↦ besselIRatioDiv μ z - 1 / (√(z ^ 2 + ν ^ 2) + ν)
    have hdiff_eq (z : ℝ) : w z - B z = z ^ 2 * q z := by
      dsimp [w, B, q, μ]; rw [besselIRatio_def]
      have hrat : √(z ^ 2 + ν ^ 2) - ν = z ^ 2 / (√(z ^ 2 + ν ^ 2) + ν) := by
        rw [eq_div_iff (by positivity)]
        linear_combination sq_sqrt (by positivity : 0 ≤ z ^ 2 + ν ^ 2)
      linear_combination -hrat
    have hq_cont : Continuous q :=
      (continuous_besselIRatioDiv hμ).sub (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
    have hq0 : q 0 < 0 := by
      dsimp [q]
      rw [besselIRatioDiv_zero hμ, zero_pow two_ne_zero, zero_add, sqrt_sq hν_pos.le,
        show 2 * (μ + 1) = 2 * ν + 1 by dsimp [μ]; ring, show ν + ν = 2 * ν by ring, one_div]
      exact sub_neg.mpr (inv_strictAnti₀ (by positivity) (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (hq_cont.continuousAt.eventually (Iio_mem_nhds hq0))
    let z₁ : ℝ := min (x / 2) (δ / 2)
    have hz₁_pos : 0 < z₁ := lt_min (half_pos hx) (half_pos hδ_pos)
    have hz₁_lt_x : z₁ < x := (min_le_left _ _).trans_lt (half_lt_self hx)
    have hw_lt_z₁ : w z₁ - B z₁ < 0 := by
      rw [hdiff_eq z₁]
      refine mul_neg_of_pos_of_neg (sq_pos_of_pos hz₁_pos) (hδ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos hz₁_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hw_lt_x : w x < B x := by
      by_contra! hge
      let g : ℝ → ℝ := fun z ↦ w z - B z
      let g' : ℝ → ℝ := fun z ↦ (z ^ 2 + μ ^ 2 - w z ^ 2) / z - z / √(z ^ 2 + ν ^ 2)
      have hgd : ∀ z > 0, HasDerivAt g (g' z) z := fun z hz ↦ by
        have hdw : HasDerivAt w ((z ^ 2 + μ ^ 2 - w z ^ 2) / z) z := by
          refine (((hasDerivAt_id' z).mul (hasDerivAt_besselIRatio hμ hz.ne')).const_add μ)
            |>.congr_deriv ?_
          dsimp [w]; field_simp [hz.ne']; ring
        exact hdw.sub ((hasDerivAt_sqrt_sq_add_const (ν ^ 2) z (by positivity)).sub_const (1 / 2))
      obtain ⟨c, hc_ioc, hgc, hgc'⟩ :=
        exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg hz₁_lt_x.le
          (fun z hz ↦ (hgd z (hz₁_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
          hw_lt_z₁ (sub_nonneg.mpr hge) (fun z hz ↦ hgd z (hz₁_pos.trans hz.1))
      have hc_pos : 0 < c := hz₁_pos.trans hc_ioc.1
      have hwc : w c = B c := sub_eq_zero.mp hgc
      have hcg' : c * g' c = (c ^ 2 + μ ^ 2 - B c ^ 2) - c ^ 2 / √(c ^ 2 + ν ^ 2) := by
        dsimp [g']; rw [hwc]; field_simp [hc_pos.ne']
      have hBsq : c ^ 2 + μ ^ 2 - B c ^ 2 = √(c ^ 2 + ν ^ 2) - ν := by
        dsimp [B, μ]; linear_combination -sq_sqrt (by positivity : 0 ≤ c ^ 2 + ν ^ 2)
      have hs_pos : 0 < √(c ^ 2 + ν ^ 2) := sqrt_pos.mpr (by positivity)
      have hs_gt : ν < √(c ^ 2 + ν ^ 2) :=
        (sqrt_sq hν_pos.le).symm.trans_lt
          (sqrt_lt_sqrt (sq_nonneg ν) (by linarith [sq_pos_of_pos hc_pos]))
      have heq : (√(c ^ 2 + ν ^ 2) - ν) - c ^ 2 / √(c ^ 2 + ν ^ 2) =
          -ν * (√(c ^ 2 + ν ^ 2) - ν) / √(c ^ 2 + ν ^ 2) := by
        field_simp [hs_pos.ne']; linear_combination sq_sqrt (by positivity : 0 ≤ c ^ 2 + ν ^ 2)
      have hneg_rhs : (√(c ^ 2 + ν ^ 2) - ν) - c ^ 2 / √(c ^ 2 + ν ^ 2) < 0 := by
        rw [heq]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (neg_neg_of_pos hν_pos) (sub_pos.mpr hs_gt)) hs_pos
      linarith [mul_nonneg hc_pos.le hgc']
    have hrat_x : (√(x ^ 2 + ν ^ 2) - ν) / x = x / (ν + √(ν ^ 2 + x ^ 2)) := by
      rw [div_eq_div_iff hx.ne' (by positivity), show ν ^ 2 + x ^ 2 = x ^ 2 + ν ^ 2 by ring]
      linear_combination sq_sqrt (by positivity : 0 ≤ x ^ 2 + ν ^ 2)
    rw [← hrat_x, lt_div_iff₀ hx]; dsimp [w, B, μ] at hw_lt_x; linarith

/-- **Segura's two-sided modified Bessel ratio inequality** for `0 ≤ ν` and `0 < x`. -/
theorem besselI_div_lt_and_le_besselK_div {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    besselI (ν + 1 / 2) x / besselI (ν - 1 / 2) x < x / (ν + √(ν ^ 2 + x ^ 2)) ∧
      x / (ν + √(ν ^ 2 + x ^ 2)) ≤ besselK (ν - 1 / 2) x / besselK (ν + 1 / 2) x :=
  ⟨besselI_div_besselI_lt_div_add_sqrt hν hx, div_add_sqrt_le_besselK_div_besselK hν hx⟩

/-- **Strict order decrease of `I_ν(a) K_ν(b)`**: for `0 ≤ ν` and `0 < a ≤ b`,
`besselI (ν + 1) a * besselK (ν + 1) b < besselI ν a * besselK ν b`. -/
theorem besselI_add_one_mul_besselK_add_one_lt {ν a b : ℝ}
    (hν : 0 ≤ ν) (ha : 0 < a) (hab : a ≤ b) :
    besselI (ν + 1) a * besselK (ν + 1) b < besselI ν a * besselK ν b := by
  have hb : 0 < b := ha.trans_le hab
  set σ : ℝ := ν + 1 / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hI := besselI_div_besselI_lt_div_add_sqrt hσ.le ha
  rw [show σ + 1 / 2 = ν + 1 by dsimp [σ]; ring, show σ - 1 / 2 = ν by dsimp [σ]; ring] at hI
  have hK := div_add_sqrt_lt_besselK_div_besselK hσ hb
  rw [show σ - 1 / 2 = ν by dsimp [σ]; ring, show σ + 1 / 2 = ν + 1 by dsimp [σ]; ring] at hK
  have hmid : a / (σ + √(σ ^ 2 + a ^ 2)) ≤ b / (σ + √(σ ^ 2 + b ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : a * √(σ ^ 2 + b ^ 2) ≤ b * √(σ ^ 2 + a ^ 2) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        sq_sqrt (by positivity), sq_sqrt (by positivity)]
      nlinarith [sq_le_sq' (by linarith) hab, sq_nonneg σ]
    nlinarith
  have hlt := (hI.trans_le hmid).trans hK
  linarith [(div_lt_div_iff₀ (besselI_pos (by linarith) ha) (besselK_pos (ν + 1) hb)).mp hlt]

/-- Strict natural-order decrease of `I_n(a) K_n(b)` for `m < n` and `0 < a ≤ b`. -/
theorem besselI_natCast_mul_besselK_natCast_lt {m n : ℕ} {a b : ℝ}
    (hmn : m < n) (ha : 0 < a) (hab : a ≤ b) :
    besselI n a * besselK n b < besselI m a * besselK m b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction k with
  | zero =>
    simpa [Nat.cast_add] using besselI_add_one_mul_besselK_add_one_lt (Nat.cast_nonneg m) ha hab
  | succ k ih =>
    have hstep := besselI_add_one_mul_besselK_add_one_lt (Nat.cast_nonneg (m + k + 1)) ha hab
    rw [show ((m + (k + 1) + 1 : ℕ) : ℝ) = ((m + k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact hstep.trans ih

/-- Natural-order antitonicity of `I_n(a) K_n(b)` for `m ≤ n` and `0 < a ≤ b`. -/
theorem besselI_natCast_mul_besselK_natCast_le {m n : ℕ} {a b : ℝ}
    (hmn : m ≤ n) (ha : 0 < a) (hab : a ≤ b) :
    besselI n a * besselK n b ≤ besselI m a * besselK m b := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (besselI_natCast_mul_besselK_natCast_lt hlt ha hab).le

/-! ### Discrete fourth-order Turán combination `Real.besselKTuranFourth` -/

/-- Discrete fourth-order Turán combination `Λ_δ(j, x)` governing discrete Carleman commutator
positivity for modified Bessel weights on `ℤ`. -/
@[pp_nodot]
def besselKTuranFourth (δ : ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  (besselK (j + 1) x / besselK j x) ^ (2 * δ) +
    (besselK (j - 1) x / besselK j x) ^ (2 * δ) -
    (besselK j x / besselK (j - 1) x) ^ (2 * δ) -
    (besselK j x / besselK (j + 1) x) ^ (2 * δ) +
    (besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x)) ^ δ -
    (besselK j x * besselK (j + 2) x / besselK (j + 1) x ^ 2) ^ δ +
    (besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x)) ^ δ -
    (besselK j x * besselK (j - 2) x / besselK (j - 1) x ^ 2) ^ δ

/-- Unfolds `Real.besselKTuranFourth`. -/
theorem besselKTuranFourth_def (δ : ℝ) (j : ℤ) (x : ℝ) :
    besselKTuranFourth δ j x =
      (besselK (j + 1) x / besselK j x) ^ (2 * δ) +
        (besselK (j - 1) x / besselK j x) ^ (2 * δ) -
        (besselK j x / besselK (j - 1) x) ^ (2 * δ) -
        (besselK j x / besselK (j + 1) x) ^ (2 * δ) +
        (besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x)) ^ δ -
        (besselK j x * besselK (j + 2) x / besselK (j + 1) x ^ 2) ^ δ +
        (besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x)) ^ δ -
        (besselK j x * besselK (j - 2) x / besselK (j - 1) x ^ 2) ^ δ := by rfl

/-- Representation of `besselKTuranFourth` via individual `rpow` powers `K_n(x) ^ δ` for `0 < x`. -/
theorem besselKTuranFourth_eq_rpow_div (δ : ℝ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    besselKTuranFourth δ j x =
      besselK (j + 1) x ^ (2 * δ) / besselK j x ^ (2 * δ) +
        besselK (j - 1) x ^ (2 * δ) / besselK j x ^ (2 * δ) -
        besselK j x ^ (2 * δ) / besselK (j - 1) x ^ (2 * δ) -
        besselK j x ^ (2 * δ) / besselK (j + 1) x ^ (2 * δ) +
        besselK (j + 1) x ^ (2 * δ) / (besselK j x ^ δ * besselK (j + 2) x ^ δ) -
        (besselK j x ^ δ * besselK (j + 2) x ^ δ) / besselK (j + 1) x ^ (2 * δ) +
        besselK (j - 1) x ^ (2 * δ) / (besselK j x ^ δ * besselK (j - 2) x ^ δ) -
        (besselK j x ^ δ * besselK (j - 2) x ^ δ) / besselK (j - 1) x ^ (2 * δ) := by
  rw [besselKTuranFourth_def]
  have h0 := (besselK_pos j hx).le
  have hp1 := (besselK_pos (j + 1) hx).le
  have hm1 := (besselK_pos (j - 1) hx).le
  have hp2 := (besselK_pos (j + 2) hx).le
  have hm2 := (besselK_pos (j - 2) hx).le
  have hsq (a : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ δ = a ^ (2 * δ) := by
    rw [← rpow_natCast a 2, ← rpow_mul ha]; norm_num
  rw [div_rpow hp1 h0, div_rpow hm1 h0, div_rpow h0 hm1, div_rpow h0 hp1,
    div_rpow (sq_nonneg _) (mul_nonneg h0 hp2), div_rpow (mul_nonneg h0 hp2) (sq_nonneg _),
    div_rpow (sq_nonneg _) (mul_nonneg h0 hm2), div_rpow (mul_nonneg h0 hm2) (sq_nonneg _),
    mul_rpow h0 hp2, mul_rpow h0 hm2, hsq _ hp1, hsq _ hm1]

/-- Lattice reflection symmetry `besselKTuranFourth δ (-j) x = besselKTuranFourth δ j x`. -/
@[simp, grind =]
theorem besselKTuranFourth_neg (δ : ℝ) (j : ℤ) (x : ℝ) :
    besselKTuranFourth δ (-j) x = besselKTuranFourth δ j x := by
  rw [besselKTuranFourth_def, besselKTuranFourth_def, Int.cast_neg]
  have h0 : besselK (-(j : ℝ)) x = besselK j x := besselK_neg_left _ _
  have hp1 : besselK (-(j : ℝ) + 1) x = besselK ((j : ℝ) - 1) x := by
    rw [show -(j : ℝ) + 1 = -((j : ℝ) - 1) by ring, besselK_neg_left]
  have hm1 : besselK (-(j : ℝ) - 1) x = besselK ((j : ℝ) + 1) x := by
    rw [show -(j : ℝ) - 1 = -((j : ℝ) + 1) by ring, besselK_neg_left]
  have hp2 : besselK (-(j : ℝ) + 2) x = besselK ((j : ℝ) - 2) x := by
    rw [show -(j : ℝ) + 2 = -((j : ℝ) - 2) by ring, besselK_neg_left]
  have hm2 : besselK (-(j : ℝ) - 2) x = besselK ((j : ℝ) + 2) x := by
    rw [show -(j : ℝ) - 2 = -((j : ℝ) + 2) by ring, besselK_neg_left]
  rw [h0, hp1, hm1, hp2, hm2]; ring

/-- Evaluation at `δ = 0`: `besselKTuranFourth 0 j x = 0` for all `j : ℤ` and `x : ℝ`. -/
@[simp, grind =]
theorem besselKTuranFourth_zero (j : ℤ) (x : ℝ) : besselKTuranFourth 0 j x = 0 := by
  simp [besselKTuranFourth_def]

private lemma mul_besselK_div_sq_lt_int (m : ℤ) {x : ℝ} (hx : 0 < x) :
    besselK ((m : ℝ) - 1) x * besselK ((m : ℝ) + 1) x / besselK m x ^ 2 <
      1 + 1 / x + 1 / (4 * x ^ 3) := by
  have h := one_div_lt_sq_besselK_intCast_div_mul m hx
  have hpos : 0 < besselK ((m : ℝ) - 1) x * besselK ((m : ℝ) + 1) x / besselK m x ^ 2 := by
    have := besselK_pos ((m : ℝ) - 1) hx; have := besselK_pos ((m : ℝ) + 1) hx
    have := besselK_pos m hx; positivity
  rw [← one_div_div (besselK ((m : ℝ) - 1) x * besselK ((m : ℝ) + 1) x) (besselK m x ^ 2)] at h
  exact (one_div_lt_one_div (by positivity) hpos).mp h

/-- **Uniform rational lower bound on `besselKTuranFourth`**: for `δ ∈ [0, 1]`, `j : ℤ`, and
`0 < x`, `-2 * (1 + 1 / x + 1 / (4 * x ^ 3)) ≤ besselKTuranFourth δ j x`. -/
theorem neg_two_mul_le_besselKTuranFourth {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (j : ℤ)
    {x : ℝ} (hx : 0 < x) :
    -2 * (1 + 1 / x + 1 / (4 * x ^ 3)) ≤ besselKTuranFourth δ j x := by
  rcases hδ with ⟨hδ0, hδ1⟩
  rw [besselKTuranFourth_def]
  have hkj := besselK_pos j hx; have hkp1 := besselK_pos (j + 1) hx
  have hkm1 := besselK_pos (j - 1) hx; have hkp2 := besselK_pos (j + 2) hx
  have hkm2 := besselK_pos (j - 2) hx
  set up : ℝ := (besselK (j + 1) x / besselK j x) ^ (2 * δ)
  set um : ℝ := (besselK (j - 1) x / besselK j x) ^ (2 * δ)
  have hup_pos : 0 < up := rpow_pos_of_pos (div_pos hkp1 hkj) _
  have hum_pos : 0 < um := rpow_pos_of_pos (div_pos hkm1 hkj) _
  have hup_inv : (besselK j x / besselK (j + 1) x) ^ (2 * δ) = up⁻¹ := by
    dsimp [up]; rw [← inv_div, inv_rpow (div_nonneg hkp1.le hkj.le)]
  have hum_inv : (besselK j x / besselK (j - 1) x) ^ (2 * δ) = um⁻¹ := by
    dsimp [um]; rw [← inv_div, inv_rpow (div_nonneg hkm1.le hkj.le)]
  have hupm_ge : 1 ≤ up * um := by
    dsimp [up, um]
    rw [← mul_rpow (div_nonneg hkp1.le hkj.le) (div_nonneg hkm1.le hkj.le),
      show (besselK (j + 1) x / besselK j x) * (besselK (j - 1) x / besselK j x) =
        (besselK ((j : ℝ) - 1) x * besselK ((j : ℝ) + 1) x) / besselK j x ^ 2 by ring]
    exact one_le_rpow
      ((one_le_div (sq_pos_of_pos hkj)).mpr (sq_besselK_le_mul j hx)) (by positivity)
  have hfirst4 : 0 ≤ up + um - um⁻¹ - up⁻¹ := by
    rw [show up + um - um⁻¹ - up⁻¹ = (up * um - 1) * (up⁻¹ + um⁻¹) by
      field_simp [hup_pos.ne', hum_pos.ne']; ring]
    exact mul_nonneg (sub_nonneg.mpr hupm_ge) (by positivity)
  have ht5 : 0 ≤ (besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x)) ^ δ :=
    rpow_nonneg (by positivity) _
  have ht7 : 0 ≤ (besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x)) ^ δ :=
    rpow_nonneg (by positivity) _
  let M : ℝ := 1 + 1 / x + 1 / (4 * x ^ 3)
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [show 0 < 1 / x + 1 / (4 * x ^ 3) by positivity]
  have ht6 : (besselK j x * besselK (j + 2) x / besselK (j + 1) x ^ 2) ^ δ ≤ M := by
    have hb := mul_besselK_div_sq_lt_int (j + 1) hx
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_right,
      show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring] at hb
    exact (rpow_le_rpow (by positivity) hb.le hδ0).trans (rpow_le_self_of_one_le hM1 hδ1)
  have ht8 : (besselK j x * besselK (j - 2) x / besselK (j - 1) x ^ 2) ^ δ ≤ M := by
    have hb := mul_besselK_div_sq_lt_int (j - 1) hx
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel, show (j : ℝ) - 1 - 1 = (j : ℝ) - 2 by ring,
      mul_comm (besselK ((j : ℝ) - 2) x) (besselK j x)] at hb
    exact (rpow_le_rpow (by positivity) hb.le hδ0).trans (rpow_le_self_of_one_le hM1 hδ1)
  rw [hup_inv, hum_inv]; linarith

private lemma sub_inv_lt_sub_inv {u v : ℝ} (hu : 0 < u) (huv : u < v) : u - u⁻¹ < v - v⁻¹ := by
  linarith [inv_strictAnti₀ hu huv]

private lemma sq_sub_inv_sq_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u ^ 2 - (u ^ 2)⁻¹ < v ^ 2 - (v ^ 2)⁻¹ :=
  sub_inv_lt_sub_inv (sq_pos_of_pos hu) (sq_lt_sq₀ hu.le (hu.trans huv).le |>.mpr huv)

private lemma besselKTuranFourth_one_eq_sum (j : ℤ) {x : ℝ} (hx : 0 < x) :
    besselKTuranFourth 1 j x =
      ((besselK (j + 1) x / besselK j x) ^ 2 - ((besselK (j + 1) x / besselK j x) ^ 2)⁻¹) +
      ((besselK (j - 1) x / besselK j x) ^ 2 - ((besselK (j - 1) x / besselK j x) ^ 2)⁻¹) +
      ((besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x)) -
        (besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x))⁻¹) +
      ((besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x)) -
        (besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x))⁻¹) := by
  rw [besselKTuranFourth_def, mul_one]; simp only [rpow_two, rpow_one]
  field_simp [(besselK_pos j hx).ne', (besselK_pos (j + 1) hx).ne', (besselK_pos (j - 1) hx).ne',
    (besselK_pos (j + 2) hx).ne', (besselK_pos (j - 2) hx).ne']; ring

private lemma besselKTuranFourth_one_zero_pos {x : ℝ} (hx : 0 < x) :
    0 < besselKTuranFourth 1 0 x := by
  rw [besselKTuranFourth_one_eq_sum 0 hx]
  simp only [Int.cast_zero, zero_add, zero_sub, besselK_neg_left]
  set A : ℝ := (besselK 1 x / besselK 0 x) ^ 2
  set B : ℝ := besselK 1 x ^ 2 / (besselK 0 x * besselK 2 x)
  have hA : 0 < A := by have := besselK_pos 1 hx; have := besselK_pos 0 hx; dsimp [A]; positivity
  have hB : 0 < B := by
    have := besselK_pos 1 hx; have := besselK_pos 0 hx; have := besselK_pos 2 hx
    dsimp [B]; positivity
  rw [show (A - A⁻¹) + (A - A⁻¹) + (B - B⁻¹) + (B - B⁻¹) = 2 * (A * B - 1) * (A⁻¹ + B⁻¹) by
    field_simp [hA.ne', hB.ne']; ring]
  refine mul_pos (mul_pos zero_lt_two (sub_pos.mpr ?_)) (by positivity)
  set y : ℝ := besselKLogDeriv 0 x
  have hy_gt : √(x ^ 2 + x) < y := sqrt_sq_add_self_lt_besselKLogDeriv_zero hx
  have hk0 : 0 < besselK 0 x := besselK_pos 0 hx
  have hk1_eq : besselK 1 x = y / x * besselK 0 x := by
    have h := besselKLogDeriv_eq_add_one 0 hx; rw [zero_add, sub_zero] at h; dsimp [y]
    field_simp [hx.ne', hk0.ne'] at h ⊢; linarith
  have hk2_eq : besselK 2 x = (x ^ 2 + 2 * y) / x ^ 2 * besselK 0 x := by
    have hrec := besselK_add_one_sub_besselK_sub_one 1 hx
    rw [show (1 : ℝ) + 1 = 2 by ring, sub_self, hk1_eq] at hrec
    field_simp [hx.ne'] at hrec ⊢; linarith
  have hAB : A * B = y ^ 4 / (x ^ 2 * (x ^ 2 + 2 * y)) := by
    dsimp [A, B]; rw [hk1_eq, hk2_eq]; field_simp [hx.ne', hk0.ne']
  rw [hAB, one_lt_div (by have := besselKLogDeriv_pos 0 hx; positivity)]
  set y0 : ℝ := √(x ^ 2 + x)
  have hy0_pos : 0 < y0 := sqrt_pos.mpr (by positivity)
  have hy0_sq : y0 ^ 2 = x ^ 2 + x := sq_sqrt (by positivity)
  have hbase : x ^ 2 * (x ^ 2 + 2 * y0) < y0 ^ 4 := by
    have hy0_4 : y0 ^ 4 - x ^ 4 = 2 * x ^ 3 + x ^ 2 := by
      calc y0 ^ 4 - x ^ 4 = (y0 ^ 2) ^ 2 - x ^ 4 := by ring
        _ = 2 * x ^ 3 + x ^ 2 := by rw [hy0_sq]; ring
    suffices hlt : 2 * x ^ 2 * y0 < 2 * x ^ 3 + x ^ 2 by linarith
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, hy0_sq]; nlinarith [pow_pos hx 4]
  have hmono : 2 * x ^ 2 * (y - y0) < y ^ 4 - y0 ^ 4 := by
    rw [show y ^ 4 - y0 ^ 4 = ((y + y0) * (y ^ 2 + y0 ^ 2)) * (y - y0) by ring]
    refine mul_lt_mul_of_pos_right ?_ (sub_pos.mpr hy_gt)
    have h1 : 2 * y0 ^ 3 < (y + y0) * (y ^ 2 + y0 ^ 2) := by nlinarith [sq_nonneg y]
    suffices h2 : x ^ 2 < y0 ^ 3 by linarith
    rw [← sq_lt_sq₀ (by positivity) (by positivity), show (y0 ^ 3) ^ 2 = (y0 ^ 2) ^ 3 by ring,
      hy0_sq]
    nlinarith [pow_pos hx 3,
      show 4 * (x ^ 2 + x) ^ 3 - 4 * (x ^ 2) ^ 2 = x ^ 3 * (4 * x ^ 3 + 12 * x ^ 2 + 8 * x + 4) by
        ring]
  linarith

private lemma besselKTuranFourth_one_ge_two_pos {j : ℤ} (hj : 2 ≤ j) {x : ℝ} (hx : 0 < x) :
    0 < besselKTuranFourth 1 j x := by
  rw [besselKTuranFourth_one_eq_sum j hx]
  set c : ℝ := (j : ℝ) ^ 2
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hc4 : 4 ≤ c := by dsimp [c]; nlinarith
  set m : ℝ := c - 4
  have hm0 : 0 ≤ m := sub_nonneg.mpr hc4
  have hBp_gt : x / (1 + x) < besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x) := by
    have h := div_one_add_lt_sq_besselK_div_mul (ν := (j : ℝ) + 1)
      (by rw [abs_of_pos (by linarith)]; linarith) hx
    rwa [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring, add_sub_cancel_right,
      mul_comm (besselK ((j : ℝ) + 2) x)] at h
  have hBm_gt : x / (1 + x) < besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x) := by
    have h := div_one_add_lt_sq_besselK_div_mul (ν := (j : ℝ) - 1)
      (by rw [abs_of_pos (by linarith)]; linarith) hx
    rwa [sub_add_cancel, show (j : ℝ) - 1 - 1 = (j : ℝ) - 2 by ring] at h
  have hsimp_x : x / (1 + x) - (x / (1 + x))⁻¹ = -(2 * x + 1) / (x * (x + 1)) := by
    field_simp [hx.ne', (by positivity : (1 + x) ≠ 0), (by positivity : (x + 1) ≠ 0)]; ring
  have hB_lb : -2 * ((2 * x + 1) / (x * (x + 1))) <
      ((besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x)) -
        (besselK (j + 1) x ^ 2 / (besselK j x * besselK (j + 2) x))⁻¹) +
      ((besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x)) -
        (besselK (j - 1) x ^ 2 / (besselK j x * besselK (j - 2) x))⁻¹) := by
    have h1 := sub_inv_lt_sub_inv (by positivity) hBp_gt
    have h2 := sub_inv_lt_sub_inv (by positivity) hBm_gt
    rw [hsimp_x, neg_div] at h1 h2; linarith
  set y : ℝ := besselKLogDeriv j x
  have hk0 : besselK j x ≠ 0 := (besselK_pos j hx).ne'
  have hrp : besselK (j + 1) x / besselK j x = (y + j) / x := by
    have h := besselKLogDeriv_eq_add_one j hx; dsimp [y]; field_simp [hx.ne', hk0] at h ⊢; linarith
  have hrm : besselK (j - 1) x / besselK j x = (y - j) / x := by
    have h := besselKLogDeriv_eq_sub_one j hx; dsimp [y]; field_simp [hx.ne', hk0] at h ⊢; linarith
  have hy_gt_j : (j : ℝ) < y := (le_abs_self _).trans_lt (abs_lt_besselKLogDeriv j hx)
  have hA_eq : (((y + j) / x) ^ 2 - (((y + j) / x) ^ 2)⁻¹) +
      (((y - j) / x) ^ 2 - (((y - j) / x) ^ 2)⁻¹) =
      2 * (y ^ 2 + c) * (1 / x ^ 2 - x ^ 2 / (y ^ 2 - c) ^ 2) := by
    have hp_ne : y + (j : ℝ) ≠ 0 := by linarith
    have hm_ne : y - (j : ℝ) ≠ 0 := by linarith
    have hdiff_ne : y ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by nlinarith
    dsimp [c]; field_simp [hx.ne', hp_ne, hm_ne, hdiff_ne]; ring
  let Q : ℝ := x ^ 2 + c / 2
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hy_sub := sqrt_sq_add_sq_add_div_lt_besselKLogDeriv (ν := (j : ℝ))
    (by rw [abs_of_pos (by linarith)]; linarith) hx
  have hy_sq_gt : x ^ 2 + c + x ^ 3 / Q < y ^ 2 := by
    have h := sq_lt_sq₀ (sqrt_nonneg _) (besselKLogDeriv_pos j hx).le |>.mpr hy_sub
    have hnn : 0 ≤ x ^ 2 + (j : ℝ) ^ 2 + x ^ 3 / (x ^ 2 + (j : ℝ) ^ 2 / 2) := by positivity
    rwa [sq_sqrt hnn] at h
  set z : ℝ := y ^ 2 - c
  set z0 : ℝ := x ^ 2 + x ^ 3 / Q
  have hz0_pos : 0 < z0 := by dsimp [z0]; positivity
  have hz_gt : z0 < z := by dsimp [z, z0]; linarith
  have h1_pos : 0 < 1 / x ^ 2 - x ^ 2 / z0 ^ 2 := by
    have hx2_lt : x ^ 2 < z0 := by dsimp [z0]; linarith [show 0 < x ^ 3 / Q by positivity]
    have hsq_lt : x ^ 4 < z0 ^ 2 := by
      linarith [sq_lt_sq₀ (by positivity) hz0_pos.le |>.mpr hx2_lt]
    rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hz0_pos) (sq_pos_of_pos hx)]; linarith
  have hmono_A : 2 * (z0 + 2 * c) * (1 / x ^ 2 - x ^ 2 / z0 ^ 2) <
      2 * (y ^ 2 + c) * (1 / x ^ 2 - x ^ 2 / z ^ 2) := by
    have hz_sq : z0 ^ 2 < z ^ 2 := sq_lt_sq₀ hz0_pos.le (hz0_pos.trans hz_gt).le |>.mpr hz_gt
    have h2 : 1 / x ^ 2 - x ^ 2 / z0 ^ 2 < 1 / x ^ 2 - x ^ 2 / z ^ 2 := by
      linarith [div_lt_div_of_pos_left (sq_pos_of_pos hx) (sq_pos_of_pos hz0_pos) hz_sq]
    exact mul_lt_mul (by dsimp [z] at hz_gt; linarith) h2.le h1_pos (by positivity)
  suffices hrat_pos : 0 < 2 * (z0 + 2 * c) * (1 / x ^ 2 - x ^ 2 / z0 ^ 2) -
      2 * ((2 * x + 1) / (x * (x + 1))) by
    rw [hrp, hrm, hA_eq]; dsimp [z] at hmono_A; linarith
  have hcm : c = 4 + m := by dsimp [m]; ring
  have hident : 2 * (z0 + 2 * c) * (1 / x ^ 2 - x ^ 2 / z0 ^ 2) -
      2 * ((2 * x + 1) / (x * (x + 1))) =
      2 * (3 * x ^ 5 * m + 12 * x ^ 5 + 4 * x ^ 4 * m + 16 * x ^ 4 + 3 * x ^ 3 * m ^ 2 +
        49 / 2 * x ^ 3 * m + 50 * x ^ 3 + 15 / 4 * x ^ 2 * m ^ 2 + 59 / 2 * x ^ 2 * m +
        58 * x ^ 2 + 3 / 4 * x * m ^ 3 + 19 / 2 * x * m ^ 2 + 40 * x * m + 56 * x +
        7 / 8 * m ^ 3 + 21 / 2 * m ^ 2 + 42 * m + 56) /
        (x * Q * (Q + x) ^ 2 * (x + 1)) := by
    have hQx_ne : Q + x ≠ 0 := by positivity
    have hz0_ne : z0 ≠ 0 := hz0_pos.ne'
    dsimp [z0, Q] at hz0_ne hQx_ne hQ_pos ⊢
    rw [hcm] at hz0_ne hQx_ne hQ_pos ⊢
    field_simp [hx.ne', hz0_ne, hQx_ne, hQ_pos.ne', (by positivity : x + 1 ≠ 0)]; ring
  rw [hident]; positivity

private lemma besselKTuranFourth_one_one_pos {x : ℝ} (hx : 0 < x) :
    0 < besselKTuranFourth 1 1 x := by
  rw [besselKTuranFourth_one_eq_sum 1 hx]
  simp only [Int.cast_one, sub_self, show (1 : ℝ) - 2 = -1 by ring, besselK_neg_left]
  rw [show besselK 0 x ^ 2 / (besselK 1 x * besselK 1 x) = (besselK 0 x / besselK 1 x) ^ 2 by ring]
  have hBp_gt : x / (1 + x) < besselK (1 + 1) x ^ 2 / (besselK 1 x * besselK (1 + 2) x) := by
    simpa [show (1 : ℝ) + 1 = 2 by ring, show (1 : ℝ) + 2 = 3 by ring,
      show (2 : ℝ) + 1 = 3 by ring, show (2 : ℝ) - 1 = 1 by ring, mul_comm] using
      div_one_add_lt_sq_besselK_div_mul (ν := (2 : ℝ)) (by norm_num) hx
  have hBp_lb : -((2 * x + 1) / (x * (x + 1))) <
      (besselK (1 + 1) x ^ 2 / (besselK 1 x * besselK (1 + 2) x)) -
        (besselK (1 + 1) x ^ 2 / (besselK 1 x * besselK (1 + 2) x))⁻¹ := by
    have h1 := sub_inv_lt_sub_inv (by positivity) hBp_gt
    have hsimp : x / (1 + x) - (x / (1 + x))⁻¹ = -((2 * x + 1) / (x * (x + 1))) := by
      field_simp [hx.ne', (by positivity : (1 + x) ≠ 0), (by positivity : (x + 1) ≠ 0)]; ring
    linarith
  suffices hmain : (2 * x + 1) / (x * (x + 1)) <
      ((besselK (1 + 1) x / besselK 1 x) ^ 2 - ((besselK (1 + 1) x / besselK 1 x) ^ 2)⁻¹) +
      2 * ((besselK 0 x / besselK 1 x) ^ 2 - ((besselK 0 x / besselK 1 x) ^ 2)⁻¹) by linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · have hseg := div_add_sqrt_lt_besselK_div_besselK (ν := 1 / 2) (by norm_num) hx
    rw [sub_self, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring] at hseg
    have hsqrt_ub : √((1 / 2 : ℝ) ^ 2 + x ^ 2) < 1 / 2 + 2 / 3 * x := by
      rw [← sq_lt_sq₀ (sqrt_nonneg _) (by positivity), sq_sqrt (by positivity)]
      nlinarith [show (1 / 2 + 2 / 3 * x) ^ 2 - ((1 / 2 : ℝ) ^ 2 + x ^ 2) =
        x / 9 * (6 - 5 * x) by ring]
    set r0 : ℝ := 3 * x / (3 + 2 * x)
    have hr0_gt : r0 < besselK 0 x / besselK 1 x := by
      have hlt : x / (1 / 2 + (1 / 2 + 2 / 3 * x)) < x / (1 / 2 + √((1 / 2 : ℝ) ^ 2 + x ^ 2)) :=
        div_lt_div_of_pos_left hx (by positivity) (by linarith)
      have heq : x / (1 / 2 + (1 / 2 + 2 / 3 * x)) = r0 := by
        dsimp [r0]; field_simp [show (3 + 2 * x) ≠ 0 by positivity]; ring
      exact (heq ▸ hlt).trans hseg
    have hk2_div : besselK (1 + 1) x / besselK 1 x = 2 / x + besselK 0 x / besselK 1 x := by
      have hrec := besselK_add_one_sub_besselK_sub_one 1 hx; rw [sub_self] at hrec
      field_simp [hx.ne', (besselK_pos 1 hx).ne'] at hrec ⊢; linarith
    have hr0_pos : 0 < r0 := by dsimp [r0]; positivity
    have hAm := sq_sub_inv_sq_lt hr0_pos hr0_gt
    have hAp := sq_sub_inv_sq_lt (by positivity) (show 2 / x + r0 < besselK (1 + 1) x / besselK 1 x
      by rw [hk2_div]; linarith)
    suffices hrat : 0 ≤ ((2 / x + r0) ^ 2 - ((2 / x + r0) ^ 2)⁻¹) + 2 * (r0 ^ 2 - (r0 ^ 2)⁻¹) -
        (2 * x + 1) / (x * (x + 1)) by linarith
    set t : ℝ := 1 / x - 1
    have ht0 : 0 ≤ t := sub_nonneg.mpr ((one_le_div hx).mpr hx1)
    have hxt : x = 1 / (1 + t) := by dsimp [t]; field_simp [hx.ne']; ring
    have hident : ((2 / x + r0) ^ 2 - ((2 / x + r0) ^ 2)⁻¹) + 2 * (r0 ^ 2 - (r0 ^ 2)⁻¹) -
        (2 * x + 1) / (x * (x + 1)) =
        (5832 * t ^ 9 + 63180 * t ^ 8 + 299376 * t ^ 7 + 806436 * t ^ 6 + 1342125 * t ^ 5 +
          1402353 * t ^ 4 + 894916 * t ^ 3 + 333496 * t ^ 2 + 82490 * t + 21029) /
          (9 * (t + 2) * (3 * t + 5) ^ 2 * (6 * t ^ 2 + 16 * t + 13) ^ 2) := by
      have h2r_ne : 2 / (1 / (1 + t)) + 3 * (1 / (1 + t)) / (3 + 2 * (1 / (1 + t))) ≠ 0 := by
        positivity
      have hr0_ne : 3 * (1 / (1 + t)) / (3 + 2 * (1 / (1 + t))) ≠ 0 := by positivity
      dsimp [r0]; rw [hxt]
      field_simp [(by positivity : 1 + t ≠ 0), (by positivity : 1 / (1 + t) ≠ 0),
        (by positivity : 1 / (1 + t) + 1 ≠ 0), (by positivity : 3 + 2 * (1 / (1 + t)) ≠ 0),
        h2r_ne, hr0_ne, (by positivity : t + 2 ≠ 0), (by positivity : 3 * t + 5 ≠ 0),
        (by positivity : 6 * t ^ 2 + 16 * t + 13 ≠ 0)]; ring
    rw [hident]; positivity
  · set y : ℝ := besselKLogDeriv 1 x
    have hk1 : besselK 1 x ≠ 0 := (besselK_pos 1 hx).ne'
    have hrp : besselK (1 + 1) x / besselK 1 x = (y + 1) / x := by
      have h := besselKLogDeriv_eq_add_one 1 hx
      dsimp [y]; field_simp [hx.ne', hk1] at h ⊢; linarith
    have hrm : besselK 0 x / besselK 1 x = (y - 1) / x := by
      have h := besselKLogDeriv_eq_sub_one 1 hx; rw [sub_self] at h
      dsimp [y]; field_simp [hx.ne', hk1] at h ⊢; linarith
    set t : ℝ := x - 1
    have ht0 : 0 ≤ t := sub_nonneg.mpr hx1.le
    have hx_eq : x = 1 + t := by dsimp [t]; ring
    set R1 : ℝ := x + 1 / 2 + 3 / (8 * x + 16)
    have hR1_gt1 : 1 < R1 := by dsimp [R1]; linarith [show 0 < 3 / (8 * x + 16) by positivity]
    have hy_gt_R1 : R1 < y := by
      refine lt_of_le_of_lt ((le_sqrt (by positivity) (by positivity)).mpr ?_)
        (sqrt_sq_add_sq_add_div_lt_besselKLogDeriv (ν := (1 : ℝ)) (by norm_num) hx)
      suffices hgap : 0 ≤ (x ^ 2 + 1 ^ 2 + x ^ 3 / (x ^ 2 + 1 ^ 2 / 2)) - R1 ^ 2 by linarith
      have hg_id : (x ^ 2 + 1 ^ 2 + x ^ 3 / (x ^ 2 + 1 ^ 2 / 2)) - R1 ^ 2 =
          (80 * t ^ 3 + 254 * t ^ 2 + 84 * t + 45) / ((2 * x ^ 2 + 1) * (8 * x + 16) ^ 2) := by
        dsimp [R1]; rw [hx_eq]
        field_simp [(by positivity : (1 + t) ^ 2 + 1 ^ 2 / (2 : ℝ) ≠ 0),
          (by positivity : 2 * (1 + t) ^ 2 + 1 ≠ 0), (by positivity : 8 * (1 + t) + 16 ≠ 0)]; ring
      rw [hg_id]; positivity
    have hAp := sq_sub_inv_sq_lt (by positivity)
      (show (R1 + 1) / x < besselK (1 + 1) x / besselK 1 x by
        rw [hrp]; exact div_lt_div_of_pos_right (by linarith) hx)
    have hAm := sq_sub_inv_sq_lt (div_pos (sub_pos.mpr hR1_gt1) hx)
      (show (R1 - 1) / x < besselK 0 x / besselK 1 x by
        rw [hrm]; exact div_lt_div_of_pos_right (by linarith) hx)
    suffices hrat : 0 ≤ (((R1 + 1) / x) ^ 2 - (((R1 + 1) / x) ^ 2)⁻¹) +
        2 * (((R1 - 1) / x) ^ 2 - (((R1 - 1) / x) ^ 2)⁻¹) - (2 * x + 1) / (x * (x + 1)) by linarith
    have hident : (((R1 + 1) / x) ^ 2 - (((R1 + 1) / x) ^ 2)⁻¹) +
        2 * (((R1 - 1) / x) ^ 2 - (((R1 - 1) / x) ^ 2)⁻¹) - (2 * x + 1) / (x * (x + 1)) =
        (458752 * t ^ 10 + 13066240 * t ^ 9 + 156164096 * t ^ 8 + 1045446656 * t ^ 7 +
          4363637760 * t ^ 6 + 11865026112 * t ^ 5 + 21192071616 * t ^ 4 +
          24332275584 * t ^ 3 + 16934806728 * t ^ 2 + 6309959859 * t + 932832774) /
          ((1 + t) ^ 2 * (t + 2) * (8 * t + 24) ^ 2 * (8 * t ^ 2 + 44 * t + 63) ^ 2 *
            (8 * t ^ 2 + 28 * t + 15) ^ 2) := by
      have hNp_eq : R1 + 1 = (8 * t ^ 2 + 44 * t + 63) / (8 * t + 24) := by
        dsimp [R1]; rw [hx_eq]
        field_simp [(by positivity : 8 * (1 + t) + 16 ≠ 0), (by positivity : 8 * t + 24 ≠ 0)]; ring
      have hNm_eq : R1 - 1 = (8 * t ^ 2 + 28 * t + 15) / (8 * t + 24) := by
        dsimp [R1]; rw [hx_eq]
        field_simp [(by positivity : 8 * (1 + t) + 16 ≠ 0), (by positivity : 8 * t + 24 ≠ 0)]; ring
      rw [hNp_eq, hNm_eq, hx_eq]
      field_simp [(by positivity : 1 + t ≠ 0), (by positivity : 1 + t + 1 ≠ 0),
        (by positivity : t + 2 ≠ 0), (by positivity : 8 * t + 24 ≠ 0),
        (by positivity : 8 * t ^ 2 + 44 * t + 63 ≠ 0),
        (by positivity : 8 * t ^ 2 + 28 * t + 15 ≠ 0)]; ring
    rw [hident]; positivity

/-- **Strict positivity of the fourth-order Turán combination at `δ = 1`**:
for every `j : ℤ` and `0 < x`, `0 < besselKTuranFourth 1 j x`. -/
theorem besselKTuranFourth_one_pos (j : ℤ) {x : ℝ} (hx : 0 < x) :
    0 < besselKTuranFourth 1 j x := by
  wlog! hj0 : 0 ≤ j
  · rw [← besselKTuranFourth_neg 1 j x]; exact this (-j) hx (by omega)
  rcases eq_or_lt_of_le hj0 with rfl | hj1
  · exact besselKTuranFourth_one_zero_pos hx
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hj1) with rfl | hj2
    · exact besselKTuranFourth_one_one_pos hx
    · exact besselKTuranFourth_one_ge_two_pos (Int.add_one_le_iff.mpr hj2) hx

end Real

end
