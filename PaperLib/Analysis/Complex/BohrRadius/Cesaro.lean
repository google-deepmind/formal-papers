module

public import PaperLib.Analysis.Complex.BohrRadius.Basic

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Analytic Cesàro Operator and the Sharp Cesàro--Bohr Radius

Theory of the Hardy--Littlewood analytic Cesàro operator $\mathcal{C}$ on the open unit disc
`Metric.ball (0 : ℂ) 1`, its majorant series $\mathcal{C}_f(r)$, the governing equation
$2 x = 3 (1 - x) \ln \frac{1}{1 - x}$ defining the Cesàro--Bohr radius
$R_{\mathcal{C}} \in (1/2, 3/5)$ ($R_{\mathcal{C}} \approx 0.533589$), the integral
representation $\mathcal{C} f(z) = \int_0^1 \frac{f(t z)}{1 - t z}\,dt$ with sharp radial growth
bound $\frac{1}{|z|} \ln \frac{1}{1 - |z|}$, closed-form Cesàro majorant formulas for real-center
unit-disc Möbius automorphisms, and the Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr theorem
on `Metric.ball (0 : ℂ) 1`.

## Main definitions

- `PaperLib.Complex.cesaroBohrFn`, `PaperLib.Complex.cesaroBohrRadius`: the Cesàro--Bohr root
  equation $3 (1 - x) \ln \frac{1}{1 - x} - 2 x = 0$ and its unique root
  $R_{\mathcal{C}} \in (0, 1)$ ($R_{\mathcal{C}} \approx 0.533589$).
- `PaperLib.Complex.cesaroOp`, `PaperLib.Complex.cesaroMajorant`: the analytic Cesàro operator
  $\mathcal{C} f(z) = \sum_{n=0}^{\infty} \frac{1}{n + 1} (\sum_{k=0}^n a_k(f)) z^n$ and its
  majorant series $\mathcal{C}_f(r)$.

## Main results

- `PaperLib.Complex.existsUnique_cesaroBohrRadius`, `PaperLib.Complex.cesaroBohrRadius_spec`,
  `PaperLib.Complex.cesaroBohrFn_pos_of_mem_Ioo`, `PaperLib.Complex.cesaroBohrFn_neg_of_mem_Ioo`,
  `PaperLib.Complex.one_half_lt_cesaroBohrRadius`,
  `PaperLib.Complex.cesaroBohrRadius_lt_three_fifths`,
  `PaperLib.Complex.cesaroBohrRadius_gt_5335`, `PaperLib.Complex.cesaroBohrRadius_lt_5336`:
  existence, uniqueness, sign profile, and numerical bounds
  $1/2 < 0.5335 < R_{\mathcal{C}} < 0.5336 < 3/5$.
- `PaperLib.Complex.hasSum_pow_div_nat_add_one_real`,
  `PaperLib.Complex.summable_pow_div_nat_add_one_real`: power series expansion
  $\sum_{n=0}^{\infty} \frac{r^n}{n + 1} = \frac{1}{r} \ln \frac{1}{1 - r}$.
- `PaperLib.Complex.summable_cesaroMajorant`, `PaperLib.Complex.hasSum_cesaroOp`,
  `PaperLib.Complex.differentiableOn_cesaroOp`, `PaperLib.Complex.analyticOnNhd_cesaroOp`,
  `PaperLib.Complex.cesaroOp_eq_integral`,
  `PaperLib.Complex.IsBoundedAnalyticOn.norm_cesaroOp_le_tsum`,
  `PaperLib.Complex.IsBoundedAnalyticOn.norm_cesaroOp_le_inv_mul_log`,
  `PaperLib.Complex.cesaroOp_const_one`: holomorphicity, integral representation, and sharp radial
  growth bound for $\mathcal{C}$.
- `PaperLib.Complex.sum_norm_taylorCoeffZero_unitDiscMoebiusReal`,
  `PaperLib.Complex.cesaroMajorant_unitDiscMoebiusReal`,
  `PaperLib.Complex.tendsto_cesaroMajorant_unitDiscMoebiusReal_sub_div`: closed-form Cesàro
  majorant and boundary slope at $a \to 1^-$ for unit-disc Möbius automorphisms.
- `PaperLib.Complex.IsBoundedAnalyticOn.cesaroMajorant_le_tsum`,
  `PaperLib.Complex.IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log`,
  `PaperLib.Complex.IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit`,
  `PaperLib.Complex.exists_isBoundedAnalyticOn_unitDisc_inv_mul_log_lt_cesaroMajorant`: the
  Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr theorem on `Metric.ball (0 : ℂ) 1`.

## References

- I. R. Kayumov, D. M. Khammatova, and S. Ponnusamy, *On the Bohr inequality for the Cesáro
  operator*, C. R. Math. Acad. Sci. Paris **358** (2020), 615–620, DOI `10.5802/crmath.80`.
- H. Bohr, *A Theorem Concerning Power Series*, Proc. London Math. Soc. (2) **13** (1914), 1–5,
  DOI `10.1112/plms/s2-13.1.1`.
- V. I. Paulsen, G. Popescu, and D. Singh, *On Bohr's Inequality*, Proc. London Math. Soc. (3)
  **85** (2002), 493–512, DOI `10.1112/s0024611502013692`.
- A. Defant, D. García, M. Maestre, and P. Sevilla-Peris, *Dirichlet Series and Holomorphic
  Functions in High Dimensions*, Cambridge University Press, 2019, DOI `10.1017/9781108691611`.
- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007, DOI `10.1007/0-387-49763-3`.
* Vasudevarao Allu, Nirupam Ghosh, *Bohr type inequality for {C}es\'{a}ro and {B}ernardi
  integral operator on simply connected domain*, arXiv:2106.10735 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Complex

open _root_.Complex

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)

/-! ### Power series of `r⁻¹ * Real.log (1 / (1 - r))` -/

/-- For `r ∈ (0, 1)`, the series $\sum_{n=0}^{\infty} \frac{r^n}{n + 1}$ converges to
`r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem hasSum_pow_div_nat_add_one_real {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n / ((n + 1 : ℕ) : ℝ)) (r⁻¹ * Real.log (1 / (1 - r))) := by
  have habs : |r| < 1 := by rwa [abs_of_pos hr₀]
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left r⁻¹
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  have hval : r⁻¹ * -Real.log (1 - r) = r⁻¹ * Real.log (1 / (1 - r)) := by
    rw [one_div, Real.log_inv]
  rw [hval] at hlog
  exact hlog.congr_fun fun n ↦ by
    rw [pow_succ']; push_cast; field_simp [hr₀.ne']

/-- For `r ∈ [0, 1)`, the real series $\sum_{n=0}^{\infty} \frac{r^n}{n + 1}$ is summable. -/
theorem summable_pow_div_nat_add_one_real {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ r ^ n / ((n + 1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · exact (hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]).summable
  · exact (hasSum_pow_div_nat_add_one_real hr₀ hr.2).summable

private lemma tsum_pow_div_nat_add_one_real_zero :
    ∑' n : ℕ, (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) = 1 := by
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn; simp [zero_pow hn]

/-! ### Existence, uniqueness, and sign profile of the Cesàro--Bohr root -/

/-- The Cesàro--Bohr root function $\Phi_{\mathcal{C}}(x) = 3 (1 - x) \ln \frac{1}{1 - x} - 2 x$.
-/
noncomputable def cesaroBohrFn (x : ℝ) : ℝ :=
  3 * (1 - x) * Real.log (1 / (1 - x)) - 2 * x

/-- Definitional formula for `PaperLib.Complex.cesaroBohrFn`. -/
theorem cesaroBohrFn_def :
    cesaroBohrFn = fun x ↦ 3 * (1 - x) * Real.log (1 / (1 - x)) - 2 * x := by
  rfl

@[simp, grind =]
theorem cesaroBohrFn_apply (x : ℝ) :
    cesaroBohrFn x = 3 * (1 - x) * Real.log (1 / (1 - x)) - 2 * x := by
  rfl

/-- At `x = 0`, `PaperLib.Complex.cesaroBohrFn 0 = 0`. -/
theorem cesaroBohrFn_zero : cesaroBohrFn 0 = 0 := by
  simp [cesaroBohrFn_apply]

private lemma hasSum_cesaroBohr_tail {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (1 - (1 - x) * ∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) := by
  have hsum := (summable_pow_div_nat_add_one_real hx).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one] at hshift
  simp only [pow_zero, zero_add, Nat.cast_one, div_one] at hshift
  have hmul := hsum.mul_left x
  have hsub := hmul.sub hshift
  have hrhs : x * (∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) -
      ((∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) - 1) =
      1 - (1 - x) * ∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ) := by
    ring
  rw [hrhs] at hsub
  exact hsub.congr_fun fun n ↦ by
    rw [pow_succ']; push_cast; field_simp; ring

/-- Power-series factorization of `PaperLib.Complex.cesaroBohrFn` on `[0, 1)`:
$\Phi_{\mathcal{C}}(x) = x \bigl(1 - 3 \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n + 2)(n + 1)}\bigr)$.
-/
theorem cesaroBohrFn_eq_mul_sub_tsum {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cesaroBohrFn x =
      x * (1 - 3 * ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx₀
  · simp [cesaroBohrFn_apply]
  · rw [(hasSum_cesaroBohr_tail hx).tsum_eq, (hasSum_pow_div_nat_add_one_real hx₀ hx.2).tsum_eq,
      cesaroBohrFn_apply]
    field_simp [hx₀.ne']; ring

/-- First derivative of `PaperLib.Complex.cesaroBohrFn` on `(0, 1)`:
$\Phi_{\mathcal{C}}'(x) = 1 + 3 \ln(1 - x)$. -/
theorem hasDerivAt_cesaroBohrFn {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt cesaroBohrFn (1 + 3 * Real.log (1 - x)) x := by
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hprod : HasDerivAt (fun y : ℝ ↦ -3 * (1 - y) * Real.log (1 - y) - 2 * y)
      (1 + 3 * Real.log (1 - x)) x :=
    ((((hsub.const_mul (-3)).mul (hsub.log h1mx)).sub
      ((hasDerivAt_id x).const_mul 2)).congr_deriv (by field_simp [h1mx]; ring))
  refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [cesaroBohrFn_apply, one_div, Real.log_inv]; ring

/-- Second derivative of `PaperLib.Complex.cesaroBohrFn` on `(0, 1)`:
$\Phi_{\mathcal{C}}''(x) = -\frac{3}{1 - x}$. -/
theorem hasDerivAt_deriv_cesaroBohrFn {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv cesaroBohrFn) (-3 / (1 - x)) x := by
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + 3 * Real.log (1 - y)) (-3 / (1 - x)) x :=
    (((hsub.log h1mx).const_mul 3).const_add 1).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hasDerivAt_cesaroBohrFn hy).deriv

private noncomputable def cesaroPsi (x : ℝ) : ℝ :=
  1 - 3 * ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

private lemma cesaroBohrFn_eq_mul_cesaroPsi {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cesaroBohrFn x = x * cesaroPsi x :=
  cesaroBohrFn_eq_mul_sub_tsum hx

private lemma strictAntiOn_cesaroPsi : StrictAntiOn cesaroPsi (Set.Ico 0 1) := by
  intro x hx y hy hxy
  dsimp only [cesaroPsi]
  have hsum_x : Summable (fun n : ℕ ↦ x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
    (hasSum_cesaroBohr_tail hx).summable
  have hsum_y : Summable (fun n : ℕ ↦ y ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
    (hasSum_cesaroBohr_tail hy).summable
  have hlt : ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) <
      ∑' n : ℕ, y ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    refine hsum_x.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsum_y
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (n + 1)) (by positivity)
    · simp only [zero_add, pow_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
      linarith
  linarith

private lemma continuousOn_cesaroBohrFn : ContinuousOn cesaroBohrFn (Set.Ico 0 1) := by
  intro x hx
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hcont : ContinuousAt cesaroBohrFn x := by
    rw [cesaroBohrFn_def]
    have h1 : ContinuousAt (fun y : ℝ ↦ 1 - y) x := continuousAt_const.sub continuousAt_id
    exact ((continuousAt_const.mul h1).mul
      ((continuousAt_const.div h1 h1mx).log (div_ne_zero one_ne_zero h1mx))).sub
      (continuousAt_const.mul continuousAt_id)
  exact hcont.continuousWithinAt

private lemma cesaroBohrFn_half_pos : 0 < cesaroBohrFn (1 / 2) := by
  rw [cesaroBohrFn_apply]
  have hlog_ge := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 2
  have hratio : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 1 / (1 - 1 / 2) := by norm_num
  rw [hratio] at hlog_ge
  have hsum : ∑ i ∈ Finset.range 2, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1) = 28 / 81 := by
    simp [Finset.sum_range_succ]
    norm_num
  linarith [hsum]

private lemma cesaroBohrFn_three_fifths_neg : cesaroBohrFn (3 / 5) < 0 := by
  rw [cesaroBohrFn_apply]
  have hexp : (5 / 2 : ℝ) < Real.exp 1 := by
    have hle := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    have hsum : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith [hsum]
  have hlog : Real.log (5 / 2) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  have h1 : (1 : ℝ) / (1 - 3 / 5) = 5 / 2 := by norm_num
  rw [h1]
  linarith

/-- Existence and uniqueness of the Cesàro--Bohr radius: there is a unique `x ∈ (0, 1)` solving
`2 * x = 3 * (1 - x) * Real.log (1 / (1 - x))`. -/
theorem existsUnique_cesaroBohrRadius :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, 2 * x = 3 * (1 - x) * Real.log (1 / (1 - x)) := by
  have hcont : ContinuousOn cesaroBohrFn (Set.Icc (1 / 2 : ℝ) (3 / 5)) :=
    continuousOn_cesaroBohrFn.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (cesaroBohrFn (3 / 5)) (cesaroBohrFn (1 / 2)) :=
    ⟨cesaroBohrFn_three_fifths_neg.le, cesaroBohrFn_half_pos.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
    hcont h0_mem
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  refine ⟨r, ⟨hr_Ioo, ?_⟩, ?_⟩
  · rw [cesaroBohrFn_apply] at hr_eq
    linarith
  · intro y ⟨hy_Ioo, hy_eq⟩
    have hy0 : cesaroBohrFn y = 0 := by rw [cesaroBohrFn_apply]; linarith
    have hr_psi : cesaroPsi r = 0 := by
      have h := cesaroBohrFn_eq_mul_cesaroPsi ⟨hr_Ioo.1.le, hr_Ioo.2⟩
      rw [hr_eq] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hr_Ioo.1.ne'
    have hy_psi : cesaroPsi y = 0 := by
      have h := cesaroBohrFn_eq_mul_cesaroPsi ⟨hy_Ioo.1.le, hy_Ioo.2⟩
      rw [hy0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hy_Ioo.1.ne'
    exact strictAntiOn_cesaroPsi.injOn ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨hr_Ioo.1.le, hr_Ioo.2⟩
      (hy_psi.trans hr_psi.symm)

/-- The Cesàro--Bohr radius $R_{\mathcal{C}} \in (0, 1)$, defined as the unique solution in `(0, 1)`
to $2 x = 3 (1 - x) \ln \frac{1}{1 - x}$. -/
noncomputable def cesaroBohrRadius : ℝ :=
  existsUnique_cesaroBohrRadius.choose

/-- `PaperLib.Complex.cesaroBohrRadius` lies in the open unit interval `(0, 1)`. -/
theorem cesaroBohrRadius_mem_Ioo : cesaroBohrRadius ∈ Set.Ioo (0 : ℝ) 1 :=
  existsUnique_cesaroBohrRadius.choose_spec.1.1

/-- Defining transcendental equation for `PaperLib.Complex.cesaroBohrRadius`:
`2 * cesaroBohrRadius = 3 * (1 - cesaroBohrRadius) * Real.log (1 / (1 - cesaroBohrRadius))`. -/
theorem cesaroBohrRadius_spec :
    2 * cesaroBohrRadius = 3 * (1 - cesaroBohrRadius) * Real.log (1 / (1 - cesaroBohrRadius)) :=
  existsUnique_cesaroBohrRadius.choose_spec.1.2

/-- Characterization of `PaperLib.Complex.cesaroBohrRadius` as the unique root in `(0, 1)`. -/
theorem cesaroBohrRadius_eq_iff {x : ℝ} :
    x = cesaroBohrRadius ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * x = 3 * (1 - x) * Real.log (1 / (1 - x)) :=
  ⟨fun h ↦ h ▸ ⟨cesaroBohrRadius_mem_Ioo, cesaroBohrRadius_spec⟩,
    fun hx ↦ existsUnique_cesaroBohrRadius.choose_spec.2 x hx⟩

private lemma cesaroBohrFn_cesaroBohrRadius : cesaroBohrFn cesaroBohrRadius = 0 := by
  rw [cesaroBohrFn_apply, ← cesaroBohrRadius_spec, sub_self]

private lemma cesaroPsi_cesaroBohrRadius : cesaroPsi cesaroBohrRadius = 0 := by
  have h := cesaroBohrFn_eq_mul_cesaroPsi
    ⟨cesaroBohrRadius_mem_Ioo.1.le, cesaroBohrRadius_mem_Ioo.2⟩
  rw [cesaroBohrFn_cesaroBohrRadius] at h
  exact (mul_eq_zero.mp h.symm).resolve_left cesaroBohrRadius_mem_Ioo.1.ne'

/-- On `(0, cesaroBohrRadius)`, `PaperLib.Complex.cesaroBohrFn` is strictly positive. -/
theorem cesaroBohrFn_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) cesaroBohrRadius) :
    0 < cesaroBohrFn x := by
  have hx1 : x < 1 := hx.2.trans cesaroBohrRadius_mem_Ioo.2
  rw [cesaroBohrFn_eq_mul_cesaroPsi ⟨hx.1.le, hx1⟩]
  have hpsi : 0 < cesaroPsi x := by
    rw [← cesaroPsi_cesaroBohrRadius]
    exact strictAntiOn_cesaroPsi ⟨hx.1.le, hx1⟩
      ⟨cesaroBohrRadius_mem_Ioo.1.le, cesaroBohrRadius_mem_Ioo.2⟩ hx.2
  exact mul_pos hx.1 hpsi

/-- On `(cesaroBohrRadius, 1)`, `PaperLib.Complex.cesaroBohrFn` is strictly negative. -/
theorem cesaroBohrFn_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo cesaroBohrRadius 1) :
    cesaroBohrFn x < 0 := by
  have hx0 : 0 < x := cesaroBohrRadius_mem_Ioo.1.trans hx.1
  rw [cesaroBohrFn_eq_mul_cesaroPsi ⟨hx0.le, hx.2⟩]
  have hpsi : cesaroPsi x < 0 := by
    rw [← cesaroPsi_cesaroBohrRadius]
    exact strictAntiOn_cesaroPsi ⟨cesaroBohrRadius_mem_Ioo.1.le, cesaroBohrRadius_mem_Ioo.2⟩
      ⟨hx0.le, hx.2⟩ hx.1
  exact mul_neg_of_pos_of_neg hx0 hpsi

private lemma lt_cesaroBohrRadius_of_cesaroBohrFn_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : 0 < cesaroBohrFn x) : x < cesaroBohrRadius := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [cesaroBohrFn_cesaroBohrRadius]
  · linarith [cesaroBohrFn_neg_of_mem_Ioo ⟨hlt, hx.2⟩]

private lemma cesaroBohrRadius_lt_of_cesaroBohrFn_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : cesaroBohrFn x < 0) : cesaroBohrRadius < x := by
  by_contra! hge
  rcases eq_or_lt_of_le hge with rfl | hlt
  · linarith [cesaroBohrFn_cesaroBohrRadius]
  · linarith [cesaroBohrFn_pos_of_mem_Ioo ⟨hx.1, hlt⟩]

/-- Lower bound `1 / 2 < PaperLib.Complex.cesaroBohrRadius`. -/
theorem one_half_lt_cesaroBohrRadius : (1 / 2 : ℝ) < cesaroBohrRadius :=
  lt_cesaroBohrRadius_of_cesaroBohrFn_pos (by norm_num) cesaroBohrFn_half_pos

/-- Upper bound `PaperLib.Complex.cesaroBohrRadius < 3 / 5`. -/
theorem cesaroBohrRadius_lt_three_fifths : cesaroBohrRadius < 3 / 5 :=
  cesaroBohrRadius_lt_of_cesaroBohrFn_neg (by norm_num) cesaroBohrFn_three_fifths_neg

/-- Four-decimal lower bound `0.5335 < PaperLib.Complex.cesaroBohrRadius`. -/
theorem cesaroBohrRadius_gt_5335 : (0.5335 : ℝ) < cesaroBohrRadius := by
  refine lt_cesaroBohrRadius_of_cesaroBohrFn_pos (by norm_num) ?_
  rw [cesaroBohrFn_apply]
  have hy_lt : (5335 / 14665 : ℝ) < 1 := by norm_num
  have hlog_ge := Real.sum_range_le_log_div (x := (5335 / 14665 : ℝ)) (by norm_num) hy_lt 4
  have hratio : (1 + (5335 / 14665 : ℝ)) / (1 - (5335 / 14665 : ℝ)) = 1 / (1 - 0.5335) := by
    norm_num
  rw [hratio] at hlog_ge
  have hsum : (1067 / 2799 : ℝ) <
      ∑ i ∈ Finset.range 4, (5335 / 14665 : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
    simp [Finset.sum_range_succ]
    norm_num
  linarith [hsum]

/-- Four-decimal upper bound `PaperLib.Complex.cesaroBohrRadius < 0.5336`. -/
theorem cesaroBohrRadius_lt_5336 : cesaroBohrRadius < 0.5336 := by
  refine cesaroBohrRadius_lt_of_cesaroBohrFn_neg (by norm_num) ?_
  rw [cesaroBohrFn_apply]
  have hy_lt : (5336 / 14664 : ℝ) < 1 := by norm_num
  have hlog_le := Real.log_div_le_sum_range_add (x := (5336 / 14664 : ℝ)) (by norm_num) hy_lt 7
  have hratio : (1 + (5336 / 14664 : ℝ)) / (1 - (5336 / 14664 : ℝ)) = 1 / (1 - 0.5336) := by
    norm_num
  rw [hratio] at hlog_le
  have hsum : (∑ i ∈ Finset.range 7, (5336 / 14664 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
      (5336 / 14664 : ℝ) ^ (2 * 7 + 1) / (1 - (5336 / 14664 : ℝ) ^ 2) < 667 / 1749 := by
    simp [Finset.sum_range_succ]
    norm_num
  linarith [hsum]

/-! ### The analytic Cesàro operator and its majorant series -/

/-- The Hardy--Littlewood analytic Cesàro operator
$\mathcal{C} f(z) = \sum_{n=0}^{\infty} \frac{1}{n + 1} (\sum_{k=0}^n a_k(f)) z^n$. -/
noncomputable def cesaroOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n

/-- Definitional formula for `PaperLib.Complex.cesaroOp`. -/
theorem cesaroOp_def (f : ℂ → ℂ) :
    cesaroOp f = fun z ↦ ∑' n : ℕ,
      ((n + 1 : ℕ) : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n := by
  rfl

@[simp, grind =]
theorem cesaroOp_apply (f : ℂ → ℂ) (z : ℂ) :
    cesaroOp f z = ∑' n : ℕ,
      ((n + 1 : ℕ) : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n := by
  rfl

/-- At `z = 0`, `PaperLib.Complex.cesaroOp f 0 = f 0`. -/
@[simp high]
theorem cesaroOp_zero (f : ℂ → ℂ) : cesaroOp f 0 = f 0 := by
  rw [cesaroOp_apply, tsum_eq_single 0]
  · simp [taylorCoeffZero_zero]
  · intro n hn; simp [zero_pow hn]

/-- The Cesàro majorant series
$\mathcal{C}_f(r) = \sum_{n=0}^{\infty} \frac{1}{n + 1} (\sum_{k=0}^n |a_k(f)|) r^n$. -/
noncomputable def cesaroMajorant (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n

/-- Definitional formula for `PaperLib.Complex.cesaroMajorant`. -/
theorem cesaroMajorant_def (f : ℂ → ℂ) (r : ℝ) :
    cesaroMajorant f r = ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n := by
  rfl

/-- At `r = 0`, `PaperLib.Complex.cesaroMajorant f 0 = ‖f 0‖`. -/
@[simp, grind =]
theorem cesaroMajorant_zero (f : ℂ → ℂ) : cesaroMajorant f 0 = ‖f 0‖ := by
  rw [cesaroMajorant_def, tsum_eq_single 0]
  · simp [taylorCoeffZero_zero]
  · intro n hn; simp [zero_pow hn]

/-- For `0 ≤ r`, `PaperLib.Complex.cesaroMajorant f r` is nonnegative. -/
theorem cesaroMajorant_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cesaroMajorant f r := by
  rw [cesaroMajorant_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (pow_nonneg hr n)

private lemma summable_sum_range_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) := by
  have hmf := summable_majorantSeries_term hf hr
  have hgeom := summable_geometric_of_lt_one hr.1 hr.2
  refine (summable_norm_sum_mul_range_of_summable_norm hmf.norm hgeom.norm).of_norm.congr
    fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `r ∈ [0, 1)`, the Cesàro majorant series
terms are summable. -/
theorem summable_cesaroMajorant {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (pow_nonneg hr.1 n))
    (fun n ↦ ?_) (summable_sum_range_norm_taylorCoeffZero_mul_pow hf hr)
  have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  have hnonneg : 0 ≤ (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hr.1 n)
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n
      = ((n + 1 : ℕ) : ℝ)⁻¹ * ((∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) :=
        mul_assoc _ _ _
    _ ≤ 1 * ((∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) :=
        mul_le_mul_of_nonneg_right hinv hnonneg
    _ = (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n := one_mul _

/-- Radial monotonicity of `PaperLib.Complex.cesaroMajorant` for holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem cesaroMajorant_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    cesaroMajorant f r₁ ≤ cesaroMajorant f r₂ := by
  rw [cesaroMajorant_def, cesaroMajorant_def]
  exact (summable_cesaroMajorant hf ⟨hr₁, h.trans_lt hr₂⟩).tsum_le_tsum (fun _ ↦ by gcongr)
    (summable_cesaroMajorant hf ⟨hr₁.trans h, hr₂⟩)

/-! ### Holomorphicity, integral representation, and radial modulus bound -/

/-- Convergent power series of `PaperLib.Complex.cesaroOp f` at every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_cesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n)
      (cesaroOp f z) := by
  rw [cesaroOp_apply]
  refine Summable.hasSum (Summable.of_norm_bounded
    (summable_cesaroMajorant hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩) fun n ↦ ?_)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  gcongr
  exact norm_sum_le _ _

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `PaperLib.Complex.cesaroOp f` is analytic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_cesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (cesaroOp f) (Metric.ball 0 1) := by
  let c : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k
  have hsum_c : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (cesaroOp f z) :=
    fun _ hz ↦ hasSum_cesaroOp hf hz
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum_c _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have hp : HasFPowerSeriesOnBall (cesaroOp f) (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [eball_zero_one_eq_ball] at hy
        rw [zero_add]
        exact (hsum_c y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← eball_zero_one_eq_ball]
  exact hp.analyticOnNhd

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `PaperLib.Complex.cesaroOp f` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_cesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (cesaroOp f) (Metric.ball 0 1) :=
  (analyticOnNhd_cesaroOp hf).differentiableOn

/-- Integral representation of the analytic Cesàro operator: for `f` holomorphic on
`Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
$\mathcal{C} f(z) = \int_0^1 \frac{f(t z)}{1 - t z}\,dt$. -/
theorem cesaroOp_eq_integral {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cesaroOp f z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmf : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n) :=
    summable_majorantSeries_term hf ⟨norm_nonneg z, hz1⟩
  have hcauchy_real := summable_sum_range_norm_taylorCoeffZero_mul_pow hf ⟨norm_nonneg z, hz1⟩
  let c : ℕ → ℂ := fun n ↦ (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n
  have hterm_norm : Summable (fun n : ℕ ↦ ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      dsimp only [c]; rw [norm_mul, norm_pow]; gcongr; exact norm_sum_le _ _) hcauchy_real
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n) (f ((t : ℂ) * z) / (1 - (t : ℂ) * z)) := by
    intro t ht
    have htz_norm : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    have hf_sum := hasSum_taylorCoeffZero_mul_pow hf (mem_ball_zero_iff.mpr htz_norm)
    have hg_sum := hasSum_geometric_of_norm_lt_one htz_norm
    have hf_norm : Summable (fun k : ℕ ↦ ‖taylorCoeffZero f k * ((t : ℂ) * z) ^ k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg ht.1, mul_pow]
        have htpow : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
        calc ‖taylorCoeffZero f k‖ * (t ^ k * ‖z‖ ^ k)
            ≤ ‖taylorCoeffZero f k‖ * (1 * ‖z‖ ^ k) := by gcongr
          _ = ‖taylorCoeffZero f k‖ * ‖z‖ ^ k := by rw [one_mul]) hmf
    have hg_norm : Summable (fun k : ℕ ↦ ‖((t : ℂ) * z) ^ k‖) :=
      (summable_geometric_of_lt_one (norm_nonneg _) htz_norm).congr fun k ↦ (norm_pow _ k).symm
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← div_eq_mul_inv] at hprod
    have hsum_c : Summable (fun n : ℕ ↦ c n * (t : ℂ) ^ n) :=
      Summable.of_norm_bounded hterm_norm fun n ↦ by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)
    have hterm_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k *
        ((t : ℂ) * z) ^ k * ((t : ℂ) * z) ^ (n - k) = c n * (t : ℂ) ^ n := fun n ↦ by
      dsimp only [c]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        mul_pow]; ring
    rw [tsum_congr hterm_eq] at hprod
    exact hprod ▸ hsum_c.hasSum
  have hμ : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact ⟨ht.1.le, ht.2⟩
  have hint : ∀ n : ℕ,
      Integrable (fun t : ℝ ↦ c n * (t : ℂ) ^ n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n ↦
    ((continuous_const.mul (continuous_ofReal.pow n)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hsum_int : Summable (fun n : ℕ ↦
      ∫ t : ℝ, ‖c n * (t : ℂ) ^ n‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hterm_norm
    have hle := integral_mono_ae (hint n).norm (integrable_const _) (hμ.mono fun t ht ↦ by
      dsimp only; rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2))
    simpa [Measure.real, Real.volume_Ioc] using hle
  have hswap := hasSum_integral_of_summable_integral_norm hint hsum_int
  rw [integral_congr_ae (hμ.mono fun t ht ↦ (hpt t ht).tsum_eq),
    ← intervalIntegral.integral_of_le zero_le_one] at hswap
  refine (hasSum_cesaroOp hf hz).unique (hswap.congr_fun fun n ↦ ?_)
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hreal : ∫ t in (0 : ℝ)..1, t ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by rw [integral_pow]; norm_num
  have hpow : ∫ t in (0 : ℝ)..1, ((t : ℂ) ^ n) = ((n + 1 : ℕ) : ℂ)⁻¹ := by
    have hcast : ∫ t in (0 : ℝ)..1, ((t ^ n : ℝ) : ℂ) =
        ((∫ t in (0 : ℝ)..1, t ^ n : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    simpa [hreal] using hcast
  rw [hpow]; dsimp only [c]; ring

/-- Radial modulus bound for the analytic Cesàro operator on `ℬ(Metric.ball 0 1)` in series form:
`‖cesaroOp f z‖ ≤ ∑' n, ‖z‖ ^ n / (n + 1)`. -/
theorem IsBoundedAnalyticOn.norm_cesaroOp_le_tsum {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖cesaroOp f z‖ ≤ ∑' n : ℕ, ‖z‖ ^ n / ((n + 1 : ℕ) : ℝ) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp only [cesaroOp_zero, norm_zero, tsum_pow_div_nat_add_one_real_zero]
    exact hf.norm_le_one (mem_ball_self one_pos)
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [cesaroOp_eq_integral hf.differentiableOn hz,
      (hasSum_pow_div_nat_add_one_real hr_pos hz1).tsum_eq]
    have h1mz_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * ‖z‖ := fun t ht ↦ by
      linarith [mul_le_of_le_one_left (norm_nonneg z) ht.2]
    have hcont_rhs : ContinuousOn (fun t : ℝ ↦ (1 - t * ‖z‖)⁻¹) (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀
        (h1mz_pos t ht).ne').continuousWithinAt
    have hcont_lhs : ContinuousOn (fun t : ℝ ↦ f ((t : ℂ) * z) / (1 - (t : ℂ) * z))
        (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz_norm : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; linarith [h1mz_pos t ht]
      have h1_ne : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦ by
        have h1 := congrArg norm (sub_eq_zero.mp h0); simp only [norm_one] at h1; linarith
      have hf_cont : ContinuousAt f ((t : ℂ) * z) :=
        (hf.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr htz_norm))).continuousAt
      have hmul_cont : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * z) t :=
        continuous_ofReal.continuousAt.mul continuousAt_const
      exact ((ContinuousAt.comp (g := f) (f := fun s : ℝ ↦ (s : ℂ) * z) hf_cont hmul_cont).div
        ((continuousAt_const (x := t) (y := (1 : ℂ))).sub hmul_cont) h1_ne).continuousWithinAt
    have hint_le : ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t * ‖z‖)⁻¹ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one hcont_lhs.norm.intervalIntegrable
          hcont_rhs.intervalIntegrable fun t ht ↦ ?_)
      have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      have htz_mem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, htz_norm]; linarith [h1mz_pos t ht]
      have hden_pos := h1mz_pos t ht
      have hden_le : 1 - t * ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
        rwa [norm_one, htz_norm] at htri
      rw [norm_div, div_eq_mul_inv]
      calc ‖f ((t : ℂ) * z)‖ * ‖1 - (t : ℂ) * z‖⁻¹
          ≤ 1 * (1 - t * ‖z‖)⁻¹ := by gcongr; exact hf.norm_le_one htz_mem
        _ = (1 - t * ‖z‖)⁻¹ := one_mul _
    have hint_eq : ∫ t in (0 : ℝ)..1, (1 - t * ‖z‖)⁻¹ = ‖z‖⁻¹ * Real.log (1 / (1 - ‖z‖)) := by
      let F : ℝ → ℝ := fun t ↦ -(‖z‖⁻¹ * Real.log (1 - t * ‖z‖))
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t * ‖z‖)⁻¹) t := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos := h1mz_pos t ht
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖z‖) (-‖z‖) t := by
          simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub (1 : ℝ)
        exact (((hlin.log hpos.ne').const_mul ‖z‖⁻¹).neg).congr_deriv
          (by field_simp [hr_pos.ne', hpos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable]
      dsimp only [F]
      simp only [one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, neg_zero, one_div,
        Real.log_inv]; ring
    exact hint_le.trans_eq hint_eq

/-- Sharp radial growth bound for the analytic Cesàro operator on `ℬ(Metric.ball 0 1)` away from
the origin: for `z ∈ Metric.ball (0 : ℂ) 1` with `z ≠ 0`,
`‖cesaroOp f z‖ ≤ ‖z‖⁻¹ * Real.log (1 / (1 - ‖z‖))`. -/
theorem IsBoundedAnalyticOn.norm_cesaroOp_le_inv_mul_log {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    ‖cesaroOp f z‖ ≤ ‖z‖⁻¹ * Real.log (1 / (1 - ‖z‖)) := by
  have h := hf.norm_cesaroOp_le_tsum hz
  rwa [(hasSum_pow_div_nat_add_one_real (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz)).tsum_eq]
    at h

private lemma taylorCoeffZero_eq_of_eqOn_const {f : ℂ → ℂ} {c : ℂ}
    (hconst : Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero f k = if k = 0 then c else 0 := by
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then c else 0) * w ^ n) (f w) := by
    intro w hw
    rw [hconst hw, Function.const_apply]
    simpa using hasSum_single (f := fun n : ℕ ↦ (if n = 0 then c else 0) * w ^ n) 0
      fun n hn ↦ by simp [hn]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

/-- Sharpness witness for the radial modulus bound of `PaperLib.Complex.cesaroOp`: on the constant
function `1`, `cesaroOp (Function.const ℂ 1) z = ∑' n, z ^ n / (n + 1)` for all `z : ℂ`. -/
theorem cesaroOp_const_one (z : ℂ) :
    cesaroOp (Function.const ℂ 1) z = ∑' n : ℕ, z ^ n / ((n + 1 : ℕ) : ℂ) := by
  have hcoeff := taylorCoeffZero_eq_of_eqOn_const (Set.eqOn_refl (Function.const ℂ (1 : ℂ)) _)
  rw [cesaroOp_apply]
  congr 1 with n
  have hsum_one : ∑ k ∈ Finset.range (n + 1), taylorCoeffZero (Function.const ℂ 1) k = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [hcoeff 0]; simp
    · intro k _ hk0; rw [hcoeff k]; simp [hk0]
    · simp
  rw [hsum_one, mul_one, inv_mul_eq_div]

/-! ### Closed-form Cesàro majorant of real-center Möbius automorphisms -/

/-- Partial sum of Taylor coefficient norms of `PaperLib.Complex.unitDiscMoebiusReal a` for
`a ∈ (0, 1)`: $\sum_{k=0}^n |a_k(\psi_a)| = 1 + 2 a - (1 + a) a^n$. -/
theorem sum_norm_taylorCoeffZero_unitDiscMoebiusReal {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero (unitDiscMoebiusReal a) k‖ =
      1 + 2 * a - (1 + a) * a ^ n := by
  have habs : |a| < 1 := by rw [abs_of_pos ha.1]; exact ha.2
  induction n with
  | zero =>
    rw [Finset.sum_range_one, taylorCoeffZero_unitDiscMoebiusReal_zero, norm_real,
      Real.norm_of_nonneg ha.1.le, pow_zero]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, norm_taylorCoeffZero_unitDiscMoebiusReal_succ habs n,
      abs_of_pos ha.1, pow_succ]
    ring

/-- Closed-form Cesàro majorant of `PaperLib.Complex.unitDiscMoebiusReal a` for `a, r ∈ (0, 1)`:
$\mathcal{C}_{\psi_a}(r) = \frac{1 + 2 a}{r} \ln \frac{1}{1 - r} -
\frac{1 + a}{a r} \ln \frac{1}{1 - a r}$. -/
theorem cesaroMajorant_unitDiscMoebiusReal {a r : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    cesaroMajorant (unitDiscMoebiusReal a) r =
      (1 + 2 * a) / r * Real.log (1 / (1 - r)) -
        (1 + a) / (a * r) * Real.log (1 / (1 - a * r)) := by
  have har0 : 0 < a * r := mul_pos ha.1 hr.1
  have har1 : a * r < 1 := (mul_lt_of_lt_one_left hr.1 ha.2).trans hr.2
  have hsum1 := (hasSum_pow_div_nat_add_one_real hr.1 hr.2).mul_left (1 + 2 * a)
  have hsum2 := (hasSum_pow_div_nat_add_one_real har0 har1).mul_left (1 + a)
  have hsub := hsum1.sub hsum2
  have hterm : (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero (unitDiscMoebiusReal a) k‖) * r ^ n) =
      fun n : ℕ ↦
        (1 + 2 * a) * (r ^ n / ((n + 1 : ℕ) : ℝ)) -
          (1 + a) * ((a * r) ^ n / ((n + 1 : ℕ) : ℝ)) := by
    ext n
    rw [sum_norm_taylorCoeffZero_unitDiscMoebiusReal ha n, mul_pow]
    ring
  rw [cesaroMajorant_def, hterm, hsub.tsum_eq]
  field_simp [ha.1.ne', hr.1.ne']

/-- Boundary slope as `a → 1⁻` of the Cesàro majorant excess for
`PaperLib.Complex.unitDiscMoebiusReal a`:
$\lim_{a \to 1^-} \frac{\mathcal{C}_{\psi_a}(r) - r^{-1} \ln(1/(1 - r))}{1 - a} =
-\frac{\Phi_{\mathcal{C}}(r)}{r (1 - r)}$. -/
theorem tendsto_cesaroMajorant_unitDiscMoebiusReal_sub_div {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun a : ℝ ↦
        (cesaroMajorant (unitDiscMoebiusReal a) r - r⁻¹ * Real.log (1 / (1 - r))) / (1 - a))
      (𝓝[<] 1) (𝓝 (-cesaroBohrFn r / (r * (1 - r)))) := by
  let g : ℝ → ℝ := fun t ↦
    (2 * t) / r * Real.log (1 / (1 - r)) - (1 + t) / (t * r) * Real.log (1 / (1 - t * r))
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hg1 : g 1 = 0 := by dsimp only [g]; simp only [one_mul]; ring
  have hderiv : HasDerivAt g (cesaroBohrFn r / (r * (1 - r))) 1 := by
    have ht1 : HasDerivAt (fun t : ℝ ↦ (2 * t) / r * Real.log (1 / (1 - r)))
        (2 / r * Real.log (1 / (1 - r))) 1 :=
      ((((hasDerivAt_id (1 : ℝ)).const_mul 2).div_const r).mul_const
        (Real.log (1 / (1 - r)))).congr_deriv (by ring)
    have hcoeff : HasDerivAt (fun t : ℝ ↦ (1 + t) / (t * r)) (-1 / r) 1 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
      have hden : HasDerivAt (fun t : ℝ ↦ t * r) r 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const r
      exact (hnum.div hden (by simp [hr0])).congr_deriv (by field_simp [hr0]; ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * r) (-r) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).mul_const r).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 / (1 - t * r))) (r / (1 - r)) 1 := by
      have hinv : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t * r)) (r / (1 - r)) 1 :=
        ((hlin.log (by simpa using h1mr)).neg).congr_deriv (by simp only [one_mul]; ring)
      exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [one_div, Real.log_inv])
    refine (ht1.sub (hcoeff.mul hlog)).congr_deriv ?_
    rw [cesaroBohrFn_apply]; simp only [one_mul]; field_simp [hr0, h1mr]; ring
  have hneg : Tendsto (fun a : ℝ ↦ g a / (1 - a)) (𝓝[<] 1)
      (𝓝 (-cesaroBohrFn r / (r * (1 - r)))) := by
    have hsub : Set.Iio (1 : ℝ) ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_lt hx
    have hneg' := ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 1 hsub)).neg
    rw [show -(cesaroBohrFn r / (r * (1 - r))) = -cesaroBohrFn r / (r * (1 - r)) by ring] at hneg'
    refine hneg'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : a < 1)
    have hne : 1 - a ≠ 0 := (sub_pos.mpr ha).ne'
    have hne' : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne
    rw [slope_def_field, hg1, sub_zero]; field_simp [hne, hne']; ring
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
  rw [cesaroMajorant_unitDiscMoebiusReal ha hr]
  dsimp only [g]
  congr 1
  field_simp [hr0, ha.1.ne']; ring

/-! ### The Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr theorem -/

private lemma cesaroMajorant_le_bound {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    cesaroMajorant f r - r⁻¹ * Real.log (1 / (1 - r)) ≤
      (1 - ‖f 0‖) * ((1 + ‖f 0‖) / (1 - r) - (2 + ‖f 0‖) / r * Real.log (1 / (1 - r))) := by
  set a : ℝ := ‖f 0‖
  have hsum_cm := (summable_cesaroMajorant hf.differentiableOn ⟨hr₀.le, hr₁⟩).hasSum
  have hsum_log := hasSum_pow_div_nat_add_one_real hr₀ hr₁
  have hsum_geom := hasSum_geometric_of_lt_one hr₀.le hr₁
  have hdiff := hsum_cm.sub hsum_log
  have hrhs_sum := (hsum_geom.mul_left ((1 - a) * (1 + a))).sub
    (hsum_log.mul_left ((1 - a) * (2 + a)))
  have hterm_le : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n -
        r ^ n / ((n + 1 : ℕ) : ℝ) ≤
      (1 - a) * (1 + a) * r ^ n - (1 - a) * (2 + a) * (r ^ n / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hpart_le : ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ≤ a + n * (1 - a ^ 2) := by
      rw [Finset.sum_range_succ', taylorCoeffZero_zero]
      have hrest : ∑ k ∈ Finset.range n, ‖taylorCoeffZero f (k + 1)‖ ≤ n * (1 - a ^ 2) := by
        calc ∑ k ∈ Finset.range n, ‖taylorCoeffZero f (k + 1)‖
            ≤ ∑ _k ∈ Finset.range n, (1 - a ^ 2) :=
              Finset.sum_le_sum fun k _ ↦
                hf.norm_taylorCoeffZero_le_one_sub_norm_sq (Nat.succ_pos k)
          _ = n * (1 - a ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hcoeff : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) -
        ((n + 1 : ℕ) : ℝ)⁻¹ ≤
        (1 - a) * (1 + a) - (1 - a) * (2 + a) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ * (a + n * (1 - a ^ 2)) := by
        gcongr
      have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * (a + n * (1 - a ^ 2)) - ((n + 1 : ℕ) : ℝ)⁻¹ =
          (1 - a) * (1 + a) - (1 - a) * (2 + a) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hn_pos.ne']
        ring
      linarith
    have hrn : 0 ≤ r ^ n := pow_nonneg hr₀.le n
    have hmul := mul_le_mul_of_nonneg_right hcoeff hrn
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n -
          r ^ n / ((n + 1 : ℕ) : ℝ)
        = (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) -
            ((n + 1 : ℕ) : ℝ)⁻¹) * r ^ n := by ring
      _ ≤ ((1 - a) * (1 + a) - (1 - a) * (2 + a) * ((n + 1 : ℕ) : ℝ)⁻¹) * r ^ n := hmul
      _ = (1 - a) * (1 + a) * r ^ n - (1 - a) * (2 + a) * (r ^ n / ((n + 1 : ℕ) : ℝ)) := by ring
  have hle := hasSum_le hterm_le hdiff hrhs_sum
  rw [← cesaroMajorant_def] at hle
  refine hle.trans_eq ?_
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
  field_simp [hr₀.ne', h1mr]

private lemma inv_sub_inv_mul_log_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < (1 - r)⁻¹ - r⁻¹ * Real.log (1 / (1 - r)) := by
  have hgeom := hasSum_geometric_of_lt_one hr₀.le hr₁
  have hlog := hasSum_pow_div_nat_add_one_real hr₀ hr₁
  have hlt : ∑' n : ℕ, r ^ n / ((n + 1 : ℕ) : ℝ) < ∑' n : ℕ, r ^ n := by
    refine hlog.summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hgeom.summable
    · exact div_le_self (pow_nonneg hr₀.le n) (by exact_mod_cast Nat.succ_pos n)
    · rw [pow_one]
      push_cast
      linarith
  rw [hlog.tsum_eq, hgeom.tsum_eq] at hlt
  linarith

private lemma cesaroLambda_identities {a r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (2 : ℝ) / (1 - r) - 3 / r * Real.log (1 / (1 - r)) = -cesaroBohrFn r / (r * (1 - r)) ∧
      (2 / (1 - r) - 3 / r * Real.log (1 / (1 - r))) -
          ((1 + a) / (1 - r) - (2 + a) / r * Real.log (1 / (1 - r))) =
        (1 - a) * ((1 - r)⁻¹ - r⁻¹ * Real.log (1 / (1 - r))) := by
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
  refine ⟨?_, ?_⟩
  · rw [cesaroBohrFn_apply]
    field_simp [hr₀.ne', h1mr]
    ring
  · field_simp [hr₀.ne', h1mr]
    ring

/-- **Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr inequality (series form)**: for every
`f ∈ ℬ(Metric.ball 0 1)` and every `r ∈ [0, cesaroBohrRadius]`,
`cesaroMajorant f r ≤ ∑' n, r ^ n / (n + 1)`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_le_tsum {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) cesaroBohrRadius) :
    cesaroMajorant f r ≤ ∑' n : ℕ, r ^ n / ((n + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · rw [cesaroMajorant_zero, tsum_pow_div_nat_add_one_real_zero]
    exact hf.norm_le_one (mem_ball_self one_pos)
  · have hr₁ : r < 1 := hr.2.trans_lt cesaroBohrRadius_mem_Ioo.2
    rw [(hasSum_pow_div_nat_add_one_real hr₀ hr₁).tsum_eq]
    have hbound := cesaroMajorant_le_bound hf hr₀ hr₁
    have ha_le : ‖f 0‖ ≤ 1 := hf.norm_le_one (mem_ball_self one_pos)
    have hslope := inv_sub_inv_mul_log_pos hr₀ hr₁
    obtain ⟨hrel, hdiff⟩ := cesaroLambda_identities (a := ‖f 0‖) hr₀ hr₁
    have hphi_nonneg : 0 ≤ cesaroBohrFn r := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact cesaroBohrFn_cesaroBohrRadius.ge
      · exact (cesaroBohrFn_pos_of_mem_Ioo ⟨hr₀, hlt⟩).le
    have hlambda1 : (2 : ℝ) / (1 - r) - 3 / r * Real.log (1 / (1 - r)) ≤ 0 := by
      rw [hrel]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hphi_nonneg)
        (mul_pos hr₀ (sub_pos.mpr hr₁)).le
    have hlambda_le :
        (1 + ‖f 0‖) / (1 - r) - (2 + ‖f 0‖) / r * Real.log (1 / (1 - r)) ≤
          2 / (1 - r) - 3 / r * Real.log (1 / (1 - r)) := by
      linarith [mul_nonneg (sub_nonneg.mpr ha_le) hslope.le]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha_le) (hlambda_le.trans hlambda1)]

/-- **Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr inequality (logarithmic form)**: for every
`f ∈ ℬ(Metric.ball 0 1)` and every `r ∈ (0, cesaroBohrRadius]`,
`cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) cesaroBohrRadius) :
    cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  have h := hf.cesaroMajorant_le_tsum ⟨hr.1.le, hr.2⟩
  rwa [(hasSum_pow_div_nat_add_one_real hr.1 (hr.2.trans_lt cesaroBohrRadius_mem_Ioo.2)).tsum_eq]
    at h

/-- Endpoint-inclusive equality characterization in the sharp Cesàro--Bohr inequality: for
`f ∈ ℬ(Metric.ball 0 1)` and `r ∈ (0, cesaroBohrRadius]`,
`cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r))` holds if and only if `f` is a unimodular
constant on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit_of_mem_Ioc {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) cesaroBohrRadius) :
    cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r)) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1) := by
  have hr₁ : r < 1 := hr.2.trans_lt cesaroBohrRadius_mem_Ioo.2
  constructor
  · intro heq
    have ha_eq : ‖f 0‖ = 1 := by
      by_contra hne
      have ha_lt : ‖f 0‖ < 1 := lt_of_le_of_ne (hf.norm_le_one (mem_ball_self one_pos)) hne
      have hbound := cesaroMajorant_le_bound hf hr.1 hr₁
      have hslope := inv_sub_inv_mul_log_pos hr.1 hr₁
      obtain ⟨hrel, hdiff⟩ := cesaroLambda_identities (a := ‖f 0‖) hr.1 hr₁
      have hphi_nonneg : 0 ≤ cesaroBohrFn r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact cesaroBohrFn_cesaroBohrRadius.ge
        · exact (cesaroBohrFn_pos_of_mem_Ioo ⟨hr.1, hlt⟩).le
      have hlambda1 : (2 : ℝ) / (1 - r) - 3 / r * Real.log (1 / (1 - r)) ≤ 0 := by
        rw [hrel]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hphi_nonneg)
          (mul_pos hr.1 (sub_pos.mpr hr₁)).le
      have hlambda_lt :
          (1 + ‖f 0‖) / (1 - r) - (2 + ‖f 0‖) / r * Real.log (1 / (1 - r)) < 0 := by
        linarith [mul_pos (sub_pos.mpr ha_lt) hslope]
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ha_lt) hlambda_lt]
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hmax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) 0 :=
      fun z hz ↦ (hf.norm_le_one hz).trans_eq ha_eq.symm
    exact ⟨f 0, ha_eq, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hf.differentiableOn h0_mem hmax⟩
  · rintro ⟨c, hc, hconst⟩
    have hcoeff := taylorCoeffZero_eq_of_eqOn_const hconst
    rw [cesaroMajorant_def, ← (hasSum_pow_div_nat_add_one_real hr.1 hr₁).tsum_eq]
    congr 1 with n
    have hsum_one : ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [hcoeff 0]; simp [hc]
      · intro k _ hk0; rw [hcoeff k]; simp [hk0]
      · simp
    rw [hsum_one, mul_one, inv_mul_eq_div]

/-- Equality characterization in the sharp Cesàro--Bohr inequality: for `f ∈ ℬ(Metric.ball 0 1)`
and `r ∈ (0, cesaroBohrRadius)`, `cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r))` holds if and
only if `f` is a unimodular constant on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) cesaroBohrRadius) :
    cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r)) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1) :=
  hf.cesaroMajorant_eq_iff_const_unit_of_mem_Ioc ⟨hr.1, hr.2.le⟩

/-- Sharpness of `PaperLib.Complex.cesaroBohrRadius`: for every radius
`r ∈ (cesaroBohrRadius, 1)`, there exists a real Möbius center `a ∈ (0, 1)` such that
`PaperLib.Complex.unitDiscMoebiusReal a` belongs to `ℬ(Metric.ball 0 1)` and
`r⁻¹ * Real.log (1 / (1 - r)) < cesaroMajorant (unitDiscMoebiusReal a) r`. -/
theorem exists_isBoundedAnalyticOn_unitDisc_inv_mul_log_lt_cesaroMajorant {r : ℝ}
    (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      IsBoundedAnalyticOn (Metric.ball 0 1) (unitDiscMoebiusReal a) ∧
        r⁻¹ * Real.log (1 / (1 - r)) < cesaroMajorant (unitDiscMoebiusReal a) r := by
  have hr0 : 0 < r := cesaroBohrRadius_mem_Ioo.1.trans hr.1
  have hlim_pos : 0 < -cesaroBohrFn r / (r * (1 - r)) :=
    div_pos (neg_pos.mpr (cesaroBohrFn_neg_of_mem_Ioo hr)) (mul_pos hr0 (sub_pos.mpr hr.2))
  have htend := tendsto_cesaroMajorant_unitDiscMoebiusReal_sub_div ⟨hr0, hr.2⟩
  have hcomb : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < (cesaroMajorant (unitDiscMoebiusReal a) r -
        r⁻¹ * Real.log (1 / (1 - r))) / (1 - a) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      htend.eventually (Ioi_mem_nhds hlim_pos)] with a ha hp
    exact ⟨ha, hp⟩
  obtain ⟨a, ha_mem, hpos⟩ := hcomb.exists
  have hnum_pos : 0 < cesaroMajorant (unitDiscMoebiusReal a) r - r⁻¹ * Real.log (1 / (1 - r)) :=
    (div_pos_iff_of_pos_right (sub_pos.mpr ha_mem.2)).mp hpos
  have habs : |a| < 1 := by rw [abs_of_pos ha_mem.1]; exact ha_mem.2
  exact ⟨a, ha_mem, isBoundedAnalyticOn_unitDiscMoebiusReal habs, sub_pos.mp hnum_pos⟩

end PaperLib.Complex
