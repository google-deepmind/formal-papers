module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Thorin–Bernstein Functions and the Strict Bernstein Hierarchy

This module formalizes Thorin's subclass $\mathcal{TBF}$ of complete Bernstein functions whose
derivatives on $(0, \infty)$ are Stieltjes functions, develops the analytic calculus of the Thorin
weight and Thorin transform, proves the three-way characterization and uniqueness of
Thorin–Bernstein representations, and establishes $\mathcal{TBF} \subsetneq \mathcal{CBF}
\subsetneq \mathcal{BF}$.

## Main declarations

* `TauCeti.thorinWeight`, `TauCeti.thorinTransform`, `TauCeti.RepresentsThorinBernstein`,
  `TauCeti.IsThorinBernsteinFunction`: the Thorin weight $w_{\mathrm{T}}(x) = \log(1 + x^{-1})$
  ($0$ at $x = 0$), the Thorin transform $\mathcal{T}(\mu, a, b)$, and the Thorin–Bernstein class.
* `TauCeti.stieltjesWeight_le_thorinWeight`,
  `TauCeti.integrable_stieltjesWeight_of_integrable_thorinWeight`,
  `TauCeti.min_mul_thorinWeight_le`, `TauCeti.le_max_mul_thorinWeight`,
  `TauCeti.integrable_ite_log_one_add_div_iff`, `TauCeti.integrable_log_one_add_div_iff`,
  `TauCeti.continuousOn_thorinTransform`, `TauCeti.contDiffOn_thorinTransform`,
  `TauCeti.hasDerivAt_thorinTransform`, `TauCeti.deriv_thorinTransform`,
  `TauCeti.representsStieltjes_deriv_thorinTransform`: kernel bounds and derivative calculus.
* `TauCeti.isThorinBernsteinFunction_tfae`,
  `TauCeti.isThorinBernsteinFunction_iff_isBernsteinFunction_and_isStieltjesFunction_deriv`,
  `TauCeti.isThorinBernsteinFunction_iff_exists_isCompleteBernsteinFunction_mul_deriv`,
  `TauCeti.RepresentsThorinBernstein.isCompleteBernsteinFunction`,
  `TauCeti.IsThorinBernsteinFunction.isCompleteBernsteinFunction`,
  `TauCeti.RepresentsThorinBernstein.unique`,
  `TauCeti.IsThorinBernsteinFunction.existsUnique_representsThorinBernstein`: characterization,
  inclusion $\mathcal{TBF} \subseteq \mathcal{CBF}$, and uniqueness of $(\mu, a, b)$.
* `TauCeti.RepresentsThorinBernstein.add`, `TauCeti.RepresentsThorinBernstein.smul`,
  `TauCeti.IsThorinBernsteinFunction.add`, `TauCeti.IsThorinBernsteinFunction.smul`,
  `TauCeti.representsThorinBernstein_log_one_add_mul`,
  `TauCeti.isThorinBernsteinFunction_log_one_add_mul`,
  `TauCeti.isCompleteBernsteinFunction_ite_div_one_add`,
  `TauCeti.not_isThorinBernsteinFunction_ite_div_one_add`,
  `TauCeti.isBernsteinFunction_ite_one_sub_exp_neg`,
  `TauCeti.not_isCompleteBernsteinFunction_ite_one_sub_exp_neg`: cone closure, logarithmic
  examples, and strictness witnesses for $\mathcal{TBF} \subsetneq \mathcal{CBF} \subsetneq
  \mathcal{BF}$.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti

/-! ### Thorin weight, Thorin transform, and Thorin–Bernstein functions -/

/-- The Thorin weight $w_{\mathrm{T}} \colon [0, \infty) \to \mathbb{R}$, equal to $0$ at $0$ and
$\log(1 + x^{-1})$ for $x > 0$. -/
def thorinWeight (x : ℝ≥0) : ℝ := if x = 0 then 0 else Real.log (1 + (x : ℝ)⁻¹)

/-- Definitional unfolding of `thorinWeight`. -/
theorem thorinWeight_def (x : ℝ≥0) :
    thorinWeight x = if x = 0 then 0 else Real.log (1 + (x : ℝ)⁻¹) := by rfl

/-- The Thorin weight vanishes at `0`. -/
@[simp, grind =] theorem thorinWeight_zero : thorinWeight 0 = 0 := by rw [thorinWeight_def]; simp

/-- For `x ≠ 0`, `thorinWeight x = Real.log (1 + (x : ℝ)⁻¹)`. -/
theorem thorinWeight_of_ne_zero {x : ℝ≥0} (hx : x ≠ 0) :
    thorinWeight x = Real.log (1 + (x : ℝ)⁻¹) := by rw [thorinWeight_def]; simp [hx]

/-- For `0 < x`, `thorinWeight x = Real.log (1 + (x : ℝ)⁻¹)`. -/
theorem thorinWeight_of_pos {x : ℝ≥0} (hx : 0 < x) :
    thorinWeight x = Real.log (1 + (x : ℝ)⁻¹) := thorinWeight_of_ne_zero hx.ne'

/-- The Thorin weight is Borel-measurable on `ℝ≥0`. -/
@[fun_prop]
theorem measurable_thorinWeight : Measurable thorinWeight := by
  rw [funext thorinWeight_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The Thorin weight is everywhere nonnegative on `ℝ≥0`. -/
theorem thorinWeight_nonneg (x : ℝ≥0) : 0 ≤ thorinWeight x := by
  rw [thorinWeight_def]; split_ifs with hx
  · exact le_rfl
  · exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (x : ℝ)⁻¹ by positivity])

/-- The Thorin weight is strictly positive on `(0, ∞)`. -/
theorem thorinWeight_pos {x : ℝ≥0} (hx : 0 < x) : 0 < thorinWeight x := by
  rw [thorinWeight_of_pos hx]
  exact Real.log_pos (by linarith [inv_pos.mpr (NNReal.coe_pos.mpr hx)])

/-- The Thorin transform
$\mathcal{T}(\mu, a, b)(t) = a + b t + \int_{[0, \infty)} \log(1 + t / x) \, \mathrm{d}\mu(x)$,
with the integrand explicitly set to $0$ at $x = 0$ so division by zero is never used. -/
def thorinTransform (μ : Measure ℝ≥0) (a b : ℝ≥0) (t : ℝ) : ℝ :=
  (a : ℝ) + (b : ℝ) * t + ∫ x : ℝ≥0, (if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) ∂μ

/-- Definitional unfolding of `thorinTransform`. -/
theorem thorinTransform_def (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    thorinTransform μ a b = fun t : ℝ ↦ (a : ℝ) + (b : ℝ) * t +
      ∫ x : ℝ≥0, (if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) ∂μ := by rfl

/-- Pointwise evaluation formula for `thorinTransform μ a b` at `t : ℝ`. -/
@[simp, grind =] theorem thorinTransform_apply (μ : Measure ℝ≥0) (a b : ℝ≥0) (t : ℝ) :
    thorinTransform μ a b t = (a : ℝ) + (b : ℝ) * t +
      ∫ x : ℝ≥0, (if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) ∂μ := by rfl

/-- At `t = 0`, the Thorin transform evaluates to `a`. -/
theorem thorinTransform_zero (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    thorinTransform μ a b 0 = (a : ℝ) := by simp

/-- Against the zero measure, the Thorin transform is the affine map `t ↦ a + b t`. -/
theorem thorinTransform_zero_measure (a b : ℝ≥0) (t : ℝ) :
    thorinTransform 0 a b t = (a : ℝ) + (b : ℝ) * t := by simp

/-- A triple `(μ, a, b)` represents `f : ℝ → ℝ` as a Thorin–Bernstein function if `μ {0} = 0`,
`thorinWeight` is `μ`-integrable, and `f` agrees with `thorinTransform μ a b` on `[0, ∞)`. -/
def RepresentsThorinBernstein (μ : Measure ℝ≥0) (a b : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  μ {0} = 0 ∧ Integrable thorinWeight μ ∧ EqOn f (thorinTransform μ a b) (Ici 0)

/-- Definitional unfolding of `RepresentsThorinBernstein`. -/
theorem representsThorinBernstein_def (μ : Measure ℝ≥0) (a b : ℝ≥0) (f : ℝ → ℝ) :
    RepresentsThorinBernstein μ a b f =
      (μ {0} = 0 ∧ Integrable thorinWeight μ ∧ EqOn f (thorinTransform μ a b) (Ici 0)) := by rfl

/-- Characterization of `RepresentsThorinBernstein μ a b f` by vanishing mass at `0`,
`μ`-integrability of `thorinWeight`, and agreement with `thorinTransform μ a b` on `[0, ∞)`. -/
@[simp, grind =] theorem representsThorinBernstein_iff {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ} :
    RepresentsThorinBernstein μ a b f ↔
      μ {0} = 0 ∧ Integrable thorinWeight μ ∧ EqOn f (thorinTransform μ a b) (Ici 0) := by rfl

namespace RepresentsThorinBernstein
variable {μ ν : Measure ℝ≥0} {a b c d : ℝ≥0} {f g : ℝ → ℝ}

/-- A Thorin–Bernstein representing measure has no atom at zero. -/
lemma measure_singleton_zero (h : RepresentsThorinBernstein μ a b f) : μ {0} = 0 := h.1

/-- A Thorin–Bernstein representing measure integrates `thorinWeight`. -/
lemma integrable_weight (h : RepresentsThorinBernstein μ a b f) : Integrable thorinWeight μ :=
  h.2.1

/-- Pointwise evaluation of a Thorin–Bernstein representation on `[0, ∞)`. -/
lemma eq_thorinTransform (h : RepresentsThorinBernstein μ a b f) {t : ℝ} (ht : 0 ≤ t) :
    f t = thorinTransform μ a b t := h.2.2 ht

/-- Value at `0` of a represented Thorin–Bernstein function. -/
lemma apply_zero (h : RepresentsThorinBernstein μ a b f) : f 0 = (a : ℝ) := by
  rw [h.eq_thorinTransform le_rfl, thorinTransform_zero]

/-- A Thorin–Bernstein representation depends only on values on `[0, ∞)`. -/
lemma congr (h : RepresentsThorinBernstein μ a b f) (hgf : EqOn g f (Ici 0)) :
    RepresentsThorinBernstein μ a b g :=
  ⟨h.measure_singleton_zero, h.integrable_weight, hgf.trans h.2.2⟩

end RepresentsThorinBernstein

/-- Normalized measure data with integrable Thorin weight represent their own Thorin transform. -/
theorem representsThorinBernstein_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) :
    RepresentsThorinBernstein μ a b (thorinTransform μ a b) := ⟨hzero, hμ, eqOn_refl _ _⟩

/-- A function `f : ℝ → ℝ` is a Thorin–Bernstein function (`f ∈ 𝒯ℬℱ`) if it admits a
Thorin–Bernstein representation `(μ, a, b)` on `[0, ∞)`. -/
def IsThorinBernsteinFunction (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsThorinBernstein μ a b f

/-- Definitional unfolding of `IsThorinBernsteinFunction`. -/
theorem isThorinBernsteinFunction_def (f : ℝ → ℝ) :
    IsThorinBernsteinFunction f =
      (∃ a b : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsThorinBernstein μ a b f) := by rfl

/-- Characterization of `IsThorinBernsteinFunction f` by the existence of a representing triple
`(μ, a, b)`. -/
@[simp, grind =] theorem isThorinBernsteinFunction_iff {f : ℝ → ℝ} :
    IsThorinBernsteinFunction f ↔
      ∃ a b : ℝ≥0, ∃ μ : Measure ℝ≥0, RepresentsThorinBernstein μ a b f := by rfl

/-- Being a Thorin–Bernstein function depends only on values on `[0, ∞)`. -/
theorem IsThorinBernsteinFunction.congr {f g : ℝ → ℝ} (hf : IsThorinBernsteinFunction f)
    (hgf : EqOn g f (Ici 0)) : IsThorinBernsteinFunction g := by
  obtain ⟨a, b, μ, hμ⟩ := hf; exact ⟨a, b, μ, hμ.congr hgf⟩

/-! ### Thorin kernel bounds and derivative identity -/

private def thorinKernel (t : ℝ) (x : ℝ≥0) : ℝ :=
  if x = 0 then 0 else Real.log (1 + t / (x : ℝ))

private lemma measurable_thorinKernel (t : ℝ) : Measurable (thorinKernel t) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma thorinKernel_one : thorinKernel 1 = thorinWeight := by
  funext x; simp only [thorinKernel, thorinWeight_def, one_div]

private lemma thorinKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0) : 0 ≤ thorinKernel t x := by
  dsimp only [thorinKernel]; split_ifs with hx
  · exact le_rfl
  · exact Real.log_nonneg (by linarith [div_nonneg ht x.coe_nonneg])

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u) (hnn : ∀ u : ℝ, 0 < u → 0 ≤ g' u) :
    MonotoneOn g (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg ?_ fun u hu ↦ ?_
  · rw [interior_Ici]; exact fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hu; rw [(hd u hu).deriv]; exact hnn u hu

/-- The standard Stieltjes weight `(1 + x)⁻¹` is strictly positive on `ℝ≥0`. -/
theorem stieltjesWeight_pos (x : ℝ≥0) : 0 < stieltjesWeight x := by
  rw [stieltjesWeight_apply]; positivity

/-- For every `x > 0`, `0 < (1 + x)⁻¹` and `(1 + x)⁻¹ ≤ log (1 + x⁻¹)`. -/
theorem inv_one_add_le_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    0 < (1 + x)⁻¹ ∧ (1 + x)⁻¹ ≤ Real.log (1 + x⁻¹) := by
  have hv : 0 < 1 + x⁻¹ := by positivity
  have hexp : -Real.log (1 + x⁻¹) + 1 ≤ (1 + x⁻¹)⁻¹ := by
    simpa [Real.exp_neg, Real.exp_log hv] using Real.add_one_le_exp (-Real.log (1 + x⁻¹))
  have halg : 1 - (1 + x⁻¹)⁻¹ = (1 + x)⁻¹ := by field_simp [hx.ne']; ring
  exact ⟨by positivity, by linarith⟩

/-- On `(0, ∞)`, the Stieltjes weight is bounded above by the Thorin weight. -/
theorem stieltjesWeight_le_thorinWeight {x : ℝ≥0} (hx : 0 < x) :
    stieltjesWeight x ≤ thorinWeight x := by
  rw [stieltjesWeight_apply, thorinWeight_of_pos hx]
  exact (inv_one_add_le_log_one_add_inv (NNReal.coe_pos.mpr hx)).2

/-- If `μ {0} = 0` and `thorinWeight` is `μ`-integrable, then `stieltjesWeight` is integrable. -/
theorem integrable_stieltjesWeight_of_integrable_thorinWeight {μ : Measure ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) : Integrable stieltjesWeight μ := by
  have hae : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.mpr (by simpa using hzero)
  refine hμ.mono' measurable_stieltjesWeight.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (stieltjesWeight_pos x).le]
  exact stieltjesWeight_le_thorinWeight (pos_iff_ne_zero.mpr hx)

private lemma mul_log_one_add_le {c y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : 0 ≤ y) :
    c * Real.log (1 + y) ≤ Real.log (1 + c * y) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + c * u) - c * Real.log (1 + u)
  have hcont : ContinuousOn g (Ici 0) :=
    (ContinuousOn.log (by fun_prop) fun u (hu : 0 ≤ u) ↦ by positivity).sub
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun u (hu : 0 ≤ u) ↦ by linarith))
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg hcont
    (g' := fun u ↦ c * (1 - c) * u / ((1 + c * u) * (1 + u)))
    (fun u hu ↦ by
      have hcu : 0 < 1 + c * u := by positivity
      have h1u : 0 < 1 + u := by positivity
      have hd1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + c * v)) (c / (1 + c * u)) u :=
        (((hasDerivAt_id' u).const_mul c).const_add 1).log hcu.ne' |>.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun v : ℝ ↦ c * Real.log (1 + v)) (c / (1 + u)) u :=
        ((((hasDerivAt_id' u).const_add 1).log h1u.ne').const_mul c).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (by field_simp [hcu.ne', h1u.ne']; ring))
    (fun u hu ↦ by have : 0 ≤ 1 - c := sub_nonneg.mpr hc1; positivity)
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp only [g, mul_zero, add_zero, Real.log_one, sub_self] at hle; linarith

/-- Pointwise bounds `min 1 t * log (1 + x⁻¹) ≤ log (1 + t / x) ≤ max 1 t * log (1 + x⁻¹)`. -/
theorem min_mul_log_one_add_inv_le_and_le_max {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    min 1 t * Real.log (1 + x⁻¹) ≤ Real.log (1 + t / x) ∧
      Real.log (1 + t / x) ≤ max 1 t * Real.log (1 + x⁻¹) := by
  have hu : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  rw [div_eq_mul_inv]
  rcases le_total t 1 with ht1 | h1t
  · rw [min_eq_right ht1, max_eq_left ht1, one_mul]
    exact ⟨mul_log_one_add_le ht.le ht1 hu, Real.log_le_log (by positivity) (by nlinarith)⟩
  · rw [min_eq_left h1t, max_eq_right h1t, one_mul]
    refine ⟨Real.log_le_log (by positivity) (by nlinarith), ?_⟩
    have hconc := mul_log_one_add_le (inv_nonneg.mpr ht.le) (inv_le_one_of_one_le₀ h1t)
      (mul_nonneg ht.le hu)
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hconc
    have hmul_t := mul_le_mul_of_nonneg_left hconc ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul_t

/-- Lower kernel bound `min 1 t * thorinWeight x ≤ (if x = 0 then 0 else log (1 + t / x))`. -/
theorem min_mul_thorinWeight_le {t : ℝ} (ht : 0 < t) (x : ℝ≥0) :
    min 1 t * thorinWeight x ≤ if x = 0 then 0 else Real.log (1 + t / (x : ℝ)) := by
  split_ifs with hx
  · simp [hx]
  · rw [thorinWeight_of_ne_zero hx]
    exact (min_mul_log_one_add_inv_le_and_le_max ht (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx))).1

/-- Upper kernel bound `(if x = 0 then 0 else log (1 + t / x)) ≤ max 1 t * thorinWeight x`. -/
theorem le_max_mul_thorinWeight {t : ℝ} (ht : 0 < t) (x : ℝ≥0) :
    (if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) ≤ max 1 t * thorinWeight x := by
  split_ifs with hx
  · simp [hx]
  · rw [thorinWeight_of_ne_zero hx]
    exact (min_mul_log_one_add_inv_le_and_le_max ht (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx))).2

/-- For `t > 0`, `x ↦ if x = 0 then 0 else log (1 + t / x)` is `μ`-integrable iff `thorinWeight`
is `μ`-integrable. -/
theorem integrable_ite_log_one_add_div_iff {μ : Measure ℝ≥0} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 ↦ if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) μ ↔
      Integrable thorinWeight μ := by
  refine ⟨fun h ↦ (h.const_mul (min 1 t)⁻¹).mono' measurable_thorinWeight.aestronglyMeasurable
    (.of_forall fun x ↦ ?_), fun hμ ↦ (hμ.const_mul (max 1 t)).mono'
    (measurable_thorinKernel t).aestronglyMeasurable (.of_forall fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (thorinWeight_nonneg x), le_inv_mul_iff₀ (lt_min zero_lt_one ht)]
    exact min_mul_thorinWeight_le ht x
  · have hnn : 0 ≤ (if x = 0 then 0 else Real.log (1 + t / (x : ℝ))) := thorinKernel_nonneg ht.le x
    rw [Real.norm_of_nonneg hnn]; exact le_max_mul_thorinWeight ht x

/-- Under `μ {0} = 0` and `t > 0`, `x ↦ log (1 + t / x)` is `μ`-integrable iff `thorinWeight` is. -/
theorem integrable_log_one_add_div_iff {μ : Measure ℝ≥0} (hzero : μ {0} = 0)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 ↦ Real.log (1 + t / (x : ℝ))) μ ↔ Integrable thorinWeight μ := by
  have hae_ne : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.mpr (by simpa using hzero)
  have hae : (fun x : ℝ≥0 ↦ Real.log (1 + t / (x : ℝ))) =ᵐ[μ]
      fun x : ℝ≥0 ↦ if x = 0 then 0 else Real.log (1 + t / (x : ℝ)) := by
    filter_upwards [hae_ne] with x hx; simp [hx]
  rw [integrable_congr hae, integrable_ite_log_one_add_div_iff ht]

private lemma hasDerivAt_thorinKernel {u : ℝ} (hu : 0 < u) (x : ℝ≥0) :
    HasDerivAt (fun v : ℝ ↦ thorinKernel v x) (if x = 0 then 0 else (u + (x : ℝ))⁻¹) u := by
  dsimp only [thorinKernel]; split_ifs with hx
  · exact hasDerivAt_const u 0
  · have hxpos : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
    have harg : 0 < 1 + u / (x : ℝ) := by positivity
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v / (x : ℝ)) (x : ℝ)⁻¹ u :=
      (((hasDerivAt_id' u).div_const (x : ℝ)).const_add 1).congr_deriv (by simp [one_div])
    have hux : u + (x : ℝ) ≠ 0 := by positivity
    exact (hlin.log harg.ne').congr_deriv (by field_simp [hxpos.ne', hux]; ring)

/-- Under `μ {0} = 0` and `Integrable thorinWeight μ`, `thorinTransform μ a b` has derivative
`b + ∫ x, (t + x)⁻¹ ∂μ` at every `t > 0`. -/
theorem hasDerivAt_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (thorinTransform μ a b) ((b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) t := by
  have hst := integrable_stieltjesWeight_of_integrable_thorinWeight hzero hμ
  let r := t / 2
  have hr : 0 < r := half_pos ht
  let F' : ℝ → ℝ≥0 → ℝ := fun u x ↦ if x = 0 then 0 else (u + (x : ℝ))⁻¹
  have hF'_meas : ∀ u, Measurable (F' u) := fun u ↦
    Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := thorinKernel) (F' := F')
    (bound := fun x : ℝ≥0 ↦ (r + (x : ℝ))⁻¹) (μ := μ) (isOpen_Ioi.mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun u ↦ (measurable_thorinKernel u).aestronglyMeasurable)
    ((integrable_ite_log_one_add_div_iff ht).mpr hμ) (hF'_meas t).aestronglyMeasurable
    (.of_forall fun x u (hu : r < u) ↦ ?_) (integrable_inv_add hst hr)
    (.of_forall fun x u (hu : r < u) ↦ hasDerivAt_thorinKernel (hr.trans hu) x)
  · have hae_ne : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.mpr (by simpa using hzero)
    have hint_eq : ∫ x : ℝ≥0, F' t x ∂μ = ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := by
      refine integral_congr_ae ?_; filter_upwards [hae_ne] with x hx; simp [F', hx]
    have hlin : HasDerivAt (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) (b : ℝ) t := by
      simpa using ((hasDerivAt_id' t).const_mul (b : ℝ)).const_add (a : ℝ)
    exact (hlin.add (key.2.congr_deriv hint_eq)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (thorinTransform_apply μ a b u).symm)
  · dsimp only [F']; split_ifs with hx
    · simpa using inv_nonneg.mpr (add_nonneg hr.le x.coe_nonneg)
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (hr.trans hu).le x.coe_nonneg))]
      exact inv_anti₀ (add_pos_of_pos_of_nonneg hr x.coe_nonneg) (by linarith)

/-- Derivative formula for `thorinTransform μ a b` at `t > 0`. -/
theorem deriv_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) {t : ℝ} (ht : 0 < t) :
    deriv (thorinTransform μ a b) t = (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ :=
  (hasDerivAt_thorinTransform hzero hμ ht).deriv

/-- Under `μ {0} = 0` and `Integrable thorinWeight μ`, `deriv (thorinTransform μ a b)` is
represented as a Stieltjes function by `(μ, 0, b)`. -/
theorem representsStieltjes_deriv_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) :
    RepresentsStieltjes μ 0 b (deriv (thorinTransform μ a b)) := by
  rw [representsStieltjes_iff]
  refine ⟨hzero, integrable_stieltjesWeight_of_integrable_thorinWeight hzero hμ, fun t ht ↦ ?_⟩
  rw [deriv_thorinTransform hzero hμ ht]; simp

/-- Smoothness (`C^∞`) of `thorinTransform μ a b` on `(0, ∞)`. -/
theorem contDiffOn_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) :
    ContDiffOn ℝ ∞ (thorinTransform μ a b) (Ioi 0) :=
  (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun _ ht ↦ (hasDerivAt_thorinTransform hzero hμ ht).differentiableAt.differentiableWithinAt,
      (representsStieltjes_deriv_thorinTransform hzero hμ).isCompletelyMonotoneOnIoi.contDiffOn⟩

/-- Continuity of `thorinTransform μ a b` on `[0, ∞)`. -/
theorem continuousOn_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) :
    ContinuousOn (thorinTransform μ a b) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | htpos
  · have hcont_int : ContinuousWithinAt
        (fun u : ℝ ↦ ∫ x : ℝ≥0, thorinKernel u x ∂μ) (Ici 0) 0 := by
      refine continuousWithinAt_of_dominated (μ := μ) (bound := thorinWeight)
        (Eventually.of_forall fun u ↦ (measurable_thorinKernel u).aestronglyMeasurable) ?_ hμ ?_
      · filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with u (hu : 0 ≤ u) hu1
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (thorinKernel_nonneg hu x)]; dsimp only [thorinKernel]
        rcases hu.eq_or_lt with rfl | hupos
        · simp [thorinWeight_nonneg x]
        · simpa [max_eq_left hu1.le] using le_max_mul_thorinWeight hupos x
      · refine Eventually.of_forall fun x ↦ ?_
        dsimp only [thorinKernel]; split_ifs with hx
        · exact continuousWithinAt_const
        · exact ((continuousAt_const.add
            (continuousAt_id.div_const (x : ℝ))).log (by simp)).continuousWithinAt
    have hlin : ContinuousWithinAt (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) (Ici 0) 0 := by fun_prop
    exact (hlin.add hcont_int).congr (fun u _ ↦ thorinTransform_apply μ a b u)
      (thorinTransform_apply μ a b 0)
  · exact ((contDiffOn_thorinTransform hzero hμ).contDiffAt
      (isOpen_Ioi.mem_nhds htpos)).continuousAt.continuousWithinAt

/-- If `(μ, a, b)` represents `f` as Thorin–Bernstein, `(μ, 0, b)` represents `deriv f`. -/
theorem RepresentsThorinBernstein.representsStieltjes_deriv {μ : Measure ℝ≥0} {a b : ℝ≥0}
    {f : ℝ → ℝ} (h : RepresentsThorinBernstein μ a b f) : RepresentsStieltjes μ 0 b (deriv f) :=
  (representsStieltjes_deriv_thorinTransform (a := a)
    h.measure_singleton_zero h.integrable_weight).congr fun _ ht ↦
    ((h.2.2.mono Ioi_subset_Ici_self).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)).deriv_eq

/-! ### Characterization, inclusion in `𝒞ℬℱ`, and uniqueness -/

/-- Under `μ {0} = 0` and `Integrable thorinWeight μ`, `thorinTransform μ a b` is Bernstein. -/
theorem isBernsteinFunction_thorinTransform {μ : Measure ℝ≥0} {a b : ℝ≥0}
    (hzero : μ {0} = 0) (hμ : Integrable thorinWeight μ) :
    IsBernsteinFunction (thorinTransform μ a b) :=
  isBernsteinFunction_iff.mpr ⟨continuousOn_thorinTransform hzero hμ,
    contDiffOn_thorinTransform hzero hμ, fun t ht ↦ by
      rw [thorinTransform_apply]
      exact add_nonneg (add_nonneg a.coe_nonneg (mul_nonneg b.coe_nonneg ht))
        (integral_nonneg (thorinKernel_nonneg ht)),
    (representsStieltjes_deriv_thorinTransform hzero hμ).isCompletelyMonotoneOnIoi⟩

/-- A function admitting a Thorin–Bernstein representation is a Bernstein function. -/
theorem RepresentsThorinBernstein.isBernsteinFunction {μ : Measure ℝ≥0} {a b : ℝ≥0}
    {f : ℝ → ℝ} (h : RepresentsThorinBernstein μ a b f) : IsBernsteinFunction f :=
  (isBernsteinFunction_thorinTransform (a := a) (b := b)
    h.measure_singleton_zero h.integrable_weight).congr h.2.2

/-- Every Thorin–Bernstein function is a Bernstein function. -/
@[grind =>]
theorem IsThorinBernsteinFunction.isBernsteinFunction {f : ℝ → ℝ}
    (hf : IsThorinBernsteinFunction f) : IsBernsteinFunction f := by
  obtain ⟨a, b, μ, hμ⟩ := hf; exact hμ.isBernsteinFunction

/-- The derivative of every Thorin–Bernstein function is a Stieltjes function. -/
theorem IsThorinBernsteinFunction.isStieltjesFunction_deriv {f : ℝ → ℝ}
    (hf : IsThorinBernsteinFunction f) : IsStieltjesFunction (deriv f) := by
  obtain ⟨a, b, μ, hμ⟩ := hf
  exact isStieltjesFunction_iff.mpr ⟨0, b, μ, hμ.representsStieltjes_deriv⟩

private def complexThorinKernel (z : ℂ) (x : ℝ≥0) : ℂ :=
  if x = 0 then 0 else Complex.log (1 + z / ((x : ℝ) : ℂ))

private lemma measurable_complexThorinKernel (z : ℂ) : Measurable (complexThorinKernel z) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.measurable_log.comp (by fun_prop))

private lemma integrable_complexThorinKernel {μ : Measure ℝ≥0} (hμ : Integrable thorinWeight μ)
    {z : ℂ} (hz : z ∈ slitPlane) : Integrable (complexThorinKernel z) μ := by
  obtain ⟨c, hc, hball⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hcz : ∀ x : ℝ≥0, c * (1 + (x : ℝ)) ≤ ‖z + ((x : ℝ) : ℂ)‖ :=
    fun x ↦ hball z (Metric.mem_ball_self hc) x
  let R : ℝ := max 1 (2 * ‖z‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hlogR_pos : 0 < Real.log (1 + R⁻¹) := Real.log_pos (by linarith [inv_pos.mpr hR_pos])
  let K : ℝ := |Real.log c| + Real.log R + Real.pi
  let M : ℝ := max (3 * ‖z‖) (K / Real.log (1 + R⁻¹) + 1)
  refine (hμ.const_mul M).mono' (measurable_complexThorinKernel z).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  dsimp only [complexThorinKernel]; split_ifs with hx
  · simp [hx]
  have hxpos : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  have htw_pos : 0 < thorinWeight x := thorinWeight_pos (pos_iff_ne_zero.mpr hx)
  rcases le_or_gt R (x : ℝ) with hxR | hxR
  · have hx1 : 1 ≤ (x : ℝ) := hR1.trans hxR
    have hx2z : 2 * ‖z‖ ≤ (x : ℝ) := (le_max_right 1 (2 * ‖z‖)).trans hxR
    have hw_norm : ‖z / ((x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le, div_le_iff₀ hxpos]; linarith
    have hlog_le : ‖Complex.log (1 + z / ((x : ℝ) : ℂ))‖ ≤ 3 / 2 * (‖z‖ * (x : ℝ)⁻¹) := by
      simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le, div_eq_mul_inv] using
        Complex.norm_log_one_add_half_le_self hw_norm
    have h12 : (x : ℝ)⁻¹ ≤ 2 * stieltjesWeight x := by
      rw [stieltjesWeight_apply, inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ hxpos (by positivity)]; linarith
    have hinv_le : (x : ℝ)⁻¹ ≤ 2 * thorinWeight x := h12.trans (mul_le_mul_of_nonneg_left
      (stieltjesWeight_le_thorinWeight (pos_iff_ne_zero.mpr hx)) zero_le_two)
    calc ‖Complex.log (1 + z / ((x : ℝ) : ℂ))‖
        ≤ 3 / 2 * (‖z‖ * (2 * thorinWeight x)) := hlog_le.trans (by gcongr)
      _ = 3 * ‖z‖ * thorinWeight x := by ring
      _ ≤ M * thorinWeight x := mul_le_mul_of_nonneg_right (le_max_left _ _) htw_pos.le
  · have htw_R : Real.log (1 + R⁻¹) ≤ thorinWeight x := by
      rw [thorinWeight_of_ne_zero hx]; exact Real.log_le_log (by positivity) (by gcongr)
    have hw_eq : 1 + z / ((x : ℝ) : ℂ) = (z + ((x : ℝ) : ℂ)) / ((x : ℝ) : ℂ) := by
      have hxc : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'; field_simp; ring
    have hw_lower : c ≤ ‖1 + z / ((x : ℝ) : ℂ)‖ := by
      rw [hw_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le, le_div_iff₀ hxpos]
      nlinarith [hcz x]
    have hw_upper : ‖1 + z / ((x : ℝ) : ℂ)‖ ≤ R * (1 + (x : ℝ)⁻¹) := by
      have htri : ‖1 + z / ((x : ℝ) : ℂ)‖ ≤ 1 + ‖z‖ * (x : ℝ)⁻¹ := by
        simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hxpos.le, div_eq_mul_inv] using
          norm_add_le (1 : ℂ) (z / ((x : ℝ) : ℂ))
      have hzR : ‖z‖ ≤ R := by linarith [le_max_right 1 (2 * ‖z‖), norm_nonneg z]
      nlinarith [inv_pos.mpr hxpos]
    have hlog_re_abs : |Real.log ‖1 + z / ((x : ℝ) : ℂ)‖| ≤
        |Real.log c| + Real.log R + thorinWeight x := by
      rw [abs_le]
      have hlo := Real.log_le_log hc hw_lower
      have hhi : Real.log ‖1 + z / ((x : ℝ) : ℂ)‖ ≤ Real.log R + thorinWeight x := by
        rw [thorinWeight_of_ne_zero hx, ← Real.log_mul hR_pos.ne' (by positivity)]
        exact Real.log_le_log (hc.trans_le hw_lower) hw_upper
      exact ⟨by linarith [neg_abs_le (Real.log c), Real.log_nonneg hR1, htw_pos],
        by linarith [abs_nonneg (Real.log c)]⟩
    have hnorm_log : ‖Complex.log (1 + z / ((x : ℝ) : ℂ))‖ ≤ K + thorinWeight x := by
      have hre_im := Complex.norm_le_abs_re_add_abs_im (Complex.log (1 + z / ((x : ℝ) : ℂ)))
      rw [Complex.log_re, Complex.log_im] at hre_im
      dsimp only [K]; linarith [Complex.abs_arg_le_pi (1 + z / ((x : ℝ) : ℂ))]
    have hK_nn : 0 ≤ K := by
      dsimp [K]; linarith [abs_nonneg (Real.log c), Real.log_nonneg hR1, Real.pi_pos]
    have hK_le : K ≤ K / Real.log (1 + R⁻¹) * thorinWeight x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogR_pos]
      exact mul_le_mul_of_nonneg_left htw_R hK_nn
    exact (by linarith : ‖Complex.log (1 + z / ((x : ℝ) : ℂ))‖ ≤
      (K / Real.log (1 + R⁻¹) + 1) * thorinWeight x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) htw_pos.le)

private lemma hasDerivAt_complexThorinIntegral {μ : Measure ℝ≥0} (hzero : μ {0} = 0)
    (hμ : Integrable thorinWeight μ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ ∫ x : ℝ≥0, complexThorinKernel w x ∂μ)
      (∫ x : ℝ≥0, (if x = 0 then (0 : ℂ) else (z + ((x : ℝ) : ℂ))⁻¹) ∂μ) z := by
  have hst := integrable_stieltjesWeight_of_integrable_thorinWeight hzero hμ
  obtain ⟨c, hc, hball⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  have hsub : Metric.ball z c ⊆ slitPlane := fun w hw ↦ by
    by_contra hns; rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hns
    have hw_eq : w + (((-w.re).toNNReal : ℝ) : ℂ) = 0 := by
      apply Complex.ext <;> simp [Real.coe_toNNReal (-w.re) (by linarith [hns.1]), hns.2]
    have hle := hball w hw (-w.re).toNNReal; rw [hw_eq, norm_zero] at hle
    linarith [show 0 < c * (1 + ((-w.re).toNNReal : ℝ)) by positivity]
  let F' : ℂ → ℝ≥0 → ℂ := fun w x ↦ if x = 0 then 0 else (w + ((x : ℝ) : ℂ))⁻¹
  have hF'_meas : ∀ w, Measurable (F' w) := fun w ↦
    Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := complexThorinKernel) (F' := F') (bound := fun x : ℝ≥0 ↦ c⁻¹ * stieltjesWeight x)
    (μ := μ) (Metric.ball_mem_nhds z hc)
    (Eventually.of_forall fun w ↦ (measurable_complexThorinKernel w).aestronglyMeasurable)
    (integrable_complexThorinKernel hμ hz) (hF'_meas z).aestronglyMeasurable
    (.of_forall fun x w hw ↦ ?_) (hst.const_mul c⁻¹) (.of_forall fun x w hw ↦ ?_)).2
  · dsimp only [F']; split_ifs with hx
    · simpa using mul_nonneg (inv_nonneg.mpr hc.le) (stieltjesWeight_pos x).le
    · rw [norm_inv, stieltjesWeight_apply, ← mul_inv]
      exact inv_anti₀ (by positivity) (hball w hw x)
  · dsimp only [complexThorinKernel, F']; split_ifs with hx
    · exact hasDerivAt_const w 0
    · have hxpos : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
      have hxc : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      have harg_eq : 1 + w / ((x : ℝ) : ℂ) = (w + ((x : ℝ) : ℂ)) / ((x : ℝ) : ℂ) := by
        field_simp; ring
      have harg_slit : 1 + w / ((x : ℝ) : ℂ) ∈ slitPlane := by
        rw [harg_eq, add_comm]
        exact div_ofReal_mem_slitPlane (ofReal_add_mem_slitPlane (hsub hw) hxpos.le) hxpos
      have hlin : HasDerivAt (fun v : ℂ ↦ 1 + v / ((x : ℝ) : ℂ)) (((x : ℝ) : ℂ)⁻¹) w :=
        (((hasDerivAt_id' w).div_const ((x : ℝ) : ℂ)).const_add 1).congr_deriv
          (by simp [one_div])
      have hwx : w + ((x : ℝ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hball w hw x))
      refine (hlin.clog harg_slit).congr_deriv ?_
      rw [harg_eq, div_eq_iff (div_ne_zero hwx hxc), ← mul_div_assoc,
        inv_mul_cancel₀ hwx, one_div]

/-- Every function admitting a Thorin–Bernstein representation is complete Bernstein. -/
theorem RepresentsThorinBernstein.isCompleteBernsteinFunction {μ : Measure ℝ≥0} {a b : ℝ≥0}
    {f : ℝ → ℝ} (h : RepresentsThorinBernstein μ a b f) : IsCompleteBernsteinFunction f := by
  have hbf := h.isBernsteinFunction
  rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  let F : ℂ → ℂ := fun z ↦
    ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * z + ∫ x : ℝ≥0, complexThorinKernel z x ∂μ
  have hdiff : DifferentiableOn ℂ F slitPlane := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * w)
        ((b : ℝ) : ℂ) z := by
      simpa using ((hasDerivAt_id' z).const_mul ((b : ℝ) : ℂ)).const_add ((a : ℝ) : ℂ)
    exact (hlin.add (hasDerivAt_complexThorinIntegral
      h.measure_singleton_zero h.integrable_weight hz)).differentiableAt.differentiableWithinAt
  refine ⟨hbf.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl),
    fun t ht ↦ hbf.nonneg ht.le, F, hdiff.analyticOnNhd isOpen_slitPlane,
    fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · rw [h.eq_thorinTransform ht.le, thorinTransform_apply]
    have hker : ∀ x : ℝ≥0, complexThorinKernel (t : ℂ) x =
        Complex.ofRealCLM (thorinKernel t x) := fun x ↦ by
      dsimp only [complexThorinKernel, thorinKernel]; split_ifs with hx
      · simp
      · have hpos : 0 ≤ 1 + t / (x : ℝ) := by positivity
        simpa [Complex.ofReal_add, Complex.ofReal_div] using (Complex.ofReal_log hpos).symm
    have hint_k : Integrable (thorinKernel t) μ :=
      (integrable_ite_log_one_add_div_iff ht).mpr h.integrable_weight
    dsimp only [F]; simp_rw [hker]
    rw [Complex.ofRealCLM.integral_comp_comm hint_k]; simp [thorinKernel]
  · have hzim : 0 < z.im := hz
    have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hzim.ne')
    have him_int : (∫ x : ℝ≥0, complexThorinKernel z x ∂μ).im =
        ∫ x : ℝ≥0, (complexThorinKernel z x).im ∂μ :=
      (Complex.imCLM.integral_comp_comm
        (integrable_complexThorinKernel h.integrable_weight hz_slit)).symm
    have hker_im : ∀ x : ℝ≥0, 0 ≤ (complexThorinKernel z x).im := fun x ↦ by
      dsimp only [complexThorinKernel]; split_ifs with hx
      · simp
      · rw [Complex.log_im, Complex.arg_nonneg_iff]
        have hxpos : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.div_ofReal_im]
        exact div_nonneg hzim.le hxpos.le
    dsimp only [F]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, him_int]
    exact add_nonneg (mul_nonneg b.coe_nonneg hzim.le) (integral_nonneg hker_im)

/-- Every Thorin–Bernstein function is a complete Bernstein function (`𝒯ℬℱ ⊆ 𝒞ℬℱ`). -/
@[grind =>]
theorem IsThorinBernsteinFunction.isCompleteBernsteinFunction {f : ℝ → ℝ}
    (hf : IsThorinBernsteinFunction f) : IsCompleteBernsteinFunction f := by
  obtain ⟨a, b, μ, hμ⟩ := hf; exact hμ.isCompleteBernsteinFunction

private lemma integrable_thorinWeight_restrict_Ici {μ : Measure ℝ≥0}
    (hμ_st : Integrable stieltjesWeight μ) {δ : ℝ≥0} (hδ : 0 < δ) :
    Integrable thorinWeight (μ.restrict (Ici δ)) := by
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  refine (hμ_st.restrict.const_mul (1 + (δ : ℝ)⁻¹)).mono'
    measurable_thorinWeight.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : δ ≤ x)
  have hx_pos : 0 < x := hδ.trans_le hx
  have hxr_pos : 0 < (x : ℝ) := NNReal.coe_pos.mpr hx_pos
  rw [Real.norm_of_nonneg (thorinWeight_nonneg x), thorinWeight_of_pos hx_pos,
    stieltjesWeight_apply]
  have hexp := Real.add_one_le_exp ((x : ℝ)⁻¹); rw [add_comm] at hexp
  have hlog_le : Real.log (1 + (x : ℝ)⁻¹) ≤ (x : ℝ)⁻¹ := by
    simpa [Real.log_exp] using Real.log_le_log (by positivity) hexp
  have halg : (x : ℝ)⁻¹ = (1 + (x : ℝ)⁻¹) * (1 + (x : ℝ))⁻¹ := by
    field_simp [hxr_pos.ne']; ring
  have hinv_le : (x : ℝ)⁻¹ ≤ (δ : ℝ)⁻¹ := inv_anti₀ hδ_pos (NNReal.coe_le_coe.mpr hx)
  exact hlog_le.trans (halg ▸ by gcongr)

private lemma isThorinBernsteinFunction_of_exists_cbf_mul_deriv {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hdiff : DifferentiableOn ℝ f (Ioi 0)) (hf0 : 0 ≤ f 0)
    {g : ℝ → ℝ} (hg : IsCompleteBernsteinFunction g)
    (hgf : EqOn g (fun t ↦ t * deriv f t) (Ioi 0)) : IsThorinBernsteinFunction f := by
  obtain ⟨c, b, μ, hS⟩ := isStieltjesFunction_iff.mp
    (isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mpr ⟨g, hg, hgf⟩)
  have hzero : μ {0} = 0 := hS.measure_singleton_zero
  have hμ_st : Integrable stieltjesWeight μ := hS.integrable_weight
  have hf_hasDeriv : ∀ s : ℝ, 0 < s → HasDerivAt f (deriv f s) s := fun s hs ↦
    (hdiff.differentiableAt (isOpen_Ioi.mem_nhds hs)).hasDerivAt
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc_ne)
    let φ : ℝ → ℝ := fun s ↦ f s - (c : ℝ) * Real.log s
    have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt φ ((b : ℝ) + ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ) s := fun s hs ↦ by
      have hs_pos : 0 < s := hs
      have hlog : HasDerivAt (fun u : ℝ ↦ (c : ℝ) * Real.log u) ((c : ℝ) / s) s :=
        ((Real.hasDerivAt_log hs_pos.ne').const_mul (c : ℝ)).congr_deriv (by ring)
      exact ((hf_hasDeriv s hs_pos).sub hlog).congr_deriv
        (by rw [hS.eq_div_add_add_integral_inv_add hs_pos]; ring)
    have hφ_diff : DifferentiableOn ℝ φ (Ioi 0) :=
      fun s hs ↦ (hφ_deriv s hs).differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn φ (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hφ_diff.continuousOn
        (by rwa [interior_Ioi]) fun s hs ↦ ?_
      rw [interior_Ioi] at hs; rw [(hφ_deriv s hs).deriv]; have hs_pos : 0 < s := hs
      exact add_nonneg b.coe_nonneg (integral_nonneg fun _ ↦ by positivity)
    have hft : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      ((hcont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have hlog_bot : Tendsto (fun ε : ℝ ↦ f 1 + (c : ℝ) * Real.log ε) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ (f 1)
        (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc_pos)
    obtain ⟨ε, ⟨hε_f, hε_log⟩, hε0, hε1⟩ :=
      (((hft.eventually (Ioi_mem_nhds (by linarith : f 0 - 1 < f 0))).and
        (hlog_bot.eventually (eventually_lt_atBot (f 0 - 1)))).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hle := hφ_mono hε0 (mem_Ioi.mpr zero_lt_one) hε1.le
    simp only [φ, Real.log_one, mul_zero, sub_zero] at hle; linarith
  subst hc_zero
  have htrunc_bound : ∀ δ : ℝ≥0, 0 < δ →
      ∫ x in Ici δ, thorinWeight x ∂μ ≤ f 1 - f 0 - (b : ℝ) := fun δ hδ ↦ by
    let μδ : Measure ℝ≥0 := μ.restrict (Ici δ)
    have hδ_zero : μδ {0} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hzero)
    have hδ_int := integrable_thorinWeight_restrict_Ici hμ_st hδ
    let Fδ : ℝ → ℝ := thorinTransform μδ 0 b
    have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg (g := fun u ↦ f u - Fδ u)
      (g' := fun s ↦ (∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ) - ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μδ)
      (hcont.sub (continuousOn_thorinTransform (a := 0) hδ_zero hδ_int))
      (fun s hs ↦ ((hf_hasDeriv s hs).sub
        (hasDerivAt_thorinTransform (a := 0) hδ_zero hδ_int hs)).congr_deriv (by
          rw [hS.eq_div_add_add_integral_inv_add hs]
          simp only [NNReal.coe_zero, zero_div, zero_add]; ring))
      (fun s hs ↦ sub_nonneg.mpr (setIntegral_le_integral
        (integrable_inv_add hμ_st hs) (.of_forall fun _ ↦ by positivity)))
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
    have hF0 : Fδ 0 = 0 := by simp [Fδ]
    have hF1 : Fδ 1 = (b : ℝ) + ∫ x in Ici δ, thorinWeight x ∂μ := by
      simp only [Fδ, thorinTransform_apply, NNReal.coe_zero, zero_add, mul_one]
      exact congrArg ((b : ℝ) + ·) (congrArg (fun k ↦ ∫ x, k x ∂μδ) thorinKernel_one)
    linarith
  have hμ_th : Integrable thorinWeight μ := by
    refine ⟨measurable_thorinWeight.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall thorinWeight_nonneg)]
    let δseq : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
    let gseq : ℕ → ℝ≥0 → ℝ≥0∞ :=
      fun n ↦ (Ici (δseq n)).indicator (fun x ↦ ENNReal.ofReal (thorinWeight x))
    have hg_meas : ∀ n, Measurable (gseq n) := fun n ↦
      (measurable_thorinWeight.ennreal_ofReal).indicator measurableSet_Ici
    have hg_mono : Monotone gseq := fun m n hmn x ↦ by
      refine Set.indicator_le_indicator_of_subset (Ici_subset_Ici.mpr ?_) (fun _ ↦ zero_le) x
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hg_sup : ∀ x : ℝ≥0, (⨆ n, gseq n x) = ENNReal.ofReal (thorinWeight x) := fun x ↦ by
      by_cases hx : x = 0
      · simp [gseq, hx]
      · refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ x) ?_
        obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
        have hδx : δseq n ≤ x := by
          dsimp only [δseq]
          rw [inv_le_comm₀ (by positivity) (pos_iff_ne_zero.mpr hx)]
          exact hn.le.trans (by simp)
        exact le_iSup_of_le n (by simp [gseq, mem_Ici.mpr hδx])
    have hsup_le : ∫⁻ x, ENNReal.ofReal (thorinWeight x) ∂μ ≤
        ENNReal.ofReal (f 1 - f 0 - (b : ℝ)) := by
      simp_rw [← hg_sup]
      rw [lintegral_iSup' (fun n ↦ (hg_meas n).aemeasurable)
        (.of_forall fun x m n hmn ↦ hg_mono hmn x)]
      refine iSup_le fun n ↦ ?_
      have hδn_pos : 0 < δseq n := by dsimp [δseq]; positivity
      rw [lintegral_indicator measurableSet_Ici, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_thorinWeight_restrict_Ici hμ_st hδn_pos) (.of_forall thorinWeight_nonneg)]
      exact ENNReal.ofReal_le_ofReal (htrunc_bound (δseq n) hδn_pos)
    exact hsup_le.trans_lt ENNReal.ofReal_lt_top
  let a : ℝ≥0 := (f 0).toNNReal
  let F : ℝ → ℝ := thorinTransform μ a b
  have hdF : ∀ s : ℝ, 0 < s → HasDerivAt F (deriv f s) s := fun s hs ↦
    (hasDerivAt_thorinTransform hzero hμ_th hs).congr_deriv
      (by rw [hS.eq_div_add_add_integral_inv_add hs]; simp)
  have hmono1 := monotoneOn_Ici_of_hasDerivAt_nonneg (g := fun u ↦ f u - F u) (g' := fun _ ↦ 0)
    (hcont.sub (continuousOn_thorinTransform hzero hμ_th))
    (fun s hs ↦ ((hf_hasDeriv s hs).sub (hdF s hs)).congr_deriv (sub_self _)) (fun _ _ ↦ le_rfl)
  have hmono2 := monotoneOn_Ici_of_hasDerivAt_nonneg (g := fun u ↦ F u - f u) (g' := fun _ ↦ 0)
    ((continuousOn_thorinTransform hzero hμ_th).sub hcont)
    (fun s hs ↦ ((hdF s hs).sub (hf_hasDeriv s hs)).congr_deriv (sub_self _)) (fun _ _ ↦ le_rfl)
  refine ⟨a, b, μ, hzero, hμ_th, fun t (ht : 0 ≤ t) ↦ ?_⟩
  have hF0 : F 0 = f 0 := by simp [F, a, Real.coe_toNNReal (f 0) hf0]
  linarith [hmono1 (mem_Ici.mpr le_rfl) ht ht, hmono2 (mem_Ici.mpr le_rfl) ht ht]

/-- **Three-way characterization of Thorin–Bernstein functions** (`f ∈ 𝒯ℬℱ` iff `f ∈ ℬℱ` and
`deriv f ∈ 𝒮` iff `t ↦ t * deriv f t` agrees on `(0, ∞)` with a complete Bernstein function). -/
theorem isThorinBernsteinFunction_tfae (f : ℝ → ℝ) :
    List.TFAE [IsThorinBernsteinFunction f,
      IsBernsteinFunction f ∧ IsStieltjesFunction (deriv f),
      ContinuousOn f (Ici 0) ∧ DifferentiableOn ℝ f (Ioi 0) ∧ 0 ≤ f 0 ∧
        ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧
          EqOn g (fun t ↦ t * deriv f t) (Ioi 0)] := by
  tfae_have 1 → 2 := fun hf ↦ ⟨hf.isBernsteinFunction, hf.isStieltjesFunction_deriv⟩
  tfae_have 2 → 3 := fun ⟨hbf, hst⟩ ↦ ⟨hbf.continuousOn, hbf.differentiableOn, hbf.nonneg le_rfl,
    isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hst⟩
  tfae_have 3 → 1 := fun ⟨hcont, hdiff, hf0, g, hg, hgf⟩ ↦
    isThorinBernsteinFunction_of_exists_cbf_mul_deriv hcont hdiff hf0 hg hgf
  tfae_finish

/-- A function is Thorin–Bernstein iff it is Bernstein and its derivative is Stieltjes. -/
theorem isThorinBernsteinFunction_iff_isBernsteinFunction_and_isStieltjesFunction_deriv
    {f : ℝ → ℝ} :
    IsThorinBernsteinFunction f ↔ IsBernsteinFunction f ∧ IsStieltjesFunction (deriv f) := by
  exact (isThorinBernsteinFunction_tfae f).out 1 2

/-- Complete-Bernstein derivative characterization of Thorin–Bernstein functions. -/
theorem isThorinBernsteinFunction_iff_exists_isCompleteBernsteinFunction_mul_deriv
    {f : ℝ → ℝ} :
    IsThorinBernsteinFunction f ↔
      ContinuousOn f (Ici 0) ∧ DifferentiableOn ℝ f (Ioi 0) ∧ 0 ≤ f 0 ∧
        ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧
          EqOn g (fun t ↦ t * deriv f t) (Ioi 0) := by
  exact (isThorinBernsteinFunction_tfae f).out 1 3

/-- Equivalence of the Stieltjes-derivative and complete-Bernstein-derivative conditions. -/
theorem isBernsteinFunction_and_isStieltjesFunction_deriv_iff {f : ℝ → ℝ} :
    (IsBernsteinFunction f ∧ IsStieltjesFunction (deriv f)) ↔
      ContinuousOn f (Ici 0) ∧ DifferentiableOn ℝ f (Ioi 0) ∧ 0 ≤ f 0 ∧
        ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧
          EqOn g (fun t ↦ t * deriv f t) (Ioi 0) := by
  exact (isThorinBernsteinFunction_tfae f).out 2 3

/-- **Uniqueness of the Thorin–Bernstein representation.** -/
protected theorem RepresentsThorinBernstein.unique {μ ν : Measure ℝ≥0} {a b c d : ℝ≥0}
    {f : ℝ → ℝ} (hf : RepresentsThorinBernstein μ a b f)
    (hg : RepresentsThorinBernstein ν c d f) : a = c ∧ b = d ∧ μ = ν := by
  have hac : a = c := NNReal.coe_injective (hf.apply_zero.symm.trans hg.apply_zero)
  obtain ⟨-, hbd, hμν⟩ := hf.representsStieltjes_deriv.unique hg.representsStieltjes_deriv
  exact ⟨hac, hbd, hμν⟩

/-- **Uniqueness form of the Thorin–Bernstein representation.** -/
theorem IsThorinBernsteinFunction.existsUnique_representsThorinBernstein {f : ℝ → ℝ}
    (hf : IsThorinBernsteinFunction f) :
    ∃! p : ℝ≥0 × ℝ≥0 × Measure ℝ≥0, RepresentsThorinBernstein p.2.2 p.1 p.2.1 f := by
  obtain ⟨a, b, μ, hμ⟩ := isThorinBernsteinFunction_iff.mp hf
  refine ⟨(a, b, μ), hμ, fun ⟨c, d, ν⟩ hν ↦ ?_⟩
  obtain ⟨hac, hbd, hμν⟩ := hν.unique hμ
  simp only [Prod.mk.injEq]; exact ⟨hac, hbd, hμν⟩

/-! ### Cone closure, logarithmic examples, and strictness of `𝒯ℬℱ ⊊ 𝒞ℬℱ ⊊ ℬℱ` -/

namespace RepresentsThorinBernstein

variable {μ ν : Measure ℝ≥0} {a b c d : ℝ≥0} {f g : ℝ → ℝ}

/-- Pointwise sums of Thorin–Bernstein representations add coefficients and measures. -/
lemma add (hf : RepresentsThorinBernstein μ a b f) (hg : RepresentsThorinBernstein ν c d g) :
    RepresentsThorinBernstein (μ + ν) (a + c) (b + d) (f + g) := by
  refine ⟨by simp [hf.measure_singleton_zero, hg.measure_singleton_zero],
    hf.integrable_weight.add_measure hg.integrable_weight, fun t (ht : 0 ≤ t) ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | htpos
  · simp [hf.apply_zero, hg.apply_zero]
  · rw [Pi.add_apply, hf.eq_thorinTransform ht, hg.eq_thorinTransform ht,
      thorinTransform_apply, thorinTransform_apply, thorinTransform_apply,
      integral_add_measure
        ((integrable_ite_log_one_add_div_iff htpos).mpr hf.integrable_weight)
        ((integrable_ite_log_one_add_div_iff htpos).mpr hg.integrable_weight)]
    push_cast; ring

/-- Nonnegative scalar multiples of Thorin–Bernstein representations scale data. -/
lemma smul (h : RepresentsThorinBernstein μ a b f) {r : ℝ} (hr : 0 ≤ r) :
    RepresentsThorinBernstein (ENNReal.ofReal r • μ)
      (r.toNNReal * a) (r.toNNReal * b) (r • f) := by
  refine ⟨by simp [h.measure_singleton_zero],
    h.integrable_weight.smul_measure ENNReal.ofReal_ne_top, fun t (ht : 0 ≤ t) ↦ ?_⟩
  rw [Pi.smul_apply, h.eq_thorinTransform ht, thorinTransform_apply, thorinTransform_apply,
    integral_smul_measure]
  simp only [ENNReal.toReal_ofReal hr, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal r hr]; ring

end RepresentsThorinBernstein

namespace IsThorinBernsteinFunction
variable {f g : ℝ → ℝ}

/-- Thorin–Bernstein functions are closed under pointwise addition. -/
lemma add (hf : IsThorinBernsteinFunction f) (hg : IsThorinBernsteinFunction g) :
    IsThorinBernsteinFunction (f + g) := by
  obtain ⟨a, b, μ, hμ⟩ := hf; obtain ⟨c, d, ν, hν⟩ := hg
  exact ⟨a + c, b + d, μ + ν, hμ.add hν⟩

/-- Thorin–Bernstein functions are closed under nonnegative scalar multiplication. -/
lemma smul (hf : IsThorinBernsteinFunction f) {r : ℝ} (hr : 0 ≤ r) :
    IsThorinBernsteinFunction (r • f) := by
  obtain ⟨a, b, μ, hμ⟩ := hf
  exact ⟨r.toNNReal * a, r.toNNReal * b, ENNReal.ofReal r • μ, hμ.smul hr⟩

end IsThorinBernsteinFunction

/-- Nonnegative affine functions `t ↦ c + d t` (`c, d ≥ 0`) are Thorin–Bernstein functions. -/
theorem isThorinBernsteinFunction_affine {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsThorinBernsteinFunction (fun t : ℝ ↦ c + d * t) :=
  ⟨c.toNNReal, d.toNNReal, 0, by simp, integrable_zero_measure, fun _ _ ↦ by
    simp [Real.coe_toNNReal c hc, Real.coe_toNNReal d hd]⟩

/-- Nonnegative constant functions are Thorin–Bernstein functions. -/
theorem isThorinBernsteinFunction_const {c : ℝ} (hc : 0 ≤ c) :
    IsThorinBernsteinFunction (fun _ : ℝ ↦ c) :=
  (isThorinBernsteinFunction_affine hc le_rfl).congr fun _ _ ↦ by simp

/-- The zero function is a Thorin–Bernstein function. -/
theorem isThorinBernsteinFunction_zero : IsThorinBernsteinFunction (fun _ : ℝ ↦ 0) :=
  isThorinBernsteinFunction_const le_rfl

/-- The identity function `t ↦ t` is a Thorin–Bernstein function. -/
theorem isThorinBernsteinFunction_id : IsThorinBernsteinFunction (fun t : ℝ ↦ t) :=
  (isThorinBernsteinFunction_affine le_rfl zero_le_one).congr fun _ _ ↦ by simp

/-- For `c > 0`, `t ↦ log (1 + c t)` on `[0, ∞)` (`0` on `(-∞, 0)`) is represented by
`(δ_{c⁻¹}, 0, 0)`. -/
theorem representsThorinBernstein_log_one_add_mul {c : ℝ≥0} (hc : 0 < c) :
    RepresentsThorinBernstein (Measure.dirac c⁻¹) 0 0
      (fun t : ℝ ↦ if 0 ≤ t then Real.log (1 + (c : ℝ) * t) else 0) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  refine ⟨by simp [hcinv], integrable_dirac (by simp), fun t (ht : 0 ≤ t) ↦ ?_⟩
  dsimp only; rw [thorinTransform_apply, integral_dirac]
  simp [ht, hcinv, div_inv_eq_mul, mul_comm t (c : ℝ)]

/-- For every `c ≥ 0`, `t ↦ log (1 + c t)` on `[0, ∞)` (`0` on `(-∞, 0)`) is Thorin–Bernstein. -/
theorem isThorinBernsteinFunction_log_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    IsThorinBernsteinFunction (fun t : ℝ ↦ if 0 ≤ t then Real.log (1 + c * t) else 0) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · exact isThorinBernsteinFunction_zero.congr fun t (ht : 0 ≤ t) ↦ by simp [ht]
  · refine ⟨0, 0, Measure.dirac c.toNNReal⁻¹,
      (representsThorinBernstein_log_one_add_mul (Real.toNNReal_pos.mpr hcpos)).congr
        fun t (ht : 0 ≤ t) ↦ ?_⟩
    simp [ht, Real.coe_toNNReal c hcpos.le]

/-- `g(t) = t / (1 + t)` on `[0, ∞)` (`0` for `t < 0`) is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_ite_div_one_add :
    IsCompleteBernsteinFunction (fun t : ℝ ↦ if 0 ≤ t then t / (1 + t) else 0) :=
  (isCompleteBernsteinFunction_div_add one_pos).congr fun _ (ht : 0 ≤ _) ↦ by simp [ht, add_comm]

/-- `g(t) = t / (1 + t)` on `[0, ∞)` (`0` for `t < 0`) is **not** a Thorin–Bernstein function. -/
theorem not_isThorinBernsteinFunction_ite_div_one_add :
    ¬ IsThorinBernsteinFunction (fun t : ℝ ↦ if 0 ≤ t then t / (1 + t) else 0) := by
  intro hg
  have hderiv_eq : EqOn (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹)
      (deriv fun t : ℝ ↦ if 0 ≤ t then t / (1 + t) else 0) (Ioi 0) := fun t (ht : 0 < t) ↦ by
    have hev : (fun u : ℝ ↦ if 0 ≤ u then u / (1 + u) else 0) =ᶠ[𝓝 t]
        fun u : ℝ ↦ u / (1 + u) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u); simp [hu.le]
    have hd_den : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      simpa using (hasDerivAt_id' t).const_add 1
    have hd : HasDerivAt (fun u : ℝ ↦ u / (1 + u)) (((1 + t) ^ 2)⁻¹) t :=
      ((hasDerivAt_id' t).div hd_den (by positivity)).congr_deriv
        (by field_simp [show 1 + t ≠ 0 by positivity]; ring)
    rw [hev.deriv_eq, hd.deriv]
  obtain ⟨ψ, hψ_cbf, hψ_eq⟩ :=
    isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mp
      (hg.isStieltjesFunction_deriv.congr hderiv_eq)
  have hψ1 : ψ 1 = 4 := by simpa [inv_inv] using (hψ_eq one_pos).trans (by norm_num)
  have hψ3 : ψ 3 = 16 := by
    simpa [inv_inv] using (hψ_eq (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
  have hlin :=
    hψ_cbf.isBernsteinFunction.apply_le_div_mul_apply one_pos (by norm_num : (1 : ℝ) ≤ 3)
  rw [hψ1, hψ3] at hlin; norm_num at hlin

/-- Strictness of `𝒯ℬℱ ⊊ 𝒞ℬℱ`. -/
theorem exists_isCompleteBernsteinFunction_and_not_isThorinBernsteinFunction :
    ∃ f : ℝ → ℝ, IsCompleteBernsteinFunction f ∧ ¬ IsThorinBernsteinFunction f :=
  ⟨_, isCompleteBernsteinFunction_ite_div_one_add, not_isThorinBernsteinFunction_ite_div_one_add⟩

/-- Negative witness for `RepresentsThorinBernstein`: no triple `(μ, a, b)` represents
`t ↦ t / (1 + t)` on `[0, ∞)`. -/
theorem not_representsThorinBernstein_ite_div_one_add (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    ¬ RepresentsThorinBernstein μ a b (fun t : ℝ ↦ if 0 ≤ t then t / (1 + t) else 0) :=
  fun h ↦ not_isThorinBernsteinFunction_ite_div_one_add ⟨a, b, μ, h⟩

/-- Non-tautology witness for `RepresentsThorinBernstein`: there exist a nonzero measure `μ` on
`ℝ≥0` without an atom at `0` and integrating `thorinWeight`, parameters `a, b : ℝ≥0`, and a
complete Bernstein function `f` such that `¬ RepresentsThorinBernstein μ a b f`. -/
theorem exists_not_representsThorinBernstein :
    ∃ (μ : Measure ℝ≥0) (a b : ℝ≥0) (f : ℝ → ℝ),
      μ ≠ 0 ∧ μ {0} = 0 ∧ Integrable thorinWeight μ ∧
        IsCompleteBernsteinFunction f ∧ ¬ RepresentsThorinBernstein μ a b f :=
  ⟨Measure.dirac (1 : ℝ≥0), 0, 0, fun t : ℝ ↦ if 0 ≤ t then t / (1 + t) else 0,
    Measure.dirac_ne_zero, by simp, integrable_dirac (by simp),
    isCompleteBernsteinFunction_ite_div_one_add,
    not_representsThorinBernstein_ite_div_one_add _ _ _⟩

/-- `h(t) = 1 - exp (-t)` on `[0, ∞)` (`0` for `t < 0`) is a Bernstein function. -/
theorem isBernsteinFunction_ite_one_sub_exp_neg :
    IsBernsteinFunction (fun t : ℝ ↦ if 0 ≤ t then 1 - Real.exp (-t) else 0) :=
  (isBernsteinFunction_one_sub_exp_neg_mul zero_le_one).congr fun _ (ht : 0 ≤ _) ↦ by simp [ht]

/-- `h(t) = 1 - exp (-t)` on `[0, ∞)` (`0` for `t < 0`) is **not** complete Bernstein. -/
theorem not_isCompleteBernsteinFunction_ite_one_sub_exp_neg :
    ¬ IsCompleteBernsteinFunction (fun t : ℝ ↦ if 0 ≤ t then 1 - Real.exp (-t) else 0) := by
  intro hh
  obtain ⟨-, -, H, hH_anal, hH_real, hH_im⟩ :=
    (isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd _).mp hh
  let G : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-z)
  have hG_anal : AnalyticOnNhd ℂ G slitPlane :=
    (by fun_prop : Differentiable ℂ G).differentiableOn.analyticOnNhd isOpen_slitPlane
  have hHG_real : ∀ t : ℝ, 0 < t → H t = G t := fun t ht ↦ by
    rw [hH_real t ht]; simp [G, ht.le, Complex.ofReal_exp]
  have hHG_slit : EqOn H G slitPlane := hH_anal.eqOn_slitPlane_of_ofReal_pos_eq hG_anal hHG_real
  let z₀ : ℂ := ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_pos : 0 < z₀.im := by rw [show z₀.im = 3 * Real.pi / 2 by simp [z₀]]; positivity
  have hz₀_slit : z₀ ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz₀_pos.ne')
  have him_nonneg : 0 ≤ (G z₀).im := hHG_slit hz₀_slit ▸ hH_im z₀ hz₀_pos
  have hneg_z₀ : -z₀ = ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp only [z₀]; push_cast; ring
  have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
    rw [Real.sin_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two, neg_neg]
  have hG_im : (G z₀).im = -1 := by
    simp only [G, hneg_z₀, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, hsin,
      zero_sub]
  linarith

/-- Strictness of `𝒞ℬℱ ⊊ ℬℱ`. -/
theorem exists_isBernsteinFunction_and_not_isCompleteBernsteinFunction :
    ∃ f : ℝ → ℝ, IsBernsteinFunction f ∧ ¬ IsCompleteBernsteinFunction f :=
  ⟨_, isBernsteinFunction_ite_one_sub_exp_neg, not_isCompleteBernsteinFunction_ite_one_sub_exp_neg⟩

end TauCeti
end
end
