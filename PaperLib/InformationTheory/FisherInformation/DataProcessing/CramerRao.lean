module

public import PaperLib.InformationTheory.FisherInformation.Score.Tensorization

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar Cramér–Rao Lower Bound and Bernoulli Efficiency Witnesses

The scalar Cramér–Rao lower bound with exact projection defect and almost-everywhere affine
attainment characterization under quadratic-mean score regularity (`HasScoreAt`), together with
exact Bernoulli indicator efficiency on $(0, 1)$ and `[Nontrivial]` witnesses separating strict
Fisher information loss, randomized local Blackwell sufficiency, and strict Cramér–Rao gaps.

## Main declarations

- `InformationTheory.HasScoreAt.sq_integral_sub_mul_le_variance_mul_norm_sq`,
  `InformationTheory.HasScoreAt.variance_sub_div_norm_sq_eq_integral_sq`,
  `InformationTheory.HasScoreAt.sq_deriv_le_variance_mul_fisherInfo`,
  `InformationTheory.HasScoreAt.one_le_variance_mul_fisherInfo_of_unbiased`,
  `InformationTheory.HasScoreAt.sq_deriv_eq_variance_mul_fisherInfo_iff`: scalar Cramér–Rao bound,
  exact projection defect, unbiased variance floor, and affine attainment criterion.
- `InformationTheory.bernoulliIndicator`: Bernoulli indicator estimator attaining the Cramér–Rao
  bound on $(0, 1)$, paired with strict Fisher information loss and strict Cramér–Rao witnesses.

## References

* Andrew Feutrill, Matthew Roughan, *NPD Entropy: A Non-Parametric Differential Entropy Rate
  Estimator*, arXiv:2105.11580 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace InformationTheory

section ScalarCramerRao
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact Cramér–Rao projection defect identity for any $T \in L^2(P_\theta)$ when $\|u\| \neq 0$:
$\mathrm{Var}_{P_\theta}(T) - c^2 / \|u\|^2 = \int (T - \mathbb{E}_{P_\theta}[T] -
(c / \|u\|^2) u)^2\,\mathrm{d}P_\theta$. -/
theorem HasScoreAt.variance_sub_div_norm_sq_eq_integral_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT : MemLp T 2 (P θ))
    (hu : ‖u‖ ≠ 0) :
    variance T (P θ) - (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) ^ 2 / ‖u‖ ^ 2 =
      ∫ x, (T x - ∫ y, T y ∂(P θ) -
        ((∫ y, (T y - ∫ z, T z ∂(P θ)) * u y ∂(P θ)) / ‖u‖ ^ 2) * u x) ^ 2 ∂(P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  set m := ∫ y, T y ∂(P θ); set c := ∫ x, (T x - m) * u x ∂(P θ); set a := c / ‖u‖ ^ 2
  have hT_sub : MemLp (fun x ↦ T x - m) 2 (P θ) := hT.sub (memLp_const m)
  have h1 : Integrable (fun x ↦ (T x - m) ^ 2) (P θ) := hT_sub.integrable_sq
  have h2 : Integrable (fun x ↦ 2 * a * ((T x - m) * u x)) (P θ) :=
    (hT_sub.integrable_mul (Lp.memLp u)).const_mul (2 * a)
  have h12 : Integrable (fun x ↦ (T x - m) ^ 2 - 2 * a * ((T x - m) * u x)) (P θ) := h1.sub h2
  have h3 : Integrable (fun x ↦ a ^ 2 * u x ^ 2) (P θ) :=
    (Lp.memLp u).integrable_sq.const_mul (a ^ 2)
  rw [show (fun x ↦ (T x - m - a * u x) ^ 2) =
      fun x ↦ ((T x - m) ^ 2 - 2 * a * ((T x - m) * u x)) + a ^ 2 * u x ^ 2 by ext x; ring,
    integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    ← variance_eq_integral hT.aemeasurable,
    show ∫ x, u x ^ 2 ∂(P θ) = ‖u‖ ^ 2 by
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq u]
  change variance T (P θ) - c ^ 2 / ‖u‖ ^ 2 = variance T (P θ) - 2 * a * c + a ^ 2 * ‖u‖ ^ 2
  dsimp [a]; field_simp [hu]; ring

/-- Static Cauchy–Schwarz Cramér–Rao bound in terms of $\|u\|^2$:
$(\int (T - \mathbb{E}_{P_\theta}[T]) u\,\mathrm{d}P_\theta)^2 \le
\mathrm{Var}_{P_\theta}(T)\,\|u\|^2$. -/
theorem HasScoreAt.sq_integral_sub_mul_le_variance_mul_norm_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT : MemLp T 2 (P θ)) :
    (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) ^ 2 ≤ variance T (P θ) * ‖u‖ ^ 2 := by
  by_cases hu : ‖u‖ = 0
  · have hae : (fun x ↦ (T x - ∫ y, T y ∂(P θ)) * u x) =ᵐ[P θ] 0 := by
      filter_upwards [(norm_eq_zero.mp hu) ▸ Lp.coeFn_zero ℝ 2 (P θ)] with x hx
      change (T x - ∫ y, T y ∂(P θ)) * u x = 0; rw [hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae, hu]; simp
  · have hnn : 0 ≤ variance T (P θ) -
        (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) ^ 2 / ‖u‖ ^ 2 :=
      hP.variance_sub_div_norm_sq_eq_integral_sq hT hu ▸ integral_nonneg fun _ ↦ sq_nonneg _
    exact (div_le_iff₀ (sq_pos_of_ne_zero hu)).mp (sub_nonneg.mp hnn)

/-- Static Cramér–Rao bound in terms of `(fisherInfo P θ).toReal`. -/
theorem HasScoreAt.sq_integral_sub_mul_le_variance_mul_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT : MemLp T 2 (P θ)) :
    (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) ^ 2 ≤
      variance T (P θ) * (fisherInfo P θ).toReal :=
  hP.toReal_fisherInfo ▸ hP.sq_integral_sub_mul_le_variance_mul_norm_sq hT

/-- Static Cramér–Rao equality characterization when $\|u\| \neq 0$: equality holds if and only if
$T - \mathbb{E}_{P_\theta}[T] = (c / \|u\|^2)\,u$ $P_\theta$-almost everywhere. -/
theorem HasScoreAt.sq_integral_sub_mul_eq_variance_mul_norm_sq_iff {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT : MemLp T 2 (P θ))
    (hu : ‖u‖ ≠ 0) :
    (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) ^ 2 = variance T (P θ) * ‖u‖ ^ 2 ↔
      ∀ᵐ x ∂(P θ), T x - ∫ y, T y ∂(P θ) =
        ((∫ y, (T y - ∫ z, T z ∂(P θ)) * u y ∂(P θ)) / ‖u‖ ^ 2) * u x := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  set m := ∫ y, T y ∂(P θ); set c := ∫ x, (T x - m) * u x ∂(P θ)
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu
  have hdiff_lp : MemLp (fun x ↦ T x - m - (c / ‖u‖ ^ 2) * u x) 2 (P θ) :=
    (hT.sub (memLp_const m)).sub ((Lp.memLp u).const_mul (c / ‖u‖ ^ 2))
  rw [show (c ^ 2 = variance T (P θ) * ‖u‖ ^ 2) ↔ variance T (P θ) - c ^ 2 / ‖u‖ ^ 2 = 0 by
    rw [sub_eq_zero, eq_div_iff hu2.ne', eq_comm],
    hP.variance_sub_div_norm_sq_eq_integral_sq hT hu,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_lp.integrable_sq]
  exact ⟨fun hae ↦ hae.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx),
    fun hae ↦ hae.mono fun x hx ↦ by dsimp only [Pi.zero_apply]; rw [sub_eq_zero.mpr hx]; ring⟩

/-- If $t \mapsto \int T\,\mathrm{d}P_t$ agrees with $g$ on a neighborhood of $\theta$, then $g$
has derivative $\int (T - \mathbb{E}_{P_\theta}[T]) u\,\mathrm{d}P_\theta$ at $\theta$. -/
theorem HasScoreAt.hasDerivAt_of_integral_eventuallyEq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    HasDerivAt g (∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ)) θ :=
  (hP.hasDerivAt_integral_sub_of_continuousAt_integral_sq hT_meas hT_lp
    hT_cont).congr_of_eventuallyEq hg.symm

/-- Differentiability of $g$ at $\theta$ when $\int T\,\mathrm{d}P_t = g(t)$ near $\theta$. -/
theorem HasScoreAt.differentiableAt_of_integral_eventuallyEq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    DifferentiableAt ℝ g θ :=
  (hP.hasDerivAt_of_integral_eventuallyEq hT_meas hT_lp hT_cont hg).differentiableAt

/-- Explicit formula for $g'(\theta)$ when $\int T\,\mathrm{d}P_t = g(t)$ near $\theta$. -/
theorem HasScoreAt.deriv_eq_of_integral_eventuallyEq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    deriv g θ = ∫ x, (T x - ∫ y, T y ∂(P θ)) * u x ∂(P θ) :=
  (hP.hasDerivAt_of_integral_eventuallyEq hT_meas hT_lp hT_cont hg).deriv

/-- Scalar Cramér–Rao inequality: $(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$
whenever $\int T\,\mathrm{d}P_t = g(t)$ near $\theta$. -/
theorem HasScoreAt.sq_deriv_le_variance_mul_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 ≤ variance T (P θ) * (fisherInfo P θ).toReal := by
  rw [hP.deriv_eq_of_integral_eventuallyEq hT_meas hT_lp hT_cont hg]
  exact hP.sq_integral_sub_mul_le_variance_mul_fisherInfo hT_lp.self_of_nhds

/-- Unbiased scalar Cramér–Rao bound: if $\int T\,\mathrm{d}P_t = t$ near $\theta$, then
$1 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$. -/
theorem HasScoreAt.one_le_variance_mul_fisherInfo_of_unbiased {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    (hunb : ∀ᶠ t in 𝓝 θ, ∫ x, T x ∂(P t) = t) :
    1 ≤ variance T (P θ) * (fisherInfo P θ).toReal := by
  have h := hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont (g := id) hunb
  rwa [(hasDerivAt_id θ).deriv, one_pow] at h

/-- Reciprocal Fisher information variance floor for locally unbiased estimators:
$I_P(\theta)^{-1} \le \mathrm{Var}_{P_\theta}(T)$, with $0 < I_P(\theta)$ forced automatically. -/
theorem HasScoreAt.inv_fisherInfo_le_variance_of_unbiased {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    (hunb : ∀ᶠ t in 𝓝 θ, ∫ x, T x ∂(P t) = t) :
    1 / (fisherInfo P θ).toReal ≤ variance T (P θ) := by
  have h1 := hP.one_le_variance_mul_fisherInfo_of_unbiased hT_meas hT_lp hT_cont hunb
  have hpos : 0 < (fisherInfo P θ).toReal := by
    rcases eq_or_lt_of_le ENNReal.toReal_nonneg with h0 | hpos
    · rw [← h0, mul_zero] at h1; linarith
    · exact hpos
  exact (div_le_iff₀ hpos).mpr h1

/-- Cramér–Rao attainment characterization when $I_P(\theta) > 0$:
$(g'(\theta))^2 = \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$ holds if and only if
$T(x) - \mathbb{E}_{P_\theta}[T] = \frac{g'(\theta)}{I_P(\theta)}\,u(x)$ for $P_\theta$-almost
every $x \in \Omega$. -/
theorem HasScoreAt.sq_deriv_eq_variance_mul_fisherInfo_iff {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g)
    (hI : 0 < (fisherInfo P θ).toReal) :
    deriv g θ ^ 2 = variance T (P θ) * (fisherInfo P θ).toReal ↔
      ∀ᵐ x ∂(P θ), T x - ∫ y, T y ∂(P θ) = (deriv g θ / (fisherInfo P θ).toReal) * u x := by
  have hu : ‖u‖ ≠ 0 := fun h0 ↦ by
    rw [hP.toReal_fisherInfo, h0, sq, mul_zero] at hI; exact lt_irrefl 0 hI
  rw [hP.deriv_eq_of_integral_eventuallyEq hT_meas hT_lp hT_cont hg, hP.toReal_fisherInfo]
  exact hP.sq_integral_sub_mul_eq_variance_mul_norm_sq_iff hT_lp.self_of_nhds hu

end ScalarCramerRao

section BernoulliEfficiencyAndWitnesses

/-- The Bernoulli `{0, 1}` indicator observable on `Bool`, mapping `true` to $1$ and `false` to
$0$. -/
def bernoulliIndicator (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `bernoulliIndicator`. -/
lemma bernoulliIndicator_def (b : Bool) : bernoulliIndicator b = if b then 1 else 0 := by rfl

/-- Evaluation of `bernoulliIndicator` at `true`. -/
@[simp, grind =] theorem bernoulliIndicator_true : bernoulliIndicator true = 1 := by rfl

/-- Evaluation of `bernoulliIndicator` at `false`. -/
@[simp, grind =] theorem bernoulliIndicator_false : bernoulliIndicator false = 0 := by rfl

private lemma bernoulliIndicator_sq (b : Bool) :
    bernoulliIndicator b ^ 2 = bernoulliIndicator b := by cases b <;> simp

/-- For $\theta \ge 0$, `bernoulliIndicator` has expectation $\theta$ under
`bernoulliParamMeasure θ` (and is therefore unbiased on $[0, 1]$). -/
theorem integral_bernoulliIndicator_bernoulliParamMeasure {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure θ) = θ := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [smul_eq_mul, Measure.real, ENNReal.toReal_ofReal hθ]

/-- Variance of `bernoulliIndicator` under `bernoulliParamMeasure θ` for $\theta \in [0, 1]$:
$\mathrm{Var}_{B_\theta}(T) = \theta(1 - \theta)$. -/
theorem variance_bernoulliIndicator_bernoulliParamMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    variance bernoulliIndicator (bernoulliParamMeasure θ) = θ * (1 - θ) := by
  have : IsProbabilityMeasure (bernoulliParamMeasure θ) :=
    isProbabilityMeasure_bernoulliParamMeasure hθ
  rw [variance_eq_sub (MemLp.of_discrete (f := bernoulliIndicator))]
  change (∫ b, bernoulliIndicator b ^ 2 ∂(bernoulliParamMeasure θ)) -
    (∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure θ)) ^ 2 = θ * (1 - θ)
  simp_rw [bernoulliIndicator_sq, integral_bernoulliIndicator_bernoulliParamMeasure hθ.1]; ring

/-- Exact Cramér–Rao attainment for `bernoulliIndicator` under `bernoulliParamMeasure` on $(0, 1)$:
$\mathrm{Var}_{B_\theta}(T)\,I_B(\theta) = 1$. -/
theorem variance_mul_fisherInfo_bernoulliIndicator {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    variance bernoulliIndicator (bernoulliParamMeasure θ) *
      (fisherInfo bernoulliParamMeasure θ).toReal = 1 := by
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hprod : 0 < 1 / (θ * (1 - θ)) := one_div_pos.mpr (mul_pos hθ.1 h1m)
  rw [variance_bernoulliIndicator_bernoulliParamMeasure ⟨hθ.1.le, hθ.2.le⟩,
    fisherInfo_bernoulliParamMeasure hθ, ENNReal.toReal_ofReal hprod.le]
  field_simp [hθ.1.ne', h1m.ne']

private lemma map_fst_bernoulli_prod_eventuallyEq {Q : ℝ → Measure Bool}
    (hQ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (Q t)) :
    (fun t ↦ ((bernoulliParamMeasure t).prod (Q t)).map Prod.fst) =ᶠ[𝓝 (1 / 2 : ℝ)]
      bernoulliParamMeasure := by
  filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
    with t ht
  have : IsProbabilityMeasure (bernoulliParamMeasure t) :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨ht.1.le, ht.2.le⟩
  have : IsProbabilityMeasure (Q t) := hQ t ht
  exact measurePreserving_fst.map_eq

/-- `[Nontrivial]` witness on `Bool × Bool` of strict Fisher information loss under a non-sufficient
statistic ($I_{T_\# P}(\theta) < I_P(\theta) < \infty$). -/
theorem exists_fisherInfo_map_lt_bool_prod :
    ∃ (P : ℝ → Measure (Bool × Bool)) (θ : ℝ) (T : Bool × Bool → Bool),
      Measurable T ∧ (∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u) ∧
      (∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v) ∧
      fisherInfo (fun t ↦ (P t).map T) θ < fisherInfo P θ ∧ fisherInfo P θ < ∞ := by
  let P : ℝ → Measure (Bool × Bool) :=
    fun t ↦ (bernoulliParamMeasure t).prod (bernoulliParamMeasure t)
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hB := hasScoreAt_bernoulliParamMeasure hmem; have hP : HasScoreAt P (1 / 2) _ := hB.prod hB
  have hmap_ev := map_fst_bernoulli_prod_eventuallyEq
    (fun _ ht ↦ isProbabilityMeasure_bernoulliParamMeasure ⟨ht.1.le, ht.2.le⟩)
  have hθ_eq : (P (1 / 2)).map Prod.fst = bernoulliParamMeasure (1 / 2) := hmap_ev.self_of_nhds
  refine ⟨P, 1 / 2, Prod.fst, measurable_fst, ⟨_, hP⟩,
    ⟨hθ_eq.symm ▸ bernoulliScore (1 / 2),
      (hasScoreAt_congr_nhds hmap_ev.symm hθ_eq.symm _).mp hB⟩, ?_, hP.fisherInfo_lt_top⟩
  rw [fisherInfo_congr_nhds hmap_ev, hB.fisherInfo_prod hB, fisherInfo_bernoulliParamMeasure hmem]
  have h4 : ENNReal.ofReal (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) = 4 := by norm_num
  rw [h4]; norm_num

/-- `[Nontrivial]` witness on `Bool × Bool` of a non-injective Blackwell-sufficient statistic with
a randomized Markov reconstruction kernel achieving
$0 < I_{T_\# P}(\theta) = I_P(\theta) < \infty$. -/
theorem exists_fisherInfo_map_eq_of_sufficient_bool_prod :
    ∃ (P : ℝ → Measure (Bool × Bool)) (θ : ℝ) (T : Bool × Bool → Bool)
      (κ : Kernel Bool (Bool × Bool)),
      Measurable T ∧ ¬ Function.Injective T ∧ IsMarkovKernel κ ∧
      (∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u) ∧
      (∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v) ∧
      ((fun t ↦ κ ∘ₘ ((P t).map T)) =ᶠ[𝓝 θ] P) ∧
      0 < fisherInfo P θ ∧ fisherInfo (fun t ↦ (P t).map T) θ = fisherInfo P θ := by
  let ν : Measure Bool := bernoulliParamMeasure (1 / 2)
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨hmem.1.le, hmem.2.le⟩
  let P : ℝ → Measure (Bool × Bool) := fun t ↦ (bernoulliParamMeasure t).prod ν
  let κ : Kernel Bool (Bool × Bool) := Kernel.id ×ₖ Kernel.const Bool ν
  have hB := hasScoreAt_bernoulliParamMeasure hmem
  have hP : HasScoreAt P (1 / 2) _ := hB.prod (HasScoreAt.const ν (1 / 2))
  have hmap_ev := map_fst_bernoulli_prod_eventuallyEq (fun _ _ ↦ hν_prob)
  have hθ_eq : (P (1 / 2)).map Prod.fst = bernoulliParamMeasure (1 / 2) := hmap_ev.self_of_nhds
  have hQ : HasScoreAt (fun t ↦ (P t).map Prod.fst) (1 / 2)
      (hθ_eq.symm ▸ bernoulliScore (1 / 2)) :=
    (hasScoreAt_congr_nhds hmap_ev.symm hθ_eq.symm _).mp hB
  have hsuff : (fun t ↦ κ ∘ₘ ((P t).map Prod.fst)) =ᶠ[𝓝 (1 / 2 : ℝ)] P := by
    filter_upwards [hmap_ev, isOpen_Ioo.mem_nhds hmem] with t ht_map ht
    have : IsProbabilityMeasure (bernoulliParamMeasure t) :=
      isProbabilityMeasure_bernoulliParamMeasure ⟨ht.1.le, ht.2.le⟩
    rw [ht_map]; dsimp [κ, P]; rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  have hnot_inj : ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) := fun hinj ↦
    Bool.noConfusion (congrArg Prod.snd (hinj rfl : (true, true) = (true, false)))
  have hpos : 0 < fisherInfo P (1 / 2) := by
    rw [hB.fisherInfo_prod (HasScoreAt.const ν (1 / 2)), fisherInfo_const, add_zero,
      fisherInfo_bernoulliParamMeasure hmem]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact ⟨P, 1 / 2, Prod.fst, κ, measurable_fst, hnot_inj, inferInstance, ⟨_, hP⟩, ⟨_, hQ⟩,
    hsuff, hpos, hP.fisherInfo_map_eq_of_comp_eventuallyEq measurable_fst hQ hsuff⟩

/-- `[Nontrivial]` witness on `Bool` of an active locally unbiased estimator attaining the scalar
Cramér–Rao bound with equality ($\mathrm{Var}_{P_\theta}(T)\,I_P(\theta) = 1$). -/
theorem exists_unbiased_cramerRao_eq_one_bool :
    ∃ (P : ℝ → Measure Bool) (θ : ℝ) (u : Lp ℝ 2 (P θ)) (T : Bool → ℝ),
      HasScoreAt P θ u ∧ Measurable T ∧ (∀ᶠ t in 𝓝 θ, MemLp T 2 (P t)) ∧
      ContinuousAt (fun t ↦ ∫ b, T b ^ 2 ∂(P t)) θ ∧
      (∀ᶠ t in 𝓝 θ, ∫ b, T b ∂(P t) = t) ∧
      0 < variance T (P θ) ∧ 0 < (fisherInfo P θ).toReal ∧
      variance T (P θ) * (fisherInfo P θ).toReal = 1 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hunb :
      ∀ᶠ t in 𝓝 (1 / 2 : ℝ), ∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    exact integral_bernoulliIndicator_bernoulliParamMeasure ht.1.le
  have hsq_eq :
      (fun t ↦ ∫ b, bernoulliIndicator b ^ 2 ∂(bernoulliParamMeasure t)) =ᶠ[𝓝 (1 / 2)] id := by
    simp_rw [bernoulliIndicator_sq]; exact hunb
  refine ⟨bernoulliParamMeasure, 1 / 2, bernoulliScore (1 / 2), bernoulliIndicator,
    hasScoreAt_bernoulliParamMeasure hmem, Measurable.of_discrete,
    Eventually.of_forall fun _ ↦ MemLp.of_discrete,
    continuousAt_id.congr_of_eventuallyEq hsq_eq, hunb, ?_, ?_,
    variance_mul_fisherInfo_bernoulliIndicator hmem⟩
  · rw [variance_bernoulliIndicator_bernoulliParamMeasure ⟨hmem.1.le, hmem.2.le⟩]; norm_num
  · rw [fisherInfo_bernoulliParamMeasure hmem, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- `[Nontrivial]` witness on `Bool × Bool` where the scalar Cramér–Rao inequality is strict
($0 < (g'(\theta))^2 < \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$). -/
theorem exists_cramerRao_strict_lt_bool_prod :
    ∃ (P : ℝ → Measure (Bool × Bool)) (θ : ℝ) (u : Lp ℝ 2 (P θ)) (T : Bool × Bool → ℝ)
      (g : ℝ → ℝ),
      HasScoreAt P θ u ∧ Measurable T ∧ (∀ᶠ t in 𝓝 θ, MemLp T 2 (P t)) ∧
      ContinuousAt (fun t ↦ ∫ z, T z ^ 2 ∂(P t)) θ ∧
      ((fun t ↦ ∫ z, T z ∂(P t)) =ᶠ[𝓝 θ] g) ∧
      0 < deriv g θ ^ 2 ∧ deriv g θ ^ 2 < variance T (P θ) * (fisherInfo P θ).toReal := by
  let P : ℝ → Measure (Bool × Bool) :=
    fun t ↦ (bernoulliParamMeasure t).prod (bernoulliParamMeasure t)
  let T : Bool × Bool → ℝ := fun z ↦ bernoulliIndicator z.1
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hB := hasScoreAt_bernoulliParamMeasure hmem; have hP : HasScoreAt P (1 / 2) _ := hB.prod hB
  have hg : (fun t ↦ ∫ z, T z ∂(P t)) =ᶠ[𝓝 (1 / 2 : ℝ)] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    have : IsProbabilityMeasure (bernoulliParamMeasure t) :=
      isProbabilityMeasure_bernoulliParamMeasure ⟨ht.1.le, ht.2.le⟩
    dsimp [P, T]
    rw [integral_fun_fst bernoulliIndicator, probReal_univ, one_smul,
      integral_bernoulliIndicator_bernoulliParamMeasure ht.1.le]
  have hsq_ev : (fun t ↦ ∫ z, T z ^ 2 ∂(P t)) =ᶠ[𝓝 (1 / 2 : ℝ)] id := by
    dsimp [T]; simp_rw [bernoulliIndicator_sq]; exact hg
  have hvar : variance T (P (1 / 2)) = 1 / 4 := by
    have : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2)) :=
      isProbabilityMeasure_bernoulliParamMeasure ⟨hmem.1.le, hmem.2.le⟩
    rw [measurePreserving_fst.variance_fun_comp Measurable.of_discrete.aemeasurable,
      variance_bernoulliIndicator_bernoulliParamMeasure ⟨hmem.1.le, hmem.2.le⟩]; norm_num
  have hfi : (fisherInfo P (1 / 2)).toReal = 8 := by
    rw [hB.fisherInfo_prod hB, fisherInfo_bernoulliParamMeasure hmem,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨P, 1 / 2, _, T, id, hP, Measurable.of_discrete,
    Eventually.of_forall fun _ ↦ MemLp.of_discrete,
    continuousAt_id.congr_of_eventuallyEq hsq_ev, hg, ?_, ?_⟩
  · rw [(hasDerivAt_id (1 / 2 : ℝ)).deriv]; norm_num
  · rw [(hasDerivAt_id (1 / 2 : ℝ)).deriv, hvar, hfi]; norm_num

end BernoulliEfficiencyAndWitnesses

end InformationTheory
