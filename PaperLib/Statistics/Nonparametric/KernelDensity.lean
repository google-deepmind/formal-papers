module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Parzen–Rosenblatt Kernel Density Estimation and Smoothness Rates

Univariate smoothing kernels, rescaled convolutions, and the Parzen–Rosenblatt KDE over finite
empirical measures (`TauCeti.Probability.empiricalFiniteMeasure` and
`TauCeti.Probability.empiricalMeasureOfFintype`): mass preservation, second-moment positivity
barrier, Bochner–Parzen consistency, Hölder bias ($h^\beta$, $h^{1 + \alpha}$), exact variance,
bias–variance MSE identity, and minimax rates $|\kappa|^{-2\beta / (2\beta + 1)}$.

## Main declarations

- `ProbabilityTheory.IsDensityKernel`, `ProbabilityTheory.IsSecondOrderKernel`,
  `ProbabilityTheory.scaledKernel`, `ProbabilityTheory.parzenRosenblattKDE`: smoothing kernels,
  bandwidth rescaling $K_h(u) = h^{-1} K(u / h)$, and Parzen–Rosenblatt KDE.
- `ProbabilityTheory.parzenRosenblattKDE_eq_integral_empiricalMeasureOfFintype`,
  `ProbabilityTheory.IsDensityKernel.integral_parzenRosenblattKDE_eq_one`,
  `ProbabilityTheory.IsDensityKernel.isProbabilityMeasure_withDensity_parzenRosenblattKDE`,
  `ProbabilityTheory.IsDensityKernel.integral_sq_mul_pos`, `ProbabilityTheory.rectKernel`,
  `ProbabilityTheory.legendreOrderFourKernel`, `ProbabilityTheory.unitBoxcarKernel`: empirical
  convolution, mass preservation, second-moment barrier, and separation witnesses.
- `ProbabilityTheory.integral_parzenRosenblattKDE_eq_integral_mul`,
  `ProbabilityTheory.tendsto_integral_parzenRosenblattKDE_nhdsGT_zero`,
  `ProbabilityTheory.abs_integral_parzenRosenblattKDE_sub_le_of_holder`,
  `ProbabilityTheory.abs_integral_parzenRosenblattKDE_sub_le_of_hasDerivAt_holder`,
  `ProbabilityTheory.variance_parzenRosenblattKDE`,
  `ProbabilityTheory.integral_parzenRosenblattKDE_sub_sq`,
  `ProbabilityTheory.integral_parzenRosenblattKDE_sub_sq_le_of_holder`,
  `ProbabilityTheory.integral_parzenRosenblattKDE_sub_sq_le_of_hasDerivAt_holder`: Bochner–Parzen
  consistency, Hölder bias, exact variance, MSE identity, and minimax rates.

## References

* Youssou Ciss, El hadji Deme, Hamza Dhaker, *Some improvement on non-parametric estimation of
  income distribution and poverty index*, arXiv:1909.06476 (2019) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Smoothing kernels, rescaled convolutions, and the Parzen–Rosenblatt estimator -/

/-- A function $K : \mathbb{R} \to \mathbb{R}$ is a probability density kernel if it is Lebesgue
integrable on $\mathbb{R}$, pointwise nonnegative, and satisfies $\int_{\mathbb{R}} K = 1$. -/
def IsDensityKernel (K : ℝ → ℝ) : Prop :=
  Integrable K volume ∧ (∀ u, 0 ≤ K u) ∧ ∫ u, K u = 1

/-- Unfolding lemma for `IsDensityKernel`. -/
lemma isDensityKernel_def (K : ℝ → ℝ) :
    IsDensityKernel K = (Integrable K volume ∧ (∀ u, 0 ≤ K u) ∧ ∫ u, K u = 1) := rfl

/-- Characterization of `IsDensityKernel`. -/
@[simp, grind =] lemma isDensityKernel_iff {K : ℝ → ℝ} :
    IsDensityKernel K ↔ Integrable K volume ∧ (∀ u, 0 ≤ K u) ∧ ∫ u, K u = 1 := Iff.rfl

/-- Every probability density kernel is Lebesgue integrable on $\mathbb{R}$. -/
lemma IsDensityKernel.integrable {K : ℝ → ℝ} (hK : IsDensityKernel K) : Integrable K volume := hK.1

/-- Every probability density kernel is pointwise nonnegative on $\mathbb{R}$. -/
lemma IsDensityKernel.nonneg {K : ℝ → ℝ} (hK : IsDensityKernel K) (u : ℝ) : 0 ≤ K u := hK.2.1 u

/-- Every probability density kernel has total Lebesgue integral equal to $1$. -/
lemma IsDensityKernel.integral_eq_one {K : ℝ → ℝ} (hK : IsDensityKernel K) : ∫ u, K u = 1 := hK.2.2

/-- Reflecting a probability density kernel across the origin preserves `IsDensityKernel`. -/
lemma IsDensityKernel.comp_neg {K : ℝ → ℝ} (hK : IsDensityKernel K) :
    IsDensityKernel (fun u ↦ K (-u)) :=
  ⟨hK.integrable.comp_neg, fun u ↦ hK.nonneg (-u),
    (integral_neg_eq_self K volume).trans hK.integral_eq_one⟩

/-- Weighting Lebesgue measure by `ENNReal.ofReal ∘ K` yields a Borel probability measure whenever
$K$ is a probability density kernel. -/
theorem IsDensityKernel.isProbabilityMeasure_withDensity {K : ℝ → ℝ} (hK : IsDensityKernel K) :
    IsProbabilityMeasure (volume.withDensity fun u ↦ ENNReal.ofReal (K u)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hK.integrable (ae_of_all _ hK.nonneg),
    hK.integral_eq_one, ENNReal.ofReal_one]⟩

/-- A function $K : \mathbb{R} \to \mathbb{R}$ is a second-order smoothing kernel if $K \in L^1$
with $\int K = 1$, $u \mapsto u K(u)$ is integrable with $\int u K(u) = 0$, and $u \mapsto u^2 K(u)$
is Lebesgue integrable on $\mathbb{R}$. -/
def IsSecondOrderKernel (K : ℝ → ℝ) : Prop :=
  Integrable K volume ∧ ∫ u, K u = 1 ∧ Integrable (fun u ↦ u * K u) volume ∧
    (∫ u, u * K u = 0) ∧ Integrable (fun u ↦ u ^ 2 * K u) volume

/-- Unfolding lemma for `IsSecondOrderKernel`. -/
lemma isSecondOrderKernel_def (K : ℝ → ℝ) : IsSecondOrderKernel K =
    (Integrable K volume ∧ ∫ u, K u = 1 ∧ Integrable (fun u ↦ u * K u) volume ∧
      (∫ u, u * K u = 0) ∧ Integrable (fun u ↦ u ^ 2 * K u) volume) := rfl

/-- Characterization of `IsSecondOrderKernel`. -/
@[simp, grind =] lemma isSecondOrderKernel_iff {K : ℝ → ℝ} : IsSecondOrderKernel K ↔
    Integrable K volume ∧ ∫ u, K u = 1 ∧ Integrable (fun u ↦ u * K u) volume ∧
      (∫ u, u * K u = 0) ∧ Integrable (fun u ↦ u ^ 2 * K u) volume := Iff.rfl

/-- Every second-order smoothing kernel is Lebesgue integrable on $\mathbb{R}$. -/
lemma IsSecondOrderKernel.integrable {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    Integrable K volume := hK.1

/-- Every second-order smoothing kernel has unit total Lebesgue integral. -/
lemma IsSecondOrderKernel.integral_eq_one {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    ∫ u, K u = 1 := hK.2.1

/-- Every second-order smoothing kernel has Lebesgue integrable first moment $u K(u)$. -/
lemma IsSecondOrderKernel.integrable_id_mul {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    Integrable (fun u ↦ u * K u) volume := hK.2.2.1

/-- Every second-order smoothing kernel has vanishing first moment $\int u K(u) = 0$. -/
lemma IsSecondOrderKernel.integral_id_mul_eq_zero {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    ∫ u, u * K u = 0 := hK.2.2.2.1

/-- Every second-order smoothing kernel has Lebesgue integrable second moment $u^2 K(u)$. -/
lemma IsSecondOrderKernel.integrable_sq_mul {K : ℝ → ℝ} (hK : IsSecondOrderKernel K) :
    Integrable (fun u ↦ u ^ 2 * K u) volume := hK.2.2.2.2

/-- Any even integrable kernel ($K(-u) = K(u)$) with unit integral and integrable first and second
moments has vanishing first moment and is therefore a second-order smoothing kernel. -/
lemma isSecondOrderKernel_of_even {K : ℝ → ℝ} (heven : ∀ u, K (-u) = K u)
    (hK : Integrable K volume) (hone : ∫ u, K u = 1) (hK1 : Integrable (fun u ↦ u * K u) volume)
    (hK2 : Integrable (fun u ↦ u ^ 2 * K u) volume) : IsSecondOrderKernel K := by
  refine ⟨hK, hone, hK1, ?_, hK2⟩
  have hneg : ∫ u, u * K u = -(∫ u, u * K u) := by
    nth_rw 1 [← integral_neg_eq_self (fun u ↦ u * K u) volume]
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [heven])
  linarith

/-- Bandwidth-rescaled smoothing kernel $K_h(u) = h^{-1} K(u / h)$ on $\mathbb{R}$ ($0$ at
$h = 0$). -/
def scaledKernel (K : ℝ → ℝ) (h u : ℝ) : ℝ := h⁻¹ * K (u / h)

/-- Unfolding lemma for `scaledKernel`. -/
lemma scaledKernel_def (K : ℝ → ℝ) (h : ℝ) : scaledKernel K h = fun u ↦ h⁻¹ * K (u / h) := rfl

/-- Pointwise evaluation of `scaledKernel`. -/
@[simp, grind =] lemma scaledKernel_apply (K : ℝ → ℝ) (h u : ℝ) :
    scaledKernel K h u = h⁻¹ * K (u / h) := rfl

/-- Borel measurability of `scaledKernel K h` for measurable $K$ and any $h \in \mathbb{R}$. -/
lemma measurable_scaledKernel {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) :
    Measurable (scaledKernel K h) := measurable_const.mul (hK.comp (measurable_id.div_const h))

/-- Pointwise nonnegativity of `scaledKernel K h` for $K \ge 0$ and $h \ge 0$. -/
lemma scaledKernel_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    0 ≤ scaledKernel K h u := mul_nonneg (inv_nonneg.mpr hh) (hK (u / h))

/-- For any integrable kernel $K$ and $h > 0$, `scaledKernel K h` is Lebesgue integrable. -/
theorem integrable_scaledKernel {K : ℝ → ℝ} (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) :
    Integrable (scaledKernel K h) volume := (hK.comp_div hh.ne').const_mul h⁻¹

/-- Rescaling by $h > 0$ preserves total Lebesgue integral: $\int K_h = \int K$. -/
theorem integral_scaledKernel (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ u, scaledKernel K h u = ∫ u, K u := by
  simp only [scaledKernel_apply]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hh, smul_eq_mul,
    inv_mul_cancel_left₀ hh.ne']

/-- Rescaling a probability density kernel by $h > 0$ yields a probability density kernel. -/
theorem IsDensityKernel.scaledKernel {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : ℝ} (hh : 0 < h) :
    IsDensityKernel (scaledKernel K h) :=
  ⟨integrable_scaledKernel hK.integrable hh, scaledKernel_nonneg hK.nonneg hh.le,
    (integral_scaledKernel K hh).trans hK.integral_eq_one⟩

/-- The Parzen–Rosenblatt kernel density estimator $\hat{f}_{K, h}(x; t) = |\kappa|^{-1}
\sum_{i \in \kappa} K_h(t - x_i)$ for finite sample $x : \kappa \to \mathbb{R}$ and $h \in
\mathbb{R}$. -/
def parzenRosenblattKDE {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (t : ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, scaledKernel K h (t - x i)

/-- Unfolding lemma for `parzenRosenblattKDE`. -/
lemma parzenRosenblattKDE_def {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) :
    parzenRosenblattKDE K h x =
      fun t ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, scaledKernel K h (t - x i) := rfl

/-- Pointwise evaluation of `parzenRosenblattKDE`. -/
@[simp, grind =] lemma parzenRosenblattKDE_apply {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ)
    (x : κ → ℝ) (t : ℝ) : parzenRosenblattKDE K h x t =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, scaledKernel K h (t - x i) := rfl

/-- Over an empty sample index set, `parzenRosenblattKDE` vanishes identically. -/
@[grind =] lemma parzenRosenblattKDE_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ] (K : ℝ → ℝ)
    (h : ℝ) (x : κ → ℝ) (t : ℝ) : parzenRosenblattKDE K h x t = 0 := by simp

/-- Reindexing a finite sample along an equivalence leaves `parzenRosenblattKDE` unchanged. -/
theorem parzenRosenblattKDE_comp_equiv {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ' ≃ κ)
    (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (t : ℝ) :
    parzenRosenblattKDE K h (x ∘ e) t = parzenRosenblattKDE K h x t := by
  simp only [parzenRosenblattKDE_apply, Function.comp_apply, Fintype.card_congr e]
  rw [e.sum_comp (fun i ↦ scaledKernel K h (t - x i))]

/-- Spatial Borel measurability of `parzenRosenblattKDE K h x` for measurable $K$. -/
lemma measurable_parzenRosenblattKDE {κ : Type*} [Fintype κ] {K : ℝ → ℝ} (hK : Measurable K)
    (h : ℝ) (x : κ → ℝ) : Measurable (parzenRosenblattKDE K h x) :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun _ _ ↦
    (measurable_scaledKernel hK h).comp (measurable_id.sub measurable_const)

/-- Sample-space measurability of $\omega \mapsto \hat{f}_{K, h}(X(\omega); t)$ for measurable $K$
and $X_i$. -/
lemma measurable_parzenRosenblattKDE_sample {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (t : ℝ) : Measurable fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_scaledKernel hK h).comp (measurable_const.sub (hX i))

/-! ### Empirical measure bridge, mass preservation, and the second-moment barrier -/

/-- Convolution representation of `parzenRosenblattKDE` against `empiricalFiniteMeasure`. -/
theorem parzenRosenblattKDE_eq_integral_empiricalFiniteMeasure {κ : Type*} [Fintype κ]
    (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (t : ℝ) :
    parzenRosenblattKDE K h x t =
      ∫ y, scaledKernel K h (t - y) ∂(empiricalFiniteMeasure x : Measure ℝ) := by
  rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul,
    parzenRosenblattKDE_apply]

/-- Convolution representation of `parzenRosenblattKDE` against `empiricalMeasureOfFintype`. -/
theorem parzenRosenblattKDE_eq_integral_empiricalMeasureOfFintype {κ : Type*} [Fintype κ]
    [Nonempty κ] (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (t : ℝ) :
    parzenRosenblattKDE K h x t =
      ∫ y, scaledKernel K h (t - y) ∂(empiricalMeasureOfFintype x : Measure ℝ) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    parzenRosenblattKDE_eq_integral_empiricalFiniteMeasure]

/-- For a probability density kernel $K$ and $h > 0$, `parzenRosenblattKDE K h x` is nonnegative. -/
theorem parzenRosenblattKDE_nonneg {κ : Type*} [Fintype κ] {K : ℝ → ℝ} (hK : IsDensityKernel K)
    {h : ℝ} (hh : 0 < h) (x : κ → ℝ) (t : ℝ) : 0 ≤ parzenRosenblattKDE K h x t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) <|
    Finset.sum_nonneg fun i _ ↦ scaledKernel_nonneg hK.nonneg hh.le (t - x i)

/-- For any integrable kernel $K$ and $h > 0$, `parzenRosenblattKDE K h x` is integrable. -/
theorem integrable_parzenRosenblattKDE {κ : Type*} [Fintype κ] {K : ℝ → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    Integrable (parzenRosenblattKDE K h x) volume :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_scaledKernel hK hh).comp_sub_right (x i)).const_mul _

/-- Over a nonempty finite sample $x : \kappa \to \mathbb{R}$, any Lebesgue integrable kernel $K$
and $h > 0$ satisfy $\int_{\mathbb{R}} \hat{f}_{K, h}(x; t)\,\mathrm{d}t = \int_{\mathbb{R}} K$. -/
theorem integral_parzenRosenblattKDE {κ : Type*} [Fintype κ] [Nonempty κ] {K : ℝ → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    ∫ t, parzenRosenblattKDE K h x t = ∫ u, K u := by
  simp only [parzenRosenblattKDE_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_scaledKernel hK hh).comp_sub_right (x i)]
  have h_val : ∀ i ∈ (Finset.univ : Finset κ), ∫ t, scaledKernel K h (t - x i) = ∫ u, K u :=
    fun i _ ↦ (integral_sub_right_eq_self (scaledKernel K h) (x i)).trans
      (integral_scaledKernel K hh)
  rw [Finset.sum_congr rfl h_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Over a nonempty finite sample, if $K$ is a probability density kernel and $h > 0$, then
$\int_{\mathbb{R}} \hat{f}_{K, h}(x; t)\,\mathrm{d}t = 1$. -/
theorem IsDensityKernel.integral_parzenRosenblattKDE_eq_one {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    ∫ t, parzenRosenblattKDE K h x t = 1 :=
  (integral_parzenRosenblattKDE hK.integrable hh x).trans hK.integral_eq_one

/-- Over a nonempty finite sample, if $K$ is a probability density kernel and $h > 0$, then
`parzenRosenblattKDE K h x` is itself a probability density kernel. -/
theorem IsDensityKernel.isDensityKernel_parzenRosenblattKDE {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : ℝ} (hh : 0 < h) (x : κ → ℝ) :
    IsDensityKernel (parzenRosenblattKDE K h x) :=
  ⟨integrable_parzenRosenblattKDE hK.integrable hh x, parzenRosenblattKDE_nonneg hK hh x,
    hK.integral_parzenRosenblattKDE_eq_one hh x⟩

/-- Over a nonempty finite sample, weighting Lebesgue measure by `parzenRosenblattKDE K h x`
yields a Borel probability measure when $K$ is a probability density kernel and $h > 0$. -/
theorem IsDensityKernel.isProbabilityMeasure_withDensity_parzenRosenblattKDE {κ : Type*}
    [Fintype κ] [Nonempty κ] {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : ℝ} (hh : 0 < h)
    (x : κ → ℝ) : IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal (parzenRosenblattKDE K h x t)) :=
  (hK.isDensityKernel_parzenRosenblattKDE hh x).isProbabilityMeasure_withDensity

/-- **Second-moment order barrier**: every probability density kernel $K$ with integrable second
moment satisfies $\int_{\mathbb{R}} u^2 K(u)\,\mathrm{d}u > 0$. -/
theorem IsDensityKernel.integral_sq_mul_pos {K : ℝ → ℝ} (hK : IsDensityKernel K)
    (hK2 : Integrable (fun u ↦ u ^ 2 * K u) volume) : 0 < ∫ u, u ^ 2 * K u := by
  have hnn : ∀ u, 0 ≤ u ^ 2 * K u := fun u ↦ mul_nonneg (sq_nonneg u) (hK.nonneg u)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 ↦ ?_
  have hae : (fun u ↦ u ^ 2 * K u) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hK2).mp h0.symm
  have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  have hK0 : K =ᵐ[volume] 0 := by
    filter_upwards [hae, hne0] with u hu hu0
    exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 hu0)
  have hint0 : ∫ u, K u = 0 := by rw [integral_congr_ae hK0]; simp
  linarith [hK.integral_eq_one]

/-- Every probability density kernel with integrable second moment has nonzero second moment. -/
theorem IsDensityKernel.integral_sq_mul_ne_zero {K : ℝ → ℝ} (hK : IsDensityKernel K)
    (hK2 : Integrable (fun u ↦ u ^ 2 * K u) volume) : ∫ u, u ^ 2 * K u ≠ 0 :=
  (hK.integral_sq_mul_pos hK2).ne'

/-- No kernel with integrable vanishing second moment can be a probability density kernel. -/
theorem not_isDensityKernel_of_integral_sq_mul_eq_zero {K : ℝ → ℝ}
    (hK2 : Integrable (fun u ↦ u ^ 2 * K u) volume) (h0 : ∫ u, u ^ 2 * K u = 0) :
    ¬ IsDensityKernel K := fun hK ↦ hK.integral_sq_mul_ne_zero hK2 h0

private lemma integrable_indicator_Icc_of_continuous {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable ((Set.Icc a b).indicator g) volume :=
  hg.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integral_indicator_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u, (Set.Icc a b).indicator g u = ∫ u in a..b, g u := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma mul_indicator_eq {s : Set ℝ} (f g : ℝ → ℝ) :
    (fun u ↦ f u * s.indicator g u) = s.indicator (fun u ↦ f u * g u) := by
  ext u; by_cases hu : u ∈ s <;> simp [hu]

private lemma indicator_Icc_symm_even {g : ℝ → ℝ} (hg : ∀ u, g (-u) = g u) (u : ℝ) :
    (Set.Icc (-1 : ℝ) 1).indicator g (-u) = (Set.Icc (-1 : ℝ) 1).indicator g u := by
  have hmem : -u ∈ Set.Icc (-1 : ℝ) 1 ↔ u ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
     fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, hg]
  · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]

private lemma isSecondOrderKernel_indicator_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ u, g (-u) = g u) (hone : ∫ u in (-1 : ℝ)..1, g u = 1) :
    IsSecondOrderKernel ((Set.Icc (-1 : ℝ) 1).indicator g) :=
  isSecondOrderKernel_of_even (indicator_Icc_symm_even heven)
    (integrable_indicator_Icc_of_continuous hg)
    ((integral_indicator_Icc_eq_intervalIntegral (by norm_num) g).trans hone)
    (mul_indicator_eq id g ▸ integrable_indicator_Icc_of_continuous (continuous_id.mul hg))
    (mul_indicator_eq _ g ▸ integrable_indicator_Icc_of_continuous ((continuous_pow 2).mul hg))

/-- The rectangular (boxcar) kernel $K_{\mathrm{rect}}(u) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(u)$. -/
def rectKernel (u : ℝ) : ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) u

/-- Unfolding lemma for `rectKernel`. -/
lemma rectKernel_def :
    rectKernel = fun u ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) u := rfl

/-- Pointwise evaluation of `rectKernel`. -/
@[simp, grind =] lemma rectKernel_apply (u : ℝ) :
    rectKernel u = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) u := rfl

/-- Borel measurability of `rectKernel`. -/
lemma measurable_rectKernel : Measurable rectKernel := measurable_const.indicator measurableSet_Icc

/-- The rectangular kernel $K_{\mathrm{rect}}$ is a probability density kernel. -/
theorem isDensityKernel_rectKernel : IsDensityKernel rectKernel := by
  refine ⟨integrable_indicator_Icc_of_continuous continuous_const,
    fun u ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) u, ?_⟩
  rw [rectKernel_def, integral_indicator_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral.integral_const]; norm_num

/-- The rectangular kernel $K_{\mathrm{rect}}$ is a second-order smoothing kernel. -/
theorem isSecondOrderKernel_rectKernel : IsSecondOrderKernel rectKernel :=
  isSecondOrderKernel_indicator_Icc continuous_const (fun _ ↦ rfl)
    (by rw [intervalIntegral.integral_const]; norm_num)

/-- The rectangular kernel $K_{\mathrm{rect}}$ has second moment $\frac{1}{3}$. -/
theorem integral_sq_mul_rectKernel : ∫ u, u ^ 2 * rectKernel u = 1 / 3 := by
  rw [rectKernel_def, mul_indicator_eq, integral_indicator_Icc_eq_intervalIntegral (by norm_num)]
  simp only [mul_comm _ (1 / 2 : ℝ)]
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- The fourth-order Legendre polynomial kernel
$K_{\mathrm{leg}}(u) = \frac{3}{8}(3 - 5u^2)\mathbf{1}_{[-1, 1]}(u)$. -/
def legendreOrderFourKernel (u : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun v ↦ (3 / 8 : ℝ) * (3 - 5 * v ^ 2)) u

/-- Unfolding lemma for `legendreOrderFourKernel`. -/
lemma legendreOrderFourKernel_def : legendreOrderFourKernel =
    fun u ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun v ↦ (3 / 8 : ℝ) * (3 - 5 * v ^ 2)) u := rfl

/-- Pointwise evaluation of `legendreOrderFourKernel`. -/
@[simp, grind =] lemma legendreOrderFourKernel_apply (u : ℝ) : legendreOrderFourKernel u =
    (Set.Icc (-1 : ℝ) 1).indicator (fun v ↦ (3 / 8 : ℝ) * (3 - 5 * v ^ 2)) u := rfl

/-- Borel measurability of `legendreOrderFourKernel`. -/
lemma measurable_legendreOrderFourKernel : Measurable legendreOrderFourKernel :=
  (Continuous.measurable (by fun_prop)).indicator measurableSet_Icc

/-- The fourth-order Legendre kernel $K_{\mathrm{leg}}$ is a second-order smoothing kernel. -/
theorem isSecondOrderKernel_legendreOrderFourKernel :
    IsSecondOrderKernel legendreOrderFourKernel := by
  refine isSecondOrderKernel_indicator_Icc (by fun_prop) (fun u ↦ by ring) ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- The signed fourth-order Legendre kernel $K_{\mathrm{leg}}$ has vanishing second moment. -/
theorem integral_sq_mul_legendreOrderFourKernel :
    ∫ u, u ^ 2 * legendreOrderFourKernel u = 0 := by
  have h2 : (fun u : ℝ ↦ u ^ 2 * ((3 / 8 : ℝ) * (3 - 5 * u ^ 2))) =
      fun u ↦ (9 / 8 : ℝ) * u ^ 2 - (15 / 8 : ℝ) * u ^ 4 := funext fun u ↦ by ring
  rw [legendreOrderFourKernel_def, mul_indicator_eq, h2,
    integral_indicator_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]; norm_num

/-- The fourth-order Legendre kernel $K_{\mathrm{leg}}$ is not a probability density kernel. -/
theorem not_isDensityKernel_legendreOrderFourKernel : ¬ IsDensityKernel legendreOrderFourKernel :=
  not_isDensityKernel_of_integral_sq_mul_eq_zero
    isSecondOrderKernel_legendreOrderFourKernel.integrable_sq_mul
    integral_sq_mul_legendreOrderFourKernel

/-- The one-sided unit-interval boxcar kernel $\mathbf{1}_{[0, 1]}(u)$. -/
def unitBoxcarKernel (u : ℝ) : ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u

/-- Unfolding lemma for `unitBoxcarKernel`. -/
lemma unitBoxcarKernel_def :
    unitBoxcarKernel = fun u ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u := rfl

/-- Pointwise evaluation of `unitBoxcarKernel`. -/
@[simp, grind =] lemma unitBoxcarKernel_apply (u : ℝ) :
    unitBoxcarKernel u = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u := rfl

/-- Borel measurability of `unitBoxcarKernel`. -/
lemma measurable_unitBoxcarKernel : Measurable unitBoxcarKernel :=
  measurable_const.indicator measurableSet_Icc

/-- The one-sided boxcar kernel $\mathbf{1}_{[0, 1]}$ is a probability density kernel. -/
theorem isDensityKernel_unitBoxcarKernel : IsDensityKernel unitBoxcarKernel := by
  refine ⟨integrable_indicator_Icc_of_continuous continuous_const,
    fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u, ?_⟩
  rw [unitBoxcarKernel_def, integral_indicator_Icc_eq_intervalIntegral zero_le_one,
    intervalIntegral.integral_const]; norm_num

/-- The one-sided unit-interval boxcar kernel has first moment $\frac{1}{2}$. -/
theorem integral_id_mul_unitBoxcarKernel : ∫ u, u * unitBoxcarKernel u = 1 / 2 := by
  have h1 : (fun u : ℝ ↦ u * (1 : ℝ)) = fun u ↦ u ^ 1 := funext fun u ↦ by ring
  rw [unitBoxcarKernel_def, mul_indicator_eq, h1,
    integral_indicator_Icc_eq_intervalIntegral zero_le_one, integral_pow]; norm_num

/-- The one-sided unit-interval boxcar kernel is not a second-order smoothing kernel. -/
theorem not_isSecondOrderKernel_unitBoxcarKernel : ¬ IsSecondOrderKernel unitBoxcarKernel := by
  intro h; linarith [h.integral_id_mul_eq_zero, integral_id_mul_unitBoxcarKernel]

/-- Existence of a kernel that is both a probability density kernel and second-order. -/
theorem exists_isDensityKernel_and_isSecondOrderKernel :
    ∃ K : ℝ → ℝ, IsDensityKernel K ∧ IsSecondOrderKernel K :=
  ⟨rectKernel, isDensityKernel_rectKernel, isSecondOrderKernel_rectKernel⟩

/-- Existence of a second-order smoothing kernel that is not a probability density kernel. -/
theorem exists_isSecondOrderKernel_and_not_isDensityKernel :
    ∃ K, IsSecondOrderKernel K ∧ ¬ IsDensityKernel K :=
  ⟨legendreOrderFourKernel, isSecondOrderKernel_legendreOrderFourKernel,
    not_isDensityKernel_legendreOrderFourKernel⟩

/-- Existence of a probability density kernel that is not a second-order smoothing kernel. -/
theorem exists_isDensityKernel_and_not_isSecondOrderKernel :
    ∃ K : ℝ → ℝ, IsDensityKernel K ∧ ¬ IsSecondOrderKernel K :=
  ⟨unitBoxcarKernel, isDensityKernel_unitBoxcarKernel, not_isSecondOrderKernel_unitBoxcarKernel⟩

/-! ### Convolution expectation and Bochner–Parzen pointwise asymptotic unbiasedness -/

private lemma integral_sub_div_mul_eq (G f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    h⁻¹ * ∫ y, G ((t - y) / h) * f y = ∫ u, G u * f (t - h * u) := by
  have h1 : ∫ y, G ((t - y) / h) * f y = ∫ v, G (v / h) * f (t - v) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ G ((t - y) / h) * f y) volume t).symm
  have h2 : (fun v ↦ G (v / h) * f (t - v)) = fun v ↦ (fun u ↦ G u * f (t - h * u)) (v / h) :=
    funext fun v ↦ by dsimp only; rw [mul_div_cancel₀ _ hh.ne']
  rw [h1, h2, Measure.integral_comp_div (fun u ↦ G u * f (t - h * u)) h, abs_of_pos hh,
    smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

private lemma integral_comp_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {G : ℝ → ℝ}
    (hG_meas : Measurable G) (c h t : ℝ) :
    ∫ ω, c * G ((t - X ω) / h) ∂μ = c * ∫ y, G ((t - y) / h) * f y := by
  have hg_meas : Measurable fun y ↦ c * G ((t - y) / h) :=
    measurable_const.mul (hG_meas.comp ((measurable_const.sub measurable_id).div_const h))
  change ∫ ω, ((fun y ↦ c * G ((t - y) / h)) ∘ X) ω ∂μ = _
  rw [Function.comp_def, ← integral_map hX.aemeasurable hg_meas.aestronglyMeasurable, hQ,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg), ← integral_const_mul]
  exact congrArg (integral volume) (funext fun y ↦ by simp only [smul_eq_mul]; ring)

private lemma integrable_scaledKernel_sub_single {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M) (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_int : Integrable K volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : Integrable (fun ω ↦ scaledKernel K h (t - X ω)) μ := by
  have hg_meas : Measurable fun y ↦ scaledKernel K h (t - y) :=
    (measurable_scaledKernel hK_meas h).comp (measurable_const.sub measurable_id)
  change Integrable ((fun y ↦ scaledKernel K h (t - y)) ∘ X) μ
  rw [← integrable_map_measure hg_meas.aestronglyMeasurable hX.aemeasurable, hQ,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)]
  refine (((integrable_scaledKernel hK_int hh).comp_sub_left t).norm.const_mul M).mono'
    (hf_meas.smul hg_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [smul_eq_mul, norm_mul, Real.norm_eq_abs (f y), abs_of_nonneg (hf_nonneg y)]
  exact mul_le_mul_of_nonneg_right (hf_le y) (norm_nonneg _)

/-- Under measurable observations $(X_i)_{i \in \kappa}$ with marginal density $0 \le f \le M$ and
measurable integrable $K$ ($h > 0$), $\omega \mapsto \hat{f}_{K, h}(X(\omega); t)$ is
$\mu$-integrable. -/
theorem integrable_parzenRosenblattKDE_sample {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_int : Integrable K volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : Integrable (fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t) μ :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_scaledKernel_sub_single (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_int hh
      t).const_mul _

/-- **Bochner–Parzen lemma** ($h \to 0$ form): if $K \in L^1(\mathbb{R})$ has unit integral and
$f : \mathbb{R} \to \mathbb{R}$ is Borel measurable, bounded ($|f(y)| \le M$), and continuous at
$t$, then $\lim_{h \to 0} \int_{\mathbb{R}} K(u) f(t - h u)\,\mathrm{d}u = f(t)$. -/
theorem tendsto_integral_mul_sub_nhds_zero {K f : ℝ → ℝ} (hK_int : Integrable K volume)
    (hK_one : ∫ u, K u = 1) (hf_meas : Measurable f) {M : ℝ} (hf_le : ∀ y, |f y| ≤ M) {t : ℝ}
    (hf_cont : ContinuousAt f t) :
    Tendsto (fun h : ℝ ↦ ∫ u, K u * f (t - h * u)) (𝓝 0) (𝓝 (f t)) := by
  have hlim : ∫ u, K u * f t = f t := by rw [integral_mul_const, hK_one, one_mul]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ M * ‖K u‖)
    (Eventually.of_forall fun h ↦ hK_int.1.mul (hf_meas.comp
      (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ ae_of_all _ fun u ↦ ?_)
    (hK_int.norm.const_mul M) (ae_of_all _ fun u ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
  · have h_sub : Tendsto (fun h : ℝ ↦ t - h * u) (𝓝 0) (𝓝 t) := by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ ↦ t - h * u) 0)
    exact tendsto_const_nhds.mul (hf_cont.tendsto.comp h_sub)

/-- **Bochner–Parzen lemma** ($h \to 0^+$ form): under the same assumptions,
$\lim_{h \to 0^+} \int_{\mathbb{R}} K(u)\,f(t - h u)\,\mathrm{d}u = f(t)$. -/
theorem tendsto_integral_mul_sub_nhdsGT_zero {K f : ℝ → ℝ} (hK_int : Integrable K volume)
    (hK_one : ∫ u, K u = 1) (hf_meas : Measurable f) {M : ℝ} (hf_le : ∀ y, |f y| ≤ M) {t : ℝ}
    (hf_cont : ContinuousAt f t) :
    Tendsto (fun h : ℝ ↦ ∫ u, K u * f (t - h * u)) (𝓝[>] 0) (𝓝 (f t)) :=
  (tendsto_integral_mul_sub_nhds_zero hK_int hK_one hf_meas hf_le hf_cont).mono_left
    nhdsWithin_le_nhds

/-- Filter/sequence form of the Bochner–Parzen lemma along any family $b$ converging to $0$. -/
theorem tendsto_integral_mul_sub_of_tendsto_zero {ι : Type*} {l : Filter ι} {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 0)) {K f : ℝ → ℝ} (hK_int : Integrable K volume)
    (hK_one : ∫ u, K u = 1) (hf_meas : Measurable f) {M : ℝ} (hf_le : ∀ y, |f y| ≤ M) {t : ℝ}
    (hf_cont : ContinuousAt f t) :
    Tendsto (fun n ↦ ∫ u, K u * f (t - b n * u)) l (𝓝 (f t)) :=
  (tendsto_integral_mul_sub_nhds_zero hK_int hK_one hf_meas hf_le hf_cont).comp hb

section NonemptySampleExpectation

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [Nonempty κ]

/-- Under a nonempty finite family $(X_i)_{i \in \kappa}$ of measurable observations with marginal
density $0 \le f \le M$, $\mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] =
h^{-1} \int_{\mathbb{R}} K((t - y) / h) f(y)\,\mathrm{d}y$. -/
theorem integral_parzenRosenblattKDE_eq_inv_mul_integral {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_int : Integrable K volume) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ = h⁻¹ * ∫ y, K ((t - y) / h) * f y := by
  simp only [parzenRosenblattKDE_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_scaledKernel_sub_single (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_int hh t]
  have h_val : ∀ i ∈ (Finset.univ : Finset κ),
      ∫ ω, scaledKernel K h (t - X i ω) ∂μ = h⁻¹ * ∫ y, K ((t - y) / h) * f y := fun i _ ↦
    integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) hK_meas h⁻¹ h t
  rw [Finset.sum_congr rfl h_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Under a nonempty finite family $(X_i)_{i \in \kappa}$ of measurable observations with marginal
density $0 \le f \le M$, $\mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] =
\int_{\mathbb{R}} K(u)\,f(t - h u)\,\mathrm{d}u$. -/
theorem integral_parzenRosenblattKDE_eq_integral_mul {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_int : Integrable K volume) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ = ∫ u, K u * f (t - h * u) :=
  (integral_parzenRosenblattKDE_eq_inv_mul_integral hX hf_meas hf_nonneg hf_le hQ hK_meas hK_int
    hh t).trans (integral_sub_div_mul_eq K f hh t)

/-- **Pointwise asymptotic unbiasedness of `parzenRosenblattKDE`**: under marginal density
$0 \le f \le M$ continuous at $t$ and measurable $K \in L^1(\mathbb{R})$ with unit integral,
$\lim_{h \to 0^+} \mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] = f(t)$. -/
theorem tendsto_integral_parzenRosenblattKDE_nhdsGT_zero {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1) {t : ℝ}
    (hf_cont : ContinuousAt f t) :
    Tendsto (fun h : ℝ ↦ ∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ) (𝓝[>] 0) (𝓝 (f t)) := by
  have habs : ∀ y, |f y| ≤ M := fun y ↦ (abs_of_nonneg (hf_nonneg y)).trans_le (hf_le y)
  refine (tendsto_integral_mul_sub_nhdsGT_zero hK_int hK_one hf_meas habs hf_cont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (integral_parzenRosenblattKDE_eq_integral_mul hX hf_meas hf_nonneg hf_le hQ hK_meas hK_int
    hh t).symm

/-- Sequential Bochner–Parzen consistency along any positive bandwidth sequence $b_n \to 0$. -/
theorem tendsto_integral_parzenRosenblattKDE_of_tendsto_zero {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1) {t : ℝ}
    (hf_cont : ContinuousAt f t) {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, parzenRosenblattKDE K (b n) (fun i ↦ X i ω) t ∂μ) atTop (𝓝 (f t)) :=
  (tendsto_integral_parzenRosenblattKDE_nhdsGT_zero hX hf_meas hf_nonneg hf_le hQ hK_meas hK_int
    hK_one hf_cont).comp (tendsto_nhdsWithin_iff.mpr ⟨hb_lim, Eventually.of_forall hb_pos⟩)

end NonemptySampleExpectation

/-! ### Hölder bias bounds, exact variance, bias–variance decomposition, and optimal MSE rate -/

/-- Deterministic convolution bias bound under Hölder regularity $|f(y) - f(t)| \le L |y - t|^\beta$
($h > 0$): $\bigl|\int K(u) f(t - h u)\,\mathrm{d}u - f(t)\bigr| \le
L h^\beta \int |u|^\beta |K(u)|\,\mathrm{d}u$. -/
theorem abs_integral_mul_sub_le_of_holder {K f : ℝ → ℝ} (hK_int : Integrable K volume)
    (hK_one : ∫ u, K u = 1) (hf_meas : Measurable f) {t L β : ℝ}
    (hf_hol : ∀ y, |f y - f t| ≤ L * |y - t| ^ β)
    (hKβ : Integrable (fun u ↦ |u| ^ β * |K u|) volume) {h : ℝ} (hh : 0 < h) :
    |(∫ u, K u * f (t - h * u)) - f t| ≤ L * h ^ β * ∫ u, |u| ^ β * |K u| := by
  have hpt : ∀ u : ℝ, ‖K u * (f (t - h * u) - f t)‖ ≤ L * h ^ β * (|u| ^ β * |K u|) := fun u ↦ by
    have hsub : |t - h * u - t| = h * |u| := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh]
    calc ‖K u * (f (t - h * u) - f t)‖ = |K u| * |f (t - h * u) - f t| := by
          rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |K u| * (L * |t - h * u - t| ^ β) :=
          mul_le_mul_of_nonneg_left (hf_hol (t - h * u)) (abs_nonneg _)
      _ = L * h ^ β * (|u| ^ β * |K u|) := by rw [hsub, Real.mul_rpow hh.le (abs_nonneg u)]; ring
  have hdiff_int : Integrable (fun u ↦ K u * (f (t - h * u) - f t)) volume :=
    (hKβ.const_mul (L * h ^ β)).mono' (hK_int.1.mul
      ((hf_meas.comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
        measurable_const).aestronglyMeasurable) (ae_of_all _ hpt)
  have hft_int : Integrable (fun u ↦ K u * f t) volume := hK_int.mul_const (f t)
  have hprod_int : Integrable (fun u ↦ K u * f (t - h * u)) volume := by
    have h_eq : (fun u ↦ K u * f (t - h * u)) =
        fun u ↦ K u * (f (t - h * u) - f t) + K u * f t := funext fun u ↦ by ring
    exact h_eq ▸ hdiff_int.add hft_int
  have h_id : (∫ u, K u * f (t - h * u)) - f t = ∫ u, K u * (f (t - h * u) - f t) := by
    have h_eq : (fun u ↦ K u * (f (t - h * u) - f t)) =
        fun u ↦ K u * f (t - h * u) - K u * f t := funext fun u ↦ by ring
    rw [h_eq, integral_sub hprod_int hft_int, integral_mul_const, hK_one, one_mul]
  rw [h_id, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hdiff_int.norm (hKβ.const_mul (L * h ^ β)) hpt).trans_eq (integral_const_mul _ _)

private lemma abs_sub_sub_mul_deriv_le_of_hasDerivAt_holder {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) {t L α : ℝ} (hα : 0 ≤ α)
    (hf' : ∀ y, |f' y - f' t| ≤ L * |y - t| ^ α) (y : ℝ) :
    |f y - f t - (y - t) * f' t| ≤ L * |y - t| ^ (1 + α) := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hf' (t + 1))
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt
  obtain ⟨ξ, hξ_le, hdiff⟩ : ∃ ξ, |ξ - t| ≤ |y - t| ∧ f y - f t = (y - t) * f' ξ := by
    rcases lt_trichotomy y t with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn fun x _ ↦ hf x
      refine ⟨ξ, ?_, by linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope]⟩
      rw [abs_sub_comm ξ t, abs_sub_comm y t, abs_of_pos (sub_pos.mpr hξ.2),
        abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.1]
    · exact ⟨y, le_rfl, by simp⟩
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope f f' hgt hcont.continuousOn fun x _ ↦ hf x
      refine ⟨ξ, ?_, by linarith [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope]⟩
      rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξ.2]
  calc |f y - f t - (y - t) * f' t|
      = |y - t| * |f' ξ - f' t| := by rw [hdiff, ← mul_sub, abs_mul]
    _ ≤ |y - t| * (L * |ξ - t| ^ α) := mul_le_mul_of_nonneg_left (hf' ξ) (abs_nonneg _)
    _ ≤ |y - t| * (L * |y - t| ^ α) := by gcongr
    _ = L * |y - t| ^ (1 + α) := by
        rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]; ring

/-- Deterministic convolution bias bound for a second-order smoothing kernel under differentiable
Hölder regularity ($|f'(y) - f'(t)| \le L |y - t|^\alpha$, $\alpha \ge 0$). -/
theorem abs_integral_mul_sub_le_of_hasDerivAt_holder {K f f' : ℝ → ℝ}
    (hK : IsSecondOrderKernel K) (hf : ∀ y, HasDerivAt f (f' y) y) {t L α : ℝ} (hα : 0 ≤ α)
    (hf' : ∀ y, |f' y - f' t| ≤ L * |y - t| ^ α)
    (hKα : Integrable (fun u ↦ |u| ^ (1 + α) * |K u|) volume) {h : ℝ} (hh : 0 < h) :
    |(∫ u, K u * f (t - h * u)) - f t| ≤ L * h ^ (1 + α) * ∫ u, |u| ^ (1 + α) * |K u| := by
  have hf_meas : Measurable f :=
    (continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt).measurable
  have hpt : ∀ u : ℝ, ‖K u * (f (t - h * u) - f t + h * u * f' t)‖ ≤
      L * h ^ (1 + α) * (|u| ^ (1 + α) * |K u|) := fun u ↦ by
    have hrem := abs_sub_sub_mul_deriv_le_of_hasDerivAt_holder hf hα hf' (t - h * u)
    have heq : f (t - h * u) - f t - (t - h * u - t) * f' t =
        f (t - h * u) - f t + h * u * f' t := by ring
    rw [heq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh] at hrem
    calc ‖K u * (f (t - h * u) - f t + h * u * f' t)‖
        = |K u| * |f (t - h * u) - f t + h * u * f' t| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |K u| * (L * (h * |u|) ^ (1 + α)) := mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
      _ = L * h ^ (1 + α) * (|u| ^ (1 + α) * |K u|) := by
          rw [Real.mul_rpow hh.le (abs_nonneg u)]; ring
  have hrem_int : Integrable (fun u ↦ K u * (f (t - h * u) - f t + h * u * f' t)) volume :=
    (hKα.const_mul (L * h ^ (1 + α))).mono' (hK.integrable.1.mul
      (((hf_meas.comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
        measurable_const).add
          ((measurable_const.mul measurable_id).mul measurable_const)).aestronglyMeasurable)
      (ae_of_all _ hpt)
  have hft_int : Integrable (fun u ↦ K u * f t) volume := hK.integrable.mul_const (f t)
  have hlin_int : Integrable (fun u ↦ h * f' t * (u * K u)) volume :=
    hK.integrable_id_mul.const_mul (h * f' t)
  have hprod_int : Integrable (fun u ↦ K u * f (t - h * u)) volume := by
    have h_eq : (fun u ↦ K u * f (t - h * u)) = fun u ↦
        (K u * (f (t - h * u) - f t + h * u * f' t) + K u * f t) - h * f' t * (u * K u) :=
      funext fun u ↦ by ring
    exact h_eq ▸ (hrem_int.add hft_int).sub hlin_int
  have h_id : (∫ u, K u * f (t - h * u)) - f t =
      ∫ u, K u * (f (t - h * u) - f t + h * u * f' t) := by
    have h_eq : (fun u ↦ K u * (f (t - h * u) - f t + h * u * f' t)) =
        fun u ↦ (K u * f (t - h * u) - K u * f t) + h * f' t * (u * K u) := funext fun u ↦ by ring
    have hsub_int : Integrable (fun u ↦ K u * f (t - h * u) - K u * f t) volume :=
      hprod_int.sub hft_int
    rw [h_eq, integral_add hsub_int hlin_int, integral_sub hprod_int hft_int,
      integral_mul_const, hK.integral_eq_one, one_mul, integral_const_mul,
      hK.integral_id_mul_eq_zero, mul_zero, add_zero]
  rw [h_id, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono hrem_int.norm (hKα.const_mul (L * h ^ (1 + α))) hpt).trans_eq
      (integral_const_mul _ _)

section SampleHolderBias

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [Nonempty κ]

/-- **Low-smoothness Hölder bias bound** for `parzenRosenblattKDE`: under $0 \le f \le M$ with
$|f(y) - f(t)| \le L |y - t|^\beta$, $\bigl|\mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] - f(t)\bigr|
\le L h^\beta \int_{\mathbb{R}} |u|^\beta |K(u)|\,\mathrm{d}u$ for every $h > 0$. -/
theorem abs_integral_parzenRosenblattKDE_sub_le_of_holder {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1) {t L β : ℝ}
    (hf_hol : ∀ y, |f y - f t| ≤ L * |y - t| ^ β)
    (hKβ : Integrable (fun u ↦ |u| ^ β * |K u|) volume) {h : ℝ} (hh : 0 < h) :
    |∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ - f t| ≤
      L * h ^ β * ∫ u, |u| ^ β * |K u| := by
  rw [integral_parzenRosenblattKDE_eq_integral_mul hX hf_meas hf_nonneg hf_le hQ hK_meas hK_int
    hh t]
  exact abs_integral_mul_sub_le_of_holder hK_int hK_one hf_meas hf_hol hKβ hh

/-- **Higher-smoothness differentiable Hölder bias bound** ($\beta = 1 + \alpha$) for
`parzenRosenblattKDE` under a second-order kernel $K$ and $|f'(y) - f'(t)| \le L |y - t|^\alpha$. -/
theorem abs_integral_parzenRosenblattKDE_sub_le_of_hasDerivAt_holder {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK : IsSecondOrderKernel K) {t L α : ℝ} (hα : 0 ≤ α)
    (hf' : ∀ y, |f' y - f' t| ≤ L * |y - t| ^ α)
    (hKα : Integrable (fun u ↦ |u| ^ (1 + α) * |K u|) volume) {h : ℝ} (hh : 0 < h) :
    |∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ - f t| ≤
      L * h ^ (1 + α) * ∫ u, |u| ^ (1 + α) * |K u| := by
  have hf_meas : Measurable f :=
    (continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt).measurable
  rw [integral_parzenRosenblattKDE_eq_integral_mul hX hf_meas hf_nonneg hf_le hQ hK_meas
    hK.integrable hh t]
  exact abs_integral_mul_sub_le_of_hasDerivAt_holder hK hf hα hf' hKα hh

end SampleHolderBias

private lemma memLp_scaledKernel_sub_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M) (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {h : ℝ}
    (hh : 0 < h) (t : ℝ) : MemLp (fun ω ↦ scaledKernel K h (t - X ω)) 2 μ := by
  have hg_meas : Measurable fun y ↦ scaledKernel K h (t - y) :=
    (measurable_scaledKernel hK_meas h).comp (measurable_const.sub measurable_id)
  have hWX : Measurable fun ω ↦ scaledKernel K h (t - X ω) :=
    (measurable_scaledKernel hK_meas h).comp (measurable_const.sub hX)
  rw [memLp_two_iff_integrable_sq hWX.aestronglyMeasurable]
  have hsq_meas : Measurable fun y ↦ (scaledKernel K h (t - y)) ^ 2 := hg_meas.pow_const 2
  change Integrable ((fun y ↦ (scaledKernel K h (t - y)) ^ 2) ∘ X) μ
  rw [← integrable_map_measure hsq_meas.aestronglyMeasurable hX.aemeasurable, hQ,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)]
  refine ((((hK_sq.comp_div hh.ne').comp_sub_left t).const_mul (h⁻¹ ^ 2)).const_mul M).mono'
    (hf_meas.smul hsq_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [scaledKernel_apply, smul_eq_mul, Real.norm_eq_abs, mul_pow]
  rw [abs_of_nonneg (mul_nonneg (hf_nonneg y) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact mul_le_mul_of_nonneg_right (hf_le y) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Under observations $(X_i)_{i \in \kappa}$ with bounded marginal density $0 \le f \le M$ and
measurable $K \in L^2(\mathbb{R})$, $\omega \mapsto \hat{f}_{K, h}(X(\omega); t)$ belongs to
$L^2(\mu)$ for every $h > 0$. -/
theorem memLp_parzenRosenblattKDE {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : MemLp (fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t) 2 μ :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_scaledKernel_sub_two (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_sq hh
      t).const_mul ((Fintype.card κ : ℕ) : ℝ)⁻¹

section ProbabilitySpace

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]

/-- **Pointwise bias–variance MSE identity** for any $L^2(\mu)$ Parzen–Rosenblatt estimator:
$\mathbb{E}[(\hat{f}_{K, h}(X(\cdot); t) - c)^2] =
(\mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] - c)^2 + \mathrm{Var}(\hat{f}_{K, h}(X(\cdot); t))$. -/
theorem integral_parzenRosenblattKDE_sub_sq_of_memLp {K : ℝ → ℝ} {h : ℝ} {X : κ → Ω → ℝ} {t : ℝ}
    (hZ : MemLp (fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t) 2 μ) (c : ℝ) :
    ∫ ω, (parzenRosenblattKDE K h (fun i ↦ X i ω) t - c) ^ 2 ∂μ =
      (∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ - c) ^ 2 +
        Var[fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t; μ] := by
  set Z : Ω → ℝ := fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ := hZ.integrable_sq
  have hexp : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * c * Z ω) + c ^ 2 :=
    funext fun ω ↦ by ring
  have hZsub : Integrable (fun ω ↦ Z ω ^ 2 - 2 * c * Z ω) μ := hZ2.sub (hZ1.const_mul (2 * c))
  rw [hexp, integral_add hZsub (integrable_const (c ^ 2)),
    integral_sub hZ2 (hZ1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
    one_smul, variance_eq_sub hZ]
  change (∫ ω, Z ω ^ 2 ∂μ) - 2 * c * (∫ ω, Z ω ∂μ) + c ^ 2 =
    (∫ ω, Z ω ∂μ - c) ^ 2 + ((∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ) ^ 2)
  ring

/-- **Pointwise bias–variance MSE decomposition** of `parzenRosenblattKDE` under bounded marginal
density $0 \le f \le M$ and square-integrable kernel $K \in L^2(\mathbb{R})$. -/
theorem integral_parzenRosenblattKDE_sub_sq {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : ∫ ω, (parzenRosenblattKDE K h (fun i ↦ X i ω) t - f t) ^ 2 ∂μ =
      (∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ - f t) ^ 2 +
        Var[fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t; μ] :=
  integral_parzenRosenblattKDE_sub_sq_of_memLp
    (memLp_parzenRosenblattKDE hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh t) (f t)

section NonemptySample

variable [Nonempty κ]

/-- **Exact finite-sample variance** of `parzenRosenblattKDE` under pairwise independent
observations $(X_i)_{i \in \kappa}$ with marginal density $0 \le f \le M$ ($h > 0$). -/
theorem variance_parzenRosenblattKDE {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : Var[fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t; μ] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        (h⁻¹ * (∫ u, K u ^ 2 * f (t - h * u)) - (∫ u, K u * f (t - h * u)) ^ 2) := by
  have hg_meas : Measurable fun y ↦ scaledKernel K h (t - y) :=
    (measurable_scaledKernel hK_meas h).comp (measurable_const.sub measurable_id)
  have hW_lp : ∀ i : κ, MemLp (fun ω ↦ scaledKernel K h (t - X i ω)) 2 μ := fun i ↦
    memLp_scaledKernel_sub_two (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_sq hh t
  have hW_indep : ((Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦
      IndepFun (fun ω ↦ scaledKernel K h (t - X i ω)) (fun ω ↦ scaledKernel K h (t - X j ω)) μ :=
    fun i _ j _ hij ↦ (hindep hij).comp hg_meas hg_meas
  have h_eq : (fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, fun ω ↦ scaledKernel K h (t - X i ω) :=
    funext fun ω ↦ by simp [parzenRosenblattKDE_apply]
  rw [h_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hW_lp i) hW_indep]
  have hvar_each : ∀ i ∈ (Finset.univ : Finset κ),
      Var[fun ω ↦ scaledKernel K h (t - X i ω); μ] =
        h⁻¹ * (∫ u, K u ^ 2 * f (t - h * u)) - (∫ u, K u * f (t - h * u)) ^ 2 := fun i _ ↦ by
    rw [variance_eq_sub (hW_lp i)]
    refine congrArg₂ HSub.hSub ?_ (congrArg (fun z : ℝ ↦ z ^ 2) ?_)
    · have hsq_eq : (fun ω ↦ ((fun ω' ↦ scaledKernel K h (t - X i ω')) ^ 2) ω) =
          fun ω ↦ h⁻¹ ^ 2 * (fun u ↦ K u ^ 2) ((t - X i ω) / h) :=
        funext fun ω ↦ by simp [scaledKernel_apply, mul_pow]
      rw [integral_congr_ae (ae_of_all _ (congrFun hsq_eq)),
        integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) (hK_meas.pow_const 2)
          (h⁻¹ ^ 2) h t, sq, mul_assoc, integral_sub_div_mul_eq (fun u ↦ K u ^ 2) f hh t]
    · exact (integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) hK_meas h⁻¹ h t).trans
        (integral_sub_div_mul_eq K f hh t)
  rw [Finset.sum_congr rfl hvar_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := κ))]

/-- **Pointwise variance bound** for `parzenRosenblattKDE`: under pairwise independent observations
with marginal density $0 \le f \le M$ and $K \in L^2(\mathbb{R})$,
$\mathrm{Var}(\hat{f}_{K, h}(X(\cdot); t)) \le (M \int K^2) / (|\kappa| h)$ for every $h > 0$. -/
theorem variance_parzenRosenblattKDE_le {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : Var[fun ω ↦ parzenRosenblattKDE K h (fun i ↦ X i ω) t; μ] ≤
      M * (∫ u, K u ^ 2) / ((Fintype.card κ : ℝ) * h) := by
  rw [variance_parzenRosenblattKDE hX hindep hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh t]
  have hsq_f_int : Integrable (fun u ↦ K u ^ 2 * f (t - h * u)) volume := by
    refine (hK_sq.const_mul M).mono'
      (hK_sq.1.mul (hf_meas.comp (measurable_const.sub
        (measurable_const.mul measurable_id))).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_le _) (sq_nonneg _)
  have hint_le : ∫ u, K u ^ 2 * f (t - h * u) ≤ M * ∫ u, K u ^ 2 :=
    (integral_mono hsq_f_int (hK_sq.const_mul M) fun u ↦ by
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hf_le _) (sq_nonneg _)).trans_eq
      (integral_const_mul _ _)
  have hsub_le : h⁻¹ * (∫ u, K u ^ 2 * f (t - h * u)) - (∫ u, K u * f (t - h * u)) ^ 2 ≤
      h⁻¹ * (M * ∫ u, K u ^ 2) :=
    (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh.le))
  exact (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (by rw [div_eq_mul_inv, mul_inv]; ring)

/-- **Rate-optimal bandwidth MSE bound**: at bandwidth $h = c\,|\kappa|^{-1 / (2\beta + 1)}$
($\beta > 0$, $c > 0$), any bias bound $|\mathbb{E}[\hat{f}_{K, h}(X(\cdot); t)] - f(t)| \le
B h^\beta$ yields the canonical nonparametric MSE rate $|\kappa|^{-2\beta / (2\beta + 1)}$. -/
theorem integral_parzenRosenblattKDE_sub_sq_le_at_optimalBandwidth {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {t B β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c)
    (hbias : |∫ ω, parzenRosenblattKDE K (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + 1)))
        (fun i ↦ X i ω) t ∂μ - f t| ≤ B * (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + 1))) ^ β) :
    let h := c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + 1))
    ∫ ω, (parzenRosenblattKDE K h (fun i ↦ X i ω) t - f t) ^ 2 ∂μ ≤
      (B ^ 2 * c ^ (2 * β) + M * (∫ u, K u ^ 2) / c) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
  intro h
  set N : ℝ := (Fintype.card κ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hN _)
  have h2β1 : 2 * β + 1 ≠ 0 := by linarith
  have hbias_sq :
      (∫ ω, parzenRosenblattKDE K h (fun i ↦ X i ω) t ∂μ - f t) ^ 2 ≤ (B * h ^ β) ^ 2 :=
    sq_le_sq.mpr (hbias.trans_eq (abs_of_nonneg ((abs_nonneg _).trans hbias)).symm)
  have hvar_le :=
    variance_parzenRosenblattKDE_le hX hindep hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh t
  have h1 : (h ^ β) ^ 2 = c ^ (2 * β) * N ^ (-2 * β / (2 * β + 1)) := by
    calc (h ^ β) ^ (2 : ℕ) = h ^ (2 * β) := by
          rw [← Real.rpow_mul_natCast hh.le β 2]; push_cast; ring_nf
      _ = c ^ (2 * β) * N ^ (-2 * β / (2 * β + 1)) := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]; congr 2; ring
  have h2 : (N * h)⁻¹ = c⁻¹ * N ^ (-2 * β / (2 * β + 1)) := by
    have hexp : -(1 + -1 / (2 * β + 1)) = -2 * β / (2 * β + 1) := by field_simp [h2β1]; ring
    calc (N * (c * N ^ (-1 / (2 * β + 1))))⁻¹
        = c⁻¹ * (N ^ (1 : ℝ) * N ^ (-1 / (2 * β + 1)))⁻¹ := by
            rw [Real.rpow_one, mul_left_comm N c, mul_inv]
      _ = c⁻¹ * N ^ (-2 * β / (2 * β + 1)) := by
            rw [← Real.rpow_add hN, ← Real.rpow_neg hN.le, hexp]
  rw [integral_parzenRosenblattKDE_sub_sq hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh t]
  exact (add_le_add hbias_sq hvar_le).trans_eq <| by
    rw [mul_pow, div_eq_mul_inv, h1, h2, div_eq_mul_inv]; ring

/-- End-to-end Hölder minimax-rate bound achieving the $|\kappa|^{-2\beta / (2\beta + 1)}$
pointwise MSE rate at $h = c\,|\kappa|^{-1 / (2\beta + 1)}$. -/
theorem integral_parzenRosenblattKDE_sub_sq_le_of_holder {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {t L β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hf_hol : ∀ y, |f y - f t| ≤ L * |y - t| ^ β)
    (hKβ : Integrable (fun u ↦ |u| ^ β * |K u|) volume) :
    let h := c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + 1))
    ∫ ω, (parzenRosenblattKDE K h (fun i ↦ X i ω) t - f t) ^ 2 ∂μ ≤
      ((L * ∫ u, |u| ^ β * |K u|) ^ 2 * c ^ (2 * β) + M * (∫ u, K u ^ 2) / c) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
  have hh : 0 < c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + 1)) :=
    mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hbias :=
    (abs_integral_parzenRosenblattKDE_sub_le_of_holder hX hf_meas hf_nonneg hf_le hQ hK_meas
      hK_int hK_one hf_hol hKβ hh).trans_eq (mul_right_comm L _ _)
  exact integral_parzenRosenblattKDE_sub_sq_le_at_optimalBandwidth hX hindep hf_meas hf_nonneg
    hf_le hQ hK_meas hK_sq hβ hc hbias

/-- End-to-end differentiable Hölder minimax-rate bound ($\beta = 1 + \alpha$, $\alpha \ge 0$) for
a second-order smoothing kernel achieving $|\kappa|^{-2(1 + \alpha) / (2(1 + \alpha) + 1)}$ MSE at
$h = c\,|\kappa|^{-1 / (2(1 + \alpha) + 1)}$. -/
theorem integral_parzenRosenblattKDE_sub_sq_le_of_hasDerivAt_holder {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ}
    (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y)) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK : IsSecondOrderKernel K)
    (hK_sq : Integrable (fun u ↦ K u ^ 2) volume) {t L α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (hf' : ∀ y, |f' y - f' t| ≤ L * |y - t| ^ α)
    (hKα : Integrable (fun u ↦ |u| ^ (1 + α) * |K u|) volume) :
    let h := c * (Fintype.card κ : ℝ) ^ (-1 / (2 * (1 + α) + 1))
    ∫ ω, (parzenRosenblattKDE K h (fun i ↦ X i ω) t - f t) ^ 2 ∂μ ≤
      ((L * ∫ u, |u| ^ (1 + α) * |K u|) ^ 2 * c ^ (2 * (1 + α)) + M * (∫ u, K u ^ 2) / c) *
        (Fintype.card κ : ℝ) ^ (-2 * (1 + α) / (2 * (1 + α) + 1)) := by
  have hf_meas : Measurable f :=
    (continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt).measurable
  have hh : 0 < c * (Fintype.card κ : ℝ) ^ (-1 / (2 * (1 + α) + 1)) :=
    mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hbias :=
    (abs_integral_parzenRosenblattKDE_sub_le_of_hasDerivAt_holder hX hf hf_nonneg hf_le hQ hK_meas
      hK hα hf' hKα hh).trans_eq (mul_right_comm L _ _)
  exact integral_parzenRosenblattKDE_sub_sq_le_at_optimalBandwidth hX hindep hf_meas hf_nonneg
    hf_le hQ hK_meas hK_sq (by linarith) hc hbias

end NonemptySample

end ProbabilitySpace

end ProbabilityTheory

end
