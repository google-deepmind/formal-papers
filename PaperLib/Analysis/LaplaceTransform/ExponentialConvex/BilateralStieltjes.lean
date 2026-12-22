module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Midpoint Normalization and Bilateral Riemann–Stieltjes Exponential Integrals

This module defines midpoint-normalized determining functions on $\mathbb{R}$, proves basic
regularity and limit properties for functions of locally bounded variation on $\mathbb{R}$, defines
the integrated-by-parts complex exponential Riemann–Stieltjes integral
$\int_A^B e^{-s t}\,d\mu(t)$, and connects it to Lebesgue–Stieltjes measures via
`stieltjesOfMeasure` (Widder, *The Laplace Transform*, Chapter I).

## Main declarations

- `Function.IsMidpointNormalized`, `Function.midpointNormalize`,
  `Function.isMidpointNormalized_midpointNormalize`: midpoint normalization of functions on
  $\mathbb{R}$.
- `LocallyBoundedVariationOn.tendsto_rightLim`, `LocallyBoundedVariationOn.tendsto_leftLim`,
  `LocallyBoundedVariationOn.countable_not_continuousAt`,
  `LocallyBoundedVariationOn.aestronglyMeasurable`,
  `LocallyBoundedVariationOn.intervalIntegrable`,
  `LocallyBoundedVariationOn.locallyIntegrable`,
  `LocallyBoundedVariationOn.rightLim`, `LocallyBoundedVariationOn.leftLim`,
  `LocallyBoundedVariationOn.midpointNormalize`,
  `LocallyBoundedVariationOn.ae_eq_sub_const_midpointNormalize`: existence of one-sided limits,
  countability of discontinuities, integrability, and midpoint-normalization invariance for
  locally bounded-variation maps on $\mathbb{R}$.
- `BilateralLaplace.riemannStieltjesCExp`, `BilateralLaplace.riemannStieltjesCExp_add`,
  `BilateralLaplace.riemannStieltjesCExp_absCont`, `BilateralLaplace.riemannStieltjesCExp_reflect`,
  `BilateralLaplace.riemannStieltjesCExp_iterate`,
  `BilateralLaplace.riemannStieltjesCExp_stieltjesFunction_eq`,
  `BilateralLaplace.stieltjesOfMeasure`, `BilateralLaplace.measure_stieltjesOfMeasure`: complex
  exponential Riemann–Stieltjes integrals and Lebesgue–Stieltjes measure correspondence.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex Interval NNReal ENNReal

/-! ### Midpoint Normalization and Locally Bounded Variation on `ℝ` -/

section MidpointAndBV

namespace Function

/-- A function $\mu : \mathbb{R} \to E$ is *midpoint-normalized* if $\mu(0) = 0$ and
$\mu(t) = \frac{1}{2}(\mu(t+) + \mu(t-))$ for every $t \in \mathbb{R}$. -/
def IsMidpointNormalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ → E) : Prop :=
  μ 0 = 0 ∧ ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t)

/-- Definitional characterization of `Function.IsMidpointNormalized`. -/
theorem isMidpointNormalized_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ → E) :
    IsMidpointNormalized μ ↔
      μ 0 = 0 ∧ ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t) :=
  Iff.rfl

/-- Projection to $\mu(0) = 0$ from `Function.IsMidpointNormalized`. -/
theorem IsMidpointNormalized.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → E} (h : IsMidpointNormalized μ) : μ 0 = 0 := h.1

/-- Projection to the midpoint limit identity from `Function.IsMidpointNormalized`. -/
theorem IsMidpointNormalized.apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → E} (h : IsMidpointNormalized μ) (t : ℝ) :
    μ t = (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t) := h.2 t

/-- The midpoint normalization of $\mu : \mathbb{R} \to E$, defined by
$\tilde{\mu}(t) = \frac{1}{2}(\mu(t+) + \mu(t-)) - \frac{1}{2}(\mu(0+) + \mu(0-))$. -/
noncomputable def midpointNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ → E) (t : ℝ) : E :=
  (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t) - (2⁻¹ : ℝ) • (rightLim μ 0 + leftLim μ 0)

/-- Function-level unfolding of `Function.midpointNormalize`. -/
theorem midpointNormalize_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ → E) :
    midpointNormalize μ = fun t ↦
      (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t) -
        (2⁻¹ : ℝ) • (rightLim μ 0 + leftLim μ 0) := by
  unfold midpointNormalize; rfl

/-- Pointwise evaluation of `Function.midpointNormalize`. -/
theorem midpointNormalize_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ → E) (t : ℝ) :
    midpointNormalize μ t =
      (2⁻¹ : ℝ) • (rightLim μ t + leftLim μ t) -
        (2⁻¹ : ℝ) • (rightLim μ 0 + leftLim μ 0) := by
  unfold midpointNormalize; rfl

/-- Midpoint normalization vanishes at $0$. -/
@[simp]
theorem midpointNormalize_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ → E) : midpointNormalize μ 0 = 0 := by rw [midpointNormalize_apply, sub_self]

/-- A midpoint-normalized function coincides with its own midpoint normalization. -/
theorem midpointNormalize_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → E} (hμ : IsMidpointNormalized μ) : midpointNormalize μ = μ := by
  ext t; rw [midpointNormalize_apply, ← hμ.apply_eq t, ← hμ.apply_eq 0, hμ.zero, sub_zero]

end Function

namespace LocallyBoundedVariationOn

private lemma boundedVariationOn_iccExtend {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) {a b : ℝ} (hab : a ≤ b) :
    BoundedVariationOn (Set.IccExtend hab (μ ∘ Subtype.val)) univ := by
  have hIcc : BoundedVariationOn μ (Icc a b) := by
    simpa only [univ_inter] using hμ a b (mem_univ a) (mem_univ b)
  exact (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hIcc

private lemma iccExtend_eventuallyEq_nhds {E : Type*} {μ : ℝ → E} {a b t : ℝ}
    (hab : a ≤ b) (ht : t ∈ Ioo a b) :
    Set.IccExtend hab (μ ∘ Subtype.val) =ᶠ[𝓝 t] μ := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact Set.IccExtend_of_mem hab (μ ∘ Subtype.val) ⟨hy.1.le, hy.2.le⟩

/-- A function on $\mathbb{R}$ of locally bounded variation admits a right limit everywhere. -/
theorem tendsto_rightLim {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) (t : ℝ) :
    Tendsto μ (𝓝[>] t) (𝓝 (Function.rightLim μ t)) := by
  have hab : t - 1 ≤ t + 1 := by linarith
  have hlim := ((boundedVariationOn_iccExtend hμ hab).tendsto_rightLim t).congr'
    ((iccExtend_eventuallyEq_nhds hab ⟨by linarith, by linarith⟩).filter_mono nhdsWithin_le_nhds)
  rwa [_root_.rightLim_eq_of_tendsto hlim]

/-- A function on $\mathbb{R}$ of locally bounded variation admits a left limit everywhere. -/
theorem tendsto_leftLim {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) (t : ℝ) :
    Tendsto μ (𝓝[<] t) (𝓝 (Function.leftLim μ t)) := by
  have hab : t - 1 ≤ t + 1 := by linarith
  have hlim := ((boundedVariationOn_iccExtend hμ hab).tendsto_leftLim t).congr'
    ((iccExtend_eventuallyEq_nhds hab ⟨by linarith, by linarith⟩).filter_mono nhdsWithin_le_nhds)
  rwa [_root_.leftLim_eq_of_tendsto hlim]

/-- A function on $\mathbb{R}$ of locally bounded variation has at most countably many
discontinuities. -/
theorem countable_not_continuousAt {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    Set.Countable {t : ℝ | ¬ ContinuousAt μ t} := by
  have hunion : {t : ℝ | ¬ ContinuousAt μ t} ⊆
      ⋃ n : ℕ, {t : ℝ | ¬ ContinuousAt μ t} ∩ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    intro t ht; obtain ⟨n, hn⟩ := exists_nat_gt |t|; rw [abs_lt] at hn
    exact Set.mem_iUnion.2 ⟨n, ht, by linarith, by linarith⟩
  refine Set.Countable.mono hunion (Set.countable_iUnion fun n ↦ ?_)
  have hab : -((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by linarith
  refine (boundedVariationOn_iccExtend hμ hab).countable_not_continuousAt.mono ?_
  rintro t ⟨ht, hmem⟩ hcont
  exact ht (hcont.congr_of_eventuallyEq (iccExtend_eventuallyEq_nhds hab hmem).symm)

private lemma stronglyMeasurable_of_lbv {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) : StronglyMeasurable μ :=
  StronglyMeasurable.of_countable_not_continuousAt hμ.countable_not_continuousAt

/-- A function on $\mathbb{R}$ of locally bounded variation is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) : AEStronglyMeasurable μ volume :=
  hμ.stronglyMeasurable_of_lbv.aestronglyMeasurable

/-- A function on $\mathbb{R}$ of locally bounded variation is interval integrable on `[a, b]`. -/
theorem intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) (a b : ℝ) :
    IntervalIntegrable μ volume a b := by
  have hbv : BoundedVariationOn μ (uIcc a b) := by
    rw [uIcc]; simpa only [univ_inter] using hμ (min a b) (max a b) (mem_univ _) (mem_univ _)
  exact hbv.intervalIntegrable subset_rfl

/-- A function on $\mathbb{R}$ of locally bounded variation is locally integrable. -/
theorem locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) : LocallyIntegrable μ volume := fun x ↦
  ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (hμ.intervalIntegrable (x - 1) (x + 1)).1.mono_set Ioo_subset_Ioc_self⟩

private lemma locallyBoundedVariationOn_of_eVariationOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {μ ν : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ)
    (hbound : ∀ a b : ℝ, eVariationOn ν (Ioo a b) ≤ eVariationOn μ (Ioo a b)) :
    LocallyBoundedVariationOn ν univ := by
  intro a b _ _
  have hsub : univ ∩ Icc a b ⊆ Ioo (min a b - 1) (max a b + 1) := by
    rintro x ⟨-, hx⟩
    exact ⟨by linarith [min_le_left a b, hx.1], by linarith [le_max_right a b, hx.2]⟩
  have hsub2 : Ioo (min a b - 1) (max a b + 1) ⊆ univ ∩ Icc (min a b - 1) (max a b + 1) :=
    fun _ hx ↦ ⟨mem_univ _, hx.1.le, hx.2.le⟩
  exact ne_top_of_le_ne_top (hμ (min a b - 1) (max a b + 1) (mem_univ _) (mem_univ _))
    ((eVariationOn.mono _ hsub).trans ((hbound _ _).trans (eVariationOn.mono _ hsub2)))

/-- The right-limit function of a locally bounded-variation function has locally bounded
variation. -/
theorem rightLim {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (Function.rightLim μ) univ :=
  locallyBoundedVariationOn_of_eVariationOn_Ioo hμ fun _ _ ↦
    eVariationOn.eVariationOn_rightLim_le isOpen_Ioo

/-- The left-limit function of a locally bounded-variation function has locally bounded
variation. -/
theorem leftLim {E : Type*} [NormedAddCommGroup E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (Function.leftLim μ) univ :=
  locallyBoundedVariationOn_of_eVariationOn_Ioo hμ fun _ _ ↦
    eVariationOn.eVariationOn_leftLim_le isOpen_Ioo

/-- Midpoint normalization preserves locally bounded variation on $\mathbb{R}$. -/
theorem midpointNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (Function.midpointNormalize μ) univ := by
  let c₀ : E := (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0)
  have hlin : LipschitzWith (2⁻¹ : ℝ≥0) (fun v : E ↦ (2⁻¹ : ℝ) • v - c₀) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity), dist_eq_norm]; simp
  have hcomp : Function.midpointNormalize μ =
      (fun v : E ↦ (2⁻¹ : ℝ) • v - c₀) ∘ (Function.rightLim μ + Function.leftLim μ) := by
    ext t; simp [Function.midpointNormalize_apply, c₀]
  rw [hcomp]; exact hlin.comp_locallyBoundedVariationOn (hμ.rightLim.add hμ.leftLim)

/-- Every locally bounded-variation function on $\mathbb{R}$ agrees almost everywhere with its
midpoint normalization up to $\frac{1}{2}(\mu(0+) + \mu(0-))$. -/
theorem ae_eq_sub_const_midpointNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    Function.midpointNormalize μ =ᵐ[volume]
      fun t ↦ μ t - (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0) := by
  filter_upwards [compl_mem_ae_iff.2 (hμ.countable_not_continuousAt.measure_zero volume)] with t ht
  have hcont : ContinuousAt μ t := by simpa using ht
  rw [Function.midpointNormalize_apply, hcont.continuousWithinAt.rightLim_eq,
    hcont.continuousWithinAt.leftLim_eq, ← two_smul ℝ (μ t), smul_smul]; norm_num

end LocallyBoundedVariationOn

/-- The midpoint normalization of a locally bounded-variation function on $\mathbb{R}$ is
midpoint-normalized. -/
theorem Function.isMidpointNormalized_midpointNormalize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : ℝ → E} (hμ : LocallyBoundedVariationOn μ univ) :
    Function.IsMidpointNormalized (Function.midpointNormalize μ) := by
  refine ⟨Function.midpointNormalize_zero μ, fun t ↦ ?_⟩
  let c₀ : E := (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0)
  have hR1 : Tendsto (Function.rightLim μ) (𝓝[>] t) (𝓝 (Function.rightLim μ t)) := by
    have h := hμ.rightLim.tendsto_rightLim t
    rwa [_root_.rightLim_rightLim (hμ.tendsto_rightLim t)] at h
  have hR2 : Tendsto (Function.leftLim μ) (𝓝[>] t) (𝓝 (Function.rightLim μ t)) := by
    have h := hμ.leftLim.tendsto_rightLim t
    rwa [_root_.rightLim_leftLim (hμ.tendsto_rightLim t)] at h
  have hL1 : Tendsto (Function.rightLim μ) (𝓝[<] t) (𝓝 (Function.leftLim μ t)) := by
    have h := hμ.rightLim.tendsto_leftLim t
    rwa [_root_.leftLim_rightLim (hμ.tendsto_leftLim t)] at h
  have hL2 : Tendsto (Function.leftLim μ) (𝓝[<] t) (𝓝 (Function.leftLim μ t)) := by
    have h := hμ.leftLim.tendsto_leftLim t
    rwa [_root_.leftLim_leftLim (hμ.tendsto_leftLim t)] at h
  have hhalf : ∀ x : E, (2⁻¹ : ℝ) • (x + x) = x := fun x ↦ by
    rw [← two_smul ℝ x, smul_smul]; norm_num
  have hR : Function.rightLim (Function.midpointNormalize μ) t = Function.rightLim μ t - c₀ :=
    _root_.rightLim_eq_of_tendsto (by simpa [c₀, Function.midpointNormalize_def, hhalf] using
      ((hR1.add hR2).const_smul (2⁻¹ : ℝ)).sub_const c₀)
  have hL : Function.leftLim (Function.midpointNormalize μ) t = Function.leftLim μ t - c₀ :=
    _root_.leftLim_eq_of_tendsto (by simpa [c₀, Function.midpointNormalize_def, hhalf] using
      ((hL1.add hL2).const_smul (2⁻¹ : ℝ)).sub_const c₀)
  rw [hR, hL, Function.midpointNormalize_apply,
    show (Function.rightLim μ t - c₀) + (Function.leftLim μ t - c₀) =
      (Function.rightLim μ t + Function.leftLim μ t) - (2 : ℝ) • c₀ by rw [two_smul]; abel,
    smul_sub, smul_smul]; norm_num [c₀]

end MidpointAndBV

/-! ### Complex Exponential Riemann–Stieltjes Integrals -/

namespace BilateralLaplace

private lemma locallyIntegrable_intervalIntegrable {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The integrated-by-parts complex exponential Riemann–Stieltjes integral
$\int_A^B e^{-s t}\,d\mu(t) = e^{-s B}\mu(B) - e^{-s A}\mu(A) + s \int_A^B e^{-s t}\mu(t)\,dt$.
-/
noncomputable def riemannStieltjesCExp (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) : ℂ :=
  Complex.exp (-s * B) * μ B - Complex.exp (-s * A) * μ A +
    s * ∫ t in A..B, Complex.exp (-s * t) * μ t

/-- Function-level unfolding of `BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_def (μ : ℝ → ℂ) (s : ℂ) :
    riemannStieltjesCExp μ s = fun A B : ℝ ↦
      Complex.exp (-s * B) * μ B - Complex.exp (-s * A) * μ A +
        s * ∫ t in A..B, Complex.exp (-s * t) * μ t := by
  unfold riemannStieltjesCExp; rfl

/-- Pointwise evaluation of `BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_apply (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp μ s A B =
      Complex.exp (-s * B) * μ B - Complex.exp (-s * A) * μ A +
        s * ∫ t in A..B, Complex.exp (-s * t) * μ t := by
  unfold riemannStieltjesCExp; rfl

/-- The Riemann–Stieltjes integral over $[A, A]$ vanishes. -/
@[simp]
theorem riemannStieltjesCExp_self (μ : ℝ → ℂ) (s : ℂ) (A : ℝ) :
    riemannStieltjesCExp μ s A A = 0 := by simp [riemannStieltjesCExp_apply]

/-- Reversing the endpoints negates `BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_swap (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp μ s B A = -riemannStieltjesCExp μ s A B := by
  simp only [riemannStieltjesCExp_apply, intervalIntegral.integral_symm B A, mul_neg]; ring

private lemma intervalIntegrable_cexp_mul {μ : ℝ → ℂ} {s : ℂ} {A B : ℝ}
    (hμ : IntervalIntegrable μ volume A B) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) * μ t) volume A B :=
  hμ.continuousOn_mul (by fun_prop)

/-- Interval additivity of `BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_add {μ : ℝ → ℂ} {s : ℂ} {A B C : ℝ}
    (hAB : IntervalIntegrable μ volume A B) (hBC : IntervalIntegrable μ volume B C) :
    riemannStieltjesCExp μ s A B + riemannStieltjesCExp μ s B C =
      riemannStieltjesCExp μ s A C := by
  simp only [riemannStieltjesCExp_apply]
  have hint := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cexp_mul (s := s) hAB) (intervalIntegrable_cexp_mul (s := s) hBC)
  linear_combination s * hint

/-- The Riemann–Stieltjes integral of the zero function is zero. -/
@[simp]
theorem riemannStieltjesCExp_zero (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp 0 s A B = 0 := by simp [riemannStieltjesCExp_apply]

/-- Negating the integrator negates `BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_neg (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp (-μ) s A B = -riemannStieltjesCExp μ s A B := by
  simp only [riemannStieltjesCExp_apply, Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]; ring

/-- Linearity of `BilateralLaplace.riemannStieltjesCExp` under addition of integrators. -/
theorem riemannStieltjesCExp_add_fun {μ ν : ℝ → ℂ} {s : ℂ} {A B : ℝ}
    (hμ : IntervalIntegrable μ volume A B) (hν : IntervalIntegrable ν volume A B) :
    riemannStieltjesCExp (μ + ν) s A B =
      riemannStieltjesCExp μ s A B + riemannStieltjesCExp ν s A B := by
  simp only [riemannStieltjesCExp_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_cexp_mul (s := s) hμ)
    (intervalIntegrable_cexp_mul (s := s) hν)]
  ring

/-- Linearity of `BilateralLaplace.riemannStieltjesCExp` under complex scalar multiplication. -/
theorem riemannStieltjesCExp_const_mul (c : ℂ) (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp (fun t ↦ c * μ t) s A B = c * riemannStieltjesCExp μ s A B := by
  simp only [riemannStieltjesCExp_apply]
  have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (c * μ t)) =
      fun t : ℝ ↦ c * (Complex.exp (-s * t) * μ t) := by ext t; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

private lemma mul_integral_cexp_neg_mul (s : ℂ) (A B : ℝ) :
    s * ∫ t in A..B, Complex.exp (-s * t) = Complex.exp (-s * A) - Complex.exp (-s * B) := by
  by_cases hs : s = 0
  · simp [hs]
  have hderiv : ∀ t ∈ uIcc A B,
      HasDerivAt (fun x : ℝ ↦ -(Complex.exp (-s * x) / s)) (Complex.exp (-s * t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      convert (h1.cexp.div_const s).neg using 1
      field_simp [hs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * x)).intervalIntegrable A B)]
  field_simp [hs]; ring

/-- The Riemann–Stieltjes integral of a constant function vanishes. -/
@[simp]
theorem riemannStieltjesCExp_const (c s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp (fun _ ↦ c) s A B = 0 := by
  simp only [riemannStieltjesCExp_apply]
  have h1 : ∫ t in A..B, Complex.exp (-s * t) * c = c * ∫ t in A..B, Complex.exp (-s * t) := by
    simp_rw [mul_comm (Complex.exp (-s * _)) c]
    exact intervalIntegral.integral_const_mul c _
  rw [h1]; linear_combination c * mul_integral_cexp_neg_mul s A B

/-- Subtracting a constant from an interval-integrable integrator preserves
`BilateralLaplace.riemannStieltjesCExp`. -/
theorem riemannStieltjesCExp_sub_const {μ : ℝ → ℂ} (c s : ℂ) {A B : ℝ}
    (hμ : IntervalIntegrable μ volume A B) :
    riemannStieltjesCExp (fun t ↦ μ t - c) s A B = riemannStieltjesCExp μ s A B := by
  have hfun : (fun t ↦ μ t - c) = μ + fun _ ↦ -c := by ext t; simp [sub_eq_add_neg]
  rw [hfun, riemannStieltjesCExp_add_fun hμ intervalIntegrable_const,
    riemannStieltjesCExp_const, add_zero]

/-- Reflection identity: replacing $\mu(t)$ by $-\mu(-t)$ reflects $s \mapsto -s$ and reverses
$[A, B] \mapsto [-B, -A]$. -/
theorem riemannStieltjesCExp_reflect (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp (fun t ↦ -μ (-t)) s A B =
      riemannStieltjesCExp μ (-s) (-B) (-A) := by
  simp only [riemannStieltjesCExp_apply]
  have h1 : ∫ t in A..B, Complex.exp (-s * t) * (-μ (-t)) =
      -∫ t in A..B, Complex.exp (s * (-t : ℝ)) * μ (-t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.ofReal_neg, mul_comm]
  rw [h1, intervalIntegral.integral_comp_neg (fun u ↦ Complex.exp (s * u) * μ u)]
  simp only [Complex.ofReal_neg, neg_neg, mul_neg, neg_mul]; ring

/-- Equality of `riemannStieltjesCExp` under midpoint normalization at continuity endpoints. -/
theorem riemannStieltjesCExp_midpointNormalize_eq {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {A B : ℝ}
    (hA : ContinuousAt μ A) (hB : ContinuousAt μ B) (s : ℂ) :
    riemannStieltjesCExp (Function.midpointNormalize μ) s A B =
      riemannStieltjesCExp μ s A B := by
  let c₀ : ℂ := (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0)
  have hAe : Function.midpointNormalize μ A = μ A - c₀ := by
    rw [Function.midpointNormalize_apply, hA.continuousWithinAt.rightLim_eq,
      hA.continuousWithinAt.leftLim_eq, ← two_smul ℝ (μ A), smul_smul]; norm_num [c₀]
  have hBe : Function.midpointNormalize μ B = μ B - c₀ := by
    rw [Function.midpointNormalize_apply, hB.continuousWithinAt.rightLim_eq,
      hB.continuousWithinAt.leftLim_eq, ← two_smul ℝ (μ B), smul_smul]; norm_num [c₀]
  have hint : ∫ t in A..B, Complex.exp (-s * t) * Function.midpointNormalize μ t =
      ∫ t in A..B, Complex.exp (-s * t) * (μ t - c₀) :=
    intervalIntegral.integral_congr_ae <| by
      filter_upwards [hμ.ae_eq_sub_const_midpointNormalize] with t ht _; rw [ht]
  rw [← riemannStieltjesCExp_sub_const c₀ s (hμ.intervalIntegrable A B),
    riemannStieltjesCExp_apply, riemannStieltjesCExp_apply, hAe, hBe, hint]

private lemma mul_integral_cexp_mul_intervalIntegral_Ioc {g : ℝ → ℂ} {w : ℂ} {A B : ℝ}
    (hAB : A ≤ B) (hg : IntervalIntegrable g volume A B) :
    w * ∫ t in Ioc A B, Complex.exp (-w * t) * ∫ u in A..t, g u =
      (∫ u in Ioc A B, Complex.exp (-w * u) * g u) -
        Complex.exp (-w * B) * ∫ u in Ioc A B, g u := by
  let μI : Measure ℝ := volume.restrict (Ioc A B)
  have hfin : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hgI : Integrable g μI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).1 hg
  have hexpI : Integrable (fun t : ℝ ↦ Complex.exp (-w * t)) μI :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-w * t)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let K : ℝ → ℝ → ℂ := fun t u ↦ if u ≤ t then Complex.exp (-w * t) * g u else 0
  have hK : Integrable (Function.uncurry K) (μI.prod μI) := by
    have hKun : Function.uncurry K =
        S.indicator fun p : ℝ × ℝ ↦ Complex.exp (-w * p.1) * g p.2 := by
      ext ⟨t, u⟩; simp [K, S, Set.indicator]
    rw [hKun]
    exact (hexpI.mul_prod hgI).indicator hS
  have hL : (∫ t, (∫ u, K t u ∂μI) ∂μI) =
      ∫ t in Ioc A B, Complex.exp (-w * t) * ∫ u in A..t, g u :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      have hKt : (fun u ↦ K t u) = (Iic t).indicator fun u ↦ Complex.exp (-w * t) * g u := by
        ext u; simp [K, Set.indicator]
      rw [hKt, setIntegral_indicator measurableSet_Iic,
        show Ioc A B ∩ Iic t = Ioc A t by ext u; simp; grind,
        integral_const_mul, intervalIntegral.integral_of_le ht.1.le]
  have hR : w * (∫ u, (∫ t, K t u ∂μI) ∂μI) =
      (∫ u in Ioc A B, Complex.exp (-w * u) * g u) -
        Complex.exp (-w * B) * ∫ u in Ioc A B, g u := by
    have hinner : ∀ u ∈ Ioc A B,
        w * (∫ t, K t u ∂μI) = (Complex.exp (-w * u) - Complex.exp (-w * B)) * g u :=
      fun u hu ↦ by
        have hKu : (fun t ↦ K t u) = (Ici u).indicator fun t ↦ Complex.exp (-w * t) * g u := by
          ext t; simp [K, Set.indicator]
        rw [hKu, setIntegral_indicator measurableSet_Ici,
          show Ioc A B ∩ Ici u = Icc u B by ext t; simp; grind,
          integral_mul_const, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hu.2, ← mul_assoc, mul_integral_cexp_neg_mul]
    rw [← integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hinner u hu, sub_mul],
      integral_sub (hg.continuousOn_mul (by fun_prop)).1 (hgI.const_mul _), integral_const_mul]
  rw [← hL, MeasureTheory.integral_integral_swap hK, hR]

/-- For an absolutely continuous primitive $\mu(t) = \int_0^t f(u)\,du$ of a locally integrable
function $f : \mathbb{R} \to \mathbb{C}$, `riemannStieltjesCExp` reduces to
$\int_A^B e^{-s t} f(t)\,dt$. -/
theorem riemannStieltjesCExp_absCont {μ f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hμ : ∀ t : ℝ, μ t = ∫ u in (0 : ℝ)..t, f u) (s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp μ s A B = ∫ t in A..B, Complex.exp (-s * t) * f t := by
  have hle : ∀ a b : ℝ, a ≤ b →
      riemannStieltjesCExp μ s a b = ∫ t in a..b, Complex.exp (-s * t) * f t := by
    intro a b hab
    have hsplit : ∀ t : ℝ, μ t = μ a + ∫ u in a..t, f u := fun t ↦ by
      rw [hμ t, hμ a, (intervalIntegral.integral_add_adjacent_intervals
        (locallyIntegrable_intervalIntegrable hf 0 a)
        (locallyIntegrable_intervalIntegrable hf a t)).symm]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) * μ a) volume a b :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t) * μ a).intervalIntegrable a b)
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-s * t) * ∫ u in a..t, f u) volume a b :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).mul
        (intervalIntegral.continuous_primitive (locallyIntegrable_intervalIntegrable hf)
          a)).intervalIntegrable a b
    have h1 : ∫ t in a..b, Complex.exp (-s * t) * μ t =
        μ a * (∫ t in a..b, Complex.exp (-s * t)) +
          ∫ t in Ioc a b, Complex.exp (-s * t) * ∫ u in a..t, f u := by
      rw [intervalIntegral.integral_congr fun t _ ↦ by rw [hsplit t, mul_add],
        intervalIntegral.integral_add hint1 hint2]
      congr 1
      · simp_rw [mul_comm (Complex.exp (-s * _)) (μ a)]
        exact intervalIntegral.integral_const_mul (μ a) _
      · exact intervalIntegral.integral_of_le hab
    rw [riemannStieltjesCExp_apply, h1, mul_add, ← mul_assoc, mul_comm s (μ a), mul_assoc,
      mul_integral_cexp_neg_mul s a b, mul_integral_cexp_mul_intervalIntegral_Ioc hab
        (locallyIntegrable_intervalIntegrable hf a b),
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab, hsplit b]
    ring
  rcases le_total A B with hAB | hBA
  · exact hle A B hAB
  · have h := hle B A hBA
    rw [riemannStieltjesCExp_swap, intervalIntegral.integral_symm A B] at h
    linear_combination -h

/-- Change-of-abscissa integration-by-parts identity: for any locally integrable
$\mu : \mathbb{R} \to \mathbb{C}$ and $c, s \in \mathbb{C}$, integrating
$\beta(t) = \int_0^t e^{-c u}\,d\mu(u)$ against $e^{-(s - c) t}$ recovers
$\int_A^B e^{-s t}\,d\mu(t)$. -/
theorem riemannStieltjesCExp_iterate {μ : ℝ → ℂ} (hμ : LocallyIntegrable μ volume)
    (c s : ℂ) (A B : ℝ) :
    riemannStieltjesCExp (fun t ↦ riemannStieltjesCExp μ c 0 t) (s - c) A B =
      riemannStieltjesCExp μ s A B := by
  let β : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ c 0 t
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-c * u) * μ u
  have hg : LocallyIntegrable g volume := hμ.continuous_mul (by fun_prop)
  have hle : ∀ a b : ℝ, a ≤ b → riemannStieltjesCExp β (s - c) a b =
      riemannStieltjesCExp μ s a b := by
    intro a b hab
    let K₀ : ℂ := c * (∫ u in (0 : ℝ)..a, g u) - μ 0
    have hβ : ∀ t : ℝ, β t =
        Complex.exp (-c * t) * μ t + K₀ + c * ∫ u in a..t, g u := fun t ↦ by
      simp only [β, K₀, riemannStieltjesCExp_apply, g]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (locallyIntegrable_intervalIntegrable hg 0 a)
        (locallyIntegrable_intervalIntegrable hg a t)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring
    have hint1 : IntervalIntegrable (fun t ↦ Complex.exp (-s * t) * μ t) volume a b :=
      (locallyIntegrable_intervalIntegrable hμ a b).continuousOn_mul (by fun_prop)
    have hint2 : IntervalIntegrable (fun t ↦ Complex.exp (-(s - c) * t) * K₀) volume a b :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(s - c) * t) * K₀).intervalIntegrable a b)
    have hint3 : IntervalIntegrable
        (fun t ↦ Complex.exp (-(s - c) * t) * (c * ∫ u in a..t, g u)) volume a b :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(s - c) * t)).mul
        (continuous_const.mul (intervalIntegral.continuous_primitive
          (locallyIntegrable_intervalIntegrable hg) a))).intervalIntegrable a b
    have hexp : ∀ t : ℝ, Complex.exp (-(s - c) * t) * Complex.exp (-c * t) =
        Complex.exp (-s * t) := fun t ↦ by rw [← Complex.exp_add]; congr 1; ring
    have hsplit : ∫ t in a..b, Complex.exp (-(s - c) * t) * β t =
        (∫ t in a..b, Complex.exp (-s * t) * μ t) +
          (∫ t in a..b, Complex.exp (-(s - c) * t) * K₀) +
            ∫ t in a..b, Complex.exp (-(s - c) * t) * (c * ∫ u in a..t, g u) := by
      have hcongr : ∫ t in a..b, Complex.exp (-(s - c) * t) * β t =
          ∫ t in a..b, ((Complex.exp (-s * t) * μ t + Complex.exp (-(s - c) * t) * K₀) +
            Complex.exp (-(s - c) * t) * (c * ∫ u in a..t, g u)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hβ t, mul_add, mul_add, ← mul_assoc, hexp t]
      rw [hcongr, intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2]
    have hterm2 : (s - c) * ∫ t in a..b, Complex.exp (-(s - c) * t) * K₀ =
        K₀ * (Complex.exp (-(s - c) * a) - Complex.exp (-(s - c) * b)) := by
      have hc : ∫ t in a..b, Complex.exp (-(s - c) * t) * K₀ =
          K₀ * ∫ t in a..b, Complex.exp (-(s - c) * t) := by
        simp_rw [mul_comm (Complex.exp (-(s - c) * _)) K₀]
        exact intervalIntegral.integral_const_mul K₀ _
      rw [hc, ← mul_assoc, mul_comm (s - c) K₀, mul_assoc, mul_integral_cexp_neg_mul]
    have hterm3 : (s - c) * ∫ t in a..b, Complex.exp (-(s - c) * t) * (c * ∫ u in a..t, g u) =
        c * (∫ u in a..b, Complex.exp (-s * u) * μ u) -
          Complex.exp (-(s - c) * b) * (c * ∫ u in a..b, g u) := by
      have hc1 : ∫ t in a..b, Complex.exp (-(s - c) * t) * (c * ∫ u in a..t, g u) =
          c * ∫ t in Ioc a b, Complex.exp (-(s - c) * t) * ∫ u in a..t, g u := by
        simp_rw [mul_left_comm (Complex.exp (-(s - c) * _)) c]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
      have hcongr2 : ∫ u in a..b, Complex.exp (-(s - c) * u) * g u =
          ∫ u in a..b, Complex.exp (-s * u) * μ u :=
        intervalIntegral.integral_congr fun u _ ↦ by dsimp only [g]; rw [← mul_assoc, hexp u]
      rw [hc1, ← mul_assoc, mul_comm (s - c) c, mul_assoc,
        mul_integral_cexp_mul_intervalIntegral_Ioc hab
          (locallyIntegrable_intervalIntegrable hg a b),
        ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab, hcongr2]
      ring
    rw [riemannStieltjesCExp_apply, hsplit, mul_add, mul_add, hterm2, hterm3, hβ a, hβ b,
      intervalIntegral.integral_same, mul_zero, add_zero, riemannStieltjesCExp_apply]
    linear_combination (μ b) * hexp b - (μ a) * hexp a
  rcases le_total A B with hAB | hBA
  · exact hle A B hAB
  · have h := hle B A hBA
    rw [riemannStieltjesCExp_swap β (s - c) A B, riemannStieltjesCExp_swap μ s A B] at h
    linear_combination -h

/-! ### Equivalence with Lebesgue–Stieltjes Measures -/

/-- For any `StieltjesFunction ℝ` $S$, `riemannStieltjesCExp` on $(A, B]$ coincides with the
Bochner integral of $e^{-s t}$ against `S.measure`. -/
theorem riemannStieltjesCExp_stieltjesFunction_eq (S : StieltjesFunction ℝ) (s : ℂ)
    {A B : ℝ} (hAB : A ≤ B) :
    riemannStieltjesCExp (fun t ↦ (S t : ℂ)) s A B =
      ∫ t in Ioc A B, Complex.exp (-s * t) ∂S.measure := by
  let ν : Measure ℝ := S.measure.restrict (Ioc A B)
  let volI : Measure ℝ := volume.restrict (Ioc A B)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by simp)
  have hvol_fin : IsFiniteMeasure volI := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hT : MeasurableSet T := (isClosed_le continuous_fst continuous_snd).measurableSet
  let K : ℝ → ℝ → ℂ := fun t u ↦ if t ≤ u then (-s) * Complex.exp (-s * u) else 0
  have h2 : Integrable (fun u : ℝ ↦ (-s) * Complex.exp (-s * u)) volI :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (-s) * Complex.exp (-s * u)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hK : Integrable (Function.uncurry K) (ν.prod volI) := by
    have hKun : Function.uncurry K =
        T.indicator fun p : ℝ × ℝ ↦ (-s) * Complex.exp (-s * p.2) := by
      ext ⟨t, u⟩; simp [K, T, Set.indicator]
    rw [hKun]
    simpa only [one_mul] using ((integrable_const (μ := ν) (1 : ℂ)).mul_prod h2).indicator hT
  have hL : (∫ t, (∫ u, K t u ∂volI) ∂ν) =
      Complex.exp (-s * B) * ((S B : ℂ) - (S A : ℂ)) -
        ∫ t in Ioc A B, Complex.exp (-s * t) ∂S.measure := by
    have hinner : ∀ t ∈ Ioc A B,
        (∫ u, K t u ∂volI) = Complex.exp (-s * B) - Complex.exp (-s * t) := fun t ht ↦ by
      have hKt : (fun u ↦ K t u) = (Ici t).indicator fun u ↦ (-s) * Complex.exp (-s * u) := by
        ext u; simp [K, Set.indicator]
      rw [hKt, setIntegral_indicator measurableSet_Ici,
        show Ioc A B ∩ Ici t = Icc t B by ext u; simp; grind,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
        intervalIntegral.integral_const_mul, neg_mul, mul_integral_cexp_neg_mul]
      ring
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t)) (Ioc A B) S.measure :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-s * t)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_sub (integrable_const _) hexp_int,
      setIntegral_const, Complex.real_smul, Measure.real, S.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (S.mono hAB))]
    simp only [Complex.ofReal_sub]; ring
  have hR : (∫ u, (∫ t, K t u ∂ν) ∂volI) =
      (-s) * (∫ u in A..B, Complex.exp (-s * u) * (S u : ℂ)) +
        (S A : ℂ) * (Complex.exp (-s * A) - Complex.exp (-s * B)) := by
    have hinner : ∀ u ∈ Ioc A B,
        (∫ t, K t u ∂ν) = (-s) * Complex.exp (-s * u) * ((S u : ℂ) - (S A : ℂ)) :=
      fun u hu ↦ by
        have hKu : (fun t ↦ K t u) = (Iic u).indicator fun _ ↦ (-s) * Complex.exp (-s * u) := by
          ext t; simp [K, Set.indicator]
        rw [hKu, setIntegral_indicator measurableSet_Iic,
          show Ioc A B ∩ Iic u = Ioc A u by ext t; simp; grind,
          setIntegral_const, Complex.real_smul, Measure.real, S.measure_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 (S.mono hu.1.le))]
        simp only [Complex.ofReal_sub]; ring
    have hS_int : IntervalIntegrable (S : ℝ → ℝ) volume A B := S.mono.intervalIntegrable
    have hintS : IntervalIntegrable (fun u : ℝ ↦ (S u : ℂ)) volume A B :=
      ⟨hS_int.1.ofReal, hS_int.2.ofReal⟩
    have hint1 : IntegrableOn (fun u : ℝ ↦ (-s) * (Complex.exp (-s * u) * (S u : ℂ)))
        (Ioc A B) volume :=
      ((intervalIntegrable_cexp_mul (s := s) hintS).const_mul (-s)).1
    have hint2 : IntegrableOn (fun u : ℝ ↦ (-s) * (Complex.exp (-s * u) * (S A : ℂ)))
        (Ioc A B) volume :=
      (((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-s * u)).mul
        continuous_const).const_mul (-s)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hcA : ∫ u in A..B, Complex.exp (-s * u) * (S A : ℂ) =
        (S A : ℂ) * ∫ u in A..B, Complex.exp (-s * u) := by
      simp_rw [mul_comm (Complex.exp (-s * _)) (S A : ℂ)]
      exact intervalIntegral.integral_const_mul (S A : ℂ) _
    have hcongr : ∫ u in Ioc A B, (∫ t, K t u ∂ν) =
        ∫ u in Ioc A B, (-s * (Complex.exp (-s * u) * (S u : ℂ)) -
          -s * (Complex.exp (-s * u) * (S A : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hinner u hu]; ring
    rw [hcongr, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      ← intervalIntegral.integral_of_le hAB, ← intervalIntegral.integral_of_le hAB, hcA,
      neg_mul, neg_mul, ← mul_assoc, mul_comm s (S A : ℂ), mul_assoc, mul_integral_cexp_neg_mul]
    ring
  have hswap := MeasureTheory.integral_integral_swap hK
  rw [hL, hR] at hswap
  rw [riemannStieltjesCExp_apply]
  linear_combination hswap

private lemma measureReal_Ioc_add (M : Measure ℝ) [IsLocallyFiniteMeasure M]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    M.real (Ioc a b) + M.real (Ioc b c) = M.real (Ioc a c) := by
  rw [← measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne, Ioc_union_Ioc_eq_Ioc hab hbc]

private lemma stieltjesOfMeasureFun_sub (M : Measure ℝ) [IsLocallyFiniteMeasure M]
    {a b : ℝ} (hab : a ≤ b) :
    (if 0 ≤ b then M.real (Ioc 0 b) else -M.real (Ioc b 0)) -
      (if 0 ≤ a then M.real (Ioc 0 a) else -M.real (Ioc a 0)) = M.real (Ioc a b) := by
  split_ifs with hb ha ha
  · linarith [measureReal_Ioc_add M ha hab]
  · rw [sub_neg_eq_add, add_comm, measureReal_Ioc_add M (lt_of_not_ge ha).le hb]
  · linarith
  · linarith [measureReal_Ioc_add M hab (lt_of_not_ge hb).le]

/-- Cumulative Stieltjes function of a locally finite Borel measure $M$ on $\mathbb{R}$,
normalized by $S_M(0) = 0$. -/
noncomputable def stieltjesOfMeasure (M : Measure ℝ) [IsLocallyFiniteMeasure M] :
    StieltjesFunction ℝ where
  toFun t := if 0 ≤ t then M.real (Ioc 0 t) else -M.real (Ioc t 0)
  mono' a b hab := by
    linarith [stieltjesOfMeasureFun_sub M hab, measureReal_nonneg (μ := M) (s := Ioc a b)]
  right_continuous' x := by
    have hinter : ⋂ n : ℕ, Ioc x (x + ((n : ℝ) + 1)⁻¹) = ∅ := by
      ext z
      simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, not_and, not_le]
      by_cases hxz : x < z
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxz)
        rw [one_div] at hn; exact ⟨n, fun _ ↦ by linarith⟩
      · exact ⟨0, fun h ↦ absurd h hxz⟩
    have hseq : Tendsto (fun n : ℕ ↦ M (Ioc x (x + ((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := M)
        (s := fun n : ℕ ↦ Ioc x (x + ((n : ℝ) + 1)⁻¹)) (fun _ ↦ nullMeasurableSet_Ioc)
        (fun m n hmn ↦ Ioc_subset_Ioc_right (add_le_add_right
          ((inv_le_inv₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)).2 (by gcongr)) x))
        ⟨0, (measure_Ioc_lt_top (μ := M)).ne⟩
      simpa [Function.comp_def, hinter] using h
    have hseqR : Tendsto (fun n : ℕ ↦ M.real (Ioc x (x + ((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
    have htend : Tendsto (fun y : ℝ ↦ M.real (Ioc x y)) (𝓝[≥] x) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
        ha.trans_le measureReal_nonneg, fun b hb ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hseqR.eventually (gt_mem_nhds hb)).exists
      filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right x (by positivity :
        (0 : ℝ) < ((n : ℝ) + 1)⁻¹))] with y hy
      exact (measureReal_mono (Ioc_subset_Ioc_right hy.2.le) measure_Ioc_lt_top.ne).trans_lt hn
    refine (by simpa using tendsto_const_nhds.add htend : Tendsto (fun y : ℝ ↦
        (if 0 ≤ x then M.real (Ioc 0 x) else -M.real (Ioc x 0)) + M.real (Ioc x y))
        (𝓝[≥] x) (𝓝 (if 0 ≤ x then M.real (Ioc 0 x) else -M.real (Ioc x 0)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    linarith [stieltjesOfMeasureFun_sub M hy]

/-- Pointwise evaluation of `stieltjesOfMeasure`. -/
@[simp, grind =]
theorem stieltjesOfMeasure_apply (M : Measure ℝ) [IsLocallyFiniteMeasure M] (t : ℝ) :
    stieltjesOfMeasure M t = if 0 ≤ t then M.real (Ioc 0 t) else -M.real (Ioc t 0) := by
  unfold stieltjesOfMeasure; rfl

/-- Normalization at the origin: `stieltjesOfMeasure M 0 = 0`. -/
theorem stieltjesOfMeasure_zero (M : Measure ℝ) [IsLocallyFiniteMeasure M] :
    stieltjesOfMeasure M 0 = 0 := by simp

/-- The Lebesgue–Stieltjes measure generated by `stieltjesOfMeasure M` recovers `M`. -/
@[simp]
theorem measure_stieltjesOfMeasure (M : Measure ℝ) [IsLocallyFiniteMeasure M] :
    (stieltjesOfMeasure M).measure = M := by
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [StieltjesFunction.measure_Ioc, stieltjesOfMeasure_apply, stieltjesOfMeasure_apply,
    stieltjesOfMeasureFun_sub M hab.le, Measure.real, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]

end BilateralLaplace
