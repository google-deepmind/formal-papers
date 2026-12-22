module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Stochastic Quadratic Variation Brackets, Kunita–Watanabe Inequality, and Compensated Martingales

This module develops stochastic quadratic variation and covariation brackets, exact pathwise total
variation and polarization identities, the Kunita–Watanabe inequality, and compensated squared and
product martingales of Brownian Itô integrals:

1. **Stochastic brackets and predictable quadratic variation**:
   `ProbabilityTheory.itoCovariation`, `ProbabilityTheory.itoQuadVar`, and
   `ProbabilityTheory.IsPredictableQuadVar`, together with bilinearity, predictability, and
   pathwise continuity/monotonicity APIs.
2. **Total variation, polarization, and the Kunita–Watanabe inequality**:
   exact pathwise total variation of cumulative Lebesgue Bochner integrals on `ℝ≥0`
   (`ProbabilityTheory.eVariationOn_integral_Ioc_nnvolume`), polarization of `itoCovariation`,
   exact pathwise total variation of `itoCovariation`, and the Kunita–Watanabe inequality in
   integral and pathwise variation forms.
3. **Compensated squared and product martingales**:
   the `(ℱ, P)`-martingale property of `(hW.itoIntegral H)^2 - itoQuadVar H` and
   `hW.itoIntegral H * hW.itoIntegral K - itoCovariation H K`, and identification of
   `itoQuadVar H` as the predictable quadratic variation of `hW.itoIntegral H`.

## Main declarations

* `ProbabilityTheory.itoCovariation`, `ProbabilityTheory.itoQuadVar`,
  `ProbabilityTheory.IsPredictableQuadVar`.
* `ProbabilityTheory.eVariationOn_integral_Ioc_nnvolume`,
  `ProbabilityTheory.itoCovariation_eq_polarization`,
  `ProbabilityTheory.itoCovariation_eq_polarization_indist`,
  `ProbabilityTheory.ae_eVariationOn_itoCovariation_eq`,
  `ProbabilityTheory.ae_sq_integral_abs_mul_le_itoQuadVar`,
  `ProbabilityTheory.ae_sq_variationOnFromTo_itoCovariation_le`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_sq_itoIntegral_sub_itoQuadVar`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isPredictableQuadVar_itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_itoIntegral_mul_sub_itoCovariation`.

## References

* Xi Wang, Victor Solo, *Geometry-preserving Numerical Scheme for Riemannian Stochastic
  Differential Equations*, arXiv:2504.12631 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Stochastic quadratic covariation and predictable quadratic variation -/
namespace ProbabilityTheory

section StochasticBrackets

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Bilinear cumulative quadratic covariation bracket `∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume`. -/
def itoCovariation (H K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume

/-- Definitional unfolding lemma for `ProbabilityTheory.itoCovariation`. -/
theorem itoCovariation_def (H K : ℝ≥0 → Ω → ℝ) :
    itoCovariation H K = fun t ω ↦ ∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume := by rfl

/-- Pointwise evaluation of `itoCovariation H K` at time `t` and sample `ω`. -/
@[simp, grind =] theorem itoCovariation_apply (H K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    itoCovariation H K t ω = ∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume := by rfl

/-- `itoCovariation H K` vanishes identically at time `0`. -/
theorem itoCovariation_zero_time (H K : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    itoCovariation H K 0 ω = 0 := by simp [itoCovariation_apply]

/-- `itoCovariation` vanishes identically when its first integrand is `0`. -/
@[simp] theorem itoCovariation_zero_left (K : ℝ≥0 → Ω → ℝ) :
    itoCovariation (0 : ℝ≥0 → Ω → ℝ) K = 0 := by ext t ω; simp

/-- `itoCovariation` vanishes identically when its second integrand is `0`. -/
@[simp] theorem itoCovariation_zero_right (H : ℝ≥0 → Ω → ℝ) :
    itoCovariation H (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext t ω; simp

/-- `itoCovariation` is symmetric in its two integrand arguments. -/
theorem itoCovariation_comm (H K : ℝ≥0 → Ω → ℝ) : itoCovariation H K = itoCovariation K H := by
  ext t ω; simp_rw [itoCovariation_apply, mul_comm]

/-- Scaling the first integrand of `itoCovariation` by a constant `c` scales the bracket by `c`. -/
@[simp] theorem itoCovariation_const_mul_left (c : ℝ) (H K : ℝ≥0 → Ω → ℝ) :
    itoCovariation (fun t ω ↦ c * H t ω) K = fun t ω ↦ c * itoCovariation H K t ω := by
  ext t ω; simp_rw [itoCovariation_apply, mul_assoc, integral_const_mul]

/-- Scaling the second integrand of `itoCovariation` by a constant `c` scales the bracket by
`c`. -/
@[simp] theorem itoCovariation_const_mul_right (c : ℝ) (H K : ℝ≥0 → Ω → ℝ) :
    itoCovariation H (fun t ω ↦ c * K t ω) = fun t ω ↦ c * itoCovariation H K t ω := by
  rw [itoCovariation_comm, itoCovariation_const_mul_left, itoCovariation_comm]

/-- Negating the first integrand of `itoCovariation` negates the bracket. -/
@[simp] theorem itoCovariation_neg_left (H K : ℝ≥0 → Ω → ℝ) :
    itoCovariation (-H) K = -itoCovariation H K := by
  ext t ω; simp [itoCovariation_apply, integral_neg]

/-- Negating the second integrand of `itoCovariation` negates the bracket. -/
@[simp] theorem itoCovariation_neg_right (H K : ℝ≥0 → Ω → ℝ) :
    itoCovariation H (-K) = -itoCovariation H K := by
  ext t ω; simp [itoCovariation_apply, integral_neg]

/-- Pathwise left additivity of `itoCovariation` under integrable products on `Ioc 0 t`. -/
theorem itoCovariation_add_left {H₁ H₂ K : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h₁ : IntegrableOn (fun s ↦ H₁ s ω * K s ω) (Ioc 0 t) nnvolume)
    (h₂ : IntegrableOn (fun s ↦ H₂ s ω * K s ω) (Ioc 0 t) nnvolume) :
    itoCovariation (H₁ + H₂) K t ω = itoCovariation H₁ K t ω + itoCovariation H₂ K t ω := by
  simp only [itoCovariation_apply, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

/-- Pathwise right additivity of `itoCovariation` under integrable products on `Ioc 0 t`. -/
theorem itoCovariation_add_right {H K₁ K₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h₁ : IntegrableOn (fun s ↦ H s ω * K₁ s ω) (Ioc 0 t) nnvolume)
    (h₂ : IntegrableOn (fun s ↦ H s ω * K₂ s ω) (Ioc 0 t) nnvolume) :
    itoCovariation H (K₁ + K₂) t ω = itoCovariation H K₁ t ω + itoCovariation H K₂ t ω := by
  simp only [itoCovariation_apply, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Pathwise left subtraction linearity of `itoCovariation` under integrable products on
`Ioc 0 t`. -/
theorem itoCovariation_sub_left {H₁ H₂ K : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h₁ : IntegrableOn (fun s ↦ H₁ s ω * K s ω) (Ioc 0 t) nnvolume)
    (h₂ : IntegrableOn (fun s ↦ H₂ s ω * K s ω) (Ioc 0 t) nnvolume) :
    itoCovariation (H₁ - H₂) K t ω = itoCovariation H₁ K t ω - itoCovariation H₂ K t ω := by
  simp only [itoCovariation_apply, Pi.sub_apply, sub_mul]; exact integral_sub h₁ h₂

/-- Pathwise right subtraction linearity of `itoCovariation` under integrable products on
`Ioc 0 t`. -/
theorem itoCovariation_sub_right {H K₁ K₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h₁ : IntegrableOn (fun s ↦ H s ω * K₁ s ω) (Ioc 0 t) nnvolume)
    (h₂ : IntegrableOn (fun s ↦ H s ω * K₂ s ω) (Ioc 0 t) nnvolume) :
    itoCovariation H (K₁ - K₂) t ω = itoCovariation H K₁ t ω - itoCovariation H K₂ t ω := by
  simp only [itoCovariation_apply, Pi.sub_apply, mul_sub]; exact integral_sub h₁ h₂

/-- `itoCovariation H K` is strongly predictable whenever `H` and `K` are strongly predictable. -/
theorem isStronglyPredictable_itoCovariation {ℱ : Filtration ℝ≥0 mΩ} {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (itoCovariation H K) := isStronglyPredictable_integral_mul hH hK

/-- Almost every sample path of `itoCovariation H K` is continuous on `ℝ≥0` when
`H, K ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_itoCovariation {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H K : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ itoCovariation H K t ω) :=
  (hH.ae_integrableOn_mul hK).mono fun _ hω ↦ continuous_integral_Ioc_of_forall_integrable hω

/-- Cumulative quadratic variation bracket `∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume`. -/
def itoQuadVar (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume

/-- Definitional unfolding lemma for `ProbabilityTheory.itoQuadVar`. -/
theorem itoQuadVar_def (H : ℝ≥0 → Ω → ℝ) :
    itoQuadVar H = fun t ω ↦ ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by rfl

/-- Pointwise evaluation of `itoQuadVar H` at time `t` and sample `ω`. -/
@[simp, grind =] theorem itoQuadVar_apply (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    itoQuadVar H t ω = ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by rfl

/-- The diagonal covariation `itoCovariation H H` equals `itoQuadVar H`. -/
@[simp] theorem itoCovariation_self (H : ℝ≥0 → Ω → ℝ) : itoCovariation H H = itoQuadVar H := by
  ext t ω; simp_rw [itoCovariation_apply, itoQuadVar_apply, sq]

/-- `itoQuadVar H` vanishes identically at time `0`. -/
theorem itoQuadVar_zero_time (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : itoQuadVar H 0 ω = 0 := by
  simp [itoQuadVar_apply]

/-- The quadratic variation bracket of the zero integrand vanishes identically. -/
@[simp] theorem itoQuadVar_zero : itoQuadVar (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext t ω; simp

/-- Scaling the integrand of `itoQuadVar` by a constant `c` scales the bracket by `c ^ 2`. -/
@[simp] theorem itoQuadVar_const_mul (c : ℝ) (H : ℝ≥0 → Ω → ℝ) :
    itoQuadVar (fun t ω ↦ c * H t ω) = fun t ω ↦ c ^ 2 * itoQuadVar H t ω := by
  ext t ω; simp_rw [itoQuadVar_apply, mul_pow, integral_const_mul]

/-- Every value of `itoQuadVar H` is nonnegative. -/
theorem itoQuadVar_nonneg (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ itoQuadVar H t ω :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `itoQuadVar H` is strongly predictable whenever `H` is strongly predictable. -/
theorem isStronglyPredictable_itoQuadVar {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) : IsStronglyPredictable ℱ (itoQuadVar H) :=
  isStronglyPredictable_integral_sq hH

/-- Almost every sample path of `itoQuadVar H` is continuous on `ℝ≥0` when
`H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_itoQuadVar {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ itoQuadVar H t ω) :=
  hH.ae_integrableOn_sq.mono fun _ hω ↦ continuous_integral_Ioc_of_forall_integrable hω

/-- Almost every sample path of `itoQuadVar H` is monotone nondecreasing on `ℝ≥0` when
`H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_monotone_itoQuadVar {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ itoQuadVar H t ω) :=
  hH.ae_integrableOn_sq.mono fun _ hω _ t hst ↦
    setIntegral_mono_set (hω t) (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ hu ↦ Ioc_subset_Ioc_right hst hu)

/-- `IsPredictableQuadVar ℱ P M A` states that `A` is a predictable quadratic variation (compensator
of `M^2`) on `(ℱ, P)`: `A` is strongly adapted, `L¹(P)` at each time, vanishes `P`-almost surely at
time `0`, has `P`-almost surely continuous nondecreasing sample paths, and makes `M^2 - A` an
`(ℱ, P)`-martingale. -/
def IsPredictableQuadVar (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M A : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ A ∧ (∀ t : ℝ≥0, Integrable (A t) P) ∧ (A 0 =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) ∧
    Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P

/-- Definitional `↔` characterization of `IsPredictableQuadVar`. -/
@[simp, grind =] theorem isPredictableQuadVar_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} :
    IsPredictableQuadVar ℱ P M A ↔
      StronglyAdapted ℱ A ∧ (∀ t : ℝ≥0, Integrable (A t) P) ∧ (A 0 =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) ∧
        Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P := by rfl

/-- Extract strong adaptedness of the bracket from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.stronglyAdapted {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) : StronglyAdapted ℱ A := h.1

/-- Extract fixed-time `L¹(P)` integrability of the bracket from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.integrable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) (t : ℝ≥0) :
    Integrable (A t) P := h.2.1 t

/-- Extract almost-sure vanishing at time `0` from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.zero_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) : A 0 =ᵐ[P] 0 := h.2.2.1

/-- Extract almost-sure path continuity and monotonicity from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.ae_continuous_and_monotone {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) := h.2.2.2.1

/-- Extract almost-sure path continuity of the bracket from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.ae_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) := h.2.2.2.1.mono fun _ hω ↦ hω.1

/-- Extract almost-sure path monotonicity of the bracket from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.ae_monotone {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) := h.2.2.2.1.mono fun _ hω ↦ hω.2

/-- Extract the compensated-square martingale property from `IsPredictableQuadVar`. -/
theorem IsPredictableQuadVar.martingale_sq_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M A : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M A) :
    Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P := h.2.2.2.2

/-- Transfer `IsPredictableQuadVar` across `P`-almost-everywhere equal processes at each time when
the new bracket is strongly adapted and has `P`-almost surely continuous monotone paths. -/
theorem IsPredictableQuadVar.congr {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M₁ M₂ A₁ A₂ : ℝ≥0 → Ω → ℝ} (h : IsPredictableQuadVar ℱ P M₁ A₁)
    (hA₂_sa : StronglyAdapted ℱ A₂)
    (hA₂_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ A₂ t ω) ∧ Monotone (fun t ↦ A₂ t ω))
    (hM : ∀ t, M₁ t =ᵐ[P] M₂ t) (hA : ∀ t, A₁ t =ᵐ[P] A₂ t)
    (hM₂_sa : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ M₂ t ω ^ 2)) :
    IsPredictableQuadVar ℱ P M₂ A₂ := by
  refine ⟨hA₂_sa, fun t ↦ (h.integrable t).congr (hA t), (hA 0).symm.trans h.zero_ae_eq,
    hA₂_path, h.martingale_sq_sub.congr (fun t ↦ (hM₂_sa t).sub (hA₂_sa t)) fun t ↦ ?_⟩
  filter_upwards [hM t, hA t] with ω hm ha
  rw [hm, ha]

end StochasticBrackets

/-! ### Total variation, polarization, and Kunita–Watanabe inequality -/

section TotalVariation

/-- Deterministic total variation of a cumulative half-line Lebesgue Bochner integral: if `f` is
integrable on `Ioc 0 t` with respect to `TauCeti.nnvolume` and `s ≤ t`, then
`eVariationOn (fun u ↦ ∫ r in Ioc 0 u, f r ∂nnvolume) (Icc s t) =
ENNReal.ofReal (∫ r in Ioc s t, |f r| ∂nnvolume)`. -/
theorem eVariationOn_integral_Ioc_nnvolume {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : IntegrableOn f (Ioc 0 t) nnvolume) :
    eVariationOn (fun u : ℝ≥0 ↦ ∫ r in Ioc 0 u, f r ∂nnvolume) (Icc s t) =
      ENNReal.ofReal (∫ r in Ioc s t, |f r| ∂nnvolume) := by
  let g : ℝ≥0 → ℝ := (Ioc 0 t).indicator f
  have hg : Integrable g nnvolume := (integrable_indicator_iff measurableSet_Ioc).mpr hf
  let G : ℝ≥0 → ℝ := fun u ↦ ∫ r in Ioc 0 u, g r ∂nnvolume
  have hG_cont : Continuous G :=
    continuous_integral_Ioc_of_forall_integrable fun _ ↦ hg.integrableOn
  have hstep {a b : ℝ≥0} (hab : a ≤ b) : G b - G a = ∫ r in Ioc a b, g r ∂nnvolume := by
    dsimp only [G]; rw [← Ioc_union_Ioc_eq_Ioc zero_le hab, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 a) (h2 : _ ∈ Ioc a b) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc hg.integrableOn hg.integrableOn, add_sub_cancel_left]
  have hG_bv : BoundedVariationOn G (Icc s t) := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∫ r, ‖g r‖ ∂nnvolume)))
    simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]; rintro n u ⟨hu_mono, -⟩
    have hd : Set.Pairwise (↑(Finset.range n))
        (Function.onFun Disjoint fun i ↦ Ioc (u i) (u (i + 1))) :=
      hu_mono.pairwise_disjoint_on_Ioc_succ.set_pairwise _
    refine (Finset.sum_le_sum
      (g := fun i ↦ ENNReal.ofReal (∫ r in Ioc (u i) (u (i + 1)), ‖g r‖ ∂nnvolume))
      fun i _ ↦ ?_).trans ?_
    · rw [edist_dist, dist_eq_norm, hstep (hu_mono (Nat.le_succ i))]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm g)
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _,
        ← integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc) hd
          fun _ _ ↦ hg.norm.integrableOn]
      exact ENNReal.ofReal_le_ofReal
        (setIntegral_le_integral hg.norm (.of_forall fun _ ↦ norm_nonneg _))
  let g_st : ℝ≥0 → ℝ := (Ioc s t).indicator f
  have hg_st : Integrable g_st nnvolume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hf.mono_set (Ioc_subset_Ioc_left zero_le))
  have hν_eq : nnvolume.withDensityᵥ g_st = hG_bv.vectorMeasureIcc hst := by
    rw [hG_bv.eq_vectorMeasureIcc_iff hst (fun _ _ ↦ hG_cont.continuousWithinAt)]
    refine ⟨restrict_withDensityᵥ_indicator measurableSet_Ioc hg_st, fun x hx ↦ ?_⟩
    rw [withDensityᵥ_apply hg_st measurableSet_Ioc, hstep hx.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp [g_st, g, show r ∈ Ioc s t from ⟨hr.1, hr.2.trans hx.2⟩,
        show r ∈ Ioc 0 t from ⟨zero_le.trans_lt hr.1, hr.2.trans hx.2⟩]
  have hvar := congrArg (fun μ : VectorMeasure ℝ≥0 ℝ ↦ μ.variation (Ioc s t)) hν_eq
  rw [Measure.variation_withDensityᵥ hg_st, withDensity_apply _ measurableSet_Ioc,
    hG_bv.variation_vectorMeasureIcc_Ioc hst (fun _ _ ↦ hG_cont.continuousWithinAt) le_rfl le_rfl,
    eVariationOn.congr (g := fun u ↦ ∫ r in Ioc 0 u, f r ∂nnvolume)
      (fun u (hu : u ∈ Icc s t) ↦ setIntegral_congr_fun measurableSet_Ioc fun r (hr : r ∈ Ioc 0 u) ↦
        indicator_of_mem (⟨hr.1, hr.2.trans hu.2⟩ : r ∈ Ioc 0 t) _)] at hvar
  have hf_abs : Integrable (fun r ↦ |f r|) (nnvolume.restrict (Ioc s t)) := by
    simpa only [Real.norm_eq_abs] using (hf.mono_set (Ioc_subset_Ioc_left zero_le)).norm
  rw [← hvar, ofReal_integral_eq_lintegral_ofReal hf_abs (.of_forall fun _ ↦ abs_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
    simp [g_st, hr, Real.eNorm_eq_ofReal_abs]

end TotalVariation

section PolarizationAndKunitaWatanabe

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {H K : ℝ≥0 → Ω → ℝ}

/-- Pathwise polarization identity expressing `itoCovariation H K t ω` via `itoQuadVar (H + K)` and
`itoQuadVar (H - K)` whenever `H · ω` and `K · ω` have integrable squares on `Ioc 0 t`. -/
theorem itoCovariation_eq_polarization {t : ℝ≥0} {ω : Ω}
    (hH : MemLp (fun s ↦ H s ω) 2 (nnvolume.restrict (Ioc 0 t)))
    (hK : MemLp (fun s ↦ K s ω) 2 (nnvolume.restrict (Ioc 0 t))) :
    itoCovariation H K t ω =
      (1 / 4 : ℝ) * (itoQuadVar (H + K) t ω - itoQuadVar (H - K) t ω) := by
  have hp : IntegrableOn (fun s ↦ (H s ω + K s ω) ^ 2) (Ioc 0 t) nnvolume :=
    (hH.add hK).integrable_sq
  have hm : IntegrableOn (fun s ↦ (H s ω - K s ω) ^ 2) (Ioc 0 t) nnvolume :=
    (hH.sub hK).integrable_sq
  simp only [itoCovariation_apply, itoQuadVar_apply, Pi.add_apply, Pi.sub_apply]
  rw [← integral_sub hp hm, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

/-- Almost-sure polarization identity `itoCovariation H K ≡ᵐ[P] (1/4) (itoQuadVar (H + K) -
itoQuadVar (H - K))` for `H, K ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem itoCovariation_eq_polarization_indist
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    itoCovariation H K ≡ᵐ[P]
      fun t ω ↦ (1 / 4 : ℝ) * (itoQuadVar (H + K) t ω - itoQuadVar (H - K) t ω) := by
  filter_upwards [hH.ae_memLp, hK.ae_memLp] with ω hmH hmK t
  have h1 := hmH t; have h2 := hmK t
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at h1 h2
  exact itoCovariation_eq_polarization h1 h2

private lemma sq_setIntegral_abs_mul_le {f g : ℝ≥0 → ℝ} {s t : ℝ≥0}
    (hf : MemLp f 2 (nnvolume.restrict (Ioc s t)))
    (hg : MemLp g 2 (nnvolume.restrict (Ioc s t))) :
    (∫ u in Ioc s t, |f u * g u| ∂nnvolume) ^ 2 ≤
      (∫ u in Ioc s t, (f u) ^ 2 ∂nnvolume) * (∫ u in Ioc s t, (g u) ^ 2 ∂nnvolume) := by
  let μ := nnvolume.restrict (Ioc s t)
  have hnorm_sq {v : ℝ≥0 → ℝ} (hv : MemLp v 2 μ) :
      have hva : MemLp (fun u ↦ |v u|) 2 μ := by simpa only [Real.norm_eq_abs] using hv.norm
      ‖hva.toLp (fun u ↦ |v u|)‖ ^ 2 = ∫ u, (v u) ^ 2 ∂μ := by
    intro hva; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hva.coeFn_toLp.mono fun u hu ↦ ?_)
    change inner ℝ ((hva.toLp fun x ↦ |v x|) u) ((hva.toLp fun x ↦ |v x|) u) = (v u) ^ 2
    rw [hu]; simp [sq]
  have hfa : MemLp (fun u ↦ |f u|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have hga : MemLp (fun u ↦ |g u|) 2 μ := by simpa only [Real.norm_eq_abs] using hg.norm
  let uf : Lp ℝ 2 μ := hfa.toLp (fun u ↦ |f u|); let ug : Lp ℝ 2 μ := hga.toLp (fun u ↦ |g u|)
  have hinner : ∫ u, |f u * g u| ∂μ = ⟪uf, ug⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfa.coeFn_toLp, hga.coeFn_toLp] with u huf hug
    change |f u * g u| = inner ℝ ((hfa.toLp fun x ↦ |f x|) u) ((hga.toLp fun x ↦ |g x|) u)
    rw [huf, hug]; simp [abs_mul, mul_comm]
  have hsq := pow_le_pow_left₀ (hinner ▸ integral_nonneg fun _ ↦ abs_nonneg _)
    (real_inner_le_norm uf ug) 2
  rwa [← hinner, mul_pow, hnorm_sq hf, hnorm_sq hg] at hsq

/-- **Pathwise total variation of `itoCovariation`**: for `H, K ∈ LocallyBrownianIntegrable ℱ P`,
outside one common `P`-null set, for every `s ≤ t`,
`eVariationOn (fun u ↦ itoCovariation H K u ω) (Icc s t) =
ENNReal.ofReal (∫ u in Ioc s t, |H u ω * K u ω| ∂nnvolume)`. -/
theorem ae_eVariationOn_itoCovariation_eq
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    ∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      eVariationOn (fun u : ℝ≥0 ↦ itoCovariation H K u ω) (Icc s t) =
        ENNReal.ofReal (∫ u in Ioc s t, |H u ω * K u ω| ∂nnvolume) :=
  (hH.ae_integrableOn_mul hK).mono fun _ hω _ t hst ↦ eVariationOn_integral_Ioc_nnvolume hst (hω t)

/-- **Kunita–Watanabe Cauchy–Schwarz inequality (integral form)**. -/
theorem ae_sq_integral_abs_mul_le_itoQuadVar
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    ∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      (∫ u in Ioc s t, |H u ω * K u ω| ∂nnvolume) ^ 2 ≤
        (itoQuadVar H t ω - itoQuadVar H s ω) * (itoQuadVar K t ω - itoQuadVar K s ω) := by
  filter_upwards [hH.ae_memLp, hK.ae_memLp, hH.ae_integrableOn_sq, hK.ae_integrableOn_sq]
    with ω hmH hmK hiH hiK s t hst
  have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left zero_le
  have hmH_t := hmH t; have hmK_t := hmK t
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmH_t hmK_t
  have hdiff (G : ℝ≥0 → Ω → ℝ) (hi : ∀ T, IntegrableOn (fun r ↦ (G r ω) ^ 2) (Ioc 0 T) nnvolume) :
      ∫ u in Ioc s t, (G u ω) ^ 2 ∂nnvolume = itoQuadVar G t ω - itoQuadVar G s ω := by
    simp only [itoQuadVar_apply]
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hi s) ((hi t).mono_set hsub), add_sub_cancel_left]
  rw [← hdiff H hiH, ← hdiff K hiK]
  exact sq_setIntegral_abs_mul_le (hmH_t.mono_measure (Measure.restrict_mono_set _ hsub))
    (hmK_t.mono_measure (Measure.restrict_mono_set _ hsub))

/-- **Kunita–Watanabe inequality (variation form)**. -/
theorem ae_sq_variationOnFromTo_itoCovariation_le
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    ∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      (_root_.variationOnFromTo (fun u ↦ itoCovariation H K u ω) univ s t) ^ 2 ≤
        (itoQuadVar H t ω - itoQuadVar H s ω) * (itoQuadVar K t ω - itoQuadVar K s ω) := by
  filter_upwards [ae_eVariationOn_itoCovariation_eq hH hK,
    ae_sq_integral_abs_mul_le_itoQuadVar hH hK] with ω hvar hkw s t hst
  rw [_root_.variationOnFromTo.eq_of_le _ _ hst, univ_inter, hvar hst,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact hkw hst

end PolarizationAndKunitaWatanabe

end ProbabilityTheory

/-! ### Compensated squared and product martingales of Brownian Itô integrals -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section CompensatedMartingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H K : ℝ≥0 → Ω → ℝ}

private lemma integrable_itoCovariation_of_brownianIntegrable [SFinite P]
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) (t : ℝ≥0) :
    Integrable (itoCovariation H K t) P := by
  have hmH := hH.memLp t; have hmK := hK.memLp t
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmH hmK
  exact (hmH.integrable_mul hmK).integral_prod_right

private lemma setIntegral_sq_itoIntegral_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    ∫ ω in B, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 ∂P =
      ∫ ω in B, (itoQuadVar H t ω - itoQuadVar H s ω) ∂P := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hBm : MeasurableSet B := ℱ.le s B hB
  let τ : Ω → WithTop ℝ≥0 := B.piecewise (fun _ ↦ s) (fun _ ↦ t)
  have hτ : IsStoppingTime ℱ τ :=
    (isStoppingTime_const ℱ s).piecewise_of_le (isStoppingTime_const ℱ t)
      (i := s) (fun _ ↦ le_rfl) (fun _ ↦ WithTop.coe_le_coe.mpr hst) hB
  let Hτ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then H u ω else 0
  have hdiff_bi : BrownianIntegrable ℱ P (H - Hτ) := hH.sub (hH.ite_le hτ)
  have hito_ae : hW.itoIntegral (H - Hτ) t =ᵐ[P]
      fun ω ↦ B.indicator (fun ω' ↦ hW.itoIntegral H t ω' - hW.itoIntegral H s ω') ω := by
    filter_upwards [(hW.itoIntegral_sub_indist hc hH (hH.ite_le hτ)).ae_eq_eval t,
      (hW.stoppedProcess_itoIntegral_indist hc hH hτ).ae_eq_eval t] with ω hsub hstop
    dsimp only [Pi.sub_apply] at hsub; rw [hsub, ← hstop]
    by_cases hω : ω ∈ B
    · have hτ_eq : τ ω = (s : WithTop ℝ≥0) := Set.piecewise_eq_of_mem _ _ _ hω
      rw [indicator_of_mem hω, stoppedProcess_eq_of_ge (hτ_eq ▸ WithTop.coe_le_coe.mpr hst),
        hτ_eq]; rfl
    · have hτ_eq : τ ω = (t : WithTop ℝ≥0) := Set.piecewise_eq_of_notMem _ _ _ hω
      rw [indicator_of_notMem hω, stoppedProcess_eq_of_le (hτ_eq ▸ le_rfl), sub_self]
  have hiso := hW.integral_sq_itoIntegral hc hdiff_bi t
  have hlhs : ∫ ω, (hW.itoIntegral (H - Hτ) t ω) ^ 2 ∂P =
      ∫ ω in B, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 ∂P := by
    rw [integral_congr_ae (hito_ae.mono fun _ hω ↦ congrArg (· ^ 2) hω), ← integral_indicator hBm]
    congr 1 with ω; by_cases hω : ω ∈ B <;> simp [hω]
  have hdiff_lp : MemLp (Function.uncurry (H - Hτ)) 2 ((timeMeasure t).prod P) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def] using
      hdiff_bi.memLp t
  have hdiff_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ ((H - Hτ) p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) := hdiff_lp.integrable_sq
  have hrhs : ∫ p, ((H - Hτ) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ ω in B, (itoQuadVar H t ω - itoQuadVar H s ω) ∂P := by
    rw [integral_prod_symm _ hdiff_sq_int, ← integral_indicator hBm]
    refine integral_congr_ae (hH.locallyBrownianIntegrable.ae_integrableOn_sq.mono fun ω hiω ↦ ?_)
    dsimp only; by_cases hω : ω ∈ B
    · have hτ_eq : τ ω = (s : WithTop ℝ≥0) := Set.piecewise_eq_of_mem _ _ _ hω
      rw [indicator_of_mem hω, timeMeasure_def, ← nnvolume_def, show itoQuadVar H t ω -
        itoQuadVar H s ω = ∫ u in Ioc s t, (H u ω) ^ 2 ∂nnvolume by
          simp only [itoQuadVar_apply]; rw [← Ioc_union_Ioc_eq_Ioc zero_le hst, setIntegral_union
            (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
            measurableSet_Ioc (hiω s) ((hiω t).mono_set (Ioc_subset_Ioc_left zero_le)),
            add_sub_cancel_left],
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with u
      change (Ioc 0 t).indicator (fun x ↦
          (H x ω - if (x : WithTop ℝ≥0) ≤ τ ω then H x ω else 0) ^ 2) u =
        (Ioc s t).indicator (fun x ↦ (H x ω) ^ 2) u
      rw [hτ_eq]
      by_cases hu1 : u ∈ Ioc 0 t <;> by_cases hu2 : u ∈ Ioc s t
      · rw [indicator_of_mem hu1, indicator_of_mem hu2,
          ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.mpr hu2.1)), sub_zero]
      · rw [indicator_of_mem hu1, indicator_of_notMem hu2,
          ite_eq_left (WithTop.coe_le_coe.mpr (le_of_not_gt fun hsu ↦ hu2 ⟨hsu, hu1.2⟩)), sub_self,
          zero_pow two_ne_zero]
      · exact absurd ⟨zero_le.trans_lt hu2.1, hu2.2⟩ hu1
      · rw [indicator_of_notMem hu1, indicator_of_notMem hu2]
    · have hτ_eq : τ ω = (t : WithTop ℝ≥0) := Set.piecewise_eq_of_notMem _ _ _ hω
      rw [indicator_of_notMem hω, timeMeasure_def, ← nnvolume_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        change (H u ω - if (u : WithTop ℝ≥0) ≤ τ ω then H u ω else 0) ^ 2 = 0
        rw [hτ_eq, ite_eq_left (WithTop.coe_le_coe.mpr hu.2), sub_self, zero_pow two_ne_zero]
  rwa [hlhs, hrhs] at hiso

/-- **Compensated squared Brownian Itô integral is a martingale**. -/
theorem martingale_sq_itoIntegral_sub_itoQuadVar (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    Martingale (fun t ω ↦ (hW.itoIntegral H t ω) ^ 2 - itoQuadVar H t ω) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let I := hW.itoIntegral H
  have hI_mart := hW.martingale_itoIntegral hc hH
  have hQ_sa := (isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted
  have hQ_int (u : ℝ≥0) : Integrable (itoQuadVar H u) P := by
    simpa only [itoCovariation_self] using integrable_itoCovariation_of_brownianIntegrable hH hH u
  refine ⟨fun t ↦ ((hI_mart.stronglyAdapted t).pow 2).sub (hQ_sa t), fun {s t} hst ↦ ?_⟩
  have hD_int : Integrable (fun ω ↦ (I t ω - I s ω) ^ 2) P :=
    ((hW.memLp_itoIntegral hc hH t).sub (hW.memLp_itoIntegral hc hH s)).integrable_sq
  have hcond_eq : P[itoQuadVar H t - itoQuadVar H s | ℱ s] =ᵐ[P]
      P[fun ω ↦ (I t ω - I s ω) ^ 2 | ℱ s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hD_int
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun B hB _ ↦ (setIntegral_condExp (ℱ.le s) ((hQ_int t).sub (hQ_int s)) hB).trans
        (setIntegral_sq_itoIntegral_sub_eq hW hc hH hst hB).symm)
      stronglyMeasurable_condExp.aestronglyMeasurable
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ s)
      (hW.memLp_itoIntegral hc hH t).integrable_sq (hQ_int t),
    hW.condExp_sq_itoIntegral_sub hc hH hst, hcond_eq.symm,
    MeasureTheory.condExp_sub (m := ℱ s) (hQ_int t) (hQ_int s)] with ω h1 h2 h3 h4
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hQ_sa s) (hQ_int s)] at h4
  have h1' : P[fun ω' ↦ I t ω' ^ 2 - itoQuadVar H t ω' | ℱ s] ω =
      P[fun ω' ↦ I t ω' ^ 2 | ℱ s] ω - P[itoQuadVar H t | ℱ s] ω := h1
  dsimp only [Pi.sub_apply, I] at h1' h2 h3 h4 ⊢; linarith

/-- **`itoQuadVar H` is the predictable quadratic variation of `hW.itoIntegral H`**. -/
theorem isPredictableQuadVar_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    IsPredictableQuadVar ℱ P (hW.itoIntegral H) (itoQuadVar H) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨(isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted,
    fun t ↦ by simpa only [itoCovariation_self] using
      integrable_itoCovariation_of_brownianIntegrable hH hH t,
    .of_forall (itoQuadVar_zero_time H), ?_, hW.martingale_sq_itoIntegral_sub_itoQuadVar hc hH⟩
  filter_upwards [ae_continuous_itoQuadVar hH.locallyBrownianIntegrable,
    ae_monotone_itoQuadVar hH.locallyBrownianIntegrable] with _ h1 h2; exact ⟨h1, h2⟩

/-- **Compensated product of two Brownian Itô integrals is a martingale**. -/
theorem martingale_itoIntegral_mul_sub_itoCovariation (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    Martingale (fun t ω ↦ hW.itoIntegral H t ω * hW.itoIntegral K t ω -
      itoCovariation H K t ω) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHK_add : BrownianIntegrable ℱ P (H + K) := hH.add hK
  have h_pol := ((hW.martingale_sq_itoIntegral_sub_itoQuadVar hc hHK_add).sub
    (hW.martingale_sq_itoIntegral_sub_itoQuadVar hc (hH.sub hK))).smul (1 / 4 : ℝ)
  have hIH := (hW.martingale_itoIntegral hc hH).stronglyAdapted
  have hIK := (hW.martingale_itoIntegral hc hK).stronglyAdapted
  have hcov := (isStronglyPredictable_itoCovariation hH.isStronglyPredictable
    hK.isStronglyPredictable).stronglyAdapted
  refine h_pol.congr (fun t ↦ ((hIH t).mul (hIK t)).sub (hcov t)) fun t ↦ ?_
  filter_upwards [(hW.itoIntegral_add_indist hc hH hK).ae_eq_eval t,
    (hW.itoIntegral_sub_indist hc hH hK).ae_eq_eval t,
    (itoCovariation_eq_polarization_indist hH.locallyBrownianIntegrable
      hK.locallyBrownianIntegrable).ae_eq_eval t] with ω hadd hsub hpol
  dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hadd hsub hpol ⊢
  rw [hadd, hsub, hpol]; ring

end CompensatedMartingales

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
