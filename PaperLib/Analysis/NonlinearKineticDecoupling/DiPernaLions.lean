module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

import PaperLib.Analysis.NonlinearKineticDecoupling.TransportStability
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! # DiPerna–Lions Renormalized Transport Theory
Weak and renormalized Cauchy theory for linear transport equations
$\partial_t u + \langle b, \nabla_x u \rangle = 0$ on $(0, T) \times E$ over a finite-dimensional
real inner product space $E$ with additive Haar measure $\mu$ (DiPerna–Lions 1989): definitions,
(under standard Lean axioms) zero/constant-velocity base cases, the 1D Peano unbounded-divergence
sharpness counterexample, the canonical DiPerna–Lions stability theorem, and its corollaries.

## Main declarations
- `MeasureTheory.transportTestDomain`, `MeasureTheory.HasWeakDivergence`,
  `TauCeti.HasWeakFDerivOn.hasWeakDivergence`, `MeasureTheory.IsWeakTransportSolution`,
  `MeasureTheory.IsRenormalizedTransportSolution`, `MeasureTheory.IsDiPernaLionsField`.
- `MeasureTheory.isRenormalizedTransportSolution_zero_field`,
  `MeasureTheory.ae_eq_of_isWeakTransportSolution_zero_field`,
  `MeasureTheory.isRenormalizedTransportSolution_const_field`,
  `MeasureTheory.ae_eq_of_isWeakTransportSolution_const_field`,
  `MeasureTheory.isRenormalizedTransportSolution_of_isWeakTransportSolution_const_field`.
- `MeasureTheory.peanoDrift`, `MeasureTheory.peanoDriftDeriv`, `MeasureTheory.peanoNonuniqueSol`,
  `MeasureTheory.hasWeakFDerivOn_peanoDrift`, `MeasureTheory.norm_peanoDrift_le`,
  `MeasureTheory.not_bdd_peanoDriftDeriv`, `MeasureTheory.not_isDiPernaLionsField_peanoDrift`,
  `MeasureTheory.isWeakTransportSolution_peanoNonuniqueSol`,
  `MeasureTheory.isRenormalizedTransportSolution_peanoNonuniqueSol`,
  `MeasureTheory.not_ae_eq_zero_peanoNonuniqueSol`.
- `MeasureTheory.diPernaLions_renormalized_stability`.
- `MeasureTheory.diPernaLions_renormalized_of_weak`, `MeasureTheory.diPernaLions_lp_stability`,
  `MeasureTheory.diPernaLions_linfty_stability`, `MeasureTheory.diPernaLions_maximum_principle`,
  `MeasureTheory.diPernaLions_uniqueness`, `MeasureTheory.diPernaLions_uniqueness_zero_initial`,
  `MeasureTheory.diPernaLions_stability_div_free`, `MeasureTheory.diPernaLions_nonneg_preservation`,
  `MeasureTheory.diPernaLions_comparison_principle`. -/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Spacetime Test Domain, Weak Divergence, and Transport Solutions -/

section TestDomain

variable {E : Type*} [TopologicalSpace E]
/-- Open spacetime test-function domain $(-\infty, T) \times E$ for Cauchy transport problems. -/
def transportTestDomain (T : ℝ) : Opens (ℝ × E) :=
  ⟨Set.Iio T ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ⟩

/-- Definitional equality for `transportTestDomain`. -/
theorem transportTestDomain_def (T : ℝ) :
    transportTestDomain (E := E) T = ⟨Set.Iio T ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ⟩ := rfl

/-- Underlying carrier set of `transportTestDomain`. -/
@[simp, grind =]
theorem coe_transportTestDomain (T : ℝ) :
    (transportTestDomain (E := E) T : Set (ℝ × E)) = Set.Iio T ×ˢ Set.univ := rfl

/-- Membership characterization for `transportTestDomain`. -/
theorem mem_transportTestDomain_iff (T : ℝ) (p : ℝ × E) :
    p ∈ (transportTestDomain (E := E) T : Set (ℝ × E)) ↔ p.1 < T := by
  simp [transportTestDomain]

end TestDomain

section WeakDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- A vector field $b : E \to E$ has weak divergence $\mathrm{div}\, b$ relative to $\mu$ if both
$b$ and $\mathrm{div}\, b$ are locally integrable and
$\int_E \langle \nabla \varphi, b \rangle\, d\mu = -\int_E \varphi\, \mathrm{div}\, b\, d\mu$ for
every $\varphi \in \mathcal{D}(E)$. -/
def HasWeakDivergence (μ : Measure E) (b : E → E) (divb : E → ℝ) : Prop :=
  LocallyIntegrable b μ ∧ LocallyIntegrable divb μ ∧
    ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪∇ (φ : E → ℝ) x, b x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * divb x ∂μ

/-- Definitional equality for `HasWeakDivergence`. -/
theorem hasWeakDivergence_def (μ : Measure E) (b : E → E) (divb : E → ℝ) :
    HasWeakDivergence μ b divb = (LocallyIntegrable b μ ∧ LocallyIntegrable divb μ ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, ⟪∇ (φ : E → ℝ) x, b x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * divb x ∂μ) := rfl

/-- Characterization of `HasWeakDivergence`. -/
@[grind =]
theorem hasWeakDivergence_iff {μ : Measure E} {b : E → E} {divb : E → ℝ} :
    HasWeakDivergence μ b divb ↔ LocallyIntegrable b μ ∧ LocallyIntegrable divb μ ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, ⟪∇ (φ : E → ℝ) x, b x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * divb x ∂μ := Iff.rfl

/-- The zero vector field has weak divergence `0` relative to every measure $\mu$. -/
theorem hasWeakDivergence_zero (μ : Measure E) : HasWeakDivergence μ (0 : E → E) 0 :=
  ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun _ ↦ by simp⟩

/-- Weak divergence is homogeneous under real scalar multiplication. -/
theorem HasWeakDivergence.smul {μ : Measure E} {b : E → E} {divb : E → ℝ}
    (h : HasWeakDivergence μ b divb) (c : ℝ) : HasWeakDivergence μ (c • b) (c • divb) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ ?_⟩
  simp only [Pi.smul_apply, inner_smul_right, smul_eq_mul, mul_left_comm _ c, integral_const_mul,
    h.2.2 φ, mul_neg]

private lemma integrable_inner_gradient_of_locallyIntegrable [OpensMeasurableSpace E]
    [SecondCountableTopology E] {μ : Measure E} {b : E → E} (hb : LocallyIntegrable b μ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : Integrable (fun x ↦ ⟪∇ (φ : E → ℝ) x, b x⟫_ℝ) μ := by
  have hgrad : Continuous (∇ (φ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hgrad.continuousOn
  have hvan : ∀ x, x ∉ tsupport (φ : E → ℝ) → ∇ (φ : E → ℝ) x = 0 := fun x hx ↦ by
    simp [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ))
    fun x hx ↦ by by_contra h; exact hx (by simp [hvan x h])).mp ?_
  refine Integrable.mono' ((hb.integrableOn_isCompact φ.hasCompactSupport).norm.const_mul (max C 0))
    (continuous_inner.comp_aestronglyMeasurable
      (hgrad.aestronglyMeasurable.prodMk hb.aestronglyMeasurable.restrict))
    (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans ?_)
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [hvan x hx, norm_zero, zero_mul]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

/-- Weak divergence is additive on second-countable complete real inner product spaces. -/
theorem HasWeakDivergence.add [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    {b₁ b₂ : E → E} {divb₁ divb₂ : E → ℝ}
    (h₁ : HasWeakDivergence μ b₁ divb₁) (h₂ : HasWeakDivergence μ b₂ divb₂) :
    HasWeakDivergence μ (b₁ + b₂) (divb₁ + divb₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  have hL := integral_add (integrable_inner_gradient_of_locallyIntegrable h₁.1 φ)
    (integrable_inner_gradient_of_locallyIntegrable h₂.1 φ)
  have hR := integral_add
    (by simpa [smul_eq_mul] using φ.integrable_smul (h₁.2.1.locallyIntegrableOn _))
    (by simpa [smul_eq_mul] using φ.integrable_smul (h₂.2.1.locallyIntegrableOn _))
  simp only [Pi.add_apply, inner_add_right, mul_add]
  rw [hL, hR, h₁.2.2 φ, h₂.2.2 φ, neg_add]

end WeakDivergence

section WeakDivergenceFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Every globally weakly differentiable vector field $b$ on a finite-dimensional real inner
product space has weak divergence equal to $\mathrm{tr}(Db)$. -/
theorem _root_.TauCeti.HasWeakFDerivOn.hasWeakDivergence [OpensMeasurableSpace E] {μ : Measure E}
    {b : E → E} {Db : E → E →L[ℝ] E} (h : TauCeti.HasWeakFDerivOn μ ⊤ b Db) :
    HasWeakDivergence μ b (fun x ↦ LinearMap.trace ℝ E (Db x)) := by
  refine ⟨locallyIntegrableOn_univ.mp h.locallyIntegrableOn, locallyIntegrableOn_univ.mp ?_,
    fun φ ↦ by simpa [smul_eq_mul] using h.integral_inner_gradient_eq_neg_integral_smul_trace φ⟩
  simpa [Function.comp_def] using
    (TauCeti.traceCLM ℝ E).locallyIntegrableOn_comp h.locallyIntegrableOn_deriv

/-- Against an additive Haar measure, every constant vector field has weak divergence `0`. -/
theorem hasWeakDivergence_const [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (v : E) :
    HasWeakDivergence μ (fun _ ↦ v) 0 := by
  have hwf : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun _ ↦ v) 0 :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun w ↦ by
      simpa using TauCeti.hasWeakLineDerivOn_const (μ := μ) (Ω := (⊤ : Opens E)) (v := w) v
  convert hwf.hasWeakDivergence using 1; ext x; simp

end WeakDivergenceFiniteDim

section TransportSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {μ : Measure E} {T : ℝ} {b : ℝ × E → E} {divb : ℝ × E → ℝ}
  {u₀ v₀ u₀₁ u₀₂ : E → ℝ} {u v u₁ u₂ : ℝ × E → ℝ}

/-- A function $u \in L^\infty((0, T) \times E; \mathbb{R})$ is a weak transport solution with
drift $b$, divergence $\mathrm{div}\, b$, and initial datum $u_0 \in L^\infty(E; \mathbb{R})$ if
for every $\varphi \in \mathcal{D}((-\infty, T) \times E)$ the spacetime and initial-datum
integrands are integrable and
$\int_{(0, T) \times E} u (\partial_t \varphi + \langle b, \nabla_x \varphi \rangle +
(\mathrm{div}\, b)\varphi)\, d(\lambda \otimes \mu) + \int_E u_0(x)\varphi(0, x)\, d\mu(x) = 0$. -/
def IsWeakTransportSolution (μ : Measure E) (T : ℝ) (b : ℝ × E → E) (divb : ℝ × E → ℝ)
    (u₀ : E → ℝ) (u : ℝ × E → ℝ) : Prop :=
  MemLp u₀ ∞ μ ∧ MemLp u ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
    ∀ φ : 𝓓(transportTestDomain (E := E) T, ℝ),
      IntegrableOn (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p))
        (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) ∧
      Integrable (fun x : E ↦ u₀ x * (φ : ℝ × E → ℝ) (0, x)) μ ∧
      (∫ p in Set.Ioo 0 T ×ˢ Set.univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p)
        ∂(volume.prod μ)) + ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0

/-- Definitional equality for `IsWeakTransportSolution`. -/
theorem isWeakTransportSolution_def (μ : Measure E) (T : ℝ) (b : ℝ × E → E) (divb : ℝ × E → ℝ)
    (u₀ : E → ℝ) (u : ℝ × E → ℝ) :
    IsWeakTransportSolution μ T b divb u₀ u =
      (MemLp u₀ ∞ μ ∧ MemLp u ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
        ∀ φ : 𝓓(transportTestDomain (E := E) T, ℝ),
          IntegrableOn (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p))
            (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) ∧
          Integrable (fun x : E ↦ u₀ x * (φ : ℝ × E → ℝ) (0, x)) μ ∧
          (∫ p in Set.Ioo 0 T ×ˢ Set.univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p)
            ∂(volume.prod μ)) + ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0) := rfl

/-- Characterization of `IsWeakTransportSolution`. -/
@[grind =]
theorem isWeakTransportSolution_iff :
    IsWeakTransportSolution μ T b divb u₀ u ↔
      MemLp u₀ ∞ μ ∧ MemLp u ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
        ∀ φ : 𝓓(transportTestDomain (E := E) T, ℝ),
          IntegrableOn (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p))
            (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) ∧
          Integrable (fun x : E ↦ u₀ x * (φ : ℝ × E → ℝ) (0, x)) μ ∧
          (∫ p in Set.Ioo 0 T ×ˢ Set.univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p)
            ∂(volume.prod μ)) + ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0 := Iff.rfl

/-- The zero function is a weak transport solution with zero initial data. -/
theorem isWeakTransportSolution_zero (μ : Measure E) (T : ℝ) (b : ℝ × E → E) (divb : ℝ × E → ℝ) :
    IsWeakTransportSolution μ T b divb 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ ↦ ⟨by simp [IntegrableOn], by simp, by simp⟩⟩

/-- Weak transport solutions are closed under scalar multiplication. -/
theorem IsWeakTransportSolution.const_mul (h : IsWeakTransportSolution μ T b divb u₀ u) (c : ℝ) :
    IsWeakTransportSolution μ T b divb (fun x ↦ c * u₀ x) (fun p ↦ c * u p) := by
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun φ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 φ
  refine ⟨by simpa [IntegrableOn, mul_assoc] using h1.const_mul c,
    by simpa [mul_assoc] using h2.const_mul c, ?_⟩
  simp only [mul_assoc, integral_const_mul, ← mul_add, h3, mul_zero]

/-- Replacing $u_0$ and $u$ by almost-everywhere equal representatives preserves weak solutions. -/
theorem IsWeakTransportSolution.congr_ae [SFinite μ] (h : IsWeakTransportSolution μ T b divb u₀ u)
    (hu₀ : u₀ =ᵐ[μ] v₀) (hu : u =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] v) :
    IsWeakTransportSolution μ T b divb v₀ v := by
  refine ⟨h.1.ae_eq hu₀, h.2.1.ae_eq hu, fun φ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 φ
  have heq1 : (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
      ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p))
      =ᵐ[(volume.prod μ).restrict (Set.Ioo 0 T ×ˢ Set.univ)]
      fun p : ℝ × E ↦ v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ + divb p * (φ : ℝ × E → ℝ) p) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact hu.mono fun p hp ↦ by dsimp only; rw [hp]
  have heq2 : (fun x : E ↦ u₀ x * (φ : ℝ × E → ℝ) (0, x)) =ᵐ[μ]
      fun x : E ↦ v₀ x * (φ : ℝ × E → ℝ) (0, x) :=
    hu₀.mono fun x hx ↦ by dsimp only; rw [hx]
  refine ⟨h1.congr heq1, h2.congr heq2, ?_⟩
  rw [← integral_congr_ae heq1, ← integral_congr_ae heq2]; exact h3

/-- Weak transport solutions are closed under addition. -/
theorem IsWeakTransportSolution.add (h₁ : IsWeakTransportSolution μ T b divb u₀₁ u₁)
    (h₂ : IsWeakTransportSolution μ T b divb u₀₂ u₂) :
    IsWeakTransportSolution μ T b divb (u₀₁ + u₀₂) (u₁ + u₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  obtain ⟨h1a, h1b, h1c⟩ := h₁.2.2 φ
  obtain ⟨h2a, h2b, h2c⟩ := h₂.2.2 φ
  refine ⟨by simpa [Pi.add_def, add_mul] using h1a.add h2a,
    by simpa [Pi.add_def, add_mul] using h1b.add h2b, ?_⟩
  simp only [Pi.add_apply, add_mul]; rw [integral_add h1a h2a, integral_add h1b h2b]; linarith

/-- The difference of two weak transport solutions is a weak transport solution. -/
theorem IsWeakTransportSolution.sub (h₁ : IsWeakTransportSolution μ T b divb u₀₁ u₁)
    (h₂ : IsWeakTransportSolution μ T b divb u₀₂ u₂) :
    IsWeakTransportSolution μ T b divb (u₀₁ - u₀₂) (u₁ - u₂) := by
  have hneg : IsWeakTransportSolution μ T b divb (-u₀₂) (-u₂) := by
    convert h₂.const_mul (-1) using 1 <;> (ext x; simp)
  simpa [sub_eq_add_neg] using h₁.add hneg

/-- A weak transport solution $u$ is **renormalized** if $\beta \circ u$ is a weak transport
solution with initial datum $\beta \circ u_0$ for every $\beta \in C^1(\mathbb{R})$. -/
def IsRenormalizedTransportSolution (μ : Measure E) (T : ℝ) (b : ℝ × E → E) (divb : ℝ × E → ℝ)
    (u₀ : E → ℝ) (u : ℝ × E → ℝ) : Prop :=
  ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → IsWeakTransportSolution μ T b divb (β ∘ u₀) (β ∘ u)

/-- Definitional equality for `IsRenormalizedTransportSolution`. -/
theorem isRenormalizedTransportSolution_def (μ : Measure E) (T : ℝ) (b : ℝ × E → E)
    (divb : ℝ × E → ℝ) (u₀ : E → ℝ) (u : ℝ × E → ℝ) :
    IsRenormalizedTransportSolution μ T b divb u₀ u =
      (∀ β : ℝ → ℝ, ContDiff ℝ 1 β → IsWeakTransportSolution μ T b divb (β ∘ u₀) (β ∘ u)) := rfl

/-- Characterization of `IsRenormalizedTransportSolution`. -/
@[grind =]
theorem isRenormalizedTransportSolution_iff :
    IsRenormalizedTransportSolution μ T b divb u₀ u ↔
      ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → IsWeakTransportSolution μ T b divb (β ∘ u₀) (β ∘ u) := Iff.rfl

/-- Every renormalized transport solution is a weak transport solution. -/
theorem IsRenormalizedTransportSolution.isWeakTransportSolution
    (h : IsRenormalizedTransportSolution μ T b divb u₀ u) :
    IsWeakTransportSolution μ T b divb u₀ u := h id contDiff_id

/-- Post-composition by any $C^1$ function preserves renormalized transport solutions. -/
theorem IsRenormalizedTransportSolution.comp (h : IsRenormalizedTransportSolution μ T b divb u₀ u)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    IsRenormalizedTransportSolution μ T b divb (γ ∘ u₀) (γ ∘ u) := fun β hβ ↦
  h (β ∘ γ) (hβ.comp hγ)

/-- Renormalized transport solutions are invariant under almost-everywhere equality. -/
theorem IsRenormalizedTransportSolution.congr_ae [SFinite μ]
    (h : IsRenormalizedTransportSolution μ T b divb u₀ u) (hu₀ : u₀ =ᵐ[μ] v₀)
    (hu : u =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] v) :
    IsRenormalizedTransportSolution μ T b divb v₀ v := fun β hβ ↦
  (h β hβ).congr_ae (hu₀.fun_comp β) (hu.fun_comp β)

end TransportSolutions

section TransportHelpers

private lemma memLp_top_ae_norm_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f ∞ ν) : ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ∞ ν).toReal := by
  have hlt : eLpNormEssSup f ν ≠ ∞ := by
    simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hlt hx

private lemma integrable_init_testFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {T : ℝ}
    {u₀ : E → ℝ} (hu₀ : MemLp u₀ ∞ μ) (φ : 𝓓(transportTestDomain (E := E) T, ℝ)) :
    Integrable (fun x ↦ u₀ x * (φ : ℝ × E → ℝ) (0, x)) μ := by
  have hcont : Continuous (fun x : E ↦ (φ : ℝ × E → ℝ) (0, x)) :=
    φ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hφ0 := hcont.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_snd)
      fun x hx ↦ ⟨(0, x), subset_tsupport _ hx, rfl⟩)
  exact Integrable.mono' (hφ0.norm.const_mul (eLpNorm u₀ ∞ μ).toReal)
    (hu₀.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    ((memLp_top_ae_norm_le hu₀).mono fun x hx ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {T : ℝ} {b : ℝ × E → E} {divb : ℝ × E → ℝ}
  {u : ℝ × E → ℝ}

private lemma integrableOn_transport_term [BorelSpace E] [SFinite μ]
    {F : Type*} [NormedAddCommGroup F] {g h : ℝ × E → F} {bil : F → F → ℝ} {K : Set (ℝ × E)}
    (hK : IsCompact K) (hbil_cont : Continuous fun q : F × F ↦ bil q.1 q.2)
    (hbil_le : ∀ x y, ‖bil x y‖ ≤ ‖x‖ * ‖y‖)
    (hg : IntegrableOn g (Set.Ioo 0 T ×ˢ (Prod.snd '' K)) (volume.prod μ))
    (hh_cont : Continuous h) (hvan : ∀ p, p ∉ K → h p = 0) :
    IntegrableOn (fun p ↦ bil (g p) (h p)) (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh_cont.continuousOn
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ]
  rw [IntegrableOn, ← Measure.prod_restrict] at hg
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.univ ×ˢ (Prod.snd '' K))
    fun p hp ↦ ⟨trivial, by
      by_contra hnot
      have h0 := hvan p fun hmem ↦ hnot ⟨p, hmem, rfl⟩
      exact hp (norm_eq_zero.mp (le_antisymm ((hbil_le _ _).trans (by simp [h0]))
        (norm_nonneg _)))⟩).mp ?_
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  refine Integrable.mono' (hg.norm.const_mul (max C 0))
    (hbil_cont.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hh_cont.aestronglyMeasurable))
    (ae_of_all _ fun p ↦ (hbil_le _ _).trans ?_)
  by_cases hp : p ∈ K
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC p hp).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [hvan p hp, norm_zero, mul_zero]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

private lemma integrable_transport_integrand [BorelSpace E] [IsFiniteMeasureOnCompacts μ]
    [SFinite μ]
    (hb : ∀ K : Set E, IsCompact K → IntegrableOn b (Set.Ioo 0 T ×ˢ K) (volume.prod μ))
    (hdivb : ∀ K : Set E, IsCompact K → IntegrableOn divb (Set.Ioo 0 T ×ˢ K) (volume.prod μ))
    (hu : MemLp u ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ))
    (φ : 𝓓(transportTestDomain (E := E) T, ℝ)) :
    IntegrableOn
      (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        divb p * (φ : ℝ × E → ℝ) p))
      (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) := by
  have hK : IsCompact (Prod.snd '' tsupport (φ : ℝ × E → ℝ)) :=
    φ.hasCompactSupport.image continuous_snd
  have hfd : Continuous (fderiv ℝ (φ : ℝ × E → ℝ)) := φ.contDiff.continuous_fderiv (by simp)
  have hdt_cont : Continuous (fun p : ℝ × E ↦ deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × E ↦ deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1) =
        fun p ↦ fderiv ℝ (φ : ℝ × E → ℝ) p (1, 0) from funext fun ⟨t, x⟩ ↦
      ((φ.contDiff.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp hfd
  have hgrad_cont : Continuous (fun p : ℝ × E ↦ ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × E ↦ ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2) =
        fun p ↦ (InnerProductSpace.toDual ℝ E).symm
          ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E))
            (fderiv ℝ (φ : ℝ × E → ℝ) p)) from funext fun ⟨t, x⟩ ↦ by
      have hcomp : HasFDerivAt (fun y : E ↦ (φ : ℝ × E → ℝ) (t, y))
          ((fderiv ℝ (φ : ℝ × E → ℝ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        (φ.contDiff.differentiable (by simp) (t, x)).hasFDerivAt.comp x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ (φ : ℝ × E → ℝ) (t, y)) x) = _
      rw [hcomp.fderiv]; rfl]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp hfd)
  have hdt_int : IntegrableOn (fun p : ℝ × E ↦ deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1)
      (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) := by
    refine (hdt_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun p hp ↦ ?_))
      |>.integrableOn
    by_contra hnot
    have hev : (fun s : ℝ ↦ (φ : ℝ × E → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hnot)
    exact hp (by change deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 = 0; rw [hev.deriv_eq]; simp)
  have hgrad_int := integrableOn_transport_term (μ := μ) (T := T) (bil := fun x y : E ↦ ⟪x, y⟫_ℝ)
    φ.hasCompactSupport continuous_inner norm_inner_le_norm (hb _ hK) hgrad_cont fun p hp ↦ by
      have hev : (fun y : E ↦ (φ : ℝ × E → ℝ) (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [gradient, hev.fderiv_eq]
  have hdiv_int := integrableOn_transport_term (μ := μ) (T := T) (bil := fun x y : ℝ ↦ x * y)
    φ.hasCompactSupport continuous_mul (fun x y ↦ (norm_mul x y).le) (hdivb _ hK)
    φ.contDiff.continuous fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp
  have hLφ := (hdt_int.add hgrad_int).add hdiv_int
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hLφ ⊢
  exact Integrable.mono'
    (hLφ.norm.const_mul (eLpNorm u ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ)).toReal)
    (hu.aestronglyMeasurable.mul hLφ.aestronglyMeasurable)
    ((memLp_top_ae_norm_le hu).mono fun p hp ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end TransportHelpers

section DiPernaLionsFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
  {M D : ℝ → ℝ}

/-- A velocity field $b : \mathbb{R} \times E \to E$ on a finite-dimensional real inner product
space $E$ with spatial weak Fréchet derivative $Db$ is a **DiPerna–Lions field** on
$(0, T) \times E$ with growth profile $M \in L^1(0, T)$ and divergence bound $D \in L^1(0, T)$ if
$b, Db$ are jointly measurable, $Db(t, \cdot)$ is a weak derivative of $b(t, \cdot)$ for a.e.
$t \in (0, T)$, $Db \in L^1((0, T) \times K)$ for compact $K \subseteq E$,
$\|b(t, x)\| \le M(t)(1 + \|x\|)$ a.e., and $|\mathrm{tr}(Db(t, x))| \le D(t)$ a.e. -/
def IsDiPernaLionsField (μ : Measure E) (T : ℝ) (b : ℝ × E → E) (Db : ℝ × E → E →L[ℝ] E)
    (M D : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable b ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
  AEStronglyMeasurable Db ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
    TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ b (t, x)) (fun x ↦ Db (t, x))) ∧
  (∀ K : Set E, IsCompact K → IntegrableOn Db (Set.Ioo 0 T ×ˢ K) (volume.prod μ)) ∧
  IntegrableOn M (Set.Ioo 0 T) volume ∧
  (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖)) ∧
  IntegrableOn D (Set.Ioo 0 T) volume ∧
  (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1)

/-- Definitional equality for `IsDiPernaLionsField`. -/
theorem isDiPernaLionsField_def (μ : Measure E) (T : ℝ) (b : ℝ × E → E)
    (Db : ℝ × E → E →L[ℝ] E) (M D : ℝ → ℝ) :
    IsDiPernaLionsField μ T b Db M D =
      (AEStronglyMeasurable b ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
      AEStronglyMeasurable Db ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ b (t, x)) (fun x ↦ Db (t, x))) ∧
      (∀ K : Set E, IsCompact K → IntegrableOn Db (Set.Ioo 0 T ×ˢ K) (volume.prod μ)) ∧
      IntegrableOn M (Set.Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖)) ∧
      IntegrableOn D (Set.Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1)) := rfl

/-- Characterization of `IsDiPernaLionsField`. -/
@[grind =]
theorem isDiPernaLionsField_iff :
    IsDiPernaLionsField μ T b Db M D ↔
      AEStronglyMeasurable b ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
      AEStronglyMeasurable Db ((volume.restrict (Set.Ioo 0 T)).prod μ) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ b (t, x)) (fun x ↦ Db (t, x))) ∧
      (∀ K : Set E, IsCompact K → IntegrableOn Db (Set.Ioo 0 T ×ˢ K) (volume.prod μ)) ∧
      IntegrableOn M (Set.Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖)) ∧
      IntegrableOn D (Set.Ioo 0 T) volume ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1) :=
  Iff.rfl

/-- The identically zero velocity field is a DiPerna–Lions field. -/
theorem isDiPernaLionsField_zero (μ : Measure E) (T : ℝ) :
    IsDiPernaLionsField μ T 0 0 0 0 :=
  ⟨aestronglyMeasurable_zero, aestronglyMeasurable_zero,
    ae_of_all _ fun _ ↦ TauCeti.hasWeakFDerivOn_zero, fun _ _ ↦ integrableOn_zero,
    integrableOn_zero, ae_of_all _ fun _ ↦ by simp, integrableOn_zero, ae_of_all _ fun _ ↦ by simp⟩

/-- Against an additive Haar measure, every constant velocity field $v \in E$ is a DiPerna–Lions
field with zero derivative, growth profile $\|v\|$, and zero divergence bound. -/
theorem isDiPernaLionsField_const [BorelSpace E] [μ.IsAddHaarMeasure] (T : ℝ) (v : E) :
    IsDiPernaLionsField μ T (fun _ ↦ v) 0 (fun _ ↦ ‖v‖) 0 := by
  refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_zero,
    ae_of_all _ fun _ ↦ TauCeti.hasWeakFDerivOn_iff.mpr fun w ↦ by
      simpa using TauCeti.hasWeakLineDerivOn_const (μ := μ) (Ω := (⊤ : Opens E)) (v := w) v,
    fun _ _ ↦ integrableOn_zero, integrableOn_const (hs := measure_Ioo_lt_top.ne),
    ae_of_all _ fun p ↦ ?_, integrableOn_zero, ae_of_all _ fun _ ↦ by simp⟩
  simpa using mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p.2] : (1 : ℝ) ≤ 1 + ‖p.2‖)
    (norm_nonneg v)

/-- Non-vacuity witness for `IsDiPernaLionsField`. -/
theorem exists_isDiPernaLionsField (μ : Measure E) (T : ℝ) :
    ∃ b Db M D, IsDiPernaLionsField μ T b Db M D :=
  ⟨0, 0, 0, 0, isDiPernaLionsField_zero μ T⟩

/-- Non-tautology witness for `IsDiPernaLionsField` when $T > 0$ and $\mu$ is an additive Haar
measure. -/
theorem exists_not_isDiPernaLionsField (μ : Measure E) [μ.IsAddHaarMeasure] {T : ℝ} (hT : 0 < T) :
    ∃ b Db M D, ¬ IsDiPernaLionsField μ T b Db M D := by
  refine ⟨0, 0, 0, fun _ ↦ -1, fun h ↦ ?_⟩
  have hpos : 0 < ((volume.restrict (Set.Ioo 0 T)).prod μ) Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hT)).ne'
      (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
  have hne : ((volume.restrict (Set.Ioo 0 T)).prod μ)
      {p | ¬ (|TauCeti.traceCLM ℝ E ((0 : ℝ × E → E →L[ℝ] E) p)| ≤ (-1 : ℝ))} = 0 :=
    h.2.2.2.2.2.2.2
  rw [show {p : ℝ × E | ¬ (|TauCeti.traceCLM ℝ E ((0 : ℝ × E → E →L[ℝ] E) p)| ≤ (-1 : ℝ))} =
      Set.univ by ext p; simp] at hne
  exact hpos.ne' hne

end DiPernaLionsFields

/-! ### Section 2: Base Cases (under standard Lean axioms) (Zero Velocity and Constant Velocity) -/

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_top_comp_of_continuous {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ ν) {β : ℝ → ℝ} (hβ : Continuous β) : MemLp (β ∘ f) ∞ ν := by
  set C := (eLpNorm f ∞ ν).toReal
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hβ.continuousOn
  refine memLp_top_of_bound (hβ.comp_aestronglyMeasurable hf.aestronglyMeasurable) (max B 0) ?_
  filter_upwards [memLp_top_ae_norm_le hf] with x hx
  exact (hB (f x) (abs_le.mp (by simpa [Real.norm_eq_abs] using hx))).trans (le_max_left _ _)

private lemma isWeakTransportSolution_zero_field {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [SFinite μ] (T : ℝ) {u₀ : E → ℝ} (hu₀ : MemLp u₀ ∞ μ) :
    IsWeakTransportSolution μ T 0 0 u₀ (fun p ↦ u₀ p.2) := by
  have hu_mem : MemLp (fun p : ℝ × E ↦ u₀ p.2) ∞ ((volume.restrict (Set.Ioo 0 T)).prod μ) :=
    memLp_top_of_bound hu₀.aestronglyMeasurable.comp_snd (eLpNorm u₀ ∞ μ).toReal
      (Measure.quasiMeasurePreserving_snd.ae (memLp_top_ae_norm_le hu₀))
  refine ⟨hu₀, hu_mem, fun φ ↦ ?_⟩
  have hint_on : IntegrableOn
      (fun p : ℝ × E ↦ u₀ p.2 * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪(0 : ℝ × E → E) p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        (0 : ℝ × E → ℝ) p * (φ : ℝ × E → ℝ) p))
      (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) :=
    integrable_transport_integrand (fun _ _ ↦ integrableOn_zero) (fun _ _ ↦ integrableOn_zero)
      hu_mem φ
  refine ⟨hint_on, integrable_init_testFunction hu₀ φ, ?_⟩
  simp only [Pi.zero_apply, inner_zero_left, add_zero, zero_mul]
  rcases le_or_gt T 0 with hT | hT
  · have hφ0 : ∀ x : E, (φ : ℝ × E → ℝ) (0, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (f := (φ : ℝ × E → ℝ)) fun h ↦
        not_lt.mpr hT (φ.tsupport_subset h).1
    simp [Set.Ioo_eq_empty_of_le hT, hφ0]
  · have hint : Integrable (fun p : ℝ × E ↦ u₀ p.2 * deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1)
        ((volume.restrict (Set.Ioo 0 T)).prod μ) := by
      simpa [IntegrableOn, Measure.restrict_prod_eq_prod_univ] using hint_on
    rw [← Measure.restrict_prod_eq_prod_univ, integral_prod_symm _ hint]
    have hinner : ∀ x : E,
        ∫ t, u₀ x * deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, x)) t ∂volume.restrict (Set.Ioo 0 T) =
          -(u₀ x * (φ : ℝ × E → ℝ) (0, x)) := fun x ↦ by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le]
      have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ (φ : ℝ × E → ℝ) (s, x)) :=
        (φ.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
      have hφT : (φ : ℝ × E → ℝ) (T, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := (φ : ℝ × E → ℝ)) fun h ↦
          lt_irrefl T (φ.tsupport_subset h).1
      rw [intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hcd.differentiable one_ne_zero s)
        ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 T), hφT]
      ring
    simp_rw [hinner, integral_neg, neg_add_cancel]

/-- **Base case 1 (Zero velocity renormalization, under standard Lean axioms)**: for $b \equiv 0$
and $u_0 \in L^\infty(\mu)$, $(t, x) \mapsto u_0(x)$ is a renormalized transport solution. -/
theorem isRenormalizedTransportSolution_zero_field {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [SFinite μ] (T : ℝ) {u₀ : E → ℝ} (hu₀ : MemLp u₀ ∞ μ) :
    IsRenormalizedTransportSolution μ T 0 0 u₀ (fun p ↦ u₀ p.2) := fun _ hβ ↦
  isWeakTransportSolution_zero_field T (memLp_top_comp_of_continuous hu₀ hβ.continuous)

/-- **Base case 1 (Zero velocity uniqueness, under standard Lean axioms)**: every weak transport
solution $u$ on
$(0, T) \times E$ ($T > 0$) with $b \equiv 0$ agrees a.e. with $(t, x) \mapsto u_0(x)$. -/
theorem ae_eq_of_isWeakTransportSolution_zero_field {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [SFinite μ] {T : ℝ} (hT : 0 < T) {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsWeakTransportSolution μ T 0 0 u₀ u) :
    u =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] fun p ↦ u₀ p.2 := by
  set w : ℝ × E → ℝ := u - fun p ↦ u₀ p.2
  have hw : IsWeakTransportSolution μ T 0 0 0 w := by
    simpa [w] using hu.sub (isWeakTransportSolution_zero_field (μ := μ) T hu.1)
  have hprod : (volume.prod μ).restrict (Set.Ioo 0 T ×ˢ Set.univ) =
      (volume.restrict (Set.Ioo 0 T)).prod μ := (Measure.restrict_prod_eq_prod_univ _).symm
  have hw_loc : LocallyIntegrableOn w (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) := fun p _ ↦ by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p
    refine ⟨K ∩ (Set.Ioo 0 T ×ˢ Set.univ),
      inter_mem (nhdsWithin_le_nhds hK_nhds) self_mem_nhdsWithin, ?_⟩
    have : IsFiniteMeasure (((volume.restrict (Set.Ioo 0 T)).prod μ).restrict K) :=
      ⟨by simpa using ((hprod ▸ Measure.restrict_apply_le _ K).trans_lt hK_comp.measure_lt_top)⟩
    have hint := (hw.2.1.restrict K).integrable le_top
    rwa [← hprod, Measure.restrict_restrict hK_comp.measurableSet] at hint
  have horth : ∀ Φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Set.Ioo 0 T ×ˢ Set.univ → ∫ p, Φ p • w p ∂(volume.prod μ) = 0 := by
    intro Φ hΦ hΦc hΦs
    rcases (tsupport Φ).eq_empty_or_nonempty with hemp | hne
    · simp [show Φ = 0 from funext fun p ↦ by
        by_contra h; exact (hemp ▸ subset_tsupport Φ h : p ∈ (∅ : Set (ℝ × E)))]
    · obtain ⟨b, hb_mem, hb_max⟩ :=
        (hΦc.image continuous_fst).exists_isMaxOn (hne.image Prod.fst) continuousOn_id
      have hb_lt : b < T := by rcases hb_mem with ⟨p, hp, rfl⟩; exact (hΦs hp).1.2
      have hKx : IsCompact (Prod.snd '' tsupport Φ) := hΦc.image continuous_snd
      set Ψ : ℝ × E → ℝ :=
        fun p ↦ -∫ u in Set.Icc (0 : ℝ) 1, (T - p.1) * Φ (p.1 + u * (T - p.1), p.2)
      have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
        (ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
          ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).mul
            (hΦ.comp (((contDiff_fst.comp contDiff_fst).add
              (contDiff_snd.mul (contDiff_const.sub (contDiff_fst.comp contDiff_fst)))).prodMk
              (contDiff_snd.comp contDiff_fst))))).neg
      have hΨ_eq : ∀ (t : ℝ) (x : E), Ψ (t, x) = ∫ s in T..t, Φ (s, x) := fun t x ↦ by
        simp only [Ψ]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have h1 := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
          (f := fun u : ℝ ↦ t + u * (T - t)) (f' := fun _ ↦ T - t) (g := fun s : ℝ ↦ Φ (s, x))
          (fun u _ ↦ by simpa [one_mul] using ((hasDerivAt_id u).mul_const (T - t)).const_add t)
          continuousOn_const (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
        rw [show ∫ u in (0 : ℝ)..1, (T - t) * Φ (t + u * (T - t), x) = ∫ s in t..T, Φ (s, x) from
          by simpa [Function.comp_def, mul_comm] using h1, intervalIntegral.integral_symm, neg_neg]
      have hΨ_deriv : ∀ (t : ℝ) (x : E), HasDerivAt (fun s ↦ Ψ (s, x)) (Φ (t, x)) t := fun t x ↦ by
        simp_rw [hΨ_eq]
        have hcont : Continuous (fun s : ℝ ↦ Φ (s, x)) :=
          hΦ.continuous.comp (continuous_id.prodMk continuous_const)
        exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable T t)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      let χ : ContDiffBump (T / 2) := ⟨T, 2 * T, hT, by linarith⟩
      set φfun : ℝ × E → ℝ := fun p ↦ χ p.1 * Ψ p
      have hΨ0 : ∀ p : ℝ × E,
          (∀ u ∈ Set.Icc (0 : ℝ) 1, (p.1 + u * (T - p.1), p.2) ∉ tsupport Φ) → Ψ p = 0 :=
        fun p h ↦ by
          simp only [Ψ, neg_eq_zero]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            rw [image_eq_zero_of_notMem_tsupport (h u hu), mul_zero]
      have hφ_sub : tsupport φfun ⊆ (tsupport χ ∩ Set.Iic b) ×ˢ (Prod.snd '' tsupport Φ) := by
        refine closure_minimal (fun p hp ↦ ?_)
          (((isClosed_tsupport _).inter isClosed_Iic).prod hKx.isClosed)
        rw [Function.mem_support] at hp
        refine ⟨⟨subset_tsupport _ (left_ne_zero_of_mul hp), ?_⟩, ?_⟩
        · by_contra hgt; have hlt : b < p.1 := not_le.mp hgt
          refine right_ne_zero_of_mul hp (hΨ0 p fun u hu hmem ↦ ?_)
          have hle : p.1 + u * (T - p.1) ≤ b :=
            hb_max ⟨(p.1 + u * (T - p.1), p.2), hmem, rfl⟩
          have hlin : p.1 + u * (T - p.1) - b = (1 - u) * (p.1 - b) + u * (T - b) := by ring
          by_cases hu0 : u = 0
          · subst hu0; linarith
          · linarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr hlt).le,
              mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) (sub_pos.mpr hb_lt)]
        · by_contra hnotx
          exact right_ne_zero_of_mul hp (hΨ0 p fun u _ hmem ↦
            hnotx ⟨(p.1 + u * (T - p.1), p.2), hmem, rfl⟩)
      let φ : 𝓓(transportTestDomain (E := E) T, ℝ) :=
        ⟨φfun, (χ.contDiff.comp contDiff_fst).mul (by simpa using hΨ_smooth),
          HasCompactSupport.of_support_subset_isCompact
            ((χ.hasCompactSupport.inter_right isClosed_Iic).prod hKx)
            ((subset_tsupport _).trans hφ_sub),
          hφ_sub.trans fun p hp ↦ ⟨lt_of_le_of_lt hp.1.2 hb_lt, trivial⟩⟩
      have htest := (hw.2.2 φ).2.2
      simp only [Pi.zero_apply, inner_zero_left, add_zero, zero_mul, integral_zero] at htest
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T ×ˢ Set.univ)
          (fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp (hΦs h), zero_smul]),
        setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) (fun p hp ↦ ?_), htest]
      have hball : p.1 ∈ Metric.ball (T / 2) χ.rIn := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        change -T < p.1 - T / 2 ∧ p.1 - T / 2 < T; constructor <;> linarith [hp.1.1, hp.1.2]
      have hev : (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] fun s ↦ Ψ (s, p.2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with s hs
        simp [φ, φfun, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
      rw [hev.deriv_eq, (hΨ_deriv p.1 p.2).deriv, smul_eq_mul, mul_comm]
  have hae := (isOpen_Ioo.prod isOpen_univ).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hw_loc (fun Φ hΦ hΦc hΦs ↦ horth Φ (by simpa using hΦ) hΦc hΦs)
  rw [← ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ), hprod] at hae
  exact hae.mono fun _ hp ↦ sub_eq_zero.mp hp

private lemma measurePreserving_shear (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    (ν : Measure ℝ) [SFinite ν] (v₀ : E) :
    MeasurePreserving (fun p : ℝ × E ↦ (p.1, p.2 + p.1 • v₀)) (ν.prod μ) (ν.prod μ) :=
  MeasurePreserving.skew_product (MeasurePreserving.id ν)
    (measurable_snd.add (measurable_fst.smul_const v₀))
    (Eventually.of_forall fun t ↦ map_add_right_eq_self μ (t • v₀))

private def shearMeasurableEquiv (v₀ : E) : (ℝ × E) ≃ᵐ (ℝ × E) where
  toFun p := (p.1, p.2 + p.1 • v₀)
  invFun p := (p.1, p.2 - p.1 • v₀)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (measurable_fst.smul_const v₀))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (measurable_fst.smul_const v₀))

private def shearHomeomorph (v₀ : E) : (ℝ × E) ≃ₜ (ℝ × E) where
  toEquiv := (shearMeasurableEquiv v₀).toEquiv
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul continuous_const))

private noncomputable def shearTestFunction {T : ℝ} (v₀ : E)
    (φ : 𝓓(transportTestDomain (E := E) T, ℝ)) : 𝓓(transportTestDomain (E := E) T, ℝ) :=
  ⟨(φ : ℝ × E → ℝ) ∘ shearHomeomorph v₀,
    φ.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const))),
    φ.hasCompactSupport.comp_homeomorph (shearHomeomorph v₀), by
      rw [tsupport_comp_eq_preimage (φ : ℝ × E → ℝ) (shearHomeomorph v₀)]
      exact fun p hp ↦ ⟨(φ.tsupport_subset hp).1, trivial⟩⟩

private lemma isWeakTransportSolution_const_iff_zero {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (v₀ : E) (u₀ : E → ℝ) (u : ℝ × E → ℝ) :
    IsWeakTransportSolution μ T (fun _ ↦ v₀) 0 u₀ u ↔
      IsWeakTransportSolution μ T 0 0 u₀ (fun p ↦ u (p.1, p.2 + p.1 • v₀)) := by
  let S := shearMeasurableEquiv v₀
  have hmp : MeasurePreserving S ((volume.restrict (Set.Ioo 0 T)).prod μ)
      ((volume.restrict (Set.Ioo 0 T)).prod μ) :=
    measurePreserving_shear μ (volume.restrict (Set.Ioo 0 T)) v₀
  have hderiv_chain : ∀ (φ : 𝓓(transportTestDomain (E := E) T, ℝ)) (p : ℝ × E),
      deriv (fun s ↦ (φ : ℝ × E → ℝ) (S (s, p.2))) p.1 =
        deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, (S p).2)) (S p).1 +
          ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) ((S p).1, y)) (S p).2⟫_ℝ := fun φ ⟨t, x⟩ ↦ by
    have hdiff := (φ.contDiff.differentiable (by simp) (t, x + t • v₀)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s • v₀) v₀ t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v₀).const_add x
    have hL : deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, x + s • v₀)) t =
        fderiv ℝ (φ : ℝ × E → ℝ) (t, x + t • v₀) (1, v₀) := by
      simpa [Function.comp_def, hdiff.fderiv] using
        (hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk h2)).deriv
    have hdt : deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, x + t • v₀)) t =
        fderiv ℝ (φ : ℝ × E → ℝ) (t, x + t • v₀) (1, 0) := by
      simpa [Function.comp_def, hdiff.fderiv] using
        (hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x + t • v₀)))).deriv
    have hdx : ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (t, y)) (x + t • v₀)⟫_ℝ =
        fderiv ℝ (φ : ℝ × E → ℝ) (t, x + t • v₀) (0, v₀) := by
      have hcomp : HasFDerivAt (fun y : E ↦ (φ : ℝ × E → ℝ) (t, y))
          ((fderiv ℝ (φ : ℝ × E → ℝ) (t, x + t • v₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))
          (x + t • v₀) :=
        hdiff.comp (x + t • v₀) ((hasFDerivAt_const t (x + t • v₀)).prodMk (hasFDerivAt_id _))
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hcomp.fderiv]
      simp
    change deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, x + s • v₀)) t =
      deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, x + t • v₀)) t +
        ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (t, y)) (x + t • v₀)⟫_ℝ
    rw [hL, hdt, hdx, ← map_add]; congr 1; ext <;> simp
  have hint_iff : ∀ φ : 𝓓(transportTestDomain (E := E) T, ℝ),
      IntegrableOn (fun p : ℝ × E ↦ u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        (0 : ℝ × E → ℝ) p * (φ : ℝ × E → ℝ) p)) (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) ↔
      IntegrableOn (fun p : ℝ × E ↦ u (S p) * deriv (fun s ↦ (φ : ℝ × E → ℝ) (S (s, p.2))) p.1)
        (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod μ) := fun φ ↦ by
    simp only [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ, Pi.zero_apply, zero_mul,
      add_zero]
    rw [← hmp.integrable_comp_emb S.measurableEmbedding]
    exact integrable_congr (ae_of_all _ fun p ↦ by
      dsimp only [Function.comp_def]; rw [← hderiv_chain])
  have hint_eq : ∀ φ : 𝓓(transportTestDomain (E := E) T, ℝ),
      (∫ p in Set.Ioo 0 T ×ˢ Set.univ,
        u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          (0 : ℝ × E → ℝ) p * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
      ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ =
      (∫ p in Set.Ioo 0 T ×ˢ Set.univ,
        u (S p) * deriv (fun s ↦ (φ : ℝ × E → ℝ) (S (s, p.2))) p.1 ∂(volume.prod μ)) +
      ∫ x, u₀ x * (φ : ℝ × E → ℝ) (S (0, x)) ∂μ := fun φ ↦ by
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [← Measure.restrict_prod_eq_prod_univ,
      ← hmp.integral_comp S.measurableEmbedding
        (fun q : ℝ × E ↦ u q * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, q.2)) q.1 +
          ⟪v₀, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (q.1, y)) q.2⟫_ℝ))]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [← hderiv_chain φ p])
    · exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [S, shearMeasurableEquiv])
  constructor
  · intro h
    refine ⟨h.1, h.2.1.comp_measurePreserving hmp, fun ψ ↦ ?_⟩
    obtain ⟨h0a, h0b, h0c⟩ := h.2.2 (shearTestFunction (-v₀) ψ)
    rw [hint_iff] at h0a; rw [hint_eq] at h0c
    have hcomp : ∀ p, (shearTestFunction (-v₀) ψ : ℝ × E → ℝ) (S p) = (ψ : ℝ × E → ℝ) p :=
      fun p ↦ by simp [shearTestFunction, S, shearMeasurableEquiv, shearHomeomorph]
    have hcomp0 : ∀ x, (shearTestFunction (-v₀) ψ : ℝ × E → ℝ) (0, x) = (ψ : ℝ × E → ℝ) (0, x) :=
      fun x ↦ by simp [shearTestFunction, shearHomeomorph, shearMeasurableEquiv]
    simp only [hcomp] at h0a h0c; simp only [hcomp0] at h0b
    exact ⟨by simpa [Pi.zero_apply, S, shearMeasurableEquiv] using h0a, h0b,
      by simpa [Pi.zero_apply, S, shearMeasurableEquiv] using h0c⟩
  · intro h
    have hmp_inv : MeasurePreserving S.symm ((volume.restrict (Set.Ioo 0 T)).prod μ)
        ((volume.restrict (Set.Ioo 0 T)).prod μ) := by
      simpa [S, shearMeasurableEquiv, sub_eq_add_neg, smul_neg] using
        measurePreserving_shear μ (volume.restrict (Set.Ioo 0 T)) (-v₀)
    refine ⟨h.1, by simpa [Function.comp_def, S, shearMeasurableEquiv] using
        h.2.1.comp_measurePreserving hmp_inv, fun φ ↦ ?_⟩
    obtain ⟨h0a, h0b, h0c⟩ := h.2.2 (shearTestFunction v₀ φ)
    have hcomp : ∀ p, (φ : ℝ × E → ℝ) (S p) = (shearTestFunction v₀ φ : ℝ × E → ℝ) p :=
      fun _ ↦ rfl
    have hcomp0 : ∀ x, (shearTestFunction v₀ φ : ℝ × E → ℝ) (0, x) = (φ : ℝ × E → ℝ) (0, x) :=
      fun x ↦ by simp [shearTestFunction, shearHomeomorph, shearMeasurableEquiv]
    rw [hint_iff φ, hint_eq φ]; simp only [hcomp]; simp only [hcomp0] at h0b
    exact ⟨by simpa [Pi.zero_apply, S, shearMeasurableEquiv] using h0a, h0b,
      by simpa [Pi.zero_apply, S, shearMeasurableEquiv] using h0c⟩

/-- **Base case 2 (Constant velocity renormalization, under standard Lean axioms)**: for a
constant drift $v_0 \in E$
and $u_0 \in L^\infty(\mu)$, $(t, x) \mapsto u_0(x - t v_0)$ is a renormalized solution. -/
theorem isRenormalizedTransportSolution_const_field {μ : Measure E} [μ.IsAddHaarMeasure]
    (T : ℝ) (v₀ : E) {u₀ : E → ℝ} (hu₀ : MemLp u₀ ∞ μ) :
    IsRenormalizedTransportSolution μ T (fun _ ↦ v₀) 0 u₀ (fun p ↦ u₀ (p.2 - p.1 • v₀)) := by
  intro β hβ
  rw [isWeakTransportSolution_const_iff_zero]
  simpa [Function.comp_def] using isRenormalizedTransportSolution_zero_field (μ := μ) T hu₀ β hβ

/-- **Base case 2 (Constant velocity uniqueness, under standard Lean axioms)**: every weak
transport solution $u$ on
$(0, T) \times E$ ($T > 0$) with constant drift $v_0 \in E$ agrees almost everywhere with
$(t, x) \mapsto u_0(x - t v_0)$. -/
theorem ae_eq_of_isWeakTransportSolution_const_field {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) (v₀ : E) {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsWeakTransportSolution μ T (fun _ ↦ v₀) 0 u₀ u) :
    u =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] fun p ↦ u₀ (p.2 - p.1 • v₀) := by
  have hae := ae_eq_of_isWeakTransportSolution_zero_field hT
    ((isWeakTransportSolution_const_iff_zero v₀ u₀ u).mp hu)
  have hmp_inv : MeasurePreserving (fun p : ℝ × E ↦ (p.1, p.2 - p.1 • v₀))
      ((volume.restrict (Set.Ioo 0 T)).prod μ) ((volume.restrict (Set.Ioo 0 T)).prod μ) := by
    simpa [sub_eq_add_neg, smul_neg] using
      measurePreserving_shear μ (volume.restrict (Set.Ioo 0 T)) (-v₀)
  exact (hmp_inv.quasiMeasurePreserving.ae_eq_comp hae).mono fun _ hp ↦ by simpa using hp

/-- **Base case 2 (Constant velocity automatic renormalization, under standard Lean axioms)**:
every weak transport
solution on $(0, T) \times E$ ($T > 0$) with constant drift $v_0 \in E$ is renormalized. -/
theorem isRenormalizedTransportSolution_of_isWeakTransportSolution_const_field {μ : Measure E}
    [μ.IsAddHaarMeasure] {T : ℝ} (hT : 0 < T) (v₀ : E) {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsWeakTransportSolution μ T (fun _ ↦ v₀) 0 u₀ u) :
    IsRenormalizedTransportSolution μ T (fun _ ↦ v₀) 0 u₀ u :=
  (isRenormalizedTransportSolution_const_field T v₀ hu.1).congr_ae EventuallyEq.rfl
    (ae_eq_of_isWeakTransportSolution_const_field hT v₀ hu).symm

end BaseCases

/-! ### Section 3: Sharpness (under standard Lean axioms) Counterexample (1D Peano
Unbounded-Divergence Drift) -/

section PeanoSharpness

/-- One-dimensional Peano drift $b(x) = 2\,\mathrm{sgn}(x)\sqrt{|x|}$, belonging to
$W^{1, 1}_{\mathrm{loc}}(\mathbb{R})$ with linear growth $|b(x)| \le 2(1 + |x|)$ and unbounded
weak derivative $b'(x) = |x|^{-1/2}$. -/
noncomputable def peanoDrift (x : ℝ) : ℝ := if 0 ≤ x then 2 * Real.sqrt x else -2 * Real.sqrt (-x)

/-- Definitional equality for `peanoDrift`. -/
theorem peanoDrift_def (x : ℝ) :
    peanoDrift x = if 0 ≤ x then 2 * Real.sqrt x else -2 * Real.sqrt (-x) := rfl

/-- Weak derivative $b'(x) = |x|^{-1/2}$ ($x \neq 0$, $0$ at $x = 0$) of `peanoDrift`. -/
noncomputable def peanoDriftDeriv (x : ℝ) : ℝ := if x = 0 then 0 else |x| ^ (-(1 / 2 : ℝ))

/-- Definitional equality for `peanoDriftDeriv`. -/
theorem peanoDriftDeriv_def (x : ℝ) :
    peanoDriftDeriv x = if x = 0 then 0 else |x| ^ (-(1 / 2 : ℝ)) := rfl

/-- Characteristic-cone indicator $u(t, x) = \mathbf{1}_{|x| < t^2}$ providing a nonzero
renormalized transport solution with zero initial data for `peanoDrift`. -/
noncomputable def peanoNonuniqueSol (p : ℝ × ℝ) : ℝ := if |p.2| < p.1 ^ 2 then 1 else 0

/-- Definitional equality for `peanoNonuniqueSol`. -/
theorem peanoNonuniqueSol_def (p : ℝ × ℝ) :
    peanoNonuniqueSol p = if |p.2| < p.1 ^ 2 then 1 else 0 := rfl

private lemma continuous_peanoDrift : Continuous peanoDrift :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun _ hx ↦ by
    simp [← hx]

private lemma hasDerivAt_peanoDrift {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt peanoDrift (peanoDriftDeriv x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpx : 0 < -x := neg_pos.mpr hneg
    refine (((Real.hasDerivAt_sqrt (neg_ne_zero.mpr hx)).comp x (hasDerivAt_neg x)).const_mul
      (-2 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hneg) fun y hy ↦ by simp [peanoDrift, not_le.mpr hy])
    rw [peanoDriftDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hx, abs_of_neg hneg,
      Real.rpow_neg hpx.le, ← Real.sqrt_eq_rpow]
    have hsq := (Real.sqrt_pos.mpr hpx).ne'; field_simp [hsq]
  · refine ((Real.hasDerivAt_sqrt hx).const_mul (2 : ℝ)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hpos) fun y hy ↦ by simp [peanoDrift, hy.le])
    rw [peanoDriftDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hx, abs_of_pos hpos,
      Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    have hsq := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hsq]

private lemma intervalIntegrable_peanoDriftDeriv (a b : ℝ) :
    IntervalIntegrable peanoDriftDeriv volume a b := by
  have hpos : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → IntervalIntegrable peanoDriftDeriv volume c d :=
    fun c d hc hd ↦ by
      refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        (a := c) (b := d)).congr_ae ?_
      have hne0 : ∀ᵐ x ∂volume.restrict (Set.uIoc c d), x ≠ 0 :=
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hne0] with x hx hne
      have hx0 : 0 ≤ x := by
        rcases le_total c d with hcd | hdc <;> simp_all [Set.uIoc_of_le, Set.uIoc_of_ge] <;>
          linarith
      simp [peanoDriftDeriv, hne, abs_of_nonneg hx0]
  have hneg : ∀ c d : ℝ, c ≤ 0 → d ≤ 0 → IntervalIntegrable peanoDriftDeriv volume c d :=
    fun c d hc hd ↦ (IntervalIntegrable.iff_comp_neg (f := peanoDriftDeriv) (a := c) (b := d)).mpr
      (((hpos (-d) (-c) (neg_nonneg.mpr hd) (neg_nonneg.mpr hc)).symm).congr
        fun x _ ↦ by simp [peanoDriftDeriv])
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · exact hneg a b ha hb
  · exact (hneg a 0 ha le_rfl).trans (hpos 0 b le_rfl hb)
  · exact (hpos a 0 ha le_rfl).trans (hneg 0 b le_rfl hb)
  · exact hpos a b ha hb

private lemma locallyIntegrable_peanoDriftDeriv : LocallyIntegrable peanoDriftDeriv volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  exact ((intervalIntegrable_peanoDriftDeriv (-R) R).1.congr_set_ae Ioc_ae_eq_Icc.symm).mono_set
    (hR.trans (by simp [Real.closedBall_eq_Icc]))

private lemma integrableOn_snd_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (T : ℝ) (K : Set ℝ) (hK : IsCompact K) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.2) (Set.Ioo 0 T ×ˢ K) (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp⟩
  exact (hf.integrableOn_isCompact hK).comp_snd _

private lemma integral_peano_ibp_interval {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, (deriv g x * peanoDrift x + g x * peanoDriftDeriv x)) =
      g b * peanoDrift b - g a * peanoDrift a := by
  have hint_fn : ∀ c d : ℝ, IntervalIntegrable
      (fun x ↦ deriv g x * peanoDrift x + g x * peanoDriftDeriv x) volume c d := fun c d ↦
    ((Continuous.mul (hg.continuous_deriv le_rfl) continuous_peanoDrift).intervalIntegrable c d).add
      ((intervalIntegrable_peanoDriftDeriv c d).continuousOn_mul hg.continuous.continuousOn)
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y ↦ g y * peanoDrift y)
      (deriv g x * peanoDrift x + g x * peanoDriftDeriv x) x := fun x hx ↦
    ((hg.differentiable one_ne_zero x).hasDerivAt).mul (hasDerivAt_peanoDrift hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn a 0) (hint_fn 0 b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
      (hg.continuous.mul continuous_peanoDrift).continuousOn
      (fun x hx ↦ hderiv x hx.2.ne) (hint_fn a 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      (hg.continuous.mul continuous_peanoDrift).continuousOn
      (fun x hx ↦ hderiv x hx.1.ne') (hint_fn 0 b)]
  simp only [Pi.mul_apply]; ring

/-- The Peano drift $b(x) = 2\,\mathrm{sgn}(x)\sqrt{|x|}$ lies in
$W^{1, 1}_{\mathrm{loc}}(\mathbb{R})$ with weak Fréchet derivative
$Db(x) = |x|^{-1/2} \mathrm{id}_{\mathbb{R}}$. -/
theorem hasWeakFDerivOn_peanoDrift :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝ) peanoDrift
      (fun x ↦ peanoDriftDeriv x • ContinuousLinearMap.id ℝ ℝ) := by
  have hU : LocallyIntegrable (fun x ↦ peanoDriftDeriv x • ContinuousLinearMap.id ℝ ℝ) volume := by
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    exact locallyIntegrableOn_univ.mp <| by
      simpa [L, Function.comp_def] using
        L.locallyIntegrableOn_comp (locallyIntegrableOn_univ.mpr locallyIntegrable_peanoDriftDeriv)
  refine TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul
    continuous_peanoDrift.locallyIntegrable hU (fun g hg hgc v ↦ ?_) ⊤
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1; have hM : 0 < M := by positivity
  have hnot_ball : ∀ x, x ∉ Set.Ioc (-M) M → x ∉ tsupport g := fun x hx hmem ↦ by
    have hb := hR hmem; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
    exact hx ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  have h0 : (∫ x in (-M)..M, (deriv g x * peanoDrift x + g x * peanoDriftDeriv x)) = 0 := by
    rw [integral_peano_ibp_interval hg1 (by linarith) hM.le]
    have hgM : g M = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hb := hR hmem; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
      linarith [le_max_left R 0]
    simp [hgM, image_eq_zero_of_notMem_tsupport (hnot_ball (-M) (by simp))]
  rw [intervalIntegral.integral_add
      (f := fun x ↦ deriv g x * peanoDrift x) (g := fun x ↦ g x * peanoDriftDeriv x)
      ((Continuous.mul (hg1.continuous_deriv le_rfl) continuous_peanoDrift).intervalIntegrable
        (-M) M)
      ((intervalIntegrable_peanoDriftDeriv (-M) M).continuousOn_mul hg.continuous.continuousOn),
    intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(notMem_tsupport_iff_eventuallyEq.mp (hnot_ball x hx)).deriv_eq]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (hnot_ball x hx)]] at h0
  have hfd : ∀ x, fderiv ℝ g x v = v * deriv g x := fun x ↦ by
    simp [congrArg (· v) (hg1.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.fderiv]
  simp only [hfd, smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply, mul_assoc,
    show ∀ x, g x * (peanoDriftDeriv x * v) = v * (g x * peanoDriftDeriv x) from fun _ ↦ by ring,
    integral_const_mul]
  rw [eq_neg_iff_add_eq_zero, ← mul_add, h0, mul_zero]

/-- Linear-growth bound $|b(x)| \le 2(1 + |x|)$ for `peanoDrift`. -/
theorem norm_peanoDrift_le (x : ℝ) : ‖peanoDrift x‖ ≤ 2 * (1 + ‖x‖) := by
  have habs : |peanoDrift x| = 2 * Real.sqrt |x| := by
    rw [peanoDrift]; split_ifs with hx
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg hx]
    · push Not at hx
      rw [abs_of_nonpos (by nlinarith [Real.sqrt_nonneg (-x)]), neg_mul, neg_neg, abs_of_neg hx]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, habs]
  have hsq : Real.sqrt |x| ≤ 1 + |x| := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [abs_nonneg x]
  linarith

/-- The weak divergence $b'(x) = |x|^{-1/2}$ of `peanoDrift` is not essentially bounded. -/
theorem not_bdd_peanoDriftDeriv (C : ℝ) : ¬ (∀ᵐ x ∂volume, |peanoDriftDeriv x| ≤ C) := by
  intro hbd; set M := max C 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set δ := (2 * M)⁻¹ ^ 2; have hδ : 0 < δ := sq_pos_of_pos (inv_pos.mpr (by positivity))
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ {x | ¬ (|peanoDriftDeriv x| ≤ C)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, not_le]
    have hgt : 2 * M < peanoDriftDeriv x := by
      rw [peanoDriftDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.ne', abs_of_pos hx.1,
        Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
      exact (lt_inv_comm₀ (by positivity : 0 < 2 * M) (Real.sqrt_pos.mpr hx.1)).mpr
        ((Real.sqrt_lt' (inv_pos.mpr (by positivity))).mpr hx.2)
    rw [abs_of_nonneg (by linarith)]; linarith [le_max_left C 1]
  have hzero : volume (Set.Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub hbd
  rw [Real.volume_Ioo, sub_zero] at hzero; exact (ENNReal.ofReal_pos.mpr hδ).ne' hzero

/-- The Peano drift fails `IsDiPernaLionsField` on $(0, 1) \times \mathbb{R}$ for every $(M, D)$. -/
theorem not_isDiPernaLionsField_peanoDrift (M D : ℝ → ℝ) :
    ¬ IsDiPernaLionsField volume 1 (fun p : ℝ × ℝ ↦ peanoDrift p.2)
        (fun p : ℝ × ℝ ↦ peanoDriftDeriv p.2 • ContinuousLinearMap.id ℝ ℝ) M D := by
  intro h
  have hcur := Measure.ae_ae_of_ae_prod <| h.2.2.2.2.2.2.2.mono fun p hp ↦ by
    simpa [LinearMap.trace_id] using hp
  have : NeZero (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have := congrArg (· Set.univ) h0; simp [Real.volume_Ioo] at this⟩
  obtain ⟨t, ht⟩ := hcur.exists; exact not_bdd_peanoDriftDeriv (D t) ht

private lemma peano_transport_split {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : MemLp u ∞ ((volume.restrict (Set.Ioo 0 T)).prod volume))
    (φ : 𝓓(transportTestDomain (E := ℝ) T, ℝ)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ u p * (deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1 +
        ⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p))
      (Set.Ioo 0 T ×ˢ Set.univ) (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ ↦ u p * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) ∧
    Integrable (fun p : ℝ × ℝ ↦ u p *
      (⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) ∧
    (∫ p in Set.Ioo 0 T ×ˢ Set.univ,
      u p * (deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1 +
        ⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p) ∂(volume.prod volume)) =
      (∫ p, u p * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1
        ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) +
      ∫ p, u p * (⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p)
        ∂((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  have htot := integrable_transport_integrand
    (integrableOn_snd_of_locallyIntegrable continuous_peanoDrift.locallyIntegrable T)
    (integrableOn_snd_of_locallyIntegrable locallyIntegrable_peanoDriftDeriv T) hu φ
  have hIt : Integrable (fun p : ℝ × ℝ ↦ u p * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    simpa [IntegrableOn, Measure.restrict_prod_eq_prod_univ] using
      integrable_transport_integrand (b := (0 : ℝ × ℝ → ℝ)) (divb := 0)
        (fun _ _ ↦ integrableOn_zero) (fun _ _ ↦ integrableOn_zero) hu φ
  have hIx : Integrable (fun p : ℝ × ℝ ↦ u p *
      (⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have htot' := htot; rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at htot'
    exact (htot'.sub hIt).congr (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply]; ring)
  refine ⟨htot, hIt, hIx, ?_⟩
  rw [← Measure.restrict_prod_eq_prod_univ, ← integral_add hIt hIx]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)

/-- **Sharpness counterexample (weak solution, under standard Lean axioms)**: the cone indicator
$u(t, x) = \mathbf{1}_{|x| < t^2}$ is a weak transport solution on $(0, T) \times \mathbb{R}$
($T > 0$) with Peano drift `peanoDrift`, divergence `peanoDriftDeriv`, and initial datum `0`. -/
theorem isWeakTransportSolution_peanoNonuniqueSol {T : ℝ} (hT : 0 < T) :
    IsWeakTransportSolution volume T (fun p : ℝ × ℝ ↦ peanoDrift p.2)
      (fun p : ℝ × ℝ ↦ peanoDriftDeriv p.2) 0 peanoNonuniqueSol := by
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | |p.2| < p.1 ^ 2} :=
    measurableSet_lt (continuous_abs.comp continuous_snd).measurable
      ((continuous_pow 2).comp continuous_fst).measurable
  have hu_mem : MemLp peanoNonuniqueSol ∞ ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
    memLp_top_of_bound
      ((aestronglyMeasurable_const (b := (1 : ℝ)).indicator hmeas_set).congr
        (ae_of_all _ fun p ↦ by simp [peanoNonuniqueSol, Set.indicator]))
      1 (ae_of_all _ fun p ↦ by rw [peanoNonuniqueSol]; split_ifs <;> simp)
  refine ⟨MemLp.zero, hu_mem, fun φ ↦ ?_⟩
  obtain ⟨htot_int, hIt_int, hIx_int, hsplit⟩ := peano_transport_split hu_mem φ
  refine ⟨htot_int, by simp, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]; rw [hsplit]
  have hgrad1 : ∀ p : ℝ × ℝ,
      ⟪peanoDrift p.2, ∇ (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ =
        deriv (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2 * peanoDrift p.2 := fun p ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (p.1, y))
        (deriv (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2) p.2 :=
      ((φ.contDiff.differentiable (by simp) p).comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).differentiableAt).hasDerivAt
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      hd.hasFDerivAt.fderiv]; simp [mul_comm]
  have hIx_val : ∫ p, peanoNonuniqueSol p *
      (⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p)
      ∂((volume.restrict (Set.Ioo 0 T)).prod volume) =
      ∫ t in (0 : ℝ)..T,
        (2 * t * (φ : ℝ × ℝ → ℝ) (t, t ^ 2) + 2 * t * (φ : ℝ × ℝ → ℝ) (t, -(t ^ 2))) := by
    rw [integral_prod _ hIx_int, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hind : (fun x : ℝ ↦ peanoNonuniqueSol (t, x) *
        (⟪peanoDrift x, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x⟫_ℝ +
          peanoDriftDeriv x * (φ : ℝ × ℝ → ℝ) (t, x))) =
        (Set.Ioo (-(t ^ 2)) (t ^ 2)).indicator fun x ↦
          deriv (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x * peanoDrift x +
            (φ : ℝ × ℝ → ℝ) (t, x) * peanoDriftDeriv x := by
      ext x; simp only [peanoNonuniqueSol, Set.indicator, Set.mem_Ioo, abs_lt]
      split_ifs with h
      · rw [one_mul, hgrad1 (t, x), mul_comm (peanoDriftDeriv x)]
      · simp
    have hφt : ContDiff ℝ 1 (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (t, y)) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by nlinarith : -(t ^ 2) ≤ t ^ 2),
      integral_peano_ibp_interval hφt (by nlinarith) (sq_nonneg t)]
    have hpos : peanoDrift (t ^ 2) = 2 * t := by simp [peanoDrift, sq_nonneg t, Real.sqrt_sq ht.1]
    have hneg : peanoDrift (-(t ^ 2)) = -(2 * t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · simp [peanoDrift]
      · simp [peanoDrift, show ¬ (0 : ℝ) ≤ -(t ^ 2) by nlinarith, Real.sqrt_sq ht.1]
    rw [hpos, hneg]; ring
  have hIt_val : ∫ p, peanoNonuniqueSol p * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, p.2)) p.1
      ∂((volume.restrict (Set.Ioo 0 T)).prod volume) =
      -(∫ t in (0 : ℝ)..T,
        (2 * t * (φ : ℝ × ℝ → ℝ) (t, t ^ 2) + 2 * t * (φ : ℝ × ℝ → ℝ) (t, -(t ^ 2)))) := by
    rw [integral_prod_symm _ hIt_int]
    have hslice : ∀ x : ℝ,
        ∫ t, peanoNonuniqueSol (t, x) * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t
          ∂volume.restrict (Set.Ioo 0 T) =
          (Set.Ioo (-(T ^ 2)) (T ^ 2)).indicator
            (fun y ↦ -((φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y))) x := fun x ↦ by
      by_cases hx : |x| < T ^ 2
      · rw [Set.indicator_of_mem (abs_lt.mp hx)]
        have hsq_lt : Real.sqrt |x| < T := (Real.sqrt_lt' hT).mpr hx
        rw [setIntegral_congr_fun measurableSet_Ioo (g := (Set.Ioo (Real.sqrt |x|) T).indicator
              fun t ↦ deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t) fun t ht ↦ by
            simp [peanoNonuniqueSol, Set.indicator, Real.sqrt_lt' ht.1, ht.2],
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (Real.sqrt_nonneg _) le_rfl),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsq_lt.le]
        have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ (φ : ℝ × ℝ → ℝ) (s, x)) :=
          (φ.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
        have hφT : (φ : ℝ × ℝ → ℝ) (T, x) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := (φ : ℝ × ℝ → ℝ)) fun h ↦
            lt_irrefl T (φ.tsupport_subset h).1
        rw [intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hcd.differentiable one_ne_zero s)
          ((hcd.continuous_deriv le_rfl).intervalIntegrable _ _), hφT, zero_sub]
      · rw [Set.indicator_of_notMem (fun h ↦ hx (abs_lt.mpr h))]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hnot : ¬ |x| < t ^ 2 := by
          push Not at hx ⊢; linarith [sq_lt_sq' (by linarith [ht.1, ht.2]) ht.2]
        simp [peanoNonuniqueSol, hnot]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by nlinarith : -(T ^ 2) ≤ T ^ 2),
      intervalIntegral.integral_neg]; congr 1
    have hcont_g : Continuous (fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y)) :=
      φ.contDiff.continuous.comp ((Real.continuous_sqrt.comp continuous_abs).prodMk continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (-(T ^ 2)) 0) (hcont_g.intervalIntegrable 0 (T ^ 2))]
    have hsub_pos : ∫ y in (0 : ℝ)..(T ^ 2), (φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y) =
        ∫ t in (0 : ℝ)..T, 2 * t * (φ : ℝ × ℝ → ℝ) (t, t ^ 2) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := T)
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t ↦ 2 * t)
        (g := fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y))
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t) (by fun_prop) hcont_g
      rw [zero_pow two_ne_zero] at h1; rw [← h1]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      simp [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1, mul_comm]
    have hsub_neg : ∫ y in (-(T ^ 2))..(0 : ℝ), (φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y) =
        ∫ t in (0 : ℝ)..T, 2 * t * (φ : ℝ × ℝ → ℝ) (t, -(t ^ 2)) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := T)
        (f := fun t : ℝ ↦ -(t ^ 2)) (f' := fun t ↦ -(2 * t))
        (g := fun y : ℝ ↦ (φ : ℝ × ℝ → ℝ) (Real.sqrt |y|, y))
        (fun t _ ↦ by simpa [Pi.neg_def] using (hasDerivAt_pow 2 t).neg) (by fun_prop) hcont_g
      rw [zero_pow two_ne_zero, neg_zero] at h1
      rw [intervalIntegral.integral_symm 0 (-(T ^ 2)), ← h1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      simp [abs_neg, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1, mul_comm]
    rw [hsub_pos, hsub_neg, ← intervalIntegral.integral_add
      (f := fun t : ℝ ↦ 2 * t * (φ : ℝ × ℝ → ℝ) (t, -(t ^ 2)))
      (g := fun t : ℝ ↦ 2 * t * (φ : ℝ × ℝ → ℝ) (t, t ^ 2))
      (((continuous_const.mul continuous_id).mul (φ.contDiff.continuous.comp
        (continuous_id.prodMk (continuous_pow 2).neg))).intervalIntegrable 0 T)
      (((continuous_const.mul continuous_id).mul (φ.contDiff.continuous.comp
        (continuous_id.prodMk (continuous_pow 2)))).intervalIntegrable 0 T)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hIx_val, hIt_val, neg_add_cancel]

/-- **Sharpness counterexample (renormalized solution, under standard Lean axioms)**:
`peanoNonuniqueSol` is a
renormalized transport solution on $(0, T) \times \mathbb{R}$ ($T > 0$) with Peano drift
`peanoDrift`, divergence `peanoDriftDeriv`, and zero initial datum. -/
theorem isRenormalizedTransportSolution_peanoNonuniqueSol {T : ℝ} (hT : 0 < T) :
    IsRenormalizedTransportSolution volume T (fun p : ℝ × ℝ ↦ peanoDrift p.2)
      (fun p : ℝ × ℝ ↦ peanoDriftDeriv p.2) 0 peanoNonuniqueSol := by
  intro β _
  have hconst : IsWeakTransportSolution volume T (fun p : ℝ × ℝ ↦ peanoDrift p.2)
      (fun p : ℝ × ℝ ↦ peanoDriftDeriv p.2) (fun _ ↦ β 0) (fun _ ↦ β 0) := by
    refine ⟨memLp_top_const (β 0), memLp_top_const (β 0), fun φ ↦ ?_⟩
    obtain ⟨_, hinit_int, hzero_sol⟩ :=
      (isWeakTransportSolution_zero_field (μ := volume) T (memLp_top_const (β 0))).2.2 φ
    simp only [Pi.zero_apply, inner_zero_left, add_zero, zero_mul] at hzero_sol
    obtain ⟨htot_int, _, hIx, hsplit⟩ := peano_transport_split (memLp_top_const (β 0)) φ
    refine ⟨htot_int, hinit_int, ?_⟩
    have hdiv0 : ∫ p, β 0 * (⟪peanoDrift p.2, ∇ (fun y ↦ (φ : ℝ × ℝ → ℝ) (p.1, y)) p.2⟫_ℝ +
        peanoDriftDeriv p.2 * (φ : ℝ × ℝ → ℝ) p)
        ∂((volume.restrict (Set.Ioo 0 T)).prod volume) = 0 := by
      rw [integral_prod _ hIx]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      rw [integral_const_mul]
      let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y), φ.contDiff.comp (contDiff_const.prodMk contDiff_id),
          HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_snd)
            fun y hy ↦ ⟨(t, y), subset_tsupport _ hy, rfl⟩, fun _ _ ↦ trivial⟩
      have hdiv : ∫ y, ⟪∇ (ψ : ℝ → ℝ) y, peanoDrift y⟫_ℝ =
          -∫ y, (ψ : ℝ → ℝ) y * peanoDriftDeriv y := by
        simpa [LinearMap.trace_id] using hasWeakFDerivOn_peanoDrift.hasWeakDivergence.2.2 ψ
      have hint1 := integrable_inner_gradient_of_locallyIntegrable (μ := volume)
        continuous_peanoDrift.locallyIntegrable ψ
      have hint2 : Integrable (fun y : ℝ ↦ (ψ : ℝ → ℝ) y * peanoDriftDeriv y) volume := by
        simpa [smul_eq_mul] using
          ψ.integrable_smul (locallyIntegrable_peanoDriftDeriv.locallyIntegrableOn _)
      have hsum : ∫ y, (⟪peanoDrift y, ∇ (fun z ↦ (φ : ℝ × ℝ → ℝ) (t, z)) y⟫_ℝ +
          peanoDriftDeriv y * (φ : ℝ × ℝ → ℝ) (t, y)) = 0 := by
        rw [show (fun y ↦ ⟪peanoDrift y, ∇ (fun z ↦ (φ : ℝ × ℝ → ℝ) (t, z)) y⟫_ℝ +
              peanoDriftDeriv y * (φ : ℝ × ℝ → ℝ) (t, y)) =
            fun y ↦ ⟪∇ (ψ : ℝ → ℝ) y, peanoDrift y⟫_ℝ + (ψ : ℝ → ℝ) y * peanoDriftDeriv y from
              funext fun _ ↦ by rw [real_inner_comm, mul_comm]; rfl,
          integral_add hint1 hint2, hdiv, neg_add_cancel]
      rw [hsum, mul_zero]
    rw [hsplit, hdiv0, add_zero, Measure.restrict_prod_eq_prod_univ, hzero_sol]
  have hadd := hconst.add ((isWeakTransportSolution_peanoNonuniqueSol hT).const_mul (β 1 - β 0))
  convert hadd using 1
  · ext x; simp
  · ext p; simp only [Pi.add_apply, Function.comp_apply, peanoNonuniqueSol]; split_ifs <;> ring

/-- **Sharpness counterexample (nontriviality, under standard Lean axioms)**: `peanoNonuniqueSol`
does not vanish
almost everywhere on $(0, 1) \times \mathbb{R}$, showing uniqueness fails even among renormalized
solutions when $\mathrm{div}\, b \notin L^1_t L^\infty_x$. -/
theorem not_ae_eq_zero_peanoNonuniqueSol :
    ¬ (peanoNonuniqueSol =ᵐ[(volume.restrict (Set.Ioo 0 1)).prod volume] 0) := by
  intro hae
  set S : Set (ℝ × ℝ) := Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
  have hsub : S ⊆ {p : ℝ × ℝ | peanoNonuniqueSol p ≠ (0 : ℝ × ℝ → ℝ) p} := fun p hp ↦ by
    have hlt : |p.2| < p.1 ^ 2 := by have := abs_lt.mpr hp.2; nlinarith [hp.1.1]
    simp [peanoNonuniqueSol, hlt]
  have hzero : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) S = 0 :=
    measure_mono_null hsub hae
  have hpos : 0 < ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) S := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact hpos.ne' hzero

end PeanoSharpness

/-! ### Section 4: DiPerna–Lions Renormalization, Stability, and Corollaries -/

section DiPernaLionsMegatheorem

/-- **DiPerna–Lions renormalization and $L^p / L^\infty$ stability theorem** (DiPerna–Lions 1989,
*Invent. Math.* 98, 511–547): on a finite-dimensional real inner product space $E$ with additive
Haar measure $\mu$ and time horizon $T > 0$, for every DiPerna–Lions velocity field $b$ with weak
derivative $Db$, growth profile $M \in L^1(0, T)$, and divergence bound $D \in L^1(0, T)$, and any
weak $L^\infty$ transport solutions $u_1, u_2$ with initial data $u_{01}, u_{02}$:
1. $u_1$ is a renormalized transport solution;
2. for every $1 \le p < \infty$ and a.e. $t \in (0, T)$,
   $\|u_1(t, \cdot) - u_2(t, \cdot)\|_{L^p(\mu)} \le
   \exp\bigl(\frac{1}{p} \int_0^t D(s)\, ds\bigr) \|u_{01} - u_{02}\|_{L^p(\mu)}$;
3. for a.e. $t \in (0, T)$,
   $\|u_1(t, \cdot) - u_2(t, \cdot)\|_{L^\infty(\mu)} \le \|u_{01} - u_{02}\|_{L^\infty(\mu)}$. -/
theorem diPernaLions_renormalized_stability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {T : ℝ} (hT : 0 < T)
    {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {M D : ℝ → ℝ}
    (hb : IsDiPernaLionsField μ T b Db M D)
    {u₀₁ u₀₂ : E → ℝ} {u₁ u₂ : ℝ × E → ℝ}
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂) :
    IsRenormalizedTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁ ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) p μ ≤
            ENNReal.ofReal (Real.exp ((∫ s in Set.Ioo 0 t, D s) / p.toReal)) *
              eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) p μ) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) ∞ μ ≤
          eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) ∞ μ) :=
  diPernaLions_renormalized_stability_proof hT hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2
    hu₁.1 hu₁.2.1 (fun φ ↦ (hu₁.2.2 φ).2.2) hu₂.1 hu₂.2.1 (fun φ ↦ (hu₂.2.2 φ).2.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {M D : ℝ → ℝ}
  {u₀ u₀₁ u₀₂ : E → ℝ} {u u₁ u₂ : ℝ × E → ℝ}

/-- Every weak $L^\infty$ transport solution of a DiPerna–Lions velocity field is renormalized. -/
theorem diPernaLions_renormalized_of_weak (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀ u) :
    IsRenormalizedTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀ u :=
  (diPernaLions_renormalized_stability hT hb hu hu).1

/-- $L^p$ Grönwall stability ($1 \le p < \infty$) for weak transport solutions of a DiPerna–Lions
velocity field. -/
theorem diPernaLions_lp_stability (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) p μ ≤
        ENNReal.ofReal (Real.exp ((∫ s in Set.Ioo 0 t, D s) / p.toReal)) *
          eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) p μ :=
  (diPernaLions_renormalized_stability hT hb hu₁ hu₂).2.1 p hp1 hp_top

/-- $L^\infty$ contraction stability for weak transport solutions of a DiPerna–Lions field. -/
theorem diPernaLions_linfty_stability (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) ∞ μ ≤
        eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) ∞ μ :=
  (diPernaLions_renormalized_stability hT hb hu₁ hu₂).2.2

/-- $L^\infty$ maximum principle for weak transport solutions of a DiPerna–Lions velocity field. -/
theorem diPernaLions_maximum_principle (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀ u) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun x ↦ u (t, x)) ∞ μ ≤ eLpNorm u₀ ∞ μ := by
  simpa using diPernaLions_linfty_stability hT hb hu (isWeakTransportSolution_zero μ T b _)

private lemma ae_eq_prod_of_ae_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} [SFinite ν₂]
    {f g : α × β → ℝ} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hg : AEStronglyMeasurable g (ν₁.prod ν₂))
    (h : ∀ᵐ a ∂ν₁, ∀ᵐ b ∂ν₂, f (a, b) = g (a, b)) : f =ᵐ[ν₁.prod ν₂] g := by
  set f' := hf.mk f; set g' := hg.mk g
  have hmeas : MeasurableSet {p : α × β | f' p ≠ g' p} :=
    (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable).compl
  have hzero : (ν₁.prod ν₂) {p : α × β | f' p ≠ g' p} = 0 := by
    rw [Measure.prod_apply hmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)]
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk.symm,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk.symm] with a ha ha1 ha2
    exact (ha.and (ha1.and ha2)).mono fun b ⟨hb, hb1, hb2⟩ ↦
      (show f' (a, b) = f (a, b) from hb1).trans
        (hb.trans (show g (a, b) = g' (a, b) from hb2.symm))
  exact hf.ae_eq_mk.trans (EventuallyEq.trans hzero hg.ae_eq_mk.symm)

/-- Uniqueness of weak $L^\infty$ transport solutions for DiPerna–Lions velocity fields. -/
theorem diPernaLions_uniqueness (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂)
    (hinit : u₀₁ =ᵐ[μ] u₀₂) :
    u₁ =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] u₂ := by
  have h0 : eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) ∞ μ = 0 := by
    rw [eLpNorm_congr_ae (hinit.mono fun x hx ↦ by simp [hx] : (fun x ↦ u₀₁ x - u₀₂ x) =ᵐ[μ] 0),
      eLpNorm_zero]
  have hdm := hu₁.2.1.aestronglyMeasurable.sub hu₂.2.1.aestronglyMeasurable
  have hsm : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ u₁ (t, x) - u₂ (t, x)) μ :=
    (Measure.ae_ae_of_ae_prod hdm.ae_eq_mk).mono fun t ht ↦
      ⟨fun x ↦ hdm.mk _ (t, x),
        hdm.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht⟩
  refine ae_eq_prod_of_ae_ae hu₁.2.1.aestronglyMeasurable hu₂.2.1.aestronglyMeasurable ?_
  filter_upwards [diPernaLions_linfty_stability hT hb hu₁ hu₂, hsm] with t ht htm
  rw [h0, nonpos_iff_eq_zero, eLpNorm_exponent_top htm] at ht
  filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ u₁ (t, x) - u₂ (t, x)) (μ := μ)] with x hx
  rw [ht, nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at hx; exact hx

/-- Zero-initial-data uniqueness for weak transport solutions of a DiPerna–Lions velocity field. -/
theorem diPernaLions_uniqueness_zero_initial (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) 0 u) :
    u =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod μ] 0 :=
  diPernaLions_uniqueness hT hb hu (isWeakTransportSolution_zero μ T b _) EventuallyEq.rfl

/-- Non-expansive $L^p$ stability ($1 \le p \le \infty$) for divergence-free DiPerna–Lions fields.
-/
theorem diPernaLions_stability_div_free (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hdiv : ∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, LinearMap.trace ℝ E (Db p) = 0)
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) p μ ≤
        eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) p μ := by
  by_cases hp_top : p = ∞
  · subst hp_top; exact diPernaLions_linfty_stability hT hb hu₁ hu₂
  · have hb0 : IsDiPernaLionsField μ T b Db M 0 :=
      ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, integrableOn_zero,
        hdiv.mono fun _ h ↦ by simp [h]⟩
    simpa using diPernaLions_lp_stability hT hb0 hu₁ hu₂ hp1 hp_top

private noncomputable def negSqRenorm (r : ℝ) : ℝ := if r ≤ 0 then r ^ 2 else 0

private lemma contDiff_one_negSqRenorm : ContDiff ℝ 1 negSqRenorm := by
  have hderiv : ∀ r : ℝ, HasDerivAt negSqRenorm (if r ≤ 0 then 2 * r else 0) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simpa [hr.le] using (hasDerivAt_pow 2 r).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hr) fun s hs ↦ by simp [negSqRenorm, hs.le])
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [negSqRenorm, le_refl, ↓reduceIte, zero_pow two_ne_zero, zero_add, sub_zero,
        mul_zero, smul_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
        Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hc) fun h hh ↦ ?_
      rw [Real.dist_eq, sub_zero] at hh; split_ifs
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
      · rw [norm_zero, Real.norm_eq_abs]; exact mul_nonneg hc.le (abs_nonneg h)
    · simpa [not_le.mpr hr] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ by simp [negSqRenorm, not_le.mpr hs])
  refine contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hderiv r).differentiableAt, ?_⟩
  rw [show deriv negSqRenorm = fun r ↦ if r ≤ 0 then 2 * r else 0 from
    funext fun r ↦ (hderiv r).deriv]
  exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    fun _ hr ↦ by simp [hr]

/-- Nonnegativity preservation for weak transport solutions of a DiPerna–Lions velocity field. -/
theorem diPernaLions_nonneg_preservation (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀ u)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ u₀ x) :
    ∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, 0 ≤ u p := by
  have hren := diPernaLions_renormalized_of_weak hT hb hu negSqRenorm contDiff_one_negSqRenorm
  have hinit0 : (negSqRenorm ∘ u₀) =ᵐ[μ] 0 := h0.mono fun x hx ↦ by
    simp only [Function.comp_apply, Pi.zero_apply, negSqRenorm]
    split_ifs with hle <;> [simp [le_antisymm hle hx]; rfl]
  filter_upwards [diPernaLions_uniqueness hT hb hren (isWeakTransportSolution_zero μ T b _) hinit0]
    with p hp
  simp only [Function.comp_apply, Pi.zero_apply, negSqRenorm] at hp
  by_contra hneg; push Not at hneg
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg.le h] at hp; exact (sq_pos_of_neg hneg).ne' hp

/-- Comparison principle for weak transport solutions of a DiPerna–Lions velocity field. -/
theorem diPernaLions_comparison_principle (hT : 0 < T) (hb : IsDiPernaLionsField μ T b Db M D)
    (hu₁ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₁ u₁)
    (hu₂ : IsWeakTransportSolution μ T b (fun p ↦ LinearMap.trace ℝ E (Db p)) u₀₂ u₂)
    (hle : ∀ᵐ x ∂μ, u₀₁ x ≤ u₀₂ x) :
    ∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T)).prod μ, u₁ p ≤ u₂ p :=
  (diPernaLions_nonneg_preservation hT hb (hu₂.sub hu₁)
    (hle.mono fun _ hx ↦ sub_nonneg.mpr hx)).mono fun _ hp ↦ sub_nonneg.mp hp

end DiPernaLionsMegatheorem
end MeasureTheory
