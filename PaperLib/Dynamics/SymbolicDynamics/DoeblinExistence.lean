module

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import PaperLib.Probability.MarkovChain.KernelConvergence

import PaperLib.Probability.MarkovChain.KrylovBogolyubov
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Existence of Doeblin Measures and Ergodic Doeblin Measures

General existence theory for Doeblin measures (`g`-measures) and ergodic Doeblin measures
associated with any continuous Doeblin function `g : (ℕ → A) → ℝ` on a finite-alphabet one-sided
full shift `ℕ → A`:

* Feller continuity of the one-step Markov transition kernel `transferKernel g hg`
  (`isFellerKernel_transferKernel`).
* Existence of a Doeblin measure via the discrete-time Krylov–Bogolyubov theorem on the compact
  metrizable shift space `ℕ → A` (`exists_isDoeblinMeasure`).
* Stability of Doeblin measures under conditioning on positive-measure shift-invariant measurable
  sets (`isDoeblinMeasure_cond_of_preimage_eq`).
* Existence of an ergodic Doeblin measure via Banach–Alaoglu compactness, the Krein–Milman theorem
  for the weak-star compact convex set of `transferOp`-invariant states on `C(ℕ → A, ℝ)`, and
  Riesz–Markov–Kakutani representation (`exists_ergodic_isDoeblinMeasure`).

All results are proved under standard Lean axioms.

## Main declarations

* `SymbolicDynamics.FullShift.isFellerKernel_transferKernel`: `transferKernel g hg` is a Feller
  Markov kernel on `ℕ → A`.
* `SymbolicDynamics.FullShift.exists_isDoeblinMeasure`: every continuous Doeblin function on a
  nonempty finite-alphabet full shift admits at least one Doeblin measure.
* `SymbolicDynamics.FullShift.isDoeblinMeasure_cond_of_preimage_eq`: conditioning a Doeblin
  measure on a shift-invariant measurable set of positive measure yields a Doeblin measure.
* `SymbolicDynamics.FullShift.exists_ergodic_isDoeblinMeasure`: every continuous Doeblin function
  on a nonempty finite-alphabet full shift admits an ergodic Doeblin measure.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace SymbolicDynamics.FullShift

/-! ### Feller Continuity and Existence of Doeblin Measures -/

/-- The one-step transfer kernel `transferKernel g hg` of a continuous Doeblin function `g` is a
Feller Markov kernel on the one-sided full shift `ℕ → A`. -/
theorem isFellerKernel_transferKernel {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    ProbabilityTheory.IsFellerKernel (transferKernel g hg) := by
  refine ⟨fun f ↦ ?_⟩
  have hEq : (fun x ↦ ∫ y, f y ∂transferKernel g hg x) = transferOp g f := by
    ext x
    have hbind : dualTransferOp g hg (Measure.dirac x) = transferKernel g hg x := by
      rw [dualTransferOp_def, Measure.dirac_bind (transferKernel g hg).measurable]
    rw [← hbind, integral_dualTransferOp g hg (Measure.dirac x) f.continuous, integral_dirac]
  rw [hEq]
  exact continuous_transferOp hg.continuous f.continuous

/-- Every continuous Doeblin function on a nonempty finite-alphabet one-sided full shift admits
at least one Doeblin measure (`g`-measure). -/
theorem exists_isDoeblinMeasure {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    ∃ μ : Measure (ℕ → A), IsDoeblinMeasure g hg μ := by
  have : ProbabilityTheory.IsFellerKernel (transferKernel g hg) :=
    isFellerKernel_transferKernel g hg
  obtain ⟨μ, hprob, hinv⟩ :=
    ProbabilityTheory.exists_invariant_isProbabilityMeasure (transferKernel g hg)
  exact ⟨μ, hprob, hinv⟩

/-! ### Conditioning on Shift-Invariant Sets -/

/-- Conditioning a Doeblin measure on a shift-invariant measurable set of positive measure yields
a Doeblin measure. -/
theorem isDoeblinMeasure_cond_of_preimage_eq {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ) {S : Set (ℕ → A)}
    (hS : MeasurableSet S) (hpre : TauCeti.Probability.shift A ⁻¹' S = S)
    (hpos : μ S ≠ 0) :
    IsDoeblinMeasure g hg (μ[|S]) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hprob : IsProbabilityMeasure (μ[|S]) := cond_isProbabilityMeasure (μ := μ) hpos
  refine ⟨hprob, ?_⟩
  rw [ProbabilityTheory.cond, dualTransferOp_smul,
    dualTransferOp_restrict_of_preimage_eq hg μ hS hpre, hμ.2]

/-! ### Weak-Star Krein–Milman Existence of Ergodic Doeblin Measures -/

section ErgodicExistence

private def transferOpContinuousMap {A : Type*} [Fintype A] [TopologicalSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (f : C(ℕ → A, ℝ)) : C(ℕ → A, ℝ) :=
  ⟨transferOp g f, continuous_transferOp hg.continuous f.continuous⟩

private lemma integrable_continuousMap_shift {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure (ℕ → A)} [IsFiniteMeasure μ] (f : C(ℕ → A, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

private noncomputable def integralWeakDual {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] : WeakDual ℝ C(ℕ → A, ℝ) :=
  let L : C(ℕ → A, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f₁ f₂ ↦
        integral_add (integrable_continuousMap_shift f₁) (integrable_continuousMap_shift f₂)
      map_smul' := fun c f ↦ integral_smul c f
      monotone' := fun _ _ hle ↦
        integral_mono (integrable_continuousMap_shift _) (integrable_continuousMap_shift _) hle }
  StrongDual.toWeakDual (L.toLinearMap.mkContinuous ‖L 1‖ fun f ↦ by
    have hdom : ∀ h : C(ℕ → A, ℝ), h ≤ ‖h‖ • (1 : C(ℕ → A, ℝ)) := fun h x ↦ by
      simpa using h.apply_le_norm x
    have habs := PositiveLinearMap.abs_apply_le_mul_norm L L.monotone hdom f
    simpa [Real.norm_eq_abs] using habs.trans
      (mul_le_mul_of_nonneg_right (le_abs_self (L 1)) (norm_nonneg f)))

private lemma integralWeakDual_apply {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] (f : C(ℕ → A, ℝ)) :
    integralWeakDual μ f = ∫ x, f x ∂μ := rfl

private noncomputable def weakDualToPositiveLinearMap {A : Type*} [TopologicalSpace A]
    (ψ : WeakDual ℝ C(ℕ → A, ℝ)) (hpos : ∀ f : C(ℕ → A, ℝ), 0 ≤ f → 0 ≤ ψ f) :
    C(ℕ → A, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (WeakDual.toStrongDual ψ).toLinearMap hpos

@[simp]
private lemma weakDualToPositiveLinearMap_apply {A : Type*} [TopologicalSpace A]
    (ψ : WeakDual ℝ C(ℕ → A, ℝ)) (hpos : ∀ f : C(ℕ → A, ℝ), 0 ≤ f → 0 ≤ ψ f)
    (f : C(ℕ → A, ℝ)) :
    weakDualToPositiveLinearMap ψ hpos f = ψ f := rfl

private def weakDualDoeblinStateSet {A : Type*} [Fintype A] [TopologicalSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) : Set (WeakDual ℝ C(ℕ → A, ℝ)) :=
  {ψ : WeakDual ℝ C(ℕ → A, ℝ) |
    ψ 1 = 1 ∧ (∀ f : C(ℕ → A, ℝ), 0 ≤ f → 0 ≤ ψ f) ∧
      ∀ f : C(ℕ → A, ℝ), ψ (transferOpContinuousMap g hg f) = ψ f}

private lemma isCompact_weakDualDoeblinStateSet {A : Type*} [Fintype A] [TopologicalSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    IsCompact (weakDualDoeblinStateSet g hg) := by
  have hsub : weakDualDoeblinStateSet g hg ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(ℕ → A, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos, -⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ψ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    let L : C(ℕ → A, ℝ) →ₚ[ℝ] ℝ := weakDualToPositiveLinearMap ψ hψpos
    have hdom : ∀ h : C(ℕ → A, ℝ), h ≤ ‖h‖ • (1 : C(ℕ → A, ℝ)) := fun h x ↦ by
      simpa using h.apply_le_norm x
    have habs := PositiveLinearMap.abs_apply_le_mul_norm L L.monotone hdom f
    simpa [L, Real.norm_eq_abs, hψ1] using habs
  have hclosed : IsClosed (weakDualDoeblinStateSet g hg) := by
    have hc1 : IsClosed {ψ : WeakDual ℝ C(ℕ → A, ℝ) | ψ 1 = 1} :=
      isClosed_eq (WeakDual.continuous_eval continuous_id 1) continuous_const
    have hc2 : IsClosed {ψ : WeakDual ℝ C(ℕ → A, ℝ) | ∀ f : C(ℕ → A, ℝ), 0 ≤ f → 0 ≤ ψ f} := by
      have h2 : {ψ : WeakDual ℝ C(ℕ → A, ℝ) | ∀ f : C(ℕ → A, ℝ), 0 ≤ f → 0 ≤ ψ f} =
          ⋂ f : C(ℕ → A, ℝ), ⋂ (_ : 0 ≤ f), {ψ : WeakDual ℝ C(ℕ → A, ℝ) | 0 ≤ ψ f} := by
        ext ψ; simp
      rw [h2]
      exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id f)
    have hc3 : IsClosed {ψ : WeakDual ℝ C(ℕ → A, ℝ) |
        ∀ f : C(ℕ → A, ℝ), ψ (transferOpContinuousMap g hg f) = ψ f} := by
      have h3 : {ψ : WeakDual ℝ C(ℕ → A, ℝ) |
            ∀ f : C(ℕ → A, ℝ), ψ (transferOpContinuousMap g hg f) = ψ f} =
          ⋂ f : C(ℕ → A, ℝ),
            {ψ : WeakDual ℝ C(ℕ → A, ℝ) | ψ (transferOpContinuousMap g hg f) = ψ f} := by
        ext ψ; simp
      rw [h3]
      exact isClosed_iInter fun f ↦
        isClosed_eq (WeakDual.continuous_eval continuous_id (transferOpContinuousMap g hg f))
          (WeakDual.continuous_eval continuous_id f)
    exact hc1.inter (hc2.inter hc3)
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(ℕ → A, ℝ)) 1).of_isClosed_subset
    hclosed hsub

private lemma mem_weakDualDoeblinStateSet_of_isDoeblinMeasure {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ) :
    have : IsProbabilityMeasure μ := hμ.1
    integralWeakDual μ ∈ weakDualDoeblinStateSet g hg := by
  have : IsProbabilityMeasure μ := hμ.1
  refine ⟨?_, ?_, ?_⟩
  · rw [integralWeakDual_apply]; simp
  · intro f hf
    rw [integralWeakDual_apply]
    exact integral_nonneg hf
  · intro f
    rw [integralWeakDual_apply, integralWeakDual_apply]
    change ∫ x, transferOp g f x ∂μ = ∫ x, f x ∂μ
    rw [← integral_dualTransferOp g hg μ f.continuous, hμ.2]

private lemma eq_of_forall_integral_continuousMap_eq {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ ν : Measure (ℕ → A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C(ℕ → A, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  by_contra hne
  obtain ⟨n, p, hnp⟩ := exists_prefixProj_ne (μ₁ := μ) (μ₂ := ν) (by simp) hne
  classical
  let s : Set (ℕ → A) := {x | TauCeti.Probability.prefixProj A n x = p}
  let f : C(ℕ → A, ℝ) :=
    ⟨fun x ↦ if TauCeti.Probability.prefixProj A n x = p then (1 : ℝ) else 0,
      Continuous.comp (g := fun q : Fin n → A ↦ if q = p then (1 : ℝ) else 0)
        continuous_of_discreteTopology (continuous_prefixProj n)⟩
  have hs : MeasurableSet s :=
    (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton p)
  have hf_eq : (f : (ℕ → A) → ℝ) = s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : TauCeti.Probability.prefixProj A n x = p <;> simp [f, s, hx]
  have hint_μ : ∫ x, f x ∂μ = (μ s).toReal := by
    rw [hf_eq, integral_indicator_const _ hs, smul_eq_mul, mul_one, Measure.real]
  have hint_ν : ∫ x, f x ∂ν = (ν s).toReal := by
    rw [hf_eq, integral_indicator_const _ hs, smul_eq_mul, mul_one, Measure.real]
  have hreal : (μ s).toReal = (ν s).toReal := by
    rw [← hint_μ, ← hint_ν, h f]
  exact hnp ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp hreal)

/-- Every continuous Doeblin function on a nonempty finite-alphabet one-sided full shift admits an
ergodic Doeblin measure. -/
theorem exists_ergodic_isDoeblinMeasure {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    ∃ μ : Measure (ℕ → A), IsDoeblinMeasure g hg μ ∧ Ergodic (TauCeti.Probability.shift A) μ := by
  obtain ⟨μ₀, hμ₀⟩ := exists_isDoeblinMeasure g hg
  have : IsProbabilityMeasure μ₀ := hμ₀.1
  have hne : (weakDualDoeblinStateSet g hg).Nonempty :=
    ⟨integralWeakDual μ₀, mem_weakDualDoeblinStateSet_of_isDoeblinMeasure hg hμ₀⟩
  obtain ⟨ψ_star, hψ_ext⟩ := (isCompact_weakDualDoeblinStateSet g hg).extremePoints_nonempty hne
  rcases hψ_ext.1 with ⟨hψ1, hψpos, hψinv⟩
  have hψ1_pos : (0 : ℝ) < (WeakDual.toStrongDual ψ_star).toLinearMap 1 := by
    change 0 < ψ_star 1; linarith
  obtain ⟨μ_star, hμ_prob, -, hμ_int'⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (WeakDual.toStrongDual ψ_star).toLinearMap hψ1_pos hψpos
  have hμ_int : ∀ f : C(ℕ → A, ℝ), ∫ x, f x ∂μ_star = ψ_star f := fun f ↦ by
    simpa [hψ1] using hμ_int' f
  have hμ_doeb : IsDoeblinMeasure g hg μ_star := by
    refine ⟨hμ_prob, ?_⟩
    refine eq_of_forall_integral_continuousMap_eq fun f ↦ ?_
    rw [integral_dualTransferOp g hg μ_star f.continuous]
    exact (hμ_int (transferOpContinuousMap g hg f)).trans ((hψinv f).trans (hμ_int f).symm)
  refine ⟨μ_star, hμ_doeb,
    Ergodic.of_preimage_eq hμ_doeb.measurePreserving_shift fun s hs hpre ↦ ?_⟩
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hpos₁ : μ_star s = 0
  · exact Or.inr (ae_iff.mpr (by simpa using hpos₁))
  by_cases hpos₂ : μ_star sᶜ = 0
  · exact Or.inl (ae_iff.mpr hpos₂)
  exfalso
  have hpre_compl : TauCeti.Probability.shift A ⁻¹' sᶜ = sᶜ := by
    rw [Set.preimage_compl, hpre]
  let μ₁ : Measure (ℕ → A) := μ_star[|s]
  let μ₂ : Measure (ℕ → A) := μ_star[|sᶜ]
  have hμ₁ : IsDoeblinMeasure g hg μ₁ :=
    isDoeblinMeasure_cond_of_preimage_eq hg hμ_doeb hs hpre hpos₁
  have hμ₂ : IsDoeblinMeasure g hg μ₂ :=
    isDoeblinMeasure_cond_of_preimage_eq hg hμ_doeb hs.compl hpre_compl hpos₂
  have : IsProbabilityMeasure μ₁ := hμ₁.1
  have : IsProbabilityMeasure μ₂ := hμ₂.1
  have hcomb : (μ_star s) • μ₁ + (μ_star sᶜ) • μ₂ = μ_star := by
    have h1 : (μ_star s) • μ₁ = μ_star.restrict s := by
      simp only [μ₁, ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hpos₁ (measure_ne_top μ_star s), one_smul]
    have h2 : (μ_star sᶜ) • μ₂ = μ_star.restrict sᶜ := by
      simp only [μ₂, ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hpos₂ (measure_ne_top μ_star sᶜ), one_smul]
    rw [h1, h2, Measure.restrict_add_restrict_compl hs]
  let ψ₁ : WeakDual ℝ C(ℕ → A, ℝ) := integralWeakDual μ₁
  let ψ₂ : WeakDual ℝ C(ℕ → A, ℝ) := integralWeakDual μ₂
  have hψ₁_mem : ψ₁ ∈ weakDualDoeblinStateSet g hg :=
    mem_weakDualDoeblinStateSet_of_isDoeblinMeasure hg hμ₁
  have hψ₂_mem : ψ₂ ∈ weakDualDoeblinStateSet g hg :=
    mem_weakDualDoeblinStateSet_of_isDoeblinMeasure hg hμ₂
  have hψ_seg : ψ_star ∈ openSegment ℝ ψ₁ ψ₂ := by
    refine ⟨(μ_star s).toReal, (μ_star sᶜ).toReal,
      ENNReal.toReal_pos hpos₁ (measure_ne_top μ_star s),
      ENNReal.toReal_pos hpos₂ (measure_ne_top μ_star sᶜ), ?_, ?_⟩
    · rw [← ENNReal.toReal_add (measure_ne_top μ_star s) (measure_ne_top μ_star sᶜ),
        measure_add_measure_compl hs, measure_univ, ENNReal.toReal_one]
    · refine DFunLike.ext _ _ fun f ↦ ?_
      change (μ_star s).toReal * (∫ x, f x ∂μ₁) + (μ_star sᶜ).toReal * (∫ x, f x ∂μ₂) = ψ_star f
      have hfin₁ : IsFiniteMeasure ((μ_star s) • μ₁) := ⟨by simp [measure_lt_top μ_star s]⟩
      have hfin₂ : IsFiniteMeasure ((μ_star sᶜ) • μ₂) := ⟨by simp [measure_lt_top μ_star sᶜ]⟩
      calc
        (μ_star s).toReal * (∫ x, f x ∂μ₁) + (μ_star sᶜ).toReal * (∫ x, f x ∂μ₂)
            = (∫ x, f x ∂((μ_star s) • μ₁)) + (∫ x, f x ∂((μ_star sᶜ) • μ₂)) := by
              simp [integral_smul_measure]
        _ = ∫ x, f x ∂((μ_star s) • μ₁ + (μ_star sᶜ) • μ₂) :=
              (integral_add_measure (integrable_continuousMap_shift f)
                (integrable_continuousMap_shift f)).symm
        _ = ∫ x, f x ∂μ_star := by rw [hcomb]
        _ = ψ_star f := hμ_int f
  have hψ₁_eq : ψ₁ = ψ_star :=
    (mem_extremePoints_iff_left.mp hψ_ext).2 ψ₁ hψ₁_mem ψ₂ hψ₂_mem hψ_seg
  have hμ₁_eq : μ₁ = μ_star := eq_of_forall_integral_continuousMap_eq fun f ↦
    (DFunLike.congr_fun hψ₁_eq f).trans (hμ_int f).symm
  have hμ₁_s : μ₁ s = 1 := by
    rw [ProbabilityTheory.cond_apply hs, Set.inter_self,
      ENNReal.inv_mul_cancel hpos₁ (measure_ne_top μ_star s)]
  have hμ_s : μ_star s = 1 := by rw [← hμ₁_eq, hμ₁_s]
  have hsum : μ_star s + μ_star sᶜ = 1 := by
    rw [measure_add_measure_compl hs, measure_univ]
  rw [hμ_s] at hsum
  exact hpos₂ ((ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsum))

end ErgodicExistence

end SymbolicDynamics.FullShift
