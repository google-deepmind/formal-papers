/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import PaperLib.Analysis.Complex.HardySpace.Sarason
import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Singular Circle Measures and General Singular Inner Multipliers on $H^2(\mathbb{T})$

Develops the measure-theoretic decomposition of finite Borel measures on `Circle` with respect to
normalized Haar probability measure and the Herglotz–Riesz–Fatou parametrization, uniqueness,
discrete–continuous factorization, and atomic series representation of general singular inner
multipliers on `TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`),

## Main declarations

- `TauCeti.HardySpace.circleHaarMeasure`, `TauCeti.HardySpace.IsSingularCircleMeasure`,
  `TauCeti.HardySpace.IsDiscreteCircleMeasure`,
    `TauCeti.HardySpace.IsContinuousCircleMeasure`: normalized Haar
  probability measure on `Circle` and singular, discrete, and continuous Borel measure predicates,
  with `ae_circleHaarMeasure_iff`, `isContinuousCircleMeasure_iff_atomicPart_eq_zero`,
  `isContinuousCircleMeasure_iff_eq_diffusePart`, `isDiscreteCircleMeasure_iff_eq_atomicPart`,
  `isSingularCircleMeasure_of_isDiscreteCircleMeasure`, `IsSingularCircleMeasure.atomicPart`,
  `IsSingularCircleMeasure.diffusePart`, and `eq_atomicPart_and_eq_diffusePart` (uniqueness of the
  discrete–continuous splitting).
- `TauCeti.HardySpace.singularInnerDiskFn`,
  `TauCeti.HardySpace.singularInnerMultiplier`: the disc function
  $w \mapsto \exp(-H_\mu(w))$ and the associated analytic multiplier
  $s_\mu \in H^\infty(\mathbb{T})$, with holomorphy, contractive modulus bounds, semigroup law
  (`singularInnerMultiplier_zero`, `singularInnerMultiplier_add`), and Dirac specialization
  (`singularInnerMultiplier_smul_dirac_one`, `singularInnerMultiplier_dirac_one`) matching
  `TauCeti.atomicSingularInner`.
- `TauCeti.HardySpace.ae_tendsto_re_herglotzTransform_zero`,
  `TauCeti.HardySpace.isSingularInnerMultiplier_singularInnerMultiplier`,

    `TauCeti.HardySpace.exists_isSingularCircleMeasure_eq_smul_singularInnerMultiplier`:
    radial boundary
  vanishing of $\mathrm{Re}\,H_\mu(r\zeta)$ for singular measures via Vitali/Radon–Nikodym
  differentiation and dyadic Poisson shell bounds, and the full equivalence between singular inner
  multipliers and unimodular multiples of `singularInnerMultiplier μ` for singular circle measures.
- `TauCeti.HardySpace.norm_diskFunction_singularInnerMultiplier_eq_iff`,
  `TauCeti.HardySpace.exists_circle_smul_singularInnerMultiplier_eq_iff`,
  `TauCeti.HardySpace.existsUnique_isSingularCircleMeasure_eq_smul_singularInnerMultiplier`,
  `TauCeti.HardySpace.isSingularInnerMultiplier_singularInnerMultiplier_iff`,

    `TauCeti.HardySpace.singularInnerMultiplier_eq_atomicPart_mul_diffusePart`: uniqueness of
    the representing
  singular Borel measure (Garnett, Chapter II, Section 6) and the discrete–continuous singular
  inner factorization $s_\mu = s_{\mu_{\mathrm{a}}} s_{\mu_{\mathrm{c}}}$.
- `MeasureTheory.Measure.hasSum_herglotzTransform_atomicPart`,
  `MeasureTheory.Measure.herglotzTransform_atomicPart`,
  `TauCeti.HardySpace.herglotzTransform_of_isDiscreteCircleMeasure`,

    `TauCeti.HardySpace.diskFunction_singularInnerMultiplier_of_isDiscreteCircleMeasure`: series
    representation
  of discrete singular inner functions over `MeasureTheory.Measure.positiveSingletons μ`.
- `TauCeti.HardySpace.twoAtomSingularWitness_spec`,

    `TauCeti.HardySpace.not_isInnerMultiplier_singularInnerMultiplier_circleHaarMeasure`: two-atom
    discrete
  singular witness and non-singular Haar sharpness witness.

## References

- J. B. Garnett, *Bounded Analytic Functions*, Revised 1st ed., Graduate Texts in Mathematics 236,
  Springer (2007), Chapter II, Section 6, pp. 69–75.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Chapter 17.
* V. A. Anjali, P. Muthukumar, P. Shankar, *Singular inner eigenfunctions of composition
  operators*, arXiv:2608.29722 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace TauCeti.HardySpace

/-! ### Private circle, measure, and radial helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := 1) := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private def circleHomeo : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

private def circleMeasEquiv : UnitAddCircle ≃ᵐ Circle :=
  circleHomeo.toMeasurableEquiv

private lemma coe_circleMeasEquiv : (circleMeasEquiv : UnitAddCircle → Circle) =
    AddCircle.toCircle :=
  funext (AddCircle.homeomorphCircle_apply one_ne_zero)

private lemma measurableEmbedding_toCircle :
    MeasurableEmbedding (AddCircle.toCircle (T := (1 : ℝ))) :=
  coe_circleMeasEquiv ▸ circleMeasEquiv.measurableEmbedding

private lemma cont_toC : Continuous toC :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma cont_int {α E : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma cont_herglotzKernel {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w) :=
  (continuous_subtypeVal.add continuous_const).div (continuous_subtypeVal.sub continuous_const)
    fun z h0 ↦ by
      have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      rw [sub_eq_zero] at h0; rw [← h0, mem_ball_zero_iff, hz1] at hw
      exact lt_irrefl 1 hw

private lemma re_herglotz_eq_int_pk (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (μ.herglotzTransform w).re = ∫ z : Circle, poissonKernel 0 w (z : ℂ) ∂μ := by
  rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (cont_int μ (cont_herglotzKernel hw))]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (((z : ℂ) + w) / ((z : ℂ) - w)).re = poissonKernel 0 w (z : ℂ)
  rw [poissonKernel_eq_re_herglotzRieszKernel]; simp [herglotzRieszKernel_def]

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]

private lemma exists_radialSeq_tendsto_ae (x : HardySpace) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂μT,
      Tendsto (fun k ↦ x.diskFunction ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 ((x : L2T) t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (x.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT)).exists_seq_tendsto_ae

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

/-! ### Section 1: Circle Haar measure and singular, discrete, and continuous Borel measures -/

section CircleMeasures

/-- Normalized Haar probability measure on `Circle`, obtained by pushing forward
`AddCircle.haarAddCircle` on `UnitAddCircle` along `AddCircle.toCircle`. -/
def circleHaarMeasure : Measure Circle :=
  (AddCircle.haarAddCircle (T := 1)).map AddCircle.toCircle

/-- Definitional formula for `TauCeti.HardySpace.circleHaarMeasure`. -/
theorem circleHaarMeasure_def :
    circleHaarMeasure = (AddCircle.haarAddCircle (T := 1)).map AddCircle.toCircle :=
  (rfl)

/-- `TauCeti.HardySpace.circleHaarMeasure` is a Borel probability measure on `Circle`. -/
instance isProbabilityMeasure_circleHaarMeasure : IsProbabilityMeasure circleHaarMeasure :=
  ⟨by rw [circleHaarMeasure, Measure.map_apply AddCircle.continuous_toCircle.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Evaluation of `TauCeti.HardySpace.circleHaarMeasure` on an arbitrary subset via
`AddCircle.toCircle`. -/
theorem circleHaarMeasure_apply (s : Set Circle) :
    circleHaarMeasure s = AddCircle.haarAddCircle (AddCircle.toCircle (T := 1) ⁻¹' s) :=
  measurableEmbedding_toCircle.map_apply _ s

/-- Equivalence of `circleHaarMeasure`-almost-everywhere statements on `Circle` and
`AddCircle.haarAddCircle`-almost-everywhere statements on `UnitAddCircle`. -/
@[simp]
theorem ae_circleHaarMeasure_iff {P : Circle → Prop} :
    (∀ᵐ z ∂circleHaarMeasure, P z) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), P (AddCircle.toCircle t) :=
  measurableEmbedding_toCircle.ae_map_iff

private lemma haarAddCircle_singleton (t : UnitAddCircle) : μT {t} = 0 := by
  change AddCircle.haarAddCircle (T := 1) {t} = 0
  rw [← haar_vol, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

/-- Every singleton on `Circle` has zero `circleHaarMeasure`. -/
theorem circleHaarMeasure_singleton (z : Circle) : circleHaarMeasure {z} = 0 := by
  rw [circleHaarMeasure_apply]
  have hpre : AddCircle.toCircle (T := 1) ⁻¹' {z} = {circleHomeo.symm z} := by
    ext t
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff,
      ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact circleHomeo.toEquiv.eq_symm_apply.symm
  rw [hpre]
  exact haarAddCircle_singleton _

/-- `TauCeti.HardySpace.circleHaarMeasure` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_circleHaarMeasure : NullSingletonClass circleHaarMeasure :=
  ⟨circleHaarMeasure_singleton⟩

/-- A Borel measure `μ` on `Circle` is a *singular circle measure* if `μ` is finite and mutually
singular with respect to `TauCeti.HardySpace.circleHaarMeasure`. -/
def IsSingularCircleMeasure (μ : Measure Circle) : Prop :=
  IsFiniteMeasure μ ∧ μ ⟂ₘ circleHaarMeasure

/-- Definitional formula for `TauCeti.HardySpace.IsSingularCircleMeasure`. -/
theorem isSingularCircleMeasure_def (μ : Measure Circle) :
    IsSingularCircleMeasure μ = (IsFiniteMeasure μ ∧ μ ⟂ₘ circleHaarMeasure) :=
  (rfl)

/-- Definitional characterization of `TauCeti.HardySpace.IsSingularCircleMeasure`. -/
@[simp, grind =]
theorem isSingularCircleMeasure_iff {μ : Measure Circle} :
    IsSingularCircleMeasure μ ↔ IsFiniteMeasure μ ∧ μ ⟂ₘ circleHaarMeasure :=
  Iff.rfl

/-- Every singular circle measure is finite. -/
theorem IsSingularCircleMeasure.isFiniteMeasure {μ : Measure Circle}
    (hμ : IsSingularCircleMeasure μ) : IsFiniteMeasure μ :=
  hμ.1

/-- Every singular circle measure is mutually singular with respect to `circleHaarMeasure`. -/
theorem IsSingularCircleMeasure.mutuallySingular {μ : Measure Circle}
    (hμ : IsSingularCircleMeasure μ) : μ ⟂ₘ circleHaarMeasure :=
  hμ.2

/-- The zero measure on `Circle` is a singular circle measure. -/
theorem isSingularCircleMeasure_zero : IsSingularCircleMeasure 0 :=
  ⟨inferInstance, Measure.MutuallySingular.zero_left⟩

/-- Singular circle measures are closed under finite addition. -/
theorem IsSingularCircleMeasure.add {μ₁ μ₂ : Measure Circle}
    (h₁ : IsSingularCircleMeasure μ₁) (h₂ : IsSingularCircleMeasure μ₂) :
    IsSingularCircleMeasure (μ₁ + μ₂) := by
  have := h₁.1; have := h₂.1
  exact ⟨inferInstance, Measure.MutuallySingular.add_left h₁.2 h₂.2⟩

/-- A Borel measure `μ` on `Circle` is *discrete* if it vanishes outside some countable subset of
`Circle`. -/
def IsDiscreteCircleMeasure (μ : Measure Circle) : Prop :=
  ∃ A : Set Circle, A.Countable ∧ μ Aᶜ = 0

/-- Definitional formula for `TauCeti.HardySpace.IsDiscreteCircleMeasure`. -/
theorem isDiscreteCircleMeasure_def (μ : Measure Circle) :
    IsDiscreteCircleMeasure μ = (∃ A : Set Circle, A.Countable ∧ μ Aᶜ = 0) :=
  (rfl)

/-- Definitional characterization of `TauCeti.HardySpace.IsDiscreteCircleMeasure`. -/
@[simp, grind =]
theorem isDiscreteCircleMeasure_iff {μ : Measure Circle} :
    IsDiscreteCircleMeasure μ ↔ ∃ A : Set Circle, A.Countable ∧ μ Aᶜ = 0 :=
  Iff.rfl

/-- A Borel measure `μ` on `Circle` is *continuous* (atomless) if `μ {z} = 0` for all `z : Circle`,
i.e., `NullSingletonClass μ`. -/
def IsContinuousCircleMeasure (μ : Measure Circle) : Prop :=
  NullSingletonClass μ

/-- Definitional formula for `TauCeti.HardySpace.IsContinuousCircleMeasure`. -/
theorem isContinuousCircleMeasure_def (μ : Measure Circle) :
    IsContinuousCircleMeasure μ = NullSingletonClass μ :=
  (rfl)

/-- Definitional characterization of `TauCeti.HardySpace.IsContinuousCircleMeasure`. -/
@[simp, grind =]
theorem isContinuousCircleMeasure_iff {μ : Measure Circle} :
    IsContinuousCircleMeasure μ ↔ NullSingletonClass μ :=
  Iff.rfl

/-- Singleton-vanishing characterization of `TauCeti.HardySpace.IsContinuousCircleMeasure`. -/
theorem isContinuousCircleMeasure_iff_forall_singleton {μ : Measure Circle} :
    IsContinuousCircleMeasure μ ↔ ∀ z : Circle, μ {z} = 0 :=
  ⟨fun h ↦ h.measure_singleton, fun h ↦ ⟨h⟩⟩

/-- Normalized Haar measure `circleHaarMeasure` is a continuous circle measure. -/
theorem isContinuousCircleMeasure_circleHaarMeasure :
    IsContinuousCircleMeasure circleHaarMeasure :=
  nullSingletonClass_circleHaarMeasure

/-- A Borel measure `μ` on `Circle` is continuous if and only if its atomic part vanishes. -/
theorem isContinuousCircleMeasure_iff_atomicPart_eq_zero {μ : Measure Circle} :
    IsContinuousCircleMeasure μ ↔ μ.atomicPart = 0 := by
  rw [isContinuousCircleMeasure_iff_forall_singleton]
  constructor
  · intro h
    have hempty : Measure.positiveSingletons μ = ∅ := by
      ext z; simp [h z]
    rw [Measure.atomicPart_def, hempty, Measure.restrict_empty]
  · intro h z
    simp [← Measure.atomicPart_apply_singleton, h]

/-- An s-finite Borel measure `μ` on `Circle` is continuous if and only if `μ = μ.diffusePart`. -/
theorem isContinuousCircleMeasure_iff_eq_diffusePart {μ : Measure Circle} [SFinite μ] :
    IsContinuousCircleMeasure μ ↔ μ = μ.diffusePart := by
  constructor
  · intro h
    conv_lhs => rw [← Measure.atomicPart_add_diffusePart μ]
    rw [isContinuousCircleMeasure_iff_atomicPart_eq_zero.mp h, zero_add]
  · intro h
    rw [isContinuousCircleMeasure_iff, h]
    exact Measure.diffusePart_nullSingletonClass μ

/-- The atomic part of any s-finite Borel measure on `Circle` is discrete. -/
theorem isDiscreteCircleMeasure_atomicPart (μ : Measure Circle) [SFinite μ] :
    IsDiscreteCircleMeasure μ.atomicPart :=
  ⟨Measure.positiveSingletons μ, Measure.countable_positiveSingletons μ,
    Measure.atomicPart_apply_compl μ⟩

/-- The diffuse part of any Borel measure on `Circle` is continuous. -/
theorem isContinuousCircleMeasure_diffusePart (μ : Measure Circle) :
    IsContinuousCircleMeasure μ.diffusePart :=
  Measure.diffusePart_nullSingletonClass μ

/-- An s-finite (in particular, finite) Borel measure `μ` on `Circle` is discrete if and only if
`μ = μ.atomicPart`. -/
theorem isDiscreteCircleMeasure_iff_eq_atomicPart {μ : Measure Circle} [SFinite μ] :
    IsDiscreteCircleMeasure μ ↔ μ = μ.atomicPart := by
  constructor
  · rintro ⟨A, hA_cnt, hA_compl⟩
    have hdiff_zero : μ.diffusePart = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have huniv : (Set.univ : Set Circle) = A ∪ Aᶜ := (Set.union_compl_self A).symm
      refine le_antisymm ?_ bot_le
      calc μ.diffusePart Set.univ
          ≤ μ.diffusePart A + μ.diffusePart Aᶜ := by
            conv_lhs => rw [huniv]
            exact measure_union_le A Aᶜ
        _ = 0 + μ.diffusePart Aᶜ := by rw [hA_cnt.measure_zero μ.diffusePart]
        _ ≤ 0 + μ Aᶜ := add_le_add le_rfl (Measure.diffusePart_le μ Aᶜ)
        _ = 0 := by rw [hA_compl, add_zero]
    conv_lhs => rw [← Measure.atomicPart_add_diffusePart μ]
    rw [hdiff_zero, add_zero]
  · intro h
    rw [h]
    exact isDiscreteCircleMeasure_atomicPart μ

/-- Every finite discrete Borel measure on `Circle` is mutually singular with respect to
`circleHaarMeasure`, hence a singular circle measure. -/
theorem isSingularCircleMeasure_of_isDiscreteCircleMeasure {μ : Measure Circle}
    [IsFiniteMeasure μ] (hμ : IsDiscreteCircleMeasure μ) :
    IsSingularCircleMeasure μ := by
  rcases hμ with ⟨A, hA_cnt, hA_compl⟩
  refine ⟨inferInstance, ⟨Aᶜ, hA_cnt.measurableSet.compl, hA_compl, ?_⟩⟩
  rw [compl_compl]
  exact hA_cnt.measure_zero circleHaarMeasure

/-- Every Dirac point mass on `Circle` is discrete. -/
theorem isDiscreteCircleMeasure_dirac (z : Circle) :
    IsDiscreteCircleMeasure (Measure.dirac z) :=
  ⟨{z}, Set.countable_singleton z, by simp⟩

/-- Every Dirac point mass on `Circle` is a singular circle measure. -/
theorem isSingularCircleMeasure_dirac (z : Circle) :
    IsSingularCircleMeasure (Measure.dirac z) :=
  isSingularCircleMeasure_of_isDiscreteCircleMeasure (isDiscreteCircleMeasure_dirac z)

/-- If `μ` is a singular circle measure, then its atomic part `μ.atomicPart` is a singular circle
measure. -/
theorem IsSingularCircleMeasure.atomicPart {μ : Measure Circle} (hμ : IsSingularCircleMeasure μ) :
    IsSingularCircleMeasure μ.atomicPart := by
  have := hμ.1
  exact ⟨inferInstance, hμ.2.mono_ac (Measure.atomicPart_absolutelyContinuous μ) .rfl⟩

/-- If `μ` is a singular circle measure, then its diffuse part `μ.diffusePart` is a singular circle
measure. -/
theorem IsSingularCircleMeasure.diffusePart {μ : Measure Circle} (hμ : IsSingularCircleMeasure μ) :
    IsSingularCircleMeasure μ.diffusePart := by
  have := hμ.1
  exact ⟨inferInstance, hμ.2.mono_ac (Measure.diffusePart_absolutelyContinuous μ) .rfl⟩

/-- **Uniqueness of the discrete–continuous splitting on `Circle`.** If a finite Borel measure `μ`
decomposes as `μ = μa + μc` with `μa` discrete and `μc` continuous, then `μa = μ.atomicPart` and
`μc = μ.diffusePart`. -/
theorem eq_atomicPart_and_eq_diffusePart {μ μa μc : Measure Circle} [IsFiniteMeasure μ]
    (hsplit : μ = μa + μc) (ha : IsDiscreteCircleMeasure μa) (hc : IsContinuousCircleMeasure μc) :
    μa = μ.atomicPart ∧ μc = μ.diffusePart := by
  have hμa_le : μa ≤ μ := hsplit ▸ Measure.le_add_right le_rfl
  have hμa_fin : IsFiniteMeasure μa := isFiniteMeasure_of_le μ hμa_le
  have hμc_null : NullSingletonClass μc := hc
  have hpos_eq : Measure.positiveSingletons μ = Measure.positiveSingletons μa := by
    ext z
    simp [Measure.mem_positiveSingletons_iff, hsplit, measure_singleton z]
  have hμa_eq : μa = μ.atomicPart := by
    have ha_atom : μa = μa.atomicPart := isDiscreteCircleMeasure_iff_eq_atomicPart.mp ha
    ext s hs
    have h1 : μa s = μa (s ∩ Measure.positiveSingletons μ) := by
      conv_lhs => rw [ha_atom]
      rw [Measure.atomicPart_apply _ s hs, hpos_eq]
    have h2 : μ.atomicPart s = μa (s ∩ Measure.positiveSingletons μ) +
        μc (s ∩ Measure.positiveSingletons μ) := by
      rw [Measure.atomicPart_apply _ s hs]
      exact congrArg (fun ν : Measure Circle ↦ ν (s ∩ Measure.positiveSingletons μ)) hsplit
    have hcnt : (s ∩ Measure.positiveSingletons μ).Countable :=
      (Measure.countable_positiveSingletons μ).mono Set.inter_subset_right
    rw [h1, h2, hcnt.measure_zero μc, add_zero]
  refine ⟨hμa_eq, ?_⟩
  ext s hs
  have heq : μa s + μc s = μa s + μ.diffusePart s := by
    calc μa s + μc s = μ s :=
          (congrArg (fun ν : Measure Circle ↦ ν s) hsplit).symm
      _ = μ.atomicPart s + μ.diffusePart s :=
          congrArg (fun ν : Measure Circle ↦ ν s) (Measure.atomicPart_add_diffusePart μ).symm
      _ = μa s + μ.diffusePart s := by rw [hμa_eq]
  exact (ENNReal.add_right_inj (measure_ne_top μa s)).mp heq

end CircleMeasures

/-! ### Section 2: General singular inner disc functions and analytic multipliers -/

section SingularInnerMultiplier

/-- The *singular inner disc function* associated to a Borel measure `μ` on `Circle`, defined by
$S_\mu^{\mathbb{D}}(w) = \exp(-H_\mu(w))$. -/
def singularInnerDiskFn (μ : Measure Circle) (w : ℂ) : ℂ :=
  Complex.exp (-μ.herglotzTransform w)

/-- Explicit function formula for `TauCeti.HardySpace.singularInnerDiskFn`. -/
theorem singularInnerDiskFn_def (μ : Measure Circle) :
    singularInnerDiskFn μ = fun w ↦ Complex.exp (-μ.herglotzTransform w) :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.HardySpace.singularInnerDiskFn`. -/
@[simp, grind =]
theorem singularInnerDiskFn_apply (μ : Measure Circle) (w : ℂ) :
    singularInnerDiskFn μ w = Complex.exp (-μ.herglotzTransform w) :=
  (rfl)

/-- Value of `TauCeti.HardySpace.singularInnerDiskFn` at the origin $w = 0$. -/
theorem singularInnerDiskFn_zero (μ : Measure Circle) :
    singularInnerDiskFn μ 0 = Complex.exp (-(μ.real Set.univ : ℂ)) := by
  simp [singularInnerDiskFn]

/-- For the zero measure, `TauCeti.HardySpace.singularInnerDiskFn 0` is identically `1`. -/
theorem singularInnerDiskFn_zero_measure (w : ℂ) :
    singularInnerDiskFn 0 w = 1 := by
  simp [singularInnerDiskFn, Measure.herglotzTransform_def]

/-- `TauCeti.HardySpace.singularInnerDiskFn μ` is holomorphic on `Metric.ball (0 : ℂ) 1` for every
finite
measure `μ` on `Circle`. -/
theorem differentiableOn_singularInnerDiskFn (μ : Measure Circle) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (singularInnerDiskFn μ) (Metric.ball 0 1) :=
  μ.differentiableOn_herglotzTransform.neg.cexp

/-- Modulus formula `‖singularInnerDiskFn μ w‖ = Real.exp (-(μ.herglotzTransform w).re)`. -/
theorem norm_singularInnerDiskFn (μ : Measure Circle) (w : ℂ) :
    ‖singularInnerDiskFn μ w‖ = Real.exp (-(μ.herglotzTransform w).re) := by
  simp [singularInnerDiskFn, Complex.norm_exp]

/-- `TauCeti.HardySpace.singularInnerDiskFn μ` has modulus at most `1` on the open unit disc. -/
theorem norm_singularInnerDiskFn_le_one (μ : Measure Circle) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖singularInnerDiskFn μ w‖ ≤ 1 := by
  rw [norm_singularInnerDiskFn, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (μ.re_herglotzTransform_nonneg hw)

/-- `TauCeti.HardySpace.singularInnerDiskFn μ` vanishes nowhere on `ℂ`. -/
theorem singularInnerDiskFn_ne_zero (μ : Measure Circle) (w : ℂ) :
    singularInnerDiskFn μ w ≠ 0 :=
  Complex.exp_ne_zero _

/-- Semigroup identity on the open unit disc:
`singularInnerDiskFn (μ₁ + μ₂) w = singularInnerDiskFn μ₁ w * singularInnerDiskFn μ₂ w`. -/
theorem singularInnerDiskFn_add (μ₁ μ₂ : Measure Circle) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    singularInnerDiskFn (μ₁ + μ₂) w = singularInnerDiskFn μ₁ w * singularInnerDiskFn μ₂ w := by
  have hint₁ := cont_int μ₁ (cont_herglotzKernel hw)
  have hint₂ := cont_int μ₂ (cont_herglotzKernel hw)
  rw [singularInnerDiskFn_apply, singularInnerDiskFn_apply, singularInnerDiskFn_apply,
    ← Complex.exp_add, Measure.herglotzTransform_def, Measure.herglotzTransform_def,
    Measure.herglotzTransform_def, integral_add_measure hint₁ hint₂, neg_add]

/-- The boundary analytic multiplier $s_\mu \in H^\infty(\mathbb{T}) \subseteq L^\infty(\mathbb{T})$
associated to a Borel measure `μ` on `Circle` via

  `TauCeti.HardySpace.exists_hardyMultiplier_of_differentiableOn_ball` when `μ` is finite (and `1`
  when `μ` is
infinite). -/
def singularInnerMultiplier (μ : Measure Circle) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := by
  classical
  exact if h : IsFiniteMeasure μ then
    (exists_hardyMultiplier_of_differentiableOn_ball
      (@differentiableOn_singularInnerDiskFn μ h) zero_le_one
      fun _ hz ↦ norm_singularInnerDiskFn_le_one μ hz).choose
  else 1

private lemma singularInnerMultiplier_spec (μ : Measure Circle) [h : IsFiniteMeasure μ] :
    singularInnerMultiplier μ ∈ hardyMultiplierAlgebra ∧
      ‖singularInnerMultiplier μ‖ ≤ 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (singularInnerMultiplier μ) (hardyBasis 0)).diskFunction w =
          singularInnerDiskFn μ w := by
  classical
  have hspec := (exists_hardyMultiplier_of_differentiableOn_ball
    (@differentiableOn_singularInnerDiskFn μ h) zero_le_one
    fun _ hz ↦ norm_singularInnerDiskFn_le_one μ hz).choose_spec
  simpa only [singularInnerMultiplier, dite_eq_left h] using hspec

/-- `TauCeti.HardySpace.singularInnerMultiplier μ` belongs to the analytic multiplier algebra
$H^\infty(\mathbb{T})$. -/
theorem singularInnerMultiplier_mem_hardyMultiplierAlgebra (μ : Measure Circle) :
    singularInnerMultiplier μ ∈ hardyMultiplierAlgebra := by
  classical
  by_cases h : IsFiniteMeasure μ
  · exact (@singularInnerMultiplier_spec μ h).1
  · simp [singularInnerMultiplier, h, one_mem]

/-- `TauCeti.HardySpace.singularInnerMultiplier μ` has $L^\infty$ norm at most `1`. -/
theorem norm_singularInnerMultiplier_le_one (μ : Measure Circle) :
    ‖singularInnerMultiplier μ‖ ≤ 1 := by
  classical
  by_cases h : IsFiniteMeasure μ
  · exact (@singularInnerMultiplier_spec μ h).2.1
  · rw [singularInnerMultiplier, dite_eq_right h]
    exact isInnerMultiplier_one.norm_eq_one.le

/-- The disc function of `toeplitz (singularInnerMultiplier μ) (hardyBasis 0)` on $B(0, 1)$ is
`singularInnerDiskFn μ`. -/
@[simp]
theorem diskFunction_toeplitz_singularInnerMultiplier (μ : Measure Circle) [IsFiniteMeasure μ]
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (singularInnerMultiplier μ) (hardyBasis 0)).diskFunction w =
      singularInnerDiskFn μ w :=
  (singularInnerMultiplier_spec μ).2.2 w hw

/-- Action of `toeplitz (singularInnerMultiplier μ)` on the disc function of any $f \in H^2$. -/
theorem diskFunction_toeplitz_singularInnerMultiplier_apply (μ : Measure Circle) [IsFiniteMeasure μ]
    (f : HardySpace) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (singularInnerMultiplier μ) f).diskFunction w =
      singularInnerDiskFn μ w * f.diskFunction w := by
  rw [diskFunction_toeplitz_apply (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ) f
    (mem_ball_zero_iff.mp hw), diskFunction_toeplitz_singularInnerMultiplier μ hw]

/-- For the zero measure, `singularInnerMultiplier 0 = 1`. -/
@[simp]
theorem singularInnerMultiplier_zero :
    singularInnerMultiplier 0 = 1 :=
  eq_of_eqOn_diskFunction_toeplitz (singularInnerMultiplier_mem_hardyMultiplierAlgebra 0)
    (one_mem hardyMultiplierAlgebra) fun w hw ↦ by
      rw [diskFunction_toeplitz_singularInnerMultiplier 0 hw, singularInnerDiskFn_zero_measure,
        show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm, toeplitz_algebraMap]
      simp

/-- Semigroup law for general singular inner multipliers:
`singularInnerMultiplier (μ₁ + μ₂) = singularInnerMultiplier μ₁ * singularInnerMultiplier μ₂`. -/
theorem singularInnerMultiplier_add (μ₁ μ₂ : Measure Circle) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] :
    singularInnerMultiplier (μ₁ + μ₂) = singularInnerMultiplier μ₁ * singularInnerMultiplier μ₂ :=
  eq_of_eqOn_diskFunction_toeplitz (singularInnerMultiplier_mem_hardyMultiplierAlgebra (μ₁ + μ₂))
    (mul_mem (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ₁)
      (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ₂)) fun w hw ↦ by
      rw [diskFunction_toeplitz_singularInnerMultiplier (μ₁ + μ₂) hw,
        toeplitz_mul_analytic (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ₂),
        diskFunction_toeplitz_singularInnerMultiplier_apply μ₁ _ hw,
        diskFunction_toeplitz_singularInnerMultiplier μ₂ hw,
        singularInnerDiskFn_add μ₁ μ₂ hw]

/-- For $c \ge 0$, the singular inner multiplier of the weighted Dirac mass
`ENNReal.ofReal c • Measure.dirac 1` at `1 : Circle` coincides with `atomicSingularInner c`. -/
theorem singularInnerMultiplier_smul_dirac_one {c : ℝ} (hc : 0 ≤ c) :
    singularInnerMultiplier (ENNReal.ofReal c • Measure.dirac (1 : Circle)) =
      atomicSingularInner c := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac (1 : Circle)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine eq_of_eqOn_diskFunction_toeplitz
    (singularInnerMultiplier_mem_hardyMultiplierAlgebra _)
    (isInnerMultiplier_atomicSingularInner c hc).mem_hardyMultiplierAlgebra fun w hw ↦ ?_
  rw [diskFunction_toeplitz_singularInnerMultiplier _ hw,
    diskFunction_toeplitz_atomicSingularInner c hc (hardyBasis 0) (mem_ball_zero_iff.mp hw),
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, singularInnerDiskFn_apply,
    Measure.herglotzTransform_def, integral_smul_measure,
    integral_dirac' _ (1 : Circle) (cont_herglotzKernel hw).stronglyMeasurable,
    ENNReal.toReal_ofReal hc, Circle.coe_one, Complex.real_smul]
  congr 1; ring

/-- At `Measure.dirac 1`, `singularInnerMultiplier` equals `atomicSingularInner 1`. -/
@[simp]
theorem singularInnerMultiplier_dirac_one :
    singularInnerMultiplier (Measure.dirac (1 : Circle)) = atomicSingularInner 1 := by
  simpa using singularInnerMultiplier_smul_dirac_one zero_le_one

end SingularInnerMultiplier

/-! ### Section 3: Radial boundary limits and Herglotz characterization of singular inner factors -/

section RadialCharacterization

private lemma ae_tendsto_rnDeriv_unitAddCircle (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun δ : ℝ ↦ ρ (closedBall t δ) / volume (closedBall t δ)) (𝓝[>] 0)
        (𝓝 (ρ.rnDeriv volume t)) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily
      (volume : Measure UnitAddCircle) 0).ae_tendsto_rnDeriv ρ] with t ht
  exact ht.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (fun _ ↦ t) id
    tendsto_id (Eventually.of_forall fun _ ↦ by simp))

private lemma poissonKernel_unit_bounds (t s : UnitAddCircle) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (dist s t ≤ 1 - r →
      ((1 + 4 * Real.pi ^ 2) * (1 - r))⁻¹ ≤
        poissonKernel 0 ((r : ℂ) * toC t) (toC s)) ∧
    (1 / 2 ≤ r →
      poissonKernel 0 ((r : ℂ) * toC t) (toC s) ≤
        2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2)) := by
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  have hnum : ‖toC s - 0‖ ^ 2 - ‖(r : ℂ) * toC t - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr0]; dsimp only [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t)
  set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hden_eq : ‖toC s - 0 - ((r : ℂ) * toC t - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show toC s - (r : ℂ) * toC t =
        toC t * ((AddCircle.toCircle (s - t) : ℂ) - (r : ℂ)) by
      dsimp only [toC]; rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul, ← hv_coe,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp only [h]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v), Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  rw [poissonKernel_def, hnum, hden_eq]
  constructor
  · intro hdist
    have hsin_le : Real.sin (Real.pi * v) ^ 2 ≤ Real.pi ^ 2 * h ^ 2 := by
      have h1 : |Real.sin (Real.pi * v)| ≤ Real.pi * h := calc
        |Real.sin (Real.pi * v)| ≤ |Real.pi * v| := Real.abs_sin_le_abs
        _ = Real.pi * dist s t := by rw [abs_mul, abs_of_pos Real.pi_pos, hv_abs]
        _ ≤ Real.pi * h := mul_le_mul_of_nonneg_left hdist Real.pi_pos.le
      rw [← sq_abs (Real.sin (Real.pi * v))]
      nlinarith [abs_nonneg (Real.sin (Real.pi * v)), Real.pi_pos]
    have hden_le : h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 ≤
        (1 + 4 * Real.pi ^ 2) * h ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsin_le hr0]
    have hden_pos : 0 < h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (Real.pi * v)), sq_pos_of_pos hh_pos]
    calc ((1 + 4 * Real.pi ^ 2) * h)⁻¹
        = h / ((1 + 4 * Real.pi ^ 2) * h ^ 2) := by
            field_simp [hh_pos.ne', (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2).ne']
      _ ≤ (1 + r) * h / (h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2) :=
          div_le_div₀ (by positivity) (by nlinarith) hden_pos hden_le
  · intro hr_half
    have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
      have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
        (by nlinarith [Real.pi_pos, abs_sub_round u])
      rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
      rcases le_or_gt 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
      · rw [abs_of_neg hv0] at h1 ⊢
        rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
        linarith [neg_le_abs (Real.sin (Real.pi * v))]
    have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
      rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma sum_half_pow_le_two (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq M]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

private lemma exists_dyadic_shell {t s : UnitAddCircle} {h : ℝ}
    (N : ℕ) (hs_hi : s ∈ closedBall t ((2 : ℝ) ^ (N + 1) * h)) (hs_lo : s ∉ closedBall t h) :
    ∃ k ∈ Finset.range (N + 1),
      s ∈ closedBall t ((2 : ℝ) ^ (k + 1) * h) ∧ s ∉ closedBall t ((2 : ℝ) ^ k * h) := by
  induction N with
  | zero => exact ⟨0, Finset.mem_range.mpr zero_lt_one, hs_hi, by simpa using hs_lo⟩
  | succ n ih =>
    by_cases hmid : s ∈ closedBall t ((2 : ℝ) ^ (n + 1) * h)
    · obtain ⟨k, hk, h1, h2⟩ := ih hmid
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), h1, h2⟩
    · exact ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), hs_hi, hmid⟩

private lemma integrable_sum_range {ρ : Measure UnitAddCircle} {f : ℕ → UnitAddCircle → ℝ}
    (hf : ∀ k, Integrable (f k) ρ) (M : ℕ) :
    Integrable (fun s ↦ ∑ k ∈ Finset.range M, f k s) ρ := by
  induction M with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf n)

private lemma integral_sum_range {ρ : Measure UnitAddCircle} {f : ℕ → UnitAddCircle → ℝ}
    (hf : ∀ k, Integrable (f k) ρ) (M : ℕ) :
    ∫ s, (∑ k ∈ Finset.range M, f k s) ∂ρ = ∑ k ∈ Finset.range M, ∫ s, f k s ∂ρ := by
  induction M with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [← ih]
    exact integral_add (integrable_sum_range hf n) (hf n)

private lemma tendsto_poisson_of_rnDeriv_zero {ρ : Measure UnitAddCircle} [IsFiniteMeasure ρ]
    {t : UnitAddCircle}
    (ht : Tendsto (fun δ : ℝ ↦ ρ (closedBall t δ) / volume (closedBall t δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
      poissonKernel 0 ((r : ℂ) * toC t) (toC s) ∂ρ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have ht_real : Tendsto (fun δ : ℝ ↦ (ρ (closedBall t δ) / volume (closedBall t δ)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    rwa [ENNReal.toReal_zero] at h0
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε : ℝ := ε₀ / 22
  have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (ht_real.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ρ.real (closedBall t δ) ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have hlt : (ρ (closedBall t δ) / volume (closedBall t δ)).toReal < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    have hvol : volume (closedBall t δ) = ENNReal.ofReal (2 * δ) := by
      rw [AddCircle.volume_closedBall, min_eq_right
        (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1)]
    rw [hvol, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      div_lt_iff₀ (by positivity)] at hlt
    linarith
  set Mρ : ℝ := ρ.real Set.univ
  have hMρ_nn : 0 ≤ Mρ := measureReal_nonneg
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Mρ + 1))))
  have hh_max_pos : 0 < h_max := lt_min (by norm_num) (lt_min hη_pos (by positivity))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hh_max_pos)] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp only [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Mρ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Mρ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Mρ ≤ Mρ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  have hw_ball : (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 :=
    mul_circle_mem_ball (by linarith) hr_hi _
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 ((r : ℂ) * toC t) (toC s)
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := (r : ℂ) * toC t) (s := sphere 0 1) fun hs ↦
      (mem_ball_zero_iff.mp hw_ball).ne (mem_sphere_zero_iff_norm.mp hs)).comp_continuous cont_toC
      fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hK_nn (s : UnitAddCircle) : 0 ≤ K s := by
    have hw_le : ‖(r : ℂ) * toC t‖ ≤ 1 := (mem_ball_zero_iff.mp hw_ball).le
    exact TauCeti.poissonKernel_nonneg (by rwa [sub_zero, sub_zero, Circle.norm_coe])
  have hK_le (s : UnitAddCircle) : K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) :=
    (poissonKernel_unit_bounds t s (by linarith) hr_hi).2 hr_half
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat
  have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  let B (k : ℕ) : Set UnitAddCircle := closedBall t ((2 : ℝ) ^ k * h)
  let oneFn : UnitAddCircle → ℝ := fun _ ↦ 1
  let shellFn (k : ℕ) : UnitAddCircle → ℝ :=
    fun s ↦ (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * (B (k + 1)).indicator oneFn s
  have hshell_int (k : ℕ) : Integrable (shellFn k) ρ :=
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (measure_ne_top ρ _))).const_mul _
  let f0 : UnitAddCircle → ℝ := fun s ↦ (2 / h) * (B 0).indicator oneFn s
  let fsum : UnitAddCircle → ℝ := fun s ↦ ∑ k ∈ Finset.range (N + 1), shellFn k s
  let fconst : UnitAddCircle → ℝ := fun _ ↦ 2 * h / η ^ 2
  let maj : UnitAddCircle → ℝ := fun s ↦ f0 s + fsum s + fconst s
  have hf0_int : Integrable f0 ρ :=
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (measure_ne_top ρ _))).const_mul (2 / h)
  have hfsum_int : Integrable fsum ρ := integrable_sum_range hshell_int (N + 1)
  have hmaj_int : Integrable maj ρ := (hf0_int.add hfsum_int).add (integrable_const _)
  have hK_maj (s : UnitAddCircle) : K s ≤ maj s := by
    have h0_nn : 0 ≤ f0 s :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
    have hsum_nn : 0 ≤ fsum s :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
    have htail_nn : 0 ≤ fconst s := by dsimp only [fconst]; positivity
    by_cases hs0 : s ∈ B 0
    · have h1 : K s ≤ 2 / h := (hK_le s).trans <| by
        rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)]
      have hind : (B 0).indicator oneFn s = 1 := Set.indicator_of_mem hs0 oneFn
      dsimp only [maj, f0]; rw [hind, mul_one]; linarith
    · by_cases hsN : s ∈ B (N + 1)
      · obtain ⟨k, hk, hsk1, hsk0⟩ := exists_dyadic_shell N hsN (by simpa [B] using hs0)
        have hdist_gt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa [B] using hsk0)
        have hk_bd : K s ≤ 2 * h / ((2 : ℝ) ^ k * h) ^ 2 :=
          (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
            nlinarith [sq_nonneg h]))
        have hterm : 2 * h / ((2 : ℝ) ^ k * h) ^ 2 ≤ fsum s := by
          refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)) hk)
          dsimp only [shellFn, oneFn]
          rw [Set.indicator_of_mem hsk1, mul_one]
        dsimp only [maj]; linarith
      · have hdist_gt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa [B] using hsN))
        have htail_bd : K s ≤ 2 * h / η ^ 2 :=
          (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [sq_nonneg h]))
        dsimp only [maj, fconst] at *; linarith
  have hint_nn : 0 ≤ ∫ s : UnitAddCircle, K s ∂ρ := integral_nonneg hK_nn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  have hint_maj : ∫ s : UnitAddCircle, maj s ∂ρ ≤ 21 * ε := by
    have heval_ind (r₀ : ℝ) : ∫ s : UnitAddCircle,
        (closedBall t r₀).indicator oneFn s ∂ρ = ρ.real (closedBall t r₀) := by
      dsimp only [oneFn]
      rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
        mul_one]
    have hint_eq : ∫ s : UnitAddCircle, maj s ∂ρ =
        (2 / h) * ρ.real (B 0) +
          (∑ k ∈ Finset.range (N + 1), (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * ρ.real (B (k + 1))) +
          2 * h / η ^ 2 * Mρ := by
      change ∫ s, (f0 + fsum) s + fconst s ∂ρ = _
      rw [integral_add (hf0_int.add hfsum_int) (integrable_const _)]
      change (∫ s, f0 s + fsum s ∂ρ) + ∫ s, fconst s ∂ρ = _
      rw [integral_add hf0_int hfsum_int]
      have hf0_eq : ∫ s, f0 s ∂ρ = (2 / h) * ρ.real (B 0) := by
        dsimp only [f0]; rw [integral_const_mul, heval_ind]
      have hfsum_eq : ∫ s, fsum s ∂ρ =
          ∑ k ∈ Finset.range (N + 1), (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * ρ.real (B (k + 1)) := by
        dsimp only [fsum]
        rw [integral_sum_range hshell_int (N + 1)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [shellFn]; rw [integral_const_mul, heval_ind]
      have hfconst_eq : ∫ s, fconst s ∂ρ = 2 * h / η ^ 2 * Mρ := by
        dsimp only [fconst]; rw [integral_const, smul_eq_mul, mul_comm]
      rw [hf0_eq, hfsum_eq, hfconst_eq]
    rw [hint_eq]
    have h1 : (2 / h) * ρ.real (B 0) ≤ 4 * ε := by
      have hb0 : ρ.real (B 0) ≤ 2 * h * ε := by
        simpa [B] using hball_le hh_pos (by linarith)
      calc (2 / h) * ρ.real (B 0) ≤ (2 / h) * (2 * h * ε) :=
            mul_le_mul_of_nonneg_left hb0 (by positivity)
        _ = 4 * ε := by field_simp [hh_pos.ne']; ring
    have h2 : ∑ k ∈ Finset.range (N + 1),
        (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * ρ.real (B (k + 1)) ≤ 16 * ε := by
      calc ∑ k ∈ Finset.range (N + 1), (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * ρ.real (B (k + 1))
          ≤ ∑ k ∈ Finset.range (N + 1), 8 * ε * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
              (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            have hbk : ρ.real (B (k + 1)) ≤ 2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
              hball_le (by positivity) (by nlinarith)
            calc (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * ρ.real (B (k + 1))
                ≤ (2 * h / ((2 : ℝ) ^ k * h) ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) * h) * ε) :=
                  mul_le_mul_of_nonneg_left hbk (by positivity)
              _ = 8 * ε * (1 / 2 : ℝ) ^ k := by
                  rw [pow_succ', mul_pow, one_div, inv_pow]
                  field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
        _ = (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (8 * ε) * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (by positivity)
        _ = 16 * ε := by ring
    linarith [hh_tail]
  exact ((integral_mono (cont_int ρ hK_cont) hmaj_int hK_maj).trans hint_maj).trans_lt
    (by dsimp only [ε]; linarith)

private lemma mutuallySingular_pullback_iff {μ : Measure Circle} :
    μ.map circleMeasEquiv.symm ⟂ₘ (volume : Measure UnitAddCircle) ↔ μ ⟂ₘ circleHaarMeasure := by
  constructor
  · rintro ⟨T, hT_meas, hρT, hvolT⟩
    refine ⟨circleMeasEquiv.symm ⁻¹' T, circleMeasEquiv.symm.measurable hT_meas, ?_, ?_⟩
    · rwa [Measure.map_apply circleMeasEquiv.symm.measurable hT_meas] at hρT
    · rw [circleHaarMeasure_apply, ← haar_vol, show AddCircle.toCircle (T := 1) ⁻¹'
        (circleMeasEquiv.symm ⁻¹' T)ᶜ = Tᶜ by
          ext t; simp [← coe_circleMeasEquiv]]
      exact hvolT
  · rintro ⟨S, hS_meas, hμS, hhaarS⟩
    refine ⟨circleMeasEquiv ⁻¹' S, circleMeasEquiv.measurable hS_meas, ?_, ?_⟩
    · rw [Measure.map_apply circleMeasEquiv.symm.measurable (circleMeasEquiv.measurable hS_meas),
        show circleMeasEquiv.symm ⁻¹' (circleMeasEquiv ⁻¹' S) = S by ext z; simp]
      exact hμS
    · rw [haar_vol, show (circleMeasEquiv ⁻¹' S)ᶜ = AddCircle.toCircle (T := 1) ⁻¹' Sᶜ by
        ext t; simp [← coe_circleMeasEquiv], ← circleHaarMeasure_apply]
      exact hhaarS

private lemma int_pk_eq_pullback (μ : Measure Circle) (w : ℂ) :
    ∫ z : Circle, poissonKernel 0 w (z : ℂ) ∂μ =
      ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂(μ.map circleMeasEquiv.symm) := by
  have hmap : (μ.map circleMeasEquiv.symm).map circleMeasEquiv = μ := by
    rw [Measure.map_map circleMeasEquiv.measurable circleMeasEquiv.symm.measurable,
      show (circleMeasEquiv : UnitAddCircle → Circle) ∘ circleMeasEquiv.symm = id from
        funext circleMeasEquiv.apply_symm_apply, Measure.map_id]
  conv_lhs => rw [← hmap]
  rw [circleMeasEquiv.measurableEmbedding.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [← coe_circleMeasEquiv, toC])

/-- **Radial boundary vanishing of $\mathrm{Re}\,H_\mu$ for singular circle measures.** If `μ` is a
finite Borel measure on `Circle` with `μ ⟂ₘ circleHaarMeasure`, then for `circleHaarMeasure`-almost
every `ζ : Circle`, `(μ.herglotzTransform (r * ζ)).re → 0` as `r → 1⁻`. -/
theorem ae_tendsto_re_herglotzTransform_zero (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : μ ⟂ₘ circleHaarMeasure) :
    ∀ᵐ ζ : Circle ∂circleHaarMeasure,
      Tendsto (fun r : ℝ ↦ (μ.herglotzTransform ((r : ℂ) * (ζ : ℂ))).re) (𝓝[<] 1) (𝓝 0) := by
  apply ae_circleHaarMeasure_iff.mpr
  rw [← haar_vol]
  let ρ : Measure UnitAddCircle := μ.map circleMeasEquiv.symm
  have hρ_sing : ρ ⟂ₘ (volume : Measure UnitAddCircle) := mutuallySingular_pullback_iff.mpr hμ
  have hρ_rn : ρ.rnDeriv volume =ᵐ[volume] 0 := (Measure.rnDeriv_eq_zero ρ volume).mpr hρ_sing
  filter_upwards [ae_tendsto_rnDeriv_unitAddCircle ρ, hρ_rn] with t ht hrn
  rw [hrn, Pi.zero_apply] at ht
  refine (tendsto_poisson_of_rnDeriv_zero ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [re_herglotz_eq_int_pk μ (mul_circle_mem_ball hr0.le hr1 _), int_pk_eq_pullback]

/-- For any finite Borel measure `μ` singular with respect to `circleHaarMeasure`, the radial
modulus `‖singularInnerDiskFn μ (r * ζ)‖` converges to `1` as `r → 1⁻` for
`circleHaarMeasure`-almost every `ζ : Circle`. -/
theorem ae_tendsto_norm_singularInnerDiskFn_one (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : μ ⟂ₘ circleHaarMeasure) :
    ∀ᵐ ζ : Circle ∂circleHaarMeasure,
      Tendsto (fun r : ℝ ↦ ‖singularInnerDiskFn μ ((r : ℂ) * (ζ : ℂ))‖) (𝓝[<] 1) (𝓝 1) := by
  filter_upwards [ae_tendsto_re_herglotzTransform_zero μ hμ] with ζ hζ
  simp_rw [norm_singularInnerDiskFn]
  have h0 := Real.continuous_exp.continuousAt.tendsto.comp hζ.neg
  rwa [neg_zero, Real.exp_zero] at h0

/-- **Every singular circle measure generates a singular inner multiplier.** -/
theorem isSingularInnerMultiplier_singularInnerMultiplier {μ : Measure Circle}
    (hμ : IsSingularCircleMeasure μ) :
    IsSingularInnerMultiplier (singularInnerMultiplier μ) := by
  have := hμ.1
  rw [isSingularInnerMultiplier_iff, isInnerMultiplier_iff]
  refine ⟨⟨singularInnerMultiplier_mem_hardyMultiplierAlgebra μ, ?_⟩, fun w hw ↦ ?_⟩
  · obtain ⟨ns, hns_mono, hae_seq⟩ :=
      exists_radialSeq_tendsto_ae (toeplitz (singularInnerMultiplier μ) (hardyBasis 0))
    have hae_rad := ae_circleHaarMeasure_iff.mp
      (ae_tendsto_norm_singularInnerDiskFn_one μ hμ.2)
    filter_upwards [hae_seq,
      coe_toeplitz_hardyBasis_zero_ae (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ),
      hae_rad] with t hseq hcoe hrad
    have hnorm_lim1 : Tendsto (fun k ↦
        ‖(toeplitz (singularInnerMultiplier μ) (hardyBasis 0)).diskFunction
          ((radialSeq (ns k) : ℂ) * toC t)‖) atTop (𝓝 1) := by
      refine (hrad.comp (tendsto_radialSeq_nhdsLT.comp hns_mono.tendsto_atTop)).congr fun k ↦ ?_
      rw [Function.comp_apply, diskFunction_toeplitz_singularInnerMultiplier μ
        (mul_circle_mem_ball (radialSeq_pos _).le (radialSeq_lt_one _) _)]
      rfl
    have hnorm_lim2 := hseq.norm
    rw [hcoe] at hnorm_lim2
    exact tendsto_nhds_unique hnorm_lim2 hnorm_lim1
  · rw [diskFunction_toeplitz_singularInnerMultiplier μ hw]
    exact singularInnerDiskFn_ne_zero μ w

/-- **Herglotz representation of singular inner multipliers.** Every singular inner multiplier
`s` is a unimodular scalar multiple `(u : ℂ) • singularInnerMultiplier μ` for some singular circle
measure `μ` and `u : Circle`. -/
theorem exists_isSingularCircleMeasure_eq_smul_singularInnerMultiplier
    {s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hs : IsSingularInnerMultiplier s) :
    ∃ (μ : Measure Circle) (u : Circle),
      IsSingularCircleMeasure μ ∧ s = (u : ℂ) • singularInnerMultiplier μ := by
  let F : ℂ → ℂ := (toeplitz s (hardyBasis 0)).diskFunction
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (toeplitz s (hardyBasis 0)).differentiableOn_diskFunction
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  have hF_nz : (0 : ℂ) ∉ F '' Metric.ball 0 1 := by
    rintro ⟨w, hw, hw0⟩; exact hs.diskFunction_ne_zero hw hw0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hF_diff hF_nz
  have hnegL_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (-L w).re := fun w hw ↦ by
    have hbd : ‖Complex.exp (L w)‖ ≤ 1 := by
      rw [show Complex.exp (L w) = F w from hL_exp hw]
      exact (norm_diskFunction_toeplitz_hardyBasis_zero_le
        hs.isInnerMultiplier.mem_hardyMultiplierAlgebra hw).trans
          hs.isInnerMultiplier.norm_eq_one.le
    rw [Complex.norm_exp, Real.exp_le_one_iff] at hbd
    simp [hbd]
  obtain ⟨μ, hμ_fin, hμ_rep⟩ :=
    exists_isFiniteMeasure_eq_herglotzTransform_add hL_diff.neg hnegL_re
  let u : Circle := Circle.exp (L 0).im
  have hF_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      F w = (u : ℂ) * singularInnerDiskFn μ w := fun w hw ↦ by
    have hLw : L w = -μ.herglotzTransform w + ((L 0).im : ℂ) * Complex.I := by
      have h1 := hμ_rep w hw
      simp only [Pi.neg_apply, Complex.neg_im, Complex.ofReal_neg] at h1
      linear_combination -h1
    rw [← hL_exp hw, Function.comp_apply, hLw, add_comm, Complex.exp_add, ← Circle.coe_exp]
    rfl
  have hs_eq : s = (u : ℂ) • singularInnerMultiplier μ :=
    eq_of_eqOn_diskFunction_toeplitz hs.isInnerMultiplier.mem_hardyMultiplierAlgebra
      (Subalgebra.smul_mem hardyMultiplierAlgebra
        (singularInnerMultiplier_mem_hardyMultiplierAlgebra μ) (u : ℂ)) fun w hw ↦ by
        rw [map_smul, smul_apply, HardySpace.diskFunction_smul,
          diskFunction_toeplitz_singularInnerMultiplier μ hw]
        exact hF_eq w hw
  refine ⟨μ, u, ⟨hμ_fin, ?_⟩, hs_eq⟩
  let ρ : Measure UnitAddCircle := μ.map circleMeasEquiv.symm
  rw [← mutuallySingular_pullback_iff, ← Measure.rnDeriv_eq_zero ρ volume]
  obtain ⟨ns, hns_mono, hae_seq⟩ := exists_radialSeq_tendsto_ae (toeplitz s (hardyBasis 0))
  have hae_s : ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun k ↦ (μ.herglotzTransform ((radialSeq (ns k) : ℂ) * toC t)).re) atTop (𝓝 0) := by
    rw [haar_vol]
    filter_upwards [hae_seq,
      coe_toeplitz_hardyBasis_zero_ae hs.isInnerMultiplier.mem_hardyMultiplierAlgebra,
      hs.isInnerMultiplier.ae_norm_eq_one] with t hseq hcoe hnorm1
    have hnorm_lim : Tendsto (fun k ↦ Real.exp
        (-(μ.herglotzTransform ((radialSeq (ns k) : ℂ) * toC t)).re)) atTop (𝓝 1) := by
      refine (hseq.norm.congr fun k ↦ ?_).trans (by rw [hcoe, hnorm1])
      change ‖F ((radialSeq (ns k) : ℂ) * toC t)‖ = _
      rw [hF_eq _ (mul_circle_mem_ball (radialSeq_pos _).le (radialSeq_lt_one _) _),
        norm_mul, Circle.norm_coe, one_mul, norm_singularInnerDiskFn]
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm_lim
    rw [Real.log_one] at hlog
    have hlog' : Tendsto (fun k ↦ -(μ.herglotzTransform
        ((radialSeq (ns k) : ℂ) * toC t)).re) atTop (𝓝 0) :=
      hlog.congr fun k ↦ Real.log_exp _
    simpa using hlog'.neg
  have hδ_lim : Tendsto (fun k ↦ 1 - radialSeq (ns k)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ sub_pos.mpr (radialSeq_lt_one (ns k)))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_radialSeq.comp hns_mono.tendsto_atTop)
  have hr_half_ev : ∀ᶠ k : ℕ in atTop, 1 / 2 ≤ radialSeq (ns k) :=
    (tendsto_radialSeq.comp hns_mono.tendsto_atTop).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [ae_tendsto_rnDeriv_unitAddCircle ρ, Measure.rnDeriv_lt_top ρ volume, hae_s]
    with t hrn hlt_top hre_lim
  change ρ.rnDeriv volume t = 0
  have hrat_lim : Tendsto (fun k ↦
      (ρ (closedBall t (1 - radialSeq (ns k))) /
        volume (closedBall t (1 - radialSeq (ns k)))).toReal)
      atTop (𝓝 (ρ.rnDeriv volume t).toReal) :=
    ((ENNReal.continuousAt_toReal hlt_top.ne).tendsto.comp hrn).comp hδ_lim
  let c₀ : ℝ := 2 / (1 + 4 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hle_ev : ∀ᶠ k : ℕ in atTop,
      c₀ * (ρ (closedBall t (1 - radialSeq (ns k))) /
        volume (closedBall t (1 - radialSeq (ns k)))).toReal ≤
        (μ.herglotzTransform ((radialSeq (ns k) : ℂ) * toC t)).re := by
    filter_upwards [hr_half_ev] with k hk_half
    set rk := radialSeq (ns k)
    have hrk0 : 0 ≤ rk := (radialSeq_pos _).le
    have hrk1 : rk < 1 := radialSeq_lt_one _
    have hhk_pos : 0 < 1 - rk := sub_pos.mpr hrk1
    rw [re_herglotz_eq_int_pk μ (mul_circle_mem_ball hrk0 hrk1 _), int_pk_eq_pullback]
    have hvol : volume (closedBall t (1 - rk)) = ENNReal.ofReal (2 * (1 - rk)) := by
      rw [AddCircle.volume_closedBall, min_eq_right (by linarith)]
    rw [hvol, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    have hK_cont : Continuous (fun s : UnitAddCircle ↦
        poissonKernel 0 ((rk : ℂ) * toC t) (toC s)) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := (rk : ℂ) * toC t) (s := sphere 0 1)
        fun hs' ↦ (mem_ball_zero_iff.mp (mul_circle_mem_ball hrk0 hrk1 _)).ne
          (mem_sphere_zero_iff_norm.mp hs')).comp_continuous cont_toC
        fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    calc c₀ * (ρ.real (closedBall t (1 - rk)) / (2 * (1 - rk)))
        = ρ.real (closedBall t (1 - rk)) * (((1 + 4 * Real.pi ^ 2) * (1 - rk))⁻¹) := by
            dsimp only [c₀]
            field_simp [hhk_pos.ne', (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2).ne']
      _ = ∫ _ in closedBall t (1 - rk), ((1 + 4 * Real.pi ^ 2) * (1 - rk))⁻¹ ∂ρ := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ s in closedBall t (1 - rk), poissonKernel 0 ((rk : ℂ) * toC t) (toC s) ∂ρ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top ρ _))
              (cont_int ρ hK_cont).integrableOn isClosed_closedBall.measurableSet fun s hs_ball ↦
                (poissonKernel_unit_bounds t s hrk0 hrk1).1 (mem_closedBall.mp hs_ball)
      _ ≤ ∫ s : UnitAddCircle, poissonKernel 0 ((rk : ℂ) * toC t) (toC s) ∂ρ :=
            setIntegral_le_integral (cont_int ρ hK_cont) (Eventually.of_forall fun s ↦ by
              have hw_le : ‖(rk : ℂ) * toC t‖ ≤ 1 :=
                (mem_ball_zero_iff.mp (mul_circle_mem_ball hrk0 hrk1 _)).le
              exact TauCeti.poissonKernel_nonneg (by rwa [sub_zero, sub_zero, Circle.norm_coe]))
  have hprod_le : c₀ * (ρ.rnDeriv volume t).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto (hrat_lim.const_mul c₀) hre_lim hle_ev
  have htoReal_zero : (ρ.rnDeriv volume t).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod_le hc₀_pos) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right hlt_top.ne

end RadialCharacterization

/-! ### Section 4: Uniqueness of the representing measure and singular inner factorization -/

section UniquenessAndFactorization

/-- Two finite Borel measures `μ₁, μ₂` on `Circle` satisfy
`‖singularInnerDiskFn μ₁ w‖ = ‖singularInnerDiskFn μ₂ w‖` for all $w \in B(0, 1)$ if and only if
`μ₁ = μ₂`. -/
theorem norm_singularInnerDiskFn_eq_iff {μ₁ μ₂ : Measure Circle} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖singularInnerDiskFn μ₁ w‖ = ‖singularInnerDiskFn μ₂ w‖) ↔
      μ₁ = μ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact fun _ _ ↦ rfl⟩
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ((μ₁.herglotzTransform - μ₂.herglotzTransform) w).re = 0 := fun w hw ↦ by
    have hw' := h w hw
    rw [norm_singularInnerDiskFn, norm_singularInnerDiskFn] at hw'
    have hneg := Real.exp_injective hw'
    simp only [Pi.sub_apply, Complex.sub_re]
    linarith
  have hana : AnalyticOnNhd ℂ (μ₁.herglotzTransform - μ₂.herglotzTransform) (Metric.ball 0 1) :=
    (μ₁.differentiableOn_herglotzTransform.sub μ₂.differentiableOn_herglotzTransform).analyticOnNhd
      isOpen_ball
  obtain ⟨k, hk⟩ := hana.eq_const_of_re_eq_const hre isOpen_ball (isConnected_ball zero_lt_one)
  have hk0 : k = 0 := by
    have h0 := hk 0 (mem_ball_self zero_lt_one)
    simp only [Pi.sub_apply, Measure.herglotzTransform_zero] at h0
    have hre0 := hre 0 (mem_ball_self zero_lt_one)
    simp only [Pi.sub_apply, Measure.herglotzTransform_zero, Complex.sub_re,
      Complex.ofReal_re] at hre0
    rw [← h0]; exact Complex.ext (by simp [hre0]) (by simp)
  refine (herglotzTransform_add_im_unique (b₁ := 0) (b₂ := 0) fun w hw ↦ ?_).1
  have hw' := hk w hw
  rw [hk0, Pi.sub_apply, sub_eq_zero] at hw'
  simpa using hw'

/-- **Uniqueness via disc-function modulus (Garnett, Chapter II, Section 6).** Two finite Borel
measures `μ₁, μ₂` on `Circle` produce singular inner multipliers with identical disc-function
moduli on $B(0, 1)$ if and only if `μ₁ = μ₂`. -/
theorem norm_diskFunction_singularInnerMultiplier_eq_iff {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖(toeplitz (singularInnerMultiplier μ₁) (hardyBasis 0)).diskFunction w‖ =
        ‖(toeplitz (singularInnerMultiplier μ₂) (hardyBasis 0)).diskFunction w‖) ↔
      μ₁ = μ₂ := by
  refine Iff.trans ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩ norm_singularInnerDiskFn_eq_iff
  · simpa only [diskFunction_toeplitz_singularInnerMultiplier _ hw] using h w hw
  · simpa only [diskFunction_toeplitz_singularInnerMultiplier _ hw] using h w hw

/-- If `singularInnerMultiplier μ₁ = (u : ℂ) • singularInnerMultiplier μ₂` for finite Borel
measures `μ₁, μ₂` on `Circle` and `u : Circle`, then `μ₁ = μ₂` and `u = 1`. -/
theorem eq_and_eq_one_of_singularInnerMultiplier_eq_circle_smul {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {u : Circle}
    (h : singularInnerMultiplier μ₁ = (u : ℂ) • singularInnerMultiplier μ₂) :
    μ₁ = μ₂ ∧ u = 1 := by
  have hμ : μ₁ = μ₂ := norm_diskFunction_singularInnerMultiplier_eq_iff.mp fun w hw ↦ by
    rw [h, map_smul, smul_apply, HardySpace.diskFunction_smul, norm_mul, Circle.norm_coe, one_mul]
  subst hμ
  refine ⟨rfl, Circle.ext ?_⟩
  have h0 := congrArg (fun a : LinfT ↦ (toeplitz a (hardyBasis 0)).diskFunction 0) h
  rw [map_smul, smul_apply, HardySpace.diskFunction_smul,
    diskFunction_toeplitz_singularInnerMultiplier μ₁ (mem_ball_self zero_lt_one)] at h0
  have hne : singularInnerDiskFn μ₁ 0 ≠ 0 := singularInnerDiskFn_ne_zero μ₁ 0
  exact mul_right_cancel₀ hne (by simpa using h0.symm)

/-- For finite Borel measures `μ₁, μ₂` on `Circle`, `singularInnerMultiplier μ₁` and
`singularInnerMultiplier μ₂` differ by a unimodular constant if and only if `μ₁ = μ₂`. -/
theorem exists_circle_smul_singularInnerMultiplier_eq_iff {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (∃ u : Circle, singularInnerMultiplier μ₁ = (u : ℂ) • singularInnerMultiplier μ₂) ↔
      μ₁ = μ₂ :=
  ⟨fun ⟨_, hu⟩ ↦ (eq_and_eq_one_of_singularInnerMultiplier_eq_circle_smul hu).1,
    fun h ↦ ⟨1, by subst h; simp⟩⟩

/-- **Unique singular-measure parametrization of singular inner multipliers.** Every singular inner
multiplier `s` determines a unique singular circle measure `μ` such that
`∃ u : Circle, s = (u : ℂ) • singularInnerMultiplier μ`. -/
theorem existsUnique_isSingularCircleMeasure_eq_smul_singularInnerMultiplier
    {s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hs : IsSingularInnerMultiplier s) :
    ∃! μ : Measure Circle,
      IsSingularCircleMeasure μ ∧ ∃ u : Circle, s = (u : ℂ) • singularInnerMultiplier μ := by
  obtain ⟨μ, u, hμ, hs_eq⟩ := exists_isSingularCircleMeasure_eq_smul_singularInnerMultiplier hs
  refine ⟨μ, ⟨hμ, u, hs_eq⟩, ?_⟩
  rintro ν ⟨hν, v, hv_eq⟩
  have := hμ.1; have := hν.1
  have hsmul :
      singularInnerMultiplier ν = ((v⁻¹ * u : Circle) : ℂ) • singularInnerMultiplier μ := by
    calc singularInnerMultiplier ν
        = ((v⁻¹ : Circle) : ℂ) • ((v : ℂ) • singularInnerMultiplier ν) := by
            rw [smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero v), one_smul]
      _ = ((v⁻¹ : Circle) : ℂ) • ((u : ℂ) • singularInnerMultiplier μ) := by rw [← hv_eq, hs_eq]
      _ = ((v⁻¹ * u : Circle) : ℂ) • singularInnerMultiplier μ := by
            rw [smul_smul, Circle.coe_mul]
  exact exists_circle_smul_singularInnerMultiplier_eq_iff.mp ⟨v⁻¹ * u, hsmul⟩

/-- For any finite Borel measure `μ` on `Circle`, `singularInnerMultiplier μ` is an inner
multiplier if and only if `μ` is a singular circle measure. -/
theorem isInnerMultiplier_singularInnerMultiplier_iff (μ : Measure Circle) [IsFiniteMeasure μ] :
    IsInnerMultiplier (singularInnerMultiplier μ) ↔ IsSingularCircleMeasure μ := by
  refine ⟨fun hin ↦ ?_,
    fun hsing ↦ (isSingularInnerMultiplier_singularInnerMultiplier hsing).isInnerMultiplier⟩
  have hsing_mult : IsSingularInnerMultiplier (singularInnerMultiplier μ) :=
    isSingularInnerMultiplier_iff.mpr ⟨hin, fun w hw ↦ by
      rw [diskFunction_toeplitz_singularInnerMultiplier μ hw]
      exact singularInnerDiskFn_ne_zero μ w⟩
  obtain ⟨ν, u, hν_sing, heq⟩ :=
    exists_isSingularCircleMeasure_eq_smul_singularInnerMultiplier hsing_mult
  have := hν_sing.1
  have hμν : μ = ν := exists_circle_smul_singularInnerMultiplier_eq_iff.mp ⟨u, heq⟩
  rwa [hμν]

/-- For any finite Borel measure `μ` on `Circle`, `singularInnerMultiplier μ` is a singular inner
multiplier if and only if `μ` is a singular circle measure. -/
theorem isSingularInnerMultiplier_singularInnerMultiplier_iff (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    IsSingularInnerMultiplier (singularInnerMultiplier μ) ↔ IsSingularCircleMeasure μ := by
  refine ⟨fun h ↦ (isInnerMultiplier_singularInnerMultiplier_iff μ).mp h.isInnerMultiplier,
    isSingularInnerMultiplier_singularInnerMultiplier⟩

/-- **Discrete–continuous singular inner factorization:** for every finite Borel measure `μ` on
`Circle`, $s_\mu = s_{\mu_{\mathrm{a}}} s_{\mu_{\mathrm{c}}}$. -/
theorem singularInnerMultiplier_eq_atomicPart_mul_diffusePart (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    singularInnerMultiplier μ =
      singularInnerMultiplier μ.atomicPart * singularInnerMultiplier μ.diffusePart := by
  conv_lhs => rw [← Measure.atomicPart_add_diffusePart μ]
  exact singularInnerMultiplier_add μ.atomicPart μ.diffusePart

end UniquenessAndFactorization

/-! ### Section 5: Series representation of discrete singular inner functions -/

end TauCeti.HardySpace

namespace MeasureTheory.Measure

/-- Unconditional summability (`HasSum`) of the Herglotz transform of `μ.atomicPart` on the open
unit disc over `positiveSingletons μ`. -/
theorem hasSum_herglotzTransform_atomicPart (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : positiveSingletons μ ↦
      (μ.real {(p : Circle)} : ℂ) * (((p : ℂ) + w) / ((p : ℂ) - w)))
      (μ.atomicPart.herglotzTransform w) := by
  have hcont : Continuous (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) :=
    (continuous_subtypeVal.add continuous_const).div (continuous_subtypeVal.sub continuous_const)
      fun z h0 ↦ by
        have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
        rw [sub_eq_zero] at h0; rw [← h0, mem_ball_zero_iff, hz1] at hw
        exact lt_irrefl 1 hw
  have hint : Integrable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ.atomicPart :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [atomicPart_eq_sum_dirac μ] at hint
  rw [herglotzTransform_def, atomicPart_eq_sum_dirac μ]
  refine (hasSum_integral_measure hint).congr_fun fun p ↦ ?_
  rw [integral_smul_measure, integral_dirac, Complex.real_smul, measureReal_def]

/-- Series formula for the Herglotz transform of `μ.atomicPart` over `positiveSingletons μ`. -/
theorem herglotzTransform_atomicPart (μ : Measure Circle) [IsFiniteMeasure μ] (w : ℂ) :
    μ.atomicPart.herglotzTransform w =
      ∑' p : positiveSingletons μ,
        (μ.real {(p : Circle)} : ℂ) * (((p : ℂ) + w) / ((p : ℂ) - w)) := by
  have : Countable (positiveSingletons μ) := (countable_positiveSingletons μ).to_subtype
  rw [herglotzTransform_def, atomicPart_eq_sum_dirac μ,
    integral_sum_dirac (fun p : positiveSingletons μ ↦ measure_ne_top μ {(p : Circle)})]
  refine tsum_congr fun p ↦ ?_
  rw [Complex.real_smul, measureReal_def]

end MeasureTheory.Measure

open TauCeti

namespace TauCeti.HardySpace

section DiscreteSeriesAndWitnesses

/-- Series formula for `μ.herglotzTransform` when `μ` is a finite discrete Borel measure on
`Circle`. -/
theorem herglotzTransform_of_isDiscreteCircleMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsDiscreteCircleMeasure μ) (w : ℂ) :
    μ.herglotzTransform w =
      ∑' p : Measure.positiveSingletons μ,
        (μ.real {(p : Circle)} : ℂ) * (((p : ℂ) + w) / ((p : ℂ) - w)) := by
  conv_lhs => rw [isDiscreteCircleMeasure_iff_eq_atomicPart.mp hμ]
  exact μ.herglotzTransform_atomicPart w

/-- Exponential series formula for `singularInnerDiskFn μ` when `μ` is a finite discrete Borel
measure on `Circle`. -/
theorem singularInnerDiskFn_of_isDiscreteCircleMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hμ : IsDiscreteCircleMeasure μ) (w : ℂ) :
    singularInnerDiskFn μ w =
      Complex.exp (∑' p : Measure.positiveSingletons μ,
        (μ.real {(p : Circle)} : ℂ) * ((w + (p : ℂ)) / (w - (p : ℂ)))) := by
  rw [singularInnerDiskFn_apply, herglotzTransform_of_isDiscreteCircleMeasure hμ w, ← tsum_neg]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hdiv : -(((p : ℂ) + w) / ((p : ℂ) - w)) = (w + (p : ℂ)) / (w - (p : ℂ)) := by
    rw [← div_neg, show -((p : ℂ) - w) = w - (p : ℂ) by ring, add_comm]
  rw [← mul_neg, hdiv]

/-- Exponential series formula for the disc function of `singularInnerMultiplier μ` on $B(0, 1)$
when `μ` is a finite discrete Borel measure on `Circle`. -/
theorem diskFunction_singularInnerMultiplier_of_isDiscreteCircleMeasure {μ : Measure Circle}
    [IsFiniteMeasure μ] (hμ : IsDiscreteCircleMeasure μ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (singularInnerMultiplier μ) (hardyBasis 0)).diskFunction w =
      Complex.exp (∑' p : Measure.positiveSingletons μ,
        (μ.real {(p : Circle)} : ℂ) * ((w + (p : ℂ)) / (w - (p : ℂ)))) := by
  rw [diskFunction_toeplitz_singularInnerMultiplier μ hw,
    singularInnerDiskFn_of_isDiscreteCircleMeasure hμ w]

/-- Positive multi-atom witness: the two-point measure $\mu = \delta_1 + \delta_{-1}$ on `Circle`
is discrete, singular, and non-continuous, with two distinct atoms in `positiveSingletons μ`, and
generates a singular inner multiplier factoring as $s_{\delta_1} s_{\delta_{-1}}$. -/
theorem twoAtomSingularWitness_spec :
    let μ : Measure Circle := Measure.dirac 1 + Measure.dirac (-1)
    IsDiscreteCircleMeasure μ ∧ IsSingularCircleMeasure μ ∧ ¬ IsContinuousCircleMeasure μ ∧
      (1 : Circle) ∈ Measure.positiveSingletons μ ∧
      (-1 : Circle) ∈ Measure.positiveSingletons μ ∧
      (1 : Circle) ≠ (-1 : Circle) ∧
      IsSingularInnerMultiplier (singularInnerMultiplier μ) ∧
      singularInnerMultiplier μ =
        atomicSingularInner 1 * singularInnerMultiplier (Measure.dirac (-1)) := by
  intro μ
  have h1_ne_neg1 : (1 : Circle) ≠ (-1 : Circle) := fun h ↦ by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h
    norm_num at hc
  have hdisc : IsDiscreteCircleMeasure μ :=
    ⟨{1, -1}, (Set.countable_singleton (-1)).insert 1, by
      simp [μ, Set.mem_insert_iff, Set.mem_singleton_iff]⟩
  have hsing : IsSingularCircleMeasure μ :=
    isSingularCircleMeasure_of_isDiscreteCircleMeasure hdisc
  have h1_mem : (1 : Circle) ∈ Measure.positiveSingletons μ := by
    simp [μ, Measure.mem_positiveSingletons_iff]
  have hneg1_mem : (-1 : Circle) ∈ Measure.positiveSingletons μ := by
    simp [μ, Measure.mem_positiveSingletons_iff]
  have hnot_cont : ¬ IsContinuousCircleMeasure μ := fun hc ↦
    ((Measure.mem_positiveSingletons_iff μ 1).mp h1_mem)
      (isContinuousCircleMeasure_iff_forall_singleton.mp hc 1)
  refine ⟨hdisc, hsing, hnot_cont, h1_mem, hneg1_mem, h1_ne_neg1,
    isSingularInnerMultiplier_singularInnerMultiplier hsing, ?_⟩
  rw [show μ = Measure.dirac 1 + Measure.dirac (-1) from rfl,
    singularInnerMultiplier_add, singularInnerMultiplier_dirac_one]

/-- Normalized Haar measure `circleHaarMeasure` is not a singular circle measure. -/
theorem not_isSingularCircleMeasure_circleHaarMeasure :
    ¬ IsSingularCircleMeasure circleHaarMeasure := by
  rintro ⟨_, S, _, hS, hSc⟩
  have h1 : circleHaarMeasure Set.univ = 1 := measure_univ
  have h0 : circleHaarMeasure Set.univ ≤ 0 := calc
    circleHaarMeasure Set.univ ≤ circleHaarMeasure S + circleHaarMeasure Sᶜ := by
      conv_lhs => rw [← Set.union_compl_self S]
      exact measure_union_le S Sᶜ
    _ = 0 := by rw [hS, hSc, add_zero]
  exact one_ne_zero (h1.symm.trans (le_antisymm h0 bot_le))

/-- Sharpness witness for the mutual singularity hypothesis `μ ⟂ₘ circleHaarMeasure`: the finite
continuous measure `circleHaarMeasure` yields a multiplier `singularInnerMultiplier` that is not an
inner multiplier. -/
theorem not_isInnerMultiplier_singularInnerMultiplier_circleHaarMeasure :
    ¬ IsInnerMultiplier (singularInnerMultiplier circleHaarMeasure) := by
  rw [isInnerMultiplier_singularInnerMultiplier_iff]
  exact not_isSingularCircleMeasure_circleHaarMeasure

end DiscreteSeriesAndWitnesses

end TauCeti.HardySpace
