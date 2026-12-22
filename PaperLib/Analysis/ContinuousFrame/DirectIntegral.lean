module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable Hilbert Bundles and Direct-Integral $L^2$ Spaces

This module develops Dixmier measurable Hilbert fields over an `RCLike` scalar field `𝕜`,
almost-everywhere measurable and square-integrable sections, pointwise Gram–Schmidt measurability
of fiberwise inner products and norms, completeness of the direct-integral $L^2$ Hilbert space
`InnerProductSpace.FiberDirectIntegralL2`, restriction projections onto measurable subsets,
product-bundle interleaving, and bounded decomposable operator fields.

## Main declarations

- Measurable Hilbert fields & sections (`InnerProductSpace`):
  `IsMeasurableFiberSeq`, `isMeasurableFiberSeq_def`, `isMeasurableFiberSeq_iff`,
  `IsAEMeasurableFiberSection`, `isAEMeasurableFiberSection_def`, `isAEMeasurableFiberSection_iff`,
  `isAEMeasurableFiberSection_zero`, `IsAEMeasurableFiberSection.add`,
  `IsAEMeasurableFiberSection.neg`, `IsAEMeasurableFiberSection.sub`,
  `IsAEMeasurableFiberSection.smul`, `IsAEMeasurableFiberSection.congr`,
  `IsAEMeasurableFiberSection.fiberTrunc`, `IsAEMeasurableFiberSection.mono_measure`,
  `IsAEMeasurableFiberSection.restrict`,
  `IsMeasurableFiberSeq.isAEMeasurableFiberSection_apply`,
  `IsMeasurableFiberSeq.tendsto_sum_gramSchmidtNormed_inner`,
  `IsMeasurableFiberSeq.aestronglyMeasurable_inner`,
  `IsMeasurableFiberSeq.aestronglyMeasurable_norm`,
  `IsMeasurableFiberSeq.aestronglyMeasurable_norm_sq`.
- Separable constant fibers, product interleaving & witnesses (`InnerProductSpace`):
  `isMeasurableFiberSeq_const_field`, `exists_isMeasurableFiberSeq_const`,
  `isAEMeasurableFiberSection_const_iff`, `interleaveFiberSeq`, `IsMeasurableFiberSeq.prod`,
  `isAEMeasurableFiberSection_interleave_iff`, `not_isMeasurableFiberSeq_zero`.
- Direct-integral $L^2$ Hilbert space & operators (`InnerProductSpace`):
  `fiberTrunc`, `IsSquareIntegrableFiberSection`, `isSquareIntegrableFiberSection_def`,
  `isSquareIntegrableFiberSection_iff`, `isSquareIntegrableFiberSection_zero`,
  `IsSquareIntegrableFiberSection.add`, `IsSquareIntegrableFiberSection.neg`,
  `IsSquareIntegrableFiberSection.sub`, `IsSquareIntegrableFiberSection.smul`,
  `IsSquareIntegrableFiberSection.fiberTrunc`, `IsSquareIntegrableFiberSection.mono_measure`,
  `IsSquareIntegrableFiberSection.restrict`, `IsSquareIntegrableFiberSection.congr`,
  `IsMeasurableFiberSeq.integrable_inner`, `fiberDirectIntegralSetoid`, `FiberDirectIntegralL2`,
  `FiberDirectIntegralL2.mk`, `FiberDirectIntegralL2.mk_eq_mk_iff`,
  `FiberDirectIntegralL2.inner_mk_mk`, `FiberDirectIntegralL2.norm_mk`,
  `FiberDirectIntegralL2.norm_sq_mk`, `FiberDirectIntegralL2.instCompleteSpace`,
  `FiberDirectIntegralL2.restrictCLM`, `FiberDirectIntegralL2.restrictCLM_mk`,
  `FiberDirectIntegralL2.norm_restrictCLM_le`, `FiberDirectIntegralL2.inner_restrictCLM_mk`,
  `FiberDirectIntegralL2.adjoint_restrictCLM`,
  `IsBoundedMeasurableFiberOp`, `decomposableFiberOp`, `decomposableFiberOp_mk`,
  `norm_decomposableFiberOp_le`.

## References

* Hafida Massit, Mohamed Rossafi, Choonkil Park, *Weaving continuous generalized frames for
  operators*, arXiv:2401.00969 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace InnerProductSpace

universe u v

/-! ### Dependent fiber truncation and Dixmier measurable Hilbert fields -/

section FiberTrunc

variable {A : Type u} {K : A → Type v} [∀ ς, Zero (K ς)]

/-- Dependent indicator truncation of a fiber section `s` onto a subset `J : Set A`. -/
noncomputable def fiberTrunc (J : Set A) (s : ∀ ς : A, K ς) (ς : A) : K ς :=
  @ite _ (ς ∈ J) (Classical.propDecidable _) (s ς) 0

/-- Definitional equation for `InnerProductSpace.fiberTrunc`. -/
theorem fiberTrunc_def (J : Set A) (s : ∀ ς : A, K ς) (ς : A) :
    fiberTrunc J s ς = @ite _ (ς ∈ J) (Classical.propDecidable _) (s ς) 0 := rfl

@[simp]
theorem fiberTrunc_of_mem {J : Set A} {s : ∀ ς : A, K ς} {ς : A} (hς : ς ∈ J) :
    fiberTrunc J s ς = s ς := by
  classical
  simp [fiberTrunc, hς]

@[simp]
theorem fiberTrunc_of_notMem {J : Set A} {s : ∀ ς : A, K ς} {ς : A} (hς : ς ∉ J) :
    fiberTrunc J s ς = 0 := by
  classical
  simp [fiberTrunc, hς]

end FiberTrunc

section MeasurableFiberField

variable (𝕜 : Type*) [RCLike 𝕜]
variable {A : Type u} [MeasurableSpace A] {K : A → Type v}
  [∀ ς, NormedAddCommGroup (K ς)] [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- A sequence `e : ℕ → ∀ ς : A, K ς` of fiberwise sections is a **measurable fiber sequence**
(Dixmier fundamental sequence) over `𝕜` when `{e n ς | n : ℕ}` has dense `𝕜`-linear span in every
fiber `K ς` and every pairwise inner product `ς ↦ ⟪e m ς, e n ς⟫_𝕜` is measurable. -/
def IsMeasurableFiberSeq (e : ℕ → ∀ ς : A, K ς) : Prop :=
  (∀ ς : A, Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ e n ς) : Set (K ς))) ∧
    ∀ m n : ℕ, Measurable fun ς : A ↦ ⟪e m ς, e n ς⟫_𝕜

/-- Definitional equation for `InnerProductSpace.IsMeasurableFiberSeq`. -/
theorem isMeasurableFiberSeq_def (e : ℕ → ∀ ς : A, K ς) :
    IsMeasurableFiberSeq 𝕜 e =
      ((∀ ς : A, Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ e n ς) : Set (K ς))) ∧
        ∀ m n : ℕ, Measurable fun ς : A ↦ ⟪e m ς, e n ς⟫_𝕜) := rfl

/-- Characterization of `InnerProductSpace.IsMeasurableFiberSeq`. -/
theorem isMeasurableFiberSeq_iff (e : ℕ → ∀ ς : A, K ς) :
    IsMeasurableFiberSeq 𝕜 e ↔
      (∀ ς : A, Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ e n ς) : Set (K ς))) ∧
        ∀ m n : ℕ, Measurable fun ς : A ↦ ⟪e m ς, e n ς⟫_𝕜 := Iff.rfl

/-- A section `s : ∀ ς : A, K ς` is **a.e.-measurable** with respect to `(e, μ)` when
`ς ↦ ⟪e n ς, s ς⟫_𝕜` is `AEStronglyMeasurable` for every `n : ℕ`. -/
def IsAEMeasurableFiberSection (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) : Prop :=
  ∀ n : ℕ, AEStronglyMeasurable (fun ς : A ↦ ⟪e n ς, s ς⟫_𝕜) μ

/-- Definitional equation for `InnerProductSpace.IsAEMeasurableFiberSection`. -/
theorem isAEMeasurableFiberSection_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) :
    IsAEMeasurableFiberSection 𝕜 e μ s =
      ∀ n : ℕ, AEStronglyMeasurable (fun ς : A ↦ ⟪e n ς, s ς⟫_𝕜) μ := rfl

/-- Characterization of `InnerProductSpace.IsAEMeasurableFiberSection`. -/
theorem isAEMeasurableFiberSection_iff (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) :
    IsAEMeasurableFiberSection 𝕜 e μ s ↔
      ∀ n : ℕ, AEStronglyMeasurable (fun ς : A ↦ ⟪e n ς, s ς⟫_𝕜) μ := Iff.rfl

variable {𝕜}

/-- The identically zero section is a.e.-measurable with respect to any `(e, μ)`. -/
theorem isAEMeasurableFiberSection_zero (e : ℕ → ∀ ς : A, K ς) (μ : Measure A) :
    IsAEMeasurableFiberSection 𝕜 e μ (0 : ∀ ς : A, K ς) := fun _ ↦ by
  simpa only [Pi.zero_apply, inner_zero_right] using aestronglyMeasurable_const

/-- Pointwise sum of two a.e.-measurable sections is a.e.-measurable. -/
theorem IsAEMeasurableFiberSection.add {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s₁ s₂ : ∀ ς : A, K ς} (hs₁ : IsAEMeasurableFiberSection 𝕜 e μ s₁)
    (hs₂ : IsAEMeasurableFiberSection 𝕜 e μ s₂) :
    IsAEMeasurableFiberSection 𝕜 e μ (s₁ + s₂) := fun n ↦ by
  simpa only [Pi.add_def, inner_add_right] using (hs₁ n).add (hs₂ n)

/-- Pointwise negation of an a.e.-measurable section is a.e.-measurable. -/
theorem IsAEMeasurableFiberSection.neg {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsAEMeasurableFiberSection 𝕜 e μ s) :
    IsAEMeasurableFiberSection 𝕜 e μ (-s) := fun n ↦ by
  simpa only [Pi.neg_def, inner_neg_right] using (hs n).neg

/-- Pointwise difference of two a.e.-measurable sections is a.e.-measurable. -/
theorem IsAEMeasurableFiberSection.sub {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s₁ s₂ : ∀ ς : A, K ς} (hs₁ : IsAEMeasurableFiberSection 𝕜 e μ s₁)
    (hs₂ : IsAEMeasurableFiberSection 𝕜 e μ s₂) :
    IsAEMeasurableFiberSection 𝕜 e μ (s₁ - s₂) := fun n ↦ by
  simpa only [Pi.sub_def, inner_sub_right] using (hs₁ n).sub (hs₂ n)

/-- Pointwise multiplication of an a.e.-measurable section by a measurable scalar function is
a.e.-measurable. -/
theorem IsAEMeasurableFiberSection.smul {e : ℕ → ∀ ς : A, K ς} {μ : Measure A} {φ : A → 𝕜}
    {s : ∀ ς : A, K ς} (hφ : AEStronglyMeasurable φ μ)
    (hs : IsAEMeasurableFiberSection 𝕜 e μ s) :
    IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ φ ς • s ς) := fun n ↦ by
  simpa only [Pi.mul_def, inner_smul_right] using hφ.mul (hs n)

/-- A section almost everywhere equal to an a.e.-measurable section is a.e.-measurable. -/
theorem IsAEMeasurableFiberSection.congr {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s t : ∀ ς : A, K ς} (hs : IsAEMeasurableFiberSection 𝕜 e μ s) (h : ∀ᵐ ς ∂μ, s ς = t ς) :
    IsAEMeasurableFiberSection 𝕜 e μ t := fun n ↦
  (hs n).congr (h.mono fun _ hx ↦ by simp only [hx])

/-- Indicator truncation onto a measurable subset via `fiberTrunc` preserves a.e.-measurability. -/
theorem IsAEMeasurableFiberSection.fiberTrunc {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsAEMeasurableFiberSection 𝕜 e μ s) {J : Set A}
    (hJ : MeasurableSet J) :
    IsAEMeasurableFiberSection 𝕜 e μ (_root_.InnerProductSpace.fiberTrunc J s) := fun n ↦ by
  have heq : (fun ς : A ↦ ⟪e n ς, _root_.InnerProductSpace.fiberTrunc J s ς⟫_𝕜) =
      J.indicator (fun ς ↦ ⟪e n ς, s ς⟫_𝕜) := by
    ext ς
    by_cases hς : ς ∈ J <;> simp [hς]
  rw [heq]
  exact (hs n).indicator hJ

/-- Monotonicity of a.e.-measurable sections with respect to the measure. -/
theorem IsAEMeasurableFiberSection.mono_measure {e : ℕ → ∀ ς : A, K ς} {μ ν : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsAEMeasurableFiberSection 𝕜 e μ s) (hνμ : ν ≤ μ) :
    IsAEMeasurableFiberSection 𝕜 e ν s := fun n ↦ (hs n).mono_measure hνμ

/-- Restriction of an a.e.-measurable section to a subset `J`. -/
theorem IsAEMeasurableFiberSection.restrict {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsAEMeasurableFiberSection 𝕜 e μ s) (J : Set A) :
    IsAEMeasurableFiberSection 𝕜 e (μ.restrict J) s :=
  hs.mono_measure Measure.restrict_le_self

/-- Every member `e m` of a measurable fiber sequence `e` is an a.e.-measurable section. -/
theorem IsMeasurableFiberSeq.isAEMeasurableFiberSection_apply {e : ℕ → ∀ ς : A, K ς}
    (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (m : ℕ) :
    IsAEMeasurableFiberSection 𝕜 e μ (e m) :=
  fun n ↦ (he.2 n m).aestronglyMeasurable

private lemma aestronglyMeasurable_inv_ofReal {μ : Measure A} {f : A → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ς : A ↦ ((f ς : 𝕜))⁻¹) μ := by
  have heq : (fun ς : A ↦ ((f ς : 𝕜))⁻¹) = fun ς : A ↦ (((f ς)⁻¹ : ℝ) : 𝕜) := by
    ext ς
    exact (map_inv₀ (algebraMap ℝ 𝕜) (f ς)).symm
  rw [heq]
  exact RCLike.continuous_ofReal.comp_aestronglyMeasurable hf.aemeasurable.inv.aestronglyMeasurable

private lemma gramSchmidt_aestronglyMeasurable_inner_right {e : ℕ → ∀ ς : A, K ς}
    {μ : Measure A} (he : IsMeasurableFiberSeq 𝕜 e) (n : ℕ) :
    ∀ ⦃s : ∀ ς : A, K ς⦄, IsAEMeasurableFiberSection 𝕜 e μ s →
      AEStronglyMeasurable (fun ς : A ↦ ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) n, s ς⟫_𝕜) μ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff (i : ℕ) (hi : i < n) :
        AEStronglyMeasurable (fun ς : A ↦
          ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, e n ς⟫_𝕜 /
            (‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ : 𝕜) ^ 2) μ := by
      have hui : IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ gramSchmidt 𝕜 (fun k ↦ e k ς) i) :=
        fun m ↦ by
          simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
            continuous_star.comp_aestronglyMeasurable
              (ih i hi (he.isAEMeasurableFiberSection_apply μ m))
      have hden_real : AEStronglyMeasurable
          (fun ς : A ↦ ‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ ^ 2) μ := by
        have heq_r : (fun ς : A ↦ ‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ ^ 2) =
            fun ς : A ↦ RCLike.re
              ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, gramSchmidt 𝕜 (fun k ↦ e k ς) i⟫_𝕜 := by
          ext ς
          exact (@inner_self_eq_norm_sq 𝕜 (K ς) _ _ _ _).symm
        rw [heq_r]
        exact RCLike.continuous_re.comp_aestronglyMeasurable (ih i hi hui)
      have hdiv :
          (fun ς : A ↦ ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, e n ς⟫_𝕜 /
            (‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ : 𝕜) ^ 2) =
            ((fun ς : A ↦ ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, e n ς⟫_𝕜) *
              fun ς : A ↦ (((‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ ^ 2 : ℝ) : 𝕜))⁻¹) := by
        ext ς
        rw [Pi.mul_apply, div_eq_mul_inv, RCLike.ofReal_pow]
      rw [hdiv]
      exact (ih i hi (he.isAEMeasurableFiberSection_apply μ n)).mul
        (aestronglyMeasurable_inv_ofReal hden_real)
    intro s hs
    have hgs (ς : A) := eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 (fun k ↦ e k ς) n).symm
    have hsum : AEStronglyMeasurable (fun ς : A ↦ ∑ i ∈ Finset.Iio n,
        starRingEnd 𝕜
          (⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, e n ς⟫_𝕜 /
            (‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ : 𝕜) ^ 2) *
          ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, s ς⟫_𝕜) μ :=
      Finset.aestronglyMeasurable_fun_sum (Finset.Iio n) fun i hi ↦ by
        have hi' := Finset.mem_Iio.mp hi
        simpa only [Pi.mul_def, Function.comp_def, RCLike.star_def] using
          (continuous_star.comp_aestronglyMeasurable (hcoeff i hi')).mul (ih i hi' hs)
    have hfun :
        (fun ς : A ↦ ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) n, s ς⟫_𝕜) =
          ((fun ς : A ↦ ⟪e n ς, s ς⟫_𝕜) - fun ς : A ↦ ∑ i ∈ Finset.Iio n,
            starRingEnd 𝕜
              (⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, e n ς⟫_𝕜 /
                (‖gramSchmidt 𝕜 (fun k ↦ e k ς) i‖ : 𝕜) ^ 2) *
              ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) i, s ς⟫_𝕜) := by
      ext ς; rw [Pi.sub_apply, hgs ς, inner_sub_left, sum_inner]
      simp only [inner_smul_left]
    rw [hfun]; exact (hs n).sub hsum

private lemma gramSchmidtNormed_aestronglyMeasurable_inner_right {e : ℕ → ∀ ς : A, K ς}
    {μ : Measure A} (he : IsMeasurableFiberSeq 𝕜 e) (n : ℕ) {s : ∀ ς : A, K ς}
    (hs : IsAEMeasurableFiberSection 𝕜 e μ s) :
    AEStronglyMeasurable (fun ς : A ↦ ⟪gramSchmidtNormed 𝕜 (fun k ↦ e k ς) n, s ς⟫_𝕜) μ := by
  have hu : IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ gramSchmidt 𝕜 (fun k ↦ e k ς) n) :=
    fun m ↦ by
      simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using
        continuous_star.comp_aestronglyMeasurable
          (gramSchmidt_aestronglyMeasurable_inner_right he n
            (he.isAEMeasurableFiberSection_apply μ m))
  have hnorm : AEStronglyMeasurable (fun ς : A ↦ ‖gramSchmidt 𝕜 (fun k ↦ e k ς) n‖) μ := by
    have hsq : (fun ς : A ↦ ‖gramSchmidt 𝕜 (fun k ↦ e k ς) n‖) =
        fun ς : A ↦ Real.sqrt ‖⟪gramSchmidt 𝕜 (fun k ↦ e k ς) n,
          gramSchmidt 𝕜 (fun k ↦ e k ς) n⟫_𝕜‖ := by
      ext ς
      simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (gramSchmidt_aestronglyMeasurable_inner_right he n hu).norm
  have hfun :
      (fun ς : A ↦ ⟪gramSchmidtNormed 𝕜 (fun k ↦ e k ς) n, s ς⟫_𝕜) =
        ((fun ς : A ↦ ((‖gramSchmidt 𝕜 (fun k ↦ e k ς) n‖ : ℝ) : 𝕜)⁻¹) *
          fun ς : A ↦ ⟪gramSchmidt 𝕜 (fun k ↦ e k ς) n, s ς⟫_𝕜) := by
    ext ς
    rw [Pi.mul_apply, gramSchmidtNormed, inner_smul_left, map_inv₀, RCLike.conj_ofReal]
  rw [hfun]
  exact (aestronglyMeasurable_inv_ofReal hnorm).mul
    (gramSchmidt_aestronglyMeasurable_inner_right he n hs)

private lemma tendsto_gramSchmidtNormed_partialSum_fiber {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {f : ℕ → E}
    (hdense : Dense (Submodule.span 𝕜 (Set.range f) : Set E)) (v : E) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ⟪gramSchmidtNormed 𝕜 f k, v⟫_𝕜 • gramSchmidtNormed 𝕜 f k) atTop (𝓝 v) := by
  let w : ℕ → E := gramSchmidtNormed 𝕜 f
  let P : ℕ → E := fun N ↦ ∑ k ∈ Finset.range N, ⟪w k, v⟫_𝕜 • w k
  have horth_w {i j : ℕ} (hij : i ≠ j) : ⟪w i, w j⟫_𝕜 = 0 := by
    simp only [w, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal 𝕜 f hij, mul_zero]
  have horth_res (N j : ℕ) (hj : j < N) : ⟪v - P N, w j⟫_𝕜 = 0 := by
    by_cases hwj : w j = 0
    · simp [hwj]
    · have hself : ⟪w j, w j⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, gramSchmidtNormed_unit_length' hwj,
          RCLike.ofReal_one, one_pow]
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ k ∈ Finset.range N, ⟪⟪w k, v⟫_𝕜 • w k, w j⟫_𝕜) = ⟪v, w j⟫_𝕜 := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, hself, mul_one, inner_conj_symm]
        · intro k _ hkj; rw [inner_smul_left, horth_w hkj, mul_zero]
        · intro hjmem; exact absurd (Finset.mem_range.mpr hj) hjmem
      rw [hsum, sub_self]
  have hP_mem (N : ℕ) : P N ∈ Submodule.span 𝕜 (w '' Set.Iio N) :=
    Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_range.mp hk, rfl⟩)
  have hspan_eq (N : ℕ) :
      Submodule.span 𝕜 (w '' Set.Iio N) = Submodule.span 𝕜 (f '' Set.Iio N) :=
    (span_gramSchmidtNormed f (Set.Iio N)).trans (span_gramSchmidt_Iio 𝕜 f N)
  have hbest (N : ℕ) {z : E} (hz : z ∈ Submodule.span 𝕜 (f '' Set.Iio N)) :
      ‖v - P N‖ ≤ ‖v - z‖ := by
    have hPz : P N - z ∈ Submodule.span 𝕜 (w '' Set.Iio N) :=
      Submodule.sub_mem _ (hP_mem N) (hspan_eq N ▸ hz)
    have horth_Pz : ⟪v - P N, P N - z⟫_𝕜 = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪v - P N, y⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hPz
      · rintro _ ⟨j, hj, rfl⟩; exact horth_res N j hj
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hpyth : ‖v - z‖ ^ 2 = ‖v - P N‖ ^ 2 + ‖P N - z‖ ^ 2 := by
      rw [show v - z = (v - P N) + (P N - z) from (sub_add_sub_cancel v (P N) z).symm,
        sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_Pz]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P N - z‖]) (norm_nonneg _)
  have hrange_sub :
      Submodule.span 𝕜 (Set.range f) ≤ ⨆ N : ℕ, Submodule.span 𝕜 (f '' Set.Iio N) := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)
  have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ Submodule.span 𝕜 (f '' Set.Iio N)) := fun i j ↦
    ⟨max i j, Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_left i j))),
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_right i j)))⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz_ball, hz_span⟩ := Metric.dense_iff.mp hdense v ε hε
  obtain ⟨N₀, hzN₀⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp (hrange_sub hz_span)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz_ball
  rw [dist_comm, dist_eq_norm]
  exact (hbest N (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hN)) hzN₀)).trans_lt
    hz_ball

/-- Pointwise Parseval convergence of normalized Gram–Schmidt partial sums for any measurable
fiber sequence `e` over `𝕜`. -/
theorem IsMeasurableFiberSeq.tendsto_sum_gramSchmidtNormed_inner
    {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    (s₁ s₂ : ∀ ς : A, K ς) (ς : A) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      starRingEnd 𝕜 ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₁ ς⟫_𝕜 *
        ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₂ ς⟫_𝕜)
      atTop (𝓝 ⟪s₁ ς, s₂ ς⟫_𝕜) := by
  have hP := tendsto_gramSchmidtNormed_partialSum_fiber (he.1 ς) (s₁ ς)
  have hinner :=
    (Continuous.inner (𝕜 := 𝕜) continuous_id (@continuous_const (K ς) _ _ _ (s₂ ς))).tendsto
      (s₁ ς)
  have hF_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      starRingEnd 𝕜 ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₁ ς⟫_𝕜 *
        ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₂ ς⟫_𝕜) =
      fun N : ℕ ↦ ⟪∑ k ∈ Finset.range N,
        ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₁ ς⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₂ ς⟫_𝕜 := by
    ext N; simp only [sum_inner, inner_smul_left]
  rw [hF_eq]; simpa only [Function.comp_def, id_eq] using hinner.comp hP

/-- **Dixmier's Inner-Product A.E.-Measurability Theorem**: if `e` is a measurable fiber
sequence and `s₁, s₂` are a.e.-measurable sections, then `ς ↦ ⟪s₁ ς, s₂ ς⟫_𝕜` is
`AEStronglyMeasurable`. -/
theorem IsMeasurableFiberSeq.aestronglyMeasurable_inner {e : ℕ → ∀ ς : A, K ς}
    {μ : Measure A} (he : IsMeasurableFiberSeq 𝕜 e) {s₁ s₂ : ∀ ς : A, K ς}
    (hs₁ : IsAEMeasurableFiberSection 𝕜 e μ s₁) (hs₂ : IsAEMeasurableFiberSection 𝕜 e μ s₂) :
    AEStronglyMeasurable (fun ς : A ↦ ⟪s₁ ς, s₂ ς⟫_𝕜) μ := by
  let F : ℕ → A → 𝕜 := fun N ς ↦ ∑ k ∈ Finset.range N,
    starRingEnd 𝕜 ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₁ ς⟫_𝕜 *
      ⟪gramSchmidtNormed 𝕜 (fun j ↦ e j ς) k, s₂ ς⟫_𝕜
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ by
      simpa only [Pi.mul_def, Function.comp_def, RCLike.star_def] using
        (continuous_star.comp_aestronglyMeasurable
          (gramSchmidtNormed_aestronglyMeasurable_inner_right he k hs₁)).mul
          (gramSchmidtNormed_aestronglyMeasurable_inner_right he k hs₂)
  exact aestronglyMeasurable_of_tendsto_ae atTop hF_meas
    (Eventually.of_forall (he.tendsto_sum_gramSchmidtNormed_inner s₁ s₂))

/-- The fiberwise norm `ς ↦ ‖s ς‖` of an a.e.-measurable section is `AEStronglyMeasurable`. -/
theorem IsMeasurableFiberSeq.aestronglyMeasurable_norm {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s : ∀ ς : A, K ς}
    (hs : IsAEMeasurableFiberSection 𝕜 e μ s) :
    AEStronglyMeasurable (fun ς : A ↦ ‖s ς‖) μ := by
  have hfun : (fun ς : A ↦ ‖s ς‖) = fun ς : A ↦ Real.sqrt ‖⟪s ς, s ς⟫_𝕜‖ := by
    ext ς
    simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]; exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (he.aestronglyMeasurable_inner hs hs).norm

/-- The squared fiberwise norm `ς ↦ ‖s ς‖ ^ 2` of an a.e.-measurable section is
`AEStronglyMeasurable`. -/
theorem IsMeasurableFiberSeq.aestronglyMeasurable_norm_sq {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s : ∀ ς : A, K ς}
    (hs : IsAEMeasurableFiberSection 𝕜 e μ s) :
    AEStronglyMeasurable (fun ς : A ↦ ‖s ς‖ ^ 2) μ :=
  (he.aestronglyMeasurable_norm hs).pow 2

end MeasurableFiberField

/-! ### Constant separable fibers, product interleaving, and negative witnesses -/

section ConstantAndProd

variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [MeasurableSpace A]

/-- On the constant bundle `A × 𝕜`, the constant unit sequence `(n, ς) ↦ 1` is a measurable
fiber sequence. -/
theorem isMeasurableFiberSeq_const_field :
    IsMeasurableFiberSeq 𝕜 (fun (_ : ℕ) (_ : A) ↦ (1 : 𝕜)) := by
  refine ⟨fun _ z ↦ subset_closure ?_, fun _ _ ↦ measurable_const⟩
  change z ∈ Submodule.span 𝕜 (Set.range fun _ : ℕ ↦ (1 : 𝕜))
  rw [show z = z • (1 : 𝕜) from (mul_one z).symm]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨0, rfl⟩)

/-- Every separable inner product space `K₀` over `𝕜` admits a countable constant measurable fiber
sequence `fun n _ ↦ d n` on `A`. -/
theorem exists_isMeasurableFiberSeq_const (K₀ : Type v) [NormedAddCommGroup K₀]
    [InnerProductSpace 𝕜 K₀] [TopologicalSpace.SeparableSpace K₀] :
    ∃ d : ℕ → K₀, IsMeasurableFiberSeq 𝕜 (fun n (_ : A) ↦ d n) := by
  have : Nonempty K₀ := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K₀
  exact ⟨d, fun _ ↦ Dense.mono Submodule.subset_span hd, fun _ _ ↦ measurable_const⟩

/-- For a constant separable fiber `K₀` and a measurable fiber sequence `fun n _ ↦ d n`, a
function `s : A → K₀` is an a.e.-measurable fiber section if and only if it is
`AEStronglyMeasurable`. -/
theorem isAEMeasurableFiberSection_const_iff {K₀ : Type v} [NormedAddCommGroup K₀]
    [InnerProductSpace 𝕜 K₀] {μ : Measure A} {d : ℕ → K₀}
    (hd : IsMeasurableFiberSeq 𝕜 (fun n (_ : A) ↦ d n)) {s : A → K₀} :
    IsAEMeasurableFiberSection 𝕜 (fun n (_ : A) ↦ d n) μ s ↔ AEStronglyMeasurable s μ := by
  refine ⟨fun hs ↦ ?_, fun hs n ↦ (continuous_const.inner (𝕜 := 𝕜) continuous_id)
    |>.comp_aestronglyMeasurable hs⟩
  let w : ℕ → K₀ := gramSchmidtNormed 𝕜 d
  let F : ℕ → A → K₀ := fun N ς ↦ ∑ k ∈ Finset.range N, ⟪w k, s ς⟫_𝕜 • w k
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      (gramSchmidtNormed_aestronglyMeasurable_inner_right hd k hs).smul
        (aestronglyMeasurable_const (b := w k))
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas (Eventually.of_forall fun ς ↦ ?_)
  exact tendsto_gramSchmidtNormed_partialSum_fiber (hd.1 ς) (s ς)

/-- On the nontrivial base `Bool` with constant fiber `𝕜`, the identically zero sequence fails to
be a measurable fiber sequence. -/
theorem not_isMeasurableFiberSeq_zero :
    ¬ IsMeasurableFiberSeq 𝕜 (fun (_ : ℕ) (_ : Bool) ↦ (0 : 𝕜)) := by
  intro h
  have hspan : Submodule.span 𝕜 (Set.range fun _ : ℕ ↦ (0 : 𝕜)) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  have hbot : ((⊥ : Submodule 𝕜 𝕜) : Set 𝕜) = {0} := by ext z; exact Submodule.mem_bot 𝕜
  have hmem : (1 : 𝕜) ∈ closure ({(0 : 𝕜)} : Set 𝕜) := by
    simpa only [hspan, hbot] using h.1 true (1 : 𝕜)
  rw [closure_singleton] at hmem
  exact one_ne_zero hmem

section ProductBundle

variable {K₁ : A → Type*} {K₂ : A → Type*}
  [∀ ς, NormedAddCommGroup (K₁ ς)] [∀ ς, InnerProductSpace 𝕜 (K₁ ς)]
  [∀ ς, NormedAddCommGroup (K₂ ς)] [∀ ς, InnerProductSpace 𝕜 (K₂ ς)]

/-- Interleaving two fiber sequences `e₁` and `e₂` into `WithLp 2 (K₁ ς × K₂ ς)` via even and odd
indices. -/
def interleaveFiberSeq (e₁ : ℕ → ∀ ς : A, K₁ ς) (e₂ : ℕ → ∀ ς : A, K₂ ς) (n : ℕ) (ς : A) :
    WithLp 2 (K₁ ς × K₂ ς) :=
  if n % 2 = 0 then WithLp.toLp 2 (e₁ (n / 2) ς, 0)
  else WithLp.toLp 2 (0, e₂ (n / 2) ς)

omit [MeasurableSpace A] in
/-- Even-index evaluation of `InnerProductSpace.interleaveFiberSeq`. -/
@[simp]
theorem interleaveFiberSeq_even (e₁ : ℕ → ∀ ς : A, K₁ ς) (e₂ : ℕ → ∀ ς : A, K₂ ς)
    (k : ℕ) (ς : A) :
    interleaveFiberSeq e₁ e₂ (2 * k) ς = WithLp.toLp 2 (e₁ k ς, 0) := by
  simp [interleaveFiberSeq]

omit [MeasurableSpace A] in
/-- Odd-index evaluation of `InnerProductSpace.interleaveFiberSeq`. -/
@[simp]
theorem interleaveFiberSeq_odd (e₁ : ℕ → ∀ ς : A, K₁ ς) (e₂ : ℕ → ∀ ς : A, K₂ ς)
    (k : ℕ) (ς : A) :
    interleaveFiberSeq e₁ e₂ (2 * k + 1) ς = WithLp.toLp 2 (0, e₂ k ς) := by
  simp [interleaveFiberSeq, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]

/-- Interleaving two measurable fiber sequences produces a measurable fiber sequence on the
fiberwise `L²` product bundle `WithLp 2 (K₁ ς × K₂ ς)`. -/
theorem IsMeasurableFiberSeq.prod {e₁ : ℕ → ∀ ς : A, K₁ ς} {e₂ : ℕ → ∀ ς : A, K₂ ς}
    (he₁ : IsMeasurableFiberSeq 𝕜 e₁) (he₂ : IsMeasurableFiberSeq 𝕜 e₂) :
    IsMeasurableFiberSeq 𝕜 (interleaveFiberSeq e₁ e₂) := by
  refine ⟨fun ς x ↦ ?_, fun m n ↦ ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := Metric.mem_closure_iff.mp (he₁.1 ς x.fst) (ε / 2) hε2
    obtain ⟨y₂, hy₂_mem, hy₂_dist⟩ := Metric.mem_closure_iff.mp (he₂.1 ς x.snd) (ε / 2) hε2
    let inl : K₁ ς →ₗ[𝕜] WithLp 2 (K₁ ς × K₂ ς) :=
      { toFun := fun u ↦ WithLp.toLp 2 (u, 0)
        map_add' := fun u v ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp
        map_smul' := fun c u ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp }
    let inr : K₂ ς →ₗ[𝕜] WithLp 2 (K₁ ς × K₂ ς) :=
      { toFun := fun v ↦ WithLp.toLp 2 (0, v)
        map_add' := fun u v ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp
        map_smul' := fun c u ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp }
    have hy₁_span : inl y₁ ∈ Submodule.span 𝕜
        (Set.range fun n : ℕ ↦ interleaveFiberSeq e₁ e₂ n ς) := by
      have hmem : inl y₁ ∈ Submodule.map inl (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e₁ k ς)) :=
        Submodule.mem_map_of_mem hy₁_mem
      rw [Submodule.map_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨2 * k, interleaveFiberSeq_even e₁ e₂ k ς⟩
    have hy₂_span : inr y₂ ∈ Submodule.span 𝕜
        (Set.range fun n : ℕ ↦ interleaveFiberSeq e₁ e₂ n ς) := by
      have hmem : inr y₂ ∈ Submodule.map inr (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e₂ k ς)) :=
        Submodule.mem_map_of_mem hy₂_mem
      rw [Submodule.map_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨2 * k + 1, interleaveFiberSeq_odd e₁ e₂ k ς⟩
    refine ⟨inl y₁ + inr y₂, Submodule.add_mem _ hy₁_span hy₂_span, ?_⟩
    have hdiff : x - (inl y₁ + inr y₂) = WithLp.toLp 2 (x.fst - y₁, x.snd - y₂) := by
      apply WithLp.ofLp_injective
      apply Prod.ext <;> simp [inl, inr]
    rw [dist_eq_norm, hdiff]
    have hnorm_sq : ‖WithLp.toLp 2 (x.fst - y₁, x.snd - y₂)‖ ^ 2 =
        ‖x.fst - y₁‖ ^ 2 + ‖x.snd - y₂‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    have h1 : ‖x.fst - y₁‖ < ε / 2 := by simpa [dist_eq_norm] using hy₁_dist
    have h2 : ‖x.snd - y₂‖ < ε / 2 := by simpa [dist_eq_norm] using hy₂_dist
    have hle : ‖WithLp.toLp 2 (x.fst - y₁, x.snd - y₂)‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq]
      nlinarith [norm_nonneg (x.fst - y₁), norm_nonneg (x.snd - y₂)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hle
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' n with ⟨l, rfl | rfl⟩
    · simp only [interleaveFiberSeq_even, WithLp.prod_inner_apply, inner_zero_left, add_zero]
      exact he₁.2 k l
    · simp only [interleaveFiberSeq_even, interleaveFiberSeq_odd, WithLp.prod_inner_apply,
        inner_zero_right, inner_zero_left, add_zero]
      exact measurable_const
    · simp only [interleaveFiberSeq_odd, interleaveFiberSeq_even, WithLp.prod_inner_apply,
        inner_zero_left, inner_zero_right, add_zero]
      exact measurable_const
    · simp only [interleaveFiberSeq_odd, WithLp.prod_inner_apply, inner_zero_left, zero_add]
      exact he₂.2 k l

/-- A section of `WithLp 2 (K₁ ς × K₂ ς)` is a.e.-measurable with respect to `interleaveFiberSeq`
if and only if both components are a.e.-measurable. -/
theorem isAEMeasurableFiberSection_interleave_iff {e₁ : ℕ → ∀ ς : A, K₁ ς}
    {e₂ : ℕ → ∀ ς : A, K₂ ς} {μ : Measure A} {s : ∀ ς : A, WithLp 2 (K₁ ς × K₂ ς)} :
    IsAEMeasurableFiberSection 𝕜 (interleaveFiberSeq e₁ e₂) μ s ↔
      IsAEMeasurableFiberSection 𝕜 e₁ μ (fun ς ↦ (s ς).fst) ∧
        IsAEMeasurableFiberSection 𝕜 e₂ μ (fun ς ↦ (s ς).snd) := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨h₁, h₂⟩ n ↦ ?_⟩
  · convert h (2 * k) using 1
    ext ς
    simp only [interleaveFiberSeq_even, WithLp.prod_inner_apply, inner_zero_left, add_zero]
    rfl
  · convert h (2 * k + 1) using 1
    ext ς
    simp only [interleaveFiberSeq_odd, WithLp.prod_inner_apply, inner_zero_left, zero_add]
    rfl
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · convert h₁ k using 1
      ext ς
      simp only [interleaveFiberSeq_even, WithLp.prod_inner_apply, inner_zero_left, add_zero]
      rfl
    · convert h₂ k using 1
      ext ς
      simp only [interleaveFiberSeq_odd, WithLp.prod_inner_apply, inner_zero_left, zero_add]
      rfl

end ProductBundle

end ConstantAndProd

/-! ### Square-integrable sections and direct-integral $L^2$ Hilbert space -/

section DirectIntegralSpace

variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [MeasurableSpace A] {K : A → Type v}
  [∀ ς, NormedAddCommGroup (K ς)] [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- A section `s : ∀ ς : A, K ς` is **square-integrable** with respect to `(e, μ)` when `s` is
`e`-a.e.-measurable and `ς ↦ ‖s ς‖ ^ 2` is `μ`-integrable. -/
def IsSquareIntegrableFiberSection (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) : Prop :=
  IsAEMeasurableFiberSection 𝕜 e μ s ∧ Integrable (fun ς : A ↦ ‖s ς‖ ^ 2) μ

/-- Definitional equation for `InnerProductSpace.IsSquareIntegrableFiberSection`. -/
theorem isSquareIntegrableFiberSection_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s =
      (IsAEMeasurableFiberSection 𝕜 e μ s ∧ Integrable (fun ς : A ↦ ‖s ς‖ ^ 2) μ) := rfl

/-- Characterization of `InnerProductSpace.IsSquareIntegrableFiberSection`. -/
theorem isSquareIntegrableFiberSection_iff (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s : ∀ ς : A, K ς) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s ↔
      IsAEMeasurableFiberSection 𝕜 e μ s ∧ Integrable (fun ς : A ↦ ‖s ς‖ ^ 2) μ := Iff.rfl

/-- The identically zero section is square-integrable for any `(e, μ)`. -/
theorem isSquareIntegrableFiberSection_zero (e : ℕ → ∀ ς : A, K ς) (μ : Measure A) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (0 : ∀ ς : A, K ς) :=
  ⟨isAEMeasurableFiberSection_zero e μ, by simp⟩

/-- Pointwise negation preserves square-integrability of sections. -/
theorem IsSquareIntegrableFiberSection.neg {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (-s) :=
  ⟨hs.1.neg, by simpa only [Pi.neg_apply, norm_neg] using hs.2⟩

/-- Scalar multiplication preserves square-integrability of sections. -/
theorem IsSquareIntegrableFiberSection.smul {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (c : 𝕜) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (c • s) := by
  refine ⟨hs.1.smul aestronglyMeasurable_const, ?_⟩
  have hfun : (fun ς : A ↦ ‖(c • s) ς‖ ^ 2) = fun ς : A ↦ ‖c‖ ^ 2 * ‖s ς‖ ^ 2 := by
    ext ς; rw [Pi.smul_apply, norm_smul, mul_pow]
  rw [hfun]; exact hs.2.const_mul (‖c‖ ^ 2)

/-- Under a measurable fiber sequence `e`, the pointwise sum of two square-integrable sections is
square-integrable. -/
theorem IsSquareIntegrableFiberSection.add {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s₁ s₂ : ∀ ς : A, K ς}
    (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (s₁ + s₂) := by
  have hm := hs₁.1.add hs₂.1
  refine ⟨hm, ((hs₁.2.add hs₂.2).const_mul 2).mono'
    (he.aestronglyMeasurable_norm_sq hm) (Eventually.of_forall fun ς ↦ ?_)⟩
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (s₁ ς) (s₂ ς)) 2
  linarith [sq_nonneg (‖s₁ ς‖ - ‖s₂ ς‖)]

/-- Under a measurable fiber sequence `e`, the pointwise difference of two square-integrable
sections is square-integrable. -/
theorem IsSquareIntegrableFiberSection.sub {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s₁ s₂ : ∀ ς : A, K ς}
    (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (s₁ - s₂) :=
  sub_eq_add_neg s₁ s₂ ▸ hs₁.add he hs₂.neg

/-- Indicator truncation onto a measurable subset preserves square-integrability. -/
theorem IsSquareIntegrableFiberSection.fiberTrunc {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s : ∀ ς : A, K ς}
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) {J : Set A} (hJ : MeasurableSet J) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (_root_.InnerProductSpace.fiberTrunc J s) := by
  have hm := hs.1.fiberTrunc hJ
  refine ⟨hm, hs.2.mono' (he.aestronglyMeasurable_norm_sq hm) (Eventually.of_forall fun ς ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hς : ς ∈ J <;> simp [hς]

/-- Monotonicity of square-integrable sections with respect to the measure. -/
theorem IsSquareIntegrableFiberSection.mono_measure {e : ℕ → ∀ ς : A, K ς} {μ ν : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (hνμ : ν ≤ μ) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e ν s :=
  ⟨hs.1.mono_measure hνμ, hs.2.mono_measure hνμ⟩

/-- Restriction of a square-integrable section to a subset `J`. -/
theorem IsSquareIntegrableFiberSection.restrict {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) (J : Set A) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e (μ.restrict J) s :=
  hs.mono_measure Measure.restrict_le_self

/-- A section almost everywhere equal to a square-integrable section is square-integrable. -/
theorem IsSquareIntegrableFiberSection.congr {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    {s t : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s)
    (h : ∀ᵐ ς ∂μ, s ς = t ς) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ t :=
  ⟨hs.1.congr h, hs.2.congr (h.mono fun _ hx ↦ by simp [hx])⟩

/-- **Pointwise Cauchy–Schwarz Integrability**: for square-integrable sections `s₁, s₂` over
`(e, μ)`, `ς ↦ ⟪s₁ ς, s₂ ς⟫_𝕜` is `μ`-integrable. -/
theorem IsMeasurableFiberSeq.integrable_inner {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {s₁ s₂ : ∀ ς : A, K ς}
    (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    Integrable (fun ς : A ↦ ⟪s₁ ς, s₂ ς⟫_𝕜) μ := by
  refine ((hs₁.2.add hs₂.2).const_mul (1 / 2 : ℝ)).mono'
    (he.aestronglyMeasurable_inner hs₁.1 hs₂.1) (Eventually.of_forall fun ς ↦ ?_)
  dsimp only [Pi.add_apply]
  linarith [norm_inner_le_norm (𝕜 := 𝕜) (s₁ ς) (s₂ ς), sq_nonneg (‖s₁ ς‖ - ‖s₂ ς‖)]

/-- Almost-everywhere equality `Setoid` on square-integrable measurable sections. -/
def fiberDirectIntegralSetoid (e : ℕ → ∀ ς : A, K ς) (μ : Measure A) :
    Setoid { s : ∀ ς : A, K ς // IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s } where
  r s₁ s₂ := ∀ᵐ ς ∂μ, s₁.val ς = s₂.val ς
  iseqv := ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl, fun h ↦ h.mono fun _ hx ↦ hx.symm,
    fun h₁ h₂ ↦ h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ hx₁.trans hx₂)⟩

/-- Definitional equation for the equivalence relation of `fiberDirectIntegralSetoid`. -/
theorem fiberDirectIntegralSetoid_rel_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (s₁ s₂ : { s : ∀ ς : A, K ς // IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s }) :
    (fiberDirectIntegralSetoid (𝕜 := 𝕜) e μ).r s₁ s₂ = (∀ᵐ ς ∂μ, s₁.val ς = s₂.val ς) := rfl

/-- **Direct-integral $L^2$ Hilbert space** `∫^⊕ K(ς) dμ(ς)` of square-integrable a.e.-measurable
sections modulo `μ`-almost-everywhere equality over `𝕜`. -/
def FiberDirectIntegralL2 {e : ℕ → ∀ ς : A, K ς} (_he : IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure A) : Type (max u v) :=
  Quotient (fiberDirectIntegralSetoid (𝕜 := 𝕜) e μ)

namespace FiberDirectIntegralL2

variable {e : ℕ → ∀ ς : A, K ς}

/-- Equivalence class in `FiberDirectIntegralL2 he μ` represented by a square-integrable
section `s`. -/
def mk (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (s : ∀ ς : A, K ς)
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) : FiberDirectIntegralL2 he μ :=
  Quotient.mk (fiberDirectIntegralSetoid (𝕜 := 𝕜) e μ) ⟨s, hs⟩

/-- Definitional equation for `FiberDirectIntegralL2.mk`. -/
theorem mk_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (s : ∀ ς : A, K ς)
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    mk he μ s hs = Quotient.mk (fiberDirectIntegralSetoid (𝕜 := 𝕜) e μ) ⟨s, hs⟩ := rfl

/-- Equivalence-class equality in `FiberDirectIntegralL2` is `μ`-almost-everywhere equality of
sections. -/
@[simp]
theorem mk_eq_mk_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A}
    {s₁ s₂ : ∀ ς : A, K ς} {hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁}
    {hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂} :
    mk he μ s₁ hs₁ = mk he μ s₂ hs₂ ↔ (∀ᵐ ς ∂μ, s₁ ς = s₂ ς) := Quotient.eq

/-- Zero element of `FiberDirectIntegralL2`. -/
instance instZero (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    Zero (FiberDirectIntegralL2 he μ) := ⟨mk he μ 0 (isSquareIntegrableFiberSection_zero e μ)⟩

/-- Pointwise addition on `FiberDirectIntegralL2`. -/
instance instAdd (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    Add (FiberDirectIntegralL2 he μ) where
  add := Quotient.lift₂ (fun s₁ s₂ ↦ mk he μ (s₁.val + s₂.val) (s₁.property.add he s₂.property))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ congrArg₂ (· + ·) hx₁ hx₂))

/-- Pointwise negation on `FiberDirectIntegralL2`. -/
instance instNeg (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    Neg (FiberDirectIntegralL2 he μ) where
  neg := Quotient.lift (fun s ↦ mk he μ (-s.val) s.property.neg)
    (fun _ _ h ↦ Quotient.sound <| h.mono fun _ hx ↦ congrArg Neg.neg hx)

/-- Pointwise subtraction on `FiberDirectIntegralL2`. -/
instance instSub (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    Sub (FiberDirectIntegralL2 he μ) where
  sub := Quotient.lift₂ (fun s₁ s₂ ↦ mk he μ (s₁.val - s₂.val) (s₁.property.sub he s₂.property))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ congrArg₂ (· - ·) hx₁ hx₂))

/-- Scalar multiplication by `𝕜` on `FiberDirectIntegralL2`. -/
instance instSMul (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    SMul 𝕜 (FiberDirectIntegralL2 he μ) where
  smul c := Quotient.lift (fun s ↦ mk he μ (c • s.val) (s.property.smul c))
    (fun _ _ h ↦ Quotient.sound <| h.mono fun _ hx ↦ congrArg (c • ·) hx)

/-- Additive commutative group structure on `FiberDirectIntegralL2`. -/
instance instAddCommGroup (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    AddCommGroup (FiberDirectIntegralL2 he μ) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_assoc _ _ _
  zero_add a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ zero_add _
  add_zero a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ neg_add_cancel _
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ sub_eq_add_neg _ _
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_comm _ _

/-- `𝕜`-vector-space structure on `FiberDirectIntegralL2`. -/
instance instModule (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    Module 𝕜 (FiberDirectIntegralL2 he μ) where
  one_smul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ one_smul 𝕜 _
  mul_smul c₁ c₂ a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ mul_smul c₁ c₂ _
  smul_zero c := Quotient.sound <| Eventually.of_forall fun _ ↦ smul_zero c
  smul_add c a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ smul_add c _ _
  add_smul c₁ c₂ a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ add_smul c₁ c₂ _
  zero_smul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound <| Eventually.of_forall fun _ ↦ zero_smul 𝕜 _

@[simp]
theorem mk_zero (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    mk he μ 0 (isSquareIntegrableFiberSection_zero e μ) = 0 := rfl

@[simp]
theorem mk_add (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s₁ s₂ : ∀ ς : A, K ς) (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    mk he μ s₁ hs₁ + mk he μ s₂ hs₂ = mk he μ (s₁ + s₂) (hs₁.add he hs₂) := rfl

@[simp]
theorem mk_neg (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s : ∀ ς : A, K ς) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    -mk he μ s hs = mk he μ (-s) hs.neg := rfl

@[simp]
theorem mk_sub (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s₁ s₂ : ∀ ς : A, K ς) (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    mk he μ s₁ hs₁ - mk he μ s₂ hs₂ = mk he μ (s₁ - s₂) (hs₁.sub he hs₂) := rfl

@[simp]
theorem mk_smul (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (c : 𝕜) (s : ∀ ς : A, K ς) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    c • mk he μ s hs = mk he μ (c • s) (hs.smul c) := rfl

private lemma re_integral_inner_self (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    RCLike.re (∫ ς, ⟪s ς, s ς⟫_𝕜 ∂μ) = ∫ ς, ‖s ς‖ ^ 2 ∂μ := by
  have hre := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm (he.integrable_inner hs hs)
  change RCLike.reCLM (∫ ς, ⟪s ς, s ς⟫_𝕜 ∂μ) = ∫ ς, ‖s ς‖ ^ 2 ∂μ
  rw [← hre, RCLike.reCLM_apply]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  exact @inner_self_eq_norm_sq 𝕜 (K ς) _ _ _ (s ς)

/-- `InnerProductSpace.Core` instance on `FiberDirectIntegralL2`. -/
noncomputable instance instInnerProductSpaceCore
    (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    InnerProductSpace.Core 𝕜 (FiberDirectIntegralL2 he μ) where
  inner := Quotient.lift₂ (fun s₁ s₂ ↦ ∫ ς, ⟪s₁.val ς, s₂.val ς⟫_𝕜 ∂μ)
    (fun _ _ _ _ h₁ h₂ ↦ integral_congr_ae <|
      h₁.mp (h₂.mono fun _ hx₂ hx₁ ↦ by dsimp only; rw [hx₁, hx₂]))
  conj_inner_symm a b := Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
    change starRingEnd 𝕜 (∫ ς, ⟪s₂.val ς, s₁.val ς⟫_𝕜 ∂μ) = ∫ ς, ⟪s₁.val ς, s₂.val ς⟫_𝕜 ∂μ
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun ς ↦ inner_conj_symm (s₁.val ς) (s₂.val ς))
  re_inner_nonneg a := Quotient.inductionOn a fun s ↦ by
    change 0 ≤ RCLike.re (∫ ς, ⟪s.val ς, s.val ς⟫_𝕜 ∂μ)
    rw [re_integral_inner_self he s.property]; exact integral_nonneg fun _ ↦ sq_nonneg _
  definite a ha := Quotient.inductionOn a (fun s hs ↦ by
    change ∫ ς, ⟪s.val ς, s.val ς⟫_𝕜 ∂μ = 0 at hs
    have hre0 : ∫ ς, ‖s.val ς‖ ^ 2 ∂μ = 0 := by
      rw [← re_integral_inner_self he s.property, hs, map_zero]
    have hae0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
        sq_nonneg _) s.property.2).mp hre0
    exact Quotient.sound (hae0.mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx))) ha
  add_left a b c := Quotient.inductionOn₃ a b c fun s₁ s₂ s₃ ↦ by
    change ∫ ς, ⟪s₁.val ς + s₂.val ς, s₃.val ς⟫_𝕜 ∂μ =
      (∫ ς, ⟪s₁.val ς, s₃.val ς⟫_𝕜 ∂μ) + ∫ ς, ⟪s₂.val ς, s₃.val ς⟫_𝕜 ∂μ
    simp_rw [inner_add_left]
    exact integral_add (he.integrable_inner s₁.property s₃.property)
      (he.integrable_inner s₂.property s₃.property)
  smul_left a b r := Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
    change ∫ ς, ⟪(r • s₁.val) ς, s₂.val ς⟫_𝕜 ∂μ = starRingEnd 𝕜 r * ∫ ς, ⟪s₁.val ς, s₂.val ς⟫_𝕜 ∂μ
    simp_rw [Pi.smul_apply, inner_smul_left, integral_const_mul]

/-- $L^2$ normed group structure on `FiberDirectIntegralL2`. -/
noncomputable instance instNormedAddCommGroup
    (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    NormedAddCommGroup (FiberDirectIntegralL2 he μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

/-- `𝕜`-inner-product space structure on `FiberDirectIntegralL2`. -/
noncomputable instance instInnerProductSpace
    (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    InnerProductSpace 𝕜 (FiberDirectIntegralL2 he μ) :=
  InnerProductSpace.ofCore _

/-- Inner product of two section classes in `FiberDirectIntegralL2`. -/
@[simp, grind =]
theorem inner_mk_mk (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s₁ s₂ : ∀ ς : A, K ς) (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    ⟪mk he μ s₁ hs₁, mk he μ s₂ hs₂⟫_𝕜 = ∫ ς, ⟪s₁ ς, s₂ ς⟫_𝕜 ∂μ := rfl

/-- Squared norm of a section class in `FiberDirectIntegralL2`. -/
@[grind =]
theorem norm_sq_mk (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s : ∀ ς : A, K ς) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    ‖mk he μ s hs‖ ^ 2 = ∫ ς, ‖s ς‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_mk_mk, re_integral_inner_self he hs]

/-- Norm of a section class in `FiberDirectIntegralL2`. -/
@[simp, grind =]
theorem norm_mk (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (s : ∀ ς : A, K ς) (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    ‖mk he μ s hs‖ = Real.sqrt (∫ ς, ‖s ς‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (mk he μ s hs)), norm_sq_mk he]

/-! #### Completeness of `FiberDirectIntegralL2` -/

private lemma eLpNorm_two_sq_eq_lintegral {μ : Measure A} {f : A → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ 2 = ∫⁻ ς, (‖f ς‖ₑ) ^ 2 ∂μ := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, eLpNorm'_eq_lintegral_eNorm, h2]
  have hpow : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [hpow]
  refine lintegral_congr fun ς ↦ ?_
  rw [← ENNReal.rpow_natCast]; simp

private lemma lintegral_enorm_sq_eq_ofReal_integral
    {μ : Measure A} {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    ∫⁻ ς, (‖s ς‖ₑ) ^ 2 ∂μ = ENNReal.ofReal (∫ ς, ‖s ς‖ ^ 2 ∂μ) := by
  have hpt : (fun ς : A ↦ (‖s ς‖ₑ) ^ 2) = fun ς : A ↦ ENNReal.ofReal (‖s ς‖ ^ 2) := by
    ext ς; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hs.2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma eLpNorm_two_norm_eq_ofReal_norm (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    eLpNorm (fun ς ↦ ‖s ς‖) 2 μ = ENNReal.ofReal ‖mk he μ s hs‖ := by
  have hm : AEStronglyMeasurable (fun ς ↦ ‖s ς‖) μ := he.aestronglyMeasurable_norm hs.1
  have hpow : (eLpNorm (fun ς ↦ ‖s ς‖) 2 μ) ^ 2 = (ENNReal.ofReal ‖mk he μ s hs‖) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hm]
    have hpt : (fun ς : A ↦ (‖‖s ς‖‖ₑ) ^ 2) = fun ς ↦ (‖s ς‖ₑ) ^ 2 := by
      ext ς; simp [Real.eNorm_eq_ofReal_abs]
    rw [hpt, lintegral_enorm_sq_eq_ofReal_integral hs, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_sq_mk he]
  have h1 := congr_arg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hpow
  have hsqrt (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [hsqrt] using h1

private lemma lintegral_enorm_sq_eq_lintegral_ofReal_sq {μ : Measure A} {f : A → ℝ}
    (hf : ∀ ς, 0 ≤ f ς) :
    ∫⁻ ς, (‖f ς‖ₑ) ^ 2 ∂μ = ∫⁻ ς, (ENNReal.ofReal (f ς)) ^ 2 ∂μ := by
  refine lintegral_congr fun ς ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf ς)]

private lemma half_pow_sum_le_two (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hid : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

/-- **Completeness (Riesz–Fischer Theorem)** for the variable-fiber direct-integral space
`FiberDirectIntegralL2` whenever every fiber `K ς` is complete. -/
noncomputable instance instCompleteSpace [∀ ς, CompleteSpace (K ς)]
    (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) :
    CompleteSpace (FiberDirectIntegralL2 he μ) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ k := by
    have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < (1 / 2 : ℝ) ^ k :=
      fun k ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
    choose N hN using hN
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      dsimp only [φ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge (k : ℕ) : N k ≤ φ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    refine ⟨φ, hφ_strict, fun k ↦ ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact hN k (φ k) (hφ_ge k) (φ (k + 1))
      ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le)
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := hsub
  have hrep (k : ℕ) : ∃ s : { s : ∀ ς : A, K ς // IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s },
      Quotient.mk (fiberDirectIntegralSetoid (𝕜 := 𝕜) e μ) s = u (φ k) :=
    Quotient.exists_rep (u (φ k))
  choose rep hrep using hrep
  let s : ℕ → ∀ ς : A, K ς := fun k ↦ (rep k).val
  have hs (k : ℕ) : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (s k) := (rep k).property
  have hs_eq (k : ℕ) : mk he μ (s k) (hs k) = u (φ k) := hrep k
  let d : ℕ → A → ℝ := fun k ς ↦ ‖s (k + 1) ς - s k ς‖
  have hd_meas (k : ℕ) : AEStronglyMeasurable (d k) μ :=
    he.aestronglyMeasurable_norm ((hs (k + 1)).1.sub (hs k).1)
  have hd_eLpNorm (k : ℕ) : eLpNorm (d k) 2 μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hdiff := (hs (k + 1)).sub he (hs k)
    have hnorm_eq : ‖mk he μ (s (k + 1) - s k) hdiff‖ = ‖u (φ (k + 1)) - u (φ k)‖ := by
      rw [← hs_eq (k + 1), ← hs_eq k, mk_sub he]
    rw [show d k = fun ς ↦ ‖(s (k + 1) - s k) ς‖ from rfl,
      eLpNorm_two_norm_eq_ofReal_norm he hdiff, hnorm_eq]
    exact ENNReal.ofReal_le_ofReal (hφ_dist k).le
  let SN : ℕ → A → ℝ := fun N ς ↦ ∑ k ∈ Finset.range N, d k ς
  have hSN_nonneg (N : ℕ) (ς : A) : 0 ≤ SN N ς :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSN_meas (N : ℕ) : AEStronglyMeasurable (SN N) μ :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hd_meas k
  have hSN_eLpNorm (N : ℕ) : eLpNorm (SN N) 2 μ ≤ ENNReal.ofReal 2 := by
    have hsum_le : eLpNorm (SN N) 2 μ ≤ ∑ k ∈ Finset.range N, eLpNorm (d k) 2 μ := by
      rw [show SN N = ∑ k ∈ Finset.range N, d k from by ext ς; simp [SN]]
      exact MeasureTheory.eLpNorm_sum_le (μ := μ) (p := 2) (by norm_num)
    refine hsum_le.trans ((Finset.sum_le_sum fun k _ ↦ hd_eLpNorm k).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (half_pow_sum_le_two N)
  let S : A → ℝ≥0∞ := fun ς ↦ ⨆ N : ℕ, (ENNReal.ofReal (SN N ς)) ^ 2
  have hS_mono (ς : A) : Monotone fun N ↦ (ENNReal.ofReal (SN N ς)) ^ 2 := fun m n hmn ↦ by
    refine pow_le_pow_left (ENNReal.ofReal_le_ofReal ?_) 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ norm_nonneg _
  have hSN_lintegral (N : ℕ) : ∫⁻ ς, (ENNReal.ofReal (SN N ς)) ^ 2 ∂μ ≤ ENNReal.ofReal 4 := by
    have h1 : ∫⁻ ς, (ENNReal.ofReal (SN N ς)) ^ 2 ∂μ = (eLpNorm (SN N) 2 μ) ^ 2 := by
      rw [eLpNorm_two_sq_eq_lintegral (hSN_meas N)]
      exact (lintegral_enorm_sq_eq_lintegral_ofReal_sq (hSN_nonneg N)).symm
    rw [h1]
    calc (eLpNorm (SN N) 2 μ) ^ 2 ≤ (ENNReal.ofReal 2) ^ 2 := pow_le_pow_left (hSN_eLpNorm N) 2
      _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hS_int : ∫⁻ ς, S ς ∂μ ≤ ENNReal.ofReal 4 := by
    have hmeas_sq (N : ℕ) : AEMeasurable (fun ς ↦ (ENNReal.ofReal (SN N ς)) ^ 2) μ :=
      ((hSN_meas N).aemeasurable.ennreal_ofReal).pow_const 2
    rw [show ∫⁻ ς, S ς ∂μ = ⨆ N : ℕ, ∫⁻ ς, (ENNReal.ofReal (SN N ς)) ^ 2 ∂μ from
      MeasureTheory.lintegral_iSup' hmeas_sq (Eventually.of_forall hS_mono)]
    exact iSup_le hSN_lintegral
  have hS_ae_lt_top : ∀ᵐ ς ∂μ, S ς < ∞ :=
    ae_lt_top' (AEMeasurable.iSup fun N ↦ ((hSN_meas N).aemeasurable.ennreal_ofReal).pow_const 2)
      (hS_int.trans_lt ENNReal.ofReal_lt_top).ne
  have hconv_ae : ∀ᵐ ς ∂μ, ∃ l : K ς, Tendsto (fun k ↦ s k ς) atTop (𝓝 l) := by
    filter_upwards [hS_ae_lt_top] with ς hς
    have hsup_lt : (⨆ N : ℕ, ENNReal.ofReal (SN N ς)) < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hS_top : S ς = ∞ := by
        rw [eq_top_iff]
        have hbx : (⨆ N : ℕ, ENNReal.ofReal (SN N ς)) ≤ S ς + 1 := by
          refine iSup_le fun N ↦ ?_
          rcases le_or_gt (ENNReal.ofReal (SN N ς)) 1 with h1 | h1
          · exact h1.trans le_add_self
          · have hsq1 : ENNReal.ofReal (SN N ς) ≤ (ENNReal.ofReal (SN N ς)) ^ 2 :=
              le_self_pow₀ h1.le two_ne_zero
            exact hsq1.trans
              ((le_iSup (fun N ↦ (ENNReal.ofReal (SN N ς)) ^ 2) N).trans le_self_add)
        rw [htop, top_le_iff] at hbx
        have hS_eq : S ς = ∞ := by
          by_contra hne
          exact ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩ hbx
        rw [hS_eq]
      exact hς.ne hS_top
    have hbdd_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, d k ς ≤
        (⨆ N : ℕ, ENNReal.ofReal (SN N ς)).toReal := fun N ↦ by
      have hle : ENNReal.ofReal (SN N ς) ≤
          ENNReal.ofReal (⨆ M : ℕ, ENNReal.ofReal (SN M ς)).toReal :=
        (le_iSup (fun M ↦ ENNReal.ofReal (SN M ς)) N).trans_eq
          (ENNReal.ofReal_toReal hsup_lt.ne).symm
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hsum_d : Summable (fun k : ℕ ↦ d k ς) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbdd_sum
    have hcauchy : CauchySeq (fun k ↦ s k ς) :=
      cauchySeq_of_summable_dist (by
        simpa only [d, dist_eq_norm, norm_sub_rev] using hsum_d)
    exact cauchySeq_tendsto_of_complete hcauchy
  let sLim : ∀ ς : A, K ς := fun ς ↦
    if h : ∃ l : K ς, Tendsto (fun k ↦ s k ς) atTop (𝓝 l) then h.choose else 0
  have hsLim_tendsto : ∀ᵐ ς ∂μ, Tendsto (fun k ↦ s k ς) atTop (𝓝 (sLim ς)) := by
    filter_upwards [hconv_ae] with ς hς
    dsimp only [sLim]
    split_ifs
    exact hς.choose_spec
  have hsLim_meas : IsAEMeasurableFiberSection 𝕜 e μ sLim := by
    intro n
    have hmeas_n (k : ℕ) : AEStronglyMeasurable (fun ς ↦ ⟪e n ς, s k ς⟫_𝕜) μ := (hs k).1 n
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n ?_
    filter_upwards [hsLim_tendsto] with ς hς
    exact ((continuous_const.inner (𝕜 := 𝕜) continuous_id).tendsto (sLim ς)).comp hς
  have hsLim_diff_lintegral (k : ℕ) :
      ∫⁻ ς, (‖sLim ς - s k ς‖ₑ) ^ 2 ∂μ ≤ ENNReal.ofReal (((2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2) := by
    let g : ℕ → A → ℝ≥0∞ := fun j ς ↦ (‖s (j + k) ς - s k ς‖ₑ) ^ 2
    have hg_meas (j : ℕ) : AEMeasurable (g j) μ := by
      have hdiff := (hs (j + k)).1.sub (hs k).1
      have hmn := (he.aestronglyMeasurable_norm hdiff).aemeasurable.eNorm
      have hpt : (fun ς ↦ (‖s (j + k) ς - s k ς‖ₑ) ^ 2) =
          fun ς ↦ (‖‖(s (j + k) - s k) ς‖‖ₑ) ^ 2 := by
        ext ς; simp [Real.eNorm_eq_ofReal_abs]
      change AEMeasurable (fun ς ↦ (‖s (j + k) ς - s k ς‖ₑ) ^ 2) μ
      rw [hpt]
      exact hmn.pow_const 2
    have hfatou : ∫⁻ ς, liminf (fun j ↦ g j ς) atTop ∂μ ≤
        liminf (fun j ↦ ∫⁻ ς, g j ς ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le' hg_meas
    have hae_lim : ∀ᵐ ς ∂μ, (‖sLim ς - s k ς‖ₑ) ^ 2 = liminf (fun j ↦ g j ς) atTop := by
      filter_upwards [hsLim_tendsto] with ς hς
      have htend_sub : Tendsto (fun j ↦ s (j + k) ς - s k ς) atTop (𝓝 (sLim ς - s k ς)) :=
        (hς.comp (tendsto_add_atTop_nat k)).sub tendsto_const_nhds
      have htend_g : Tendsto (fun j ↦ g j ς) atTop (𝓝 ((‖sLim ς - s k ς‖ₑ) ^ 2)) :=
        ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp
          (continuous_eNorm.continuousAt.tendsto.comp htend_sub))
      exact htend_g.liminf_eq.symm
    have htail (j : ℕ) : ‖u (φ (j + k)) - u (φ k)‖ ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have htri : ‖u (φ (j + k)) - u (φ k)‖ ≤
          ∑ i ∈ Finset.range j, ‖u (φ (i + k + 1)) - u (φ (i + k))‖ := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ]
          have hadd : u (φ (j + 1 + k)) - u (φ k) =
              (u (φ (j + k + 1)) - u (φ (j + k))) + (u (φ (j + k)) - u (φ k)) := by
            rw [show j + 1 + k = j + k + 1 from by ring]; abel
          calc ‖u (φ (j + 1 + k)) - u (φ k)‖
              ≤ ‖u (φ (j + k + 1)) - u (φ (j + k))‖ + ‖u (φ (j + k)) - u (φ k)‖ :=
                hadd ▸ norm_add_le _ _
            _ ≤ ‖u (φ (j + k + 1)) - u (φ (j + k))‖ +
                ∑ i ∈ Finset.range j, ‖u (φ (i + k + 1)) - u (φ (i + k))‖ :=
                add_le_add_right ih _
            _ = (∑ i ∈ Finset.range j, ‖u (φ (i + k + 1)) - u (φ (i + k))‖) +
                ‖u (φ (j + k + 1)) - u (φ (j + k))‖ := add_comm _ _
      have hgeom : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + k) ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hfac : (∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + k)) =
            (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, mul_comm]
        rw [hfac, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (half_pow_sum_le_two j) (by positivity)
      exact htri.trans ((Finset.sum_le_sum fun i _ ↦ (hφ_dist (i + k)).le).trans hgeom)
    have hg_bound (j : ℕ) : ∫⁻ ς, g j ς ∂μ ≤ ENNReal.ofReal (((2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2) := by
      have hdiff := (hs (j + k)).sub he (hs k)
      have hnorm_eq : ‖mk he μ (s (j + k) - s k) hdiff‖ = ‖u (φ (j + k)) - u (φ k)‖ := by
        rw [← hs_eq (j + k), ← hs_eq k, mk_sub he]
      rw [show ∫⁻ ς, g j ς ∂μ = ∫⁻ ς, (‖(s (j + k) - s k) ς‖ₑ) ^ 2 ∂μ from rfl,
        lintegral_enorm_sq_eq_ofReal_integral hdiff, ← norm_sq_mk he _ hdiff, hnorm_eq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (htail j) 2)
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ∫⁻ ς, g j ς ∂μ) :=
      ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
    have hae_le : ∀ᶠ j in atTop,
        ∫⁻ ς, g j ς ∂μ ≤ ENNReal.ofReal (((2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2) :=
      Eventually.of_forall hg_bound
    calc ∫⁻ ς, (‖sLim ς - s k ς‖ₑ) ^ 2 ∂μ
        = ∫⁻ ς, liminf (fun j ↦ g j ς) atTop ∂μ := lintegral_congr_ae hae_lim
      _ ≤ liminf (fun j ↦ ∫⁻ ς, g j ς ∂μ) atTop := hfatou
      _ ≤ ENNReal.ofReal (((2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2) :=
        liminf_le_of_le hbdd fun b hb ↦ by
          obtain ⟨j, hj⟩ := (hb.and hae_le).exists
          exact hj.1.trans hj.2
  have hsLim_diff_int (k : ℕ) : Integrable (fun ς ↦ ‖sLim ς - s k ς‖ ^ 2) μ := by
    have hm : AEStronglyMeasurable (fun ς ↦ ‖sLim ς - s k ς‖ ^ 2) μ :=
      he.aestronglyMeasurable_norm_sq (hsLim_meas.sub (hs k).1)
    refine ⟨hm, ?_⟩
    have hpt : (fun ς ↦ ‖‖sLim ς - s k ς‖ ^ 2‖ₑ) = fun ς ↦ (‖sLim ς - s k ς‖ₑ) ^ 2 := by
      ext ς; simp [Real.eNorm_eq_ofReal_abs]
    change ∫⁻ ς, ‖‖sLim ς - s k ς‖ ^ 2‖ₑ ∂μ < ∞
    rw [hpt]
    exact (hsLim_diff_lintegral k).trans_lt ENNReal.ofReal_lt_top
  have hsLim_sq : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ sLim := by
    have hadd : sLim = (fun ς ↦ sLim ς - s 0 ς) + s 0 := by
      ext ς; simp
    rw [hadd]
    exact IsSquareIntegrableFiberSection.add he
      ⟨hsLim_meas.sub (hs 0).1, hsLim_diff_int 0⟩ (hs 0)
  refine ⟨mk he μ sLim hsLim_sq,
    tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le (k : ℕ) : ‖u (φ k) - mk he μ sLim hsLim_sq‖ ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [norm_sub_rev, ← hs_eq k, mk_sub he]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_mk he]
    have hlint : ∫⁻ ς, (‖(sLim - s k) ς‖ₑ) ^ 2 ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2) :=
      hsLim_diff_lintegral k
    rw [lintegral_enorm_sq_eq_ofReal_integral (hsLim_sq.sub he (hs k))] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  have htend_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le htend_zero

/-! #### Measurable subset restriction projections -/

section RestrictCLM

variable (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)

/-- Orthogonal indicator restriction `w ↦ fiberTrunc J w` on `FiberDirectIntegralL2 he μ` for a
measurable set `J`. -/
noncomputable def restrictCLM {J : Set A} (hJ : MeasurableSet J) :
    FiberDirectIntegralL2 he μ →L[𝕜] FiberDirectIntegralL2 he μ :=
  LinearMap.mkContinuous
    { toFun := Quotient.lift
        (fun s ↦ mk he μ (fiberTrunc J s.val) (s.property.fiberTrunc he hJ))
        (fun _ _ h ↦ Quotient.sound <| h.mono fun ς hς ↦ by
          by_cases hmem : ς ∈ J <;> simp [hmem, hς])
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound <|
        Eventually.of_forall fun ς ↦ by
          by_cases hmem : ς ∈ J <;> simp [hmem]
      map_smul' := fun c a ↦ Quotient.inductionOn a fun _ ↦ Quotient.sound <|
        Eventually.of_forall fun ς ↦ by
          by_cases hmem : ς ∈ J <;> simp [hmem] }
    1
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      change ‖mk he μ (fiberTrunc J s.val) (s.property.fiberTrunc he hJ)‖ ≤
        1 * ‖mk he μ s.val s.property‖
      rw [one_mul, norm_mk he, norm_mk he]
      refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        s.property.2 (Eventually.of_forall fun ς ↦ ?_))
      by_cases hmem : ς ∈ J <;> simp [hmem])

/-- Evaluation of `restrictCLM` on a section class `FiberDirectIntegralL2.mk`. -/
@[simp, grind =]
theorem restrictCLM_mk {J : Set A} (hJ : MeasurableSet J) (s : ∀ ς : A, K ς)
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    restrictCLM he μ hJ (mk he μ s hs) =
      mk he μ (fiberTrunc J s) (hs.fiberTrunc he hJ) := rfl

/-- The indicator restriction projection `restrictCLM` is a contraction (`‖restrictCLM‖ ≤ 1`). -/
theorem norm_restrictCLM_le {J : Set A} (hJ : MeasurableSet J) :
    ‖restrictCLM he μ hJ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Inner-product evaluation of `restrictCLM` as a set integral over `J`. -/
@[grind =]
theorem inner_restrictCLM_mk {J : Set A} (hJ : MeasurableSet J) (s₁ s₂ : ∀ ς : A, K ς)
    (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    ⟪mk he μ s₁ hs₁, restrictCLM he μ hJ (mk he μ s₂ hs₂)⟫_𝕜 =
      ∫ ς in J, ⟪s₁ ς, s₂ ς⟫_𝕜 ∂μ := by
  rw [restrictCLM_mk, inner_mk_mk he, ← integral_indicator hJ]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  by_cases hmem : ς ∈ J <;> simp [hmem]

/-- Left inner-product evaluation of `restrictCLM` as a set integral over `J`. -/
@[grind =]
theorem inner_restrictCLM_mk_left {J : Set A} (hJ : MeasurableSet J) (s₁ s₂ : ∀ ς : A, K ς)
    (hs₁ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₁)
    (hs₂ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s₂) :
    ⟪restrictCLM he μ hJ (mk he μ s₁ hs₁), mk he μ s₂ hs₂⟫_𝕜 =
      ∫ ς in J, ⟪s₁ ς, s₂ ς⟫_𝕜 ∂μ := by
  rw [restrictCLM_mk, inner_mk_mk he, ← integral_indicator hJ]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  by_cases hmem : ς ∈ J <;> simp [hmem]

/-- Squared-norm evaluation of `restrictCLM` as a set integral over `J`. -/
@[grind =]
theorem norm_restrictCLM_mk_sq {J : Set A} (hJ : MeasurableSet J) (s : ∀ ς : A, K ς)
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    ‖restrictCLM he μ hJ (mk he μ s hs)‖ ^ 2 = ∫ ς in J, ‖s ς‖ ^ 2 ∂μ := by
  rw [restrictCLM_mk, norm_sq_mk he, ← integral_indicator hJ]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  by_cases hmem : ς ∈ J <;> simp [hmem]

/-- On complete fibers, `restrictCLM` is self-adjoint (`(restrictCLM he μ hJ)† = restrictCLM`). -/
@[simp]
theorem adjoint_restrictCLM [∀ ς, CompleteSpace (K ς)] {J : Set A} (hJ : MeasurableSet J) :
    (restrictCLM he μ hJ).adjoint = restrictCLM he μ hJ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun a b ↦ ?_).symm
  refine Quotient.inductionOn₂ a b fun s₁ s₂ ↦ ?_
  change ⟪restrictCLM he μ hJ (mk he μ s₁.val s₁.property), mk he μ s₂.val s₂.property⟫_𝕜 =
    ⟪mk he μ s₁.val s₁.property, restrictCLM he μ hJ (mk he μ s₂.val s₂.property)⟫_𝕜
  rw [inner_restrictCLM_mk_left he μ hJ, inner_restrictCLM_mk he μ hJ]

end RestrictCLM

end FiberDirectIntegralL2

end DirectIntegralSpace

/-! ### Bounded measurable operator fields and decomposable operators -/

section DecomposableOp

variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [MeasurableSpace A] {K : A → Type v}
  [∀ ς, NormedAddCommGroup (K ς)] [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- A fiberwise operator family `T : ∀ ς : A, K ς →L[𝕜] K ς` is a **bounded measurable fiber
operator field** with respect to `(e, μ)` when it preserves `e`-a.e.-measurable sections and is
`μ`-essentially bounded in operator norm. -/
def IsBoundedMeasurableFiberOp (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (T : ∀ ς : A, K ς →L[𝕜] K ς) : Prop :=
  (∀ s, IsAEMeasurableFiberSection 𝕜 e μ s →
    IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ T ς (s ς))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ς ∂μ, ‖T ς‖ ≤ C

/-- Definitional equation for `InnerProductSpace.IsBoundedMeasurableFiberOp`. -/
theorem isBoundedMeasurableFiberOp_def (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (T : ∀ ς : A, K ς →L[𝕜] K ς) :
    IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T =
      ((∀ s, IsAEMeasurableFiberSection 𝕜 e μ s →
        IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ T ς (s ς))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ς ∂μ, ‖T ς‖ ≤ C) := rfl

/-- Characterization of `InnerProductSpace.IsBoundedMeasurableFiberOp`. -/
@[simp, grind =]
theorem isBoundedMeasurableFiberOp_iff (e : ℕ → ∀ ς : A, K ς) (μ : Measure A)
    (T : ∀ ς : A, K ς →L[𝕜] K ς) :
    IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T ↔
      (∀ s, IsAEMeasurableFiberSection 𝕜 e μ s →
        IsAEMeasurableFiberSection 𝕜 e μ (fun ς ↦ T ς (s ς))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ς ∂μ, ‖T ς‖ ≤ C := Iff.rfl

/-- Applying a bounded measurable operator field preserves square-integrable sections. -/
theorem IsBoundedMeasurableFiberOp.isSquareIntegrableFiberSection_apply
    {e : ℕ → ∀ ς : A, K ς} {μ : Measure A} (he : IsMeasurableFiberSeq 𝕜 e)
    {T : ∀ ς : A, K ς →L[𝕜] K ς} (hT : IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T)
    {s : ∀ ς : A, K ς} (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ T ς (s ς)) := by
  have hm := hT.1 s hs.1
  obtain ⟨C, _, hC⟩ := hT.2
  refine ⟨hm, (hs.2.const_mul (C ^ 2)).mono' (he.aestronglyMeasurable_norm_sq hm)
    (hC.mono fun ς hς ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := ((T ς).le_opNorm (s ς)).trans (mul_le_mul_of_nonneg_right hς (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Direct-integral $L^2$ norm bound `‖[T s]‖ ≤ C * ‖[s]‖` from an a.e. operator-norm bound
`‖T ς‖ ≤ C`. -/
theorem norm_mk_apply_le_of_ae_bound {e : ℕ → ∀ ς : A, K ς} {μ : Measure A}
    (he : IsMeasurableFiberSeq 𝕜 e) {T : ∀ ς : A, K ς →L[𝕜] K ς}
    (hT : IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ ς ∂μ, ‖T ς‖ ≤ C) {s : ∀ ς : A, K ς}
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    ‖FiberDirectIntegralL2.mk he μ (fun ς ↦ T ς (s ς))
        (hT.isSquareIntegrableFiberSection_apply he hs)‖ ≤
      C * ‖FiberDirectIntegralL2.mk he μ s hs‖ := by
  have hsq_le : ∫ ς, ‖T ς (s ς)‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ ς, ‖s ς‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hT.isSquareIntegrableFiberSection_apply he hs).2
      (hs.2.const_mul (C ^ 2)) (hC.mono fun ς hς ↦ ?_)
    have hle := ((T ς).le_opNorm (s ς)).trans (mul_le_mul_of_nonneg_right hς (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [FiberDirectIntegralL2.norm_mk he, FiberDirectIntegralL2.norm_mk he, ← Real.sqrt_sq hC0,
    ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Decomposable bounded linear operator `∫^⊕ T(ς) dμ(ς)` acting fiberwise on
`FiberDirectIntegralL2 he μ`. -/
noncomputable def decomposableFiberOp {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure A) (T : ∀ ς : A, K ς →L[𝕜] K ς)
    (hT : IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T) :
    FiberDirectIntegralL2 he μ →L[𝕜] FiberDirectIntegralL2 he μ :=
  LinearMap.mkContinuous
    { toFun := Quotient.lift
        (fun s ↦ FiberDirectIntegralL2.mk he μ (fun ς ↦ T ς (s.val ς))
          (hT.isSquareIntegrableFiberSection_apply he s.property))
        (fun _ _ h ↦ Quotient.sound <| h.mono fun ς hς ↦ congrArg (T ς) hς)
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
        Quotient.sound <| Eventually.of_forall fun ς ↦ (T ς).map_add _ _
      map_smul' := fun c a ↦ Quotient.inductionOn a fun _ ↦
        Quotient.sound <| Eventually.of_forall fun ς ↦ (T ς).map_smul c _ }
    hT.2.choose
    (fun a ↦ Quotient.inductionOn a fun s ↦
      norm_mk_apply_le_of_ae_bound he hT hT.2.choose_spec.1 hT.2.choose_spec.2 s.property)

/-- Evaluation of `decomposableFiberOp` on a section class `FiberDirectIntegralL2.mk`. -/
@[simp, grind =]
theorem decomposableFiberOp_mk {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure A) (T : ∀ ς : A, K ς →L[𝕜] K ς)
    (hT : IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T) (s : ∀ ς : A, K ς)
    (hs : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ s) :
    decomposableFiberOp he μ T hT (FiberDirectIntegralL2.mk he μ s hs) =
      FiberDirectIntegralL2.mk he μ (fun ς ↦ T ς (s ς))
        (hT.isSquareIntegrableFiberSection_apply he hs) := rfl

/-- Operator-norm bound `‖decomposableFiberOp he μ T hT‖ ≤ C` when `‖T ς‖ ≤ C` a.e. -/
theorem norm_decomposableFiberOp_le {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure A) (T : ∀ ς : A, K ς →L[𝕜] K ς)
    (hT : IsBoundedMeasurableFiberOp (𝕜 := 𝕜) e μ T) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ ς ∂μ, ‖T ς‖ ≤ C) :
    ‖decomposableFiberOp he μ T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun a ↦
    Quotient.inductionOn a fun s ↦ norm_mk_apply_le_of_ae_bound he hT hC0 hC s.property

end DecomposableOp

end InnerProductSpace

