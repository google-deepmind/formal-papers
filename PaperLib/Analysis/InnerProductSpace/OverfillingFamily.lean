module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.Fourier.LpSpace

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Berezin Overfilling Families, Isometric Analysis Transforms, and the Trace Formula

This module develops the Hilbert-space theory of Berezin overfilling families (continuous tight
Parseval frames with constant `1`). Given a measure space `(A, μ)` and a strongly measurable family
`e : A → H` in an inner product space `H` over `𝕜` (`RCLike 𝕜`) satisfying the Parseval identity
`‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ` for all `f : H`, the analysis map `f ↦ (α ↦ ⟪e α, f⟫_𝕜)`
lifts to a `𝕜`-linear isometric embedding `H →ₗᵢ[𝕜] Lp 𝕜 2 μ`, polarizes the inner product on `H`
as a continuous superposition of rank-one evaluations, and represents the canonical
Lidskii–Schmidt trace `T.operatorTrace` of every trace-class endomorphism `T` on a complete
separable Hilbert space as the Bochner integral `∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ` of its covariant
Berezin symbol.

## Main declarations

- `InnerProductSpace.IsOverfilling`,
  `InnerProductSpace.isOverfilling_iff`,
  `InnerProductSpace.isOverfilling_iff_stronglyMeasurable_and_norm_sq_eq`,
  `InnerProductSpace.isOverfilling_iff_measurable_and_norm_sq_eq`: the overfilling predicate on a
  measure space `(A, μ)`, equivalence with the norm-squared integral identity without explicit
  integrability hypotheses, and Pettis equivalence with Borel measurability on separable Hilbert
  spaces.
- `InnerProductSpace.IsOverfilling.memLp_inner`,
  `InnerProductSpace.IsOverfilling.transformₗᵢ`,
  `InnerProductSpace.inner_self_symm`,
  `InnerProductSpace.IsOverfilling.integrable_inner_mul_inner`,
  `InnerProductSpace.IsOverfilling.inner_eq_integral`,
  `InnerProductSpace.IsOverfilling.adjoint_comp_transform`,
  `InnerProductSpace.IsOverfilling.integrable_inner_mul_apply`,
  `InnerProductSpace.IsOverfilling.inner_adjoint_transform`,
  `InnerProductSpace.IsOverfilling.adjoint_transform_eq_integral`: the `L²` membership of analysis
  coefficients, the `𝕜`-linear isometric analysis transform `H →ₗᵢ[𝕜] Lp 𝕜 2 μ`, conjugate
  symmetry of the mutual overlap kernel, inner-product polarization, left-invertibility
  `Φ† ∘L Φ = id`, and weak / Bochner integral formulas for the synthesis adjoint `Φ†`.
- `InnerProductSpace.IsOverfilling.integrable_inner_apply_of_mem_traceClass`,
  `InnerProductSpace.IsOverfilling.integral_norm_inner_apply_le_nuclearENorm`,
  `InnerProductSpace.IsOverfilling.operatorTrace_eq_integral_of_mem_traceClass`,
  `InnerProductSpace.IsOverfilling.operatorTrace_eq_integral_of_isPositive`: the Berezin trace
  formula `T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ` and `L¹` covariant-symbol domination by
  `T.nuclearENorm.toReal` for general and positive trace-class operators on complete separable
  Hilbert spaces.
- `HilbertBasis.isOverfilling_count`,
  `HilbertBasis.operatorTrace_eq_integral_count_of_mem_traceClass`,
  `InnerProductSpace.fourierExpRestrictLp`,
  `InnerProductSpace.isOverfilling_fourierExpRestrictLp`,
  `InnerProductSpace.not_isOverfilling_zero`: canonical discrete Hilbert-basis and restricted
  Euclidean Fourier exponential overfilling families, together with a nontrivial non-overfilling
  benchmark.

## References

* Timon Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic
  Laplacian*, arXiv:2406.16657 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal lp

namespace InnerProductSpace

/-! ### Overfilling families and measurability characterizations -/

section Definition

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : Type*} [MeasurableSpace A]

variable (𝕜) in
/-- A family `e : A → H` of vectors in an inner product space `H` over `𝕜` indexed by a measure
space `(A, μ)` is **overfilling** if `e` is strongly measurable and for every `f : H` the squared
inner-product profile `α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2` is `μ`-integrable with integral `‖f‖ ^ 2`. -/
def IsOverfilling (μ : Measure A) (e : A → H) : Prop :=
  StronglyMeasurable e ∧
    ∀ f : H, Integrable (fun α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2) μ ∧ ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ

/-- Definitional formula for `InnerProductSpace.IsOverfilling`. -/
theorem isOverfilling_def {μ : Measure A} {e : A → H} :
    IsOverfilling 𝕜 μ e =
      (StronglyMeasurable e ∧
        ∀ f : H, Integrable (fun α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2) μ ∧ ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ) :=
  rfl

@[simp, grind =]
theorem isOverfilling_iff {μ : Measure A} {e : A → H} :
    IsOverfilling 𝕜 μ e ↔
      StronglyMeasurable e ∧
        ∀ f : H, Integrable (fun α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2) μ ∧ ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ :=
  Iff.rfl

/-- An overfilling family is strongly measurable. -/
theorem IsOverfilling.stronglyMeasurable {μ : Measure A} {e : A → H}
    (h : IsOverfilling 𝕜 μ e) : StronglyMeasurable e :=
  h.1

/-- For an overfilling family `e`, `α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2` is `μ`-integrable for every `f : H`. -/
theorem IsOverfilling.integrable_norm_inner_sq {μ : Measure A} {e : A → H}
    (h : IsOverfilling 𝕜 μ e) (f : H) : Integrable (fun α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2) μ :=
  (h.2 f).1

/-- For an overfilling family `e`, `‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ` for every `f : H`. -/
theorem IsOverfilling.norm_sq_eq_integral {μ : Measure A} {e : A → H}
    (h : IsOverfilling 𝕜 μ e) (f : H) : ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ :=
  (h.2 f).2

/-- **Automatic integrability for overfilling families.** Because the Bochner integral of a
non-integrable function evaluates to `0` whereas `‖f‖ ^ 2 > 0` for all `f ≠ 0`, `IsOverfilling` is
equivalent to strong measurability of `e` together with the norm-squared integral identity alone. -/
theorem isOverfilling_iff_stronglyMeasurable_and_norm_sq_eq {μ : Measure A} {e : A → H} :
    IsOverfilling 𝕜 μ e ↔
      StronglyMeasurable e ∧ ∀ f : H, ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ := by
  refine ⟨fun h ↦ ⟨h.1, fun f ↦ (h.2 f).2⟩, fun ⟨hme, hnorm⟩ ↦ ⟨hme, fun f ↦ ⟨?_, hnorm f⟩⟩⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · by_contra hnot
    have hpos : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.2 hf) 2
    rw [hnorm f, integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos

/-- **Borel measurability characterization on separable spaces.** When `H` is separable and carries
its Borel `σ`-algebra, `IsOverfilling 𝕜 μ e` is equivalent to Borel measurability of `e` together
with the norm-squared integral identity. -/
theorem isOverfilling_iff_measurable_and_norm_sq_eq
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure A} {e : A → H} :
    IsOverfilling 𝕜 μ e ↔
      Measurable e ∧ ∀ f : H, ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ := by
  rw [isOverfilling_iff_stronglyMeasurable_and_norm_sq_eq, stronglyMeasurable_iff_measurable]

end Definition

/-! ### Isometric analysis transform, polarization, and synthesis adjoint -/

section KernelSymm

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : Type*}

/-- Conjugate symmetry of the mutual overlap kernel `⟪e β, e α⟫_𝕜 = star ⟪e α, e β⟫_𝕜`. -/
theorem inner_self_symm (e : A → H) (α β : A) :
    ⟪e β, e α⟫_𝕜 = star ⟪e α, e β⟫_𝕜 := by
  rw [RCLike.star_def, inner_conj_symm]

end KernelSymm

section Transform

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : Type*} [MeasurableSpace A] {μ : Measure A} {e : A → H}

/-- For an overfilling family `e`, the analysis profile `α ↦ ⟪e α, f⟫_𝕜` belongs to
`MemLp · 2 μ` for every `f : H`. -/
theorem IsOverfilling.memLp_inner (h : IsOverfilling 𝕜 μ e) (f : H) :
    MemLp (fun α ↦ ⟪e α, f⟫_𝕜) 2 μ := by
  have hsm : StronglyMeasurable fun α ↦ ⟪e α, f⟫_𝕜 :=
    h.stronglyMeasurable.inner stronglyMeasurable_const
  refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).2 ?_
  exact h.integrable_norm_inner_sq f

/-- **Isometric analysis transform of an overfilling family.** Maps each vector `f : H` to the
`L²(A, μ; 𝕜)` equivalence class of `α ↦ ⟪e α, f⟫_𝕜`, preserving norms and inner products. -/
def IsOverfilling.transformₗᵢ (h : IsOverfilling 𝕜 μ e) : H →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun f := (h.memLp_inner f).toLp (fun α ↦ ⟪e α, f⟫_𝕜)
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(h.memLp_inner (f + g)).coeFn_toLp,
      Lp.coeFn_add ((h.memLp_inner f).toLp _) ((h.memLp_inner g).toLp _),
      (h.memLp_inner f).coeFn_toLp, (h.memLp_inner g).coeFn_toLp] with α hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, inner_add_right]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(h.memLp_inner (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((h.memLp_inner f).toLp _),
      (h.memLp_inner f).coeFn_toLp] with α hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, inner_smul_right, smul_eq_mul]
  norm_map' f := by
    have hsq : ‖(h.memLp_inner f).toLp (fun α ↦ ⟪e α, f⟫_𝕜)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [Lp.norm_toLp, h.norm_sq_eq_integral f,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (h.integrable_norm_inner_sq f).aestronglyMeasurable,
        ← ENNReal.toReal_pow,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (h.memLp_inner f).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
        show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      congr 1
      refine lintegral_congr fun α ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

/-- Definitional characterization of `InnerProductSpace.IsOverfilling.transformₗᵢ`. -/
theorem IsOverfilling.transformₗᵢ_def (h : IsOverfilling 𝕜 μ e) (f : H) :
    h.transformₗᵢ f = (h.memLp_inner f).toLp (fun α ↦ ⟪e α, f⟫_𝕜) :=
  rfl

/-- Almost-everywhere evaluation of `IsOverfilling.transformₗᵢ`. -/
theorem IsOverfilling.coeFn_transformₗᵢ (h : IsOverfilling 𝕜 μ e) (f : H) :
    (h.transformₗᵢ f : A → 𝕜) =ᵐ[μ] fun α ↦ ⟪e α, f⟫_𝕜 :=
  (h.memLp_inner f).coeFn_toLp

/-- Isometry property `‖h.transformₗᵢ f‖ = ‖f‖` of the overfilling analysis transform. -/
theorem IsOverfilling.norm_transformₗᵢ (h : IsOverfilling 𝕜 μ e) (f : H) :
    ‖h.transformₗᵢ f‖ = ‖f‖ :=
  h.transformₗᵢ.norm_map f

/-- Inner-product preservation `⟪h.transformₗᵢ g, h.transformₗᵢ f⟫_𝕜 = ⟪g, f⟫_𝕜` of the
overfilling analysis transform. -/
theorem IsOverfilling.inner_transformₗᵢ (h : IsOverfilling 𝕜 μ e) (g f : H) :
    ⟪h.transformₗᵢ g, h.transformₗᵢ f⟫_𝕜 = ⟪g, f⟫_𝕜 :=
  h.transformₗᵢ.inner_map_map g f

/-- **Polarization integrability.** For an overfilling family `e` and any `g, f : H`, the product
`α ↦ ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜` is `μ`-integrable. -/
theorem IsOverfilling.integrable_inner_mul_inner (h : IsOverfilling 𝕜 μ e) (g f : H) :
    Integrable (fun α ↦ ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (h.transformₗᵢ g) (h.transformₗᵢ f)).congr ?_
  filter_upwards [h.coeFn_transformₗᵢ g, h.coeFn_transformₗᵢ f] with α hg hf
  rw [RCLike.inner_apply, hg, hf, inner_conj_symm, mul_comm]

/-- **Polarization resolution of the inner product.** For an overfilling family `e` and any
`g, f : H`, `⟪g, f⟫_𝕜 = ∫ α, ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜 ∂μ`. -/
theorem IsOverfilling.inner_eq_integral (h : IsOverfilling 𝕜 μ e) (g f : H) :
    ⟪g, f⟫_𝕜 = ∫ α, ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜 ∂μ := by
  rw [← h.inner_transformₗᵢ g f, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_transformₗᵢ g, h.coeFn_transformₗᵢ f] with α hg hf
  rw [RCLike.inner_apply, hg, hf, inner_conj_symm, mul_comm]

/-- For an overfilling family `e`, `f : H`, and `Ψ : Lp 𝕜 2 μ`, the scalar pairing integrand
`α ↦ ⟪f, e α⟫_𝕜 * (Ψ : A → 𝕜) α` is `μ`-integrable. -/
theorem IsOverfilling.integrable_inner_mul_apply (h : IsOverfilling 𝕜 μ e) (f : H)
    (Ψ : Lp 𝕜 2 μ) : Integrable (fun α ↦ ⟪f, e α⟫_𝕜 * (Ψ : A → 𝕜) α) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (h.transformₗᵢ f) Ψ).congr ?_
  filter_upwards [h.coeFn_transformₗᵢ f] with α hf
  rw [RCLike.inner_apply, hf, inner_conj_symm, mul_comm]

/-- **`L¹` Cauchy–Schwarz bound for polarized analysis profiles.** For any overfilling family `e`
and `g, f : H`, `∫ α, ‖⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜‖ ∂μ ≤ ‖g‖ * ‖f‖`. -/
theorem IsOverfilling.integral_norm_inner_mul_inner_le (h : IsOverfilling 𝕜 μ e) (g f : H) :
    ∫ α, ‖⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜‖ ∂μ ≤ ‖g‖ * ‖f‖ := by
  have hae : (fun α ↦ ‖⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜‖) =ᵐ[μ]
      fun α ↦ ‖⟪(h.transformₗᵢ g : A → 𝕜) α, (h.transformₗᵢ f : A → 𝕜) α⟫_𝕜‖ := by
    filter_upwards [h.coeFn_transformₗᵢ g, h.coeFn_transformₗᵢ f] with α hg hf
    rw [RCLike.inner_apply, hg, hf, inner_conj_symm, mul_comm]
  rw [integral_congr_ae hae, ← h.norm_transformₗᵢ g, ← h.norm_transformₗᵢ f]
  have h_ofReal_two : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h1 : MemLp (h.transformₗᵢ g : A → 𝕜) (ENNReal.ofReal 2) μ := by
    rw [h_ofReal_two]; exact Lp.memLp (h.transformₗᵢ g)
  have h2 : MemLp (h.transformₗᵢ f : A → 𝕜) (ENNReal.ofReal 2) μ := by
    rw [h_ofReal_two]; exact Lp.memLp (h.transformₗᵢ f)
  have hle_inner : ∫ α, ‖⟪(h.transformₗᵢ g : A → 𝕜) α, (h.transformₗᵢ f : A → 𝕜) α⟫_𝕜‖ ∂μ ≤
      ∫ α, ‖(h.transformₗᵢ g : A → 𝕜) α‖ * ‖(h.transformₗᵢ f : A → 𝕜) α‖ ∂μ := by
    refine integral_mono_ae
      (L2.integrable_inner (𝕜 := 𝕜) (h.transformₗᵢ g) (h.transformₗᵢ f)).norm ?_
      (.of_forall fun α ↦ norm_inner_le_norm _ _)
    exact (Lp.memLp (h.transformₗᵢ g)).norm.integrable_mul (Lp.memLp (h.transformₗᵢ f)).norm
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
  have hnorm_rpow (u : Lp 𝕜 2 μ) :
      (∫ α, ‖(u : A → 𝕜) α‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖u‖ := by
    have hsq_int : Integrable (fun α ↦ ‖(u : A → 𝕜) α‖ ^ 2) μ :=
      (Lp.memLp u).integrable_norm_pow two_ne_zero
    have heq_pow : (fun α ↦ ‖(u : A → 𝕜) α‖ ^ (2 : ℝ)) = fun α ↦ ‖(u : A → 𝕜) α‖ ^ 2 := by
      ext α; exact Real.rpow_two _
    rw [heq_pow, Lp.norm_def,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hsq_int.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u),
      ← ENNReal.toReal_rpow]
    simp only [ENNReal.toReal_ofNat]
    congr 2
    refine lintegral_congr fun α ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [hnorm_rpow (h.transformₗᵢ g), hnorm_rpow (h.transformₗᵢ f)] at hholder
  exact hle_inner.trans hholder

section Adjoint

variable [CompleteSpace H]

/-- **Synthesis left-inverse identity.** On a complete Hilbert space `H`, composing the adjoint of
the overfilling analysis transform with the transform itself yields the identity operator on `H`. -/
theorem IsOverfilling.adjoint_comp_transform (h : IsOverfilling 𝕜 μ e) :
    h.transformₗᵢ.toContinuousLinearMap.adjoint.comp h.transformₗᵢ.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 H := by
  ext f
  refine ext_inner_left 𝕜 fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    h.inner_transformₗᵢ]

/-- **Weak synthesis formula for the adjoint transform.** For every `f : H` and `Ψ : Lp 𝕜 2 μ`,
`⟪f, Φ† Ψ⟫_𝕜 = ∫ α, ⟪f, e α⟫_𝕜 * Ψ α ∂μ`. -/
theorem IsOverfilling.inner_adjoint_transform (h : IsOverfilling 𝕜 μ e) (f : H)
    (Ψ : Lp 𝕜 2 μ) :
    ⟪f, h.transformₗᵢ.toContinuousLinearMap.adjoint Ψ⟫_𝕜 =
      ∫ α, ⟪f, e α⟫_𝕜 * (Ψ : A → 𝕜) α ∂μ := by
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_transformₗᵢ f] with α hf
  rw [RCLike.inner_apply, hf, inner_conj_symm, mul_comm]

/-- **Bochner-integral synthesis formula for the adjoint transform.** Whenever the vector-valued
integrand `α ↦ ((Ψ : A → 𝕜) α) • e α` is Bochner `μ`-integrable in `H`, the adjoint transform
evaluates to `∫ α, ((Ψ : A → 𝕜) α) • e α ∂μ` (with `H` equipped with its canonical real Banach
structure via `IsScalarTower ℝ 𝕜 H`). -/
theorem IsOverfilling.adjoint_transform_eq_integral [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (h : IsOverfilling 𝕜 μ e) (Ψ : Lp 𝕜 2 μ)
    (hint : Integrable (fun α ↦ ((Ψ : A → 𝕜) α) • e α) μ) :
    h.transformₗᵢ.toContinuousLinearMap.adjoint Ψ = ∫ α, ((Ψ : A → 𝕜) α) • e α ∂μ := by
  refine ext_inner_left 𝕜 fun f ↦ ?_
  rw [h.inner_adjoint_transform f Ψ]
  have hcomm := ((innerSL 𝕜 f).restrictScalars ℝ).integral_comp_comm hint
  simpa only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    inner_smul_right, mul_comm] using hcomm

end Adjoint

end Transform

/-! ### Berezin trace identity for trace-class operators -/

section OrthonormalCountable

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [TopologicalSpace.SeparableSpace H]

/-- Every orthonormal family in a separable inner product space has a countable index type. -/
private lemma countable_of_orthonormal {ι : Type*} {v : ι → H} (hv : Orthonormal 𝕜 v) :
    Countable ι := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hchoose (i : ι) : ∃ d ∈ D, dist d (v i) < (1 : ℝ) / 2 := by
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense (v i) (1 / 2) (by norm_num)
    exact ⟨d, hdD, by simpa [Metric.mem_ball] using hdB⟩
  let φ : ι → D := fun i ↦ ⟨(hchoose i).choose, (hchoose i).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hd_eq : (hchoose i).choose = (hchoose j).choose := congrArg Subtype.val hij
    have h1 : dist (hchoose i).choose (v i) < 1 / 2 := (hchoose i).choose_spec.2
    have h2 : dist (hchoose j).choose (v j) < 1 / 2 := (hchoose j).choose_spec.2
    rw [← hd_eq] at h2
    have hdist : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j)
          ≤ dist (v i) (hchoose i).choose + dist (hchoose i).choose (v j) := dist_triangle _ _ _
        _ = dist (hchoose i).choose (v i) + dist (hchoose i).choose (v j) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq 𝕜, hv.1 i, hv.1 j, hv.2 hne]
      simp; norm_num
    have hlt : ‖v i - v j‖ ^ 2 < 1 := by
      rw [← dist_eq_norm]
      nlinarith [dist_nonneg (x := v i) (y := v j)]
    linarith
  have : Countable D := hD_cnt.to_subtype
  exact hφ_inj.countable

end OrthonormalCountable

section BerezinTrace

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {A : Type*} [MeasurableSpace A] {μ : Measure A} {e : A → H}

/-- **Berezin covariant-symbol integrability and `L¹` trace-norm bound.** Auxiliary combined proof
yielding `Integrable (fun α ↦ ⟪e α, T (e α)⟫_𝕜) μ`, the `L¹` bound by `T.nuclearENorm.toReal`,
and the trace formula `T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ`. -/
private theorem berezin_trace_aux (h : IsOverfilling 𝕜 μ e) {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Integrable (fun α ↦ ⟪e α, T (e α)⟫_𝕜) μ ∧
      (∫ α, ‖⟪e α, T (e α)⟫_𝕜‖ ∂μ) ≤ T.nuclearENorm.toReal ∧
      T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, hmul⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  let b := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  let ι := (exists_hilbertBasis 𝕜 H).choose
  have : Countable ι := countable_of_orthonormal b.orthonormal
  let F : ι → A → 𝕜 := fun i α ↦
    ⟪ContinuousLinearMap.adjoint S₁ (b i), e α⟫_𝕜 * ⟪e α, ContinuousLinearMap.adjoint S₂ (b i)⟫_𝕜
  have hF_int (i : ι) : Integrable (F i) μ :=
    h.integrable_inner_mul_inner _ _
  have hF_bound (i : ι) :
      ∫ α, ‖F i α‖ ∂μ ≤
        ‖ContinuousLinearMap.adjoint S₁ (b i)‖ * ‖ContinuousLinearMap.adjoint S₂ (b i)‖ :=
    h.integral_norm_inner_mul_inner_le _ _
  let f₁ : ℓ²(ι, H) := ⟨fun i ↦ ContinuousLinearMap.adjoint S₁ (b i), hS₁.adjoint.memℓp_apply b⟩
  let f₂ : ℓ²(ι, H) := ⟨fun i ↦ ContinuousLinearMap.adjoint S₂ (b i), hS₂.adjoint.memℓp_apply b⟩
  have hf₁_norm : ‖f₁‖ = S₁.hilbertSchmidtNorm := by
    rw [← b.hilbertSchmidtNorm_columnOperator f₁, b.columnOperator_mk _ _,
      ContinuousLinearMap.hilbertSchmidtNorm_adjoint]
  have hf₂_norm : ‖f₂‖ = S₂.hilbertSchmidtNorm := by
    rw [← b.hilbertSchmidtNorm_columnOperator f₂, b.columnOperator_mk _ _,
      ContinuousLinearMap.hilbertSchmidtNorm_adjoint]
  have hprod_sum : Summable fun i : ι ↦
      ‖ContinuousLinearMap.adjoint S₁ (b i)‖ * ‖ContinuousLinearMap.adjoint S₂ (b i)‖ := by
    simpa [f₁, f₂] using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm f₁) (lp.toNorm f₂)
  have hprod_le : (∑' i : ι,
      ‖ContinuousLinearMap.adjoint S₁ (b i)‖ * ‖ContinuousLinearMap.adjoint S₂ (b i)‖) ≤
      T.nuclearENorm.toReal := by
    calc
      (∑' i : ι,
          ‖ContinuousLinearMap.adjoint S₁ (b i)‖ * ‖ContinuousLinearMap.adjoint S₂ (b i)‖)
        ≤ ‖f₁‖ * ‖f₂‖ := by
          simpa [f₁, f₂, lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
            (by simpa using Real.HolderConjugate.two_two) (lp.toNorm f₁) (lp.toNorm f₂)
      _ = S₁.hilbertSchmidtNorm * S₂.hilbertSchmidtNorm := by rw [hf₁_norm, hf₂_norm]
      _ = T.nuclearENorm.toReal := hmul
  have hF_sum : Summable fun i : ι ↦ ∫ α, ‖F i α‖ ∂μ :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound hprod_sum
  have hpoint (α : A) : (∑' i : ι, F i α) = ⟪e α, T (e α)⟫_𝕜 := by
    rw [hfac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ← b.tsum_inner_mul_inner (S₂ (e α)) (S₁ (e α))]
    refine tsum_congr fun i ↦ ?_
    dsimp only [F]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, mul_comm]
  have hsm_T : StronglyMeasurable fun α ↦ ⟪e α, T (e α)⟫_𝕜 :=
    h.stronglyMeasurable.inner (T.continuous.comp_stronglyMeasurable h.stronglyMeasurable)
  have hlint : ∫⁻ α, ‖⟪e α, T (e α)⟫_𝕜‖ₑ ∂μ ≤
      ENNReal.ofReal (∑' i : ι, ∫ α, ‖F i α‖ ∂μ) := by
    calc
      ∫⁻ α, ‖⟪e α, T (e α)⟫_𝕜‖ₑ ∂μ
        = ∫⁻ α, ‖∑' i : ι, F i α‖ₑ ∂μ := by simp_rw [hpoint]
      _ ≤ ∫⁻ α, ∑' i : ι, ‖F i α‖ₑ ∂μ := lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' i : ι, ∫⁻ α, ‖F i α‖ₑ ∂μ :=
          lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm
      _ = ∑' i : ι, ENNReal.ofReal (∫ α, ‖F i α‖ ∂μ) :=
          tsum_congr fun i ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
      _ = ENNReal.ofReal (∑' i : ι, ∫ α, ‖F i α‖ ∂μ) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum).symm
  have hint_T : Integrable (fun α ↦ ⟪e α, T (e α)⟫_𝕜) μ :=
    ⟨hsm_T.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hnorm_le : (∫ α, ‖⟪e α, T (e α)⟫_𝕜‖ ∂μ) ≤ T.nuclearENorm.toReal := by
    have hle1 : (∫ α, ‖⟪e α, T (e α)⟫_𝕜‖ ∂μ) ≤ ∑' i : ι, ∫ α, ‖F i α‖ ∂μ := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_norm_eq_lintegral_eNorm hint_T]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _))
    exact hle1.trans ((Summable.tsum_le_tsum hF_bound hF_sum hprod_sum).trans hprod_le)
  have htrace : T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ := by
    have hsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    simp_rw [hpoint] at hsum_int
    rw [← hsum_int]
    have hterm (i : ι) : ∫ α, F i α ∂μ =
        ⟪b i, (S₁ ∘L ContinuousLinearMap.adjoint S₂) (b i)⟫_𝕜 := by
      dsimp only [F]
      rw [← h.inner_eq_integral, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
    simp_rw [hterm]
    have hmem' :
        S₁ ∘L ContinuousLinearMap.adjoint S₂ ∈
          ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      hS₁.comp_mem_traceClass hS₂.adjoint
    rw [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem' b,
      hfac, hS₂.adjoint.operatorTrace_comp_comm hS₁]
  exact ⟨hint_T, hnorm_le, htrace⟩

/-- **Integrability of the Berezin covariant symbol.** For an overfilling family `e` in a complete
separable Hilbert space `H` and any trace-class operator `T : H →L[𝕜] H`, the diagonal profile
`α ↦ ⟪e α, T (e α)⟫_𝕜` is `μ`-integrable. -/
theorem IsOverfilling.integrable_inner_apply_of_mem_traceClass (h : IsOverfilling 𝕜 μ e)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Integrable (fun α ↦ ⟪e α, T (e α)⟫_𝕜) μ :=
  (berezin_trace_aux h hT).1

/-- **`L¹` trace-norm bound for the Berezin covariant symbol.** For an overfilling family `e` in a
complete separable Hilbert space `H` and any trace-class operator `T : H →L[𝕜] H`,
`∫ α, ‖⟪e α, T (e α)⟫_𝕜‖ ∂μ ≤ T.nuclearENorm.toReal`. -/
theorem IsOverfilling.integral_norm_inner_apply_le_nuclearENorm (h : IsOverfilling 𝕜 μ e)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∫ α, ‖⟪e α, T (e α)⟫_𝕜‖ ∂μ) ≤ T.nuclearENorm.toReal :=
  (berezin_trace_aux h hT).2.1

/-- **Berezin trace formula for trace-class operators.** For any overfilling family `e : A → H` in
a complete separable Hilbert space `H` and any trace-class endomorphism `T : H →L[𝕜] H`, the
canonical operator trace equals the phase-space integral of the covariant Berezin symbol:
`T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ`. -/
theorem IsOverfilling.operatorTrace_eq_integral_of_mem_traceClass (h : IsOverfilling 𝕜 μ e)
    {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ :=
  (berezin_trace_aux h hT).2.2

/-- **Berezin trace formula for positive trace-class operators.** Specialization of
`IsOverfilling.operatorTrace_eq_integral_of_mem_traceClass` to positive self-adjoint trace-class
endomorphisms `T : H →L[𝕜] H`, additionally recording pointwise nonnegativity
`0 ≤ RCLike.re ⟪e α, T (e α)⟫_𝕜` of the real part of the Berezin integrand. -/
theorem IsOverfilling.operatorTrace_eq_integral_of_isPositive (h : IsOverfilling 𝕜 μ e)
    {T : H →L[𝕜] H} (hpos : T.IsPositive)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∀ α : A, 0 ≤ RCLike.re ⟪e α, T (e α)⟫_𝕜) ∧
      T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ :=
  ⟨fun α ↦ hpos.re_inner_nonneg_right (e α), h.operatorTrace_eq_integral_of_mem_traceClass hT⟩

end BerezinTrace

end InnerProductSpace

/-! ### Canonical examples and negative benchmark -/

section HilbertBasisCount

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- **Discrete Hilbert bases are overfilling.** Every Hilbert basis `b : HilbertBasis ι 𝕜 H` indexed
by a countable measurable singleton type `ι` is an overfilling family with respect to
`Measure.count` (in particular for `ι = ℕ`). -/
theorem HilbertBasis.isOverfilling_count (b : HilbertBasis ι 𝕜 H) :
    InnerProductSpace.IsOverfilling 𝕜 Measure.count b := by
  refine ⟨StronglyMeasurable.of_discrete, fun f ↦ ?_⟩
  have hlp : HasSum (fun i : ι ↦ ‖(b.repr f : ι → 𝕜) i‖ ^ 2) (‖b.repr f‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (b.repr f)
  have hlp' : HasSum (fun i : ι ↦ ‖⟪b i, f⟫_𝕜‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← b.repr.norm_map f]
    exact hlp.congr_fun fun i ↦ by rw [b.repr_apply_apply]
  have hint : Integrable (fun i : ι ↦ ‖⟪b i, f⟫_𝕜‖ ^ 2) Measure.count :=
    integrable_count_iff.2 (hlp'.summable.congr fun i ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg ‖⟪b i, f⟫_𝕜‖)])
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  simp_rw [MeasureTheory.count_real_singleton, one_smul]
  exact hlp'.tsum_eq.symm

/-- For a countable Hilbert basis `b`, the Berezin integral trace formula with respect to
`Measure.count` recovers `T.operatorTrace = ∫ i, ⟪b i, T (b i)⟫_𝕜 ∂Measure.count`. -/
theorem HilbertBasis.operatorTrace_eq_integral_count_of_mem_traceClass [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.operatorTrace = ∫ i, ⟪b i, T (b i)⟫_𝕜 ∂Measure.count := by
  have hsep_range : TopologicalSpace.IsSeparable (Set.range (b : ι → H)) :=
    (Set.countable_range (b : ι → H)).isSeparable
  have hsep_span :
      TopologicalSpace.IsSeparable (Submodule.span 𝕜 (Set.range (b : ι → H)) : Set H) :=
    hsep_range.span
  have hsep_closure : TopologicalSpace.IsSeparable
      (closure (Submodule.span 𝕜 (Set.range (b : ι → H)) : Set H)) :=
    hsep_span.closure
  have huniv : closure (Submodule.span 𝕜 (Set.range (b : ι → H)) : Set H) = Set.univ := by
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
      congrArg (SetLike.coe : Submodule 𝕜 H → Set H) b.dense_span
  have : TopologicalSpace.SeparableSpace H := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← huniv]
    exact hsep_closure
  exact b.isOverfilling_count.operatorTrace_eq_integral_of_mem_traceClass hT

end HilbertBasisCount

namespace InnerProductSpace

section RestrictedFourier

variable {d : ℕ}

/-- Pointwise complex exponential `x ↦ exp (I * ⟪ξ, x⟫_ℝ)` on `EuclideanSpace ℝ (Fin d)` lies in
`MemLp · 2 (volume.restrict Ω)` for every finite-volume set `Ω`. -/
theorem memLp_fourierExpRestrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_fin : volume Ω ≠ ∞) (ξ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) 2
      (volume.restrict Ω) := by
  have : Fact (volume Ω < ∞) := ⟨hΩ_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict Ω) := inferInstance
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) := by fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **Restricted Euclidean Fourier exponential family.** For a measurable subset
`Ω ⊆ EuclideanSpace ℝ (Fin d)` of finite Lebesgue volume and frequency
`ξ : EuclideanSpace ℝ (Fin d)`, `fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ` is the `L²(Ω; ℂ)` class
of `x ↦ Complex.exp (Complex.I * ⟪ξ, x⟫_ℝ)`. -/
def fourierExpRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (_hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ∞)
    (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_fourierExpRestrict Ω hΩ_fin ξ).toLp
    (fun x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ))

/-- Definitional formula for `InnerProductSpace.fourierExpRestrictLp`. -/
theorem fourierExpRestrictLp_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ∞) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ =
      (memLp_fourierExpRestrict Ω hΩ_fin ξ).toLp
        (fun x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) :=
  rfl

/-- Almost-everywhere evaluation of `InnerProductSpace.fourierExpRestrictLp`. -/
theorem coeFn_fourierExpRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ∞) (ξ : EuclideanSpace ℝ (Fin d)) :
    (fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) :=
  (memLp_fourierExpRestrict Ω hΩ_fin ξ).coeFn_toLp

/-- Continuity of the restricted Fourier exponential map `ξ ↦ fourierExpRestrictLp Ω ... ξ` into
`Lp ℂ 2 (volume.restrict Ω)`. -/
theorem continuous_fourierExpRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ∞) :
    Continuous (fourierExpRestrictLp Ω hΩ_meas hΩ_fin) := by
  have : Fact (volume Ω < ∞) := ⟨hΩ_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict Ω) := inferInstance
  rw [continuous_iff_continuousAt]
  intro ξ₀
  change Tendsto
    (fun ξ ↦ (memLp_fourierExpRestrict Ω hΩ_fin ξ).toLp
      (fun x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)))
    (𝓝 ξ₀)
    (𝓝 ((memLp_fourierExpRestrict Ω hΩ_fin ξ₀).toLp
      (fun x ↦ Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ))))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun ξ x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ))
      (memLp_fourierExpRestrict Ω hΩ_fin)
      (fun x ↦ Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ))
      (memLp_fourierExpRestrict Ω hΩ_fin ξ₀)]
  have hlim : Tendsto
      (fun ξ ↦ ∫⁻ x, ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
        Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ₑ ^ (2 : ℝ) ∂volume.restrict Ω)
      (𝓝 ξ₀) (𝓝 0) := by
    have hzero : (0 : ℝ≥0∞) = ∫⁻ _x, (0 : ℝ≥0∞) ∂volume.restrict Ω := by simp
    rw [hzero]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ≥0∞)) ?_ ?_ ?_ ?_
    · refine .of_forall fun ξ ↦ ?_
      have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) - Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ) := by fun_prop
      exact hc.measurable.eNorm.pow_const (2 : ℝ)
    · refine .of_forall fun ξ ↦ .of_forall fun x ↦ ?_
      have hle : ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
          Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) - Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖
            ≤ ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)‖ +
                ‖Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      have hen : ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
          Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ₑ ≤ 2 := by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
      calc ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
            Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ₑ ^ (2 : ℝ)
          ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hen zero_le_two
        _ = 4 := by norm_num
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)
    · refine .of_forall fun x ↦ ?_
      have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
            Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ₑ ^ (2 : ℝ) := by
        have h1 : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
              Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ) := by fun_prop
        exact (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp h1.eNorm
      simpa using hc.tendsto ξ₀
  have heq : (fun ξ ↦ eLpNorm
      ((fun x ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) -
        fun x ↦ Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)) 2 (volume.restrict Ω)) =
      fun ξ ↦ (∫⁻ x, ‖Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) -
        Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)‖ₑ ^ (2 : ℝ) ∂volume.restrict Ω) ^ (1 / 2 : ℝ) := by
    ext ξ
    have hc : Continuous
        ((fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) -
          fun x ↦ Complex.exp (Complex.I * ↑⟪ξ₀, x⟫_ℝ)) := by fun_prop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hc.aestronglyMeasurable]
    simp [Pi.sub_apply]
  rw [heq]
  have hrpow : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  exact hrpow.comp hlim

/-- **Restricted Fourier exponentials are overfilling on finite-measure Euclidean domains.**
For any measurable set `Ω ⊆ EuclideanSpace ℝ (Fin d)` with `volume Ω ≠ ∞`, the family
`fourierExpRestrictLp Ω hΩ_meas hΩ_fin` is overfilling in `Lp ℂ 2 (volume.restrict Ω)` with
respect to `(2π)⁻ᵈ • volume`. -/
theorem isOverfilling_fourierExpRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ∞) :
    IsOverfilling ℂ (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume)
      (fourierExpRestrictLp Ω hΩ_meas hΩ_fin) := by
  refine ⟨(continuous_fourierExpRestrictLp Ω hΩ_meas hΩ_fin).stronglyMeasurable, fun f ↦ ?_⟩
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator (f : EuclideanSpace ℝ (Fin d) → ℂ)
  have hf_mem_restrict : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) 2 (volume.restrict Ω) :=
    Lp.memLp f
  have hf₀_mem₂ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).2 hf_mem_restrict
  have hf₀_mem₁ : MemLp f₀ 1 volume :=
    hf₀_mem₂.mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ Set.indicator_of_notMem hx _) hΩ_fin one_le_two
  have hf₀_int : Integrable f₀ volume := memLp_one_iff_integrable.1 hf₀_mem₁
  have hinner_eq (ξ : EuclideanSpace ℝ (Fin d)) :
      ⟪fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ, f⟫_ℂ =
        𝓕 f₀ (((2 * Real.pi)⁻¹ : ℝ) • ξ) := by
    rw [L2.inner_def, Real.fourier_eq']
    have hae_res : (fun x ↦ ⟪(fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ :
          EuclideanSpace ℝ (Fin d) → ℂ) x,
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun x ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ((2 * Real.pi)⁻¹ : ℝ) • ξ⟫_ℝ) * Complex.I) *
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x := by
      filter_upwards [coeFn_fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ] with x hx
      rw [RCLike.inner_apply, hx, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, mul_comm ((f : EuclideanSpace ℝ (Fin d) → ℂ) x)]
      congr 2
      have hreal : ⟪x, ((2 * Real.pi)⁻¹ : ℝ) • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪ξ, x⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_comm]
      rw [hreal]
      push_cast
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      field_simp [hpi]
    rw [integral_congr_ae hae_res, ← integral_indicator hΩ_meas]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω <;> simp [f₀, hx, smul_eq_mul]
  have hF_mem₂ : MemLp (𝓕 f₀) 2 volume := hf₀_int.memLp_fourier_two hf₀_mem₂
  have hF_sq_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 f₀ η‖ ^ 2) volume :=
    hF_mem₂.integrable_norm_pow two_ne_zero
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h2pi_inv_ne : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h2pi_pos.ne'
  have hscaled_int : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 f₀ (((2 * Real.pi)⁻¹ : ℝ) • ξ)‖ ^ 2) volume :=
    hF_sq_int.comp_smul h2pi_inv_ne
  have hint_smul : Integrable
      (fun ξ ↦ ‖⟪fourierExpRestrictLp Ω hΩ_meas hΩ_fin ξ, f⟫_ℂ‖ ^ 2)
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume) := by
    simp_rw [hinner_eq]
    exact hscaled_int.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_smul, ?_⟩
  simp_rw [hinner_eq]
  rw [integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg h2pi_pos.le d)),
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 f₀ η‖ ^ 2) h2pi_pos.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero d h2pi_pos.ne'), one_smul]
  have hnorm_f₀ : eLpNorm f₀ 2 volume = eLpNorm f 2 (volume.restrict Ω) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ_meas.nullMeasurableSet
  have hplanch : eLpNorm (𝓕 f₀) 2 volume = eLpNorm f 2 (volume.restrict Ω) :=
    (hf₀_int.eLpNorm_fourier_two_eq hf₀_mem₂).trans hnorm_f₀
  rw [Lp.norm_def, ← hplanch,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hF_sq_int.aestronglyMeasurable,
    ← ENNReal.toReal_pow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF_mem₂.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  refine lintegral_congr fun η ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

end RestrictedFourier

section NegativeBenchmark

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H]
  {A : Type*} [MeasurableSpace A]

/-- **Nontriviality obstruction (negative benchmark).** On any nontrivial inner product space `H`,
the identically zero family `0 : A → H` is not overfilling for any measure `μ` on `A`. -/
theorem not_isOverfilling_zero (μ : Measure A) :
    ¬ IsOverfilling 𝕜 μ (0 : A → H) := by
  intro h
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.2 hf) 2
  have heq := h.norm_sq_eq_integral f
  simp only [Pi.zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero] at heq
  linarith

end NegativeBenchmark

end InnerProductSpace
