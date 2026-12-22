module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operator Reproducing Kernel Hilbert Spaces and Generalized Bessel Families

Functional-analytic foundations of operator reproducing kernel Hilbert spaces (ORKHS), Kolmogorov
feature-map representations, and generalized Bessel families (g-Bessel families) over `[RCLike 𝕜]`.

Given a family `L : Λ → H →L[𝕜] Y` of bounded linear operators between Hilbert spaces, `L` is
*norm-compatible* (`InnerProductSpace.IsNormCompatible L`) when `(∀ α, L α f = 0) → f = 0`. Its
*operator reproducing kernel* `InnerProductSpace.operatorReproducingKernel L α := (L α).adjoint`
satisfies `⟪f, operatorReproducingKernel L α ξ⟫_𝕜 = ⟪L α f, ξ⟫_𝕜`, and norm compatibility is
equivalent to density of `InnerProductSpace.operatorKernelSpan L` in `H`. The induced Hermitian
positive semidefinite kernel `InnerProductSpace.inducedOperatorKernel L` yields a canonical
isometric isomorphism `IsNormCompatible.toOfKernelEquiv` onto Mathlib's
`RKHS.OfKernel (inducedOperatorKernel L)`, and any dense feature map matching the Gram kernel
induces the Kolmogorov isometric isomorphism `IsNormCompatible.featureEquiv : H ≃ₗᵢ[𝕜] W`. Finally,
we construct the generalized analysis and synthesis operators for g-Bessel families
(`InnerProductSpace.IsGBesselFamily`) and prove finite-sum and `ℓ²` unit-sphere synthesis duality.

## Main declarations

* `InnerProductSpace.IsNormCompatible`, `InnerProductSpace.isNormCompatible_congr`,
  `RKHS.isNormCompatible_eval`: norm compatibility and unitary transfer.
* `InnerProductSpace.operatorReproducingKernel`, `InnerProductSpace.operatorKernelSpan`,
  `InnerProductSpace.inner_operatorReproducingKernel_right`,
  `InnerProductSpace.eq_operatorReproducingKernel_of_inner_eq`,
  `InnerProductSpace.isNormCompatible_iff_dense_span_operatorReproducingKernel`,
  `RKHS.operatorReproducingKernel_eval_eq_kerFun`: operator reproducing kernel and density.
* `InnerProductSpace.inducedOperatorKernel`, `InnerProductSpace.posSemidef_inducedOperatorKernel`,
  `InnerProductSpace.IsNormCompatible.toOfKernelEquiv`: induced positive kernel and `RKHS.OfKernel`
  isometry.
* `InnerProductSpace.IsDenseFeatureMap`,
  `InnerProductSpace.IsDenseFeatureMap.eq_zero_of_forall_adjoint_eq_zero`,
  `InnerProductSpace.IsNormCompatible.featureEquiv`: dense feature maps and Kolmogorov isometry.
* `InnerProductSpace.IsGBesselFamily`, `InnerProductSpace.IsGBesselFamily.gAnalysisCLM`,
  `InnerProductSpace.IsGBesselFamily.gSynthesisCLM`,
  `InnerProductSpace.IsGBesselFamily.hasSum_gSynthesisCLM`,
  `InnerProductSpace.isGBesselFamily_of_finset_synthesis_le`,
  `InnerProductSpace.isGBesselFamily_of_unitSphere_synthesis_le`,
  `InnerProductSpace.isGBesselFamily_sq_tfae`: g-Bessel families, analysis/synthesis operators, and
  unit-sphere synthesis duality.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace lp

namespace InnerProductSpace

/-! ### 1. Norm compatibility and operator reproducing kernels -/

section NormCompatible

variable {𝕜 Λ H Y : Type*} [Semiring 𝕜]
variable [AddCommMonoid H] [Module 𝕜 H] [TopologicalSpace H]
variable [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- A family `L : Λ → H →L[𝕜] Y` of continuous linear operators is *norm-compatible* (point
separating) if `L α f = 0` for all `α : Λ` implies `f = 0`. -/
def IsNormCompatible (L : Λ → H →L[𝕜] Y) : Prop :=
  ∀ f : H, (∀ α, L α f = 0) → f = 0

/-- Definitional unfolding of `IsNormCompatible`. -/
theorem isNormCompatible_def (L : Λ → H →L[𝕜] Y) :
    IsNormCompatible L ↔ ∀ f : H, (∀ α, L α f = 0) → f = 0 := by
  rfl

@[simp, grind =]
theorem isNormCompatible_iff (L : Λ → H →L[𝕜] Y) :
    IsNormCompatible L ↔ ∀ f : H, (∀ α, L α f = 0) → f = 0 := by
  rfl

/-- If `L` is norm-compatible and `L α f = 0` for all `α`, then `f = 0`. -/
theorem IsNormCompatible.eq_zero_of_forall {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    {f : H} (hf : ∀ α, L α f = 0) : f = 0 :=
  hL f hf

/-- A constant family of identity operators on a nonempty index set is norm-compatible. -/
theorem isNormCompatible_const_id [Nonempty Λ] :
    IsNormCompatible (fun _ : Λ ↦ ContinuousLinearMap.id 𝕜 H) := by
  intro f hf
  obtain ⟨α⟩ := ‹Nonempty Λ›
  exact hf α

/-- The zero operator family is never norm-compatible on a nontrivial carrier. -/
theorem not_isNormCompatible_zero [Nontrivial H] :
    ¬ IsNormCompatible (fun _ : Λ ↦ (0 : H →L[𝕜] Y)) := by
  intro hL
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  exact hf (hL f fun _ ↦ rfl)

end NormCompatible

section NormCompatibleGroup

variable {𝕜 Λ H Y : Type*} [Ring 𝕜]
variable [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
variable [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- A norm-compatible family of continuous linear operators separates points of `H`. -/
theorem IsNormCompatible.ext {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L) {f g : H}
    (h : ∀ α, L α f = L α g) : f = g := by
  apply sub_eq_zero.mp
  refine hL (f - g) fun α ↦ ?_
  rw [map_sub, h α, sub_self]

/-- Norm compatibility is equivalent to injectivity of the evaluation map `f ↦ (α ↦ L α f)`. -/
theorem isNormCompatible_iff_injective (L : Λ → H →L[𝕜] Y) :
    IsNormCompatible L ↔ Function.Injective (fun f α ↦ L α f) := by
  refine ⟨fun hL f g hfg ↦ hL.ext fun α ↦ congrFun hfg α, fun hinj f hf ↦ hinj ?_⟩
  ext α
  simp [hf α]

end NormCompatibleGroup

section NormCompatibleTransfer

variable {𝕜 Λ H H' Y Y' : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [NormedSpace 𝕜 H]
variable [NormedAddCommGroup H'] [NormedSpace 𝕜 H']
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

/-- Norm compatibility is invariant under precomposition with a linear isometry equivalence. -/
theorem isNormCompatible_comp_linearIsometryEquiv_iff (L : Λ → H →L[𝕜] Y) (e : H' ≃ₗᵢ[𝕜] H) :
    IsNormCompatible (fun α ↦ (L α).comp e.toLinearIsometry.toContinuousLinearMap) ↔
      IsNormCompatible L := by
  refine ⟨fun hL f hf ↦ ?_, fun hL f hf ↦ ?_⟩
  · have h0 : e.symm f = 0 := hL (e.symm f) fun α ↦ by
      simpa [ContinuousLinearMap.comp_apply] using hf α
    simpa using congrArg e h0
  · exact e.injective (by simpa using hL (e f) fun α ↦ hf α)

/-- Norm compatibility is invariant under postcomposition with a linear isometry equivalence. -/
theorem isNormCompatible_linearIsometryEquiv_comp_iff (L : Λ → H →L[𝕜] Y) (e : Y ≃ₗᵢ[𝕜] Y') :
    IsNormCompatible (fun α ↦ e.toLinearIsometry.toContinuousLinearMap.comp (L α)) ↔
      IsNormCompatible L := by
  refine ⟨fun hL f hf ↦ hL f fun α ↦ ?_, fun hL f hf ↦ hL f fun α ↦ ?_⟩
  · simp [ContinuousLinearMap.comp_apply, hf α]
  · exact e.injective (by simpa [ContinuousLinearMap.comp_apply] using hf α)

/-- Norm compatibility is invariant under conjugation by linear isometry equivalences on both the
domain and codomain. -/
theorem isNormCompatible_congr (L : Λ → H →L[𝕜] Y) (eH : H' ≃ₗᵢ[𝕜] H) (eY : Y ≃ₗᵢ[𝕜] Y') :
    IsNormCompatible (fun α ↦
      eY.toLinearIsometry.toContinuousLinearMap.comp
        ((L α).comp eH.toLinearIsometry.toContinuousLinearMap)) ↔ IsNormCompatible L := by
  rw [isNormCompatible_linearIsometryEquiv_comp_iff, isNormCompatible_comp_linearIsometryEquiv_iff]

end NormCompatibleTransfer

/-- Positive non-vacuity witness for `IsNormCompatible` on the nontrivial carrier `𝕜`. -/
theorem exists_isNormCompatible (𝕜 : Type*) [RCLike 𝕜] :
    ∃ L : ℕ → 𝕜 →L[𝕜] 𝕜, IsNormCompatible L :=
  ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜, isNormCompatible_const_id⟩

/-- Negative non-tautology witness for `IsNormCompatible` on the nontrivial carrier `𝕜`. -/
theorem exists_not_isNormCompatible (𝕜 : Type*) [RCLike 𝕜] :
    ∃ L : ℕ → 𝕜 →L[𝕜] 𝕜, ¬ IsNormCompatible L :=
  ⟨fun _ ↦ 0, not_isNormCompatible_zero⟩

section RKHSBridge

variable {𝕜 Λ H Y : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- Auxiliary local `RKHS` structure induced on `H` by a norm-compatible family `L`. -/
@[instance_reducible]
private def rkhsOfIsNormCompatible {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L) :
    RKHS 𝕜 H Λ Y where
  coeCLM := ContinuousLinearMap.pi L
  coeCLM_injective := by
    intro f g hfg
    exact hL.ext fun α ↦ congrFun hfg α

private lemma eval_rkhsOfIsNormCompatible {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L) (α : Λ) :
    @RKHS.eval 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) α = L α := by
  ext f
  rw [@RKHS.eval_apply 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) α f]
  rfl

end RKHSBridge

section OperatorReproducingKernel

variable {𝕜 Λ H Y : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- The operator reproducing kernel associated with a family `L : Λ → H →L[𝕜] Y`, defined at index
`α : Λ` as the Hilbert-space adjoint `(L α).adjoint : Y →L[𝕜] H`. -/
def operatorReproducingKernel (L : Λ → H →L[𝕜] Y) (α : Λ) : Y →L[𝕜] H :=
  (L α).adjoint

/-- Definitional unfolding of `operatorReproducingKernel`. -/
theorem operatorReproducingKernel_def (L : Λ → H →L[𝕜] Y) (α : Λ) :
    operatorReproducingKernel L α = (L α).adjoint := by
  rfl

@[simp, grind =]
theorem operatorReproducingKernel_apply (L : Λ → H →L[𝕜] Y) (α : Λ) (ξ : Y) :
    operatorReproducingKernel L α ξ = (L α).adjoint ξ := by
  rfl

/-- Taking the adjoint of the operator reproducing kernel recovers `L α`. -/
@[simp]
theorem adjoint_operatorReproducingKernel (L : Λ → H →L[𝕜] Y) (α : Λ) :
    (operatorReproducingKernel L α).adjoint = L α := by
  rw [operatorReproducingKernel_def, ContinuousLinearMap.adjoint_adjoint]

/-- Right reproducing identity: `⟪f, operatorReproducingKernel L α ξ⟫_𝕜 = ⟪L α f, ξ⟫_𝕜`. -/
theorem inner_operatorReproducingKernel_right (L : Λ → H →L[𝕜] Y) (α : Λ) (f : H) (ξ : Y) :
    ⟪f, operatorReproducingKernel L α ξ⟫_𝕜 = ⟪L α f, ξ⟫_𝕜 := by
  rw [operatorReproducingKernel_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Left reproducing identity: `⟪operatorReproducingKernel L α ξ, f⟫_𝕜 = ⟪ξ, L α f⟫_𝕜`. -/
theorem inner_operatorReproducingKernel_left (L : Λ → H →L[𝕜] Y) (α : Λ) (ξ : Y) (f : H) :
    ⟪operatorReproducingKernel L α ξ, f⟫_𝕜 = ⟪ξ, L α f⟫_𝕜 := by
  rw [operatorReproducingKernel_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Pointwise uniqueness of the operator reproducing kernel from the reproducing identity. -/
theorem eq_operatorReproducingKernel_apply_of_inner_eq (L : Λ → H →L[𝕜] Y) (α : Λ) (ξ : Y) {u : H}
    (hu : ∀ f : H, ⟪f, u⟫_𝕜 = ⟪L α f, ξ⟫_𝕜) : u = operatorReproducingKernel L α ξ := by
  refine ext_inner_left 𝕜 fun f ↦ ?_
  rw [hu f, inner_operatorReproducingKernel_right]

/-- Operator uniqueness of the operator reproducing kernel from the reproducing identity. -/
theorem eq_operatorReproducingKernel_of_inner_eq (L : Λ → H →L[𝕜] Y) (α : Λ) {K : Y →L[𝕜] H}
    (hK : ∀ f : H, ∀ ξ : Y, ⟪f, K ξ⟫_𝕜 = ⟪L α f, ξ⟫_𝕜) : K = operatorReproducingKernel L α := by
  ext ξ
  exact eq_operatorReproducingKernel_apply_of_inner_eq L α ξ (fun f ↦ hK f ξ)

/-- The linear span in `H` generated by all operator reproducing kernel elements
`operatorReproducingKernel L α ξ` for `α : Λ` and `ξ : Y`. -/
def operatorKernelSpan (L : Λ → H →L[𝕜] Y) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {operatorReproducingKernel L α ξ | (α : Λ) (ξ : Y)}

/-- Definitional unfolding of `operatorKernelSpan`. -/
theorem operatorKernelSpan_def (L : Λ → H →L[𝕜] Y) :
    operatorKernelSpan L = Submodule.span 𝕜 {operatorReproducingKernel L α ξ | (α : Λ) (ξ : Y)} :=
  by rfl

/-- Every kernel element `operatorReproducingKernel L α ξ` belongs to `operatorKernelSpan L`. -/
theorem mem_operatorKernelSpan_of (L : Λ → H →L[𝕜] Y) (α : Λ) (ξ : Y) :
    operatorReproducingKernel L α ξ ∈ operatorKernelSpan L :=
  Submodule.subset_span ⟨α, ξ, rfl⟩

/-- An element `f : H` is orthogonal to `operatorKernelSpan L` if and only if `L α f = 0` for all
`α : Λ`. -/
theorem mem_orthogonal_operatorKernelSpan_iff (L : Λ → H →L[𝕜] Y) (f : H) :
    f ∈ (operatorKernelSpan L)ᗮ ↔ ∀ α, L α f = 0 := by
  rw [operatorKernelSpan_def, Submodule.mem_orthogonal]
  refine ⟨fun hf α ↦ ?_, fun hf u hu ↦ ?_⟩
  · refine ext_inner_left 𝕜 fun ξ ↦ ?_
    rw [inner_zero_right, ← inner_operatorReproducingKernel_left]
    exact hf _ (Submodule.subset_span ⟨α, ξ, rfl⟩)
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨α, ξ, rfl⟩
      rw [inner_operatorReproducingKernel_left, hf α, inner_zero_right]
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]

/-- A family `L : Λ → H →L[𝕜] Y` is norm-compatible if and only if the linear span of its operator
reproducing kernel elements is dense in `H`. -/
theorem isNormCompatible_iff_dense_span_operatorReproducingKernel (L : Λ → H →L[𝕜] Y) :
    IsNormCompatible L ↔
      Dense (Submodule.span 𝕜 {operatorReproducingKernel L α ξ | (α : Λ) (ξ : Y)} : Set H) := by
  rw [← operatorKernelSpan_def, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure,
    Submodule.eq_bot_iff, isNormCompatible_def]
  constructor
  · intro hL f hf
    exact hL f ((mem_orthogonal_operatorKernelSpan_iff L f).mp hf)
  · intro hbot f hf
    exact hbot f ((mem_orthogonal_operatorKernelSpan_iff L f).mpr hf)

/-- A family `L : Λ → H →L[𝕜] Y` is norm-compatible if and only if `operatorKernelSpan L` is dense
in `H`. -/
theorem isNormCompatible_iff_dense_operatorKernelSpan (L : Λ → H →L[𝕜] Y) :
    IsNormCompatible L ↔ Dense (operatorKernelSpan L : Set H) :=
  isNormCompatible_iff_dense_span_operatorReproducingKernel L

/-! ### 2. Induced positive operator-valued kernel and canonical `RKHS.OfKernel` isomorphism -/

/-- The operator-valued kernel matrix induced by `L : Λ → H →L[𝕜] Y`, whose `(β, α)`-entry is
`(L β).comp (L α).adjoint`, matching Mathlib's `RKHS.kernel` convention. -/
def inducedOperatorKernel (L : Λ → H →L[𝕜] Y) : Matrix Λ Λ (Y →L[𝕜] Y) :=
  Matrix.of fun β α ↦ (L β).comp (L α).adjoint

/-- Definitional unfolding of `inducedOperatorKernel`. -/
theorem inducedOperatorKernel_def (L : Λ → H →L[𝕜] Y) :
    inducedOperatorKernel L = Matrix.of fun β α ↦ (L β).comp (L α).adjoint := by
  rfl

@[simp, grind =]
theorem inducedOperatorKernel_apply (L : Λ → H →L[𝕜] Y) (β α : Λ) :
    inducedOperatorKernel L β α = (L β).comp (L α).adjoint := by
  rfl

/-- Inner-product representation of `inducedOperatorKernel` via `operatorReproducingKernel`. -/
theorem inner_inducedOperatorKernel (L : Λ → H →L[𝕜] Y) (β α : Λ) (ξ η : Y) :
    ⟪inducedOperatorKernel L β α ξ, η⟫_𝕜 =
      ⟪operatorReproducingKernel L α ξ, operatorReproducingKernel L β η⟫_𝕜 := by
  rw [inducedOperatorKernel_apply, ContinuousLinearMap.comp_apply,
    ← operatorReproducingKernel_apply L α ξ, ← inner_operatorReproducingKernel_right]

/-- The induced operator-valued kernel matrix is Hermitian. -/
theorem isHermitian_inducedOperatorKernel (L : Λ → H →L[𝕜] Y) :
    (inducedOperatorKernel L).IsHermitian := by
  ext β α
  simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp]

/-- The induced operator-valued kernel matrix is positive semidefinite in Mathlib's
`Matrix.PosSemidef` sense. -/
theorem posSemidef_inducedOperatorKernel (L : Λ → H →L[𝕜] Y) :
    (inducedOperatorKernel L).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨isHermitian_inducedOperatorKernel L, fun v ↦ ?_⟩
  have hsum :
      (v.sum fun α ξ ↦ v.sum fun β η ↦ ⟪inducedOperatorKernel L β α ξ, η⟫_𝕜) =
        ⟪v.sum fun α ξ ↦ operatorReproducingKernel L α ξ,
          v.sum fun β η ↦ operatorReproducingKernel L β η⟫_𝕜 := by
    simp_rw [inner_inducedOperatorKernel, Finsupp.sum_inner, Finsupp.inner_sum]
  rw [hsum]
  exact inner_self_nonneg

/-- `Fact` instance recording positive semidefiniteness of `inducedOperatorKernel L`, enabling
Mathlib's `RKHS.OfKernel (inducedOperatorKernel L)` construction. -/
instance instFactPosSemidefInducedOperatorKernel (L : Λ → H →L[𝕜] Y) :
    Fact (inducedOperatorKernel L).PosSemidef :=
  ⟨posSemidef_inducedOperatorKernel L⟩

private lemma kerFun_rkhsOfIsNormCompatible {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (α : Λ) :
    @RKHS.kerFun 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ α =
      operatorReproducingKernel L α := by
  rw [@RKHS.kerFun_eq_adjoint_eval 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ α,
    eval_rkhsOfIsNormCompatible hL α, operatorReproducingKernel_def]

private lemma kernel_rkhsOfIsNormCompatible {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L) :
    @RKHS.kernel 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ = inducedOperatorKernel L := by
  ext β α ξ
  rw [@RKHS.kernel_apply 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ β α,
    kerFun_rkhsOfIsNormCompatible hL β, kerFun_rkhsOfIsNormCompatible hL α,
    adjoint_operatorReproducingKernel, inducedOperatorKernel_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    operatorReproducingKernel_apply]

/-- Canonical linear isometry equivalence from a Hilbert space `H` equipped with a norm-compatible
operator family `L : Λ → H →L[𝕜] Y` onto Mathlib's `RKHS.OfKernel (inducedOperatorKernel L)`. -/
def IsNormCompatible.toOfKernelEquiv {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L) :
    H ≃ₗᵢ[𝕜] RKHS.OfKernel (inducedOperatorKernel L) :=
  @RKHS.equiv 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _
    (RKHS.OfKernel (inducedOperatorKernel L)) _ _ _ _
    (by rw [kernel_rkhsOfIsNormCompatible hL, RKHS.OfKernel.kernel_ofKernel])

/-- Evaluating `hL.toOfKernelEquiv f` as a function `Λ → Y` at `α` yields `L α f`. -/
@[simp]
theorem IsNormCompatible.coe_toOfKernelEquiv {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (f : H) (α : Λ) : (hL.toOfKernelEquiv f : Λ → Y) α = L α f := by
  have hcoe := @RKHS.coe_equiv 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _
    (RKHS.OfKernel (inducedOperatorKernel L)) _ _ _ _
    (by rw [kernel_rkhsOfIsNormCompatible hL, RKHS.OfKernel.kernel_ofKernel]) f
  exact congrFun hcoe α

/-- The canonical isomorphism `hL.toOfKernelEquiv` maps `operatorReproducingKernel L α ξ` to
Mathlib's kernel function `RKHS.kerFun (RKHS.OfKernel (inducedOperatorKernel L)) α ξ`. -/
theorem IsNormCompatible.toOfKernelEquiv_operatorReproducingKernel {L : Λ → H →L[𝕜] Y}
    (hL : IsNormCompatible L) (α : Λ) (ξ : Y) :
    hL.toOfKernelEquiv (operatorReproducingKernel L α ξ) =
      RKHS.kerFun (RKHS.OfKernel (inducedOperatorKernel L)) α ξ := by
  have hker := @RKHS.equiv_kerFun 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _
    (RKHS.OfKernel (inducedOperatorKernel L)) _ _ _ _
    (by rw [kernel_rkhsOfIsNormCompatible hL, RKHS.OfKernel.kernel_ofKernel]) α ξ
  simpa [IsNormCompatible.toOfKernelEquiv, kerFun_rkhsOfIsNormCompatible hL α] using hker

/-- The inverse isomorphism `hL.toOfKernelEquiv.symm` maps Mathlib kernel functions back to
`operatorReproducingKernel L α ξ`. -/
theorem IsNormCompatible.toOfKernelEquiv_symm_kerFun {L : Λ → H →L[𝕜] Y}
    (hL : IsNormCompatible L) (α : Λ) (ξ : Y) :
    hL.toOfKernelEquiv.symm (RKHS.kerFun (RKHS.OfKernel (inducedOperatorKernel L)) α ξ) =
      operatorReproducingKernel L α ξ := by
  rw [← hL.toOfKernelEquiv_operatorReproducingKernel α ξ,
    LinearIsometryEquiv.symm_apply_apply]

end OperatorReproducingKernel

/-! ### 3. Feature-map representation and Kolmogorov isometry -/

section FeatureMap

variable {𝕜 Λ Y W : Type*} [Semiring 𝕜]
variable [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
variable [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]

/-- A family of continuous linear operators `Φ : Λ → Y →L[𝕜] W` is a *dense feature map* if the
linear span of `{Φ α ξ | (α : Λ) (ξ : Y)}` is dense in `W`. -/
def IsDenseFeatureMap (Φ : Λ → Y →L[𝕜] W) : Prop :=
  Dense (Submodule.span 𝕜 {Φ α ξ | (α : Λ) (ξ : Y)} : Set W)

/-- Definitional unfolding of `IsDenseFeatureMap`. -/
theorem isDenseFeatureMap_def (Φ : Λ → Y →L[𝕜] W) :
    IsDenseFeatureMap Φ ↔ Dense (Submodule.span 𝕜 {Φ α ξ | (α : Λ) (ξ : Y)} : Set W) := by
  rfl

@[simp, grind =]
theorem isDenseFeatureMap_iff (Φ : Λ → Y →L[𝕜] W) :
    IsDenseFeatureMap Φ ↔ Dense (Submodule.span 𝕜 {Φ α ξ | (α : Λ) (ξ : Y)} : Set W) := by
  rfl

/-- A constant family of identity operators on a nonempty index set is a dense feature map. -/
theorem isDenseFeatureMap_const_id [Nonempty Λ] :
    IsDenseFeatureMap (fun _ : Λ ↦ ContinuousLinearMap.id 𝕜 W) := by
  obtain ⟨α⟩ := ‹Nonempty Λ›
  rw [isDenseFeatureMap_def]
  have htop : Submodule.span 𝕜
      {(ContinuousLinearMap.id 𝕜 W) ξ | (_ : Λ) (ξ : W)} = (⊤ : Submodule 𝕜 W) := by
    rw [eq_top_iff]
    intro w _
    exact Submodule.subset_span ⟨α, w, rfl⟩
  rw [htop]
  exact dense_univ

end FeatureMap

section FeatureMapNormed

variable {𝕜 Λ Y W : Type*} [Semiring 𝕜]
variable [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
variable [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W] [T1Space W]

/-- The zero operator family is never a dense feature map on a nontrivial `T1Space` carrier. -/
theorem not_isDenseFeatureMap_zero [Nontrivial W] :
    ¬ IsDenseFeatureMap (fun _ : Λ ↦ (0 : Y →L[𝕜] W)) := by
  intro hΦ
  have hbot : Submodule.span 𝕜 {(0 : Y →L[𝕜] W) ξ | (_ : Λ) (ξ : Y)} = (⊥ : Submodule 𝕜 W) := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨_, _, rfl⟩
    simp
  rw [isDenseFeatureMap_def, hbot] at hΦ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hcl : closure ((⊥ : Submodule 𝕜 W) : Set W) = Set.univ := hΦ.closure_eq
  have hclosed : IsClosed ((⊥ : Submodule 𝕜 W) : Set W) := by
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  rw [hclosed.closure_eq] at hcl
  have hmem : w ∈ ((⊥ : Submodule 𝕜 W) : Set W) := by
    rw [hcl]
    trivial
  exact hw hmem

end FeatureMapNormed

/-- Positive non-vacuity witness for `IsDenseFeatureMap` on the nontrivial carrier `𝕜`. -/
theorem exists_isDenseFeatureMap (𝕜 : Type*) [RCLike 𝕜] :
    ∃ Φ : ℕ → 𝕜 →L[𝕜] 𝕜, IsDenseFeatureMap Φ :=
  ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜, isDenseFeatureMap_const_id⟩

/-- Negative non-tautology witness for `IsDenseFeatureMap` on the nontrivial carrier `𝕜`. -/
theorem exists_not_isDenseFeatureMap (𝕜 : Type*) [RCLike 𝕜] :
    ∃ Φ : ℕ → 𝕜 →L[𝕜] 𝕜, ¬ IsDenseFeatureMap Φ :=
  ⟨fun _ ↦ 0, not_isDenseFeatureMap_zero⟩

section FeatureMapHilbert

variable {𝕜 Λ H Y W : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
variable [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- A feature map `Φ : Λ → Y →L[𝕜] W` is dense if and only if its adjoint family
`α ↦ (Φ α).adjoint` is norm-compatible. -/
theorem isDenseFeatureMap_iff_isNormCompatible_adjoint (Φ : Λ → Y →L[𝕜] W) :
    IsDenseFeatureMap Φ ↔ IsNormCompatible (fun α ↦ (Φ α).adjoint) := by
  rw [isNormCompatible_iff_dense_span_operatorReproducingKernel, isDenseFeatureMap_def]
  have hset : {operatorReproducingKernel (fun α ↦ (Φ α).adjoint) α ξ | (α : Λ) (ξ : Y)} =
      {Φ α ξ | (α : Λ) (ξ : Y)} := by
    ext w
    simp [operatorReproducingKernel_apply, ContinuousLinearMap.adjoint_adjoint]
  rw [hset]

/-- A feature map `Φ : Λ → Y →L[𝕜] W` is dense if and only if the adjoint operators
`(Φ α).adjoint` jointly separate points of `W`. -/
theorem IsDenseFeatureMap.eq_zero_of_forall_adjoint_eq_zero (Φ : Λ → Y →L[𝕜] W) :
    IsDenseFeatureMap Φ ↔ ∀ u : W, (∀ α, (Φ α).adjoint u = 0) → u = 0 :=
  (isDenseFeatureMap_iff_isNormCompatible_adjoint Φ).trans (isNormCompatible_def _)

variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma kernel_rkhs_eq_of_gram {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    {Φ : Λ → Y →L[𝕜] W} (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α)) :
    @RKHS.kernel 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ =
      @RKHS.kernel 𝕜 _ Λ Y _ _ W _ _
        (rkhsOfIsNormCompatible ((isDenseFeatureMap_iff_isNormCompatible_adjoint Φ).mp hΦ))
        _ _ := by
  rw [kernel_rkhsOfIsNormCompatible hL, kernel_rkhsOfIsNormCompatible]
  ext β α ξ
  simpa [inducedOperatorKernel_apply, operatorReproducingKernel_def,
    ContinuousLinearMap.adjoint_adjoint] using
    congrArg (fun T : Y →L[𝕜] Y ↦ T ξ) (hgram α β)

/-- Kolmogorov isometric isomorphism: given a norm-compatible family `L : Λ → H →L[𝕜] Y` and a
dense feature map `Φ : Λ → Y →L[𝕜] W` matching the operator-valued Gram kernel
`(L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α)`, there is a canonical
linear isometry equivalence `H ≃ₗᵢ[𝕜] W` sending `operatorReproducingKernel L α ξ` to `Φ α ξ` and
intertwining `L α` with `(Φ α).adjoint`. -/
def IsNormCompatible.featureEquiv {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α)) :
    H ≃ₗᵢ[𝕜] W :=
  @RKHS.equiv 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ W _ _ _
    (rkhsOfIsNormCompatible ((isDenseFeatureMap_iff_isNormCompatible_adjoint Φ).mp hΦ))
    (kernel_rkhs_eq_of_gram hL hΦ hgram)

/-- `featureEquiv` sends each operator reproducing kernel element `operatorReproducingKernel L α ξ`
to the feature vector `Φ α ξ`. -/
theorem IsNormCompatible.featureEquiv_operatorReproducingKernel {L : Λ → H →L[𝕜] Y}
    (hL : IsNormCompatible L) (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α))
    (α : Λ) (ξ : Y) :
    hL.featureEquiv Φ hΦ hgram (operatorReproducingKernel L α ξ) = Φ α ξ := by
  have hker := @RKHS.equiv_kerFun 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ W _ _ _
    (rkhsOfIsNormCompatible ((isDenseFeatureMap_iff_isNormCompatible_adjoint Φ).mp hΦ))
    (kernel_rkhs_eq_of_gram hL hΦ hgram) α ξ
  simpa [IsNormCompatible.featureEquiv, kerFun_rkhsOfIsNormCompatible,
    operatorReproducingKernel_apply, ContinuousLinearMap.adjoint_adjoint] using hker

/-- `featureEquiv` intertwines `L α` with `(Φ α).adjoint`: for every `f : H` and `α : Λ`,
`(Φ α).adjoint (hL.featureEquiv Φ hΦ hgram f) = L α f`. -/
theorem IsNormCompatible.adjoint_apply_featureEquiv {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α))
    (f : H) (α : Λ) :
    (Φ α).adjoint (hL.featureEquiv Φ hΦ hgram f) = L α f := by
  have hcoe := @RKHS.coe_equiv 𝕜 _ Λ Y _ _ H _ _ (rkhsOfIsNormCompatible hL) _ _ W _ _ _
    (rkhsOfIsNormCompatible ((isDenseFeatureMap_iff_isNormCompatible_adjoint Φ).mp hΦ))
    (kernel_rkhs_eq_of_gram hL hΦ hgram) f
  exact congrFun hcoe α

/-- The inverse of `featureEquiv` maps `Φ α ξ` back to `operatorReproducingKernel L α ξ`. -/
theorem IsNormCompatible.featureEquiv_symm_apply {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α))
    (α : Λ) (ξ : Y) :
    (hL.featureEquiv Φ hΦ hgram).symm (Φ α ξ) = operatorReproducingKernel L α ξ := by
  rw [← hL.featureEquiv_operatorReproducingKernel Φ hΦ hgram α ξ,
    LinearIsometryEquiv.symm_apply_apply]

/-- Applying `L α` to the inverse image `(hL.featureEquiv Φ hΦ hgram).symm w` yields
`(Φ α).adjoint w`. -/
theorem IsNormCompatible.apply_featureEquiv_symm {L : Λ → H →L[𝕜] Y} (hL : IsNormCompatible L)
    (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α))
    (w : W) (α : Λ) :
    L α ((hL.featureEquiv Φ hΦ hgram).symm w) = (Φ α).adjoint w := by
  simpa using (hL.adjoint_apply_featureEquiv Φ hΦ hgram
    ((hL.featureEquiv Φ hΦ hgram).symm w) α).symm

/-- Uniqueness of `featureEquiv`: any continuous linear map `U : H →L[𝕜] W` sending every
`operatorReproducingKernel L α ξ` to `Φ α ξ` coincides with `hL.featureEquiv Φ hΦ hgram`. -/
theorem IsNormCompatible.eq_featureEquiv_of_map_operatorReproducingKernel {L : Λ → H →L[𝕜] Y}
    (hL : IsNormCompatible L) (Φ : Λ → Y →L[𝕜] W) (hΦ : IsDenseFeatureMap Φ)
    (hgram : ∀ α β, (L β).comp (operatorReproducingKernel L α) = (Φ β).adjoint.comp (Φ α))
    {U : H →L[𝕜] W} (hU : ∀ α ξ, U (operatorReproducingKernel L α ξ) = Φ α ξ) :
    U = (hL.featureEquiv Φ hΦ hgram).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext_on
    ((isNormCompatible_iff_dense_span_operatorReproducingKernel L).mp hL) ?_
  rintro _ ⟨α, ξ, rfl⟩
  exact (hU α ξ).trans (hL.featureEquiv_operatorReproducingKernel Φ hΦ hgram α ξ).symm

end FeatureMapHilbert

/-! ### 4. Generalized Bessel families and operator analysis/synthesis -/

section GBessel

variable {𝕜 J H Y : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [NormedSpace 𝕜 H]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜) in
/-- A family `L : J → H →L[𝕜] Y` of continuous linear operators is a *generalized Bessel family*
(g-Bessel family) with Bessel bound `B : ℝ` if `0 ≤ B` and for every `f : H`, the series
`∑' j, ‖L j f‖ ^ 2` converges with sum at most `B * ‖f‖ ^ 2`. -/
def IsGBesselFamily (L : J → H →L[𝕜] Y) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Summable (fun j ↦ ‖L j f‖ ^ 2) ∧ (∑' j, ‖L j f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional unfolding of `IsGBesselFamily`. -/
theorem isGBesselFamily_def (L : J → H →L[𝕜] Y) (B : ℝ) :
    IsGBesselFamily 𝕜 L B ↔
      0 ≤ B ∧ ∀ f : H, Summable (fun j ↦ ‖L j f‖ ^ 2) ∧ (∑' j, ‖L j f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem isGBesselFamily_iff (L : J → H →L[𝕜] Y) (B : ℝ) :
    IsGBesselFamily 𝕜 L B ↔
      0 ≤ B ∧ ∀ f : H, Summable (fun j ↦ ‖L j f‖ ^ 2) ∧ (∑' j, ‖L j f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  rfl

/-- The Bessel bound of a g-Bessel family is nonnegative. -/
theorem IsGBesselFamily.nonneg {L : J → H →L[𝕜] Y} {B : ℝ} (hB : IsGBesselFamily 𝕜 L B) :
    0 ≤ B :=
  hB.1

/-- For a g-Bessel family `L`, `j ↦ ‖L j f‖ ^ 2` is summable for every `f : H`. -/
theorem IsGBesselFamily.summable {L : J → H →L[𝕜] Y} {B : ℝ} (hB : IsGBesselFamily 𝕜 L B) (f : H) :
    Summable (fun j ↦ ‖L j f‖ ^ 2) :=
  (hB.2 f).1

/-- Bessel inequality for a g-Bessel family: `∑' j, ‖L j f‖ ^ 2 ≤ B * ‖f‖ ^ 2`. -/
theorem IsGBesselFamily.tsum_norm_sq_le {L : J → H →L[𝕜] Y} {B : ℝ} (hB : IsGBesselFamily 𝕜 L B)
    (f : H) : (∑' j, ‖L j f‖ ^ 2) ≤ B * ‖f‖ ^ 2 :=
  (hB.2 f).2

/-- Monotonicity of the Bessel bound. -/
theorem IsGBesselFamily.mono {L : J → H →L[𝕜] Y} {B B' : ℝ} (hB : IsGBesselFamily 𝕜 L B)
    (hBB' : B ≤ B') : IsGBesselFamily 𝕜 L B' := by
  refine ⟨hB.nonneg.trans hBB', fun f ↦ ⟨hB.summable f, ?_⟩⟩
  exact (hB.tsum_norm_sq_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))

/-- Finite-sum characterization of g-Bessel families. -/
theorem isGBesselFamily_iff_forall_sum_le (L : J → H →L[𝕜] Y) (B : ℝ) :
    IsGBesselFamily 𝕜 L B ↔
      0 ≤ B ∧ ∀ f : H, ∀ s : Finset J, ∑ j ∈ s, ‖L j f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  refine ⟨fun hB ↦ ⟨hB.nonneg, fun f s ↦ ?_⟩, fun ⟨hB0, hsum⟩ ↦ ⟨hB0, fun f ↦ ?_⟩⟩
  · exact ((hB.summable f).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans (hB.tsum_norm_sq_le f)
  · have hsm : Summable (fun j ↦ ‖L j f‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (hsum f)
    exact ⟨hsm, hsm.tsum_le_of_sum_le (hsum f)⟩

/-- Every constant family of identity operators on `Fin n` is a g-Bessel family with bound `n`. -/
theorem isGBesselFamily_const_id_fin (n : ℕ) :
    IsGBesselFamily 𝕜 (fun _ : Fin n ↦ ContinuousLinearMap.id 𝕜 H) (n : ℝ) := by
  refine ⟨Nat.cast_nonneg n, fun f ↦ ⟨Summable.of_finite, ?_⟩⟩
  simp [tsum_fintype]

/-- The constant family of identity operators on `ℕ` is not g-Bessel for any bound `B : ℝ` when
`H` is nontrivial. -/
theorem not_isGBesselFamily_const_id_nat [Nontrivial H] (B : ℝ) :
    ¬ IsGBesselFamily 𝕜 (fun _ : ℕ ↦ ContinuousLinearMap.id 𝕜 H) B := by
  intro hB
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have hsm : Summable (fun _ : ℕ ↦ ‖f‖ ^ 2) := hB.summable f
  have hzero : ‖f‖ ^ 2 = 0 := by
    have htend := hsm.tendsto_atTop_zero
    exact tendsto_nhds_unique tendsto_const_nhds htend
  exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

private lemma memℓp_two_of_isGBesselFamily {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (f : H) : Memℓp (fun j ↦ L j f) 2 := by
  refine memℓp_gen ?_
  simpa using hB.summable f

private lemma norm_sq_lp_two_eq_tsum (x : lp (fun _ : J ↦ Y) 2) :
    ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp x
  simpa using h

/-- The bounded generalized analysis operator `f ↦ (L j f)_{j ∈ J}` associated with a g-Bessel
family `L : J → H →L[𝕜] Y`. -/
def IsGBesselFamily.gAnalysisCLM {L : J → H →L[𝕜] Y} {B : ℝ} (hB : IsGBesselFamily 𝕜 L B) :
    H →L[𝕜] lp (fun _ : J ↦ Y) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun j ↦ L j f, memℓp_two_of_isGBesselFamily hB f⟩
      map_add' := fun f g ↦ by
        ext j
        exact (L j).map_add f g
      map_smul' := fun c f ↦ by
        ext j
        exact (L j).map_smul c f }
    (√B)
    (fun f ↦ by
      have hsq : ‖(⟨fun j ↦ L j f, memℓp_two_of_isGBesselFamily hB f⟩ :
          lp (fun _ : J ↦ Y) 2)‖ ^ 2 ≤ (√B * ‖f‖) ^ 2 := by
        rw [norm_sq_lp_two_eq_tsum, mul_pow, Real.sq_sqrt hB.nonneg]
        exact hB.tsum_norm_sq_le f
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq)

@[simp, grind =]
theorem IsGBesselFamily.gAnalysisCLM_apply {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (f : H) (j : J) :
    hB.gAnalysisCLM f j = L j f := by
  rfl

/-- Squared norm of the generalized analysis operator applied to `f : H`. -/
theorem IsGBesselFamily.norm_gAnalysisCLM_apply_sq {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (f : H) :
    ‖hB.gAnalysisCLM f‖ ^ 2 = ∑' j, ‖L j f‖ ^ 2 := by
  simpa using norm_sq_lp_two_eq_tsum (hB.gAnalysisCLM f)

/-- Operator norm bound for the generalized analysis operator: `‖hB.gAnalysisCLM‖ ≤ √B`. -/
theorem IsGBesselFamily.norm_gAnalysisCLM_le {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) :
    ‖hB.gAnalysisCLM‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

private lemma sum_single_lp_two_apply [DecidableEq J] (s : Finset J) (ξ : J → Y) (i : J) :
    (∑ j ∈ s, lp.single (E := fun _ : J ↦ Y) 2 j (ξ j)) i = if i ∈ s then ξ i else 0 := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  trans ∑ j ∈ s, if i = j then ξ j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lp.coeFn_single, Pi.single_apply]
  · simp

private lemma norm_sum_single_lp_two [DecidableEq J] (s : Finset J) (ξ : J → Y) :
    ‖(∑ j ∈ s, lp.single (E := fun _ : J ↦ Y) 2 j (ξ j))‖ = √(∑ j ∈ s, ‖ξ j‖ ^ 2) := by
  set x : lp (fun _ : J ↦ Y) 2 := ∑ j ∈ s, lp.single 2 j (ξ j)
  have hsq : ‖x‖ ^ 2 = ∑ j ∈ s, ‖ξ j‖ ^ 2 := by
    rw [norm_sq_lp_two_eq_tsum]
    have hfun : (fun i : J ↦ ‖x i‖ ^ 2) = fun i : J ↦ if i ∈ s then ‖ξ i‖ ^ 2 else 0 := by
      ext i
      rw [sum_single_lp_two_apply s ξ i]
      split_ifs <;> simp
    rw [hfun, tsum_eq_sum (s := s) (fun i hi ↦ by simp [hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  rw [← hsq, Real.sqrt_sq (norm_nonneg x)]

end GBessel

/-- Positive non-vacuity witness for `IsGBesselFamily` on the nontrivial carrier `𝕜`. -/
theorem exists_isGBesselFamily (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (L : Fin 2 → 𝕜 →L[𝕜] 𝕜) (B : ℝ), IsGBesselFamily 𝕜 L B :=
  ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜, 2, by simpa using isGBesselFamily_const_id_fin (𝕜 := 𝕜) 2⟩

/-- Negative non-tautology witness for `IsGBesselFamily` on the nontrivial carrier `𝕜`. -/
theorem exists_not_isGBesselFamily (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (L : ℕ → 𝕜 →L[𝕜] 𝕜), ∀ B : ℝ, ¬ IsGBesselFamily 𝕜 L B :=
  ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 𝕜, fun B ↦ not_isGBesselFamily_const_id_nat B⟩

section GBesselHilbert

variable {𝕜 J H Y : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- The bounded generalized synthesis operator associated with a g-Bessel family
`L : J → H →L[𝕜] Y`, defined as the Hilbert-space adjoint of `hB.gAnalysisCLM`. -/
def IsGBesselFamily.gSynthesisCLM {L : J → H →L[𝕜] Y} {B : ℝ} (hB : IsGBesselFamily 𝕜 L B) :
    lp (fun _ : J ↦ Y) 2 →L[𝕜] H :=
  hB.gAnalysisCLM.adjoint

/-- Definitional unfolding of `IsGBesselFamily.gSynthesisCLM`. -/
theorem IsGBesselFamily.gSynthesisCLM_def {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) :
    hB.gSynthesisCLM = hB.gAnalysisCLM.adjoint := by
  rfl

/-- Evaluating the generalized synthesis operator on a single-coordinate vector `lp.single 2 j y`
yields `(L j).adjoint y`. -/
@[simp]
theorem IsGBesselFamily.gSynthesisCLM_single [DecidableEq J] {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (j : J) (y : Y) :
    hB.gSynthesisCLM (lp.single 2 j y) = (L j).adjoint y := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [gSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left,
    lp.inner_single_left, gAnalysisCLM_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Unconditional series expansion of the generalized synthesis operator:
`HasSum (fun j ↦ (L j).adjoint (ξ j)) (hB.gSynthesisCLM ξ)`. -/
theorem IsGBesselFamily.hasSum_gSynthesisCLM {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (ξ : lp (fun _ : J ↦ Y) 2) :
    HasSum (fun j ↦ (L j).adjoint (ξ j)) (hB.gSynthesisCLM ξ) := by
  classical
  have hsingle : HasSum (fun j ↦ lp.single 2 j (ξ j)) ξ :=
    lp.hasSum_single ENNReal.ofNat_ne_top ξ
  have hmap := hsingle.map hB.gSynthesisCLM.toLinearMap.toAddMonoidHom hB.gSynthesisCLM.continuous
  simpa [Function.comp_def, hB.gSynthesisCLM_single] using hmap

/-- Operator norm bound for the generalized synthesis operator: `‖hB.gSynthesisCLM‖ ≤ √B`. -/
theorem IsGBesselFamily.norm_gSynthesisCLM_le {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) :
    ‖hB.gSynthesisCLM‖ ≤ √B := by
  rw [gSynthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact hB.norm_gAnalysisCLM_le

/-- Finite-sum synthesis bound for a g-Bessel family. -/
theorem IsGBesselFamily.norm_sum_adjoint_le {L : J → H →L[𝕜] Y} {B : ℝ}
    (hB : IsGBesselFamily 𝕜 L B) (s : Finset J) (ξ : J → Y) :
    ‖∑ j ∈ s, (L j).adjoint (ξ j)‖ ≤ √B * √(∑ j ∈ s, ‖ξ j‖ ^ 2) := by
  classical
  set x : lp (fun _ : J ↦ Y) 2 := ∑ j ∈ s, lp.single 2 j (ξ j)
  have hx : hB.gSynthesisCLM x = ∑ j ∈ s, (L j).adjoint (ξ j) := by
    simp [x, map_sum, hB.gSynthesisCLM_single]
  rw [← hx, ← norm_sum_single_lp_two s ξ]
  exact (hB.gSynthesisCLM.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hB.norm_gSynthesisCLM_le (norm_nonneg x))

/-- Finite-sum synthesis duality: if every finite synthesis sum satisfies
`‖∑ j ∈ s, (L j).adjoint (ξ j)‖ ≤ c * √(∑ j ∈ s, ‖ξ j‖ ^ 2)`, then `L` is a g-Bessel family with
bound `c ^ 2`. -/
theorem isGBesselFamily_of_finset_synthesis_le {L : J → H →L[𝕜] Y} {c : ℝ}
    (hc : ∀ s : Finset J, ∀ ξ : J → Y,
      ‖∑ j ∈ s, (L j).adjoint (ξ j)‖ ≤ c * √(∑ j ∈ s, ‖ξ j‖ ^ 2)) :
    IsGBesselFamily 𝕜 L (c ^ 2) := by
  rw [isGBesselFamily_iff_forall_sum_le]
  refine ⟨sq_nonneg c, fun f s ↦ ?_⟩
  set S : ℝ := ∑ j ∈ s, ‖L j f‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS : S = 0
  · rw [hS]
    positivity
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  have hsqrt_pos : 0 < √S := Real.sqrt_pos.mpr hSpos
  have hinner :
      S = RCLike.re ⟪f, ∑ j ∈ s, (L j).adjoint (L j f)⟫_𝕜 := by
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hS_le : S ≤ ‖f‖ * (c * √S) := by
    calc
      S = RCLike.re ⟪f, ∑ j ∈ s, (L j).adjoint (L j f)⟫_𝕜 := hinner
      _ ≤ ‖⟪f, ∑ j ∈ s, (L j).adjoint (L j f)⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖f‖ * ‖∑ j ∈ s, (L j).adjoint (L j f)‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (c * √S) :=
        mul_le_mul_of_nonneg_left (hc s (fun j ↦ L j f)) (norm_nonneg f)
  have hsqrt_le : √S ≤ c * ‖f‖ := by
    have hmul : √S * √S ≤ (c * ‖f‖) * √S := by
      rw [Real.mul_self_sqrt hS0]
      linarith
    exact le_of_mul_le_mul_right hmul hsqrt_pos
  have hcf0 : 0 ≤ c * ‖f‖ := hsqrt_pos.le.trans hsqrt_le
  calc
    S = (√S) ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ (c * ‖f‖) ^ 2 := sq_le_sq' (by linarith) hsqrt_le
    _ = c ^ 2 * ‖f‖ ^ 2 := mul_pow c ‖f‖ 2

/-- Unit-sphere `ℓ²` synthesis duality: if every unit vector `ξ ∈ lp (fun _ : J ↦ Y) 2` yields a
summable synthesis series `∑' j, (L j).adjoint (ξ j)` of norm at most `c`, then `L` is a g-Bessel
family with bound `c ^ 2`. -/
theorem isGBesselFamily_of_unitSphere_synthesis_le {L : J → H →L[𝕜] Y} {c : ℝ}
    (hc : ∀ ξ : lp (fun _ : J ↦ Y) 2, ‖ξ‖ = 1 →
      Summable (fun j ↦ (L j).adjoint (ξ j)) ∧ ‖∑' j, (L j).adjoint (ξ j)‖ ≤ c) :
    IsGBesselFamily 𝕜 L (c ^ 2) := by
  classical
  refine isGBesselFamily_of_finset_synthesis_le fun s ξ ↦ ?_
  set x : lp (fun _ : J ↦ Y) 2 := ∑ j ∈ s, lp.single 2 j (ξ j)
  have hx_norm : ‖x‖ = √(∑ j ∈ s, ‖ξ j‖ ^ 2) := norm_sum_single_lp_two s ξ
  by_cases hx0 : ‖x‖ = 0
  · have hx_zero : x = 0 := norm_eq_zero.mp hx0
    have hξ0 : ∀ j ∈ s, ξ j = 0 := fun j hj ↦ by
      have hxj : x j = if j ∈ s then ξ j else 0 := sum_single_lp_two_apply s ξ j
      simpa [hx_zero, hj] using hxj.symm
    have hsum0 : ∑ j ∈ s, (L j).adjoint (ξ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hξ0 j hj]
    rw [hsum0, norm_zero, ← hx_norm, hx0, mul_zero]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    set u : lp (fun _ : J ↦ Y) 2 := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
    have htsum_le : ‖∑' j, (L j).adjoint (u j)‖ ≤ c := (hc u hu_norm).2
    have htsum_eq :
        (∑' j, (L j).adjoint (u j)) = ((‖x‖⁻¹ : ℝ) : 𝕜) • ∑ j ∈ s, (L j).adjoint (ξ j) := by
      have hfun : (fun j ↦ (L j).adjoint (u j)) =
          fun j ↦ if j ∈ s then ((‖x‖⁻¹ : ℝ) : 𝕜) • (L j).adjoint (ξ j) else 0 := by
        ext j
        simp only [u, FunLike.coe_smul, Pi.smul_apply, x, sum_single_lp_two_apply s ξ j]
        split_ifs <;> simp
      rw [hfun, tsum_eq_sum (s := s) (fun j hj ↦ by simp only [hj, ↓reduceIte]), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte]
    rw [htsum_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos)] at htsum_le
    rw [← hx_norm]
    have hmul := mul_le_mul_of_nonneg_left htsum_le hxpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hx0, one_mul, mul_comm] at hmul

/-- Three-way equivalence (`List.TFAE`) characterizing g-Bessel families with bound `c ^ 2`
(`0 ≤ c`) via finite-sum synthesis bounds and `ℓ²` unit-sphere synthesis bounds. -/
theorem isGBesselFamily_sq_tfae {L : J → H →L[𝕜] Y} {c : ℝ} (hc0 : 0 ≤ c) :
    List.TFAE [
      IsGBesselFamily 𝕜 L (c ^ 2),
      ∀ s : Finset J, ∀ ξ : J → Y,
        ‖∑ j ∈ s, (L j).adjoint (ξ j)‖ ≤ c * √(∑ j ∈ s, ‖ξ j‖ ^ 2),
      ∀ ξ : lp (fun _ : J ↦ Y) 2, ‖ξ‖ = 1 →
        Summable (fun j ↦ (L j).adjoint (ξ j)) ∧ ‖∑' j, (L j).adjoint (ξ j)‖ ≤ c] := by
  tfae_have 1 → 2 := fun hB s ξ ↦ by
    simpa [Real.sqrt_sq hc0] using hB.norm_sum_adjoint_le s ξ
  tfae_have 1 → 3 := fun hB ξ hξ ↦ by
    have hsum := hB.hasSum_gSynthesisCLM ξ
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    calc
      ‖hB.gSynthesisCLM ξ‖ ≤ ‖hB.gSynthesisCLM‖ * ‖ξ‖ := hB.gSynthesisCLM.le_opNorm ξ
      _ ≤ √(c ^ 2) * 1 := by
        rw [hξ]
        exact mul_le_mul_of_nonneg_right hB.norm_gSynthesisCLM_le zero_le_one
      _ = c := by rw [mul_one, Real.sqrt_sq hc0]
  tfae_have 2 → 1 := isGBesselFamily_of_finset_synthesis_le
  tfae_have 3 → 1 := isGBesselFamily_of_unitSphere_synthesis_le
  tfae_finish

end GBesselHilbert

end InnerProductSpace

/-! ### 5. Compatibility with Mathlib's `RKHS` -/

namespace RKHS

variable {𝕜 X V H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [RKHS 𝕜 H X V]

/-- The point-evaluation family `RKHS.eval H` of any Mathlib reproducing kernel Hilbert space is
norm-compatible. -/
theorem isNormCompatible_eval :
    InnerProductSpace.IsNormCompatible (RKHS.eval (𝕜 := 𝕜) (X := X) (V := V) H) := by
  intro f hf
  refine RKHS.ext fun x ↦ ?_
  simpa using hf x

/-- The operator reproducing kernel of `RKHS.eval H` coincides with Mathlib's `RKHS.kerFun H`. -/
theorem operatorReproducingKernel_eval_eq_kerFun [CompleteSpace H] [CompleteSpace V] (x : X) :
    InnerProductSpace.operatorReproducingKernel (RKHS.eval (𝕜 := 𝕜) (X := X) (V := V) H) x =
      RKHS.kerFun H x := by
  rw [InnerProductSpace.operatorReproducingKernel_def, RKHS.kerFun_eq_adjoint_eval]

end RKHS

end
