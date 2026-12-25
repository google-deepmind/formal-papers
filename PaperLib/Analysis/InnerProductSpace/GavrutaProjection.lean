module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Găvruță's Closed-Image Projection Identity and Strong Measurability

Foundational operator-theoretic and measurability results for orthogonal projections onto closed
images of subspaces under bounded and invertible operators on Hilbert spaces over an `RCLike`
scalar field `𝕜`:

* Closed-image projection identity `π_V A^* = π_V A^* π_{\overline{AV}}` for arbitrary
  `A : H₁ →L[𝕜] H₂` (`ContinuousLinearMap.gavruta_starProjection_adjoint`).
* Invertible-operator specialization `Q : H₁ ≃L[𝕜] H₂`: closedness of `Q V`
  (`ContinuousLinearEquiv.isClosed_map`, `ContinuousLinearEquiv.isClosed_map_iff`), automatic
  scoped `HasOrthogonalProjection` instance
  (`Submodule.instHasOrthogonalProjectionMap`, scoped in `GavrutaProjection`), the three
  projection identities (`ContinuousLinearEquiv.starProjection_map_eq_comp_symm_adjoint`,
  `ContinuousLinearEquiv.starProjection_comp_adjoint_eq`,
  `ContinuousLinearEquiv.starProjection_map_eq_comp_symm`), and the two-sided pointwise norm
  comparison inequalities (`ContinuousLinearEquiv.norm_starProjection_map_apply_le`,
  `ContinuousLinearEquiv.norm_starProjection_adjoint_apply_le`).
* Neumann-series realization of `π_{Q V}` via the self-adjoint positive contraction
  `A_V = (‖Q‖² + 1)⁻¹ Q π_V Q^*` (`ContinuousLinearEquiv.gavrutaIterOp`), geometric truncation
  error estimate with rate `r = ((‖Q‖² + 1) ‖Q⁻¹‖²)⁻¹ ∈ (0, 1)` on nontrivial Hilbert spaces
  (`ContinuousLinearEquiv.norm_starProjection_map_sub_sum_gavrutaIterOp_le`), and unconditional
  strong convergence for all Hilbert spaces including `Subsingleton` spaces
  (`ContinuousLinearEquiv.tendsto_sum_gavrutaIterOp_starProjection_map`).
* Pointwise strong measurability of a strongly measurable continuous linear operator field applied
  to a strongly measurable vector-valued map (`PaperLib.Analysis.InnerProductSpace.clm_apply`) and
  transfer of strong measurability of `ω ↦ π_{W_ω} f` to `ω ↦ π_{Q W_ω} f`
  (`MeasureTheory.stronglyMeasurable_starProjection_map`).

## Main declarations

* `ContinuousLinearMap.gavruta_starProjection_adjoint`
* `Submodule.instHasOrthogonalProjectionMap`, `Submodule.instHasOrthogonalProjectionMap'`
  (scoped in `GavrutaProjection`)
* `ContinuousLinearEquiv.isClosed_map`, `ContinuousLinearEquiv.isClosed_map_iff`
* `ContinuousLinearEquiv.starProjection_map_eq_comp_symm_adjoint`,
  `ContinuousLinearEquiv.starProjection_comp_adjoint_eq`,
  `ContinuousLinearEquiv.starProjection_map_eq_comp_symm`
* `ContinuousLinearEquiv.norm_starProjection_map_apply_le`,
  `ContinuousLinearEquiv.norm_starProjection_adjoint_apply_le`
* `ContinuousLinearEquiv.gavrutaIterOp`, `ContinuousLinearEquiv.gavrutaIterOp_def`,
  `ContinuousLinearEquiv.gavrutaIterOp_apply`
* `ContinuousLinearEquiv.isSelfAdjoint_gavrutaIterOp`,
  `ContinuousLinearEquiv.re_inner_gavrutaIterOp_self`,
  `ContinuousLinearEquiv.re_inner_gavrutaIterOp_nonneg`,
  `ContinuousLinearEquiv.isPositive_gavrutaIterOp`,
  `ContinuousLinearEquiv.opNorm_gavrutaIterOp_le`,
  `ContinuousLinearEquiv.isSelfAdjoint_one_sub_gavrutaIterOp`,
  `ContinuousLinearEquiv.isPositive_one_sub_gavrutaIterOp`,
  `ContinuousLinearEquiv.opNorm_one_sub_gavrutaIterOp_le`
* `ContinuousLinearEquiv.gavrutaRate_mem_Ioo`,
  `ContinuousLinearEquiv.norm_starProjection_map_sub_sum_gavrutaIterOp_le`,
  `ContinuousLinearEquiv.tendsto_sum_gavrutaIterOp_starProjection_map`
* `PaperLib.Analysis.InnerProductSpace.clm_apply`,
  `MeasureTheory.stronglyMeasurable_starProjection_map`

## References

* Fakhr-dine Nhari, Mohamed Rossafi, *Continuous relay fusion frame in Hilbert spaces*,
  arXiv:2212.14708 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

section Helpers

private lemma opNorm_le_of_isSymmetric_re_inner {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x : E, 0 ≤ RCLike.re ⟪T x, x⟫_𝕜)
    (hle : ∀ x : E, RCLike.re ⟪T x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hM fun x y hx hy ↦ ?_
  have hquad (t : ℝ) :
      0 ≤ RCLike.re ⟪T y, y⟫_𝕜 * (t * t) + (-2 * RCLike.re ⟪T x, y⟫_𝕜) * t +
        RCLike.re ⟪T x, x⟫_𝕜 := by
    have ht := h0 (x - (t : 𝕜) • y)
    have hsymm : RCLike.re ⟪T y, x⟫_𝕜 = RCLike.re ⟪T x, y⟫_𝕜 := by
      rw [hT.apply_clm, inner_re_symm]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul] at ht
    rw [hsymm] at ht
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hx1 : RCLike.re ⟪T x, x⟫_𝕜 ≤ M := by simpa [hx] using hle x
  have hy1 : RCLike.re ⟪T y, y⟫_𝕜 ≤ M := by simpa [hy] using hle y
  have hsq : RCLike.re ⟪T x, y⟫_𝕜 ^ 2 ≤ M ^ 2 := by
    have hmul : RCLike.re ⟪T x, x⟫_𝕜 * RCLike.re ⟪T y, y⟫_𝕜 ≤ M * M :=
      mul_le_mul hx1 hy1 (h0 y) hM
    linarith
  exact (abs_le_of_sq_le_sq' hsq hM).2

private lemma starProjection_congr {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : U = V) : U.starProjection = V.starProjection := by
  subst h
  rfl

end Helpers

/-! ### Part (a): Closed-image projection identity -/

namespace ContinuousLinearMap

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Găvruță's closed-image projection identity: for any bounded linear operator `A : H₁ →L[𝕜] H₂`
between Hilbert spaces and any closed subspace `V ⊆ H₁` admitting an orthogonal projection,
`π_V ∘ A* = π_V ∘ A* ∘ π_{\overline{AV}}`. -/
theorem gavruta_starProjection_adjoint
    (A : H₁ →L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    V.starProjection ∘L A.adjoint =
      V.starProjection ∘L A.adjoint ∘L
        (Submodule.topologicalClosure (V.map (A : H₁ →ₗ[𝕜] H₂))).starProjection := by
  set W : Submodule 𝕜 H₂ := (V.map (A : H₁ →ₗ[𝕜] H₂)).topologicalClosure
  ext y
  simp only [ContinuousLinearMap.comp_apply]
  have hzW : y - W.starProjection y ∈ Wᗮ := W.sub_starProjection_mem_orthogonal y
  have hAz : A.adjoint (y - W.starProjection y) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hAv : A v ∈ W := Submodule.le_topologicalClosure _ ⟨v, hv, rfl⟩
    exact ((Submodule.mem_orthogonal' W _).mp hzW) (A v) hAv
  have hkill : V.starProjection (A.adjoint (y - W.starProjection y)) = 0 :=
    V.starProjection_apply_eq_zero_iff.mpr hAz
  rw [map_sub, map_sub, sub_eq_zero] at hkill
  exact hkill

end ContinuousLinearMap

/-! ### Part (b): Closedness and invertible-operator specialization -/

namespace GavrutaProjection
end GavrutaProjection

namespace Submodule

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The image of a subspace admitting an orthogonal projection under a continuous linear
equivalence into a Hilbert space admits an orthogonal projection (scoped in `GavrutaProjection`). -/
theorem instHasOrthogonalProjectionMap
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    (V.map (Q : H₁ →ₗ[𝕜] H₂)).HasOrthogonalProjection := by
  have hV : IsClosed (V : Set H₁) := V.isClosed_of_hasOrthogonalProjection
  have hQV : IsClosed ((V.map (Q : H₁ →ₗ[𝕜] H₂)) : Set H₂) := by
    rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact Q.isClosed_image.mpr hV
  exact Submodule.hasOrthogonalProjection_iff_isClosed.mpr hQV

/-- Variant of `Submodule.instHasOrthogonalProjectionMap` matching the coercion through
`ContinuousLinearMap` (scoped in `GavrutaProjection`). -/
theorem instHasOrthogonalProjectionMap'
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    (V.map ((Q : H₁ →L[𝕜] H₂) : H₁ →ₗ[𝕜] H₂)).HasOrthogonalProjection :=
  instHasOrthogonalProjectionMap Q V

end Submodule

scoped[GavrutaProjection] attribute [instance] Submodule.instHasOrthogonalProjectionMap
scoped[GavrutaProjection] attribute [instance] Submodule.instHasOrthogonalProjectionMap'

open scoped GavrutaProjection

namespace ContinuousLinearEquiv

section ClosedMap

variable {R M₁ M₂ : Type*} [Semiring R]
variable [AddCommMonoid M₁] [TopologicalSpace M₁] [Module R M₁]
variable [AddCommMonoid M₂] [TopologicalSpace M₂] [Module R M₂]

/-- The image `Q V` of a submodule `V` under a continuous linear equivalence `Q` is closed if and
only if `V` is closed. -/
theorem isClosed_map_iff (Q : M₁ ≃L[R] M₂) (V : Submodule R M₁) :
    IsClosed ((V.map (Q : M₁ →ₗ[R] M₂)) : Set M₂) ↔ IsClosed (V : Set M₁) := by
  rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact Q.isClosed_image

/-- The image `Q V` of a closed submodule `V` under a continuous linear equivalence `Q` is
closed. -/
theorem isClosed_map (Q : M₁ ≃L[R] M₂) {V : Submodule R M₁} (hV : IsClosed (V : Set M₁)) :
    IsClosed ((V.map (Q : M₁ →ₗ[R] M₂)) : Set M₂) :=
  (Q.isClosed_map_iff V).mpr hV

end ClosedMap

section InvertibleProjection

private lemma map_symm_map {𝕜 H₁ H₂ : Type*} [Semiring 𝕜]
    [AddCommMonoid H₁] [TopologicalSpace H₁] [Module 𝕜 H₁]
    [AddCommMonoid H₂] [TopologicalSpace H₂] [Module 𝕜 H₂]
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) :
    (V.map (Q : H₁ →ₗ[𝕜] H₂)).map (Q.symm : H₂ →ₗ[𝕜] H₁) = V := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv]
  exact ⟨fun ⟨y, ⟨v, hv, hy⟩, hx⟩ ↦ by simpa [← hy, ← hx] using hv,
    fun hx ↦ ⟨Q x, ⟨x, hx, rfl⟩, Q.symm_apply_apply x⟩⟩

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Second Găvruță projection identity for a continuous linear equivalence `Q : H₁ ≃L[𝕜] H₂`:
`π_V ∘ Q* = π_V ∘ Q* ∘ π_{Q V}`. -/
theorem starProjection_comp_adjoint_eq
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    V.starProjection ∘L (Q : H₁ →L[𝕜] H₂).adjoint =
      V.starProjection ∘L (Q : H₁ →L[𝕜] H₂).adjoint ∘L
        (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection := by
  have hcl : ((V.map (Q : H₁ →ₗ[𝕜] H₂)).topologicalClosure) = V.map (Q : H₁ →ₗ[𝕜] H₂) :=
    (Q.isClosed_map V.isClosed_of_hasOrthogonalProjection).submodule_topologicalClosure_eq
  have h1 := ContinuousLinearMap.gavruta_starProjection_adjoint (Q : H₁ →L[𝕜] H₂) V
  have hproj :
      (Submodule.topologicalClosure (V.map ((Q : H₁ →L[𝕜] H₂) : H₁ →ₗ[𝕜] H₂))).starProjection =
        (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection :=
    starProjection_congr hcl
  simpa only [hproj] using h1

/-- First Găvruță projection identity for a continuous linear equivalence `Q : H₁ ≃L[𝕜] H₂`:
`π_{Q V} = π_{Q V} ∘ (Q⁻¹)* ∘ π_V ∘ Q*`. -/
theorem starProjection_map_eq_comp_symm_adjoint
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection =
      (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection ∘L
        (Q.symm : H₂ →L[𝕜] H₁).adjoint ∘L V.starProjection ∘L (Q : H₁ →L[𝕜] H₂).adjoint := by
  have h1 := ContinuousLinearMap.gavruta_starProjection_adjoint
    (Q.symm : H₂ →L[𝕜] H₁) (V.map (Q : H₁ →ₗ[𝕜] H₂))
  have hmap : ((V.map (Q : H₁ →ₗ[𝕜] H₂)).map
      ((Q.symm : H₂ →L[𝕜] H₁) : H₂ →ₗ[𝕜] H₁)).topologicalClosure = V := by
    have hVcl : IsClosed (V : Set H₁) := V.isClosed_of_hasOrthogonalProjection
    rw [ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, map_symm_map]
    exact hVcl.submodule_topologicalClosure_eq
  have hproj :
      (Submodule.topologicalClosure ((V.map (Q : H₁ →ₗ[𝕜] H₂)).map
        ((Q.symm : H₂ →L[𝕜] H₁) : H₂ →ₗ[𝕜] H₁))).starProjection = V.starProjection :=
    starProjection_congr hmap
  rw [hproj] at h1
  have hcomp := congrArg (fun T : H₁ →L[𝕜] H₂ ↦ T ∘L (Q : H₁ →L[𝕜] H₂).adjoint) h1
  have hid : (Q.symm : H₂ →L[𝕜] H₁).adjoint ∘L (Q : H₁ →L[𝕜] H₂).adjoint =
      ContinuousLinearMap.id 𝕜 H₂ := by
    rw [← ContinuousLinearMap.adjoint_comp, Q.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
  simpa only [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id] using hcomp

/-- Third Găvruță projection identity for a continuous linear equivalence `Q : H₁ ≃L[𝕜] H₂`:
`π_{Q V} = Q ∘ π_V ∘ Q⁻¹ ∘ π_{Q V}`, obtained by taking Hilbert adjoints of
`starProjection_map_eq_comp_symm_adjoint`. -/
theorem starProjection_map_eq_comp_symm
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] :
    (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection =
      (Q : H₁ →L[𝕜] H₂) ∘L V.starProjection ∘L (Q.symm : H₂ →L[𝕜] H₁) ∘L
        (V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection := by
  have h := congrArg ContinuousLinearMap.adjoint (Q.starProjection_map_eq_comp_symm_adjoint V)
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    (isSelfAdjoint_starProjection _).adjoint_eq, ContinuousLinearMap.comp_assoc] using h

/-- Pointwise upper bound `‖π_{Q V} f‖ ≤ ‖Q⁻¹‖ * ‖π_V (Q* f)‖`. -/
theorem norm_starProjection_map_apply_le
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] (f : H₂) :
    ‖(V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection f‖ ≤
      ‖(Q.symm : H₂ →L[𝕜] H₁)‖ * ‖V.starProjection ((Q : H₁ →L[𝕜] H₂).adjoint f)‖ := by
  have h := DFunLike.congr_fun (Q.starProjection_map_eq_comp_symm_adjoint V) f
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  refine ((V.map (Q : H₁ →ₗ[𝕜] H₂)).norm_starProjection_apply_le _).trans ?_
  calc
    ‖(Q.symm : H₂ →L[𝕜] H₁).adjoint (V.starProjection ((Q : H₁ →L[𝕜] H₂).adjoint f))‖
        ≤ ‖(Q.symm : H₂ →L[𝕜] H₁).adjoint‖ * ‖V.starProjection ((Q : H₁ →L[𝕜] H₂).adjoint f)‖ :=
      (Q.symm : H₂ →L[𝕜] H₁).adjoint.le_opNorm _
    _ = ‖(Q.symm : H₂ →L[𝕜] H₁)‖ * ‖V.starProjection ((Q : H₁ →L[𝕜] H₂).adjoint f)‖ := by
      rw [LinearIsometryEquiv.norm_map]

/-- Pointwise lower-transfer bound `‖π_V (Q* f)‖ ≤ ‖Q‖ * ‖π_{Q V} f‖`. -/
theorem norm_starProjection_adjoint_apply_le
    (Q : H₁ ≃L[𝕜] H₂) (V : Submodule 𝕜 H₁) [V.HasOrthogonalProjection] (f : H₂) :
    ‖V.starProjection ((Q : H₁ →L[𝕜] H₂).adjoint f)‖ ≤
      ‖(Q : H₁ →L[𝕜] H₂)‖ * ‖(V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection f‖ := by
  have h := DFunLike.congr_fun (Q.starProjection_comp_adjoint_eq V) f
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  refine (V.norm_starProjection_apply_le _).trans ?_
  calc
    ‖(Q : H₁ →L[𝕜] H₂).adjoint ((V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection f)‖
        ≤ ‖(Q : H₁ →L[𝕜] H₂).adjoint‖ * ‖(V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection f‖ :=
      (Q : H₁ →L[𝕜] H₂).adjoint.le_opNorm _
    _ = ‖(Q : H₁ →L[𝕜] H₂)‖ * ‖(V.map (Q : H₁ →ₗ[𝕜] H₂)).starProjection f‖ := by
      rw [LinearIsometryEquiv.norm_map]

end InvertibleProjection

/-! ### Part (c): Neumann-series realization of `π_{Q V}` -/

section NeumannSeries

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Găvruță's normalized positive self-adjoint iteration operator
`A_V := (‖Q‖² + 1)⁻¹ Q ∘ π_V ∘ Q*` on `H`. -/
noncomputable def gavrutaIterOp
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] : H →L[𝕜] H :=
  (((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ : ℝ) : 𝕜) •
    ((Q : H →L[𝕜] H) ∘L V.starProjection ∘L (Q : H →L[𝕜] H).adjoint)

/-- Definitional equation for `ContinuousLinearEquiv.gavrutaIterOp`. -/
theorem gavrutaIterOp_def (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    Q.gavrutaIterOp V =
      (((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ : ℝ) : 𝕜) •
        ((Q : H →L[𝕜] H) ∘L V.starProjection ∘L (Q : H →L[𝕜] H).adjoint) :=
  rfl

/-- Pointwise evaluation of `ContinuousLinearEquiv.gavrutaIterOp`. -/
@[simp, grind =]
theorem gavrutaIterOp_apply (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (x : H) :
    Q.gavrutaIterOp V x =
      (((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ : ℝ) : 𝕜) •
        Q (V.starProjection ((Q : H →L[𝕜] H).adjoint x)) :=
  rfl

/-- `gavrutaIterOp Q V` is self-adjoint. -/
theorem isSelfAdjoint_gavrutaIterOp
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    IsSelfAdjoint (Q.gavrutaIterOp V) := by
  have hT : IsSelfAdjoint ((Q : H →L[𝕜] H) ∘L V.starProjection ∘L (Q : H →L[𝕜] H).adjoint) :=
    (isSelfAdjoint_starProjection V).conj_adjoint (Q : H →L[𝕜] H)
  rw [gavrutaIterOp_def, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
    hT.star_eq]

/-- Quadratic form of `gavrutaIterOp Q V`:
`Re ⟪A_V x, x⟫ = (‖Q‖² + 1)⁻¹ * ‖π_V (Q* x)‖²`. -/
theorem re_inner_gavrutaIterOp_self
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (x : H) :
    RCLike.re ⟪Q.gavrutaIterOp V x, x⟫_𝕜 =
      (‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ * ‖V.starProjection ((Q : H →L[𝕜] H).adjoint x)‖ ^ 2 := by
  rw [gavrutaIterOp_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    ← ContinuousLinearEquiv.coe_coe, ← ContinuousLinearMap.adjoint_inner_right,
    V.re_inner_starProjection_eq_normSq, ← Submodule.norm_coe, ← V.starProjection_apply]

/-- Nonnegativity of the quadratic form `Re ⟪A_V x, x⟫`. -/
theorem re_inner_gavrutaIterOp_nonneg
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (x : H) :
    0 ≤ RCLike.re ⟪Q.gavrutaIterOp V x, x⟫_𝕜 := by
  rw [Q.re_inner_gavrutaIterOp_self V x]
  positivity

/-- `gavrutaIterOp Q V` is a positive operator. -/
theorem isPositive_gavrutaIterOp
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    (Q.gavrutaIterOp V).IsPositive :=
  ContinuousLinearMap.isPositive_def'.mpr
    ⟨Q.isSelfAdjoint_gavrutaIterOp V, Q.re_inner_gavrutaIterOp_nonneg V⟩

private lemma re_inner_gavrutaIterOp_le
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (x : H) :
    RCLike.re ⟪Q.gavrutaIterOp V x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
  rw [Q.re_inner_gavrutaIterOp_self V x]
  set q : ℝ := ‖(Q : H →L[𝕜] H)‖
  have h1 : ‖V.starProjection ((Q : H →L[𝕜] H).adjoint x)‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖V.starProjection ((Q : H →L[𝕜] H).adjoint x)‖ ^ 2
          ≤ ‖(Q : H →L[𝕜] H).adjoint x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le _) 2
      _ ≤ (q * ‖x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc
          ‖(Q : H →L[𝕜] H).adjoint x‖ ≤ ‖(Q : H →L[𝕜] H).adjoint‖ * ‖x‖ :=
            (Q : H →L[𝕜] H).adjoint.le_opNorm x
          _ = q * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = q ^ 2 * ‖x‖ ^ 2 := mul_pow q ‖x‖ 2
  have hpos : 0 < q ^ 2 + 1 := by positivity
  calc
    (q ^ 2 + 1)⁻¹ * ‖V.starProjection ((Q : H →L[𝕜] H).adjoint x)‖ ^ 2
        ≤ (q ^ 2 + 1)⁻¹ * (q ^ 2 * ‖x‖ ^ 2) := by gcongr
    _ = (q ^ 2 / (q ^ 2 + 1)) * ‖x‖ ^ 2 := by ring
    _ ≤ 1 * ‖x‖ ^ 2 := by
      gcongr
      exact (div_le_one hpos).mpr (by linarith)
    _ = ‖x‖ ^ 2 := one_mul _

/-- `gavrutaIterOp Q V` is a contraction: `‖A_V‖ ≤ 1`. -/
theorem opNorm_gavrutaIterOp_le
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    ‖Q.gavrutaIterOp V‖ ≤ 1 := by
  refine opNorm_le_of_isSymmetric_re_inner (Q.isSelfAdjoint_gavrutaIterOp V).isSymmetric
    zero_le_one (Q.re_inner_gavrutaIterOp_nonneg V) ?_
  intro x
  simpa only [one_mul] using Q.re_inner_gavrutaIterOp_le V x

/-- `1 - gavrutaIterOp Q V` is self-adjoint. -/
theorem isSelfAdjoint_one_sub_gavrutaIterOp
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    IsSelfAdjoint (1 - Q.gavrutaIterOp V) :=
  (IsSelfAdjoint.one _).sub (Q.isSelfAdjoint_gavrutaIterOp V)

/-- `1 - gavrutaIterOp Q V` is positive. -/
theorem isPositive_one_sub_gavrutaIterOp
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    (1 - Q.gavrutaIterOp V).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨Q.isSelfAdjoint_one_sub_gavrutaIterOp V, ?_⟩
  intro x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left,
    _root_.map_sub (RCLike.re (K := 𝕜)), inner_self_eq_norm_sq, sub_nonneg]
  exact Q.re_inner_gavrutaIterOp_le V x

/-- `1 - gavrutaIterOp Q V` is a contraction: `‖1 - A_V‖ ≤ 1`. -/
theorem opNorm_one_sub_gavrutaIterOp_le
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    ‖1 - Q.gavrutaIterOp V‖ ≤ 1 := by
  refine opNorm_le_of_isSymmetric_re_inner
    (Q.isSelfAdjoint_one_sub_gavrutaIterOp V).isSymmetric zero_le_one
    (Q.isPositive_one_sub_gavrutaIterOp V).re_inner_nonneg_left ?_
  intro x
  rw [sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub (RCLike.re (K := 𝕜)),
    inner_self_eq_norm_sq, one_mul, sub_le_self_iff]
  exact Q.re_inner_gavrutaIterOp_nonneg V x

end NeumannSeries

section Rate

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup H] [NormedSpace 𝕜 H] [Nontrivial H]

/-- On any nontrivial normed space `H`, the contraction factor
`r = ((‖Q‖² + 1) ‖Q⁻¹‖²)⁻¹` lies strictly in `(0, 1)`. -/
theorem gavrutaRate_mem_Ioo (Q : H ≃L[𝕜] H) :
    ((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1) * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hid : 1 ≤ ‖(Q : H →L[𝕜] H)‖ * ‖(Q.symm : H →L[𝕜] H)‖ := by
    calc
      (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 H‖ := (ContinuousLinearMap.norm_id (𝕜 := 𝕜) (E := H)).symm
      _ = ‖(Q : H →L[𝕜] H) ∘L (Q.symm : H →L[𝕜] H)‖ := by rw [Q.coe_comp_coe_symm]
      _ ≤ ‖(Q : H →L[𝕜] H)‖ * ‖(Q.symm : H →L[𝕜] H)‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hQinv_pos : 0 < ‖(Q.symm : H →L[𝕜] H)‖ := by
    by_contra hle
    have h0 : ‖(Q.symm : H →L[𝕜] H)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hid
    linarith
  have hsq : 1 ≤ ‖(Q : H →L[𝕜] H)‖ ^ 2 * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ zero_le_one hid 2
    simpa only [one_pow, mul_pow] using hpow
  have hgt : 1 < (‖(Q : H →L[𝕜] H)‖ ^ 2 + 1) * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 := by
    have hsq_pos : 0 < ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 := sq_pos_of_pos hQinv_pos
    nlinarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans hgt), inv_lt_one_of_one_lt₀ hgt⟩

end Rate

section NeumannSeries

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma gavrutaIterOp_mem_map
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (x : H) :
    Q.gavrutaIterOp V x ∈ V.map (Q : H →ₗ[𝕜] H) := by
  rw [gavrutaIterOp_apply]
  refine Submodule.smul_mem _ _ ?_
  exact ⟨V.starProjection ((Q : H →L[𝕜] H).adjoint x), V.starProjection_apply_mem _, rfl⟩

private lemma one_sub_gavrutaIterOp_eq_self_of_mem_orthogonal
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    {z : H} (hz : z ∈ (V.map (Q : H →ₗ[𝕜] H))ᗮ) :
    (1 - Q.gavrutaIterOp V) z = z := by
  have hadj : (Q : H →L[𝕜] H).adjoint z ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal' _ _).mp hz (Q v) ⟨v, hv, rfl⟩
  have hAV : Q.gavrutaIterOp V z = 0 := by
    rw [gavrutaIterOp_apply, V.starProjection_apply_eq_zero_iff.mpr hadj, map_zero, smul_zero]
  rw [sub_apply, one_apply_eq_self, hAV, sub_zero]

private lemma starProjection_map_sub_sum_eq
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (f : H) (N : ℕ) :
    (V.map (Q : H →ₗ[𝕜] H)).starProjection f -
        ∑ k ∈ Finset.range N, (Q.gavrutaIterOp V ∘L (1 - Q.gavrutaIterOp V) ^ k) f =
      ((1 - Q.gavrutaIterOp V) ^ N) ((V.map (Q : H →ₗ[𝕜] H)).starProjection f) := by
  set QV := V.map (Q : H →ₗ[𝕜] H)
  set A := Q.gavrutaIterOp V
  have hsum : ∑ k ∈ Finset.range N, A ∘L (1 - A) ^ k = 1 - (1 - A) ^ N := by
    have hterm (k : ℕ) : A ∘L (1 - A) ^ k = (1 - A) ^ k - (1 - A) ^ (k + 1) := by
      rw [pow_succ', ← ContinuousLinearMap.mul_def]
      calc
        A * (1 - A) ^ k = (1 - (1 - A)) * (1 - A) ^ k := by congr 1; abel
        _ = (1 - A) ^ k - (1 - A) * (1 - A) ^ k := by rw [sub_mul, one_mul]
    calc
      ∑ k ∈ Finset.range N, A ∘L (1 - A) ^ k
          = ∑ k ∈ Finset.range N, ((1 - A) ^ k - (1 - A) ^ (k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (1 - A) ^ 0 - (1 - A) ^ N := Finset.sum_range_sub' (fun k ↦ (1 - A) ^ k) N
      _ = 1 - (1 - A) ^ N := by rw [pow_zero]
  have hsum_apply :
      ∑ k ∈ Finset.range N, (A ∘L (1 - A) ^ k) f = (1 - (1 - A) ^ N) f := by
    simpa only [FunLike.coe_sum, Finset.sum_apply] using DFunLike.congr_fun hsum f
  have hpow_z (n : ℕ) : ((1 - A) ^ n) (f - QV.starProjection f) = f - QV.starProjection f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact Q.one_sub_gavrutaIterOp_eq_self_of_mem_orthogonal V
        (QV.sub_starProjection_mem_orthogonal f)
  have hkill : (1 - (1 - A) ^ N) (f - QV.starProjection f) = 0 := by
    rw [sub_apply, one_apply_eq_self, hpow_z N, sub_self]
  have hsplit : (1 - (1 - A) ^ N) f = (1 - (1 - A) ^ N) (QV.starProjection f) := by
    have hadd : (1 - (1 - A) ^ N) (f - QV.starProjection f + QV.starProjection f) =
        (1 - (1 - A) ^ N) f :=
      congrArg (fun x ↦ (1 - (1 - A) ^ N) x) (sub_add_cancel f (QV.starProjection f))
    rw [ContinuousLinearMap.map_add, hkill, zero_add] at hadd
    exact hadd.symm
  rw [hsum_apply, hsplit, sub_apply, one_apply_eq_self]
  abel

/-- Geometric truncation error bound for the Neumann-series approximation of `π_{Q V}` on a
nontrivial Hilbert space `H`: for every `f : H` and `N : ℕ`,
`‖π_{Q V} f - ∑_{k=0}^{N-1} A_V (I - A_V)^k f‖ ≤ (1 - r)^N ‖f‖` where
`r = ((‖Q‖² + 1) ‖Q⁻¹‖²)⁻¹ ∈ (0, 1)`. -/
theorem norm_starProjection_map_sub_sum_gavrutaIterOp_le [Nontrivial H]
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (f : H) (N : ℕ) :
    ‖(V.map (Q : H →ₗ[𝕜] H)).starProjection f -
        ∑ k ∈ Finset.range N, (Q.gavrutaIterOp V ∘L (1 - Q.gavrutaIterOp V) ^ k) f‖ ≤
      (1 - ((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1) * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2)⁻¹) ^ N * ‖f‖ := by
  rw [Q.starProjection_map_sub_sum_eq V f N]
  set QV := V.map (Q : H →ₗ[𝕜] H)
  set A := Q.gavrutaIterOp V
  set r : ℝ := ((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1) * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2)⁻¹
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := Q.gavrutaRate_mem_Ioo
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
  have hinv : ∀ y ∈ QV, (1 - A) y ∈ QV := fun y hy ↦ by
    rw [sub_apply, one_apply_eq_self]
    exact QV.sub_mem hy (Q.gavrutaIterOp_mem_map V y)
  let T : QV →L[𝕜] QV := ((1 - A).comp QV.subtypeL).codRestrict QV fun y ↦ hinv y y.property
  have hT_apply (y : QV) : (T y : H) = (1 - A) y := rfl
  have hT_symm : (T : QV →ₗ[𝕜] QV).IsSymmetric := by
    intro x y
    change ⟪(T x : H), (y : H)⟫_𝕜 = ⟪(x : H), (T y : H)⟫_𝕜
    rw [hT_apply, hT_apply]
    exact (Q.isSelfAdjoint_one_sub_gavrutaIterOp V).isSymmetric x y
  have hT_nonneg : ∀ y : QV, 0 ≤ RCLike.re ⟪T y, y⟫_𝕜 := fun y ↦ by
    change 0 ≤ RCLike.re ⟪(T y : H), (y : H)⟫_𝕜
    rw [hT_apply]
    exact (Q.isPositive_one_sub_gavrutaIterOp V).re_inner_nonneg_left y
  have hT_le : ∀ y : QV, RCLike.re ⟪T y, y⟫_𝕜 ≤ (1 - r) * ‖y‖ ^ 2 := by
    intro y
    change RCLike.re ⟪(T y : H), (y : H)⟫_𝕜 ≤ (1 - r) * ‖(y : H)‖ ^ 2
    rw [hT_apply, sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub (RCLike.re (K := 𝕜)),
      inner_self_eq_norm_sq, sub_mul, one_mul]
    have hlow : r * ‖(y : H)‖ ^ 2 ≤ RCLike.re ⟪A y, y⟫_𝕜 := by
      have hbd := Q.norm_starProjection_map_apply_le V y
      rw [QV.starProjection_eq_self_iff.mpr y.property] at hbd
      have hsq : ‖(y : H)‖ ^ 2 ≤
          ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 * ‖V.starProjection ((Q : H →L[𝕜] H).adjoint y)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
      have hQinv_pos : 0 < ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 := by
        by_contra hle
        have h0 : ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
        simpa [r, h0] using hr.1
      rw [Q.re_inner_gavrutaIterOp_self V y]
      have hdiv : ‖(y : H)‖ ^ 2 / ‖(Q.symm : H →L[𝕜] H)‖ ^ 2 ≤
          ‖V.starProjection ((Q : H →L[𝕜] H).adjoint y)‖ ^ 2 :=
        (div_le_iff₀' hQinv_pos).mpr hsq
      have hα_pos : 0 ≤ (‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ := by positivity
      calc
        r * ‖(y : H)‖ ^ 2 = (‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ *
            (‖(y : H)‖ ^ 2 / ‖(Q.symm : H →L[𝕜] H)‖ ^ 2) := by
          simp only [r, mul_inv]
          ring
        _ ≤ (‖(Q : H →L[𝕜] H)‖ ^ 2 + 1)⁻¹ *
            ‖V.starProjection ((Q : H →L[𝕜] H).adjoint y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv hα_pos
    linarith
  have hT_norm : ‖T‖ ≤ 1 - r := opNorm_le_of_isSymmetric_re_inner hT_symm hr1 hT_nonneg hT_le
  have hpow (n : ℕ) (y : QV) : ((1 - A) ^ n) (y : H) = ((T ^ n) y : H) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  have hpow_norm (n : ℕ) (y : QV) : ‖(T ^ n) y‖ ≤ (1 - r) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc
        ‖T ((T ^ n) y)‖ ≤ ‖T‖ * ‖(T ^ n) y‖ := T.le_opNorm _
        _ ≤ (1 - r) * ((1 - r) ^ n * ‖y‖) := mul_le_mul hT_norm ih (norm_nonneg _) hr1
        _ = (1 - r) * (1 - r) ^ n * ‖y‖ := by ring
  let y₀ : QV := ⟨QV.starProjection f, QV.starProjection_apply_mem f⟩
  have hy₀ : ‖y₀‖ = ‖QV.starProjection f‖ := rfl
  calc
    ‖((1 - A) ^ N) (QV.starProjection f)‖ = ‖(T ^ N) y₀‖ := by
      rw [hpow N y₀]
      rfl
    _ ≤ (1 - r) ^ N * ‖y₀‖ := hpow_norm N y₀
    _ = (1 - r) ^ N * ‖QV.starProjection f‖ := by rw [hy₀]
    _ ≤ (1 - r) ^ N * ‖f‖ := mul_le_mul_of_nonneg_left (QV.norm_starProjection_apply_le f)
      (pow_nonneg hr1 N)

/-- Unconditional strong convergence of the Neumann series
`∑_{k=0}^{N-1} A_V (I - A_V)^k f → π_{Q V} f` as `N → ∞`, valid for every Hilbert space `H`
(including `Subsingleton H`). -/
theorem tendsto_sum_gavrutaIterOp_starProjection_map
    (Q : H ≃L[𝕜] H) (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] (f : H) :
    Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, (Q.gavrutaIterOp V ∘L (1 - Q.gavrutaIterOp V) ^ k) f)
      atTop (𝓝 ((V.map (Q : H →ₗ[𝕜] H)).starProjection f)) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hconst (N : ℕ) :
        (∑ k ∈ Finset.range N, (Q.gavrutaIterOp V ∘L (1 - Q.gavrutaIterOp V) ^ k) f) =
          (V.map (Q : H →ₗ[𝕜] H)).starProjection f :=
      Subsingleton.elim _ _
    simp_rw [hconst]
    exact tendsto_const_nhds
  · set r : ℝ := ((‖(Q : H →L[𝕜] H)‖ ^ 2 + 1) * ‖(Q.symm : H →L[𝕜] H)‖ ^ 2)⁻¹
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 := Q.gavrutaRate_mem_Ioo
    have hr_lt : 1 - r < 1 := by linarith [hr.1]
    have hr_nonneg : 0 ≤ 1 - r := by linarith [hr.2]
    have hlim : Tendsto (fun N : ℕ ↦ (1 - r) ^ N * ‖f‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul tendsto_const_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    rw [norm_sub_rev]
    exact Q.norm_starProjection_map_sub_sum_gavrutaIterOp_le V f N

end NeumannSeries

end ContinuousLinearEquiv

/-! ### Part (d): Strong measurability of invertible images -/

namespace MeasureTheory

/-- If an operator field `B : Ω → E →L[𝕜] F` is strongly measurable on each constant vector
`h : E` and `u : Ω → E` is strongly measurable, then `ω ↦ B ω (u ω)` is strongly measurable. -/
theorem _root_.PaperLib.Analysis.InnerProductSpace.clm_apply
    {Ω 𝕜 E F : Type*} [MeasurableSpace Ω] [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace.PseudoMetrizableSpace F]
    {B : Ω → E →L[𝕜] F} {u : Ω → E}
    (hu : StronglyMeasurable u) (hB : ∀ h : E, StronglyMeasurable (fun ω ↦ B ω h)) :
    StronglyMeasurable (fun ω ↦ B ω (u ω)) := by
  classical
  induction u, hu using StronglyMeasurable.induction' with
  | const c => exact hB c
  | @pcw f g s _ _ hs ihf ihg =>
    have hfun : (fun ω ↦ B ω (s.piecewise f g ω)) =
        s.piecewise (fun ω ↦ B ω (f ω)) (fun ω ↦ B ω (g ω)) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
    rw [hfun]
    exact ihf.piecewise hs ihg
  | lim _ _ ih hlim =>
    refine stronglyMeasurable_of_tendsto atTop ih ?_
    rw [tendsto_pi_nhds]
    intro ω
    exact ((B ω).continuous.tendsto _).comp (hlim ω)

/-- Strong measurability of orthogonal projections transfers across any continuous linear
automorphism `Q : H ≃L[𝕜] H`: if `ω ↦ π_{W_ω} f` is strongly measurable for every `f : H`, then
`ω ↦ π_{Q W_ω} f` is strongly measurable for every `f : H`. -/
theorem stronglyMeasurable_starProjection_map
    {Ω 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (Q : H ≃L[𝕜] H) (W : Ω → Submodule 𝕜 H) [∀ ω, (W ω).HasOrthogonalProjection]
    (hW : ∀ f : H, StronglyMeasurable (fun ω ↦ (W ω).starProjection f)) (f : H) :
    StronglyMeasurable (fun ω ↦ ((W ω).map (Q : H →ₗ[𝕜] H)).starProjection f) := by
  let A : Ω → H →L[𝕜] H := fun ω ↦ Q.gavrutaIterOp (W ω)
  have hA : ∀ h : H, StronglyMeasurable (fun ω ↦ A ω h) := by
    intro h
    simp only [A, ContinuousLinearEquiv.gavrutaIterOp_apply]
    exact (Q.continuous.comp_stronglyMeasurable (hW ((Q : H →L[𝕜] H).adjoint h))).const_smul _
  have hIsubA : ∀ h : H, StronglyMeasurable (fun ω ↦ (1 - A ω) h) := fun h ↦ by
    simpa only [sub_apply, one_apply_eq_self] using
      (stronglyMeasurable_const.fun_sub (hA h))
  have hpow : ∀ k : ℕ, StronglyMeasurable (fun ω ↦ ((1 - A ω) ^ k) f) := by
    intro k
    induction k with
    | zero => simpa using stronglyMeasurable_const
    | succ k ih =>
      simp_rw [pow_succ', mul_apply_eq_comp]
      exact PaperLib.Analysis.InnerProductSpace.clm_apply ih hIsubA
  have hterm : ∀ k : ℕ, StronglyMeasurable (fun ω ↦ (A ω ∘L (1 - A ω) ^ k) f) := fun k ↦ by
    simpa only [ContinuousLinearMap.comp_apply] using PaperLib.Analysis.InnerProductSpace.clm_apply
      (hpow k) hA
  have hsum : ∀ N : ℕ, StronglyMeasurable
      (fun ω ↦ ∑ k ∈ Finset.range N, (A ω ∘L (1 - A ω) ^ k) f) :=
    fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hterm k
  refine stronglyMeasurable_of_tendsto atTop hsum ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact Q.tendsto_sum_gavrutaIterOp_starProjection_map (W ω) f

end MeasureTheory
