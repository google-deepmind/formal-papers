/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Complexification
public import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
public import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# Complexification, Operator-Norm Domains, Closed Range, and Idempotent Reduction

Canonical Layer 3 theory for unbounded operators (`LinearPMap`) directly atop `TauCeti`:

1. **Kato closed-range theorem**: a closed `A : E →ₗ.[𝕜] E` on a Banach space whose shift
   `c • I - A` has finite-dimensional cokernel has closed range, via `A.graphSmulSub c` and
   `ContinuousLinearMap.isClosed_range_of_finite_coker`.
2. **Operator-norm domain (`LinearPMap.OperatorNormDom`)**: when `0 ∈ A.continuousResolventSet`,
   the domain
   of `A` with exact norm `‖u‖ = ‖A u.val‖` is a Banach space, continuously embedded in `E` with
   operator norm `‖A.resolvent 0‖`, isometrically equivalent to `E` via `applyCLE` (explicit
   inverse `-A.resolvent 0`), and continuously equivalent to `A.graph`.
3. **Complexification (`Submodule.complexify`, `LinearPMap.complexify`)**: extending a real
   unbounded operator `A : E →ₗ.[ℝ] F` to `TauCeti.Complexification` with the Taylor norm,
   preserving and reflecting closedness, transferring real resolvents, conjugation symmetry
   (`‖R(star z, A_ℂ)‖ = ‖R(z, A_ℂ)‖`), norm-preserving `complexifyDual` via `strongDualEquiv`,
   and the isometric equivalence `TauCeti.Complexification (OperatorNormDom A) ≃L[ℂ]
   OperatorNormDom A.complexify`.
4. **Invariant idempotent reduction (`LinearPMap.IsInvariantIdempotent`)**: splitting a closed
   operator along a commuting continuous projection `P` into `partRange` and `partKer`,
   characterizing `resolventSet A` as the intersection of the reduced resolvent sets, and bounding
   `‖(hP.partKer).resolvent lam‖ ≤ ‖A.resolvent lam‖` with constant `1`.
5. **Non-vacuity witnesses (`[Nontrivial]`)**: the planar rotation `(x, y) ↦ (-y, x)` on `ℝ × ℝ`,
   closedness, `0 ∈ resolventSet`, eigenvectors for `±i`, full complex resolvent characterization
   (including `k * i` for `k : ℤ`, `k ≠ ±1`), and positive/negative `IsInvariantIdempotent`
   witnesses on `ℝ × ℝ`.

## Main declarations

* `LinearPMap.range_graphSmulSub_eq_range_smulSub`,
  `LinearPMap.IsClosed.isClosed_range_smulSub_of_finite_coker`,
  `LinearPMap.IsClosed.isClosed_range_smul_sub_of_finite_coker`,
  `LinearPMap.IsClosed.isClosed_range_of_finite_coker`.
* `LinearPMap.OperatorNormDom`, `OperatorNormDom.inclCLM`, `OperatorNormDom.applyCLM`,
  `OperatorNormDom.applyCLE`, `OperatorNormDom.equivGraph`, `OperatorNormDom.instCompleteSpace`,
  `OperatorNormDom.norm_inclCLM`, `OperatorNormDom.norm_applyCLM_apply`.
* `TauCeti.Complexification.norm_conj`, `TauCeti.Complexification.conjCLM`,
  `TauCeti.Complexification.complexifyDual`, `TauCeti.Complexification.norm_complexifyDual`.
* `Submodule.complexify`, `LinearPMap.complexify`, `LinearPMap.isClosed_complexify_iff`,
  `LinearPMap.ofReal_mem_resolventSet_complexify_iff`, `LinearPMap.resolvent_complexify_ofReal`,
  `LinearPMap.conj_mem_resolventSet_complexify_iff`, `LinearPMap.resolvent_complexify_conj`,
  `LinearPMap.norm_resolvent_complexify_conj`, `LinearPMap.operatorNormDomComplexifyCLE`.
* `LinearPMap.IsInvariantIdempotent`, `LinearPMap.IsInvariantIdempotent.id_sub`,
  `LinearPMap.IsInvariantIdempotent.partRange`, `LinearPMap.IsInvariantIdempotent.partKer`,
  `LinearPMap.IsInvariantIdempotent.splittingCLE`,
  `LinearPMap.IsInvariantIdempotent.mem_resolventSet_partRange_of_mem`,
  `LinearPMap.IsInvariantIdempotent.mem_resolventSet_partKer_of_mem`,
  `LinearPMap.IsInvariantIdempotent.mem_resolventSet_iff_partRange_and_partKer`,
  `LinearPMap.IsInvariantIdempotent.norm_resolvent_partRange_le`,
  `LinearPMap.IsInvariantIdempotent.norm_resolvent_partKer_le`.
* `LinearPMap.planarRotationPMapR2`,
  `LinearPMap.mem_resolventSet_planarRotationPMapR2_complexify_iff`,
  `LinearPMap.int_mul_I_mem_resolventSet_planarRotationPMapR2_complexify`,
  `LinearPMap.isInvariantIdempotent_id_planarRotationPMapR2`,
  `LinearPMap.isInvariantIdempotent_fstProj_id`,
  `LinearPMap.not_isInvariantIdempotent_fstProj_planarRotationPMapR2`.
-/

public section

noncomputable section

/-! ### 1. Kato closed-range theorem for closed `LinearPMap` -/

namespace LinearPMap

section KatoClosedRange

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The submodule range of `A.graphSmulSub c` agrees with `(A.smulSub c).range`. -/
theorem range_graphSmulSub_eq_range_smulSub (A : E →ₗ.[𝕜] E) (c : 𝕜) :
    LinearMap.range ((A.graphSmulSub c : A.graph →L[𝕜] E) : A.graph →ₗ[𝕜] E) =
      (A.smulSub c).range := by
  apply SetLike.coe_injective
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, A.range_graphSmulSub c,
    ← A.coe_range_smulSub c]

/-- **Kato closed-range theorem (submodule form).** A closed operator `A` on a Banach space whose
shift `c • I - A` has finite-dimensional cokernel `E ⧸ (A.smulSub c).range` has closed range. -/
theorem IsClosed.isClosed_range_smulSub_of_finite_coker [CompleteSpace 𝕜] [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hA : A.IsClosed) (c : 𝕜)
    (hcoker : FiniteDimensional 𝕜 (E ⧸ (A.smulSub c).range)) :
    _root_.IsClosed ((A.smulSub c).range : Set E) := by
  have : CompleteSpace A.graph := hA.completeSpace_coe
  have hreq := A.range_graphSmulSub_eq_range_smulSub c
  rw [← hreq]
  have : FiniteDimensional 𝕜
      (E ⧸ LinearMap.range ((A.graphSmulSub c : A.graph →L[𝕜] E) : A.graph →ₗ[𝕜] E)) := by
    rwa [hreq]
  exact ContinuousLinearMap.isClosed_range_of_finite_coker (A.graphSmulSub c)

/-- **Kato closed-range theorem (set-range form).** If `A` is closed on a Banach space and
`E ⧸ (A.smulSub c).range` is finite-dimensional, then `Set.range (fun x ↦ c • x - A x)` is
closed. -/
theorem IsClosed.isClosed_range_smul_sub_of_finite_coker [CompleteSpace 𝕜] [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hA : A.IsClosed) (c : 𝕜)
    (hcoker : FiniteDimensional 𝕜 (E ⧸ (A.smulSub c).range)) :
    _root_.IsClosed (Set.range fun x : A.domain ↦ c • (x : E) - A x) := by
  rw [← A.coe_range_smulSub c]
  exact hA.isClosed_range_smulSub_of_finite_coker c hcoker

/-- **Kato closed-range theorem for `A` itself.** A closed operator `A` on a Banach space whose
range has finite-dimensional cokernel has closed range. -/
theorem IsClosed.isClosed_range_of_finite_coker [CompleteSpace 𝕜] [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hA : A.IsClosed)
    (hcoker : FiniteDimensional 𝕜 (E ⧸ LinearMap.range A.toFun)) :
    _root_.IsClosed (LinearMap.range A.toFun : Set E) := by
  have hr : (A.smulSub 0).range = LinearMap.range A.toFun := by
    ext y
    simp only [LinearMap.mem_range, smulSub_apply, zero_smul, zero_sub]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa only [A.map_neg, toFun_eq_coe] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simpa only [A.map_neg, toFun_eq_coe, neg_neg] using hx⟩⟩
  rw [← hr]
  exact hA.isClosed_range_smulSub_of_finite_coker 0 (hr ▸ hcoker)

end KatoClosedRange

/-! ### 2. Operator-norm domain `LinearPMap.OperatorNormDom` -/

/-- The domain of a partial linear map `A : E →ₗ.[𝕜] E`, wrapped so that it carries the operator
seminorm `‖u‖ = ‖A u.val‖` (a genuine Banach-space norm when `E` is complete and
`0 ∈ A.continuousResolventSet`). -/
@[ext]
structure OperatorNormDom {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ.[𝕜] E) where
  /-- The underlying domain vector of `A`. -/
  val : A.domain

namespace OperatorNormDom

section Module

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] {A : E →ₗ.[𝕜] E}

instance : Zero (OperatorNormDom A) := ⟨⟨0⟩⟩

instance : Add (OperatorNormDom A) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (OperatorNormDom A) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (OperatorNormDom A) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance : SMul ℕ (OperatorNormDom A) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance : SMul ℤ (OperatorNormDom A) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance : SMul 𝕜 (OperatorNormDom A) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp] theorem coe_zero : (0 : OperatorNormDom A).val = 0 := (rfl)

@[simp] theorem coe_add (u v : OperatorNormDom A) : (u + v).val = u.val + v.val := (rfl)

@[simp] theorem coe_neg (u : OperatorNormDom A) : (-u).val = -u.val := (rfl)

@[simp] theorem coe_sub (u v : OperatorNormDom A) : (u - v).val = u.val - v.val := (rfl)

@[simp] theorem coe_smul (c : 𝕜) (u : OperatorNormDom A) : (c • u).val = c • u.val := (rfl)

@[simp] theorem coe_nsmul (n : ℕ) (u : OperatorNormDom A) : (n • u).val = n • u.val := (rfl)

@[simp] theorem coe_zsmul (n : ℤ) (u : OperatorNormDom A) : (n • u).val = n • u.val := (rfl)

instance : AddCommGroup (OperatorNormDom A) :=
  Function.Injective.addCommGroup OperatorNormDom.val (fun _ _ h ↦ OperatorNormDom.ext h)
    (rfl) (fun _ _ ↦ (rfl)) (fun _ ↦ (rfl)) (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl))

instance : Module 𝕜 (OperatorNormDom A) where
  one_smul u := OperatorNormDom.ext (one_smul 𝕜 u.val)
  mul_smul c d u := OperatorNormDom.ext (mul_smul c d u.val)
  smul_zero c := OperatorNormDom.ext (smul_zero c)
  smul_add c u v := OperatorNormDom.ext (smul_add c u.val v.val)
  add_smul c d u := OperatorNormDom.ext (add_smul c d u.val)
  zero_smul u := OperatorNormDom.ext (zero_smul 𝕜 u.val)

end Module

section Seminormed

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- The operator seminorm `‖u‖ = ‖A u.val‖` on `OperatorNormDom A`. -/
instance : Norm (OperatorNormDom A) := ⟨fun u ↦ ‖A u.val‖⟩

@[simp] theorem norm_eq (u : OperatorNormDom A) : ‖u‖ = ‖A u.val‖ := (rfl)

/-- The operator seminorm satisfies the `SeminormedSpace.Core` axioms. -/
theorem seminormedSpaceCore : SeminormedSpace.Core 𝕜 (OperatorNormDom A) where
  norm_nonneg u := norm_nonneg (A u.val)
  norm_smul c u := by change ‖A (c • u.val)‖ = ‖c‖ * ‖A u.val‖; rw [A.map_smul, norm_smul]
  norm_triangle u v := by
    change ‖A (u.val + v.val)‖ ≤ ‖A u.val‖ + ‖A v.val‖
    rw [A.map_add]; exact norm_add_le _ _

/-- The seminormed additive group structure on `OperatorNormDom A` induced by `‖u‖ = ‖A u.val‖`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (OperatorNormDom A) :=
  SeminormedAddCommGroup.ofCore seminormedSpaceCore

/-- The normed space structure on `OperatorNormDom A` induced by `‖u‖ = ‖A u.val‖`. -/
instance instNormedSpace : NormedSpace 𝕜 (OperatorNormDom A) where
  norm_smul_le c u := (seminormedSpaceCore.norm_smul c u).le

variable (A)

/-- Applying `A` as a continuous linear map `OperatorNormDom A →L[𝕜] E` (an exact isometry). -/
def applyCLM : OperatorNormDom A →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ A u.val
      map_add' := fun u v ↦ A.map_add u.val v.val
      map_smul' := fun c u ↦ A.map_smul c u.val }
    1 fun u ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq, one_mul, le_rfl]

variable {A}

@[simp] theorem applyCLM_apply (u : OperatorNormDom A) : applyCLM A u = A u.val := (rfl)

/-- `applyCLM A` is an exact isometry from `OperatorNormDom A` to `E`. -/
theorem norm_applyCLM_apply (u : OperatorNormDom A) : ‖applyCLM A u‖ = ‖u‖ := (rfl)

end Seminormed

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- When `0 ∈ A.continuousResolventSet`, `‖u‖ = ‖A u.val‖` is definite, making `OperatorNormDom A`
normed. -/
instance instNormedAddCommGroup [Fact ((0 : 𝕜) ∈ A.continuousResolventSet)] :
    NormedAddCommGroup (OperatorNormDom A) where
  eq_of_dist_eq_zero {u v} h := by
    rw [dist_eq_norm, norm_eq, coe_sub, norm_eq_zero] at h
    have h0 : A (u.val - v.val) = (0 : 𝕜) • ((u.val - v.val : A.domain) : E) := by
      simpa only [zero_smul] using h
    exact OperatorNormDom.ext (sub_eq_zero.mp <|
      LinearPMap.eq_zero_of_apply_eq_smul
        (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) _ h0)

variable (A) [Fact ((0 : 𝕜) ∈ A.continuousResolventSet)]

private theorem resolvent_zero_apply_apply (u : A.domain) : -(A.resolvent 0 (A u)) = (u : E) := by
  have h := A.resolvent_smul_sub_apply (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) u
  simpa only [zero_smul, zero_sub, _root_.map_neg] using h

private theorem apply_neg_resolvent_zero (y : E) :
    A ⟨-(A.resolvent 0 y), A.domain.neg_mem
      (A.resolvent_mem_domain (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) y)⟩ = y := by
  have hmem := A.resolvent_mem_domain (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) y
  have h := A.apply_resolvent (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) y
  simp only [zero_smul, zero_sub] at h
  have hneg : (⟨-(A.resolvent 0 y), A.domain.neg_mem hmem⟩ : A.domain) =
      -⟨A.resolvent 0 y, hmem⟩ := Subtype.ext rfl
  rw [hneg, A.map_neg, h, neg_neg]

/-- The canonical continuous inclusion `OperatorNormDom A →L[𝕜] E` sending `u ↦ (u.val : E)`. -/
def inclCLM : OperatorNormDom A →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : E)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖A.resolvent 0‖ fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq]
      rw [← resolvent_zero_apply_apply A u.val, norm_neg]
      exact (A.resolvent 0).le_opNorm (A u.val)

@[simp] theorem inclCLM_apply (u : OperatorNormDom A) : inclCLM A u = (u.val : E) := (rfl)

/-- Pointwise norm bound `‖inclCLM A u‖ ≤ ‖A.resolvent 0‖ * ‖u‖`. -/
theorem norm_inclCLM_apply_le (u : OperatorNormDom A) :
    ‖inclCLM A u‖ ≤ ‖A.resolvent 0‖ * ‖u‖ := by
  rw [inclCLM_apply, ← resolvent_zero_apply_apply A u.val, norm_neg, norm_eq]
  exact (A.resolvent 0).le_opNorm (A u.val)

/-- Operator norm upper bound `‖inclCLM A‖ ≤ ‖A.resolvent 0‖`. -/
theorem norm_inclCLM_le : ‖inclCLM A‖ ≤ ‖A.resolvent 0‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_inclCLM_apply_le A)

/-- The isometric continuous linear equivalence `OperatorNormDom A ≃L[𝕜] E` given by `u ↦ A u.val`,
with explicit inverse `y ↦ ⟨-A.resolvent 0 y, ...⟩`. -/
def applyCLE : OperatorNormDom A ≃L[𝕜] E :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun u ↦ A u.val
      invFun := fun y ↦
        ⟨⟨-(A.resolvent 0 y), A.domain.neg_mem
          (A.resolvent_mem_domain (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) y)⟩⟩
      map_add' := fun u v ↦ A.map_add u.val v.val
      map_smul' := fun c u ↦ A.map_smul c u.val
      left_inv := fun u ↦ OperatorNormDom.ext (Subtype.ext (resolvent_zero_apply_apply A u.val))
      right_inv := fun y ↦ apply_neg_resolvent_zero A y }
    1 1
    (fun u ↦ by simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq, one_mul,
      le_rfl])
    (fun y ↦ by
      simp only [LinearEquiv.coe_symm_mk, one_mul, norm_eq]
      rw [apply_neg_resolvent_zero])

@[simp] theorem applyCLE_apply (u : OperatorNormDom A) : applyCLE A u = A u.val := (rfl)

@[simp]
theorem applyCLE_symm_apply (y : E) :
    (applyCLE A).symm y =
      ⟨⟨-(A.resolvent 0 y), A.domain.neg_mem
        (A.resolvent_mem_domain (Fact.out : (0 : 𝕜) ∈ A.continuousResolventSet) y)⟩⟩ :=
  (rfl)

/-- Coercing `(applyCLE A).symm y` to `E` gives `-A.resolvent 0 y`. -/
theorem applyCLE_symm_val_coe (y : E) : (((applyCLE A).symm y).val : E) = -(A.resolvent 0 y) :=
  (rfl)

/-- `applyCLE A` preserves the norm exactly. -/
theorem norm_applyCLE_apply (u : OperatorNormDom A) : ‖applyCLE A u‖ = ‖u‖ := (rfl)

/-- `(applyCLE A).symm` preserves the norm exactly. -/
theorem norm_applyCLE_symm_apply (y : E) : ‖(applyCLE A).symm y‖ = ‖y‖ := by
  rw [norm_eq]; exact congrArg norm (apply_neg_resolvent_zero A y)

/-- The operator norm of `inclCLM A` equals `‖A.resolvent 0‖`. -/
@[simp]
theorem norm_inclCLM : ‖inclCLM A‖ = ‖A.resolvent 0‖ := by
  refine le_antisymm (norm_inclCLM_le A) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg (inclCLM A))
    fun y ↦ ?_
  calc ‖A.resolvent 0 y‖ = ‖-(A.resolvent 0 y)‖ := (norm_neg _).symm
    _ = ‖inclCLM A ((applyCLE A).symm y)‖ := rfl
    _ ≤ ‖inclCLM A‖ * ‖(applyCLE A).symm y‖ := (inclCLM A).le_opNorm _
    _ = ‖inclCLM A‖ * ‖y‖ := by rw [norm_applyCLE_symm_apply]

/-- When `E` is complete and `0 ∈ A.continuousResolventSet`, `OperatorNormDom A` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (OperatorNormDom A) :=
  ((applyCLE A).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (applyCLE A).surjective).2 inferInstance

/-- Continuous linear equivalence between `OperatorNormDom A` and `A.graph` with the product norm
`max ‖x‖ ‖A x‖`. -/
def equivGraph : OperatorNormDom A ≃L[𝕜] A.graph :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun u ↦ ⟨((u.val : E), A u.val), A.mem_graph u.val⟩
      invFun := fun p ↦
        ⟨⟨p.val.1, by obtain ⟨u, hu1, -⟩ := A.mem_graph_iff.mp p.property; exact hu1 ▸ u.property⟩⟩
      map_add' := fun u v ↦ Subtype.ext (by ext <;> simp [A.map_add])
      map_smul' := fun c u ↦ Subtype.ext (by ext <;> simp [A.map_smul])
      left_inv := fun _ ↦ OperatorNormDom.ext (Subtype.ext rfl)
      right_inv := fun p ↦ by
        apply Subtype.ext
        obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp p.property
        ext
        · rfl
        · dsimp only
          have hsub : (⟨p.val.1, hu1 ▸ u.property⟩ : A.domain) = u := Subtype.ext hu1.symm
          rw [hsub, hu2] }
    (max ‖A.resolvent 0‖ 1) 1
    (fun u ↦ by
      change ‖((u.val : E), A u.val)‖ ≤ max ‖A.resolvent 0‖ 1 * ‖u‖
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖(u.val : E)‖ = ‖inclCLM A u‖ := rfl
          _ ≤ ‖A.resolvent 0‖ * ‖u‖ := norm_inclCLM_apply_le A u
          _ ≤ max ‖A.resolvent 0‖ 1 * ‖u‖ := by gcongr; exact le_max_left _ _
      · calc ‖A u.val‖ = 1 * ‖u‖ := by rw [one_mul, norm_eq]
          _ ≤ max ‖A.resolvent 0‖ 1 * ‖u‖ := by gcongr; exact le_max_right _ _)
    (fun p ↦ by
      obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp p.property
      simp only [LinearEquiv.coe_symm_mk, one_mul, norm_eq]
      have hval : A ⟨p.val.1, (by
          obtain ⟨v, hv1, -⟩ := A.mem_graph_iff.mp p.property
          exact hv1 ▸ v.property)⟩ = p.val.2 := by
        have hv : (⟨p.val.1, (by
            obtain ⟨v, hv1, -⟩ := A.mem_graph_iff.mp p.property
            exact hv1 ▸ v.property)⟩ : A.domain) = u := Subtype.ext hu1.symm
        rw [hv, hu2]
      change ‖A ⟨p.val.1, _⟩‖ ≤ ‖(p : E × E)‖
      rw [hval]
      exact norm_snd_le (p : E × E))

@[simp] theorem equivGraph_apply_coe (u : OperatorNormDom A) :
    ((equivGraph A u : A.graph) : E × E) = ((u.val : E), A u.val) := (rfl)

@[simp] theorem equivGraph_symm_apply_coe (p : A.graph) :
    (((equivGraph A).symm p).val : E) = (p : E × E).1 := (rfl)

end Normed

end OperatorNormDom

end LinearPMap

/-! ### 3. Taylor-norm conjugation isometry and `complexifyDual` -/

namespace TauCeti.Complexification

section ConjNorm

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Complex conjugation on `TauCeti.Complexification X` is an exact isometry for the Taylor
seminorm. -/
@[simp]
theorem norm_conj (z : Complexification X) : ‖conj X z‖ = ‖z‖ := by
  have hle : ∀ w : Complexification X, ‖conj X w‖ ≤ ‖w‖ := fun w ↦
    norm_le_iff.2 fun u ↦ by
      have hre : ((u : ℂ) • conj X w).re = (((u⁻¹ : Circle) : ℂ) • w).re := by
        simp only [smul_re, conj_re, conj_im, Circle.coe_inv_eq_conj, Complex.conj_re,
          Complex.conj_im, smul_neg, neg_smul, sub_neg_eq_add]
      rw [hre]
      exact norm_circle_smul_re_le u⁻¹ w
  exact le_antisymm (hle z) (by simpa only [conj_conj] using hle (conj X z))

/-- Conjugating a bounded `ℂ`-linear operator `R` on `Complexification X` by `conjCLE X` produces
a bounded `ℂ`-linear operator `w ↦ conj X (R (conj X w))` with the same operator norm. -/
def conjOp (R : Complexification X →L[ℂ] Complexification X) :
    Complexification X →L[ℂ] Complexification X where
  toFun w := conjCLE X (R (conjCLE X w))
  map_add' u v := by simp only [coe_conjCLE, map_add]
  map_smul' c w := by
    simp only [coe_conjCLE, map_smulₛₗ, RingHom.id_apply]
    have hstar : starRingEnd ℂ (starRingEnd ℂ c) = c := star_star c
    rw [hstar]
  cont := (conjCLE X).continuous.comp (R.continuous.comp (conjCLE X).continuous)

@[simp]
theorem conjOp_apply (R : Complexification X →L[ℂ] Complexification X) (w : Complexification X) :
    conjOp R w = conj X (R (conj X w)) := by
  change conjCLE X (R (conjCLE X w)) = conj X (R (conj X w))
  simp only [coe_conjCLE]

@[simp]
theorem conjOp_conjOp (R : Complexification X →L[ℂ] Complexification X) :
    conjOp (conjOp R) = R := by
  ext w <;> simp only [conjOp_apply, conj_conj]

/-- Conjugation preserves the operator norm of a bounded complex-linear operator. -/
@[simp]
theorem norm_conjOp (R : Complexification X →L[ℂ] Complexification X) : ‖conjOp R‖ = ‖R‖ := by
  have hle : ∀ S : Complexification X →L[ℂ] Complexification X, ‖conjOp S‖ ≤ ‖S‖ := fun S ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w ↦ by
      rw [conjOp_apply, norm_conj]
      calc ‖S (conj X w)‖ ≤ ‖S‖ * ‖conj X w‖ := S.le_opNorm _
        _ = ‖S‖ * ‖w‖ := by rw [norm_conj]
  exact le_antisymm (hle R) (by simpa only [conjOp_conjOp] using hle (conjOp R))

end ConjNorm

section Dual

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Complexification of a continuous real linear functional `m : V →L[ℝ] ℝ` to `Complexification V
→L[ℂ] ℂ`, sending `z ↦ ⟨m z.re, m z.im⟩`, built directly via `strongDualEquiv`. -/
def complexifyDual (m : V →L[ℝ] ℝ) : Complexification V →L[ℂ] ℂ :=
  strongDualEquiv V (ofReal m)

/-- Definitional unfolding of `complexifyDual`. -/
theorem complexifyDual_def (m : V →L[ℝ] ℝ) :
    complexifyDual m = strongDualEquiv V (ofReal m) := (rfl)

/-- Explicit real/imaginary formula for `complexifyDual m`. -/
theorem complexifyDual_apply (m : V →L[ℝ] ℝ) (z : Complexification V) :
    complexifyDual m z = ⟨m z.re, m z.im⟩ := by
  rw [complexifyDual_def, strongDualEquiv_apply]; apply Complex.ext <;> simp

@[simp] theorem complexifyDual_apply_re (m : V →L[ℝ] ℝ) (z : Complexification V) :
    (complexifyDual m z).re = m z.re := by rw [complexifyDual_apply]

@[simp] theorem complexifyDual_apply_im (m : V →L[ℝ] ℝ) (z : Complexification V) :
    (complexifyDual m z).im = m z.im := by rw [complexifyDual_apply]

@[simp] theorem complexifyDual_ofReal (m : V →L[ℝ] ℝ) (x : V) :
    complexifyDual m (ofReal x) = (m x : ℂ) := by apply Complex.ext <;> simp

@[simp] theorem complexifyDual_conj (m : V →L[ℝ] ℝ) (z : Complexification V) :
    complexifyDual m (conj V z) = star (complexifyDual m z) := by apply Complex.ext <;> simp

@[simp] theorem complexifyDual_zero : complexifyDual (0 : V →L[ℝ] ℝ) = 0 := by
  ext z : 1; apply Complex.ext <;> simp

@[simp] theorem complexifyDual_add (m₁ m₂ : V →L[ℝ] ℝ) :
    complexifyDual (m₁ + m₂) = complexifyDual m₁ + complexifyDual m₂ := by
  ext z : 1; apply Complex.ext <;> simp

@[simp] theorem complexifyDual_smul (r : ℝ) (m : V →L[ℝ] ℝ) :
    complexifyDual (r • m) = r • complexifyDual m := by
  ext z : 1; apply Complex.ext <;> simp

/-- `complexifyDual` preserves the operator norm exactly for the Taylor seminorm. -/
@[simp]
theorem norm_complexifyDual (m : V →L[ℝ] ℝ) : ‖complexifyDual m‖ = ‖m‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun z ↦ ?_
    set c : ℂ := complexifyDual m z with hcdef
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, norm_zero]; exact mul_nonneg (norm_nonneg m) (norm_nonneg z)
    have hnorm : (0 : ℝ) < ‖c‖ := norm_pos_iff.2 hc0
    let u : Circle := ⟨star c / (‖c‖ : ℂ), by simp [Submonoid.unitSphere, hnorm.ne']⟩
    have huc : ((u : ℂ) * c).re = ‖c‖ := by
      have hmul : (u : ℂ) * c = (‖c‖ : ℂ) := by
        change (star c / (‖c‖ : ℂ)) * c = (‖c‖ : ℂ)
        rw [RCLike.star_def, div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hnorm.ne')]
      rw [hmul, Complex.ofReal_re]
    have hre : ((u : ℂ) * c).re = m ((u : ℂ) • z).re := by
      rw [hcdef, ← smul_eq_mul, ← (complexifyDual m).map_smul (u : ℂ) z, complexifyDual_apply_re]
    rw [← huc, hre]
    calc m ((u : ℂ) • z).re ≤ |m ((u : ℂ) • z).re| := le_abs_self _
      _ = ‖m ((u : ℂ) • z).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖m‖ * ‖((u : ℂ) • z).re‖ := m.le_opNorm _
      _ ≤ ‖m‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_circle_smul_re_le u z) (norm_nonneg m)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa only [complexifyDual_ofReal, Complex.norm_real, norm_ofReal] using
      (complexifyDual m).le_opNorm (ofReal x)

end Dual

end TauCeti.Complexification

/-! ### 4. Complexification of submodules and unbounded operators -/

namespace Submodule

open TauCeti TauCeti.Complexification

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complexification `S ⊕ i S` of a real submodule `S` inside `TauCeti.Complexification E`. -/
def complexify (S : Submodule ℝ E) : Submodule ℂ (Complexification E) where
  carrier := {z | z.re ∈ S ∧ z.im ∈ S}
  add_mem' hz hw := ⟨S.add_mem hz.1 hw.1, S.add_mem hz.2 hw.2⟩
  zero_mem' := ⟨S.zero_mem, S.zero_mem⟩
  smul_mem' c _ hz :=
    ⟨S.sub_mem (S.smul_mem c.re hz.1) (S.smul_mem c.im hz.2),
      S.add_mem (S.smul_mem c.im hz.1) (S.smul_mem c.re hz.2)⟩

/-- Definitional carrier of `Submodule.complexify`. -/
theorem complexify_def (S : Submodule ℝ E) :
    (S.complexify : Set (Complexification E)) = {z | z.re ∈ S ∧ z.im ∈ S} := (rfl)

@[simp, grind =] theorem mem_complexify_iff (S : Submodule ℝ E) (z : Complexification E) :
    z ∈ S.complexify ↔ z.re ∈ S ∧ z.im ∈ S := Iff.rfl

/-- A real vector `ofReal x` lies in `S.complexify` iff `x ∈ S`. -/
theorem ofReal_mem_complexify_iff (S : Submodule ℝ E) (x : E) :
    ofReal x ∈ S.complexify ↔ x ∈ S := by simp [S.zero_mem]

/-- Conjugation preserves membership in `S.complexify`. -/
theorem conj_mem_complexify_iff (S : Submodule ℝ E) (z : Complexification E) :
    conj E z ∈ S.complexify ↔ z ∈ S.complexify := by simp [S.neg_mem_iff]

end Submodule

namespace LinearPMap

open TauCeti TauCeti.Complexification

section Algebraic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The complex-linear extension `A_ℂ (x + i y) = A x + i A y` of a real partial linear map
`A : E →ₗ.[ℝ] F`, with domain `{z | z.re ∈ A.domain ∧ z.im ∈ A.domain}`. -/
def complexify (A : E →ₗ.[ℝ] F) : Complexification E →ₗ.[ℂ] Complexification F where
  domain := A.domain.complexify
  toFun :=
    { toFun := fun z ↦
        ⟨A ⟨z.val.re, ((A.domain.mem_complexify_iff _).mp z.property).1⟩,
         A ⟨z.val.im, ((A.domain.mem_complexify_iff _).mp z.property).2⟩⟩
      map_add' := fun z w ↦ by
        apply Complexification.ext <;> simp only [add_re, add_im]
        · exact A.map_add ⟨z.val.re, _⟩ ⟨w.val.re, _⟩
        · exact A.map_add ⟨z.val.im, _⟩ ⟨w.val.im, _⟩
      map_smul' := fun c z ↦ by
        have hre : (⟨(c • z.val).re, ((A.domain.mem_complexify_iff _).mp (c • z).property).1⟩ :
            A.domain) = c.re • ⟨z.val.re, ((A.domain.mem_complexify_iff _).mp z.property).1⟩ -
              c.im • ⟨z.val.im, ((A.domain.mem_complexify_iff _).mp z.property).2⟩ :=
          Subtype.ext rfl
        have him : (⟨(c • z.val).im, ((A.domain.mem_complexify_iff _).mp (c • z).property).2⟩ :
            A.domain) = c.im • ⟨z.val.re, ((A.domain.mem_complexify_iff _).mp z.property).1⟩ +
              c.re • ⟨z.val.im, ((A.domain.mem_complexify_iff _).mp z.property).2⟩ :=
          Subtype.ext rfl
        apply Complexification.ext
        · change A ⟨(c • z.val).re, _⟩ = c.re • A _ - c.im • A _
          rw [hre, A.map_sub, A.map_smul, A.map_smul]
        · change A ⟨(c • z.val).im, _⟩ = c.im • A _ + c.re • A _
          rw [him, A.map_add, A.map_smul, A.map_smul] }

/-- Definitional domain of `A.complexify`. -/
theorem complexify_domain (A : E →ₗ.[ℝ] F) : A.complexify.domain = A.domain.complexify := (rfl)

@[simp, grind =]
theorem mem_domain_complexify_iff (A : E →ₗ.[ℝ] F) (z : Complexification E) :
    z ∈ A.complexify.domain ↔ z.re ∈ A.domain ∧ z.im ∈ A.domain := by
  rw [complexify_domain, Submodule.mem_complexify_iff]

@[simp]
theorem complexify_apply_re (A : E →ₗ.[ℝ] F) (z : A.complexify.domain) :
    (A.complexify z).re = A ⟨z.val.re, ((A.mem_domain_complexify_iff _).mp z.property).1⟩ := (rfl)

@[simp]
theorem complexify_apply_im (A : E →ₗ.[ℝ] F) (z : A.complexify.domain) :
    (A.complexify z).im = A ⟨z.val.im, ((A.mem_domain_complexify_iff _).mp z.property).2⟩ := (rfl)

@[simp]
theorem complexify_ofReal (A : E →ₗ.[ℝ] F) (x : A.domain) :
    A.complexify ⟨ofReal (x : E),
      by rw [complexify_domain, Submodule.ofReal_mem_complexify_iff]; exact x.property⟩ =
      ofReal (A x) := by
  apply Complexification.ext
  · simp
  · simp only [complexify_apply_im, ofReal_im]
    convert A.map_zero using 2

/-- Conjugation preserves membership in `A.complexify.domain`. -/
theorem conj_mem_domain_complexify_iff (A : E →ₗ.[ℝ] F) (z : Complexification E) :
    conj E z ∈ A.complexify.domain ↔ z ∈ A.complexify.domain := by
  rw [complexify_domain, Submodule.conj_mem_complexify_iff]

@[simp]
theorem complexify_conj (A : E →ₗ.[ℝ] F) (z : A.complexify.domain) :
    A.complexify ⟨conj E z.val, (A.conj_mem_domain_complexify_iff z.val).mpr z.property⟩ =
      conj F (A.complexify z) := by
  apply Complexification.ext
  · simp only [complexify_apply_re, conj_re]
  · simp only [complexify_apply_im, conj_im]
    exact A.map_neg ⟨z.val.im, ((A.mem_domain_complexify_iff _).mp z.property).2⟩

/-- Graph membership for `A.complexify` is graph membership for `A` in both coordinates. -/
theorem mem_graph_complexify_iff (A : E →ₗ.[ℝ] F)
    (z : Complexification E) (w : Complexification F) :
    (z, w) ∈ A.complexify.graph ↔ (z.re, w.re) ∈ A.graph ∧ (z.im, w.im) ∈ A.graph := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := A.complexify.mem_graph_iff.mp h
    exact ⟨A.mem_graph ⟨u.val.re, ((A.mem_domain_complexify_iff _).mp u.property).1⟩,
      A.mem_graph ⟨u.val.im, ((A.mem_domain_complexify_iff _).mp u.property).2⟩⟩
  · rintro ⟨hr, hi⟩
    obtain ⟨ur, hur, hAr⟩ := A.mem_graph_iff.mp hr
    obtain ⟨ui, hui, hAi⟩ := A.mem_graph_iff.mp hi
    dsimp only at hur hui hAr hAi
    refine A.complexify.mem_graph_iff.mpr
      ⟨⟨z, (A.mem_domain_complexify_iff _).mpr ⟨hur ▸ ur.property, hui ▸ ui.property⟩⟩, rfl, ?_⟩
    apply Complexification.ext
    · simpa only [complexify_apply_re, ← hur] using hAr
    · simpa only [complexify_apply_im, ← hui] using hAi

/-- Conjugation preserves the graph of `A.complexify`. -/
theorem conj_mem_graph_complexify_iff (A : E →ₗ.[ℝ] F)
    (z : Complexification E) (w : Complexification F) :
    (conj E z, conj F w) ∈ A.complexify.graph ↔ (z, w) ∈ A.complexify.graph := by
  rw [mem_graph_complexify_iff, mem_graph_complexify_iff]
  simp only [conj_re, conj_im]
  exact and_congr_right fun _ ↦ by
    simpa only [Prod.neg_mk] using A.graph.neg_mem_iff (x := (z.im, w.im))

/-- `LinearPMap.complexify` is injective on partial linear maps. -/
theorem complexify_injective : Function.Injective (complexify : (E →ₗ.[ℝ] F) → _) := by
  intro A B h
  apply eq_of_eq_graph
  ext ⟨x, y⟩
  have heq := congrArg (fun T ↦ (ofReal x, ofReal y) ∈ T.graph) h
  simpa only [mem_graph_complexify_iff, ofReal_re, ofReal_im, Prod.mk_zero_zero,
    Submodule.zero_mem, and_true] using iff_of_eq heq

end Algebraic

section ClosedAndResolvent

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Complexification preserves and reflects closedness of unbounded operators. -/
@[simp]
theorem isClosed_complexify_iff (A : E →ₗ.[ℝ] F) : A.complexify.IsClosed ↔ A.IsClosed := by
  let q := ((equivProd E).toHomeomorph.prodCongr (equivProd F).toHomeomorph).trans
    (Homeomorph.prodProdProdComm E E F F)
  have hg : (A.complexify.graph : Set _) =
      q ⁻¹' ((A.graph : Set (E × F)) ×ˢ (A.graph : Set (E × F))) := by
    ext ⟨z, w⟩
    have hq : q (z, w) = ((z.re, w.re), (z.im, w.im)) := by
      simp [q, Homeomorph.prodProdProdComm]
    simp only [SetLike.mem_coe, mem_graph_complexify_iff, Set.mem_preimage, hq, Set.mem_prod]
  simp only [LinearPMap.IsClosed]
  rw [hg, q.isClosed_preimage]
  refine ⟨fun h ↦ ?_, fun h ↦ h.prod h⟩
  have h' := h.preimage (continuous_id.prodMk (continuous_const (y := (0 : E × F))))
  have hs : (fun p : E × F ↦ (p, (0 : E × F))) ⁻¹'
      ((A.graph : Set (E × F)) ×ˢ (A.graph : Set (E × F))) = A.graph := by
    ext p; simp only [Set.mem_preimage, Set.mem_prod, SetLike.mem_coe, Submodule.zero_mem, and_true]
  exact hs ▸ h'

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real resolvent `R` of `A` at `r : ℝ` complexifies to a complex resolvent `R.complexify`. -/
theorem IsResolventAt.complexify {A : V →ₗ.[ℝ] V} {r : ℝ} {R : V →L[ℝ] V}
    (h : IsResolventAt A r R) : IsResolventAt A.complexify (r : ℂ) R.complexify := by
  rw [isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun z ↦ ?_, fun ⟨p, q⟩ hp ↦ ?_⟩
  · rw [mem_graph_complexify_iff]
    exact ⟨by simpa only [ContinuousLinearMap.complexify_apply_re, sub_re, Complex.coe_smul,
        real_smul_re] using h.1 z.re,
      by simpa only [ContinuousLinearMap.complexify_apply_im, sub_im, Complex.coe_smul,
        real_smul_im] using h.1 z.im⟩
  · rw [mem_graph_complexify_iff] at hp
    apply Complexification.ext
    · simpa only [ContinuousLinearMap.complexify_apply_re, sub_re, Complex.coe_smul,
        real_smul_re] using h.2 (p.re, q.re) hp.1
    · simpa only [ContinuousLinearMap.complexify_apply_im, sub_im, Complex.coe_smul,
        real_smul_im] using h.2 (p.im, q.im) hp.2

/-- A real scalar `r` lies in `A.continuousResolventSet` iff `(r : ℂ)` lies in
`A.complexify.continuousResolventSet`. -/
@[simp]
theorem ofReal_mem_resolventSet_complexify_iff {A : V →ₗ.[ℝ] V} {r : ℝ} :
    (r : ℂ) ∈ A.complexify.continuousResolventSet ↔ r ∈ A.continuousResolventSet := by
  rw [mem_continuousResolventSet_iff, mem_continuousResolventSet_iff]
  refine ⟨?_, fun ⟨R, hR⟩ ↦ ⟨R.complexify, hR.complexify⟩⟩
  rintro ⟨R, hR⟩
  rw [isResolventAt_iff_forall_mem_graph] at hR
  let R₀ : V →L[ℝ] V :=
    (reCLM V).comp ((R.restrictScalars ℝ).comp (ofRealLI V).toContinuousLinearMap)
  refine ⟨R₀, isResolventAt_iff_forall_mem_graph.mpr ⟨fun y ↦ ?_, fun ⟨x, w⟩ hx ↦ ?_⟩⟩
  · have hy := (mem_graph_complexify_iff A _ _).mp (hR.1 (ofReal y))
    simpa only [R₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, ofRealLI_apply, reCLM_apply, sub_re,
      Complex.coe_smul, real_smul_re, ofReal_re] using hy.1
  · have hxw : (ofReal x, ofReal w) ∈ A.complexify.graph := by
      rw [mem_graph_complexify_iff]
      simpa only [ofReal_re, ofReal_im, Prod.mk_zero_zero, Submodule.zero_mem, and_true] using hx
    have hleft := congrArg Complexification.re (hR.2 (ofReal x, ofReal w) hxw)
    have hof : (r : ℂ) • ofReal x - ofReal w = ofReal (r • x - w) := by
      apply Complexification.ext <;> simp
    rw [hof] at hleft
    simpa only [R₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, ofRealLI_apply, reCLM_apply, ofReal_re] using hleft

/-- On the real axis, the resolvent of `A.complexify` is the complexification of `A.resolvent r`. -/
theorem resolvent_complexify_ofReal {A : V →ₗ.[ℝ] V} {r : ℝ} (h : r ∈ A.continuousResolventSet) :
    A.complexify.resolvent (r : ℂ) = (A.resolvent r).complexify :=
  resolvent_eq_of_isResolventAt (isResolventAt_resolvent h).complexify

/-- Conjugating a resolvent at `z` yields a resolvent at `star z`. -/
theorem IsResolventAt.conj_complexify {A : V →ₗ.[ℝ] V} {z : ℂ}
    {R : Complexification V →L[ℂ] Complexification V} (h : IsResolventAt A.complexify z R) :
    IsResolventAt A.complexify (star z) (conjOp R) := by
  rw [isResolventAt_iff_forall_mem_graph] at h ⊢
  refine ⟨fun w ↦ ?_, fun ⟨p, q⟩ hp ↦ ?_⟩
  · rw [← conj_mem_graph_complexify_iff]
    have hsm : conj V (star z • conj V (R (conj V w)) - w) = z • R (conj V w) - conj V w := by
      rw [_root_.map_sub, LinearMap.map_smulₛₗ, conj_conj]
      have hss : starRingEnd ℂ (star z) = z := star_star z
      rw [hss]
    rw [conjOp_apply, conj_conj, hsm]
    exact h.1 (conj V w)
  · have hconj_pq : (conj V p, conj V q) ∈ A.complexify.graph :=
      (conj_mem_graph_complexify_iff A p q).mpr hp
    have hsm : conj V (star z • p - q) = z • conj V p - conj V q := by
      rw [_root_.map_sub, LinearMap.map_smulₛₗ]
      have hss : starRingEnd ℂ (star z) = z := star_star z
      rw [hss]
    rw [conjOp_apply, hsm, h.2 (conj V p, conj V q) hconj_pq, conj_conj]

/-- The resolvent set of `A.complexify` is symmetric under complex conjugation. -/
theorem conj_mem_resolventSet_complexify_iff {A : V →ₗ.[ℝ] V} {z : ℂ} :
    star z ∈ A.complexify.continuousResolventSet ↔ z ∈ A.complexify.continuousResolventSet := by
  rw [mem_continuousResolventSet_iff, mem_continuousResolventSet_iff]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨conjOp R, by simpa only [star_star] using hR.conj_complexify⟩,
    fun ⟨R, hR⟩ ↦ ⟨conjOp R, hR.conj_complexify⟩⟩

/-- Conjugation formula for the resolvent of `A.complexify` as an operator identity. -/
theorem resolvent_complexify_conj_eq {A : V →ₗ.[ℝ] V} {z : ℂ}
    (h : z ∈ A.complexify.continuousResolventSet) :
    A.complexify.resolvent (star z) = conjOp (A.complexify.resolvent z) :=
  resolvent_eq_of_isResolventAt (isResolventAt_resolvent h).conj_complexify

/-- Pointwise conjugation formula for the resolvent of `A.complexify`. -/
theorem resolvent_complexify_conj {A : V →ₗ.[ℝ] V} {z : ℂ}
    (h : z ∈ A.complexify.continuousResolventSet) (w : Complexification V) :
    A.complexify.resolvent (star z) w = conj V (A.complexify.resolvent z (conj V w)) := by
  rw [resolvent_complexify_conj_eq h, conjOp_apply]

/-- Exact operator-norm symmetry of the complexified resolvent under complex conjugation. -/
theorem norm_resolvent_complexify_conj {A : V →ₗ.[ℝ] V} {z : ℂ}
    (h : z ∈ A.complexify.continuousResolventSet) :
    ‖A.complexify.resolvent (star z)‖ = ‖A.complexify.resolvent z‖ := by
  rw [resolvent_complexify_conj_eq h, norm_conjOp]

end ClosedAndResolvent

section OperatorNormDomComplexify

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `0 ∈ A.continuousResolventSet`, then `(0 : ℂ) ∈ A.complexify.continuousResolventSet`. -/
instance instFactZeroMemResolventSetComplexify (A : V →ₗ.[ℝ] V)
    [Fact ((0 : ℝ) ∈ A.continuousResolventSet)] :
    Fact ((0 : ℂ) ∈ A.complexify.continuousResolventSet) :=
  ⟨by
    have h := (ofReal_mem_resolventSet_complexify_iff (A := A) (r := 0)).mpr Fact.out
    simpa only [Complex.ofReal_zero] using h⟩

private theorem norm_operatorNormDomComplexify_aux (A : V →ₗ.[ℝ] V)
    (z : Complexification (OperatorNormDom A)) :
    ‖(⟨⟨⟨(z.re.val : V), (z.im.val : V)⟩,
      (A.mem_domain_complexify_iff _).mpr ⟨z.re.val.property, z.im.val.property⟩⟩⟩ :
      OperatorNormDom A.complexify)‖ = ‖z‖ := by
  rw [OperatorNormDom.norm_eq, Complexification.norm_def, Complexification.norm_def]
  congr 1; ext u
  rw [OperatorNormDom.norm_eq]
  have h1 : ((u : ℂ) • z).re.val = (u : ℂ).re • z.re.val - (u : ℂ).im • z.im.val := rfl
  have h2 : A ((u : ℂ) • z).re.val =
      ((u : ℂ) • A.complexify
        ⟨⟨(z.re.val : V), (z.im.val : V)⟩,
          (A.mem_domain_complexify_iff _).mpr ⟨z.re.val.property, z.im.val.property⟩⟩).re := by
    rw [h1, A.map_sub, A.map_smul, A.map_smul]
    simp only [smul_re, complexify_apply_re, complexify_apply_im]
  rw [h2]

/-- The canonical isometric continuous `ℂ`-linear equivalence
`TauCeti.Complexification (OperatorNormDom A) ≃L[ℂ] OperatorNormDom A.complexify`.
When `V` is a Banach space and `0 ∈ A.continuousResolventSet`, both sides are Banach spaces. -/
def operatorNormDomComplexifyCLE (A : V →ₗ.[ℝ] V) :
    Complexification (OperatorNormDom A) ≃L[ℂ] OperatorNormDom A.complexify :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun z ↦
        ⟨⟨⟨(z.re.val : V), (z.im.val : V)⟩,
          (A.mem_domain_complexify_iff _).mpr ⟨z.re.val.property, z.im.val.property⟩⟩⟩
      invFun := fun u ↦
        ⟨⟨⟨u.val.val.re, ((A.mem_domain_complexify_iff _).mp u.val.property).1⟩⟩,
         ⟨⟨u.val.val.im, ((A.mem_domain_complexify_iff _).mp u.val.property).2⟩⟩⟩
      map_add' := fun _ _ ↦ OperatorNormDom.ext (Subtype.ext (by ext <;> rfl))
      map_smul' := fun _ _ ↦ OperatorNormDom.ext (Subtype.ext (by ext <;> rfl))
      left_inv := fun _ ↦ Complexification.ext
        (OperatorNormDom.ext (Subtype.ext rfl)) (OperatorNormDom.ext (Subtype.ext rfl))
      right_inv := fun _ ↦ OperatorNormDom.ext (Subtype.ext (by ext <;> rfl)) }
    1 1
    (fun z ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_operatorNormDomComplexify_aux A z).le)
    (fun u ↦ by
      simp only [LinearEquiv.coe_symm_mk, one_mul]
      exact (norm_operatorNormDomComplexify_aux A
        ⟨⟨⟨u.val.val.re, ((A.mem_domain_complexify_iff _).mp u.val.property).1⟩⟩,
         ⟨⟨u.val.val.im, ((A.mem_domain_complexify_iff _).mp u.val.property).2⟩⟩⟩).symm.le)

@[simp] theorem operatorNormDomComplexifyCLE_apply_re (A : V →ₗ.[ℝ] V)
    (z : Complexification (OperatorNormDom A)) :
    ((operatorNormDomComplexifyCLE A z).val : Complexification V).re = (z.re.val : V) := (rfl)

@[simp] theorem operatorNormDomComplexifyCLE_apply_im (A : V →ₗ.[ℝ] V)
    (z : Complexification (OperatorNormDom A)) :
    ((operatorNormDomComplexifyCLE A z).val : Complexification V).im = (z.im.val : V) := (rfl)

@[simp] theorem operatorNormDomComplexifyCLE_symm_re (A : V →ₗ.[ℝ] V)
    (u : OperatorNormDom A.complexify) :
    (((operatorNormDomComplexifyCLE A).symm u).re.val : V) =
      (u.val : Complexification V).re := (rfl)

@[simp] theorem operatorNormDomComplexifyCLE_symm_im (A : V →ₗ.[ℝ] V)
    (u : OperatorNormDom A.complexify) :
    (((operatorNormDomComplexifyCLE A).symm u).im.val : V) =
      (u.val : Complexification V).im := (rfl)

/-- `operatorNormDomComplexifyCLE A` is an exact isometry for the Taylor norm. -/
theorem norm_operatorNormDomComplexifyCLE (A : V →ₗ.[ℝ] V)
    (z : Complexification (OperatorNormDom A)) :
    ‖operatorNormDomComplexifyCLE A z‖ = ‖z‖ :=
  norm_operatorNormDomComplexify_aux A z

end OperatorNormDomComplexify

/-! ### 5. Invariant idempotent & direct-sum reduction of closed operators -/

section InvariantIdempotent

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]

/-- A continuous linear projection `P : E →L[𝕜] E` is an *invariant idempotent* (reducing
projection) for `A : E →ₗ.[𝕜] E` if `P ∘ P = P`, `P` maps `A.domain` into itself, and
`A (P x) = P (A x)` for all `x ∈ A.domain`. -/
def IsInvariantIdempotent (A : E →ₗ.[𝕜] E) (P : E →L[𝕜] E) : Prop :=
  P.comp P = P ∧ ∀ x : A.domain, ∃ hx : P (x : E) ∈ A.domain, A ⟨P (x : E), hx⟩ = P (A x)

/-- Definitional unfolding of `IsInvariantIdempotent`. -/
theorem isInvariantIdempotent_def (A : E →ₗ.[𝕜] E) (P : E →L[𝕜] E) :
    A.IsInvariantIdempotent P ↔
      P.comp P = P ∧
        ∀ x : A.domain, ∃ hx : P (x : E) ∈ A.domain, A ⟨P (x : E), hx⟩ = P (A x) :=
  Iff.rfl

/-- Characterization of `IsInvariantIdempotent` in terms of `P ∘ P = P` and graph invariance. -/
theorem isInvariantIdempotent_iff (A : E →ₗ.[𝕜] E) (P : E →L[𝕜] E) :
    A.IsInvariantIdempotent P ↔
      P.comp P = P ∧ ∀ p ∈ A.graph, (P p.1, P p.2) ∈ A.graph := by
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := A.mem_graph_iff.mp hp
    obtain ⟨hmem, hcomm⟩ := h x
    exact A.mem_graph_iff.mpr ⟨⟨P (x : E), hmem⟩, by rw [← hx1], by rw [← hx2, ← hcomm]⟩
  · obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp (h ((x : E), A x) (A.mem_graph x))
    dsimp only at hu1 hu2
    refine ⟨hu1 ▸ u.property, ?_⟩
    have hsub : (⟨P (x : E), hu1 ▸ u.property⟩ : A.domain) = u := Subtype.ext hu1.symm
    rw [hsub, hu2]

namespace IsInvariantIdempotent

variable {A : E →ₗ.[𝕜] E} {P : E →L[𝕜] E}

theorem idempotent (hP : A.IsInvariantIdempotent P) : P.comp P = P := hP.1

theorem apply_idempotent (hP : A.IsInvariantIdempotent P) (x : E) : P (P x) = P x :=
  DFunLike.congr_fun hP.1 x

theorem mem_domain (hP : A.IsInvariantIdempotent P) (x : A.domain) : P (x : E) ∈ A.domain :=
  (hP.2 x).choose

theorem apply_comm (hP : A.IsInvariantIdempotent P) (x : A.domain) :
    A ⟨P (x : E), hP.mem_domain x⟩ = P (A x) :=
  (hP.2 x).choose_spec

theorem mem_graph (hP : A.IsInvariantIdempotent P) {p : E × E} (hp : p ∈ A.graph) :
    (P p.1, P p.2) ∈ A.graph :=
  ((isInvariantIdempotent_iff A P).mp hP).2 p hp

/-- The complementary projection `Q = id - P` is also an invariant idempotent for `A`. -/
theorem id_sub [IsTopologicalAddGroup E] (hP : A.IsInvariantIdempotent P) :
    A.IsInvariantIdempotent (ContinuousLinearMap.id 𝕜 E - P) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext v
    change (v - P v) - P (v - P v) = v - P v
    rw [_root_.map_sub, hP.apply_idempotent]
    abel
  · have hmem : (x : E) - P (x : E) ∈ A.domain := A.domain.sub_mem x.property (hP.mem_domain x)
    refine ⟨hmem, ?_⟩
    have hsub : (⟨(x : E) - P (x : E), hmem⟩ : A.domain) =
        x - ⟨P (x : E), hP.mem_domain x⟩ := Subtype.ext rfl
    change A ⟨(x : E) - P (x : E), hmem⟩ = A x - P (A x)
    rw [hsub, A.map_sub, hP.apply_comm]

/-- `LinearMap.range P.toLinearMap` is an `A`-invariant submodule. -/
theorem isInvariant_range (hP : A.IsInvariantIdempotent P) :
    A.IsInvariant (LinearMap.range P.toLinearMap) := by
  rw [isInvariant_iff]
  rintro x ⟨v, hv⟩
  have hPx : P (x : E) = (x : E) := by rw [← hv]; exact hP.apply_idempotent v
  have hsub : (⟨P (x : E), hP.mem_domain x⟩ : A.domain) = x := Subtype.ext hPx
  exact ⟨A x, by change P (A x) = A x; rw [← hP.apply_comm x, hsub]⟩

/-- `LinearMap.ker P.toLinearMap` is an `A`-invariant submodule. -/
theorem isInvariant_ker (hP : A.IsInvariantIdempotent P) :
    A.IsInvariant (LinearMap.ker P.toLinearMap) := by
  rw [isInvariant_iff]
  intro x hx
  have hsub : (⟨P (x : E), hP.mem_domain x⟩ : A.domain) = 0 := Subtype.ext hx
  change P (A x) = 0
  rw [← hP.apply_comm x, hsub, A.map_zero]

/-- The reduced part of `A` on `LinearMap.range P.toLinearMap`. -/
def partRange (hP : A.IsInvariantIdempotent P) :
    LinearMap.range P.toLinearMap →ₗ.[𝕜] LinearMap.range P.toLinearMap :=
  A.restrict hP.isInvariant_range.apply_mem

/-- The reduced part of `A` on `LinearMap.ker P.toLinearMap`. -/
def partKer (hP : A.IsInvariantIdempotent P) :
    LinearMap.ker P.toLinearMap →ₗ.[𝕜] LinearMap.ker P.toLinearMap :=
  A.restrict hP.isInvariant_ker.apply_mem

theorem partRange_def (hP : A.IsInvariantIdempotent P) :
    hP.partRange = A.restrict hP.isInvariant_range.apply_mem := (rfl)

theorem partKer_def (hP : A.IsInvariantIdempotent P) :
    hP.partKer = A.restrict hP.isInvariant_ker.apply_mem := (rfl)

@[simp] theorem mem_domain_partRange (hP : A.IsInvariantIdempotent P)
    {x : LinearMap.range P.toLinearMap} :
    x ∈ hP.partRange.domain ↔ (x : E) ∈ A.domain := by
  rw [partRange_def, mem_restrict_domain]

@[simp] theorem mem_domain_partKer (hP : A.IsInvariantIdempotent P)
    {x : LinearMap.ker P.toLinearMap} :
    x ∈ hP.partKer.domain ↔ (x : E) ∈ A.domain := by
  rw [partKer_def, mem_restrict_domain]

@[simp] theorem coe_partRange_apply (hP : A.IsInvariantIdempotent P) (x : hP.partRange.domain) :
    ((hP.partRange x : LinearMap.range P.toLinearMap) : E) =
      A ⟨(x.val : E), hP.mem_domain_partRange.mp x.property⟩ :=
  coe_restrict_apply hP.isInvariant_range.apply_mem x

@[simp] theorem coe_partKer_apply (hP : A.IsInvariantIdempotent P) (x : hP.partKer.domain) :
    ((hP.partKer x : LinearMap.ker P.toLinearMap) : E) =
      A ⟨(x.val : E), hP.mem_domain_partKer.mp x.property⟩ :=
  coe_restrict_apply hP.isInvariant_ker.apply_mem x

/-- The reduced part `hP.partRange` of a closed operator is closed. -/
theorem isClosed_partRange (hP : A.IsInvariantIdempotent P) (hA : A.IsClosed) :
    hP.partRange.IsClosed :=
  hA.restrict hP.isInvariant_range.apply_mem

/-- The reduced part `hP.partKer` of a closed operator is closed. -/
theorem isClosed_partKer (hP : A.IsInvariantIdempotent P) (hA : A.IsClosed) :
    hP.partKer.IsClosed :=
  hA.restrict hP.isInvariant_ker.apply_mem

/-- The topological direct-sum splitting
`E ≃L[𝕜] (LinearMap.range P.toLinearMap × LinearMap.ker P.toLinearMap)`. -/
def splittingCLE [IsTopologicalAddGroup E] (hP : A.IsInvariantIdempotent P) :
    E ≃L[𝕜] (LinearMap.range P.toLinearMap × LinearMap.ker P.toLinearMap) where
  toFun y :=
    (⟨P y, ⟨y, rfl⟩⟩,
      ⟨y - P y, by change P (y - P y) = 0; rw [_root_.map_sub, hP.apply_idempotent, sub_self]⟩)
  invFun p := (p.1 : E) + (p.2 : E)
  map_add' y z := by
    apply Prod.ext <;> apply Subtype.ext
    · exact _root_.map_add P y z
    · change (y + z) - P (y + z) = (y - P y) + (z - P z); rw [_root_.map_add]; abel
  map_smul' c y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact _root_.map_smul P c y
    · change c • y - P (c • y) = c • (y - P y); rw [_root_.map_smul, smul_sub]
  left_inv y := by dsimp only; abel
  right_inv p := by
    obtain ⟨⟨u, w, hw⟩, ⟨v, hv⟩⟩ := p
    have hPu : P u = u := by rw [← hw]; exact hP.apply_idempotent w
    have hPv : P v = 0 := hv
    apply Prod.ext <;> apply Subtype.ext
    · change P (u + v) = u; rw [_root_.map_add, hPu, hPv, add_zero]
    · change (u + v) - P (u + v) = v; rw [_root_.map_add, hPu, hPv, add_zero, add_sub_cancel_left]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact P.continuous.subtype_mk (fun y ↦ ⟨y, rfl⟩)
    · exact (continuous_id.sub P.continuous).subtype_mk (fun y ↦ by
        change P (y - P y) = 0; rw [_root_.map_sub, hP.apply_idempotent, sub_self])
  continuous_invFun :=
    (continuous_subtypeVal.comp continuous_fst).add (continuous_subtypeVal.comp continuous_snd)

@[simp] theorem splittingCLE_apply_fst [IsTopologicalAddGroup E] (hP : A.IsInvariantIdempotent P)
    (y : E) : ((hP.splittingCLE y).1 : E) = P y := (rfl)

@[simp] theorem splittingCLE_apply_snd [IsTopologicalAddGroup E] (hP : A.IsInvariantIdempotent P)
    (y : E) : ((hP.splittingCLE y).2 : E) = y - P y := (rfl)

@[simp] theorem splittingCLE_symm_apply [IsTopologicalAddGroup E] (hP : A.IsInvariantIdempotent P)
    (p : LinearMap.range P.toLinearMap × LinearMap.ker P.toLinearMap) :
    hP.splittingCLE.symm p = (p.1 : E) + (p.2 : E) := (rfl)

/-- Every resolvent of `A` commutes with an invariant idempotent `P`. -/
theorem resolvent_comm_apply (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) (y : E) :
    P (A.resolvent lam y) = A.resolvent lam (P y) := by
  let R := A.resolvent lam
  have hmem : R y ∈ A.domain := A.resolvent_mem_domain h y
  have hPmem : P (R y) ∈ A.domain := hP.mem_domain ⟨R y, hmem⟩
  have hshift : lam • P (R y) - A ⟨P (R y), hPmem⟩ = P y := by
    rw [hP.apply_comm ⟨R y, hmem⟩, ← _root_.map_smul P, ← _root_.map_sub P,
      A.smul_sub_apply_resolvent h y]
  have hleft := A.resolvent_smul_sub_apply h ⟨P (R y), hPmem⟩
  dsimp only at hleft
  rw [hshift] at hleft
  exact hleft.symm

/-- Every resolvent of `A` commutes with `P` as continuous linear maps. -/
theorem resolvent_comp_eq_comp_resolvent (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) : P.comp (A.resolvent lam) = (A.resolvent lam).comp P := by
  ext y; exact hP.resolvent_comm_apply h y

/-- `A.resolvent lam` preserves `LinearMap.range P.toLinearMap`. -/
theorem resolvent_mem_range (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) :
    A.resolvent lam y ∈ LinearMap.range P.toLinearMap := by
  obtain ⟨v, rfl⟩ := hy; exact ⟨A.resolvent lam v, hP.resolvent_comm_apply h v⟩

/-- `A.resolvent lam` preserves `LinearMap.ker P.toLinearMap`. -/
theorem resolvent_mem_ker (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) {y : E} (hy : y ∈ LinearMap.ker P.toLinearMap) :
    A.resolvent lam y ∈ LinearMap.ker P.toLinearMap := by
  change P (A.resolvent lam y) = 0
  rw [hP.resolvent_comm_apply h y]
  have hy0 : P y = 0 := hy
  rw [hy0, _root_.map_zero]

private def restrictResolvent (U : Submodule 𝕜 E) {lam : 𝕜}
    (hU : ∀ y : U, A.resolvent lam (y : E) ∈ U) : U →L[𝕜] U where
  toFun y := ⟨A.resolvent lam (y : E), hU y⟩
  map_add' u v := Subtype.ext (_root_.map_add (A.resolvent lam) (u : E) (v : E))
  map_smul' c u := Subtype.ext (_root_.map_smul (A.resolvent lam) c (u : E))
  cont := ((A.resolvent lam).continuous.comp continuous_subtypeVal).subtype_mk _

private theorem isResolventAt_restrict {U : Submodule 𝕜 E}
    (hinv : ∀ x : A.domain, (x : E) ∈ U → A x ∈ U) {lam : 𝕜} (h : lam ∈ A.continuousResolventSet)
    (hU : ∀ y : U, A.resolvent lam (y : E) ∈ U) :
    IsResolventAt (A.restrict hinv) lam (restrictResolvent U hU) := by
  refine ⟨fun y ↦ (mem_restrict_domain hinv).mpr (A.resolvent_mem_domain h (y : E)),
    fun y ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · change lam • A.resolvent lam (y : E) - ((A.restrict hinv ⟨_, _⟩ : U) : E) = (y : E)
    rw [coe_restrict_apply]
    exact A.smul_sub_apply_resolvent h (y : E)
  · change A.resolvent lam (lam • (x.val : E) - ((A.restrict hinv x : U) : E)) = (x.val : E)
    rw [coe_restrict_apply]
    exact A.resolvent_smul_sub_apply h ⟨(x.val : E), (mem_restrict_domain hinv).mp x.property⟩

/-- If `lam ∈ A.continuousResolventSet`, then `lam ∈ hP.partRange.continuousResolventSet`. -/
theorem mem_resolventSet_partRange_of_mem (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) : lam ∈ hP.partRange.continuousResolventSet :=
  (isResolventAt_restrict hP.isInvariant_range.apply_mem h
    (fun y ↦ hP.resolvent_mem_range h y.property)).mem_continuousResolventSet

/-- The resolvent of `hP.partRange` acts as the restriction of `A.resolvent lam`. -/
@[simp]
theorem coe_resolvent_partRange_apply (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) (y : LinearMap.range P.toLinearMap) :
    (hP.partRange.resolvent lam y : E) = A.resolvent lam (y : E) := by
  have hR := isResolventAt_restrict hP.isInvariant_range.apply_mem h
    (fun v ↦ hP.resolvent_mem_range h v.property)
  rw [partRange_def, resolvent_eq_of_isResolventAt hR]; rfl

/-- If `lam ∈ A.continuousResolventSet`, then `lam ∈ hP.partKer.continuousResolventSet`. -/
theorem mem_resolventSet_partKer_of_mem (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) : lam ∈ hP.partKer.continuousResolventSet :=
  (isResolventAt_restrict hP.isInvariant_ker.apply_mem h
    (fun y ↦ hP.resolvent_mem_ker h y.property)).mem_continuousResolventSet

/-- The resolvent of `hP.partKer` acts as the restriction of `A.resolvent lam`. -/
@[simp]
theorem coe_resolvent_partKer_apply (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) (y : LinearMap.ker P.toLinearMap) :
    (hP.partKer.resolvent lam y : E) = A.resolvent lam (y : E) := by
  have hR := isResolventAt_restrict hP.isInvariant_ker.apply_mem h
    (fun v ↦ hP.resolvent_mem_ker h v.property)
  rw [partKer_def, resolvent_eq_of_isResolventAt hR]; rfl

/-- **Direct-sum resolvent characterization.** For an invariant idempotent `P` of `A`, a scalar
`lam` lies in `A.continuousResolventSet` iff it lies in both
`hP.partRange.continuousResolventSet` and `hP.partKer.continuousResolventSet`. -/
theorem mem_resolventSet_iff_partRange_and_partKer [IsTopologicalAddGroup E]
    (hP : A.IsInvariantIdempotent P) {lam : 𝕜} :
    lam ∈ A.continuousResolventSet ↔
      lam ∈ hP.partRange.continuousResolventSet ∧ lam ∈ hP.partKer.continuousResolventSet := by
  refine ⟨fun h ↦ ⟨hP.mem_resolventSet_partRange_of_mem h, hP.mem_resolventSet_partKer_of_mem h⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  let R₁ := hP.partRange.resolvent lam
  let R₂ := hP.partKer.resolvent lam
  let R : E →L[𝕜] E := hP.splittingCLE.symm.toContinuousLinearMap.comp
    ((R₁.prodMap R₂).comp hP.splittingCLE.toContinuousLinearMap)
  have hR (y : E) : R y = (R₁ (hP.splittingCLE y).1 : E) + (R₂ (hP.splittingCLE y).2 : E) := rfl
  have hm₁ (y : E) : (R₁ (hP.splittingCLE y).1 : E) ∈ A.domain :=
    hP.mem_domain_partRange.mp (hP.partRange.resolvent_mem_domain h₁ (hP.splittingCLE y).1)
  have hm₂ (y : E) : (R₂ (hP.splittingCLE y).2 : E) ∈ A.domain :=
    hP.mem_domain_partKer.mp (hP.partKer.resolvent_mem_domain h₂ (hP.splittingCLE y).2)
  refine IsResolventAt.mem_continuousResolventSet (R := R)
    ⟨fun y ↦ A.domain.add_mem (hm₁ y) (hm₂ y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have h1 := congrArg Subtype.val (hP.partRange.smul_sub_apply_resolvent h₁ (hP.splittingCLE y).1)
    have h2 := congrArg Subtype.val (hP.partKer.smul_sub_apply_resolvent h₂ (hP.splittingCLE y).2)
    simp only [Submodule.coe_sub, SetLike.val_smul, coe_partRange_apply, coe_partKer_apply,
      splittingCLE_apply_fst, splittingCLE_apply_snd] at h1 h2
    have hsub : (⟨R y, A.domain.add_mem (hm₁ y) (hm₂ y)⟩ : A.domain) =
        ⟨_, hm₁ y⟩ + ⟨_, hm₂ y⟩ := Subtype.ext rfl
    rw [hsub, A.map_add, hR, smul_add]
    calc lam • (R₁ (hP.splittingCLE y).1 : E) + lam • (R₂ (hP.splittingCLE y).2 : E) -
          (A ⟨_, hm₁ y⟩ + A ⟨_, hm₂ y⟩)
        = (lam • (R₁ (hP.splittingCLE y).1 : E) - A ⟨_, hm₁ y⟩) +
          (lam • (R₂ (hP.splittingCLE y).2 : E) - A ⟨_, hm₂ y⟩) := by abel
      _ = P y + (y - P y) := by rw [h1, h2]
      _ = y := by abel
  · let x₁ : hP.partRange.domain :=
      ⟨(hP.splittingCLE (x : E)).1, hP.mem_domain_partRange.mpr (hP.mem_domain x)⟩
    let x₂ : hP.partKer.domain := ⟨(hP.splittingCLE (x : E)).2,
      hP.mem_domain_partKer.mpr (A.domain.sub_mem x.property (hP.mem_domain x))⟩
    have hsplit1 : (hP.splittingCLE (lam • (x : E) - A x)).1 =
        lam • (x₁ : LinearMap.range P.toLinearMap) - hP.partRange x₁ := by
      apply Subtype.ext
      change P (lam • (x : E) - A x) = lam • P (x : E) - ((hP.partRange x₁ : _) : E)
      rw [coe_partRange_apply, _root_.map_sub, _root_.map_smul]
      have hx₁ : (⟨(x₁.val : E), hP.mem_domain_partRange.mp x₁.property⟩ : A.domain) =
          ⟨P (x : E), hP.mem_domain x⟩ := Subtype.ext rfl
      rw [hx₁, hP.apply_comm x]
    have hsplit2 : (hP.splittingCLE (lam • (x : E) - A x)).2 =
        lam • (x₂ : LinearMap.ker P.toLinearMap) - hP.partKer x₂ := by
      apply Subtype.ext
      have hAx₂ : A ⟨(x₂.val : E), hP.mem_domain_partKer.mp x₂.property⟩ = A x - P (A x) := by
        have hsub : (⟨(x₂.val : E), hP.mem_domain_partKer.mp x₂.property⟩ : A.domain) =
            x - ⟨P (x : E), hP.mem_domain x⟩ := Subtype.ext rfl
        rw [hsub, A.map_sub, hP.apply_comm x]
      change (lam • (x : E) - A x) - P (lam • (x : E) - A x) =
        lam • ((x : E) - P (x : E)) - ((hP.partKer x₂ : _) : E)
      rw [coe_partKer_apply, _root_.map_sub, _root_.map_smul, hAx₂, smul_sub]
      abel
    rw [hR, hsplit1, hsplit2, hP.partRange.resolvent_smul_sub_apply h₁ x₁,
      hP.partKer.resolvent_smul_sub_apply h₂ x₂]
    change P (x : E) + ((x : E) - P (x : E)) = (x : E)
    abel

end IsInvariantIdempotent

end InvariantIdempotent

section InvariantIdempotentNorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {P : E →L[𝕜] E}

/-- Operator-norm bound `‖(hP.partRange).resolvent lam‖ ≤ ‖A.resolvent lam‖` with constant `1`. -/
theorem IsInvariantIdempotent.norm_resolvent_partRange_le (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) : ‖hP.partRange.resolvent lam‖ ≤ ‖A.resolvent lam‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  change ‖(hP.partRange.resolvent lam y : E)‖ ≤ ‖A.resolvent lam‖ * ‖(y : E)‖
  rw [hP.coe_resolvent_partRange_apply h y]
  exact (A.resolvent lam).le_opNorm (y : E)

/-- Operator-norm bound `‖(hP.partKer).resolvent lam‖ ≤ ‖A.resolvent lam‖` with constant `1`. -/
theorem IsInvariantIdempotent.norm_resolvent_partKer_le (hP : A.IsInvariantIdempotent P) {lam : 𝕜}
    (h : lam ∈ A.continuousResolventSet) : ‖hP.partKer.resolvent lam‖ ≤ ‖A.resolvent lam‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  change ‖(hP.partKer.resolvent lam y : E)‖ ≤ ‖A.resolvent lam‖ * ‖(y : E)‖
  rw [hP.coe_resolvent_partKer_apply h y]
  exact (A.resolvent lam).le_opNorm (y : E)

end InvariantIdempotentNorm

/-! ### 6. Concrete `[Nontrivial]` non-vacuity witnesses on `ℝ × ℝ` -/

section Witnesses

open TauCeti TauCeti.Complexification

/-- The `90°` planar rotation `(x, y) ↦ (-y, x)` as a continuous linear map on `ℝ × ℝ`. -/
def planarRotationCLMR2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem planarRotationCLMR2_apply (p : ℝ × ℝ) : planarRotationCLMR2 p = (-p.2, p.1) :=
  (rfl)

/-- The `90°` planar rotation `(x, y) ↦ (-y, x)` as an everywhere-defined `LinearPMap` on
`ℝ × ℝ`. -/
def planarRotationPMapR2 : (ℝ × ℝ) →ₗ.[ℝ] (ℝ × ℝ) :=
  planarRotationCLMR2.toLinearMap.toPMap ⊤

@[simp] theorem planarRotationPMapR2_domain : planarRotationPMapR2.domain = ⊤ := (rfl)

@[simp] theorem planarRotationPMapR2_apply (p : planarRotationPMapR2.domain) :
    planarRotationPMapR2 p = (-p.val.2, p.val.1) := (rfl)

/-- Every vector in `ℝ × ℝ` lies in `planarRotationPMapR2.domain`. -/
theorem mem_planarRotationPMapR2_domain (p : ℝ × ℝ) : p ∈ planarRotationPMapR2.domain := by
  rw [planarRotationPMapR2_domain]; exact Submodule.mem_top

/-- `0` lies in `planarRotationPMapR2.continuousResolventSet`, with resolvent
`planarRotationCLMR2`. -/
theorem zero_mem_resolventSet_planarRotationPMapR2 :
    (0 : ℝ) ∈ planarRotationPMapR2.continuousResolventSet :=
  IsResolventAt.mem_continuousResolventSet (R := planarRotationCLMR2)
    ⟨fun p ↦ mem_planarRotationPMapR2_domain _, fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩

/-- `planarRotationPMapR2` is closed. -/
theorem isClosed_planarRotationPMapR2 : planarRotationPMapR2.IsClosed :=
  isClosed_of_mem_continuousResolventSet zero_mem_resolventSet_planarRotationPMapR2

/-- `(0 : ℂ)` lies in the resolvent set of `planarRotationPMapR2.complexify`. -/
theorem zero_mem_resolventSet_planarRotationPMapR2_complexify :
    (0 : ℂ) ∈ planarRotationPMapR2.complexify.continuousResolventSet := by
  have h := (ofReal_mem_resolventSet_complexify_iff (A := planarRotationPMapR2) (r := 0)).mpr
    zero_mem_resolventSet_planarRotationPMapR2
  simpa only [Complex.ofReal_zero] using h

/-- Explicit nonzero eigenvector `(1, 0) + i (0, -1)` of `planarRotationPMapR2.complexify` for
eigenvalue `Complex.I`. -/
theorem planarRotationPMapR2_complexify_eigen_I :
    ∃ v : planarRotationPMapR2.complexify.domain,
      (v : Complexification (ℝ × ℝ)) ≠ 0 ∧
        planarRotationPMapR2.complexify v = Complex.I • (v : Complexification (ℝ × ℝ)) := by
  refine ⟨⟨⟨(1, 0), (0, -1)⟩, (planarRotationPMapR2.mem_domain_complexify_iff _).mpr
    ⟨mem_planarRotationPMapR2_domain _, mem_planarRotationPMapR2_domain _⟩⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : Complexification (ℝ × ℝ) ↦ z.re.1) h
    norm_num at h1
  · apply Complexification.ext <;> ext <;> simp

/-- Explicit nonzero eigenvector `(1, 0) + i (0, 1)` of `planarRotationPMapR2.complexify` for
eigenvalue `-Complex.I`. -/
theorem planarRotationPMapR2_complexify_eigen_neg_I :
    ∃ v : planarRotationPMapR2.complexify.domain,
      (v : Complexification (ℝ × ℝ)) ≠ 0 ∧
        planarRotationPMapR2.complexify v = (-Complex.I) • (v : Complexification (ℝ × ℝ)) := by
  refine ⟨⟨⟨(1, 0), (0, 1)⟩, (planarRotationPMapR2.mem_domain_complexify_iff _).mpr
    ⟨mem_planarRotationPMapR2_domain _, mem_planarRotationPMapR2_domain _⟩⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : Complexification (ℝ × ℝ) ↦ z.re.1) h
    norm_num at h1
  · apply Complexification.ext <;> ext <;> simp

/-- `Complex.I` does not belong to the resolvent set of `planarRotationPMapR2.complexify`. -/
theorem I_not_mem_resolventSet_planarRotationPMapR2_complexify :
    Complex.I ∉ planarRotationPMapR2.complexify.continuousResolventSet := fun h ↦ by
  obtain ⟨v, hv0, hve⟩ := planarRotationPMapR2_complexify_eigen_I
  exact hv0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul h v hve))

/-- `-Complex.I` does not belong to the resolvent set of `planarRotationPMapR2.complexify`. -/
theorem neg_I_not_mem_resolventSet_planarRotationPMapR2_complexify :
    -Complex.I ∉ planarRotationPMapR2.complexify.continuousResolventSet := fun h ↦ by
  obtain ⟨v, hv0, hve⟩ := planarRotationPMapR2_complexify_eigen_neg_I
  exact hv0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul h v hve))

/-- Exact characterization of the complex resolvent set of `planarRotationPMapR2.complexify`:
`z ∈ resolventSet` iff `z ≠ Complex.I ∧ z ≠ -Complex.I`. -/
theorem mem_resolventSet_planarRotationPMapR2_complexify_iff (z : ℂ) :
    z ∈ planarRotationPMapR2.complexify.continuousResolventSet ↔
      z ≠ Complex.I ∧ z ≠ -Complex.I := by
  constructor
  · intro hz
    exact ⟨fun h ↦ I_not_mem_resolventSet_planarRotationPMapR2_complexify (h ▸ hz),
      fun h ↦ neg_I_not_mem_resolventSet_planarRotationPMapR2_complexify (h ▸ hz)⟩
  · rintro ⟨h1, h2⟩
    have hdet : z ^ 2 + 1 ≠ 0 := by
      intro h0
      have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
        calc (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
          _ = z ^ 2 + 1 := by rw [Complex.I_sq]; ring
          _ = 0 := h0
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact h1 (sub_eq_zero.mp hm)
      · exact h2 (eq_neg_of_add_eq_zero_left hp)
    let Jc := planarRotationCLMR2.complexify
    let R : Complexification (ℝ × ℝ) →L[ℂ] Complexification (ℝ × ℝ) :=
      (z ^ 2 + 1)⁻¹ • (z • ContinuousLinearMap.id ℂ _ + Jc)
    have hJc2 (w : Complexification (ℝ × ℝ)) : Jc (Jc w) = -w := by
      apply Complexification.ext <;> ext <;> simp [Jc]
    have hJc_eq (w : planarRotationPMapR2.complexify.domain) :
        planarRotationPMapR2.complexify w = Jc (w : Complexification (ℝ × ℝ)) := by
      apply Complexification.ext <;> ext <;> simp [Jc]
    refine IsResolventAt.mem_continuousResolventSet (R := R)
      ⟨fun _ ↦ (planarRotationPMapR2.mem_domain_complexify_iff _).mpr
        ⟨mem_planarRotationPMapR2_domain _, mem_planarRotationPMapR2_domain _⟩,
      fun w ↦ ?_, fun x ↦ ?_⟩
    · rw [hJc_eq]
      change z • ((z ^ 2 + 1)⁻¹ • (z • w + Jc w)) - Jc ((z ^ 2 + 1)⁻¹ • (z • w + Jc w)) = w
      rw [_root_.map_smul, _root_.map_add, _root_.map_smul, hJc2]
      have hc : z • ((z ^ 2 + 1)⁻¹ • (z • w + Jc w)) - (z ^ 2 + 1)⁻¹ • (z • Jc w + -w) =
          ((z ^ 2 + 1)⁻¹ * (z ^ 2 + 1)) • w := by module
      rw [hc, inv_mul_cancel₀ hdet, one_smul]
    · rw [hJc_eq]
      change (z ^ 2 + 1)⁻¹ • (z • (z • (x : Complexification (ℝ × ℝ)) - Jc x) +
        Jc (z • (x : Complexification (ℝ × ℝ)) - Jc x)) = (x : Complexification (ℝ × ℝ))
      rw [_root_.map_sub, _root_.map_smul, hJc2]
      have hc : (z ^ 2 + 1)⁻¹ • (z • (z • (x : Complexification (ℝ × ℝ)) - Jc x) +
          (z • Jc x - -(x : Complexification (ℝ × ℝ)))) =
          ((z ^ 2 + 1)⁻¹ * (z ^ 2 + 1)) • (x : Complexification (ℝ × ℝ)) := by module
      rw [hc, inv_mul_cancel₀ hdet, one_smul]

/-- For every integer `k ≠ ±1`, `k * Complex.I` lies in
`planarRotationPMapR2.complexify.continuousResolventSet`. -/
theorem int_mul_I_mem_resolventSet_planarRotationPMapR2_complexify {k : ℤ}
    (hk1 : k ≠ 1) (hk2 : k ≠ -1) :
    (k : ℂ) * Complex.I ∈ planarRotationPMapR2.complexify.continuousResolventSet := by
  rw [mem_resolventSet_planarRotationPMapR2_complexify_iff]
  refine ⟨fun h ↦ hk1 ?_, fun h ↦ hk2 ?_⟩
  · have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    exact_mod_cast him
  · have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.neg_im] at him
    exact_mod_cast him

/-- First-coordinate projection `(x, y) ↦ (x, 0)` on `ℝ × ℝ`. -/
def fstProjR2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

@[simp] theorem fstProjR2_apply (p : ℝ × ℝ) : fstProjR2 p = (p.1, 0) := (rfl)

/-- Positive witness: `id` is an invariant idempotent for `planarRotationPMapR2`. -/
theorem isInvariantIdempotent_id_planarRotationPMapR2 :
    planarRotationPMapR2.IsInvariantIdempotent (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
  ⟨by ext <;> simp, fun x ↦ ⟨mem_planarRotationPMapR2_domain _, rfl⟩⟩

/-- Positive nontrivial-projection witness: `fstProjR2` is an invariant idempotent (with
`fstProjR2 ≠ 0` and `fstProjR2 ≠ id`) for the identity partial map on `ℝ × ℝ`. -/
theorem isInvariantIdempotent_fstProj_id :
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap.toPMap ⊤).IsInvariantIdempotent fstProjR2 ∧
      fstProjR2 ≠ 0 ∧ fstProjR2 ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ⟨⟨by ext <;> simp, fun p ↦ ⟨Submodule.mem_top, by
    change fstProjR2 (p : ℝ × ℝ) = fstProjR2 (p : ℝ × ℝ); rfl⟩⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (T (1, 0)).1) h
    norm_num at h1
  · intro h
    have h1 := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (T (0, 1)).2) h
    norm_num at h1

/-- Negative witness: `fstProjR2` is idempotent, yet is *not* an invariant idempotent for
`planarRotationPMapR2`. -/
theorem not_isInvariantIdempotent_fstProj_planarRotationPMapR2 :
    fstProjR2.comp fstProjR2 = fstProjR2 ∧
      ¬ planarRotationPMapR2.IsInvariantIdempotent fstProjR2 := by
  refine ⟨by ext <;> simp, fun h ↦ ?_⟩
  have hcomm := h.apply_comm ⟨(1, 0), mem_planarRotationPMapR2_domain _⟩
  have h2 := congrArg Prod.snd hcomm
  norm_num at h2

/-- Concrete non-vacuity witness for `OperatorNormDom` and `operatorNormDomComplexifyCLE` on the
nontrivial Banach space `ℝ × ℝ`. -/
theorem planarRotationPMapR2_operatorNormDom_witness :
    (0 : ℝ) ∈ planarRotationPMapR2.continuousResolventSet ∧
      (0 : ℂ) ∈ planarRotationPMapR2.complexify.continuousResolventSet ∧
      ‖operatorNormDomComplexifyCLE planarRotationPMapR2
        (ofReal ⟨⟨(1, 0), mem_planarRotationPMapR2_domain _⟩⟩)‖ = 1 := by
  refine ⟨zero_mem_resolventSet_planarRotationPMapR2,
    zero_mem_resolventSet_planarRotationPMapR2_complexify, ?_⟩
  rw [norm_operatorNormDomComplexifyCLE, norm_ofReal, OperatorNormDom.norm_eq]
  simp [Prod.norm_def]

end Witnesses

end LinearPMap

end
