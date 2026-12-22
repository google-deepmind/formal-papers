module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation

/-!
# Operator-Induced Cameron–Martin Space and Tikhonov Regularization

For a bounded positive self-adjoint operator `Γ : X →L[ℝ] X` on a real Hilbert space `X`, the
continuous functional calculus square root `CFC.sqrt Γ` induces the **Cameron–Martin subspace**
`cameronMartinSpace Γ := LinearMap.range ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X)` together with
its canonical inner product pulled back along the isomorphism
`sqrtKerOrthEquivCameronMartin : (ker (CFC.sqrt Γ))ᗮ ≃ₗ[ℝ] cameronMartinSpace Γ`.

Even when `cameronMartinSpace Γ` is not closed in `X` (as for compact trace-class covariance
operators in infinite dimensions), `cameronMartinSpace Γ` inherits a complete Hilbert structure
and satisfies the reproducing/range inner-product identity `⟪u, Γ w⟫_CM = ⟪u, w⟫_ℝ`, specializing
when `Γ.range` is closed to `⟪u, v⟫_CM = ⟪u, Γ.moorePenrose hClosed v⟫_ℝ`. Coupling this space
with `OperatorTikhonov` yields existence and uniqueness of the Tikhonov / MAP minimizer on any
affine translate `x₀ + cameronMartinSpace Γ`. All results are proved under standard Lean axioms.

## Main declarations

* Cameron–Martin subspace & orthogonal complement (`ContinuousLinearMap`):
  `cameronMartinSpace`, `cameronMartinSpace_def`, `mem_cameronMartinSpace_iff`,
  `sqrtKerOrth`, `sqrtKerOrth_def`,
  `cameronMartinSpace_eq_range_of_isClosed_range`.
* Canonical bijection (`ContinuousLinearMap`):
  `sqrtKerOrthEquivCameronMartin`, `sqrtKerOrthEquivCameronMartin_apply_coe`,
  `sqrt_sqrtKerOrthEquivCameronMartin_symm`, `sqrtKerOrthEquivCameronMartin_symm_sqrt`.
* Cameron–Martin inner product & squared norm (`ContinuousLinearMap`):
  `cameronMartinInner`, `cameronMartinInner_def`, `cameronMartinInner_symm`,
  `cameronMartinInner_add_left`, `cameronMartinInner_add_right`,
  `cameronMartinInner_smul_left`, `cameronMartinInner_smul_right`,
  `cameronMartinNormSq`, `cameronMartinNormSq_def`, `cameronMartinNormSq_nonneg`,
  `cameronMartinNormSq_eq_zero_iff`, `cameronMartinNormSq_eq_norm_sq_symm`.
* Range and Moore–Penrose inner-product identities (`ContinuousLinearMap`):
  `cameronMartinInner_eq_inner_of_eq_apply`, `cameronMartinInner_eq_inner_moorePenrose`.
* Affine Cameron–Martin Tikhonov regularization & witness (`ContinuousLinearMap`):
  `cameronMartinTikhonovShift`, `cameronMartinTikhonovShift_def`,
  `cameronMartinTikhonovShift_isMin`, `eq_cameronMartinTikhonovShift_of_isMin`,
  `existsUnique_cameronMartin_tikhonov_minimizer`,
  `exists_cameronMartin_tikhonov_witness_finTwo`.

## References

* Martin Hanke, Otmar Scherzer, *Addendum on data driven regularization by projection*,
  arXiv:2508.07709 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section Basic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The **Cameron–Martin subspace** induced by a bounded operator `Γ : X →L[ℝ] X`, defined as
the range of its continuous-functional-calculus square root `CFC.sqrt Γ`. -/
def cameronMartinSpace (Γ : X →L[ℝ] X) : Submodule ℝ X :=
  LinearMap.range ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X)

/-- Definitional equation for `ContinuousLinearMap.cameronMartinSpace`. -/
theorem cameronMartinSpace_def (Γ : X →L[ℝ] X) :
    cameronMartinSpace Γ = LinearMap.range ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X) := by rfl

@[simp]
theorem mem_cameronMartinSpace_iff (Γ : X →L[ℝ] X) (x : X) :
    x ∈ cameronMartinSpace Γ ↔ ∃ w : X, CFC.sqrt Γ w = x := by rfl

/-- The orthogonal complement `(ker (CFC.sqrt Γ))ᗮ` of the kernel of `CFC.sqrt Γ`. -/
def sqrtKerOrth (Γ : X →L[ℝ] X) : Submodule ℝ X :=
  (LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X))ᗮ

/-- Definitional equation for `ContinuousLinearMap.sqrtKerOrth`. -/
theorem sqrtKerOrth_def (Γ : X →L[ℝ] X) :
    sqrtKerOrth Γ = (LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X))ᗮ := by rfl

private lemma isClosed_ker_cfcSqrt (Γ : X →L[ℝ] X) :
    IsClosed (LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X) : Set X) :=
  isClosed_singleton.preimage (CFC.sqrt Γ).continuous

private lemma ker_cfcSqrt_eq_ker {Γ : X →L[ℝ] X} (hΓ : Γ.IsPositive) :
    LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X) = Γ.ker := by
  have hΓ0 : 0 ≤ Γ := nonneg_iff_isPositive.mpr hΓ
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hcomp := DFunLike.congr_fun (cfcSqrt_comp_cfcSqrt hΓ0) x
    rw [comp_apply, hx, map_zero] at hcomp
    exact hcomp.symm
  · have hsq : ‖CFC.sqrt Γ x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_apply_eq_inner_cfcSqrt hΓ0, hx, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- When a positive operator `Γ` has closed range, `cameronMartinSpace Γ` coincides with
`Γ.range`. -/
theorem cameronMartinSpace_eq_range_of_isClosed_range {Γ : X →L[ℝ] X} (hΓ : Γ.IsPositive)
    (hClosed : IsClosed (Γ.range : Set X)) :
    cameronMartinSpace Γ = Γ.range := by
  have hΓ0 : 0 ≤ Γ := nonneg_iff_isPositive.mpr hΓ
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hmem_orth : CFC.sqrt Γ x ∈ Γ.rangeᗮᗮ := by
      intro z hz
      have hzker : z ∈ Γ.ker := by
        rw [← hΓ.isSelfAdjoint.adjoint_eq, ← Γ.orthogonal_range]
        exact hz
      rw [← ker_cfcSqrt_eq_ker hΓ, LinearMap.mem_ker, coe_coe] at hzker
      calc ⟪z, CFC.sqrt Γ x⟫_ℝ
          = ⟪(CFC.sqrt Γ).adjoint z, x⟫_ℝ := (adjoint_inner_left _ _ _).symm
        _ = ⟪CFC.sqrt Γ z, x⟫_ℝ := by rw [adjoint_cfcSqrt]
        _ = 0 := by rw [hzker, inner_zero_left]
    rwa [Submodule.orthogonal_orthogonal_eq_closure,
      hClosed.submodule_topologicalClosure_eq] at hmem_orth
  · rintro _ ⟨x, rfl⟩
    refine ⟨CFC.sqrt Γ x, ?_⟩
    exact DFunLike.congr_fun (cfcSqrt_comp_cfcSqrt hΓ0) x

private def sqrtKerOrthToCameronMartinLin (Γ : X →L[ℝ] X) :
    sqrtKerOrth Γ →ₗ[ℝ] cameronMartinSpace Γ where
  toFun w := ⟨CFC.sqrt Γ w.val, ⟨w.val, rfl⟩⟩
  map_add' w₁ w₂ := Subtype.ext ((CFC.sqrt Γ).map_add w₁.val w₂.val)
  map_smul' c w := Subtype.ext ((CFC.sqrt Γ).map_smul c w.val)

private lemma injective_sqrtKerOrthToCameronMartinLin {Γ : X →L[ℝ] X} (hΓ : Γ.IsPositive) :
    Function.Injective (sqrtKerOrthToCameronMartinLin Γ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hker : w.val ∈ Γ.ker := by
    rw [← ker_cfcSqrt_eq_ker hΓ, LinearMap.mem_ker, coe_coe]
    exact congrArg Subtype.val hw
  have hw_orth : w.val ∈ Γ.kerᗮ := by
    simpa only [sqrtKerOrth_def, ker_cfcSqrt_eq_ker hΓ] using w.property
  exact Subtype.ext
    (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' Γ.ker w.val).mp hw_orth w.val hker))

private lemma surjective_sqrtKerOrthToCameronMartinLin (Γ : X →L[ℝ] X) :
    Function.Surjective (sqrtKerOrthToCameronMartinLin Γ) := by
  have hKClosed := isClosed_ker_cfcSqrt Γ
  have : CompleteSpace (LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X)) :=
    hKClosed.completeSpace_coe
  have : CompleteSpace (sqrtKerOrth Γ) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  rintro ⟨_, ⟨x, rfl⟩⟩
  let w : sqrtKerOrth Γ := (sqrtKerOrth Γ).orthogonalProjectionOnto x
  refine ⟨w, Subtype.ext ?_⟩
  have hsub : x - w.val ∈ LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
    have hproj : x - w.val =
        (LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X)).starProjection x := by
      simp only [w, sqrtKerOrth_def, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_orthogonal_val]
      exact sub_sub_cancel x _
    rw [hproj]
    exact Submodule.starProjection_apply_mem _ x
  rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hsub
  exact hsub.symm

/-- Canonical linear isomorphism between `(ker (CFC.sqrt Γ))ᗮ` and `cameronMartinSpace Γ`
induced by `CFC.sqrt Γ`. -/
def sqrtKerOrthEquivCameronMartin (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive) :
    sqrtKerOrth Γ ≃ₗ[ℝ] cameronMartinSpace Γ :=
  LinearEquiv.ofBijective (sqrtKerOrthToCameronMartinLin Γ)
    ⟨injective_sqrtKerOrthToCameronMartinLin hΓ, surjective_sqrtKerOrthToCameronMartinLin Γ⟩

@[simp]
theorem sqrtKerOrthEquivCameronMartin_apply_coe (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (w : sqrtKerOrth Γ) :
    (sqrtKerOrthEquivCameronMartin Γ hΓ w : X) = CFC.sqrt Γ w.val := by rfl

@[simp]
theorem sqrt_sqrtKerOrthEquivCameronMartin_symm (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) :
    CFC.sqrt Γ ((sqrtKerOrthEquivCameronMartin Γ hΓ).symm u).val = u.val :=
  congrArg Subtype.val ((sqrtKerOrthEquivCameronMartin Γ hΓ).apply_symm_apply u)

@[simp]
theorem sqrtKerOrthEquivCameronMartin_symm_sqrt (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (w : sqrtKerOrth Γ) :
    (sqrtKerOrthEquivCameronMartin Γ hΓ).symm
      ⟨CFC.sqrt Γ w.val, (mem_cameronMartinSpace_iff Γ (CFC.sqrt Γ w.val)).mpr ⟨w.val, rfl⟩⟩ = w :=
  (sqrtKerOrthEquivCameronMartin Γ hΓ).symm_apply_apply w

/-- The **Cameron–Martin inner product** on `cameronMartinSpace Γ`, defined by pulling back
the ambient inner product on `(ker (CFC.sqrt Γ))ᗮ` along `sqrtKerOrthEquivCameronMartin`. -/
def cameronMartinInner (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u v : cameronMartinSpace Γ) : ℝ :=
  ⟪((sqrtKerOrthEquivCameronMartin Γ hΓ).symm u).val,
    ((sqrtKerOrthEquivCameronMartin Γ hΓ).symm v).val⟫_ℝ

/-- Definitional equation for `ContinuousLinearMap.cameronMartinInner`. -/
theorem cameronMartinInner_def (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ u v =
      ⟪((sqrtKerOrthEquivCameronMartin Γ hΓ).symm u).val,
        ((sqrtKerOrthEquivCameronMartin Γ hΓ).symm v).val⟫_ℝ := by rfl

/-- Symmetry of the Cameron–Martin inner product. -/
theorem cameronMartinInner_symm (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ u v = cameronMartinInner Γ hΓ v u :=
  real_inner_comm _ _

/-- Left additivity of the Cameron–Martin inner product. -/
theorem cameronMartinInner_add_left (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u₁ u₂ v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ (u₁ + u₂) v =
      cameronMartinInner Γ hΓ u₁ v + cameronMartinInner Γ hΓ u₂ v := by
  rw [cameronMartinInner_def, map_add, Submodule.coe_add, inner_add_left]
  rfl

/-- Right additivity of the Cameron–Martin inner product. -/
theorem cameronMartinInner_add_right (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u v₁ v₂ : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ u (v₁ + v₂) =
      cameronMartinInner Γ hΓ u v₁ + cameronMartinInner Γ hΓ u v₂ := by
  rw [cameronMartinInner_symm, cameronMartinInner_add_left, cameronMartinInner_symm Γ hΓ v₁ u,
    cameronMartinInner_symm Γ hΓ v₂ u]

/-- Left homogeneity of the Cameron–Martin inner product. -/
theorem cameronMartinInner_smul_left (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (c : ℝ) (u v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ (c • u) v = c * cameronMartinInner Γ hΓ u v := by
  rw [cameronMartinInner_def, map_smul, Submodule.coe_smul, inner_smul_left, RCLike.conj_to_real]
  rfl

/-- Right homogeneity of the Cameron–Martin inner product. -/
theorem cameronMartinInner_smul_right (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (c : ℝ) (u v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ u (c • v) = c * cameronMartinInner Γ hΓ u v := by
  rw [cameronMartinInner_symm, cameronMartinInner_smul_left, cameronMartinInner_symm]

/-- The squared **Cameron–Martin norm** `‖u‖_{H_Γ}^2 := cameronMartinInner Γ hΓ u u`. -/
def cameronMartinNormSq (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) : ℝ :=
  cameronMartinInner Γ hΓ u u

/-- Definitional equation for `ContinuousLinearMap.cameronMartinNormSq`. -/
theorem cameronMartinNormSq_def (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) :
    cameronMartinNormSq Γ hΓ u = cameronMartinInner Γ hΓ u u := by rfl

/-- Nonnegativity of the squared Cameron–Martin norm. -/
theorem cameronMartinNormSq_nonneg (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) :
    0 ≤ cameronMartinNormSq Γ hΓ u :=
  real_inner_self_nonneg

@[simp]
theorem cameronMartinNormSq_eq_zero_iff (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) :
    cameronMartinNormSq Γ hΓ u = 0 ↔ u = 0 := by
  rw [cameronMartinNormSq_def, cameronMartinInner_def, inner_self_eq_zero,
    Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- The squared Cameron–Martin norm of `u` equals the squared ambient norm of its preimage
in `sqrtKerOrth Γ`. -/
theorem cameronMartinNormSq_eq_norm_sq_symm (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u : cameronMartinSpace Γ) :
    cameronMartinNormSq Γ hΓ u = ‖((sqrtKerOrthEquivCameronMartin Γ hΓ).symm u).val‖ ^ 2 := by
  rw [cameronMartinNormSq_def, cameronMartinInner_def, real_inner_self_eq_norm_sq]

/-- Range-operator inner-product identity: if `v = Γ w` for some `w : X`, then
`cameronMartinInner Γ hΓ u v = ⟪u.1, w⟫_ℝ`. -/
theorem cameronMartinInner_eq_inner_of_eq_apply (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (u v : cameronMartinSpace Γ) {w : X} (hv : v.val = Γ w) :
    cameronMartinInner Γ hΓ u v = ⟪u.val, w⟫_ℝ := by
  have hΓ0 : 0 ≤ Γ := nonneg_iff_isPositive.mpr hΓ
  set u₀ := (sqrtKerOrthEquivCameronMartin Γ hΓ).symm u
  set v₀ := (sqrtKerOrthEquivCameronMartin Γ hΓ).symm v
  have hker : v₀.val - CFC.sqrt Γ w ∈ LinearMap.ker ((CFC.sqrt Γ : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, sqrt_sqrtKerOrthEquivCameronMartin_symm, hv]
    have hcomp := DFunLike.congr_fun (cfcSqrt_comp_cfcSqrt hΓ0) w
    rw [comp_apply] at hcomp
    rw [hcomp, sub_self]
  have horth : ⟪u₀.val, v₀.val - CFC.sqrt Γ w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp u₀.property _ hker
  have huv : ⟪u₀.val, v₀.val⟫_ℝ = ⟪u₀.val, CFC.sqrt Γ w⟫_ℝ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth)
  rw [cameronMartinInner_def]
  change ⟪u₀.val, v₀.val⟫_ℝ = ⟪u.val, w⟫_ℝ
  rw [huv, ← adjoint_inner_left, adjoint_cfcSqrt, sqrt_sqrtKerOrthEquivCameronMartin_symm]

/-- Closed-range Moore–Penrose inner-product identity: when `Γ.range` is closed,
`cameronMartinInner Γ hΓ u v = ⟪u.1, Γ.moorePenrose hClosed v.1⟫_ℝ`. -/
theorem cameronMartinInner_eq_inner_moorePenrose (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (hClosed : IsClosed (Γ.range : Set X)) (u v : cameronMartinSpace Γ) :
    cameronMartinInner Γ hΓ u v = ⟪u.val, Γ.moorePenrose hClosed v.val⟫_ℝ := by
  have hv_mem : v.val ∈ Γ.range := by
    rw [← cameronMartinSpace_eq_range_of_isClosed_range hΓ hClosed]
    exact v.property
  exact cameronMartinInner_eq_inner_of_eq_apply Γ hΓ u v
    (Γ.apply_moorePenrose_of_mem_range hClosed hv_mem).symm

end Basic

section Tikhonov

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Explicit Cameron–Martin Tikhonov / MAP displacement `u* ∈ cameronMartinSpace Γ` for the
affine variational problem `min_{u ∈ H_Γ} ‖K (x₀ + u) - y‖ ^ 2 + α * ‖u‖_{H_Γ}^2`. -/
def cameronMartinTikhonovShift
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) : cameronMartinSpace Γ :=
  have : CompleteSpace (sqrtKerOrth Γ) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let T : sqrtKerOrth Γ →L[ℝ] Y := K.comp ((CFC.sqrt Γ).comp (sqrtKerOrth Γ).subtypeL)
  sqrtKerOrthEquivCameronMartin Γ hΓ (T.tikhonovOp hα (y - K x₀))

/-- Definitional equation for `ContinuousLinearMap.cameronMartinTikhonovShift`. -/
theorem cameronMartinTikhonovShift_def
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) :
    have : CompleteSpace (sqrtKerOrth Γ) := by
      rw [sqrtKerOrth_def]
      exact (Submodule.isClosed_orthogonal _).completeSpace_coe
    cameronMartinTikhonovShift K Γ hΓ x₀ y hα =
      sqrtKerOrthEquivCameronMartin Γ hΓ
        (((K.comp ((CFC.sqrt Γ).comp (sqrtKerOrth Γ).subtypeL)).tikhonovOp hα) (y - K x₀)) := by
  rfl

omit [CompleteSpace Y] in
private lemma cameronMartin_tikhonov_objective_eq
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) (α : ℝ) (w : sqrtKerOrth Γ) :
    let T : sqrtKerOrth Γ →L[ℝ] Y := K.comp ((CFC.sqrt Γ).comp (sqrtKerOrth Γ).subtypeL)
    ‖K (x₀ + (sqrtKerOrthEquivCameronMartin Γ hΓ w : X)) - y‖ ^ 2 +
        α * cameronMartinNormSq Γ hΓ (sqrtKerOrthEquivCameronMartin Γ hΓ w) =
      T.tikhonovQuadObjective α (y - K x₀) w := by
  intro T
  have hres : K (x₀ + (sqrtKerOrthEquivCameronMartin Γ hΓ w : X)) - y = T w - (y - K x₀) := by
    rw [sqrtKerOrthEquivCameronMartin_apply_coe, map_add]
    change K x₀ + T w - y = T w - (y - K x₀)
    abel
  have hnorm : cameronMartinNormSq Γ hΓ (sqrtKerOrthEquivCameronMartin Γ hΓ w) = ‖w‖ ^ 2 := by
    rw [cameronMartinNormSq_eq_norm_sq_symm, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, hnorm, tikhonovQuadObjective_def]

/-- Global variational optimality of `cameronMartinTikhonovShift` on `cameronMartinSpace Γ`. -/
theorem cameronMartinTikhonovShift_isMin
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) (v : cameronMartinSpace Γ) :
    ‖K (x₀ + (cameronMartinTikhonovShift K Γ hΓ x₀ y hα).val) - y‖ ^ 2 +
        α * cameronMartinNormSq Γ hΓ (cameronMartinTikhonovShift K Γ hΓ x₀ y hα) ≤
      ‖K (x₀ + v.val) - y‖ ^ 2 + α * cameronMartinNormSq Γ hΓ v := by
  have : CompleteSpace (sqrtKerOrth Γ) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let e := sqrtKerOrthEquivCameronMartin Γ hΓ
  let T : sqrtKerOrth Γ →L[ℝ] Y := K.comp ((CFC.sqrt Γ).comp (sqrtKerOrth Γ).subtypeL)
  let w₀ := T.tikhonovOp hα (y - K x₀)
  have hu_eq : cameronMartinTikhonovShift K Γ hΓ x₀ y hα = e w₀ := by rfl
  have h1 := cameronMartin_tikhonov_objective_eq K Γ hΓ x₀ y α w₀
  have h2 := cameronMartin_tikhonov_objective_eq K Γ hΓ x₀ y α (e.symm v)
  have hv_eq : e (e.symm v) = v := e.apply_symm_apply v
  rw [hv_eq] at h2
  rw [hu_eq, h1, h2]
  exact T.tikhonovQuadObjective_tikhonovOp_le hα (y - K x₀) (e.symm v)

/-- Uniqueness of the global minimizer of the affine Cameron–Martin Tikhonov objective. -/
theorem eq_cameronMartinTikhonovShift_of_isMin
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) {u : cameronMartinSpace Γ}
    (hu : ∀ v : cameronMartinSpace Γ,
      ‖K (x₀ + u.val) - y‖ ^ 2 + α * cameronMartinNormSq Γ hΓ u ≤
        ‖K (x₀ + v.val) - y‖ ^ 2 + α * cameronMartinNormSq Γ hΓ v) :
    u = cameronMartinTikhonovShift K Γ hΓ x₀ y hα := by
  have : CompleteSpace (sqrtKerOrth Γ) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let e := sqrtKerOrthEquivCameronMartin Γ hΓ
  let T : sqrtKerOrth Γ →L[ℝ] Y := K.comp ((CFC.sqrt Γ).comp (sqrtKerOrth Γ).subtypeL)
  have hmin_w : IsMinOn (T.tikhonovQuadObjective α (y - K x₀)) Set.univ (e.symm u) := by
    intro w _
    have h1 := cameronMartin_tikhonov_objective_eq K Γ hΓ x₀ y α (e.symm u)
    have h2 := cameronMartin_tikhonov_objective_eq K Γ hΓ x₀ y α w
    have hu_eq : e (e.symm u) = u := e.apply_symm_apply u
    rw [hu_eq] at h1
    change T.tikhonovQuadObjective α (y - K x₀) (e.symm u) ≤
      T.tikhonovQuadObjective α (y - K x₀) w
    rw [← h1, ← h2]
    exact hu (e w)
  have hw_eq : e.symm u = T.tikhonovOp hα (y - K x₀) :=
    T.eq_tikhonovOp_of_isMinOn hα (y - K x₀) hmin_w
  calc u = e (e.symm u) := (e.apply_symm_apply u).symm
    _ = e (T.tikhonovOp hα (y - K x₀)) := by rw [hw_eq]
    _ = cameronMartinTikhonovShift K Γ hΓ x₀ y hα := by rfl

/-- Existence and uniqueness of the Tikhonov / MAP minimizer on the affine Cameron–Martin space
`x₀ + cameronMartinSpace Γ` for a bounded linear forward operator `K : X →L[ℝ] Y`, a positive
covariance operator `Γ : X →L[ℝ] X`, a prior mean `x₀ : X`, a datum `y : Y`, and `0 < α`. -/
theorem existsUnique_cameronMartin_tikhonov_minimizer
    (K : X →L[ℝ] Y) (Γ : X →L[ℝ] X) (hΓ : Γ.IsPositive)
    (x₀ : X) (y : Y) {α : ℝ} (hα : 0 < α) :
    ∃! u : cameronMartinSpace Γ,
      ∀ v : cameronMartinSpace Γ,
        ‖K (x₀ + u.val) - y‖ ^ 2 + α * cameronMartinNormSq Γ hΓ u ≤
          ‖K (x₀ + v.val) - y‖ ^ 2 + α * cameronMartinNormSq Γ hΓ v :=
  ⟨cameronMartinTikhonovShift K Γ hΓ x₀ y hα,
    cameronMartinTikhonovShift_isMin K Γ hΓ x₀ y hα,
    fun _ hu ↦ eq_cameronMartinTikhonovShift_of_isMin K Γ hΓ x₀ y hα hu⟩

end Tikhonov

section Witness

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`: for the degenerate positive operator
`Γ = diagFinTwo 1 0` (whose Cameron–Martin space is the nontrivial proper 1-dimensional subspace
`ℝ e₀`), forward operator `K = id`, prior mean `x₀ = e₁ ∉ cameronMartinSpace Γ`, datum
`y = 2 e₀ + e₁`, and `α = 1`, the unique Cameron–Martin Tikhonov minimizer is the nonzero
element `u* = e₀ ∈ cameronMartinSpace Γ`. -/
theorem exists_cameronMartin_tikhonov_witness_finTwo :
    ∃ (Γ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hΓ : Γ.IsPositive)
      (x₀ y : EuclideanSpace ℝ (Fin 2))
      (u : cameronMartinSpace Γ),
      cameronMartinSpace Γ ≠ ⊥ ∧
      cameronMartinSpace Γ ≠ ⊤ ∧
      x₀ ∉ cameronMartinSpace Γ ∧
      u ≠ 0 ∧
      (∀ v : cameronMartinSpace Γ,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ + u.val) - y‖ ^ 2 +
            1 * cameronMartinNormSq Γ hΓ u ≤
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x₀ + v.val) - y‖ ^ 2 +
            1 * cameronMartinNormSq Γ hΓ v) := by
  let Γ := diagFinTwo 1 0
  have hΓ_props := witness_positive_not_strictlyPositive_finTwo
  have hΓ : Γ.IsPositive := nonneg_iff_isPositive.mp hΓ_props.2.1
  have hsqrt : CFC.sqrt Γ = diagFinTwo 1 0 := hΓ_props.2.2.2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsqrt_e₀ : CFC.sqrt Γ e₀ = e₀ := by
    rw [hsqrt]
    ext i
    fin_cases i <;> simp [e₀, diagFinTwo_apply]
  have he₀_mem : e₀ ∈ cameronMartinSpace Γ := ⟨e₀, hsqrt_e₀⟩
  have hne_bot : cameronMartinSpace Γ ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at he₀_mem
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) he₀_mem
    simp [e₀] at h0
  have he₁_not_mem : e₁ ∉ cameronMartinSpace Γ := by
    rintro ⟨w, hw⟩
    rw [hsqrt] at hw
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw
    simp [e₁, diagFinTwo_apply] at h1
  have hne_top : cameronMartinSpace Γ ≠ ⊤ := fun htop ↦
    he₁_not_mem (htop ▸ Submodule.mem_top)
  let u₀ : cameronMartinSpace Γ := ⟨e₀, he₀_mem⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hval : e₀ = 0 := congrArg Subtype.val h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hval
    simp [e₀] at hcoord
  have hu₀_inner : cameronMartinInner Γ hΓ u₀ u₀ = 1 := by
    have he₀_eq : u₀.val = Γ e₀ := by
      change e₀ = diagFinTwo 1 0 e₀
      ext i
      fin_cases i <;> simp [e₀, diagFinTwo_apply]
    rw [cameronMartinInner_eq_inner_of_eq_apply Γ hΓ u₀ u₀ he₀_eq]
    simp [u₀, e₀]
  let y : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + e₁
  refine ⟨Γ, hΓ, e₁, y, u₀, hne_bot, hne_top, he₁_not_mem, hu₀_ne, ?_⟩
  intro v
  rcases v with ⟨_, ⟨w, rfl⟩⟩
  let t : ℝ := w 0
  have hw_eq : CFC.sqrt Γ w = t • e₀ := by
    rw [hsqrt]
    ext i
    fin_cases i <;> simp [t, e₀, diagFinTwo_apply]
  set u_w : cameronMartinSpace Γ := ⟨CFC.sqrt Γ w, ⟨w, rfl⟩⟩
  have hv_eq : u_w = t • u₀ := Subtype.ext hw_eq
  have hv_normSq : cameronMartinNormSq Γ hΓ u_w = t ^ 2 := by
    rw [hv_eq, cameronMartinNormSq_def, cameronMartinInner_smul_left,
      cameronMartinInner_smul_right, hu₀_inner]
    ring
  have hu₀_normSq : cameronMartinNormSq Γ hΓ u₀ = 1 := hu₀_inner
  change ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (e₁ + u₀.val) - y‖ ^ 2 +
      1 * cameronMartinNormSq Γ hΓ u₀ ≤
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (e₁ + u_w.val) - y‖ ^ 2 +
      1 * cameronMartinNormSq Γ hΓ u_w
  rw [hv_normSq, hu₀_normSq]
  simp only [ContinuousLinearMap.id_apply, u₀, u_w]
  have hleft : ‖e₁ + e₀ - y‖ ^ 2 = 1 := by
    have hdiff : e₁ + e₀ - y = (-1 : ℝ) • e₀ := by
      ext i
      fin_cases i <;> simp [y, e₀, e₁]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    simp [e₀]
  have hright : ‖e₁ + CFC.sqrt Γ w - y‖ ^ 2 = (t - 2) ^ 2 := by
    have hdiff : e₁ + CFC.sqrt Γ w - y = (t - 2) • e₀ := by
      rw [hw_eq]
      ext i
      fin_cases i <;> simp [y, e₀, e₁]
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [e₀]
  rw [hleft, hright]
  nlinarith [sq_nonneg (t - 1)]

end Witness

end ContinuousLinearMap
