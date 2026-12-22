module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Krein Spaces, Fundamental Symmetries, and $J$-Frames

Operator and subspace theory of Krein spaces `(K, J)` induced by a fundamental symmetry
`J : K →L[𝕜] K` on a complete inner product space `K` over `𝕜` (`[RCLike 𝕜]`), including
fundamental orthogonal projections, Krein adjoints, uniformly `J`-positive and `J`-negative
subspaces, maximal uniformly definite subspaces, Krein frames, and `$J$-frames`.

## Main declarations

- Fundamental symmetries & indefinite inner product (`InnerProductSpace`):
  `IsFundamentalSymmetry`, `kreinInner`, `kreinPosProj`, `kreinNegProj`, `kreinAdjoint`.
- Krein subspaces & maximality (`InnerProductSpace`): `IsKreinNonnegSubspace`,
  `IsUniformlyKreinPos`, `IsMaxUniformlyKreinPos`, `IsKreinNonposSubspace`,
  `IsUniformlyKreinNeg`, `IsMaxUniformlyKreinNeg`, `kreinOrthogonal`, `IsKreinNondegenerate`,
  `IsFundamentalSymmetry.isMaxUniformlyKreinPos_range_kreinPosProj`,
  `IsFundamentalSymmetry.isMaxUniformlyKreinNeg_range_kreinNegProj`,
  `IsFundamentalSymmetry.isMaxUniformlyKreinPos_iff_surjective_kreinPosProj`,
  `IsFundamentalSymmetry.sup_eq_top_of_isMaxUniformlyKreinPos_isMaxUniformlyKreinNeg`.
- Krein frames & `$J$-frames` (`InnerProductSpace`): `IsKreinFrame`,
  `IsFundamentalSymmetry.isKreinFrame_iff_isHilbertFrame`, `IsBesselFamily.kreinFrameCLM`,
  `IsKreinFrame.kreinFrameEquiv`, `kreinPosSet`, `kreinNegSet`, `lpIndicatorProj`, `IsJFrame`,
  `IsFundamentalSymmetry.exists_isKreinFrame_of_isJFrame`,
  `IsFundamentalSymmetry.isJFrame_of_isKreinFrame_of_mem_range_proj`.
- Non-vacuity witnesses (`InnerProductSpace`): `kreinDiagFinTwoComplex`,
  `isFundamentalSymmetry_kreinDiagFinTwoComplex`, `kreinStdBasisFinTwoComplex`,
  `isKreinFrame_kreinStdBasisFinTwoComplex`, `isJFrame_kreinStdBasisFinTwoComplex`,
  `exists_neutral_nonzero_finTwoComplex`, `kreinDiagFinThreeReal`,
  `isFundamentalSymmetry_kreinDiagFinThreeReal`, `kreinStdBasisFinThreeReal`,
  `isKreinFrame_kreinStdBasisFinThreeReal`, `isJFrame_kreinStdBasisFinThreeReal`,
  `exists_neutral_nonzero_finThreeReal`, `isMaxUniformlyKreinPos_tiltedPlaneFinThreeReal`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Indefinite inner product and fundamental projections -/

section KreinInnerAndProjections

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- The Krein indefinite inner product `[x, y]_J := ⟪J y, x⟫_𝕜` associated with `J : K →L[𝕜] K`. -/
def kreinInner (J : K →L[𝕜] K) (x y : K) : 𝕜 := ⟪J y, x⟫_𝕜

theorem kreinInner_def (J : K →L[𝕜] K) (x y : K) : kreinInner J x y = ⟪J y, x⟫_𝕜 := rfl
@[grind =] theorem kreinInner_apply (J : K →L[𝕜] K) (x y : K) :
    kreinInner J x y = ⟪J y, x⟫_𝕜 := rfl
@[simp] theorem kreinInner_zero_left (J : K →L[𝕜] K) (y : K) : kreinInner J 0 y = 0 :=
  inner_zero_right _
@[simp] theorem kreinInner_zero_right (J : K →L[𝕜] K) (x : K) : kreinInner J x 0 = 0 := by
  simp [kreinInner]
theorem kreinInner_add_left (J : K →L[𝕜] K) (x₁ x₂ y : K) :
    kreinInner J (x₁ + x₂) y = kreinInner J x₁ y + kreinInner J x₂ y := inner_add_right _ _ _
theorem kreinInner_sub_left (J : K →L[𝕜] K) (x₁ x₂ y : K) :
    kreinInner J (x₁ - x₂) y = kreinInner J x₁ y - kreinInner J x₂ y := inner_sub_right _ _ _
theorem kreinInner_neg_left (J : K →L[𝕜] K) (x y : K) :
    kreinInner J (-x) y = -kreinInner J x y := inner_neg_right _ _
theorem kreinInner_smul_left (J : K →L[𝕜] K) (c : 𝕜) (x y : K) :
    kreinInner J (c • x) y = c * kreinInner J x y := inner_smul_right _ _ _
theorem kreinInner_add_right (J : K →L[𝕜] K) (x y₁ y₂ : K) :
    kreinInner J x (y₁ + y₂) = kreinInner J x y₁ + kreinInner J x y₂ := by
  simp [kreinInner, inner_add_left]
theorem kreinInner_sub_right (J : K →L[𝕜] K) (x y₁ y₂ : K) :
    kreinInner J x (y₁ - y₂) = kreinInner J x y₁ - kreinInner J x y₂ := by
  simp [kreinInner, inner_sub_left]
theorem kreinInner_neg_right (J : K →L[𝕜] K) (x y : K) :
    kreinInner J x (-y) = -kreinInner J x y := by simp [kreinInner]
theorem kreinInner_smul_right (J : K →L[𝕜] K) (c : 𝕜) (x y : K) :
    kreinInner J x (c • y) = starRingEnd 𝕜 c * kreinInner J x y := by
  simp [kreinInner, inner_smul_left]
@[simp] theorem kreinInner_neg_op (J : K →L[𝕜] K) (x y : K) :
    kreinInner (-J) x y = -kreinInner J x y := by simp [kreinInner]

/-- Fundamental positive orthogonal projection `P₊ := (1 / 2) • (id + J)`. -/
def kreinPosProj (J : K →L[𝕜] K) : K →L[𝕜] K :=
  (1 / 2 : 𝕜) • (ContinuousLinearMap.id 𝕜 K + J)

theorem kreinPosProj_def (J : K →L[𝕜] K) :
    kreinPosProj J = (1 / 2 : 𝕜) • (ContinuousLinearMap.id 𝕜 K + J) := rfl
@[grind =] theorem kreinPosProj_apply (J : K →L[𝕜] K) (x : K) :
    kreinPosProj J x = (1 / 2 : 𝕜) • (x + J x) := rfl

/-- Fundamental negative orthogonal projection `P₋ := (1 / 2) • (id - J)`. -/
def kreinNegProj (J : K →L[𝕜] K) : K →L[𝕜] K :=
  (1 / 2 : 𝕜) • (ContinuousLinearMap.id 𝕜 K - J)

theorem kreinNegProj_def (J : K →L[𝕜] K) :
    kreinNegProj J = (1 / 2 : 𝕜) • (ContinuousLinearMap.id 𝕜 K - J) := rfl
@[grind =] theorem kreinNegProj_apply (J : K →L[𝕜] K) (x : K) :
    kreinNegProj J x = (1 / 2 : 𝕜) • (x - J x) := rfl

@[simp] theorem kreinPosProj_add_kreinNegProj (J : K →L[𝕜] K) :
    kreinPosProj J + kreinNegProj J = ContinuousLinearMap.id 𝕜 K := by
  ext x; simp only [add_apply, kreinPosProj_apply, kreinNegProj_apply, id_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul 𝕜 x, smul_smul]; norm_num
@[simp] theorem kreinPosProj_add_kreinNegProj_apply (J : K →L[𝕜] K) (x : K) :
    kreinPosProj J x + kreinNegProj J x = x :=
  DFunLike.congr_fun (kreinPosProj_add_kreinNegProj J) x
@[simp] theorem kreinPosProj_sub_kreinNegProj (J : K →L[𝕜] K) :
    kreinPosProj J - kreinNegProj J = J := by
  ext x; simp only [sub_apply, kreinPosProj_apply, kreinNegProj_apply]
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul 𝕜 (J x), smul_smul]; norm_num
@[simp] theorem kreinPosProj_sub_kreinNegProj_apply (J : K →L[𝕜] K) (x : K) :
    kreinPosProj J x - kreinNegProj J x = J x :=
  DFunLike.congr_fun (kreinPosProj_sub_kreinNegProj J) x
@[simp] theorem kreinPosProj_neg (J : K →L[𝕜] K) : kreinPosProj (-J) = kreinNegProj J := by
  ext x; simp [kreinPosProj_apply, kreinNegProj_apply, sub_eq_add_neg]
@[simp] theorem kreinNegProj_neg (J : K →L[𝕜] K) : kreinNegProj (-J) = kreinPosProj J := by
  ext x; simp [kreinPosProj_apply, kreinNegProj_apply, sub_eq_add_neg]

end KreinInnerAndProjections

/-! ### Fundamental symmetries and Krein adjoint -/

section FundamentalSymmetry

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- A bounded linear operator `J : K →L[𝕜] K` on a complete inner product space is a
*fundamental symmetry* if it is self-adjoint (`J^* = J`) and involutive (`J ∘ J = id`). -/
def IsFundamentalSymmetry (J : K →L[𝕜] K) : Prop :=
  IsSelfAdjoint J ∧ J.comp J = ContinuousLinearMap.id 𝕜 K

theorem isFundamentalSymmetry_def (J : K →L[𝕜] K) :
    IsFundamentalSymmetry J = (IsSelfAdjoint J ∧ J.comp J = ContinuousLinearMap.id 𝕜 K) := rfl
@[grind =] theorem isFundamentalSymmetry_iff {J : K →L[𝕜] K} :
    IsFundamentalSymmetry J ↔ IsSelfAdjoint J ∧ J.comp J = ContinuousLinearMap.id 𝕜 K := Iff.rfl
theorem IsFundamentalSymmetry.isSelfAdjoint {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    IsSelfAdjoint J := hJ.1
theorem IsFundamentalSymmetry.comp_self {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    J.comp J = ContinuousLinearMap.id 𝕜 K := hJ.2
@[simp, grind =] theorem IsFundamentalSymmetry.involutive {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : J (J x) = x := DFunLike.congr_fun hJ.2 x
theorem IsFundamentalSymmetry.inner_left {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    (x y : K) : ⟪J x, y⟫_𝕜 = ⟪x, J y⟫_𝕜 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hJ.1 x y
@[simp, grind =] theorem IsFundamentalSymmetry.inner_map_map {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : ⟪J x, J y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [hJ.inner_left, hJ.involutive]

@[simp, grind =] theorem IsFundamentalSymmetry.norm_map {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : ‖J x‖ = ‖x‖ := by
  have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hJ.inner_map_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem IsFundamentalSymmetry.opNorm_le {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [hJ.norm_map]
theorem IsFundamentalSymmetry.isUnit {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) : IsUnit J :=
  ⟨⟨J, J, hJ.2, hJ.2⟩, rfl⟩

/-- Linear isometric equivalence `K ≃ₗᵢ[𝕜] K` induced by a fundamental symmetry `J`. -/
def IsFundamentalSymmetry.toLinearIsometryEquiv {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : K ≃ₗᵢ[𝕜] K where
  toLinearEquiv :=
    { J.toLinearMap with invFun := J, left_inv := hJ.involutive, right_inv := hJ.involutive }
  norm_map' := hJ.norm_map

@[simp, grind =] theorem IsFundamentalSymmetry.coe_toLinearIsometryEquiv {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : hJ.toLinearIsometryEquiv x = J x := rfl
@[simp] theorem IsFundamentalSymmetry.toLinearIsometryEquiv_symm {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    hJ.toLinearIsometryEquiv.symm = hJ.toLinearIsometryEquiv := by ext x; rfl
theorem IsFundamentalSymmetry.neg {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    IsFundamentalSymmetry (-J) := ⟨hJ.1.neg, by simp [hJ.2]⟩

theorem IsFundamentalSymmetry.star_kreinInner {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    (x y : K) : star (kreinInner J y x) = kreinInner J x y := by
  simp only [kreinInner, RCLike.star_def, inner_conj_symm]; exact (hJ.inner_left y x).symm

@[simp] theorem IsFundamentalSymmetry.kreinInner_self_im_eq_zero {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : RCLike.im (kreinInner J x x) = 0 := by
  have hs : starRingEnd 𝕜 (kreinInner J x x) = kreinInner J x x := hJ.star_kreinInner x x
  have him := congrArg RCLike.im hs; simp only [RCLike.conj_im] at him; linarith

theorem IsFundamentalSymmetry.ofReal_re_kreinInner_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) :
    ((RCLike.re (kreinInner J x x) : ℝ) : 𝕜) = kreinInner J x x := by
  apply RCLike.ext
  · simp
  · rw [RCLike.ofReal_im, hJ.kreinInner_self_im_eq_zero]

theorem IsFundamentalSymmetry.re_kreinInner_add_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) :
    RCLike.re (kreinInner J (x + y) (x + y)) =
      RCLike.re (kreinInner J x x) + 2 * RCLike.re (kreinInner J x y) +
        RCLike.re (kreinInner J y y) := by
  have hexp : kreinInner J (x + y) (x + y) =
      kreinInner J x x + kreinInner J x y + kreinInner J y x + kreinInner J y y := by
    rw [kreinInner_add_left, kreinInner_add_right, kreinInner_add_right]; ring
  have hxy : RCLike.re (kreinInner J y x) = RCLike.re (kreinInner J x y) := by
    simpa only [RCLike.star_def, RCLike.conj_re] using congrArg RCLike.re (hJ.star_kreinInner x y)
  rw [hexp, map_add, map_add, map_add, hxy]; ring

theorem IsFundamentalSymmetry.re_kreinInner_smul_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (c : 𝕜) (x : K) :
    RCLike.re (kreinInner J (c • x) (c • x)) = ‖c‖ ^ 2 * RCLike.re (kreinInner J x x) := by
  rw [kreinInner_smul_left, kreinInner_smul_right, ← mul_assoc, mul_comm c, RCLike.conj_mul,
    ← RCLike.ofReal_pow, ← hJ.ofReal_re_kreinInner_self x, ← RCLike.ofReal_mul, RCLike.ofReal_re,
    RCLike.ofReal_re]

@[simp, grind =] theorem IsFundamentalSymmetry.kreinInner_J_right {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : kreinInner J x (J y) = ⟪y, x⟫_𝕜 := by
  simp [kreinInner, hJ.involutive]
@[simp, grind =] theorem IsFundamentalSymmetry.kreinInner_J_left {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : kreinInner J (J x) y = ⟪y, x⟫_𝕜 := by
  rw [kreinInner_apply, hJ.inner_left, hJ.involutive]
@[grind =] theorem IsFundamentalSymmetry.kreinInner_J_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : kreinInner J (J x) (J y) = kreinInner J x y := by
  rw [hJ.kreinInner_J_right, kreinInner_apply, hJ.inner_left]
theorem IsFundamentalSymmetry.norm_kreinInner_le {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : ‖kreinInner J x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [kreinInner_apply, mul_comm, ← hJ.norm_map y]; exact norm_inner_le_norm (J y) x
theorem IsFundamentalSymmetry.norm_kreinInner_self_le {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : ‖kreinInner J x x‖ ≤ ‖x‖ ^ 2 :=
  (hJ.norm_kreinInner_le x x).trans_eq (sq ‖x‖).symm

@[simp] theorem IsFundamentalSymmetry.kreinPosProj_comp_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : (kreinPosProj J).comp (kreinPosProj J) = kreinPosProj J := by
  ext x; simp only [comp_apply, kreinPosProj_apply, map_smul, map_add, hJ.involutive]; module
@[simp] theorem IsFundamentalSymmetry.kreinPosProj_idem {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : kreinPosProj J (kreinPosProj J x) = kreinPosProj J x :=
  DFunLike.congr_fun hJ.kreinPosProj_comp_self x
@[simp] theorem IsFundamentalSymmetry.kreinNegProj_comp_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : (kreinNegProj J).comp (kreinNegProj J) = kreinNegProj J := by
  simpa using hJ.neg.kreinPosProj_comp_self
@[simp] theorem IsFundamentalSymmetry.kreinNegProj_idem {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : kreinNegProj J (kreinNegProj J x) = kreinNegProj J x :=
  DFunLike.congr_fun hJ.kreinNegProj_comp_self x
@[simp] theorem IsFundamentalSymmetry.kreinPosProj_comp_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : (kreinPosProj J).comp (kreinNegProj J) = 0 := by
  ext x; simp only [comp_apply, kreinPosProj_apply, kreinNegProj_apply, map_smul, map_sub,
    hJ.involutive, zero_apply]; module
@[simp] theorem IsFundamentalSymmetry.kreinPosProj_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : kreinPosProj J (kreinNegProj J x) = 0 :=
  DFunLike.congr_fun hJ.kreinPosProj_comp_kreinNegProj x
@[simp] theorem IsFundamentalSymmetry.kreinNegProj_comp_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : (kreinNegProj J).comp (kreinPosProj J) = 0 := by
  simpa using hJ.neg.kreinPosProj_comp_kreinNegProj
@[simp] theorem IsFundamentalSymmetry.kreinNegProj_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : kreinNegProj J (kreinPosProj J x) = 0 :=
  DFunLike.congr_fun hJ.kreinNegProj_comp_kreinPosProj x
@[simp] theorem IsFundamentalSymmetry.J_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : J (kreinPosProj J x) = kreinPosProj J x := by
  simp only [kreinPosProj_apply, map_smul, map_add, hJ.involutive, add_comm]
@[simp] theorem IsFundamentalSymmetry.J_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x : K) : J (kreinNegProj J x) = -kreinNegProj J x := by
  simp only [kreinNegProj_apply, map_smul, map_sub, hJ.involutive, ← smul_neg, neg_sub]

theorem IsFundamentalSymmetry.isSelfAdjoint_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : IsSelfAdjoint (kreinPosProj J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪kreinPosProj J x, y⟫_𝕜 = ⟪x, kreinPosProj J y⟫_𝕜
  have hhalf : starRingEnd 𝕜 (1 / 2 : 𝕜) = 1 / 2 := by rw [one_div, map_inv₀, map_ofNat]
  simp only [kreinPosProj_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hhalf, hJ.inner_left x y]

theorem IsFundamentalSymmetry.isSelfAdjoint_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : IsSelfAdjoint (kreinNegProj J) := by
  simpa using hJ.neg.isSelfAdjoint_kreinPosProj

@[simp] theorem IsFundamentalSymmetry.inner_kreinPosProj_kreinNegProj_eq_zero {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) : ⟪kreinPosProj J x, kreinNegProj J y⟫_𝕜 = 0 := by
  calc ⟪kreinPosProj J x, kreinNegProj J y⟫_𝕜
      = ⟪x, kreinPosProj J (kreinNegProj J y)⟫_𝕜 :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hJ.isSelfAdjoint_kreinPosProj x _
    _ = 0 := by rw [hJ.kreinPosProj_kreinNegProj, inner_zero_right]

@[simp] theorem IsFundamentalSymmetry.kreinInner_kreinPosProj_kreinNegProj_eq_zero {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (x y : K) :
    kreinInner J (kreinPosProj J x) (kreinNegProj J y) = 0 := by
  rw [kreinInner_apply, hJ.J_kreinNegProj, inner_neg_left, inner_eq_zero_symm.mp
    (hJ.inner_kreinPosProj_kreinNegProj_eq_zero x y), neg_zero]

theorem IsFundamentalSymmetry.norm_sq_eq_norm_kreinPosProj_sq_add_norm_kreinNegProj_sq
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) (x : K) :
    ‖x‖ ^ 2 = ‖kreinPosProj J x‖ ^ 2 + ‖kreinNegProj J x‖ ^ 2 := by
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (kreinPosProj J x)
    (kreinNegProj J x) (hJ.inner_kreinPosProj_kreinNegProj_eq_zero x x)
  rw [kreinPosProj_add_kreinNegProj_apply] at hpyth; simpa only [sq] using hpyth

theorem IsFundamentalSymmetry.kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) (x : K) :
    kreinInner J x x = ((‖kreinPosProj J x‖ ^ 2 - ‖kreinNegProj J x‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 := hJ.inner_kreinPosProj_kreinNegProj_eq_zero x x
  have h2 : ⟪kreinNegProj J x, kreinPosProj J x⟫_𝕜 = 0 := inner_eq_zero_symm.mp h1
  calc kreinInner J x x
      = ⟪kreinPosProj J x - kreinNegProj J x, kreinPosProj J x + kreinNegProj J x⟫_𝕜 := by
          rw [kreinInner_apply, kreinPosProj_sub_kreinNegProj_apply,
            kreinPosProj_add_kreinNegProj_apply]
    _ = ⟪kreinPosProj J x, kreinPosProj J x⟫_𝕜 + ⟪kreinPosProj J x, kreinNegProj J x⟫_𝕜 -
          (⟪kreinNegProj J x, kreinPosProj J x⟫_𝕜 + ⟪kreinNegProj J x, kreinNegProj J x⟫_𝕜) := by
          rw [inner_sub_left, inner_add_right, inner_add_right]
    _ = ((‖kreinPosProj J x‖ ^ 2 - ‖kreinNegProj J x‖ ^ 2 : ℝ) : 𝕜) := by
          rw [h1, h2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; ring

theorem IsFundamentalSymmetry.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) (x : K) :
    RCLike.re (kreinInner J x x) = ‖kreinPosProj J x‖ ^ 2 - ‖kreinNegProj J x‖ ^ 2 := by
  rw [hJ.kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq, RCLike.ofReal_re]

/-- The Krein adjoint `T^{[*]} := J ∘ T^* ∘ J` of a bounded linear operator `T : K →L[𝕜] K`. -/
def kreinAdjoint (J : K →L[𝕜] K) (T : K →L[𝕜] K) : K →L[𝕜] K := J.comp (T.adjoint.comp J)

theorem kreinAdjoint_def (J T : K →L[𝕜] K) : kreinAdjoint J T = J.comp (T.adjoint.comp J) := rfl
@[simp, grind =] theorem kreinAdjoint_apply (J T : K →L[𝕜] K) (x : K) :
    kreinAdjoint J T x = J (T.adjoint (J x)) := rfl
@[simp] theorem kreinAdjoint_zero (J : K →L[𝕜] K) : kreinAdjoint J 0 = 0 := by ext x; simp
@[simp] theorem kreinAdjoint_add (J S T : K →L[𝕜] K) :
    kreinAdjoint J (S + T) = kreinAdjoint J S + kreinAdjoint J T := by ext x; simp
@[simp] theorem kreinAdjoint_sub (J S T : K →L[𝕜] K) :
    kreinAdjoint J (S - T) = kreinAdjoint J S - kreinAdjoint J T := by ext x; simp
@[simp] theorem kreinAdjoint_neg (J T : K →L[𝕜] K) :
    kreinAdjoint J (-T) = -kreinAdjoint J T := by ext x; simp
@[simp] theorem kreinAdjoint_smul (J : K →L[𝕜] K) (c : 𝕜) (T : K →L[𝕜] K) :
    kreinAdjoint J (c • T) = starRingEnd 𝕜 c • kreinAdjoint J T := by
  rw [kreinAdjoint_def, map_smulₛₗ]; ext x; simp

theorem IsFundamentalSymmetry.kreinInner_map_left {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (T : K →L[𝕜] K) (x y : K) :
    kreinInner J (T x) y = kreinInner J x (kreinAdjoint J T y) := by
  simp only [kreinInner_apply, kreinAdjoint_apply, hJ.involutive]
  exact (T.adjoint_inner_left x (J y)).symm

theorem IsFundamentalSymmetry.kreinInner_map_right {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (T : K →L[𝕜] K) (x y : K) :
    kreinInner J x (T y) = kreinInner J (kreinAdjoint J T x) y := by
  rw [← hJ.star_kreinInner, hJ.kreinInner_map_left, hJ.star_kreinInner]

@[simp, grind =] theorem IsFundamentalSymmetry.kreinAdjoint_kreinAdjoint {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (T : K →L[𝕜] K) : kreinAdjoint J (kreinAdjoint J T) = T := by
  rw [kreinAdjoint_def, kreinAdjoint_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, hJ.1.adjoint_eq, ContinuousLinearMap.adjoint_adjoint]
  ext x; simp [hJ.involutive]

@[simp] theorem IsFundamentalSymmetry.norm_kreinAdjoint {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (T : K →L[𝕜] K) : ‖kreinAdjoint J T‖ = ‖T‖ := by
  have hle : ∀ S : K →L[𝕜] K, ‖kreinAdjoint J S‖ ≤ ‖S‖ := fun S ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [kreinAdjoint_apply, hJ.norm_map]
      exact (S.adjoint.le_opNorm (J x)).trans_eq (by
        rw [LinearIsometryEquiv.norm_map, hJ.norm_map])
  exact le_antisymm (hle T) (by simpa [hJ.kreinAdjoint_kreinAdjoint T] using hle (kreinAdjoint J T))

@[simp] theorem IsFundamentalSymmetry.kreinAdjoint_id {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    kreinAdjoint J (ContinuousLinearMap.id 𝕜 K) = ContinuousLinearMap.id 𝕜 K := by
  rw [kreinAdjoint_def, ContinuousLinearMap.adjoint_id]; ext x; simp [hJ.involutive]

@[simp] theorem IsFundamentalSymmetry.kreinAdjoint_comp {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (S T : K →L[𝕜] K) :
    kreinAdjoint J (S.comp T) = (kreinAdjoint J T).comp (kreinAdjoint J S) := by
  rw [kreinAdjoint_def, ContinuousLinearMap.adjoint_comp]; ext x; simp [hJ.involutive]

@[simp] theorem IsFundamentalSymmetry.kreinAdjoint_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) : kreinAdjoint J J = J := by
  rw [kreinAdjoint_def, hJ.1.adjoint_eq]; ext x; simp [hJ.involutive]

end FundamentalSymmetry

/-! ### Krein subspaces, nondegeneracy, and maximal uniformly definite subspaces -/

section SubspaceDefs

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- A submodule `M ≤ K` is *`J`-nonnegative* if `0 ≤ RCLike.re (kreinInner J x x)` for `x ∈ M`. -/
def IsKreinNonnegSubspace (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  ∀ x ∈ M, 0 ≤ RCLike.re (kreinInner J x x)
theorem isKreinNonnegSubspace_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsKreinNonnegSubspace J M = (∀ x ∈ M, 0 ≤ RCLike.re (kreinInner J x x)) := rfl
@[grind =] theorem isKreinNonnegSubspace_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsKreinNonnegSubspace J M ↔ ∀ x ∈ M, 0 ≤ RCLike.re (kreinInner J x x) := Iff.rfl

/-- A submodule `M ≤ K` is *uniformly `J`-positive* if `∃ c > 0`, `c * ‖x‖ ^ 2 ≤ Re [x, x]_J`. -/
def IsUniformlyKreinPos (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  ∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ RCLike.re (kreinInner J x x)
theorem isUniformlyKreinPos_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsUniformlyKreinPos J M =
      (∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ RCLike.re (kreinInner J x x)) := rfl
@[grind =] theorem isUniformlyKreinPos_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsUniformlyKreinPos J M ↔
      ∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ RCLike.re (kreinInner J x x) := Iff.rfl

/-- A submodule `M ≤ K` is *maximal uniformly `J`-positive*. -/
def IsMaxUniformlyKreinPos (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  IsUniformlyKreinPos J M ∧ ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinPos J N → N = M
theorem isMaxUniformlyKreinPos_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsMaxUniformlyKreinPos J M =
      (IsUniformlyKreinPos J M ∧
        ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinPos J N → N = M) := rfl
@[grind =] theorem isMaxUniformlyKreinPos_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsMaxUniformlyKreinPos J M ↔
      IsUniformlyKreinPos J M ∧ ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinPos J N → N = M :=
  Iff.rfl

/-- A submodule `M ≤ K` is *`J`-nonpositive* if `RCLike.re (kreinInner J x x) ≤ 0` for `x ∈ M`. -/
def IsKreinNonposSubspace (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  ∀ x ∈ M, RCLike.re (kreinInner J x x) ≤ 0
theorem isKreinNonposSubspace_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsKreinNonposSubspace J M = (∀ x ∈ M, RCLike.re (kreinInner J x x) ≤ 0) := rfl
@[grind =] theorem isKreinNonposSubspace_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsKreinNonposSubspace J M ↔ ∀ x ∈ M, RCLike.re (kreinInner J x x) ≤ 0 := Iff.rfl

/-- A submodule `M ≤ K` is *uniformly `J`-negative* if `∃ c > 0`, `c * ‖x‖ ^ 2 ≤ -Re [x, x]_J`. -/
def IsUniformlyKreinNeg (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  ∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ -RCLike.re (kreinInner J x x)
theorem isUniformlyKreinNeg_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsUniformlyKreinNeg J M =
      (∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ -RCLike.re (kreinInner J x x)) := rfl
@[grind =] theorem isUniformlyKreinNeg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsUniformlyKreinNeg J M ↔
      ∃ c > 0, ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ -RCLike.re (kreinInner J x x) := Iff.rfl

/-- A submodule `M ≤ K` is *maximal uniformly `J`-negative*. -/
def IsMaxUniformlyKreinNeg (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  IsUniformlyKreinNeg J M ∧ ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinNeg J N → N = M
theorem isMaxUniformlyKreinNeg_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsMaxUniformlyKreinNeg J M =
      (IsUniformlyKreinNeg J M ∧
        ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinNeg J N → N = M) := rfl
@[grind =] theorem isMaxUniformlyKreinNeg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsMaxUniformlyKreinNeg J M ↔
      IsUniformlyKreinNeg J M ∧ ∀ N : Submodule 𝕜 K, M ≤ N → IsUniformlyKreinNeg J N → N = M :=
  Iff.rfl

/-- The `J`-orthogonal companion `M^{[⊥]} := {x ∈ K | ∀ y ∈ M, kreinInner J x y = 0}`. -/
def kreinOrthogonal (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Submodule 𝕜 K where
  carrier := {x | ∀ y ∈ M, kreinInner J x y = 0}
  zero_mem' y _ := kreinInner_zero_left J y
  add_mem' hx hy y hyM := by rw [kreinInner_add_left, hx y hyM, hy y hyM, add_zero]
  smul_mem' c x hx y hyM := by rw [kreinInner_smul_left, hx y hyM, mul_zero]
@[simp, grind =] theorem mem_kreinOrthogonal_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} {x : K} :
    x ∈ kreinOrthogonal J M ↔ ∀ y ∈ M, kreinInner J x y = 0 := Iff.rfl

/-- A submodule `M ≤ K` is *`J`-nondegenerate* if `M ⊓ kreinOrthogonal J M = ⊥`. -/
def IsKreinNondegenerate (J : K →L[𝕜] K) (M : Submodule 𝕜 K) : Prop :=
  M ⊓ kreinOrthogonal J M = ⊥
theorem isKreinNondegenerate_def (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    IsKreinNondegenerate J M = (M ⊓ kreinOrthogonal J M = ⊥) := rfl
@[grind =] theorem isKreinNondegenerate_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsKreinNondegenerate J M ↔ M ⊓ kreinOrthogonal J M = ⊥ := Iff.rfl

@[simp] theorem isKreinNonnegSubspace_neg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsKreinNonnegSubspace (-J) M ↔ IsKreinNonposSubspace J M := by
  simp [IsKreinNonnegSubspace, IsKreinNonposSubspace]
@[simp] theorem isUniformlyKreinPos_neg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsUniformlyKreinPos (-J) M ↔ IsUniformlyKreinNeg J M := by
  simp [IsUniformlyKreinPos, IsUniformlyKreinNeg]
@[simp] theorem isMaxUniformlyKreinPos_neg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsMaxUniformlyKreinPos (-J) M ↔ IsMaxUniformlyKreinNeg J M := by
  simp [IsMaxUniformlyKreinPos, IsMaxUniformlyKreinNeg]
@[simp] theorem kreinOrthogonal_neg (J : K →L[𝕜] K) (M : Submodule 𝕜 K) :
    kreinOrthogonal (-J) M = kreinOrthogonal J M := by ext x; simp [mem_kreinOrthogonal_iff]
@[simp] theorem isKreinNondegenerate_neg_iff {J : K →L[𝕜] K} {M : Submodule 𝕜 K} :
    IsKreinNondegenerate (-J) M ↔ IsKreinNondegenerate J M := by simp [IsKreinNondegenerate]

theorem IsUniformlyKreinPos.isKreinNonnegSubspace {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinPos J M) : IsKreinNonnegSubspace J M := by
  obtain ⟨c, hc, hbound⟩ := hM
  exact fun x hx ↦ (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hbound x hx)

theorem IsUniformlyKreinPos.eq_zero_of_kreinInner_self_eq_zero {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinPos J M) {x : K} (hx : x ∈ M) (h0 : kreinInner J x x = 0) : x = 0 := by
  obtain ⟨c, hc, hbound⟩ := hM; have hle := hbound x hx; rw [h0, map_zero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)))

theorem IsUniformlyKreinPos.isKreinNondegenerate {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinPos J M) : IsKreinNondegenerate J M := by
  rw [isKreinNondegenerate_iff, eq_bot_iff]; rintro x ⟨hxM, hxO⟩; rw [Submodule.mem_bot]
  exact hM.eq_zero_of_kreinInner_self_eq_zero hxM (hxO x hxM)

theorem IsUniformlyKreinNeg.isKreinNonposSubspace {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinNeg J M) : IsKreinNonposSubspace J M :=
  isKreinNonnegSubspace_neg_iff.mp (isUniformlyKreinPos_neg_iff.mpr hM).isKreinNonnegSubspace

theorem IsUniformlyKreinNeg.isKreinNondegenerate {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinNeg J M) : IsKreinNondegenerate J M :=
  isKreinNondegenerate_neg_iff.mp (isUniformlyKreinPos_neg_iff.mpr hM).isKreinNondegenerate

theorem IsUniformlyKreinPos.topologicalClosure {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinPos J M) : IsUniformlyKreinPos J M.topologicalClosure := by
  obtain ⟨c, hc, hbound⟩ := hM; refine ⟨c, hc, fun x hx ↦ ?_⟩
  exact (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    (RCLike.continuous_re.comp
      (continuous_inner.comp (J.continuous.prodMk continuous_id)))).closure_subset_iff.mpr hbound hx

theorem IsMaxUniformlyKreinPos.isClosed {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsMaxUniformlyKreinPos J M) : IsClosed (M : Set K) := by
  rw [← hM.2 M.topologicalClosure M.le_topologicalClosure hM.1.topologicalClosure]
  exact M.isClosed_topologicalClosure

theorem IsMaxUniformlyKreinNeg.isClosed {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsMaxUniformlyKreinNeg J M) : IsClosed (M : Set K) :=
  (isMaxUniformlyKreinPos_neg_iff.mpr hM).isClosed

end SubspaceDefs

section SubspaceComplete

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem IsUniformlyKreinPos.isClosed_iff_completeSpace {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (_hM : IsUniformlyKreinPos J M) : IsClosed (M : Set K) ↔ CompleteSpace ↥M :=
  ⟨fun hcl ↦ hcl.completeSpace_coe,
    fun _ ↦ IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp ‹_›)⟩

theorem IsUniformlyKreinNeg.isClosed_iff_completeSpace {J : K →L[𝕜] K} {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinNeg J M) : IsClosed (M : Set K) ↔ CompleteSpace ↥M :=
  (isUniformlyKreinPos_neg_iff.mpr hM).isClosed_iff_completeSpace

private lemma eq_kreinPosProj_of_mem_range {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {y : K} (hy : y ∈ LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)) :
    kreinPosProj J y = y := by obtain ⟨x, rfl⟩ := hy; exact hJ.kreinPosProj_idem x

private lemma kreinNegProj_eq_zero_of_mem_range_pos {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {y : K} (hy : y ∈ LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)) :
    kreinNegProj J y = 0 := by obtain ⟨x, rfl⟩ := hy; exact hJ.kreinNegProj_kreinPosProj x

private lemma eq_kreinNegProj_of_mem_range {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {y : K} (hy : y ∈ LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)) :
    kreinNegProj J y = y := by obtain ⟨x, rfl⟩ := hy; exact hJ.kreinNegProj_idem x

private lemma kreinPosProj_eq_zero_of_mem_range_neg {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {y : K} (hy : y ∈ LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)) :
    kreinPosProj J y = 0 := by obtain ⟨x, rfl⟩ := hy; exact hJ.kreinPosProj_kreinNegProj x

theorem IsFundamentalSymmetry.isUniformlyKreinPos_range_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    IsUniformlyKreinPos J (LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)) := by
  refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  rw [one_mul, hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq,
    eq_kreinPosProj_of_mem_range hJ hy, kreinNegProj_eq_zero_of_mem_range_pos hJ hy, norm_zero]
  ring_nf; exact le_rfl

theorem IsFundamentalSymmetry.isMaxUniformlyKreinPos_range_kreinPosProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    IsMaxUniformlyKreinPos J (LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)) := by
  refine ⟨hJ.isUniformlyKreinPos_range_kreinPosProj,
    fun N hsub hN ↦ le_antisymm (fun y hy ↦ ?_) hsub⟩
  have hy_neg : kreinNegProj J y ∈ N := by
    rw [eq_sub_of_add_eq' (kreinPosProj_add_kreinNegProj_apply J y)]
    exact N.sub_mem hy (hsub ⟨y, rfl⟩)
  have hnonneg := hN.isKreinNonnegSubspace (kreinNegProj J y) hy_neg
  rw [hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq,
    hJ.kreinPosProj_kreinNegProj, hJ.kreinNegProj_idem, norm_zero] at hnonneg
  have hneg0 : kreinNegProj J y = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  refine ⟨y, ?_⟩
  have hsum := kreinPosProj_add_kreinNegProj_apply J y; rwa [hneg0, add_zero] at hsum

theorem IsFundamentalSymmetry.isUniformlyKreinNeg_range_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    IsUniformlyKreinNeg J (LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)) := by
  rw [← isUniformlyKreinPos_neg_iff]
  simpa [kreinPosProj_neg] using hJ.neg.isUniformlyKreinPos_range_kreinPosProj

theorem IsFundamentalSymmetry.isMaxUniformlyKreinNeg_range_kreinNegProj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) :
    IsMaxUniformlyKreinNeg J (LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)) := by
  rw [← isMaxUniformlyKreinPos_neg_iff]
  simpa [kreinPosProj_neg] using hJ.neg.isMaxUniformlyKreinPos_range_kreinPosProj

private lemma isClosed_range_kreinPosProj {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) :
    IsClosed (LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K) : Set K) := by
  have heq : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K) =
      LinearMap.ker (kreinNegProj J : K →ₗ[𝕜] K) := by
    ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, hJ.kreinNegProj_kreinPosProj],
      fun hx ↦ ⟨x, by have h := kreinPosProj_add_kreinNegProj_apply J x; rwa [hx, add_zero] at h⟩⟩
  rw [heq]; exact (kreinNegProj J).isClosed_ker

private lemma angular_op_norm_lt_one {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {M : Submodule 𝕜 K} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ M, c * ‖x‖ ^ 2 ≤ RCLike.re (kreinInner J x x))
    (A : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K) →L[𝕜]
      LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K))
    (hA_rel : ∀ w : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K), (w : K) + (A w : K) ∈ M) :
    ‖A‖ < 1 := by
  have hle : ‖A‖ ≤ √(1 / (1 + c)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    have hcoerc := hbound ((w : K) + (A w : K)) (hA_rel w)
    rw [hJ.norm_sq_eq_norm_kreinPosProj_sq_add_norm_kreinNegProj_sq,
      hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq, map_add, map_add,
      eq_kreinPosProj_of_mem_range hJ w.property,
        kreinPosProj_eq_zero_of_mem_range_neg hJ (A w).property,
      add_zero, kreinNegProj_eq_zero_of_mem_range_pos hJ w.property,
      eq_kreinNegProj_of_mem_range hJ (A w).property, zero_add] at hcoerc
    have hsq : ‖A w‖ ^ 2 ≤ (√(1 / (1 + c)) * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div,
        le_div_iff₀ (by linarith : 0 < 1 + c)]
      change ‖(A w : K)‖ ^ 2 * (1 + c) ≤ ‖(w : K)‖ ^ 2
      nlinarith [sq_nonneg ‖(A w : K)‖, sq_nonneg ‖(w : K)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact hle.trans_lt
    (by rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith)

private lemma exists_angular_op_of_isMaxUniformlyKreinPos {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {M : Submodule 𝕜 K} (hM : IsMaxUniformlyKreinPos J M) :
    ∃ A : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K) →L[𝕜]
      LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K),
      ‖A‖ < 1 ∧
      ∀ w : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K), (w : K) + (A w : K) ∈ M := by
  obtain ⟨c, hc, hbound⟩ := hM.1
  let Kpos := LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)
  let Kneg := LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)
  have hKpos_comp : CompleteSpace ↥Kpos := (isClosed_range_kreinPosProj hJ).completeSpace_coe
  have hKneg_comp : CompleteSpace ↥Kneg := by
    have hcl : IsClosed (Kneg : Set K) := by
      simpa [Kneg, kreinPosProj_neg] using isClosed_range_kreinPosProj hJ.neg
    exact hcl.completeSpace_coe
  have hM_comp : CompleteSpace ↥M := hM.isClosed.completeSpace_coe
  let P : M →L[𝕜] Kpos :=
    ((kreinPosProj J).codRestrict Kpos fun x ↦ ⟨x, rfl⟩).comp M.subtypeL
  have hP_low : ∀ u : M, c * ‖u‖ ^ 2 ≤ ‖P u‖ ^ 2 := fun u ↦ by
    calc c * ‖u‖ ^ 2 ≤ RCLike.re (kreinInner J (u : K) (u : K)) := hbound u u.property
      _ = ‖kreinPosProj J u‖ ^ 2 - ‖kreinNegProj J u‖ ^ 2 :=
        hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq u
      _ ≤ ‖kreinPosProj J u‖ ^ 2 := sub_le_self _ (sq_nonneg _)
      _ = ‖P u‖ ^ 2 := rfl
  let c₀ : ℝ≥0 := ⟨√c, Real.sqrt_nonneg c⟩
  have hP_anti : AntilipschitzWith c₀⁻¹ P := P.antilipschitz_of_bound fun u ↦ by
    rw [NNReal.coe_inv]; refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mpr ?_
    rw [← Real.sqrt_sq (norm_nonneg (P u)), ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (hP_low u)
  have hP_surj : Function.Surjective P := by
    let rngP : Submodule 𝕜 Kpos := LinearMap.range (P : M →ₗ[𝕜] Kpos)
    have hcompP : CompleteSpace ↥rngP :=
      (hP_anti.isClosed_range P.uniformContinuous).completeSpace_coe
    have : rngP.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ rngP hcompP
    by_contra hnsurj
    obtain ⟨y, hy⟩ : ∃ y : Kpos, y ∉ rngP := by
      by_contra hall; push Not at hall; exact hnsurj fun y ↦ hall y
    obtain ⟨u, hu, z₀, hz₀_orth, hy_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := rngP) y
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hy (by simpa [hy_eq, h0] using hu)
    let z : K := (z₀ : K)
    have hz_pos : kreinPosProj J z = z := eq_kreinPosProj_of_mem_range hJ z₀.property
    have hz_neg : kreinNegProj J z = 0 := kreinNegProj_eq_zero_of_mem_range_pos hJ z₀.property
    have hz_orth : ∀ x ∈ M, kreinInner J z x = 0 := fun x hxM ↦ by
      have hinner : ⟪kreinPosProj J x, z⟫_𝕜 = 0 := hz₀_orth (P ⟨x, hxM⟩) ⟨⟨x, hxM⟩, rfl⟩
      have horth2 : ⟪kreinNegProj J x, z⟫_𝕜 = 0 := by
        calc ⟪kreinNegProj J x, z⟫_𝕜
            = ⟪x, kreinNegProj J z⟫_𝕜 :=
                ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
                  hJ.isSelfAdjoint_kreinNegProj x z
          _ = 0 := by rw [hz_neg, inner_zero_right]
      calc kreinInner J z x = ⟪kreinPosProj J x - kreinNegProj J x, z⟫_𝕜 := by
            rw [kreinPosProj_sub_kreinNegProj_apply]; rfl
        _ = 0 := by rw [inner_sub_left, hinner, horth2, sub_zero]
    have hN_pos : IsUniformlyKreinPos J (M ⊔ Submodule.span 𝕜 {z}) := by
      refine ⟨min c 1 / 2, by positivity, fun v hvN ↦ ?_⟩
      rw [Submodule.mem_sup] at hvN; obtain ⟨x, hxM, w, hwz, rfl⟩ := hvN
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hwz
      have horth_xz : kreinInner J x (a • z) = 0 := by
        rw [kreinInner_smul_right, ← hJ.star_kreinInner, hz_orth x hxM, star_zero, mul_zero]
      have hre_z : RCLike.re (kreinInner J (a • z) (a • z)) = ‖a • z‖ ^ 2 := by
        rw [hJ.re_kreinInner_smul_self,
          hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq,
          hz_pos, hz_neg, norm_zero, norm_smul, mul_pow]; ring
      have htri : ‖x + a • z‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖a • z‖ ^ 2) := by
        have h1 : ‖x + a • z‖ ≤ ‖x‖ + ‖a • z‖ := norm_add_le x (a • z)
        nlinarith [sq_nonneg (‖x‖ - ‖a • z‖), norm_nonneg (x + a • z)]
      calc (min c 1 / 2) * ‖x + a • z‖ ^ 2
          ≤ (min c 1 / 2) * (2 * (‖x‖ ^ 2 + ‖a • z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
        _ = min c 1 * ‖x‖ ^ 2 + min c 1 * ‖a • z‖ ^ 2 := by ring
        _ ≤ c * ‖x‖ ^ 2 + 1 * ‖a • z‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg _))
        _ ≤ RCLike.re (kreinInner J (x + a • z) (x + a • z)) := by
            rw [hJ.re_kreinInner_add_self, horth_xz, map_zero, hre_z]; linarith [hbound x hxM]
    have hz_in_M : z ∈ M :=
      (hM.2 _ le_sup_left hN_pos) ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
    exact hz₀_ne (Subtype.ext
      (hM.1.eq_zero_of_kreinInner_self_eq_zero hz_in_M (hz_orth z hz_in_M)))
  let eP : M ≃L[𝕜] Kpos := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hP_anti.injective) (LinearMap.range_eq_top.mpr hP_surj)
  let Q : M →L[𝕜] Kneg :=
    ((kreinNegProj J).codRestrict Kneg fun x ↦ ⟨x, rfl⟩).comp M.subtypeL
  let A : Kpos →L[𝕜] Kneg := Q.comp (eP.symm : Kpos →L[𝕜] M)
  have hA_rel : ∀ w : Kpos, (w : K) + (A w : K) ∈ M := fun w ↦ by
    have hPw : kreinPosProj J (eP.symm w : K) = (w : K) :=
      congrArg Subtype.val (eP.apply_symm_apply w)
    rw [← hPw]
    change kreinPosProj J (eP.symm w : K) + kreinNegProj J (eP.symm w : K) ∈ M
    rw [kreinPosProj_add_kreinNegProj_apply]; exact (eP.symm w).property
  exact ⟨A, angular_op_norm_lt_one hJ hc hbound A hA_rel, hA_rel⟩

theorem IsFundamentalSymmetry.isMaxUniformlyKreinPos_iff_surjective_kreinPosProj
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinPos J M) (_hcl : IsClosed (M : Set K)) :
    IsMaxUniformlyKreinPos J M ↔ ∀ y : K, ∃ x ∈ M, kreinPosProj J x = kreinPosProj J y := by
  refine ⟨fun hmax y ↦ ?_, fun hsurj ↦ ⟨hM, fun N hsub hN ↦ le_antisymm (fun y hyN ↦ ?_) hsub⟩⟩
  · obtain ⟨A, _, hA⟩ := exists_angular_op_of_isMaxUniformlyKreinPos hJ hmax
    let w : LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K) := ⟨kreinPosProj J y, ⟨y, rfl⟩⟩
    refine ⟨(w : K) + (A w : K), hA w, ?_⟩
    rw [map_add, kreinPosProj_eq_zero_of_mem_range_neg hJ (A w).property, add_zero]
    exact hJ.kreinPosProj_idem y
  · obtain ⟨x, hxM, hxeq⟩ := hsurj y
    have hpos0 : kreinPosProj J (y - x) = 0 := by rw [map_sub, hxeq, sub_self]
    have hnonneg := hN.isKreinNonnegSubspace (y - x) (N.sub_mem hyN (hsub hxM))
    rw [hJ.re_kreinInner_self_eq_norm_kreinPosProj_sq_sub_norm_kreinNegProj_sq, hpos0,
      norm_zero] at hnonneg
    have hneg0 : kreinNegProj J (y - x) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hsum := kreinPosProj_add_kreinNegProj_apply J (y - x)
    rw [hpos0, hneg0, add_zero] at hsum
    exact (sub_eq_zero.mp hsum.symm) ▸ hxM

theorem IsFundamentalSymmetry.isMaxUniformlyKreinNeg_iff_surjective_kreinNegProj
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {M : Submodule 𝕜 K}
    (hM : IsUniformlyKreinNeg J M) (hcl : IsClosed (M : Set K)) :
    IsMaxUniformlyKreinNeg J M ↔ ∀ y : K, ∃ x ∈ M, kreinNegProj J x = kreinNegProj J y := by
  rw [← isMaxUniformlyKreinPos_neg_iff]
  simpa [kreinPosProj_neg] using
    hJ.neg.isMaxUniformlyKreinPos_iff_surjective_kreinPosProj
      (isUniformlyKreinPos_neg_iff.mpr hM) hcl

private def submoduleEqEquiv {S₁ S₂ : Submodule 𝕜 K} (h : S₁ = S₂) : S₁ ≃L[𝕜] S₂ where
  toLinearEquiv := LinearEquiv.ofEq S₁ S₂ h
  continuous_toFun := continuous_induced_rng.mpr continuous_subtypeVal
  continuous_invFun := continuous_induced_rng.mpr continuous_subtypeVal

theorem IsFundamentalSymmetry.sup_eq_top_of_isMaxUniformlyKreinPos_isMaxUniformlyKreinNeg
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {Mpos Mneg : Submodule 𝕜 K}
    (hMpos : IsMaxUniformlyKreinPos J Mpos) (hMneg : IsMaxUniformlyKreinNeg J Mneg) :
    Mpos ⊔ Mneg = ⊤ := by
  obtain ⟨Apos, hApos_lt, hApos_mem⟩ := exists_angular_op_of_isMaxUniformlyKreinPos hJ hMpos
  obtain ⟨Aneg', hAneg_lt, hAneg_mem'⟩ :=
    exists_angular_op_of_isMaxUniformlyKreinPos hJ.neg (isMaxUniformlyKreinPos_neg_iff.mpr hMneg)
  let Kpos := LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K)
  let Kneg := LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)
  have hKpos_neg : LinearMap.range (kreinPosProj (-J) : K →ₗ[𝕜] K) = Kneg := by simp [Kneg]
  have hKneg_neg : LinearMap.range (kreinNegProj (-J) : K →ₗ[𝕜] K) = Kpos := by simp [Kpos]
  let e1 : Kneg ≃L[𝕜] LinearMap.range (kreinPosProj (-J) : K →ₗ[𝕜] K) :=
    submoduleEqEquiv hKpos_neg.symm
  let e2 : LinearMap.range (kreinNegProj (-J) : K →ₗ[𝕜] K) ≃L[𝕜] Kpos :=
    submoduleEqEquiv hKneg_neg
  let Aneg : Kneg →L[𝕜] Kpos :=
    (e2 : LinearMap.range (kreinNegProj (-J) : K →ₗ[𝕜] K) →L[𝕜] Kpos).comp
      (Aneg'.comp (e1 : Kneg →L[𝕜] LinearMap.range (kreinPosProj (-J) : K →ₗ[𝕜] K)))
  have hAneg_norm : ‖Aneg‖ ≤ ‖Aneg'‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun u ↦ (Aneg'.le_opNorm (e1 u)).trans_eq rfl
  have hKneg_comp : CompleteSpace ↥Kneg := by
    have hcl : IsClosed (Kneg : Set K) := by
      simpa [Kneg, kreinPosProj_neg] using isClosed_range_kreinPosProj hJ.neg
    exact hcl.completeSpace_coe
  let T : Kneg →L[𝕜] Kneg := Apos.comp Aneg
  have hT_lt : ‖T‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le Apos Aneg).trans_lt (by
      calc ‖Apos‖ * ‖Aneg‖ ≤ 1 * ‖Aneg'‖ :=
            mul_le_mul hApos_lt.le hAneg_norm (norm_nonneg _) zero_le_one
        _ < 1 := by linarith)
  obtain ⟨uUnit, huUnit⟩ := isUnit_one_sub_of_norm_lt_one hT_lt
  have huUnit_spec : (1 - T) * (↑uUnit⁻¹ : Kneg →L[𝕜] Kneg) = 1 := huUnit ▸ uUnit.mul_inv
  rw [eq_top_iff]; intro x _
  let xPos : Kpos := ⟨kreinPosProj J x, ⟨x, rfl⟩⟩
  let xNeg : Kneg := ⟨kreinNegProj J x, ⟨x, rfl⟩⟩
  let u : Kneg := (↑uUnit⁻¹ : Kneg →L[𝕜] Kneg) (xNeg - Apos xPos)
  let w : Kpos := xPos - Aneg u
  have hu_eq : u - Apos (Aneg u) = xNeg - Apos xPos := by
    simpa [T, u, sub_apply] using DFunLike.congr_fun huUnit_spec (xNeg - Apos xPos)
  have hAw_u : Apos w + u = xNeg := by
    calc Apos w + u = (u - Apos (Aneg u)) + Apos xPos := by simp only [w, map_sub]; abel
      _ = (xNeg - Apos xPos) + Apos xPos := by rw [hu_eq]
      _ = xNeg := sub_add_cancel xNeg (Apos xPos)
  have hsum_vec : ((w : K) + (Apos w : K)) + ((u : K) + (Aneg u : K)) = x := by
    have h1 : (w : K) + (Aneg u : K) = kreinPosProj J x :=
      congrArg Subtype.val (sub_add_cancel xPos (Aneg u))
    have h2 : (Apos w : K) + (u : K) = kreinNegProj J x := congrArg Subtype.val hAw_u
    calc ((w : K) + (Apos w : K)) + ((u : K) + (Aneg u : K))
        = ((w : K) + (Aneg u : K)) + ((Apos w : K) + (u : K)) := by abel
      _ = x := by rw [h1, h2, kreinPosProj_add_kreinNegProj_apply]
  rw [← hsum_vec]
  refine Submodule.add_mem_sup (hApos_mem w) ?_
  simpa [Aneg, e1, e2, submoduleEqEquiv] using hAneg_mem' (e1 u)

end SubspaceComplete

/-! ### Krein frames, Krein frame operator, and $J$-frames -/

section KreinFrameDefs

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- An indexed family `z : ι → K` is an `(α, β)`-*Krein frame* for `(K, J)`. -/
def IsKreinFrame (J : K →L[𝕜] K) (z : ι → K) (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧ ∀ x : K, Summable (fun i ↦ ‖kreinInner J x (z i)‖ ^ 2) ∧
    α * ‖x‖ ^ 2 ≤ (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ∧
    (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ≤ β * ‖x‖ ^ 2

theorem isKreinFrame_def (J : K →L[𝕜] K) (z : ι → K) (α β : ℝ) :
    IsKreinFrame J z α β =
      (0 < α ∧ α ≤ β ∧ ∀ x : K, Summable (fun i ↦ ‖kreinInner J x (z i)‖ ^ 2) ∧
        α * ‖x‖ ^ 2 ≤ (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ∧
        (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ≤ β * ‖x‖ ^ 2) := rfl
@[simp, grind =] theorem isKreinFrame_iff {J : K →L[𝕜] K} {z : ι → K} {α β : ℝ} :
    IsKreinFrame J z α β ↔
      0 < α ∧ α ≤ β ∧ ∀ x : K, Summable (fun i ↦ ‖kreinInner J x (z i)‖ ^ 2) ∧
        α * ‖x‖ ^ 2 ≤ (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ∧
        (∑' i, ‖kreinInner J x (z i)‖ ^ 2) ≤ β * ‖x‖ ^ 2 := Iff.rfl

/-- Indices `i : ι` where `0 ≤ RCLike.re (kreinInner J (z i) (z i))`. -/
def kreinPosSet (J : K →L[𝕜] K) (z : ι → K) : Set ι :=
  {i | 0 ≤ RCLike.re (kreinInner J (z i) (z i))}
theorem kreinPosSet_def (J : K →L[𝕜] K) (z : ι → K) :
    kreinPosSet J z = {i | 0 ≤ RCLike.re (kreinInner J (z i) (z i))} := rfl
@[simp, grind =] theorem mem_kreinPosSet_iff {J : K →L[𝕜] K} {z : ι → K} {i : ι} :
    i ∈ kreinPosSet J z ↔ 0 ≤ RCLike.re (kreinInner J (z i) (z i)) := Iff.rfl

/-- Indices `i : ι` where `RCLike.re (kreinInner J (z i) (z i)) < 0`. -/
def kreinNegSet (J : K →L[𝕜] K) (z : ι → K) : Set ι :=
  {i | RCLike.re (kreinInner J (z i) (z i)) < 0}
theorem kreinNegSet_def (J : K →L[𝕜] K) (z : ι → K) :
    kreinNegSet J z = {i | RCLike.re (kreinInner J (z i) (z i)) < 0} := rfl
@[simp, grind =] theorem mem_kreinNegSet_iff {J : K →L[𝕜] K} {z : ι → K} {i : ι} :
    i ∈ kreinNegSet J z ↔ RCLike.re (kreinInner J (z i) (z i)) < 0 := Iff.rfl
@[simp] theorem compl_kreinPosSet (J : K →L[𝕜] K) (z : ι → K) :
    (kreinPosSet J z)ᶜ = kreinNegSet J z := by ext i; simp
@[simp] theorem compl_kreinNegSet (J : K →L[𝕜] K) (z : ι → K) :
    (kreinNegSet J z)ᶜ = kreinPosSet J z := by ext i; simp
theorem disjoint_kreinPosSet_kreinNegSet (J : K →L[𝕜] K) (z : ι → K) :
    Disjoint (kreinPosSet J z) (kreinNegSet J z) := by
  rw [← compl_kreinPosSet]; exact disjoint_compl_right
theorem kreinPosSet_union_kreinNegSet (J : K →L[𝕜] K) (z : ι → K) :
    kreinPosSet J z ∪ kreinNegSet J z = Set.univ := by
  rw [← compl_kreinPosSet]; exact Set.union_compl_self _

end KreinFrameDefs

section LpIndicator

variable (𝕜 : Type*) {ι : Type*} [RCLike 𝕜]

/-- Bounded coordinate-indicator projection `ℓ²(ι, 𝕜) →L[𝕜] ℓ²(ι, 𝕜)` onto `S : Set ι`. -/
def lpIndicatorProj (S : Set ι) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  have hmem : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
      Memℓp (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ((c : ι → 𝕜) i) 0) 2 := fun c ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
    refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by split_ifs <;> simp) hsum_c
  ({ toFun := fun c ↦ ⟨fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) ((c : ι → 𝕜) i) 0, hmem c⟩
     map_add' := fun c₁ c₂ ↦ by
       ext i; change @ite _ (i ∈ S) (Classical.propDecidable _) ((c₁ + c₂ : lp _ 2) i) 0 =
         @ite _ (i ∈ S) (Classical.propDecidable _) (c₁ i) 0 +
           @ite _ (i ∈ S) (Classical.propDecidable _) (c₂ i) 0
       simp only [FunLike.coe_add, Pi.add_apply]; split_ifs <;> simp
     map_smul' := fun a c ↦ by
       ext i; change @ite _ (i ∈ S) (Classical.propDecidable _) ((a • c : lp _ 2) i) 0 =
         a • @ite _ (i ∈ S) (Classical.propDecidable _) (c i) 0
       simp only [FunLike.coe_smul, Pi.smul_apply]; split_ifs <;> simp } :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2).mkContinuous 1 fun c ↦ by
    rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg c) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
    have htsum_c : (∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2) = ‖c‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    rw [← htsum_c]
    have hpt : ∀ i : ι,
        ‖(@ite _ (i ∈ S) (Classical.propDecidable _) ((c : ι → 𝕜) i) 0)‖ ^ 2 ≤
          ‖(c : ι → 𝕜) i‖ ^ 2 := fun i ↦ by split_ifs <;> simp
    exact Summable.tsum_le_tsum hpt
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum_c) hsum_c

@[simp] theorem lpIndicatorProj_apply_of_mem {S : Set ι}
    (c : lp (fun _ : ι ↦ 𝕜) 2) {i : ι} (hi : i ∈ S) :
    (lpIndicatorProj 𝕜 S c : ι → 𝕜) i = c i :=
  (@ite_eq_left_iff _ (i ∈ S) (Classical.propDecidable _) (c i) 0).mpr fun h ↦ absurd hi h

@[simp] theorem lpIndicatorProj_apply_of_notMem {S : Set ι}
    (c : lp (fun _ : ι ↦ 𝕜) 2) {i : ι} (hi : i ∉ S) :
    (lpIndicatorProj 𝕜 S c : ι → 𝕜) i = 0 :=
  (@ite_eq_right_iff _ (i ∈ S) (Classical.propDecidable _) (c i) 0).mpr fun h ↦ absurd h hi

@[simp] theorem lpIndicatorProj_single_of_mem [DecidableEq ι]
    {S : Set ι} {i : ι} (hi : i ∈ S) (a : 𝕜) :
    lpIndicatorProj 𝕜 S (lp.single 2 i a) = lp.single 2 i a := by
  ext j; by_cases hj : j ∈ S
  · simp [hj]
  · have hij : j ≠ i := fun h ↦ hj (h ▸ hi); simp [hj, lp.single_apply, hij]

@[simp] theorem lpIndicatorProj_single_of_notMem [DecidableEq ι]
    {S : Set ι} {i : ι} (hi : i ∉ S) (a : 𝕜) :
    lpIndicatorProj 𝕜 S (lp.single 2 i a) = 0 := by
  ext j; by_cases hj : j ∈ S
  · have hij : j ≠ i := fun h ↦ hi (h ▸ hj); simp [hj, lp.single_apply, hij]
  · simp [hj]

@[simp] theorem lpIndicatorProj_comp_self (S : Set ι) :
    (lpIndicatorProj 𝕜 S).comp (lpIndicatorProj 𝕜 S) = lpIndicatorProj 𝕜 S := by
  ext c i; by_cases hi : i ∈ S <;> simp [hi]

@[simp] theorem lpIndicatorProj_add_compl (S : Set ι) :
    lpIndicatorProj 𝕜 S + lpIndicatorProj 𝕜 Sᶜ =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
  ext c i; by_cases hi : i ∈ S <;> simp [hi]

theorem norm_lpIndicatorProj_le (S : Set ι) : ‖lpIndicatorProj 𝕜 S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg c) ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2]; simp_rw [Real.rpow_two]
    have hsum_c : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
    have htsum_c : (∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2) = ‖c‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    rw [← htsum_c]
    have hpt : ∀ i : ι,
        ‖(lpIndicatorProj 𝕜 S c : ι → 𝕜) i‖ ^ 2 ≤ ‖(c : ι → 𝕜) i‖ ^ 2 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi]
    exact Summable.tsum_le_tsum hpt
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum_c) hsum_c

end LpIndicator

section KreinAndJFrames

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem IsFundamentalSymmetry.isKreinFrame_iff_isHilbertFrame {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} :
    IsKreinFrame J z α β ↔ IsHilbertFrame 𝕜 z α β := by
  have hnorm : ∀ (x : K) (i : ι), ‖kreinInner J x (z i)‖ ^ 2 = ‖⟪z i, J x⟫_𝕜‖ ^ 2 := fun x i ↦ by
    rw [kreinInner_apply, hJ.inner_left]
  simp only [isKreinFrame_iff, isHilbertFrame_iff, hnorm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ by simpa [hJ.involutive, hJ.norm_map] using h (J x),
      fun h x ↦ by simpa [hJ.norm_map] using h (J x)⟩

theorem IsFundamentalSymmetry.isKreinFrame_iff_isKreinFrame_map_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} :
    IsKreinFrame J z α β ↔ IsKreinFrame J (fun i ↦ J (z i)) α β := by
  rw [hJ.isKreinFrame_iff_isHilbertFrame, hJ.isKreinFrame_iff_isHilbertFrame]
  exact (isHilbertFrame_map_linearIsometryEquiv_iff (v := z) hJ.toLinearIsometryEquiv).symm

theorem IsFundamentalSymmetry.isKreinFrame_iff_isHilbertFrame_map_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} :
    IsKreinFrame J z α β ↔ IsHilbertFrame 𝕜 (fun i ↦ J (z i)) α β := by
  rw [hJ.isKreinFrame_iff_isHilbertFrame]
  exact (isHilbertFrame_map_linearIsometryEquiv_iff (v := z) hJ.toLinearIsometryEquiv).symm

theorem IsKreinFrame.isBesselFamily {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) : IsBesselFamily 𝕜 z β :=
  ((hJ.isKreinFrame_iff_isHilbertFrame).mp hf).isBesselFamily

/-- Bounded linear Krein frame operator `S_{J,z} := S_z ∘ J : K →L[𝕜] K` of a Bessel family `z`. -/
def IsBesselFamily.kreinFrameCLM (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) : K →L[𝕜] K := hz.frameCLM.comp J

theorem IsBesselFamily.kreinFrameCLM_def (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) : hz.kreinFrameCLM J = hz.frameCLM.comp J := rfl
@[simp, grind =] theorem IsBesselFamily.kreinFrameCLM_apply (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) (x : K) : hz.kreinFrameCLM J x = hz.frameCLM (J x) := rfl

theorem IsFundamentalSymmetry.hasSum_kreinFrameCLM {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) (x : K) :
    HasSum (fun i ↦ kreinInner J x (z i) • z i) (hz.kreinFrameCLM J x) := by
  have hcoord : ∀ i : ι, (hz.analysisCLM (J x) : ι → 𝕜) i = kreinInner J x (z i) := fun i ↦ by
    rw [hz.analysisCLM_apply, kreinInner_apply, hJ.inner_left]
  simpa only [hcoord, IsBesselFamily.kreinFrameCLM_apply, IsBesselFamily.frameCLM_apply] using
    hz.hasSum_synthesisCLM (hz.analysisCLM (J x))

theorem IsFundamentalSymmetry.kreinFrameCLM_apply_eq_tsum {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) (x : K) :
    hz.kreinFrameCLM J x = ∑' i, kreinInner J x (z i) • z i :=
  (hJ.hasSum_kreinFrameCLM hz x).tsum_eq.symm

theorem IsFundamentalSymmetry.kreinAdjoint_kreinFrameCLM {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) :
    kreinAdjoint J (hz.kreinFrameCLM J) = hz.kreinFrameCLM J := by
  rw [kreinAdjoint_def, IsBesselFamily.kreinFrameCLM_def, ContinuousLinearMap.adjoint_comp,
    hJ.1.adjoint_eq, hz.isSelfAdjoint_frameCLM.adjoint_eq]
  ext x; simp [hJ.involutive]

theorem IsFundamentalSymmetry.kreinInner_kreinFrameCLM_self {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) (x : K) :
    kreinInner J (hz.kreinFrameCLM J x) x = ((∑' i, ‖kreinInner J x (z i)‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : kreinInner J (hz.kreinFrameCLM J x) x = starRingEnd 𝕜 ⟪hz.frameCLM (J x), J x⟫_𝕜 := by
    rw [IsBesselFamily.kreinFrameCLM_apply, kreinInner_apply, inner_conj_symm]
  have hnorm : ∀ i : ι, ‖⟪z i, J x⟫_𝕜‖ ^ 2 = ‖kreinInner J x (z i)‖ ^ 2 := fun i ↦ by
    rw [kreinInner_apply, hJ.inner_left]
  rw [h1, hz.inner_frameCLM_self]; simp only [hnorm, RCLike.conj_ofReal]

theorem IsFundamentalSymmetry.norm_kreinFrameCLM_le {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) :
    ‖hz.kreinFrameCLM J‖ ≤ B := by
  calc ‖hz.kreinFrameCLM J‖ ≤ ‖hz.frameCLM‖ * ‖J‖ :=
        ContinuousLinearMap.opNorm_comp_le hz.frameCLM J
    _ ≤ B * 1 := mul_le_mul hz.norm_frameCLM_le hJ.opNorm_le (norm_nonneg _) hz.nonneg
    _ = B := mul_one B

/-- Topological linear isomorphism `K ≃L[𝕜] K` induced by an `(α, β)`-Krein frame `z`. -/
def IsKreinFrame.kreinFrameEquiv {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) : K ≃L[𝕜] K :=
  hJ.toLinearIsometryEquiv.toContinuousLinearEquiv.trans
    ((hJ.isKreinFrame_iff_isHilbertFrame.mp hf).frameEquiv)

@[simp] theorem IsKreinFrame.coe_kreinFrameEquiv {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) :
    (hf.kreinFrameEquiv hJ : K →L[𝕜] K) = (hf.isBesselFamily hJ).kreinFrameCLM J := by
  ext x; simp [IsKreinFrame.kreinFrameEquiv, IsHilbertFrame.frameEquiv_apply]

@[simp] theorem IsKreinFrame.kreinFrameEquiv_apply {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (x : K) :
    hf.kreinFrameEquiv hJ x = (hf.isBesselFamily hJ).kreinFrameCLM J x := by
  simp [IsKreinFrame.kreinFrameEquiv, IsHilbertFrame.frameEquiv_apply]

theorem IsKreinFrame.norm_kreinFrameEquiv_le {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) :
    ‖(hf.kreinFrameEquiv hJ : K →L[𝕜] K)‖ ≤ β := by
  rw [hf.coe_kreinFrameEquiv]; exact hJ.norm_kreinFrameCLM_le (hf.isBesselFamily hJ)

theorem IsKreinFrame.norm_kreinFrameEquiv_symm_le {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) :
    ‖((hf.kreinFrameEquiv hJ).symm : K →L[𝕜] K)‖ ≤ α⁻¹ := by
  let hfh := hJ.isKreinFrame_iff_isHilbertFrame.mp hf
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hf.1.le) fun x ↦ ?_
  have hsymm : (hf.kreinFrameEquiv hJ).symm x = J (hfh.frameEquiv.symm x) := rfl
  change ‖(hf.kreinFrameEquiv hJ).symm x‖ ≤ α⁻¹ * ‖x‖
  rw [hsymm, hJ.norm_map]
  exact (hfh.frameEquiv.symm : K →L[𝕜] K).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right hfh.norm_frameEquiv_symm_le (norm_nonneg x))

theorem IsKreinFrame.kreinInner_kreinFrameEquiv_symm_left {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (x y : K) :
    kreinInner J ((hf.kreinFrameEquiv hJ).symm x) y =
      kreinInner J x ((hf.kreinFrameEquiv hJ).symm y) := by
  let e := hf.kreinFrameEquiv hJ
  have hx : (hf.isBesselFamily hJ).kreinFrameCLM J (e.symm x) = x := by
    rw [← hf.kreinFrameEquiv_apply hJ]; exact e.apply_symm_apply x
  have hy : (hf.isBesselFamily hJ).kreinFrameCLM J (e.symm y) = y := by
    rw [← hf.kreinFrameEquiv_apply hJ]; exact e.apply_symm_apply y
  calc kreinInner J (e.symm x) y
      = kreinInner J (e.symm x) ((hf.isBesselFamily hJ).kreinFrameCLM J (e.symm y)) := by rw [hy]
    _ = kreinInner J (kreinAdjoint J ((hf.isBesselFamily hJ).kreinFrameCLM J) (e.symm x))
          (e.symm y) := hJ.kreinInner_map_right _ _ _
    _ = kreinInner J x (e.symm y) := by rw [hJ.kreinAdjoint_kreinFrameCLM, hx]

theorem IsKreinFrame.hasSum_kreinFrameEquiv_symm_right {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (x : K) :
    HasSum (fun i ↦ kreinInner J x ((hf.kreinFrameEquiv hJ).symm (z i)) • z i) x := by
  have hcoord : ∀ i : ι,
      kreinInner J x ((hf.kreinFrameEquiv hJ).symm (z i)) =
        kreinInner J ((hf.kreinFrameEquiv hJ).symm x) (z i) := fun i ↦
    (hf.kreinInner_kreinFrameEquiv_symm_left hJ x (z i)).symm
  simp_rw [hcoord]
  have hs := hJ.hasSum_kreinFrameCLM (hf.isBesselFamily hJ) ((hf.kreinFrameEquiv hJ).symm x)
  rwa [← hf.kreinFrameEquiv_apply hJ, (hf.kreinFrameEquiv hJ).apply_symm_apply] at hs

theorem IsKreinFrame.hasSum_kreinFrameEquiv_symm_left {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β) (x : K) :
    HasSum (fun i ↦ kreinInner J x (z i) • (hf.kreinFrameEquiv hJ).symm (z i)) x := by
  have hs := ((hf.kreinFrameEquiv hJ).symm.toContinuousLinearMap.hasSum
    (hJ.hasSum_kreinFrameCLM (hf.isBesselFamily hJ) x))
  have h1 : ∀ i : ι,
      ((hf.kreinFrameEquiv hJ).symm.toContinuousLinearMap) (kreinInner J x (z i) • z i) =
        kreinInner J x (z i) • (hf.kreinFrameEquiv hJ).symm (z i) := fun i ↦ map_smul _ _ _
  have h2 : ((hf.kreinFrameEquiv hJ).symm.toContinuousLinearMap)
      ((hf.isBesselFamily hJ).kreinFrameCLM J x) = x := by
    change (hf.kreinFrameEquiv hJ).symm ((hf.isBesselFamily hJ).kreinFrameCLM J x) = x
    rw [← hf.kreinFrameEquiv_apply hJ]; exact (hf.kreinFrameEquiv hJ).symm_apply_apply x
  simpa only [h1, h2] using hs

/-- An indexed family `z : ι → K` is a *`J`-frame* for `(K, J)`. -/
def IsJFrame (J : K →L[𝕜] K) (z : ι → K) : Prop :=
  ∃ (B : ℝ) (hz : IsBesselFamily 𝕜 z B),
    IsMaxUniformlyKreinPos J
      (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) ∧
    IsMaxUniformlyKreinNeg J
      (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K))

theorem isJFrame_def (J : K →L[𝕜] K) (z : ι → K) :
    IsJFrame J z =
      (∃ (B : ℝ) (hz : IsBesselFamily 𝕜 z B),
        IsMaxUniformlyKreinPos J
          (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
            lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) ∧
        IsMaxUniformlyKreinNeg J
          (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
            lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K))) := rfl

@[simp, grind =] theorem isJFrame_iff {J : K →L[𝕜] K} {z : ι → K} :
    IsJFrame J z ↔
      ∃ (B : ℝ) (hz : IsBesselFamily 𝕜 z B),
        IsMaxUniformlyKreinPos J
          (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
            lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) ∧
        IsMaxUniformlyKreinNeg J
          (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
            lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) := Iff.rfl

theorem IsJFrame.isBesselFamily {J : K →L[𝕜] K} {z : ι → K} (hf : IsJFrame J z) :
    ∃ B : ℝ, IsBesselFamily 𝕜 z B := ⟨hf.choose, hf.choose_spec.1⟩

private lemma synthesisCLM_congr_bessel {z : ι → K} {B₁ B₂ : ℝ}
    (hz₁ : IsBesselFamily 𝕜 z B₁) (hz₂ : IsBesselFamily 𝕜 z B₂) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hz₁.synthesisCLM c = hz₂.synthesisCLM c :=
  (hz₁.hasSum_synthesisCLM c).unique (hz₂.hasSum_synthesisCLM c)

theorem IsJFrame.isMaxUniformlyKreinPos_of_isBesselFamily {J : K →L[𝕜] K} {z : ι → K}
    (hf : IsJFrame J z) {B : ℝ} (hz : IsBesselFamily 𝕜 z B) :
    IsMaxUniformlyKreinPos J
      (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) := by
  obtain ⟨B₀, hz₀, hpos, _⟩ := hf
  have hrng :
      LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) =
      LinearMap.range ((hz₀.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) := by
    ext x; simp [synthesisCLM_congr_bessel hz hz₀]
  rwa [hrng]

theorem IsJFrame.isMaxUniformlyKreinNeg_of_isBesselFamily {J : K →L[𝕜] K} {z : ι → K}
    (hf : IsJFrame J z) {B : ℝ} (hz : IsBesselFamily 𝕜 z B) :
    IsMaxUniformlyKreinNeg J
      (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)) := by
  obtain ⟨B₀, hz₀, _, hneg⟩ := hf
  have hrng :
      LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) =
      LinearMap.range ((hz₀.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) := by
    ext x; simp [synthesisCLM_congr_bessel hz hz₀]
  rwa [hrng]

private lemma surjective_adjoint_bounded_below {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (U : E →L[𝕜] K) (hsurj : Function.Surjective U) :
    ∃ α > 0, ∀ x : K, α * ‖x‖ ^ 2 ≤ ‖U.adjoint x‖ ^ 2 := by
  let kerU : Submodule 𝕜 E := LinearMap.ker (U : E →ₗ[𝕜] K)
  have hcomp_ker : CompleteSpace ↥kerU := U.isClosed_ker.completeSpace_coe
  have : kerU.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ kerU hcomp_ker
  let U₀ : kerUᗮ →L[𝕜] K := U.comp kerUᗮ.subtypeL
  have hU₀_inj : Function.Injective U₀ := by
    change Function.Injective (U₀ : kerUᗮ →ₗ[𝕜] K)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc_ker
    rw [LinearMap.mem_ker] at hc_ker
    have hmem : (c : E) ∈ kerU ⊓ kerUᗮ := ⟨hc_ker, c.property⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext ((Submodule.mem_bot 𝕜).mp hmem))
  have hU₀_surj : Function.Surjective U₀ := fun x ↦ by
    obtain ⟨c, rfl⟩ := hsurj x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := kerU) c
    refine ⟨⟨z, hz⟩, ?_⟩
    change U z = U (y + z)
    rw [map_add, show U y = 0 from hy, zero_add]
  let eU : kerUᗮ ≃L[𝕜] K := ContinuousLinearEquiv.ofBijective U₀
    (LinearMap.ker_eq_bot.mpr hU₀_inj) (LinearMap.range_eq_top.mpr hU₀_surj)
  let C : ℝ := ‖(eU.symm : K →L[𝕜] kerUᗮ)‖ + 1
  have hC_pos : 0 < C := by positivity [norm_nonneg (eU.symm : K →L[𝕜] kerUᗮ)]
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC_pos), fun x ↦ ?_⟩
  let c : E := (eU.symm x : E)
  have hc_le : ‖c‖ ≤ C * ‖x‖ :=
    ((eU.symm : K →L[𝕜] kerUᗮ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  have hsq1 : ‖x‖ ^ 2 ≤ ‖c‖ * ‖U.adjoint x‖ := by
    calc ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq x).symm
      _ = RCLike.re ⟪U c, x⟫_𝕜 := by rw [show U c = x from eU.apply_symm_apply x]
      _ = RCLike.re ⟪c, U.adjoint x⟫_𝕜 := by rw [U.adjoint_inner_right]
      _ ≤ ‖c‖ * ‖U.adjoint x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx0 : x = 0
  · simp [hx0]
  have hlin : ‖x‖ ≤ C * ‖U.adjoint x‖ := by
    have h1 : ‖x‖ * ‖x‖ ≤ ‖x‖ * (C * ‖U.adjoint x‖) := by
      have := hsq1.trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)); linarith [sq ‖x‖]
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hx0)
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hC_pos)).mpr
    ((pow_le_pow_left₀ (norm_nonneg x) hlin 2).trans_eq (mul_pow _ _ 2))

/-- **Fundamental theorem of `$J$-frames`**: every `$J$-frame` on `(K, J)` is a Krein frame (and
equivalently a Hilbert frame) on `K`. -/
theorem IsFundamentalSymmetry.exists_isKreinFrame_of_isJFrame {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} (hf : IsJFrame J z) :
    ∃ α β : ℝ, IsKreinFrame J z α β := by
  obtain ⟨B, hz, hpos, hneg⟩ := hf
  have hsup := hJ.sup_eq_top_of_isMaxUniformlyKreinPos_isMaxUniformlyKreinNeg hpos hneg
  have hsurj : Function.Surjective hz.synthesisCLM := by
    have htop : LinearMap.range (hz.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) = ⊤ := by
      rw [eq_top_iff, ← hsup]
      refine sup_le ?_ ?_
      · rintro _ ⟨c, rfl⟩; exact ⟨lpIndicatorProj 𝕜 (kreinPosSet J z) c, rfl⟩
      · rintro _ ⟨c, rfl⟩; exact ⟨lpIndicatorProj 𝕜 (kreinNegSet J z) c, rfl⟩
    intro x; exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  obtain ⟨α, hα_pos, hlow⟩ := surjective_adjoint_bounded_below hz.synthesisCLM hsurj
  rw [hz.adjoint_synthesisCLM] at hlow
  let β : ℝ := max B α
  have hzβ := hz.mono (le_max_left B α)
  refine ⟨α, β, (hJ.isKreinFrame_iff_isHilbertFrame).mpr ?_⟩
  rw [isHilbertFrame_iff]
  exact ⟨hα_pos, le_max_right B α, fun x ↦
    ⟨hzβ.summable x, by rw [← hz.norm_analysisCLM_apply_sq]; exact hlow x, hzβ.tsum_le x⟩⟩

private lemma range_synthesisCLM_indicator_le_ker {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) (S : Set ι) (P : K →L[𝕜] K)
    (hmem : ∀ i ∈ S, P (z i) = 0) :
    LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) ≤ LinearMap.ker (P : K →ₗ[𝕜] K) := by
  rintro _ ⟨c, rfl⟩
  have hs := (hz.hasSum_synthesisCLM (lpIndicatorProj 𝕜 S c)).map P P.continuous
  have hterm : ∀ i : ι, P ((lpIndicatorProj 𝕜 S c : ι → 𝕜) i • z i) = 0 := fun i ↦ by
    by_cases hi : i ∈ S
    · rw [map_smul, hmem i hi, smul_zero]
    · rw [lpIndicatorProj_apply_of_notMem 𝕜 c hi, zero_smul, map_zero]
  simp only [Function.comp_def, hterm] at hs
  exact hs.unique hasSum_zero

private lemma range_indicator_eq_range_proj {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) {S : Set ι} {P Q : K →L[𝕜] K}
    (hPQ_add : ∀ x : K, P x + Q x = x) (hPP : ∀ x : K, P (P x) = P x)
    (hPQ : ∀ x : K, P (Q x) = 0) (hQP : ∀ x : K, Q (P x) = 0)
    (hS_mem : ∀ i ∈ S, z i ∈ LinearMap.range (P : K →ₗ[𝕜] K))
    (hSc_mem : ∀ i ∈ Sᶜ, z i ∈ LinearMap.range (Q : K →ₗ[𝕜] K))
    (hspan : ∀ x : K, ∃ u ∈ LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K),
      ∃ v ∈ LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 Sᶜ)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K), u + v = x) :
    LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) = LinearMap.range (P : K →ₗ[𝕜] K) := by
  have hle : LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) ≤ LinearMap.range (P : K →ₗ[𝕜] K) := by
    have hk := range_synthesisCLM_indicator_le_ker hz S Q fun i hi ↦ by
      obtain ⟨x, hx⟩ := hS_mem i hi; rw [← hx]; exact hQP x
    intro x hx; have hQx : Q x = 0 := hk hx
    refine ⟨x, ?_⟩; change P x = x; have h := hPQ_add x; rwa [hQx, add_zero] at h
  have hle_c : LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 Sᶜ)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) ≤ LinearMap.range (Q : K →ₗ[𝕜] K) := by
    have hk := range_synthesisCLM_indicator_le_ker hz Sᶜ P fun i hi ↦ by
      obtain ⟨x, hx⟩ := hSc_mem i hi; rw [← hx]; exact hPQ x
    intro x hx; have hPx : P x = 0 := hk hx
    refine ⟨x, ?_⟩; change Q x = x; have h := hPQ_add x; rwa [hPx, zero_add] at h
  refine le_antisymm hle fun y hyP ↦ ?_
  obtain ⟨u, huM, v, hvM, huv⟩ := hspan y
  obtain ⟨w, hw⟩ := hyP; obtain ⟨w', hw'⟩ := hle huM; obtain ⟨z', hz'⟩ := hle_c hvM
  change P w = y at hw; change P w' = u at hw'; change Q z' = v at hz'
  rw [← hw', ← hz'] at huv
  have h1 := congrArg P huv
  rw [map_add, hPP, hPQ, add_zero, hw', ← hw, hPP, hw] at h1
  exact h1 ▸ huM

theorem IsFundamentalSymmetry.isJFrame_of_isKreinFrame_of_mem_range_proj {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ} (hf : IsKreinFrame J z α β)
    (hpos_mem : ∀ i ∈ kreinPosSet J z, z i ∈ LinearMap.range (kreinPosProj J : K →ₗ[𝕜] K))
    (hneg_mem : ∀ i ∈ kreinNegSet J z, z i ∈ LinearMap.range (kreinNegProj J : K →ₗ[𝕜] K)) :
    IsJFrame J z := by
  let hz := hf.isBesselFamily hJ
  have hfh := hJ.isKreinFrame_iff_isHilbertFrame.mp hf
  have hspan : ∀ S : Set ι, ∀ x : K,
      ∃ u ∈ LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K),
      ∃ v ∈ LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 Sᶜ)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K), u + v = x := fun S x ↦ by
    let c := hz.analysisCLM (hfh.frameEquiv.symm x)
    have hsplit := DFunLike.congr_fun (lpIndicatorProj_add_compl 𝕜 S) c
    rw [add_apply, id_apply] at hsplit
    refine ⟨hz.synthesisCLM (lpIndicatorProj 𝕜 S c), ⟨c, rfl⟩,
      hz.synthesisCLM (lpIndicatorProj 𝕜 Sᶜ c), ⟨c, rfl⟩, ?_⟩
    rw [← map_add, hsplit, ← IsBesselFamily.frameCLM_apply]; exact hfh.frameCLM_frameEquiv_symm x
  have hMpos_eq := range_indicator_eq_range_proj hz (S := kreinPosSet J z)
    (kreinPosProj_add_kreinNegProj_apply J) hJ.kreinPosProj_idem hJ.kreinPosProj_kreinNegProj
    hJ.kreinNegProj_kreinPosProj hpos_mem (by simpa [compl_kreinPosSet] using hneg_mem)
    (hspan (kreinPosSet J z))
  have hMneg_eq := range_indicator_eq_range_proj hz (S := kreinNegSet J z)
    (fun x ↦ (add_comm _ _).trans (kreinPosProj_add_kreinNegProj_apply J x))
    hJ.kreinNegProj_idem hJ.kreinNegProj_kreinPosProj hJ.kreinPosProj_kreinNegProj hneg_mem
    (by simpa [compl_kreinNegSet] using hpos_mem) (hspan (kreinNegSet J z))
  refine ⟨β, hz, ?_, ?_⟩
  · rw [hMpos_eq]; exact hJ.isMaxUniformlyKreinPos_range_kreinPosProj
  · rw [hMneg_eq]; exact hJ.isMaxUniformlyKreinNeg_range_kreinNegProj

end KreinAndJFrames

/-! ### Non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Signature-`(1, 1)` diagonal fundamental symmetry `diag(1, -1)` on `EuclideanSpace ℂ (Fin 2)`. -/
def kreinDiagFinTwoComplex : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
     map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
@[simp] theorem kreinDiagFinTwoComplex_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    kreinDiagFinTwoComplex x i = if i = 0 then x 0 else -x 1 := by
  change (WithLp.toLp 2 ![x 0, -x 1] : EuclideanSpace ℂ (Fin 2)) i = _; fin_cases i <;> rfl
theorem isFundamentalSymmetry_kreinDiagFinTwoComplex :
    IsFundamentalSymmetry kreinDiagFinTwoComplex := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    change y.ofLp 0 * starRingEnd ℂ ((kreinDiagFinTwoComplex x).ofLp 0) +
        y.ofLp 1 * starRingEnd ℂ ((kreinDiagFinTwoComplex x).ofLp 1) =
      (kreinDiagFinTwoComplex y).ofLp 0 * starRingEnd ℂ (x.ofLp 0) +
        (kreinDiagFinTwoComplex y).ofLp 1 * starRingEnd ℂ (x.ofLp 1)
    have h : (kreinDiagFinTwoComplex x).ofLp 0 = x.ofLp 0 ∧
        (kreinDiagFinTwoComplex x).ofLp 1 = -x.ofLp 1 ∧
        (kreinDiagFinTwoComplex y).ofLp 0 = y.ofLp 0 ∧
        (kreinDiagFinTwoComplex y).ofLp 1 = -y.ofLp 1 := ⟨rfl, rfl, rfl, rfl⟩
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2, map_neg]; ring
  · ext x i; fin_cases i <;> simp
/-- Canonical `J`-orthonormal basis of `EuclideanSpace ℂ (Fin 2)` for `kreinDiagFinTwoComplex`. -/
def kreinStdBasisFinTwoComplex : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
theorem isKreinFrame_kreinStdBasisFinTwoComplex :
    IsKreinFrame kreinDiagFinTwoComplex kreinStdBasisFinTwoComplex 1 1 := by
  rw [IsFundamentalSymmetry.isKreinFrame_iff_isHilbertFrame
    isFundamentalSymmetry_kreinDiagFinTwoComplex, isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hsum : (∑' i : Fin 2, ‖⟪kreinStdBasisFinTwoComplex i, x⟫_ℂ‖ ^ 2) = 1 * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_mul]
    simp [kreinStdBasisFinTwoComplex, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨hsum.ge, hsum.le⟩
theorem isJFrame_kreinStdBasisFinTwoComplex :
    IsJFrame kreinDiagFinTwoComplex kreinStdBasisFinTwoComplex := by
  refine IsFundamentalSymmetry.isJFrame_of_isKreinFrame_of_mem_range_proj
    isFundamentalSymmetry_kreinDiagFinTwoComplex
    isKreinFrame_kreinStdBasisFinTwoComplex (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · refine ⟨kreinStdBasisFinTwoComplex i, ?_⟩; change kreinPosProj kreinDiagFinTwoComplex _ = _
    fin_cases i
    · ext j; fin_cases j <;> simp [kreinPosProj_apply, kreinStdBasisFinTwoComplex]; norm_num
    · exfalso; simp [kreinPosSet, kreinInner, kreinStdBasisFinTwoComplex, PiLp.inner_apply,
        Fin.sum_univ_two] at hi; norm_num at hi
  · refine ⟨kreinStdBasisFinTwoComplex i, ?_⟩; change kreinNegProj kreinDiagFinTwoComplex _ = _
    fin_cases i
    · exfalso; simp [kreinNegSet, kreinInner, kreinStdBasisFinTwoComplex, PiLp.inner_apply,
        Fin.sum_univ_two] at hi; norm_num at hi
    · ext j; fin_cases j <;> simp [kreinNegProj_apply, kreinStdBasisFinTwoComplex]; norm_num
theorem exists_neutral_nonzero_finTwoComplex :
    ∃ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧ kreinInner kreinDiagFinTwoComplex x x = 0 := by
  refine ⟨WithLp.toLp 2 ![1, 1], fun h ↦ ?_, ?_⟩
  · exact one_ne_zero (congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) h)
  · simp [kreinInner, PiLp.inner_apply, Fin.sum_univ_two]

/-- Signature-`(2, 1)` diagonal fundamental symmetry on `EuclideanSpace ℝ (Fin 3)`. -/
def kreinDiagFinThreeReal : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
     map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
@[simp] theorem kreinDiagFinThreeReal_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    kreinDiagFinThreeReal x i = if i = 2 then -x 2 else x i := by
  change (WithLp.toLp 2 ![x 0, x 1, -x 2] : EuclideanSpace ℝ (Fin 3)) i = _; fin_cases i <;> rfl
theorem isFundamentalSymmetry_kreinDiagFinThreeReal :
    IsFundamentalSymmetry kreinDiagFinThreeReal := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
    change y.ofLp 0 * (kreinDiagFinThreeReal x).ofLp 0 +
        y.ofLp 1 * (kreinDiagFinThreeReal x).ofLp 1 +
        y.ofLp 2 * (kreinDiagFinThreeReal x).ofLp 2 =
      (kreinDiagFinThreeReal y).ofLp 0 * x.ofLp 0 +
        (kreinDiagFinThreeReal y).ofLp 1 * x.ofLp 1 +
        (kreinDiagFinThreeReal y).ofLp 2 * x.ofLp 2
    have h : (kreinDiagFinThreeReal x).ofLp 0 = x.ofLp 0 ∧
        (kreinDiagFinThreeReal x).ofLp 1 = x.ofLp 1 ∧
        (kreinDiagFinThreeReal x).ofLp 2 = -x.ofLp 2 ∧
        (kreinDiagFinThreeReal y).ofLp 0 = y.ofLp 0 ∧
        (kreinDiagFinThreeReal y).ofLp 1 = y.ofLp 1 ∧
        (kreinDiagFinThreeReal y).ofLp 2 = -y.ofLp 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]; ring
  · ext x i; fin_cases i <;> simp
/-- Canonical `J`-orthonormal basis of `EuclideanSpace ℝ (Fin 3)` for `kreinDiagFinThreeReal`. -/
def kreinStdBasisFinThreeReal : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]
theorem isKreinFrame_kreinStdBasisFinThreeReal :
    IsKreinFrame kreinDiagFinThreeReal kreinStdBasisFinThreeReal 1 1 := by
  rw [IsFundamentalSymmetry.isKreinFrame_iff_isHilbertFrame
    isFundamentalSymmetry_kreinDiagFinThreeReal, isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hsum : (∑' i : Fin 3, ‖⟪kreinStdBasisFinThreeReal i, x⟫_ℝ‖ ^ 2) = 1 * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_mul]
    simp [kreinStdBasisFinThreeReal, PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨hsum.ge, hsum.le⟩

theorem isJFrame_kreinStdBasisFinThreeReal :
    IsJFrame kreinDiagFinThreeReal kreinStdBasisFinThreeReal := by
  refine IsFundamentalSymmetry.isJFrame_of_isKreinFrame_of_mem_range_proj
    isFundamentalSymmetry_kreinDiagFinThreeReal
    isKreinFrame_kreinStdBasisFinThreeReal (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · refine ⟨kreinStdBasisFinThreeReal i, ?_⟩; change kreinPosProj kreinDiagFinThreeReal _ = _
    fin_cases i
    · ext j; fin_cases j <;> simp [kreinPosProj_apply, kreinStdBasisFinThreeReal]; norm_num
    · ext j; fin_cases j <;> simp [kreinPosProj_apply, kreinStdBasisFinThreeReal]; norm_num
    · exfalso; simp [kreinPosSet, kreinInner, kreinStdBasisFinThreeReal, PiLp.inner_apply,
        Fin.sum_univ_three] at hi; norm_num at hi
  · refine ⟨kreinStdBasisFinThreeReal i, ?_⟩; change kreinNegProj kreinDiagFinThreeReal _ = _
    fin_cases i
    · exfalso; simp [kreinNegSet, kreinInner, kreinStdBasisFinThreeReal, PiLp.inner_apply,
        Fin.sum_univ_three] at hi; norm_num at hi
    · exfalso; simp [kreinNegSet, kreinInner, kreinStdBasisFinThreeReal, PiLp.inner_apply,
        Fin.sum_univ_three] at hi; norm_num at hi
    · ext j; fin_cases j <;> simp [kreinNegProj_apply, kreinStdBasisFinThreeReal]; norm_num

theorem exists_neutral_nonzero_finThreeReal :
    ∃ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧ kreinInner kreinDiagFinThreeReal x x = 0 := by
  refine ⟨WithLp.toLp 2 ![1, 0, 1], fun h ↦ ?_, ?_⟩
  · exact one_ne_zero (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h)
  · simp [kreinInner, PiLp.inner_apply, Fin.sum_univ_three]

/-- Tilted plane `span ℝ {![1, 0, 1 / 2], ![0, 1, 0]}` in `(EuclideanSpace ℝ (Fin 3), diag(1,1,-1))`
is a nontrivial maximal uniformly `J`-positive subspace distinct from
`LinearMap.range (kreinPosProj kreinDiagFinThreeReal)`. -/
theorem isMaxUniformlyKreinPos_tiltedPlaneFinThreeReal :
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1 / 2]
    let v₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let M : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {v₀, v₁}
    IsMaxUniformlyKreinPos kreinDiagFinThreeReal M ∧
      M ≠ LinearMap.range (kreinPosProj kreinDiagFinThreeReal :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  intro v₀ v₁ M
  have hv₀ : v₀.ofLp 0 = 1 ∧ v₀.ofLp 1 = 0 ∧ v₀.ofLp 2 = 1 / 2 := ⟨rfl, rfl, rfl⟩
  have hv₁ : v₁.ofLp 0 = 0 ∧ v₁.ofLp 1 = 1 ∧ v₁.ofLp 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hM_pos : IsUniformlyKreinPos kreinDiagFinThreeReal M := by
    refine ⟨3 / 5, by norm_num, fun x hx ↦ ?_⟩
    rw [Submodule.mem_span_pair] at hx; obtain ⟨a, b, rfl⟩ := hx
    have hnorm : ‖a • v₀ + b • v₁‖ ^ 2 = (5 / 4) * a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        hv₀.1, hv₀.2.1, hv₀.2.2, hv₁.1, hv₁.2.1, hv₁.2.2, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    have hkrein :
        RCLike.re (kreinInner kreinDiagFinThreeReal (a • v₀ + b • v₁) (a • v₀ + b • v₁)) =
          (3 / 4) * a ^ 2 + b ^ 2 := by
      simp only [RCLike.re_to_real, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three,
        kreinDiagFinThreeReal_apply, ↓reduceIte, Fin.reduceEq, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, hv₀.1, hv₀.2.1, hv₀.2.2, hv₁.1, hv₁.2.1, hv₁.2.2,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    rw [hnorm, hkrein]; nlinarith [sq_nonneg a, sq_nonneg b]
  refine ⟨(IsFundamentalSymmetry.isMaxUniformlyKreinPos_iff_surjective_kreinPosProj
    isFundamentalSymmetry_kreinDiagFinThreeReal hM_pos
    (Submodule.isClosed_of_finiteDimensional M)).mpr fun y ↦ ?_, fun heq ↦ ?_⟩
  · refine ⟨y 0 • v₀ + y 1 • v₁, Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
      (Submodule.subset_span (by simp))), ?_⟩
    ext i; fin_cases i <;>
      simp [kreinPosProj_apply, hv₀.1, hv₀.2.1, hv₀.2.2, hv₁.1, hv₁.2.1, hv₁.2.2]
  · obtain ⟨w, hw⟩ : v₀ ∈ LinearMap.range (kreinPosProj kreinDiagFinThreeReal :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      heq ▸ Submodule.subset_span (by simp)
    have h2 : (kreinPosProj kreinDiagFinThreeReal w) 2 = v₀ 2 := congrArg (fun z ↦ z 2) hw
    simp [kreinPosProj_apply, hv₀.2.2] at h2

end Witnesses

end InnerProductSpace
