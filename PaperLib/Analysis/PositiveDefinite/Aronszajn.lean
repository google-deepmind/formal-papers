module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Feature Realizations, Aronszajn's Membership and Inclusion Theorems, and Pullback Spaces

Functional-analytic foundations of Aronszajn's reproducing kernel theory: four-way feature-map and
scalar reproducing-kernel equivalences (`TauCeti`), Aronszajn's rank-one membership and variational
norm theorem, Loewner-order bounded and closed-graph inclusions, Loewner kernel antisymmetry,
pullback and restriction reproducing kernel Hilbert spaces, minimum-norm extensions, the
generalized Schölkopf–Herbrich–Smola representer theorem, and two-point strict dominance and
non-membership witnesses (`RKHS`).

## Main declarations

* `TauCeti.posSemidef_of_inner_eq`, `TauCeti.posSemidef_of_scalar_rkhs_kernel_eq`,
  `TauCeti.posSemidef_feature_rkhs_tfae`: feature-map and scalar reproducing-kernel equivalences.
* `RKHS.exists_coe_eq_and_norm_le_iff_posSemidef`, `RKHS.exists_coe_eq_iff_exists_posSemidef`,
  `RKHS.setOf_posSemidef_smul_kernel_sub_outerKernel`,
  `RKHS.norm_eq_sInf_posSemidef_sub_outerKernel`: Aronszajn membership and variational norm.
* `RKHS.clm_coe_eq_unique`, `RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef`,
  `RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef`,
  `RKHS.forall_exists_coe_eq_iff_exists_posSemidef`,
  `RKHS.eq_of_posSemidef_sub_and_posSemidef_sub`,
  `RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq`: Loewner inclusion and antisymmetry.
* `RKHS.pullbackCLM`, `RKHS.pullbackKer`, `RKHS.PullbackSpace`, `RKHS.RestrictSpace`,
  `RKHS.orthogonal_pullbackKer`, `RKHS.kerFun_pullbackSpace_apply_eq_mk`,
  `RKHS.kernel_pullbackSpace`, `RKHS.starProjection_pullbackKer_orthogonal_comp_eq`,
  `RKHS.norm_mk_pullbackSpace_eq_norm_starProjection`,
  `RKHS.norm_starProjection_pullbackKer_orthogonal_le`,
  `RKHS.norm_starProjection_pullbackKer_orthogonal_eq_iff`: pullback spaces and min-norm extension.
* `RKHS.sampleSubspace`, `RKHS.sampleProj`, `RKHS.regObjective`, `RKHS.regObjective_sampleProj_le`,
  `RKHS.regObjective_sampleProj_lt_of_notMem`, `RKHS.mem_sampleSubspace_of_isMinOn_regObjective`:
  generalized representer theorem.
* `RKHS.posSemidef_two_smul_one_sub_const_finTwo`, `RKHS.not_posSemidef_smul_const_sub_one_finTwo`,
  `RKHS.not_exists_coe_eq_ofKernel_const_finTwo`,
  `RKHS.not_posSemidef_smul_const_op_sub_outerKernel_finTwo`, `RKHS.aronszajn_finTwo_witnesses`:
  strict Loewner dominance and non-membership witnesses on `Fin 2`.

## References

* Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal
  AUC*, arXiv:2110.09651 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Feature-map and scalar reproducing-kernel equivalences -/

namespace TauCeti

universe u v

/-- Any scalar kernel realized as inner products `⟪Φ₀ x, Φ₀ y⟫_𝕜 = K x y` in a pre-inner-product
space over `𝕜` is positive semidefinite. -/
theorem posSemidef_of_inner_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {E₀ : Type*}
    [SeminormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀] {Φ₀ : X → E₀} {K : X → X → 𝕜}
    (h : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_𝕜 = K x y) : Matrix.PosSemidef K := by
  rw [show K = Matrix.gram 𝕜 Φ₀ from Matrix.ext fun x y ↦ (h x y).symm]
  exact Matrix.posSemidef_gram 𝕜 Φ₀

private lemma inner_kerFun_one_eq_of_scalar_rkhs_kernel_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] [CompleteSpace H]
    {K : X → X → 𝕜} (h : ∀ x y, RKHS.kernel H x y 1 = K x y) (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_𝕜 = K x y := by
  have hadj : ((RKHS.kernel H y x).adjoint 1 : 𝕜) = RKHS.kernel H x y 1 :=
    congrArg (fun T : 𝕜 →L[𝕜] 𝕜 ↦ T 1) ((RKHS.isHermitian_kernel H).apply x y)
  have hin := ContinuousLinearMap.adjoint_inner_right (RKHS.kernel H y x) 1 1
  rw [hadj] at hin
  rw [← RKHS.kernel_inner H y x (1 : 𝕜) 1, ← hin, RCLike.inner_apply', map_one, one_mul, h x y]

/-- If a scalar reproducing kernel Hilbert space `H` over `𝕜` satisfies
`RKHS.kernel H x y 1 = K x y` for all `x, y`, then `K` is positive semidefinite and the reproducing
kernel vectors `x ↦ RKHS.kerFun H x 1` form a feature map for `K`. -/
theorem posSemidef_of_scalar_rkhs_kernel_eq {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] [CompleteSpace H]
    {K : X → X → 𝕜} (h : ∀ x y, RKHS.kernel H x y 1 = K x y) :
    Matrix.PosSemidef K ∧ ∀ x y, ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_𝕜 = K x y :=
  ⟨posSemidef_of_inner_eq (inner_kerFun_one_eq_of_scalar_rkhs_kernel_eq h),
    inner_kerFun_one_eq_of_scalar_rkhs_kernel_eq h⟩

/-- **Four-way feature-map and reproducing-kernel equivalence**: for a scalar kernel
`K : X → X → 𝕜`, positive semidefiniteness, Hilbert-space feature realization, pre-inner-product
feature realization, and realization as the reproducing kernel of a scalar reproducing kernel
Hilbert space are all equivalent. -/
theorem posSemidef_feature_rkhs_tfae {𝕜 : Type u} [RCLike 𝕜] {X : Type v} (K : X → X → 𝕜) :
    List.TFAE [
      Matrix.PosSemidef K,
      ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : InnerProductSpace 𝕜 E)
        (_ : CompleteSpace E) (Φ : X → E), ∀ x y, ⟪Φ x, Φ y⟫_𝕜 = K x y,
      ∃ (E₀ : Type (max u v)) (_ : SeminormedAddCommGroup E₀) (_ : InnerProductSpace 𝕜 E₀)
        (Φ₀ : X → E₀), ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_𝕜 = K x y,
      ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H) (_ : RKHS 𝕜 H X 𝕜), ∀ x y, RKHS.kernel H x y 1 = K x y] := by
  tfae_have 1 → 4 := fun hK ↦ by
    let : Fact (positiveDefiniteKernelOperator K).PosSemidef :=
      ⟨posSemidef_positiveDefiniteKernelOperator hK⟩
    refine ⟨RKHS.OfKernel (positiveDefiniteKernelOperator K), inferInstance, inferInstance,
      inferInstance, inferInstance, fun x y ↦ ?_⟩
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp
  tfae_have 4 → 2 := fun ⟨H, _, _, _, _, h⟩ ↦
    ⟨H, inferInstance, inferInstance, inferInstance, fun x ↦ RKHS.kerFun H x 1,
      (posSemidef_of_scalar_rkhs_kernel_eq h).2⟩
  tfae_have 2 → 3 := fun ⟨E, _, _, _, Φ, h⟩ ↦
    ⟨E, inferInstance, inferInstance, Φ, h⟩
  tfae_have 3 → 1 := fun ⟨E₀, _, _, Φ₀, h⟩ ↦
    posSemidef_of_inner_eq h
  tfae_finish

end TauCeti

namespace RKHS

/-! ### Aronszajn's membership, inclusion, and Loewner-order theorems -/

section Helpers

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

private lemma norm_finsuppSum_kerFun_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [RKHS 𝕜 H X V] [CompleteSpace H] (vv : X →₀ V) :
    ‖vv.sum fun x v ↦ kerFun H x v‖ ^ 2 =
      RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪kernel H x' x w, w'⟫_𝕜) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), Finsupp.sum_inner]
  congr 1
  refine Finsupp.sum_congr fun x w ↦ ?_
  rw [Finsupp.inner_sum]
  refine Finsupp.sum_congr fun x' w' ↦ ?_
  rw [kernel_inner]

private lemma denseRange_finsuppLsum_kerFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V] [CompleteSpace H] :
    DenseRange (Finsupp.lsum 𝕜 fun x : X ↦ (kerFun H x).toLinearMap) := by
  let L : (X →₀ V) →ₗ[𝕜] H := Finsupp.lsum 𝕜 fun x ↦ (kerFun H x).toLinearMap
  change Dense (L.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hsub : Submodule.span 𝕜 {kerFun H x v | (x : X) (v : V)} ≤ L.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    exact ⟨Finsupp.single x v, by simp [L]⟩
  exact top_unique ((kerFun_dense H).symm ▸ Submodule.topologicalClosure_mono hsub)

end Helpers

section Membership

variable {𝕜 X V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V] [CompleteSpace H]

/-- **Aronszajn's membership criterion**: for `c ≥ 0`, a map `g : X → V` is represented by an
element `f : H` with `‖f‖ ≤ c` if and only if `(c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 g` is
positive semidefinite. -/
theorem exists_coe_eq_and_norm_le_iff_posSemidef {g : X → V} {c : ℝ} (hc : 0 ≤ c) :
    (∃ f : H, (∀ x, f x = g x) ∧ ‖f‖ ≤ c) ↔
      ((c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 g).PosSemidef := by
  constructor
  · rintro ⟨f, hfg, hfc⟩
    rw [show g = ⇑f from (funext hfg).symm]
    have hker : kernel H = kernel (OfKernel (kernel H)) := OfKernel.kernel_ofKernel.symm
    let e := equiv (H := H) (H' := OfKernel (kernel H)) hker
    have h1 : (((‖f‖ : 𝕜) ^ 2) • kernel H - outerKernel 𝕜 f).PosSemidef := by
      have hp := posSemidef_norm_sq_smul_kernel_sub_outerKernel (e f)
      rwa [coe_equiv hker f, e.norm_map f] at hp
    have h2 : (((c : 𝕜) ^ 2 - (‖f‖ : 𝕜) ^ 2) • kernel H).PosSemidef := by
      refine (posSemidef_kernel H).smul ?_
      rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg,
        sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg f) hfc 2
    simpa only [sub_smul, sub_add_sub_cancel] using h2.add h1
  · intro hpsd
    let E : (X →₀ V) →ₗ[𝕜] H := Finsupp.lsum 𝕜 fun x ↦ (kerFun H x).toLinearMap
    let F : (X →₀ V) →ₗ[𝕜] 𝕜 := Finsupp.lsum 𝕜 fun x ↦ (innerSL 𝕜 (g x)).toLinearMap
    have hE_apply (vv : X →₀ V) : E vv = vv.sum fun x v ↦ kerFun H x v := rfl
    have hF_apply (vv : X →₀ V) : F vv = vv.sum fun x v ↦ ⟪g x, v⟫_𝕜 := rfl
    have hdense : DenseRange E := denseRange_finsuppLsum_kerFun
    have hbound (vv : X →₀ V) : ‖F vv‖ ≤ c * ‖E vv‖ := by
      have hre := hpsd.re_sum_kernel' vv
      have hentry (x x' : X) (w w' : V) :
          ⟪(((c : 𝕜) ^ 2) • kernel H - outerKernel 𝕜 g) x' x w, w'⟫_𝕜 =
            (c : 𝕜) ^ 2 * ⟪kernel H x' x w, w'⟫_𝕜 - conj ⟪g x, w⟫_𝕜 * ⟪g x', w'⟫_𝕜 := by
        simp [Matrix.sub_apply, Matrix.smul_apply, inner_sub_left, inner_smul_left]
      have hterm : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          ⟪(((c : 𝕜) ^ 2) • kernel H - outerKernel 𝕜 g) x' x w, w'⟫_𝕜) =
          (c : 𝕜) ^ 2 * (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪kernel H x' x w, w'⟫_𝕜) -
            conj (F vv) * F vv := by
        simp_rw [hentry, Finsupp.sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [hF_apply, Finsupp.sum, map_sum, Finset.sum_mul]
      rw [hterm, map_sub, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.conj_mul,
        RCLike.re_ofReal_pow, ← norm_finsuppSum_kerFun_sq, ← hE_apply, sub_nonneg,
        ← mul_pow] at hre
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hre
    let ℓ : H →L[𝕜] 𝕜 := F.extendOfNorm E
    have hℓ_norm : ‖ℓ‖ ≤ c := LinearMap.opNorm_extendOfNorm_le hdense hc hbound
    refine ⟨(InnerProductSpace.toDual 𝕜 H).symm ℓ, fun x ↦ ?_, ?_⟩
    · refine ext_inner_right 𝕜 fun v ↦ ?_
      rw [← inner_kerFun, InnerProductSpace.toDual_symm_apply]
      simpa [ℓ, E, F] using LinearMap.extendOfNorm_eq hdense ⟨c, hbound⟩ (Finsupp.single x v)
    · rwa [LinearIsometryEquiv.norm_map]

/-- A map `g : X → V` belongs to the function image of `H` if and only if there exists `c ≥ 0`
such that `(c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 g` is positive semidefinite. -/
theorem exists_coe_eq_iff_exists_posSemidef {g : X → V} :
    (∃ f : H, ⇑f = g) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ((c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 g).PosSemidef :=
  ⟨fun ⟨f, hfg⟩ ↦ ⟨‖f‖, norm_nonneg f,
      (exists_coe_eq_and_norm_le_iff_posSemidef (norm_nonneg f)).mp
        ⟨f, congrFun hfg, le_rfl⟩⟩,
    fun ⟨_, hc, hpsd⟩ ↦
      let ⟨f, hfg, _⟩ := (exists_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
      ⟨f, funext hfg⟩⟩

/-- For any `f : H`, the set of nonnegative constants `c` such that
`(c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 f` is positive semidefinite equals the closed ray
`Set.Ici ‖f‖` (hence is nonempty and bounded below). -/
theorem setOf_posSemidef_smul_kernel_sub_outerKernel (f : H) :
    {c : ℝ | 0 ≤ c ∧ ((c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 f).PosSemidef} = Set.Ici ‖f‖ := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun ⟨hc, hpsd⟩ ↦ ?_, fun hc ↦ ⟨(norm_nonneg f).trans hc,
    (exists_coe_eq_and_norm_le_iff_posSemidef ((norm_nonneg f).trans hc)).mp ⟨f, fun _ ↦ rfl, hc⟩⟩⟩
  obtain ⟨f', hf', hnorm⟩ := (exists_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
  rwa [RKHS.ext hf'] at hnorm

/-- **Variational norm formula**: the `H`-norm of `f : H` is the infimum of `c ≥ 0` for which
`(c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 f` is positive semidefinite. -/
theorem norm_eq_sInf_posSemidef_sub_outerKernel (f : H) :
    ‖f‖ = sInf {c : ℝ | 0 ≤ c ∧ ((c : 𝕜) ^ 2 • kernel H - outerKernel 𝕜 f).PosSemidef} := by
  rw [setOf_posSemidef_smul_kernel_sub_outerKernel, csInf_Ici]

end Membership

section InclusionUnique

variable {𝕜 X V H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V]

/-- Continuous linear maps `H₁ →L[𝕜] H₂` preserving underlying functions `X → V` are unique. -/
theorem clm_coe_eq_unique {T₁ T₂ : H₁ →L[𝕜] H₂}
    (h₁ : ∀ f x, T₁ f x = f x) (h₂ : ∀ f x, T₂ f x = f x) : T₁ = T₂ := by
  ext f₁ x; rw [h₁, h₂]

end InclusionUnique

section Inclusion

variable {𝕜 X V H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V]

private lemma re_finsuppSum_smul_kernel_sub (c : ℝ) (vv : X →₀ V) :
    RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(((c : 𝕜) ^ 2) • kernel H₂ - kernel H₁) x' x w, w'⟫_𝕜) =
      (c * ‖vv.sum fun x v ↦ kerFun H₂ x v‖) ^ 2 - ‖vv.sum fun x v ↦ kerFun H₁ x v‖ ^ 2 := by
  have hentry (x x' : X) (w w' : V) :
      ⟪(((c : 𝕜) ^ 2) • kernel H₂ - kernel H₁) x' x w, w'⟫_𝕜 =
        (c : 𝕜) ^ 2 * ⟪kernel H₂ x' x w, w'⟫_𝕜 - ⟪kernel H₁ x' x w, w'⟫_𝕜 := by
    simp [Matrix.sub_apply, Matrix.smul_apply, inner_sub_left, inner_smul_left]
  have hterm : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪(((c : 𝕜) ^ 2) • kernel H₂ - kernel H₁) x' x w, w'⟫_𝕜) =
      (c : 𝕜) ^ 2 * (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪kernel H₂ x' x w, w'⟫_𝕜) -
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪kernel H₁ x' x w, w'⟫_𝕜) := by
    simp_rw [hentry, Finsupp.sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hterm, map_sub, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, ← norm_finsuppSum_kerFun_sq,
    ← norm_finsuppSum_kerFun_sq, mul_pow]

/-- **Aronszajn's bounded inclusion theorem**: for `c ≥ 0`, there exists a continuous linear map
`T : H₁ →L[𝕜] H₂` preserving underlying functions with `‖T‖ ≤ c` if and only if
`(c : 𝕜) ^ 2 • kernel H₂ - kernel H₁` is positive semidefinite. -/
theorem exists_clm_coe_eq_and_norm_le_iff_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ c) ↔
      ((c : 𝕜) ^ 2 • kernel H₂ - kernel H₁).PosSemidef := by
  constructor
  · rintro ⟨T, hT_coe, hT_norm⟩
    have hadj_ker (x : X) (v : V) : T.adjoint (kerFun H₂ x v) = kerFun H₁ x v :=
      ext_inner_right 𝕜 fun f₁ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, kerFun_inner, kerFun_inner, hT_coe]
    refine posSemidef_iff_re_sum_kernel'.mpr ⟨?_, fun vv ↦ ?_⟩
    · have hcsa : IsSelfAdjoint ((c : 𝕜) ^ 2) := by
        rw [← RCLike.ofReal_pow]
        exact IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (sq_nonneg c))
      exact ((isHermitian_kernel H₂).smul hcsa).sub (isHermitian_kernel H₁)
    · rw [re_finsuppSum_smul_kernel_sub, sub_nonneg]
      have hmap : T.adjoint (vv.sum fun x v ↦ kerFun H₂ x v) =
          vv.sum fun x v ↦ kerFun H₁ x v := by simp [map_finsuppSum, hadj_ker]
      have hle : ‖vv.sum fun x v ↦ kerFun H₁ x v‖ ≤ c * ‖vv.sum fun x v ↦ kerFun H₂ x v‖ := by
        rw [← hmap]
        calc ‖T.adjoint (vv.sum fun x v ↦ kerFun H₂ x v)‖
            ≤ ‖T.adjoint‖ * ‖vv.sum fun x v ↦ kerFun H₂ x v‖ := T.adjoint.le_opNorm _
          _ = ‖T‖ * ‖vv.sum fun x v ↦ kerFun H₂ x v‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ c * ‖vv.sum fun x v ↦ kerFun H₂ x v‖ :=
            mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · intro hpsd
    let E₂ : (X →₀ V) →ₗ[𝕜] H₂ := Finsupp.lsum 𝕜 fun x ↦ (kerFun H₂ x).toLinearMap
    let E₁ : (X →₀ V) →ₗ[𝕜] H₁ := Finsupp.lsum 𝕜 fun x ↦ (kerFun H₁ x).toLinearMap
    have hdense₂ : DenseRange E₂ := denseRange_finsuppLsum_kerFun
    have hbound (vv : X →₀ V) : ‖E₁ vv‖ ≤ c * ‖E₂ vv‖ := by
      have hre := hpsd.re_sum_kernel' vv
      rw [re_finsuppSum_smul_kernel_sub, sub_nonneg] at hre
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hre
    let S : H₂ →L[𝕜] H₁ := E₁.extendOfNorm E₂
    have hS_norm : ‖S‖ ≤ c := LinearMap.opNorm_extendOfNorm_le hdense₂ hc hbound
    have hS_ker (x : X) (v : V) : S (kerFun H₂ x v) = kerFun H₁ x v := by
      simpa [S, E₁, E₂] using LinearMap.extendOfNorm_eq hdense₂ ⟨c, hbound⟩ (Finsupp.single x v)
    refine ⟨S.adjoint, fun f₁ x ↦ ?_, ?_⟩
    · refine ext_inner_left 𝕜 fun v ↦ ?_
      rw [← kerFun_inner, ContinuousLinearMap.adjoint_inner_right, hS_ker, kerFun_inner]
    · rwa [ContinuousLinearMap.adjoint.norm_map]

/-- When `(c : 𝕜) ^ 2 • kernel H₂ - kernel H₁` is positive semidefinite (`c ≥ 0`), there exists a
unique continuous linear map `T : H₁ →L[𝕜] H₂` preserving underlying functions with `‖T‖ ≤ c`. -/
theorem existsUnique_clm_coe_eq_and_norm_le_of_posSemidef {c : ℝ} (hc : 0 ≤ c)
    (hpsd : ((c : 𝕜) ^ 2 • kernel H₂ - kernel H₁).PosSemidef) :
    ∃! T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ c := by
  obtain ⟨T, hT_coe, hT_norm⟩ := (exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
  exact ⟨T, ⟨hT_coe, hT_norm⟩, fun T' ⟨hT'_coe, _⟩ ↦ clm_coe_eq_unique hT'_coe hT_coe⟩

/-- **Aronszajn's closed-graph inclusion theorem**: every element of `H₁` is represented by some
element of `H₂` as a function `X → V` if and only if there exists `c ≥ 0` such that
`(c : 𝕜) ^ 2 • kernel H₂ - kernel H₁` is positive semidefinite. -/
theorem forall_exists_coe_eq_iff_exists_posSemidef :
    (∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ((c : 𝕜) ^ 2 • kernel H₂ - kernel H₁).PosSemidef := by
  constructor
  · intro hinc
    choose L hL using hinc
    let L_lin : H₁ →ₗ[𝕜] H₂ :=
      { toFun := L
        map_add' := fun f g ↦ RKHS.ext fun x ↦ by simp [hL]
        map_smul' := fun r f ↦ RKHS.ext fun x ↦ by simp [hL] }
    have hclosed : IsClosed (L_lin.graph : Set (H₁ × H₂)) := by
      have hgraph : (L_lin.graph : Set (H₁ × H₂)) =
          {p : H₁ × H₂ | coeCLM 𝕜 p.2 = coeCLM 𝕜 p.1} := by
        ext ⟨f₁, f₂⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, L_lin, LinearMap.coe_mk, AddHom.coe_mk,
          Set.mem_ofPred_eq, coeCLM_apply]
        exact ⟨fun h ↦ by rw [h, hL f₁], fun h ↦ RKHS.ext fun x ↦ by
          simpa [hL f₁] using congrFun h x⟩
      rw [hgraph]
      exact isClosed_eq ((coeCLM 𝕜).continuous.comp continuous_snd)
        ((coeCLM 𝕜).continuous.comp continuous_fst)
    let T : H₁ →L[𝕜] H₂ := ContinuousLinearMap.ofIsClosedGraph hclosed
    refine ⟨‖T‖, norm_nonneg T,
      (exists_clm_coe_eq_and_norm_le_iff_posSemidef (norm_nonneg T)).mp ⟨T, fun f₁ x ↦ ?_, le_rfl⟩⟩
    exact congrFun (hL f₁) x
  · rintro ⟨c, hc, hpsd⟩
    obtain ⟨T, hT, _⟩ := (exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
    exact fun f₁ ↦ ⟨T f₁, funext (hT f₁)⟩

end Inclusion

section LoewnerOrder

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **Loewner order antisymmetry** for operator-valued kernels: if both `K₂ - K₁` and `K₁ - K₂` are
positive semidefinite, then `K₁ = K₂`. -/
theorem eq_of_posSemidef_sub_and_posSemidef_sub {K₁ K₂ : Matrix X X (V →L[𝕜] V)}
    (h₁₂ : (K₂ - K₁).PosSemidef) (h₂₁ : (K₁ - K₂).PosSemidef) : K₁ = K₂ := by
  classical
  have hre_zero (vv : X →₀ V) :
      RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪(K₂ - K₁) x' x w, w'⟫_𝕜) = 0 := by
    have h1 := h₁₂.re_sum_kernel' vv
    have h2 := h₂₁.re_sum_kernel' vv
    have hsum_neg : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪(K₁ - K₂) x' x w, w'⟫_𝕜) =
        -(vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪(K₂ - K₁) x' x w, w'⟫_𝕜) := by
      simp_rw [Finsupp.sum, ← Finset.sum_neg_distrib, Matrix.sub_apply, sub_apply,
        inner_sub_left, neg_sub]
    rw [hsum_neg, map_neg, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have hdiag (x : X) (v : V) : RCLike.re ⟪(K₂ - K₁) x x v, v⟫_𝕜 = 0 := by
    simpa using hre_zero (Finsupp.single x v)
  have hsymm_re (x y : X) (v w : V) :
      RCLike.re ⟪(K₂ - K₁) y x w, v⟫_𝕜 = RCLike.re ⟪(K₂ - K₁) x y v, w⟫_𝕜 := by
    have hadj : ((K₂ - K₁) y x).adjoint = (K₂ - K₁) x y := h₁₂.isHermitian.apply x y
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← inner_conj_symm, RCLike.conj_re]
  have hoff_re (x y : X) (v w : V) : RCLike.re ⟪(K₂ - K₁) x y v, w⟫_𝕜 = 0 := by
    by_cases hxy : x = y
    · subst hxy
      have hsum := hdiag x (v + w)
      simp only [map_add, inner_add_left, inner_add_right] at hsum
      linarith [hdiag x v, hdiag x w, hsymm_re x x v w]
    · let vv : X →₀ V := Finsupp.single y v + Finsupp.single x w
      have hsum := hre_zero vv
      have hy_ne_x : y ≠ x := Ne.symm hxy
      have hvvy : vv y = v := by simp [vv, hy_ne_x]
      have hvvx : vv x = w := by simp [vv, hxy]
      have hsub : vv.support ⊆ {y, x} := fun z hz ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzy | hzx
        · exact Finset.mem_insert.mpr
            (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hzy)))
        · exact Finset.mem_insert.mpr (Or.inr (Finsupp.support_single_subset hzx))
      have hexp : (vv.sum fun a u ↦ vv.sum fun b u' ↦ ⟪(K₂ - K₁) b a u, u'⟫_𝕜) =
          ∑ a ∈ ({y, x} : Finset X), ∑ b ∈ ({y, x} : Finset X),
            ⟪(K₂ - K₁) b a (vv a), vv b⟫_𝕜 := by
        rw [Finsupp.sum_of_support_subset vv hsub _ (fun a _ ↦ by simp)]
        exact Finset.sum_congr rfl fun a _ ↦
          Finsupp.sum_of_support_subset vv hsub _ (fun b _ ↦ by simp)
      rw [hexp, Finset.sum_pair hy_ne_x, Finset.sum_pair hy_ne_x, Finset.sum_pair hy_ne_x,
        hvvy, hvvx] at hsum
      simp only [map_add] at hsum
      linarith [hdiag y v, hdiag x w, hsymm_re x y v w]
  have hzero : K₂ - K₁ = 0 := Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦
    ext_inner_right 𝕜 fun w ↦ by
      rw [Matrix.zero_apply, zero_apply, inner_zero_left]
      have h1 := hoff_re x y (⟪(K₂ - K₁) x y v, w⟫_𝕜 • v) w
      rw [map_smul, inner_smul_left, RCLike.conj_mul, RCLike.re_ofReal_pow] at h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  exact (sub_eq_zero.mp hzero).symm

/-- Two reproducing kernel Hilbert spaces `H₁` and `H₂` on `X → V` admit a function-preserving
linear isometry equivalence `U : H₁ ≃ₗᵢ[𝕜] H₂` if and only if their reproducing kernels coincide. -/
theorem exists_linearIsometryEquiv_coe_eq_iff_kernel_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V] :
    (∃ U : H₁ ≃ₗᵢ[𝕜] H₂, ∀ f₁ x, U f₁ x = f₁ x) ↔ kernel H₁ = kernel H₂ := by
  constructor
  · rintro ⟨U, hU⟩
    have hU_symm (f₂ : H₂) (x : X) : U.symm f₂ x = f₂ x := by
      simpa using (hU (U.symm f₂) x).symm
    let T₁ : H₁ →L[𝕜] H₂ := U.toLinearIsometry.toContinuousLinearMap
    let T₂ : H₂ →L[𝕜] H₁ := U.symm.toLinearIsometry.toContinuousLinearMap
    have hnorm₁ : ‖T₁‖ ≤ 1 := T₁.opNorm_le_bound zero_le_one fun f₁ ↦ by simp [T₁]
    have hnorm₂ : ‖T₂‖ ≤ 1 := T₂.opNorm_le_bound zero_le_one fun f₂ ↦ by simp [T₂]
    have h₁₂ : (kernel H₂ - kernel H₁).PosSemidef := by
      have h := (exists_clm_coe_eq_and_norm_le_iff_posSemidef zero_le_one).mp ⟨T₁, hU, hnorm₁⟩
      rwa [RCLike.ofReal_one, one_pow, one_smul] at h
    have h₂₁ : (kernel H₁ - kernel H₂).PosSemidef := by
      have h := (exists_clm_coe_eq_and_norm_le_iff_posSemidef zero_le_one).mp ⟨T₂, hU_symm, hnorm₂⟩
      rwa [RCLike.ofReal_one, one_pow, one_smul] at h
    exact eq_of_posSemidef_sub_and_posSemidef_sub h₁₂ h₂₁
  · intro hker
    exact ⟨equiv hker, fun f₁ x ↦ congrFun (coe_equiv hker f₁) x⟩

end LoewnerOrder

/-! ### Pullback spaces, restriction spaces, and minimum-norm extensions -/

section Pullback

variable {𝕜 X Y V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V]

/-- Continuous linear pullback map `C_φ : H →L[𝕜] (Y → V)` sending `f ↦ f ∘ φ`. -/
def pullbackCLM (φ : Y → X) : H →L[𝕜] (Y → V) := ContinuousLinearMap.pi fun y ↦ eval H (φ y)

/-- Unfolding equation for `RKHS.pullbackCLM`. -/
lemma pullbackCLM_def (φ : Y → X) :
    pullbackCLM H φ = ContinuousLinearMap.pi fun y ↦ eval H (φ y) := by rfl

variable {H} in
/-- Applying `RKHS.pullbackCLM H φ` to `f` evaluates `f` along `φ`. -/
@[simp, grind =]
lemma pullbackCLM_apply (φ : Y → X) (f : H) (y : Y) : pullbackCLM H φ f y = f (φ y) := by
  simp [pullbackCLM]

/-- Nullspace `N_φ = ker (pullbackCLM H φ)` of functions in `H` vanishing along `φ`. -/
def pullbackKer (φ : Y → X) : Submodule 𝕜 H := (pullbackCLM H φ).ker

/-- Unfolding equation for `RKHS.pullbackKer`. -/
lemma pullbackKer_def (φ : Y → X) : pullbackKer H φ = (pullbackCLM H φ).ker := by rfl

variable {H} in
/-- A function `f : H` lies in `pullbackKer H φ` if and only if `f (φ y) = 0` for all `y`. -/
@[simp, grind =]
lemma mem_pullbackKer_iff {φ : Y → X} {f : H} : f ∈ pullbackKer H φ ↔ ∀ y, f (φ y) = 0 := by
  simp [pullbackKer, LinearMap.mem_ker, funext_iff]

/-- The pullback nullspace `pullbackKer H φ` is a closed subspace of `H`. -/
instance instIsClosedPullbackKer (φ : Y → X) : IsClosed (pullbackKer H φ : Set H) :=
  (pullbackCLM H φ).isClosed_ker

/-- Pullback reproducing kernel Hilbert space `φ^* H = H ⧸ pullbackKer H φ`. -/
abbrev PullbackSpace (φ : Y → X) := H ⧸ pullbackKer H φ

/-- Restriction reproducing kernel Hilbert space `H|_S = PullbackSpace H (Subtype.val : S → X)`. -/
abbrev RestrictSpace (S : Set X) := PullbackSpace H (Subtype.val : S → X)

section CompletePullback

variable [CompleteSpace H]

/-- Reproducing kernel Hilbert space structure on `PullbackSpace H φ` over `Y → V`, descended from
`pullbackCLM H φ` along the quotient by `pullbackKer H φ`. -/
noncomputable instance instRKHSPullbackSpace (φ : Y → X) : RKHS 𝕜 (PullbackSpace H φ) Y V where
  coeCLM := (pullbackKer H φ).liftQL (pullbackCLM H φ) (by rw [pullbackKer_def])
  coeCLM_injective := fun f g hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((pullbackKer H φ).liftQ (pullbackCLM H φ).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [pullbackKer_def])

variable {H} in
/-- Evaluating a quotient class `[f]` in `PullbackSpace H φ` at `y` returns `f (φ y)`. -/
@[simp]
lemma pullbackSpace_mk_apply (φ : Y → X) (f : H) (y : Y) :
    (Submodule.Quotient.mk f : PullbackSpace H φ) y = f (φ y) := by
  change (coeCLM 𝕜 (Submodule.Quotient.mk f : PullbackSpace H φ)) y = f (φ y)
  change ((pullbackKer H φ).liftQL (pullbackCLM H φ) (by rw [pullbackKer_def])
    (Submodule.Quotient.mk f)) y = f (φ y)
  simp

section MinNormPullback

variable {H}

/-- Orthogonal projection onto `(pullbackKer H φ)ᗮ` preserves evaluation along `φ`. -/
theorem starProjection_pullbackKer_orthogonal_comp_eq (φ : Y → X) (f : H) (y : Y) :
    ((pullbackKer H φ)ᗮ.starProjection f) (φ y) = f (φ y) := by
  have hsub : f - (pullbackKer H φ)ᗮ.starProjection f ∈ pullbackKer H φ := by
    have hmem := (pullbackKer H φ)ᗮ.sub_starProjection_mem_orthogonal f
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hy := mem_pullbackKer_iff.mp hsub y
  rw [coe_sub, Pi.sub_apply, sub_eq_zero] at hy
  exact hy.symm

/-- The quotient norm of `[f]` in `PullbackSpace H φ` equals the `H`-norm of its orthogonal
projection onto `(pullbackKer H φ)ᗮ`. -/
theorem norm_mk_pullbackSpace_eq_norm_starProjection (φ : Y → X) (f : H) :
    ‖(Submodule.Quotient.mk f : PullbackSpace H φ)‖ = ‖(pullbackKer H φ)ᗮ.starProjection f‖ := by
  let p := (pullbackKer H φ)ᗮ.starProjection f
  have hp_mem : p ∈ (pullbackKer H φ)ᗮ := (pullbackKer H φ)ᗮ.starProjection_apply_mem f
  have hmk : (Submodule.Quotient.mk f : PullbackSpace H φ) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := (pullbackKer H φ)ᗮ.sub_starProjection_mem_orthogonal f
    rwa [Submodule.orthogonal_orthogonal] at hmem
  rw [hmk, ← (pullbackKer H φ).quotientEquivOrthogonal.norm_map,
    (pullbackKer H φ).quotientEquivOrthogonal_mk p hp_mem]
  rfl

private lemma starProjection_pullbackKer_orthogonal_eq {φ : Y → X} {f g : H}
    (hg : ∀ y, g (φ y) = f (φ y)) :
    (pullbackKer H φ)ᗮ.starProjection g = (pullbackKer H φ)ᗮ.starProjection f := by
  have hg_sub : g - f ∈ pullbackKer H φ := mem_pullbackKer_iff.mpr fun y ↦ by simp [hg y]
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.starProjection_apply_eq_zero_iff (pullbackKer H φ)ᗮ).mpr
    ((pullbackKer H φ).le_orthogonal_orthogonal hg_sub)

/-- **Minimum-norm extension inequality**: `(pullbackKer H φ)ᗮ.starProjection f` has minimal
`H`-norm among all `g : H` agreeing with `f` along `φ`. -/
theorem norm_starProjection_pullbackKer_orthogonal_le {φ : Y → X} {f g : H}
    (hg : ∀ y, g (φ y) = f (φ y)) :
    ‖(pullbackKer H φ)ᗮ.starProjection f‖ ≤ ‖g‖ := by
  rw [← starProjection_pullbackKer_orthogonal_eq hg]
  exact (pullbackKer H φ)ᗮ.norm_starProjection_apply_le g

/-- Equality in the minimum-norm extension bound holds if and only if
`g = (pullbackKer H φ)ᗮ.starProjection f`. -/
theorem norm_starProjection_pullbackKer_orthogonal_eq_iff {φ : Y → X} {f g : H}
    (hg : ∀ y, g (φ y) = f (φ y)) :
    ‖(pullbackKer H φ)ᗮ.starProjection f‖ = ‖g‖ ↔ g = (pullbackKer H φ)ᗮ.starProjection f := by
  rw [← starProjection_pullbackKer_orthogonal_eq hg]
  refine ⟨fun hnorm ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact ((pullbackKer H φ)ᗮ.starProjection_eq_self_iff.mpr
    (((pullbackKer H φ)ᗮ.mem_iff_norm_starProjection g).mpr hnorm)).symm

end MinNormPullback

variable [CompleteSpace V]

/-- The orthogonal complement `(pullbackKer H φ)ᗮ` is the closed linear span of the pulled-back
reproducing kernel vectors `{kerFun H (φ y) v | y : Y, v : V}`. -/
theorem orthogonal_pullbackKer (φ : Y → X) :
    (pullbackKer H φ)ᗮ =
      Submodule.topologicalClosure (Submodule.span 𝕜 {kerFun H (φ y) v | (y : Y) (v : V)}) := by
  let S : Submodule 𝕜 H := Submodule.span 𝕜 {kerFun H (φ y) v | (y : Y) (v : V)}
  have hker : pullbackKer H φ = Sᗮ := by
    ext f
    rw [mem_pullbackKer_iff, Submodule.mem_orthogonal]
    refine ⟨fun hf u hu ↦ ?_, fun hf y ↦ ext_inner_left 𝕜 fun v ↦ ?_⟩
    · induction hu using Submodule.span_induction with
      | mem w hw => obtain ⟨y, v, rfl⟩ := hw; simp [hf y]
      | zero => simp
      | add _ _ _ _ hw₁ hw₂ => simp [inner_add_left, hw₁, hw₂]
      | smul _ _ _ hw => simp [inner_smul_left, hw]
    · simpa [← kerFun_inner] using hf _ (Submodule.subset_span ⟨y, v, rfl⟩)
  rw [hker, S.orthogonal_orthogonal_eq_closure]

private lemma kerFun_comp_mem_orthogonal_pullbackKer (φ : Y → X) (y : Y) (v : V) :
    kerFun H (φ y) v ∈ (pullbackKer H φ)ᗮ := by
  rw [orthogonal_pullbackKer]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, v, rfl⟩)

/-- Reproducing kernel vectors in `PullbackSpace H φ` are the quotient classes of the pulled-back
reproducing kernel vectors `kerFun H (φ y) v`. -/
theorem kerFun_pullbackSpace_apply_eq_mk (φ : Y → X) (y : Y) (v : V) :
    kerFun (PullbackSpace H φ) y v = Submodule.Quotient.mk (kerFun H (φ y) v) := by
  have hmem := kerFun_comp_mem_orthogonal_pullbackKer H φ y v
  rw [← (pullbackKer H φ).quotientEquivOrthogonal_symm_eq_mk _ hmem,
    (pullbackKer H φ).quotientEquivOrthogonal.eq_symm_apply, ext_iff_inner_right (𝕜 := 𝕜)]
  rintro ⟨g, hg⟩
  rw [(pullbackKer H φ).quotientEquivOrthogonal.inner_map_eq_flip,
    (pullbackKer H φ).quotientEquivOrthogonal_symm_eq_mk, kerFun_inner, pullbackSpace_mk_apply,
    ← kerFun_inner]
  rfl

/-- **Pullback reproducing kernel identity**: the reproducing kernel of `PullbackSpace H φ` at
`(y₁, y₂)` equals `kernel H (φ y₁) (φ y₂)`. -/
@[simp]
theorem kernel_pullbackSpace (φ : Y → X) (y₁ y₂ : Y) :
    kernel (PullbackSpace H φ) y₁ y₂ = kernel H (φ y₁) (φ y₂) := by
  ext v
  rw [← kerFun_apply, kerFun_pullbackSpace_apply_eq_mk, pullbackSpace_mk_apply, kerFun_apply]

end CompletePullback

end Pullback

/-! ### Generalized Schölkopf–Herbrich–Smola representer theorem -/

section RegObjective

variable {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜]

/-- Regularized empirical objective `J(f) = L (fun i ↦ f (x i)) + Ω ‖f‖`. -/
def regObjective {I : Type*} (L : (I → 𝕜) → ℝ) (Ω : ℝ → ℝ) (x : I → X) (f : H) : ℝ :=
  L (fun i ↦ f (x i)) + Ω ‖f‖

/-- Evaluation formula for `RKHS.regObjective`. -/
@[simp, grind =]
theorem regObjective_apply {I : Type*} (L : (I → 𝕜) → ℝ) (Ω : ℝ → ℝ) (x : I → X) (f : H) :
    regObjective L Ω x f = L (fun i ↦ f (x i)) + Ω ‖f‖ := by rfl

end RegObjective

section Representer

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

/-- Finite-sample kernel span `V_x = span 𝕜 {kerFun H (x i) 1 | i : I}` in `H`. -/
noncomputable def sampleSubspace {I : Type*} (x : I → X) : Submodule 𝕜 H :=
  Submodule.span 𝕜 (Set.range fun i ↦ kerFun H (x i) 1)

/-- Unfolding equation for `RKHS.sampleSubspace`. -/
theorem sampleSubspace_def {I : Type*} (x : I → X) :
    sampleSubspace H x = Submodule.span 𝕜 (Set.range fun i ↦ kerFun H (x i) 1) := by rfl

variable {H} in
/-- Each sample kernel vector `kerFun H (x i) 1` belongs to `sampleSubspace H x`. -/
theorem kerFun_one_mem_sampleSubspace {I : Type*} (x : I → X) (i : I) :
    kerFun H (x i) 1 ∈ sampleSubspace H x :=
  Submodule.subset_span ⟨i, rfl⟩

/-- For a finite index type `I`, `sampleSubspace H x` is finite-dimensional over `𝕜`. -/
instance instFiniteDimensionalSampleSubspace {I : Type*} [Finite I] (x : I → X) :
    FiniteDimensional 𝕜 (sampleSubspace H x) :=
  FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

/-- For a finite index type `I`, `sampleSubspace H x` is closed in `H`. -/
instance instIsClosedSampleSubspace {I : Type*} [Finite I] (x : I → X) :
    IsClosed (sampleSubspace H x : Set H) :=
  Submodule.isClosed_of_finiteDimensional (sampleSubspace H x)

/-- For a finite index type `I`, `sampleSubspace H x` is a complete subspace of `H`. -/
instance instCompleteSpaceSampleSubspace {I : Type*} [Finite I] (x : I → X) :
    CompleteSpace (sampleSubspace H x) :=
  FiniteDimensional.completeSpace 𝕜 (sampleSubspace H x)

/-- Orthogonal projection `P_{V_x} f` of `f : H` onto `sampleSubspace H x`. -/
noncomputable def sampleProj {I : Type*} [Finite I] (x : I → X) (f : H) : H :=
  (sampleSubspace H x).starProjection f

/-- Unfolding equation for `RKHS.sampleProj`. -/
theorem sampleProj_def {I : Type*} [Finite I] (x : I → X) (f : H) :
    sampleProj H x f = (sampleSubspace H x).starProjection f := by rfl

variable {H}

/-- The sample projection `sampleProj H x f` lies in `sampleSubspace H x`. -/
theorem sampleProj_mem {I : Type*} [Finite I] (x : I → X) (f : H) :
    sampleProj H x f ∈ sampleSubspace H x :=
  (sampleSubspace H x).starProjection_apply_mem f

/-- Orthogonal projection onto `sampleSubspace H x` preserves function values at every sample
point `x i`. -/
@[simp]
theorem sampleProj_apply_sample {I : Type*} [Finite I] (x : I → X) (f : H) (i : I) :
    sampleProj H x f (x i) = f (x i) := by
  have horth : ⟪kerFun H (x i) 1, f - sampleProj H x f⟫_𝕜 = 0 := by
    rw [sampleProj_def, ← inner_conj_symm,
      (sampleSubspace H x).starProjection_inner_eq_zero f _ (kerFun_one_mem_sampleSubspace x i),
      map_zero]
  rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one, coe_sub, Pi.sub_apply,
    sub_eq_zero] at horth
  exact horth.symm

/-- Orthogonal projection onto `sampleSubspace H x` does not increase the `H`-norm. -/
theorem norm_sampleProj_le {I : Type*} [Finite I] (x : I → X) (f : H) :
    ‖sampleProj H x f‖ ≤ ‖f‖ :=
  (sampleSubspace H x).norm_starProjection_apply_le f

/-- Projecting onto `sampleSubspace H x` strictly decreases `‖f‖` when `f ∉ sampleSubspace H x`. -/
theorem norm_sampleProj_lt_of_notMem {I : Type*} [Finite I] {x : I → X} {f : H}
    (hf : f ∉ sampleSubspace H x) :
    ‖sampleProj H x f‖ < ‖f‖ := by
  refine lt_of_le_of_ne (norm_sampleProj_le x f) fun heq ↦ ?_
  exact hf (((sampleSubspace H x).mem_iff_norm_starProjection f).mpr heq)

/-- **Generalized representer theorem (monotonicity)**: if `Ω` is nondecreasing on `[0, ∞)`,
projecting onto `sampleSubspace H x` never increases the regularized objective `regObjective`. -/
theorem regObjective_sampleProj_le {I : Type*} [Finite I] {L : (I → 𝕜) → ℝ} {Ω : ℝ → ℝ}
    (hΩ : MonotoneOn Ω (Set.Ici 0)) (x : I → X) (f : H) :
    regObjective L Ω x (sampleProj H x f) ≤ regObjective L Ω x f := by
  simp only [regObjective_apply, sampleProj_apply_sample, add_le_add_iff_left]
  exact hΩ (norm_nonneg _) (norm_nonneg _) (norm_sampleProj_le x f)

/-- **Generalized representer theorem (strict descent)**: if `Ω` is strictly increasing on
`[0, ∞)`, projecting any `f ∉ sampleSubspace H x` strictly decreases `regObjective`. -/
theorem regObjective_sampleProj_lt_of_notMem {I : Type*} [Finite I] {L : (I → 𝕜) → ℝ} {Ω : ℝ → ℝ}
    (hΩ : StrictMonoOn Ω (Set.Ici 0)) {x : I → X} {f : H} (hf : f ∉ sampleSubspace H x) :
    regObjective L Ω x (sampleProj H x f) < regObjective L Ω x f := by
  simp only [regObjective_apply, sampleProj_apply_sample, add_lt_add_iff_left]
  exact hΩ (norm_nonneg _) (norm_nonneg _) (norm_sampleProj_lt_of_notMem hf)

/-- **Generalized representer theorem (minimizers)**: when `Ω` is strictly increasing on `[0, ∞)`,
every global minimizer of `regObjective L Ω x` over `H` belongs to `sampleSubspace H x`. -/
theorem mem_sampleSubspace_of_isMinOn_regObjective {I : Type*} [Finite I] {L : (I → 𝕜) → ℝ}
    {Ω : ℝ → ℝ} (hΩ : StrictMonoOn Ω (Set.Ici 0)) {x : I → X} {f : H}
    (hmin : IsMinOn (regObjective L Ω x) Set.univ f) :
    f ∈ sampleSubspace H x := by
  by_contra hf
  exact (regObjective_sampleProj_lt_of_notMem hΩ hf).not_ge (hmin (Set.mem_univ _))

end Representer

/-! ### Strict Loewner dominance and non-membership witnesses on two points -/

section Witnesses

/-- On the two-point domain `Fin 2` over `ℂ`, `2 • K_id - K_const` is positive semidefinite for
`K_id = 1` and `K_const = Matrix.of fun _ _ ↦ 1`. -/
theorem posSemidef_two_smul_one_sub_const_finTwo :
    (2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)).PosSemidef := by
  have heq : 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℂ)) =
      Matrix.vecMulVec (![(1 : ℂ), -1]) (star ![(1 : ℂ), -1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, two_smul, Matrix.add_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- On `Fin 2` over `ℂ`, `(c ^ 2) • K_const - K_id` is never positive semidefinite for any `c : ℝ`
(in particular for every `c ≥ 0`). -/
theorem not_posSemidef_smul_const_sub_one_finTwo (c : ℝ) :
    ¬ ((c ^ 2) • (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  intro h
  let z : Fin 2 → ℂ := ![1, -1]
  have hre := h.re_dotProduct_nonneg z
  have hval : RCLike.re (star z ⬝ᵥ
      (((c ^ 2) • (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec z)) = -2 := by
    simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, Complex.real_smul]
    norm_num
  linarith

/-- Positivity `Fact` instance for the constant-one scalar kernel operator on `Fin 2` over `ℂ`. -/
scoped instance instFactPosSemidefConstOpFinTwo :
    Fact (TauCeti.positiveDefiniteKernelOperator
      (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ))).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator TauCeti.posSemidef_const_one⟩

/-- On `Fin 2` over `ℂ`, the indicator `g = Pi.single 0 1` does not belong to the reproducing
kernel Hilbert space of the constant-one kernel `K_const`. -/
theorem not_exists_coe_eq_ofKernel_const_finTwo :
    ¬ ∃ f : OfKernel (TauCeti.positiveDefiniteKernelOperator
        (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ))),
        ⇑f = Pi.single (0 : Fin 2) (1 : ℂ) := by
  rintro ⟨f, hf⟩
  let K_const : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)
  let H1 := OfKernel (TauCeti.positiveDefiniteKernelOperator K_const)
  have hker (i j : Fin 2) : ⟪kerFun H1 i 1, kerFun H1 j 1⟫_ℂ = 1 := by
    rw [← kernel_inner H1 j i (1 : ℂ) 1, OfKernel.kernel_ofKernel]
    have hap : TauCeti.positiveDefiniteKernelOperator K_const j i 1 = 1 := by
      simpa [K_const] using TauCeti.positiveDefiniteKernelOperator_apply K_const j i 1
    simp [hap]
  have hsub : ‖kerFun H1 0 1 - kerFun H1 1 1‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      hker, hker, hker, hker]; simp
  have heq : kerFun H1 0 1 = kerFun H1 1 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  have h0 : ⟪kerFun H1 0 1, f⟫_ℂ = f 0 := by simp [H1, K_const]
  have h1 : ⟪kerFun H1 1 1, f⟫_ℂ = f 1 := by simp [H1, K_const]
  have hf01 : f 0 = f 1 := h0.symm.trans ((congrArg (⟪·, f⟫_ℂ) heq).trans h1)
  have hf0 : f 0 = 1 := by simpa using congrFun hf 0
  have hf1 : f 1 = 0 := by
    simpa [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using congrFun hf 1
  exact one_ne_zero (hf0.symm.trans (hf01.trans hf1))

/-- On `Fin 2` over `ℂ`, `(c ^ 2) • positiveDefiniteKernelOperator K_const - outerKernel ℂ g` fails
to be positive semidefinite for `g = Pi.single 0 1` and every `c ≥ 0`. -/
theorem not_posSemidef_smul_const_op_sub_outerKernel_finTwo {c : ℝ} (hc : 0 ≤ c) :
    let K_const : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)
    let g : Fin 2 → ℂ := Pi.single 0 1
    ¬ ((c ^ 2) • TauCeti.positiveDefiniteKernelOperator K_const - outerKernel ℂ g).PosSemidef := by
  intro K_const g hpsd
  let H1 := OfKernel (TauCeti.positiveDefiniteKernelOperator K_const)
  have hsmul : (c ^ 2) • kernel H1 = (c : ℂ) ^ 2 • kernel H1 := by
    ext i j
    simp [Complex.real_smul]
  rw [← OfKernel.kernel_ofKernel (K := TauCeti.positiveDefiniteKernelOperator K_const),
    hsmul] at hpsd
  obtain ⟨f, hfg, _⟩ := (exists_coe_eq_and_norm_le_iff_posSemidef (H := H1) hc).mpr hpsd
  exact not_exists_coe_eq_ofKernel_const_finTwo ⟨f, funext hfg⟩

/-- Combined two-point non-vacuity witness on `Fin 2` over `ℂ` exhibiting strict Loewner dominance
between `K_const` and `K_id` and failure of Aronszajn's membership inequality for
`Pi.single 0 1`. -/
theorem aronszajn_finTwo_witnesses :
    let K_const : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)
    let K_id : Matrix (Fin 2) (Fin 2) ℂ := 1
    let g : Fin 2 → ℂ := Pi.single 0 1
    (2 • K_id - K_const).PosSemidef ∧
      (∀ c : ℝ, 0 ≤ c → ¬ ((c ^ 2) • K_const - K_id).PosSemidef) ∧
      (∀ c : ℝ, 0 ≤ c →
        ¬ ((c ^ 2) • TauCeti.positiveDefiniteKernelOperator K_const -
            outerKernel ℂ g).PosSemidef) :=
  ⟨posSemidef_two_smul_one_sub_const_finTwo,
    fun c _ ↦ not_posSemidef_smul_const_sub_one_finTwo c,
    fun _ hc ↦ not_posSemidef_smul_const_op_sub_outerKernel_finTwo hc⟩

end Witnesses

end RKHS
