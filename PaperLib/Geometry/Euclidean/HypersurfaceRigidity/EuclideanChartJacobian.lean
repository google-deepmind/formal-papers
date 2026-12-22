module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicSecondMinkowski
public import TauCeti.MeasureTheory.Function.AreaFormula.Graph

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Chart Jacobians and Inward Contact Helpers

Shared Euclidean calculus, orthogonal-splitting, ambient Weingarten determinant, inward-normal
chart Jacobian, half-space normal alignment, and open-set measure-squeeze lemmas used in the
standard-axioms proofs of the variable-curvature Heintze–Karcher–Ros inequality and Almgren's
mean-curvature isoperimetric principle.

## Main declarations

* `PaperLib.HypersurfaceRigidity.gradient_norm_eq_self_of_norm_eq_one`,
  `PaperLib.HypersurfaceRigidity.ambWeingartenDet`,
  `PaperLib.HypersurfaceRigidity.continuous_ambWeingartenDet`,
  `PaperLib.HypersurfaceRigidity.ambWeingartenDet_eq_det_restrict`,
  `PaperLib.HypersurfaceRigidity.normDet_fderiv_inwardNormal_chart`,
  `PaperLib.HypersurfaceRigidity.volume_image_le_lintegral_normDet_fderiv`,
  `PaperLib.HypersurfaceRigidity.subset_of_isPreconnected_disjoint_frontier`,
  `PaperLib.HypersurfaceRigidity.unitNormal_eq_of_halfspace_le`,
  `PaperLib.HypersurfaceRigidity.lintegral_one_sub_div_pow`,
  `PaperLib.HypersurfaceRigidity.eq_on_open_of_le_of_setLIntegral_eq`.

*:
.

## References

* E. Heintze and H. Karcher, *A general comparison theorem with applications to volume estimates
  for submanifolds*, Ann. Sci. Éc. Norm. Supér. (4) 11 (1978), 451–470.
  DOI: `10.24033/asens.1354`.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*,
  Cambridge Studies in Advanced Mathematics, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139108133`.
-/

public section

namespace PaperLib.HypersurfaceRigidity

open Filter Function _root_.HypersurfaceRigidity MeasureTheory Metric Module Set
open scoped ContDiff ENNReal NNReal Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Euclidean Gradient, Affine Isometries, and Normal-Graph Helpers -/

/-- The gradient of the Euclidean norm at a unit vector `u` is `u` itself. -/
theorem gradient_norm_eq_self_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E} (hu : ‖u‖ = 1) :
    gradient (norm : E → ℝ) u = u := by
  have hne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖)
      ((InnerProductSpace.toDual ℝ E) (‖u‖⁻¹ • u)) u := by
    have hsq := (hasFDerivAt_id u).norm_sq
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne').comp_hasFDerivAt
      u hsq
    change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ u at hsqrt
    have hfun : (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [hfun] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul, nsmul_eq_mul, Real.sqrt_sq (norm_nonneg u), id_eq]
    have hpos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hne
    field_simp [hpos.ne']
    ring
  rw [(hasGradientAt_iff_hasFDerivAt.mpr h1).gradient, hu, inv_one, one_smul]

/-- Every vector in `(ℝ ∙ u)ᗮ` is orthogonal to `u`. -/
theorem inner_eq_zero_of_mem_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hv : v ∈ (ℝ ∙ u)ᗮ) : inner ℝ u v = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv

/-- Orthogonal projection of `y` onto `(ℝ ∙ u)ᗮ` for a unit vector `u`. -/
theorem mem_orth_sub_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : E) : y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

/-- Affine decomposition `e y = e.linearIsometryEquiv y + e 0`. -/
theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (y : P) : e y = e.linearIsometryEquiv y + e 0 := by
  have h := e.map_vadd (0 : P) y
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h

/-- Fréchet derivative of an affine isometry equivalence is its linear part. -/
theorem affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const
    (e 0)

/-- Smoothness of an affine isometry equivalence. -/
theorem affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {k : WithTop ℕ∞} (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ k e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

/-- Coordinate formula for `TauCeti.normalGraphEmbedding`. -/
theorem normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    TauCeti.normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

/-- Continuity of `TauCeti.normalGraphEmbedding g` for continuous `g`. -/
theorem continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (TauCeti.normalGraphEmbedding g) := by
  have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

/-! ### 2. Ambient Weingarten Determinant and Inward-Normal Chart Jacobian -/

/-- Orthogonal projection onto `(ℝ ∙ u)ᗮ` as a continuous linear map when `‖u‖ = 1`. -/
noncomputable def orthProjCLM {n : ℕ} (u : Euc[n + 1]) : Euc[n + 1] →L[ℝ] Euc[n + 1] :=
  ContinuousLinearMap.id ℝ Euc[n + 1] - (innerSL ℝ u).smulRight u

/-- Evaluation formula for `orthProjCLM`. -/
@[simp]
theorem orthProjCLM_apply {n : ℕ} (u v : Euc[n + 1]) :
    orthProjCLM u v = v - inner ℝ u v • u := by rfl

/-- Ambient determinant `det (Id - s · P_{N(x)} ∘ L(x) ∘ P_{N(x)})` extending the tangential
Weingarten determinant to all of `ℝ^{n+1} × ℝ`. -/
noncomputable def ambWeingartenDet {n : ℕ} (N : Euc[n + 1] → Euc[n + 1])
    (L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]) (x : Euc[n + 1]) (s : ℝ) : ℝ :=
  (ContinuousLinearMap.id ℝ Euc[n + 1] -
    s • ((orthProjCLM (N x)).comp ((L x).comp (orthProjCLM (N x))))).det

/-- Joint continuity of `ambWeingartenDet` when `N` and `L` are continuous. -/
@[fun_prop]
theorem continuous_ambWeingartenDet {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} (hN : Continuous N) (hL : Continuous L) :
    Continuous (fun q : Euc[n + 1] × ℝ ↦ ambWeingartenDet N L q.1 q.2) := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have heq : ∀ q : Euc[n + 1] × ℝ,
      ambWeingartenDet N L q.1 q.2 =
        (Matrix.of fun i j : Fin (n + 1) ↦
          inner ℝ e[i]
            ((ContinuousLinearMap.id ℝ Euc[n + 1] -
              q.2 • ((orthProjCLM (N q.1)).comp ((L q.1).comp (orthProjCLM (N q.1))))) e[j])).det :=
    fun q ↦ by
      dsimp [ambWeingartenDet]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      congr 1; ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, Matrix.of_apply,
        ContinuousLinearMap.coe_coe]
  simp_rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hp1 : Continuous (fun q : Euc[n + 1] × ℝ ↦ orthProjCLM (N q.1) e[j]) := by
    change Continuous (fun q : Euc[n + 1] × ℝ ↦ e[j] - inner ℝ (N q.1) e[j] • N q.1)
    exact (continuous_const (y := e[j])).sub
      ((Continuous.inner (𝕜 := ℝ) (hN.comp continuous_fst) (continuous_const (y := e[j]))).smul
        (hN.comp continuous_fst))
  have hp2 : Continuous (fun q : Euc[n + 1] × ℝ ↦ L q.1 (orthProjCLM (N q.1) e[j])) :=
    (hL.comp continuous_fst).clm_apply hp1
  have hp3 : Continuous
      (fun q : Euc[n + 1] × ℝ ↦ orthProjCLM (N q.1) (L q.1 (orthProjCLM (N q.1) e[j]))) := by
    change Continuous (fun q : Euc[n + 1] × ℝ ↦
      L q.1 (orthProjCLM (N q.1) e[j]) -
        inner ℝ (N q.1) (L q.1 (orthProjCLM (N q.1) e[j])) • N q.1)
    exact hp2.sub
      ((Continuous.inner (𝕜 := ℝ) (hN.comp continuous_fst) hp2).smul (hN.comp continuous_fst))
  change Continuous (fun q : Euc[n + 1] × ℝ ↦
    inner ℝ e[i] (e[j] - q.2 • orthProjCLM (N q.1) (L q.1 (orthProjCLM (N q.1) e[j]))))
  exact Continuous.inner (𝕜 := ℝ) (continuous_const (y := e[i]))
    ((continuous_const (y := e[j])).sub (continuous_snd.smul hp3))

private noncomputable def normalOrthJoin {n : ℕ} (u : Euc[n + 1]) :
    WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) →ₗ[ℝ] Euc[n + 1] :=
  ((LinearMap.toSpanSingleton ℝ Euc[n + 1] u).coprod (ℝ ∙ u)ᗮ.subtype).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ u)ᗮ)).toLinearMap

private noncomputable def normalOrthSplit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Euc[n + 1] →ₗ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ u)ᗮ)).symm.toLinearMap.comp
    ((innerSL ℝ u).toLinearMap.prod
      ((orthProjCLM u).toLinearMap.codRestrict (ℝ ∙ u)ᗮ (mem_orth_sub_inner_smul hu)))

private lemma normalOrthSplit_comp_join {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    normalOrthSplit hu ∘ₗ normalOrthJoin u = LinearMap.id := by
  refine LinearMap.ext fun p ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ (Subtype.ext ?_))
  · change inner ℝ u (p.fst • u + p.snd.val) = p.fst
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      inner_eq_zero_of_mem_orth p.snd.property, add_zero]
  · change (p.fst • u + p.snd.val) - inner ℝ u (p.fst • u + p.snd.val) • u = p.snd.val
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      inner_eq_zero_of_mem_orth p.snd.property, add_zero, add_sub_cancel_left]

private lemma normalOrthJoin_comp_split {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    normalOrthJoin u ∘ₗ normalOrthSplit hu = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  change inner ℝ u w • u + (w - inner ℝ u w • u) = w
  exact add_sub_cancel _ _

private lemma normDet_normalOrthJoin {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    (normalOrthJoin u).normDet = 1 := by
  dsimp [normalOrthJoin]
  rw [LinearMap.normDet_toSpanSingleton_coprod hu (fun v ↦ inner_eq_zero_of_mem_orth v.property)]
  exact (ℝ ∙ u)ᗮ.subtypeₗᵢ.normDet_eq_one

/-- Restriction identity relating `ambWeingartenDet` to the tangential determinant on `(ℝ ∙ u)ᗮ`. -/
theorem ambWeingartenDet_eq_det_restrict {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} {x u : Euc[n + 1]}
    (hNx : N x = u) (hu : ‖u‖ = 1) (hmem : ∀ v ∈ (ℝ ∙ u)ᗮ, L x v ∈ (ℝ ∙ u)ᗮ) (s : ℝ) :
    ambWeingartenDet N L x s = (1 - s • (L x).toLinearMap.restrict hmem).det := by
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
  let Wop : K →ₗ[ℝ] K := (L x).toLinearMap.restrict hmem
  let Eamb : Euc[n + 1] →ₗ[ℝ] Euc[n + 1] :=
    (ContinuousLinearMap.id ℝ Euc[n + 1] -
      s • ((orthProjCLM u).comp ((L x).comp (orthProjCLM u)))).toLinearMap
  have hamb : ambWeingartenDet N L x s = Eamb.det := by
    dsimp [ambWeingartenDet, Eamb]; rw [hNx]; rfl
  rw [hamb]
  let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let bP := (b1.prod bK).toBasis
  let equivP : WithLp 2 (ℝ × K) ≃ₗ[ℝ] Euc[n + 1] :=
    LinearEquiv.ofLinearMap (normalOrthJoin u) (normalOrthSplit hu)
      (normalOrthJoin_comp_split hu) (normalOrthSplit_comp_join hu)
  have hconj_det : (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u).det = Eamb.det :=
    LinearMap.det_conj Eamb equivP.symm
  rw [← hconj_det, ← LinearMap.det_toMatrix bP]
  have hconj_app : ∀ p : WithLp 2 (ℝ × K),
      (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) p =
        WithLp.toLp 2 (p.fst, (1 - s • Wop) p.snd) := fun p ↦ by
    have hp_proj : orthProjCLM u (normalOrthJoin u p) = p.snd.val := by
      change (p.fst • u + p.snd.val) - inner ℝ u (p.fst • u + p.snd.val) • u = p.snd.val
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        inner_eq_zero_of_mem_orth p.snd.property, add_zero, add_sub_cancel_left]
    have hL_proj : orthProjCLM u (L x p.snd.val) = L x p.snd.val := by
      change L x p.snd.val - inner ℝ u (L x p.snd.val) • u = L x p.snd.val
      rw [inner_eq_zero_of_mem_orth (hmem p.snd.val p.snd.property), zero_smul, sub_zero]
    have hE_app : Eamb (normalOrthJoin u p) =
        p.fst • u + ((1 - s • Wop) p.snd).val := by
      dsimp [Eamb]
      rw [hp_proj, hL_proj]
      change (p.fst • u + p.snd.val) - s • L x p.snd.val =
          p.fst • u + (p.snd.val - s • L x p.snd.val)
      abel
    have hRHS : normalOrthJoin u (WithLp.toLp 2 (p.fst, (1 - s • Wop) p.snd)) =
        p.fst • u + ((1 - s • Wop) p.snd).val := rfl
    simp only [LinearMap.comp_apply, hE_app, ← hRHS]
    exact LinearMap.congr_fun (normalOrthSplit_comp_join hu) _
  have hmat : LinearMap.toMatrix bP bP (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
        (LinearMap.toMatrix bK.toBasis bK.toBasis (1 - s • Wop)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hconj_app]
    generalize 1 - s • Wop = W'
    cases i <;> cases j <;>
      simp [b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix bK.toBasis]

/-- Ambient shape-operator determinant `det ((Id - P_{N(x)}) + P_{N(x)} ∘ L(x) ∘ P_{N(x)})`
extending the tangential Weingarten determinant `det(L(x)|_{(ℝ ∙ N(x))ᗮ})` to all of `ℝ^{n+1}`. -/
noncomputable def ambShapeDet {n : ℕ} (N : Euc[n + 1] → Euc[n + 1])
    (L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]) (x : Euc[n + 1]) : ℝ :=
  (ContinuousLinearMap.id ℝ Euc[n + 1] - orthProjCLM (N x) +
    (orthProjCLM (N x)).comp ((L x).comp (orthProjCLM (N x)))).det

/-- Continuity of `ambShapeDet` for continuous `N` and `L`. -/
@[fun_prop]
theorem continuous_ambShapeDet {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} (hN : Continuous N) (hL : Continuous L) :
    Continuous (fun x : Euc[n + 1] ↦ ambShapeDet N L x) := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have heq : ∀ x : Euc[n + 1],
      ambShapeDet N L x =
        (Matrix.of fun i j : Fin (n + 1) ↦
          inner ℝ e[i]
            ((ContinuousLinearMap.id ℝ Euc[n + 1] - orthProjCLM (N x) +
              (orthProjCLM (N x)).comp ((L x).comp (orthProjCLM (N x)))) e[j])).det := fun x ↦ by
    dsimp [ambShapeDet]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, Matrix.of_apply,
      ContinuousLinearMap.coe_coe]
  simp_rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hp1 : Continuous (fun x : Euc[n + 1] ↦ orthProjCLM (N x) e[j]) := by
    simp_rw [orthProjCLM_apply]
    exact (continuous_const (y := e[j])).sub
      ((Continuous.inner (𝕜 := ℝ) hN (continuous_const (y := e[j]))).smul hN)
  have hp2 : Continuous (fun x : Euc[n + 1] ↦ L x (orthProjCLM (N x) e[j])) :=
    hL.clm_apply hp1
  have hp3 : Continuous
      (fun x : Euc[n + 1] ↦ orthProjCLM (N x) (L x (orthProjCLM (N x) e[j]))) := by
    simp_rw [orthProjCLM_apply (N _) (L _ _)]
    exact hp2.sub ((Continuous.inner (𝕜 := ℝ) hN hp2).smul hN)
  change Continuous (fun x : Euc[n + 1] ↦
    inner ℝ e[i] (e[j] - orthProjCLM (N x) e[j] + orthProjCLM (N x) (L x (orthProjCLM (N x) e[j]))))
  exact Continuous.inner (𝕜 := ℝ) (continuous_const (y := e[i]))
    (((continuous_const (y := e[j])).sub hp1).add hp3)

/-- Restriction identity relating `ambShapeDet` to the tangential determinant on `(ℝ ∙ u)ᗮ`. -/
theorem ambShapeDet_eq_det_restrict {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} {x u : Euc[n + 1]}
    (hNx : N x = u) (hu : ‖u‖ = 1) (hmem : ∀ v ∈ (ℝ ∙ u)ᗮ, L x v ∈ (ℝ ∙ u)ᗮ) :
    ambShapeDet N L x = ((L x).toLinearMap.restrict hmem).det := by
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
  let Wop : K →ₗ[ℝ] K := (L x).toLinearMap.restrict hmem
  let Eamb : Euc[n + 1] →ₗ[ℝ] Euc[n + 1] :=
    (ContinuousLinearMap.id ℝ Euc[n + 1] - orthProjCLM u +
      (orthProjCLM u).comp ((L x).comp (orthProjCLM u))).toLinearMap
  have hamb : ambShapeDet N L x = Eamb.det := by
    dsimp [ambShapeDet, Eamb]; rw [hNx]; rfl
  rw [hamb]
  let equivP : WithLp 2 (ℝ × K) ≃ₗ[ℝ] Euc[n + 1] :=
    LinearEquiv.ofLinearMap (normalOrthJoin u) (normalOrthSplit hu)
      (normalOrthJoin_comp_split hu) (normalOrthSplit_comp_join hu)
  have hconj_det : (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u).det = Eamb.det :=
    LinearMap.det_conj Eamb equivP.symm
  let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let bP := (b1.prod bK).toBasis
  rw [← hconj_det, ← LinearMap.det_toMatrix bP]
  have hconj_app : ∀ p : WithLp 2 (ℝ × K),
      (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) p = WithLp.toLp 2 (p.fst, Wop p.snd) :=
    fun p ↦ by
      have hp_proj : orthProjCLM u (normalOrthJoin u p) = p.snd.val := by
        change (p.fst • u + p.snd.val) - inner ℝ u (p.fst • u + p.snd.val) • u = p.snd.val
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
          mul_one, inner_eq_zero_of_mem_orth p.snd.property, add_zero, add_sub_cancel_left]
      have hL_proj : orthProjCLM u (L x p.snd.val) = L x p.snd.val := by
        change L x p.snd.val - inner ℝ u (L x p.snd.val) • u = L x p.snd.val
        rw [inner_eq_zero_of_mem_orth (hmem p.snd.val p.snd.property), zero_smul, sub_zero]
      have hE_app : Eamb (normalOrthJoin u p) = p.fst • u + (Wop p.snd).val := by
        dsimp [Eamb]
        rw [hp_proj, hL_proj]
        change (p.fst • u + p.snd.val) - p.snd.val + L x p.snd.val = p.fst • u + L x p.snd.val
        abel
      have hRHS : normalOrthJoin u (WithLp.toLp 2 (p.fst, Wop p.snd)) =
          p.fst • u + (Wop p.snd).val := rfl
      simp only [LinearMap.comp_apply, hE_app, ← hRHS]
      exact LinearMap.congr_fun (normalOrthSplit_comp_join hu) _
  have hmat : LinearMap.toMatrix bP bP (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
        (LinearMap.toMatrix bK.toBasis bK.toBasis Wop) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hconj_app]
    cases i <;> cases j <;>
      simp [b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix bK.toBasis]

/-- `(n + 1)`-dimensional Jacobian formula for the inward normal boundary-chart map
`(s, y) ↦ ψ(y) - s • N(ψ(y))` along an adapted `C^2` graph chart `ψ(y) = e.symm (g y, y)`. -/
theorem normDet_fderiv_inwardNormal_chart {n : ℕ}
    {Ω : Set Euc[n + 1]} {ν N : Euc[n + 1] → Euc[n + 1]}
    (hν : IsOutwardUnitNormal Ω ν)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    {e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])} {g : Euc[n] → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 2 g)
    (hmem_fr : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    (hnorm_f : ∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
      e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y))
    {p : WithLp 2 (ℝ × Euc[n])}
    (hy : p.snd ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b) :
    let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
    let Φ : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1] := fun q ↦ ψ q.snd - q.fst • N (ψ q.snd)
    DifferentiableAt ℝ Φ p ∧
      (fderiv ℝ Φ p).toLinearMap.normDet =
        |ambWeingartenDet N (fderiv ℝ N) (ψ p.snd) p.fst| *
          Real.sqrt (1 + ‖fderiv ℝ g p.snd‖ ^ 2) := by
  intro ψ Φ
  let y := p.snd
  let s := p.fst
  let x := ψ y
  have hx_fr : x ∈ frontier Ω := (hmem_fr _ hy).mpr (by simp)
  have hν1 : ‖ν x‖ = 1 := (hν x hx_fr).1
  have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
  let Gy : Euc[n] →L[ℝ] Euc[n + 1] :=
    e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ g y).normalGraphL
  have hψ_fd : HasFDerivAt ψ Gy y :=
    (affineIsometryEquiv_hasFDerivAt e.symm _).comp y hgd.hasFDerivAt.normalGraphEmbedding
  have hGy_orth : ∀ u : Euc[n], Gy u ∈ (ℝ ∙ ν x)ᗮ := fun u ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← e.linearIsometryEquiv.inner_map_map]
    have heGy : e.linearIsometryEquiv (Gy u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
      dsimp [Gy]
      rw [e.linearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.normalGraphL_apply,
        TauCeti.normalGraphEmbedding_apply]
    have heν : e.linearIsometryEquiv (ν x) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
      hnorm_f y hy
    rw [heGy, heν, real_inner_smul_right, WithLp.prod_inner_apply]
    have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
        (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
    rw [hg_grad, real_inner_comm (gradient g y) u]
    ring
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
  let Ty : Euc[n] →ₗ[ℝ] K := Gy.toLinearMap.codRestrict K hGy_orth
  have hTy_normDet : Ty.normDet = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    dsimp [Ty]
    rw [LinearMap.normDet_codRestrict]
    dsimp [Gy]
    rw [LinearMap.normDet_comp]
    calc _ = 1 * ((fderiv ℝ g y).normalGraphL.toLinearMap).normDet := by
            congr 1
            exact (e.symm.linearIsometryEquiv.toLinearIsometry.comp
              ((fderiv ℝ g y).normalGraphL.toLinearMap.range.subtypeₗᵢ)).normDet_eq_one
      _ = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
            rw [one_mul]
            exact ContinuousLinearMap.normDet_normalGraphL (fderiv ℝ g y)
  have hψp_0 := HasFDerivAt.comp p hψ_fd (WithLp.sndL 2 ℝ ℝ Euc[n]).hasFDerivAt
  have hψp : HasFDerivAt (fun q : WithLp 2 (ℝ × Euc[n]) ↦ ψ q.snd)
      (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n])) p := hψp_0
  have hNp_0 := HasFDerivAt.comp p (hN_cd.differentiable one_ne_zero x).hasFDerivAt hψp
  have hNp : HasFDerivAt (fun q : WithLp 2 (ℝ × Euc[n]) ↦ N (ψ q.snd))
      ((fderiv ℝ N x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) p := hNp_0
  have hΦ_fd : HasFDerivAt Φ
      (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]) -
        (s • ((fderiv ℝ N x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) +
          (WithLp.fstL 2 ℝ ℝ Euc[n]).smulRight (N x))) p :=
    hψp.sub ((WithLp.fstL 2 ℝ ℝ Euc[n]).hasFDerivAt.smul hNp)
  refine ⟨hΦ_fd.differentiableAt, ?_⟩
  rw [hΦ_fd.fderiv]
  have hN_grad : ∀ w ∈ univ ∩ frontier Ω, N w = gradient (norm : Euc[n + 1] → ℝ) (ν w) :=
    fun w hw ↦ by
      rw [hN_eq w hw.2, gradient_norm_eq_self_of_norm_eq_one (hν w hw.2).1]
  have hmem_W : ∀ v ∈ K, fderiv ℝ N x v ∈ K :=
    fderiv_cahnHoffman_mem_orth isAnisotropicNorm_norm isUniformlyConvexSq_norm hν hx_fr
      isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad
  let Wop : K →ₗ[ℝ] K := (fderiv ℝ N x).toLinearMap.restrict hmem_W
  let M1 : WithLp 2 (ℝ × Euc[n]) →ₗ[ℝ] WithLp 2 (ℝ × K) :=
    ((LinearMap.toSpanSingleton ℝ (WithLp 2 (ℝ × K)) (WithLp.toLp 2 (1, (0 : K)))).coprod
      ((WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
        ((LinearMap.inr ℝ ℝ K).comp Ty))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).toLinearMap
  have hM1_app : ∀ q : WithLp 2 (ℝ × Euc[n]),
      M1 q = WithLp.toLp 2 (q.fst, Ty q.snd) := fun q ↦ by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change q.fst * 1 + 0 = q.fst; ring
    · change q.fst • (0 : K) + Ty q.snd = Ty q.snd; simp only [smul_zero, zero_add]
  have hM1_normDet : M1.normDet = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    let T_in : Euc[n] →ₗ[ℝ] WithLp 2 (ℝ × K) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
        ((LinearMap.inr ℝ ℝ K).comp Ty)
    have he1_norm : ‖(WithLp.toLp 2 ((1 : ℝ), (0 : K)) : WithLp 2 (ℝ × K))‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    have horth_T : ∀ u : Euc[n],
        inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : K))) (T_in u) = 0 := fun u ↦ by
      simp [T_in, WithLp.prod_inner_apply]
    have h1 := LinearMap.normDet_toSpanSingleton_coprod he1_norm horth_T
    change M1.normDet = T_in.normDet at h1
    let hli : LinearIsometry (RingHom.id ℝ) K (WithLp 2 (ℝ × K)) :=
      { toLinearMap := (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
          (LinearMap.inr ℝ ℝ K)
        norm_map' := fun v ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp }
    have hT_eq : T_in = hli.toLinearMap ∘ₗ Ty := LinearMap.ext fun _ ↦ rfl
    rw [h1, hT_eq, LinearMap.normDet_comp]
    calc _ = 1 * Ty.normDet := by
            congr 1
            exact (hli.comp Ty.range.subtypeₗᵢ).normDet_eq_one
      _ = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by rw [one_mul, hTy_normDet]
  let M2 : WithLp 2 (ℝ × K) →ₗ[ℝ] WithLp 2 (ℝ × K) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
      (((-1 : ℝ) • (WithLp.fstL 2 ℝ ℝ K).toLinearMap).prod
        ((1 - s • Wop).comp (WithLp.sndL 2 ℝ ℝ K).toLinearMap))
  have hM2_app : ∀ r : WithLp 2 (ℝ × K),
      M2 r = WithLp.toLp 2 (-r.fst, (1 - s • Wop) r.snd) := fun r ↦ by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
    change (-1 : ℝ) * r.fst = -r.fst; ring
  have hM2_normDet : M2.normDet = |ambWeingartenDet N (fderiv ℝ N) x s| := by
    rw [LinearMap.normDet_eq_abs_det]
    let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
    let bK := stdOrthonormalBasis ℝ K
    let bP := (b1.prod bK).toBasis
    rw [← LinearMap.det_toMatrix bP]
    have hmat : LinearMap.toMatrix bP bP M2 =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (-1 : ℝ)) 0 0
          (LinearMap.toMatrix bK.toBasis bK.toBasis (1 - s • Wop)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hM2_app]
      generalize 1 - s • Wop = W'
      cases i <;> cases j <;>
        simp [b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
          LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.of_apply,
      LinearMap.det_toMatrix bK.toBasis, abs_mul, abs_neg, abs_one, one_mul,
      ambWeingartenDet_eq_det_restrict (hN_eq x hx_fr) hν1 hmem_W s]
  have hfin_K : Module.finrank ℝ (WithLp 2 (ℝ × K)) = n + 1 := by
    have heq := (LinearEquiv.ofLinearMap (normalOrthJoin (ν x)) (normalOrthSplit hν1)
      (normalOrthJoin_comp_split hν1) (normalOrthSplit_comp_join hν1)).finrank_eq
    rwa [finrank_euclideanSpace_fin] at heq
  have hfin_E : Module.finrank ℝ (WithLp 2 (ℝ × Euc[n])) = n + 1 := by
    have heq := e.symm.linearIsometryEquiv.toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at heq
  have hL_eq : (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]) -
      (s • ((fderiv ℝ N x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) +
        (WithLp.fstL 2 ℝ ℝ Euc[n]).smulRight (N x))).toLinearMap =
      normalOrthJoin (ν x) ∘ₗ (M2 ∘ₗ M1) := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, hM1_app, hM2_app]
    change Gy q.snd - (s • fderiv ℝ N x (Gy q.snd) + q.fst • N x) =
      (-q.fst) • ν x + (Gy q.snd - s • fderiv ℝ N x (Gy q.snd))
    rw [hN_eq x hx_fr]
    module
  rw [hL_eq, LinearMap.normDet_comp_of_finrank_eq _ _ (hfin_E.trans hfin_K.symm),
    LinearMap.normDet_comp_of_finrank_eq M1 M2 (hfin_E.trans hfin_K.symm),
    normDet_normalOrthJoin hν1, hM2_normDet, hM1_normDet, one_mul]

/-- Volume upper bound on `Euc[n + 1]` for a differentiable map from `WithLp 2 (ℝ × Euc[n])`. -/
theorem volume_image_le_lintegral_normDet_fderiv {n : ℕ}
    (I₀ : WithLp 2 (ℝ × Euc[n]) ≃ₗᵢ[ℝ] Euc[n + 1])
    {Φ : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]} {A : Set (WithLp 2 (ℝ × Euc[n]))}
    (hA : MeasurableSet A) (hΦ : ∀ p ∈ A, DifferentiableAt ℝ Φ p) :
    volume (Φ '' A) ≤ ∫⁻ p in A, ENNReal.ofReal (fderiv ℝ Φ p).toLinearMap.normDet := by
  let B : Set Euc[n + 1] := I₀.symm ⁻¹' A
  have hB : MeasurableSet B := hA.preimage I₀.symm.continuous.measurable
  let Ψ : Euc[n + 1] → Euc[n + 1] := Φ ∘ I₀.symm
  have himg : Φ '' A = Ψ '' B := by
    ext z; simp only [mem_image, B, Ψ, Function.comp_apply, mem_preimage]
    exact ⟨fun ⟨p, hp, hpz⟩ ↦ ⟨I₀ p, by simpa using hp, by simp [hpz]⟩,
      fun ⟨w, hw, hwz⟩ ↦ ⟨I₀.symm w, hw, hwz⟩⟩
  have hΨ_fd : ∀ w ∈ B,
      HasFDerivWithinAt Ψ
        ((fderiv ℝ Φ (I₀.symm w)).comp
          I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap) B w := fun w hw ↦
    ((hΦ (I₀.symm w) hw).hasFDerivAt.comp w
      I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  rw [himg]
  calc volume (Ψ '' B)
      ≤ ∫⁻ w in B, ENNReal.ofReal
          |((fderiv ℝ Φ (I₀.symm w)).comp
              I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).det| :=
        MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume hB hΨ_fd
    _ = ∫⁻ w in B, ENNReal.ofReal (fderiv ℝ Φ (I₀.symm w)).toLinearMap.normDet := by
        refine setLIntegral_congr_fun hB fun w _ ↦ ?_
        congr 1
        have hdet1 :
            (I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap :
              Euc[n + 1] →ₗ[ℝ] WithLp 2 (ℝ × Euc[n])).normDet = 1 :=
          I₀.symm.toLinearIsometry.normDet_eq_one
        rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det,
          ContinuousLinearMap.toLinearMap_comp,
          LinearMap.normDet_comp_of_finrank_eq _ _ I₀.symm.toLinearEquiv.finrank_eq,
          hdet1, mul_one]
    _ = ∫⁻ p in A, ENNReal.ofReal (fderiv ℝ Φ p).toLinearMap.normDet := by
        have hme : MeasurableEmbedding (I₀.symm : Euc[n + 1] → WithLp 2 (ℝ × Euc[n])) :=
          I₀.symm.toHomeomorph.measurableEmbedding
        have hmap_eq : Measure.map I₀.symm (volume.restrict B) = volume.restrict A := by
          ext T hT
          rw [Measure.map_apply hme.measurable hT, Measure.restrict_apply (hme.measurable hT),
            Measure.restrict_apply hT, ← preimage_inter]
          exact I₀.symm.measurePreserving.measure_preimage_emb hme _
        rw [← hmap_eq, hme.lintegral_map]

/-! ### 3. Connectedness, Half-Space Alignment, and Open-Set Measure Squeeze -/

/-- A preconnected set meeting an open set `Ω` and disjoint from `frontier Ω` is contained
in `Ω`. -/
theorem subset_of_isPreconnected_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {W Ω : Set E} (hΩ : IsOpen Ω) (hW : IsPreconnected W) (hne : (W ∩ Ω).Nonempty)
    (hdisj : Disjoint W (frontier Ω)) : W ⊆ Ω := by
  have hsub : W ⊆ Ω ∪ (closure Ω)ᶜ := fun y hyW ↦ by
    by_cases hyΩ : y ∈ Ω
    · exact Or.inl hyΩ
    · refine Or.inr fun hycl ↦ disjoint_left.mp hdisj hyW ⟨hycl, ?_⟩
      rwa [hΩ.interior_eq]
  exact hW.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun z hz hzc ↦ hzc (subset_closure hz)) hsub hne

/-- Two unit vectors sharing an open-to-closed negative half-space implication are equal. -/
theorem unitNormal_eq_of_halfspace_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hle : ∀ w : E, inner ℝ u₁ w < 0 → inner ℝ u₂ w ≤ 0) : u₂ = u₁ := by
  have horth : ∀ v : E, inner ℝ u₁ v = 0 → inner ℝ u₂ v = 0 := fun v hv ↦ by
    have hnonpos : ∀ z : E, inner ℝ u₁ z = 0 → inner ℝ u₂ z ≤ 0 := fun z hz ↦ by
      by_contra hpos
      push Not at hpos
      let ε : ℝ := inner ℝ u₂ z / 2
      have hε : 0 < ε := half_pos hpos
      have hlt1 : inner ℝ u₁ (z - ε • u₁) < 0 := by
        rw [inner_sub_right, hz, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁,
          one_pow, mul_one, zero_sub, neg_lt_zero]
        exact hε
      have hle2 := hle (z - ε • u₁) hlt1
      have hcs : inner ℝ u₂ u₁ ≤ 1 := by
        calc inner ℝ u₂ u₁ ≤ ‖u₂‖ * ‖u₁‖ := real_inner_le_norm u₂ u₁
          _ = 1 := by rw [hu₂, hu₁, mul_one]
      rw [inner_sub_right, real_inner_smul_right] at hle2
      have h2ε : inner ℝ u₂ z = 2 * ε := by dsimp [ε]; ring
      nlinarith
    exact le_antisymm (hnonpos v hv)
      (by simpa [inner_neg_right] using hnonpos (-v) (by simp [hv]))
  have hv0 : inner ℝ u₁ (u₂ - inner ℝ u₁ u₂ • u₁) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁,
      one_pow, mul_one, sub_self]
  have hu2_v := horth _ hv0
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu₂, one_pow,
    real_inner_smul_right, real_inner_comm u₁ u₂] at hu2_v
  have hnn : 0 ≤ inner ℝ u₁ u₂ := by
    have h1 := hle (-u₁) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hu₁]; norm_num)
    rw [inner_neg_right, real_inner_comm] at h1
    linarith
  have h1_prod : inner ℝ u₁ u₂ = 1 := by nlinarith
  have hnorm_diff : ‖u₂ - u₁‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu₂, hu₁, real_inner_comm u₁ u₂, h1_prod]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))

/-- Exact `lintegral` evaluation `∫⁻ s in (0, T], (1 - s / T)^n = T / (n + 1)`. -/
theorem lintegral_one_sub_div_pow (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ s in Ioc 0 T, ENNReal.ofReal ((1 - s / T) ^ n)) =
      ENNReal.ofReal (T / ((n : ℝ) + 1)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let P : ℝ → ℝ := fun s ↦ -(T / ((n : ℝ) + 1)) * (1 - s / T) ^ (n + 1)
  have hP_deriv : ∀ s : ℝ, HasDerivAt P ((1 - s / T) ^ n) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 - r / T) (-(1 / T)) s := by
      have h1 := ((hasDerivAt_id s).div_const T).const_sub 1
      exact h1.congr_deriv (by ring)
    have hpow := (hlin.pow (n + 1)).const_mul (-(T / ((n : ℝ) + 1)))
    change HasDerivAt P _ s at hpow
    refine hpow.congr_deriv ?_
    push_cast
    field_simp [hT.ne', hn1_pos.ne']
  have hcont : Continuous (fun s : ℝ ↦ (1 - s / T) ^ n) :=
    (continuous_const.sub (continuous_id.div_const T)).pow n
  have hint_eq : ∫ s in Ioc 0 T, (1 - s / T) ^ n = T / ((n : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP_deriv s)
        (hcont.intervalIntegrable 0 T)]
    dsimp [P]
    rw [div_self hT.ne', sub_self, zero_pow (by omega : n + 1 ≠ 0), mul_zero,
      zero_div, sub_zero, one_pow, mul_one, zero_sub, neg_neg]
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  refine pow_nonneg ?_ n
  have hdiv : s / T ≤ 1 := (div_le_one hT).mpr hs.2
  linarith

/-- Pointwise equality on an open set from equal finite Lebesgue integrals and a local gap test. -/
theorem eq_on_open_of_le_of_setLIntegral_eq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {U : Set α} (hU : IsOpen U) {f g : α → ℝ≥0∞}
    (h_le : ∀ x ∈ U, f x ≤ g x) (h_fin : ∫⁻ x in U, g x ∂μ ≠ ⊤)
    (h_eq : ∫⁻ x in U, f x ∂μ = ∫⁻ x in U, g x ∂μ)
    {x₀ : α} (hx₀ : x₀ ∈ U)
    (h_gap : f x₀ < g x₀ → ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ δ : ℝ≥0∞, δ ≠ 0 ∧
      ∀ x ∈ V, f x + δ ≤ g x) :
    f x₀ = g x₀ := by
  by_contra hne
  obtain ⟨V, hV_open, hx₀V, hVU, δ, hδ0, hV_gap⟩ := h_gap ((h_le x₀ hx₀).lt_of_ne hne)
  have hsplit_f : ∫⁻ x in U, f x ∂μ = (∫⁻ x in V, f x ∂μ) + ∫⁻ x in U \ V, f x ∂μ := by
    rw [← lintegral_union (hU.measurableSet.diff hV_open.measurableSet) disjoint_sdiff_self_right,
      union_sdiff_cancel hVU]
  have hsplit_g : ∫⁻ x in U, g x ∂μ = (∫⁻ x in V, g x ∂μ) + ∫⁻ x in U \ V, g x ∂μ := by
    rw [← lintegral_union (hU.measurableSet.diff hV_open.measurableSet) disjoint_sdiff_self_right,
      union_sdiff_cancel hVU]
  have hpos : 0 < δ * μ V := ENNReal.mul_pos hδ0 (hV_open.measure_pos μ ⟨x₀, hx₀V⟩).ne'
  have hV_le : (∫⁻ x in V, f x ∂μ) + δ * μ V ≤ ∫⁻ x in V, g x ∂μ := by
    rw [← setLIntegral_const V δ, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' hV_open.measurableSet hV_gap
  have hrest_le : ∫⁻ x in U \ V, f x ∂μ ≤ ∫⁻ x in U \ V, g x ∂μ :=
    setLIntegral_mono' (hU.measurableSet.diff hV_open.measurableSet) fun x hx ↦ h_le x hx.1
  have hsum_le : (∫⁻ x in U, f x ∂μ) + δ * μ V ≤ ∫⁻ x in U, g x ∂μ := by
    rw [hsplit_f, hsplit_g, add_right_comm]
    exact add_le_add hV_le hrest_le
  rw [h_eq] at hsum_le
  have hzero : δ * μ V ≤ 0 := by
    have h1 : (∫⁻ x in U, g x ∂μ) + δ * μ V ≤ (∫⁻ x in U, g x ∂μ) + 0 := by simpa using hsum_le
    exact (ENNReal.add_le_add_iff_left h_fin).mp h1
  exact (not_le_of_gt hpos) hzero

end PaperLib.HypersurfaceRigidity
