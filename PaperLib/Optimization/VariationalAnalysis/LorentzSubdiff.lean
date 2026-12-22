module

public import PaperLib.Optimization.Conic.LorentzProjection
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fréchet Derivatives and Bouligand/Clarke Generalized Jacobians of the Lorentz Cone Projection

This module develops the complete first-order nonsmooth differential calculus of the metric
projection `P(z) = (ProperCone.euclideanLorentz d).proj z` on `EuclideanSpace ℝ (Fin (d + 1))`:

1. **Operator lift & spectral bounds (`lorentzProjJacobianCLM`)**:
   continuous linear operator representation `VariationalAnalysis.lorentzProjJacobianCLM ξ w` of
   `Matrix.lorentzProjJacobian ξ w`, self-adjointness, complement identity
   `1 - lorentzProjJacobianCLM (-ξ) (-w) = lorentzProjJacobianCLM ξ w`, and joint continuity in
   `(ξ, w)`.
2. **Exact differentiability locus and Moreau reflection**:
   `P` is strictly Fréchet differentiable on `interior K_d` (`fderiv = 1`), on
   `interior (-K_d)` (`fderiv = 0`), and on the exterior `(K_d ∪ -K_d)ᶜ`
   (`fderiv = lorentzProjJacobianCLM (z₀ / ‖z̄‖) (‖z̄‖⁻¹ • z̄)`), and is non-differentiable at `0`,
   on `K_d.boundaryPos`, and on `-K_d.boundaryPos`. Moreover `∂_B P(-y) = (1 - ·) '' ∂_B P(y)` and
   `∂_C P(-y) = (1 - ·) '' ∂_C P(y)`.
3. **Complete Bouligand Jacobian classification (`[HA05]` Prop 4.8, `[SU03]` Lemma 14)**:
   exact characterizations of `bouligandJacobian (euclideanLorentz d).proj z` across all six
   geometric regimes (`int(K_d)`, `int(-K_d)`, `(K_d ∪ -K_d)ᶜ`, `bd⁺(K_d)`, `bd⁺(-K_d)`, and `0`),
   uniformly for all `d : ℕ` (including `d = 0`).
4. **Clarke generalized Jacobian, `[0, 1]` spectrum, and negated cone subgradients**:
   every `V ∈ clarkeJacobian P z` is self-adjoint, positive semidefinite with `1 - V` positive
   semidefinite, and has eigenvalues in `[0, 1]` (`λ_max(V) ≤ 1`), together with the exact
   three-branch representation of `clarkeJacobian P (-g)` and canonical selection lemma.
5. **Concrete `Fin 1` (`d = 0`) and `Fin 3` (`d = 2`) witnesses**.

## Main declarations

- `VariationalAnalysis.lorentzProjJacobianCLM`,
  `VariationalAnalysis.continuous_lorentzProjJacobianCLM`,
  `VariationalAnalysis.one_sub_lorentzProjJacobianCLM_neg`.
- `VariationalAnalysis.hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior`,
  `VariationalAnalysis.hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg`,
  `VariationalAnalysis.hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior`,
  `VariationalAnalysis.differentiableAt_euclideanLorentz_proj_iff`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_neg`,
  `VariationalAnalysis.clarkeJacobian_euclideanLorentz_proj_neg`.
- `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_of_mem_interior`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_of_mem_interior_neg`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_of_mem_exterior`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_of_mem_boundaryPos`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_of_neg_mem_boundaryPos`,
  `VariationalAnalysis.bouligandJacobian_euclideanLorentz_proj_zero`.
- `VariationalAnalysis.adjoint_eq_self_of_mem_clarkeJacobian_proj`,
  `VariationalAnalysis.posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj`,
  `VariationalAnalysis.posSemidef_one_sub_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj`,
  `VariationalAnalysis.eigenvalues_mem_Icc_of_mem_clarkeJacobian_proj`,
  `VariationalAnalysis.clarkeJacobian_proj_neg_of_mem_interior`,
  `VariationalAnalysis.clarkeJacobian_proj_neg_of_mem_boundaryPos`,
  `VariationalAnalysis.clarkeJacobian_proj_neg_of_mem_exterior`,
  `VariationalAnalysis.mem_clarkeJacobian_proj_neg_canonical`.

## References

* Ellen H. Fukuda, Kosuke Okabe, *A second-order sequential optimality condition for nonlinear
  second-order cone programming problems*, arXiv:2310.01971 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Matrix ProperCone
open scoped Topology NNReal Pointwise InnerProductSpace ContDiff

namespace VariationalAnalysis

/-! ### 1. Operator Lift and Continuity of `lorentzProjJacobianCLM` -/

section OperatorLift

/-- Continuous linear operator representation of `Matrix.lorentzProjJacobian ξ w` on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def lorentzProjJacobianCLM {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (euclideanCLMToMatrix (d + 1) (d + 1)).symm (Matrix.lorentzProjJacobian ξ w)

lemma lorentzProjJacobianCLM_def {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    lorentzProjJacobianCLM ξ w =
      (euclideanCLMToMatrix (d + 1) (d + 1)).symm (Matrix.lorentzProjJacobian ξ w) := rfl

@[simp] theorem euclideanCLMToMatrix_lorentzProjJacobianCLM {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    euclideanCLMToMatrix (d + 1) (d + 1) (lorentzProjJacobianCLM ξ w) =
      Matrix.lorentzProjJacobian ξ w :=
  (euclideanCLMToMatrix (d + 1) (d + 1)).apply_symm_apply _

@[simp] theorem ofLp_lorentzProjJacobianCLM_apply {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (lorentzProjJacobianCLM ξ w v).ofLp = Matrix.lorentzProjJacobian ξ w *ᵥ v.ofLp :=
  ofLp_euclideanCLMToMatrix_symm_apply _ _

private lemma euclideanCLMToMatrix_one (n : ℕ) :
    euclideanCLMToMatrix n n (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = 1 := by
  ext i j
  rw [euclideanCLMToMatrix_apply]
  change (EuclideanSpace.single j (1 : ℝ)).ofLp i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [PiLp.single_apply, Matrix.one_apply]

/-- `lorentzProjJacobianCLM ξ w` is self-adjoint for all `ξ` and `w`. -/
@[simp] theorem lorentzProjJacobianCLM_adjoint {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    (lorentzProjJacobianCLM ξ w).adjoint = lorentzProjJacobianCLM ξ w := by
  apply (euclideanCLMToMatrix (d + 1) (d + 1)).injective
  rw [euclideanCLMToMatrix_adjoint, euclideanCLMToMatrix_lorentzProjJacobianCLM,
    Matrix.lorentzProjJacobian_transpose]

/-- Complement identity `1 - M(-ξ, -w) = M(ξ, w)` at the continuous linear operator level. -/
theorem one_sub_lorentzProjJacobianCLM_neg {d : ℕ} (ξ : ℝ) (w : Fin d → ℝ) :
    1 - lorentzProjJacobianCLM (-ξ) (-w) = lorentzProjJacobianCLM ξ w := by
  apply (euclideanCLMToMatrix (d + 1) (d + 1)).injective
  rw [map_sub, euclideanCLMToMatrix_one, euclideanCLMToMatrix_lorentzProjJacobianCLM,
    euclideanCLMToMatrix_lorentzProjJacobianCLM, Matrix.one_sub_lorentzProjJacobian_neg]

/-- Entrywise joint continuity of `(ξ, w) ↦ Matrix.lorentzProjJacobian ξ w`. -/
theorem continuous_lorentzProjJacobian {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Matrix.lorentzProjJacobian p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [continuous_const]
  · simp only [Matrix.lorentzProjJacobian_zero_succ]
    exact continuous_const.mul ((continuous_apply j').comp continuous_snd)
  · simp only [Matrix.lorentzProjJacobian_succ_zero]
    exact continuous_const.mul ((continuous_apply i').comp continuous_snd)
  · simp only [Matrix.lorentzProjJacobian_succ_succ]
    fun_prop

/-- Joint continuity of `(ξ, w) ↦ lorentzProjJacobianCLM ξ w`. -/
theorem continuous_lorentzProjJacobianCLM {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ lorentzProjJacobianCLM p.1 p.2) := by
  let e : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
    (euclideanCLMToMatrix (d + 1) (d + 1)).symm.toLinearMap.toContinuousLinearMap
  change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ e (Matrix.lorentzProjJacobian p.1 p.2))
  exact e.continuous.comp continuous_lorentzProjJacobian

end OperatorLift

/-! ### 2. Differentiability Locus and Moreau Reflection for `euclideanLorentz.proj` -/

section Differentiability

private lemma socTail_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    socTail (-z).ofLp = -socTail z.ofLp := by ext i; rfl

private lemma toLp_socTail_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    WithLp.toLp 2 (socTail (-z).ofLp) = -WithLp.toLp 2 (socTail z.ofLp) := by ext i; rfl

private lemma norm_toLp_socTail_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖WithLp.toLp 2 (socTail (-z).ofLp)‖ = ‖WithLp.toLp 2 (socTail z.ofLp)‖ := by
  rw [toLp_socTail_neg, norm_neg]

private noncomputable def socHeadCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp
      (socCoordEquiv d).symm.toContinuousLinearMap)

private lemma socHeadCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    socHeadCLM d z = z 0 := rfl

private noncomputable def socTailCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp
      (socCoordEquiv d).symm.toContinuousLinearMap)

private lemma socTailCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    socTailCLM d z = WithLp.toLp 2 (socTail z.ofLp) := rfl

private noncomputable def socProdCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (socCoordEquiv d).toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap

private lemma socProdCLM_apply {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    socProdCLM d (a, u) = socCoordEquiv d (WithLp.toLp 2 (a, u)) := rfl

/-- Exact coordinate inequality characterizing the open exterior region `(K_d ∪ -K_d)ᶜ`. -/
theorem mem_exterior_euclideanLorentz_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
        -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ ↔
      |z 0| < ‖WithLp.toLp 2 (socTail z.ofLp)‖ := by
  simp only [mem_compl_iff, mem_union, SetLike.mem_coe, Set.mem_neg, mem_euclideanLorentz_iff,
    not_or, not_le]
  rw [norm_toLp_socTail_neg, PiLp.neg_apply, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Openness of the exterior complement `(K_d ∪ -K_d)ᶜ`. -/
theorem isOpen_exterior_euclideanLorentz (d : ℕ) :
    IsOpen ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ :=
  ((euclideanLorentz d).isClosed.union (euclideanLorentz d).isClosed.neg).isOpen_compl

/-- Strict Fréchet differentiability of `(euclideanLorentz d).proj` on `interior K_d` with
derivative `1`. -/
theorem hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    HasStrictFDerivAt (euclideanLorentz d).proj (1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) z := by
  have hev : (euclideanLorentz d).proj =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hz) fun y hy ↦
      proj_of_mem (interior_subset hy)
  exact (hasStrictFDerivAt_id z).congr_of_eventuallyEq hev.symm

/-- Strict Fréchet differentiability of `(euclideanLorentz d).proj` on `interior (-K_d)` with
derivative `0`. -/
theorem hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasStrictFDerivAt (euclideanLorentz d).proj (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) z := by
  have hev : (euclideanLorentz d).proj =ᶠ[𝓝 z] fun _ ↦ 0 := by
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds hz) fun y hy ↦ ?_
    change (euclideanLorentz d).proj y = 0
    rw [mem_interior_neg_euclideanLorentz_iff] at hy
    rw [proj_eq_zero_iff, mem_polar_euclideanLorentz_iff]
    exact hy.le
  exact (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin (d + 1))) z).congr_of_eventuallyEq
    hev.symm

/-- Strict Fréchet differentiability of `(euclideanLorentz d).proj` on the exterior open set
`(K_d ∪ -K_d)ᶜ` with derivative `lorentzProjJacobianCLM (z 0 / ‖z̄‖) (‖z̄‖⁻¹ • z̄)`. -/
theorem hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ) :
    let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
    HasStrictFDerivAt (euclideanLorentz d).proj
      (lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp)) z := by
  intro r
  have hzabs : |z 0| < r := mem_exterior_euclideanLorentz_iff.mp hz
  have hr_pos : 0 < r := (abs_nonneg (z 0)).trans_lt hzabs
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let tCLM := socTailCLM d
  have hr_eq : ‖tCLM z‖ = r := rfl
  have hsq_pos : ‖tCLM z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  let nCLM : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := r⁻¹ • ((innerSL ℝ (tCLM z)).comp tCLM)
  have hnormSq : HasStrictFDerivAt (fun y ↦ ‖tCLM y‖ ^ 2)
      ((2 • innerSL ℝ (tCLM z)).comp tCLM) z :=
    (hasStrictFDerivAt_norm_sq (tCLM z)).comp z tCLM.hasStrictFDerivAt
  have hnormTail : HasStrictFDerivAt (fun y ↦ ‖tCLM y‖) nCLM z := by
    have hsqrt := (hnormSq.sqrt hsq_pos).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ Real.sqrt_sq (norm_nonneg _))
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [nCLM, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Real.sqrt_sq (norm_nonneg _), nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rw [hr_eq]; field_simp [hr_ne]
  let dHead : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := (1 / 2 : ℝ) • (socHeadCLM d + nCLM)
  have hheadNorm : HasStrictFDerivAt (fun y ↦ (1 / 2 : ℝ) * (socHeadCLM d y + ‖tCLM y‖))
      dHead z :=
    ((socHeadCLM d).hasStrictFDerivAt.add hnormTail).const_mul (1 / 2 : ℝ)
  have hinvNorm : HasStrictFDerivAt (fun y ↦ ‖tCLM y‖⁻¹) (-(r ^ 2)⁻¹ • nCLM) z := by
    refine ((hasStrictFDerivAt_inv hr_ne).comp z hnormTail).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    ring
  let dRatio : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
    (z 0) • (-(r ^ 2)⁻¹ • nCLM) + r⁻¹ • socHeadCLM d
  have hratio : HasStrictFDerivAt (fun y ↦ socHeadCLM d y * ‖tCLM y‖⁻¹) dRatio z := by
    have hm := (socHeadCLM d).hasStrictFDerivAt.mul hinvNorm
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp only [dRatio, add_apply, smul_apply, socHeadCLM_apply, smul_eq_mul]
    rw [hr_eq]
  have hcoeff : HasStrictFDerivAt (fun y ↦ (1 / 2 : ℝ) * (1 + socHeadCLM d y * ‖tCLM y‖⁻¹))
      ((1 / 2 : ℝ) • dRatio) z := by
    have hc := ((hasStrictFDerivAt_const (1 : ℝ) z).add hratio).const_mul (1 / 2 : ℝ)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp
  let dTail : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((1 / 2 : ℝ) * (1 + z 0 * r⁻¹)) • tCLM + ((1 / 2 : ℝ) • dRatio).smulRight (tCLM z)
  have htailPart : HasStrictFDerivAt
      (fun y ↦ ((1 / 2 : ℝ) * (1 + socHeadCLM d y * ‖tCLM y‖⁻¹)) • tCLM y) dTail z := by
    have hs := hcoeff.smul tCLM.hasStrictFDerivAt
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v i
    simp only [dTail, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, socHeadCLM_apply, smul_eq_mul]
    rw [hr_eq]
  have hprod := (socProdCLM d).hasStrictFDerivAt.comp z (hheadNorm.prodMk htailPart)
  have hderEq : (socProdCLM d).comp (dHead.prod dTail) =
      lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp) := by
    ext v i
    have hin : ⟪tCLM z, tCLM v⟫_ℝ = socTail z.ofLp ⬝ᵥ socTail v.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, tCLM,
        socTailCLM_apply]
      congr 1 with j; exact mul_comm _ _
    refine Fin.cases ?_ ?_ i
    · have hlhs : ((socProdCLM d).comp (dHead.prod dTail)) v 0 =
          (1 / 2 : ℝ) * (v 0 + r⁻¹ * (socTail z.ofLp ⬝ᵥ socTail v.ofLp)) := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          socProdCLM_apply, socCoordEquiv_apply_zero, WithLp.toLp_fst, dHead, dTail,
          smul_apply, add_apply, socHeadCLM_apply, nCLM, innerSL_apply_apply, smul_eq_mul]
        rw [hin]
      have hrhs : lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp) v 0 =
          (1 / 2 : ℝ) * (v 0 + r⁻¹ * (socTail z.ofLp ⬝ᵥ socTail v.ofLp)) := by
        rw [ofLp_lorentzProjJacobianCLM_apply, Matrix.lorentzProjJacobian_mulVec_zero,
          smul_dotProduct, smul_eq_mul]
      rw [hlhs, hrhs]
    · intro j
      have hcoordL : ((socProdCLM d).comp (dHead.prod dTail)) v j.succ =
          (1 / 2 : ℝ) * (1 + z 0 * r⁻¹) * v j.succ +
            (1 / 2 : ℝ) * (z 0 * (-(r ^ 2)⁻¹ * (r⁻¹ * (socTail z.ofLp ⬝ᵥ socTail v.ofLp))) +
              r⁻¹ * v 0) * z j.succ := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          socProdCLM_apply, socCoordEquiv_apply_succ, dTail, dRatio, nCLM,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          socHeadCLM_apply, innerSL_apply_apply, smul_eq_mul]
        rw [hin]
        change (1 / 2 : ℝ) * (1 + z 0 * r⁻¹) * v j.succ +
          ((1 / 2 : ℝ) * (z 0 * (-(r ^ 2)⁻¹ * (r⁻¹ * (socTail z.ofLp ⬝ᵥ socTail v.ofLp))) +
            r⁻¹ * v 0)) * z j.succ = _
        ring
      have hcoordR : lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp) v j.succ =
          (1 / 2 : ℝ) * (v 0 * (r⁻¹ * z j.succ) + (1 + z 0 / r) * v j.succ -
            (z 0 / r * (r⁻¹ * (socTail z.ofLp ⬝ᵥ socTail v.ofLp))) * (r⁻¹ * z j.succ)) := by
        change ProperCone.socTail
          (lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp) v).ofLp j = _
        rw [ofLp_lorentzProjJacobianCLM_apply, Matrix.socTail_lorentzProjJacobian_mulVec]
        simp [smul_dotProduct, smul_eq_mul]
      rw [hcoordL, hcoordR, sq, mul_inv, div_eq_mul_inv]; ring
  have hev : (fun y ↦ socProdCLM d
      ((1 / 2 : ℝ) * (socHeadCLM d y + ‖tCLM y‖),
        ((1 / 2 : ℝ) * (1 + socHeadCLM d y * ‖tCLM y‖⁻¹)) • tCLM y)) =ᶠ[𝓝 z]
      (euclideanLorentz d).proj := by
    refine Filter.mem_of_superset ((isOpen_exterior_euclideanLorentz d).mem_nhds hz) fun y hy ↦ ?_
    change _ = (euclideanLorentz d).proj y
    have hyabs := mem_exterior_euclideanLorentz_iff.mp hy
    have hypos : 0 < ‖WithLp.toLp 2 (socTail y.ofLp)‖ := (abs_nonneg _).trans_lt hyabs
    have h1 : ¬ ‖WithLp.toLp 2 (socTail y.ofLp)‖ ≤ y 0 :=
      not_le.mpr (lt_of_le_of_lt (le_abs_self _) hyabs)
    have h2 : ¬ y 0 ≤ -‖WithLp.toLp 2 (socTail y.ofLp)‖ :=
      not_le.mpr (lt_of_lt_of_le (neg_lt.mpr (lt_of_le_of_lt (neg_le_abs _) hyabs)) le_rfl)
    rw [euclideanLorentz_proj_eq,
      ite_eq_right (fun ha ↦ absurd ha h1), ite_eq_right (fun ha ↦ absurd ha h2)]
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change (1 / 2 : ℝ) * (y 0 + ‖WithLp.toLp 2 (socTail y.ofLp)‖) =
        ((y 0 + ‖WithLp.toLp 2 (socTail y.ofLp)‖) / 2) * 1
      ring
    · change ((1 / 2 : ℝ) * (1 + y 0 * ‖WithLp.toLp 2 (socTail y.ofLp)‖⁻¹)) * y j.succ =
        ((y 0 + ‖WithLp.toLp 2 (socTail y.ofLp)‖) / 2) *
          (‖WithLp.toLp 2 (socTail y.ofLp)‖⁻¹ * y j.succ)
      field_simp [hypos.ne']
      ring
  exact (hderEq ▸ hprod).congr_of_eventuallyEq hev

/-- Moreau reflection invariance of differentiability: `(euclideanLorentz d).proj` is
differentiable at `-y` if and only if it is differentiable at `y`, with
`fderiv ℝ P (-y) = 1 - fderiv ℝ P y`. -/
theorem differentiableAt_euclideanLorentz_proj_neg_iff {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    DifferentiableAt ℝ (euclideanLorentz d).proj (-y) ↔
      DifferentiableAt ℝ (euclideanLorentz d).proj y := by
  let negL : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := -1
  have heq : (fun x ↦ (euclideanLorentz d).proj (-x)) = fun x ↦ (euclideanLorentz d).proj x - x :=
    funext fun x ↦ proj_neg_eq_proj_sub_self (isSelfDual_euclideanLorentz d) x
  have hcomp_diff : DifferentiableAt ℝ (fun x ↦ (euclideanLorentz d).proj (-x)) y ↔
      DifferentiableAt ℝ (euclideanLorentz d).proj (-y) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp y (negL.differentiableAt (x := y))⟩
    have hy' : y = negL (-y) := by simp [negL]
    have hc := (hy' ▸ h).comp (-y) (negL.differentiableAt (x := -y))
    simpa only [Function.comp_def, negL, neg_apply, one_apply_eq_self, neg_neg] using hc
  rw [← hcomp_diff, heq]
  exact ⟨fun h ↦ by simpa using h.add differentiableAt_id, fun h ↦ h.sub differentiableAt_id⟩

/-- Exact reflection formula `fderiv ℝ P (-y) = 1 - fderiv ℝ P y` at every differentiable point. -/
theorem fderiv_euclideanLorentz_proj_neg {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : DifferentiableAt ℝ (euclideanLorentz d).proj y) :
    fderiv ℝ (euclideanLorentz d).proj (-y) = 1 - fderiv ℝ (euclideanLorentz d).proj y := by
  let negL : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := -1
  have heq : (fun x ↦ (euclideanLorentz d).proj (-x)) = fun x ↦ (euclideanLorentz d).proj x - x :=
    funext fun x ↦ proj_neg_eq_proj_sub_self (isSelfDual_euclideanLorentz d) x
  have hyneg : DifferentiableAt ℝ (euclideanLorentz d).proj (-y) :=
    (differentiableAt_euclideanLorentz_proj_neg_iff y).mpr hy
  have h1 : fderiv ℝ (fun x ↦ (euclideanLorentz d).proj (-x)) y =
      -fderiv ℝ (euclideanLorentz d).proj (-y) := by
    have hcomp := hyneg.hasFDerivAt.comp y (negL.hasFDerivAt (x := y))
    change HasFDerivAt (fun x ↦ (euclideanLorentz d).proj (-x)) _ y at hcomp
    rw [hcomp.fderiv]
    ext v; simp [negL]
  have h2 : fderiv ℝ (fun x ↦ (euclideanLorentz d).proj x - x) y =
      fderiv ℝ (euclideanLorentz d).proj y - 1 :=
    (hy.hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  rw [heq, h2] at h1
  exact eq_sub_of_add_eq (by
    calc fderiv ℝ (euclideanLorentz d).proj (-y) + fderiv ℝ (euclideanLorentz d).proj y
        = -(-fderiv ℝ (euclideanLorentz d).proj (-y)) + fderiv ℝ (euclideanLorentz d).proj y := by
            rw [neg_neg]
      _ = -(fderiv ℝ (euclideanLorentz d).proj y - 1) + fderiv ℝ (euclideanLorentz d).proj y := by
            rw [← h1]
      _ = 1 := by abel)

private lemma continuous_one_sub_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun L : E →L[ℝ] E ↦ (1 : E →L[ℝ] E) - L) :=
  continuous_const.sub continuous_id

/-- Moreau reflection identity for Bouligand Jacobians:
`bouligandJacobian P (-y) = (fun L ↦ 1 - L) '' bouligandJacobian P y`. -/
theorem bouligandJacobian_euclideanLorentz_proj_neg {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    bouligandJacobian (euclideanLorentz d).proj (-y) =
      (fun L ↦ 1 - L) '' bouligandJacobian (euclideanLorentz d).proj y := by
  ext M
  simp only [mem_bouligandJacobian_iff, mem_image]
  constructor
  · rintro ⟨u, huy, hud, huf⟩
    refine ⟨1 - M, ⟨fun k ↦ -u k, ?_, ?_, ?_⟩, by abel⟩
    · simpa only [neg_neg] using huy.neg
    · exact fun k ↦ (differentiableAt_euclideanLorentz_proj_neg_iff (u k)).mpr (hud k)
    · have hcont := continuous_one_sub_clm (E := EuclideanSpace ℝ (Fin (d + 1)))
      refine ((hcont.tendsto M).comp huf).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [fderiv_euclideanLorentz_proj_neg (hud k)]
  · rintro ⟨L, ⟨u, huy, hud, huf⟩, rfl⟩
    refine ⟨fun k ↦ -u k, huy.neg, fun k ↦ (differentiableAt_euclideanLorentz_proj_neg_iff _).mpr
      (hud k), ?_⟩
    exact ((continuous_one_sub_clm.tendsto L).comp huf).congr fun k ↦
      (fderiv_euclideanLorentz_proj_neg (hud k)).symm

/-- Moreau reflection identity for Clarke generalized Jacobians:
`clarkeJacobian P (-y) = (fun L ↦ 1 - L) '' clarkeJacobian P y`. -/
theorem clarkeJacobian_euclideanLorentz_proj_neg {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    clarkeJacobian (euclideanLorentz d).proj (-y) =
      (fun L ↦ 1 - L) '' clarkeJacobian (euclideanLorentz d).proj y := by
  let E := EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))
  let A : E →ᵃ[ℝ] E :=
    { toFun := fun L ↦ (1 : E) - L
      linear := -LinearMap.id
      map_vadd' := fun p v ↦ by change (1 : E) - (v + p) = (-v) + (1 - p); abel }
  change convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj (-y)) =
    A '' convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj y)
  rw [bouligandJacobian_euclideanLorentz_proj_neg, AffineMap.image_convexHull]
  rfl

/-- `(euclideanLorentz d).proj` is not differentiable at `0`. -/
theorem not_differentiableAt_euclideanLorentz_proj_zero (d : ℕ) :
    ¬ DifferentiableAt ℝ (euclideanLorentz d).proj 0 := by
  intro hdiff
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_zero : e₀ 0 = 1 := by simp [e₀]
  have hderiv : HasDerivAt (fun t : ℝ ↦ (euclideanLorentz d).proj (t • e₀))
      (fderiv ℝ (euclideanLorentz d).proj 0 e₀) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hdiff0 : HasFDerivAt (euclideanLorentz d).proj
        (fderiv ℝ (euclideanLorentz d).proj 0) ((0 : ℝ) • e₀) := by
      simpa only [zero_smul] using hdiff.hasFDerivAt
    exact hdiff0.comp_hasDerivAt 0 hl
  have hslope := hderiv.tendsto_slope_zero
  let tk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ by positivity
  have h0_lim : Tendsto tk atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ one_div ((k : ℝ) + 1)
  have htk_lim : Tendsto tk atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0_lim, .of_forall fun k ↦ (htk_pos k).ne'⟩
  have hntk_lim : Tendsto (fun k ↦ -tk k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using h0_lim.neg,
        .of_forall fun k ↦ (neg_lt_zero.mpr (htk_pos k)).ne⟩
  have hpos_val : ∀ k, (euclideanLorentz d).proj (tk k • e₀) = tk k • e₀ := fun k ↦
    proj_of_mem (mem_euclideanLorentz_iff.mpr <| by
      have htail : WithLp.toLp 2 (socTail (tk k • e₀).ofLp) = 0 := by
        ext i; simp [e₀]
      rw [htail, norm_zero, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one]
      exact (htk_pos k).le)
  have hneg_val : ∀ k, (euclideanLorentz d).proj ((-tk k) • e₀) = 0 := fun k ↦ by
    rw [proj_eq_zero_iff, mem_polar_euclideanLorentz_iff]
    have htail : WithLp.toLp 2 (socTail ((-tk k) • e₀).ofLp) = 0 := by
      ext i; simp [e₀]
    rw [htail, norm_zero, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one, neg_neg]
    exact (htk_pos k).le
  have hlim1 : Tendsto (fun _ : ℕ ↦ e₀) atTop (𝓝 (fderiv ℝ (euclideanLorentz d).proj 0 e₀)) :=
    (hslope.comp htk_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [zero_add, zero_smul, proj_zero, hpos_val k, sub_zero, smul_smul,
        inv_mul_cancel₀ (htk_pos k).ne', one_smul]
  have hlim2 : Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1)))) atTop
      (𝓝 (fderiv ℝ (euclideanLorentz d).proj 0 e₀)) :=
    (hslope.comp hntk_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [zero_add, zero_smul, proj_zero, hneg_val k, sub_zero, smul_zero]
  have hf1 : fderiv ℝ (euclideanLorentz d).proj 0 e₀ = e₀ :=
    tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hf2 : fderiv ℝ (euclideanLorentz d).proj 0 e₀ = 0 :=
    tendsto_nhds_unique hlim2 tendsto_const_nhds
  have h10 : (1 : ℝ) = 0 := by
    simpa [he0_zero] using
      congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) (hf1.symm.trans hf2)
  exact one_ne_zero h10

/-- `(euclideanLorentz d).proj` is not differentiable at any point of `K_d.boundaryPos`. -/
theorem not_differentiableAt_euclideanLorentz_proj_of_mem_boundaryPos {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ (euclideanLorentz d).boundaryPos) :
    ¬ DifferentiableAt ℝ (euclideanLorentz d).proj z := by
  intro hdiff
  obtain ⟨hz_eq, _⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hz
  obtain ⟨hr_pos, _⟩ := socTail_ne_zero_of_mem_boundaryPos hz
  set r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
  set dvec : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.cons (1 : ℝ) (-(r⁻¹ • socTail z.ofLp)))
  have hderiv : HasDerivAt (fun t : ℝ ↦ (euclideanLorentz d).proj (z + t • dvec))
      (fderiv ℝ (euclideanLorentz d).proj z dvec) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ z + t • dvec) dvec 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dvec).const_add z
    have hdiffz : HasFDerivAt (euclideanLorentz d).proj
        (fderiv ℝ (euclideanLorentz d).proj z) (z + (0 : ℝ) • dvec) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hdiffz.comp_hasDerivAt 0 hl
  have hslope := hderiv.tendsto_slope_zero
  let tk : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ by positivity
  have htk_lt : ∀ k, tk k < r := fun k ↦ div_lt_self hr_pos (by linarith)
  have h0_lim : Tendsto tk atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ r * (1 / ((((k + 1 : ℕ) : ℝ)) + 1))) atTop (𝓝 (r * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at ht
    exact ht.congr fun k ↦ by
      dsimp [tk]; rw [one_div, div_eq_mul_inv]; congr 2; push_cast; ring
  have htk_lim : Tendsto tk atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0_lim, .of_forall fun k ↦ (htk_pos k).ne'⟩
  have hntk_lim : Tendsto (fun k ↦ -tk k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using h0_lim.neg,
        .of_forall fun k ↦ (neg_lt_zero.mpr (htk_pos k)).ne⟩
  have hz_mem : (euclideanLorentz d).proj z = z :=
    proj_of_mem (mem_euclideanLorentz_iff.mpr hz_eq.le)
  have htail_scale : ∀ t : ℝ, WithLp.toLp 2 (socTail (z + t • dvec).ofLp) =
      (1 - t * r⁻¹) • WithLp.toLp 2 (socTail z.ofLp) := fun t ↦ by
    ext i; simp [dvec, socTail_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpos_val : ∀ k, (euclideanLorentz d).proj (z + tk k • dvec) = z + tk k • dvec := fun k ↦
    proj_of_mem (mem_euclideanLorentz_iff.mpr <| by
      have h1r : 0 ≤ 1 - tk k * r⁻¹ := by
        rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hr_pos]
        exact (htk_lt k).le
      rw [htail_scale (tk k), norm_smul, Real.norm_of_nonneg h1r]
      change (1 - tk k * r⁻¹) * r ≤ z 0 + tk k * dvec 0
      have hd0 : dvec 0 = 1 := rfl
      have hsub : (1 - tk k * r⁻¹) * r = r - tk k := by field_simp [hr_pos.ne']
      rw [hd0, mul_one, hsub, ← hz_eq]
      linarith [htk_pos k])
  have hneg_val : ∀ k, (euclideanLorentz d).proj (z + (-tk k) • dvec) = z := fun k ↦ by
    have htk := htk_pos k
    have h1r : 0 ≤ 1 - (-tk k) * r⁻¹ := by rw [neg_mul, sub_neg_eq_add]; positivity
    have hnorm_tail : ‖WithLp.toLp 2 (socTail (z + (-tk k) • dvec).ofLp)‖ = r + tk k := by
      rw [htail_scale (-tk k), norm_smul, Real.norm_of_nonneg h1r]
      change (1 - (-tk k) * r⁻¹) * r = r + tk k
      field_simp [hr_pos.ne']; ring
    have hhead : (z + (-tk k) • dvec) 0 = r - tk k := by
      change z 0 + (-tk k) * (1 : ℝ) = r - tk k
      rw [← hz_eq]; ring
    simp only [euclideanLorentz_proj_eq, hnorm_tail, hhead]
    split_ifs <;> [linarith; linarith; skip]
    rw [show (r - tk k + (r + tk k)) / 2 = r by ring]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [hz_eq]
    · have hrt_ne : r + tk k ≠ 0 := by linarith
      have htj : socTail (z + (-tk k) • dvec).ofLp j = (1 - (-tk k) * r⁻¹) * z j.succ := by
        have h' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (htail_scale (-tk k))
        simpa [PiLp.smul_apply, smul_eq_mul, socTail_apply] using h'
      simp only [PiLp.smul_apply, socCoordEquiv_apply_succ, WithLp.toLp_snd, smul_eq_mul]
      change r * ((r + tk k)⁻¹ * socTail (z + (-tk k) • dvec).ofLp j) = z j.succ
      rw [htj]
      field_simp [hr_pos.ne', hrt_ne]; ring
  have hlim1 : Tendsto (fun _ : ℕ ↦ dvec) atTop
      (𝓝 (fderiv ℝ (euclideanLorentz d).proj z dvec)) :=
    (hslope.comp htk_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [zero_add, zero_smul, add_zero, hpos_val k, hz_mem, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (htk_pos k).ne', one_smul]
  have hlim2 : Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1)))) atTop
      (𝓝 (fderiv ℝ (euclideanLorentz d).proj z dvec)) :=
    (hslope.comp hntk_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [zero_add, zero_smul, add_zero, hneg_val k, hz_mem, sub_self, smul_zero]
  have hf1 : fderiv ℝ (euclideanLorentz d).proj z dvec = dvec :=
    tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hf2 : fderiv ℝ (euclideanLorentz d).proj z dvec = 0 :=
    tendsto_nhds_unique hlim2 tendsto_const_nhds
  have h10 : (1 : ℝ) = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) (hf1.symm.trans hf2)
  exact one_ne_zero h10

/-- `(euclideanLorentz d).proj` is not differentiable at any point of `-K_d.boundaryPos`. -/
theorem not_differentiableAt_euclideanLorentz_proj_of_neg_mem_boundaryPos {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : -z ∈ (euclideanLorentz d).boundaryPos) :
    ¬ DifferentiableAt ℝ (euclideanLorentz d).proj z := fun hdiff ↦
  not_differentiableAt_euclideanLorentz_proj_of_mem_boundaryPos hz
    ((differentiableAt_euclideanLorentz_proj_neg_iff z).mpr hdiff)

/-- Complete characterization of differentiability of `(euclideanLorentz d).proj`:
`(euclideanLorentz d).proj` is Fréchet differentiable at `z` if and only if `z` lies in one of the
three open regions `interior K_d`, `interior (-K_d)`, or `(K_d ∪ -K_d)ᶜ`. -/
theorem differentiableAt_euclideanLorentz_proj_iff {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    DifferentiableAt ℝ (euclideanLorentz d).proj z ↔
      ‖WithLp.toLp 2 (socTail z.ofLp)‖ < z 0 ∨
        ‖WithLp.toLp 2 (socTail z.ofLp)‖ < -z 0 ∨
        |z 0| < ‖WithLp.toLp 2 (socTail z.ofLp)‖ := by
  constructor
  · intro hdiff
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hr_eq : ‖WithLp.toLp 2 (socTail z.ofLp)‖ = |z 0| :=
      le_antisymm h3 (abs_le.mpr ⟨by linarith, h1⟩)
    by_cases hz0 : z = 0
    · subst hz0; exact not_differentiableAt_euclideanLorentz_proj_zero d hdiff
    · by_cases hpos : 0 ≤ z 0
      · rw [abs_of_nonneg hpos] at hr_eq
        exact not_differentiableAt_euclideanLorentz_proj_of_mem_boundaryPos
          (mem_boundaryPos_euclideanLorentz_iff.mpr ⟨hr_eq, hz0⟩) hdiff
      · rw [abs_of_neg (not_le.mp hpos)] at hr_eq
        have hbd : -z ∈ (euclideanLorentz d).boundaryPos := by
          rw [mem_boundaryPos_euclideanLorentz_iff, norm_toLp_socTail_neg, PiLp.neg_apply]
          exact ⟨hr_eq, neg_ne_zero.mpr hz0⟩
        exact not_differentiableAt_euclideanLorentz_proj_of_neg_mem_boundaryPos hbd hdiff
  · rintro (h1 | h2 | h3)
    · exact (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
        (mem_interior_euclideanLorentz_iff.mpr h1)).differentiableAt
    · exact (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg
        (mem_interior_neg_euclideanLorentz_iff.mpr h2)).differentiableAt
    · exact (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior
        (mem_exterior_euclideanLorentz_iff.mpr h3)).differentiableAt

end Differentiability

/-! ### 3. Complete Bouligand Limiting Jacobian Classification (`[HA05]`, `[SU03]`) -/

section BouligandJacobian

private lemma exists_subseq_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ k in atTop, p k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, p (φ k) := by
  have hp' : ∀ N : ℕ, ∃ k ≥ N, p k := frequently_atTop.mp hp
  choose next hge hnext using hp'
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun k ↦ ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hge (φ n + 1))
  · cases k with
    | zero => exact hnext 0
    | succ m => exact hnext (φ m + 1)

private lemma hasStrictFDerivAt_exterior_fderiv_eq {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ) :
    fderiv ℝ (euclideanLorentz d).proj z =
      let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
      lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp) :=
  (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior hz).hasFDerivAt.fderiv

private lemma tendsto_socTail_unit {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin (d + 1))}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hu : Tendsto u atTop (𝓝 z))
    (hr_ne : ‖WithLp.toLp 2 (socTail z.ofLp)‖ ≠ 0) :
    Tendsto
      (fun k ↦ ‖WithLp.toLp 2 (socTail (u k).ofLp)‖⁻¹ • socTail (u k).ofLp)
      atTop (𝓝 (‖WithLp.toLp 2 (socTail z.ofLp)‖⁻¹ • socTail z.ofLp)) := by
  have htail_fn : Tendsto (fun k ↦ socTail (u k).ofLp) atTop (𝓝 (socTail z.ofLp)) :=
    tendsto_pi_nhds.mpr fun i ↦ ((PiLp.continuous_apply 2 _ i.succ).tendsto z).comp hu
  have hnorm : Tendsto (fun k ↦ ‖WithLp.toLp 2 (socTail (u k).ofLp)‖) atTop
      (𝓝 ‖WithLp.toLp 2 (socTail z.ofLp)‖) :=
    ((continuous_norm.comp (PiLp.continuous_toLp 2 _)).tendsto _).comp htail_fn
  exact (hnorm.inv₀ hr_ne).smul htail_fn

private lemma norm_toLp_eq_one_of_dotProduct {d : ℕ} {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :
    ‖WithLp.toLp 2 w‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖w i‖ ^ 2 = 1 := by
    simpa [dotProduct, sq, Real.norm_eq_abs] using hw
  rw [hsum, Real.sqrt_one]

private lemma dotProduct_eq_one_of_norm {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    w.ofLp ⬝ᵥ w.ofLp = 1 := by
  have h1 : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [dotProduct, sq, Real.norm_eq_abs] using h1

/-- Bouligand limiting Jacobian on `interior K_d` (`[HA05]` Prop 4.8(b)): `∂_B P(z) = {1}`. -/
theorem bouligandJacobian_euclideanLorentz_proj_of_mem_interior {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    bouligandJacobian (euclideanLorentz d).proj z = {1} :=
  (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior hz).bouligandJacobian_eq_singleton

/-- Bouligand limiting Jacobian on `interior (-K_d)` (`[HA05]` Prop 4.8(a)): `∂_B P(z) = {0}`. -/
theorem bouligandJacobian_euclideanLorentz_proj_of_mem_interior_neg {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    bouligandJacobian (euclideanLorentz d).proj z = {0} :=
  (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg hz).bouligandJacobian_eq_singleton

/-- Bouligand limiting Jacobian on the exterior `(K_d ∪ -K_d)ᶜ` (`[HA05]` Prop 4.8(c)):
`∂_B P(z) = {lorentzProjJacobianCLM (z 0 / ‖z̄‖) (‖z̄‖⁻¹ • z̄)}`. -/
theorem bouligandJacobian_euclideanLorentz_proj_of_mem_exterior {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ) :
    let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
    bouligandJacobian (euclideanLorentz d).proj z =
      {lorentzProjJacobianCLM (z 0 / r) (r⁻¹ • socTail z.ofLp)} :=
  (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior hz).bouligandJacobian_eq_singleton

/-- Bouligand limiting Jacobian on the positive boundary `K_d.boundaryPos` (`[HA05]` Prop 4.8(d)):
`∂_B P(z) = {1, lorentzProjJacobianCLM 1 (‖z̄‖⁻¹ • z̄)}`. -/
theorem bouligandJacobian_euclideanLorentz_proj_of_mem_boundaryPos {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ (euclideanLorentz d).boundaryPos) :
    let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
    bouligandJacobian (euclideanLorentz d).proj z =
      {1, lorentzProjJacobianCLM 1 (r⁻¹ • socTail z.ofLp)} := by
  intro r
  obtain ⟨hz_eq, _⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hz
  obtain ⟨hr_pos, _⟩ := socTail_ne_zero_of_mem_boundaryPos hz
  ext M
  simp only [mem_bouligandJacobian_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, huz, hud, huf⟩
    have hhead : Tendsto (fun k ↦ u k 0) atTop (𝓝 (z 0)) :=
      (PiLp.continuous_apply 2 _ 0).tendsto z |>.comp huz
    have hev_head : ∀ᶠ k in atTop, 0 < u k 0 := hhead.eventually (Ioi_mem_nhds (hz_eq ▸ hr_pos))
    by_cases hfreq : ∃ᶠ k in atTop, ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ < u k 0
    · left
      obtain ⟨φ, hφ_mono, hφ⟩ := exists_subseq_of_frequently hfreq
      have hfd : ∀ k, fderiv ℝ (euclideanLorentz d).proj (u (φ k)) = 1 := fun k ↦
        (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
          (mem_interior_euclideanLorentz_iff.mpr (hφ k))).hasFDerivAt.fderiv
      exact tendsto_nhds_unique (huf.comp hφ_mono.tendsto_atTop)
        (tendsto_const_nhds.congr fun k ↦ (hfd k).symm)
    · right
      rw [Filter.not_frequently] at hfreq
      have hev_ext : ∀ᶠ k in atTop, |u k 0| < ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ := by
        filter_upwards [hev_head, hfreq] with k hk_pos hk_not
        rcases (differentiableAt_euclideanLorentz_proj_iff (u k)).mp (hud k) with h1 | h2 | h3
        · exact absurd h1 hk_not
        · exfalso; linarith [norm_nonneg (WithLp.toLp 2 (socTail (u k).ofLp))]
        · exact h3
      have htail : Tendsto (fun k ↦ WithLp.toLp 2 (socTail (u k).ofLp)) atTop
          (𝓝 (WithLp.toLp 2 (socTail z.ofLp))) :=
        (socTailCLM d).continuous.tendsto z |>.comp huz
      have hxi : Tendsto (fun k ↦ u k 0 / ‖WithLp.toLp 2 (socTail (u k).ofLp)‖) atTop (𝓝 1) := by
        have hd := hhead.div htail.norm hr_pos.ne'
        rwa [← hz_eq, div_self hr_pos.ne'] at hd
      have hw := tendsto_socTail_unit huz hr_pos.ne'
      have hlim_clm := (continuous_lorentzProjJacobianCLM.tendsto (1, r⁻¹ • socTail z.ofLp)).comp
        (hxi.prodMk_nhds hw)
      have hsame : Tendsto (fun k ↦ fderiv ℝ (euclideanLorentz d).proj (u k)) atTop
          (𝓝 (lorentzProjJacobianCLM 1 (r⁻¹ • socTail z.ofLp))) :=
        hlim_clm.congr' (hev_ext.mono fun k hk ↦
          (hasStrictFDerivAt_exterior_fderiv_eq (mem_exterior_euclideanLorentz_iff.mpr hk)).symm)
      exact tendsto_nhds_unique huf hsame
  · rintro (rfl | rfl)
    · let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
      let u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ z + ((k : ℝ) + 1)⁻¹ • e₀
      have hlim : Tendsto u atTop (𝓝 z) := by
        simpa [u] using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀)
      have hint : ∀ k, u k ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
        fun k ↦ mem_interior_euclideanLorentz_iff.mpr <| by
          have htail : WithLp.toLp 2 (socTail (u k).ofLp) = WithLp.toLp 2 (socTail z.ofLp) := by
            ext i; simp [u, e₀, socTail_apply]
          have hhead : (u k) 0 = z 0 + ((k : ℝ) + 1)⁻¹ := by simp [u, e₀]
          rw [htail, hhead, hz_eq]
          linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      exact ⟨u, hlim,
        fun k ↦ (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior (hint k)).differentiableAt,
        tendsto_const_nhds.congr fun k ↦
          ((hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
            (hint k)).hasFDerivAt.fderiv).symm⟩
    · let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
      let δ : ℕ → ℝ := fun k ↦ min (r / 2) ((k : ℝ) + 1)⁻¹
      let u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ z - δ k • e₀
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ lt_min (half_pos hr_pos) (by positivity)
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ (hδ_pos k).le) (fun k ↦ min_le_right _ _)
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlim : Tendsto u atTop (𝓝 z) := by
        simpa [u] using tendsto_const_nhds.sub (hδ_lim.smul_const e₀)
      have htail : ∀ k, WithLp.toLp 2 (socTail (u k).ofLp) = WithLp.toLp 2 (socTail z.ofLp) :=
        fun k ↦ by ext i; simp [u, e₀, socTail_apply]
      have hhead : ∀ k, (u k) 0 = r - δ k := fun k ↦ by simp [u, e₀, ← hz_eq]; rfl
      have hext : ∀ k, u k ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
          -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ := fun k ↦
        mem_exterior_euclideanLorentz_iff.mpr <| by
          rw [htail k, hhead k, abs_of_pos (by linarith [min_le_left (r / 2) ((k : ℝ) + 1)⁻¹])]
          change r - δ k < r; linarith [hδ_pos k]
      refine ⟨u, hlim,
        fun k ↦ (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior (hext k)).differentiableAt,
        ?_⟩
      have hxi : Tendsto (fun k ↦ (u k) 0 / ‖WithLp.toLp 2 (socTail (u k).ofLp)‖) atTop (𝓝 1) := by
        have h' := ((tendsto_const_nhds (x := r)).sub hδ_lim).div_const r
        rw [sub_zero, div_self hr_pos.ne'] at h'
        exact h'.congr fun k ↦ by rw [htail k, hhead k]
      have hwt := tendsto_socTail_unit hlim hr_pos.ne'
      have hlim_clm := (continuous_lorentzProjJacobianCLM.tendsto (1, r⁻¹ • socTail z.ofLp)).comp
        (hxi.prodMk_nhds hwt)
      exact hlim_clm.congr fun k ↦ (hasStrictFDerivAt_exterior_fderiv_eq (hext k)).symm

/-- Bouligand limiting Jacobian on `-K_d.boundaryPos` (`[HA05]` Prop 4.8(e)):
`∂_B P(z) = {0, lorentzProjJacobianCLM (-1) (‖z̄‖⁻¹ • z̄)}` whenever `-z ∈ K_d.boundaryPos`. -/
theorem bouligandJacobian_euclideanLorentz_proj_of_neg_mem_boundaryPos {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : -z ∈ (euclideanLorentz d).boundaryPos) :
    let r := ‖WithLp.toLp 2 (socTail z.ofLp)‖
    bouligandJacobian (euclideanLorentz d).proj z =
      {0, lorentzProjJacobianCLM (-1) (r⁻¹ • socTail z.ofLp)} := by
  intro r
  have hzneg : z = -(-z) := (neg_neg z).symm
  have hbou := bouligandJacobian_euclideanLorentz_proj_of_mem_boundaryPos hz
  dsimp only at hbou
  rw [norm_toLp_socTail_neg, socTail_neg, smul_neg] at hbou
  conv_lhs => rw [hzneg]
  rw [bouligandJacobian_euclideanLorentz_proj_neg (-z), hbou, image_pair, sub_self,
    ← one_sub_lorentzProjJacobianCLM_neg (-1) (r⁻¹ • socTail z.ofLp), neg_neg]

private lemma mem_bouligandJacobian_zero_mp {d : ℕ}
    {M : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hM : M ∈ bouligandJacobian (euclideanLorentz d).proj 0) :
    (M = 0 ∨ M = 1) ∨
      ∃ (ξ : ℝ) (w : Fin d → ℝ), |ξ| ≤ 1 ∧ w ⬝ᵥ w = 1 ∧ M = lorentzProjJacobianCLM ξ w := by
  obtain ⟨u, _, hud, huf⟩ := mem_bouligandJacobian_iff.mp hM
  by_cases hfreq1 : ∃ᶠ k in atTop, ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ < u k 0
  · left; right
    obtain ⟨φ, hφ_mono, hφ⟩ := exists_subseq_of_frequently hfreq1
    exact tendsto_nhds_unique (huf.comp hφ_mono.tendsto_atTop)
      (tendsto_const_nhds.congr fun k ↦
        ((hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
          (mem_interior_euclideanLorentz_iff.mpr (hφ k))).hasFDerivAt.fderiv).symm)
  · rw [Filter.not_frequently] at hfreq1
    by_cases hfreq2 : ∃ᶠ k in atTop, ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ < -(u k 0)
    · left; left
      obtain ⟨φ, hφ_mono, hφ⟩ := exists_subseq_of_frequently hfreq2
      exact tendsto_nhds_unique (huf.comp hφ_mono.tendsto_atTop)
        (tendsto_const_nhds.congr fun k ↦
          ((hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg
            (mem_interior_neg_euclideanLorentz_iff.mpr (hφ k))).hasFDerivAt.fderiv).symm)
    · right
      rw [Filter.not_frequently] at hfreq2
      have hdom : ∃ᶠ k in atTop, |u k 0| < ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ := by
        refine ((hfreq1.and hfreq2).mono fun k ⟨hk1, hk2⟩ ↦ ?_).frequently
        rcases (differentiableAt_euclideanLorentz_proj_iff (u k)).mp (hud k) with h1 | h2 | h3
        · exact absurd h1 hk1
        · exact absurd h2 hk2
        · exact h3
      obtain ⟨φ, hφ_mono, hφ⟩ := exists_subseq_of_frequently hdom
      let v : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ u (φ k)
      let rk : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (socTail (v k).ofLp)‖
      let ξk : ℕ → ℝ := fun k ↦ (v k 0) / rk k
      let wk : ℕ → EuclideanSpace ℝ (Fin d) :=
        fun k ↦ (rk k)⁻¹ • WithLp.toLp 2 (socTail (v k).ofLp)
      have hpair : ∀ k, (ξk k, wk k) ∈
          Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun k ↦ by
        have hrk_pos : 0 < rk k := (abs_nonneg _).trans_lt (hφ k)
        refine ⟨?_, ?_⟩
        · rw [mem_Icc, ← abs_le]
          dsimp only [ξk]
          rw [abs_div, abs_of_pos hrk_pos, div_le_one hrk_pos]
          exact (hφ k).le
        · dsimp only [wk]
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.mpr hrk_pos.le)]
          change (rk k)⁻¹ * rk k = 1
          exact inv_mul_cancel₀ hrk_pos.ne'
      have hcpt : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        isCompact_Icc.prod (isCompact_sphere 0 1)
      obtain ⟨⟨ξ, w⟩, hmem, ψ, hψ_mono, hlim⟩ := hcpt.tendsto_subseq hpair
      have hw_dot : w.ofLp ⬝ᵥ w.ofLp = 1 :=
        dotProduct_eq_one_of_norm (by simpa [Metric.mem_sphere, dist_zero_right] using hmem.2)
      rw [nhds_prod_eq] at hlim
      have hξ_lim : Tendsto (fun k ↦ ξk (ψ k)) atTop (𝓝 ξ) := by
        have ht := tendsto_fst.comp hlim; exact ht
      have hw_lim : Tendsto (fun k ↦ (wk (ψ k)).ofLp) atTop (𝓝 w.ofLp) :=
        tendsto_pi_nhds.mpr fun i ↦
          ((PiLp.continuous_apply 2 _ i).tendsto w).comp (tendsto_snd.comp hlim)
      have hlim_clm :=
        (continuous_lorentzProjJacobianCLM.tendsto (ξ, w.ofLp)).comp (hξ_lim.prodMk_nhds hw_lim)
      have hfd_sub : ∀ k, fderiv ℝ (euclideanLorentz d).proj (v (ψ k)) =
          lorentzProjJacobianCLM (ξk (ψ k)) (wk (ψ k)).ofLp := fun k ↦
        hasStrictFDerivAt_exterior_fderiv_eq (mem_exterior_euclideanLorentz_iff.mpr (hφ (ψ k)))
      have hMeq : M = lorentzProjJacobianCLM ξ w.ofLp :=
        tendsto_nhds_unique ((huf.comp hφ_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop)
          (hlim_clm.congr fun k ↦ (hfd_sub k).symm)
      exact ⟨ξ, w.ofLp, abs_le.mpr hmem.1, hw_dot, hMeq⟩

private lemma zero_mem_bouligandJacobian_zero (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) ∈
      bouligandJacobian (euclideanLorentz d).proj 0 := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ -(((k : ℝ) + 1)⁻¹ • e₀)
  have hlim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀).neg
  have hint : ∀ k, u k ∈
      interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := fun k ↦
    mem_interior_neg_euclideanLorentz_iff.mpr <| by
      have htail : WithLp.toLp 2 (socTail (u k).ofLp) = 0 := by
        ext i; simp [u, e₀, socTail_apply]
      have hhead : (u k) 0 = -((k : ℝ) + 1)⁻¹ := by
        simp [u, e₀]
      rw [htail, norm_zero, hhead, neg_neg]
      positivity
  exact mem_bouligandJacobian_iff.mpr ⟨u, hlim,
    fun k ↦ (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg (hint k)).differentiableAt,
    tendsto_const_nhds.congr fun k ↦
      ((hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg
        (hint k)).hasFDerivAt.fderiv).symm⟩

private lemma one_mem_bouligandJacobian_zero (d : ℕ) :
    (1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) ∈
      bouligandJacobian (euclideanLorentz d).proj 0 := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ ((k : ℝ) + 1)⁻¹ • e₀
  have hlim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
  have hint : ∀ k, u k ∈
      interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun k ↦
    mem_interior_euclideanLorentz_iff.mpr <| by
      have htail : WithLp.toLp 2 (socTail (u k).ofLp) = 0 := by
        ext i; simp [u, e₀, socTail_apply]
      have hhead : (u k) 0 = ((k : ℝ) + 1)⁻¹ := by
        simp [u, e₀]
      rw [htail, norm_zero, hhead]
      positivity
  exact mem_bouligandJacobian_iff.mpr ⟨u, hlim,
    fun k ↦ (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior (hint k)).differentiableAt,
    tendsto_const_nhds.congr fun k ↦
      ((hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
        (hint k)).hasFDerivAt.fderiv).symm⟩

private lemma lorentzProjJacobianCLM_mem_bouligandJacobian_zero {d : ℕ}
    {ξ : ℝ} {w : Fin d → ℝ} (hξ : |ξ| ≤ 1) (hw : w ⬝ᵥ w = 1) :
    lorentzProjJacobianCLM ξ w ∈ bouligandJacobian (euclideanLorentz d).proj 0 := by
  let α : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  let rk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let u : ℕ → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun k ↦ rk k • WithLp.toLp 2 (Fin.cons (α k * ξ) w)
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    dsimp [α]; rw [sub_pos, inv_lt_one₀ (by linarith)]; linarith
  have hα_lt : ∀ k, α k < 1 := fun k ↦ by
    dsimp [α]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  have hrk_pos : ∀ k, 0 < rk k := fun k ↦ by dsimp [rk]; positivity
  have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := norm_toLp_eq_one_of_dotProduct hw
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have h' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
    simpa [α] using tendsto_const_nhds.sub h'
  have hrk_lim : Tendsto rk atTop (𝓝 0) := by
    simpa [rk, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto u atTop (𝓝 0) := by
    have hvec : Tendsto (fun k ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (α k * ξ) w)) atTop
        (𝓝 (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (1 * ξ) w))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).tendsto _ |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      refine Fin.cases (hα_lim.mul tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) i
    simpa [u] using hrk_lim.smul hvec
  have htail_eq : ∀ k, WithLp.toLp 2 (socTail (u k).ofLp) = rk k • WithLp.toLp 2 w :=
    fun k ↦ by ext i; simp [u, socTail_apply]
  have htail_norm : ∀ k, ‖WithLp.toLp 2 (socTail (u k).ofLp)‖ = rk k := fun k ↦ by
    rw [htail_eq k, norm_smul, Real.norm_of_nonneg (hrk_pos k).le, hw_norm, mul_one]
  have hhead : ∀ k, u k 0 = rk k * (α k * ξ) := fun k ↦ by simp [u]
  have hext : ∀ k, u k ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ := fun k ↦
    mem_exterior_euclideanLorentz_iff.mpr <| by
      rw [htail_norm k, hhead k, abs_mul, abs_of_pos (hrk_pos k), abs_mul,
        abs_of_pos (hα_pos k)]
      calc rk k * (α k * |ξ|) ≤ rk k * (α k * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hξ (hα_pos k).le) (hrk_pos k).le
        _ < rk k * 1 := by
            rw [mul_one]
            exact mul_lt_mul_of_pos_left (hα_lt k) (hrk_pos k)
        _ = rk k := mul_one _
  refine mem_bouligandJacobian_iff.mpr ⟨u, hlim,
    fun k ↦ (hasStrictFDerivAt_euclideanLorentz_proj_of_mem_exterior (hext k)).differentiableAt, ?_⟩
  have hpair_lim : Tendsto (fun k ↦ (α k * ξ, w)) atTop (𝓝 (ξ, w)) := by
    have h1 : Tendsto (fun k ↦ α k * ξ) atTop (𝓝 ξ) := by
      simpa only [one_mul] using hα_lim.mul (tendsto_const_nhds (x := ξ))
    exact h1.prodMk_nhds (tendsto_const_nhds (x := w))
  refine ((continuous_lorentzProjJacobianCLM.tendsto (ξ, w)).comp hpair_lim).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hasStrictFDerivAt_exterior_fderiv_eq (hext k)]
  congr 1
  · rw [htail_norm k, hhead k]; exact (mul_div_cancel_left₀ _ (hrk_pos k).ne').symm
  · rw [htail_norm k]; ext i; simp [u, socTail_apply]; field_simp [(hrk_pos k).ne']

/-- Bouligand limiting Jacobian at the origin `0` (`[HA05]` Prop 4.8(f)), uniformly for all
`d : ℕ` (including `d = 0`):
`∂_B P(0) = {0, 1} ∪ {lorentzProjJacobianCLM ξ w | |ξ| ≤ 1 ∧ w ⬝ᵥ w = 1}`. -/
theorem bouligandJacobian_euclideanLorentz_proj_zero (d : ℕ) :
    bouligandJacobian (euclideanLorentz d).proj 0 =
      ({(0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _), 1} ∪
        {M | ∃ (ξ : ℝ) (w : Fin d → ℝ),
          |ξ| ≤ 1 ∧ w ⬝ᵥ w = 1 ∧ M = lorentzProjJacobianCLM ξ w}) := by
  ext M
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  refine ⟨mem_bouligandJacobian_zero_mp, ?_⟩
  rintro ((rfl | rfl) | ⟨ξ, w, hξ, hw, rfl⟩)
  · exact zero_mem_bouligandJacobian_zero d
  · exact one_mem_bouligandJacobian_zero d
  · exact lorentzProjJacobianCLM_mem_bouligandJacobian_zero hξ hw

end BouligandJacobian

/-! ### 4. Clarke Generalized Jacobian Spectral Properties & Negated-Cone Subgradients -/

section ClarkeSpectral

private lemma posSemidef_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x ↦ ?_
  rw [star_trivial, Matrix.one_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma posSemidef_add_smul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • A + b • B).PosSemidef := by
  have hH : (a • A + b • B).IsHermitian := by
    have hAt : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hBt : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    rw [Matrix.isHermitian_iff_isSymm]
    change (a • A + b • B)ᵀ = a • A + b • B
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hAt, hBt]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hA.dotProduct_mulVec_nonneg x))
    (mul_nonneg hb (hB.dotProduct_mulVec_nonneg x))

private def lorentzProjJacobianSpec (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
  {L | L.adjoint = L ∧
    (euclideanCLMToMatrix (d + 1) (d + 1) L).PosSemidef ∧
    (1 - euclideanCLMToMatrix (d + 1) (d + 1) L).PosSemidef}

private lemma isClosed_lorentzProjJacobianSpec (d : ℕ) :
    IsClosed (lorentzProjJacobianSpec d) := by
  have h1 : IsClosed {L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _ | L.adjoint = L} :=
    isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id
  have hcontMat : Continuous
      (euclideanCLMToMatrix (d + 1) (d + 1) :
        (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
    (euclideanCLMToMatrix (d + 1) (d + 1)).toLinearMap.continuous_of_finiteDimensional
  have h2 : IsClosed
      {L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _ |
        (euclideanCLMToMatrix (d + 1) (d + 1) L).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage hcontMat
  have h3 : IsClosed
      {L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _ |
        (1 - euclideanCLMToMatrix (d + 1) (d + 1) L).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (continuous_const.sub hcontMat)
  exact h1.inter (h2.inter h3)

private lemma convex_lorentzProjJacobianSpec (d : ℕ) :
    Convex ℝ (lorentzProjJacobianSpec d) := by
  rintro A ⟨hA_adj, hA_psd, hA_one⟩ B ⟨hB_adj, hB_psd, hB_one⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro w
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [← ContinuousLinearMap.adjoint_inner_left A, ← ContinuousLinearMap.adjoint_inner_left B,
      hA_adj, hB_adj]
  · rw [map_add, map_smul, map_smul]
    exact posSemidef_add_smul hA_psd hB_psd ha hb
  · rw [map_add, map_smul, map_smul]
    have hsplit :
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) -
          (a • euclideanCLMToMatrix (d + 1) (d + 1) A +
            b • euclideanCLMToMatrix (d + 1) (d + 1) B) =
          a • (1 - euclideanCLMToMatrix (d + 1) (d + 1) A) +
            b • (1 - euclideanCLMToMatrix (d + 1) (d + 1) B) := by
      conv_lhs => rw [← one_smul ℝ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), ← hab, add_smul]
      rw [smul_sub, smul_sub]
      abel
    rw [hsplit]
    exact posSemidef_add_smul hA_one hB_one ha hb

private lemma fderiv_proj_mem_lorentzProjJacobianSpec {d : ℕ}
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : DifferentiableAt ℝ (euclideanLorentz d).proj y) :
    fderiv ℝ (euclideanLorentz d).proj y ∈ lorentzProjJacobianSpec d := by
  rcases (differentiableAt_euclideanLorentz_proj_iff y).mp hy with h1 | h2 | h3
  · rw [(hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior
      (mem_interior_euclideanLorentz_iff.mpr h1)).hasFDerivAt.fderiv]
    refine ⟨ContinuousLinearMap.ext fun w ↦ ext_inner_right ℝ fun v ↦
      (ContinuousLinearMap.adjoint_inner_left _ _ _).trans rfl, ?_, ?_⟩
    · rw [euclideanCLMToMatrix_one]; exact posSemidef_one
    · rw [euclideanCLMToMatrix_one, sub_self]; exact Matrix.PosSemidef.zero
  · rw [(hasStrictFDerivAt_euclideanLorentz_proj_of_mem_interior_neg
      (mem_interior_neg_euclideanLorentz_iff.mpr h2)).hasFDerivAt.fderiv]
    refine ⟨ContinuousLinearMap.ext fun w ↦ ext_inner_right ℝ fun v ↦ ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.adjoint_inner_left]; simp
    · rw [map_zero]; exact Matrix.PosSemidef.zero
    · rw [map_zero, sub_zero]; exact posSemidef_one
  · have hext := mem_exterior_euclideanLorentz_iff.mpr h3
    rw [hasStrictFDerivAt_exterior_fderiv_eq hext]
    set r := ‖WithLp.toLp 2 (socTail y.ofLp)‖
    have hr_pos : 0 < r := (abs_nonneg (y 0)).trans_lt h3
    have hξ : |y 0 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact h3.le
    have hw : (r⁻¹ • socTail y.ofLp) ⬝ᵥ (r⁻¹ • socTail y.ofLp) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_toLp_socTail_sq y.ofLp]
      change r⁻¹ * (r⁻¹ * r ^ 2) = 1
      field_simp [hr_pos.ne']
    have habs := abs_le.mp hξ
    refine ⟨lorentzProjJacobianCLM_adjoint _ _, ?_, ?_⟩
    · rw [euclideanCLMToMatrix_lorentzProjJacobianCLM]
      exact Matrix.posSemidef_lorentzProjJacobian habs.1 hw
    · rw [euclideanCLMToMatrix_lorentzProjJacobianCLM]
      exact Matrix.posSemidef_one_sub_lorentzProjJacobian habs.2 hw

private lemma clarkeJacobian_proj_subset_lorentzProjJacobianSpec (d : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    clarkeJacobian (euclideanLorentz d).proj z ⊆ lorentzProjJacobianSpec d := by
  refine convexHull_min ?_ (convex_lorentzProjJacobianSpec d)
  rintro L ⟨u, _, hud, huf⟩
  exact (isClosed_lorentzProjJacobianSpec d).mem_of_tendsto huf
    (.of_forall fun k ↦ fderiv_proj_mem_lorentzProjJacobianSpec (hud k))

/-- Every `V ∈ clarkeJacobian (euclideanLorentz d).proj z` is self-adjoint (`V.adjoint = V`). -/
theorem adjoint_eq_self_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) :
    V.adjoint = V :=
  (clarkeJacobian_proj_subset_lorentzProjJacobianSpec d z hV).1

/-- Every `V ∈ clarkeJacobian (euclideanLorentz d).proj z` has a positive semidefinite Euclidean
matrix representation. -/
theorem posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) :
    (euclideanCLMToMatrix (d + 1) (d + 1) V).PosSemidef :=
  (clarkeJacobian_proj_subset_lorentzProjJacobianSpec d z hV).2.1

/-- Every `V ∈ clarkeJacobian (euclideanLorentz d).proj z` satisfies `0 ⪯ M ⪯ 1`: specifically,
`1 - euclideanCLMToMatrix (d + 1) (d + 1) V` is positive semidefinite. -/
theorem posSemidef_one_sub_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) :
    (1 - euclideanCLMToMatrix (d + 1) (d + 1) V).PosSemidef :=
  (clarkeJacobian_proj_subset_lorentzProjJacobianSpec d z hV).2.2

/-- Quadratic-form contraction bounds `0 ≤ ⟪u, V u⟫_ℝ ≤ ‖u‖ ^ 2` for every Clarke subgradient
`V ∈ clarkeJacobian (euclideanLorentz d).proj z`. -/
theorem inner_nonneg_and_le_norm_sq_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ ⟪u, V u⟫_ℝ ∧ ⟪u, V u⟫_ℝ ≤ ‖u‖ ^ 2 := by
  have hM := posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV
  have h1M := posSemidef_one_sub_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV
  have hV_eq : (V u).ofLp = euclideanCLMToMatrix (d + 1) (d + 1) V *ᵥ u.ofLp := by
    calc (V u).ofLp = (((euclideanCLMToMatrix (d + 1) (d + 1)).symm
            (euclideanCLMToMatrix (d + 1) (d + 1) V)) u).ofLp := by
              rw [LinearEquiv.symm_apply_apply]
      _ = euclideanCLMToMatrix (d + 1) (d + 1) V *ᵥ u.ofLp :=
          ofLp_euclideanCLMToMatrix_symm_apply _ _
  have hinner : ⟪u, V u⟫_ℝ = u.ofLp ⬝ᵥ (euclideanCLMToMatrix (d + 1) (d + 1) V *ᵥ u.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm, hV_eq]
  have hnorm : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
  have hnn1 : 0 ≤ u.ofLp ⬝ᵥ (euclideanCLMToMatrix (d + 1) (d + 1) V *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u.ofLp
  have hnn2 : 0 ≤ u.ofLp ⬝ᵥ ((1 - euclideanCLMToMatrix (d + 1) (d + 1) V) *ᵥ u.ofLp) := by
    simpa only [star_trivial] using h1M.dotProduct_mulVec_nonneg u.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm] at hnn2
  rw [hinner]
  exact ⟨hnn1, sub_nonneg.mp hnn2⟩

/-- Maximum eigenvalue upper bound `λ_max(M) ≤ 1` for `M = euclideanCLMToMatrix (d + 1) (d + 1) V`
with `V ∈ clarkeJacobian (euclideanLorentz d).proj z`. -/
theorem maxEigenvalue_euclideanCLMToMatrix_le_one_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) :
    (posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV).isHermitian.maxEigenvalue ≤
      1 := by
  set M := euclideanCLMToMatrix (d + 1) (d + 1) V
  set hM := (posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV).isHermitian
  have h1M := posSemidef_one_sub_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v : EuclideanSpace ℝ (Fin (d + 1)) := hM.eigenvectorBasis i
  have hnn : 0 ≤ star v.ofLp ⬝ᵥ (1 - M) *ᵥ v.ofLp := h1M.dotProduct_mulVec_nonneg v.ofLp
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 :=
    dotProduct_eq_one_of_norm (hM.eigenvectorBasis.orthonormal.1 i)
  have heig : M *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp := hM.mulVec_eigenvectorBasis i
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, heig, dotProduct_smul,
    smul_eq_mul, hnorm, mul_one, hi] at hnn
  linarith

/-- Every eigenvalue of `euclideanCLMToMatrix (d + 1) (d + 1) V` lies in `[0, 1]` whenever
`V ∈ clarkeJacobian (euclideanLorentz d).proj z`. -/
theorem eigenvalues_mem_Icc_of_mem_clarkeJacobian_proj {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} {V : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _}
    (hV : V ∈ clarkeJacobian (euclideanLorentz d).proj z) (i : Fin (d + 1)) :
    (posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV).isHermitian.eigenvalues i ∈
      Set.Icc (0 : ℝ) 1 := by
  have hpsd := posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV
  exact ⟨hpsd.eigenvalues_nonneg i,
    (hpsd.isHermitian.eigenvalues_le_maxEigenvalue i).trans
      (maxEigenvalue_euclideanCLMToMatrix_le_one_of_mem_clarkeJacobian_proj hV)⟩

private lemma neg_mem_interior_euclideanLorentz_iff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} :
    -g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ↔
      g ∈ interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  rw [mem_interior_euclideanLorentz_iff, mem_interior_neg_euclideanLorentz_iff,
    norm_toLp_socTail_neg]
  rfl

private lemma mem_exterior_neg_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))} :
    -g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
        -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ ↔
      g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
        -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ := by
  simp only [mem_exterior_euclideanLorentz_iff]
  change |(-g) 0| < ‖WithLp.toLp 2 (socTail (-g).ofLp)‖ ↔ _
  rw [norm_toLp_socTail_neg, PiLp.neg_apply, abs_neg]

/-- Negated-cone Clarke subdifferential on `interior (-K_d)` (`-g ∈ interior K_d`):
`clarkeJacobian P (-g) = {1}`. -/
theorem clarkeJacobian_proj_neg_of_mem_interior {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : -g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    clarkeJacobian (euclideanLorentz d).proj (-g) = {1} := by
  change convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj (-g)) = {1}
  rw [bouligandJacobian_euclideanLorentz_proj_of_mem_interior hg, convexHull_singleton]

/-- Negated-cone Clarke subdifferential when `g ∈ interior K_d`: `clarkeJacobian P (-g) = {0}`. -/
theorem clarkeJacobian_proj_neg_of_mem_interior_self {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    clarkeJacobian (euclideanLorentz d).proj (-g) = {0} := by
  have hneg : -g ∈ interior (-(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    rw [← neg_mem_interior_euclideanLorentz_iff, neg_neg]; exact hg
  change convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj (-g)) = {0}
  rw [bouligandJacobian_euclideanLorentz_proj_of_mem_interior_neg hneg, convexHull_singleton]

/-- Negated-cone Clarke subdifferential when `g ∈ K_d.boundaryPos`:
`clarkeJacobian P (-g) = {α • lorentzProjJacobianCLM (-1) (-(‖ḡ‖⁻¹ • ḡ)) | α ∈ [0, 1]}`. -/
theorem clarkeJacobian_proj_neg_of_mem_boundaryPos {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} (hg : g ∈ (euclideanLorentz d).boundaryPos) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    clarkeJacobian (euclideanLorentz d).proj (-g) =
      (fun α : ℝ ↦ α • lorentzProjJacobianCLM (-1) (-(r⁻¹ • socTail g.ofLp))) ''
        Icc (0 : ℝ) 1 := by
  intro r
  have hg_neg : -(-g) ∈ (euclideanLorentz d).boundaryPos := by rwa [neg_neg]
  have hbou := bouligandJacobian_euclideanLorentz_proj_of_neg_mem_boundaryPos hg_neg
  dsimp only at hbou
  rw [norm_toLp_socTail_neg, socTail_neg, smul_neg] at hbou
  change convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj (-g)) = _
  rw [hbou, convexHull_pair, segment_eq_image]
  simp only [smul_zero, zero_add]
  rfl

/-- Negated-cone Clarke subdifferential on the exterior `(K_d ∪ -K_d)ᶜ`:
`clarkeJacobian P (-g) = {lorentzProjJacobianCLM (-(g 0 / ‖ḡ‖)) (-(‖ḡ‖⁻¹ • ḡ))}`. -/
theorem clarkeJacobian_proj_neg_of_mem_exterior {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
      -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    clarkeJacobian (euclideanLorentz d).proj (-g) =
      {lorentzProjJacobianCLM (-(g 0 / r)) (-(r⁻¹ • socTail g.ofLp))} := by
  intro r
  have hbou := bouligandJacobian_euclideanLorentz_proj_of_mem_exterior (mem_exterior_neg_iff.mpr hg)
  dsimp only at hbou
  have hhead : (-g) 0 = -g 0 := rfl
  rw [norm_toLp_socTail_neg, socTail_neg, hhead, neg_div, smul_neg] at hbou
  change convexHull ℝ (bouligandJacobian (euclideanLorentz d).proj (-g)) = _
  rw [hbou, convexHull_singleton]

/-- Whenever `z ∈ K_d`, the identity operator `1` belongs to `bouligandJacobian P z`. -/
theorem one_mem_bouligandJacobian_proj_of_mem {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ euclideanLorentz d) :
    (1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) ∈
      bouligandJacobian (euclideanLorentz d).proj z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [bouligandJacobian_euclideanLorentz_proj_zero]
    left; simp
  · by_cases hint : z ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))
    · rw [bouligandJacobian_euclideanLorentz_proj_of_mem_interior hint]; exact mem_singleton _
    · rw [bouligandJacobian_euclideanLorentz_proj_of_mem_boundaryPos
        (mem_boundaryPos_iff.mpr ⟨hz, hz0, hint⟩)]
      simp

/-- Whenever `-g ∈ K_d`, the identity operator `1` belongs to `clarkeJacobian P (-g)`. -/
theorem one_mem_clarkeJacobian_proj_of_neg_mem {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} (hg : -g ∈ euclideanLorentz d) :
    (1 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) ∈
      clarkeJacobian (euclideanLorentz d).proj (-g) :=
  bouligandJacobian_subset_clarkeJacobian _ _ (one_mem_bouligandJacobian_proj_of_mem hg)

/-- Canonical selector for `clarkeJacobian (euclideanLorentz d).proj (-g)` matching the explicit
second-order augmented Lagrangian generalized Hessian formula in optimization algorithms:
- `1` when `-g ∈ K_d` (`bd(K_d) ∪ int(K_d)`),
- `0` when `g ∈ int(K_d)` (`-g ∈ int(-K_d)`),
- `lorentzProjJacobianCLM (-(g 0 / ‖ḡ‖)) (-(‖ḡ‖⁻¹ • ḡ))` otherwise. -/
noncomputable def canonicalNegProjJacobian {d : ℕ} (g : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := by
  classical
  exact
    if -g ∈ euclideanLorentz d then 1
    else if g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) then 0
    else
      let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
      lorentzProjJacobianCLM (-(g 0 / r)) (-(r⁻¹ • socTail g.ofLp))

lemma canonicalNegProjJacobian_of_neg_mem {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : -g ∈ euclideanLorentz d) : canonicalNegProjJacobian g = 1 := by
  classical simp [canonicalNegProjJacobian, hg]

lemma canonicalNegProjJacobian_of_mem_interior {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1))}
    (hg : g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    canonicalNegProjJacobian g = 0 := by
  classical
  have hneg : -g ∉ euclideanLorentz d := by
    intro hmem
    have h1 := mem_interior_euclideanLorentz_iff.mp hg
    have h2 := mem_euclideanLorentz_iff.mp hmem
    change ‖WithLp.toLp 2 (socTail (-g).ofLp)‖ ≤ (-g) 0 at h2
    rw [norm_toLp_socTail_neg, PiLp.neg_apply] at h2
    linarith [norm_nonneg (WithLp.toLp 2 (socTail g.ofLp))]
  simp [canonicalNegProjJacobian, hneg, hg]

lemma canonicalNegProjJacobian_of_not_neg_mem_not_interior {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))}
    (h1 : -g ∉ euclideanLorentz d)
    (h2 : g ∉ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    let r := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    canonicalNegProjJacobian g = lorentzProjJacobianCLM (-(g 0 / r)) (-(r⁻¹ • socTail g.ofLp)) := by
  classical simp [canonicalNegProjJacobian, h1, h2]

/-- The canonical selector `canonicalNegProjJacobian g` always belongs to the Bouligand limiting
Jacobian `bouligandJacobian (euclideanLorentz d).proj (-g)`. -/
theorem canonicalNegProjJacobian_mem_bouligandJacobian {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1))) :
    canonicalNegProjJacobian g ∈ bouligandJacobian (euclideanLorentz d).proj (-g) := by
  by_cases hneg : -g ∈ euclideanLorentz d
  · rw [canonicalNegProjJacobian_of_neg_mem hneg]
    exact one_mem_bouligandJacobian_proj_of_mem hneg
  · by_cases hint : g ∈ interior (euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1))))
    · rw [canonicalNegProjJacobian_of_mem_interior hint]
      have hneg_int : -g ∈ interior (-(euclideanLorentz d : Set _)) := by
        rw [← neg_mem_interior_euclideanLorentz_iff, neg_neg]; exact hint
      rw [bouligandJacobian_euclideanLorentz_proj_of_mem_interior_neg hneg_int]
      exact mem_singleton _
    · rw [canonicalNegProjJacobian_of_not_neg_mem_not_interior hneg hint]
      have hg_not_neg : g ∉ -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
        fun hm ↦ hneg hm
      by_cases hg_mem : g ∈ euclideanLorentz d
      · have hg_ne0 : g ≠ 0 := by
          rintro rfl
          exact hneg (by rw [neg_zero]; exact (euclideanLorentz d).zero_mem)
        have hbd : g ∈ (euclideanLorentz d).boundaryPos :=
          mem_boundaryPos_iff.mpr ⟨hg_mem, hg_ne0, hint⟩
        obtain ⟨hr_pos, _⟩ := socTail_ne_zero_of_mem_boundaryPos hbd
        obtain ⟨hg_eq, _⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hbd
        have hbd_neg : -(-g) ∈ (euclideanLorentz d).boundaryPos := by rwa [neg_neg]
        have hbou := bouligandJacobian_euclideanLorentz_proj_of_neg_mem_boundaryPos hbd_neg
        dsimp only at hbou ⊢
        rw [norm_toLp_socTail_neg, socTail_neg, smul_neg] at hbou
        rw [hbou, ← hg_eq, div_self hr_pos.ne']
        simp
      · have hext : g ∈ ((euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∪
            -(euclideanLorentz d : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᶜ := by
          simp [hg_mem, hg_not_neg]
        have hbou :=
          bouligandJacobian_euclideanLorentz_proj_of_mem_exterior (mem_exterior_neg_iff.mpr hext)
        dsimp only at hbou ⊢
        have hhead : (-g) 0 = -g 0 := rfl
        rw [norm_toLp_socTail_neg, socTail_neg, hhead, neg_div, smul_neg] at hbou
        rw [hbou]
        exact mem_singleton _

/-- The canonical selector `canonicalNegProjJacobian g` always belongs to the Clarke generalized
Jacobian `clarkeJacobian (euclideanLorentz d).proj (-g)`. -/
theorem mem_clarkeJacobian_proj_neg_canonical {d : ℕ} (g : EuclideanSpace ℝ (Fin (d + 1))) :
    canonicalNegProjJacobian g ∈ clarkeJacobian (euclideanLorentz d).proj (-g) :=
  bouligandJacobian_subset_clarkeJacobian _ _ (canonicalNegProjJacobian_mem_bouligandJacobian g)

end ClarkeSpectral

/-! ### 5. Concrete `Fin 1` and `Fin 3` Witnesses -/

section Witnesses

/-- In dimension `1` (`d = 0`), `bouligandJacobian (euclideanLorentz 0).proj 0 = {0, 1}` because the
unit sphere in `Fin 0 → ℝ` is empty, and `clarkeJacobian (euclideanLorentz 0).proj 0 = [0, 1]`. -/
theorem clarkeJacobian_euclideanLorentz_zero_origin :
    bouligandJacobian (euclideanLorentz 0).proj 0 =
        {(0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _), 1} ∧
      clarkeJacobian (euclideanLorentz 0).proj 0 =
        (fun α : ℝ ↦ α • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _)) '' Icc (0 : ℝ) 1 := by
  have hbou : bouligandJacobian (euclideanLorentz 0).proj 0 =
      {(0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _), 1} := by
    rw [bouligandJacobian_euclideanLorentz_proj_zero 0]
    have hempty : {M : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ |
        ∃ (ξ : ℝ) (w : Fin 0 → ℝ),
          |ξ| ≤ 1 ∧ w ⬝ᵥ w = 1 ∧ M = lorentzProjJacobianCLM ξ w} = ∅ := by
      ext M
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ξ w _ hw _
      simp [dotProduct] at hw
    rw [hempty, union_empty]
  refine ⟨hbou, ?_⟩
  change convexHull ℝ (bouligandJacobian (euclideanLorentz 0).proj 0) = _
  rw [hbou, convexHull_pair, segment_eq_image]
  congr 1; ext α; simp

/-- Witness in `EuclideanSpace ℝ (Fin 3)` (`d = 2`) at a positive-boundary point `g = (1, 1, 0)`:
`-g` lies in `-K₂.boundaryPos`, `clarkeJacobian P (-g)` is the nontrivial closed segment from `0` to
`lorentzProjJacobianCLM (-1) ![-1, 0]`, and every eigenvalue lies in `[0, 1]`. -/
theorem clarkeJacobian_proj_neg_fin_three_boundary_witness :
    let g : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      lorentzProjJacobianCLM (-1) ![-1, 0]
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) ∈ clarkeJacobian (euclideanLorentz 2).proj (-g) ∧
      L ∈ clarkeJacobian (euclideanLorentz 2).proj (-g) ∧
      ((1 / 2 : ℝ) • L) ∈ clarkeJacobian (euclideanLorentz 2).proj (-g) ∧
      L ≠ 0 ∧
      ∀ (V : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (hV : V ∈ clarkeJacobian (euclideanLorentz 2).proj (-g)), ∀ i : Fin 3,
        (posSemidef_euclideanCLMToMatrix_of_mem_clarkeJacobian_proj hV).isHermitian.eigenvalues i ∈
          Icc (0 : ℝ) 1 := by
  intro g L
  have htail : WithLp.toLp 2 (socTail g.ofLp) = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have hnorm : ‖WithLp.toLp 2 (socTail g.ofLp)‖ = 1 := by
    rw [htail, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hbd : g ∈ (euclideanLorentz 2).boundaryPos := by
    rw [mem_boundaryPos_euclideanLorentz_iff]
    refine ⟨?_, ?_⟩
    · rw [hnorm]; rfl
    · intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp [g] at h00
  have hcl := clarkeJacobian_proj_neg_of_mem_boundaryPos hbd
  dsimp only at hcl
  have hvec : -(‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp) = ![-1, 0] := by
    ext i; rw [hnorm]; fin_cases i <;> simp [g, socTail_apply]
  rw [hvec] at hcl
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) ∈
      clarkeJacobian (euclideanLorentz 2).proj (-g) := by
    rw [hcl]; exact ⟨0, left_mem_Icc.mpr zero_le_one, zero_smul _ _⟩
  have hmem1 : L ∈ clarkeJacobian (euclideanLorentz 2).proj (-g) := by
    rw [hcl]; exact ⟨1, right_mem_Icc.mpr zero_le_one, one_smul _ _⟩
  have hmemHalf : ((1 / 2 : ℝ) • L) ∈ clarkeJacobian (euclideanLorentz 2).proj (-g) := by
    rw [hcl]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hne : L ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M ↦ euclideanCLMToMatrix 3 3 M 0 0) h0
    simp only [L, euclideanCLMToMatrix_lorentzProjJacobianCLM, map_zero,
      Matrix.zero_apply, Matrix.lorentzProjJacobian_zero_zero] at h00
    norm_num at h00
  exact ⟨hmem0, hmem1, hmemHalf, hne,
    fun V hV i ↦ eigenvalues_mem_Icc_of_mem_clarkeJacobian_proj hV i⟩

end Witnesses

end VariationalAnalysis
