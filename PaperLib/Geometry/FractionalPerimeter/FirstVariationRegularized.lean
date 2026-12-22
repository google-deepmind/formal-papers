module

public import PaperLib.Geometry.FractionalPerimeter.MeanCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import PaperLib.Geometry.FractionalPerimeter.Interpolation
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regularized Kernel Divergence Identities and Deformation Families

This module provides internal `C¹` diffeomorphism cutoff families, regularized-kernel divergence
identities, and global finiteness `TauCeti.PDE.fractionalPerimeterGlobal_lt_top` supporting the
first variation of the fractional `s`-perimeter.

## Main declarations

* `TauCeti.PDE.fractionalPerimeterGlobal_lt_top`: finiteness of `nonlocalInteraction s Ω Ωᶜ` on
  any compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`).
* `TauCeti.PDE.exists_cutoff_c1_diffeomorph_family`: ambient `C¹` compactly supported cutoff of a
  vector field `X ∈ C¹(ℝⁿ, ℝⁿ)` producing bi-Lipschitz orientation-preserving `C¹` diffeomorphisms.
* `TauCeti.PDE.integral_regularized_divergence_split`: Gauss–Green divergence splitting for the
  regularized kernel `(‖x - y‖² + ε²) ^ (-(n + s) / 2)`.

## References

* Vesa Julin, Giampiero Palatucci, *A counterexample to the fractional Michael-Simon
  inequality*, arXiv:2610.27973 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Pointwise Real

namespace TauCeti.PDE

section FirstVariationRegularized

variable {n : ℕ}

lemma nontrivial_euclid_pos {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) h⟩

/-- Transpose of the coordinate Jacobian matrix `k, l ↦ ∂_{e_k} (F_l)(x)` of `F : ℝⁿ → ℝⁿ`. -/
def jacTranspose (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ fderiv ℝ F x (EuclideanSpace.single k 1) l

/-- Entrywise unfolding lemma for `jacTranspose`. -/
@[simp]
lemma jacTranspose_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    jacTranspose F x k l = fderiv ℝ F x (EuclideanSpace.single k 1) l := rfl

lemma jacTranspose_eq_zero_of_fderiv_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : fderiv ℝ F x = 0) : jacTranspose F x = 0 := by
  ext k l; simp [jacTranspose_apply, hf]

lemma det_fderiv_eq_det_jacTranspose
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ F x).det = (jacTranspose F x).det := by
  change LinearMap.det (fderiv ℝ F x).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F x).toLinearMap =
      (jacTranspose F x)ᵀ := by
    ext l k
    simp [jacTranspose, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hmat, Matrix.det_transpose]

lemma trace_jacTranspose_eq_divVec
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacTranspose F x).trace = divVec F x := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.diag, jacTranspose, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_right]

lemma jacTranspose_id_add_smul
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hY : DifferentiableAt ℝ Y x) (t : ℝ) :
    jacTranspose (fun y ↦ y + t • Y y) x = 1 + t • jacTranspose Y x := by
  have hfd : fderiv ℝ (fun y ↦ y + t • Y y) x =
      ContinuousLinearMap.id ℝ _ + t • fderiv ℝ Y x :=
    ((hasFDerivAt_id x).add (hY.hasFDerivAt.const_smul t)).fderiv
  ext k l
  simp [jacTranspose, hfd, Matrix.one_apply, eq_comm]

section MatrixNorms

open scoped Matrix.Norms.Operator in
lemma continuous_det_entrywise {E : Type*} [TopologicalSpace E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k l : Fin n, Continuous (fun y ↦ A y k l)) :
    Continuous (fun y ↦ (A y).det) := by
  simp_rw [Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ ↦
    Continuous.const_smul (continuous_finsetProd _ fun i _ ↦ hA (σ i) i) _

open scoped Matrix.Norms.Operator in
lemma continuous_trace_adjugate_mul {E : Type*} [TopologicalSpace E]
    {A B : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k l : Fin n, Continuous (fun y ↦ A y k l))
    (hB : ∀ k l : Fin n, Continuous (fun y ↦ B y k l)) :
    Continuous (fun y ↦ ((A y).adjugate * B y).trace) := by
  have hadj : ∀ i j : Fin n, Continuous (fun y ↦ (A y).adjugate i j) := fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine continuous_det_entrywise fun k l ↦ ?_
    by_cases hk : k = j
    · subst hk; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact hA k l
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun k _ ↦ (hadj i k).mul (hB k i)

end MatrixNorms

open scoped Matrix.Norms.Operator in
lemma hasDerivAt_det_one_add_smul_at (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s • B).det) (((1 + t • B).adjugate * B).trace) t := by
  have h := (Matrix.differentiable_det (1 + t • B)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const B).const_add 1)
  rw [one_smul] at h
  exact HasDerivAt.congr_deriv h (Matrix.fderiv_det_apply_adjugate (1 + t • B) B)

lemma exists_cutoff_c1_diffeomorph_family
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    ∃ (Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (R δ : ℝ) (L : ℝ≥0),
      0 < R ∧ 0 < δ ∧ closure Ω ⊆ Metric.ball 0 R ∧ ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      LipschitzWith L Y ∧ (∀ x ∈ Metric.ball 0 R, Y x = X x) ∧
      ∀ t : ℝ, |t| < δ →
        (∃ D : EuclideanSpace ℝ (Fin n) ≃ₘ^1⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
          ∀ x, D x = x + t • Y x) ∧
        (∀ x, 0 < (fderiv ℝ (fun y ↦ y + t • Y y) x).det) ∧
        (∀ x y, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖(x + t • Y x) - (y + t • Y y)‖) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.closure.subset_ball 0
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R, 2 * R, hR_pos, by linarith⟩
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ x • X x
  have hY_cd : ContDiff ℝ 1 Y := (χ.contDiff (n := 1)).smul hX
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L Y := by
    by_cases hn0 : Subsingleton (EuclideanSpace ℝ (Fin n))
    · exact ⟨0, LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Subsingleton.elim x y]⟩
    · have := not_subsingleton_iff_nontrivial.mp hn0
      exact ⟨_, ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport.smul_right
        hY_cd one_ne_zero |>.choose_spec⟩
  set δ : ℝ := (2 * ((L : ℝ) + 1))⁻¹
  have hlt_one : ∀ s : ℝ, |s| < δ → ‖s‖₊ * L < 1 := fun s hs ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    have h1 : |s| * (L : ℝ) ≤ |s| * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [L.coe_nonneg]) (abs_nonneg s)
    have h2 : |s| * ((L : ℝ) + 1) < δ * ((L : ℝ) + 1) := mul_lt_mul_of_pos_right hs (by positivity)
    have h3 : δ * ((L : ℝ) + 1) = 1 / 2 := by dsimp only [δ]; field_simp
    linarith
  have hlip : ∀ s : ℝ, LipschitzWith (‖s‖₊ * L) (fun x ↦ s • Y x) := fun s ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (norm_nonneg s)
  refine ⟨Y, R, δ, L, hR_pos, by positivity, hR₀.trans (Metric.ball_subset_ball (le_max_left _ _)),
    hY_cd, χ.hasCompactSupport.smul_right, hL,
    fun x hx ↦ by simp [Y, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)],
    fun t ht ↦ ⟨⟨(hlip t).idAddDiffeomorph (hlt_one t ht) (hY_cd.const_smul t) le_rfl,
      fun x ↦ congrFun
        ((hlip t).coe_idAddDiffeomorph (hlt_one t ht) (hY_cd.const_smul t) le_rfl) x⟩,
      fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hY_diff : DifferentiableAt ℝ Y x := hY_cd.differentiable one_ne_zero x
    rw [det_fderiv_eq_det_jacTranspose, jacTranspose_id_add_smul hY_diff t]
    let g : ℝ → ℝ := fun s ↦ (1 + s • jacTranspose Y x).det
    have hg_cont : Continuous g :=
      continuous_det_entrywise fun _ _ ↦ continuous_const.add (continuous_id.mul continuous_const)
    have hg_ne : ∀ s ∈ uIcc 0 t, g s ≠ 0 := fun s hs ↦ by
      have hs_abs : |s| < δ := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIcc_of_le h0t] at hs; rw [abs_of_nonneg hs.1]
          exact hs.2.trans_lt (by rwa [abs_of_nonneg h0t] at ht)
        · rw [uIcc_of_ge ht0] at hs; rw [abs_of_nonpos hs.2]
          exact (neg_le_neg hs.1).trans_lt (by rwa [abs_of_nonpos ht0] at ht)
      have hnorm : ‖-(s • fderiv ℝ Y x)‖ < 1 := by
        rw [norm_neg, (hY_diff.hasFDerivAt.const_smul s).fderiv.symm]
        exact (norm_fderiv_le_of_lipschitz ℝ (hlip s)).trans_lt (by exact_mod_cast hlt_one s hs_abs)
      let u := Units.oneSub (-(s • fderiv ℝ Y x)) hnorm
      have hu_val : (u.val : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          fderiv ℝ (fun y ↦ y + s • Y y) x := by
        have hfd_add := ((hasFDerivAt_id x).add (hY_diff.hasFDerivAt.const_smul s)).fderiv
        change fderiv ℝ (fun y ↦ y + s • Y y) x = _ at hfd_add
        rw [hfd_add]; ext v; simp [u, sub_eq_add_neg]
      have hmul : LinearMap.det ((u.val : _ →L[ℝ] _).toLinearMap.comp
          (u.inv : _ →L[ℝ] _).toLinearMap) = 1 := by
        have hcomp : ((u.val : _ →L[ℝ] _).toLinearMap.comp (u.inv : _ →L[ℝ] _).toLinearMap) =
            LinearMap.id := by
          ext v i
          exact congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
            f v i) u.val_inv
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at hmul
      have hdet_ne : (fderiv ℝ (fun y ↦ y + s • Y y) x).det ≠ 0 :=
        hu_val ▸ left_ne_zero_of_mul_eq_one hmul
      rwa [det_fderiv_eq_det_jacTranspose, jacTranspose_id_add_smul hY_diff s] at hdet_ne
    by_contra hle
    rcases (isPreconnected_uIcc.image g hg_cont.continuousOn).Icc_subset
      (mem_image_of_mem g right_mem_uIcc) (mem_image_of_mem g left_mem_uIcc)
      ⟨(lt_of_le_of_ne (not_lt.mp hle) (hg_ne t right_mem_uIcc)).le,
        (by simp [g] : g 0 = 1) ▸ zero_le_one⟩ with ⟨s, hs, hgs⟩
    exact hg_ne s hs hgs
  · have htl : |t| * (L : ℝ) ≤ 1 / 2 := by
      have h1 : |t| * (L : ℝ) ≤ |t| * ((L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [L.coe_nonneg]) (abs_nonneg t)
      have h2 : |t| * ((L : ℝ) + 1) < δ * ((L : ℝ) + 1) :=
        mul_lt_mul_of_pos_right ht (by positivity)
      have h3 : δ * ((L : ℝ) + 1) = 1 / 2 := by dsimp only [δ]; field_simp
      linarith
    have hlip_t : ‖t • (Y x - Y y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      calc ‖t • (Y x - Y y)‖ = |t| * ‖Y x - Y y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ((L : ℝ) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hL.dist_le_mul x y)
              (abs_nonneg t)
        _ = (|t| * (L : ℝ)) * ‖x - y‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right htl (norm_nonneg _)
    have hrev : ‖x - y‖ - ‖t • (Y x - Y y)‖ ≤ ‖(x + t • Y x) - (y + t • Y y)‖ := by
      rw [show (x + t • Y x) - (y + t • Y y) = (x - y) + t • (Y x - Y y) by rw [smul_sub]; abel]
      have htri : ‖x - y‖ ≤ ‖(x - y) + t • (Y x - Y y)‖ + ‖t • (Y x - Y y)‖ := by
        simpa using norm_sub_le ((x - y) + t • (Y x - Y y)) (t • (Y x - Y y))
      linarith
    linarith

/-- Global finiteness of the nonlocal `s`-perimeter `nonlocalInteraction s Ω Ωᶜ` on any compact
smooth-boundary domain `Ω ⊆ ℝⁿ` (`2 ≤ n`, `0 < s < 1`). -/
theorem fractionalPerimeterGlobal_lt_top (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    nonlocalInteraction s Ω Ωᶜ < ⊤ := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hper_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := by
    rw [perimeter_eq_surfaceMeasure hn hΩ]
    exact surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior
  exact (nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow hs0 hs1
    hΩ.isClosed.measurableSet.nullMeasurableSet hΩ.isBounded.measure_lt_top).trans_lt <|
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le hΩ.isBounded.measure_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg hs0.le hper_lt.ne)

lemma integrable_compl_norm_rpow_of_isCompactSmoothDomain (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ (-((n : ℝ) + s))) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
  have hL_lt := fractionalPerimeterGlobal_lt_top hn hs0 hs1 hΩ
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s))) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) :=
    (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have h1 : SFinite ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) := inferInstance
  have h2 : SFinite ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ωᶜ) := inferInstance
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
  have hl_eq : (∫⁻ y in Ωᶜ, ∫⁻ x in Ω, ‖‖x - y‖ ^ (-((n : ℝ) + s))‖ₑ) ≤
      nonlocalInteraction s Ω Ωᶜ := by
    rw [nonlocalInteraction_def, finrank_euclideanSpace_fin]
    refine lintegral_mono fun y ↦ lintegral_mono fun x ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      have hneg : -((n : ℝ) + s) < 0 := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        linarith
      rw [sub_self, norm_zero, Real.zero_rpow hneg.ne, eNorm_zero]
      exact bot_le
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
        ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
        Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]
  exact hl_eq.trans_lt hL_lt

lemma continuous_regularizedKernel_prod {n : ℕ} {s ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) :=
  ((((continuous_fst.sub continuous_snd).norm.pow 2).add continuous_const).rpow
    continuous_const fun _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos hε)).ne')

private lemma integral_norm_regularizedKernel_eq_const {n : ℕ} (s ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume) =
      ∫ z : EuclideanSpace ℝ (Fin n), (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) ∂volume := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖) =
      fun y ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := funext fun y ↦
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [heq]
  exact integral_regularizedNonlocalKernel_eq_const s ε x

private lemma integrable_regularized_kernel_prod {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ} (hs0 : 0 < s)
    (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) ((volume.restrict Ω).prod volume) := by
  rw [integrable_prod_iff (continuous_regularizedKernel_prod hε).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ integrable_regularizedNonlocalKernel hn hs0 hε x, ?_⟩
  have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume) =
      fun _ ↦ ∫ z : EuclideanSpace ℝ (Fin n),
        (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) ∂volume :=
    funext (integral_norm_regularizedKernel_eq_const s ε)
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
    ∫ y : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume)
    (volume.restrict Ω)
  rw [hconst]
  exact integrableOn_const hΩ.isBounded.measure_lt_top.ne

lemma continuous_setIntegral_regularizedNonlocalKernel {n : ℕ} (hn : 1 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    Continuous (fun x ↦ ∫ y in S, (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) := by
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  have hK_cont : Continuous K :=
    (((continuous_norm.pow 2).add continuous_const).rpow continuous_const fun _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hK_x0 : Integrable (fun y ↦ K (x₀ - y)) volume :=
    integrable_regularizedNonlocalKernel hn hs0 hε x₀
  have hsub_cont : ContinuousAt
      (fun x ↦ ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y * K (x - y)) x₀ := by
    refine continuousAt_of_dominated (bound := fun y ↦ (2 ^ ((n : ℝ) + s)) * K (x₀ - y) +
        (if ‖x₀ - y‖ < 2 then (ε ^ 2) ^ (-((n : ℝ) + s) / 2) else 0)) ?_ ?_ ?_ ?_
    · filter_upwards with x
      exact ((measurable_const.indicator hS).mul
        (hK_cont.comp (continuous_const.sub continuous_id)).measurable)
        |>.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine ae_of_all _ fun y ↦ ?_
      have hx0_dist : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
      have hind_le : |S.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
        by_cases hy : y ∈ S <;> simp [hy]
      have hK_nn : 0 ≤ K (x - y) := Real.rpow_nonneg (by positivity) _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hK_nn]
      calc |S.indicator (fun _ ↦ (1 : ℝ)) y| * K (x - y)
          ≤ 1 * K (x - y) := mul_le_mul_of_nonneg_right hind_le hK_nn
        _ = K (x - y) := one_mul _
        _ ≤ 2 ^ ((n : ℝ) + s) * K (x₀ - y) +
              if ‖x₀ - y‖ < 2 then (ε ^ 2) ^ (-((n : ℝ) + s) / 2) else 0 := by
            by_cases hlt2 : ‖x₀ - y‖ < 2
            · simp only [hlt2, ↓reduceIte]
              have hle_ep : K (x - y) ≤ (ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
                dsimp only [K]
                exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε)
                  (le_add_of_nonneg_left (sq_nonneg _))
                  (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have h1 : 0 ≤ 2 ^ ((n : ℝ) + s) * K (x₀ - y) :=
                mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _)
              linarith
            · simp only [hlt2, ↓reduceIte, add_zero]
              have hge2 : 2 ≤ ‖x₀ - y‖ := not_lt.mp hlt2
              have htri : ‖x₀ - y‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
                have h := norm_add_le (x - y) (x₀ - x)
                rw [show (x - y) + (x₀ - x) = x₀ - y by abel, norm_sub_rev x₀ x] at h
                exact h
              have hhalf : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by linarith
              have hpos0 : 0 < (1 / 2 : ℝ) * ‖x₀ - y‖ := by linarith
              have hsq_le : ((1 / 2 : ℝ) * ‖x₀ - y‖) ^ 2 + ε ^ 2 ≤ ‖x - y‖ ^ 2 + ε ^ 2 :=
                add_le_add_left (pow_le_pow_left₀ hpos0.le hhalf 2) _
              have hsq_ge : (1 / 4 : ℝ) * (‖x₀ - y‖ ^ 2 + ε ^ 2) ≤
                  ((1 / 2 : ℝ) * ‖x₀ - y‖) ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
              have hcomb : (1 / 4 : ℝ) * (‖x₀ - y‖ ^ 2 + ε ^ 2) ≤ ‖x - y‖ ^ 2 + ε ^ 2 :=
                hsq_ge.trans hsq_le
              have hpos14 : 0 < (1 / 4 : ℝ) * (‖x₀ - y‖ ^ 2 + ε ^ 2) := by positivity
              have hpow_le := Real.rpow_le_rpow_of_nonpos hpos14 hcomb
                (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s) / 2 ≤ 0)
              have hmul_rpow : ((1 / 4 : ℝ) * (‖x₀ - y‖ ^ 2 + ε ^ 2)) ^ (-((n : ℝ) + s) / 2) =
                  (2 : ℝ) ^ ((n : ℝ) + s) * K (x₀ - y) := by
                rw [Real.mul_rpow (by norm_num) (by positivity)]
                congr 1
                rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
                  ← Real.rpow_mul zero_le_two]
                congr 1; ring
              exact hpow_le.trans_eq hmul_rpow
    · refine (hK_x0.const_mul (2 ^ ((n : ℝ) + s))).add ?_
      have hmeas_b : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖x₀ - y‖ < 2} :=
        measurableSet_lt (continuous_const.sub continuous_id).norm.measurable measurable_const
      have hfin_b : volume {y : EuclideanSpace ℝ (Fin n) | ‖x₀ - y‖ < 2} < ⊤ := by
        have heq : {y : EuclideanSpace ℝ (Fin n) | ‖x₀ - y‖ < 2} = Metric.ball x₀ 2 := by
          ext y; simp [mem_ball, dist_eq_norm, norm_sub_rev]
        rw [heq]; exact measure_ball_lt_top
      have heq_ind : (fun y : EuclideanSpace ℝ (Fin n) ↦
          if ‖x₀ - y‖ < 2 then (ε ^ 2) ^ (-((n : ℝ) + s) / 2) else 0) =
          {y : EuclideanSpace ℝ (Fin n) | ‖x₀ - y‖ < 2}.indicator
            (fun _ ↦ (ε ^ 2) ^ (-((n : ℝ) + s) / 2)) := by
        ext y; by_cases hy : ‖x₀ - y‖ < 2 <;> simp [hy]
      rw [heq_ind]
      exact (integrable_indicator_iff hmeas_b).mpr (integrableOn_const hfin_b.ne)
    · refine ae_of_all _ fun y ↦ ContinuousAt.mul continuousAt_const ?_
      exact (hK_cont.comp (continuous_id.sub continuous_const)).continuousAt
  refine hsub_cont.congr ?_
  filter_upwards with x
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ S <;> simp [K, hy]

private lemma integrable_regularizedKernel_surface_prod {n : ℕ} (hn : 2 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
      ((surfaceMeasure Ω).prod (volume.restrict Ωᶜ)) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  refine Integrable.mono_measure ?_ (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [integrable_prod_iff (continuous_regularizedKernel_prod hε).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ integrable_regularizedNonlocalKernel (by omega) hs0 hε x, ?_⟩
  have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume) =
      fun _ ↦ ∫ z : EuclideanSpace ℝ (Fin n),
        (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) ∂volume :=
    funext (integral_norm_regularizedKernel_eq_const s ε)
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
    ∫ y : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume)
    (surfaceMeasure Ω)
  rw [hconst]
  exact integrable_const _

private lemma integrable_regularizedKernel_restrict_surface_prod {n : ℕ} (hn : 2 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
      ((volume.restrict Ω).prod (surfaceMeasure Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  refine Integrable.mono_measure ?_ (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integrable_prod_iff' (continuous_regularizedKernel_prod hε).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · have heq : (fun x ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) =
        fun x ↦ (‖y - x‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
      ext x; rw [norm_sub_rev]
    rw [heq]; exact integrable_regularizedNonlocalKernel (by omega) hs0 hε y
  · have hconst : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∫ x : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume) =
        fun _ ↦ ∫ z : EuclideanSpace ℝ (Fin n),
          (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) ∂volume := funext fun y ↦ by
      have hsub : (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖) =
          fun x ↦ ‖(‖y - x‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ := by
        ext x; rw [norm_sub_rev]
      rw [hsub]
      exact integral_norm_regularizedKernel_eq_const s ε y
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ x : EuclideanSpace ℝ (Fin n), ‖(‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)‖ ∂volume)
      (surfaceMeasure Ω)
    rw [hconst]; exact integrable_const _

private lemma regularizedKernel_contDiff {n : ℕ} {s ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦
      (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) :=
  (((contDiff_norm_sq ℝ).of_le le_top).add contDiff_const).rpow contDiff_const
    fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'

private lemma regularizedKernel_gradient {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w : EuclideanSpace ℝ (Fin n) ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) z =
      (-((n : ℝ) + s) * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2)) • z := by
  have := nontrivial_euclid_pos hn
  have hz_pos : 0 < ‖z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z) z := by
    refine ((hasFDerivAt_id z).norm_sq.add_const (ε ^ 2)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-((n : ℝ) + s) / 2))
      (1 * (-((n : ℝ) + s) / 2) * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2 - 1))
      (‖z‖ ^ 2 + ε ^ 2) :=
    (hasDerivAt_id' (‖z‖ ^ 2 + ε ^ 2)).rpow_const (Or.inl hz_pos.ne')
  have hgrad_at : HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
      ((-((n : ℝ) + s) * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2)) • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.comp_hasFDerivAt z h1).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [show -((n : ℝ) + s) / 2 - 1 = -((n : ℝ) + s + 2) / 2 by ring]; ring
  exact hgrad_at.gradient

private lemma norm_regularizedKernel_gradient_le {n : ℕ} (hn : 1 ≤ n) {s ε : ℝ} (_hs0 : 0 < s)
    (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun w : EuclideanSpace ℝ (Fin n) ↦
        (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) z‖ ≤
      ((n : ℝ) + s) / ε * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  rw [regularizedKernel_gradient hn hε, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (n : ℝ) + s),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hsplit : (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) =
      (‖z‖ ^ 2 + ε ^ 2) ^ (-1 : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [hsplit, Real.rpow_neg_one]
  have h1 : (‖z‖ ^ 2 + ε ^ 2)⁻¹ * ‖z‖ ≤ ε⁻¹ := by
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [sq_nonneg (‖z‖ - ε), mul_inv_cancel₀ hε.ne']
  calc ((n : ℝ) + s) * ((‖z‖ ^ 2 + ε ^ 2)⁻¹ * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) * ‖z‖
      = ((n : ℝ) + s) * ((‖z‖ ^ 2 + ε ^ 2)⁻¹ * ‖z‖) *
          (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by ring
    _ ≤ ((n : ℝ) + s) * ε⁻¹ * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (Real.rpow_nonneg hpos.le _)
    _ = ((n : ℝ) + s) / ε * (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by ring

lemma hasCompactSupport_divVec {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_supp : HasCompactSupport Y) : HasCompactSupport (divVec Y) := by
  refine HasCompactSupport.of_support_subset_isCompact hY_supp fun z hz ↦ ?_
  by_contra hz_not
  have h0 : Y =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hz_not] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hz_ne : divVec Y z ≠ 0 := Function.mem_support.mp hz
  apply hz_ne
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [h0.fderiv_eq]

lemma ae_normal_inner_measurable_and_bdd (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY_cont : Continuous Y)
    {M_Y : ℝ} (hM_Y : ∀ x, ‖Y x‖ ≤ M_Y) :
    AEStronglyMeasurable (fun x ↦ ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ) (surfaceMeasure Ω) ∧
    ∀ᵐ x ∂surfaceMeasure Ω, ‖⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ‖ ≤ M_Y := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  refine ⟨?_, ?_⟩
  · have hae : (fun x ↦ ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure Ω]
        fun x ↦ ⟪Y x, N x⟫_ℝ := by
      rw [← hΩ.surfaceMeasure_interior]
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx; rw [hN_eq x hx]
    exact (hY_cont.inner hN_cd.continuous).aestronglyMeasurable.congr hae.symm
  · rw [← hΩ.surfaceMeasure_interior]
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left
        (norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx).le
        (norm_nonneg _)).trans (by simpa using hM_Y x))

private lemma grad_regularizedKernel_sub_left {n : ℕ} {s ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ (‖z - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) x =
      gradient (fun w ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) (x - y) := by
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hKxy_diff : DifferentiableAt ℝ (fun z ↦ K (z - y)) x :=
    (hK_cd.differentiable one_ne_zero (x - y)).comp x (differentiableAt_id.sub_const y)
  have h1 := ((hK_cd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y)).fderiv
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp
    (hK_cd.differentiable one_ne_zero (x - y)).hasGradientAt).fderiv
  have h3 := (hasGradientAt_iff_hasFDerivAt.mp hKxy_diff.hasGradientAt).fderiv
  refine (InnerProductSpace.toDual ℝ _).injective ?_
  change fderiv ℝ (fun z ↦ K (z - y)) x = fderiv ℝ K (x - y) at h1
  rw [← h3, h1, h2]

private lemma grad_regularizedKernel_sub_right {n : ℕ} {s ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w ↦ (‖x - w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) y =
      -gradient (fun w ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) (x - y) := by
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hKxy_diff : DifferentiableAt ℝ (fun w ↦ K (x - w)) y :=
    (hK_cd.differentiable one_ne_zero (x - y)).comp y
      ((differentiableAt_const x).sub differentiableAt_id)
  have h1 := ((hK_cd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp
    (hK_cd.differentiable one_ne_zero (x - y)).hasGradientAt).fderiv
  have h3 := (hasGradientAt_iff_hasFDerivAt.mp hKxy_diff.hasGradientAt).fderiv
  refine (InnerProductSpace.toDual ℝ _).injective ?_
  change fderiv ℝ (fun w ↦ K (x - w)) y =
    (fderiv ℝ K (x - y)).comp (0 - ContinuousLinearMap.id ℝ _) at h1
  change (InnerProductSpace.toDual ℝ _) (gradient (fun w ↦ K (x - w)) y) =
    (InnerProductSpace.toDual ℝ _) (-gradient K (x - y))
  rw [← h3, h1, map_neg, ← h2]
  ext v; simp

private lemma integrable_regularizedKernel_grad_inner_left {n : ℕ} (hn : 2 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY_cd : ContDiff ℝ 1 Y)
    {M_Y M_dY : ℝ} (hM_Y : ∀ x, ‖Y x‖ ≤ M_Y) (hM_dY : ∀ x, ‖divVec Y x‖ ≤ M_dY) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        divVec (fun z ↦ K (z - p.2) • Y z) p.1)
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
  intro K
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hG1_eq : ∀ x y, divVec (fun z ↦ K (z - y) • Y z) x =
      ⟪gradient K (x - y), Y x⟫_ℝ + K (x - y) * divVec Y x := fun x y ↦ by
    have hKxy_diff : DifferentiableAt ℝ (fun z ↦ K (z - y)) x :=
      (hK_cd.differentiable one_ne_zero (x - y)).comp x (differentiableAt_id.sub_const y)
    rw [divVec_smul_fun hKxy_diff (hY_cd.differentiable one_ne_zero x),
      grad_regularizedKernel_sub_left hε x y]
  have hcont_G1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      divVec (fun z ↦ K (z - p.2) • Y z) p.1) := by
    simp_rw [hG1_eq]
    exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hK_cd.continuous_fderiv one_ne_zero) |>.comp (continuous_fst.sub continuous_snd) |>.inner
        (hY_cd.continuous.comp continuous_fst)).add
      ((hK_cd.continuous.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_divVec hY_cd).comp continuous_fst))
  have hK_prod_int := integrable_regularized_kernel_prod (by omega) hs0 hε hΩ
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) + s) / ε * M_Y * K (p.1 - p.2) + M_dY * K (p.1 - p.2))
      ((volume.restrict Ω).prod volume) :=
    (hK_prod_int.const_mul _).add (hK_prod_int.const_mul _)
  refine (hdom.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mono'
    hcont_G1.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  rw [hG1_eq]
  have hK_nn : 0 ≤ K (x - y) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖⟪gradient K (x - y), Y x⟫_ℝ‖ ≤ ((n : ℝ) + s) / ε * M_Y * K (x - y) :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul (norm_regularizedKernel_gradient_le (by omega) hs0 hε (x - y))
        (hM_Y x) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : ‖K (x - y) * divVec Y x‖ ≤ M_dY * K (x - y) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM_dY x) hK_nn
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma integrable_regularizedKernel_grad_inner_right {n : ℕ} (hn : 2 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY_cd : ContDiff ℝ 1 Y)
    {M_Y M_dY : ℝ} (hM_Y : ∀ x, ‖Y x‖ ≤ M_Y) (hM_dY : ∀ x, ‖divVec Y x‖ ≤ M_dY) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        divVec (fun w ↦ K (p.1 - w) • Y w) p.2)
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
  intro K
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hG2_eq : ∀ x y, divVec (fun w ↦ K (x - w) • Y w) y =
      -⟪gradient K (x - y), Y y⟫_ℝ + K (x - y) * divVec Y y := fun x y ↦ by
    have hKxy_diff : DifferentiableAt ℝ (fun w ↦ K (x - w)) y :=
      (hK_cd.differentiable one_ne_zero (x - y)).comp y
        ((differentiableAt_const x).sub differentiableAt_id)
    rw [divVec_smul_fun hKxy_diff (hY_cd.differentiable one_ne_zero y),
      grad_regularizedKernel_sub_right hε x y, inner_neg_left]
  have hcont_G2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      divVec (fun w ↦ K (p.1 - w) • Y w) p.2) := by
    simp_rw [hG2_eq]
    exact (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hK_cd.continuous_fderiv one_ne_zero) |>.comp (continuous_fst.sub continuous_snd) |>.inner
        (hY_cd.continuous.comp continuous_snd)).neg).add
      ((hK_cd.continuous.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_divVec hY_cd).comp continuous_snd))
  have hK_prod_int := integrable_regularized_kernel_prod (by omega) hs0 hε hΩ
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) + s) / ε * M_Y * K (p.1 - p.2) + M_dY * K (p.1 - p.2))
      ((volume.restrict Ω).prod volume) :=
    (hK_prod_int.const_mul _).add (hK_prod_int.const_mul _)
  refine (hdom.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mono'
    hcont_G2.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  rw [hG2_eq]
  have hK_nn : 0 ≤ K (x - y) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖-⟪gradient K (x - y), Y y⟫_ℝ‖ ≤ ((n : ℝ) + s) / ε * M_Y * K (x - y) := by
    rw [norm_neg]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (norm_regularizedKernel_gradient_le (by omega) hs0 hε (x - y))
        (hM_Y y) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : ‖K (x - y) * divVec Y y‖ ≤ M_dY * K (x - y) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM_dY y) hK_nn
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma integral_regularized_divergence_part1 (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) {ε : ℝ} (hε : 0 < ε)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        divVec (fun z ↦ K (z - p.2) • Y z) p.1)
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) ∧
    (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        divVec (fun z ↦ K (z - p.2) • Y z) p.1
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
      ∫ x, (∫ y in Ωᶜ, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  intro K
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hY_cont : Continuous Y := hY_cd.continuous
  obtain ⟨M_Y, hM_Y⟩ := hY_supp.exists_bound_of_continuous hY_cont
  obtain ⟨M_dY, hM_dY⟩ :=
    (hasCompactSupport_divVec hY_supp).exists_bound_of_continuous (continuous_divVec hY_cd)
  have hG1_prod_int :=
    integrable_regularizedKernel_grad_inner_left hn hs0 hε hΩ hY_cd hM_Y hM_dY
  refine ⟨hG1_prod_int, ?_⟩
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨haesm_f, hf_bdd⟩ := ae_normal_inner_measurable_and_bdd hn hΩ hY_cont hM_Y
  rw [integral_prod_symm _ hG1_prod_int]
  have hinner1 : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫ x in Ω, divVec (fun z ↦ K (z - y) • Y z) x) =
      ∫ x, K (x - y) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := fun y ↦ by
    have hF_cd : ContDiff ℝ 1 (fun z ↦ K (z - y) • Y z) :=
      (hK_cd.comp (contDiff_id.sub contDiff_const)).smul hY_cd
    exact (gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hF_cd.contDiffOn).trans
      (integral_congr_ae (ae_of_all _ fun x ↦ real_inner_smul_left _ _ _))
  have hinner1_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ x in Ω, divVec (fun z ↦ K (z - y) • Y z) x) =
      fun y ↦ ∫ x, K (x - y) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω :=
    funext hinner1
  rw [hinner1_eq]
  have hK_prod_surf := integrable_regularizedKernel_surface_prod hn hs0 hε hΩ
  have hK_surf_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      K (p.1 - p.2) * ⟪Y p.1, boundaryOutwardUnitNormal Ω p.1⟫_ℝ)
      ((surfaceMeasure Ω).prod (volume.restrict Ωᶜ)) := by
    refine (hK_prod_surf.norm.mul_const M_Y).mono'
      (hK_prod_surf.aestronglyMeasurable.mul haesm_f.comp_fst) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_bdd] with p hp
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  rw [← integral_prod_symm _ hK_surf_int, integral_prod _ hK_surf_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact integral_mul_const (⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ) (fun y ↦ K (x - y))

private lemma integral_compl_divVec_eq_neg_surface (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cd : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) :
    (∫ y in Ωᶜ, divVec F y) =
      -(∫ y, ⟪F y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω) := by
  have h0 : ∫ w, divVec F w = 0 := integral_divVec_eq_zero hF_cd hF_supp
  have hdiv_int : Integrable (divVec F) volume :=
    (continuous_divVec hF_cd).integrable_of_hasCompactSupport (hasCompactSupport_divVec hF_supp)
  have hsplit : (∫ w in Ω, divVec F w) + ∫ w in Ωᶜ, divVec F w = ∫ w, divVec F w :=
    integral_add_compl hΩ.isClosed.measurableSet hdiv_int
  have hΩ_part : (∫ w in Ω, divVec F w) =
      ∫ y, ⟪F y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω :=
    gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hF_cd.contDiffOn
  exact eq_neg_of_add_eq_zero_left (by rw [← hΩ_part, add_comm, hsplit, h0])

private lemma integral_compl_divVec_smul_eq_neg_surface (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ 1 g)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) :
    (∫ y in Ωᶜ, divVec (fun w ↦ g w • Y w) y) =
      -(∫ y, g y * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω) := by
  have hres := integral_compl_divVec_eq_neg_surface hn hΩ (hg_cd.smul hY_cd) hY_supp.smul_left
  refine hres.trans ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ real_inner_smul_left (Y y) _ (g y))

private lemma integral_compl_divVec_kernel_smul (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK_cd : ContDiff ℝ 1 K)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y in Ωᶜ, divVec (fun w ↦ K (x - w) • Y w) y) =
      -(∫ y, K (x - y) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω) :=
  integral_compl_divVec_smul_eq_neg_surface hn hΩ
    (hK_cd.comp (contDiff_const.sub contDiff_id)) hY_cd hY_supp

private lemma integral_regularized_divergence_part2_helper (hn : 2 ≤ n)
    {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M_Y : ℝ}
    (haesm_f : AEStronglyMeasurable (fun x ↦ ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure Ω))
    (hf_bdd : ∀ᵐ x ∂surfaceMeasure Ω, ‖⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ‖ ≤ M_Y) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    (∫ x, ∫ y, K (x - y) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ
        ∂surfaceMeasure Ω ∂volume.restrict Ω) =
      ∫ y, (∫ x in Ω, K (y - x)) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω := by
  intro K
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  have hK_prod_surf := integrable_regularizedKernel_restrict_surface_prod hn hs0 hε hΩ
  have hK_surf_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      K (p.1 - p.2) * ⟪Y p.2, boundaryOutwardUnitNormal Ω p.2⟫_ℝ)
      ((volume.restrict Ω).prod (surfaceMeasure Ω)) := by
    refine (hK_prod_surf.norm.mul_const M_Y).mono'
      (hK_prod_surf.aestronglyMeasurable.mul haesm_f.comp_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf_bdd] with p hp
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  rw [← integral_prod _ hK_surf_int, integral_prod_symm _ hK_surf_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hK_symm : ∀ x, K (x - y) = K (y - x) := fun x ↦ by dsimp only [K]; rw [norm_sub_rev]
  calc (∫ x in Ω, K (x - y) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ)
      = ∫ x in Ω, K (y - x) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ :=
          setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ by rw [hK_symm x]
    _ = (∫ x in Ω, K (y - x)) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ :=
          integral_mul_const (⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ) (fun x ↦ K (y - x))

private lemma integral_regularized_divergence_part2 (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) {ε : ℝ} (hε : 0 < ε)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        divVec (fun w ↦ K (p.1 - w) • Y w) p.2)
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) ∧
    (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        divVec (fun w ↦ K (p.1 - w) • Y w) p.2
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
      -(∫ x, (∫ y in Ω, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) := by
  intro K
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  have hY_cont : Continuous Y := hY_cd.continuous
  obtain ⟨M_Y, hM_Y⟩ := hY_supp.exists_bound_of_continuous hY_cont
  obtain ⟨M_dY, hM_dY⟩ :=
    (hasCompactSupport_divVec hY_supp).exists_bound_of_continuous (continuous_divVec hY_cd)
  have hG2_prod_int :=
    integrable_regularizedKernel_grad_inner_right hn hs0 hε hΩ hY_cd hM_Y hM_dY
  refine ⟨hG2_prod_int, ?_⟩
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨haesm_f, hf_bdd⟩ := ae_normal_inner_measurable_and_bdd hn hΩ hY_cont hM_Y
  have hinner2 : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y in Ωᶜ, divVec (fun w ↦ K (x - w) • Y w) y) =
      fun x ↦ -(∫ y, K (x - y) * ⟪Y y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure Ω) :=
    funext fun x ↦ integral_compl_divVec_kernel_smul hn hΩ hK_cd hY_cd hY_supp x
  rw [integral_prod _ hG2_prod_int, hinner2, integral_neg]
  exact congrArg Neg.neg
    (integral_regularized_divergence_part2_helper hn hs0 hε hΩ haesm_f hf_bdd)

lemma integral_regularized_divergence_split (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) {ε : ℝ} (hε : 0 < ε)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) :
    (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ((divVec Y p.1 + divVec Y p.2) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) -
          ((n : ℝ) + s) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) *
            ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ)
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
      ∫ x, (∫ y, (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) *
          ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
  have hK_cd : ContDiff ℝ 1 K := regularizedKernel_contDiff hε
  obtain ⟨hG1_int, hI1⟩ := integral_regularized_divergence_part1 hn hs0 hε hΩ hY_cd hY_supp
  obtain ⟨hG2_int, hI2⟩ := integral_regularized_divergence_part2 hn hs0 hε hΩ hY_cd hY_supp
  have hsum_eq : ∀ x y,
      (divVec Y x + divVec Y y) * K (x - y) -
        ((n : ℝ) + s) * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) *
          ⟪x - y, Y x - Y y⟫_ℝ =
        divVec (fun z ↦ K (z - y) • Y z) x + divVec (fun w ↦ K (x - w) • Y w) y := fun x y ↦ by
    have hKxy1 : DifferentiableAt ℝ (fun z ↦ K (z - y)) x :=
      (hK_cd.differentiable one_ne_zero (x - y)).comp x ((differentiableAt_id).sub_const y)
    have hKxy2 : DifferentiableAt ℝ (fun w ↦ K (x - w)) y :=
      (hK_cd.differentiable one_ne_zero (x - y)).comp y
        ((differentiableAt_const x).sub differentiableAt_id)
    rw [divVec_smul_fun hKxy1 (hY_cd.differentiable one_ne_zero x),
      divVec_smul_fun hKxy2 (hY_cd.differentiable one_ne_zero y),
      grad_regularizedKernel_sub_left hε x y, grad_regularizedKernel_sub_right hε x y,
      inner_neg_left, regularizedKernel_gradient (by omega) hε (x - y),
      real_inner_smul_left, real_inner_smul_left, inner_sub_right]
    ring
  have hY_cont : Continuous Y := hY_cd.continuous
  obtain ⟨M_Y, hM_Y⟩ := hY_supp.exists_bound_of_continuous hY_cont
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨haesm_f, hf_bdd⟩ := ae_normal_inner_measurable_and_bdd hn hΩ hY_cont hM_Y
  have hint_surf : ∀ (S : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet S →
      Integrable (fun x ↦ (∫ y in S, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
        (surfaceMeasure Ω) := fun S hS ↦ by
    let C_K : ℝ := ∫ z, K z
    have hbdd_K : ∀ x, ‖∫ y in S, K (x - y)‖ ≤ C_K := fun x ↦ by
      have hK_x : Integrable (fun y ↦ K (x - y)) volume := by
        simpa [K] using integrable_regularizedNonlocalKernel (by omega) hs0 hε x
      rw [Real.norm_of_nonneg (setIntegral_nonneg hS fun y _ ↦ Real.rpow_nonneg (by positivity) _)]
      exact (setIntegral_le_integral hK_x (ae_of_all _ fun y ↦
        Real.rpow_nonneg (by positivity) _)).trans_eq
        (integral_regularizedNonlocalKernel_eq_const s ε x)
    have hcont : Continuous (fun x ↦ ∫ y in S, K (x - y)) :=
      continuous_setIntegral_regularizedNonlocalKernel (by omega) hs0 hε hS
    refine (integrable_const (C_K * M_Y)).mono' (hcont.aestronglyMeasurable.mul haesm_f) ?_
    filter_upwards [hf_bdd] with x hx
    rw [norm_mul]
    exact mul_le_mul (hbdd_K x) hx (norm_nonneg _)
      (integral_nonneg fun z ↦ Real.rpow_nonneg (by positivity) _)
  calc (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ((divVec Y p.1 + divVec Y p.2) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) -
          ((n : ℝ) + s) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) *
            ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ)
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)))
      = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          (divVec (fun z ↦ K (z - p.2) • Y z) p.1 + divVec (fun w ↦ K (p.1 - w) • Y w) p.2)
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)) :=
        integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ hsum_eq x y)
    _ = (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          divVec (fun z ↦ K (z - p.2) • Y z) p.1
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) +
        (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          divVec (fun w ↦ K (p.1 - w) • Y w) p.2
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) :=
        integral_add hG1_int hG2_int
    _ = (∫ x, (∫ y in Ωᶜ, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) -
        (∫ x, (∫ y in Ω, K (x - y)) *
          ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) := by
        rw [hI1, hI2, sub_eq_add_neg]
    _ = ∫ x, ((∫ y in Ωᶜ, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ -
          (∫ y in Ω, K (x - y)) * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ) ∂surfaceMeasure Ω :=
        (integral_sub (hint_surf Ωᶜ hΩ.isClosed.measurableSet.compl)
          (hint_surf Ω hΩ.isClosed.measurableSet)).symm
    _ = ∫ x, (∫ y, (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) *
          ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hK_x : Integrable (fun y ↦ K (x - y)) volume := by
          simpa [K] using integrable_regularizedNonlocalKernel (by omega) hs0 hε x
        have hi1 : Integrable (fun y ↦ Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y * K (x - y)) volume :=
          (hK_x.indicator hΩ.isClosed.measurableSet.compl).congr
            (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Ωᶜ <;> simp [hy])
        have hi2 : Integrable (fun y ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) y * K (x - y)) volume :=
          (hK_x.indicator hΩ.isClosed.measurableSet).congr
            (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Ω <;> simp [hy])
        have h_eq1 : (∫ y in Ωᶜ, K (x - y)) =
            ∫ y, Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y * K (x - y) := by
          rw [← integral_indicator hΩ.isClosed.measurableSet.compl]
          congr 1; ext y; by_cases hy : y ∈ Ωᶜ <;> simp [hy]
        have h_eq2 : (∫ y in Ω, K (x - y)) =
            ∫ y, Ω.indicator (fun _ ↦ (1 : ℝ)) y * K (x - y) := by
          rw [← integral_indicator hΩ.isClosed.measurableSet]
          congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [hy]
        rw [h_eq1, h_eq2, ← sub_mul, ← integral_sub hi1 hi2]
        dsimp only [K]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

end FirstVariationRegularized

end TauCeti.PDE

end
