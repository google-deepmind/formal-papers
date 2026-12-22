module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovFormAlgebra

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Covariant Tensor Laplacian, Bochner Identity, and 3D Riemann Curvature Norm

Building on `CovForm` and `CovFormAlgebra`, this module provides:

1. **Metric compatibility, connection Laplacian, and Bochner identity**:
   - `mvfderiv_covFormInner` (`v ⟪S, T⟫ = ⟪∇_v S, T⟫ + ⟪S, ∇_v T⟫`),
   - `covFormLaplacian`, `covFormLaplacian_eq_sum`, `covFormLaplacian_eq_sum_covFormDeriv`,
   - `covFormConn_one_eq_bilinTensorConn_apply`, `covFormLaplacian_one_eq_bilinTensorLaplacian`,
   - `laplaceBeltrami_covFormNormSq` (`Δ |T|² = 2 ⟪Δ T, T⟫ + 2 |∇ T|²`),
   - `covFormDeriv_covFormLaplacian_eq_sum` (`∇_u (Δ T) = ∑_i (∇³ T)(u, b_i, b_i)`),
   - `contMDiff_covFormLaplacian`.
2. **3D Riemann curvature tensor and exact norm identity**:
   - `riemannTensorCLM`, `evalCov_riemannTensorCLM`, `riemannTensorCLM_apply`,
   - `contMDiff_riemannTensorCLM`,
   - `covFormNormSq_riemannTensorCLM_dim_three : |Rm|² = 4 |Ric|² - Scal²`,
   - `covFormNormSq_riemannTensorCLM_le_four_mul_ricci : |Rm|² ≤ 4 |Ric|²`,
   - `ricci_le_covFormNormSq_riemannTensorCLM : |Ric|² ≤ |Rm|²`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Metric Compatibility, Connection Laplacian, and Bochner Identity -/

section CovFormLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- Metric compatibility of `covFormConn` with `covFormInner`:
`v ⟪S, T⟫ = ⟪∇_v S, T⟫ + ⟪S, ∇_v T⟫`. -/
theorem mvfderiv_covFormInner :
    ∀ (p : ℕ) {S T : Π x : M, CovForm I M p x},
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S) →
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T) →
      ∀ (x : M) (v : TangentSpace I x),
        mvfderiv I (fun y ↦ covFormInner I M p (S y) (T y)) x v =
          covFormInner I M p (covFormConn I M p S x v) (T x) +
            covFormInner I M p (S x) (covFormConn I M p T x v)
  | 0, S, T, hS, hT, x, v => by
      obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
      let b := covFormOrthonormalBasis I M hU_orth.self_of_nhds
      have hbx (i : Fin (finrank ℝ E)) : b i = U i x := covFormOrthonormalBasis_apply I M _ i
      have hev : (fun y ↦ covFormInner I M 0 (S y) (T y)) =ᶠ[𝓝 x]
          fun y ↦ ∑ i : Fin (finrank ℝ E), S y (U i y) * T y (U i y) := by
        filter_upwards [hU_orth] with y hy
        rw [covFormInner_zero_eq_sum I M (covFormOrthonormalBasis I M hy)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covFormOrthonormalBasis_apply]
      have hSU (i : Fin (finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S y (U i y)) x := by
        have := (contMDiff_covForm_iff I M 0).1 hS (fun _ ↦ U i) (fun _ ↦ hU i)
        simpa [evalCov_zero] using this.mdifferentiableAt (by simp)
      have hTU (i : Fin (finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ T y (U i y)) x := by
        have := (contMDiff_covForm_iff I M 0).1 hT (fun _ ↦ U i) (fun _ ↦ hU i)
        simpa [evalCov_zero] using this.mdifferentiableAt (by simp)
      have hprod_md (i : Fin (finrank ℝ E)) :
          MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S y (U i y) * T y (U i y)) x := (hSU i).mul (hTU i)
      rw [hev.mvfderiv_eq,
        TauCeti.mvfderiv_fun_sum (f := fun i y ↦ S y (U i y) * T y (U i y))
          (fun i _ ↦ hprod_md i),
        sum_apply, covFormInner_zero_eq_sum I M b, covFormInner_zero_eq_sum I M b]
      simp_rw [hbx]
      have hterm (i : Fin (finrank ℝ E)) :
          mvfderiv I (fun y ↦ S y (U i y) * T y (U i y)) x v =
            covFormConn I M 0 S x v (U i x) * T x (U i x) +
            S x (U i x) * covFormConn I M 0 T x v (U i x) +
            (S x (leviCivitaConnection I M (U i) x v) * T x (U i x) +
              S x (U i x) * T x (leviCivitaConnection I M (U i) x v)) := by
        rw [mvfderiv_fun_mul (hSU i) (hTU i)]
        have h1 := covFormConnOfCov_zero_apply I M (leviCivitaConnection I M)
          (hS.mdifferentiableAt (by simp)) ((hU i).mdifferentiableAt (by simp)) v
        have h2 := covFormConnOfCov_zero_apply I M (leviCivitaConnection I M)
          (hT.mdifferentiableAt (by simp)) ((hU i).mdifferentiableAt (by simp)) v
        simp only [add_apply, smul_apply, smul_eq_mul, covFormConn_def]
        rw [h1, h2]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcancel := sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew
        (LinearMap.mk₂ ℝ (fun a c ↦ S x a * T x c)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)) v
      simp only [LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
      linarith
  | p + 1, S, T, hS, hT, x, v => by
      obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
      let b := covFormOrthonormalBasis I M hU_orth.self_of_nhds
      have hbx (i : Fin (finrank ℝ E)) : b i = U i x := covFormOrthonormalBasis_apply I M _ i
      have hev : (fun y ↦ covFormInner I M (p + 1) (S y) (T y)) =ᶠ[𝓝 x]
          fun y ↦ ∑ i : Fin (finrank ℝ E), covFormInner I M p (S y (U i y)) (T y (U i y)) := by
        filter_upwards [hU_orth] with y hy
        rw [covFormInner_succ_eq_sum I M p (covFormOrthonormalBasis I M hy)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covFormOrthonormalBasis_apply]
      have hSU (i : Fin (finrank ℝ E)) :
          ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
            (covFormSection I M p (fun y ↦ S y (U i y))) :=
        (TauCeti.Manifold.contMDiff_hom_iff S).1 hS (U i) (hU i)
      have hTU (i : Fin (finrank ℝ E)) :
          ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
            (covFormSection I M p (fun y ↦ T y (U i y))) :=
        (TauCeti.Manifold.contMDiff_hom_iff T).1 hT (U i) (hU i)
      rw [hev.mvfderiv_eq,
        TauCeti.mvfderiv_fun_sum
          (f := fun i y ↦ covFormInner I M p (S y (U i y)) (T y (U i y)))
          (fun i _ ↦ (contMDiff_covFormInner I M p (hSU i) (hTU i)).mdifferentiableAt (by simp)),
        sum_apply, covFormInner_succ_eq_sum I M p b, covFormInner_succ_eq_sum I M p b]
      simp_rw [hbx]
      have hterm (i : Fin (finrank ℝ E)) :
          mvfderiv I (fun y ↦ covFormInner I M p (S y (U i y)) (T y (U i y))) x v =
            covFormInner I M p (covFormConn I M (p + 1) S x v (U i x)) (T x (U i x)) +
            covFormInner I M p (S x (U i x)) (covFormConn I M (p + 1) T x v (U i x)) +
            (covFormInner I M p (S x (leviCivitaConnection I M (U i) x v)) (T x (U i x)) +
              covFormInner I M p (S x (U i x)) (T x (leviCivitaConnection I M (U i) x v))) := by
        rw [mvfderiv_covFormInner p (hSU i) (hTU i) x v]
        have h1 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) p
          (hS.mdifferentiableAt (by simp)) ((hU i).mdifferentiableAt (by simp)) v
        have h2 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) p
          (hT.mdifferentiableAt (by simp)) ((hU i).mdifferentiableAt (by simp)) v
        simp only [covFormConn_def]
        rw [h1, h2, covFormInner_sub_left, covFormInner_sub_right]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcancel := sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew
        (LinearMap.mk₂ ℝ (fun a c ↦ covFormInner I M p (S x a) (T x c))
          (fun _ _ _ ↦ by simp [covFormInner_add_left])
          (fun _ _ _ ↦ by simp [covFormInner_smul_left])
          (fun _ _ _ ↦ by simp [covFormInner_add_right])
          (fun _ _ _ ↦ by simp [covFormInner_smul_right])) v
      simp only [LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
      linarith

/-- Connection Laplacian `Δ T = ∑_i (∇² T)(e_i, e_i)` on `CovForm I M p` (analyst sign). -/
def covFormLaplacian (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) : CovForm I M p x :=
  -((covFormConn I M p).roughLaplacian (leviCivitaConnection I M) T x)

theorem covFormLaplacian_eq_sum {ι : Type*} [Fintype ι] (p : ℕ)
    (T : Π x : M, CovForm I M p x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covFormLaplacian I M p T x =
      ∑ i, (covFormConn I M p).secondCovariantDerivative (leviCivitaConnection I M) T x
        (b i) (b i) := by
  rw [covFormLaplacian, CovariantDerivative.roughLaplacian_eq_sum _ _ _ _ b, neg_neg]

theorem covFormLaplacian_eq_sum_covFormDeriv {ι : Type*} [Fintype ι] (p : ℕ)
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covFormLaplacian I M p T x =
      ∑ i, covFormDeriv I M (p + 1) (covFormDeriv I M p T) x (b i) (b i) := by
  rw [covFormLaplacian_eq_sum I M p T x b]
  refine Finset.sum_congr rfl fun i _ ↦
    (covFormDeriv_covFormDeriv_eq_secondCovariantDerivative I M p hT x (b i) (b i)).symm

/-- Agreement of `covFormConn 1` with `bilinTensorConn` on smooth `(0, 2)`-tensors. -/
theorem covFormConn_one_eq_bilinTensorConn_apply
    {T : Π x : M, CovForm I M 1 x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 T))
    (x : M) (u : TangentSpace I x) :
    covFormConn I M 1 T x u = bilinTensorConn I M T x u := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun c ↦ ?_
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  have hW_md : ∀ i : Fin 2, MDifferentiableAt I I.tangent (T% (![X, Y] i)) x := fun i ↦ by
    fin_cases i
    · exact (hX x).mdifferentiableAt (by simp)
    · exact (hY x).mdifferentiableAt (by simp)
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) 1
    (W := ![X, Y]) ((hT x).mdifferentiableAt (by simp)) hW_md u
  have h2 := bilinTensorConn_apply I M ((hT x).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) u
  rw [covFormConn_def]
  simp only [evalCov_succ, evalCov_zero, Fin.tail, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [Fin.sum_univ_two] at h1
  have hu0 : Function.update (fun i : Fin 2 ↦ ![X, Y] i x) 0
      (leviCivitaConnection I M (![X, Y] 0) x u) 0 = leviCivitaConnection I M X x u := by simp
  have hu01 : Function.update (fun i : Fin 2 ↦ ![X, Y] i x) 0
      (leviCivitaConnection I M (![X, Y] 0) x u) 1 = Y x := by simp
  have hu10 : Function.update (fun i : Fin 2 ↦ ![X, Y] i x) 1
      (leviCivitaConnection I M (![X, Y] 1) x u) 0 = X x := by simp
  have hu11 : Function.update (fun i : Fin 2 ↦ ![X, Y] i x) 1
      (leviCivitaConnection I M (![X, Y] 1) x u) 1 = leviCivitaConnection I M Y x u := by simp
  rw [hu0, hu01, hu10, hu11] at h1
  rw [h1, h2]
  ring

/-- At rank `p = 1`, `covFormLaplacian` agrees with `bilinTensorLaplacian` on smooth tensors. -/
theorem covFormLaplacian_one_eq_bilinTensorLaplacian {T : Π x : M, CovForm I M 1 x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 T)) (x : M) :
    covFormLaplacian I M 1 T x = bilinTensorLaplacian I M T x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covFormLaplacian_eq_sum I M 1 T x b, bilinTensorLaplacian_eq_sum I M T x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have hT_bt : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (T y)) := hT
  let _ := instContMDiffCovariantDerivativeCovFormConn I M 1
  have h1 := (covFormConn I M 1).secondCovariantDerivative_apply
    (covT := leviCivitaConnection I M) hT x hY (Y x)
  have h2 := (bilinTensorConn I M).secondCovariantDerivative_apply
    (covT := leviCivitaConnection I M) hT_bt x hY (Y x)
  rw [← hYx, h1, h2]
  have heq : (fun y ↦ covFormConn I M 1 T y (Y y)) = fun y ↦ bilinTensorConn I M T y (Y y) :=
    funext fun y ↦ covFormConn_one_eq_bilinTensorConn_apply I M hT y (Y y)
  have hYT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞
      (covFormSection I M 1 (fun y ↦ covFormConn I M 1 T y (Y y))) := by
    have h0 := (TauCeti.Manifold.contMDiff_hom_iff (G := CovFormModel E 1) (W := CovForm I M 1)
      (covFormDeriv I M 1 T)).1 (contMDiff_covFormDeriv I M 1 hT) Y hY
    refine h0.congr fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact (covFormDeriv_apply I M 1 T y (Y y)).symm
  rw [covFormConn_one_eq_bilinTensorConn_apply I M hYT x (Y x), heq,
    covFormConn_one_eq_bilinTensorConn_apply I M hT x (leviCivitaConnection I M Y x (Y x))]

/-- **Bochner / Weitzenböck identity for `CovForm`**:
`Δ (|T|²) = 2 ⟪Δ T, T⟫ + 2 |∇ T|²`. -/
theorem laplaceBeltrami_covFormNormSq (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    laplaceBeltrami I (fun y ↦ covFormNormSq I M p (T y)) x =
      2 * covFormInner I M p (covFormLaplacian I M p T x) (T x) +
        2 * covFormNormSq I M (p + 1) (covFormDeriv I M p T x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let f : M → ℝ := fun y ↦ covFormInner I M p (T y) (T y)
  have hf : ContMDiff I 𝓘(ℝ) 2 f :=
    (contMDiff_covFormInner I M p hT hT).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hf_eq : (fun y ↦ covFormNormSq I M p (T y)) = f := funext fun y ↦ covFormNormSq_def I M p _
  rw [hf_eq, laplaceBeltrami_eq_sum_hessian I f x b, covFormLaplacian_eq_sum I M p T x b,
    covFormInner_sum_left, covFormNormSq_def, covFormInner_succ_eq_sum I M p b,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have hYT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ covFormConn I M p T y (Y y))) := by
    have h0 := (TauCeti.Manifold.contMDiff_hom_iff (G := CovFormModel E p) (W := CovForm I M p)
      (covFormDeriv I M p T)).1 (contMDiff_covFormDeriv I M p hT) Y hY
    refine h0.congr fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact (covFormDeriv_apply I M p T y (Y y)).symm
  have hYf : (fun y ↦ mvfderiv I f y (Y y)) =
      (2 : ℝ) • fun y ↦ covFormInner I M p (covFormConn I M p T y (Y y)) (T y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [mvfderiv_covFormInner I M p hT hT y (Y y), covFormInner_comm I M p (T y), ← two_mul]
  have hm1 := mvfderiv_covFormInner I M p hYT hT x (Y x)
  have hm2 := mvfderiv_covFormInner I M p hT hT x (leviCivitaConnection I M Y x (Y x))
  have h2d := (covFormConn I M p).secondCovariantDerivative_apply
    (covT := leviCivitaConnection I M) hT x hY (Y x)
  rw [← hYx, hessian_apply_eq_mvfderiv_sub x (hf x) Y Y (hY.mdifferentiableAt (by simp)), hYf,
    mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  change 2 * mvfderiv I (fun y ↦ covFormInner I M p (covFormConn I M p T y (Y y)) (T y)) x (Y x) -
      mvfderiv I (fun y ↦ covFormInner I M p (T y) (T y)) x
        (leviCivitaConnection I M Y x (Y x)) = _
  rw [hm1, hm2, covFormInner_comm I M p (T x) (covFormConn I M p T x _), h2d,
    covFormInner_sub_left, covFormDeriv_apply]
  ring

/-- Commutation of `∇` with the trace defining `covFormLaplacian`:
`(∇_u (Δ T)) = ∑_i (∇³ T)(u, b_i, b_i)`. -/
theorem covFormDeriv_covFormLaplacian_eq_sum {ι : Type*} [Fintype ι] (p : ℕ)
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    covFormDeriv I M p (covFormLaplacian I M p T) x u =
      ∑ i : ι, covFormDeriv I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T)) x
        u (b i) (b i) := by
  classical
  obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
  let S2 : Π y : M, CovForm I M (p + 2) y := covFormDeriv I M (p + 1) (covFormDeriv I M p T)
  have hS2 : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞ (covFormSection I M (p + 2) S2) :=
    contMDiff_covFormDeriv I M (p + 1) (contMDiff_covFormDeriv I M p hT)
  have hS2U (j : Fin (finrank ℝ E)) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 1))) ∞
        (covFormSection I M (p + 1) (fun y ↦ S2 y (U j y))) :=
    (TauCeti.Manifold.contMDiff_hom_iff S2).1 hS2 (U j) (hU j)
  let f (j : Fin (finrank ℝ E)) (y : M) : CovForm I M p y := S2 y (U j y) (U j y)
  have hS2UU (j : Fin (finrank ℝ E)) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (f j)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (G := CovFormModel E p) (W := CovForm I M p)
      (fun y ↦ S2 y (U j y))).1 (hS2U j) (U j) (hU j)
  have hlap_ev : ∀ᶠ y in 𝓝 x, covFormLaplacian I M p T y = ∑ j, f j y := by
    filter_upwards [hU_orth] with y hy
    rw [covFormLaplacian_eq_sum_covFormDeriv I M p hT y (covFormOrthonormalBasis I M hy)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covFormOrthonormalBasis_apply]
  have hsum_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ ∑ j, f j y)) :=
    contMDiff_covForm_finset_sum I M Finset.univ p fun j _ ↦ hS2UU j
  have hsum_md := (hsum_sm x).mdifferentiableAt (by simp)
  have hlap_md : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p))
      (covFormSection I M p (covFormLaplacian I M p T)) x :=
    hsum_md.congr_of_eventuallyEq (hlap_ev.mono fun y hy ↦ TotalSpace.ext rfl (heq_of_eq hy))
  have hloc := congrArg (fun L : TangentSpace I x →L[ℝ] CovForm I M p x ↦ L u)
    ((covFormConn I M p).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hlap_md hsum_md Filter.univ_mem hlap_ev)
  have hderiv_eq : covFormDeriv I M p (covFormLaplacian I M p T) x u =
      ∑ j : Fin (finrank ℝ E),
        (covFormDeriv I M (p + 2) S2 x u (U j x) (U j x) +
          (S2 x (leviCivitaConnection I M (U j) x u) (U j x) +
            S2 x (U j x) (leviCivitaConnection I M (U j) x u))) := by
    rw [covFormDeriv_apply, hloc, covFormConn_def,
      covFormConnOfCov_finset_sum I M (leviCivitaConnection I M) Finset.univ p
        (fun j _ ↦ hS2UU j) x u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) p
      ((hS2U j x).mdifferentiableAt (by simp)) ((hU j x).mdifferentiableAt (by simp)) u
    have h2 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) (p + 1)
      ((hS2 x).mdifferentiableAt (by simp)) ((hU j x).mdifferentiableAt (by simp)) u
    have h2_app := congrArg (fun L : CovForm I M (p + 1) x ↦ L (U j x)) h2
    simp only [sub_apply] at h2_app
    have hsub1 : covFormConnOfCov I M (leviCivitaConnection I M) p
        (fun y ↦ S2 y (U j y) (U j y)) x u =
        covFormConnOfCov I M (leviCivitaConnection I M) (p + 1)
          (fun y ↦ S2 y (U j y)) x u (U j x) +
          S2 x (U j x) (leviCivitaConnection I M (U j) x u) := by
      rw [h1]; abel
    have hsub2 : covFormConnOfCov I M (leviCivitaConnection I M) (p + 1)
        (fun y ↦ S2 y (U j y)) x u (U j x) =
        covFormDeriv I M (p + 2) S2 x u (U j x) (U j x) +
          S2 x (leviCivitaConnection I M (U j) x u) (U j x) := by
      rw [covFormDeriv_apply, covFormConn_def, h2_app]; abel
    rw [hsub1, hsub2]; abel
  have hcancel := sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew
    (LinearMap.mk₂ ℝ (fun a c ↦ S2 x a c)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) u
  have he_eq : covFormDeriv I M p (covFormLaplacian I M p T) x u =
      ∑ j : Fin (finrank ℝ E), covFormDeriv I M (p + 2) S2 x u (U j x) (U j x) := by
    rw [hderiv_eq, Finset.sum_add_distrib]
    have h0 : ∑ j : Fin (finrank ℝ E),
        (S2 x (leviCivitaConnection I M (U j) x u) (U j x) +
          S2 x (U j x) (leviCivitaConnection I M (U j) x u)) = 0 := hcancel
    rw [h0, add_zero]
  rw [he_eq]
  refine covForm_ext I M p fun w ↦ ?_
  rw [evalCov_sum, evalCov_sum]
  let e := covFormOrthonormalBasis I M hU_orth.self_of_nhds
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun a c ↦ evalCov I M p (covFormDeriv I M (p + 2) S2 x u a c) w)
      (fun _ _ _ ↦ by simp [evalCov_add]) (fun _ _ _ ↦ by simp [evalCov_smul])
      (fun _ _ _ ↦ by simp [evalCov_add]) (fun _ _ _ ↦ by simp [evalCov_smul])
  have heB : ∑ j, evalCov I M p (covFormDeriv I M (p + 2) S2 x u (U j x) (U j x)) w =
      LinearMap.BilinMap.metricTrace B := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum B e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e, B]
  rw [heB, LinearMap.BilinMap.metricTrace_eq_sum B b]
  rfl

/-- Smoothness of `covFormLaplacian I M p T` for a smooth `(0, p + 1)`-tensor `T`. -/
theorem contMDiff_covFormLaplacian (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (covFormLaplacian I M p T)) := by
  intro x
  obtain ⟨U, hU, hU_orth, -⟩ := exists_contMDiff_orthonormal_frame_near I M x
  let S2 : Π y : M, CovForm I M (p + 2) y := covFormDeriv I M (p + 1) (covFormDeriv I M p T)
  have hS2 : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞ (covFormSection I M (p + 2) S2) :=
    contMDiff_covFormDeriv I M (p + 1) (contMDiff_covFormDeriv I M p hT)
  let f (j : Fin (finrank ℝ E)) (y : M) : CovForm I M p y := S2 y (U j y) (U j y)
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ ∑ j, f j y)) :=
    contMDiff_covForm_finset_sum I M Finset.univ p fun j _ ↦
      (TauCeti.Manifold.contMDiff_hom_iff (G := CovFormModel E p) (W := CovForm I M p)
        (fun y ↦ S2 y (U j y))).1
        ((TauCeti.Manifold.contMDiff_hom_iff S2).1 hS2 (U j) (hU j)) (U j) (hU j)
  refine hsum.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU_orth] with y hy
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change covFormLaplacian I M p T y = ∑ j, f j y
  rw [covFormLaplacian_eq_sum_covFormDeriv I M p hT y (covFormOrthonormalBasis I M hy)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covFormOrthonormalBasis_apply]

end CovFormLaplacian

/-! ### 2. 3D Riemann Curvature Tensor and Exact Norm Identity `|Rm|² = 4 |Ric|² - Scal²` -/

section RiemannNorm3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- The `(0, 4)`-Riemann curvature tensor as a `CovForm I M 3 x`:
`Rm(a, c, d, e) = ⟪R(a, c) d, e⟫_ℝ`. -/
def riemannTensorCLM (x : M) : CovForm I M 3 x :=
  LinearMap.toContinuousLinearMap
    { toFun a := LinearMap.toContinuousLinearMap
        { toFun c := LinearMap.toContinuousLinearMap
            { toFun d := LinearMap.toContinuousLinearMap
                { toFun e := ⟪(leviCivitaConnection I M).curvatureTensor x a c d, e⟫_ℝ
                  map_add' _ _ := inner_add_right _ _ _
                  map_smul' _ _ := by simp [inner_smul_right] }
              map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp [inner_add_left]
              map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp [inner_smul_left] }
          map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [inner_add_left]
          map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [inner_smul_left] }
      map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [inner_add_left]
      map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [inner_smul_left] }

theorem evalCov_riemannTensorCLM {x : M} (v : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (riemannTensorCLM I M x) v =
      ⟪(leviCivitaConnection I M).curvatureTensor x (v 0) (v 1) (v 2), v 3⟫_ℝ := by
  simp only [evalCov_succ, evalCov_zero, Fin.tail]
  rfl

theorem riemannTensorCLM_apply (x : M) (a c d e : TangentSpace I x) :
    riemannTensorCLM I M x a c d e =
      ⟪(leviCivitaConnection I M).curvatureTensor x a c d, e⟫_ℝ := by
  have := evalCov_riemannTensorCLM I M ![a, c, d, e]
  simpa [evalCov_succ, evalCov_zero, Fin.tail] using this

/-- Smoothness of `riemannTensorCLM` as a section of `CovForm I M 3`. -/
theorem contMDiff_riemannTensorCLM :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 3)) ∞
      (covFormSection I M 3 (riemannTensorCLM I M)) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have hcurv : CMDiff ∞ (T% fun y ↦ (leviCivitaConnection I M).curvatureTensor y
      (W 0 y) (W 1 y) (W 2 y)) := by
    have h := (leviCivitaConnection I M).contMDiff_curvatureOperator (hW 0) (hW 1) (hW 2)
    have heq : (fun y ↦ (leviCivitaConnection I M).curvatureOperator (W 0) (W 1) (W 2) y) =
        fun y ↦ (leviCivitaConnection I M).curvatureTensor y (W 0 y) (W 1 y) (W 2 y) :=
      funext fun y ↦ (curvatureTensor_apply (leviCivitaConnection I M) y (hW 0) (hW 1) (hW 2)).symm
    simpa only [heq] using h
  have heq : (fun y ↦ evalCov I M 3 (riemannTensorCLM I M y) (fun i ↦ W i y)) =
      fun y ↦ ⟪(leviCivitaConnection I M).curvatureTensor y (W 0 y) (W 1 y) (W 2 y), W 3 y⟫_ℝ :=
    funext fun y ↦ evalCov_riemannTensorCLM I M _
  rw [heq]
  exact contMDiff_inner_tangent I M hcurv (hW 3)

/-- Exact 3D curvature norm identity: on any 3-dimensional Riemannian manifold,
`|Rm|² = 4 |Ric|² - Scal²`. -/
theorem covFormNormSq_riemannTensorCLM_dim_three (hdim : finrank ℝ E = 3) (x : M) :
    covFormNormSq I M 3 (riemannTensorCLM I M x) =
      4 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        ((leviCivitaConnection I M).scalarCurvature x) ^ 2 := by
  have hdim_tx : finrank ℝ (TangentSpace I x) = 3 := hdim
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim_tx)
  let R (i j k l : Fin 3) : ℝ :=
    ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫_ℝ
  have hRm_eq : covFormNormSq I M 3 (riemannTensorCLM I M x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, R i j k l ^ 2 := by
    rw [covFormNormSq_def, covFormInner_succ_eq_sum I M 2 b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 1 b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 0 b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covFormInner_zero_eq_sum I M b]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [riemannTensorCLM_apply, sq]
  have hRic_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ricciTensorCLM_apply, sq]
  have hScal_eq : (leviCivitaConnection I M).scalarCurvature x =
      ∑ i : Fin 3, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b
  have hRic_val (i j : Fin 3) :
      (leviCivitaConnection I M).ricciTensor x (b i) (b j) = ∑ k : Fin 3, R k i j k := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b (b i) (b j)]
    refine Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  have hantisym12 (i j k l : Fin 3) : R i j k l = -R j i k l := by
    change ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫_ℝ = _
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (b i) (b j), LinearMap.neg_apply,
      inner_neg_left]
  have hantisym34 (i j k l : Fin 3) : R i j k l = -R i j l k := by
    change ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫_ℝ = _
    rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg
      x (b i) (b j) (b k) (b l), real_inner_comm _ (b k)]
  have hpair (i j k l : Fin 3) : R i j k l = R k l i j :=
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I) x (b i) (b j) (b k) (b l)
  have hzero12 (i k l : Fin 3) : R i i k l = 0 := by have := hantisym12 i i k l; linarith
  have hzero34 (i j k : Fin 3) : R i j k k = 0 := by have := hantisym34 i j k k; linarith
  rw [hRm_eq, hRic_eq, hScal_eq]
  simp_rw [hRic_val]
  simp only [Fin.sum_univ_three, hzero12, hzero34]
  have h1001 : R 1 0 0 1 = -R 0 1 0 1 := hantisym12 1 0 0 1
  have h0110 : R 0 1 1 0 = -R 0 1 0 1 := hantisym34 0 1 1 0
  have h1010 : R 1 0 1 0 = R 0 1 0 1 := by rw [hantisym12 1 0 1 0, h0110, neg_neg]
  have h2002 : R 2 0 0 2 = -R 0 2 0 2 := hantisym12 2 0 0 2
  have h0220 : R 0 2 2 0 = -R 0 2 0 2 := hantisym34 0 2 2 0
  have h2020 : R 2 0 2 0 = R 0 2 0 2 := by rw [hantisym12 2 0 2 0, h0220, neg_neg]
  have h2112 : R 2 1 1 2 = -R 1 2 1 2 := hantisym12 2 1 1 2
  have h1221 : R 1 2 2 1 = -R 1 2 1 2 := hantisym34 1 2 2 1
  have h2121 : R 2 1 2 1 = R 1 2 1 2 := by rw [hantisym12 2 1 2 1, h1221, neg_neg]
  have h1002 : R 1 0 0 2 = -R 0 1 0 2 := hantisym12 1 0 0 2
  have h0120 : R 0 1 2 0 = -R 0 1 0 2 := hantisym34 0 1 2 0
  have h1020 : R 1 0 2 0 = R 0 1 0 2 := by rw [hantisym12 1 0 2 0, h0120, neg_neg]
  have h0201 : R 0 2 0 1 = R 0 1 0 2 := hpair 0 2 0 1
  have h2001 : R 2 0 0 1 = -R 0 1 0 2 := by rw [hantisym12 2 0 0 1, h0201]
  have h0210 : R 0 2 1 0 = -R 0 1 0 2 := by rw [hantisym34 0 2 1 0, h0201]
  have h2010 : R 2 0 1 0 = R 0 1 0 2 := by rw [hantisym12 2 0 1 0, h0210, neg_neg]
  have h1012 : R 1 0 1 2 = -R 0 1 1 2 := hantisym12 1 0 1 2
  have h0121 : R 0 1 2 1 = -R 0 1 1 2 := hantisym34 0 1 2 1
  have h1021 : R 1 0 2 1 = R 0 1 1 2 := by rw [hantisym12 1 0 2 1, h0121, neg_neg]
  have h1201 : R 1 2 0 1 = R 0 1 1 2 := hpair 1 2 0 1
  have h2101 : R 2 1 0 1 = -R 0 1 1 2 := by rw [hantisym12 2 1 0 1, h1201]
  have h1210 : R 1 2 1 0 = -R 0 1 1 2 := by rw [hantisym34 1 2 1 0, h1201]
  have h2110 : R 2 1 1 0 = R 0 1 1 2 := by rw [hantisym12 2 1 1 0, h1210, neg_neg]
  have h2012 : R 2 0 1 2 = -R 0 2 1 2 := hantisym12 2 0 1 2
  have h0221 : R 0 2 2 1 = -R 0 2 1 2 := hantisym34 0 2 2 1
  have h2021 : R 2 0 2 1 = R 0 2 1 2 := by rw [hantisym12 2 0 2 1, h0221, neg_neg]
  have h1202 : R 1 2 0 2 = R 0 2 1 2 := hpair 1 2 0 2
  have h2102 : R 2 1 0 2 = -R 0 2 1 2 := by rw [hantisym12 2 1 0 2, h1202]
  have h1220 : R 1 2 2 0 = -R 0 2 1 2 := by rw [hantisym34 1 2 2 0, h1202]
  have h2120 : R 2 1 2 0 = R 0 2 1 2 := by rw [hantisym12 2 1 2 0, h1220, neg_neg]
  rw [h1001, h0110, h1010, h2002, h0220, h2020, h2112, h1221, h2121,
    h1002, h0120, h1020, h0201, h2001, h0210, h2010,
    h1012, h0121, h1021, h1201, h2101, h1210, h2110,
    h2012, h0221, h2021, h1202, h2102, h1220, h2120]
  ring

/-- Sharp 3D upper bound `|Rm|² ≤ 4 |Ric|²`. -/
theorem covFormNormSq_riemannTensorCLM_le_four_mul_ricci
    (hdim : finrank ℝ E = 3) (x : M) :
    covFormNormSq I M 3 (riemannTensorCLM I M x) ≤
      4 * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
  rw [covFormNormSq_riemannTensorCLM_dim_three I M hdim x]
  linarith [sq_nonneg ((leviCivitaConnection I M).scalarCurvature x)]

/-- Sharp 3D lower bound `|Ric|² ≤ |Rm|²` (since `Scal² ≤ 3 |Ric|²` in dimension 3). -/
theorem ricci_le_covFormNormSq_riemannTensorCLM (hdim : finrank ℝ E = 3) (x : M) :
    bilinTensorNormSq I M (ricciTensorCLM I M x) ≤
      covFormNormSq I M 3 (riemannTensorCLM I M x) := by
  rw [covFormNormSq_riemannTensorCLM_dim_three I M hdim x]
  have hdim_tx : finrank ℝ (TangentSpace I x) = 3 := hdim
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim_tx)
  have hRic_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ricciTensorCLM_apply, sq]
  have hScal_eq : (leviCivitaConnection I M).scalarCurvature x =
      ∑ i : Fin 3, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b
  have h3 : ((leviCivitaConnection I M).scalarCurvature x) ^ 2 ≤
      3 * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
    rw [hScal_eq, hRic_eq]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 0) (b 0) -
        (leviCivitaConnection I M).ricciTensor x (b 1) (b 1)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 1) (b 1) -
        (leviCivitaConnection I M).ricciTensor x (b 2) (b 2)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 2) (b 2) -
        (leviCivitaConnection I M).ricciTensor x (b 0) (b 0)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 0) (b 1)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 0) (b 2)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 1) (b 0)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 1) (b 2)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 2) (b 0)),
      sq_nonneg ((leviCivitaConnection I M).ricciTensor x (b 2) (b 1))]
  linarith

end RiemannNorm3D

end TauCeti.Manifold
