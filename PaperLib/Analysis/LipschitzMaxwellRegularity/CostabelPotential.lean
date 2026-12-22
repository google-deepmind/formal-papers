module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Costabel Newtonian Potentials and Smooth Helmholtz Decomposition

This module provides real vector calculus on `Euclid3`, real/imaginary splitting of complex
$\mathbf{H}_0(\mathrm{curl}, \Omega) \cap H(\mathrm{div}, \Omega)$ fields, $L^2$ bounds for
the 3D Newtonian potential $G_3 = \mathrm{newtonianKernel}\;3$ and its first and second
derivatives (using Young's inequality and the $L^2$-bounded Hessian Fourier multiplier), and the
exact pointwise Helmholtz--Costabel decomposition for mollified fields.

## Main declarations

* `MeasureTheory.gradReal`, `MeasureTheory.divReal`, `MeasureTheory.curlReal`:
  classical real gradient, divergence, and curl on `Euclid3`.
* `MeasureTheory.cVec3Re`, `MeasureTheory.cVec3Im`, `MeasureTheory.MemRealH0CurlDivOn`:
  real/imaginary extraction and real $\mathbf{H}_0(\mathrm{curl}) \cap H(\mathrm{div})$ predicate.
* `MeasureTheory.memRealH0CurlDivOn_re`, `MeasureTheory.memRealH0CurlDivOn_im`:
  real and imaginary parts inherit the real curl--div equations.
* `MeasureTheory.eLpNorm_newtonianKernel3_conv_ball_le`,
  `MeasureTheory.eLpNorm_partial_newtonianKernel3_conv_ball_le`,
  `MeasureTheory.eLpNorm_partial_partial_newtonianKernel3_conv_le`:
  uniform $L^2$ bounds for $G_3 \star f$, $\partial_j (G_3 \star f)$, and
  $\partial_i \partial_j (G_3 \star f)$.
* `MeasureTheory.smooth_helmholtz_decomp`:
  exact pointwise decomposition $u = r + \nabla \varphi$ for smooth compactly supported fields.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology InnerProductSpace Laplacian ContinuousLinearMap
open scoped ContDiff Convolution ENNReal RealInnerProductSpace

section RealVectorCalculus

lemma contDiff_coord {m : ℕ∞ω} {F : Euclid3 → Euclid3} (hF : ContDiff ℝ m F)
    (j : Fin 3) : ContDiff ℝ m (fun y ↦ F y j) := by
  simpa [Function.comp_def] using (EuclideanSpace.proj j).contDiff.comp hF

private lemma contDiffAt_coord {m : ℕ∞ω} {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : ContDiffAt ℝ m F x) (j : Fin 3) : ContDiffAt ℝ m (fun y ↦ F y j) x := by
  simpa [Function.comp_def] using (EuclideanSpace.proj j).contDiff.contDiffAt.comp x hF

/-- Classical real gradient $\nabla \varphi$ on $\mathbb{R}^3$. -/
@[expose] def gradReal (φ : Euclid3 → ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j ↦ partialDerivReal j φ x

/-- Coordinate evaluation of `gradReal`. -/
@[simp] lemma gradReal_apply (φ : Euclid3 → ℝ) (x : Euclid3) (j : Fin 3) :
    gradReal φ x j = partialDerivReal j φ x := rfl

/-- Classical real divergence $\mathrm{div}\,F$ on $\mathbb{R}^3$. -/
@[expose] def divReal (F : Euclid3 → Euclid3) (x : Euclid3) : ℝ :=
  ∑ j : Fin 3, partialDerivReal j (fun y ↦ F y j) x

/-- Evaluation of `divReal`. -/
lemma divReal_apply (F : Euclid3 → Euclid3) (x : Euclid3) :
    divReal F x = ∑ j : Fin 3, partialDerivReal j (fun y ↦ F y j) x := rfl

/-- Classical real curl $\nabla \times F$ on $\mathbb{R}^3$. -/
@[expose] def curlReal (F : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2
    ![partialDerivReal 1 (fun y ↦ F y 2) x - partialDerivReal 2 (fun y ↦ F y 1) x,
      partialDerivReal 2 (fun y ↦ F y 0) x - partialDerivReal 0 (fun y ↦ F y 2) x,
      partialDerivReal 0 (fun y ↦ F y 1) x - partialDerivReal 1 (fun y ↦ F y 0) x]

@[simp] lemma curlReal_apply_zero (F : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal F x 0 =
      partialDerivReal 1 (fun y ↦ F y 2) x - partialDerivReal 2 (fun y ↦ F y 1) x := rfl

@[simp] lemma curlReal_apply_one (F : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal F x 1 =
      partialDerivReal 2 (fun y ↦ F y 0) x - partialDerivReal 0 (fun y ↦ F y 2) x := rfl

@[simp] lemma curlReal_apply_two (F : Euclid3 → Euclid3) (x : Euclid3) :
    curlReal F x 2 =
      partialDerivReal 0 (fun y ↦ F y 1) x - partialDerivReal 1 (fun y ↦ F y 0) x := rfl

lemma contDiff_gradReal_of_le {m n : ℕ∞ω} {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ n φ)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (gradReal φ) :=
  contDiff_piLp' 2 fun j ↦ contDiff_partialDerivReal_of_le j hφ hmn

lemma contDiff_gradReal {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradReal φ) :=
  contDiff_gradReal_of_le hφ (by simp)

lemma contDiff_curlReal_of_le {m n : ℕ∞ω} {F : Euclid3 → Euclid3} (hF : ContDiff ℝ n F)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (curlReal F) := by
  have hcoord : ∀ j : Fin 3, ContDiff ℝ n (fun y ↦ F y j) := contDiff_coord hF
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · exact (contDiff_partialDerivReal_of_le 1 (hcoord 2) hmn).sub
      (contDiff_partialDerivReal_of_le 2 (hcoord 1) hmn)
  · exact (contDiff_partialDerivReal_of_le 2 (hcoord 0) hmn).sub
      (contDiff_partialDerivReal_of_le 0 (hcoord 2) hmn)
  · exact (contDiff_partialDerivReal_of_le 0 (hcoord 1) hmn).sub
      (contDiff_partialDerivReal_of_le 1 (hcoord 0) hmn)

lemma contDiff_curlReal {F : Euclid3 → Euclid3} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (curlReal F) :=
  contDiff_curlReal_of_le hF (by simp)

private lemma differentiableAt_partialDerivReal {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partialDerivReal i f) x := by
  have hfun : partialDerivReal i f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ f :=
    funext fun y ↦ partialDerivReal_apply i f y
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma partialDerivReal_comm_at {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDerivReal i (partialDerivReal j f) x = partialDerivReal j (partialDerivReal i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf_j : partialDerivReal j f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    funext fun y ↦ partialDerivReal_apply j f y
  have hf_i : partialDerivReal i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ partialDerivReal_apply i f y
  simp only [partialDerivReal_apply]
  rw [hf_j, hf_i]
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma partialDerivReal_sub_at {f g : Euclid3 → ℝ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialDerivReal j (fun y ↦ f y - g y) x =
      partialDerivReal j f x - partialDerivReal j g x := by
  simp only [partialDerivReal_apply]
  rw [fderiv_fun_sub hf hg, sub_apply]

private lemma partialDerivReal_sum_at {ι : Type*} (s : Finset ι) {f : ι → Euclid3 → ℝ}
    {x : Euclid3} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    partialDerivReal j (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, partialDerivReal j (f i) x := by
  simp only [partialDerivReal_apply]
  rw [fderiv_fun_sum hf, sum_apply]

lemma laplacian_eq_sum_partialDerivReal {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ j : Fin 3, partialDerivReal j (partialDerivReal j f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : EuclideanSpace.basisFun (Fin 3) ℝ j = EuclideanSpace.single j 1 := by
    ext k; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hf_j : partialDerivReal j f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    funext fun y ↦ partialDerivReal_apply j f y
  rw [hbj, partialDerivReal_apply, hf_j]

lemma divReal_gradReal_eq_laplacian {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) :
    divReal (gradReal f) x = Δ f x := by
  rw [divReal_apply, laplacian_eq_sum_partialDerivReal hf]
  rfl

lemma divReal_curlReal_eq_zero {F : Euclid3 → Euclid3} {x : Euclid3} (hF : ContDiffAt ℝ 2 F x) :
    divReal (curlReal F) x = 0 := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ F y j) x := contDiffAt_coord hF
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDerivReal i (fun y ↦ F y j)) x :=
    fun i j ↦ differentiableAt_partialDerivReal (hc j) i
  rw [divReal_apply, Fin.sum_univ_three]
  simp only [curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two]
  rw [partialDerivReal_sub_at (hd 1 2) (hd 2 1) 0,
    partialDerivReal_sub_at (hd 2 0) (hd 0 2) 1,
    partialDerivReal_sub_at (hd 0 1) (hd 1 0) 2,
    partialDerivReal_comm_at (hc 2) 0 1,
    partialDerivReal_comm_at (hc 1) 0 2,
    partialDerivReal_comm_at (hc 0) 1 2]
  ring

lemma curlReal_curlReal_sub_gradReal_divReal {B : Euclid3 → Euclid3} {x : Euclid3}
    (hB : ContDiffAt ℝ 2 B x) (j : Fin 3) :
    curlReal (curlReal B) x j - gradReal (divReal B) x j = - Δ (fun y ↦ B y j) x := by
  have hc : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ B y k) x := contDiffAt_coord hB
  have hd : ∀ i k : Fin 3, DifferentiableAt ℝ (partialDerivReal i (fun y ↦ B y k)) x :=
    fun i k ↦ differentiableAt_partialDerivReal (hc k) i
  rw [gradReal_apply, laplacian_eq_sum_partialDerivReal (hc j), Fin.sum_univ_three]
  have hdiv : partialDerivReal j (divReal B) x =
      partialDerivReal j (partialDerivReal 0 (fun y ↦ B y 0)) x +
      partialDerivReal j (partialDerivReal 1 (fun y ↦ B y 1)) x +
      partialDerivReal j (partialDerivReal 2 (fun y ↦ B y 2)) x := by
    have hfun : divReal B = fun y ↦ ∑ k : Fin 3, partialDerivReal k (fun z ↦ B z k) y := rfl
    rw [hfun, partialDerivReal_sum_at Finset.univ (fun k _ ↦ hd k k) j, Fin.sum_univ_three]
  rw [hdiv]
  fin_cases j
  · simp only [Fin.zero_eta, curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two]
    rw [partialDerivReal_sub_at (hd 0 1) (hd 1 0) 1,
      partialDerivReal_sub_at (hd 2 0) (hd 0 2) 2,
      partialDerivReal_comm_at (hc 1) 1 0,
      partialDerivReal_comm_at (hc 2) 2 0]
    ring
  · simp only [Fin.mk_one, curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two]
    rw [partialDerivReal_sub_at (hd 1 2) (hd 2 1) 2,
      partialDerivReal_sub_at (hd 0 1) (hd 1 0) 0,
      partialDerivReal_comm_at (hc 2) 2 1,
      partialDerivReal_comm_at (hc 0) 0 1]
    ring
  · simp only [Fin.reduceFinMk, curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two]
    rw [partialDerivReal_sub_at (hd 2 0) (hd 0 2) 0,
      partialDerivReal_sub_at (hd 1 2) (hd 2 1) 1,
      partialDerivReal_comm_at (hc 0) 0 2,
      partialDerivReal_comm_at (hc 1) 1 2]
    ring

end RealVectorCalculus

section ComplexToRealSplitting

/-- Coordinatewise real part of a complex 3-vector field. -/
@[expose] def cVec3Re (u : Euclid3 → Vec3C) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j ↦ (u x j).re

/-- Coordinatewise imaginary part of a complex 3-vector field. -/
@[expose] def cVec3Im (u : Euclid3 → Vec3C) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j ↦ (u x j).im

@[simp] lemma cVec3Re_apply (u : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    cVec3Re u x j = (u x j).re := rfl

@[simp] lemma cVec3Im_apply (u : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    cVec3Im u x j = (u x j).im := rfl

lemma cNormVec3CRe_le (u : Euclid3 → Vec3C) (x : Euclid3) : ‖cVec3Re u x‖ ≤ ‖u x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := Complex.abs_re_le_norm (u x j)
  simpa only [cVec3Re_apply, Real.norm_eq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

lemma cNormVec3CIm_le (u : Euclid3 → Vec3C) (x : Euclid3) : ‖cVec3Im u x‖ ≤ ‖u x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := Complex.abs_im_le_norm (u x j)
  simpa only [cVec3Im_apply, Real.norm_eq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

private def vec3CReCLM : Vec3C →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j).re
      map_add' := fun a b ↦ by ext j; simp
      map_smul' := fun c a ↦ by ext j; simp }

private def vec3CImCLM : Vec3C →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j).im
      map_add' := fun a b ↦ by ext j; simp
      map_smul' := fun c a ↦ by ext j; simp }

lemma cMemLpVec3CRe {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    MemLp (cVec3Re u) 2 μ :=
  hu.mono (vec3CReCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ (cNormVec3CRe_le u))

lemma cMemLpVec3CIm {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    MemLp (cVec3Im u) 2 μ :=
  hu.mono (vec3CImCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ (cNormVec3CIm_le u))

lemma cLpNormVec3CRe_le {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    lpNorm (cVec3Re u) 2 μ ≤ lpNorm u 2 μ :=
  ENNReal.toReal_mono hu.eLpNorm_lt_top.ne <|
    eLpNorm_mono (cMemLpVec3CRe hu).aestronglyMeasurable (cNormVec3CRe_le u)

lemma cLpNormVec3CIm_le {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    lpNorm (cVec3Im u) 2 μ ≤ lpNorm u 2 μ :=
  ENNReal.toReal_mono hu.eLpNorm_lt_top.ne <|
    eLpNorm_mono (cMemLpVec3CIm hu).aestronglyMeasurable (cNormVec3CIm_le u)

/-- Real-valued $\mathbf{H}_0(\mathrm{curl}, \Omega) \cap H(\mathrm{div}, \Omega)$ predicate. -/
@[expose] def MemRealH0CurlDivOn (Ω : Set Euclid3) (u w : Euclid3 → Euclid3)
    (g : Euclid3 → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp w 2 (volume.restrict Ω) ∧
  MemLp g 2 (volume.restrict Ω) ∧
  (∀ Φ : Euclid3 → Euclid3, ContDiff ℝ ∞ Φ →
    ∫ x in Ω, ⟪u x, curlReal Φ x⟫_ℝ = ∫ x in Ω, ⟪w x, Φ x⟫_ℝ) ∧
  (∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω ψ →
    ∫ x in Ω, ⟪u x, gradReal ψ x⟫_ℝ = -∫ x in Ω, g x * ψ x)

private lemma fderiv_ofReal_single {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3)
    (x : Euclid3) :
    fderiv ℝ (fun y ↦ (φ y : ℂ)) x (EuclideanSpace.single j 1) =
      (fderiv ℝ φ x (EuclideanSpace.single j 1) : ℂ) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable one_ne_zero x).hasFDerivAt
  have hc : HasFDerivAt (fun y ↦ (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd
  rw [hc.fderiv]; rfl

private lemma classicalCurlVec3C_realToVec3C {Φ : Euclid3 → Euclid3} (hΦ : ContDiff ℝ ∞ Φ)
    (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ realToVec3C (Φ y)) x = realToVec3C (curlReal Φ x) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦
    (contDiff_coord hΦ j).of_le (by simp)
  ext j; fin_cases j
  · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, curlReal_apply_zero, realToVec3C_apply,
      partialDerivComplex_apply, partialDerivReal_apply, Complex.ofReal_sub]
    rw [fderiv_ofReal_single (hc 2) 1 x, fderiv_ofReal_single (hc 1) 2 x]
  · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, curlReal_apply_one, realToVec3C_apply,
      partialDerivComplex_apply, partialDerivReal_apply, Complex.ofReal_sub]
    rw [fderiv_ofReal_single (hc 0) 2 x, fderiv_ofReal_single (hc 2) 0 x]
  · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, curlReal_apply_two,
      realToVec3C_apply, partialDerivComplex_apply, partialDerivReal_apply, Complex.ofReal_sub]
    rw [fderiv_ofReal_single (hc 1) 0 x, fderiv_ofReal_single (hc 0) 1 x]

private lemma classicalGradScalar3C_ofReal {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : Euclid3) :
    classicalGradScalar3C (fun y ↦ (ψ y : ℂ)) x = realToVec3C (gradReal ψ x) := by
  ext j
  simp only [classicalGradScalar3C_apply, gradReal_apply, realToVec3C_apply,
    partialDerivComplex_apply, partialDerivReal_apply]
  exact fderiv_ofReal_single (hψ.of_le (by simp)) j x

private lemma inner_realToVec3C_re (u : Euclid3 → Vec3C) (v : Euclid3 → Euclid3) (x : Euclid3) :
    (⟪u x, realToVec3C (v x)⟫_ℂ).re = ⟪cVec3Re u x, v x⟫_ℝ := by
  simp only [PiLp.inner_apply, Complex.re_sum, RCLike.inner_apply, realToVec3C_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    cVec3Re_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_realToVec3C_im (u : Euclid3 → Vec3C) (v : Euclid3 → Euclid3) (x : Euclid3) :
    (⟪u x, realToVec3C (v x)⟫_ℂ).im = -⟪cVec3Im u x, v x⟫_ℝ := by
  simp only [PiLp.inner_apply, Complex.im_sum, RCLike.inner_apply, realToVec3C_apply,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    zero_mul, cVec3Im_apply, conj_trivial, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrableOn_inner_realToVec3C {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
    {v : Euclid3 → Euclid3} (hv : Continuous v) :
    IntegrableOn (fun x ↦ ⟪u x, realToVec3C (v x)⟫_ℂ) Ω volume := by
  have hvC : Continuous (fun x ↦ realToVec3C (v x)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp hv))
  have hv_lp : MemLp (fun x ↦ realToVec3C (v x)) 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hvC
  have hprod : Integrable (fun x ↦ ‖u x‖ * ‖realToVec3C (v x)‖) (volume.restrict Ω) :=
    hu.norm.integrable_mul hv_lp.norm
  exact hprod.mono' (hu.aestronglyMeasurable.inner hv_lp.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ norm_inner_le_norm (u x) (realToVec3C (v x)))

/-- The real part of a complex $\mathbf{H}_0(\mathrm{curl}) \cap H(\mathrm{div})$ field
satisfies `MemRealH0CurlDivOn`. -/
lemma memRealH0CurlDivOn_re {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u w : Euclid3 → Vec3C} {g : Euclid3 → ℂ} (hcurl : MemH0CurlOn Ω u w)
    (hg : MemLp g 2 (volume.restrict Ω)) (hdiv : HasWeakDivOn Ω u g) :
    MemRealH0CurlDivOn Ω (cVec3Re u) (cVec3Re w) (fun x ↦ (g x).re) := by
  refine ⟨cMemLpVec3CRe hcurl.1, cMemLpVec3CRe hcurl.2.1,
    hg.mono (Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (g x)),
    fun Φ hΦ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hΦC : ContDiff ℝ ∞ (fun x ↦ realToVec3C (Φ x)) :=
      contDiff_piLp' 2 fun j ↦ Complex.ofRealCLM.contDiff.comp (contDiff_coord hΦ j)
    have hEq := congrArg Complex.re (hcurl.2.2 (fun x ↦ realToVec3C (Φ x)) hΦC)
    have hint1 : IntegrableOn
        (fun x ↦ ⟪u x, classicalCurlVec3C (fun y ↦ realToVec3C (Φ y)) x⟫_ℂ) Ω volume := by
      have h1 := integrableOn_inner_realToVec3C hbdd hcurl.1 (contDiff_curlReal hΦ).continuous
      exact h1.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [classicalCurlVec3C_realToVec3C hΦ x])
    have hint2 : IntegrableOn (fun x ↦ ⟪w x, realToVec3C (Φ x)⟫_ℂ) Ω volume :=
      integrableOn_inner_realToVec3C hbdd hcurl.2.1 hΦ.continuous
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint1,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint2] at hEq
    simpa only [Complex.reCLM_apply, classicalCurlVec3C_realToVec3C hΦ,
      inner_realToVec3C_re] using hEq
  · have hψC : IsSmoothCompactComplexTestOn Ω (fun x ↦ (ψ x : ℂ)) :=
      ⟨by simpa using hψ,
        ⟨HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp),
          contDiff_const, by simp⟩⟩
    have hEq := congrArg Complex.re (hdiv.2.2 (fun x ↦ (ψ x : ℂ)) hψC)
    simp only [Complex.ofReal_one, one_smul] at hEq
    have hint1 : IntegrableOn
        (fun x ↦ ⟪u x, classicalGradScalar3C (fun y ↦ (ψ y : ℂ)) x⟫_ℂ) Ω volume := by
      have h1 := integrableOn_inner_realToVec3C hbdd hcurl.1
        (contDiff_gradReal hψ.2.1).continuous
      exact h1.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [classicalGradScalar3C_ofReal hψ.2.1 x])
    have hint2 : IntegrableOn (fun x ↦ star (g x) * (ψ x : ℂ)) Ω volume := by
      have hψ_lp : MemLp (fun x ↦ (ψ x : ℂ)) 2 (volume.restrict Ω) :=
        memLp_two_of_continuous_on_bounded hbdd (Complex.continuous_ofReal.comp hψ.2.1.continuous)
      have hsg : MemLp (fun x ↦ star (g x)) 2 (volume.restrict Ω) :=
        hg.mono (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by simp)
      exact hsg.integrable_mul hψ_lp
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint1,
      Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint2] at hEq
    simpa only [Complex.reCLM_apply, classicalGradScalar3C_ofReal hψ.2.1, inner_realToVec3C_re,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using hEq

/-- The imaginary part of a complex $\mathbf{H}_0(\mathrm{curl}) \cap H(\mathrm{div})$ field
satisfies `MemRealH0CurlDivOn`. -/
lemma memRealH0CurlDivOn_im {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u w : Euclid3 → Vec3C} {g : Euclid3 → ℂ} (hcurl : MemH0CurlOn Ω u w)
    (hg : MemLp g 2 (volume.restrict Ω)) (hdiv : HasWeakDivOn Ω u g) :
    MemRealH0CurlDivOn Ω (cVec3Im u) (cVec3Im w) (fun x ↦ (g x).im) := by
  refine ⟨cMemLpVec3CIm hcurl.1, cMemLpVec3CIm hcurl.2.1,
    hg.mono (Complex.continuous_im.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (g x)),
    fun Φ hΦ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hΦC : ContDiff ℝ ∞ (fun x ↦ realToVec3C (Φ x)) :=
      contDiff_piLp' 2 fun j ↦ Complex.ofRealCLM.contDiff.comp (contDiff_coord hΦ j)
    have hEq := congrArg Complex.im (hcurl.2.2 (fun x ↦ realToVec3C (Φ x)) hΦC)
    have hint1 : IntegrableOn
        (fun x ↦ ⟪u x, classicalCurlVec3C (fun y ↦ realToVec3C (Φ y)) x⟫_ℂ) Ω volume := by
      have h1 := integrableOn_inner_realToVec3C hbdd hcurl.1 (contDiff_curlReal hΦ).continuous
      exact h1.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [classicalCurlVec3C_realToVec3C hΦ x])
    have hint2 : IntegrableOn (fun x ↦ ⟪w x, realToVec3C (Φ x)⟫_ℂ) Ω volume :=
      integrableOn_inner_realToVec3C hbdd hcurl.2.1 hΦ.continuous
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint1,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint2] at hEq
    simp only [Complex.imCLM_apply, classicalCurlVec3C_realToVec3C hΦ,
      inner_realToVec3C_im, integral_neg, neg_inj] at hEq
    exact hEq
  · have hψC : IsSmoothCompactComplexTestOn Ω (fun x ↦ (ψ x : ℂ)) :=
      ⟨by simpa using hψ,
        ⟨HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp),
          contDiff_const, by simp⟩⟩
    have hEq := congrArg Complex.im (hdiv.2.2 (fun x ↦ (ψ x : ℂ)) hψC)
    simp only [Complex.ofReal_one, one_smul] at hEq
    have hint1 : IntegrableOn
        (fun x ↦ ⟪u x, classicalGradScalar3C (fun y ↦ (ψ y : ℂ)) x⟫_ℂ) Ω volume := by
      have h1 := integrableOn_inner_realToVec3C hbdd hcurl.1
        (contDiff_gradReal hψ.2.1).continuous
      exact h1.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [classicalGradScalar3C_ofReal hψ.2.1 x])
    have hint2 : IntegrableOn (fun x ↦ star (g x) * (ψ x : ℂ)) Ω volume := by
      have hψ_lp : MemLp (fun x ↦ (ψ x : ℂ)) 2 (volume.restrict Ω) :=
        memLp_two_of_continuous_on_bounded hbdd (Complex.continuous_ofReal.comp hψ.2.1.continuous)
      have hsg : MemLp (fun x ↦ star (g x)) 2 (volume.restrict Ω) :=
        hg.mono (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by simp)
      exact hsg.integrable_mul hψ_lp
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint1,
      Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint2] at hEq
    simp only [Complex.imCLM_apply, classicalGradScalar3C_ofReal hψ.2.1, inner_realToVec3C_im,
      Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, neg_mul, integral_neg] at hEq
    linarith

end ComplexToRealSplitting

section NewtonianPotentialBounds

private lemma fderiv_comp_const_sub {f : Euclid3 → ℝ} {x t : Euclid3}
    (hf : DifferentiableAt ℝ f (x - t)) (v : Euclid3) :
    fderiv ℝ (fun s ↦ f (x - s)) t v = -fderiv ℝ f (x - t) v := by
  have hd1 : HasFDerivAt (fun s : Euclid3 ↦ x - s) (-ContinuousLinearMap.id ℝ Euclid3) t :=
    (hasFDerivAt_id t).const_sub x
  have hd2 : HasFDerivAt f (fderiv ℝ f (x - t)) (x - t) := hf.hasFDerivAt
  have hcomp : HasFDerivAt (fun s ↦ f (x - s))
      ((fderiv ℝ f (x - t)).comp (-ContinuousLinearMap.id ℝ Euclid3)) t := hd2.comp t hd1
  rw [hcomp.fderiv]
  simp

lemma partialDerivReal_newtonianKernel3_conv {f : Euclid3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f) x =
      ((fun z ↦ partialDerivReal j (TauCeti.newtonianKernel 3) z) ⋆ f) x := by
  let ej : Euclid3 := EuclideanSpace.single j 1
  rw [partialDerivReal_apply,
    hfc.fderiv_convolution_right_apply (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel 3)
      hf x ej]
  let g : Euclid3 → ℝ := fun t ↦ f (x - t)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := by
    let hhomeo : Homeomorph Euclid3 Euclid3 :=
      (Homeomorph.neg Euclid3).trans (Homeomorph.addLeft x)
    have heq : g = f ∘ hhomeo := by ext t; simp [g, hhomeo, sub_eq_add_neg]
    rw [heq]
    exact hfc.comp_homeomorph hhomeo
  have hdg : ∀ t, fderiv ℝ g t ej = -fderiv ℝ f (x - t) ej := fun t ↦
    fderiv_comp_const_sub (hf.differentiable one_ne_zero (x - t)) ej
  have hibp := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg hgc ej
  simp only [convolution_def, lsmul_apply, smul_eq_mul, partialDerivReal_apply] at hibp ⊢
  simp_rw [hdg, mul_neg, integral_neg, neg_inj] at hibp
  exact hibp

private lemma eLpNorm_conv_ball_le {R : ℝ} {K : Euclid3 → ℝ}
    (hK : LocallyIntegrable K volume) {f : Euclid3 → ℝ} (hf : MemLp f 2 volume)
    (hf_supp : tsupport f ⊆ closedBall (0 : Euclid3) R) :
    eLpNorm (K ⋆ f) 2 (volume.restrict (ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal (∫ z in closedBall (0 : Euclid3) (2 * R), ‖K z‖) *
        eLpNorm f 2 volume := by
  let Kcut : Euclid3 → ℝ := (closedBall (0 : Euclid3) (2 * R)).indicator K
  have hKcut_int : Integrable Kcut volume :=
    (hK.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).integrable_indicator
      measurableSet_closedBall
  have hconv_eq : ∀ x ∈ ball (0 : Euclid3) R, (K ⋆ f) x = (Kcut ⋆ f) x := fun x hx ↦ by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ closedBall (0 : Euclid3) (2 * R)
    · simp [Kcut, indicator_of_mem ht]
    · have hxt : x - t ∉ tsupport f := by
        intro hmem
        have h1 : ‖x - t‖ ≤ R := mem_closedBall_zero_iff.mp (hf_supp hmem)
        have h2 : ‖x‖ < R := mem_ball_zero_iff.mp hx
        have h3 : ‖t‖ ≤ ‖x‖ + ‖x - t‖ := by
          simpa [sub_sub_cancel] using norm_sub_le x (x - t)
        exact ht (mem_closedBall_zero_iff.mpr (by linarith))
      simp [Kcut, indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport hxt]
  have hae_eq : (K ⋆ f) =ᵐ[volume.restrict (ball (0 : Euclid3) R)] (Kcut ⋆ f) :=
    (ae_restrict_mem measurableSet_ball).mono hconv_eq
  have hae_lp : TauCeti.convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top Kcut volume
      (hf.toLp f) =ᵐ[volume] Kcut ⋆ f :=
    TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hKcut_int hf
  have hnorm_Kcut : ∫ z, ‖Kcut z‖ = ∫ z in closedBall (0 : Euclid3) (2 * R), ‖K z‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; ext z
    by_cases hz : z ∈ closedBall (0 : Euclid3) (2 * R) <;> simp [Kcut, hz]
  have hop :=
    (TauCeti.convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top Kcut volume).le_of_opNorm_le
      (TauCeti.norm_convolutionLp_le ENNReal.ofNat_ne_top Kcut) (hf.toLp f)
  have hnn : 0 ≤ ∫ z in closedBall (0 : Euclid3) (2 * R), ‖K z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  calc eLpNorm (K ⋆ f) 2 (volume.restrict (ball (0 : Euclid3) R))
      = eLpNorm (Kcut ⋆ f) 2 (volume.restrict (ball (0 : Euclid3) R)) := eLpNorm_congr_ae hae_eq
    _ ≤ eLpNorm (Kcut ⋆ f) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ‖TauCeti.convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top Kcut volume
          (hf.toLp f)‖ₑ := by
        rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae hae_lp.symm
    _ ≤ ENNReal.ofReal ((∫ z, ‖Kcut z‖) * ‖hf.toLp f‖) := by
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hop
    _ = ENNReal.ofReal (∫ z in closedBall (0 : Euclid3) (2 * R), ‖K z‖) *
          eLpNorm f 2 volume := by
        rw [hnorm_Kcut, ENNReal.ofReal_mul hnn, ofReal_norm, MeasureTheory.Lp.eNorm_def]
        exact congrArg _ (eLpNorm_congr_ae hf.coeFn_toLp)

lemma eLpNorm_newtonianKernel3_conv_ball_le {R : ℝ} {f : Euclid3 → ℝ}
    (hf : MemLp f 2 volume) (hf_supp : tsupport f ⊆ closedBall (0 : Euclid3) R) :
    eLpNorm (TauCeti.newtonianKernel 3 ⋆ f) 2 (volume.restrict (ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal (∫ z in closedBall (0 : Euclid3) (2 * R),
        ‖TauCeti.newtonianKernel 3 z‖) * eLpNorm f 2 volume :=
  eLpNorm_conv_ball_le (TauCeti.locallyIntegrable_newtonianKernel 3) hf hf_supp

lemma eLpNorm_partial_newtonianKernel3_conv_ball_le {R : ℝ}
    {f : Euclid3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ closedBall (0 : Euclid3) R) (j : Fin 3) :
    eLpNorm (partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f)) 2
        (volume.restrict (ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal (∫ z in closedBall (0 : Euclid3) (2 * R),
          ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖) * eLpNorm f 2 volume := by
  have hfun : partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f) =
      (fun z ↦ partialDerivReal j (TauCeti.newtonianKernel 3) z) ⋆ f :=
    funext (partialDerivReal_newtonianKernel3_conv hf hfc j)
  rw [hfun]
  have hfd_loc : LocallyIntegrable (fderiv ℝ (TauCeti.newtonianKernel 3)) volume :=
    TauCeti.locallyIntegrable_fderiv_newtonianKernel 3
  have hK_loc : LocallyIntegrable
      (fun z ↦ partialDerivReal j (TauCeti.newtonianKernel 3) z) volume := by
    intro x
    obtain ⟨s, hs, hint⟩ := hfd_loc x
    refine ⟨s, hs, ?_⟩
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j 1)).integrable_comp hint).congr
      (ae_of_all _ fun z ↦ by simp [partialDerivReal_apply])
  have hle := eLpNorm_conv_ball_le hK_loc
    (hf.continuous.memLp_of_hasCompactSupport hfc) hf_supp
  refine hle.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  refine setIntegral_mono_on
    (hK_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).norm
    (hfd_loc.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).norm
    measurableSet_closedBall fun z _ ↦ ?_
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (TauCeti.newtonianKernel 3) z)
    (EuclideanSpace.single j 1)
  simpa [partialDerivReal_apply] using h1

lemma eLpNorm_partial_partial_newtonianKernel3_conv_le {f : Euclid3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (i j : Fin 3) :
    eLpNorm (partialDerivReal i (partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f))) 2 volume ≤
      eLpNorm f 2 volume := by
  let fc : Euclid3 → ℂ := fun x ↦ (f x : ℂ)
  have hfc_cd : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  have hfc_supp : HasCompactSupport fc := hfc.comp_left Complex.ofReal_zero
  have hfc_lp : MemLp fc 2 volume := hfc_cd.continuous.memLp_of_hasCompactSupport hfc_supp
  have hconv_eq : (TauCeti.newtonianKernel 3 ⋆ fc) =
      fun x ↦ ((TauCeti.newtonianKernel 3 ⋆ f) x : ℂ) := by
    ext x
    simp only [convolution_def, lsmul_apply, smul_eq_mul, fc, Complex.real_smul]
    have hint : Integrable (fun t ↦ TauCeti.newtonianKernel 3 t * f (x - t)) volume := by
      have h1 := hfc.convolutionExists_right (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel 3) hf.continuous x
      simpa [convolution_def, lsmul_apply, smul_eq_mul] using h1.integrable
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint
    simpa [Complex.ofRealCLM_apply] using hcomm
  let ei : Euclid3 := EuclideanSpace.single i 1
  let ej : Euclid3 := EuclideanSpace.single j 1
  have hu : ContDiff ℝ 2 (TauCeti.newtonianKernel 3 ⋆ f) :=
    TauCeti.contDiff_newtonianKernel_convolution (hf.of_le (by simp)) hfc
  have hhess_eq : ∀ x,
      iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3 ⋆ fc) x ![ei, ej] =
        ((partialDerivReal i (partialDerivReal j
          (TauCeti.newtonianKernel 3 ⋆ f)) x : ℝ) : ℂ) := by
    intro x
    rw [hconv_eq, iteratedFDeriv_two_apply]
    have hd1 : ∀ y, fderiv ℝ (fun z ↦ ((TauCeti.newtonianKernel 3 ⋆ f) z : ℂ)) y =
        Complex.ofRealCLM.comp (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f) y) := fun y ↦
      (Complex.ofRealCLM.hasFDerivAt.comp y
        ((hu.differentiable (by norm_num) y).hasFDerivAt)).fderiv
    have hd2 : HasFDerivAt
        (fun y ↦ fderiv ℝ (fun z ↦ ((TauCeti.newtonianKernel 3 ⋆ f) z : ℂ)) y)
        ((ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).comp
          (fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f)) x)) x := by
      have hfun : (fun y ↦ fderiv ℝ (fun z ↦ ((TauCeti.newtonianKernel 3 ⋆ f) z : ℂ)) y) =
          fun y ↦ ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM
            (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f) y) := funext fun y ↦ hd1 y
      rw [hfun]
      exact (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp x
        (((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt)
    rw [hd2.fderiv]
    have hfd_apply : partialDerivReal i (partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f)) x =
        fderiv ℝ (fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f)) x ei ej := by
      rw [partialDerivReal_apply]
      have h1 : partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f) =
          fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ f) y ej := rfl
      rw [h1, fderiv_clm_apply
        ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x) (differentiableAt_const _)]
      simp [ei]
    rw [hfd_apply]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply]
  have hmult := TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp (by decide : 3 = 1 ∨ 3 ≤ 3)
    hfc_cd hfc_supp ei ej
  have hnorm_sym : ‖TauCeti.hessianSymbolLp ei ej‖ ≤ 1 := by
    refine (TauCeti.norm_hessianSymbolLp_le ei ej).trans_eq ?_
    simp [ei, ej]
  have hop : ‖Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp ei ej) (hfc_lp.toLp fc)‖ ≤
      ‖hfc_lp.toLp fc‖ := by
    have h := (Lp.norm_fourierMultiplierCLM_apply_le (F := ℂ) (TauCeti.hessianSymbolLp ei ej)
      (hfc_lp.toLp fc))
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_sym)
  have hpp_cont : Continuous
      (partialDerivReal i (partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f))) :=
    (contDiff_partialDerivReal_of_le i
      (contDiff_partialDerivReal_of_le j hu (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuous
  have hneg_meas : AEStronglyMeasurable
      (fun x ↦ -iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3 ⋆ fc) x ![ei, ej]) volume := by
    have hfun : (fun x ↦ -iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3 ⋆ fc) x ![ei, ej]) =
        fun x ↦ -(partialDerivReal i (partialDerivReal j
          (TauCeti.newtonianKernel 3 ⋆ f)) x : ℂ) :=
      funext fun x ↦ by rw [hhess_eq x]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp hpp_cont).neg.aestronglyMeasurable
  calc eLpNorm (partialDerivReal i (partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ f))) 2 volume
      = eLpNorm (fun x ↦ -iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3 ⋆ fc) x ![ei, ej])
          2 volume := by
        refine eLpNorm_congr_norm_ae hpp_cont.aestronglyMeasurable hneg_meas
          (ae_of_all _ fun x ↦ ?_)
        rw [hhess_eq x, norm_neg, Complex.norm_real]
    _ = ‖Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp ei ej) (hfc_lp.toLp fc)‖ₑ := by
        rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae hmult.symm
    _ ≤ ‖hfc_lp.toLp fc‖ₑ := by
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hop
    _ = eLpNorm fc 2 volume := by
        rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae hfc_lp.coeFn_toLp
    _ = eLpNorm f 2 volume :=
        eLpNorm_congr_norm_ae hfc_cd.continuous.aestronglyMeasurable
          hf.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [fc])

end NewtonianPotentialBounds

section SmoothApproximantsAndDecomp

lemma norm_bump_conv_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ContDiffBump (0 : Euclid3)) {f : Euclid3 → E}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (ρ.normed volume ⋆ f) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hf

private lemma memLp_coord {μ : Measure Euclid3} {u : Euclid3 → Euclid3} (hu : MemLp u 2 μ)
    (j : Fin 3) : MemLp (fun z ↦ u z j) 2 μ :=
  hu.mono ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ PiLp.norm_apply_le (u z) j)

lemma hasCompactSupport_normed_conv_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set Euclid3} {R₀ : ℝ} (hΩ : Ω ⊆ ball (0 : Euclid3) R₀)
    (ρ : ContDiffBump (0 : Euclid3)) (hρ : ρ.rOut ≤ 1 / 2) {f : Euclid3 → E} :
    tsupport (ρ.normed volume ⋆ Ω.indicator f) ⊆ closedBall (0 : Euclid3) (R₀ + 1) ∧
    HasCompactSupport (ρ.normed volume ⋆ Ω.indicator f) := by
  have hts_f : tsupport (Ω.indicator f) ⊆ closedBall (0 : Euclid3) R₀ :=
    closure_minimal
      (Set.support_indicator_subset.trans (hΩ.trans ball_subset_closedBall))
      isClosed_closedBall
  have hsub : tsupport (ρ.normed volume ⋆ Ω.indicator f) ⊆
      closedBall (0 : Euclid3) (R₀ + 1) := by
    refine (ContDiffBump.tsupport_normed_convolution_subset ρ).trans ?_
    rintro z ⟨a, ha, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha ⊢
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ ρ.rOut + R₀ := add_le_add ha (mem_closedBall_zero_iff.mp (hts_f hb))
      _ ≤ R₀ + 1 := by linarith
  exact ⟨hsub, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₀ + 1))
    ((subset_tsupport _).trans hsub)⟩

private lemma partialDerivReal_normed_conv {f : Euclid3 → ℝ} (hf : LocallyIntegrable f volume)
    (ρ : ContDiffBump (0 : Euclid3)) (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (ρ.normed volume ⋆ f) x =
      ∫ y, partialDerivReal j (ρ.normed volume) (x - y) * f y := by
  have hρc : HasCompactSupport (ρ.normed volume) := ρ.hasCompactSupport_normed
  have hρ1 : ContDiff ℝ 1 (ρ.normed volume) := ρ.contDiff_normed
  rw [partialDerivReal_apply, ← convolution_flip,
    hρc.fderiv_convolution_right_apply _ hf hρ1 x (EuclideanSpace.single j 1), convolution_def]
  simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul, partialDerivReal_apply]

lemma curlReal_normed_conv_eq {Ω : Set Euclid3} (hΩ_open : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u w : Euclid3 → Euclid3} {g : Euclid3 → ℝ}
    (h : MemRealH0CurlDivOn Ω u w g) (ρ : ContDiffBump (0 : Euclid3)) (x : Euclid3) :
    curlReal (ρ.normed volume ⋆ Ω.indicator u) x = (ρ.normed volume ⋆ Ω.indicator w) x := by
  have hu_loc : LocallyIntegrable (Ω.indicator u) volume :=
    ((memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet).mpr
      h.1).locallyIntegrable one_le_two
  have hcoord_conv : ∀ (j : Fin 3) (y : Euclid3),
      (ρ.normed volume ⋆ Ω.indicator u) y j =
        (ρ.normed volume ⋆ Ω.indicator (fun z ↦ u z j)) y := fun j y ↦ by
    have hint : Integrable (fun t ↦ ρ.normed volume t • Ω.indicator u (y - t)) volume := by
      have hc := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        (ρ.contDiff_normed (μ := volume) (n := 0)).continuous hu_loc y
      simpa [convolution_def] using hc.integrable
    have hcomm := (EuclideanSpace.proj j).integral_comp_comm hint
    simp only [convolution_def, lsmul_apply]
    change (EuclideanSpace.proj j) _ = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases hyt : y - t ∈ Ω <;> simp [hyt]
  have hcoord_w : ∀ (j : Fin 3),
      (ρ.normed volume ⋆ Ω.indicator w) x j =
        ∫ y in Ω, ρ.normed volume (x - y) * w y j := by
    intro j
    have hw_loc : LocallyIntegrable (Ω.indicator w) volume :=
      ((memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet).mpr
        h.2.1).locallyIntegrable one_le_two
    have hint : Integrable (fun t ↦ ρ.normed volume t • Ω.indicator w (x - t)) volume := by
      have hc := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        (ρ.contDiff_normed (μ := volume) (n := 0)).continuous hw_loc x
      simpa [convolution_def] using hc.integrable
    have hcomm := (EuclideanSpace.proj j).integral_comp_comm hint
    simp only [convolution_def, lsmul_apply]
    change (EuclideanSpace.proj j) _ = _
    rw [← hcomm, ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω <;> simp [hy]
  have htest_comp : ∀ (c : Fin 3),
      let Φ : Euclid3 → Euclid3 :=
        fun y ↦ ρ.normed volume (x - y) • EuclideanSpace.single c 1
      ContDiff ℝ ∞ Φ ∧
      ∫ y in Ω, ⟪w y, Φ y⟫_ℝ = (ρ.normed volume ⋆ Ω.indicator w) x c ∧
      (∀ (a : Fin 3) (y : Euclid3),
        partialDerivReal a (fun z ↦ ρ.normed volume (x - z)) y =
          -partialDerivReal a (ρ.normed volume) (x - y)) := by
    intro c Φ
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
    refine ⟨hΦ_cd, ?_, fun a y ↦ ?_⟩
    · rw [hcoord_w c]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ ?_
      simp [Φ, PiLp.inner_apply, PiLp.single_apply, mul_comm]
    · simp only [partialDerivReal_apply]
      exact fderiv_comp_const_sub
        ((ρ.contDiff_normed (n := 1)).differentiable one_ne_zero (x - y)) _
  have hpd_u : ∀ (a b : Fin 3),
      partialDerivReal a (fun y ↦ (ρ.normed volume ⋆ Ω.indicator u) y b) x =
        ∫ y in Ω, partialDerivReal a (ρ.normed volume) (x - y) * u y b := by
    intro a b
    have hfun : (fun y ↦ (ρ.normed volume ⋆ Ω.indicator u) y b) =
        ρ.normed volume ⋆ Ω.indicator (fun z ↦ u z b) := funext (hcoord_conv b)
    have hub_lp : MemLp (fun z ↦ u z b) 2 (volume.restrict Ω) := memLp_coord h.1 b
    have hub_loc : LocallyIntegrable (Ω.indicator (fun z ↦ u z b)) volume :=
      ((memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet).mpr
        hub_lp).locallyIntegrable one_le_two
    rw [hfun, partialDerivReal_normed_conv hub_loc ρ a x,
      ← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω <;> simp [hy]
  have hint_prod : ∀ (a b : Fin 3),
      IntegrableOn (fun y ↦ partialDerivReal a (ρ.normed volume) (x - y) * u y b) Ω volume := by
    intro a b
    have hcd : Continuous (fun y ↦ partialDerivReal a (ρ.normed volume) (x - y)) :=
      (contDiff_partialDerivReal a ρ.contDiff_normed).continuous.comp
        (continuous_const.sub continuous_id)
    exact (memLp_two_of_continuous_on_bounded hbdd hcd).integrable_mul (memLp_coord h.1 b)
  ext c
  obtain ⟨hΦ_cd, hΦ_w, hΦ_pd⟩ := htest_comp c
  rw [← hΦ_w, ← h.2.2.2.1 _ hΦ_cd]
  fin_cases c
  · simp only [Fin.zero_eta, curlReal_apply_zero, hpd_u]
    rw [← integral_sub (hint_prod 1 2) (hint_prod 2 1)]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, partialDerivReal_const, sub_self,
      Pi.zero_apply, hΦ_pd]
    ring
  · simp only [Fin.mk_one, curlReal_apply_one, hpd_u]
    rw [← integral_sub (hint_prod 2 0) (hint_prod 0 2)]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, partialDerivReal_const, sub_self,
      Pi.zero_apply, hΦ_pd]
    ring
  · simp only [Fin.reduceFinMk, curlReal_apply_two, hpd_u]
    rw [← integral_sub (hint_prod 0 1) (hint_prod 1 0)]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, partialDerivReal_const, sub_self,
      Pi.zero_apply, hΦ_pd]
    ring

lemma divReal_normed_conv_eq_of_closedBall_subset {Ω : Set Euclid3} (hΩ_open : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u w : Euclid3 → Euclid3} {g : Euclid3 → ℝ}
    (h : MemRealH0CurlDivOn Ω u w g) (ρ : ContDiffBump (0 : Euclid3)) {x : Euclid3}
    (hx : closedBall x ρ.rOut ⊆ Ω) :
    divReal (ρ.normed volume ⋆ Ω.indicator u) x = (ρ.normed volume ⋆ Ω.indicator g) x := by
  let ψ : Euclid3 → ℝ := fun y ↦ ρ.normed volume (x - y)
  have hψ_cd : ContDiff ℝ ∞ ψ := ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_tsupp : tsupport ψ ⊆ closedBall x ρ.rOut := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hy
    have hmem : x - y ∈ tsupport (ρ.normed volume) := subset_tsupport _ hy
    rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at hmem
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hmem
  have hψ_supp : IsSmoothCompactSupportedOn Ω ψ :=
    ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ρ.rOut)
      ((subset_tsupport ψ).trans hψ_tsupp), hψ_cd, hψ_tsupp.trans hx⟩
  have hψ_pd : ∀ j y,
      partialDerivReal j ψ y = -partialDerivReal j (ρ.normed volume) (x - y) := by
    intro j y
    simp only [partialDerivReal_apply, ψ]
    exact fderiv_comp_const_sub
      ((ρ.contDiff_normed (n := 1)).differentiable one_ne_zero (x - y)) _
  have hu_loc : LocallyIntegrable (Ω.indicator u) volume :=
    ((memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet).mpr
      h.1).locallyIntegrable one_le_two
  have hpd_u : ∀ j : Fin 3,
      partialDerivReal j (fun y ↦ (ρ.normed volume ⋆ Ω.indicator u) y j) x =
        ∫ y in Ω, partialDerivReal j (ρ.normed volume) (x - y) * u y j := by
    intro j
    have hfun : (fun y ↦ (ρ.normed volume ⋆ Ω.indicator u) y j) =
        ρ.normed volume ⋆ Ω.indicator (fun z ↦ u z j) := funext fun y ↦ by
      have hint : Integrable (fun t ↦ ρ.normed volume t • Ω.indicator u (y - t)) volume := by
        have hc := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
          (lsmul ℝ ℝ) (ρ.contDiff_normed (μ := volume) (n := 0)).continuous hu_loc y
        simpa [convolution_def] using hc.integrable
      have hcomm := (EuclideanSpace.proj j).integral_comp_comm hint
      simp only [convolution_def, lsmul_apply]
      change (EuclideanSpace.proj j) _ = _
      rw [← hcomm]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases hyt : y - t ∈ Ω <;> simp [hyt]
    have huj_lp : MemLp (fun z ↦ u z j) 2 (volume.restrict Ω) := memLp_coord h.1 j
    have huj_loc : LocallyIntegrable (Ω.indicator (fun z ↦ u z j)) volume :=
      ((memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet).mpr
        huj_lp).locallyIntegrable one_le_two
    rw [hfun, partialDerivReal_normed_conv huj_loc ρ j x,
      ← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω <;> simp [hy]
  have hint_j : ∀ j : Fin 3,
      IntegrableOn (fun y ↦ partialDerivReal j (ρ.normed volume) (x - y) * u y j) Ω volume := by
    intro j
    have hcd : Continuous (fun y ↦ partialDerivReal j (ρ.normed volume) (x - y)) :=
      (contDiff_partialDerivReal j ρ.contDiff_normed).continuous.comp
        (continuous_const.sub continuous_id)
    exact (memLp_two_of_continuous_on_bounded hbdd hcd).integrable_mul (memLp_coord h.1 j)
  have hdiv_eq := h.2.2.2.2 ψ hψ_supp
  have hrhs : (ρ.normed volume ⋆ Ω.indicator g) x = ∫ y in Ω, g y * ψ y := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, lsmul_apply, smul_eq_mul]
    rw [← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ω <;> simp [hy, ψ, mul_comm]
  rw [divReal_apply, hrhs]
  simp_rw [hpd_u]
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
  have hneg : ∫ y in Ω, ∑ j : Fin 3, partialDerivReal j (ρ.normed volume) (x - y) * u y j =
      -∫ y in Ω, ⟪u y, gradReal ψ y⟫_ℝ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradReal_apply, hψ_pd,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg, hdiv_eq, neg_neg]

lemma normed_conv_eq_zero_of_disjoint {Ω : Set Euclid3} (ρ : ContDiffBump (0 : Euclid3))
    {u : Euclid3 → Euclid3} {x : Euclid3} (hdisj : Disjoint (closedBall x ρ.rOut) Ω) :
    (ρ.normed volume ⋆ Ω.indicator u) x = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ closedBall (0 : Euclid3) ρ.rOut
  · have hxt : x - t ∉ Ω := by
      refine Set.disjoint_left.mp hdisj ?_
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp ht
    simp [indicator_of_notMem hxt]
  · have hρ0 : ρ.normed volume t = 0 :=
      image_eq_zero_of_notMem_tsupport (by rwa [ρ.tsupport_normed_eq])
    simp [hρ0]

/-- Pointwise Helmholtz--Costabel decomposition for smooth compactly supported fields. -/
lemma smooth_helmholtz_decomp {u w : Euclid3 → Euclid3} {g : Euclid3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hcurl : ∀ x, curlReal u x = w x) :
    let Aw : Euclid3 → Euclid3 := fun x ↦
      WithLp.toLp 2 fun j ↦ (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ w y j)) x
    let v : Euclid3 → Euclid3 := curlReal Aw
    let ψ : Euclid3 → ℝ := fun x ↦
      -∑ j : Fin 3, partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ u y j)) x
    let Φ : Euclid3 → ℝ := fun x ↦ -(TauCeti.newtonianKernel 3 ⋆ g) x
    let r : Euclid3 → Euclid3 := fun x ↦ v x + gradReal Φ x
    let φ : Euclid3 → ℝ := fun x ↦ ψ x - Φ x
    ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ φ ∧
    (∀ x, u x = r x + gradReal φ x) ∧
    (∀ x, divReal v x = 0) ∧
    (∀ x, Δ Φ x = g x) ∧
    (∀ x, divReal u x = g x → Δ φ x = 0) := by
  intro Aw v ψ Φ r φ
  have huc_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ u y j) := fun j ↦ by
    simpa [Function.comp_def] using huc.comp_left (map_zero (EuclideanSpace.proj j))
  have hu_j : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ u y j) := contDiff_coord hu
  have hwc_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ w y j) := fun j ↦ by
    simpa [Function.comp_def] using hwc.comp_left (map_zero (EuclideanSpace.proj j))
  have hw_j : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ w y j) := contDiff_coord hw
  have hBu_cd : ContDiff ℝ ∞
      (fun x ↦ WithLp.toLp 2 fun j ↦ (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ u y j)) x) :=
    contDiff_piLp' 2 fun j ↦ TauCeti.contDiff_newtonianKernel_convolution (hu_j j) (huc_j j)
  have hAw_cd : ContDiff ℝ ∞ Aw :=
    contDiff_piLp' 2 fun j ↦ TauCeti.contDiff_newtonianKernel_convolution (hw_j j) (hwc_j j)
  have hv_cd : ContDiff ℝ ∞ v := contDiff_curlReal hAw_cd
  have hΦ_cd : ContDiff ℝ ∞ Φ := (TauCeti.contDiff_newtonianKernel_convolution hg hgc).neg
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (ContDiff.sum fun j _ ↦ contDiff_partialDerivReal j
      (TauCeti.contDiff_newtonianKernel_convolution (hu_j j) (huc_j j))).neg
  have hr_cd : ContDiff ℝ ∞ r := hv_cd.add (contDiff_gradReal hΦ_cd)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.sub hΦ_cd
  let Bu : Euclid3 → Euclid3 := fun x ↦
    WithLp.toLp 2 fun j ↦ (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ u y j)) x
  have hcurl_Bu : ∀ x, curlReal Bu x = Aw x := fun x ↦ by
    have hpd : ∀ (a b : Fin 3),
        partialDerivReal a (fun y ↦ Bu y b) x =
          (TauCeti.newtonianKernel 3 ⋆ partialDerivReal a (fun y ↦ u y b)) x := fun a b ↦
      (huc_j b).fderiv_convolution_right_apply (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel 3) ((hu_j b).of_le (by simp)) x
        (EuclideanSpace.single a 1)
    have hconv_sub : ∀ (a b c d : Fin 3),
        (TauCeti.newtonianKernel 3 ⋆ partialDerivReal a (fun y ↦ u y b)) x -
        (TauCeti.newtonianKernel 3 ⋆ partialDerivReal c (fun y ↦ u y d)) x =
        (TauCeti.newtonianKernel 3 ⋆ fun y ↦
          partialDerivReal a (fun z ↦ u z b) y - partialDerivReal c (fun z ↦ u z d) y) x := by
      intro a b c d
      have hi1 : Integrable (fun t ↦ TauCeti.newtonianKernel 3 t *
          partialDerivReal a (fun y ↦ u y b) (x - t)) volume := by
        have hc := (hasCompactSupport_partialDerivReal a (huc_j b)).convolutionExists_right
          (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel 3)
          (contDiff_partialDerivReal a (hu_j b)).continuous x
        simpa [lsmul_apply] using hc.integrable
      have hi2 : Integrable (fun t ↦ TauCeti.newtonianKernel 3 t *
          partialDerivReal c (fun y ↦ u y d) (x - t)) volume := by
        have hc := (hasCompactSupport_partialDerivReal c (huc_j d)).convolutionExists_right
          (lsmul ℝ ℝ) (TauCeti.locallyIntegrable_newtonianKernel 3)
          (contDiff_partialDerivReal c (hu_j d)).continuous x
        simpa [lsmul_apply] using hc.integrable
      simp only [convolution_def, lsmul_apply, smul_eq_mul]
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    ext j; fin_cases j
    · simp only [Fin.zero_eta, curlReal_apply_zero, Aw, hpd, hconv_sub]
      congr 1; ext y; exact (hcurl y ▸ rfl : curlReal u y 0 = w y 0)
    · simp only [Fin.mk_one, curlReal_apply_one, Aw, hpd, hconv_sub]
      congr 1; ext y; exact (hcurl y ▸ rfl : curlReal u y 1 = w y 1)
    · simp only [Fin.reduceFinMk, curlReal_apply_two, Aw, hpd, hconv_sub]
      congr 1; ext y; exact (hcurl y ▸ rfl : curlReal u y 2 = w y 2)
  have hdecomp : ∀ x, u x = r x + gradReal φ x := fun x ↦ by
    have hBu_lap : ∀ j : Fin 3, Δ (fun y ↦ Bu y j) x = -u x j := fun j ↦ by
      have h := congrFun (TauCeti.laplacian_newtonianKernel_convolution (by decide : 3 ≠ 2)
        (by decide : 3 ≠ 0) ((hu_j j).of_le (by simp)) (huc_j j)) x
      simpa [Bu] using h
    have hψ_eq : ψ = fun y ↦ -divReal Bu y := rfl
    ext j
    have hid := curlReal_curlReal_sub_gradReal_divReal (x := x)
      ((hBu_cd.of_le (by simp : (2 : ℕ∞ω) ≤ _)).contDiffAt (x := x)) j
    have hv_eq : v x j = curlReal (curlReal Bu) x j := by
      have hfun : Aw = curlReal Bu := funext fun y ↦ (hcurl_Bu y).symm
      simp [v, hfun]
    have hgrad_φ : gradReal φ x j = gradReal ψ x j - gradReal Φ x j := by
      simp only [gradReal_apply]
      exact partialDerivReal_sub_at (hψ_cd.differentiable (by simp) x)
        (hΦ_cd.differentiable (by simp) x) j
    have hgrad_ψ : gradReal ψ x j = -gradReal (divReal Bu) x j := by
      simp only [gradReal_apply, partialDerivReal_apply, hψ_eq]
      rw [fderiv_fun_neg]; simp
    simp only [r, PiLp.add_apply, hv_eq, hgrad_φ, hgrad_ψ]
    rw [hBu_lap j] at hid
    linarith
  have hdiv_v : ∀ x, divReal v x = 0 := fun x ↦
    divReal_curlReal_eq_zero (x := x)
      ((hAw_cd.of_le (by simp : (2 : ℕ∞ω) ≤ _)).contDiffAt (x := x))
  have hΔ_Φ : ∀ x, Δ Φ x = g x := fun x ↦ by
    have h := congrFun (TauCeti.laplacian_newtonianKernel_convolution (by decide : 3 ≠ 2)
      (by decide : 3 ≠ 0) (hg.of_le (by simp)) hgc) x
    have hneg : Δ Φ x = -Δ (TauCeti.newtonianKernel 3 ⋆ g) x := by
      change Δ (- (TauCeti.newtonianKernel 3 ⋆ g)) x = _
      rw [laplacian_neg]; rfl
    rw [hneg, h]; simp
  have hΔ_φ : ∀ x, divReal u x = g x → Δ φ x = 0 := fun x hdiv_x ↦ by
    have hgr : gradReal φ = fun y ↦ u y - r y := funext fun y ↦ by
      ext j; have := congrArg (fun z : Euclid3 ↦ z j) (hdecomp y); simp at this ⊢; linarith
    rw [← divReal_gradReal_eq_laplacian (x := x)
      ((hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ _)).contDiffAt (x := x)), hgr]
    have hdiv_sub : divReal (fun y ↦ u y - r y) x = divReal u x - divReal r x := by
      simp only [divReal_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact partialDerivReal_sub_at
        ((contDiff_coord hu j).differentiable (by simp) x)
        ((contDiff_coord hr_cd j).differentiable (by simp) x) j
    have hdiv_r : divReal r x = divReal v x + divReal (gradReal Φ) x := by
      simp only [divReal_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [r, PiLp.add_apply, partialDerivReal_apply]
      rw [fderiv_fun_add
        ((contDiff_coord hv_cd j).differentiable (by simp) x)
        ((contDiff_coord (contDiff_gradReal hΦ_cd) j).differentiable (by simp) x)]
      rfl
    have hlap_Φ := divReal_gradReal_eq_laplacian (x := x)
      ((hΦ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ _)).contDiffAt (x := x))
    rw [hdiv_sub, hdiv_r, hdiv_v x, hlap_Φ, hΔ_Φ x, hdiv_x]
    ring
  exact ⟨hr_cd, hφ_cd, hdecomp, hdiv_v, hΔ_Φ, hΔ_φ⟩

end SmoothApproximantsAndDecomp

section PotentialOperators

lemma eLpNorm_vec3_le_sum {μ : Measure Euclid3} {f : Euclid3 → Euclid3}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ≤ ∑ j : Fin 3, eLpNorm (fun x ↦ f x j) 2 μ := by
  have hmeas : ∀ j : Fin 3, AEStronglyMeasurable (fun x ↦ f x j) μ := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hf
  have hpt : ∀ x, ‖f x‖ ≤ ∑ j : Fin 3, ‖f x j‖ := fun x ↦ by
    calc ‖f x‖ = ‖∑ j : Fin 3, f x j • EuclideanSpace.single j (1 : ℝ)‖ := by
          congr 1; ext k; simp [Pi.single_apply]
      _ ≤ ∑ j : Fin 3, ‖f x j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖f x j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  calc eLpNorm f 2 μ
      ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, ‖f x j‖) 2 μ :=
        eLpNorm_mono hf fun x ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact hpt x
    _ = eLpNorm (fun x ↦ (‖f x 0‖ + ‖f x 1‖) + ‖f x 2‖) 2 μ := by
        simp only [Fin.sum_univ_three]
    _ ≤ eLpNorm (fun x ↦ ‖f x 0‖ + ‖f x 1‖) 2 μ +
          eLpNorm (fun x ↦ ‖f x 2‖) 2 μ :=
        eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm (fun x ↦ ‖f x 0‖) 2 μ + eLpNorm (fun x ↦ ‖f x 1‖) 2 μ) +
          eLpNorm (fun x ↦ ‖f x 2‖) 2 μ :=
        add_le_add (eLpNorm_add_le one_le_two) le_rfl
    _ = ∑ j : Fin 3, eLpNorm (fun x ↦ f x j) 2 μ := by
        simp only [Fin.sum_univ_three]
        rw [eLpNorm_norm _ (hmeas 0), eLpNorm_norm _ (hmeas 1), eLpNorm_norm _ (hmeas 2)]

lemma eLpNorm_fderiv_real_le {μ : Measure Euclid3} {f : Euclid3 → ℝ}
    (hf : ContDiff ℝ 1 f) :
    eLpNorm (fderiv ℝ f) 2 μ ≤ ∑ j : Fin 3, eLpNorm (partialDerivReal j f) 2 μ := by
  have hmeas : ∀ j : Fin 3, AEStronglyMeasurable (partialDerivReal j f) μ := fun j ↦
    (contDiff_partialDerivReal_of_le j hf (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuous
      |>.aestronglyMeasurable
  have hpt : ∀ x, ‖fderiv ℝ f x‖ ≤ ∑ j : Fin 3, ‖partialDerivReal j f x‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun v ↦ ?_
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    calc ‖∑ j : Fin 3, fderiv ℝ f x (v j • EuclideanSpace.single j (1 : ℝ))‖
        ≤ ∑ j : Fin 3, ‖fderiv ℝ f x (v j • EuclideanSpace.single j (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖v j‖ * ‖partialDerivReal j f x‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, norm_smul, partialDerivReal_apply]
      _ ≤ ∑ j : Fin 3, ‖v‖ * ‖partialDerivReal j f x‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)
      _ = (∑ j : Fin 3, ‖partialDerivReal j f x‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]
  calc eLpNorm (fderiv ℝ f) 2 μ
      ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, ‖partialDerivReal j f x‖) 2 μ :=
        eLpNorm_mono (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact hpt x
    _ = eLpNorm (fun x ↦ (‖partialDerivReal 0 f x‖ + ‖partialDerivReal 1 f x‖) +
          ‖partialDerivReal 2 f x‖) 2 μ := by simp only [Fin.sum_univ_three]
    _ ≤ eLpNorm (fun x ↦ ‖partialDerivReal 0 f x‖ + ‖partialDerivReal 1 f x‖) 2 μ +
          eLpNorm (fun x ↦ ‖partialDerivReal 2 f x‖) 2 μ :=
        eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm (fun x ↦ ‖partialDerivReal 0 f x‖) 2 μ +
          eLpNorm (fun x ↦ ‖partialDerivReal 1 f x‖) 2 μ) +
          eLpNorm (fun x ↦ ‖partialDerivReal 2 f x‖) 2 μ :=
        add_le_add (eLpNorm_add_le one_le_two) le_rfl
    _ = ∑ j : Fin 3, eLpNorm (partialDerivReal j f) 2 μ := by
        simp only [Fin.sum_univ_three]
        rw [eLpNorm_norm _ (hmeas 0), eLpNorm_norm _ (hmeas 1), eLpNorm_norm _ (hmeas 2)]

lemma eLpNorm_fderiv_vec3_le {μ : Measure Euclid3} {F : Euclid3 → Euclid3}
    (hF : ContDiff ℝ 1 F) :
    eLpNorm (fderiv ℝ F) 2 μ ≤
      ∑ j : Fin 3, eLpNorm (fderiv ℝ (fun y ↦ F y j)) 2 μ := by
  have hmeas : ∀ j : Fin 3,
      AEStronglyMeasurable (fderiv ℝ (fun y ↦ F y j)) μ := fun j ↦
    ((contDiff_coord hF j).continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hpt : ∀ x, ‖fderiv ℝ F x‖ ≤
      ∑ j : Fin 3, ‖fderiv ℝ (fun y ↦ F y j) x‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun v ↦ ?_
    have hfd_j : ∀ j : Fin 3,
        (fderiv ℝ F x v) j = fderiv ℝ (fun y ↦ F y j) x v := fun j ↦ by
      have hd : HasFDerivAt (fun y ↦ F y j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F x)) x := by
        simpa [Function.comp_def] using
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
            (hF.differentiable one_ne_zero x).hasFDerivAt
      rw [hd.fderiv]; rfl
    calc ‖fderiv ℝ F x v‖
        = ‖∑ j : Fin 3, (fderiv ℝ F x v) j • EuclideanSpace.single j (1 : ℝ)‖ := by
          congr 1; ext k; simp [Pi.single_apply]
      _ ≤ ∑ j : Fin 3, ‖(fderiv ℝ F x v) j • EuclideanSpace.single j (1 : ℝ)‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖fderiv ℝ (fun y ↦ F y j) x v‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, hfd_j j]
      _ ≤ ∑ j : Fin 3, ‖fderiv ℝ (fun y ↦ F y j) x‖ * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ v
      _ = (∑ j : Fin 3, ‖fderiv ℝ (fun y ↦ F y j) x‖) * ‖v‖ :=
          (Finset.sum_mul ..).symm
  calc eLpNorm (fderiv ℝ F) 2 μ
      ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, ‖fderiv ℝ (fun y ↦ F y j) x‖) 2 μ :=
        eLpNorm_mono (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact hpt x
    _ = eLpNorm (fun x ↦ (‖fderiv ℝ (fun y ↦ F y 0) x‖ +
          ‖fderiv ℝ (fun y ↦ F y 1) x‖) +
          ‖fderiv ℝ (fun y ↦ F y 2) x‖) 2 μ := by simp only [Fin.sum_univ_three]
    _ ≤ eLpNorm (fun x ↦ ‖fderiv ℝ (fun y ↦ F y 0) x‖ +
          ‖fderiv ℝ (fun y ↦ F y 1) x‖) 2 μ +
          eLpNorm (fun x ↦ ‖fderiv ℝ (fun y ↦ F y 2) x‖) 2 μ :=
        eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm (fun x ↦ ‖fderiv ℝ (fun y ↦ F y 0) x‖) 2 μ +
          eLpNorm (fun x ↦ ‖fderiv ℝ (fun y ↦ F y 1) x‖) 2 μ) +
          eLpNorm (fun x ↦ ‖fderiv ℝ (fun y ↦ F y 2) x‖) 2 μ :=
        add_le_add (eLpNorm_add_le one_le_two) le_rfl
    _ = ∑ j : Fin 3, eLpNorm (fderiv ℝ (fun y ↦ F y j)) 2 μ := by
        simp only [Fin.sum_univ_three]
        rw [eLpNorm_norm _ (hmeas 0), eLpNorm_norm _ (hmeas 1), eLpNorm_norm _ (hmeas 2)]

lemma eLpNorm_coord_le {μ : Measure Euclid3} {u : Euclid3 → Euclid3}
    (hu : AEStronglyMeasurable u μ) (j : Fin 3) :
    eLpNorm (fun x ↦ u x j) 2 μ ≤ eLpNorm u 2 μ :=
  eLpNorm_mono ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hu)
    fun x ↦ PiLp.norm_apply_le (u x) j

/-- Explicit linear Newtonian vector-potential operator $r = \nabla \times (G_3 \star w) +
\nabla(-G_3 \star g)$. -/
@[expose] def potR (w : Euclid3 → Euclid3) (g : Euclid3 → ℝ) : Euclid3 → Euclid3 :=
  let Aw : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun j ↦
    (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ w y j)) x
  let Φ : Euclid3 → ℝ := fun x ↦ -(TauCeti.newtonianKernel 3 ⋆ g) x
  fun x ↦ curlReal Aw x + gradReal Φ x

/-- Explicit linear Newtonian scalar-potential operator
$\varphi = (-\nabla \cdot (G_3 \star u)) - (-G_3 \star g)$. -/
@[expose] def potPhi (u : Euclid3 → Euclid3) (g : Euclid3 → ℝ) : Euclid3 → ℝ :=
  let ψ : Euclid3 → ℝ := fun x ↦
    -∑ j : Fin 3, partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ u y j)) x
  let Φ : Euclid3 → ℝ := fun x ↦ -(TauCeti.newtonianKernel 3 ⋆ g) x
  fun x ↦ ψ x - Φ x

lemma potR_apply (w : Euclid3 → Euclid3) (g : Euclid3 → ℝ) (x : Euclid3) :
    potR w g x =
      curlReal (fun y ↦ WithLp.toLp 2 fun j ↦
          (TauCeti.newtonianKernel 3 ⋆ (fun z ↦ w z j)) y) x +
        gradReal (fun y ↦ -(TauCeti.newtonianKernel 3 ⋆ g) y) x :=
  rfl

lemma potPhi_apply (u : Euclid3 → Euclid3) (g : Euclid3 → ℝ) (x : Euclid3) :
    potPhi u g x =
      (-∑ j : Fin 3, partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ (fun y ↦ u y j)) x) -
        (-(TauCeti.newtonianKernel 3 ⋆ g) x) :=
  rfl

private lemma newtonianKernel3_conv_sub {f₁ f₂ : Euclid3 → ℝ}
    (hf₁ : Continuous f₁) (hfc₁ : HasCompactSupport f₁)
    (hf₂ : Continuous f₂) (hfc₂ : HasCompactSupport f₂) :
    (TauCeti.newtonianKernel 3 ⋆ (f₁ - f₂)) =
      fun x ↦ (TauCeti.newtonianKernel 3 ⋆ f₁) x -
        (TauCeti.newtonianKernel 3 ⋆ f₂) x := by
  ext x
  have hi₁ : Integrable (fun t ↦ TauCeti.newtonianKernel 3 t * f₁ (x - t)) volume := by
    have h := hfc₁.convolutionExists_right (lsmul ℝ ℝ)
      (TauCeti.locallyIntegrable_newtonianKernel 3) hf₁ x
    simpa [lsmul_apply, smul_eq_mul] using h.integrable
  have hi₂ : Integrable (fun t ↦ TauCeti.newtonianKernel 3 t * f₂ (x - t)) volume := by
    have h := hfc₂.convolutionExists_right (lsmul ℝ ℝ)
      (TauCeti.locallyIntegrable_newtonianKernel 3) hf₂ x
    simpa [lsmul_apply, smul_eq_mul] using h.integrable
  simp only [convolution_def, lsmul_apply, smul_eq_mul, Pi.sub_apply]
  rw [← integral_sub hi₁ hi₂]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)

lemma partialDerivReal_sub_fn {f₁ f₂ : Euclid3 → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (j : Fin 3) :
    partialDerivReal j (fun x ↦ f₁ x - f₂ x) =
      fun x ↦ partialDerivReal j f₁ x - partialDerivReal j f₂ x := by
  ext x
  simp only [partialDerivReal_apply]
  rw [fderiv_fun_sub (hf₁.differentiable one_ne_zero x) (hf₂.differentiable one_ne_zero x),
    sub_apply]

lemma potR_sub {w₁ w₂ : Euclid3 → Euclid3} {g₁ g₂ : Euclid3 → ℝ}
    (hw₁ : ContDiff ℝ ∞ w₁) (hwc₁ : HasCompactSupport w₁)
    (hw₂ : ContDiff ℝ ∞ w₂) (hwc₂ : HasCompactSupport w₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hgc₁ : HasCompactSupport g₁)
    (hg₂ : ContDiff ℝ ∞ g₂) (hgc₂ : HasCompactSupport g₂) :
    potR (w₁ - w₂) (g₁ - g₂) = fun x ↦ potR w₁ g₁ x - potR w₂ g₂ x := by
  have hwc₁_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ w₁ y j) := fun j ↦ by
    simpa [Function.comp_def] using hwc₁.comp_left (map_zero (EuclideanSpace.proj j))
  have hwc₂_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ w₂ y j) := fun j ↦ by
    simpa [Function.comp_def] using hwc₂.comp_left (map_zero (EuclideanSpace.proj j))
  have hconv_w : ∀ j : Fin 3,
      (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (w₁ - w₂) y j) =
        fun x ↦ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₁ y j) x -
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₂ y j) x := fun j ↦
    newtonianKernel3_conv_sub (contDiff_coord hw₁ j).continuous (hwc₁_j j)
      (contDiff_coord hw₂ j).continuous (hwc₂_j j)
  have hconv_g : (TauCeti.newtonianKernel 3 ⋆ (g₁ - g₂)) =
      fun x ↦ (TauCeti.newtonianKernel 3 ⋆ g₁) x - (TauCeti.newtonianKernel 3 ⋆ g₂) x :=
    newtonianKernel3_conv_sub hg₁.continuous hgc₁ hg₂.continuous hgc₂
  have hcd_w₁ : ∀ j : Fin 3,
      ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₁ y j) := fun j ↦
    (TauCeti.contDiff_newtonianKernel_convolution (contDiff_coord hw₁ j)
      (hwc₁_j j)).of_le (by simp)
  have hcd_w₂ : ∀ j : Fin 3,
      ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₂ y j) := fun j ↦
    (TauCeti.contDiff_newtonianKernel_convolution (contDiff_coord hw₂ j)
      (hwc₂_j j)).of_le (by simp)
  have hcd_g₁ : ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ g₁) :=
    (TauCeti.contDiff_newtonianKernel_convolution hg₁ hgc₁).of_le (by simp)
  have hcd_g₂ : ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ g₂) :=
    (TauCeti.contDiff_newtonianKernel_convolution hg₂ hgc₂).of_le (by simp)
  have hpd_w : ∀ a b : Fin 3, ∀ x,
      partialDerivReal a (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (w₁ - w₂) y b) x =
        partialDerivReal a (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₁ y b) x -
        partialDerivReal a (TauCeti.newtonianKernel 3 ⋆ fun y ↦ w₂ y b) x := fun a b x ↦ by
    rw [hconv_w b]; exact congrFun (partialDerivReal_sub_fn (hcd_w₁ b) (hcd_w₂ b) a) x
  have hpd_g : ∀ a : Fin 3, ∀ x,
      partialDerivReal a (fun y ↦ -(TauCeti.newtonianKernel 3 ⋆ (g₁ - g₂)) y) x =
        partialDerivReal a (fun y ↦ -(TauCeti.newtonianKernel 3 ⋆ g₁) y) x -
        partialDerivReal a (fun y ↦ -(TauCeti.newtonianKernel 3 ⋆ g₂) y) x := fun a x ↦ by
    have hfun : (fun y ↦ -(TauCeti.newtonianKernel 3 ⋆ (g₁ - g₂)) y) =
        fun y ↦ (-(TauCeti.newtonianKernel 3 ⋆ g₁) y) -
          (-(TauCeti.newtonianKernel 3 ⋆ g₂) y) := by
      ext y; rw [hconv_g]; ring
    rw [hfun]
    exact congrFun (partialDerivReal_sub_fn hcd_g₁.neg hcd_g₂.neg a) x
  ext x j
  fin_cases j
  · simp only [Fin.zero_eta, potR, PiLp.add_apply, PiLp.sub_apply, curlReal_apply_zero,
      gradReal_apply]
    rw [hpd_w 1 2 x, hpd_w 2 1 x, hpd_g 0 x]; ring
  · simp only [Fin.mk_one, potR, PiLp.add_apply, PiLp.sub_apply, curlReal_apply_one,
      gradReal_apply]
    rw [hpd_w 2 0 x, hpd_w 0 2 x, hpd_g 1 x]; ring
  · simp only [Fin.reduceFinMk, potR, PiLp.add_apply, PiLp.sub_apply, curlReal_apply_two,
      gradReal_apply]
    rw [hpd_w 0 1 x, hpd_w 1 0 x, hpd_g 2 x]; ring

lemma potPhi_sub {u₁ u₂ : Euclid3 → Euclid3} {g₁ g₂ : Euclid3 → ℝ}
    (hu₁ : ContDiff ℝ ∞ u₁) (huc₁ : HasCompactSupport u₁)
    (hu₂ : ContDiff ℝ ∞ u₂) (huc₂ : HasCompactSupport u₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hgc₁ : HasCompactSupport g₁)
    (hg₂ : ContDiff ℝ ∞ g₂) (hgc₂ : HasCompactSupport g₂) :
    potPhi (u₁ - u₂) (g₁ - g₂) = fun x ↦ potPhi u₁ g₁ x - potPhi u₂ g₂ x := by
  have huc₁_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ u₁ y j) := fun j ↦ by
    simpa [Function.comp_def] using huc₁.comp_left (map_zero (EuclideanSpace.proj j))
  have huc₂_j : ∀ j : Fin 3, HasCompactSupport (fun y ↦ u₂ y j) := fun j ↦ by
    simpa [Function.comp_def] using huc₂.comp_left (map_zero (EuclideanSpace.proj j))
  have hconv_u : ∀ j : Fin 3,
      (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (u₁ - u₂) y j) =
        fun x ↦ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₁ y j) x -
          (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₂ y j) x := fun j ↦
    newtonianKernel3_conv_sub (contDiff_coord hu₁ j).continuous (huc₁_j j)
      (contDiff_coord hu₂ j).continuous (huc₂_j j)
  have hconv_g : (TauCeti.newtonianKernel 3 ⋆ (g₁ - g₂)) =
      fun x ↦ (TauCeti.newtonianKernel 3 ⋆ g₁) x - (TauCeti.newtonianKernel 3 ⋆ g₂) x :=
    newtonianKernel3_conv_sub hg₁.continuous hgc₁ hg₂.continuous hgc₂
  have hcd_u₁ : ∀ j : Fin 3,
      ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₁ y j) := fun j ↦
    (TauCeti.contDiff_newtonianKernel_convolution (contDiff_coord hu₁ j)
      (huc₁_j j)).of_le (by simp)
  have hcd_u₂ : ∀ j : Fin 3,
      ContDiff ℝ 1 (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₂ y j) := fun j ↦
    (TauCeti.contDiff_newtonianKernel_convolution (contDiff_coord hu₂ j)
      (huc₂_j j)).of_le (by simp)
  ext x
  simp only [potPhi, hconv_g]
  have hsum : ∑ j : Fin 3,
      partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ fun y ↦ (u₁ - u₂) y j) x =
      (∑ j : Fin 3, partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₁ y j) x) -
      (∑ j : Fin 3, partialDerivReal j (TauCeti.newtonianKernel 3 ⋆ fun y ↦ u₂ y j) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hconv_u j]
    exact congrFun (partialDerivReal_sub_fn (hcd_u₁ j) (hcd_u₂ j) j) x
  rw [hsum]; ring

end PotentialOperators

end MeasureTheory
