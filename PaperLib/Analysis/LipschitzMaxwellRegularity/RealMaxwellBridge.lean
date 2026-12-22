module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import PaperLib.Analysis.LipschitzMaxwellRegularity.RademacherMultiplier

/-!
# Real Maxwell Operators, Complex-Real Bridges, and Sobolev 1-Jet Assembly

This module provides the real-valued classical differential operators, weak curl/divergence/normal
trace predicates, complex-to-real extraction lemmas, and complex Sobolev 1-jet assembly used in the
proof of $C^{1,1}$ normal curl--div $\mathbf{H}^1$ regularity:

* Real operators and predicates: `classicalGradReal`, `classicalCurlReal`,
  `IsSmoothCompactRealVec3TestOn`, `HasRealWeakCurlOn`, `HasRealWeakDivOn`, and
  `HasRealZeroNormalTraceOn`.
* Complex-to-real extraction: `vec3CRe`, `vec3CIm`, `hasRealWeakCurlOn_vec3CRe_im`, and
  `hasRealZeroNormalTraceOn_vec3CRe_im`.
* Complex Sobolev 1-jet assembly: `exists_hasComplexSobolevJetVecOn_of_real_imag_weakPartialDeriv`.
-/

noncomputable section

namespace MeasureTheory

open Filter Set
open scoped ContDiff ENNReal InnerProductSpace

section RealOperatorsAndComplexBridge

/-- Real classical gradient $\nabla \varphi(x) = (\partial_0 \varphi(x), \partial_1 \varphi(x),
\partial_2 \varphi(x))$ on $\mathbb{R}^3$. -/
@[expose] public def classicalGradReal (φ : Euclid3 → ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x

@[simp] public lemma classicalGradReal_apply (φ : Euclid3 → ℝ) (x : Euclid3) (j : Fin 3) :
    classicalGradReal φ x j = partialDerivReal j φ x := rfl

/-- Real classical curl $\nabla \times \Phi$ on $\mathbb{R}^3$. -/
@[expose] public def classicalCurlReal (Φ : Euclid3 → Euclid3) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2
    ![partialDerivReal 1 (fun y ↦ Φ y 2) x - partialDerivReal 2 (fun y ↦ Φ y 1) x,
      partialDerivReal 2 (fun y ↦ Φ y 0) x - partialDerivReal 0 (fun y ↦ Φ y 2) x,
      partialDerivReal 0 (fun y ↦ Φ y 1) x - partialDerivReal 1 (fun y ↦ Φ y 0) x]

@[simp] public lemma classicalCurlReal_apply_zero (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    classicalCurlReal Φ x 0 =
      partialDerivReal 1 (fun y ↦ Φ y 2) x - partialDerivReal 2 (fun y ↦ Φ y 1) x := rfl

@[simp] public lemma classicalCurlReal_apply_one (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    classicalCurlReal Φ x 1 =
      partialDerivReal 2 (fun y ↦ Φ y 0) x - partialDerivReal 0 (fun y ↦ Φ y 2) x := rfl

@[simp] public lemma classicalCurlReal_apply_two (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    classicalCurlReal Φ x 2 =
      partialDerivReal 0 (fun y ↦ Φ y 1) x - partialDerivReal 1 (fun y ↦ Φ y 0) x := rfl

/-- Real smooth compactly supported vector test predicate $C_c^\infty(\Omega; \mathbb{R}^3)$. -/
@[expose] public def IsSmoothCompactRealVec3TestOn (Ω : Set Euclid3) (Φ : Euclid3 → Euclid3) :
    Prop :=
  ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j)

@[simp] public lemma isSmoothCompactRealVec3TestOn_iff {Ω : Set Euclid3}
    {Φ : Euclid3 → Euclid3} :
    IsSmoothCompactRealVec3TestOn Ω Φ ↔
      ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j) := Iff.rfl

/-- Real weak curl $\nabla \times u = w$ in $L^2(\Omega; \mathbb{R}^3)$. -/
@[expose] public def HasRealWeakCurlOn (Ω : Set Euclid3) (u w : Euclid3 → Euclid3) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp w 2 (volume.restrict Ω) ∧
    ∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn Ω Φ →
      ∫ x in Ω, ⟪u x, classicalCurlReal Φ x⟫_ℝ = ∫ x in Ω, ⟪w x, Φ x⟫_ℝ

@[simp] public lemma hasRealWeakCurlOn_iff {Ω : Set Euclid3} {u w : Euclid3 → Euclid3} :
    HasRealWeakCurlOn Ω u w ↔
      MemLp u 2 (volume.restrict Ω) ∧ MemLp w 2 (volume.restrict Ω) ∧
        ∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn Ω Φ →
          ∫ x in Ω, ⟪u x, classicalCurlReal Φ x⟫_ℝ = ∫ x in Ω, ⟪w x, Φ x⟫_ℝ := Iff.rfl

/-- Real weak divergence $\mathrm{div}\,u = g$ in $L^2(\Omega)$. -/
@[expose] public def HasRealWeakDivOn (Ω : Set Euclid3) (u : Euclid3 → Euclid3) (g : Euclid3 → ℝ) :
    Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
    ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      (∫ x in Ω, ⟪u x, classicalGradReal φ x⟫_ℝ) + ∫ x in Ω, g x * φ x = 0

@[simp] public lemma hasRealWeakDivOn_iff {Ω : Set Euclid3} {u : Euclid3 → Euclid3}
    {g : Euclid3 → ℝ} :
    HasRealWeakDivOn Ω u g ↔
      MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
        ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
          (∫ x in Ω, ⟪u x, classicalGradReal φ x⟫_ℝ) + ∫ x in Ω, g x * φ x = 0 := Iff.rfl

/-- Real homogeneous normal trace condition $\mathrm{div}\,u = g$ in $\Omega$, $u \cdot \nu = 0$
on $\partial\Omega$, tested against all $\varphi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$. -/
@[expose] public def HasRealZeroNormalTraceOn (Ω : Set Euclid3) (u : Euclid3 → Euclid3)
    (g : Euclid3 → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
    ∀ φ : Euclid3 → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      (∫ x in Ω, ⟪u x, classicalGradReal φ x⟫_ℝ) + ∫ x in Ω, g x * φ x = 0

@[simp] public lemma hasRealZeroNormalTraceOn_iff {Ω : Set Euclid3} {u : Euclid3 → Euclid3}
    {g : Euclid3 → ℝ} :
    HasRealZeroNormalTraceOn Ω u g ↔
      MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
        ∀ φ : Euclid3 → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
          (∫ x in Ω, ⟪u x, classicalGradReal φ x⟫_ℝ) + ∫ x in Ω, g x * φ x = 0 := Iff.rfl

public lemma HasRealZeroNormalTraceOn.hasRealWeakDivOn {Ω : Set Euclid3}
    {u : Euclid3 → Euclid3} {g : Euclid3 → ℝ} (h : HasRealZeroNormalTraceOn Ω u g) :
    HasRealWeakDivOn Ω u g :=
  ⟨h.1, h.2.1, fun φ hφ ↦ h.2.2 φ hφ.1 hφ.2.1⟩

/-- Coordinatewise real part of a complex vector in `Vec3C`. -/
@[expose] public def vec3CRe (v : Vec3C) : Euclid3 := WithLp.toLp 2 fun j : Fin 3 ↦ (v j).re

/-- Coordinatewise imaginary part of a complex vector in `Vec3C`. -/
@[expose] public def vec3CIm (v : Vec3C) : Euclid3 := WithLp.toLp 2 fun j : Fin 3 ↦ (v j).im

@[simp] public lemma vec3CRe_apply (v : Vec3C) (j : Fin 3) : vec3CRe v j = (v j).re := rfl

@[simp] public lemma vec3CIm_apply (v : Vec3C) (j : Fin 3) : vec3CIm v j = (v j).im := rfl

public lemma norm_vec3CRe_le (v : Vec3C) : ‖vec3CRe v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [vec3CRe_apply, Real.norm_eq_abs, sq_abs]
  have h := Complex.abs_re_le_norm (v j)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  simpa [sq_abs] using hsq

public lemma norm_vec3CIm_le (v : Vec3C) : ‖vec3CIm v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [vec3CIm_apply, Real.norm_eq_abs, sq_abs]
  have h := Complex.abs_im_le_norm (v j)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  simpa [sq_abs] using hsq

public lemma continuous_vec3CRe : Continuous vec3CRe :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    Complex.continuous_re.comp (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous)

public lemma continuous_vec3CIm : Continuous vec3CIm :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    Complex.continuous_im.comp (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous)

public lemma memLp_vec3CRe {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ vec3CRe (u x)) 2 μ :=
  hu.of_le (continuous_vec3CRe.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_vec3CRe_le (u x))

public lemma memLp_vec3CIm {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ vec3CIm (u x)) 2 μ :=
  hu.of_le (continuous_vec3CIm.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_vec3CIm_le (u x))

public lemma lpNorm_vec3CRe_le {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    lpNorm (fun x ↦ vec3CRe (u x)) 2 μ ≤ lpNorm u 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_ae (continuous_vec3CRe.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ norm_vec3CRe_le (u x)))

public lemma lpNorm_vec3CIm_le {μ : Measure Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 μ) :
    lpNorm (fun x ↦ vec3CIm (u x)) 2 μ ≤ lpNorm u 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_ae (continuous_vec3CIm.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ norm_vec3CIm_le (u x)))

private lemma integrable_inner_vec3C_two {μ : Measure Euclid3} {u v : Euclid3 → Vec3C}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℂ) μ :=
  (hu.norm.integrable_mul hv.norm).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)

private lemma partialDerivComplex_ofReal (j : Fin 3) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : Euclid3) :
    partialDerivComplex j (fun y ↦ (φ y : ℂ)) x = (partialDerivReal j φ x : ℂ) := by
  rw [partialDerivComplex_apply, partialDerivReal_apply]
  have hf := Complex.ofRealCLM.hasFDerivAt.comp x (hφ.differentiable one_ne_zero x).hasFDerivAt
  change (fderiv ℝ (Complex.ofRealCLM ∘ φ) x) (EuclideanSpace.single j 1) = _
  rw [hf.fderiv]
  simp

private lemma classicalGradScalar3C_ofReal {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Euclid3) :
    classicalGradScalar3C (fun y ↦ (φ y : ℂ)) x = realToVec3C (classicalGradReal φ x) := by
  ext j
  rw [classicalGradScalar3C_apply, realToVec3C_apply, classicalGradReal_apply,
    partialDerivComplex_ofReal j hφ x]

private lemma classicalCurlVec3C_realToVec3C {Φ : Euclid3 → Euclid3}
    (hΦ : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j)) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ realToVec3C (Φ y)) x = realToVec3C (classicalCurlReal Φ x) := by
  ext j
  match j with
  | 0 =>
    rw [classicalCurlVec3C_apply_zero, realToVec3C_apply, classicalCurlReal_apply_zero]
    have h2 : (fun y ↦ realToVec3C (Φ y) 2) = fun y ↦ (Φ y 2 : ℂ) := funext fun _ ↦ rfl
    have h1 : (fun y ↦ realToVec3C (Φ y) 1) = fun y ↦ (Φ y 1 : ℂ) := funext fun _ ↦ rfl
    rw [h2, h1, partialDerivComplex_ofReal 1 (hΦ 2) x, partialDerivComplex_ofReal 2 (hΦ 1) x,
      Complex.ofReal_sub]
  | 1 =>
    rw [classicalCurlVec3C_apply_one, realToVec3C_apply, classicalCurlReal_apply_one]
    have h0 : (fun y ↦ realToVec3C (Φ y) 0) = fun y ↦ (Φ y 0 : ℂ) := funext fun _ ↦ rfl
    have h2 : (fun y ↦ realToVec3C (Φ y) 2) = fun y ↦ (Φ y 2 : ℂ) := funext fun _ ↦ rfl
    rw [h0, h2, partialDerivComplex_ofReal 2 (hΦ 0) x, partialDerivComplex_ofReal 0 (hΦ 2) x,
      Complex.ofReal_sub]
  | 2 =>
    rw [classicalCurlVec3C_apply_two, realToVec3C_apply, classicalCurlReal_apply_two]
    have h1 : (fun y ↦ realToVec3C (Φ y) 1) = fun y ↦ (Φ y 1 : ℂ) := funext fun _ ↦ rfl
    have h0 : (fun y ↦ realToVec3C (Φ y) 0) = fun y ↦ (Φ y 0 : ℂ) := funext fun _ ↦ rfl
    rw [h1, h0, partialDerivComplex_ofReal 0 (hΦ 1) x, partialDerivComplex_ofReal 1 (hΦ 0) x,
      Complex.ofReal_sub]

private lemma inner_vec3C_realToVec3C_re (a : Vec3C) (b : Euclid3) :
    (⟪a, realToVec3C b⟫_ℂ).re = ⟪vec3CRe a, b⟫_ℝ := by
  simp only [PiLp.inner_apply, realToVec3C_apply, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.inner_apply,
    conj_trivial, vec3CRe_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_vec3C_realToVec3C_im (a : Vec3C) (b : Euclid3) :
    (⟪a, realToVec3C b⟫_ℂ).im = -⟪vec3CIm a, b⟫_ℝ := by
  simp only [PiLp.inner_apply, realToVec3C_apply, Complex.im_sum, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.inner_apply,
    conj_trivial, vec3CIm_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isSmoothCompactComplexTestOn_ofReal {Ω : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) :
    IsSmoothCompactComplexTestOn Ω (fun x ↦ (φ x : ℂ)) := by
  refine ⟨by simpa using hφ, ?_⟩
  have hzero : (fun _ : Euclid3 ↦ (0 : ℝ)) = 0 := rfl
  simp only [Complex.ofReal_im]
  rw [hzero]
  exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

private lemma isSmoothCompactVec3TestOn_realToVec3C {Ω : Set Euclid3} {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn Ω Φ) :
    IsSmoothCompactVec3TestOn Ω (fun x ↦ realToVec3C (Φ x)) :=
  fun j ↦ isSmoothCompactComplexTestOn_ofReal (hΦ j)

public lemma hasRealWeakCurlOn_vec3CRe_im {Ω : Set Euclid3} {u w : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict Ω)) (hw : MemLp w 2 (volume.restrict Ω))
    (hcurl : HasWeakCurlOn Ω u w) :
    HasRealWeakCurlOn Ω (fun x ↦ vec3CRe (u x)) (fun x ↦ vec3CRe (w x)) ∧
      HasRealWeakCurlOn Ω (fun x ↦ vec3CIm (u x)) (fun x ↦ vec3CIm (w x)) := by
  have hid : ∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn Ω Φ →
      (∫ x in Ω, ⟪vec3CRe (u x), classicalCurlReal Φ x⟫_ℝ =
        ∫ x in Ω, ⟪vec3CRe (w x), Φ x⟫_ℝ) ∧
      (∫ x in Ω, ⟪vec3CIm (u x), classicalCurlReal Φ x⟫_ℝ =
        ∫ x in Ω, ⟪vec3CIm (w x), Φ x⟫_ℝ) := by
    intro Φ hΦ
    let ΦC : Euclid3 → Vec3C := fun x ↦ realToVec3C (Φ x)
    have hΦC : IsSmoothCompactVec3TestOn Ω ΦC := isSmoothCompactVec3TestOn_realToVec3C hΦ
    have hΦ1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j) :=
      fun j ↦ (hΦ j).2.1.of_le (by simp)
    have hEq := (hasWeakCurlOn_iff.mp hcurl).2.2 ΦC hΦC
    have hcurl_eq : ∀ x, classicalCurlVec3C ΦC x = realToVec3C (classicalCurlReal Φ x) :=
      classicalCurlVec3C_realToVec3C hΦ1
    have hintL : Integrable (fun x ↦ ⟪u x, classicalCurlVec3C ΦC x⟫_ℂ) (volume.restrict Ω) :=
      integrable_inner_vec3C_two hu (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦC)
    have hintR : Integrable (fun x ↦ ⟪w x, ΦC x⟫_ℂ) (volume.restrict Ω) :=
      integrable_inner_vec3C_two hw (memLp_of_isSmoothCompactVec3TestOn hΦC)
    have hre := congrArg Complex.reCLM hEq
    rw [← Complex.reCLM.integral_comp_comm hintL, ← Complex.reCLM.integral_comp_comm hintR] at hre
    have him := congrArg Complex.imCLM hEq
    rw [← Complex.imCLM.integral_comp_comm hintL, ← Complex.imCLM.integral_comp_comm hintR] at him
    constructor
    · simpa only [Complex.reCLM_apply, hcurl_eq, ΦC, inner_vec3C_realToVec3C_re] using hre
    · have him' : (∫ x in Ω, -⟪vec3CIm (u x), classicalCurlReal Φ x⟫_ℝ) =
          ∫ x in Ω, -⟪vec3CIm (w x), Φ x⟫_ℝ := by
        simpa only [Complex.imCLM_apply, hcurl_eq, ΦC, inner_vec3C_realToVec3C_im] using him
      rw [integral_neg, integral_neg] at him'
      linarith
  exact ⟨⟨memLp_vec3CRe hu, memLp_vec3CRe hw, fun Φ hΦ ↦ (hid Φ hΦ).1⟩,
    ⟨memLp_vec3CIm hu, memLp_vec3CIm hw, fun Φ hΦ ↦ (hid Φ hΦ).2⟩⟩

public lemma hasRealZeroNormalTraceOn_vec3CRe_im {Ω : Set Euclid3} {u : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} (hnt : HasEpsNormalTraceOn Ω 0 (fun _ ↦ 1) u g 0) :
    HasRealZeroNormalTraceOn Ω (fun x ↦ vec3CRe (u x)) (fun x ↦ (g x).re) ∧
      HasRealZeroNormalTraceOn Ω (fun x ↦ vec3CIm (u x)) (fun x ↦ (g x).im) := by
  rcases hasEpsNormalTraceOn_iff.mp hnt with ⟨hu1, hg, _, _, hbdry⟩
  have hu : MemLp u 2 (volume.restrict Ω) := by simpa using hu1
  have hgre : MemLp (fun x ↦ (g x).re) 2 (volume.restrict Ω) := Complex.reCLM.comp_memLp' hg
  have hgim : MemLp (fun x ↦ (g x).im) 2 (volume.restrict Ω) := Complex.imCLM.comp_memLp' hg
  have hid : ∀ φ : Euclid3 → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ((∫ x in Ω, ⟪vec3CRe (u x), classicalGradReal φ x⟫_ℝ) +
        ∫ x in Ω, (g x).re * φ x = 0) ∧
      ((∫ x in Ω, ⟪vec3CIm (u x), classicalGradReal φ x⟫_ℝ) +
        ∫ x in Ω, (g x).im * φ x = 0) := by
    intro φ hφ_cs hφ_cd
    let ψ : Euclid3 → ℂ := fun x ↦ (φ x : ℂ)
    have hψ_cd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ_cd
    have hψ_test : IsSmoothCompactComplexTestOn Set.univ ψ :=
      isSmoothCompactComplexTestOn_ofReal ⟨hφ_cs, hφ_cd, subset_univ _⟩
    have hEq := hbdry ψ hψ_cd
    simp only [Complex.ofReal_one, one_smul, Pi.zero_apply, star_zero, zero_mul,
      integral_zero] at hEq
    have hgrad_eq : ∀ x, classicalGradScalar3C ψ x = realToVec3C (classicalGradReal φ x) :=
      classicalGradScalar3C_ofReal (hφ_cd.of_le (by simp))
    have hψ_mem : MemLp ψ 2 (volume.restrict Ω) :=
      (memLp_of_isSmoothCompactComplexTestOn hψ_test).mono_measure
        (Measure.restrict_mono (subset_univ Ω) le_rfl)
    have hgrad_mem : MemLp (classicalGradScalar3C ψ) 2 (volume.restrict Ω) :=
      (memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ_test).mono_measure
        (Measure.restrict_mono (subset_univ Ω) le_rfl)
    have hint1 : Integrable (fun x ↦ ⟪u x, classicalGradScalar3C ψ x⟫_ℂ) (volume.restrict Ω) :=
      integrable_inner_vec3C_two hu hgrad_mem
    have hint2 : Integrable (fun x ↦ star (g x) * ψ x) (volume.restrict Ω) := by
      have hconj : MemLp (fun x ↦ star (g x)) 2 (volume.restrict Ω) :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg
      exact hconj.integrable_mul hψ_mem
    have hre := congrArg Complex.reCLM hEq
    rw [map_add, ← Complex.reCLM.integral_comp_comm hint1,
      ← Complex.reCLM.integral_comp_comm hint2, map_zero] at hre
    have him := congrArg Complex.imCLM hEq
    rw [map_add, ← Complex.imCLM.integral_comp_comm hint1,
      ← Complex.imCLM.integral_comp_comm hint2, map_zero] at him
    have hstar_re : ∀ x, (star (g x) * ψ x).re = (g x).re * φ x := fun x ↦ by
      simp [ψ]
    have hstar_im : ∀ x, (star (g x) * ψ x).im = -((g x).im * φ x) := fun x ↦ by
      simp [ψ]
    constructor
    · simpa only [Complex.reCLM_apply, hgrad_eq, inner_vec3C_realToVec3C_re, hstar_re] using hre
    · have him' : (∫ x in Ω, -⟪vec3CIm (u x), classicalGradReal φ x⟫_ℝ) +
          (∫ x in Ω, -((g x).im * φ x)) = 0 := by
        simpa only [Complex.imCLM_apply, hgrad_eq, inner_vec3C_realToVec3C_im, hstar_im] using him
      rw [integral_neg, integral_neg] at him'
      linarith
  exact ⟨⟨memLp_vec3CRe hu, hgre, fun φ hcs hcd ↦ (hid φ hcs hcd).1⟩,
    ⟨memLp_vec3CIm hu, hgim, fun φ hcs hcd ↦ (hid φ hcs hcd).2⟩⟩

end RealOperatorsAndComplexBridge

section ComplexSobolevJetAssembly

private lemma multiIndicesLe_three_one_cases' (α : multiIndicesLe 3 1) :
    α.val = 0 ∨ ∃ k : Fin 3, α.val = unitMultiIndex k := by
  by_cases hα0 : α.val = 0
  · exact Or.inl hα0
  · right
    have hsum_le : multiIndexAbs α.val ≤ 1 := mem_multiIndicesLe.mp α.property
    obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : Fin 3, 0 < α.val k₀ := by
      by_contra hall; push Not at hall
      exact hα0 (funext fun k ↦ Nat.le_zero.mp (hall k))
    refine ⟨k₀, funext fun k ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk
      have hle1 : α.val k ≤ 1 := (Finset.single_le_sum (f := α.val) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans hsum_le
      rw [unitMultiIndex_self]; omega
    · have h2 : α.val k₀ + α.val k ≤ multiIndexAbs α.val := by
        rw [multiIndexAbs_apply]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
          (Finset.mem_univ k) (Ne.symm hk)
      rw [unitMultiIndex_of_ne hk]; omega

/-- Assemble a complex vector Sobolev 1-jet `HasComplexSobolevJetVecOn Ω 1 u U` from componentwise
real and imaginary weak partial derivatives on an open set $\Omega \subseteq \mathbb{R}^3$. -/
public theorem exists_hasComplexSobolevJetVecOn_of_real_imag_weakPartialDeriv
    {Ω : Set Euclid3} {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
    {dRe dIm : Fin 3 → Fin 3 → Euclid3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hwd_re : ∀ j l : Fin 3, HasMultiIndexWeakDeriv Ω (unitMultiIndex l)
      (fun x ↦ (u x j).re) (dRe j l))
    (hwd_im : ∀ j l : Fin 3, HasMultiIndexWeakDeriv Ω (unitMultiIndex l)
      (fun x ↦ (u x j).im) (dIm j l))
    (hmem_re : ∀ j l : Fin 3, MemLp (dRe j l) 2 (volume.restrict Ω))
    (hmem_im : ∀ j l : Fin 3, MemLp (dIm j l) 2 (volume.restrict Ω))
    (hbd_re : ∀ j l : Fin 3, lpNorm (dRe j l) 2 (volume.restrict Ω) ≤ M)
    (hbd_im : ∀ j l : Fin 3, lpNorm (dIm j l) 2 (volume.restrict Ω) ≤ M) :
    ∃ U : multiIndicesLe 3 1 → Euclid3 → Vec3C,
      HasComplexSobolevJetVecOn Ω 1 u U ∧
      sobolevHmNormOn Ω 1 U ≤ lpNorm u 2 (volume.restrict Ω) + 12 * M := by
  let vecDeriv (l : Fin 3) (x : Euclid3) : Vec3C :=
    WithLp.toLp 2 fun j : Fin 3 ↦ (dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)
  let U : multiIndicesLe 3 1 → Euclid3 → Vec3C := fun α x ↦
    if α.val = 0 then u x
    else if 0 < α.val 0 then vecDeriv 0 x
    else if 0 < α.val 1 then vecDeriv 1 x
    else vecDeriv 2 x
  have hU0 : U ⟨0, by simp⟩ = u := funext fun x ↦ by simp [U]
  have hUk (l : Fin 3) (α : multiIndicesLe 3 1) (hα : α.val = unitMultiIndex l) :
      U α = vecDeriv l := by
    have hne0 : unitMultiIndex l ≠ (0 : Fin 3 → ℕ) := fun h0 ↦ by
      have := congrFun h0 l; simp at this
    ext x j; dsimp only [U]; rw [hα]; simp only [hne0, ↓reduceIte]; fin_cases l <;> simp
  have hvec_mem_bd (l : Fin 3) : MemLp (vecDeriv l) 2 (volume.restrict Ω) ∧
      lpNorm (vecDeriv l) 2 (volume.restrict Ω) ≤ 6 * M := by
    let term (j : Fin 3) (x : Euclid3) : Vec3C :=
      ((dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)) •
        (EuclideanSpace.single j (1 : ℂ) : Vec3C)
    have hsum : vecDeriv l = fun x ↦ (term 0 x + term 1 x) + term 2 x := by
      ext x i
      simp only [vecDeriv, term, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp
    have hscalar_mem (j : Fin 3) :
        MemLp (fun x ↦ (dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)) 2 (volume.restrict Ω) :=
      (Complex.ofRealCLM.comp_memLp' (hmem_re j l)).add
        ((Complex.ofRealCLM.comp_memLp' (hmem_im j l)).const_mul Complex.I)
    have hterm_mem (j : Fin 3) : MemLp (term j) 2 (volume.restrict Ω) := by
      let L : ℂ →L[ℂ] Vec3C :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
          (EuclideanSpace.single j (1 : ℂ) : Vec3C)
      exact L.comp_memLp' (hscalar_mem j)
    have hterm_bd (j : Fin 3) : lpNorm (term j) 2 (volume.restrict Ω) ≤ 2 * M := by
      have hsingle : ‖(EuclideanSpace.single j (1 : ℂ) : Vec3C)‖ = 1 := by
        rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℂ), norm_one]
      have hpt : ∀ x, ‖term j x‖ = ‖(dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)‖ := fun x ↦ by
        simp only [term, norm_smul, hsingle, mul_one]
      have heq : lpNorm (term j) 2 (volume.restrict Ω) =
          lpNorm (fun x ↦ (dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)) 2 (volume.restrict Ω) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          (hterm_mem j).aestronglyMeasurable (hscalar_mem j).aestronglyMeasurable
          (Eventually.of_forall hpt))
      rw [heq]
      have hre_c : MemLp (fun x ↦ (dRe j l x : ℂ)) 2 (volume.restrict Ω) :=
        Complex.ofRealCLM.comp_memLp' (hmem_re j l)
      have him_c : MemLp (fun x ↦ Complex.I * (dIm j l x : ℂ)) 2 (volume.restrict Ω) :=
        (Complex.ofRealCLM.comp_memLp' (hmem_im j l)).const_mul Complex.I
      have htri : lpNorm (fun x ↦ (dRe j l x : ℂ) + Complex.I * (dIm j l x : ℂ)) 2
            (volume.restrict Ω) ≤
          lpNorm (fun x ↦ (dRe j l x : ℂ)) 2 (volume.restrict Ω) +
            lpNorm (fun x ↦ Complex.I * (dIm j l x : ℂ)) 2 (volume.restrict Ω) :=
        lpNorm_add_le hre_c (g := fun x ↦ Complex.I * (dIm j l x : ℂ)) one_le_two
      have hnre : lpNorm (fun x ↦ (dRe j l x : ℂ)) 2 (volume.restrict Ω) =
          lpNorm (dRe j l) 2 (volume.restrict Ω) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          hre_c.aestronglyMeasurable (hmem_re j l).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simp [Complex.norm_real]))
      have hnim : lpNorm (fun x ↦ Complex.I * (dIm j l x : ℂ)) 2 (volume.restrict Ω) =
          lpNorm (dIm j l) 2 (volume.restrict Ω) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          him_c.aestronglyMeasurable (hmem_im j l).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simp [Complex.norm_real]))
      linarith [hbd_re j l, hbd_im j l]
    rw [hsum]
    refine ⟨((hterm_mem 0).add (hterm_mem 1)).add (hterm_mem 2), ?_⟩
    have h1 : lpNorm (fun x ↦ (term 0 x + term 1 x) + term 2 x) 2 (volume.restrict Ω) ≤
        lpNorm (fun x ↦ term 0 x + term 1 x) 2 (volume.restrict Ω) +
          lpNorm (term 2) 2 (volume.restrict Ω) :=
      lpNorm_add_le ((hterm_mem 0).add (hterm_mem 1)) (g := term 2) one_le_two
    have h2 : lpNorm (fun x ↦ term 0 x + term 1 x) 2 (volume.restrict Ω) ≤
        lpNorm (term 0) 2 (volume.restrict Ω) + lpNorm (term 1) 2 (volume.restrict Ω) :=
      lpNorm_add_le (hterm_mem 0) (g := term 1) one_le_two
    linarith [hterm_bd 0, hterm_bd 1, hterm_bd 2]
  have hU_wd : ∀ (α : multiIndicesLe 3 1) (j : Fin 3),
      HasComplexMultiIndexWeakDeriv Ω α.val (fun x ↦ u x j) (fun x ↦ U α x j) := by
    intro α j
    rcases multiIndicesLe_three_one_cases' α with h0 | ⟨l, hl⟩
    · have hα : α = ⟨0, by simp⟩ := Subtype.ext h0
      rw [hα, hU0, hasComplexMultiIndexWeakDeriv_iff]
      exact ⟨hasMultiIndexWeakDeriv_zero_index (hwd_re j 0).1,
        hasMultiIndexWeakDeriv_zero_index (hwd_im j 0).1⟩
    · rw [hUk l α hl, hl, hasComplexMultiIndexWeakDeriv_iff]
      exact ⟨(hwd_re j l).congr_ae EventuallyEq.rfl
          (EventuallyEq.of_eq (funext fun x ↦ by simp [vecDeriv])),
        (hwd_im j l).congr_ae EventuallyEq.rfl
          (EventuallyEq.of_eq (funext fun x ↦ by simp [vecDeriv]))⟩
  have hU_mem : ∀ α : multiIndicesLe 3 1, MemLp (U α) 2 (volume.restrict Ω) := fun α ↦ by
    rcases multiIndicesLe_three_one_cases' α with h0 | ⟨l, hl⟩
    · rw [show α = ⟨0, by simp⟩ from Subtype.ext h0, hU0]; exact hu
    · rw [hUk l α hl]; exact (hvec_mem_bd l).1
  refine ⟨U, ⟨hU_wd, hU_mem, by rw [hU0]⟩, ?_⟩
  have hsum_le : sobolevHmNormSqOn Ω 1 U ≤ (lpNorm u 2 (volume.restrict Ω) + 12 * M) ^ 2 := by
    have hset : multiIndicesLe 3 1 =
        {0, unitMultiIndex 0, unitMultiIndex 1, unitMultiIndex 2} := by
      ext α
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hα
        rcases multiIndicesLe_three_one_cases' ⟨α, hα⟩ with h0 | ⟨k, hk⟩
        · exact Or.inl h0
        · fin_cases k
          · exact Or.inr (Or.inl hk)
          · exact Or.inr (Or.inr (Or.inl hk))
          · exact Or.inr (Or.inr (Or.inr hk))
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hcard : ∀ α : multiIndicesLe 3 1, lpNorm (U α) 2 (volume.restrict Ω) ^ 2 ≤
        if α.val = 0 then lpNorm u 2 (volume.restrict Ω) ^ 2 else (6 * M) ^ 2 := fun α ↦ by
      rcases multiIndicesLe_three_one_cases' α with h0 | ⟨l, hl⟩
      · simp only [h0, ↓reduceIte]
        rw [show α = ⟨0, by simp⟩ from Subtype.ext h0, hU0]
      · have hne : α.val ≠ 0 := by
          rw [hl]; intro h0; have := congrFun h0 l; simp at this
        simp only [hne, ↓reduceIte]
        rw [hUk l α hl]
        exact pow_le_pow_left₀ lpNorm_nonneg (hvec_mem_bd l).2 2
    have hne0 (k : Fin 3) : (0 : Fin 3 → ℕ) ≠ unitMultiIndex k := fun h ↦ by
      have := congrFun h k; simp at this
    have hne_u {i j : Fin 3} (hij : i ≠ j) : unitMultiIndex i ≠ unitMultiIndex j := fun h ↦ by
      have := congrFun h i; simp [hij] at this
    rw [sobolevHmNormSqOn_apply]
    calc ∑ α : multiIndicesLe 3 1, lpNorm (U α) 2 (volume.restrict Ω) ^ 2
        ≤ ∑ α : multiIndicesLe 3 1,
            (if α.val = 0 then lpNorm u 2 (volume.restrict Ω) ^ 2 else (6 * M) ^ 2) :=
          Finset.sum_le_sum fun α _ ↦ hcard α
      _ = ∑ α ∈ multiIndicesLe 3 1,
            (if α = 0 then lpNorm u 2 (volume.restrict Ω) ^ 2 else (6 * M) ^ 2) :=
          Finset.sum_coe_sort (multiIndicesLe 3 1)
            (fun α ↦ if α = 0 then lpNorm u 2 (volume.restrict Ω) ^ 2 else (6 * M) ^ 2)
      _ = lpNorm u 2 (volume.restrict Ω) ^ 2 + 3 * (6 * M) ^ 2 := by
          rw [hset, Finset.sum_insert (by simp [hne0]),
            Finset.sum_insert (by simp [hne_u (by decide : (0 : Fin 3) ≠ 1),
              hne_u (by decide : (0 : Fin 3) ≠ 2)]),
            Finset.sum_insert (by simp [hne_u (by decide : (1 : Fin 3) ≠ 2)]),
            Finset.sum_singleton]
          simp [Ne.symm (hne0 _)]; ring
      _ ≤ (lpNorm u 2 (volume.restrict Ω) + 12 * M) ^ 2 := by
          nlinarith [lpNorm_nonneg (f := u) (p := 2) (μ := volume.restrict Ω)]
  rw [sobolevHmNormOn_apply]
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq
    (Real.sqrt_sq (add_nonneg lpNorm_nonneg (by positivity)))

end ComplexSobolevJetAssembly

end MeasureTheory
