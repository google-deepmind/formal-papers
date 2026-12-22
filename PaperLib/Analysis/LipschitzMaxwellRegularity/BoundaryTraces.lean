module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Distributional Maxwell Traces, Complex Boundary Slobodeckij Spaces, and $\mathbf{H}^{3/2}$

This module develops distributional tangential and $\varepsilon$-weighted normal traces on
three-dimensional domains, the homogeneous tangential trace space $\mathbf{H}_0(\mathrm{curl},
\Omega)$, classical $C^\infty$ Gauss--Green bridges on `IsGaussGreenBoundaryDomain` domains,
complex scalar and vector boundary Gagliardo--Slobodeckij spaces $H^s(\partial\Omega; \mathbb{C})$
and $\mathbf{H}^s(\partial\Omega; \mathbb{C}^3)$ with their algebraic closure and $p = 2$
Minkowski triangle inequalities, the continuous-lifting boundary space
$\mathbf{H}^{3/2}(\partial\Omega; \mathbb{C}^3)$, and explicit non-degenerate positive and
negative witnesses for every predicate.

## Main declarations

* `MeasureTheory.HasTangentialTraceOn`, `MeasureTheory.MemH0CurlOn`,
  `MeasureTheory.MemH0CurlOn.hasTangentialTraceOn_zero`,
  `MeasureTheory.HasEpsNormalTraceOn`, `MeasureTheory.MemH0CurlOn.hasEpsNormalTraceOn_zero`:
  distributional tangential and $\varepsilon$-normal traces and zero-trace annihilation.
* `MeasureTheory.isFiniteMeasure_restrict_of_isBounded`,
  `MeasureTheory.memLp_two_of_continuous_on_bounded`,
  `MeasureTheory.integrableOn_of_continuous_on_bounded`,
  `MeasureTheory.hasEpsNormalTraceOn_of_contDiff`,
  `MeasureTheory.hasTangentialTraceOn_of_contDiff`:
  bounded-domain integrability helpers and classical $C^\infty$ Gauss--Green trace bridges.
* `MeasureTheory.exists_not_ae_zero_hasEpsNormalTraceOn_ball3`,
  `MeasureTheory.not_hasEpsNormalTraceOn_zero_const_ball3`,
  `MeasureTheory.exists_not_ae_zero_hasTangentialTraceOn_ball3`,
  `MeasureTheory.not_hasTangentialTraceOn_zero_const_ball3`,
  `MeasureTheory.exists_not_ae_zero_memH0CurlOn`,
  `MeasureTheory.not_memH0CurlOn_zero_const_e0`:
  positive and negative witnesses for tangential, $\varepsilon$-normal, and homogeneous curl traces.
* `MeasureTheory.MemComplexBoundarySlobodeckijScalar`,
  `MeasureTheory.complexBoundarySlobodeckijScalarNorm`,
  `MeasureTheory.memComplexBoundarySlobodeckijScalar_zero`,
  `MeasureTheory.MemComplexBoundarySlobodeckijScalar.neg`,
  `MeasureTheory.MemComplexBoundarySlobodeckijScalar.add`,
  `MeasureTheory.MemComplexBoundarySlobodeckijScalar.sub`,
  `MeasureTheory.complexBoundarySlobodeckijScalarNorm_add_le`,
  `MeasureTheory.complexBoundarySlobodeckijScalarNorm_sub_le`,
  `MeasureTheory.MemComplexBoundarySlobodeckijVec`,
  `MeasureTheory.complexBoundarySlobodeckijVecNorm`,
  `MeasureTheory.exists_not_ae_zero_memComplexBoundarySlobodeckijScalar`,
  `MeasureTheory.not_memComplexBoundarySlobodeckijScalar_const_one_upperHalfSpace`,
  `MeasureTheory.exists_not_ae_zero_memComplexBoundarySlobodeckijVec`,
  `MeasureTheory.not_memComplexBoundarySlobodeckijVec_const_e0_upperHalfSpace`:
  complex scalar and vector boundary Slobodeckij spaces, subadditivity, and witnesses.
* `MeasureTheory.MemBoundaryH3HalfVec`, `MeasureTheory.boundaryH3HalfVecNorm`,
  `MeasureTheory.memBoundaryH3HalfVec_const_e0_ball`,
  `MeasureTheory.sobolevHmNormOn_pos_of_eqOn_const_e0_ball`,
  `MeasureTheory.not_memBoundaryH3HalfVec_step_ball`:
  continuous-lifting boundary space $\mathbf{H}^{3/2}(\partial\Omega; \mathbb{C}^3)$ and witnesses.
-/

@[expose] public section

namespace MeasureTheory

section DistributionalTraces

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

/-- Distributional tangential trace $\gamma_\tau(u) = u \times \nu = \lambda$ on $\partial\Omega$
with respect to a surface measure $\sigma$: $u, w \in L^2(\Omega; \mathbb{C}^3)$, $\nabla \times u
= w$ weakly on $\Omega$, $\lambda \in L^1(\partial\Omega, \sigma; \mathbb{C}^3)$, and
$\int_\Omega \langle u, \nabla \times \Phi \rangle_{\mathbb{C}^3} - \int_\Omega \langle w, \Phi
\rangle_{\mathbb{C}^3} = \int_{\partial\Omega} \langle \lambda, \Phi \rangle_{\mathbb{C}^3}
\,d\sigma$ for all $\Phi \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
def HasTangentialTraceOn (Ω : Set Euclid3) (σ : Measure Euclid3)
    (u w lam_tr : Euclid3 → Vec3C) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp w 2 (volume.restrict Ω) ∧
  HasWeakCurlOn Ω u w ∧
  IntegrableOn lam_tr (frontier Ω) σ ∧
  ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ →
    (∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) - (∫ x in Ω, ⟪w x, Φ x⟫_ℂ) =
      ∫ x in frontier Ω, ⟪lam_tr x, Φ x⟫_ℂ ∂σ

/-- Unfolding characterization of `HasTangentialTraceOn`. -/
@[simp, grind =] lemma hasTangentialTraceOn_iff {Ω : Set Euclid3} {σ : Measure Euclid3}
    {u w lam_tr : Euclid3 → Vec3C} :
    HasTangentialTraceOn Ω σ u w lam_tr ↔
      MemLp u 2 (volume.restrict Ω) ∧
      MemLp w 2 (volume.restrict Ω) ∧
      HasWeakCurlOn Ω u w ∧
      IntegrableOn lam_tr (frontier Ω) σ ∧
      ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ →
        (∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) - (∫ x in Ω, ⟪w x, Φ x⟫_ℂ) =
          ∫ x in frontier Ω, ⟪lam_tr x, Φ x⟫_ℂ ∂σ := Iff.rfl

/-- Homogeneous tangential boundary condition $(u, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$:
$u, w \in L^2(\Omega; \mathbb{C}^3)$ and $\int_\Omega \langle u, \nabla \times \Phi
\rangle_{\mathbb{C}^3} = \int_\Omega \langle w, \Phi \rangle_{\mathbb{C}^3}$ for all global smooth
vector fields $\Phi \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
def MemH0CurlOn (Ω : Set Euclid3) (u w : Euclid3 → Vec3C) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp w 2 (volume.restrict Ω) ∧
  ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ →
    ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ

/-- Unfolding characterization of `MemH0CurlOn`. -/
@[simp, grind =] lemma memH0CurlOn_iff {Ω : Set Euclid3} {u w : Euclid3 → Vec3C} :
    MemH0CurlOn Ω u w ↔
      MemLp u 2 (volume.restrict Ω) ∧
      MemLp w 2 (volume.restrict Ω) ∧
      ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ →
        ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ := Iff.rfl

/-- Every $(u, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ satisfies `HasWeakCurlOn` on $\Omega$
and has zero distributional tangential trace with respect to any boundary measure $\sigma$. -/
theorem MemH0CurlOn.hasTangentialTraceOn_zero {Ω : Set Euclid3} (σ : Measure Euclid3)
    {u w : Euclid3 → Vec3C} (h : MemH0CurlOn Ω u w) :
    HasTangentialTraceOn Ω σ u w 0 := by
  have hcurl : HasWeakCurlOn Ω u w := by
    rw [hasWeakCurlOn_iff]
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (h.1.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict (h.2.1.locallyIntegrable one_le_two),
      fun Φ hΦ ↦ h.2.2 Φ (contDiff_piLp' 2 fun j ↦
        contDiff_of_isSmoothCompactComplexTestOn ((isSmoothCompactVec3TestOn_iff.mp hΦ) j))⟩
  refine ⟨h.1, h.2.1, hcurl, integrableOn_zero, fun Φ hΦ ↦ ?_⟩
  rw [h.2.2 Φ hΦ, sub_self]
  simp

/-- Distributional $\varepsilon$-weighted normal trace $\gamma_n(\varepsilon u) = \eta$ on
$\partial\Omega$ with respect to $\sigma$: $\varepsilon u \in L^2(\Omega; \mathbb{C}^3)$,
$g \in L^2(\Omega; \mathbb{C})$, $\mathrm{div}(\varepsilon u) = g$ weakly on $\Omega$,
$\eta \in L^1(\partial\Omega, \sigma; \mathbb{C})$, and $\int_\Omega \langle \varepsilon u,
\nabla \psi \rangle_{\mathbb{C}^3} + \int_\Omega \overline{g}\,\psi = \int_{\partial\Omega}
\overline{\eta}\,\psi\,d\sigma$ for all $\psi \in C^\infty(\mathbb{R}^3; \mathbb{C})$. -/
def HasEpsNormalTraceOn (Ω : Set Euclid3) (σ : Measure Euclid3) (ε : Euclid3 → ℝ)
    (u : Euclid3 → Vec3C) (g η : Euclid3 → ℂ) : Prop :=
  MemLp (fun x ↦ (ε x : ℂ) • u x) 2 (volume.restrict Ω) ∧
  MemLp g 2 (volume.restrict Ω) ∧
  HasWeakEpsDivOn Ω ε u g ∧
  IntegrableOn η (frontier Ω) σ ∧
  ∀ ψ : Euclid3 → ℂ, ContDiff ℝ ∞ ψ →
    (∫ x in Ω, ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ) + (∫ x in Ω, star (g x) * ψ x) =
      ∫ x in frontier Ω, star (η x) * ψ x ∂σ

/-- Unfolding characterization of `HasEpsNormalTraceOn`. -/
@[simp, grind =] lemma hasEpsNormalTraceOn_iff {Ω : Set Euclid3} {σ : Measure Euclid3}
    {ε : Euclid3 → ℝ} {u : Euclid3 → Vec3C} {g η : Euclid3 → ℂ} :
    HasEpsNormalTraceOn Ω σ ε u g η ↔
      MemLp (fun x ↦ (ε x : ℂ) • u x) 2 (volume.restrict Ω) ∧
      MemLp g 2 (volume.restrict Ω) ∧
      HasWeakEpsDivOn Ω ε u g ∧
      IntegrableOn η (frontier Ω) σ ∧
      ∀ ψ : Euclid3 → ℂ, ContDiff ℝ ∞ ψ →
        (∫ x in Ω, ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ) +
          (∫ x in Ω, star (g x) * ψ x) =
          ∫ x in frontier Ω, star (η x) * ψ x ∂σ := Iff.rfl

/-- Boundary curl--divergence annihilation: for $(u, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$,
the weak curl $w$ has zero unweighted weak divergence and zero distributional normal trace with
respect to any boundary measure $\sigma$. -/
theorem MemH0CurlOn.hasEpsNormalTraceOn_zero {Ω : Set Euclid3} (σ : Measure Euclid3)
    {u w : Euclid3 → Vec3C} (h : MemH0CurlOn Ω u w) :
    HasEpsNormalTraceOn Ω σ (fun _ ↦ 1) w 0 0 := by
  have hw1 : MemLp (fun x ↦ ((1 : ℝ) : ℂ) • w x) 2 (volume.restrict Ω) := by simpa using h.2.1
  have hgrad_cd {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (classicalGradScalar3C ψ) :=
    contDiff_piLp' 2 fun j ↦ by
      rw [funext fun x ↦ classicalGradScalar3C_apply ψ x j, funext (partialDerivComplex_apply j ψ)]
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
        (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))
  have hzero_int {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
      ∫ x in Ω, ⟪((1 : ℝ) : ℂ) • w x, classicalGradScalar3C ψ x⟫_ℂ = 0 := by
    simp only [Complex.ofReal_one, one_smul]
    rw [← h.2.2 (classicalGradScalar3C ψ) (hgrad_cd hψ)]
    exact integral_eq_zero_of_ae (.of_forall fun x ↦ by
      simp [classicalCurlVec3C_classicalGradScalar3C (hψ.of_le (by simp)) x])
  refine ⟨hw1, MemLp.zero, ?_, integrableOn_zero, fun ψ hψ ↦ ?_⟩
  · rw [hasWeakEpsDivOn_iff]
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hw1.locallyIntegrable one_le_two),
      locallyIntegrableOn_const 0, fun ψ hψ ↦ ?_⟩
    rw [hzero_int (contDiff_of_isSmoothCompactComplexTestOn hψ)]; simp
  · rw [hzero_int hψ]; simp

/-- Lebesgue measure restricted to any bounded subset $\Omega \subset \mathbb{R}^3$ is finite. -/
lemma isFiniteMeasure_restrict_of_isBounded {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono hR).trans_lt (ProperSpace.isCompact_closedBall 0 R).measure_lt_top

/-- Every globally continuous function belongs to $L^2(\Omega)$ on any bounded
$\Omega \subset \mathbb{R}^3$. -/
lemma memLp_two_of_continuous_on_bounded {V : Type*} [NormedAddCommGroup V]
    {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) {f : Euclid3 → V} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hK : IsCompact (closedBall (0 : Euclid3) R) := ProperSpace.isCompact_closedBall 0 R
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Euclid3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hm : MemLp f 2 (volume.restrict (closedBall (0 : Euclid3) R)) :=
    MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_closedBall).mono hC)
  exact hm.mono_measure (Measure.restrict_mono hR le_rfl)

/-- Every globally continuous function is integrable on any bounded set
$\Omega \subset \mathbb{R}^3$. -/
lemma integrableOn_of_continuous_on_bounded {V : Type*} [NormedAddCommGroup V]
    {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) {f : Euclid3 → V} (hf : Continuous f) :
    IntegrableOn f Ω volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hbdd
  exact (memLp_two_of_continuous_on_bounded hbdd hf).integrable one_le_two

private lemma hasFDerivAt_star_coord {V : Euclid3 → Vec3C} (hV : ContDiff ℝ ∞ V)
    (j : Fin 3) (x : Euclid3) :
    HasFDerivAt (fun y ↦ star (V y j))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ V y j) x)) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
      hV).differentiable (by simp) x).hasFDerivAt

private lemma measurable_realToVec3C_comp {ν : Euclid3 → Euclid3} (hν : Measurable ν) :
    Measurable fun x ↦ realToVec3C (ν x) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ j))).measurable.comp hν

private lemma complex_gauss_green_on_domain {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω D) {F : Euclid3 → Vec3C} (hF : ContDiff ℝ 1 F) :
    IntegrableOn (classicalDivVec3C F) Ω volume ∧
    IntegrableOn (fun x ↦ ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ) (frontier Ω)
      D.boundaryMeasure ∧
    (∫ x in Ω, classicalDivVec3C F x) =
      ∫ x in frontier Ω, ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ ∂D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, _, _, h_gg⟩
  let F_re : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun j ↦ (F x j).re
  let F_im : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun j ↦ (F x j).im
  have hF_re_cd : ContDiff ℝ 1 F_re := contDiff_piLp' 2 fun j ↦
    Complex.reCLM.contDiff.comp
      ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hF)
  have hF_im_cd : ContDiff ℝ 1 F_im := contDiff_piLp' 2 fun j ↦
    Complex.imCLM.contDiff.comp
      ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hF)
  obtain ⟨hd_re0, hb_re0, heq_re⟩ := h_gg F_re hF_re_cd
  obtain ⟨hd_im0, hb_im0, heq_im⟩ := h_gg F_im hF_im_cd
  have hdiv_eq (x : Euclid3) :
      classicalDivVec3C F x =
        (fderivDivergence F_re x : ℂ) + Complex.I * (fderivDivergence F_im x : ℂ) := by
    rw [classicalDivVec3C_apply, fderivDivergence_apply, fderivDivergence_apply]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        hF).differentiable one_ne_zero x
    have hre_f : fderiv ℝ (fun y ↦ F_re y j) x =
        Complex.reCLM.comp (fderiv ℝ (fun y ↦ F y j) x) :=
      (Complex.reCLM.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv
    have him_f : fderiv ℝ (fun y ↦ F_im y j) x =
        Complex.imCLM.comp (fderiv ℝ (fun y ↦ F y j) x) :=
      (Complex.imCLM.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv
    apply Complex.ext
    · simpa [partialDerivComplex_apply] using (congrArg (· (EuclideanSpace.single j 1)) hre_f).symm
    · simpa [partialDerivComplex_apply] using (congrArg (· (EuclideanSpace.single j 1)) him_f).symm
  have hbd_eq (x : Euclid3) :
      ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ =
        (⟪F_re x, D.outwardNormal x⟫_ℝ : ℂ) + Complex.I * (⟪F_im x, D.outwardNormal x⟫_ℝ : ℂ) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Complex.ext ?_ ?_
    · simp [F_re, F_im, RCLike.inner_apply, mul_comm]
    · simp [F_re, F_im, RCLike.inner_apply, mul_comm]
  have hd_re : IntegrableOn (fun x ↦ (fderivDivergence F_re x : ℂ)) Ω volume :=
    Complex.ofRealCLM.integrable_comp hd_re0
  have hd_im : IntegrableOn (fun x ↦ Complex.I * (fderivDivergence F_im x : ℂ)) Ω volume :=
    (Complex.ofRealCLM.integrable_comp hd_im0).const_mul Complex.I
  have hb_re : IntegrableOn (fun x ↦ (⟪F_re x, D.outwardNormal x⟫_ℝ : ℂ)) (frontier Ω)
      D.boundaryMeasure := Complex.ofRealCLM.integrable_comp hb_re0
  have hb_im : IntegrableOn (fun x ↦ Complex.I * (⟪F_im x, D.outwardNormal x⟫_ℝ : ℂ)) (frontier Ω)
      D.boundaryMeasure := (Complex.ofRealCLM.integrable_comp hb_im0).const_mul Complex.I
  refine ⟨(funext hdiv_eq) ▸ hd_re.add hd_im, (funext hbd_eq) ▸ hb_re.add hb_im, ?_⟩
  rw [funext hdiv_eq, funext hbd_eq, integral_add hd_re hd_im, integral_add hb_re hb_im,
    integral_const_mul, integral_const_mul]
  have ho {μ : Measure Euclid3} (g : Euclid3 → ℝ) :
      (∫ x, (g x : ℂ) ∂μ) = ((∫ x, g x ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [ho, ho, ho, ho, heq_re, heq_im]

private lemma integrableOn_frontier_of_continuous_on_bounded {V : Type*} [NormedAddCommGroup V]
    {Ω : Set Euclid3} {D : GaussGreenBundle 3} (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω D) {f : Euclid3 → V}
    (hf_meas : AEStronglyMeasurable f (D.boundaryMeasure.restrict (frontier Ω)))
    {g : Euclid3 → ℝ} (hg_cont : Continuous g) (hle : ∀ x ∈ frontier Ω, ‖f x‖ ≤ g x) :
    IntegrableOn f (frontier Ω) D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, _⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hfr_sub : frontier Ω ⊆ closedBall (0 : Euclid3) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall 0 R).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine Integrable.mono' (integrable_const C) hf_meas ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  refine (hle x hx).trans ((le_abs_self _).trans ?_)
  simpa [Real.norm_eq_abs] using hC x (hfr_sub hx)

/-- Classical Gauss--Green bridge for `HasEpsNormalTraceOn`: on any bounded open domain
$\Omega \subset \mathbb{R}^3$ with `IsGaussGreenBoundaryDomain Ω D`, every smooth weight
$\varepsilon \in C^\infty(\mathbb{R}^3; \mathbb{R})$ and smooth field
$u \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$ satisfy `HasEpsNormalTraceOn` with divergence
$\mathrm{div}(\varepsilon u)$ and normal trace
$\eta(x) = \langle \nu_D(x)^{\mathbb{C}}, \varepsilon(x) u(x) \rangle_{\mathbb{C}^3}$. -/
theorem hasEpsNormalTraceOn_of_contDiff {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    {ε : Euclid3 → ℝ} (hε : ContDiff ℝ ∞ ε) {u : Euclid3 → Vec3C} (hu : ContDiff ℝ ∞ u) :
    HasEpsNormalTraceOn Ω D.boundaryMeasure ε u
      (classicalDivVec3C (fun x ↦ (ε x : ℂ) • u x))
      (fun x ↦ ⟪realToVec3C (D.outwardNormal x), (ε x : ℂ) • u x⟫_ℂ) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, hmeas_ν0, hunit_ν, _⟩
  let V : Euclid3 → Vec3C := fun x ↦ (ε x : ℂ) • u x
  have hV_cd : ContDiff ℝ ∞ V := (Complex.ofRealCLM.contDiff.comp hε).smul hu
  let g := classicalDivVec3C V
  have hg_cd : ContDiff ℝ ∞ g := contDiff_classicalDivVec3C hV_cd
  have hV_lp : MemLp V 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hV_cd.continuous
  have hg_lp : MemLp g 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hg_cd.continuous
  have hbd_id : ∀ ψ : Euclid3 → ℂ, ContDiff ℝ ∞ ψ →
      (∫ x in Ω, ⟪V x, classicalGradScalar3C ψ x⟫_ℂ) + (∫ x in Ω, star (g x) * ψ x) =
        ∫ x in frontier Ω,
          star ⟪realToVec3C (D.outwardNormal x), V x⟫_ℂ * ψ x ∂D.boundaryMeasure := by
    intro ψ hψ
    let F : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦ star (V x j) * ψ x
    have hF_cd : ContDiff ℝ 1 F := contDiff_piLp' 2 fun j ↦
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
          (hV_cd.of_le (by simp)))).mul (hψ.of_le (by simp))
    obtain ⟨_, _, hgg_F⟩ := complex_gauss_green_on_domain hGG hF_cd
    have hleib (x : Euclid3) :
        classicalDivVec3C F x = ⟪V x, classicalGradScalar3C ψ x⟫_ℂ + star (g x) * ψ x := by
      rw [classicalDivVec3C_apply, PiLp.inner_apply]
      have hterm (j : Fin 3) :
          partialDerivComplex j (fun y ↦ F y j) x =
            star (V x j) * partialDerivComplex j ψ x +
              star (partialDerivComplex j (fun y ↦ V y j) x) * ψ x := by
        have hd_conj := hasFDerivAt_star_coord hV_cd j x
        have hdψ : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by simp) x).hasFDerivAt
        change fderiv ℝ (fun y ↦ star (V y j) * ψ y) x (EuclideanSpace.single j 1) = _
        rw [(hd_conj.fun_mul hdψ).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def,
          smul_eq_mul, partialDerivComplex_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsg : star (g x) = ∑ j : Fin 3, star (partialDerivComplex j (fun y ↦ V y j) x) := by
        simp [g, classicalDivVec3C_apply]
      rw [hsg]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hbd_F (x : Euclid3) :
        ⟪realToVec3C (D.outwardNormal x), F x⟫_ℂ =
          star ⟪realToVec3C (D.outwardNormal x), V x⟫_ℂ * ψ x := by
      rw [PiLp.inner_apply, PiLp.inner_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [F, RCLike.inner_apply, mul_comm, mul_left_comm]
    have hint1 : IntegrableOn (fun x ↦ ⟪V x, classicalGradScalar3C ψ x⟫_ℂ) Ω volume := by
      have hgrad_c : Continuous (classicalGradScalar3C ψ) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_partialDerivComplex hψ))
      exact integrableOn_of_continuous_on_bounded hbdd (hV_cd.continuous.inner hgrad_c)
    have hint2 : IntegrableOn (fun x ↦ star (g x) * ψ x) Ω volume :=
      integrableOn_of_continuous_on_bounded hbdd
        ((continuous_star.comp hg_cd.continuous).mul hψ.continuous)
    rw [← integral_add hint1 hint2, ← funext hleib, hgg_F, funext hbd_F]
  have hwdiv : HasWeakEpsDivOn Ω ε u g := by
    rw [hasWeakEpsDivOn_iff]
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hV_lp.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hg_lp.locallyIntegrable one_le_two),
      fun ψ hψ ↦ ?_⟩
    rcases isSmoothCompactComplexTestOn_iff.mp hψ with ⟨hre, him⟩
    have hid := hbd_id ψ (contDiff_of_isSmoothCompactComplexTestOn hψ)
    have hbd_zero : ∫ x in frontier Ω,
        star ⟪realToVec3C (D.outwardNormal x), V x⟫_ℂ * ψ x ∂D.boundaryMeasure = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hΩ.frontier_eq] at hx
      have hψ0 : ψ x = 0 := Complex.ext
        (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (ψ y).re) fun hm ↦
          hx.2 ((isSmoothCompactSupportedOn_iff.mp hre).2.2 hm))
        (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (ψ y).im) fun hm ↦
          hx.2 ((isSmoothCompactSupportedOn_iff.mp him).2.2 hm))
      rw [hψ0, mul_zero]
    rw [hbd_zero] at hid
    exact eq_neg_of_add_eq_zero_left hid
  have hint_η : IntegrableOn (fun x ↦ ⟪realToVec3C (D.outwardNormal x), V x⟫_ℂ)
      (frontier Ω) D.boundaryMeasure := by
    have hmeas_ν := measurable_realToVec3C_comp hmeas_ν0
    refine integrableOn_frontier_of_continuous_on_bounded hbdd hGG
      (hmeas_ν.aestronglyMeasurable.inner hV_cd.continuous.aestronglyMeasurable)
      (continuous_norm.comp hV_cd.continuous) fun x hx ↦ ?_
    calc ‖⟪realToVec3C (D.outwardNormal x), V x⟫_ℂ‖
      _ ≤ ‖realToVec3C (D.outwardNormal x)‖ * ‖V x‖ := norm_inner_le_norm _ _
      _ = ‖V x‖ := by rw [norm_realToVec3C, hunit_ν x hx, one_mul]
  exact ⟨hV_lp, hg_lp, hwdiv, hint_η, hbd_id⟩

/-- Classical Gauss--Green bridge for `HasTangentialTraceOn`: on any bounded open domain
$\Omega \subset \mathbb{R}^3$ with `IsGaussGreenBoundaryDomain Ω D`, every smooth field
$u \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$ satisfies `HasTangentialTraceOn` with curl
$\nabla \times u$ and tangential trace $\lambda(x) = u(x) \times \nu_D(x)^{\mathbb{C}}$. -/
theorem hasTangentialTraceOn_of_contDiff {Ω : Set Euclid3} {D : GaussGreenBundle 3}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    {u : Euclid3 → Vec3C} (hu : ContDiff ℝ ∞ u) :
    HasTangentialTraceOn Ω D.boundaryMeasure u (classicalCurlVec3C u)
      (fun x ↦ crossVec3C (u x) (realToVec3C (D.outwardNormal x))) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, _, _, hmeas_ν0, hunit_ν, _⟩
  let w := classicalCurlVec3C u
  have hw_cd : ContDiff ℝ ∞ w := contDiff_classicalCurlVec3C hu
  have hu_lp : MemLp u 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hu.continuous
  have hw_lp : MemLp w 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hw_cd.continuous
  have hbd_id : ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ →
      (∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) - (∫ x in Ω, ⟪w x, Φ x⟫_ℂ) =
        ∫ x in frontier Ω,
          ⟪crossVec3C (u x) (realToVec3C (D.outwardNormal x)), Φ x⟫_ℂ ∂D.boundaryMeasure := by
    intro Φ hΦ
    let F : Euclid3 → Vec3C := fun x ↦ crossVec3C (WithLp.toLp 2 fun j ↦ star (u x j)) (Φ x)
    have hub (k : Fin 3) : ContDiff ℝ 1 (fun x ↦ star (u x k)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        ((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
          (hu.of_le (by simp)))
    have hΦk (k : Fin 3) : ContDiff ℝ 1 (fun x ↦ Φ x k) :=
      (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        (hΦ.of_le (by simp))
    have hF_cd : ContDiff ℝ 1 F := contDiff_piLp' 2 fun j ↦ by
      fin_cases j
      · exact ((hub 1).mul (hΦk 2)).sub ((hub 2).mul (hΦk 1))
      · exact ((hub 2).mul (hΦk 0)).sub ((hub 0).mul (hΦk 2))
      · exact ((hub 0).mul (hΦk 1)).sub ((hub 1).mul (hΦk 0))
    obtain ⟨_, _, hgg_F⟩ := complex_gauss_green_on_domain hGG (F := fun x ↦ -F x) hF_cd.neg
    have hdiv_negF (x : Euclid3) :
        classicalDivVec3C (fun y ↦ -F y) x = ⟪u x, classicalCurlVec3C Φ x⟫_ℂ - ⟪w x, Φ x⟫_ℂ := by
      have hdΦ (k : Fin 3) : HasFDerivAt (fun y ↦ Φ y k) (fderiv ℝ (fun y ↦ Φ y k) x) x :=
        (((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
          hΦ).differentiable (by simp) x).hasFDerivAt
      have hprod_sub (j k₁ k₂ : Fin 3) :
          partialDerivComplex j (fun y ↦ -(star (u y k₁) * Φ y k₂ - star (u y k₂) * Φ y k₁)) x =
            -(star (partialDerivComplex j (fun y ↦ u y k₁) x) * Φ x k₂ +
              star (u x k₁) * partialDerivComplex j (fun y ↦ Φ y k₂) x -
              (star (partialDerivComplex j (fun y ↦ u y k₂) x) * Φ x k₁ +
                star (u x k₂) * partialDerivComplex j (fun y ↦ Φ y k₁) x)) := by
        have h1 : HasFDerivAt
            (fun y ↦ -(star (u y k₁) * Φ y k₂ - star (u y k₂) * Φ y k₁)) _ x :=
          (((hasFDerivAt_star_coord hu k₁ x).fun_mul (hdΦ k₂)).fun_sub
            ((hasFDerivAt_star_coord hu k₂ x).fun_mul (hdΦ k₁))).fun_neg
        change fderiv ℝ (fun y ↦ -(star (u y k₁) * Φ y k₂ - star (u y k₂) * Φ y k₁)) x
          (EuclideanSpace.single j 1) = _
        rw [h1.fderiv]
        simp only [_root_.neg_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply, Complex.star_def, smul_eq_mul, partialDerivComplex_apply]
        ring
      rw [classicalDivVec3C_apply, Fin.sum_univ_three, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [F]
      simp only [PiLp.neg_apply, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two]
      rw [hprod_sub 0 1 2, hprod_sub 1 2 0, hprod_sub 2 0 1]
      simp only [RCLike.inner_apply, Complex.star_def, w, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, map_sub]
      ring
    have hbd_negF (x : Euclid3) :
        ⟪realToVec3C (D.outwardNormal x), -F x⟫_ℂ =
          ⟪crossVec3C (u x) (realToVec3C (D.outwardNormal x)), Φ x⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [F, PiLp.neg_apply, realToVec3C_apply, crossVec3C_apply_zero,
        crossVec3C_apply_one, crossVec3C_apply_two, RCLike.inner_apply, Complex.star_def,
        Complex.conj_ofReal, map_sub, map_mul]
      ring
    have hint1 : IntegrableOn (fun x ↦ ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) Ω volume :=
      integrableOn_of_continuous_on_bounded hbdd
        (hu.continuous.inner (contDiff_classicalCurlVec3C hΦ).continuous)
    have hint2 : IntegrableOn (fun x ↦ ⟪w x, Φ x⟫_ℂ) Ω volume :=
      integrableOn_of_continuous_on_bounded hbdd (hw_cd.continuous.inner hΦ.continuous)
    rw [← integral_sub hint1 hint2, ← funext hdiv_negF, hgg_F, funext hbd_negF]
  have hwcurl : HasWeakCurlOn Ω u w := by
    rw [hasWeakCurlOn_iff]
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hu_lp.locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hw_lp.locallyIntegrable one_le_two),
      fun Φ hΦ ↦ ?_⟩
    have hΦ_j := isSmoothCompactVec3TestOn_iff.mp hΦ
    have hid := hbd_id Φ
      (contDiff_piLp' 2 fun j ↦ contDiff_of_isSmoothCompactComplexTestOn (hΦ_j j))
    have hbd_zero : ∫ x in frontier Ω,
        ⟪crossVec3C (u x) (realToVec3C (D.outwardNormal x)), Φ x⟫_ℂ ∂D.boundaryMeasure = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hΩ.frontier_eq] at hx
      have hΦ0 : Φ x = 0 := by
        ext j
        rcases isSmoothCompactComplexTestOn_iff.mp (hΦ_j j) with ⟨hre, him⟩
        exact Complex.ext
          (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).re) fun hm ↦
            hx.2 ((isSmoothCompactSupportedOn_iff.mp hre).2.2 hm))
          (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).im) fun hm ↦
            hx.2 ((isSmoothCompactSupportedOn_iff.mp him).2.2 hm))
      rw [hΦ0, inner_zero_right]
    rw [hbd_zero] at hid
    exact sub_eq_zero.mp hid
  have hint_lam : IntegrableOn
      (fun x ↦ crossVec3C (u x) (realToVec3C (D.outwardNormal x)))
      (frontier Ω) D.boundaryMeasure := by
    have hmeas_ν := measurable_realToVec3C_comp hmeas_ν0
    have hmeas_cross : Measurable fun x ↦ crossVec3C (u x) (realToVec3C (D.outwardNormal x)) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
      have hu_m (k : Fin 3) : Measurable fun x ↦ u x k :=
        (PiLp.continuous_apply 2 _ k).measurable.comp hu.continuous.measurable
      have hν_m (k : Fin 3) : Measurable fun x ↦ realToVec3C (D.outwardNormal x) k :=
        (PiLp.continuous_apply 2 _ k).measurable.comp hmeas_ν
      fin_cases j
      · exact ((hu_m 1).mul (hν_m 2)).sub ((hu_m 2).mul (hν_m 1))
      · exact ((hu_m 2).mul (hν_m 0)).sub ((hu_m 0).mul (hν_m 2))
      · exact ((hu_m 0).mul (hν_m 1)).sub ((hu_m 1).mul (hν_m 0))
    refine integrableOn_frontier_of_continuous_on_bounded hbdd hGG
      hmeas_cross.aestronglyMeasurable (continuous_norm.comp hu.continuous) fun x hx ↦ ?_
    calc ‖crossVec3C (u x) (realToVec3C (D.outwardNormal x))‖
      _ ≤ ‖u x‖ * ‖realToVec3C (D.outwardNormal x)‖ := norm_crossVec3C_le _ _
      _ = ‖u x‖ := by rw [norm_realToVec3C, hunit_ν x hx, mul_one]
  exact ⟨hu_lp, hw_lp, hwcurl, hint_lam, hbd_id⟩

end DistributionalTraces

section TraceWitnesses

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

private lemma half_e0_mem_unitBall3 :
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ ball (0 : Euclid3) 1 := by
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, mul_one]; norm_num

private lemma volume_ball3_toReal_pos (x₀ : Euclid3) {R : ℝ} (hR : 0 < R) :
    0 < (volume (ball x₀ R)).toReal :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'
    measure_ball_lt_top.ne

private lemma ball3_boundaryMeasure_toReal_pos {x₀ : Euclid3} {R : ℝ} (hR : 0 < R) :
    0 < ((ballGaussGreenBundle3 x₀ R).boundaryMeasure (frontier (ball x₀ R))).toReal := by
  have hGG := isGaussGreenBoundaryDomain_ball3 x₀ hR
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with ⟨_, _, _, hfin, _, _, _, h_gg⟩
  refine ENNReal.toReal_pos (fun hzero ↦ ?_) (measure_lt_top _ _).ne
  obtain ⟨_, _, heq⟩ := h_gg (fun x ↦ x) contDiff_id
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure] at heq
  simp_rw [fderivDivergence_id, setIntegral_const, Measure.real, smul_eq_mul] at heq
  linarith [mul_pos (volume_ball3_toReal_pos x₀ hR) (by norm_num : (0 : ℝ) < (3 : ℕ))]

/-- Positive witness for `HasEpsNormalTraceOn` on $B(0, 1) \subset \mathbb{R}^3$: the radial field
$u(x) = x^{\mathbb{C}}$ has unweighted divergence $3$ and non-vanishing normal trace on $S^2$. -/
theorem exists_not_ae_zero_hasEpsNormalTraceOn_ball3 :
    ∃ (u : Euclid3 → Vec3C) (g η : Euclid3 → ℂ),
      ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) ∧
      ¬ (g =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) ∧
      ¬ (η =ᵐ[(ballGaussGreenBundle3 0 1).boundaryMeasure.restrict
          (frontier (ball (0 : Euclid3) 1))] 0) ∧
      HasEpsNormalTraceOn (ball (0 : Euclid3) 1)
        (ballGaussGreenBundle3 0 1).boundaryMeasure (fun _ ↦ 1) u g η := by
  let D := ballGaussGreenBundle3 0 1
  have hGG := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let u : Euclid3 → Vec3C := realToVec3C
  have hu_cd : ContDiff ℝ ∞ u := contDiff_piLp' 2 fun j ↦
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  have htr0 := hasEpsNormalTraceOn_of_contDiff isOpen_ball isBounded_ball hGG
    (ε := fun _ ↦ 1) contDiff_const hu_cd
  have h1u : (fun x : Euclid3 ↦ ((1 : ℝ) : ℂ) • u x) = u := by ext x; simp
  let g := classicalDivVec3C u
  let η : Euclid3 → ℂ := fun x ↦ ⟪realToVec3C (D.outwardNormal x), u x⟫_ℂ
  have htr : HasEpsNormalTraceOn (ball (0 : Euclid3) 1) D.boundaryMeasure (fun _ ↦ 1) u g η := by
    have hη_eq : (fun x ↦ ⟪realToVec3C (D.outwardNormal x), ((1 : ℝ) : ℂ) • u x⟫_ℂ) = η := by
      ext x; simp [η]
    simpa only [D, g, h1u, hη_eq] using htr0
  have hg_val (x : Euclid3) : g x = 3 := by
    rw [show g x = classicalDivVec3C u x from rfl, classicalDivVec3C_apply, Fin.sum_univ_three]
    have hp (j : Fin 3) : partialDerivComplex j (fun y : Euclid3 ↦ (y j : ℂ)) x = 1 := by
      have hd : HasFDerivAt (fun y : Euclid3 ↦ (y j : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
      rw [partialDerivComplex_apply, hd.fderiv]; simp
    simp only [u, realToVec3C_apply, hp]
    norm_num
  have hu_ne : ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) := fun hae ↦ by
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hu_cd.continuous.continuousOn
      continuousOn_const half_e0_mem_unitBall3
    have h0 := congrArg (fun v : Vec3C ↦ (v 0).re) heq
    simp [u] at h0
  have hg_ne : ¬ (g =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) := fun hae ↦ by
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball
      (contDiff_classicalDivVec3C hu_cd).continuous.continuousOn continuousOn_const
      (mem_ball_self zero_lt_one)
    rw [hg_val 0] at heq
    norm_num at heq
  have hη_ne : ¬ (η =ᵐ[D.boundaryMeasure.restrict (frontier (ball (0 : Euclid3) 1))] 0) :=
      fun hae ↦ by
    have hid := htr.2.2.2.2 (fun _ ↦ 1) contDiff_const
    have hgrad1 (x : Euclid3) : classicalGradScalar3C (fun _ : Euclid3 ↦ (1 : ℂ)) x = 0 := by
      ext j; simp [classicalGradScalar3C_apply]
    have hbd0 : ∫ x in frontier (ball (0 : Euclid3) 1), star (η x) * 1 ∂D.boundaryMeasure = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by dsimp; rw [hx]; simp)
    have hvol : (∫ x in ball (0 : Euclid3) 1, star (g x) * (1 : ℂ)) =
        (3 : ℂ) * ((volume (ball (0 : Euclid3) 1)).toReal : ℂ) := by
      have hg3 : (fun x : Euclid3 ↦ star (g x) * (1 : ℂ)) = fun _ ↦ (3 : ℂ) := by
        ext x; rw [hg_val x]; simp
      rw [hg3, setIntegral_const, Measure.real, Complex.real_smul, mul_comm]
    have hl0 : (∫ x in ball (0 : Euclid3) 1,
        ⟪((1 : ℝ) : ℂ) • u x, classicalGradScalar3C (fun _ ↦ 1) x⟫_ℂ) = 0 := by
      simp [hgrad1]
    rw [hl0, zero_add, hvol, hbd0] at hid
    rcases mul_eq_zero.mp hid with h3 | hv
    · norm_num at h3
    · exact (volume_ball3_toReal_pos 0 zero_lt_one).ne' (Complex.ofReal_eq_zero.mp hv)
  exact ⟨u, g, η, hu_ne, hg_ne, hη_ne, htr⟩

/-- Negative witness for `HasEpsNormalTraceOn` on $B(0, 1) \subset \mathbb{R}^3$: $(0, 0)$ does not
have $\varepsilon$-normal trace $1$. -/
theorem not_hasEpsNormalTraceOn_zero_const_ball3 (ε : Euclid3 → ℝ) :
    ¬ HasEpsNormalTraceOn (ball (0 : Euclid3) 1)
      (ballGaussGreenBundle3 0 1).boundaryMeasure ε 0 0 (fun _ ↦ 1) := by
  rintro ⟨_, _, _, _, htest⟩
  have hid := htest (fun _ ↦ 1) contDiff_const
  simp only [Pi.zero_apply, smul_zero, inner_zero_left, integral_zero, star_zero,
    add_zero, star_one, setIntegral_const, Measure.real, Complex.real_smul, mul_one] at hid
  exact (Complex.ofReal_eq_zero.mp hid.symm).not_gt (ball3_boundaryMeasure_toReal_pos zero_lt_one)

/-- Positive witness for `HasTangentialTraceOn` on $B(0, 1) \subset \mathbb{R}^3$: the linear field
$u(x) = (0, 0, x_0)$ has curl $-e_1$ and non-vanishing tangential trace $u \times \nu^{\mathbb{C}}$
on $S^2$. -/
theorem exists_not_ae_zero_hasTangentialTraceOn_ball3 :
    ∃ u w lam_tr : Euclid3 → Vec3C,
      ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) ∧
      ¬ (lam_tr =ᵐ[(ballGaussGreenBundle3 0 1).boundaryMeasure.restrict
          (frontier (ball (0 : Euclid3) 1))] 0) ∧
      HasTangentialTraceOn (ball (0 : Euclid3) 1)
        (ballGaussGreenBundle3 0 1).boundaryMeasure u w lam_tr := by
  let D := ballGaussGreenBundle3 0 1
  have hGG := isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  let u : Euclid3 → Vec3C := fun x ↦ (x 0 : ℂ) • EuclideanSpace.single 2 1
  have hu_cd : ContDiff ℝ ∞ u :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff).smul
      contDiff_const
  let w := classicalCurlVec3C u
  let lam_tr : Euclid3 → Vec3C := fun x ↦ crossVec3C (u x) (realToVec3C (D.outwardNormal x))
  have htr : HasTangentialTraceOn (ball (0 : Euclid3) 1) D.boundaryMeasure u w lam_tr :=
    hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball hGG hu_cd
  have hw_eq (x : Euclid3) : w x = -EuclideanSpace.single 1 1 := by
    have hd0 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
    have hp0 : partialDerivComplex 0 (fun y : Euclid3 ↦ (y 0 : ℂ)) x = 1 := by
      rw [partialDerivComplex_apply, hd0.fderiv]; simp
    have hp1 : partialDerivComplex 1 (fun y : Euclid3 ↦ (y 0 : ℂ)) x = 0 := by
      rw [partialDerivComplex_apply, hd0.fderiv]; simp
    have hu0 : (fun y : Euclid3 ↦ u y 0) = 0 := by ext y; simp [u]
    have hu1 : (fun y : Euclid3 ↦ u y 1) = 0 := by ext y; simp [u]
    have hu2 : (fun y : Euclid3 ↦ u y 2) = fun y ↦ (y 0 : ℂ) := by ext y; simp [u]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, w, classicalCurlVec3C_apply_zero, hu1, hu2, hp1]; simp
    · simp only [Fin.mk_one, w, classicalCurlVec3C_apply_one, hu0, hu2, hp0]; simp
    · simp only [Fin.reduceFinMk, w, classicalCurlVec3C_apply_two, hu0, hu1]; simp
  have hu_ne : ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) := fun hae ↦ by
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hu_cd.continuous.continuousOn
      continuousOn_const half_e0_mem_unitBall3
    have h2 := congrArg (fun v : Vec3C ↦ (v 2).re) heq
    simp [u] at h2
  have hlam_ne : ¬ (lam_tr =ᵐ[D.boundaryMeasure.restrict (frontier (ball (0 : Euclid3) 1))] 0) :=
      fun hae ↦ by
    let Φ₀ : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 1 1
    have hid := htr.2.2.2.2 Φ₀ contDiff_const
    have hc0 (x : Euclid3) : classicalCurlVec3C Φ₀ x = 0 := by
      ext j; fin_cases j <;> simp [Φ₀]
    have hbd0 : ∫ x in frontier (ball (0 : Euclid3) 1), ⟪lam_tr x, Φ₀ x⟫_ℂ ∂D.boundaryMeasure = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by dsimp; rw [hx]; simp)
    have hl0 : (∫ x in ball (0 : Euclid3) 1, ⟪u x, classicalCurlVec3C Φ₀ x⟫_ℂ) = 0 := by
      simp [hc0]
    have hw_int : (∫ x in ball (0 : Euclid3) 1, ⟪w x, Φ₀ x⟫_ℂ) =
        -((volume (ball (0 : Euclid3) 1)).toReal : ℂ) := by
      have hw1 : (fun x : Euclid3 ↦ ⟪w x, Φ₀ x⟫_ℂ) = fun _ ↦ (-1 : ℂ) := by
        ext x; rw [hw_eq x, PiLp.inner_apply, Fin.sum_univ_three]; simp [Φ₀]
      rw [hw1, setIntegral_const, Measure.real, Complex.real_smul, mul_neg, mul_one]
    rw [hl0, zero_sub, hw_int, hbd0, neg_neg] at hid
    exact (Complex.ofReal_eq_zero.mp hid).not_gt (volume_ball3_toReal_pos 0 zero_lt_one)
  exact ⟨u, w, lam_tr, hu_ne, hlam_ne, htr⟩

/-- Negative witness for `HasTangentialTraceOn` on $B(0, 1) \subset \mathbb{R}^3$: $(0, 0)$ does
not have tangential trace $e_0$. -/
theorem not_hasTangentialTraceOn_zero_const_ball3 :
    ¬ HasTangentialTraceOn (ball (0 : Euclid3) 1)
      (ballGaussGreenBundle3 0 1).boundaryMeasure 0 0
      (fun _ ↦ EuclideanSpace.single 0 1) := by
  rintro ⟨_, _, _, _, htest⟩
  let Φ₀ : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
  have hid := htest Φ₀ contDiff_const
  have hin : (fun x : Euclid3 ↦ ⟪(EuclideanSpace.single 0 (1 : ℂ) : Vec3C), Φ₀ x⟫_ℂ) =
      fun _ ↦ (1 : ℂ) := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [Φ₀]
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_self, hin, setIntegral_const,
    Measure.real, Complex.real_smul, mul_one] at hid
  exact (Complex.ofReal_eq_zero.mp hid.symm).not_gt (ball3_boundaryMeasure_toReal_pos zero_lt_one)

/-- Positive witness for `MemH0CurlOn` on any nonempty open set $\Omega \subseteq \mathbb{R}^3$:
a compactly supported bump $u = (\chi, 0, 0)$ belongs to $\mathbf{H}_0(\mathrm{curl}, \Omega)$
with non-vanishing curl. -/
theorem exists_not_ae_zero_memH0CurlOn {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u w : Euclid3 → Vec3C,
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧
      ¬ (w =ᵐ[volume.restrict Ω] 0) ∧
      MemH0CurlOn Ω u w := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  rcases isSmoothCompactSupportedOn_iff.mp hχ with ⟨hχ_cs, hχ_cd, hχ_sub⟩
  let u : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1
  let w : Euclid3 → Vec3C := classicalCurlVec3C u
  have hu_test : IsSmoothCompactVec3TestOn Ω u := isSmoothCompactVec3TestOn_smul_single_zero hχ
  have hu_lp := memLp_of_isSmoothCompactVec3TestOn hu_test
  have hw_lp := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hu_test
  have hu_ne : ¬ (u =ᵐ[volume.restrict Ω] 0) := fun hae ↦
    hχ_ne (hae.mono fun x hx ↦ by simpa [u] using congrArg (fun v : Vec3C ↦ (v 0).re) hx)
  have hw_1 (x : Euclid3) : (w x 1).re = partialDerivReal 2 χ x := by
    have hd : HasFDerivAt (fun y : Euclid3 ↦ (χ y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ_cd.differentiable (by simp) x).hasFDerivAt
    have hu0 : (fun y : Euclid3 ↦ u y 0) = fun y ↦ (χ y : ℂ) := by ext y; simp [u]
    have hu2 : (fun y : Euclid3 ↦ u y 2) = 0 := by ext y; simp [u]
    simp only [w, classicalCurlVec3C_apply_one, hu0, hu2]
    rw [partialDerivComplex_apply, hd.fderiv, partialDerivComplex_apply]
    simp [partialDerivReal_apply]
  have hw_ne : ¬ (w =ᵐ[volume.restrict Ω] 0) := fun hae ↦
    hd_ne 2 (hae.mono fun x hx ↦ by
      have h0 := congrArg (fun v : Vec3C ↦ (v 1).re) hx
      simpa [hw_1 x] using h0)
  refine ⟨u, w, hu_ne, hw_ne, hu_lp, hw_lp, fun Φ hΦ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hχ_cs.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  let R₁ : ℝ := max R 0 + 1
  have hR₁ : 0 < R₁ := by positivity
  have hsupp_in : tsupport χ ⊆ ball (0 : Euclid3) R₁ := fun x hx ↦ by
    have hb := mem_closedBall.mp (hR hx); rw [mem_ball]; linarith [le_max_left R 0]
  have hGG_B := isGaussGreenBoundaryDomain_ball3 0 hR₁
  have hu_cd : ContDiff ℝ ∞ u := contDiff_piLp' 2 fun j ↦
    contDiff_of_isSmoothCompactComplexTestOn ((isSmoothCompactVec3TestOn_iff.mp hu_test) j)
  have htr_B := hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball hGG_B hu_cd
  have hid_B := htr_B.2.2.2.2 Φ hΦ
  have hbd0 : ∫ x in frontier (ball (0 : Euclid3) R₁),
      ⟪crossVec3C (u x) (realToVec3C ((ballGaussGreenBundle3 0 R₁).outwardNormal x)),
        Φ x⟫_ℂ ∂(ballGaussGreenBundle3 0 R₁).boundaryMeasure = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [isOpen_ball.frontier_eq] at hx
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hsupp_in hm)
    simp [u, hχ0]
  rw [hbd0] at hid_B
  have hB_eq := sub_eq_zero.mp hid_B
  have hw_out {S : Set Euclid3} (hsub : tsupport χ ⊆ S) {x : Euclid3} (hx : x ∉ S) :
      w x = 0 := by
    have hz : χ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        fun hm ↦ hx (hsub hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hpz (i k : Fin 3) : partialDerivComplex i (fun y ↦ u y k) x = 0 := by
      have hzu : (fun y ↦ u y k) =ᶠ[𝓝 x] 0 := hz.mono fun y hy ↦ by simp [u, hy]
      rw [partialDerivComplex_apply, hzu.fderiv_eq]; simp
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hpz, sub_self, PiLp.zero_apply]
  have heq_int1 : (∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) =
      ∫ x in ball (0 : Euclid3) R₁, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ_sub hm)]).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp_in hm)]).symm
  have heq_int2 : (∫ x in Ω, ⟪w x, Φ x⟫_ℂ) = ∫ x in ball (0 : Euclid3) R₁, ⟪w x, Φ x⟫_ℂ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hw_out hχ_sub hx]).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hw_out hsupp_in hx]).symm
  rw [heq_int1, heq_int2, hB_eq]

/-- Negative witness for `MemH0CurlOn` on any nonempty open set $\Omega \subseteq \mathbb{R}^3$. -/
theorem not_memH0CurlOn_zero_const_e0 {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ MemH0CurlOn Ω 0 (fun _ ↦ EuclideanSpace.single 0 1) :=
  fun h ↦ not_hasWeakCurlOn_zero_const_e0 hΩ hne (h.hasTangentialTraceOn_zero 0).2.2.1

end TraceWitnesses

section ComplexBoundarySlobodeckij

open Set
open scoped ENNReal

/-- Complex scalar boundary Slobodeckij membership $g \in H^s(\partial\Omega; \mathbb{C})$
defined componentwise on real and imaginary parts via `MemBoundarySlobodeckij s 2 Ω`. -/
def MemComplexBoundarySlobodeckijScalar (s : ℝ) (Ω : Set Euclid3) (g : Euclid3 → ℂ) : Prop :=
  MemBoundarySlobodeckij s 2 Ω (fun x ↦ (g x).re) ∧
    MemBoundarySlobodeckij s 2 Ω (fun x ↦ (g x).im)

/-- Real-and-imaginary characterization of `MemComplexBoundarySlobodeckijScalar`. -/
@[simp, grind =] lemma memComplexBoundarySlobodeckijScalar_iff {s : ℝ} {Ω : Set Euclid3}
    {g : Euclid3 → ℂ} :
    MemComplexBoundarySlobodeckijScalar s Ω g ↔
      MemBoundarySlobodeckij s 2 Ω (fun x ↦ (g x).re) ∧
        MemBoundarySlobodeckij s 2 Ω (fun x ↦ (g x).im) := Iff.rfl

/-- Complex scalar boundary Slobodeckij norm $\|g\|_{H^s(\partial\Omega)}$ combining real and
imaginary `boundarySlobodeckijNorm` components in $\ell^2$. -/
noncomputable def complexBoundarySlobodeckijScalarNorm (s : ℝ) (Ω : Set Euclid3)
    (g : Euclid3 → ℂ) : ℝ :=
  Real.sqrt (boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).re) ^ 2 +
    boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).im) ^ 2)

/-- Function-level unfolding of `complexBoundarySlobodeckijScalarNorm`. -/
lemma complexBoundarySlobodeckijScalarNorm_def (s : ℝ) (Ω : Set Euclid3) :
    complexBoundarySlobodeckijScalarNorm s Ω = fun g ↦ Real.sqrt
      (boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).re) ^ 2 +
        boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).im) ^ 2) := rfl

/-- Pointwise evaluation of `complexBoundarySlobodeckijScalarNorm`. -/
@[grind =] lemma complexBoundarySlobodeckijScalarNorm_apply (s : ℝ) (Ω : Set Euclid3)
    (g : Euclid3 → ℂ) :
    complexBoundarySlobodeckijScalarNorm s Ω g = Real.sqrt
      (boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).re) ^ 2 +
        boundarySlobodeckijNorm s 2 Ω (fun x ↦ (g x).im) ^ 2) := rfl

/-- Nonnegativity of `complexBoundarySlobodeckijScalarNorm`. -/
lemma complexBoundarySlobodeckijScalarNorm_nonneg (s : ℝ) (Ω : Set Euclid3) (g : Euclid3 → ℂ) :
    0 ≤ complexBoundarySlobodeckijScalarNorm s Ω g := Real.sqrt_nonneg _

/-- Vanishing of `complexBoundarySlobodeckijScalarNorm` on $0$. -/
@[simp] theorem complexBoundarySlobodeckijScalarNorm_zero (s : ℝ) (Ω : Set Euclid3) :
    complexBoundarySlobodeckijScalarNorm s Ω 0 = 0 := by
  rw [complexBoundarySlobodeckijScalarNorm_apply]
  have hre : (fun x : Euclid3 ↦ ((0 : Euclid3 → ℂ) x).re) = fun _ ↦ 0 := rfl
  have him : (fun x : Euclid3 ↦ ((0 : Euclid3 → ℂ) x).im) = fun _ ↦ 0 := rfl
  rw [hre, him, boundarySlobodeckijNorm_two_zero]
  simp

/-- Invariance of `complexBoundarySlobodeckijScalarNorm` under negation. -/
@[simp] theorem complexBoundarySlobodeckijScalarNorm_neg (s : ℝ) (Ω : Set Euclid3)
    (g : Euclid3 → ℂ) :
    complexBoundarySlobodeckijScalarNorm s Ω (-g) =
      complexBoundarySlobodeckijScalarNorm s Ω g := by
  have hre : (fun x ↦ ((-g) x).re) = -(fun x ↦ (g x).re) := funext fun x ↦ Complex.neg_re (g x)
  have him : (fun x ↦ ((-g) x).im) = -(fun x ↦ (g x).im) := funext fun x ↦ Complex.neg_im (g x)
  rw [complexBoundarySlobodeckijScalarNorm_apply, complexBoundarySlobodeckijScalarNorm_apply,
    hre, him, boundarySlobodeckijNorm_two_neg, boundarySlobodeckijNorm_two_neg]

private lemma memBoundarySlobodeckij_zero_two (s : ℝ) (Ω : Set Euclid3) :
    MemBoundarySlobodeckij s 2 Ω 0 := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff, gagliardoSeminorm_zero 2 s zero_lt_two]
  exact ⟨MemLp.zero, ENNReal.zero_lt_top⟩

private lemma memBoundarySlobodeckij_neg_two {s : ℝ} {Ω : Set Euclid3} {u : Euclid3 → ℝ}
    (hu : MemBoundarySlobodeckij s 2 Ω u) : MemBoundarySlobodeckij s 2 Ω (-u) := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff] at hu ⊢
  rw [gagliardoSeminorm_neg]
  exact ⟨hu.1.neg, hu.2⟩

private lemma memBoundarySlobodeckij_add_two {s : ℝ} {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (hu : MemBoundarySlobodeckij s 2 Ω u) (hv : MemBoundarySlobodeckij s 2 Ω v) :
    MemBoundarySlobodeckij s 2 Ω (u + v) := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, ?_⟩
  exact (gagliardoSeminorm_two_add_le 2 s univ (frontierSurfaceMeasure Ω)
    hu.1.aemeasurable hv.1.aemeasurable).trans_lt (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)

private lemma sqrt_add_sq_add_le {a₁ b₁ a₂ b₂ c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a₁ + a₂) (hdb : d ≤ b₁ + b₂) :
    Real.sqrt (c ^ 2 + d ^ 2) ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have hnorm (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  refine (Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ hc hca 2) (pow_le_pow_left₀ hd hdb 2))).trans ?_
  have hadd : (⟨a₁ + a₂, b₁ + b₂⟩ : ℂ) = ⟨a₁, b₁⟩ + ⟨a₂, b₂⟩ := Complex.ext (by simp) (by simp)
  simpa only [hnorm, hadd] using norm_add_le (⟨a₁, b₁⟩ : ℂ) ⟨a₂, b₂⟩

/-- The identically zero function belongs to $H^s(\partial\Omega; \mathbb{C})$. -/
theorem memComplexBoundarySlobodeckijScalar_zero (s : ℝ) (Ω : Set Euclid3) :
    MemComplexBoundarySlobodeckijScalar s Ω 0 :=
  ⟨memBoundarySlobodeckij_zero_two s Ω, memBoundarySlobodeckij_zero_two s Ω⟩

/-- Closure of `MemComplexBoundarySlobodeckijScalar` under negation. -/
theorem MemComplexBoundarySlobodeckijScalar.neg {s : ℝ} {Ω : Set Euclid3} {g : Euclid3 → ℂ}
    (hg : MemComplexBoundarySlobodeckijScalar s Ω g) :
    MemComplexBoundarySlobodeckijScalar s Ω (-g) := by
  have hre : (fun x ↦ ((-g) x).re) = -(fun x ↦ (g x).re) := funext fun x ↦ Complex.neg_re (g x)
  have him : (fun x ↦ ((-g) x).im) = -(fun x ↦ (g x).im) := funext fun x ↦ Complex.neg_im (g x)
  rw [memComplexBoundarySlobodeckijScalar_iff, hre, him]
  exact ⟨memBoundarySlobodeckij_neg_two hg.1, memBoundarySlobodeckij_neg_two hg.2⟩

/-- Closure of `MemComplexBoundarySlobodeckijScalar` under pointwise addition. -/
theorem MemComplexBoundarySlobodeckijScalar.add {s : ℝ} {Ω : Set Euclid3} {g₁ g₂ : Euclid3 → ℂ}
    (h₁ : MemComplexBoundarySlobodeckijScalar s Ω g₁)
    (h₂ : MemComplexBoundarySlobodeckijScalar s Ω g₂) :
    MemComplexBoundarySlobodeckijScalar s Ω (g₁ + g₂) := by
  have hre : (fun x ↦ ((g₁ + g₂) x).re) = (fun x ↦ (g₁ x).re) + (fun x ↦ (g₂ x).re) :=
    funext fun x ↦ Complex.add_re (g₁ x) (g₂ x)
  have him : (fun x ↦ ((g₁ + g₂) x).im) = (fun x ↦ (g₁ x).im) + (fun x ↦ (g₂ x).im) :=
    funext fun x ↦ Complex.add_im (g₁ x) (g₂ x)
  rw [memComplexBoundarySlobodeckijScalar_iff, hre, him]
  exact ⟨memBoundarySlobodeckij_add_two h₁.1 h₂.1, memBoundarySlobodeckij_add_two h₁.2 h₂.2⟩

/-- Closure of `MemComplexBoundarySlobodeckijScalar` under pointwise subtraction. -/
theorem MemComplexBoundarySlobodeckijScalar.sub {s : ℝ} {Ω : Set Euclid3} {g₁ g₂ : Euclid3 → ℂ}
    (h₁ : MemComplexBoundarySlobodeckijScalar s Ω g₁)
    (h₂ : MemComplexBoundarySlobodeckijScalar s Ω g₂) :
    MemComplexBoundarySlobodeckijScalar s Ω (g₁ - g₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Minkowski triangle inequality for `complexBoundarySlobodeckijScalarNorm` under addition. -/
theorem complexBoundarySlobodeckijScalarNorm_add_le {s : ℝ} {Ω : Set Euclid3}
    {g₁ g₂ : Euclid3 → ℂ} (h₁ : MemComplexBoundarySlobodeckijScalar s Ω g₁)
    (h₂ : MemComplexBoundarySlobodeckijScalar s Ω g₂) :
    complexBoundarySlobodeckijScalarNorm s Ω (g₁ + g₂) ≤
      complexBoundarySlobodeckijScalarNorm s Ω g₁ +
        complexBoundarySlobodeckijScalarNorm s Ω g₂ := by
  have hre : (fun x ↦ ((g₁ + g₂) x).re) = (fun x ↦ (g₁ x).re) + (fun x ↦ (g₂ x).re) :=
    funext fun x ↦ Complex.add_re (g₁ x) (g₂ x)
  have him : (fun x ↦ ((g₁ + g₂) x).im) = (fun x ↦ (g₁ x).im) + (fun x ↦ (g₂ x).im) :=
    funext fun x ↦ Complex.add_im (g₁ x) (g₂ x)
  rw [complexBoundarySlobodeckijScalarNorm_apply, complexBoundarySlobodeckijScalarNorm_apply,
    complexBoundarySlobodeckijScalarNorm_apply, hre, him]
  exact sqrt_add_sq_add_le (boundarySlobodeckijNorm_nonneg _ _ _ _)
    (boundarySlobodeckijNorm_nonneg _ _ _ _)
    (boundarySlobodeckijNorm_two_add_le h₁.1 h₂.1)
    (boundarySlobodeckijNorm_two_add_le h₁.2 h₂.2)

/-- Minkowski triangle inequality for `complexBoundarySlobodeckijScalarNorm` under subtraction. -/
theorem complexBoundarySlobodeckijScalarNorm_sub_le {s : ℝ} {Ω : Set Euclid3}
    {g₁ g₂ : Euclid3 → ℂ} (h₁ : MemComplexBoundarySlobodeckijScalar s Ω g₁)
    (h₂ : MemComplexBoundarySlobodeckijScalar s Ω g₂) :
    complexBoundarySlobodeckijScalarNorm s Ω (g₁ - g₂) ≤
      complexBoundarySlobodeckijScalarNorm s Ω g₁ +
        complexBoundarySlobodeckijScalarNorm s Ω g₂ := by
  rw [sub_eq_add_neg]
  simpa only [complexBoundarySlobodeckijScalarNorm_neg] using
    complexBoundarySlobodeckijScalarNorm_add_le h₁ h₂.neg

/-- Complex $3$-vector boundary Slobodeckij membership $g \in \mathbf{H}^s(\partial\Omega;
\mathbb{C}^3)$, defined coordinatewise via `MemComplexBoundarySlobodeckijScalar`. -/
def MemComplexBoundarySlobodeckijVec (s : ℝ) (Ω : Set Euclid3) (g : Euclid3 → Vec3C) : Prop :=
  ∀ j : Fin 3, MemComplexBoundarySlobodeckijScalar s Ω (fun x ↦ g x j)

/-- Coordinatewise characterization of `MemComplexBoundarySlobodeckijVec`. -/
@[simp, grind =] lemma memComplexBoundarySlobodeckijVec_iff {s : ℝ} {Ω : Set Euclid3}
    {g : Euclid3 → Vec3C} :
    MemComplexBoundarySlobodeckijVec s Ω g ↔
      ∀ j : Fin 3, MemComplexBoundarySlobodeckijScalar s Ω (fun x ↦ g x j) := Iff.rfl

/-- Complex $3$-vector boundary Slobodeckij norm
$\|g\|_{\mathbf{H}^s(\partial\Omega)} = (\sum_{j=0}^2 \|g_j\|_{H^s(\partial\Omega)}^2)^{1/2}$. -/
noncomputable def complexBoundarySlobodeckijVecNorm (s : ℝ) (Ω : Set Euclid3)
    (g : Euclid3 → Vec3C) : ℝ :=
  Real.sqrt (∑ j : Fin 3, complexBoundarySlobodeckijScalarNorm s Ω (fun x ↦ g x j) ^ 2)

/-- Function-level unfolding of `complexBoundarySlobodeckijVecNorm`. -/
lemma complexBoundarySlobodeckijVecNorm_def (s : ℝ) (Ω : Set Euclid3) :
    complexBoundarySlobodeckijVecNorm s Ω = fun g ↦ Real.sqrt
      (∑ j : Fin 3, complexBoundarySlobodeckijScalarNorm s Ω (fun x ↦ g x j) ^ 2) := rfl

/-- Pointwise evaluation of `complexBoundarySlobodeckijVecNorm`. -/
@[grind =] lemma complexBoundarySlobodeckijVecNorm_apply (s : ℝ) (Ω : Set Euclid3)
    (g : Euclid3 → Vec3C) :
    complexBoundarySlobodeckijVecNorm s Ω g = Real.sqrt
      (∑ j : Fin 3, complexBoundarySlobodeckijScalarNorm s Ω (fun x ↦ g x j) ^ 2) := rfl

/-- Nonnegativity of `complexBoundarySlobodeckijVecNorm`. -/
lemma complexBoundarySlobodeckijVecNorm_nonneg (s : ℝ) (Ω : Set Euclid3) (g : Euclid3 → Vec3C) :
    0 ≤ complexBoundarySlobodeckijVecNorm s Ω g := Real.sqrt_nonneg _

/-- Positive witness for `MemComplexBoundarySlobodeckijScalar` on any nonempty bounded Lipschitz
domain $\Omega \subset \mathbb{R}^3$. -/
theorem exists_not_ae_zero_memComplexBoundarySlobodeckijScalar {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty) (s : ℝ) :
    ∃ g : Euclid3 → ℂ,
      ¬ (g =ᵐ[frontierSurfaceMeasure Ω] 0) ∧
      MemComplexBoundarySlobodeckijScalar s Ω g := by
  obtain ⟨u, hu_ne, hu⟩ :=
    exists_not_ae_zero_memBoundarySlobodeckij_of_isBoundedLipschitzDomain hΩ hne s
  refine ⟨fun x ↦ (u x : ℂ),
    fun hae ↦ hu_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    ⟨by simpa using hu, by simp⟩⟩

/-- Negative witness for `MemComplexBoundarySlobodeckijScalar`: the constant function $1$ does not
belong to $H^s(\partial\mathbb{R}^3_+; \mathbb{C})$. -/
theorem not_memComplexBoundarySlobodeckijScalar_const_one_upperHalfSpace (s : ℝ) :
    ¬ MemComplexBoundarySlobodeckijScalar s (euclideanUpperHalfSpace 3) (fun _ ↦ 1) := by
  rintro ⟨hre, -⟩
  exact not_memBoundarySlobodeckij_const_one_upperHalfSpace s zero_lt_two (by simpa using hre)

/-- Positive witness for `MemComplexBoundarySlobodeckijVec` on any nonempty bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$. -/
theorem exists_not_ae_zero_memComplexBoundarySlobodeckijVec {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty) (s : ℝ) :
    ∃ g : Euclid3 → Vec3C,
      ¬ (g =ᵐ[frontierSurfaceMeasure Ω] 0) ∧
      MemComplexBoundarySlobodeckijVec s Ω g := by
  obtain ⟨g₀, hg₀_ne, hg₀⟩ := exists_not_ae_zero_memComplexBoundarySlobodeckijScalar hΩ hne s
  refine ⟨fun x ↦ g₀ x • EuclideanSpace.single 0 1,
    fun hae ↦ hg₀_ne (hae.mono fun x hx ↦ by
      simpa [PiLp.single_apply] using congrArg (fun v : Vec3C ↦ v 0) hx),
    fun j ↦ ?_⟩
  fin_cases j
  · simpa [PiLp.single_apply] using hg₀
  · simp
  · simp

/-- Negative witness for `MemComplexBoundarySlobodeckijVec` on $\mathbb{R}^3_+$. -/
theorem not_memComplexBoundarySlobodeckijVec_const_e0_upperHalfSpace (s : ℝ) :
    ¬ MemComplexBoundarySlobodeckijVec s (euclideanUpperHalfSpace 3)
      (fun _ ↦ EuclideanSpace.single 0 1) :=
  fun h ↦ not_memComplexBoundarySlobodeckijScalar_const_one_upperHalfSpace s
    (by simpa [PiLp.single_apply] using h 0)

end ComplexBoundarySlobodeckij

section BoundaryH3Half

open Filter Metric Set
open scoped Topology

/-- Continuous-lifting boundary space $\mathbf{H}^{3/2}(\partial\Omega; \mathbb{C}^3)$:
$g : \mathbb{R}^3 \to \mathbb{C}^3$ admits a field $u_g \in C^0(\overline{\Omega}; \mathbb{C}^3)$
with a $2$-jet $U_g$ on $\Omega$ matching $g$ pointwise on $\partial\Omega$. -/
def MemBoundaryH3HalfVec (Ω : Set Euclid3) (g : Euclid3 → Vec3C) : Prop :=
  ∃ (u_g : Euclid3 → Vec3C) (U_g : multiIndicesLe 3 2 → Euclid3 → Vec3C),
    ContinuousOn u_g (closure Ω) ∧ HasComplexSobolevJetVecOn Ω 2 u_g U_g ∧
    EqOn u_g g (frontier Ω)

/-- Unfolding characterization of `MemBoundaryH3HalfVec`. -/
@[simp, grind =] lemma memBoundaryH3HalfVec_iff {Ω : Set Euclid3} {g : Euclid3 → Vec3C} :
    MemBoundaryH3HalfVec Ω g ↔
      ∃ (u_g : Euclid3 → Vec3C) (U_g : multiIndicesLe 3 2 → Euclid3 → Vec3C),
        ContinuousOn u_g (closure Ω) ∧ HasComplexSobolevJetVecOn Ω 2 u_g U_g ∧
        EqOn u_g g (frontier Ω) := Iff.rfl

/-- Quotient lifting norm $\|g\|_{\mathbf{H}^{3/2}(\partial\Omega)} = \inf\{\|U_g\|_{H^2(\Omega)} :
u_g \in C^0(\overline{\Omega}) \cap \mathbf{H}^2(\Omega),\, u_g|_{\partial\Omega} =
g|_{\partial\Omega}\}$ (defaulting to $0$ when no lifting exists). -/
noncomputable def boundaryH3HalfVecNorm (Ω : Set Euclid3) (g : Euclid3 → Vec3C) : ℝ :=
  sInf {r : ℝ | ∃ (u_g : Euclid3 → Vec3C) (U_g : multiIndicesLe 3 2 → Euclid3 → Vec3C),
    ContinuousOn u_g (closure Ω) ∧ HasComplexSobolevJetVecOn Ω 2 u_g U_g ∧
    EqOn u_g g (frontier Ω) ∧ r = sobolevHmNormOn Ω 2 U_g}

/-- Function-level unfolding of `boundaryH3HalfVecNorm`. -/
lemma boundaryH3HalfVecNorm_def (Ω : Set Euclid3) :
    boundaryH3HalfVecNorm Ω = fun g ↦ sInf {r : ℝ | ∃ u_g U_g, ContinuousOn u_g (closure Ω) ∧
      HasComplexSobolevJetVecOn Ω 2 u_g U_g ∧ EqOn u_g g (frontier Ω) ∧
      r = sobolevHmNormOn Ω 2 U_g} := rfl

/-- Pointwise evaluation of `boundaryH3HalfVecNorm`. -/
@[grind =] lemma boundaryH3HalfVecNorm_apply (Ω : Set Euclid3) (g : Euclid3 → Vec3C) :
    boundaryH3HalfVecNorm Ω g = sInf {r : ℝ | ∃ u_g U_g, ContinuousOn u_g (closure Ω) ∧
      HasComplexSobolevJetVecOn Ω 2 u_g U_g ∧ EqOn u_g g (frontier Ω) ∧
      r = sobolevHmNormOn Ω 2 U_g} := rfl

/-- Nonnegativity of `boundaryH3HalfVecNorm`. -/
lemma boundaryH3HalfVecNorm_nonneg (Ω : Set Euclid3) (g : Euclid3 → Vec3C) :
    0 ≤ boundaryH3HalfVecNorm Ω g :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ sobolevHmNormOn_nonneg _ _ _

/-- Positive witness for `MemBoundaryH3HalfVec`: the constant field $e_0$ belongs to
$\mathbf{H}^{3/2}(\partial B(0, 1); \mathbb{C}^3)$. -/
theorem memBoundaryH3HalfVec_const_e0_ball :
    MemBoundaryH3HalfVec (ball (0 : Euclid3) 1) (fun _ ↦ EuclideanSpace.single 0 1) := by
  let g₀ : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
  let U₀ : multiIndicesLe 3 2 → Euclid3 → Vec3C :=
    fun α _ ↦ if α.val = 0 then EuclideanSpace.single 0 1 else 0
  have : IsFiniteMeasure (volume.restrict (ball (0 : Euclid3) 1)) :=
    isFiniteMeasure_restrict_of_isBounded isBounded_ball
  refine ⟨g₀, U₀, continuousOn_const, ?_, fun _ _ ↦ rfl⟩
  rw [hasComplexSobolevJetVecOn_iff]
  refine ⟨fun α j ↦ ?_, fun α ↦ ?_, EventuallyEq.of_eq (funext fun _ ↦ by simp [U₀, g₀])⟩
  · have hre_g : (fun x ↦ (g₀ x j).re) = fun _ ↦ (g₀ 0 j).re := rfl
    have him_g : (fun x ↦ (g₀ x j).im) = fun _ ↦ (g₀ 0 j).im := rfl
    by_cases hα : α.val = 0
    · simp only [U₀, hα, ↓reduceIte, hasComplexMultiIndexWeakDeriv_iff, hre_g, him_g]
      exact ⟨hasMultiIndexWeakDeriv_zero_index (locallyIntegrableOn_const _),
        hasMultiIndexWeakDeriv_zero_index (locallyIntegrableOn_const _)⟩
    · have hre_z : (fun x : Euclid3 ↦ (U₀ α x j).re) = fun _ ↦ 0 := by ext x; simp [U₀, hα]
      have him_z : (fun x : Euclid3 ↦ (U₀ α x j).im) = fun _ ↦ 0 := by ext x; simp [U₀, hα]
      rw [hasComplexMultiIndexWeakDeriv_iff, hre_z, him_z, hre_g, him_g]
      exact ⟨hasMultiIndexWeakDeriv_const_zero_of_ne hα _,
        hasMultiIndexWeakDeriv_const_zero_of_ne hα _⟩
  · by_cases hα : α.val = 0 <;> simp [U₀, hα, memLp_const]

/-- Non-degeneracy of continuous $\mathbf{H}^2(B(0, 1))$ liftings of $e_0$: every continuous
$2$-jet lifting $e_0$ on $S^2$ has strictly positive $H^2(B(0, 1))$ norm. -/
theorem sobolevHmNormOn_pos_of_eqOn_const_e0_ball {u : Euclid3 → Vec3C}
    {U : multiIndicesLe 3 2 → Euclid3 → Vec3C}
    (hu : ContinuousOn u (closure (ball (0 : Euclid3) 1)))
    (hjet : HasComplexSobolevJetVecOn (ball (0 : Euclid3) 1) 2 u U)
    (hfr : EqOn u (fun _ ↦ EuclideanSpace.single 0 1) (frontier (ball (0 : Euclid3) 1))) :
    0 < sobolevHmNormOn (ball (0 : Euclid3) 1) 2 U := by
  rcases hasComplexSobolevJetVecOn_iff.mp hjet with ⟨_, hmem, hae_u⟩
  have h0_pos : 0 < lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict (ball (0 : Euclid3) 1)) := by
    by_contra hle; push Not at hle
    have h0_eq : lpNorm (U ⟨0, by simp⟩) 2 (volume.restrict (ball (0 : Euclid3) 1)) = 0 :=
      le_antisymm hle lpNorm_nonneg
    have hm0 := hmem ⟨0, by simp⟩
    have htoLp0 : hm0.toLp (U ⟨0, by simp⟩) = 0 := by
      rw [← norm_eq_zero, Lp.norm_toLp, toReal_eLpNorm]
      exact h0_eq
    have hae0 : U ⟨0, by simp⟩ =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0 :=
      hm0.coeFn_toLp.symm.trans
        (htoLp0 ▸ Lp.coeFn_zero Vec3C 2 (volume.restrict (ball (0 : Euclid3) 1)))
    have heq_open := Measure.eqOn_open_of_ae_eq (hae_u.symm.trans hae0) isOpen_ball
      (hu.mono subset_closure) continuousOn_const
    let p : Euclid3 := EuclideanSpace.single 0 1
    have hp_fr : p ∈ frontier (ball (0 : Euclid3) 1) := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]
      simp [p, PiLp.norm_single]
    let γ : ℕ → Euclid3 := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • p
    have hγ_mem (n : ℕ) : γ n ∈ ball (0 : Euclid3) 1 := by
      have hn : 0 < 1 - 1 / ((n : ℝ) + 2) :=
        sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hn,
        show ‖p‖ = 1 by simp [p, PiLp.norm_single], mul_one]
      linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hγ_tend : Tendsto γ atTop (𝓝 p) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      simpa [γ, one_smul] using ht.smul_const p
    have hu_tend : Tendsto (u ∘ γ) atTop (𝓝 (u p)) :=
      (hu.continuousWithinAt (frontier_subset_closure hp_fr)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
          (Eventually.of_forall fun n ↦ subset_closure (hγ_mem n)))
    rw [show u ∘ γ = fun _ ↦ 0 from funext fun n ↦ heq_open (hγ_mem n)] at hu_tend
    have hup0 : u p = 0 := tendsto_nhds_unique hu_tend tendsto_const_nhds
    have h01 := congrArg (fun v : Vec3C ↦ v 0) ((hfr hp_fr).symm.trans hup0)
    simp at h01
  let α₀ : multiIndicesLe 3 2 := ⟨0, by simp⟩
  rw [sobolevHmNormOn_apply, Real.sqrt_pos, sobolevHmNormSqOn_apply]
  exact lt_of_lt_of_le (sq_pos_of_pos h0_pos)
    (Finset.single_le_sum (f := fun α : multiIndicesLe 3 2 ↦
      lpNorm (U α) 2 (volume.restrict (ball (0 : Euclid3) 1)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α₀))

/-- Negative witness for `MemBoundaryH3HalfVec`: the discontinuous hemisphere step field
$\mathbf{1}_{\{x_0 > 0\}} e_0$ on $S^2 = \partial B(0, 1)$ admits no continuous lifting on
$\overline{B(0, 1)}$. -/
theorem not_memBoundaryH3HalfVec_step_ball :
    ¬ MemBoundaryH3HalfVec (ball (0 : Euclid3) 1)
      (fun x ↦ if 0 < x 0 then EuclideanSpace.single 0 1 else 0) := by
  rintro ⟨u_g, _, hu_cont, _, hfr⟩
  let p₀ : Euclid3 := EuclideanSpace.single 1 1
  have hp₀_fr : p₀ ∈ frontier (ball (0 : Euclid3) 1) := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]
    simp [p₀, PiLp.norm_single]
  let γ : ℕ → Euclid3 := fun n ↦
    let θ := 1 / ((n : ℝ) + 2)
    WithLp.toLp 2 ![θ, Real.sqrt (1 - θ ^ 2), 0]
  have hγ_fr (n : ℕ) : γ n ∈ frontier (ball (0 : Euclid3) 1) := by
    let θ : ℝ := 1 / ((n : ℝ) + 2)
    have hθ_le : θ ^ 2 ≤ 1 := by
      have hlt1 : θ < 1 :=
        div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [show 0 < θ by positivity]
    rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [show γ n 0 = θ from rfl, show γ n 1 = Real.sqrt (1 - θ ^ 2) from rfl,
      show γ n 2 = 0 from rfl, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, Real.sq_sqrt (by linarith)]
    ring
  have hγ_pos (n : ℕ) : 0 < γ n 0 := by dsimp [γ]; positivity
  have hγ_tend : Tendsto γ atTop (𝓝 p₀) := by
    have hθ_t : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq_t : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (1 / ((n : ℝ) + 2)) ^ 2)) atTop (𝓝 1) := by
      have hc := (Real.continuous_sqrt.tendsto (1 - (0 : ℝ) ^ 2)).comp
        (tendsto_const_nhds.sub (hθ_t.pow 2))
      simpa only [Function.comp_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] using hc
    have hpi : Tendsto (fun n : ℕ ↦ (γ n).ofLp) atTop (𝓝 p₀.ofLp) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        · simpa [γ, p₀] using hθ_t
        · simpa [γ, p₀] using hsq_t
        · simp [γ, p₀]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hpi
  have hu_tend : Tendsto (u_g ∘ γ) atTop (𝓝 (u_g p₀)) :=
    (hu_cont.continuousWithinAt (frontier_subset_closure hp₀_fr)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
        (Eventually.of_forall fun n ↦ frontier_subset_closure (hγ_fr n)))
  rw [show u_g ∘ γ = fun _ ↦ EuclideanSpace.single 0 1 from
    funext fun n ↦ by simpa [hγ_pos n] using hfr (hγ_fr n)] at hu_tend
  have h1 : u_g p₀ = EuclideanSpace.single 0 1 := tendsto_nhds_unique hu_tend tendsto_const_nhds
  have h0 : u_g p₀ = 0 := by simpa [p₀] using hfr hp₀_fr
  have h01 := congrArg (fun v : Vec3C ↦ v 0) (h1.symm.trans h0)
  simp at h01

end BoundaryH3Half

end MeasureTheory
