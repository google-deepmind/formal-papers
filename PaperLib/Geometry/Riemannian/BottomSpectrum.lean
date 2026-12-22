/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import PaperLib.Geometry.Riemannian.WarpedLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bottom of the $L^2$-Spectrum, Barta's Theorem, and Bundle-Section Rayleigh Bounds

Variational theory of the bottom of the $L^2$-spectrum $\lambda_1(M, g)$ of the Laplace–Beltrami
operator on a smooth boundaryless Riemannian manifold $(M, g)$:

1. **Bottom of the $L^2$-spectrum and Rayleigh characterization** (`bottomSpectrum`):
   defined as `dirichletEigenvalue I (⊤ : Opens M) 0`, with nonnegativity, domain monotonicity
   `bottomSpectrum I M ≤ dirichletEigenvalue I Ω 0`, the unconditional smooth Rayleigh inequality,
   the greatest-lower-bound criterion, and the exact `sInf` Rayleigh-quotient characterization on
   nonempty manifolds.
2. **Picone identity and Barta's lower-bound theorem** (`picone_pointwise_identity`,
   `le_bottomSpectrum_of_laplaceBeltrami_le`): if a strictly positive $C^2$ function $v$ on a
   nonempty boundaryless Riemannian manifold satisfies $\Delta v \le -\lambda v$, then
   $\lambda \le \lambda_1(M, g)$.
3. **Smooth regularized bundle-section test functions** (`regularizedSectionNorm`):
   for any smooth section $\psi$ of a smooth Riemannian vector bundle with a metric-compatible
   connection $\nabla$, the regularized norm $u_\eta = \sqrt{\|\psi\|^2 + \eta^2} - \eta$
   ($\eta > 0$) is smooth with the same closed support as $\psi$, satisfies the exact pointwise
   gradient identity
   $(\|\psi\|^2 + \eta^2) \|\nabla u_\eta\|^2 = \sum_i \langle \nabla_{e_i} \psi, \psi \rangle^2$,
   and passes as $\eta \to 0^+$ via dominated convergence to the section Rayleigh inequality
   `bottomSpectrum_mul_integral_norm_sq_section_le`.
4. **Concrete non-vacuity and sharpness witnesses**: vanishing on compact manifolds
   (`bottomSpectrum_eq_zero_of_compactSpace`) and on the real line (`bottomSpectrum_real_eq_zero`),
   and the strictly positive Barta lower bound
   $m^2 / 4 \le \lambda_1(\mathbb{R} \times_{e^t} \mathbb{R}^m)$ on horospherical hyperbolic space
   (`bottomSpectrum_horosphericalWarpedMetric_ge`, specializing to $1 / 4 \le \lambda_1$ at
   $m = 1$).

## Main declarations

* `TauCeti.Manifold.bottomSpectrum`, `TauCeti.Manifold.bottomSpectrum_def`,
  `TauCeti.Manifold.bottomSpectrum_nonneg`,
  `TauCeti.Manifold.bottomSpectrum_le_dirichletEigenvalue`,
  `TauCeti.Manifold.bottomSpectrum_mul_integral_sq_le_integral_norm_sq_mgradient`,
  `TauCeti.Manifold.bottomSpectrum_le_rayleighQuotient`,
  `TauCeti.Manifold.bottomSpectrum_eq_sInf_rayleighQuotient`,
  `TauCeti.Manifold.le_bottomSpectrum_of_forall_smoothCompactSupport`.
* `TauCeti.Manifold.picone_pointwise_identity`,
  `TauCeti.Manifold.neg_integral_sq_div_mul_laplaceBeltrami_le`,
  `TauCeti.Manifold.le_bottomSpectrum_of_laplaceBeltrami_le`.
* `TauCeti.Manifold.regularizedSectionNorm`, `TauCeti.Manifold.regularizedSectionNorm_def`,
  `TauCeti.Manifold.contMDiff_regularizedSectionNorm`,
  `TauCeti.Manifold.hasCompactSupport_regularizedSectionNorm`,
  `TauCeti.Manifold.inner_mgradient_regularizedSectionNorm`,
  `TauCeti.Manifold.mul_norm_sq_mgradient_regularizedSectionNorm`,
  `TauCeti.Manifold.bottomSpectrum_mul_integral_norm_sq_section_le_of_frame`,
  `TauCeti.Manifold.bottomSpectrum_mul_integral_norm_sq_section_le`.
* `TauCeti.Manifold.bottomSpectrum_eq_zero_of_compactSpace`,
  `TauCeti.Manifold.bottomSpectrum_real_eq_zero`,
  `TauCeti.Manifold.bottomSpectrum_horosphericalWarpedMetric_ge`,
  `TauCeti.Manifold.bottomSpectrum_horosphericalWarpedMetric_one_ge`,
  `TauCeti.Manifold.bottomSpectrum_horosphericalWarpedMetric_one_pos`.

## References

* Jinmin Wang, Bo Zhu, *Sharp bottom spectrum and scalar curvature rigidity*, arXiv:2408.08245
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Section 1: Bottom of the $L^2$-Spectrum and Rayleigh Characterization -/

section BottomSpectrumDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The bottom of the $L^2$-spectrum $\lambda_1(M, g)$ of the Laplace–Beltrami operator on `(M, g)`,
defined as the principal variational Dirichlet eigenvalue `dirichletEigenvalue I ⊤ 0`. -/
def bottomSpectrum : ℝ := dirichletEigenvalue I (⊤ : Opens M) 0

lemma bottomSpectrum_def :
    bottomSpectrum I M = dirichletEigenvalue I (⊤ : Opens M) 0 := (rfl)

/-- The set of smooth compactly supported Rayleigh quotients is bounded below by `0`. -/
lemma rayleighQuotientSet_bddBelow :
    BddBelow {q : ℝ | ∃ u : C^∞⟮I, M; ℝ⟯, HasCompactSupport (u : M → ℝ) ∧ (∃ x, u x ≠ 0) ∧
      q = (∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) /
        ∫ x, u x ^ 2 ∂riemannianVolume I M} := by
  refine ⟨0, ?_⟩
  rintro q ⟨u, _, _, rfl⟩
  exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma courantFischerSet_zero_top_eq_rayleighSet :
    (dirichletBilinForm I (⊤ : Opens M)).courantFischerSet
        (massBilinForm I (⊤ : Opens M)) ⊤ 0 =
      {q : ℝ | ∃ u : C^∞⟮I, M; ℝ⟯, HasCompactSupport (u : M → ℝ) ∧ (∃ x, u x ≠ 0) ∧
        q = (∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) /
          ∫ x, u x ^ 2 ∂riemannianVolume I M} := by
  ext q
  simp only [LinearMap.BilinForm.mem_courantFischerSet_iff, zero_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨W, _, hFin, hDim, rfl⟩
    obtain ⟨v, hvW, hvne⟩ :=
      LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    have hspan_le : Submodule.span ℝ {v} ≤ W :=
      (Submodule.span_singleton_le_iff_mem v W).mpr hvW
    have hW_eq : W = Submodule.span ℝ {v} :=
      (Submodule.eq_of_le_of_finrank_eq hspan_le
        (by rw [finrank_span_singleton hvne, hDim])).symm
    have hne_pt : ∃ x, v.val x ≠ 0 := by
      by_contra! h0
      exact hvne (SmoothCompactSupport.ext h0)
    refine ⟨v.val, v.hasCompactSupport, hne_pt, ?_⟩
    rw [hW_eq, LinearMap.BilinForm.subspaceRayleighSup_span_singleton _ _ hvne,
      LinearMap.BilinForm.rayleighQuotient_def, dirichletBilinForm_apply, massBilinForm_apply]
    simp only [real_inner_self_eq_norm_sq, ← sq]
    rfl
  · rintro ⟨u, hu, ⟨x₀, hx₀⟩, rfl⟩
    let v : SmoothCompactSupport I (⊤ : Opens M) := SmoothCompactSupport.mk u hu (subset_univ _)
    have hvne : v ≠ 0 := fun hv ↦ hx₀ (by simpa [v] using congrArg (fun w ↦ w x₀) hv)
    refine ⟨Submodule.span ℝ {v}, le_top, inferInstance, finrank_span_singleton hvne, ?_⟩
    rw [LinearMap.BilinForm.subspaceRayleighSup_span_singleton _ _ hvne,
      LinearMap.BilinForm.rayleighQuotient_def, dirichletBilinForm_apply, massBilinForm_apply]
    simp only [real_inner_self_eq_norm_sq, ← sq, v, SmoothCompactSupport.coe_mk]

end BottomSpectrumDef

section BottomSpectrumRayleigh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Every nonempty open subset `Ω ⊆ M` supports a nonzero element of `SmoothCompactSupport I Ω`. -/
lemma exists_nonzero_smoothCompactSupport_of_nonempty {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    ∃ u : SmoothCompactSupport I Ω, u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, -, hf_sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (Ω.isOpen.mem_nhds hx₀)
  let g : C^∞⟮I, M; ℝ⟯ := ⟨f, f.contMDiff⟩
  let u : SmoothCompactSupport I Ω := SmoothCompactSupport.mk g f.hasCompactSupport hf_sub
  refine ⟨u, fun h0 ↦ one_ne_zero (α := ℝ) ?_⟩
  have hx : u x₀ = 0 := by simpa using congrArg (fun w : SmoothCompactSupport I Ω ↦ w x₀) h0
  have hgx : u x₀ = f x₀ :=
    congrFun (SmoothCompactSupport.coe_mk (I := I) (Ω := Ω) g f.hasCompactSupport hf_sub) x₀
  exact f.eq_one.symm.trans (hgx.symm.trans hx)

section WithLindelof

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty open subset `Ω ⊆ M`, the 0-th smooth Courant–Fischer set is nonempty. -/
lemma courantFischerSet_zero_nonempty_of_nonempty {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ 0).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_smoothCompactSupport_of_nonempty (I := I) hne
  exact ⟨_, Submodule.span ℝ {u₀}, ⟨le_top, inferInstance, finrank_span_singleton hu₀⟩, rfl⟩

/-- On a nonempty smooth Riemannian manifold, the set of smooth compactly supported
Rayleigh quotients is nonempty. -/
lemma rayleighQuotientSet_nonempty [Nonempty M] :
    {q : ℝ | ∃ u : C^∞⟮I, M; ℝ⟯, HasCompactSupport (u : M → ℝ) ∧ (∃ x, u x ≠ 0) ∧
      q = (∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) /
        ∫ x, u x ^ 2 ∂riemannianVolume I M}.Nonempty := by
  rw [← courantFischerSet_zero_top_eq_rayleighSet I M]
  exact courantFischerSet_zero_nonempty_of_nonempty (I := I) (Ω := ⊤) Set.univ_nonempty

end WithLindelof

variable [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The bottom of the $L^2$-spectrum is nonnegative: `0 ≤ bottomSpectrum I M`. -/
theorem bottomSpectrum_nonneg : 0 ≤ bottomSpectrum I M :=
  dirichletEigenvalue_nonneg 0

/-- **Domain monotonicity**: the bottom of the $L^2$-spectrum of `M` is bounded above by the
principal Dirichlet eigenvalue of any nonempty open subset `Ω ⊆ M`. -/
theorem bottomSpectrum_le_dirichletEigenvalue {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    bottomSpectrum I M ≤ dirichletEigenvalue I Ω 0 :=
  dirichletEigenvalue_le_of_le le_top (courantFischerSet_zero_nonempty_of_nonempty hne)

/-- **Unconditional smooth Rayleigh inequality**: for every compactly supported smooth function
`u : C^∞⟮I, M; ℝ⟯`, `λ₁(M) * ∫ u² dV ≤ ∫ ‖∇u‖² dV`. -/
theorem bottomSpectrum_mul_integral_sq_le_integral_norm_sq_mgradient
    (u : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport (u : M → ℝ)) :
    bottomSpectrum I M * ∫ x, u x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M := by
  by_cases h0 : ∀ x, u x = 0
  · simp only [h0, zero_pow two_ne_zero, integral_zero, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · push Not at h0
    obtain ⟨x₀, hx₀⟩ := h0
    let v : SmoothCompactSupport I (⊤ : Opens M) :=
      SmoothCompactSupport.mk u hu (subset_univ _)
    have hvne : v ≠ 0 := fun hv ↦ hx₀ (by simpa [v] using congrArg (fun w ↦ w x₀) hv)
    have hne : ((dirichletBilinForm I (⊤ : Opens M)).courantFischerSet
        (massBilinForm I (⊤ : Opens M)) ⊤ 0).Nonempty :=
      ⟨_, Submodule.span ℝ {v}, ⟨le_top, inferInstance, finrank_span_singleton hvne⟩, rfl⟩
    have hbdd : BddBelow ((dirichletBilinForm I (⊤ : Opens M)).courantFischerSet
        (massBilinForm I (⊤ : Opens M)) ⊤ 0) :=
      LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
        (dirichletBilinForm_isNonnegOn ⊤) (massBilinForm_isPosDefOn ⊤) 0
    have hle : bottomSpectrum I M ≤
        (dirichletBilinForm I (⊤ : Opens M)).rayleighQuotient
          (massBilinForm I (⊤ : Opens M)) v := by
      rw [bottomSpectrum_def, dirichletEigenvalue_eq_smooth hne]
      exact LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient trivial hvne hbdd
    have hpos : 0 < massBilinForm I (⊤ : Opens M) v v :=
      massBilinForm_isPosDefOn ⊤ v trivial hvne
    have hmul := (LinearMap.BilinForm.le_rayleighQuotient_iff hpos).mp hle
    simpa only [massBilinForm_apply, dirichletBilinForm_apply, real_inner_self_eq_norm_sq, ← sq,
      v, SmoothCompactSupport.coe_mk] using hmul

/-- **Rayleigh quotient upper bound**: for every nonzero compactly supported smooth function
`u : C^∞⟮I, M; ℝ⟯`, `λ₁(M) ≤ (∫ ‖∇u‖² dV) / (∫ u² dV)`. -/
theorem bottomSpectrum_le_rayleighQuotient
    (u : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport (u : M → ℝ)) (hne : ∃ x, u x ≠ 0) :
    bottomSpectrum I M ≤
      (∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) /
        ∫ x, u x ^ 2 ∂riemannianVolume I M := by
  obtain ⟨x₀, hx₀⟩ := hne
  let v : SmoothCompactSupport I (⊤ : Opens M) := SmoothCompactSupport.mk u hu (subset_univ _)
  have hvne : v ≠ 0 := fun hv ↦ hx₀ (by simpa [v] using congrArg (fun w ↦ w x₀) hv)
  have hpos : 0 < ∫ x, u x ^ 2 ∂riemannianVolume I M := by
    simpa only [massBilinForm_apply, ← sq, v, SmoothCompactSupport.coe_mk] using
      massBilinForm_isPosDefOn ⊤ v trivial hvne
  exact (le_div_iff₀ hpos).mpr
    (bottomSpectrum_mul_integral_sq_le_integral_norm_sq_mgradient u hu)

/-- **Exact Rayleigh-quotient characterization** of the bottom of the $L^2$-spectrum on a nonempty
boundaryless Riemannian manifold:
`λ₁(M, g) = inf { (∫ ‖∇u‖² dV) / (∫ u² dV) : u ∈ C_c^∞(M), u ≠ 0 }`. -/
theorem bottomSpectrum_eq_sInf_rayleighQuotient [Nonempty M] :
    bottomSpectrum I M =
      sInf {q : ℝ | ∃ u : C^∞⟮I, M; ℝ⟯, HasCompactSupport (u : M → ℝ) ∧ (∃ x, u x ≠ 0) ∧
        q = (∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) /
          ∫ x, u x ^ 2 ∂riemannianVolume I M} := by
  have hne : ((dirichletBilinForm I (⊤ : Opens M)).courantFischerSet
      (massBilinForm I (⊤ : Opens M)) ⊤ 0).Nonempty :=
    courantFischerSet_zero_nonempty_of_nonempty (I := I) (Ω := ⊤) Set.univ_nonempty
  rw [bottomSpectrum_def, dirichletEigenvalue_eq_smooth hne,
    LinearMap.BilinForm.courantFischer_def, courantFischerSet_zero_top_eq_rayleighSet I M]

/-- **Greatest lower bound criterion**: on a nonempty boundaryless Riemannian manifold, if
`c * ∫ u² dV ≤ ∫ ‖∇u‖² dV` for every compactly supported smooth function `u`, then
`c ≤ bottomSpectrum I M`. -/
theorem le_bottomSpectrum_of_forall_smoothCompactSupport [Nonempty M] {c : ℝ}
    (hc : ∀ u : C^∞⟮I, M; ℝ⟯, HasCompactSupport (u : M → ℝ) →
      c * ∫ x, u x ^ 2 ∂riemannianVolume I M ≤
        ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M) :
    c ≤ bottomSpectrum I M := by
  rw [bottomSpectrum_eq_sInf_rayleighQuotient]
  refine le_csInf rayleighQuotientSet_nonempty ?_
  rintro q ⟨u, hu, ⟨x₀, hx₀⟩, rfl⟩
  let v : SmoothCompactSupport I (⊤ : Opens M) := SmoothCompactSupport.mk u hu (subset_univ _)
  have hvne : v ≠ 0 := fun hv ↦ hx₀ (by simpa [v] using congrArg (fun w ↦ w x₀) hv)
  have hpos : 0 < ∫ x, u x ^ 2 ∂riemannianVolume I M := by
    simpa only [massBilinForm_apply, ← sq, v, SmoothCompactSupport.coe_mk] using
      massBilinForm_isPosDefOn ⊤ v trivial hvne
  exact (le_div_iff₀ hpos).mpr (hc u hu)

end BottomSpectrumRayleigh

/-! ### Section 2: Picone Identity and Barta's Lower-Bound Theorem -/

section BartaTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise Picone identity**: for differentiable functions `u, v : M → ℝ` at `x` with
`v x ≠ 0`, `‖∇u‖² = ‖∇u - (u / v) ∇v‖² + ⟪∇(u² / v), ∇v⟫`. -/
theorem picone_pointwise_identity [IsManifold I 1 M] {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hv₀ : v x ≠ 0) :
    ‖mgradient I u x‖ ^ 2 =
      ‖mgradient I u x - (u x / v x) • mgradient I v x‖ ^ 2 +
        ⟪mgradient I (fun y ↦ u y ^ 2 / v y) x, mgradient I v x⟫_ℝ := by
  have hu2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y ^ 2) x := hu.pow 2
  have hvinv : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (v y)⁻¹) x :=
    ((hasDerivAt_inv hv₀).differentiableAt.mdifferentiableAt).comp x hv
  have hgrad_u2 : mgradient I (fun y ↦ u y ^ 2) x = (2 * u x) • mgradient I u x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u x) (u x) := by
      simpa [pow_one] using hasDerivAt_pow 2 (u x)
    exact mgradient_comp_hasDerivAt (I := I) (g := fun t : ℝ ↦ t ^ 2) hd hu
  have hgrad_w : mgradient I (fun y ↦ u y ^ 2 / v y) x =
      (2 * u x / v x) • mgradient I u x - (u x ^ 2 / v x ^ 2) • mgradient I v x := by
    apply ext_inner_right ℝ
    intro w
    have hdiv : (fun y ↦ u y ^ 2 / v y) = (fun y ↦ u y ^ 2) * (fun y ↦ (v y)⁻¹) :=
      funext fun y ↦ div_eq_mul_inv (u y ^ 2) (v y)
    rw [hdiv, inner_mgradient, mvfderiv_mul hu2 hvinv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ← inner_mgradient, hgrad_u2, mgradient_inv hv hv₀, inner_sub_left, real_inner_smul_left]
    field_simp [hv₀]
    ring
  rw [hgrad_w, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hv₀]
  ring

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Integrated Picone inequality**: for every compactly supported smooth function `u` and every
strictly positive `C²` function `v`, `-∫ (u² / v) Δv dV ≤ ∫ ‖∇u‖² dV`. -/
theorem neg_integral_sq_div_mul_laplaceBeltrami_le
    (u : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport (u : M → ℝ))
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x) :
    -∫ x, (u x ^ 2 / v x) * laplaceBeltrami I v x ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M := by
  let w : M → ℝ := fun x ↦ u x ^ 2 / v x
  have hw_c1 : ContMDiff I 𝓘(ℝ) 1 w := by
    have hdiv : w = fun x ↦ u x ^ 2 * (v x)⁻¹ := funext fun x ↦ div_eq_mul_inv _ _
    rw [hdiv]
    exact ((u.contMDiff.of_le (by simp)).pow 2).mul
      ((hv.of_le (by simp)).inv₀ fun x ↦ (hv_pos x).ne')
  have hw_supp : HasCompactSupport w := by
    have heq : w = fun x ↦ u x * (u x / v x) := funext fun x ↦ by dsimp [w]; ring
    rw [heq]; exact hu.mul_right
  have hgreen : ∫ x, w x * laplaceBeltrami I v x ∂riemannianVolume I M =
      -∫ x, ⟪mgradient I w x, mgradient I v x⟫_ℝ ∂riemannianVolume I M :=
    integral_mul_laplaceBeltrami hw_c1 hw_supp hv
  have hle_pt : ∀ x, ⟪mgradient I w x, mgradient I v x⟫_ℝ ≤
      ‖mgradient I (u : M → ℝ) x‖ ^ 2 := fun x ↦ by
    have hpic := picone_pointwise_identity (I := I)
      ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero x)
      ((hv.of_le (by simp)).mdifferentiable one_ne_zero x) (hv_pos x).ne'
    have hsq : 0 ≤ ‖mgradient I (u : M → ℝ) x - (u x / v x) • mgradient I v x‖ ^ 2 := sq_nonneg _
    dsimp only [w]
    linarith
  have hint_lhs : Integrable (fun x ↦ ⟪mgradient I w x, mgradient I v x⟫_ℝ)
      (riemannianVolume I M) :=
    (continuous_inner_mgradient hw_c1 (hv.of_le (by simp))).integrable_of_hasCompactSupport
      (hw_supp.inner_mgradient (I := I) (mgradient I v))
  have hint_rhs : Integrable (fun x ↦ ‖mgradient I (u : M → ℝ) x‖ ^ 2)
      (riemannianVolume I M) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
        (u.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        (hu.inner_mgradient (I := I) (mgradient I (u : M → ℝ)))
  have hint_le : ∫ x, ⟪mgradient I w x, mgradient I v x⟫_ℝ ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I (u : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M :=
    integral_mono hint_lhs hint_rhs hle_pt
  dsimp only [w] at hgreen
  linarith

/-- **Barta's lower-bound theorem**: on a nonempty smooth boundaryless Riemannian manifold `(M, g)`,
if a strictly positive `C²` function `v : M → ℝ` satisfies `Δv ≤ -lam * v` everywhere, then
`lam ≤ bottomSpectrum I M`. -/
theorem le_bottomSpectrum_of_laplaceBeltrami_le [Nonempty M] {lam : ℝ} {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x)
    (hlap : ∀ x, laplaceBeltrami I v x ≤ -lam * v x) :
    lam ≤ bottomSpectrum I M := by
  refine le_bottomSpectrum_of_forall_smoothCompactSupport fun u hu ↦ ?_
  have hint_u2 : Integrable (fun x ↦ (-lam) * u x ^ 2) (riemannianVolume I M) :=
    ((u.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [sq] using hu.mul_right)).const_mul (-lam)
  have hint_lap : Integrable (fun x ↦ (u x ^ 2 / v x) * laplaceBeltrami I v x)
      (riemannianVolume I M) := by
    have hcont : Continuous (fun x ↦ (u x ^ 2 / v x) * laplaceBeltrami I v x) :=
      ((u.contMDiff.continuous.pow 2).div hv.continuous fun x ↦ (hv_pos x).ne').mul
        (continuous_laplaceBeltrami hv)
    have hsupp : HasCompactSupport (fun x ↦ (u x ^ 2 / v x) * laplaceBeltrami I v x) := by
      have heq : (fun x ↦ (u x ^ 2 / v x) * laplaceBeltrami I v x) =
          fun x ↦ u x * (u x / v x * laplaceBeltrami I v x) := funext fun x ↦ by ring
      rw [heq]; exact hu.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hpt : ∀ x, (u x ^ 2 / v x) * laplaceBeltrami I v x ≤ (-lam) * u x ^ 2 := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hlap x) (div_nonneg (sq_nonneg (u x)) (hv_pos x).le)
    have h2 : (u x ^ 2 / v x) * (-lam * v x) = (-lam) * u x ^ 2 := by
      field_simp [(hv_pos x).ne']
    linarith
  have hint_le := integral_mono hint_lap hint_u2 hpt
  rw [integral_const_mul] at hint_le
  have hpic := neg_integral_sq_div_mul_laplaceBeltrami_le u hu hv hv_pos
  linarith

end BartaTheorem

/-! ### Section 3: Smooth Regularized Bundle-Section Test Functions -/

section RegularizedSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [FiberBundle F S]

/-- Smooth regularization `x ↦ √(‖ψ x‖² + η²) - η` of the pointwise norm of a smooth section `ψ`
of a Riemannian vector bundle. -/
def regularizedSectionNorm (η : ℝ) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) : ℝ :=
  Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2) - η

lemma regularizedSectionNorm_def (η : ℝ) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) :
    regularizedSectionNorm η ψ x = Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2) - η := (rfl)

@[simp] lemma regularizedSectionNorm_zero (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) :
    regularizedSectionNorm 0 ψ x = ‖ψ x‖ := by
  simp [regularizedSectionNorm_def, Real.sqrt_sq (norm_nonneg _)]

lemma regularizedSectionNorm_nonneg {η : ℝ} (hη : 0 ≤ η) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) :
    0 ≤ regularizedSectionNorm η ψ x := by
  rw [regularizedSectionNorm_def, sub_nonneg]
  calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη).symm
    _ ≤ Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma regularizedSectionNorm_le_norm {η : ℝ} (hη : 0 ≤ η) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) :
    regularizedSectionNorm η ψ x ≤ ‖ψ x‖ := by
  rw [regularizedSectionNorm_def, sub_le_iff_le_add]
  have hsq : ‖ψ x‖ ^ 2 + η ^ 2 ≤ (‖ψ x‖ + η) ^ 2 := by
    nlinarith [norm_nonneg (ψ x)]
  calc Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2)
      ≤ Real.sqrt ((‖ψ x‖ + η) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖ψ x‖ + η := Real.sqrt_sq (add_nonneg (norm_nonneg _) hη)

lemma regularizedSectionNorm_eq_zero_of_eq_zero {η : ℝ} (hη : 0 ≤ η) {ψ : Cₛ^∞⟮I; F, S⟯}
    {x : M} (hx : ψ x = 0) : regularizedSectionNorm η ψ x = 0 := by
  rw [regularizedSectionNorm_def, hx, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq hη, sub_self]

lemma regularizedSectionNorm_eq_zero_iff {η : ℝ} (hη : 0 ≤ η) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M) :
    regularizedSectionNorm η ψ x = 0 ↔ ψ x = 0 := by
  refine ⟨fun h ↦ ?_, regularizedSectionNorm_eq_zero_of_eq_zero hη⟩
  rw [regularizedSectionNorm_def, sub_eq_zero] at h
  have hsq : ‖ψ x‖ ^ 2 + η ^ 2 = η ^ 2 := by
    have := congrArg (fun t : ℝ ↦ t ^ 2) h
    rwa [Real.sq_sqrt (by positivity)] at this
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

lemma tsupport_regularizedSectionNorm {η : ℝ} (hη : 0 ≤ η) (ψ : Cₛ^∞⟮I; F, S⟯) :
    tsupport (regularizedSectionNorm η ψ) = ψ.tsupport := by
  rw [tsupport, ContMDiffSection.tsupport_def]
  congr 1
  ext x
  simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq, regularizedSectionNorm_eq_zero_iff hη]

/-- Compactness of `ψ.tsupport` is equivalent to `HasCompactSupport (fun x ↦ ‖ψ x‖)`. -/
lemma hasCompactSupport_norm_iff_isCompact_tsupport (ψ : Cₛ^∞⟮I; F, S⟯) :
    HasCompactSupport (fun x ↦ ‖ψ x‖) ↔ IsCompact ψ.tsupport := by
  have heq : tsupport (fun x ↦ ‖ψ x‖) = ψ.tsupport := by
    rw [tsupport, ContMDiffSection.tsupport_def]
    congr 1
    ext x
    simp [Function.mem_support]
  rw [HasCompactSupport, heq]

/-- If `ψ` has compact closed support, then `regularizedSectionNorm η ψ` has compact support for
every `η ≥ 0`. -/
lemma hasCompactSupport_regularizedSectionNorm {η : ℝ} (hη : 0 ≤ η) {ψ : Cₛ^∞⟮I; F, S⟯}
    (hψ : IsCompact ψ.tsupport) :
    HasCompactSupport (regularizedSectionNorm η ψ) := by
  rw [HasCompactSupport, tsupport_regularizedSectionNorm hη ψ]
  exact hψ

variable [∀ x, InnerProductSpace ℝ (S x)] [VectorBundle ℝ F S]
  [IsContMDiffRiemannianBundle I ∞ F S]

/-- For every `η > 0`, `regularizedSectionNorm η ψ` is smooth on `M`. -/
theorem contMDiff_regularizedSectionNorm {η : ℝ} (hη : 0 < η) (ψ : Cₛ^∞⟮I; F, S⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (regularizedSectionNorm η ψ) := by
  have hnorm_sq : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖ψ x‖ ^ 2 + η ^ 2) := by
    have hinner : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖ψ x‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using ψ.contMDiff.inner_bundle ψ.contMDiff
    exact hinner.add (contMDiff_const (c := η ^ 2))
  intro x
  have hpos : ‖ψ x‖ ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (‖ψ y‖ ^ 2 + η ^ 2)) x :=
    (ContDiffAt.sqrt (contDiffAt_id (𝕜 := ℝ)) hpos).contMDiffAt.comp x (hnorm_sq x)
  exact hsqrt.sub contMDiffAt_const

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F S I]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise directional gradient identity** for `regularizedSectionNorm η ψ` under a
metric-compatible connection `cov`:
`⟪∇(√(‖ψ‖² + η²) - η), v⟫ = ⟪∇_v ψ, ψ⟫ / √(‖ψ‖² + η²)`. -/
theorem inner_mgradient_regularizedSectionNorm {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) {η : ℝ} (hη : 0 < η) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M)
    (v : TangentSpace I x) :
    ⟪mgradient I (regularizedSectionNorm η ψ) x, v⟫_ℝ =
      ⟪cov ψ x v, ψ x⟫_ℝ / Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2) := by
  have hpos : 0 < ‖ψ x‖ ^ 2 + η ^ 2 := by positivity
  have hψ_diff : MDiffAt (T% (fun y ↦ ψ y)) x := ψ.mdifferentiable' (by simp) x
  have hinner_diff : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖ψ y‖ ^ 2 + η ^ 2) x := by
    have h1 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖ψ y‖ ^ 2) x := by
      simpa only [real_inner_self_eq_norm_sq] using hψ_diff.inner_bundle hψ_diff
    exact h1.add (mdifferentiableAt_const (c := η ^ 2))
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sqrt t - η)
      (1 / (2 * Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2))) (‖ψ x‖ ^ 2 + η ^ 2) := by
    simpa [one_div] using (Real.hasDerivAt_sqrt hpos.ne').sub_const η
  have hgrad : mgradient I (regularizedSectionNorm η ψ) x =
      (1 / (2 * Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2))) •
        mgradient I (fun y ↦ ‖ψ y‖ ^ 2 + η ^ 2) x :=
    mgradient_comp_hasDerivAt (I := I) (g := fun t : ℝ ↦ Real.sqrt t - η) hderiv hinner_diff
  have hmetric : mvfderiv I (fun y ↦ ‖ψ y‖ ^ 2 + η ^ 2) x v = 2 * ⟪cov ψ x v, ψ x⟫_ℝ := by
    have h1 : mvfderiv I (fun y ↦ ‖ψ y‖ ^ 2 + η ^ 2) x =
        mvfderiv I (fun y ↦ inner ℝ (ψ y) (ψ y)) x := by
      have hadd := mvfderiv_fun_add (I := I) (hψ_diff.inner_bundle hψ_diff)
        (mdifferentiableAt_const (I := I) (c := η ^ 2))
      simpa only [real_inner_self_eq_norm_sq, mvfderiv_const, add_zero] using hadd
    rw [h1]
    have hm := hcov.mvfderiv_inner_eq (fun _ ↦ v) hψ_diff hψ_diff
    beta_reduce at hm
    rw [hm, real_inner_comm (ψ x)]
    ring
  rw [hgrad, real_inner_smul_left, inner_mgradient, hmetric]
  have hsq_pos : Real.sqrt (‖ψ x‖ ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq_pos]

/-- **Exact pointwise squared-gradient identity** for `regularizedSectionNorm η ψ`: for any
orthonormal basis `b` of `T_x M`,
`(‖ψ x‖² + η²) * ‖∇(√(‖ψ‖² + η²) - η)(x)‖² = ∑ i, ⟪∇_{b i} ψ, ψ⟫²`. -/
theorem mul_norm_sq_mgradient_regularizedSectionNorm {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) {η : ℝ} (hη : 0 < η) (ψ : Cₛ^∞⟮I; F, S⟯) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (‖ψ x‖ ^ 2 + η ^ 2) * ‖mgradient I (regularizedSectionNorm η ψ) x‖ ^ 2 =
      ∑ i, ⟪cov ψ x (b i), ψ x⟫_ℝ ^ 2 := by
  have hpos : 0 < ‖ψ x‖ ^ 2 + η ^ 2 := by positivity
  have hparseval : ‖mgradient I (regularizedSectionNorm η ψ) x‖ ^ 2 =
      ∑ i, ⟪mgradient I (regularizedSectionNorm η ψ) x, b i⟫_ℝ ^ 2 := by
    simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using
      (b.sum_sq_norm_inner_right (mgradient I (regularizedSectionNorm η ψ) x)).symm
  rw [hparseval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_mgradient_regularizedSectionNorm hcov hη ψ x (b i), div_pow, Real.sq_sqrt hpos.le,
    mul_div_cancel₀ _ hpos.ne']

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Section Rayleigh inequality (arbitrary pointwise orthonormal frame)**: if a compactly
supported smooth section `ψ` of a smooth Riemannian vector bundle with metric-compatible
connection `cov` satisfies `∑ i, ⟪∇_{b_x i} ψ, ψ⟫² ≤ Φ(x) * ‖ψ x‖²` for a nonnegative integrable
function `Φ : M → ℝ`, then `λ₁(M) * ∫ ‖ψ‖² dV ≤ ∫ Φ dV`. -/
theorem bottomSpectrum_mul_integral_norm_sq_section_le_of_frame
    {cov : CovariantDerivative I F S} (hcov : cov.IsMetricCompatible)
    (ψ : Cₛ^∞⟮I; F, S⟯) (hψ : IsCompact ψ.tsupport)
    {ι : M → Type*} [∀ x, Fintype (ι x)]
    (b : ∀ x : M, OrthonormalBasis (ι x) ℝ (TangentSpace I x))
    {Φ : M → ℝ} (hΦ_int : Integrable Φ (riemannianVolume I M))
    (hΦ_nonneg : ∀ x, 0 ≤ Φ x)
    (hbound : ∀ x, ∑ i, ⟪cov ψ x (b x i), ψ x⟫_ℝ ^ 2 ≤ Φ x * ‖ψ x‖ ^ 2) :
    bottomSpectrum I M * ∫ x, ‖ψ x‖ ^ 2 ∂riemannianVolume I M ≤
      ∫ x, Φ x ∂riemannianVolume I M := by
  let η : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by positivity
  let u : ℕ → C^∞⟮I, M; ℝ⟯ := fun n ↦
    ⟨regularizedSectionNorm (η n) ψ, contMDiff_regularizedSectionNorm (hη_pos n) ψ⟩
  have hu_supp : ∀ n, HasCompactSupport (u n : M → ℝ) := fun n ↦
    hasCompactSupport_regularizedSectionNorm (hη_pos n).le hψ
  have hstep : ∀ n, bottomSpectrum I M * ∫ x, u n x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, Φ x ∂riemannianVolume I M := fun n ↦ by
    have hray := bottomSpectrum_mul_integral_sq_le_integral_norm_sq_mgradient (u n) (hu_supp n)
    have hpt : ∀ x, ‖mgradient I (u n : M → ℝ) x‖ ^ 2 ≤ Φ x := fun x ↦ by
      have hpos : 0 < ‖ψ x‖ ^ 2 + η n ^ 2 := by positivity
      have hid := mul_norm_sq_mgradient_regularizedSectionNorm hcov (hη_pos n) ψ x (b x)
      have h1 : (‖ψ x‖ ^ 2 + η n ^ 2) * ‖mgradient I (u n : M → ℝ) x‖ ^ 2 ≤
          Φ x * (‖ψ x‖ ^ 2 + η n ^ 2) := by
        calc (‖ψ x‖ ^ 2 + η n ^ 2) * ‖mgradient I (u n : M → ℝ) x‖ ^ 2
            = ∑ i, ⟪cov ψ x (b x i), ψ x⟫_ℝ ^ 2 := hid
          _ ≤ Φ x * ‖ψ x‖ ^ 2 := hbound x
          _ ≤ Φ x * (‖ψ x‖ ^ 2 + η n ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hΦ_nonneg x)
      nlinarith
    have hint_grad : Integrable (fun x ↦ ‖mgradient I (u n : M → ℝ) x‖ ^ 2)
        (riemannianVolume I M) := by
      simpa only [real_inner_self_eq_norm_sq] using
        (continuous_inner_mgradient ((u n).contMDiff.of_le (by simp))
          ((u n).contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
          ((hu_supp n).inner_mgradient (I := I) (mgradient I (u n : M → ℝ)))
    exact hray.trans (integral_mono hint_grad hΦ_int hpt)
  have hnorm_sq_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2) (riemannianVolume I M) := by
    have hcont : Continuous (fun x ↦ ‖ψ x‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using
        (ψ.contMDiff.inner_bundle ψ.contMDiff).continuous
    have hsupp : HasCompactSupport (fun x ↦ ‖ψ x‖ ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
        ((hasCompactSupport_norm_iff_isCompact_tsupport ψ).mpr hψ) (zero_pow two_ne_zero)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have htend_η : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_int : Tendsto (fun n ↦ ∫ x, u n x ^ 2 ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, ‖ψ x‖ ^ 2 ∂riemannianVolume I M)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖ ^ 2)
      (fun n ↦ ((u n).contMDiff.continuous.pow 2).aestronglyMeasurable) hnorm_sq_int
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (regularizedSectionNorm_nonneg (hη_pos n).le ψ x)
        (regularizedSectionNorm_le_norm (hη_pos n).le ψ x) 2
    · have hsq_tend : Tendsto (fun n ↦ ‖ψ x‖ ^ 2 + η n ^ 2) atTop (𝓝 (‖ψ x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (htend_η.pow 2)
      have h1 : Tendsto (fun n ↦ Real.sqrt (‖ψ x‖ ^ 2 + η n ^ 2) - η n) atTop
          (𝓝 (Real.sqrt (‖ψ x‖ ^ 2 + 0 ^ 2) - 0)) :=
        (Real.continuous_sqrt.tendsto _ |>.comp hsq_tend).sub htend_η
      have h2 : Real.sqrt (‖ψ x‖ ^ 2 + 0 ^ 2) - 0 = ‖ψ x‖ := by
        simp [Real.sqrt_sq (norm_nonneg _)]
      rw [h2] at h1
      exact h1.pow 2
  exact le_of_tendsto (htend_int.const_mul (bottomSpectrum I M)) (Eventually.of_forall hstep)

/-- **Section Rayleigh inequality** (with `stdOrthonormalBasis`): if a compactly supported smooth
section `ψ` of a smooth Riemannian vector bundle with metric-compatible connection `cov` satisfies
`∑ i, ⟪∇_{e_i} ψ, ψ⟫² ≤ Φ(x) * ‖ψ x‖²` for a nonnegative integrable function `Φ : M → ℝ`, then
`λ₁(M) * ∫ ‖ψ‖² dV ≤ ∫ Φ dV`. -/
theorem bottomSpectrum_mul_integral_norm_sq_section_le
    {cov : CovariantDerivative I F S} (hcov : cov.IsMetricCompatible)
    (ψ : Cₛ^∞⟮I; F, S⟯) (hψ : IsCompact ψ.tsupport)
    {Φ : M → ℝ} (hΦ_int : Integrable Φ (riemannianVolume I M))
    (hΦ_nonneg : ∀ x, 0 ≤ Φ x)
    (hbound : ∀ x,
      ∑ i, ⟪cov ψ x (stdOrthonormalBasis ℝ (TangentSpace I x) i), ψ x⟫_ℝ ^ 2 ≤
        Φ x * ‖ψ x‖ ^ 2) :
    bottomSpectrum I M * ∫ x, ‖ψ x‖ ^ 2 ∂riemannianVolume I M ≤
      ∫ x, Φ x ∂riemannianVolume I M :=
  bottomSpectrum_mul_integral_norm_sq_section_le_of_frame hcov ψ hψ
    (fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)) hΦ_int hΦ_nonneg hbound

end RegularizedSection

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- On any nonempty compact smooth boundaryless Riemannian manifold `(M, g)`,
`bottomSpectrum I M = 0`. -/
theorem bottomSpectrum_eq_zero_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    bottomSpectrum I M = 0 := by
  refine le_antisymm ?_ bottomSpectrum_nonneg
  let u : C^∞⟮I, M; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  have hle := bottomSpectrum_le_rayleighQuotient (I := I) u
    (HasCompactSupport.of_compactSpace _) ⟨Classical.arbitrary M, one_ne_zero⟩
  have hgrad : (fun x : M ↦ ‖mgradient I (u : M → ℝ) x‖ ^ 2) = 0 := funext fun x ↦ by
    change ‖mgradient I (fun _ : M ↦ (1 : ℝ)) x‖ ^ 2 = 0
    simp [mgradient_const]
  rw [hgrad] at hle
  simpa using hle

private lemma riemannianVolume_real_eq_volume :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
    riemannianVolume 𝓘(ℝ, ℝ) ℝ = volume := by
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
  dsimp only
  symm
  rw [eq_riemannianVolume_iff]
  intro α
  ext s hs
  have hsrc : (chartAt ℝ α).source = univ := by simp
  have hesrc : (extChartAt 𝓘(ℝ, ℝ) α).source = univ := by simp
  have hcoe : ⇑(extChartAt 𝓘(ℝ, ℝ) α) = id := by simp
  rw [Measure.restrict_apply hs, hsrc, inter_univ, chartRiemannianVolume_apply α hs,
    hesrc, inter_univ, hcoe, Set.image_id]
  have hgram : ∀ z : ℝ,
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, ℝ)) α z =
        Matrix.gram ℝ (Module.finBasis ℝ ℝ) := fun z ↦ by
    ext i j
    have hz : z ∈ (chartAt ℝ α).source := by simp
    rw [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz]
    have hsymm : ∀ v : ℝ,
        (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type) α).symm z v =
          (NormedSpace.fromTangentSpace z).symm v := fun v ↦ by
      rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
        TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact tangentCoordChange_self (x := z) (I := 𝓘(ℝ, ℝ)) (by simp)
    simp [Trivialization.basisAt, Matrix.gram_apply, inner_tangentSpace_vectorSpace, hsymm]
  simp_rw [show ∀ y : ℝ, chartVolumeDensity (I := 𝓘(ℝ, ℝ)) α ((extChartAt 𝓘(ℝ, ℝ) α).symm y) =
      Real.sqrt (Matrix.gram ℝ (Module.finBasis ℝ ℝ)).det from fun y ↦ by
    rw [chartVolumeDensity_def, hgram]]
  rw [lintegral_const, (Module.finBasis ℝ ℝ).volume_eq_smul_addHaar, smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ]

/-- On the Euclidean real line `ℝ`, `bottomSpectrum 𝓘(ℝ, ℝ) ℝ = 0`. -/
theorem bottomSpectrum_real_eq_zero :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
    bottomSpectrum 𝓘(ℝ, ℝ) ℝ = 0 := by
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
  dsimp only
  refine le_antisymm ?_ bottomSpectrum_nonneg
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ_pos : 0 < ∫ x : ℝ, (φ x) ^ 2 := by
    have hcont : Continuous (fun x : ℝ ↦ (φ x) ^ 2) := φ.continuous.pow 2
    have hsupp : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) φ.hasCompactSupport
        (zero_pow two_ne_zero)
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hcont
      (hcont.integrable_of_hasCompactSupport hsupp) (fun _ ↦ sq_nonneg _) ?_
    simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  have hR_bound : ∀ R : ℝ, 0 < R →
      bottomSpectrum 𝓘(ℝ, ℝ) ℝ ≤
        R⁻¹ ^ 2 * ((∫ x : ℝ, deriv φ x ^ 2) / ∫ x : ℝ, φ x ^ 2) := fun R hR ↦ by
    let uR : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ :=
      ⟨fun x ↦ φ (x / R),
        contMDiff_iff_contDiff.mpr (φ.contDiff.comp (contDiff_id.div_const R))⟩
    have huR_supp : HasCompactSupport (uR : ℝ → ℝ) := by
      have heq : (uR : ℝ → ℝ) = φ ∘ Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR.ne') :=
        funext fun x ↦ by simp [uR, div_eq_mul_inv]
      rw [heq]
      exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR.ne'))
    have huR_ne : ∃ x : ℝ, uR x ≠ 0 := ⟨0, by
      change φ (0 / R) ≠ 0
      rw [zero_div, φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
      exact one_ne_zero⟩
    have hle := bottomSpectrum_le_rayleighQuotient (I := 𝓘(ℝ, ℝ)) uR huR_supp huR_ne
    rw [riemannianVolume_real_eq_volume] at hle
    have hmass : ∫ x : ℝ, uR x ^ 2 = R * ∫ x : ℝ, φ x ^ 2 := by
      change ∫ x : ℝ, (fun t : ℝ ↦ φ t ^ 2) (x / R) = _
      rw [Measure.integral_comp_div (fun t : ℝ ↦ φ t ^ 2) R, abs_of_pos hR, smul_eq_mul]
    have hgrad_pt : ∀ x : ℝ, ‖mgradient 𝓘(ℝ, ℝ) (uR : ℝ → ℝ) x‖ ^ 2 =
        R⁻¹ ^ 2 * deriv φ (x / R) ^ 2 := fun x ↦ by
      have hderiv : deriv (uR : ℝ → ℝ) x = R⁻¹ * deriv φ (x / R) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ x := by
          simpa using (hasDerivAt_id x).div_const R
        have hφd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) (x / R)) (x / R) :=
          ((φ.contDiff (n := 1)).differentiable one_ne_zero (x / R)).hasDerivAt
        have h2 := hφd.comp x h1
        change deriv ((φ : ℝ → ℝ) ∘ fun t : ℝ ↦ t / R) x = _
        rw [h2.deriv, mul_comm]
      have hg : NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, ℝ) (uR : ℝ → ℝ) x) =
          deriv (uR : ℝ → ℝ) x := by
        change mgradient 𝓘(ℝ, ℝ) (uR : ℝ → ℝ) x = deriv (uR : ℝ → ℝ) x
        rw [mgradient_eq_gradient, gradient_eq_deriv, conj_trivial]
      rw [norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace, hg, hderiv,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _), mul_pow]
    have hdir : ∫ x : ℝ, ‖mgradient 𝓘(ℝ, ℝ) (uR : ℝ → ℝ) x‖ ^ 2 =
        R⁻¹ * ∫ x : ℝ, deriv φ x ^ 2 := by
      simp_rw [hgrad_pt, integral_const_mul]
      change R⁻¹ ^ 2 * ∫ x : ℝ, (fun t : ℝ ↦ deriv φ t ^ 2) (x / R) = _
      rw [Measure.integral_comp_div (fun t : ℝ ↦ deriv φ t ^ 2) R, abs_of_pos hR, smul_eq_mul]
      field_simp [hR.ne']
    rw [hmass, hdir] at hle
    have heq : R⁻¹ * (∫ x : ℝ, deriv φ x ^ 2) / (R * ∫ x : ℝ, φ x ^ 2) =
        R⁻¹ ^ 2 * ((∫ x : ℝ, deriv φ x ^ 2) / ∫ x : ℝ, φ x ^ 2) := by
      field_simp [hR.ne', hφ_pos.ne']
    rwa [heq] at hle
  by_contra hpos
  push Not at hpos
  set C := (∫ x : ℝ, deriv φ x ^ 2) / ∫ x : ℝ, φ x ^ 2
  have hC_nonneg : 0 ≤ C := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hφ_pos.le
  let R : ℝ := Real.sqrt (C / bottomSpectrum 𝓘(ℝ, ℝ) ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : C / bottomSpectrum 𝓘(ℝ, ℝ) ℝ < R ^ 2 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C / bottomSpectrum 𝓘(ℝ, ℝ) ℝ) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (C / bottomSpectrum 𝓘(ℝ, ℝ) ℝ) ^ 2 = C / bottomSpectrum 𝓘(ℝ, ℝ) ℝ :=
      Real.sq_sqrt (div_nonneg hC_nonneg hpos.le)
    nlinarith
  have hlt : R⁻¹ ^ 2 * C < bottomSpectrum 𝓘(ℝ, ℝ) ℝ := by
    rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hR_pos)]
    exact (div_lt_iff₀ hpos).mp hR_sq
  linarith [hR_bound R hR_pos]

private lemma mgradient_exp_mul_real (a t : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (fun s : ℝ ↦ Real.exp (a * s)) t =
      (NormedSpace.fromTangentSpace t).symm (a * Real.exp (a * t)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
  change mgradient 𝓘(ℝ, ℝ) (fun s : ℝ ↦ Real.exp (a * s)) t = a * Real.exp (a * t)
  rw [mgradient_eq_gradient, gradient_eq_deriv, hd.deriv, conj_trivial]

private lemma laplaceBeltrami_exp_mul_real (a t : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) (fun s : ℝ ↦ Real.exp (a * s)) t = a ^ 2 * Real.exp (a * t) := by
  have h2 : ContDiff ℝ 2 (fun s : ℝ ↦ Real.exp (a * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  rw [laplaceBeltrami_eq_laplacian h2 t]
  have hd1 : deriv (fun s : ℝ ↦ Real.exp (a * s)) = fun s ↦ a * Real.exp (a * s) :=
    funext fun s ↦ by
      have h : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (Real.exp (a * s) * (a * 1)) s :=
        ((hasDerivAt_id s).const_mul a).exp
      rw [h.deriv]; ring
  have hd2 : deriv (fun s : ℝ ↦ a * Real.exp (a * s)) t = a ^ 2 * Real.exp (a * t) := by
    have h : HasDerivAt (fun x : ℝ ↦ a * Real.exp (a * x))
        (a * (Real.exp (a * t) * (a * 1))) t :=
      (((hasDerivAt_id t).const_mul a).exp).const_mul a
    rw [h.deriv]; ring
  simp [iteratedDeriv_succ, hd1, hd2]

/-- **Sharp Barta lower bound on horospherical hyperbolic space**
`(ℝ × EuclideanSpace ℝ (Fin m), dt² + e^{2t} g_{ℝ^m})`: applying Barta's theorem to
`v(t, y) = exp (-(m / 2) t)` gives
`m² / 4 ≤ bottomSpectrum _ (WithMetric (horosphericalWarpedMetric m))`. -/
theorem bottomSpectrum_horosphericalWarpedMetric_ge (m : ℕ) :
    (m : ℝ) ^ 2 / 4 ≤
      bottomSpectrum (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
        (WithMetric (horosphericalWarpedMetric m)) := by
  let g := horosphericalWarpedMetric m
  let I_m := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
  have _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  have _ : Nonempty (WithMetric g) := ⟨WithMetric.toWithMetric g (0, 0)⟩
  have _ : SigmaCompactSpace (WithMetric g) :=
    ⟨⟨fun n ↦ (WithMetric.homeomorph g).symm '' compactCovering _ n,
      fun n ↦ (isCompact_compactCovering _ n).image (WithMetric.homeomorph g).symm.continuous,
      by rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ,
        (WithMetric.homeomorph g).symm.surjective.range_eq]⟩⟩
  let a : ℝ := -(m : ℝ) / 2
  let φ : ℝ → ℝ := fun t ↦ Real.exp (a * t)
  let v₀ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := φ ∘ Prod.fst
  let v : WithMetric g → ℝ := v₀ ∘ WithMetric.ofWithMetric
  have hφ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ φ :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hv₀_smooth : ContMDiff I_m 𝓘(ℝ) ∞ v₀ := hφ_smooth.comp contMDiff_fst
  have hv_smooth : ContMDiff I_m 𝓘(ℝ) 2 v :=
    (hv₀_smooth.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric
  have hv_pos : ∀ q : WithMetric g, 0 < v q := fun q ↦ Real.exp_pos _
  refine le_bottomSpectrum_of_laplaceBeltrami_le (I := I_m) hv_smooth hv_pos fun q ↦ ?_
  let _ : RiemannianBundle (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ TangentSpace I_m p) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I_m ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ TangentSpace I_m p) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hiso : IsLocalRiemannianIsometry I_m I_m
      (WithMetric.ofWithMetric : WithMetric g → ℝ × EuclideanSpace ℝ (Fin m)) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
      fun y u w ↦ (WithMetric.inner_def y u w).symm⟩
  have hlap_eq : laplaceBeltrami I_m v q = laplaceBeltrami I_m v₀ q.ofWithMetric :=
    hiso.laplaceBeltrami_comp (x := q) ((hv₀_smooth.of_le (by simp)) q.ofWithMetric)
  have hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m)) Real.exp :=
    isWarpedProduct_horosphericalWarpedMetric m
  have hlap_v₀ : laplaceBeltrami I_m v₀ q.ofWithMetric =
      -((m : ℝ) ^ 2 / 4) * v₀ q.ofWithMetric := by
    rw [hwarp.laplaceBeltrami_comp_fst
      ((Real.contDiff_exp (n := 1)).contMDiff.mdifferentiable one_ne_zero q.ofWithMetric.1)
      (Real.exp_ne_zero _) ((hφ_smooth.of_le (by simp)) q.ofWithMetric.1),
      laplaceBeltrami_exp_mul_real a q.ofWithMetric.1,
      finrank_euclideanSpace_fin]
    have hgrad_exp : mgradient 𝓘(ℝ, ℝ) Real.exp q.ofWithMetric.1 =
        (NormedSpace.fromTangentSpace q.ofWithMetric.1).symm (Real.exp q.ofWithMetric.1) := by
      simpa [one_mul] using mgradient_exp_mul_real 1 q.ofWithMetric.1
    rw [hgrad_exp, mgradient_exp_mul_real a q.ofWithMetric.1, inner_tangentSpace_vectorSpace]
    change a ^ 2 * Real.exp (a * q.ofWithMetric.1) +
        (m : ℝ) / Real.exp q.ofWithMetric.1 *
          inner ℝ (Real.exp q.ofWithMetric.1) (a * Real.exp (a * q.ofWithMetric.1)) =
      -((m : ℝ) ^ 2 / 4) * Real.exp (a * q.ofWithMetric.1)
    simp only [RCLike.inner_apply, conj_trivial]
    have he : Real.exp q.ofWithMetric.1 ≠ 0 := Real.exp_ne_zero _
    dsimp only [a]
    field_simp [he]
    ring
  rw [hlap_eq, hlap_v₀]
  exact le_rfl

/-- Concrete strictly-positive bottom-spectrum witness: on the horospherical hyperbolic plane
`(ℝ × ℝ, dt² + e^{2t} dy²)`, `1 / 4 ≤ bottomSpectrum`. -/
theorem bottomSpectrum_horosphericalWarpedMetric_one_ge :
    (1 / 4 : ℝ) ≤
      bottomSpectrum (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (WithMetric (horosphericalWarpedMetric 1)) := by
  simpa using bottomSpectrum_horosphericalWarpedMetric_ge 1

/-- The horospherical hyperbolic plane has strictly positive bottom of the $L^2$-spectrum,
separating `bottomSpectrum > 0` from `bottomSpectrum = 0`. -/
theorem bottomSpectrum_horosphericalWarpedMetric_one_pos :
    0 < bottomSpectrum (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (WithMetric (horosphericalWarpedMetric 1)) :=
  lt_of_lt_of_le (by norm_num) bottomSpectrum_horosphericalWarpedMetric_one_ge

end ConcreteWitnesses

end TauCeti.Manifold

end
