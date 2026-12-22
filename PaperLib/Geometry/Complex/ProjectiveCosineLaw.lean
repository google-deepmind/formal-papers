/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MutuallyUnbiased
public import PaperLib.Geometry.Complex.ProjectiveGeodesicDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shirokov's Complex Projective Law of Cosines and Tangent Hermitian Angles

This module develops the intrinsic tangent Hermitian form, angles, and Shirokov's law of cosines
on complex projective space `UnitCurvatureCP d` equipped with the unit-curvature Fubini–Study metric
`g₁ = 2 g_FS` (`1 / 4 ≤ K ≤ 1`):

1. **Intrinsic tangent Hermitian form and angles** (`ComplexProjective.unitCPHerm`,
   `ComplexProjective.unitCPAngleAlpha`, `ComplexProjective.unitCPAngleTheta`,
   `ComplexProjective.unitCPAnglePsi`):
   `h_p(u, v) = g₁(u, v) + i g₁(J_p u, v)`, unitary invariance, product-of-cosines identity
   `cos α = cos θ * cos ψ`, and identification of `h_[u₀](γ₁'(0), γ₂'(0))` with `⟪v₁, v₂⟫_ℂ`.
2. **Shirokov's complex projective law of cosines**
   (`ComplexProjective.cos_dist_unitCPGeodesic_shirokov`):
   `cos (dist (γ₁ a) (γ₂ b)) = cos a cos b + sin a sin b cos α - 2 sin²(a/2) sin²(b/2) sin² θ`.
3. **Cut-locus distance** (`ComplexProjective.cutLocus_dist_eq_two_theta`):
   `dist [v₁] [v₂] = 2 * θ`.

## Main declarations

- `ComplexProjective.unitCPHerm`, `ComplexProjective.unitCPAngleAlpha`,
  `ComplexProjective.unitCPAngleTheta`, `ComplexProjective.unitCPAnglePsi`,
  `ComplexProjective.cos_unitCPAngleAlpha_eq_cos_mul_cos`.
- `ComplexProjective.unitCPHerm_curveVelocity_unitCPGeodesic_zero`:
  `unitCPHerm [u₀] (γ₁'(0)) (γ₂'(0)) = ⟪v₁, v₂⟫_ℂ`.
- `ComplexProjective.cos_dist_unitCPGeodesic_shirokov`: Shirokov's law of cosines.
- `ComplexProjective.cutLocus_dist_eq_two_theta`: distance between cut-locus points `E, X ∈ m_A`.

## References

* Mikhail G. Katz, *Mutually unbiased bases via complex projective trigonometry*,
  arXiv:2405.20873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Finset Function Manifold Matrix
open Module Projectivization Set Topology
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

namespace ComplexProjective
open TauCeti
open TauCeti.Manifold

private abbrev instFinDimRealFinComplexLaw (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexLaw

/-! ### Part 1: Intrinsic Tangent Hermitian Form, Angles, and Velocity Identification -/

section TangentHermitianAngles

/-- The intrinsic Hermitian inner product `h_p(u, v) = g₁(u, v) + i g₁(J_p u, v)` on the tangent
space `T_p (UnitCurvatureCP d)` (conjugate-linear in the first slot and `ℂ`-linear in the
second). -/
def unitCPHerm {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) : ℂ :=
  ⟨inner ℝ u v, inner ℝ (unitCPJ p u) v⟩

/-- Definitional unfolding of `ComplexProjective.unitCPHerm`. -/
theorem unitCPHerm_def {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPHerm p u v = ⟨inner ℝ u v, inner ℝ (unitCPJ p u) v⟩ := rfl

/-- Real part of `unitCPHerm p u v`. -/
@[simp, grind =]
theorem unitCPHerm_re {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    (unitCPHerm p u v).re = inner ℝ u v := rfl

/-- Imaginary part of `unitCPHerm p u v`. -/
@[simp, grind =]
theorem unitCPHerm_im {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    (unitCPHerm p u v).im = inner ℝ (unitCPJ p u) v := rfl

/-- Conjugate symmetry of `unitCPHerm`. -/
theorem conj_unitCPHerm {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    conj (unitCPHerm p u v) = unitCPHerm p v u := by
  apply Complex.ext
  · simp [unitCPHerm_def, real_inner_comm]
  · simp only [unitCPHerm_def, Complex.conj_im, inner_unitCPJ_left, neg_neg]
    rw [real_inner_comm]
    exact inner_unitCPJ_left p v u

/-- `unitCPHerm` is invariant under the unitary isometry action `unitaryUnitCP`. -/
@[simp, grind =]
theorem unitCPHerm_mfderiv_unitaryUnitCP {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (p : UnitCurvatureCP d) (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPHerm (unitaryUnitCP d U p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) p u)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) p v) =
      unitCPHerm p u v := by
  apply Complex.ext
  · simp [unitCPHerm_def, (unitaryUnitCP d U).inner_mfderiv]
  · simp [unitCPHerm_def, ← mfderiv_unitaryUnitCP_unitCPJ, (unitaryUnitCP d U).inner_mfderiv]

/-- Cauchy–Schwarz inequality for `unitCPHerm`: `‖unitCPHerm p u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_unitCPHerm_le {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    ‖unitCPHerm p u v‖ ≤ ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst hu; simp [unitCPHerm_def, Complex.ext_iff]
  · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hcs : inner ℝ u v ^ 2 + inner ℝ (unitCPJ p u) v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have hv_decomp : 0 ≤
          ‖‖u‖ ^ 2 • v - inner ℝ u v • u - inner ℝ (unitCPJ p u) v • unitCPJ p u‖ ^ 2 :=
        sq_nonneg _
      rw [← real_inner_self_eq_norm_sq] at hv_decomp
      have hJu_u : inner ℝ (unitCPJ p u) u = 0 := inner_unitCPJ_self p u
      have hu_Ju : inner ℝ u (unitCPJ p u) = 0 := (real_inner_comm _ _).trans hJu_u
      have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm _ _
      have hvJu : inner ℝ v (unitCPJ p u) = inner ℝ (unitCPJ p u) v := real_inner_comm _ _
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_unitCPJ,
        hJu_u, hu_Ju, hvu, hvJu] at hv_decomp
      have hfac :
          0 ≤ ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 - inner ℝ (unitCPJ p u) v ^ 2) := by
        nlinarith [hv_decomp]
      nlinarith
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, unitCPHerm_re, unitCPHerm_im, mul_pow]
    nlinarith

/-- Riemannian angle `α_p(u, v) = arccos ⟪u, v⟫` between tangent vectors at `p`. -/
def unitCPAngleAlpha {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) : ℝ :=
  Real.arccos (inner ℝ u v)

/-- Definitional unfolding of `ComplexProjective.unitCPAngleAlpha`. -/
theorem unitCPAngleAlpha_def {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPAngleAlpha p u v = Real.arccos (inner ℝ u v) := rfl

/-- Holomorphic (Kähler / complex-line) angle `θ_p(u, v) = arccos ‖h_p(u, v)‖` between tangent
vectors at `p`. -/
def unitCPAngleTheta {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) : ℝ :=
  Real.arccos ‖unitCPHerm p u v‖

/-- Definitional unfolding of `ComplexProjective.unitCPAngleTheta`. -/
theorem unitCPAngleTheta_def {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPAngleTheta p u v = Real.arccos ‖unitCPHerm p u v‖ := rfl

/-- Projection (phase) angle `ψ_p(u, v)` between `u` and the complex-line projection of `v` onto
`ℂ u`: `arccos (Re h_p(u, v) / ‖h_p(u, v)‖)` when `h_p(u, v) ≠ 0`, and `π / 2` otherwise. -/
def unitCPAnglePsi {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) : ℝ :=
  if unitCPHerm p u v = 0 then Real.pi / 2
  else Real.arccos ((unitCPHerm p u v).re / ‖unitCPHerm p u v‖)

/-- Definitional unfolding of `ComplexProjective.unitCPAnglePsi`. -/
theorem unitCPAnglePsi_def {d : ℕ} (p : UnitCurvatureCP d)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    unitCPAnglePsi p u v =
      if unitCPHerm p u v = 0 then Real.pi / 2
      else Real.arccos ((unitCPHerm p u v).re / ‖unitCPHerm p u v‖) := rfl

/-- For unit tangent vectors `u, v ∈ T_p (UnitCurvatureCP d)`, `cos α = ⟪u, v⟫`. -/
@[simp, grind =]
theorem cos_unitCPAngleAlpha {d : ℕ} {p : UnitCurvatureCP d}
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (unitCPAngleAlpha p u v) = inner ℝ u v := by
  have habs : |inner ℝ u v| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  rw [unitCPAngleAlpha_def, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]

/-- For unit tangent vectors `u, v ∈ T_p (UnitCurvatureCP d)`, `cos θ = ‖h_p(u, v)‖`. -/
@[simp, grind =]
theorem cos_unitCPAngleTheta {d : ℕ} {p : UnitCurvatureCP d}
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (unitCPAngleTheta p u v) = ‖unitCPHerm p u v‖ := by
  have hle : ‖unitCPHerm p u v‖ ≤ 1 := by simpa [hu, hv] using norm_unitCPHerm_le p u v
  rw [unitCPAngleTheta_def, Real.cos_arccos (by linarith [norm_nonneg (unitCPHerm p u v)]) hle]

/-- **Spherical projection identity (eq. (2.1)) on `T_p (UnitCurvatureCP d)`**:
`cos α_p(u, v) = cos θ_p(u, v) * cos ψ_p(u, v)` for unit tangent vectors `u, v`. -/
theorem cos_unitCPAngleAlpha_eq_cos_mul_cos {d : ℕ} {p : UnitCurvatureCP d}
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (unitCPAngleAlpha p u v) =
      Real.cos (unitCPAngleTheta p u v) * Real.cos (unitCPAnglePsi p u v) := by
  rw [cos_unitCPAngleAlpha hu hv, cos_unitCPAngleTheta hu hv, unitCPAnglePsi_def]
  by_cases h0 : unitCPHerm p u v = 0
  · simp only [h0, ↓reduceIte, norm_zero, zero_mul]
    exact (congrArg Complex.re h0).trans rfl
  · simp only [h0, ↓reduceIte]
    have hn_pos : 0 < ‖unitCPHerm p u v‖ := norm_pos_iff.mpr h0
    have habs : |(unitCPHerm p u v).re| ≤ ‖unitCPHerm p u v‖ := Complex.abs_re_le_norm _
    have hdiv : |(unitCPHerm p u v).re / ‖unitCPHerm p u v‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact habs
    rw [Real.cos_arccos (abs_le.mp hdiv).1 (abs_le.mp hdiv).2, unitCPHerm_re,
      mul_div_cancel₀ _ hn_pos.ne']

/-- Explicit affine-chart velocity of `unitCPGeodesic` issuing from `e₀` in direction `v ⊥ e₀`. -/
private theorem curveVelocity_unitCPGeodesic_e0 {d : ℕ} {v : EuclideanSpace ℂ (Fin (d + 1))}
    (hv : ‖v‖ = 1)
    (h0v : ⟪(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ) :
        EuclideanSpace ℂ (Fin (d + 1))), v⟫_ℂ = 0) :
    let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let w : Fin d → ℂ := fun j ↦ ((2 : ℝ)⁻¹ : ℂ) * v j.succ
    curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) 0 =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm w) := by
  intro e₀ he₀ w
  have hv0 : v 0 = 0 := by
    rw [EuclideanSpace.inner_single_left] at h0v
    simpa using h0v
  let v_succ : Fin d → ℂ := fun j ↦ v j.succ
  let z : ℝ → Fin d → ℂ := fun t ↦ (Real.tan (t / 2) : ℂ) • v_succ
  have hz0 : z 0 = 0 := by ext j; simp [z]
  have hcos_pos : ∀ t ∈ Ioo (-Real.pi) Real.pi, 0 < Real.cos (t / 2) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ_eq : EqOn (unitCPGeodesic he₀ hv h0v) (unitCPAffineMap 0 ∘ z) (Ioo (-Real.pi) Real.pi) :=
    fun t ht ↦ by
      have hc_ne : (Real.cos (t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcos_pos t ht).ne'
      change unitCPMk (unitCPGeodesicVec e₀ v t) _ =
        WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) 0).symm (z t))
      rw [unitCPMk_def, affineChart_symm_apply]
      congr 1
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(Real.cos (t / 2) : ℂ), ?_⟩
      ext k
      induction k using Fin.cases with
      | zero =>
        simp [unitCPGeodesicVec_def, e₀, hv0]
      | succ j =>
        have hins : Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z t) j.succ = z t j := by
          simpa only [Fin.succAbove_zero] using
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 1 (z t) j
        have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
        rw [Pi.smul_apply, smul_eq_mul, hins]
        simp only [z, v_succ, Pi.smul_apply, smul_eq_mul, unitCPGeodesicVec_def, PiLp.add_apply,
          PiLp.smul_apply, e₀, PiLp.single_apply, hj0, ↓reduceIte, mul_zero, zero_add]
        rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hc_ne]
  have hz_deriv : HasDerivAt z w 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2) 0 := by
      have h := (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ))
      rw [zero_div, Real.cos_zero, one_mul] at h
      exact h
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) 0 0 := by
      have h := (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ))
      rw [zero_div, Real.sin_zero, neg_zero, zero_mul] at h
      exact h
    have hq : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) / Real.cos (t / 2)) ((2 : ℝ)⁻¹) 0 := by
      have h := hs.div hc (by rw [zero_div, Real.cos_zero]; norm_num)
      rw [zero_div, Real.sin_zero, Real.cos_zero,
        show (1 / 2 * 1 - 0 * 0) / 1 ^ 2 = (2 : ℝ)⁻¹ by norm_num] at h
      exact h
    have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2)) ((2 : ℝ)⁻¹) 0 :=
      hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ Real.tan_eq_sin_div_cos (t / 2))
    have hC : HasDerivAt (fun t : ℝ ↦ (Real.tan (t / 2) : ℂ)) (((2 : ℝ)⁻¹ : ℝ) : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 htan
    let w' : Fin d → ℂ := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • v_succ
    have hzd : HasDerivAt z w' 0 := hC.smul_const v_succ
    have hw' : w' = w := by ext j; simp [w', w, v_succ]
    exact hw' ▸ hzd
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hvel_congr : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) 0 =
      curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0 ∘ z) 0 :=
    Filter.EventuallyEq.curveVelocity_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h0_mem) hγ_eq)
  have hcv : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0 ∘ z) 0 =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) (z 0)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) z 0) := by
    have h := TauCeti.Manifold.curveVelocityWithin_map
      ((contMDiff_unitCPAffineMap (d := d) 0).mdifferentiable (by simp) (z 0))
      uniqueDiffWithinAt_univ hz_deriv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
  rw [hvel_congr, hcv]
  have hz_vel : curveVelocity 𝓘(ℝ, Fin d → ℂ) z 0 =
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (z 0)).symm w := by
    rw [TauCeti.Manifold.curveVelocity_eq_deriv, hz_deriv.deriv]; rfl
  rw [hz_vel]
  generalize hq : z 0 = q at hz0 ⊢
  subst hz0; rfl

/-- In the `0`-th affine chart at `0`, `unitCPHerm` matches `4 * ⟪x, y⟫_ℂ` (conjugate-linear in the
first argument, `ℂ`-linear in the second). -/
private theorem unitCPHerm_unitCPAffineMap_zero {d : ℕ} (x y : Fin d → ℂ) :
    unitCPHerm (unitCPAffineMap (d := d) 0 0)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm x))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm y)) =
      4 * ∑ j : Fin d, conj (x j) * y j := by
  have hJ : unitCPJ (unitCPAffineMap (d := d) 0 0)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm x)) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm (Complex.I • x)) := by
    have hf := isLocalDiffeomorph_affineChart_symm (d := d) 0
    have hJ' := isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hf.contMDiff.mdifferentiable (by simp))
    have hcomm :=
      (isPseudoholomorphic_iff.mp hJ' 0).mfderiv_apply_commute
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm x)
    have ha := (hf.restrictScalars ℝ).contMDiff.mdifferentiable (by simp) 0
    have hmf (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)) :
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0 u =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
            (WithMetric.toWithMetric (fubiniStudyUnitMetric d))
            ((affineChart (K := ℂ) 0).symm 0)
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (affineChart (K := ℂ) 0).symm 0 u) := by
      have hc := mfderiv_comp 0
        (WithMetric.hasMFDerivAt_toWithMetric (g := fubiniStudyUnitMetric d)
          ((affineChart (K := ℂ) 0).symm 0)).mdifferentiableAt ha
      change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric (fubiniStudyUnitMetric d) ∘ (affineChart (K := ℂ) 0).symm) 0 u = _
      rw [hc, ContinuousLinearMap.comp_apply]
    have hI : (SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) (Fin d → ℂ))
        (0 : Fin d → ℂ) ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm x) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm (Complex.I • x) :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin d → ℂ) 0 _
    rw [unitCPJ_def, hmf, hmf, unitCPAffineMap_def, WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, ← hcomm, hI]
  apply Complex.ext
  · rw [unitCPHerm_re, unitCPAffineMap_inner_mfderiv]
    simp only [ContinuousLinearEquiv.apply_symm_apply, fsMetric_zero, fsHinner_def,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.re_sum, zero_mul, sub_zero]
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · rw [unitCPHerm_im, hJ, unitCPAffineMap_inner_mfderiv]
    simp only [ContinuousLinearEquiv.apply_symm_apply, fsMetric_zero, fsHinner_def, Complex.re_sum]
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring

/-- **Velocity–direction Hermitian correspondence**: for orthonormal `(u₀, v₁)` and `(u₀, v₂)` in
`ℂ^{d+1}`, the intrinsic tangent Hermitian inner product of the initial velocities of
`γ₁ = unitCPGeodesic hu₀ hv₁ h₁` and `γ₂ = unitCPGeodesic hu₀ hv₂ h₂` at `[u₀]` equals
`⟪v₁, v₂⟫_ℂ`. -/
theorem unitCPHerm_curveVelocity_unitCPGeodesic_zero {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) :
    let γ₁ := unitCPGeodesic hu₀ hv₁ h₁
    let γ₂ := unitCPGeodesic hu₀ hv₂ h₂
    unitCPHerm (unitCPMk u₀ (by intro h; simp [h] at hu₀))
      (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) _ (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0))
      (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) _ (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)) =
      ⟪v₁, v₂⟫_ℂ := by
  intro γ₁ γ₂
  let p := unitCPMk u₀ (by intro h; simp [h] at hu₀)
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    have h0 := EuclideanSpace.norm_sq_eq u₀
    have h1 := EuclideanSpace.norm_sq_eq v₁
    rw [hu₀, one_pow, Fin.sum_univ_one] at h0
    rw [hv₁, one_pow, Fin.sum_univ_one] at h1
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply] at h₁
    have hm := congrArg norm h₁
    simp only [norm_mul, norm_zero, RCLike.norm_conj] at hm
    rcases mul_eq_zero.mp hm with h | h
    · rw [h] at h1; norm_num at h1
    · rw [h] at h0; norm_num at h0
  obtain ⟨U, hU0, -⟩ := exists_unitary_pair hd hu₀ hv₁ h₁
  let Uinv : Matrix.unitaryGroup (Fin (d + 1)) ℂ := U⁻¹
  let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let w₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
    WithLp.toLp 2 ((Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v₁)
  let w₂ : EuclideanSpace ℂ (Fin (d + 1)) :=
    WithLp.toLp 2 ((Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v₂)
  have hUinv_u0 : WithLp.toLp 2 ((Uinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      WithLp.ofLp u₀) = e₀ := by
    rw [← hU0]
    apply WithLp.ofLp_injective 2
    change (star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) *ᵥ
      ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ e₀.ofLp) = e₀.ofLp
    rw [Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem U.property, Matrix.one_mulVec]
  have hUw₁ : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      WithLp.ofLp w₁) = v₁ := by
    apply WithLp.ofLp_injective 2
    change (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      ((star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) *ᵥ v₁.ofLp) = v₁.ofLp
    rw [Matrix.mulVec_mulVec, Unitary.mul_star_self_of_mem U.property, Matrix.one_mulVec]
  have hUw₂ : WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      WithLp.ofLp w₂) = v₂ := by
    apply WithLp.ofLp_injective 2
    change (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      ((star (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) *ᵥ v₂.ofLp) = v₂.ofLp
    rw [Matrix.mulVec_mulVec, Unitary.mul_star_self_of_mem U.property, Matrix.one_mulVec]
  have hw₁ : ‖w₁‖ = 1 := (norm_unitary_mulVec Uinv v₁).trans hv₁
  have hw₂ : ‖w₂‖ = 1 := (norm_unitary_mulVec Uinv v₂).trans hv₂
  have he₀w₁ : ⟪e₀, w₁⟫_ℂ = 0 := by rw [← hUinv_u0, inner_unitary_mulVec, h₁]
  have he₀w₂ : ⟪e₀, w₂⟫_ℂ = 0 := by rw [← hUinv_u0, inner_unitary_mulVec, h₂]
  have hw₁w₂ : ⟪w₁, w₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := inner_unitary_mulVec Uinv v₁ v₂
  let δ₁ := unitCPGeodesic he₀ hw₁ he₀w₁
  let δ₂ := unitCPGeodesic he₀ hw₂ he₀w₂
  have hγ₁_eq : γ₁ = unitaryUnitCP d U ∘ δ₁ := by
    funext t
    simp only [Function.comp_apply, δ₁, unitaryUnitCP_comp_unitCPGeodesic]
    dsimp only [γ₁]
    congr 1
    · exact hU0.symm
    · exact hUw₁.symm
  have hγ₂_eq : γ₂ = unitaryUnitCP d U ∘ δ₂ := by
    funext t
    simp only [Function.comp_apply, δ₂, unitaryUnitCP_comp_unitCPGeodesic]
    dsimp only [γ₂]
    congr 1
    · exact hU0.symm
    · exact hUw₂.symm
  have hcast_vel (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : ‖v‖ = 1) (h0v : ⟪e₀, v⟫_ℂ = 0)
      (hU0_mk : unitaryUnitCP d U (unitCPGeodesic he₀ hv h0v 0) = p) :
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitaryUnitCP d U ∘ unitCPGeodesic he₀ hv h0v) 0) p
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ unitCPGeodesic he₀ hv h0v) 0) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U (unitCPAffineMap 0 0)) p
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (unitCPAffineMap 0 0)
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
              ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm
                (fun j ↦ ((2 : ℝ)⁻¹ : ℂ) * v j.succ)))) := by
    have hmap : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ unitCPGeodesic he₀ hv h0v) 0 =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (unitCPGeodesic he₀ hv h0v 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) 0) := by
      have h := TauCeti.Manifold.curveVelocityWithin_map
        ((unitaryUnitCP d U).mdifferentiableAt _) uniqueDiffWithinAt_univ
        ((isGeodesicCurve_iff.mp (isGeodesicCurve_unitCPGeodesic he₀ hv h0v)).1.mdifferentiable
          (by norm_num) 0).mdifferentiableWithinAt
      simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
    rw [hmap]
    have hp0 : unitCPGeodesic he₀ hv h0v 0 = unitCPAffineMap 0 0 := by
      rw [unitCPGeodesic_zero, ← unitCPBasepoint_eq_mk, unitCPAffineMap_zero_apply_zero]
    have hvel := curveVelocity_unitCPGeodesic_e0 hv h0v
    apply eq_of_heq
    have h1 := TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ))
      (hU0_mk : (unitaryUnitCP d U ∘ unitCPGeodesic he₀ hv h0v) 0 = p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (unitCPGeodesic he₀ hv h0v 0)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic he₀ hv h0v) 0))
    have h2 := TauCeti.heq_tangentSpaceCast (I := 𝓘(ℝ, Fin d → ℂ))
      (show unitaryUnitCP d U (unitCPAffineMap 0 0) = p by rw [← hp0]; exact hU0_mk)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (unitCPAffineMap 0 0)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm
            (fun j ↦ ((2 : ℝ)⁻¹ : ℂ) * v j.succ))))
    refine h1.trans (HEq.trans ?_ h2.symm)
    rw [hvel]
    generalize hq : unitCPGeodesic he₀ hv h0v 0 = q at hp0 ⊢
    subst hp0; rfl
  have hU0_eq : unitaryUnitCP d U (unitCPAffineMap 0 0) = p := by
    rw [unitCPAffineMap_zero_apply_zero, unitCPBasepoint_eq_mk, unitaryUnitCP_mk]
    simp only [p, hU0]
  have hU0_δ₁ : unitaryUnitCP d U (δ₁ 0) = p := by
    dsimp only [δ₁]
    rw [unitCPGeodesic_zero, ← unitCPBasepoint_eq_mk, ← unitCPAffineMap_zero_apply_zero, hU0_eq]
  have hU0_δ₂ : unitaryUnitCP d U (δ₂ 0) = p := by
    dsimp only [δ₂]
    rw [unitCPGeodesic_zero, ← unitCPBasepoint_eq_mk, ← unitCPAffineMap_zero_apply_zero, hU0_eq]
  have hcast_herm : ∀ (q₁ q₂ : UnitCurvatureCP d) (hq : q₁ = q₂)
      (a b : TangentSpace 𝓘(ℝ, Fin d → ℂ) q₁),
      unitCPHerm q₂ (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) q₁ q₂ a)
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) q₁ q₂ b) = unitCPHerm q₁ a b := by
    rintro q₁ _ rfl a b; rfl
  have hcast_eq :
      unitCPHerm p
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0))
        (tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)) =
      unitCPHerm (unitCPAffineMap (d := d) 0 0)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm
            (fun j ↦ ((2 : ℝ)⁻¹ : ℂ) * w₁ j.succ)))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) 0
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ)).symm
            (fun j ↦ ((2 : ℝ)⁻¹ : ℂ) * w₂ j.succ))) := by
    have h1 := hcast_vel w₁ hw₁ he₀w₁ hU0_δ₁
    have h2 := hcast_vel w₂ hw₂ he₀w₂ hU0_δ₂
    have hcast1 : tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitaryUnitCP d U ∘ δ₁) 0) p
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ δ₁) 0) := by
      rw [hγ₁_eq]
    have hcast2 : tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0) =
        tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) ((unitaryUnitCP d U ∘ δ₂) 0) p
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ δ₂) 0) := by
      rw [hγ₂_eq]
    rw [hcast1, hcast2, h1, h2, hcast_herm _ _ hU0_eq, unitCPHerm_mfderiv_unitaryUnitCP]
  rw [hcast_eq, unitCPHerm_unitCPAffineMap_zero, ← hw₁w₂, PiLp.inner_apply, Fin.sum_univ_succ]
  have hw₁0 : w₁ 0 = 0 := by rw [EuclideanSpace.inner_single_left] at he₀w₁; simpa using he₀w₁
  simp only [hw₁0, RCLike.inner_apply, map_zero, mul_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (4 : ℂ) * (conj (((2 : ℝ)⁻¹ : ℂ)) * ((2 : ℝ)⁻¹ : ℂ)) = 1 := by
    simp only [Complex.ofReal_ofNat, map_inv₀, map_ofNat]; norm_num
  rw [map_mul]
  linear_combination (conj (w₁ j.succ) * w₂ j.succ) * h2

end TangentHermitianAngles

/-! ### Part 2: Shirokov's Complex Projective Law of Cosines -/

section ShirokovLawOfCosines

private lemma norm_tangentSpaceCast_curveVelocity_unitCPGeodesic_zero {d : ℕ}
    {u₀ v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u₀, v⟫_ℂ = 0) :
    let p := unitCPMk u₀ (by intro h0; simp [h0] at hu₀)
    let γ := unitCPGeodesic hu₀ hv h
    ‖tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ 0)‖ = 1 := by
  intro p γ
  have h0 : γ 0 = p := unitCPGeodesic_zero hu₀ hv h
  have hspd : ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) γ 0‖ = 1 :=
    norm_curveVelocity_unitCPGeodesic hu₀ hv h 0
  generalize hq : γ 0 = q at h0 hspd ⊢
  subst h0
  simpa [tangentSpaceCast] using hspd

/-- **Shirokov's complex projective law of cosines (eq. (2.2))**:
for unit vectors `u₀` and `v₁, v₂ ∈ u₀ᗮ` in `ℂ^{d+1}`, let `γ₁ = unitCPGeodesic hu₀ hv₁ h₁`,
`γ₂ = unitCPGeodesic hu₀ hv₂ h₂`, and let `α, θ` be the intrinsic tangent Riemannian and
holomorphic angles between `γ₁'(0)` and `γ₂'(0)` at `p = [u₀]`. Then for all `a, b : ℝ`:
`cos (dist (γ₁ a) (γ₂ b)) = cos a cos b + sin a sin b cos α - 2 sin(a/2)² sin(b/2)² sin θ²`. -/
theorem cos_dist_unitCPGeodesic_shirokov {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) (a b : ℝ) :
    let p := unitCPMk u₀ (by intro h; simp [h] at hu₀)
    let γ₁ := unitCPGeodesic hu₀ hv₁ h₁
    let γ₂ := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)
    let α := unitCPAngleAlpha p u₁ u₂
    let θ := unitCPAngleTheta p u₁ u₂
    Real.cos (dist (γ₁ a) (γ₂ b)) =
      Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos α -
        2 * Real.sin (a / 2) ^ 2 * Real.sin (b / 2) ^ 2 * Real.sin θ ^ 2 := by
  intro p γ₁ γ₂ u₁ u₂ α θ
  have hherm : unitCPHerm p u₁ u₂ = ⟪v₁, v₂⟫_ℂ :=
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₂ h₁ h₂
  have hu₁_norm : ‖u₁‖ = 1 := norm_tangentSpaceCast_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ h₁
  have hu₂_norm : ‖u₂‖ = 1 := norm_tangentSpaceCast_curveVelocity_unitCPGeodesic_zero hu₀ hv₂ h₂
  have hcos_α : Real.cos α = (⟪v₁, v₂⟫_ℂ).re := by
    rw [show α = unitCPAngleAlpha p u₁ u₂ from rfl, cos_unitCPAngleAlpha hu₁_norm hu₂_norm,
      ← unitCPHerm_re, hherm]
  have hcos_θ : Real.cos θ = ‖⟪v₁, v₂⟫_ℂ‖ := by
    rw [show θ = unitCPAngleTheta p u₁ u₂ from rfl, cos_unitCPAngleTheta hu₁_norm hu₂_norm, hherm]
  have hsin_θ_sq : Real.sin θ ^ 2 = 1 - ‖⟪v₁, v₂⟫_ℂ‖ ^ 2 := by
    rw [← hcos_θ]; linarith [Real.cos_sq_add_sin_sq θ]
  have hw₁_norm : ‖unitCPGeodesicVec u₀ v₁ a‖ = 1 := norm_unitCPGeodesicVec hu₀ hv₁ h₁ a
  have hw₂_norm : ‖unitCPGeodesicVec u₀ v₂ b‖ = 1 := norm_unitCPGeodesicVec hu₀ hv₂ h₂ b
  have hdist : Real.cos (dist (γ₁ a) (γ₂ b)) =
      2 * ‖⟪unitCPGeodesicVec u₀ v₁ a, unitCPGeodesicVec u₀ v₂ b⟫_ℂ‖ ^ 2 - 1 :=
    cos_dist_unitCP hw₁_norm hw₂_norm
  have hvu₁ : ⟪v₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h₁, map_zero]
  have hinner_w : ⟪unitCPGeodesicVec u₀ v₁ a, unitCPGeodesicVec u₀ v₂ b⟫_ℂ =
      ((Real.cos (a / 2) * Real.cos (b / 2) : ℝ) : ℂ) +
        ((Real.sin (a / 2) * Real.sin (b / 2) : ℝ) : ℂ) * ⟪v₁, v₂⟫_ℂ := by
    rw [unitCPGeodesicVec_def, unitCPGeodesicVec_def,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu₀, h₂, hvu₁, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hnorm_sq_w : ‖⟪unitCPGeodesicVec u₀ v₁ a, unitCPGeodesicVec u₀ v₂ b⟫_ℂ‖ ^ 2 =
      (Real.cos (a / 2) * Real.cos (b / 2)) ^ 2 +
        2 * (Real.cos (a / 2) * Real.sin (a / 2)) * (Real.cos (b / 2) * Real.sin (b / 2)) *
          (⟪v₁, v₂⟫_ℂ).re +
        (Real.sin (a / 2) * Real.sin (b / 2)) ^ 2 * ‖⟪v₁, v₂⟫_ℂ‖ ^ 2 := by
    rw [hinner_w, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hns : (⟪v₁, v₂⟫_ℂ).re ^ 2 + (⟪v₁, v₂⟫_ℂ).im ^ 2 = ‖⟪v₁, v₂⟫_ℂ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
    nlinarith [hns]
  have hcos_a : Real.cos a = Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (a / 2)
  have hcos_b : Real.cos b = Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (b / 2)
  have hsin_a : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    simpa [two_mul] using Real.sin_two_mul (a / 2)
  have hsin_b : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by
    simpa [two_mul] using Real.sin_two_mul (b / 2)
  have ha1 : Real.cos (a / 2) ^ 2 + Real.sin (a / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (a / 2)
  have hb1 : Real.cos (b / 2) ^ 2 + Real.sin (b / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (b / 2)
  rw [hdist, hnorm_sq_w, hcos_α, hsin_θ_sq, hcos_a, hcos_b, hsin_a, hsin_b]
  nlinarith [ha1, hb1]

private theorem cos_sin_unitCPAngles_geodesic_zero {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) :
    let p := unitCPMk u₀ (by intro h; simp [h] at hu₀)
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p := tangentSpaceCast 𝓘(ℝ, Fin d → ℂ)
      (unitCPGeodesic hu₀ hv₁ h₁ 0) p
      (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic hu₀ hv₁ h₁) 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p := tangentSpaceCast 𝓘(ℝ, Fin d → ℂ)
      (unitCPGeodesic hu₀ hv₂ h₂ 0) p
      (curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic hu₀ hv₂ h₂) 0)
    Real.cos (unitCPAngleAlpha p u₁ u₂) =
        Real.cos (InnerProductGeometry.hermitianRealAngle v₁ v₂) ∧
      Real.sin (unitCPAngleTheta p u₁ u₂) ^ 2 =
        Real.sin (InnerProductGeometry.hermitianAngle v₁ v₂) ^ 2 := by
  intro p u₁ u₂
  have hherm : unitCPHerm p u₁ u₂ = ⟪v₁, v₂⟫_ℂ :=
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₂ h₁ h₂
  have hu₁ : ‖u₁‖ = 1 := norm_tangentSpaceCast_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ h₁
  have hu₂ : ‖u₂‖ = 1 := norm_tangentSpaceCast_curveVelocity_unitCPGeodesic_zero hu₀ hv₂ h₂
  refine ⟨?_, ?_⟩
  · rw [cos_unitCPAngleAlpha hu₁ hu₂, ← unitCPHerm_re, hherm,
      InnerProductGeometry.cos_hermitianRealAngle hv₁ hv₂]
  · have hc1 := cos_unitCPAngleTheta hu₁ hu₂
    rw [hherm] at hc1
    have hc2 := InnerProductGeometry.cos_hermitianAngle hv₁ hv₂
    have hs1 : Real.sin (unitCPAngleTheta p u₁ u₂) ^ 2 = 1 - ‖⟪v₁, v₂⟫_ℂ‖ ^ 2 := by
      rw [← hc1]; linarith [Real.cos_sq_add_sin_sq (unitCPAngleTheta p u₁ u₂)]
    have hs2 : Real.sin (InnerProductGeometry.hermitianAngle v₁ v₂) ^ 2 = 1 - ‖⟪v₁, v₂⟫_ℂ‖ ^ 2 := by
      rw [← hc2]; linarith [Real.cos_sq_add_sin_sq (InnerProductGeometry.hermitianAngle v₁ v₂)]
    rw [hs1, hs2]

/-- Vector-form version of Shirokov's law of cosines in terms of `hermitianRealAngle` and
`hermitianAngle` of unit vectors `v₁, v₂ ∈ u₀ᗮ`. -/
theorem cos_dist_unitCPGeodesic_shirokov_vec {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) (a b : ℝ) :
    Real.cos (dist (unitCPGeodesic hu₀ hv₁ h₁ a) (unitCPGeodesic hu₀ hv₂ h₂ b)) =
      Real.cos a * Real.cos b +
        Real.sin a * Real.sin b * Real.cos (InnerProductGeometry.hermitianRealAngle v₁ v₂) -
        2 * Real.sin (a / 2) ^ 2 * Real.sin (b / 2) ^ 2 *
          Real.sin (InnerProductGeometry.hermitianAngle v₁ v₂) ^ 2 := by
  have ⟨hα, hθ⟩ := cos_sin_unitCPAngles_geodesic_zero hu₀ hv₁ hv₂ h₁ h₂
  have hsh := cos_dist_unitCPGeodesic_shirokov hu₀ hv₁ hv₂ h₁ h₂ a b
  dsimp only at hα hθ hsh
  rw [hsh, hα, hθ]

end ShirokovLawOfCosines

/-! ### Part 3: Cut-Locus Triangle Parallel Transport and `ℝℙ²` Holonomy -/

section ParallelTransportAndHolonomy

/-- **Cut-locus distance equals `2 θ`**: for unit vectors `v₁, v₂ ∈ u₀ᗮ` in `ℂ^{d+1}`,
`dist [v₁] [v₂] = 2 * unitCPAngleTheta [u₀] (γ₁'(0)) (γ₂'(0))`. -/
theorem cutLocus_dist_eq_two_theta {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) :
    let p := unitCPMk u₀ (by intro h; simp [h] at hu₀)
    let γ₁ := unitCPGeodesic hu₀ hv₁ h₁
    let γ₂ := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) p :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) p (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)
    dist (unitCPMk v₁ (by intro h; simp [h] at hv₁))
      (unitCPMk v₂ (by intro h; simp [h] at hv₂)) =
      2 * unitCPAngleTheta p u₁ u₂ := by
  intro p γ₁ γ₂ u₁ u₂
  rw [dist_unitCP_eq hv₁ hv₂, unitCPAngleTheta_def,
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₂ h₁ h₂]

end ParallelTransportAndHolonomy

end ComplexProjective
