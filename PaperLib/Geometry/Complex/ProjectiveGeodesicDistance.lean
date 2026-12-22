/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.UnitFubiniStudy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Energy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Explicit Closed Geodesics and Exact Intrinsic Distance on `UnitCurvatureCP d`

This module constructs explicit unit-speed closed geodesics of period `2 π` on `UnitCurvatureCP d`
(complex projective space `ℂℙᵈ` with the unit-curvature Fubini–Study metric `g₁ = 2 g_FS`) and
proves that the exact intrinsic Riemannian distance is
`dist [u] [v] = 2 * Real.arccos ‖⟪u, v⟫_ℂ‖ ∈ [0, π]`.

## Main declarations

- `ComplexProjective.unitCPGeodesicVec`, `ComplexProjective.unitCPGeodesic`: explicit unit-speed
  closed geodesic `t ↦ [cos (t / 2) • u + sin (t / 2) • v]` for an orthonormal pair `(u, v)` in
  `ℂ^{d+1}`.
- `ComplexProjective.isGeodesicCurve_unitCPGeodesic`,
  `ComplexProjective.norm_curveVelocity_unitCPGeodesic`,
  `ComplexProjective.unitCPGeodesic_add_two_pi`,
  `ComplexProjective.unitaryUnitCP_comp_unitCPGeodesic`: geodesic equation, unit speed,
  periodicity `2 π`, and `U(d + 1)`-equivariance.
- `ComplexProjective.riemannianEDist_unitCP_eq`, `ComplexProjective.dist_unitCP_eq`,
  `ComplexProjective.dist_unitCP_le_pi`, `ComplexProjective.cos_dist_unitCP_div_two`,
  `ComplexProjective.cos_dist_unitCP`, `ComplexProjective.dist_unitCP_eq_pi_iff`,
  `ComplexProjective.dist_unitCPGeodesic_zero`, `ComplexProjective.diam_unitCP_eq_pi`: exact
  Riemannian distance and diameter `π`.

## References

* Mikhail G. Katz, *Mutually unbiased bases via complex projective trigonometry*,
  arXiv:2405.20873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Finset Function Manifold Matrix
open MeasureTheory Module Projectivization Set Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

namespace ComplexProjective
open TauCeti
open TauCeti.Manifold

private abbrev instFinDimRealFinComplexGeod (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexGeod

/-! ### Part 1: Explicit Unit-Speed Closed Geodesics -/

section ExplicitGeodesics

/-- Auxiliary unit vector `cos (t / 2) • u + sin (t / 2) • v` in `ℂ^{d+1}` for an orthonormal
pair `(u, v)`. -/
def unitCPGeodesicVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin (d + 1))) (t : ℝ) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  (Real.cos (t / 2) : ℂ) • u + (Real.sin (t / 2) : ℂ) • v

/-- Definitional unfolding of `ComplexProjective.unitCPGeodesicVec`. -/
theorem unitCPGeodesicVec_def {d : ℕ} (u v : EuclideanSpace ℂ (Fin (d + 1))) (t : ℝ) :
    unitCPGeodesicVec u v t = (Real.cos (t / 2) : ℂ) • u + (Real.sin (t / 2) : ℂ) • v := rfl

/-- `unitCPGeodesicVec u v t` has unit norm when `u, v` are orthonormal. -/
theorem norm_unitCPGeodesicVec {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) :
    ‖unitCPGeodesicVec u v t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hinner : ⟪unitCPGeodesicVec u v t, unitCPGeodesicVec u v t⟫_ℂ = 1 := by
    rw [unitCPGeodesicVec_def, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      huv, hvu, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv]
    simp only [mul_zero, add_zero, zero_add, Complex.conj_ofReal, RCLike.ofReal_one, one_pow,
      mul_one]
    have htrig : Real.cos (t / 2) * Real.cos (t / 2) + Real.sin (t / 2) * Real.sin (t / 2) = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) htrig
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖unitCPGeodesicVec u v t‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hinner
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  simpa using hsq

/-- `unitCPGeodesicVec u v t` is nonzero when `u, v` are orthonormal. -/
theorem unitCPGeodesicVec_ne_zero {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) :
    unitCPGeodesicVec u v t ≠ 0 := by
  intro h
  have hn := norm_unitCPGeodesicVec hu hv huv t
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Explicit unit-speed closed geodesic `t ↦ [cos (t / 2) • u + sin (t / 2) • v]` in
`UnitCurvatureCP d` associated to an orthonormal pair `(u, v)`. -/
def unitCPGeodesic {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) : UnitCurvatureCP d :=
  unitCPMk (unitCPGeodesicVec u v t) (unitCPGeodesicVec_ne_zero hu hv huv t)

/-- Definitional unfolding of `ComplexProjective.unitCPGeodesic`. -/
theorem unitCPGeodesic_def {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) :
    unitCPGeodesic hu hv huv t =
      unitCPMk (unitCPGeodesicVec u v t) (unitCPGeodesicVec_ne_zero hu hv huv t) := rfl

/-- At `t = 0`, `unitCPGeodesic hu hv huv 0 = [u]`. -/
@[simp, grind =]
theorem unitCPGeodesic_zero {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    unitCPGeodesic hu hv huv 0 = unitCPMk u (by intro h; simp [h] at hu) := by
  rw [unitCPGeodesic_def, unitCPMk_eq_iff]
  exact ⟨1, one_ne_zero, by simp [unitCPGeodesicVec_def]⟩

/-- At `t = π`, `unitCPGeodesic hu hv huv π = [v]`. -/
@[simp, grind =]
theorem unitCPGeodesic_pi {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    unitCPGeodesic hu hv huv Real.pi = unitCPMk v (by intro h; simp [h] at hv) := by
  rw [unitCPGeodesic_def, unitCPMk_eq_iff]
  exact ⟨1, one_ne_zero, by simp [unitCPGeodesicVec_def]⟩

/-- Periodicity `γ(t + 2 π) = γ(t)`. -/
@[simp, grind =]
theorem unitCPGeodesic_add_two_pi {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) :
    unitCPGeodesic hu hv huv (t + 2 * Real.pi) = unitCPGeodesic hu hv huv t := by
  rw [unitCPGeodesic_def, unitCPGeodesic_def, unitCPMk_eq_iff]
  refine ⟨-1, by norm_num, ?_⟩
  have hdiv : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  simp only [unitCPGeodesicVec_def, hdiv, Real.cos_add_pi, Real.sin_add_pi, Complex.ofReal_neg,
    neg_smul, one_smul, neg_add, _root_.neg_neg]

/-- Unitary equivariance of `unitCPGeodesic`. -/
theorem unitaryUnitCP_comp_unitCPGeodesic {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    {u v : EuclideanSpace ℂ (Fin (d + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    (t : ℝ) :
    let u' : EuclideanSpace ℂ (Fin (d + 1)) :=
      WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp u)
    let v' : EuclideanSpace ℂ (Fin (d + 1)) :=
      WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v)
    have hu' : ‖u'‖ = 1 := (norm_unitary_mulVec U u).trans hu
    have hv' : ‖v'‖ = 1 := (norm_unitary_mulVec U v).trans hv
    have huv' : ⟪u', v'⟫_ℂ = 0 := (inner_unitary_mulVec U u v).trans huv
    unitaryUnitCP d U (unitCPGeodesic hu hv huv t) = unitCPGeodesic hu' hv' huv' t := by
  intro u' v' hu' hv' huv'
  rw [unitCPGeodesic_def, unitaryUnitCP_mk, unitCPGeodesic_def, unitCPMk_eq_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  ext i
  simp [unitCPGeodesicVec_def, u', v', Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Planar rotation unitary matrix in the `(0, 1)` plane by angle `θ`. -/
private def unitaryRot01 {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) : Matrix.unitaryGroup (Fin (d + 1)) ℂ :=
  let i₀ : Fin (d + 1) := 0
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let c : ℂ := Real.cos θ
  let s : ℂ := Real.sin θ
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun r col ↦
    if r = i₀ ∧ col = i₀ then c
    else if r = i₀ ∧ col = i₁ then -s
    else if r = i₁ ∧ col = i₀ then s
    else if r = i₁ ∧ col = i₁ then c
    else if r = col then 1 else 0
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hc_conj : star c = c := Complex.conj_ofReal _
  have hs_conj : star s = s := Complex.conj_ofReal _
  have htrig : c * c + s * s = 1 := by
    have h : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    simpa only [c, s, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) h
  have hmem : M ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hstar (r col : Fin (d + 1)) : (star M) r col = star (M col r) := rfl
    simp_rw [hstar]
    by_cases ha0 : a = i₀
    · subst ha0
      by_cases hb0 : b = i₀
      · subst hb0
        rw [ite_eq_left rfl, Finset.sum_eq_add i₀ i₁ h01]
        · simp [M, h01, h01.symm, hc_conj, hs_conj, htrig]
        · intro k _ hk; simp [M, hk.1, hk.2]
        · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · by_cases hb1 : b = i₁
        · subst hb1
          rw [ite_eq_right h01, Finset.sum_eq_add i₀ i₁ h01]
          · simp [M, h01, h01.symm, hc_conj, hs_conj]; ring
          · intro k _ hk; simp [M, hk.1, hk.2]
          · intro h; exact absurd (Finset.mem_univ i₀) h
          · intro h; exact absurd (Finset.mem_univ i₁) h
        · rw [ite_eq_right (Ne.symm hb0)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk0 : k = i₀
          · subst hk0; simp [M, hb0, hb1, Ne.symm hb0, h01]
          · by_cases hk1 : k = i₁
            · subst hk1; simp [M, hb0, hb1, Ne.symm hb1, h01, h01.symm]
            · simp [M, hk0, hk1]
    · by_cases ha1 : a = i₁
      · subst ha1
        by_cases hb0 : b = i₀
        · subst hb0
          rw [ite_eq_right h01.symm, Finset.sum_eq_add i₀ i₁ h01]
          · simp [M, h01, h01.symm, hc_conj, hs_conj]; ring
          · intro k _ hk; simp [M, hk.1, hk.2]
          · intro h; exact absurd (Finset.mem_univ i₀) h
          · intro h; exact absurd (Finset.mem_univ i₁) h
        · by_cases hb1 : b = i₁
          · subst hb1
            rw [ite_eq_left rfl, Finset.sum_eq_add i₀ i₁ h01]
            · simp [M, h01.symm, hc_conj, hs_conj]
              linear_combination htrig
            · intro k _ hk; simp [M, hk.1, hk.2]
            · intro h; exact absurd (Finset.mem_univ i₀) h
            · intro h; exact absurd (Finset.mem_univ i₁) h
          · rw [ite_eq_right (Ne.symm hb1)]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hk0 : k = i₀
            · subst hk0; simp [M, hb0, hb1, Ne.symm hb0, h01]
            · by_cases hk1 : k = i₁
              · subst hk1; simp [M, hb0, hb1, Ne.symm hb1, h01.symm]
              · simp [M, hk0, hk1]
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp [M, ha0, ha1]
          · simp [M, ha0, ha1, hab]
        · intro k _ hka
          by_cases hk0 : k = i₀
          · subst hk0; simp [M, ha0, ha1, Ne.symm ha0]
          · by_cases hk1 : k = i₁
            · subst hk1; simp [M, ha0, ha1, Ne.symm ha1]
            · simp [M, hk0, hk1, hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
  ⟨M, hmem⟩

private lemma norm_single_unit {d : ℕ} (k : Fin (d + 1)) :
    ‖(EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma inner_single_zero_one {d : ℕ} (hd : 1 ≤ d) :
    ⟪(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ) : EuclideanSpace ℂ (Fin (d + 1))),
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [Fin.ext_iff]

private theorem stdGeodesic_geod_and_speed_Ioo {d : ℕ} (hd : 1 ≤ d) :
    IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ)
        (unitCPGeodesic (norm_single_unit (d := d) 0)
          (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd))
        (Ioo (-Real.pi) Real.pi) ∧
      ∀ t ∈ Ioo (-Real.pi) Real.pi,
        ‖curveVelocity 𝓘(ℝ, Fin d → ℂ)
          (unitCPGeodesic (norm_single_unit (d := d) 0)
            (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd)) t‖ = 1 := by
  let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
    EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
  let γ : ℝ → UnitCurvatureCP d :=
    unitCPGeodesic (norm_single_unit (d := d) 0)
      (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd)
  let j₀ : Fin d := ⟨0, by omega⟩
  let z : ℝ → Fin d → ℂ := fun t ↦ Pi.single j₀ (Real.tan (t / 2) : ℂ)
  have hcos_pos : ∀ t ∈ Ioo (-Real.pi) Real.pi, 0 < Real.cos (t / 2) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ_eq_Ioo : EqOn γ (unitCPAffineMap 0 ∘ z) (Ioo (-Real.pi) Real.pi) := fun t ht ↦ by
    have hc_ne : (Real.cos (t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcos_pos t ht).ne'
    change unitCPMk (unitCPGeodesicVec e₀ e₁ t) _ =
      WithMetric.toWithMetric (fubiniStudyUnitMetric d) ((affineChart (K := ℂ) 0).symm (z t))
    rw [unitCPMk_def, affineChart_symm_apply]
    congr 1
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(Real.cos (t / 2) : ℂ), ?_⟩
    ext k
    induction k using Fin.cases with
    | zero =>
      simp [unitCPGeodesicVec_def, e₀, e₁, Fin.ext_iff]
    | succ m =>
      have hins : Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z t) m.succ = z t m := by
        simpa only [Fin.succAbove_zero] using
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 1 (z t) m
      rw [Pi.smul_apply, smul_eq_mul, hins]
      by_cases hm : m = j₀
      · rw [hm]
        have hsucc : j₀.succ = (⟨1, by omega⟩ : Fin (d + 1)) := by ext; simp [j₀]
        simp only [z, Pi.single_eq_same, unitCPGeodesicVec_def, PiLp.add_apply, PiLp.smul_apply,
          e₀, e₁, PiLp.single_apply, hsucc, ↓reduceIte,
          show (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 by simp [Fin.ext_iff]]
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
        rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, mul_div_cancel₀ _ hc_ne]
      · have hne1 : m.succ ≠ (⟨1, by omega⟩ : Fin (d + 1)) := by
          intro h; apply hm; ext; simpa [j₀] using congrArg Fin.val h
        have hne0 : m.succ ≠ 0 := Fin.succ_ne_zero m
        simp [unitCPGeodesicVec_def, e₀, e₁, hne0, hne1, z, hm]
  have hz_cd : ContDiffOn ℝ 2 z (Ioo (-Real.pi) Real.pi) := by
    have htan : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.tan (t / 2)) (Ioo (-Real.pi) Real.pi) := by
      have heq : (fun t : ℝ ↦ Real.tan (t / 2)) = fun t ↦ Real.sin (t / 2) / Real.cos (t / 2) :=
        funext fun t ↦ Real.tan_eq_sin_div_cos (t / 2)
      rw [heq]
      exact (Real.contDiff_sin.comp (contDiff_id.div_const 2)).contDiffOn.div
        (Real.contDiff_cos.comp (contDiff_id.div_const 2)).contDiffOn
        fun t ht ↦ (hcos_pos t ht).ne'
    have hL : ContDiff ℝ 2 (fun c : ℂ ↦ Pi.single (M := fun _ : Fin d ↦ ℂ) j₀ c) :=
      (LinearMap.single ℝ (fun _ : Fin d ↦ ℂ) j₀).toContinuousLinearMap.contDiff
    exact hL.comp_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn htan)
  have hz_deriv (t : ℝ) (ht : t ∈ Ioo (-Real.pi) Real.pi) :
      HasDerivAt z (Pi.single (M := fun _ : Fin d ↦ ℂ) j₀
        (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) t := by
    have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.tan (s / 2))
        ((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2) t := by
      have ht' := (Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id t).div_const 2)
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht'
    have h2 : HasDerivAt (fun s : ℝ ↦ ((Real.tan (s / 2) : ℝ) : ℂ))
        (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    exact
      (LinearMap.single ℝ (fun _ : Fin d ↦ ℂ) j₀).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t h2
  have hz_deriv2 (t : ℝ) (ht : t ∈ Ioo (-Real.pi) Real.pi) :
      HasDerivAt (deriv z)
        (Pi.single (M := fun _ : Fin d ↦ ℂ) j₀
          (((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) t := by
    have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
    have hfun_eq : deriv z =ᶠ[𝓝 t]
        fun s ↦ Pi.single (M := fun _ : Fin d ↦ ℂ) j₀
          (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hz_deriv s hs).deriv
    have hcos_d : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-(Real.sin (t / 2) / 2)) t := by
      have h := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hsq_d : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2) ^ 2)
        (2 * Real.cos (t / 2) * -(Real.sin (t / 2) / 2)) t := by
      have h := hcos_d.fun_pow 2
      simpa [pow_one] using h
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2)
        ((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2) t := by
      have hd := (hasDerivAt_const t (2 : ℝ)⁻¹).div hsq_d (pow_ne_zero 2 hc)
      convert hd using 1
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc]; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (((2 : ℝ)⁻¹ / Real.cos (s / 2) ^ 2 : ℝ) : ℂ))
        (((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2 : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hinv_d
    exact
      ((LinearMap.single ℝ (fun _ : Fin d ↦ ℂ) j₀).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t h2).congr_of_eventuallyEq hfun_eq
  have hgeod_Ioo : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Ioo (-Real.pi) Real.pi) := by
    have hgeod_z : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0 ∘ z)
        (Ioo (-Real.pi) Real.pi) := by
      refine isGeodesicCurveOn_unitCPAffineMap_of_isOpen 0 isOpen_Ioo hz_cd fun t ht ↦ ?_
      have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
      rw [(hz_deriv2 t ht).deriv, (hz_deriv t ht).deriv]
      have hr2 : fsR2 (z t) = 1 / Real.cos (t / 2) ^ 2 := by
        rw [fsR2_def, Finset.sum_eq_single j₀]
        · simp only [z, Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.tan_eq_sin_div_cos]
          field_simp [hc]; linarith [Real.cos_sq_add_sin_sq (t / 2)]
        · intro k _ hk; simp [z, hk]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hhin : fsHinner (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) (z t) =
          (((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2 : ℝ) : ℂ) := by
        rw [fsHinner_def, Finset.sum_eq_single j₀]
        · simp only [z, Pi.single_eq_same, Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1; ring
        · intro k _ hk; simp [z, hk]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [fsAffineChristoffel_def, hr2, hhin]
      ext k
      by_cases hk : k = j₀
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
        norm_cast; field_simp [hc]; ring
      · simp [hk]
    exact hgeod_z.congr hγ_eq_Ioo
  refine ⟨hgeod_Ioo, fun t ht ↦ ?_⟩
  have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
  have hev_eq : γ =ᶠ[𝓝 t] unitCPAffineMap 0 ∘ z :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hγ_eq_Ioo
  rw [hev_eq.norm_curveVelocity_eq (I := 𝓘(ℝ, Fin d → ℂ))]
  have hcv : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0 ∘ z) t =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) (z t)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) z t) := by
    have h := TauCeti.Manifold.curveVelocityWithin_map
      ((contMDiff_unitCPAffineMap (d := d) 0).mdifferentiable (by simp) (z t))
      uniqueDiffWithinAt_univ
      (hz_deriv t ht).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
  rw [hcv]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, unitCPAffineMap_inner_mfderiv,
    TauCeti.Manifold.curveVelocity_eq_deriv, (hz_deriv t ht).deriv]
  have hr2 : fsR2 (z t) = 1 / Real.cos (t / 2) ^ 2 := by
    rw [fsR2_def, Finset.sum_eq_single j₀]
    · simp only [z, Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.tan_eq_sin_div_cos]
      field_simp [hc]; linarith [Real.cos_sq_add_sin_sq (t / 2)]
    · intro k _ hk; simp [z, hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hvv : fsHinner (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ))
      (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) =
      (((4 : ℝ)⁻¹ / Real.cos (t / 2) ^ 4 : ℝ) : ℂ) := by
    rw [fsHinner_def, Finset.sum_eq_single j₀]
    · simp only [Pi.single_eq_same, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hvz : fsHinner (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) (z t) =
      (((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2 : ℝ) : ℂ) := by
    rw [fsHinner_def, Finset.sum_eq_single j₀]
    · simp only [z, Pi.single_eq_same, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    · intro k _ hk; simp [z, hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hzv : fsHinner (z t) (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) =
      (((2 : ℝ)⁻¹ * Real.tan (t / 2) / Real.cos (t / 2) ^ 2 : ℝ) : ℂ) := by
    rw [← conj_fsHinner, hvz, Complex.conj_ofReal]
  change 2 * fsMetric (z t) (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ))
    (Pi.single j₀ (((2 : ℝ)⁻¹ / Real.cos (t / 2) ^ 2 : ℝ) : ℂ)) = 1 ^ 2
  rw [fsMetric_def, fsHerm_def, hr2, hvv, hvz, hzv]
  norm_cast
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  nlinarith [Real.cos_sq_add_sin_sq (t / 2)]

private theorem stdGeodesic_shift {d : ℕ} (hd : 1 ≤ d) (t₀ s : ℝ) :
    unitCPGeodesic (norm_single_unit (d := d) 0)
        (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd) (s + t₀) =
      unitaryUnitCP d (unitaryRot01 hd (t₀ / 2))
        (unitCPGeodesic (norm_single_unit (d := d) 0)
          (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd) s) := by
  let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
    EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
  rw [unitCPGeodesic_def, unitCPGeodesic_def, unitaryUnitCP_mk, unitCPMk_eq_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  let i₀ : Fin (d + 1) := 0
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  ext k
  change (unitCPGeodesicVec e₀ e₁ (s + t₀)) k =
    ((unitaryRot01 hd (t₀ / 2) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
      WithLp.ofLp (unitCPGeodesicVec e₀ e₁ s)) k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add i₀ i₁ h01]
  · have hadd : (s + t₀) / 2 = s / 2 + t₀ / 2 := by ring
    by_cases hk0 : k = i₀
    · subst hk0
      simp only [unitCPGeodesicVec_def, PiLp.add_apply, PiLp.smul_apply, e₀, e₁,
        PiLp.single_apply, i₀, i₁, h01, h01.symm, and_self, and_false, ↓reduceIte,
        unitaryRot01, Matrix.of_apply, hadd, Real.cos_add, Real.sin_add]
      push_cast; ring
    · by_cases hk1 : k = i₁
      · subst hk1
        simp only [unitCPGeodesicVec_def, PiLp.add_apply, PiLp.smul_apply, e₀, e₁,
          PiLp.single_apply, i₀, i₁, h01, h01.symm, and_self, and_false, false_and, ↓reduceIte,
          unitaryRot01, Matrix.of_apply, hadd, Real.cos_add, Real.sin_add]
        push_cast; ring
      · simp [unitCPGeodesicVec_def, e₀, e₁, i₀, i₁, hk0, hk1, unitaryRot01]
  · intro j _ hj
    simp [unitCPGeodesicVec_def, e₀, e₁, i₀, i₁, hj.1, hj.2]
  · intro h; exact absurd (Finset.mem_univ i₀) h
  · intro h; exact absurd (Finset.mem_univ i₁) h

private theorem isGeodesicCurve_and_speed_std {d : ℕ} (hd : 1 ≤ d) :
    let γ : ℝ → UnitCurvatureCP d :=
      unitCPGeodesic (norm_single_unit (d := d) 0)
        (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd)
    IsGeodesicCurve 𝓘(ℝ, Fin d → ℂ) γ ∧ ∀ t : ℝ, ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) γ t‖ = 1 := by
  intro γ
  have ⟨hgeod_Ioo, hspeed_Ioo⟩ := stdGeodesic_geod_and_speed_Ioo hd
  have hshift (t₀ s : ℝ) : γ (s + t₀) = unitaryUnitCP d (unitaryRot01 hd (t₀ / 2)) (γ s) :=
    stdGeodesic_shift hd t₀ s
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hgeod_around (t₀ : ℝ) :
      IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Ioo (t₀ - Real.pi) (t₀ + Real.pi)) := by
    have haff : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) (γ ∘ fun t : ℝ ↦ 1 * t + (-t₀))
        (Ioo (t₀ - Real.pi) (t₀ + Real.pi)) :=
      hgeod_Ioo.comp_affine 1 (-t₀) isOpen_Ioo.uniqueDiffOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hisom : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ)
        (unitaryUnitCP d (unitaryRot01 hd (t₀ / 2)) ∘ (γ ∘ fun t : ℝ ↦ 1 * t + (-t₀)))
        (Ioo (t₀ - Real.pi) (t₀ + Real.pi)) :=
      ((unitaryUnitCP d (unitaryRot01 hd (t₀ / 2))).isGeodesicCurveOn_comp_iff).mpr haff
    refine hisom.congr fun t _ ↦ ?_
    simp only [Function.comp_apply, one_mul]
    have hs := hshift t₀ (t + -t₀)
    simpa [add_neg_cancel_right] using hs
  have hcmd_all : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) 2 γ := fun t₀ ↦
    (hgeod_around t₀).contMDiffOn.contMDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  refine ⟨?_, fun t₀ ↦ ?_⟩
  · rw [isGeodesicCurve_iff]
    refine ⟨hcmd_all, fun t₀ ↦ ?_⟩
    exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp (hgeod_around t₀)).2 t₀
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have hnorm0 : ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) γ t₀‖ =
        ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) (fun s : ℝ ↦ γ (s + t₀)) 0‖ := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s + t₀) 1 0 := (hasDerivAt_id 0).add_const t₀
      have hcv := TauCeti.Manifold.curveVelocity_comp (I := 𝓘(ℝ, Fin d → ℂ)) hd1
        (hcmd_all.mdifferentiable (by norm_num) (0 + t₀))
      have hnorm : ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) (γ ∘ fun s ↦ s + t₀) 0‖ =
          ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) γ (0 + t₀)‖ := by
        rw [hcv, one_smul]
      have h0t : (0 : ℝ) + t₀ = t₀ := zero_add t₀
      exact (congrArg (fun r : ℝ ↦ ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) γ r‖) h0t.symm).trans hnorm.symm
    have hshift_ev : (fun s : ℝ ↦ γ (s + t₀)) =ᶠ[𝓝 (0 : ℝ)]
        unitaryUnitCP d (unitaryRot01 hd (t₀ / 2)) ∘ γ :=
      Filter.Eventually.of_forall (hshift t₀)
    have hmap : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (unitaryRot01 hd (t₀ / 2)) ∘ γ) 0 =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d (unitaryRot01 hd (t₀ / 2))) (γ 0)
          (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ 0) := by
      have h := TauCeti.Manifold.curveVelocityWithin_map
        ((unitaryUnitCP d (unitaryRot01 hd (t₀ / 2))).mdifferentiableAt (γ 0))
        uniqueDiffWithinAt_univ (hcmd_all.mdifferentiable (by norm_num) 0).mdifferentiableWithinAt
      simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
    rw [hnorm0, hshift_ev.norm_curveVelocity_eq (I := 𝓘(ℝ, Fin d → ℂ)), hmap,
      (unitaryUnitCP d (unitaryRot01 hd (t₀ / 2))).norm_mfderiv, hspeed_Ioo 0 h0_mem]

private theorem one_le_of_orthonormal_pair {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) : 1 ≤ d := by
  by_contra hlt
  have hd0 : d = 0 := by omega
  subst hd0
  have hu0 : ‖u 0‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    simpa [hu] using hsq.symm
  have hv0 : ‖v 0‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    simpa [hv] using hsq.symm
  have huv0 : star (u 0) * v 0 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one] at huv
    simpa [RCLike.inner_apply, mul_comm] using huv
  have hmul : ‖u 0‖ * ‖v 0‖ = 0 := by
    have h := congrArg norm huv0
    simpa [norm_mul, norm_star] using h
  rcases mul_eq_zero.mp hmul with h1 | h2
  · rw [h1] at hu0; norm_num at hu0
  · rw [h2] at hv0; norm_num at hv0

/-- **Every `unitCPGeodesic hu hv huv` is an all-time geodesic of `UnitCurvatureCP d`**. -/
theorem isGeodesicCurve_unitCPGeodesic {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    IsGeodesicCurve 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic (d := d) hu hv huv) := by
  have hd : 1 ≤ d := one_le_of_orthonormal_pair hu hv huv
  obtain ⟨U, hU0, hU1⟩ := exists_unitary_pair hd hu hv huv
  let γstd := unitCPGeodesic (norm_single_unit (d := d) 0)
    (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd)
  have hcomp : unitCPGeodesic (d := d) hu hv huv = unitaryUnitCP d U ∘ γstd := by
    funext t
    rw [Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic]
    simp only [unitCPGeodesic_def, hU0, hU1]
  rw [hcomp, (unitaryUnitCP d U).isGeodesicCurve_comp_iff]
  exact (isGeodesicCurve_and_speed_std hd).1

/-- **Every `unitCPGeodesic hu hv huv` has unit speed at every `t ∈ ℝ`**. -/
@[simp, grind =]
theorem norm_curveVelocity_unitCPGeodesic {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) :
    ‖curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitCPGeodesic (d := d) hu hv huv) t‖ = 1 := by
  have hd : 1 ≤ d := one_le_of_orthonormal_pair hu hv huv
  obtain ⟨U, hU0, hU1⟩ := exists_unitary_pair hd hu hv huv
  let γstd := unitCPGeodesic (norm_single_unit (d := d) 0)
    (norm_single_unit (d := d) ⟨1, by omega⟩) (inner_single_zero_one hd)
  have hcomp : unitCPGeodesic (d := d) hu hv huv = unitaryUnitCP d U ∘ γstd := by
    funext s
    rw [Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic]
    simp only [unitCPGeodesic_def, hU0, hU1]
  have hmap : curveVelocity 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U ∘ γstd) t =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitaryUnitCP d U) (γstd t)
        (curveVelocity 𝓘(ℝ, Fin d → ℂ) γstd t) := by
    have h := TauCeti.Manifold.curveVelocityWithin_map
      ((unitaryUnitCP d U).mdifferentiableAt _) uniqueDiffWithinAt_univ
      (((isGeodesicCurve_iff.mp (isGeodesicCurve_and_speed_std hd).1).1.mdifferentiable
        (by norm_num) t).mdifferentiableWithinAt)
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
  rw [hcomp, hmap, (unitaryUnitCP d U).norm_mfderiv]
  exact (isGeodesicCurve_and_speed_std hd).2 t

end ExplicitGeodesics

/-! ### Part 2: Exact Intrinsic Riemannian Distance on `UnitCurvatureCP d` -/

section IntrinsicDistance

/-- Smooth height function `h₀(p) = 2 |w₀|² / ‖w‖² - 1 ∈ [-1, 1]` on `UnitCurvatureCP d`. -/
private def heightZero (d : ℕ) (p : UnitCurvatureCP d) : ℝ :=
  2 * hermitianRayleighQuotient
    (Matrix.of fun a b : Fin (d + 1) ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0) p.ofWithMetric - 1

private theorem heightZero_mk {d : ℕ} {w : EuclideanSpace ℂ (Fin (d + 1))} (hw : ‖w‖ = 1) :
    heightZero d (unitCPMk w (by intro h; simp [h] at hw)) = 2 * ‖w 0‖ ^ 2 - 1 := by
  have hnorm_sq : star (WithLp.ofLp w) ⬝ᵥ WithLp.ofLp w = 1 := by
    have h1 : ⟪w, w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw]
      norm_num
    rw [PiLp.inner_apply] at h1
    rw [dotProduct]
    convert h1 using 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, RCLike.star_def, RCLike.inner_apply]
      ring
  rw [heightZero, unitCPMk_def, WithMetric.ofWithMetric_toWithMetric, hermitianRayleighQuotient_mk]
  congr 1; congr 1
  rw [Matrix.trace]
  have hdiag (i : Fin (d + 1)) :
      ((Matrix.of fun a b : Fin (d + 1) ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0) *
        rankOneHermitianProjector (WithLp.ofLp w)).diag i =
      if i = 0 then (‖w 0‖ ^ 2 : ℝ) else 0 := by
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
    · by_cases hi : i = 0
      · subst hi
        simp only [Matrix.of_apply, and_self, ↓reduceIte, one_mul, rankOneHermitianProjector_apply,
          hnorm_sq, div_one, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      · simp [hi]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ 0) h
  simp_rw [hdiag]
  simp

private theorem heightZero_mem_Icc {d : ℕ} (p : UnitCurvatureCP d) :
    heightZero d p ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨w, hw, rfl⟩ := exists_unit_rep_unitCP p
  rw [heightZero_mk hw]
  have hle : ‖w 0‖ ^ 2 ≤ 1 := by
    have hsq := EuclideanSpace.norm_sq_eq w
    rw [hw, one_pow] at hsq
    have h0 : ‖w 0‖ ^ 2 ≤ ∑ i : Fin (d + 1), ‖w i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ 0)
    linarith
  exact ⟨by nlinarith [sq_nonneg ‖w 0‖], by linarith⟩

private theorem contMDiff_heightZero (d : ℕ) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) 1 (heightZero d) :=
  (contMDiff_const.mul ((contMDiff_hermitianRayleighQuotient _ 1).comp
    WithMetric.contMDiff_ofWithMetric)).sub contMDiff_const

/-- Pointwise gradient bound `|dh₀(p)(v)| ≤ √(1 - h₀(p)²) * ‖v‖` on `UnitCurvatureCP d`. -/
private theorem abs_mvfderiv_heightZero_le {d : ℕ} (p : UnitCurvatureCP d)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    |mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) p v| ≤
      Real.sqrt (1 - heightZero d p ^ 2) * ‖v‖ := by
  by_cases hp0 : p.ofWithMetric ∈ affineOpen (K := ℂ) (0 : Fin (d + 1))
  · let z : Fin d → ℂ := affineChart (K := ℂ) 0 p.ofWithMetric
    have hz_eq : p = unitCPAffineMap 0 z := by
      rw [unitCPAffineMap_def]
      have hinv := (affineChart (K := ℂ) 0).left_inv (by simpa using hp0)
      change p = WithMetric.toWithMetric (fubiniStudyUnitMetric d)
        ((affineChart (K := ℂ) 0).symm (affineChart (K := ℂ) 0 p.ofWithMetric))
      rw [hinv, WithMetric.toWithMetric_ofWithMetric]
    revert v; rw [hz_eq]; intro v
    obtain ⟨w, rfl⟩ := (isInvertible_mfderiv_unitCPAffineMap (d := d) 0 z).surjective v
    have hcomp_fun : heightZero d ∘ unitCPAffineMap 0 =
        fun q : Fin d → ℂ ↦ 2 * (fsR2 q)⁻¹ - 1 := by
      funext q
      simp only [Function.comp_apply, heightZero, unitCPAffineMap_def,
        WithMetric.ofWithMetric_toWithMetric, affineChart_symm_apply, hermitianRayleighQuotient_mk]
      congr 1; congr 1
      let Z : Fin (d + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) 0 1 q
      have hZ0 : Z 0 = 1 := Fin.insertNth_apply_same (α := fun _ ↦ ℂ) 0 1 q
      have hZs (j : Fin d) : Z j.succ = q j := by
        simpa only [Fin.succAbove_zero] using Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) 0 1 q j
      have hdot : star Z ⬝ᵥ Z = (fsR2 q : ℂ) := by
        rw [dotProduct, Fin.sum_univ_succ]
        simp only [Pi.star_apply, RCLike.star_def, hZ0, hZs, map_one, mul_one,
          Complex.conj_mul', ← Complex.ofReal_pow, fsR2_def, Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_sum]
      rw [Matrix.trace]
      have hdiag (i : Fin (d + 1)) :
          ((Matrix.of fun a b : Fin (d + 1) ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0) *
            rankOneHermitianProjector Z).diag i =
          if i = 0 then ((fsR2 q)⁻¹ : ℝ) else 0 := by
        rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
        · by_cases hi : i = 0
          · subst hi; simp [rankOneHermitianProjector_apply, hZ0, hdot]
          · simp [hi]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hsum : ∑ i : Fin (d + 1),
          ((Matrix.of fun a b : Fin (d + 1) ↦ if a = 0 ∧ b = 0 then (1 : ℂ) else 0) *
            rankOneHermitianProjector Z).diag i = ((fsR2 q)⁻¹ : ℝ) := by
        simp_rw [hdiag]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hsum, Complex.ofReal_re]
    have hcomp_deriv :
        mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) (unitCPAffineMap 0 z)
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) z w) =
          fderiv ℝ (fun q : Fin d → ℂ ↦ 2 * (fsR2 q)⁻¹ - 1) z
            (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z w) := by
      have h1 : mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d ∘ unitCPAffineMap 0) z w =
          mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) (unitCPAffineMap 0 z)
            (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) z w) :=
        mvfderiv_comp_apply z ((contMDiff_heightZero d).mdifferentiable one_ne_zero _)
          ((contMDiff_unitCPAffineMap (d := d) 0).mdifferentiable (by simp) z) w
      rw [← h1, hcomp_fun, mvfderiv_eq_fderiv]; rfl
    let w₀ : Fin d → ℂ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℂ) z w
    have hr2_fderiv : fderiv ℝ (fun q : Fin d → ℂ ↦ 2 * (fsR2 q)⁻¹ - 1) z w₀ =
        -4 / (fsR2 z) ^ 2 * (fsHinner w₀ z).re := by
      have hR2 : HasFDerivAt (fun q : Fin d → ℂ ↦ fsR2 q)
          (Complex.reCLM.comp (fderiv ℝ (fun q : Fin d → ℂ ↦ (fsR2 q : ℂ)) z)) z :=
        (Complex.reCLM.hasFDerivAt.comp z
          ((hasFDerivAt_fsR2_complex z).congr_fderiv
            (hasFDerivAt_fsR2_complex z).fderiv.symm)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ by simp)
      have hinv : HasDerivAt (fun t : ℝ ↦ 2 * t⁻¹ - 1) (-2 / (fsR2 z) ^ 2) (fsR2 z) := by
        have h := ((hasDerivAt_inv (fsR2_ne_zero z)).const_mul (2 : ℝ)).sub_const 1
        convert h using 1; ring
      have hcomp := hinv.hasFDerivAt.comp z hR2
      change fderiv ℝ ((fun t : ℝ ↦ 2 * t⁻¹ - 1) ∘ fun q : Fin d → ℂ ↦ fsR2 q) z w₀ = _
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, toSpanSingleton_apply, Complex.reCLM_apply,
        fderiv_fsR2_complex_apply, smul_eq_mul, Complex.add_re,
        show (fsHinner z w₀).re = (fsHinner w₀ z).re by rw [← conj_fsHinner w₀ z, Complex.conj_re]]
      ring
    have hnorm_sq :
        ‖mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) z w‖ ^ 2 =
          2 * fsMetric z w₀ w₀ := by
      rw [← real_inner_self_eq_norm_sq, unitCPAffineMap_inner_mfderiv]
    have hval_h0 : heightZero d (unitCPAffineMap 0 z) = 2 * (fsR2 z)⁻¹ - 1 := congrFun hcomp_fun z
    rw [hcomp_deriv, hr2_fderiv, hval_h0]
    have hR_pos : 0 < fsR2 z := fsR2_pos z
    have h1sub : 1 - (2 * (fsR2 z)⁻¹ - 1) ^ 2 =
        4 * (∑ j : Fin d, ‖z j‖ ^ 2) / (fsR2 z) ^ 2 := by
      rw [fsR2_def]
      have hne : 1 + ∑ j : Fin d, ‖z j‖ ^ 2 ≠ 0 := by rw [← fsR2_def]; exact hR_pos.ne'
      field_simp [hne]; ring
    have hcs : (fsHinner w₀ z).re ^ 2 ≤
        (∑ j : Fin d, ‖w₀ j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2) := by
      have h1 : (fsHinner w₀ z).re ^ 2 ≤ Complex.normSq (fsHinner w₀ z) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (fsHinner w₀ z).im]
      have hsum_nn : 0 ≤ ∑ j : Fin d, ‖w₀ j * conj (z j)‖ :=
        Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      have h2 : Complex.normSq (fsHinner w₀ z) ≤
          (∑ j : Fin d, ‖w₀ j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2) := by
        calc Complex.normSq (fsHinner w₀ z)
            = ‖∑ j : Fin d, w₀ j * conj (z j)‖ ^ 2 := Complex.normSq_eq_norm_sq _
          _ ≤ (∑ j : Fin d, ‖w₀ j * conj (z j)‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (∑ j, w₀ j * conj (z j)), hsum_nn])
                (norm_sum_le _ _)
          _ = (∑ j : Fin d, ‖w₀ j‖ * ‖z j‖) ^ 2 := by simp
          _ ≤ (∑ j : Fin d, ‖w₀ j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖w₀ j‖) (fun j ↦ ‖z j‖)
      exact h1.trans h2
    have hcoerc : 4 / (fsR2 z) ^ 2 * (∑ j : Fin d, ‖w₀ j‖ ^ 2) ≤
        ‖mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) z w‖ ^ 2 := by
      rw [hnorm_sq]
      have hge := fsMetric_self_ge z w₀
      have h4 : 4 / (fsR2 z) ^ 2 * (∑ j : Fin d, ‖w₀ j‖ ^ 2) =
          2 * (2 / (fsR2 z) ^ 2 * (∑ j : Fin d, ‖w₀ j‖ ^ 2)) := by ring
      linarith
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [sq_abs, mul_pow (Real.sqrt _), Real.sq_sqrt (by rw [h1sub]; positivity), h1sub]
    have hmul := mul_le_mul_of_nonneg_left hcoerc
      (show 0 ≤ 4 * (∑ j : Fin d, ‖z j‖ ^ 2) / (fsR2 z) ^ 2 by positivity)
    calc (-4 / (fsR2 z) ^ 2 * (fsHinner w₀ z).re) ^ 2
        = 16 / (fsR2 z) ^ 4 * (fsHinner w₀ z).re ^ 2 := by ring
      _ ≤ 16 / (fsR2 z) ^ 4 * ((∑ j : Fin d, ‖w₀ j‖ ^ 2) * (∑ j : Fin d, ‖z j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 4 * (∑ j : Fin d, ‖z j‖ ^ 2) / (fsR2 z) ^ 2 *
          (4 / (fsR2 z) ^ 2 * (∑ j : Fin d, ‖w₀ j‖ ^ 2)) := by ring
      _ ≤ 4 * (∑ j : Fin d, ‖z j‖ ^ 2) / (fsR2 z) ^ 2 *
          ‖mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (unitCPAffineMap 0) z w‖ ^ 2 := hmul
  · have hmin : IsMinOn (heightZero d) Set.univ p := fun q _ ↦ by
      have hp_val : heightZero d p = -1 := by
        obtain ⟨w, hw, rfl⟩ := exists_unit_rep_unitCP p
        rw [heightZero_mk hw]
        have hw0 : w 0 = 0 := by
          by_contra hne
          apply hp0
          change Projectivization.mk ℂ (WithLp.ofLp w) _ ∈ affineOpen (K := ℂ) 0
          exact (Projectivization.mk_mem_affineOpen_iff 0 (WithLp.ofLp w) _).mpr hne
        simp [hw0]
      rw [hp_val]
      exact (heightZero_mem_Icc q).1
    have hderiv0 : mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) p = 0 := by
      rw [mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero (I := 𝓘(ℝ, Fin d → ℂ))
        (StructureGroupoid.chart_mem_maximalAtlas _ p) (mem_chart_source _ p)]
      have hmin_chart :
          IsLocalMin (heightZero d ∘ ((chartAt (Fin d → ℂ) p).extend 𝓘(ℝ, Fin d → ℂ)).symm)
            ((chartAt (Fin d → ℂ) p).extend 𝓘(ℝ, Fin d → ℂ) p) := by
        have h1 : ∀ y : Fin d → ℂ,
            heightZero d p ≤
              (heightZero d ∘ ((chartAt (Fin d → ℂ) p).extend 𝓘(ℝ, Fin d → ℂ)).symm) y :=
          fun y ↦ hmin (mem_univ _)
        have hleft :
            ((chartAt (Fin d → ℂ) p).extend 𝓘(ℝ, Fin d → ℂ)).symm
              ((chartAt (Fin d → ℂ) p).extend 𝓘(ℝ, Fin d → ℂ) p) = p :=
          (chartAt (Fin d → ℂ) p).left_inv (mem_chart_source _ p)
        exact Filter.Eventually.of_forall fun y ↦ by
          simpa only [Function.comp_apply, hleft] using h1 y
      exact hmin_chart.fderiv_eq_zero
    rw [hderiv0, zero_apply, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)

/-- **Exact intrinsic Riemannian extended distance on `UnitCurvatureCP d`**:
for any unit vectors `u, v ∈ ℂ^{d+1}`,
`riemannianEDist [u] [v] = ENNReal.ofReal (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)`. -/
theorem riemannianEDist_unitCP_eq {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    riemannianEDist 𝓘(ℝ, Fin d → ℂ)
      (unitCPMk u (by intro h; simp [h] at hu))
      (unitCPMk v (by intro h; simp [h] at hv)) =
      ENNReal.ofReal (2 * Real.arccos ‖⟪u, v⟫_ℂ‖) := by
  have hinner_le : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by simpa [hu, hv] using norm_inner_le_norm u v
  have hδ_nn : 0 ≤ 2 * Real.arccos ‖⟪u, v⟫_ℂ‖ := by linarith [Real.arccos_nonneg ‖⟪u, v⟫_ℂ‖]
  have hδ_le : 2 * Real.arccos ‖⟪u, v⟫_ℂ‖ ≤ Real.pi := by
    linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg ⟪u, v⟫_ℂ)]
  -- Step 1: Upper bound via explicit unit-speed geodesic.
  have hle : riemannianEDist 𝓘(ℝ, Fin d → ℂ)
      (unitCPMk u (by intro h; simp [h] at hu))
      (unitCPMk v (by intro h; simp [h] at hv)) ≤
      ENNReal.ofReal (2 * Real.arccos ‖⟪u, v⟫_ℂ‖) := by
    by_cases heq : ‖⟪u, v⟫_ℂ‖ = 1
    · have hcol : unitCPMk u (by intro h; simp [h] at hu) =
          unitCPMk v (by intro h; simp [h] at hv) := by
        rw [unitCPMk_eq_iff]
        have hnorm_sub : ‖⟪u, v⟫_ℂ • u - v‖ ^ 2 = 0 := by
          have h1 : ⟪⟪u, v⟫_ℂ • u - v, ⟪u, v⟫_ℂ • u - v⟫_ℂ = 0 := by
            have hvu : ⟪v, u⟫_ℂ = conj ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
            have hcm : conj ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = 1 := by
              rw [Complex.conj_mul', heq]; norm_num
            have hmc : ⟪u, v⟫_ℂ * conj ⟪u, v⟫_ℂ = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heq]; norm_num
            rw [inner_sub_left, inner_sub_right, inner_sub_right,
              inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
              inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv, hvu]
            rw [RCLike.ofReal_one, one_pow, mul_one, hcm, hmc]
            ring
          rw [inner_self_eq_norm_sq_to_K] at h1
          exact Complex.ofReal_injective (by simpa using h1)
        have hsub0 : ⟪u, v⟫_ℂ • u = v :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
        exact ⟨⟪u, v⟫_ℂ, by intro h0; simp [h0] at heq, hsub0⟩
      rw [hcol, riemannianEDist_self]; exact bot_le
    · have hlt1 : ‖⟪u, v⟫_ℂ‖ < 1 := lt_of_le_of_ne hinner_le heq
      let φ : ℂ := if ⟪u, v⟫_ℂ = 0 then 1 else ⟪u, v⟫_ℂ / (‖⟪u, v⟫_ℂ‖ : ℂ)
      have hφ_norm : ‖φ‖ = 1 := by
        by_cases h0 : ⟪u, v⟫_ℂ = 0
        · simp [φ, h0]
        · simp [φ, h0]
      have hφ_ne : φ ≠ 0 := by intro h; simp [h] at hφ_norm
      let v' : EuclideanSpace ℂ (Fin (d + 1)) := (conj φ) • v
      have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, hφ_norm, hv]
      have huv' : ⟪u, v'⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) := by
        simp only [v', inner_smul_right]
        by_cases h0 : ⟪u, v⟫_ℂ = 0
        · simp [φ, h0]
        · simp only [φ, h0, ↓reduceIte, map_div₀, Complex.conj_ofReal]
          have hmul : conj ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          rw [div_mul_eq_mul_div, hmul, sq, Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
      let w0 : EuclideanSpace ℂ (Fin (d + 1)) := v' - (‖⟪u, v⟫_ℂ‖ : ℂ) • u
      have hw0_norm_sq : ‖w0‖ ^ 2 = 1 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        have h1 : ⟪w0, w0⟫_ℂ = ((1 - ‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          have hv'u : ⟪v', u⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) := by
            rw [← inner_conj_symm, huv', Complex.conj_ofReal]
          have hvu' : ⟪v', v'⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv'_norm]; norm_num
          have huu' : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
          change ⟪v' - (‖⟪u, v⟫_ℂ‖ : ℂ) • u, v' - (‖⟪u, v⟫_ℂ‖ : ℂ) • u⟫_ℂ = _
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hvu',
            inner_smul_right (v') u, inner_smul_left u v',
            inner_smul_left u ((‖⟪u, v⟫_ℂ‖ : ℂ) • u), inner_smul_right u u,
            huu', huv', hv'u, Complex.conj_ofReal]
          push_cast; ring
        rw [inner_self_eq_norm_sq_to_K] at h1
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
      have hw0_pos : 0 < ‖w0‖ := by
        have hsq : 0 < ‖w0‖ ^ 2 := by rw [hw0_norm_sq]; nlinarith [norm_nonneg ⟪u, v⟫_ℂ]
        have hne : ‖w0‖ ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
        exact lt_of_le_of_ne (norm_nonneg w0) hne.symm
      let w : EuclideanSpace ℂ (Fin (d + 1)) := ((‖w0‖ : ℂ)⁻¹) • w0
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw0_pos.le,
          inv_mul_cancel₀ hw0_pos.ne']
      have huw : ⟪u, w⟫_ℂ = 0 := by
        have huu' : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
        change ⟪u, ((‖w0‖ : ℂ)⁻¹) • (v' - (‖⟪u, v⟫_ℂ‖ : ℂ) • u)⟫_ℂ = 0
        rw [inner_smul_right, inner_sub_right, huv', inner_smul_right, huu']
        ring
      let δ : ℝ := 2 * Real.arccos ‖⟪u, v⟫_ℂ‖
      let γ := unitCPGeodesic (d := d) hu hw_norm huw
      have hγ_geod := isGeodesicCurve_unitCPGeodesic hu hw_norm huw
      have hγ_end : γ δ = unitCPMk v (by intro h; simp [h] at hv) := by
        have hcos : Real.cos (δ / 2) = ‖⟪u, v⟫_ℂ‖ := by
          rw [show δ / 2 = Real.arccos ‖⟪u, v⟫_ℂ‖ by ring,
            Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ]) hinner_le]
        have hsin : Real.sin (δ / 2) = ‖w0‖ := by
          rw [show δ / 2 = Real.arccos ‖⟪u, v⟫_ℂ‖ by ring, Real.sin_arccos, ← hw0_norm_sq,
            Real.sqrt_sq hw0_pos.le]
        have hvec : unitCPGeodesicVec u w δ = v' := by
          rw [unitCPGeodesicVec_def, hcos, hsin]
          simp only [w, smul_smul,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw0_pos.ne'), one_smul, w0]
          abel
        rw [show γ δ = unitCPMk (unitCPGeodesicVec u w δ) _ from rfl, unitCPMk_eq_iff]
        refine ⟨φ, hφ_ne, ?_⟩
        rw [hvec]
        simp only [v', smul_smul]
        have hmul : φ * conj φ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ_norm]; norm_num
        rw [hmul, one_smul]
      have hlen : pathELength 𝓘(ℝ, Fin d → ℂ) γ 0 δ = ENNReal.ofReal δ := by
        rw [pathELength_eq_lintegral_mfderiv_Ioo]
        have hcongr : ∀ t ∈ Ioo (0 : ℝ) δ,
            ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ t (1 : ℝ)‖ₑ = 1 := fun t _ ↦ by
          rw [← curveVelocity_apply, ← ofReal_norm, norm_curveVelocity_unitCPGeodesic,
            ENNReal.ofReal_one]
        calc ∫⁻ t in Ioo (0 : ℝ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ t (1 : ℝ)‖ₑ
            = ∫⁻ _ in Ioo (0 : ℝ) δ, (1 : ℝ≥0∞) :=
              setLIntegral_congr_fun measurableSet_Ioo hcongr
          _ = ENNReal.ofReal δ := by rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
      exact (riemannianEDist_le_pathELength (I := 𝓘(ℝ, Fin d → ℂ))
        (((isGeodesicCurve_iff.mp hγ_geod).1.contMDiffOn).of_le (by norm_num))
        (unitCPGeodesic_zero hu hw_norm huw) hγ_end hδ_nn).trans_eq hlen
  -- Step 2: Lower bound via smooth 1-Lipschitz approximations `f_r(p) = arccos(r * h₀(U⁻¹ p))`.
  have hge : ENNReal.ofReal (2 * Real.arccos ‖⟪u, v⟫_ℂ‖) ≤
      riemannianEDist 𝓘(ℝ, Fin d → ℂ)
        (unitCPMk u (by intro h; simp [h] at hu))
        (unitCPMk v (by intro h; simp [h] at hv)) := by
    obtain ⟨U, hU⟩ := exists_unitaryUnitCP_eq (unitCPMk u (by intro h; simp [h] at hu))
    let Φ := (unitaryUnitCP d U).symm
    let p₁ := unitCPMk u (by intro h; simp [h] at hu)
    let p₂ := unitCPMk v (by intro h; simp [h] at hv)
    rw [(Φ.riemannianEDist_eq p₁ p₂).symm]
    have hΦp₁ : Φ p₁ = unitCPBasepoint d := by
      have hU' : unitaryUnitCP d U (unitCPBasepoint d) = p₁ := hU
      change (unitaryUnitCP d U).symm p₁ = unitCPBasepoint d
      rw [← hU', RiemannianIsometry.symm_apply_apply]
    have hΦp₂_h0 : heightZero d (Φ p₂) = Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖) := by
      have hU_e₀ : unitaryUnitCP d U (unitCPBasepoint d) = p₁ := hU
      have hU_vec : ∃ c : ℂ, ‖c‖ = 1 ∧
          WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
            WithLp.ofLp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ))) = c • u := by
        rw [unitCPBasepoint_eq_mk, unitaryUnitCP_mk, unitCPMk_eq_iff] at hU_e₀
        obtain ⟨c, hc, hce⟩ := hU_e₀
        have hn1 : ‖WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
            WithLp.ofLp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)))‖ = 1 :=
          (norm_unitary_mulVec U _).trans (norm_single_unit (d := d) 0)
        have hnc : ‖c‖ = 1 := by
          have h := congrArg norm hce
          rw [norm_smul, hn1, mul_one, hu] at h; exact h
        refine ⟨c⁻¹, by rw [norm_inv, hnc, inv_one], ?_⟩
        rw [← hce, inv_smul_smul₀ hc]
      obtain ⟨c, hc_norm, hUe0⟩ := hU_vec
      let Ustar : Matrix.unitaryGroup (Fin (d + 1)) ℂ := U⁻¹
      let w : EuclideanSpace ℂ (Fin (d + 1)) :=
        WithLp.toLp 2 ((Ustar : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v)
      have hw_norm : ‖w‖ = 1 := (norm_unitary_mulVec Ustar v).trans hv
      have hUU : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *
          (Ustar : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) = 1 :=
        Unitary.mul_star_self_of_mem U.property
      have hΦp₂_eq : Φ p₂ = unitCPMk w (by intro h; simp [h] at hw_norm) := by
        apply (unitaryUnitCP d U).injective
        change (unitaryUnitCP d U) ((unitaryUnitCP d U).symm p₂) =
          unitaryUnitCP d U (unitCPMk w _)
        rw [RiemannianIsometry.apply_symm_apply, unitaryUnitCP_mk, unitCPMk_eq_iff]
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        ext i
        change v i = ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
          ((Ustar : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v)) i
        rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have hw0 : ‖w 0‖ = ‖⟪u, v⟫_ℂ‖ := by
        have hinner0 : w 0 = ⟪c • u, v⟫_ℂ := by
          rw [← hUe0, PiLp.inner_apply]
          change ((Ustar : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ WithLp.ofLp v) 0 = _
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hUi0 : (WithLp.toLp 2 ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
              WithLp.ofLp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)))).ofLp i =
              (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) i 0 := by
            change ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) *ᵥ
              WithLp.ofLp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ))) i = _
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          rw [hUi0, RCLike.inner_apply]
          change star ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) i 0) * v.ofLp i =
            v.ofLp i * (starRingEnd ℂ) ((U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) i 0)
          rw [Complex.star_def, mul_comm]
        rw [hinner0, inner_smul_left, norm_mul, Complex.norm_conj, hc_norm, one_mul]
      rw [hΦp₂_eq, heightZero_mk hw_norm, hw0, Real.cos_two_mul,
        Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ]) hinner_le]
    have hle_r : ∀ r : ℝ, 0 < r → r < 1 →
        ENNReal.ofReal (Real.arccos (r * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) - Real.arccos r) ≤
          riemannianEDist 𝓘(ℝ, Fin d → ℂ) (Φ p₁) (Φ p₂) := fun r hr0 hr1 ↦ by
      let g : UnitCurvatureCP d → ℝ := fun q ↦ Real.arccos (r * heightZero d q)
      have harc_on : ContDiffOn ℝ 1 Real.arccos (Ioo (-1 : ℝ) 1) := by
        rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun t ht ↦
            (Real.hasDerivAt_arccos ht.1.ne' ht.2.ne).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        rw [contDiffOn_zero]
        refine ContinuousOn.congr (f := fun t : ℝ ↦ -(1 / Real.sqrt (1 - t ^ 2))) ?_ ?_
        · intro t ht
          have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          exact (((continuousAt_const.div
            ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
            (Real.sqrt_pos.mpr hpos).ne')).neg).continuousWithinAt
        · intro t ht; exact (Real.hasDerivAt_arccos ht.1.ne' ht.2.ne).deriv
      have hg_smooth : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) 1 g := fun q ↦ by
        have hq := heightZero_mem_Icc q
        have hmem : r * heightZero d q ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by nlinarith [hq.1, hr0, hr1], by nlinarith [hq.2, hr0, hr1]⟩
        exact ContMDiffAt.comp (g := Real.arccos) (f := fun x ↦ r * heightZero d x) q
          (harc_on.contDiffAt (isOpen_Ioo.mem_nhds hmem)).contMDiffAt
          ((contMDiff_const.mul (contMDiff_heightZero d)) q)
      have hderiv_le : ∀ (q : UnitCurvatureCP d) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
          ‖mvfderiv 𝓘(ℝ, Fin d → ℂ) g q w‖ₑ ≤ ((1 : NNReal) : ℝ≥0∞) * ‖w‖ₑ := fun q w ↦ by
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        let c := heightZero d q
        have hc := heightZero_mem_Icc q
        have hrc : r * c ≠ -1 ∧ r * c ≠ 1 :=
          ⟨by nlinarith [hc.1, hr0, hr1], by nlinarith [hc.2, hr0, hr1]⟩
        have hlin_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) (fun x ↦ r * heightZero d x) q :=
          (contMDiff_const.mul (contMDiff_heightZero d)).mdifferentiable one_ne_zero q
        have hcomp := congrArg (fun M ↦ M w)
          (TauCeti.mvfderiv_scalar_comp hlin_md
            (Real.hasDerivAt_arccos hrc.1 hrc.2).differentiableAt)
        rw [_root_.smul_apply, smul_eq_mul, (Real.hasDerivAt_arccos hrc.1 hrc.2).deriv] at hcomp
        have hmul_d : mvfderiv 𝓘(ℝ, Fin d → ℂ) (fun x ↦ r * heightZero d x) q w =
            r * mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) q w := by
          have hw' := congrArg (fun M ↦ M w) <| mvfderiv_fun_mul (I := 𝓘(ℝ, Fin d → ℂ))
            (mdifferentiableAt_const (c := r))
            ((contMDiff_heightZero d).mdifferentiable one_ne_zero q)
          simp only [mvfderiv_const, _root_.smul_apply, smul_zero, add_zero, smul_eq_mul] at hw'
          exact hw'
        change ‖mvfderiv 𝓘(ℝ, Fin d → ℂ) (Real.arccos ∘ fun x ↦ r * heightZero d x) q w‖ ≤ ‖w‖
        rw [hcomp, hmul_d]
        have hden_pos : 0 < Real.sqrt (1 - (r * c) ^ 2) := by
          refine Real.sqrt_pos.mpr ?_
          have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
          have hr2 : r ^ 2 < 1 := by nlinarith
          rw [mul_pow]; nlinarith [sq_nonneg c, sq_nonneg r]
        have hratio : r * Real.sqrt (1 - c ^ 2) ≤ Real.sqrt (1 - (r * c) ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, Real.sq_sqrt (by nlinarith [hc.1, hc.2]), mul_pow]
          nlinarith [sq_nonneg c, hr0, hr1]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hden_pos,
          abs_mul, abs_of_pos hr0, one_div, inv_mul_eq_div, div_le_iff₀ hden_pos]
        calc r * |mvfderiv 𝓘(ℝ, Fin d → ℂ) (heightZero d) q w|
            ≤ r * (Real.sqrt (1 - c ^ 2) * ‖w‖) :=
              mul_le_mul_of_nonneg_left (abs_mvfderiv_heightZero_le q w) hr0.le
          _ = (r * Real.sqrt (1 - c ^ 2)) * ‖w‖ := by ring
          _ ≤ Real.sqrt (1 - (r * c) ^ 2) * ‖w‖ :=
              mul_le_mul_of_nonneg_right hratio (norm_nonneg w)
          _ = ‖w‖ * Real.sqrt (1 - (r * c) ^ 2) := mul_comm _ _
      have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓘(ℝ, Fin d → ℂ)) (C := 1)
        hg_smooth one_ne_zero hderiv_le (Φ p₁) (Φ p₂)
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at hed
      have hg1 : g (Φ p₁) = Real.arccos r := by
        have h0 : heightZero d (unitCPBasepoint d) = 1 := by
          rw [heightZero, unitCPBasepoint_def, WithMetric.ofWithMetric_toWithMetric,
            hermitianRayleighQuotient_basepoint]
          norm_num
        simp only [g, hΦp₁, h0, mul_one]
      have hge' : Real.arccos (r * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) - Real.arccos r ≤
          |g (Φ p₁) - g (Φ p₂)| := by
        rw [hg1, show g (Φ p₂) = Real.arccos (r * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) by
          simp [g, hΦp₂_h0], abs_sub_comm]
        exact le_abs_self _
      exact (ENNReal.ofReal_le_ofReal hge').trans hed
    have htend : Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal
          (Real.arccos (r * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) - Real.arccos r))
        (𝓝[<] 1) (𝓝 (ENNReal.ofReal (2 * Real.arccos ‖⟪u, v⟫_ℂ‖))) := by
      have h1 : Tendsto
          (fun r : ℝ ↦ Real.arccos (r * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) - Real.arccos r)
          (𝓝[<] 1)
          (𝓝 (Real.arccos (1 * Real.cos (2 * Real.arccos ‖⟪u, v⟫_ℂ‖)) - Real.arccos 1)) :=
        ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
          Real.continuous_arccos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_mul, Real.arccos_cos hδ_nn hδ_le, Real.arccos_one, sub_zero] at h1
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hle_r r hr.1 hr.2
  exact le_antisymm hle hge

/-- **Exact intrinsic Riemannian distance on `UnitCurvatureCP d`**:
`dist [u] [v] = 2 * Real.arccos ‖⟪u, v⟫_ℂ‖` for all unit vectors `u, v ∈ ℂ^{d+1}`. -/
theorem dist_unitCP_eq {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (unitCPMk u (by intro h; simp [h] at hu)) (unitCPMk v (by intro h; simp [h] at hv)) =
      2 * Real.arccos ‖⟪u, v⟫_ℂ‖ := by
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓘(ℝ, Fin d → ℂ)),
    riemannianEDist_unitCP_eq hu hv,
    ENNReal.toReal_ofReal (by linarith [Real.arccos_nonneg ‖⟪u, v⟫_ℂ‖])]

/-- Every pair of points in `UnitCurvatureCP d` has distance at most `π`. -/
theorem dist_unitCP_le_pi {d : ℕ} (p q : UnitCurvatureCP d) : dist p q ≤ Real.pi := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_rep_unitCP p
  obtain ⟨v, hv, rfl⟩ := exists_unit_rep_unitCP q
  rw [dist_unitCP_eq hu hv]
  linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg ⟪u, v⟫_ℂ)]

/-- `cos (dist [u] [v] / 2) = ‖⟪u, v⟫_ℂ‖` for unit vectors `u, v`. -/
@[simp, grind =]
theorem cos_dist_unitCP_div_two {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (dist (unitCPMk u (by intro h; simp [h] at hu))
      (unitCPMk v (by intro h; simp [h] at hv)) / 2) = ‖⟪u, v⟫_ℂ‖ := by
  rw [dist_unitCP_eq hu hv, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ])
    (by simpa [hu, hv] using norm_inner_le_norm u v)

/-- `cos (dist [u] [v]) = 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 - 1` for unit vectors `u, v`. -/
theorem cos_dist_unitCP {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (dist (unitCPMk u (by intro h; simp [h] at hu))
      (unitCPMk v (by intro h; simp [h] at hv))) = 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 - 1 := by
  rw [dist_unitCP_eq hu hv, Real.cos_two_mul,
    Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ])
      (by simpa [hu, hv] using norm_inner_le_norm u v)]

/-- Two points `[u], [v]` of `UnitCurvatureCP d` are at maximal distance `π` if and only if
their representing vectors are orthogonal: `⟪u, v⟫_ℂ = 0`. -/
theorem dist_unitCP_eq_pi_iff {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (unitCPMk u (by intro h; simp [h] at hu)) (unitCPMk v (by intro h; simp [h] at hv)) =
      Real.pi ↔ ⟪u, v⟫_ℂ = 0 := by
  rw [dist_unitCP_eq hu hv]
  constructor
  · intro h
    have h1 : Real.arccos ‖⟪u, v⟫_ℂ‖ = Real.pi / 2 := by linarith
    have hc := congrArg Real.cos h1
    rw [Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ])
        (by simpa [hu, hv] using norm_inner_le_norm u v), Real.cos_pi_div_two] at hc
    exact norm_eq_zero.mp hc
  · intro h
    rw [h, norm_zero, Real.arccos_zero]; ring

/-- Unitary transformations preserve `dist` on `UnitCurvatureCP d`. -/
@[simp, grind =]
theorem dist_unitaryUnitCP {d : ℕ} (U : Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (p q : UnitCurvatureCP d) :
    dist (unitaryUnitCP d U p) (unitaryUnitCP d U q) = dist p q := by
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓘(ℝ, Fin d → ℂ)),
    IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓘(ℝ, Fin d → ℂ)),
    (unitaryUnitCP d U).riemannianEDist_eq]

/-- Along `unitCPGeodesic hu hv huv`, `dist (γ 0) (γ t) = t` for `t ∈ [0, π]`. -/
theorem dist_unitCPGeodesic_zero {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    dist (unitCPGeodesic hu hv huv 0) (unitCPGeodesic hu hv huv t) = t := by
  rw [unitCPGeodesic_zero, unitCPGeodesic_def,
    dist_unitCP_eq hu (norm_unitCPGeodesicVec hu hv huv t)]
  have hinner : ⟪u, unitCPGeodesicVec u v t⟫_ℂ = (Real.cos (t / 2) : ℂ) := by
    simp [unitCPGeodesicVec_def, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hu, huv]
  have hcos_nn : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg hcos_nn,
    Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  ring

/-- For `1 ≤ d`, the intrinsic diameter of `UnitCurvatureCP d` equals `π`. -/
theorem diam_unitCP_eq_pi {d : ℕ} (hd : 1 ≤ d) :
    Metric.diam (Set.univ : Set (UnitCurvatureCP d)) = Real.pi := by
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le Real.pi_pos.le fun p _ q _ ↦ dist_unitCP_le_pi p q
  · let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin (d + 1)) :=
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := norm_single_unit (d := d) 0
    have he₁ : ‖e₁‖ = 1 := norm_single_unit (d := d) ⟨1, by omega⟩
    have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := inner_single_zero_one hd
    have hdist : dist (unitCPMk e₀ (by intro h; simp [h] at he₀))
        (unitCPMk e₁ (by intro h; simp [h] at he₁)) = Real.pi :=
      (dist_unitCP_eq_pi_iff he₀ he₁).mpr he₀₁
    rw [← hdist]
    have hcomp : IsCompact (Set.univ : Set (UnitCurvatureCP d)) :=
      isCompact_univ_iff.mpr
        (WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm.compactSpace
    exact Metric.dist_le_diam_of_mem hcomp.isBounded (mem_univ _) (mem_univ _)

end IntrinsicDistance

end ComplexProjective
