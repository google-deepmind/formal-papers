/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TranslatingSoliton.Entropy

import PaperLib.Geometry.GeometricFlow.VerticalTranslatorHuisken
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Entropy of 2D Radial Bowl Translators via Cylindrical Asymptotics

This module deduces Hershkovits's exact Colding–Minicozzi entropy
`MeasureTheory.sphereEntropy 1 = √(2π / e)` for radial entire 2D vertical graphical translators
satisfying the bowl ODE bounds and logarithmic deviation from `r ^ 2 / 2`, combining Huisken
monotonicity (`PaperLib.Geometry.GeometricFlow.VerticalTranslatorHuisken`) with cylindrical
asymptotic convergence via polar coordinates and dominated convergence, under standard Lean axioms.

## Main results

* `PaperLib.GeometricFlow.tendsto_hypersurfaceGaussianF_radialTranslatorGraph_atTop`:
  cylindrical asymptotic convergence of `F` along `(x₀ + (R² / 2) e₃, t₀ + R² / 2)` to
  `MeasureTheory.sphereEntropy 1`.
* `PaperLib.GeometricFlow.hypersurfaceEntropy_radialTranslatorGraph_eq_sphereEntropy_one`:
  exact Colding–Minicozzi entropy `ENNReal.ofReal (MeasureTheory.sphereEntropy 1)`.

## References

* O. Hershkovits, *Translators asymptotic to cylinders*, J. Reine Angew. Math. **766** (2020),
  61–71, Theorem 1.2.
* G. Huisken, *Asymptotic behavior for singularities of the mean curvature flow*, J. Differential
  Geom. **31** (1990), no. 1, 285–299.
* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti Topology
  TranslatingSoliton
open scoped ENNReal Gradient NNReal Real RealInnerProductSpace

section CylindricalAsymptoticLimit

private noncomputable def e3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (Fin.last 2) (1 : ℝ)

private noncomputable def euclideanFin2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [sq]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq_real {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-a * t ^ 2)) := by
  let C : ℝ := 1 + (Nat.factorial k : ℝ) / (a / 2) ^ k
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  have hpow_le : |t| ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt |t| 1 with ht | ht
    · have hp : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hsq : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
      linarith
    · have h1 := pow_le_pow_right₀ ht.le (by omega : k ≤ 2 * k)
      rw [pow_mul, sq_abs, ← pow_mul] at h1; linarith
  have hfac : t ^ (2 * k) ≤
      ((Nat.factorial k : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * t ^ 2) := by
    have hexp := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) (by positivity) k
    rw [mul_pow, ← pow_mul, div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hle1 : |t| ^ k ≤ C * Real.exp ((a / 2) * t ^ 2) := by
    dsimp [C]; nlinarith [Real.one_le_exp (by positivity : 0 ≤ (a / 2) * t ^ 2)]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans_eq <| by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma phi_bounds_of_ode {phi w : ℝ → ℝ} (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r) :
    ContinuousOn phi (Ici 0) ∧ StrictMonoOn phi (Ici 0) ∧
      ∀ {r : ℝ}, 0 ≤ r → r ^ 2 / 4 ≤ phi r ∧ phi r ≤ r ^ 2 / 2 := by
  have hc : ContinuousOn phi (Ici 0) := fun r hr ↦ (hphi_deriv hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn phi (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ)) hc
      (fun r hr ↦ (hphi_deriv (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Ici] at hr; linarith [mem_Ioi.mp hr, (hw_bounds hr).1])
  have hlo : AntitoneOn (fun r ↦ r ^ 2 / 4 - phi r) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      ((continuous_pow 2 |>.div_const 4).continuousOn.sub hc)
      (fun r hr ↦ ((((hasDerivAt_pow 2 r).div_const 4).sub
        (hphi_deriv (interior_subset hr))).congr_deriv
          (show 2 * r ^ (2 - 1) / 4 - w r = r / 2 - w r by ring)).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Ici] at hr; linarith [mem_Ioi.mp hr, (hw_bounds hr).1])
  have hhi : AntitoneOn (fun r ↦ phi r - r ^ 2 / 2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (hc.sub (continuous_pow 2 |>.div_const 2).continuousOn)
      (fun r hr ↦ (((hphi_deriv (interior_subset hr)).sub
        ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv
          (show w r - 2 * r ^ (2 - 1) / 2 = w r - r by ring)).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Ici] at hr; linarith [mem_Ioi.mp hr, (hw_bounds hr).2])
  exact ⟨hc, hmono, fun {r} hr ↦ ⟨by linarith [hlo (mem_Ici.mpr le_rfl) hr hr, hphi0],
    by linarith [hhi (mem_Ici.mpr le_rfl) hr hr, hphi0]⟩⟩

private lemma radialGraph_grad_and_bounds {b : EuclideanSpace ℝ (Fin 2) → ℝ} {phi w : ℝ → ℝ}
    (hb_rad : ∀ x, b x = phi ‖x‖) (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r) :
    Differentiable ℝ b ∧ (∀ x, ‖∇ b x‖ ≤ 1 * (1 + ‖x‖)) ∧
      (∀ x, |b x| ≤ 1 * (1 + ‖x‖ ^ 2)) ∧
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 → graphAreaElement b x = √(1 + w ‖x‖ ^ 2) := by
  obtain ⟨_, _, hbounds⟩ := phi_bounds_of_ode hphi0 hphi_deriv hw_bounds
  have h0 : HasFDerivAt b (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero (f' := (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)),
      Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]; refine ⟨2 * c, by positivity, fun y hy ↦ ?_⟩
    obtain ⟨hge, hle⟩ := hbounds (norm_nonneg y)
    simp only [zero_add, sub_zero, zero_apply, dist_zero_right, hb_rad,
      norm_zero, hphi0, Real.norm_eq_abs] at *
    rw [abs_of_nonneg (by linarith [sq_nonneg ‖y‖] : 0 ≤ phi ‖y‖)]; nlinarith [norm_nonneg y]
  have hb_d {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) :
      HasFDerivAt b ((w ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
    have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv
        (by ext v; simp [innerSL_apply_apply])
    have hnorm_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
        ((‖x‖)⁻¹ • innerSL ℝ x) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) = fun y ↦ √(‖y‖ ^ 2) from
        funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm]
      refine ((Real.hasDerivAt_sqrt (sq_pos_of_pos hx).ne').comp_hasFDerivAt x hnsq).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq hx.le]
      field_simp [hx.ne']
    rw [show b = fun y ↦ phi ‖y‖ from funext hb_rad]
    exact ((hphi_deriv hx.le).comp_hasFDerivAt x hnorm_d).congr_fderiv
      (by ext v; simp [smul_apply, smul_eq_mul, div_eq_mul_inv]; ring)
  have hgrad {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) : ∇ b x = (w ‖x‖ / ‖x‖) • x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hb_d hx0).fderiv, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, real_inner_comm]
  refine ⟨fun x ↦ if hx : x = 0 then hx ▸ h0.differentiableAt else (hb_d hx).differentiableAt,
    fun x ↦ ?_, fun x ↦ ?_, fun {x} hx0 ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0; have hg0 : ∇ b 0 = 0 := ext_inner_right ℝ fun v ↦ by
        rw [inner_gradient_left, h0.fderiv]; simp
      simp [hg0]
    · have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hw := hw_bounds hx
      rw [hgrad hx0, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith),
        abs_of_pos hx, div_mul_cancel₀ _ hx.ne']
      linarith
  · obtain ⟨hge, hle⟩ := hbounds (norm_nonneg x)
    rw [hb_rad, abs_of_nonneg (by linarith [sq_nonneg ‖x‖] : 0 ≤ phi ‖x‖)]
    linarith [sq_nonneg ‖x‖]
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hw := hw_bounds hx
    rw [graphAreaElement_apply, hgrad hx0, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith), abs_of_pos hx, div_mul_cancel₀ _ hx.ne']

private noncomputable def radialPhiInv (phi : ℝ → ℝ) (R y : ℝ) : ℝ := by
  classical
  exact if h : ∃ r ∈ Ioi (0 : ℝ), (phi r - R ^ 2 / 2) / R = y then Classical.choose h else 0

private lemma radialPhiInv_props {phi : ℝ → ℝ} (hphi0 : phi 0 = 0)
    (hc : ContinuousOn phi (Ici 0)) (hmono : StrictMonoOn phi (Ici 0))
    (hlo : ∀ {r : ℝ}, 0 ≤ r → r ^ 2 / 4 ≤ phi r) {R : ℝ} (hR : 0 < R) :
    (∀ {y : ℝ}, -R / 2 < y →
      0 < radialPhiInv phi R y ∧ phi (radialPhiInv phi R y) = R ^ 2 / 2 + R * y) ∧
    (∀ {r : ℝ}, 0 < r → -R / 2 < (phi r - R ^ 2 / 2) / R ∧
      radialPhiInv phi R ((phi r - R ^ 2 / 2) / R) = r) ∧
    Monotone (radialPhiInv phi R) := by
  classical
  have hex {y : ℝ} (hy : -R / 2 < y) : ∃ r ∈ Ioi (0 : ℝ), (phi r - R ^ 2 / 2) / R = y := by
    let M : ℝ := 2 * R + 4 * |y| + 2
    have hM : 0 < M := by positivity
    let f : ℝ → ℝ := fun r ↦ (phi r - R ^ 2 / 2) / R
    have hf_c : ContinuousOn f (Icc 0 M) :=
      ((hc.mono Icc_subset_Ici_self).sub continuousOn_const).div_const R
    have hf0 : f 0 = -R / 2 := by dsimp [f]; rw [hphi0]; field_simp [hR.ne']; ring
    have hfM : y < f M := by
      have hphiM : M ^ 2 / 4 ≤ phi M := hlo hM.le
      have hquad : R ^ 2 / 2 + R * y < M ^ 2 / 4 := by
        have hy_le : R * y ≤ R * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) hR.le
        have hM_sq : (2 * R + 4 * |y| + 2) ^ 2 =
            4 * R ^ 2 + 16 * R * |y| + 8 * R + 16 * |y| ^ 2 + 16 * |y| + 4 := by ring
        nlinarith [sq_nonneg R, sq_nonneg |y|, abs_nonneg y]
      dsimp [f]; rw [lt_div_iff₀ hR]; linarith
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hM.le hf_c ⟨hf0 ▸ hy, hfM⟩
    exact ⟨r, hr.1, hfr⟩
  have hspec {y : ℝ} (hy : -R / 2 < y) :
      0 < radialPhiInv phi R y ∧ phi (radialPhiInv phi R y) = R ^ 2 / 2 + R * y := by
    have h := hex hy
    have hc1 := Classical.choose_spec h
    simp only [radialPhiInv, h, ↓reduceDIte]
    have h2 := hc1.2
    rw [div_eq_iff hR.ne'] at h2
    exact ⟨hc1.1, by linarith⟩
  have hleft {r : ℝ} (hr : 0 < r) :
      -R / 2 < (phi r - R ^ 2 / 2) / R ∧ radialPhiInv phi R ((phi r - R ^ 2 / 2) / R) = r := by
    have hphir : 0 < phi r := hphi0 ▸ hmono (mem_Ici.mpr le_rfl) hr.le hr
    have hy : -R / 2 < (phi r - R ^ 2 / 2) / R := by
      rw [lt_div_iff₀ hR]; linarith [show (-R / 2) * R = -(R ^ 2 / 2) by ring]
    obtain ⟨hr', hphi'⟩ := hspec hy
    refine ⟨hy, hmono.injOn hr'.le hr.le ?_⟩
    rw [hphi']; field_simp [hR.ne']; ring
  refine ⟨hspec, hleft, fun y₁ y₂ hy₁₂ ↦ ?_⟩
  by_cases h1 : -R / 2 < y₁
  · obtain ⟨hr1, hphi1⟩ := hspec h1
    obtain ⟨hr2, hphi2⟩ := hspec (h1.trans_le hy₁₂)
    exact (hmono.le_iff_le hr1.le hr2.le).mp (by rw [hphi1, hphi2]; nlinarith)
  · have hnone : ¬∃ r ∈ Ioi (0 : ℝ), (phi r - R ^ 2 / 2) / R = y₁ := fun ⟨r, hr, hEq⟩ ↦
      h1 (hEq ▸ (hleft hr).1)
    simp only [radialPhiInv, hnone, ↓reduceDIte]
    by_cases h2 : -R / 2 < y₂
    · exact (hspec h2).1.le
    · have hnone2 : ¬∃ r ∈ Ioi (0 : ℝ), (phi r - R ^ 2 / 2) / R = y₂ := fun ⟨r, hr, hEq⟩ ↦
        h2 (hEq ▸ (hleft hr).1)
      split_ifs with h
      · exact absurd h hnone2
      · rfl

private noncomputable def cylIntegrand (phi w : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ R y : ℝ) : ℝ :=
  if -R / 2 < y then
    let r := radialPhiInv phi R y; let τ := t₀ + R ^ 2 / 2
    (4 * Real.pi * τ)⁻¹ * (R * r / w r) *
      Real.exp (-(R * y - x₀ (Fin.last 2)) ^ 2 / (4 * τ)) * √(1 + w r ^ 2) *
      ∫ θ in -Real.pi..Real.pi,
        Real.exp (-‖circleMap 0 r θ - euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 /
          (4 * τ))
  else 0

private lemma measurable_cylIntegrand {phi w : ℝ → ℝ} (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Measurable (cylIntegrand phi w x₀ t₀ R) := by
  obtain ⟨hc, hmono, hbounds⟩ := phi_bounds_of_ode hphi0 hphi_deriv hw_bounds
  obtain ⟨hspec, _, hr_mono⟩ := radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR
  let τ := t₀ + R ^ 2 / 2
  let c₀ := euclideanFin2EquivComplex (horizontalProj x₀)
  let z₀ := x₀ (Fin.last 2)
  have hcont_I : Continuous (fun r : ℝ ↦
      ∫ θ in -Real.pi..Real.pi, Real.exp (-‖circleMap 0 r θ - c₀‖ ^ 2 / (4 * τ))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have hcm : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) = fun p ↦
          (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) from funext fun p ↦ by simp [circleMap]]
      fun_prop
    exact Real.continuous_exp.comp ((((hcm.sub continuous_const).norm.pow 2).neg).div_const _)
  have heq : cylIntegrand phi w x₀ t₀ R = fun y ↦ if -R / 2 < y then
      (4 * Real.pi * τ)⁻¹ * (R * radialPhiInv phi R y / deriv phi (radialPhiInv phi R y)) *
        Real.exp (-(R * y - z₀) ^ 2 / (4 * τ)) * √(1 + deriv phi (radialPhiInv phi R y) ^ 2) *
        ∫ θ in -Real.pi..Real.pi, Real.exp (-‖circleMap 0 (radialPhiInv phi R y) θ - c₀‖ ^ 2 /
          (4 * τ)) else 0 := by
    ext y; by_cases hy : -R / 2 < y
    · simp only [cylIntegrand, τ, c₀, z₀, hy, ↓reduceIte, (hphi_deriv (hspec hy).1.le).deriv]
    · simp [cylIntegrand, hy]
  rw [heq]
  have hm_r : Measurable (radialPhiInv phi R) := hr_mono.measurable
  have hm_d : Measurable (fun y ↦ deriv phi (radialPhiInv phi R y)) :=
    (measurable_deriv phi).comp hm_r
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (((((measurable_const.mul ((measurable_const.mul hm_r).div hm_d)).mul
    (Real.continuous_exp.measurable.comp
      ((((measurable_const.mul measurable_id).sub measurable_const).pow_const
        2).neg.div_const _))).mul
    (Real.continuous_sqrt.measurable.comp (measurable_const.add (hm_d.pow_const 2)))).mul
    (hcont_I.measurable.comp hm_r)))

private lemma gaussianF_toReal_eq_integral_cylIntegrand
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {phi w : ℝ → ℝ} (hb_rad : ∀ x, b x = phi ‖x‖)
    (hphi0 : phi 0 = 0) (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) (hτ : 0 < t₀ + R ^ 2 / 2) :
    (hypersurfaceGaussianF (x₀ + (R ^ 2 / 2) • e3) (t₀ + R ^ 2 / 2)
        (Set.range (graphImmersion b))).toReal =
      ∫ y : ℝ, cylIntegrand phi w x₀ t₀ R y := by
  obtain ⟨hc, hmono, hbounds⟩ := phi_bounds_of_ode hphi0 hphi_deriv hw_bounds
  obtain ⟨_, hleft, _⟩ := radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR
  obtain ⟨hb_diff, hb_grad, _, harea_nz⟩ :=
    radialGraph_grad_and_bounds hb_rad hphi0 hphi_deriv hw_bounds
  let X_R := x₀ + (R ^ 2 / 2) • e3; let τ := t₀ + R ^ 2 / 2
  let z₀ := x₀ (Fin.last 2); let c₀ := euclideanFin2EquivComplex (horizontalProj x₀)
  have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖graphImmersion b x - X_R‖ ^ 2 / (4 * τ)) * graphAreaElement b x) :=
    integrable_exp_mul_graphAreaElement_of_linearGrad hb_diff hb_grad X_R hτ
  rw [hypersurfaceGaussianF_range_graphImmersion_eq_ofReal_integral hb_diff X_R hτ hint_x,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun x ↦
      mul_nonneg (Real.exp_pos _).le (graphAreaElement_pos b x).le))]
  let e := euclideanFin2EquivComplex.symm.toMeasurableEquiv
  let eFwd := euclideanFin2EquivComplex.toMeasurableEquiv
  have heFwd : MeasurePreserving eFwd volume volume := euclideanFin2EquivComplex.measurePreserving
  let gC : ℂ → ℝ := fun z ↦
    Real.exp (-‖graphImmersion b (e z) - X_R‖ ^ 2 / (4 * τ)) * graphAreaElement b (e z)
  have hint_z : Integrable gC := (heFwd.integrable_comp_emb eFwd.measurableEmbedding).mp <| by
    have hfun : gC ∘ eFwd = fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖graphImmersion b x - X_R‖ ^ 2 / (4 * τ)) * graphAreaElement b x := by
      ext x; simp [gC, e, eFwd]
    rw [hfun]; exact hint_x
  have h_eq1 : (∫ x : EuclideanSpace ℝ (Fin 2),
      Real.exp (-‖graphImmersion b x - X_R‖ ^ 2 / (4 * τ)) * graphAreaElement b x) =
      ∫ z : ℂ, gC z := by
    rw [← heFwd.integral_comp' gC]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [gC, e, eFwd]
  have h_eq2 : (∫ z : ℂ, gC z) = ∫ r in Ioi (0 : ℝ), r * ∫ θ in -Real.pi..Real.pi,
      Real.exp (-(phi r - R ^ 2 / 2 - z₀) ^ 2 / (4 * τ)) * √(1 + w r ^ 2) *
        Real.exp (-‖circleMap 0 r θ - c₀‖ ^ 2 / (4 * τ)) := by
    rw [hint_z.integral_eq_integral_circleMap 0]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_eq_mul]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hex : e (circleMap 0 r θ) ≠ 0 := by
      intro h0
      have : ‖e (circleMap 0 r θ)‖ = 0 := by rw [h0, norm_zero]
      have hnorm_e : ‖e (circleMap 0 r θ)‖ = r := by
        simpa [e, LinearIsometryEquiv.norm_map] using hnorm
      linarith [mem_Ioi.mp hr]
    have hnorm_e : ‖e (circleMap 0 r θ)‖ = r := by
      simpa [e, LinearIsometryEquiv.norm_map] using hnorm
    have hhoriz : ‖e (circleMap 0 r θ) - horizontalProj X_R‖ ^ 2 =
        ‖circleMap 0 r θ - c₀‖ ^ 2 := by
      have hproj : horizontalProj X_R = horizontalProj x₀ := by
        ext i
        have he3i : e3 i.castSucc = 0 := by fin_cases i <;> simp [e3]
        simp [X_R, horizontalProj_apply_coord, he3i]
      rw [hproj, ← euclideanFin2EquivComplex.symm.norm_map (circleMap 0 r θ - c₀)]
      simp [e, c₀, map_sub]
    have hlast : (graphImmersion b (e (circleMap 0 r θ)) - X_R) (Fin.last 2) =
        phi r - R ^ 2 / 2 - z₀ := by
      have he3_last : e3 (Fin.last 2) = 1 := by simp [e3]
      simp only [X_R, PiLp.sub_apply, graphImmersion_last, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, he3_last, mul_one, hb_rad, hnorm_e, z₀]
      ring
    have hnsq : ‖graphImmersion b (e (circleMap 0 r θ)) - X_R‖ ^ 2 =
        ‖circleMap 0 r θ - c₀‖ ^ 2 + (phi r - R ^ 2 / 2 - z₀) ^ 2 := by
      rw [norm_sq_eq_norm_sq_horizontalProj_add_sq_last, map_sub, horizontalProj_graphImmersion,
        hhoriz, hlast]
    have ha_eq : graphAreaElement b (e (circleMap 0 r θ)) = √(1 + w r ^ 2) := by
      rw [harea_nz hex, hnorm_e]
    dsimp [gC]; rw [hnsq, ha_eq, show -(‖circleMap 0 r θ - c₀‖ ^ 2 + (phi r - R ^ 2 / 2 - z₀) ^ 2) /
        (4 * τ) = -(phi r - R ^ 2 / 2 - z₀) ^ 2 / (4 * τ) + -‖circleMap 0 r θ - c₀‖ ^ 2 / (4 * τ) by
      ring, Real.exp_add]
    ring
  have h_eq3 : (4 * Real.pi * τ)⁻¹ * ∫ z : ℂ, gC z =
      ∫ r in Ioi (0 : ℝ), |(fun r ↦ w r / R) r| •
        cylIntegrand phi w x₀ t₀ R ((phi r - R ^ 2 / 2) / R) := by
    rw [h_eq2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    obtain ⟨hy, hinv⟩ := hleft hr
    have hw := hw_bounds hr
    have hw_pos : 0 < w r := by linarith
    have harg : R * ((phi r - R ^ 2 / 2) / R) - z₀ = phi r - R ^ 2 / 2 - z₀ := by
      field_simp [hR.ne']
    have h_pre : (4 * Real.pi * τ)⁻¹ * (r *
        (Real.exp (-(phi r - R ^ 2 / 2 - z₀) ^ 2 / (4 * τ)) * √(1 + w r ^ 2) *
          ∫ θ in -Real.pi..Real.pi, Real.exp (-‖circleMap 0 r θ - c₀‖ ^ 2 / (4 * τ)))) =
        (w r / R) * ((4 * Real.pi * τ)⁻¹ * (R * r / w r) *
          Real.exp (-(R * ((phi r - R ^ 2 / 2) / R) - z₀) ^ 2 / (4 * τ)) * √(1 + w r ^ 2) *
          ∫ θ in -Real.pi..Real.pi, Real.exp (-‖circleMap 0 r θ - c₀‖ ^ 2 / (4 * τ))) := by
      rw [harg]; field_simp [hR.ne', hw_pos.ne']
    rw [intervalIntegral.integral_const_mul]
    simpa only [cylIntegrand, hy, ↓reduceIte, hinv, smul_eq_mul,
      abs_of_pos (div_pos hw_pos hR), τ, z₀, c₀] using h_pre
  let f : ℝ → ℝ := fun r ↦ (phi r - R ^ 2 / 2) / R
  have hf_img : f '' Ioi 0 = Ioi (-R / 2) := by
    ext y; constructor
    · rintro ⟨r, hr, rfl⟩; exact (hleft hr).1
    · intro hy
      have hprop :=
        (radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR).1 hy
      refine ⟨radialPhiInv phi R y, hprop.1, ?_⟩
      dsimp [f]; rw [hprop.2]; field_simp [hR.ne']; ring
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := f) measurableSet_Ioi
    (fun r hr ↦ (((hphi_deriv (mem_Ioi.mp hr).le).sub_const _).div_const R).hasDerivWithinAt)
    (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
      dsimp [f] at hEq
      rw [← (hleft hr₁).2, ← (hleft hr₂).2, hEq])
    (cylIntegrand phi w x₀ t₀ R)
  rw [h_eq1, h_eq3, ← hcov, hf_img]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [mem_Ioi, not_lt] at hy; simp [cylIntegrand, hy]

private lemma cylIntegrand_uniform_bound {phi w : ℝ → ℝ} (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ Integrable (fun y : ℝ ↦
        4 * Real.exp (x₀ (Fin.last 2) ^ 2 / 4) * (3 + 2 * |y|) * Real.exp (-y ^ 2 / 8)) ∧
      ∀ {R : ℝ}, R₀ ≤ R → ∀ y : ℝ,
        0 ≤ cylIntegrand phi w x₀ t₀ R y ∧
          cylIntegrand phi w x₀ t₀ R y ≤
            4 * Real.exp (x₀ (Fin.last 2) ^ 2 / 4) * (3 + 2 * |y|) * Real.exp (-y ^ 2 / 8) := by
  obtain ⟨hc, hmono, hbounds⟩ := phi_bounds_of_ode hphi0 hphi_deriv hw_bounds
  let z₀ := x₀ (Fin.last 2)
  let R₀ : ℝ := max 2 (√(4 * |t₀| + 4))
  have hint : Integrable (fun y : ℝ ↦
      4 * Real.exp (z₀ ^ 2 / 4) * (3 + 2 * |y|) * Real.exp (-y ^ 2 / 8)) := by
    have h0 := (integrable_abs_pow_mul_exp_neg_mul_sq_real
      (by norm_num : (0 : ℝ) < 1 / 8) 0).const_mul 3
    have h1 := (integrable_abs_pow_mul_exp_neg_mul_sq_real
      (by norm_num : (0 : ℝ) < 1 / 8) 1).const_mul 2
    have hexp (y : ℝ) : Real.exp (-(1 / 8 : ℝ) * y ^ 2) = Real.exp (-y ^ 2 / 8) := by
      congr 1; ring
    refine ((h0.add h1).const_mul (4 * Real.exp (z₀ ^ 2 / 4))).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    simp only [pow_zero, one_mul, pow_one, hexp]
    ring
  refine ⟨R₀, le_max_left _ _, hint, fun {R} hR y ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_sq : 4 * |t₀| + 4 ≤ R ^ 2 := by
    have h1 : √(4 * |t₀| + 4) ≤ R := (le_max_right _ _).trans hR
    simpa [Real.sq_sqrt (by positivity : 0 ≤ 4 * |t₀| + 4)] using
      pow_le_pow_left₀ (by positivity) h1 2
  let τ := t₀ + R ^ 2 / 2
  have hτ_lo : R ^ 2 / 4 ≤ τ := by dsimp [τ]; linarith [neg_abs_le t₀, abs_nonneg t₀]
  have hτ_hi : τ ≤ R ^ 2 := by dsimp [τ]; linarith [le_abs_self t₀, abs_nonneg t₀]
  have hτ1 : 1 ≤ τ := by
    have h4R : 4 ≤ R ^ 2 := by nlinarith
    linarith [hτ_lo]
  by_cases hy : -R / 2 < y
  · obtain ⟨hr_pos, hphir⟩ :=
      (radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR_pos).1 hy
    set r := radialPhiInv phi R y
    have hw := hw_bounds hr_pos
    have hw_pos : 0 < w r := by linarith
    have hr_le : r ≤ 2 * R * (1 + |y|) := by
      have hsq : r ^ 2 ≤ (2 * R * (1 + |y|)) ^ 2 := by
        have hlo := (hbounds hr_pos.le).1
        have h4 : r ^ 2 ≤ 2 * R ^ 2 + 4 * R * |y| := by
          linarith [mul_le_mul_of_nonneg_left (le_abs_self y) hR_pos.le]
        nlinarith [sq_nonneg R, sq_nonneg |y|, abs_nonneg y, mul_nonneg hR_pos.le (abs_nonneg y)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hθ_nn : 0 ≤ ∫ θ in -Real.pi..Real.pi, Real.exp
        (-‖circleMap 0 r θ - euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 / (4 * τ)) :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ (Real.exp_pos _).le
    have hθ_le : ∫ θ in -Real.pi..Real.pi, Real.exp
        (-‖circleMap 0 r θ - euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 / (4 * τ)) ≤
        2 * Real.pi := by
      have hcont_θ : Continuous (fun θ : ℝ ↦ Real.exp (-‖circleMap 0 r θ -
          euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 / (4 * τ))) := by
        rw [show (fun θ : ℝ ↦ Real.exp (-‖circleMap 0 r θ - euclideanFin2EquivComplex
            (horizontalProj x₀)‖ ^ 2 / (4 * τ))) = fun θ : ℝ ↦ Real.exp
            (-‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
              euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 / (4 * τ)) by
          ext θ; simp [circleMap]]
        fun_prop
      have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-‖circleMap 0 r θ -
          euclideanFin2EquivComplex (horizontalProj x₀)‖ ^ 2 / (4 * τ)))
          volume (-Real.pi) Real.pi :=
        hcont_θ.intervalIntegrable _ _
      have hmono_int := intervalIntegral.integral_mono_on
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        hint_θ intervalIntegrable_const fun θ _ ↦ Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      simpa [intervalIntegral.integral_const, sub_neg_eq_add, two_mul] using hmono_int
    have hf1 : (4 * Real.pi * τ)⁻¹ ≤ (Real.pi * R ^ 2)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    have hf2 : R * r / w r ≤ 2 * R := by
      rw [div_le_iff₀ hw_pos]; nlinarith [hw.1]
    have hf3 : Real.exp (-(R * y - z₀) ^ 2 / (4 * τ)) ≤
        Real.exp (z₀ ^ 2 / 4) * Real.exp (-y ^ 2 / 8) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq_split : R ^ 2 * y ^ 2 / 2 - z₀ ^ 2 ≤ (R * y - z₀) ^ 2 := by
        nlinarith [sq_nonneg (R * y - 2 * z₀)]
      have h_est1 : -(R * y - z₀) ^ 2 / (4 * τ) ≤
          -(R ^ 2 * y ^ 2 / 2) / (4 * τ) + z₀ ^ 2 / (4 * τ) := by
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
      have h_est2 : z₀ ^ 2 / (4 * τ) ≤ z₀ ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h_est3 : -(R ^ 2 * y ^ 2 / 2) / (4 * τ) ≤ -y ^ 2 / 8 := by
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg y]
      linarith
    have hf4 : √(1 + w r ^ 2) ≤ R * (3 + 2 * |y|) := by
      have hsq : √(1 + w r ^ 2) ≤ 1 + r :=
        (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [hw.2]⟩
      linarith
    refine ⟨?_, ?_⟩
    · simp only [cylIntegrand, hy, ↓reduceIte]; positivity
    · simp only [cylIntegrand, hy, ↓reduceIte]
      calc _ ≤ (Real.pi * R ^ 2)⁻¹ * (2 * R) *
            (Real.exp (z₀ ^ 2 / 4) * Real.exp (-y ^ 2 / 8)) *
            (R * (3 + 2 * |y|)) * (2 * Real.pi) := by
            gcongr
        _ = 4 * Real.exp (z₀ ^ 2 / 4) * (3 + 2 * |y|) * Real.exp (-y ^ 2 / 8) := by
            field_simp [Real.pi_pos.ne', hR_pos.ne']; ring
  · simp only [cylIntegrand, hy, ↓reduceIte]
    exact ⟨le_rfl, by positivity⟩

private lemma cylIntegrand_tendsto {phi w : ℝ → ℝ} (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (hphi_lower : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ ∀ {r : ℝ}, 0 ≤ r →
      r ^ 2 / 2 - C₀ * Real.log (r + 2) - C₁ ≤ phi r)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ y : ℝ) :
    Tendsto (fun R : ℝ ↦ cylIntegrand phi w x₀ t₀ R y) atTop
      (𝓝 (Real.exp (-1 / 2) * Real.exp (-y ^ 2 / 2))) := by
  obtain ⟨hc, hmono, hbounds⟩ := phi_bounds_of_ode hphi0 hphi_deriv hw_bounds
  obtain ⟨C₀, C₁, hC₀, hlow⟩ := hphi_lower
  let z₀ := x₀ (Fin.last 2); let c₀ := euclideanFin2EquivComplex (horizontalProj x₀)
  have hR_ev : ∀ᶠ R : ℝ in atTop,
      2 ≤ R ∧ -R / 2 < y ∧ 0 < t₀ + R ^ 2 / 2 ∧ 4 * ‖c₀‖ + 2 ≤ R :=
    (((eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop (2 * |y| + 2))).and
      ((eventually_ge_atTop (√(4 * |t₀| + 4))).and (eventually_ge_atTop (4 * ‖c₀‖ + 2)))).mono
      fun R ⟨⟨h2, hy⟩, ht, hc₀⟩ ↦ ⟨h2, by linarith [neg_abs_le y], by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ √(4 * |t₀| + 4)) ht 2
        rw [Real.sq_sqrt (by positivity)] at this
        linarith [neg_abs_le t₀, abs_nonneg t₀], hc₀⟩
  let r : ℝ → ℝ := fun R ↦ radialPhiInv phi R y
  have hr_ratio : Tendsto (fun R ↦ r R / R) atTop (𝓝 1) := by
    have hsq_lim : Tendsto (fun R ↦ (r R / R) ^ 2) atTop (𝓝 1) := by
      let lo : ℝ → ℝ := fun R ↦ 1 + 2 * y / R
      let hi : ℝ → ℝ := fun R ↦
        1 + 2 * y / R + 2 * C₀ * (2 * R * (1 + |y|) + 1) / R ^ 2 + 2 * C₁ / R ^ 2
      have hlo_lim : Tendsto lo atTop (𝓝 1) := by
        simpa [lo] using
          tendsto_const_nhds.add ((tendsto_const_nhds (x := 2 * y)).div_atTop tendsto_id)
      have hhi_lim : Tendsto hi atTop (𝓝 1) := by
        have hterm1 :
            Tendsto (fun R : ℝ ↦ 2 * C₀ * (2 * R * (1 + |y|) + 1) / R ^ 2) atTop (𝓝 0) := by
          have hrew : (fun R : ℝ ↦ 2 * C₀ * (2 * R * (1 + |y|) + 1) / R ^ 2) =ᶠ[atTop] fun R ↦
              4 * C₀ * (1 + |y|) / R + 2 * C₀ / R ^ 2 :=
            (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by
              field_simp [(by linarith : R ≠ 0)]; ring
          have hsum :=
            ((tendsto_const_nhds (x := 4 * C₀ * (1 + |y|))).div_atTop tendsto_id).add
              ((tendsto_const_nhds (x := 2 * C₀)).div_atTop
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
          rw [add_zero] at hsum
          exact hsum.congr' hrew.symm
        have hsum := (hlo_lim.add hterm1).add
          ((tendsto_const_nhds (x := 2 * C₁)).div_atTop
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        rw [add_zero, add_zero] at hsum
        exact hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [hR_ev] with R ⟨h2, hy, _, _⟩
        have hR : 0 < R := by linarith
        obtain ⟨hr_pos, hphir⟩ :=
          (radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR).1 hy
        have hhi := (hbounds hr_pos.le).2
        dsimp [lo]; rw [div_pow, le_div_iff₀ (sq_pos_of_pos hR)]
        have : (1 + 2 * y / R) * R ^ 2 = R ^ 2 + 2 * R * y := by field_simp [hR.ne']
        linarith
      · filter_upwards [hR_ev] with R ⟨h2, hy, _, _⟩
        have hR : 0 < R := by linarith
        obtain ⟨hr_pos, hphir⟩ :=
          (radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR).1 hy
        have hr_le : r R ≤ 2 * R * (1 + |y|) := by
          have hsq : r R ^ 2 ≤ (2 * R * (1 + |y|)) ^ 2 := by
            have := (hbounds hr_pos.le).1
            nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) hR.le, sq_nonneg R, sq_nonneg |y|,
              abs_nonneg y, mul_nonneg hR.le (abs_nonneg y)]
          exact le_of_sq_le_sq hsq (by positivity)
        have hlog : Real.log (r R + 2) ≤ 2 * R * (1 + |y|) + 1 := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r R + 2)]
        have h2c : r R ^ 2 ≤ R ^ 2 + 2 * R * y + 2 * C₀ * (2 * R * (1 + |y|) + 1) + 2 * C₁ := by
          have := hlow hr_pos.le
          have hC := mul_le_mul_of_nonneg_left hlog hC₀
          linarith
        dsimp [hi]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR)]
        have : (1 + 2 * y / R + 2 * C₀ * (2 * R * (1 + |y|) + 1) / R ^ 2 + 2 * C₁ / R ^ 2) *
            R ^ 2 = R ^ 2 + 2 * R * y + 2 * C₀ * (2 * R * (1 + |y|) + 1) + 2 * C₁ := by
          field_simp [hR.ne']
        linarith
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim).congr' <|
      hR_ev.mono fun R ⟨h2, hy, _, _⟩ ↦ Real.sqrt_sq (div_nonneg
        ((radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) (by linarith)).1 hy).1.le
        (by linarith))
    simpa using hsqrt
  have h_half : ∀ᶠ R : ℝ in atTop, R / 2 ≤ r R :=
    (hR_ev.and (hr_ratio (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).mono
      fun R ⟨⟨h2, _, _, _⟩, hhalf⟩ ↦ by
        have hR : 0 < R := by linarith
        linarith [(lt_div_iff₀ hR).mp hhalf]
  have hr_atTop : Tendsto r atTop atTop :=
    tendsto_atTop_mono' atTop h_half (tendsto_id.atTop_div_const zero_lt_two)
  have hw_atTop : Tendsto (fun R ↦ w (r R)) atTop atTop :=
    tendsto_atTop_mono' atTop (hR_ev.mono fun R ⟨h2, hy, _, _⟩ ↦ (hw_bounds
      ((radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) (by linarith)).1 hy).1).1.le)
      (hr_atTop.atTop_div_const zero_lt_two)
  have harea_lim : Tendsto (fun R ↦ √(1 + w (r R) ^ 2) / w (r R)) atTop (𝓝 1) := by
    have hhi : Tendsto (fun R ↦ 1 + (w (r R))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hw_atTop.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hR_ev] with R ⟨h2, hy, _, _⟩
      have hrp :=
        ((radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) (by linarith)).1 hy).1
      have hw0 : 0 < w (r R) := by linarith [(hw_bounds hrp).1]
      rw [le_div_iff₀ hw0, one_mul]; exact Real.le_sqrt_of_sq_le (by linarith)
    · filter_upwards [hR_ev] with R ⟨h2, hy, _, _⟩
      have hrp :=
        ((radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) (by linarith)).1 hy).1
      have hw0 : 0 < w (r R) := by linarith [(hw_bounds hrp).1]
      have hsq : √(1 + w (r R) ^ 2) ≤ w (r R) + 1 :=
        (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
      rw [div_le_iff₀ hw0, add_mul, one_mul, inv_mul_cancel₀ hw0.ne']; linarith
  have hτ_ratio : Tendsto (fun R : ℝ ↦ (t₀ + R ^ 2 / 2) / R ^ 2) atTop (𝓝 (1 / 2)) := by
    have hrew : (fun R : ℝ ↦ (t₀ + R ^ 2 / 2) / R ^ 2) =ᶠ[atTop] fun R ↦ t₀ / R ^ 2 + 1 / 2 :=
      (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by field_simp [(by linarith : R ≠ 0)]
    have hsum := ((tendsto_const_nhds (x := t₀)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [zero_add] at hsum
    exact hsum.congr' hrew.symm
  have hpre_lim : Tendsto (fun R : ℝ ↦ R ^ 2 / (4 * Real.pi * (t₀ + R ^ 2 / 2)))
      atTop (𝓝 (2 * Real.pi)⁻¹) := by
    have hrew : (fun R : ℝ ↦ R ^ 2 / (4 * Real.pi * (t₀ + R ^ 2 / 2))) =ᶠ[atTop]
        fun R ↦ (4 * Real.pi * ((t₀ + R ^ 2 / 2) / R ^ 2))⁻¹ :=
      (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by field_simp [(by linarith : R ≠ 0)]
    refine Tendsto.congr' hrew.symm <| (Tendsto.inv₀ (tendsto_const_nhds.mul hτ_ratio)
      (by positivity)).trans_eq (by congr 1; ring)
  have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-(R * y - z₀) ^ 2 / (4 * (t₀ + R ^ 2 / 2))))
      atTop (𝓝 (Real.exp (-y ^ 2 / 2))) := by
    have harg_rew : (fun R : ℝ ↦ -(R * y - z₀) ^ 2 / (4 * (t₀ + R ^ 2 / 2))) =ᶠ[atTop]
        fun R ↦ -(y - z₀ / R) ^ 2 / (4 * ((t₀ + R ^ 2 / 2) / R ^ 2)) :=
      (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by field_simp [(by linarith : R ≠ 0)]
    have harg_lim : Tendsto (fun R : ℝ ↦ -(y - z₀ / R) ^ 2 / (4 * ((t₀ + R ^ 2 / 2) / R ^ 2)))
        atTop (𝓝 (-y ^ 2 / 2)) := by
      have hz := (tendsto_const_nhds (x := y)).sub
        ((tendsto_const_nhds (x := z₀)).div_atTop tendsto_id)
      rw [sub_zero] at hz
      have hdiv := (hz.pow 2).neg.div ((tendsto_const_nhds (x := (4 : ℝ))).mul hτ_ratio)
        (by norm_num)
      rwa [show -(y ^ 2) / (4 * (1 / 2)) = -y ^ 2 / 2 by ring] at hdiv
    exact Real.continuous_exp.continuousAt.tendsto.comp (harg_lim.congr' harg_rew.symm)
  have hθ_lim : Tendsto (fun R : ℝ ↦ ∫ θ in -Real.pi..Real.pi,
        Real.exp (-‖circleMap 0 (r R) θ - c₀‖ ^ 2 / (4 * (t₀ + R ^ 2 / 2))))
      atTop (𝓝 (2 * Real.pi * Real.exp (-1 / 2))) := by
    let bfn (s : ℝ) : ℝ → ℝ := fun R ↦
      2 * Real.pi * Real.exp (-(r R + s * ‖c₀‖) ^ 2 / (4 * (t₀ + R ^ 2 / 2)))
    have hbfn (s : ℝ) : Tendsto (bfn s) atTop (𝓝 (2 * Real.pi * Real.exp (-1 / 2))) := by
      have harg_rew : (fun R : ℝ ↦ -(r R + s * ‖c₀‖) ^ 2 / (4 * (t₀ + R ^ 2 / 2))) =ᶠ[atTop]
          fun R ↦ -(r R / R + s * ‖c₀‖ / R) ^ 2 / (4 * ((t₀ + R ^ 2 / 2) / R ^ 2)) :=
        (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by field_simp [(by linarith : R ≠ 0)]
      have harg : Tendsto (fun R : ℝ ↦ -(r R / R + s * ‖c₀‖ / R) ^ 2 /
          (4 * ((t₀ + R ^ 2 / 2) / R ^ 2))) atTop (𝓝 (-1 / 2)) := by
        have h1 := hr_ratio.add ((tendsto_const_nhds (x := s * ‖c₀‖)).div_atTop tendsto_id)
        rw [add_zero] at h1
        have hdiv := (h1.pow 2).neg.div ((tendsto_const_nhds (x := (4 : ℝ))).mul hτ_ratio)
          (by norm_num)
        rwa [show -(1 ^ 2 : ℝ) / (4 * (1 / 2)) = -1 / 2 by norm_num] at hdiv
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (harg.congr' harg_rew.symm))
    have h_ev_c : ∀ᶠ R : ℝ in atTop, ‖c₀‖ ≤ r R :=
      (hR_ev.and h_half).mono fun R ⟨⟨_, _, _, hc₀⟩, hle⟩ ↦ by linarith
    have hcont_θ (R : ℝ) : Continuous (fun θ : ℝ ↦
        Real.exp (-‖circleMap 0 (r R) θ - c₀‖ ^ 2 / (4 * (t₀ + R ^ 2 / 2)))) := by
      rw [show (fun θ : ℝ ↦ Real.exp (-‖circleMap 0 (r R) θ - c₀‖ ^ 2 /
          (4 * (t₀ + R ^ 2 / 2)))) =
          fun θ : ℝ ↦ Real.exp (-‖(r R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - c₀‖ ^ 2 /
            (4 * (t₀ + R ^ 2 / 2))) by ext θ; simp [circleMap]]
      fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbfn 1) (hbfn (-1)) ?_ ?_
    · filter_upwards [hR_ev, h_ev_c] with R ⟨h2, _, hτ, _⟩ hr_c
      have hint_θ : IntervalIntegrable (fun θ : ℝ ↦
          Real.exp (-‖circleMap 0 (r R) θ - c₀‖ ^ 2 / (4 * (t₀ + R ^ 2 / 2))))
          volume (-Real.pi) Real.pi :=
        (hcont_θ R).intervalIntegrable _ _
      have hconst := intervalIntegral.integral_mono_on
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        intervalIntegrable_const hint_θ
        fun θ _ ↦ Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (neg_le_neg <|
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans_eq
            (by rw [norm_circleMap_zero, abs_of_nonneg (by linarith [norm_nonneg c₀])])) 2)
          (by positivity)
      simpa [bfn, intervalIntegral.integral_const, sub_neg_eq_add, two_mul] using hconst
    · filter_upwards [hR_ev, h_ev_c] with R ⟨h2, _, hτ, _⟩ hr_c
      have hint_θ : IntervalIntegrable (fun θ : ℝ ↦
          Real.exp (-‖circleMap 0 (r R) θ - c₀‖ ^ 2 / (4 * (t₀ + R ^ 2 / 2))))
          volume (-Real.pi) Real.pi :=
        (hcont_θ R).intervalIntegrable _ _
      have hnonneg : 0 ≤ r R + (-1 : ℝ) * ‖c₀‖ := by linarith
      have hconst := intervalIntegral.integral_mono_on
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        hint_θ intervalIntegrable_const
        fun θ _ ↦ Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (neg_le_neg <|
          pow_le_pow_left₀ hnonneg (by
            have h := norm_sub_norm_le (circleMap 0 (r R) θ) c₀
            rw [norm_circleMap_zero, abs_of_nonneg (by linarith [norm_nonneg c₀])] at h
            linarith) 2)
          (by positivity)
      simpa [bfn, intervalIntegral.integral_const, sub_neg_eq_add, two_mul] using hconst
  have hprod := (((hpre_lim.mul hr_ratio).mul harea_lim).mul hexp_lim).mul hθ_lim
  have hlim_eq : (2 * Real.pi)⁻¹ * 1 * 1 * Real.exp (-y ^ 2 / 2) *
      (2 * Real.pi * Real.exp (-1 / 2)) = Real.exp (-1 / 2) * Real.exp (-y ^ 2 / 2) := by
    field_simp [Real.pi_pos.ne']
  rw [hlim_eq] at hprod
  refine hprod.congr' <| hR_ev.mono fun R ⟨h2, hy, hτ, _⟩ ↦ ?_
  have hR : 0 < R := by linarith
  have hrp := ((radialPhiInv_props hphi0 hc hmono (fun hr ↦ (hbounds hr).1) hR).1 hy).1
  have hw0 : 0 < w (r R) := by linarith [(hw_bounds hrp).1]
  simp only [cylIntegrand, hy, ↓reduceIte, r, z₀, c₀]
  field_simp [hR.ne', hw0.ne', hτ.ne', Real.pi_pos.ne']

/-- Cylindrical asymptotic convergence of Huisken's Gaussian functional `F` for an entire
radial 2D translator graph `b x = phi ‖x‖` satisfying `r / 2 < phi'(r) < r` and
`phi(r) ≥ r² / 2 - C₀ log(r + 2) - C₁`: as `R → ∞`,
`(hypersurfaceGaussianF (x₀ + (R² / 2) e₃) (t₀ + R² / 2) (range (graphImmersion b))).toReal`
converges to `MeasureTheory.sphereEntropy 1 = √(2π / e)`. -/
theorem tendsto_hypersurfaceGaussianF_radialTranslatorGraph_atTop
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {phi w : ℝ → ℝ}
    (hb_rad : ∀ x, b x = phi ‖x‖) (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (hphi_lower : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ ∀ {r : ℝ}, 0 ≤ r →
      r ^ 2 / 2 - C₀ * Real.log (r + 2) - C₁ ≤ phi r)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) :
    Tendsto (fun R : ℝ ↦
        (hypersurfaceGaussianF
          (x₀ + (R ^ 2 / 2) • EuclideanSpace.single (Fin.last 2) (1 : ℝ))
          (t₀ + R ^ 2 / 2) (Set.range (graphImmersion b))).toReal)
      atTop (𝓝 (MeasureTheory.sphereEntropy 1)) := by
  obtain ⟨R₀, hR₀2, hint_bound, hbound⟩ :=
    cylIntegrand_uniform_bound hphi0 hphi_deriv hw_bounds x₀ t₀
  have hR_ev : ∀ᶠ R : ℝ in atTop, R₀ ≤ R ∧ 0 < R ∧ 0 < t₀ + R ^ 2 / 2 :=
    ((eventually_ge_atTop R₀).and (eventually_ge_atTop (√(4 * |t₀| + 4)))).mono
      fun R ⟨hR, ht⟩ ↦ ⟨hR, by linarith, by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ √(4 * |t₀| + 4)) ht 2
        rw [Real.sq_sqrt (by positivity)] at this
        linarith [neg_abs_le t₀, abs_nonneg t₀]⟩
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ 4 * Real.exp (x₀ (Fin.last 2) ^ 2 / 4) * (3 + 2 * |y|) * Real.exp (-y ^ 2 / 8))
    (hR_ev.mono fun R ⟨_, hR, _⟩ ↦
      (measurable_cylIntegrand hphi0 hphi_deriv hw_bounds x₀ t₀ hR).aestronglyMeasurable)
    (hR_ev.mono fun R ⟨hR, _, _⟩ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hbound hR y).1]; exact (hbound hR y).2)
    hint_bound
    (Eventually.of_forall fun y ↦
      cylIntegrand_tendsto hphi0 hphi_deriv hw_bounds hphi_lower x₀ t₀ y)
  have hint_lim : (∫ y : ℝ, Real.exp (-1 / 2) * Real.exp (-y ^ 2 / 2)) =
      MeasureTheory.sphereEntropy 1 := by
    rw [integral_const_mul, show (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) =
        fun y ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2) by ext y; congr 1; ring,
      _root_.integral_gaussian (1 / 2), MeasureTheory.sphereEntropy_one]
    have hsq : (Real.exp (-1 / 2) * √(Real.pi / (1 / 2))) ^ 2 =
        (√(2 * Real.pi / Real.exp 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        sq, ← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
        Real.exp_neg, inv_eq_one_div]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hint_lim] at hdct
  refine hdct.congr' <| hR_ev.mono fun R ⟨_, hR, hτ⟩ ↦
    (gaussianF_toReal_eq_integral_cylIntegrand hb_rad hphi0 hphi_deriv hw_bounds x₀ t₀ hR hτ).symm

/-- **Hershkovits's exact entropy theorem for 2D radial bowl translators**: any entire 2D
vertical graphical translator `b x = phi ‖x‖` satisfying `r / 2 < phi'(r) < r` and
`phi(r) ≥ r² / 2 - C₀ log(r + 2) - C₁` has Colding–Minicozzi entropy
`hypersurfaceEntropy (Set.range (graphImmersion b))` equal to
`ENNReal.ofReal (MeasureTheory.sphereEntropy 1)`. -/
theorem hypersurfaceEntropy_radialTranslatorGraph_eq_sphereEntropy_one
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {phi w : ℝ → ℝ}
    (hb : IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b)
    (hb_rad : ∀ x, b x = phi ‖x‖) (hphi0 : phi 0 = 0)
    (hphi_deriv : ∀ {r : ℝ}, 0 ≤ r → HasDerivAt phi (w r) r)
    (hw_bounds : ∀ {r : ℝ}, 0 < r → r / 2 < w r ∧ w r < r)
    (hphi_lower : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ ∀ {r : ℝ}, 0 ≤ r →
      r ^ 2 / 2 - C₀ * Real.log (r + 2) - C₁ ≤ phi r) :
    hypersurfaceEntropy (Set.range (graphImmersion b)) =
      ENNReal.ofReal (MeasureTheory.sphereEntropy 1) := by
  obtain ⟨hb_diff, hb_grad, hb_bound, _⟩ :=
    radialGraph_grad_and_bounds hb_rad hphi0 hphi_deriv hw_bounds
  have hle : hypersurfaceEntropy (Set.range (graphImmersion b)) ≤
      ENNReal.ofReal (MeasureTheory.sphereEntropy 1) := by
    rw [hypersurfaceEntropy_eq_iSup]
    refine iSup_le fun x₀ ↦ iSup_le fun t₀ ↦ iSup_le fun ht₀ ↦ ?_
    have hmono_R (R : ℝ) : hypersurfaceGaussianF x₀ t₀ (Set.range (graphImmersion b)) ≤
        ENNReal.ofReal ((hypersurfaceGaussianF (x₀ + (R ^ 2 / 2) • e3) (t₀ + R ^ 2 / 2)
          (Set.range (graphImmersion b))).toReal) := by
      have hm := huiskenMonotone_verticalTranslator_of_growth hb hb_grad hb_bound x₀
        (t₀ := t₀) (t₁ := -(R ^ 2 / 2)) (t₂ := 0) (by linarith [sq_nonneg R]) ht₀
      change hypersurfaceGaussianF x₀ (t₀ - 0)
          ((fun p ↦ p + (0 : ℝ) • e3) '' Set.range (graphImmersion b)) ≤
        hypersurfaceGaussianF x₀ (t₀ - -(R ^ 2 / 2))
          ((fun p ↦ p + (-(R ^ 2 / 2)) • e3) '' Set.range (graphImmersion b)) at hm
      have h_lhs : (fun p ↦ p + (0 : ℝ) • e3) '' Set.range (graphImmersion b) =
          Set.range (graphImmersion b) := by simp
      rw [sub_zero, h_lhs, hypersurfaceGaussianF_translate] at hm
      have h_eq : hypersurfaceGaussianF (x₀ - (-(R ^ 2 / 2)) • e3) (t₀ - -(R ^ 2 / 2))
            (Set.range (graphImmersion b)) =
          ENNReal.ofReal ((hypersurfaceGaussianF (x₀ + (R ^ 2 / 2) • e3) (t₀ + R ^ 2 / 2)
            (Set.range (graphImmersion b))).toReal) := by
        rw [sub_neg_eq_add, neg_smul, sub_neg_eq_add]
        refine (ENNReal.ofReal_toReal ?_).symm
        rw [hypersurfaceGaussianF_range_graphImmersion_eq_ofReal_integral hb_diff _ (by positivity)
          (integrable_exp_mul_graphAreaElement_of_linearGrad hb_diff hb_grad _ (by positivity))]
        exact ENNReal.ofReal_ne_top
      exact hm.trans_eq h_eq
    exact ge_of_tendsto (ENNReal.tendsto_ofReal
      (tendsto_hypersurfaceGaussianF_radialTranslatorGraph_atTop hb_rad hphi0 hphi_deriv hw_bounds
        hphi_lower x₀ t₀)) (Eventually.of_forall hmono_R)
  have hge : ENNReal.ofReal (MeasureTheory.sphereEntropy 1) ≤
      hypersurfaceEntropy (Set.range (graphImmersion b)) := by
    have hpt (R : ℝ) : ENNReal.ofReal ((hypersurfaceGaussianF (0 + (R ^ 2 / 2) • e3)
        (1 + R ^ 2 / 2) (Set.range (graphImmersion b))).toReal) ≤
        hypersurfaceEntropy (Set.range (graphImmersion b)) :=
      ENNReal.ofReal_toReal_le.trans
        (hypersurfaceGaussianF_le_hypersurfaceEntropy (by positivity) _)
    exact le_of_tendsto (ENNReal.tendsto_ofReal
      (tendsto_hypersurfaceGaussianF_radialTranslatorGraph_atTop hb_rad hphi0 hphi_deriv hw_bounds
        hphi_lower 0 1)) (Eventually.of_forall hpt)
  exact le_antisymm hle hge

end CylindricalAsymptoticLimit

end PaperLib.GeometricFlow

end
