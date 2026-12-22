module

public import PaperLib.Geometry.PlanarCurve.LegendreSupport

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Characterizations of Legendre Circles, Degenerate Points, and Astroid Parallels

Rigid geometric and harmonic characterizations of Euclidean circles, degenerate points, and
parallel curves of four-cusped astroids among closed unit-normal planar Legendre curves in
`EuclideanSpace ℝ (Fin 2)` (following Fukunaga–Takahashi and Li–Wang), built on
`PaperLib.Geometry.PlanarCurve.LegendreSupport`: Euclidean circles and constant points
(`Geometry.IsLegendreCircle`, `Geometry.IsLegendrePoint`), the harmonic kernel of `g ↦ g + g''`,
the four-way `List.TFAE` circle characterization (`Geometry.tfae_isLegendreCircle`) identifying
center and signed radius with `Geometry.steinerPoint` and `L / (2π)`, the zero-length point
criterion, support functions of trigonometric degree at most two
(`Geometry.IsDegreeAtMostTwoSupportFun`, parallel curves of astroids), and explicit regular and
cuspidal curve witnesses (`Geometry.unitCircle_witness`, `Geometry.singularAstroid_witness`,
`Geometry.non_legendre_and_degree_three_witnesses`).

## Main declarations

* `Geometry.IsLegendreCircle`, `Geometry.IsLegendrePoint`,
  `Geometry.eq_mul_cos_add_mul_sin_of_add_deriv_deriv_eq_zero`,
  `Geometry.eq_steinerPoint_and_radius_of_eq_add_smul_unitOuterNormal`
* `Geometry.tfae_isLegendreCircle`, `Geometry.isLegendreCircle_iff_eq_steinerPoint_add_smul`,
  `Geometry.isLegendreCircle_iff_exists_first_harmonic_supportFun`,
  `Geometry.isLegendreCircle_iff_legendreCurvatureBeta_eq_const`,
  `Geometry.isLegendreCircle_and_algebraicLength_eq_zero_iff_isLegendrePoint`
* `Geometry.IsDegreeAtMostTwoSupportFun`,
  `Geometry.isDegreeAtMostTwoSupportFun_iff_add_deriv_deriv`
* `Geometry.unitCircle_witness`, `Geometry.singularAstroid_witness`,
  `Geometry.non_legendre_and_degree_three_witnesses`

## References

* Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang, *On length-preserving and
  area-preserving inverse curvature flow of planar curves with singularities*, arXiv:2404.11872
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

namespace Geometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma inner_eq_coord (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma deriv_eq_of_eq {f g : ℝ → ℝ} {f' θ : ℝ} (hd : HasDerivAt g f' θ)
    (hfg : ∀ s, f s = g s) : deriv f θ = f' := by
  rw [funext hfg]; exact hd.deriv

private lemma integral_two_pi_eq_sub (F f : ℝ → ℝ) (hF : ∀ θ, HasDerivAt F (f θ) θ)
    (hf : Continuous f) : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = F (2 * Real.pi) - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ) (hf.intervalIntegrable _ _)

private lemma hasDerivAt_cos_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * θ)) θ :=
  ((Real.hasDerivAt_cos (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * θ)) θ :=
  ((Real.hasDerivAt_sin (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) _ θ).congr_deriv (by ring)

private lemma sin_cos_four_pi :
    Real.sin (2 * (2 * Real.pi)) = 0 ∧ Real.cos (2 * (2 * Real.pi)) = 1 := by
  rw [show 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero,
    Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_zero]
  exact ⟨rfl, rfl⟩

private lemma integral_first_harmonic (a₀ a₁ b₁ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ) =
        2 * Real.pi * a₀) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.cos θ = Real.pi * a₁) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.sin θ = Real.pi * b₁) := by
  obtain ⟨hs4, hc4⟩ := sin_cos_four_pi
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_two_pi_eq_sub (fun θ ↦ a₀ * θ + a₁ * Real.sin θ - b₁ * Real.cos θ)
      (fun θ ↦ a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ)
      (fun θ ↦ (((((hasDerivAt_id θ).const_mul a₀).add ((Real.hasDerivAt_sin θ).const_mul a₁)).sub
        ((Real.hasDerivAt_cos θ).const_mul b₁)).congr_deriv (by ring))) (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]; ring
  · rw [integral_two_pi_eq_sub
      (fun θ ↦ a₀ * Real.sin θ + a₁ * (θ / 2 + Real.sin (2 * θ) / 4) -
        b₁ * (Real.cos (2 * θ) / 4))
      (fun θ ↦ (a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.cos θ)
      (fun θ ↦ (((((Real.hasDerivAt_sin θ).const_mul a₀).add
        ((((hasDerivAt_id θ).div_const 2).add ((hasDerivAt_sin_two_mul θ).div_const 4)).const_mul
          a₁)).sub (((hasDerivAt_cos_two_mul θ).div_const 4).const_mul b₁)).congr_deriv
        (by rw [Real.cos_two_mul, Real.sin_two_mul]; ring))) (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, hs4, hc4]; ring
  · rw [integral_two_pi_eq_sub
      (fun θ ↦ -a₀ * Real.cos θ - a₁ * (Real.cos (2 * θ) / 4) +
        b₁ * (θ / 2 - Real.sin (2 * θ) / 4))
      (fun θ ↦ (a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.sin θ)
      (fun θ ↦ (((((Real.hasDerivAt_cos θ).const_mul (-a₀)).sub
        (((hasDerivAt_cos_two_mul θ).div_const 4).const_mul a₁)).add
        ((((hasDerivAt_id θ).div_const 2).sub ((hasDerivAt_sin_two_mul θ).div_const 4)).const_mul
          b₁)).congr_deriv
        (by have h1 := Real.cos_sq_add_sin_sq θ; rw [Real.cos_two_mul, Real.sin_two_mul]
            linear_combination -b₁ * h1))) (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.cos_two_pi, hs4, hc4]; ring

/-! ### 1. Characterizations of Euclidean circles, points, and parallel curves of astroids -/

section CircleAndAstroid

/-- A planar curve `γ` is a **Legendre circle** if `Set.range γ = Metric.sphere z₀ r`
with `r ≥ 0`. -/
def IsLegendreCircle (γ : ℝ → ℝ²) : Prop :=
  ∃ z₀ : ℝ², ∃ r : ℝ, 0 ≤ r ∧ Set.range γ = Metric.sphere z₀ r

/-- Definitional characterization of `Geometry.IsLegendreCircle`. -/
theorem isLegendreCircle_def (γ : ℝ → ℝ²) :
    IsLegendreCircle γ ↔ ∃ z₀ : ℝ², ∃ r : ℝ, 0 ≤ r ∧ Set.range γ = Metric.sphere z₀ r := by rfl

/-- Characterization of `Geometry.IsLegendreCircle`. -/
@[simp, grind =] theorem isLegendreCircle_iff {γ : ℝ → ℝ²} :
    IsLegendreCircle γ ↔ ∃ z₀ : ℝ², ∃ r : ℝ, 0 ≤ r ∧ Set.range γ = Metric.sphere z₀ r := by rfl

/-- A planar curve `γ` is a **Legendre point** if it is constant on `ℝ`. -/
def IsLegendrePoint (γ : ℝ → ℝ²) : Prop := ∃ z₀ : ℝ², ∀ θ : ℝ, γ θ = z₀

/-- Definitional characterization of `Geometry.IsLegendrePoint`. -/
theorem isLegendrePoint_def (γ : ℝ → ℝ²) :
    IsLegendrePoint γ ↔ ∃ z₀ : ℝ², ∀ θ : ℝ, γ θ = z₀ := by rfl

/-- Characterization of `Geometry.IsLegendrePoint`. -/
@[simp, grind =] theorem isLegendrePoint_iff {γ : ℝ → ℝ²} :
    IsLegendrePoint γ ↔ ∃ z₀ : ℝ², ∀ θ : ℝ, γ θ = z₀ := by rfl

/-- Kernel of `g ↦ g + g''`: every `C^2` solution of `g + g'' = 0` equals
`g(0) cos θ + g'(0) sin θ`. -/
theorem eq_mul_cos_add_mul_sin_of_add_deriv_deriv_eq_zero {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hode : ∀ θ, g θ + deriv (deriv g) θ = 0) (θ : ℝ) :
    g θ = g 0 * Real.cos θ + deriv g 0 * Real.sin θ := by
  have hdg : Differentiable ℝ g := hg.differentiable (by decide)
  have hdg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  let A : ℝ → ℝ := fun s ↦ g s * Real.cos s - deriv g s * Real.sin s
  let B : ℝ → ℝ := fun s ↦ g s * Real.sin s + deriv g s * Real.cos s
  have hA_deriv : ∀ s, HasDerivAt A 0 s := fun s ↦
    ((((hdg s).hasDerivAt.mul (Real.hasDerivAt_cos s)).sub
      ((hdg' s).hasDerivAt.mul (Real.hasDerivAt_sin s))).congr_deriv
      (by linear_combination -(hode s) * Real.sin s))
  have hB_deriv : ∀ s, HasDerivAt B 0 s := fun s ↦
    ((((hdg s).hasDerivAt.mul (Real.hasDerivAt_sin s)).add
      ((hdg' s).hasDerivAt.mul (Real.hasDerivAt_cos s))).congr_deriv
      (by linear_combination (hode s) * Real.cos s))
  have hA_const : A θ = A 0 := is_const_of_deriv_eq_zero (fun s ↦ (hA_deriv s).differentiableAt)
    (fun s ↦ (hA_deriv s).deriv) θ 0
  have hB_const : B θ = B 0 := is_const_of_deriv_eq_zero (fun s ↦ (hB_deriv s).differentiableAt)
    (fun s ↦ (hB_deriv s).deriv) θ 0
  rw [show g 0 = A 0 by simp [A], show deriv g 0 = B 0 by simp [B], ← hA_const, ← hB_const]
  simp only [A, B]; linear_combination -g θ * Real.cos_sq_add_sin_sq θ

private lemma const_of_continuous_mem_three {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Continuous f) (hmem : ∀ θ, f θ = 0 ∨ f θ = r ∨ f θ = -r) : ∀ θ, f θ = f 0 := fun θ ↦ by
  by_contra hne
  have hy_mem : (2 * f 0 + f θ) / 3 ∈ uIcc (f 0) (f θ) := by
    rcases le_total (f 0) (f θ) with h | h <;>
      simp only [uIcc_of_le, uIcc_of_ge, h, mem_Icc] <;> constructor <;> linarith
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_uIcc hf.continuousOn hy_mem
  rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem θ with hθ | hθ | hθ <;>
    rcases hmem ξ with h | h | h <;> first | exact absurd (hθ.trans h0.symm) hne | linarith

/-- If a closed unit-normal Legendre curve satisfies `γ θ = z₀ + c • unitOuterNormal θ`, then
`z₀ = steinerPoint γ` and `c = algebraicLength γ unitOuterNormal / (2 * π)`. -/
theorem eq_steinerPoint_and_radius_of_eq_add_smul_unitOuterNormal {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) {z₀ : ℝ²} {c : ℝ}
    (h : ∀ θ, γ θ = z₀ + c • unitOuterNormal θ) :
    z₀ = steinerPoint γ ∧ c = algebraicLength γ unitOuterNormal / (2 * Real.pi) := by
  have hp : ∀ θ, legendreSupportFun γ θ = c + z₀ 0 * Real.cos θ + z₀ 1 * Real.sin θ := fun θ ↦ by
    rw [legendreSupportFun_def, h θ, inner_add_left, real_inner_smul_left,
      inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero,
      inner_eq_coord z₀ (unitOuterNormal θ)]
    simp only [unitOuterNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  obtain ⟨h0_int, hc_int, hs_int⟩ := integral_first_harmonic c (z₀ 0) (z₀ 1)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL : algebraicLength γ unitOuterNormal = 2 * Real.pi * c := by
    rw [algebraicLength_eq_integral_supportFun hγ]; simp_rw [hp]; exact h0_int
  have ha1 : steinerPoint γ 0 = z₀ 0 := by
    rw [steinerPoint_apply_zero]; simp_rw [hp]; rw [hc_int]; field_simp [hpi]
  have hb1 : steinerPoint γ 1 = z₀ 1 := by
    rw [steinerPoint_apply_one]; simp_rw [hp]; rw [hs_int]; field_simp [hpi]
  refine ⟨?_, by rw [hL]; field_simp [hpi]⟩
  ext i; fin_cases i
  · exact ha1.symm
  · exact hb1.symm

/-- **Four-way characterization of closed unit-normal Legendre circles.** -/
theorem tfae_isLegendreCircle {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    List.TFAE [IsLegendreCircle γ,
      ∃ z₀ : ℝ², ∃ c : ℝ, ∀ θ : ℝ, γ θ = z₀ + c • unitOuterNormal θ,
      ∃ a₀ a₁ b₁ : ℝ, ∀ θ : ℝ, legendreSupportFun γ θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ,
      ∀ θ : ℝ, legendreCurvatureBeta γ unitOuterNormal θ =
        algebraicLength γ unitOuterNormal / (2 * Real.pi)] := by
  tfae_have 2 → 1 := by
    rintro ⟨z₀, c, hc⟩
    exact ⟨z₀, |c|, abs_nonneg c, (show γ = fun θ ↦ z₀ + c • unitOuterNormal θ from funext hc) ▸
      range_add_smul_unitOuterNormal z₀ c⟩
  tfae_have 1 → 4 := by
    rintro ⟨z₀, r, hr, hrange⟩
    set β := legendreCurvatureBeta γ unitOuterNormal
    have hβ_const : ∀ θ, β θ = β 0 := by
      rcases hr.eq_or_lt with rfl | hr_pos
      · have hconst : γ = fun _ ↦ z₀ := funext fun θ ↦ by
          simpa using (hrange ▸ Set.mem_range_self θ : γ θ ∈ Metric.sphere z₀ 0)
        intro θ; simp [β, legendreCurvatureBeta_def, hconst]
      · let γ0 : ℝ → ℝ² := fun θ ↦ γ θ - z₀
        have hγ0 : IsClosedUnitLegendreCurve γ0 := hγ.sub_const z₀
        let p0 : ℝ → ℝ := legendreSupportFun γ0
        obtain ⟨hdp0, hp0'⟩ := contDiff_infty_iff_deriv.mp (contDiff_legendreSupportFun hγ0)
        obtain ⟨hdp0', _⟩ := contDiff_infty_iff_deriv.mp hp0'
        have hβ_eq : ∀ θ, p0 θ + deriv (deriv p0) θ = β θ := fun θ ↦ by
          rw [← legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ0 θ]
          exact legendreCurvatureBeta_sub_const γ unitOuterNormal z₀ θ
        have hsq : ∀ θ, p0 θ ^ 2 + deriv p0 θ ^ 2 = r ^ 2 := fun θ ↦ by
          have hmem : γ θ ∈ Metric.sphere z₀ r := hrange ▸ Set.mem_range_self θ
          rw [Metric.mem_sphere, dist_eq_norm] at hmem
          have hnorm : ‖γ0 θ‖ ^ 2 = r ^ 2 := by simp only [γ0, hmem]
          rw [← congr_fun (curveOfSupportFun_legendreSupportFun hγ0) θ, curveOfSupportFun_def,
            norm_sq_eq_inner_sq_add_inner_rot90_sq (norm_unitOuterNormal θ),
            rot90_unitOuterNormal, inner_add_left, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            inner_unitOuterNormal_unitOuterNormal, inner_unitTangent_unitOuterNormal,
            inner_unitOuterNormal_unitTangent, inner_unitTangent_unitTangent,
            sub_self, Real.cos_zero, Real.sin_zero] at hnorm
          dsimp only [p0]; linarith
        have hprod : ∀ θ, deriv p0 θ * β θ = 0 := fun θ ↦ by
          have hd1 := ((hdp0 θ).hasDerivAt.pow 2).add ((hdp0' θ).hasDerivAt.pow 2)
          have hd0 : deriv (fun s ↦ p0 s ^ 2 + deriv p0 s ^ 2) θ = 0 := by
            rw [funext hsq, deriv_const]
          rw [deriv_eq_of_eq hd1 (fun _ ↦ by simp [p0])] at hd0
          dsimp only [p0] at hd0 ⊢; linear_combination (1 / 2) * hd0 - deriv p0 θ * (hβ_eq θ)
        have hβ_cont : Continuous β :=
          hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
        have hmem : ∀ θ, β θ = 0 ∨ β θ = r ∨ β θ = -r := fun θ ↦ by
          by_cases h0 : β θ = 0
          · exact Or.inl h0
          · right
            have hp'_zero : deriv p0 =ᶠ[𝓝 θ] 0 :=
              (hβ_cont.continuousAt.eventually_ne h0).mono fun s hs ↦
                (mul_eq_zero.mp (hprod s)).resolve_right hs
            have hp''_zero : deriv (deriv p0) θ = 0 := by simpa using hp'_zero.deriv_eq
            have hp'_at : deriv p0 θ = 0 := hp'_zero.self_of_nhds
            have hb : β θ = p0 θ := by linarith [hβ_eq θ, hp''_zero]
            have hsq_θ := hsq θ; rw [hp'_at, ← hb] at hsq_θ
            exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
        exact const_of_continuous_mem_three hr_pos hβ_cont hmem
    have hL : algebraicLength γ unitOuterNormal = 2 * Real.pi * β 0 := by
      rw [algebraicLength_def]
      simp_rw [show legendreCurvatureBeta γ unitOuterNormal = β from rfl, hβ_const]
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    intro θ; rw [hβ_const θ, hL]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  tfae_have 4 → 3 := by
    intro hβ; set c := algebraicLength γ unitOuterNormal / (2 * Real.pi)
    let g : ℝ → ℝ := fun θ ↦ legendreSupportFun γ θ - c
    have hg : ContDiff ℝ 2 g :=
      ((contDiff_legendreSupportFun hγ).sub contDiff_const).of_le (by decide)
    have hode : ∀ θ, g θ + deriv (deriv g) θ = 0 := fun θ ↦ by
      rw [show deriv g = deriv (legendreSupportFun γ) from funext fun _ ↦ deriv_sub_const c]
      simp only [g]; linarith [legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ, hβ θ]
    exact ⟨c, g 0, deriv g 0, fun θ ↦ by
      linarith [eq_mul_cos_add_mul_sin_of_add_deriv_deriv_eq_zero hg hode θ]⟩
  tfae_have 3 → 2 := by
    rintro ⟨a₀, a₁, b₁, hp⟩; refine ⟨WithLp.toLp 2 ![a₁, b₁], a₀, fun θ ↦ ?_⟩
    have hd := ((hasDerivAt_const θ a₀).add ((Real.hasDerivAt_cos θ).const_mul a₁)).add
      ((Real.hasDerivAt_sin θ).const_mul b₁)
    have hdp : deriv (legendreSupportFun γ) θ = -a₁ * Real.sin θ + b₁ * Real.cos θ := by
      rw [deriv_eq_of_eq hd (fun s ↦ by simp [hp s])]; ring
    rw [← congr_fun (curveOfSupportFun_legendreSupportFun hγ) θ, curveOfSupportFun_def,
      hp θ, hdp]
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitOuterNormal_def,
        unitTangent_def, Matrix.cons_val_zero, Fin.zero_eta]
      linear_combination a₁ * Real.cos_sq_add_sin_sq θ
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitOuterNormal_def,
        unitTangent_def, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
      linear_combination b₁ * Real.cos_sq_add_sin_sq θ
  tfae_finish

/-- Pairwise equivalence: `IsLegendreCircle γ` iff
`γ θ = steinerPoint γ + (L / (2π)) • unitOuterNormal θ`. -/
theorem isLegendreCircle_iff_eq_steinerPoint_add_smul {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    IsLegendreCircle γ ↔ ∀ θ : ℝ, γ θ = steinerPoint γ +
      (algebraicLength γ unitOuterNormal / (2 * Real.pi)) • unitOuterNormal θ := by
  have h12 : IsLegendreCircle γ ↔
      ∃ z₀ : ℝ², ∃ c : ℝ, ∀ θ : ℝ, γ θ = z₀ + c • unitOuterNormal θ :=
    (tfae_isLegendreCircle hγ).out 1 2
  rw [h12]
  exact ⟨fun ⟨z₀, c, hc⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := eq_steinerPoint_and_radius_of_eq_add_smul_unitOuterNormal hγ hc
      exact hc,
    fun h ↦ ⟨steinerPoint γ, algebraicLength γ unitOuterNormal / (2 * Real.pi), h⟩⟩

/-- Pairwise equivalence: `IsLegendreCircle γ` iff `legendreSupportFun γ` is a first harmonic. -/
theorem isLegendreCircle_iff_exists_first_harmonic_supportFun {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    IsLegendreCircle γ ↔ ∃ a₀ a₁ b₁ : ℝ, ∀ θ : ℝ,
      legendreSupportFun γ θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ :=
  (tfae_isLegendreCircle hγ).out 1 3

/-- Pairwise equivalence: `IsLegendreCircle γ` iff `legendreCurvatureBeta γ unitOuterNormal`
equals `L / (2π)`. -/
theorem isLegendreCircle_iff_legendreCurvatureBeta_eq_const {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    IsLegendreCircle γ ↔ ∀ θ : ℝ, legendreCurvatureBeta γ unitOuterNormal θ =
      algebraicLength γ unitOuterNormal / (2 * Real.pi) :=
  (tfae_isLegendreCircle hγ).out 1 4

/-- A closed unit-normal Legendre curve is a circle of zero algebraic length iff it is a point. -/
theorem isLegendreCircle_and_algebraicLength_eq_zero_iff_isLegendrePoint {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    IsLegendreCircle γ ∧ algebraicLength γ unitOuterNormal = 0 ↔ IsLegendrePoint γ :=
  ⟨fun ⟨hcirc, hL⟩ ↦ by
      rw [isLegendreCircle_iff_eq_steinerPoint_add_smul hγ] at hcirc
      exact ⟨steinerPoint γ, fun θ ↦ by simpa [hL] using hcirc θ⟩,
    fun ⟨z₀, hz₀⟩ ↦ by
      have hfun : γ = fun _ ↦ z₀ := funext hz₀
      exact ⟨⟨z₀, 0, le_rfl, by rw [hfun, Set.range_const, Metric.sphere_zero]⟩,
        by simp [algebraicLength_def, legendreCurvatureBeta_def, hfun]⟩⟩

/-- Support functions of trigonometric degree at most `2` (parallel curves of astroids). -/
def IsDegreeAtMostTwoSupportFun (p : ℝ → ℝ) : Prop :=
  ∃ a₀ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ,
    p θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ + a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)

/-- Definitional characterization of `Geometry.IsDegreeAtMostTwoSupportFun`. -/
theorem isDegreeAtMostTwoSupportFun_def (p : ℝ → ℝ) : IsDegreeAtMostTwoSupportFun p ↔
    ∃ a₀ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ,
      p θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ +
        a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ) := by rfl

/-- Characterization of `Geometry.IsDegreeAtMostTwoSupportFun`. -/
@[simp, grind =] theorem isDegreeAtMostTwoSupportFun_iff {p : ℝ → ℝ} :
    IsDegreeAtMostTwoSupportFun p ↔ ∃ a₀ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ,
      p θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ +
        a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ) := by rfl

/-- Curvature characterization of parallel curves of astroids: a `C^∞` smooth function `p` has
trigonometric degree at most `2` iff `p + p''` is `supportMean p` plus a pure second harmonic. -/
theorem isDegreeAtMostTwoSupportFun_iff_add_deriv_deriv {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    IsDegreeAtMostTwoSupportFun p ↔ ∃ c₂ d₂ : ℝ, ∀ θ : ℝ,
      p θ + deriv (deriv p) θ =
        supportMean p + c₂ * Real.cos (2 * θ) + d₂ * Real.sin (2 * θ) := by
  constructor
  · rintro ⟨a₀, a₁, b₁, a₂, b₂, hp_eq⟩; obtain ⟨hs4, hc4⟩ := sin_cos_four_pi
    have hmean : supportMean p = a₀ := by
      rw [supportMean_def]; simp_rw [hp_eq]
      rw [integral_two_pi_eq_sub
        (fun θ ↦ a₀ * θ + a₁ * Real.sin θ - b₁ * Real.cos θ +
          (a₂ / 2) * Real.sin (2 * θ) - (b₂ / 2) * Real.cos (2 * θ))
        (fun θ ↦ a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ +
          a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ))
        (fun θ ↦ (((((((hasDerivAt_id θ).const_mul a₀).add
          ((Real.hasDerivAt_sin θ).const_mul a₁)).sub
          ((Real.hasDerivAt_cos θ).const_mul b₁)).add
          ((hasDerivAt_sin_two_mul θ).const_mul (a₂ / 2))).sub
          ((hasDerivAt_cos_two_mul θ).const_mul (b₂ / 2))).congr_deriv (by ring))) (by fun_prop)]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi,
        hs4, hc4]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
    have hd1 : deriv p = fun θ ↦ -a₁ * Real.sin θ + b₁ * Real.cos θ -
        2 * a₂ * Real.sin (2 * θ) + 2 * b₂ * Real.cos (2 * θ) := funext fun θ ↦ by
      have hd := ((((hasDerivAt_const θ a₀).add ((Real.hasDerivAt_cos θ).const_mul a₁)).add
        ((Real.hasDerivAt_sin θ).const_mul b₁)).add
        ((hasDerivAt_cos_two_mul θ).const_mul a₂)).add
        ((hasDerivAt_sin_two_mul θ).const_mul b₂)
      rw [deriv_eq_of_eq hd (fun s ↦ by simp [hp_eq s])]; ring
    have hd2 : ∀ θ, deriv (deriv p) θ = -a₁ * Real.cos θ - b₁ * Real.sin θ -
        4 * a₂ * Real.cos (2 * θ) - 4 * b₂ * Real.sin (2 * θ) := fun θ ↦ by
      have hd := ((((Real.hasDerivAt_sin θ).const_mul (-a₁)).add
        ((Real.hasDerivAt_cos θ).const_mul b₁)).sub
        ((hasDerivAt_sin_two_mul θ).const_mul (2 * a₂))).add
        ((hasDerivAt_cos_two_mul θ).const_mul (2 * b₂))
      rw [hd1, deriv_eq_of_eq hd (fun _ ↦ by simp)]; ring
    exact ⟨-3 * a₂, -3 * b₂, fun θ ↦ by rw [hmean, hp_eq θ, hd2 θ]; ring⟩
  · rintro ⟨c₂, d₂, hβ⟩
    let q₀ : ℝ → ℝ := fun θ ↦
      supportMean p - (c₂ / 3) * Real.cos (2 * θ) - (d₂ / 3) * Real.sin (2 * θ)
    have hq₀_smooth : ContDiff ℝ ∞ q₀ := by simp only [q₀]; fun_prop
    have hq₀_d1 : deriv q₀ = fun θ ↦
        (2 * c₂ / 3) * Real.sin (2 * θ) - (2 * d₂ / 3) * Real.cos (2 * θ) := funext fun θ ↦ by
      have hd := ((hasDerivAt_const θ (supportMean p)).sub
        ((hasDerivAt_cos_two_mul θ).const_mul (c₂ / 3))).sub
        ((hasDerivAt_sin_two_mul θ).const_mul (d₂ / 3))
      rw [deriv_eq_of_eq hd (fun _ ↦ by simp [q₀])]; ring
    have hq₀_d2 : ∀ θ, deriv (deriv q₀) θ =
        (4 * c₂ / 3) * Real.cos (2 * θ) + (4 * d₂ / 3) * Real.sin (2 * θ) := fun θ ↦ by
      have hd := ((hasDerivAt_sin_two_mul θ).const_mul (2 * c₂ / 3)).sub
        ((hasDerivAt_cos_two_mul θ).const_mul (2 * d₂ / 3))
      rw [hq₀_d1, deriv_eq_of_eq hd (fun _ ↦ by simp)]; ring
    let g : ℝ → ℝ := fun θ ↦ p θ - q₀ θ
    have hg_smooth : ContDiff ℝ 2 g := (hp.sub hq₀_smooth).of_le (by decide)
    obtain ⟨hdp, hp'⟩ := contDiff_infty_iff_deriv.mp hp
    obtain ⟨hdq₀, hq₀'⟩ := contDiff_infty_iff_deriv.mp hq₀_smooth
    have hg_d1 : deriv g = fun θ ↦ deriv p θ - deriv q₀ θ :=
      funext fun θ ↦ ((hdp θ).hasDerivAt.sub (hdq₀ θ).hasDerivAt).deriv
    have hg_ode : ∀ θ, g θ + deriv (deriv g) θ = 0 := fun θ ↦ by
      have hg_d2 : deriv (deriv g) θ = deriv (deriv p) θ - deriv (deriv q₀) θ := by
        rw [hg_d1]; exact (((contDiff_infty_iff_deriv.mp hp').1 θ).hasDerivAt.sub
          ((contDiff_infty_iff_deriv.mp hq₀').1 θ).hasDerivAt).deriv
      rw [hg_d2, hq₀_d2 θ]; simp only [g, q₀]; linarith [hβ θ]
    refine ⟨supportMean p, g 0, deriv g 0, -(c₂ / 3), -(d₂ / 3), fun θ ↦ ?_⟩
    have hg_eq : p θ - (supportMean p - (c₂ / 3) * Real.cos (2 * θ) -
        (d₂ / 3) * Real.sin (2 * θ)) = g 0 * Real.cos θ + deriv g 0 * Real.sin θ :=
      eq_mul_cos_add_mul_sin_of_add_deriv_deriv_eq_zero hg_smooth hg_ode θ
    linarith

/-! ### 2. Nontrivial positive and negative witnesses -/

/-- The unit circle `curveOfSupportFun (fun _ ↦ 1)` equals `unitOuterNormal`, is a closed
unit-normal Legendre circle (not a point) with `L = 2π` and `A = π > 0`. -/
theorem unitCircle_witness :
    let γ := curveOfSupportFun (fun _ : ℝ ↦ (1 : ℝ))
    γ = unitOuterNormal ∧ IsClosedUnitLegendreCurve γ ∧ IsLegendreCircle γ ∧ ¬ IsLegendrePoint γ ∧
      algebraicLength γ unitOuterNormal = 2 * Real.pi ∧ algebraicArea γ = Real.pi := by
  intro γ
  have hγ_eq : γ = unitOuterNormal := funext fun θ ↦ by simp [γ, curveOfSupportFun_def]
  have hclosed : IsClosedUnitLegendreCurve γ :=
    isClosedUnitLegendreCurve_curveOfSupportFun contDiff_const (fun _ ↦ rfl)
  have hcirc : IsLegendreCircle γ := ⟨0, 1, zero_le_one, by rw [hγ_eq, range_unitOuterNormal]⟩
  have hL : algebraicLength γ unitOuterNormal = 2 * Real.pi := by
    rw [algebraicLength_eq_integral_supportFun hclosed, legendreSupportFun_curveOfSupportFun,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hnot_pt : ¬ IsLegendrePoint γ := by
    rw [← isLegendreCircle_and_algebraicLength_eq_zero_iff_isLegendrePoint hclosed, not_and]
    exact fun _ ↦ hL ▸ Real.two_pi_pos.ne'
  have hA : algebraicArea γ = Real.pi := by
    rw [algebraicArea_eq_half_integral_sq_sub_deriv_sq hclosed,
      legendreSupportFun_curveOfSupportFun]
    simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_pow, intervalIntegral.integral_const, smul_eq_mul]; ring
  exact ⟨hγ_eq, hclosed, hcirc, hnot_pt, hL, hA⟩

/-- Singular four-cusped astroid `curveOfSupportFun (fun θ ↦ 2 * sin (2 * θ))` with
`deriv γ 0 = 0`, `L = 0`, `A = -6π < 0`, and neither a Legendre circle nor a Legendre point. -/
theorem singularAstroid_witness :
    let p : ℝ → ℝ := fun θ ↦ 2 * Real.sin (2 * θ)
    let γ := curveOfSupportFun p
    IsClosedUnitLegendreCurve γ ∧ IsDegreeAtMostTwoSupportFun p ∧ deriv γ 0 = 0 ∧
      algebraicLength γ unitOuterNormal = 0 ∧ algebraicArea γ = -6 * Real.pi ∧
      algebraicArea γ < 0 ∧ ¬ IsLegendreCircle γ ∧ ¬ IsLegendrePoint γ := by
  intro p γ
  have hp : ContDiff ℝ ∞ p := by simp only [p]; fun_prop
  have hper : Function.Periodic p (2 * Real.pi) := fun θ ↦ by
    simp only [p]; rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hclosed := isClosedUnitLegendreCurve_curveOfSupportFun hp hper
  have hdeg2 : IsDegreeAtMostTwoSupportFun p := ⟨0, 0, 0, 0, 2, fun θ ↦ by simp [p]⟩
  have hp_d1 : deriv p = fun θ ↦ 4 * Real.cos (2 * θ) := funext fun θ ↦ by
    rw [show p = _ from rfl, ((hasDerivAt_sin_two_mul θ).const_mul 2).deriv]; ring
  have hp_d2 : ∀ θ, deriv (deriv p) θ = -8 * Real.sin (2 * θ) := fun θ ↦ by
    rw [hp_d1, ((hasDerivAt_cos_two_mul θ).const_mul 4).deriv]; ring
  have hcusp : deriv γ 0 = 0 := by rw [deriv_curveOfSupportFun hp 0, hp_d2 0]; simp [p]
  have hL : algebraicLength γ unitOuterNormal = 0 := by
    rw [algebraicLength_eq_integral_supportFun hclosed, legendreSupportFun_curveOfSupportFun,
      integral_two_pi_eq_sub (fun s ↦ -Real.cos (2 * s)) p
        (fun θ ↦ ((hasDerivAt_cos_two_mul θ).neg).congr_deriv (by simp only [p]; ring))
        hp.continuous,
      sin_cos_four_pi.2, mul_zero, Real.cos_zero, sub_self]
  have hA : algebraicArea γ = -6 * Real.pi := by
    rw [algebraicArea_eq_half_integral_sq_sub_deriv_sq hclosed,
      legendreSupportFun_curveOfSupportFun, hp_d1]
    simp_rw [show ∀ θ, p θ ^ 2 - (4 * Real.cos (2 * θ)) ^ 2 =
        (-6 : ℝ) - 10 * Real.cos (4 * θ) from
      fun θ ↦ by simp only [p, show 4 * θ = 2 * (2 * θ) by ring]
                 linear_combination 4 * Real.cos_sq_add_sin_sq (2 * θ) +
                   10 * Real.cos_two_mul (2 * θ)]
    have hF : ∀ θ, HasDerivAt (fun s ↦ (-6 : ℝ) * s - (5 / 2) * Real.sin (4 * s))
        ((-6 : ℝ) - 10 * Real.cos (4 * θ)) θ := fun θ ↦ by
      have h4 := (Real.hasDerivAt_sin (4 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (4 : ℝ))
      exact (((hasDerivAt_id θ).const_mul (-6 : ℝ)).sub
        ((show HasDerivAt (fun s ↦ Real.sin (4 * s)) _ θ from h4).const_mul (5 / 2))).congr_deriv
        (by ring)
    rw [integral_two_pi_eq_sub _ _ hF (by fun_prop)]
    have hsin4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
      rw [show 4 * (2 * Real.pi) =
          0 + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
        Real.sin_zero]
    simp only [mul_zero, Real.sin_zero, hsin4]; ring
  have hA_neg : algebraicArea γ < 0 := by rw [hA]; linarith [Real.pi_pos]
  have hnot_pt : ¬ IsLegendrePoint γ := by
    rintro ⟨z₀, hz₀⟩
    have hA0 : algebraicArea γ = 0 := by
      simp [algebraicArea_def, show γ = fun _ ↦ z₀ from funext hz₀]
    linarith
  have hnot_circ : ¬ IsLegendreCircle γ := fun hcirc ↦
    hnot_pt ((isLegendreCircle_and_algebraicLength_eq_zero_iff_isLegendrePoint hclosed).mp
      ⟨hcirc, hL⟩)
  exact ⟨hclosed, hdeg2, hcusp, hL, hA, hA_neg, hnot_circ, hnot_pt⟩

/-- Non-vacuity negative witnesses for `IsLegendreCurveOn`, `IsEllConvexLegendreCurve`,
`IsClosedUnitLegendreCurve`, and `IsDegreeAtMostTwoSupportFun`. -/
theorem non_legendre_and_degree_three_witnesses :
    ¬ IsLegendreCurveOn unitOuterNormal (fun _ ↦ WithLp.toLp 2 ![0, 1]) Set.univ ∧
      ¬ IsEllConvexLegendreCurve unitOuterNormal (fun _ ↦ WithLp.toLp 2 ![1, 0]) ∧
      ¬ IsClosedUnitLegendreCurve (fun θ ↦ θ • WithLp.toLp 2 ![1, 0]) ∧
      ¬ IsDegreeAtMostTwoSupportFun (fun θ ↦ Real.cos (3 * θ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := (isLegendreCurveOn_univ_iff.mp h).2.2.2 0
    rw [(hasDerivAt_unitOuterNormal 0).deriv, inner_eq_coord] at h0
    simp [unitTangent_def] at h0
  · intro h
    have h0 := (isEllConvexLegendreCurve_iff.mp h).2 0
    simp [legendreCurvatureL_def] at h0
  · intro h
    have hper := congr_arg (fun v : ℝ² ↦ v 0) (h.periodic 0)
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at hper
    linarith [Real.two_pi_pos]
  · intro hdeg
    let p : ℝ → ℝ := fun θ ↦ Real.cos (3 * θ)
    have hp : ContDiff ℝ ∞ p := by simp only [p]; fun_prop
    obtain ⟨c₂, d₂, hβ⟩ := (isDegreeAtMostTwoSupportFun_iff_add_deriv_deriv hp).mp hdeg
    have hd1 : deriv p = fun θ ↦ -3 * Real.sin (3 * θ) := funext fun θ ↦ by
      have h3 := (Real.hasDerivAt_cos (3 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (3 : ℝ))
      rw [(show HasDerivAt p _ θ from h3).deriv]; simp
    have hd2 : ∀ θ, deriv (deriv p) θ = -9 * Real.cos (3 * θ) := fun θ ↦ by
      have h3 := ((Real.hasDerivAt_sin (3 * θ)).scomp θ
        ((hasDerivAt_id θ).const_mul (3 : ℝ))).const_mul (-3)
      rw [hd1, (show HasDerivAt (fun s ↦ -3 * Real.sin (3 * s)) _ θ from h3).deriv]; simp; ring
    have h0 := hβ 0; have hpi := hβ Real.pi; rw [hd2 0] at h0; rw [hd2 Real.pi] at hpi
    simp only [p, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
      Real.sin_two_pi] at h0 hpi
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi] at hpi
    linarith

end CircleAndAstroid

end Geometry
