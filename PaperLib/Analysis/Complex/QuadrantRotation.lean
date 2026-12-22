module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Contour Rotation Across Sectors and Complex Quadrants

This module establishes Green/Stokes-type contour rotation identities for Banach-space-valued
holomorphic functions on annular sectors and infinite first/fourth quadrants via parametric
differentiation and the radial Fundamental Theorem of Calculus:

1. **Sector rotation (`Complex.sectorRotation_integral_eq`)**:
   for a holomorphic map `f : ℂ → E` on an open set `U` containing the closed shifted sector
   `{δ + r * exp (I * θ) | r ∈ [r₀, R], θ ∈ [θ₁, θ₂]}`, the difference of the radial ray
   integrals at angles `θ₂` and `θ₁` equals the difference of the outer (`r = R`) and inner
   (`r = r₀`) circular arc integrals.
2. **First- and fourth-quadrant rotation (`Complex.firstQuadrant_integral_eq_of_tendsto`,
   `Complex.fourthQuadrant_integral_eq_of_tendsto`, and origin-centered specializations)**:
   letting `r₀ = 0` and `R → ∞` under ray integrability and vanishing outer arc integral rotates
   the shifted real-axis integral `∫ p in Ioi 0, f (δ + p)` onto `I • ∫ q in Ioi 0, f (δ + I * q)`
   (first quadrant) or `(-I) • ∫ q in Ioi 0, f (δ - I * q)` (fourth quadrant).
3. **Complex exponential specialization (`Complex.firstQuadrant_cexp_integral_eq`,
   `Complex.fourthQuadrant_cexp_integral_eq`, and exponential-decay variants)**:
   reduces the arc-vanishing hypothesis for `f z = Complex.exp (Φ z)` to
   `R * ∫ θ, Real.exp (Φ (δ + R * exp (I * θ))).re → 0` (or linear real-part decay `C - c * R`).
4. **Concrete witnesses (`Complex.firstQuadrant_exp_neg_one_witness`,
   `Complex.fourthQuadrant_exp_neg_one_witness`)**:
   explicit verification on `Φ z = -(1 - I) * z` and `Φ z = -(1 + I) * z`.

## Main declarations

* `Complex.sectorRotation_integral_eq`: annular sector contour rotation identity.
* `Complex.firstQuadrant_integral_eq_of_tendsto`,
  `Complex.firstQuadrant_integral_eq_of_tendsto_origin`:
  shifted and unshifted first-quadrant contour rotation.
* `Complex.fourthQuadrant_integral_eq_of_tendsto`,
  `Complex.fourthQuadrant_integral_eq_of_tendsto_origin`:
  shifted and unshifted fourth-quadrant contour rotation.
* `Complex.firstQuadrant_cexp_integral_eq`, `Complex.fourthQuadrant_cexp_integral_eq`,
  `Complex.firstQuadrant_cexp_integral_eq_of_re_le`,
  `Complex.fourthQuadrant_cexp_integral_eq_of_re_le`:
  complex exponential specializations.
* `Complex.firstQuadrant_exp_neg_one_witness`, `Complex.fourthQuadrant_exp_neg_one_witness`:
  concrete non-vacuity witnesses.

## References

* Fernando Alonso-Marroquin, Yaoyue Tang, Fatemeh Gharari, M. N. Najafi, *Closed-form solutions
  for the Salpeter equation*, arXiv:2407.00096 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped Interval

section SectorRotation

private lemma hasDerivAt_angular_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (δ : ℂ) (r θ : ℝ) (hz : δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ exp (I * (t : ℂ)) • f (δ + (r : ℂ) * exp (I * (t : ℂ))))
      ((I * (r : ℂ) * (exp (I * (θ : ℂ)) * exp (I * (θ : ℂ)))) •
          deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ))) +
        (I * exp (I * (θ : ℂ))) • f (δ + (r : ℂ) * exp (I * (θ : ℂ)))) θ := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ exp (I * (s : ℂ))) (I * exp (I * (t : ℂ))) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I t := by
        simpa only [id_eq, ofReal_one, mul_one] using
          ((hasDerivAt_id t).ofReal_comp).const_mul I
      simpa only [Function.comp_def, smul_eq_mul] using (hasDerivAt_exp (I * (t : ℂ))).scomp t h1
  have hz_deriv : HasDerivAt (fun s : ℝ ↦ δ + (r : ℂ) * exp (I * (s : ℂ)))
      ((r : ℂ) * (I * exp (I * (θ : ℂ)))) θ :=
    ((hexp θ).const_mul (r : ℂ)).const_add δ
  have hfz : HasDerivAt f (deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ))))
      (δ + (r : ℂ) * exp (I * (θ : ℂ))) := hf.hasDerivAt (hU.mem_nhds hz)
  have hf_comp : HasDerivAt (fun s : ℝ ↦ f (δ + (r : ℂ) * exp (I * (s : ℂ))))
      (((r : ℂ) * (I * exp (I * (θ : ℂ)))) •
        deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ)))) θ :=
    hfz.scomp θ hz_deriv
  convert (hexp θ).smul hf_comp using 1
  rw [smul_smul]
  congr 2
  ring

private lemma hasDerivAt_radial_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (δ : ℂ) (r θ : ℝ) (hz : δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) :
    HasDerivAt (fun s : ℝ ↦
        (I * (s : ℂ) * exp (I * (θ : ℂ))) • f (δ + (s : ℂ) * exp (I * (θ : ℂ))))
      ((I * (r : ℂ) * (exp (I * (θ : ℂ)) * exp (I * (θ : ℂ)))) •
          deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ))) +
        (I * exp (I * (θ : ℂ))) • f (δ + (r : ℂ) * exp (I * (θ : ℂ)))) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ) * exp (I * (θ : ℂ)))
      (I * exp (I * (θ : ℂ))) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
    simpa only [mul_one, one_mul] using (h1.const_mul I).mul_const (exp (I * (θ : ℂ)))
  have hz_deriv : HasDerivAt (fun s : ℝ ↦ δ + (s : ℂ) * exp (I * (θ : ℂ)))
      (exp (I * (θ : ℂ))) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
    simpa only [one_mul] using (h1.mul_const (exp (I * (θ : ℂ)))).const_add δ
  have hfz : HasDerivAt f (deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ))))
      (δ + (r : ℂ) * exp (I * (θ : ℂ))) := hf.hasDerivAt (hU.mem_nhds hz)
  have hf_comp : HasDerivAt (fun s : ℝ ↦ f (δ + (s : ℂ) * exp (I * (θ : ℂ))))
      (exp (I * (θ : ℂ)) • deriv f (δ + (r : ℂ) * exp (I * (θ : ℂ)))) r :=
    hfz.scomp r hz_deriv
  convert hlin.smul hf_comp using 1
  rw [smul_smul]
  congr 2
  ring

/-- Green/Stokes contour rotation identity on an annular sector: for `f : ℂ → E` holomorphic on
an open set `U` containing `{δ + r * exp (I * θ) | r ∈ [r₀, R], θ ∈ [θ₁, θ₂]}`, the difference of
the radial integrals at angles `θ₂` and `θ₁` equals the difference of the outer and inner arc
integrals. -/
theorem sectorRotation_integral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {δ : ℂ} {r₀ R θ₁ θ₂ : ℝ} (_hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) (hθ : θ₁ ≤ θ₂)
    (h_sub : ∀ r ∈ Icc r₀ R, ∀ θ ∈ Icc θ₁ θ₂, δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U) :
    (∫ r in r₀..R, exp (I * (θ₂ : ℂ)) • f (δ + (r : ℂ) * exp (I * (θ₂ : ℂ)))) -
        (∫ r in r₀..R, exp (I * (θ₁ : ℂ)) • f (δ + (r : ℂ) * exp (I * (θ₁ : ℂ)))) =
      (∫ θ in θ₁..θ₂,
          (I * (R : ℂ) * exp (I * (θ : ℂ))) • f (δ + (R : ℂ) * exp (I * (θ : ℂ)))) -
        (∫ θ in θ₁..θ₂,
          (I * (r₀ : ℂ) * exp (I * (θ : ℂ))) • f (δ + (r₀ : ℂ) * exp (I * (θ : ℂ)))) := by
  let z : ℝ → ℝ → ℂ := fun θ r ↦ δ + (r : ℂ) * exp (I * (θ : ℂ))
  let F : ℝ → ℝ → E := fun θ r ↦ exp (I * (θ : ℂ)) • f (z θ r)
  let H : ℝ → ℝ → E := fun θ r ↦ (I * (r : ℂ) * exp (I * (θ : ℂ))) • f (z θ r)
  let dF : ℝ → ℝ → E := fun θ r ↦
    (I * (r : ℂ) * (exp (I * (θ : ℂ)) * exp (I * (θ : ℂ)))) • deriv f (z θ r) +
      (I * exp (I * (θ : ℂ))) • f (z θ r)
  have hz_cont : Continuous (fun p : ℝ × ℝ ↦ z p.1 p.2) := by
    refine continuous_const.add ?_
    exact (Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).cexp)
  let S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ z p.1 p.2) ⁻¹' U
  have hS_open : IsOpen S := hU.preimage hz_cont
  have h_prod_cont : ∀ {W : Set (ℝ × ℝ)}, W ⊆ S →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) W ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ dF p.1 p.2) W := by
    intro W hWS
    have hfz : ContinuousOn (fun p : ℝ × ℝ ↦ f (z p.1 p.2)) W :=
      hf.continuousOn.comp hz_cont.continuousOn (fun p hp ↦ hWS hp)
    have hdfz : ContinuousOn (fun p : ℝ × ℝ ↦ deriv f (z p.1 p.2)) W :=
      (hf.deriv hU).continuousOn.comp hz_cont.continuousOn (fun p hp ↦ hWS hp)
    have hexp1 : Continuous (fun p : ℝ × ℝ ↦ exp (I * (p.1 : ℂ))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).cexp
    refine ⟨hexp1.continuousOn.smul hfz, ?_⟩
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        I * ((p.2 : ℂ)) * (exp (I * (p.1 : ℂ)) * exp (I * (p.1 : ℂ)))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (hexp1.mul hexp1)
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ I * exp (I * (p.1 : ℂ))) :=
      continuous_const.mul hexp1
    exact (hc1.continuousOn.smul hdfz).add (hc2.continuousOn.smul hfz)
  have hg_deriv : ∀ θ₀ ∈ Icc θ₁ θ₂,
      HasDerivAt (fun θ ↦ ∫ r in r₀..R, F θ r) (H θ₀ R - H θ₀ r₀) θ₀ := by
    intro θ₀ hθ₀
    have h_tube_in : ({θ₀} : Set ℝ) ×ˢ Icc r₀ R ⊆ S := by
      rintro ⟨θ, r⟩ ⟨hθ', hr'⟩
      dsimp only at hθ' hr'
      rw [mem_singleton_iff] at hθ'
      change δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U
      rw [hθ']
      exact h_sub r hr' θ₀ hθ₀
    obtain ⟨u, _, hu_open, _, hθ₀_u, hIcc_v, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hS_open h_tube_in
    have hθ₀_mem : θ₀ ∈ u := hθ₀_u (mem_singleton θ₀)
    obtain ⟨ε, hε_pos, hball_u⟩ := Metric.isOpen_iff.mp hu_open θ₀ hθ₀_mem
    let s : Set ℝ := closedBall θ₀ (ε / 2)
    have hs_sub_u : s ⊆ u := (closedBall_subset_ball (half_lt_self hε_pos)).trans hball_u
    have hs_prod_S : s ×ˢ Icc r₀ R ⊆ S := fun p hp ↦ huv ⟨hs_sub_u hp.1, hIcc_v hp.2⟩
    have hu_prod_S : u ×ˢ Icc r₀ R ⊆ S := fun p hp ↦ huv ⟨hp.1, hIcc_v hp.2⟩
    obtain ⟨hF_cont_u, hdF_cont_u⟩ := h_prod_cont hu_prod_S
    obtain ⟨_, hdF_cont_s⟩ := h_prod_cont hs_prod_S
    have hs_compact : IsCompact (s ×ˢ Icc r₀ R) :=
      (isCompact_closedBall θ₀ (ε / 2)).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hs_compact.exists_bound_of_continuousOn hdF_cont_s
    have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) (volume.restrict (Ι r₀ R)) := by
      filter_upwards [hu_open.mem_nhds hθ₀_mem] with θ hθ_u
      have hcont : ContinuousOn (F θ) (Ι r₀ R) := by
        refine (hF_cont_u.comp (continuous_const.prodMk continuous_id).continuousOn ?_)
        intro r hr
        exact ⟨hθ_u, Ioc_subset_Icc_self (uIoc_of_le hR ▸ hr)⟩
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (F θ₀) volume r₀ R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
      refine hF_cont_u.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro r hr
      exact ⟨hθ₀_mem, hr⟩
    have hdF_meas : AEStronglyMeasurable (dF θ₀) (volume.restrict (Ι r₀ R)) := by
      have hcont : ContinuousOn (dF θ₀) (Ι r₀ R) := by
        refine hdF_cont_u.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro r hr
        exact ⟨hθ₀_mem, Ioc_subset_Icc_self (uIoc_of_le hR ▸ hr)⟩
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ r ∂volume, r ∈ Ι r₀ R → ∀ θ ∈ s, ‖dF θ r‖ ≤ M := by
      refine ae_of_all _ fun r hr θ hθ_s ↦ ?_
      exact hM (θ, r) ⟨hθ_s, Ioc_subset_Icc_self (uIoc_of_le hR ▸ hr)⟩
    have h_diff_θ : ∀ᵐ r ∂volume, r ∈ Ι r₀ R → ∀ θ ∈ s,
        HasDerivAt (fun t ↦ F t r) (dF θ r) θ := by
      refine ae_of_all _ fun r hr θ hθ_s ↦ ?_
      have hmem : (θ, r) ∈ s ×ˢ Icc r₀ R := ⟨hθ_s, Ioc_subset_Icc_self (uIoc_of_le hR ▸ hr)⟩
      exact hasDerivAt_angular_polar hU hf δ r θ (hs_prod_S hmem)
    have h_param := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (closedBall_mem_nhds θ₀ (half_pos hε_pos)) hF_meas hF_int hdF_meas h_bound
      intervalIntegrable_const h_diff_θ).2
    have h_rad_int : ∫ r in r₀..R, dF θ₀ r = H θ₀ R - H θ₀ r₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro r hr
        rw [uIcc_of_le hR] at hr
        exact hasDerivAt_radial_polar hU hf δ r θ₀ (h_sub r hr θ₀ hθ₀)
      · refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
        refine hdF_cont_u.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro r hr
        exact ⟨hθ₀_mem, hr⟩
    rwa [h_rad_int] at h_param
  have hH_cont : ∀ r ∈ Icc r₀ R, ContinuousOn (fun θ ↦ H θ r) (Icc θ₁ θ₂) := by
    intro r hr
    have hfz : ContinuousOn (fun θ ↦ f (z θ r)) (Icc θ₁ θ₂) :=
      hf.continuousOn.comp (hz_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun θ hθ' ↦ h_sub r hr θ hθ'
    have hc : Continuous (fun θ : ℝ ↦ I * (r : ℂ) * exp (I * (θ : ℂ))) :=
      continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp
    exact hc.continuousOn.smul hfz
  have hH_R_int : IntervalIntegrable (fun θ ↦ H θ R) volume θ₁ θ₂ :=
    (hH_cont R (right_mem_Icc.mpr hR)).intervalIntegrable_of_Icc hθ
  have hH_r₀_int : IntervalIntegrable (fun θ ↦ H θ r₀) volume θ₁ θ₂ :=
    (hH_cont r₀ (left_mem_Icc.mpr hR)).intervalIntegrable_of_Icc hθ
  have h_ftc : ∫ θ in θ₁..θ₂, (H θ R - H θ r₀) =
      (∫ r in r₀..R, F θ₂ r) - (∫ r in r₀..R, F θ₁ r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ' ↦ hg_deriv θ (uIcc_of_le hθ ▸ hθ')) (hH_R_int.sub hH_r₀_int)
  rw [← h_ftc, intervalIntegral.integral_sub hH_R_int hH_r₀_int]

end SectorRotation

section QuadrantRotation

private lemma exp_I_mul_pi_div_two : exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm, exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_I_mul_neg_pi_div_two : exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
  rw [mul_comm, exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
    Real.sin_pi_div_two]
  simp

/-- Shifted first-quadrant contour rotation: if `f : ℂ → E` is holomorphic on an open set `U`
containing `{δ + r * exp (I * θ) | 0 ≤ r, θ ∈ [0, π / 2]}`, integrable along the shifted rays
`δ + p` and `δ + I * q`, and the outer quarter-circle arc integral tends to `0` as `R → ∞`,
then `∫ p in Ioi 0, f (δ + p) = I • ∫ q in Ioi 0, f (δ + I * q)`. -/
theorem firstQuadrant_integral_eq_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ f (δ + (p : ℂ))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ f (δ + I * (q : ℂ))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (I * (R : ℂ) * exp (I * (θ : ℂ))) • f (δ + (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ)) =
      I • ∫ q in Ioi (0 : ℝ), f (δ + I * (q : ℂ)) := by
  have h_lhs_tendsto : Tendsto (fun R : ℝ ↦
      (I • ∫ q in (0 : ℝ)..R, f (δ + I * (q : ℂ))) -
        ∫ p in (0 : ℝ)..R, f (δ + (p : ℂ)))
      atTop (𝓝 ((I • ∫ q in Ioi (0 : ℝ), f (δ + I * (q : ℂ))) -
        ∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ)))) := by
    have h1 := ((continuous_const_smul I).continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi 0 h_im tendsto_id))
    have h2 := intervalIntegral_tendsto_integral_Ioi 0 h_re tendsto_id
    exact h1.sub h2
  have h_eq_arc : ∀ᶠ R : ℝ in atTop,
      (I • ∫ q in (0 : ℝ)..R, f (δ + I * (q : ℂ))) - ∫ p in (0 : ℝ)..R, f (δ + (p : ℂ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (I * (R : ℂ) * exp (I * (θ : ℂ))) • f (δ + (R : ℂ) * exp (I * (θ : ℂ))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hsec := sectorRotation_integral_eq hU hf (r₀ := 0) (R := R)
      (θ₁ := 0) (θ₂ := Real.pi / 2) le_rfl hR (by positivity)
      (fun r hr θ hθ ↦ h_sub r hr.1 θ hθ)
    simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, one_smul, zero_smul,
      intervalIntegral.integral_zero, sub_zero, exp_I_mul_pi_div_two] at hsec
    have hsmul : ∫ r in (0 : ℝ)..R, I • f (δ + (r : ℂ) * I) =
        I • ∫ q in (0 : ℝ)..R, f (δ + I * (q : ℂ)) := by
      rw [intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      rw [mul_comm (q : ℂ) I]
    rw [← hsmul]
    exact hsec
  have h_diff_zero :
      (I • ∫ q in Ioi (0 : ℝ), f (δ + I * (q : ℂ))) -
        ∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ)) = 0 :=
    tendsto_nhds_unique h_lhs_tendsto (h_arc.congr' (EventuallyEq.symm h_eq_arc))
  exact (sub_eq_zero.mp h_diff_zero).symm

/-- Unshifted (`δ = 0`) first-quadrant contour rotation. -/
theorem firstQuadrant_integral_eq_of_tendsto_origin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ f (p : ℂ)) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ f (I * (q : ℂ))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (I * (R : ℂ) * exp (I * (θ : ℂ))) • f ((R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), f (p : ℂ) = I • ∫ q in Ioi (0 : ℝ), f (I * (q : ℂ)) := by
  simpa only [zero_add] using firstQuadrant_integral_eq_of_tendsto hU hf (δ := 0)
    (fun r hr θ hθ ↦ by simpa only [zero_add] using h_sub r hr θ hθ)
    (by simpa only [zero_add] using h_re)
    (by simpa only [zero_add] using h_im)
    (by simpa only [zero_add] using h_arc)

/-- Shifted fourth-quadrant contour rotation: if `f : ℂ → E` is holomorphic on an open set `U`
containing `{δ + r * exp (I * θ) | 0 ≤ r, θ ∈ [-π / 2, 0]}`, integrable along the shifted rays
`δ + p` and `δ - I * q`, and the outer quarter-circle arc integral tends to `0` as `R → ∞`,
then `∫ p in Ioi 0, f (δ + p) = (-I) • ∫ q in Ioi 0, f (δ - I * q)`. -/
theorem fourthQuadrant_integral_eq_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ f (δ + (p : ℂ))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ f (δ - I * (q : ℂ))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ ∫ θ in (-(Real.pi / 2))..(0 : ℝ),
        (I * (R : ℂ) * exp (I * (θ : ℂ))) • f (δ + (R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ)) =
      (-I) • ∫ q in Ioi (0 : ℝ), f (δ - I * (q : ℂ)) := by
  have h_lhs_tendsto : Tendsto (fun R : ℝ ↦
      (∫ p in (0 : ℝ)..R, f (δ + (p : ℂ))) -
        (-I) • ∫ q in (0 : ℝ)..R, f (δ - I * (q : ℂ)))
      atTop (𝓝 ((∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ))) -
        (-I) • ∫ q in Ioi (0 : ℝ), f (δ - I * (q : ℂ)))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 h_re tendsto_id
    have h2 := ((continuous_const_smul (-I)).continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi 0 h_im tendsto_id))
    exact h1.sub h2
  have h_eq_arc : ∀ᶠ R : ℝ in atTop,
      (∫ p in (0 : ℝ)..R, f (δ + (p : ℂ))) - (-I) • ∫ q in (0 : ℝ)..R, f (δ - I * (q : ℂ)) =
        ∫ θ in (-(Real.pi / 2))..(0 : ℝ),
          (I * (R : ℂ) * exp (I * (θ : ℂ))) • f (δ + (R : ℂ) * exp (I * (θ : ℂ))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hsec := sectorRotation_integral_eq hU hf (r₀ := 0) (R := R)
      (θ₁ := -(Real.pi / 2)) (θ₂ := 0) le_rfl hR
      (neg_nonpos.mpr (by positivity)) (fun r hr θ hθ ↦ h_sub r hr.1 θ hθ)
    simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, one_smul, zero_smul,
      intervalIntegral.integral_zero, sub_zero, exp_I_mul_neg_pi_div_two] at hsec
    have hsmul : ∫ r in (0 : ℝ)..R, (-I) • f (δ + (r : ℂ) * (-I)) =
        (-I) • ∫ q in (0 : ℝ)..R, f (δ - I * (q : ℂ)) := by
      rw [intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      rw [mul_neg, ← sub_eq_add_neg, mul_comm (q : ℂ) I]
    rw [← hsmul]
    exact hsec
  have h_diff_zero :
      (∫ p in Ioi (0 : ℝ), f (δ + (p : ℂ))) -
        (-I) • ∫ q in Ioi (0 : ℝ), f (δ - I * (q : ℂ)) = 0 :=
    tendsto_nhds_unique h_lhs_tendsto (h_arc.congr' (EventuallyEq.symm h_eq_arc))
  exact sub_eq_zero.mp h_diff_zero

/-- Unshifted (`δ = 0`) fourth-quadrant contour rotation. -/
theorem fourthQuadrant_integral_eq_of_tendsto_origin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ f (p : ℂ)) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ f (-I * (q : ℂ))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦ ∫ θ in (-(Real.pi / 2))..(0 : ℝ),
        (I * (R : ℂ) * exp (I * (θ : ℂ))) • f ((R : ℂ) * exp (I * (θ : ℂ))))
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), f (p : ℂ) = (-I) • ∫ q in Ioi (0 : ℝ), f (-I * (q : ℂ)) := by
  simpa only [zero_add, zero_sub, neg_mul] using
    fourthQuadrant_integral_eq_of_tendsto hU hf (δ := 0)
      (fun r hr θ hθ ↦ by simpa only [zero_add] using h_sub r hr θ hθ)
      (by simpa only [zero_add] using h_re)
      (by simpa only [zero_sub, neg_mul] using h_im)
      (by simpa only [zero_add] using h_arc)

end QuadrantRotation

section ComplexExp

private lemma tendsto_arc_cexp_of_real_integral
    {Φ : ℂ → ℂ} {δ : ℂ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h_arc : Tendsto (fun R : ℝ ↦
        R * ∫ θ in θ₁..θ₂, Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re)
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ θ in θ₁..θ₂,
        (I * (R : ℂ) * exp (I * (θ : ℂ))) • exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_arc
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  refine (intervalIntegral.norm_integral_le_integral_norm hθ).trans_eq ?_
  have h_norm : (fun θ : ℝ ↦
      ‖(I * (R : ℂ) * exp (I * (θ : ℂ))) • exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ))))‖) =
      fun θ : ℝ ↦ R * Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re := by
    ext θ
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, Complex.norm_exp_I_mul_ofReal,
      mul_one, Complex.norm_exp]
  rw [h_norm, intervalIntegral.integral_const_mul]

private lemma integrableOn_ray_cexp_of_re_le
    {Φ : ℂ → ℂ} {U : Set ℂ} (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ} {θ₀ : ℝ}
    (h_ray : ∀ r : ℝ, 0 ≤ r → δ + (r : ℂ) * exp (I * (θ₀ : ℂ)) ∈ U)
    {C c R₀ : ℝ} (hc : 0 < c)
    (h_decay : ∀ r : ℝ, R₀ ≤ r →
      (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ)))).re ≤ C - c * r) :
    IntegrableOn (fun r : ℝ ↦ exp (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ))))) (Ioi 0) := by
  let R₁ : ℝ := max R₀ 0
  have hR₁_nn : 0 ≤ R₁ := le_max_right R₀ 0
  have hcont : ContinuousOn (fun r : ℝ ↦ exp (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ))))) (Ici 0) := by
    have hz : Continuous (fun r : ℝ ↦ δ + (r : ℂ) * exp (I * (θ₀ : ℂ))) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hΦ.cexp.continuousOn).comp hz.continuousOn fun r hr ↦ h_ray r hr
  have h_icc : IntegrableOn (fun r : ℝ ↦ exp (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ)))))
      (Icc 0 R₁) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc
  have h_tail : IntegrableOn (fun r : ℝ ↦ exp (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ)))))
      (Ioi R₁) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ Real.exp C * Real.exp (-c * r)) (Ioi R₁) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) R₁).const_mul (Real.exp C)
    refine hdom.mono' ?_ ?_
    · exact (hcont.mono (Ioi_subset_Ici hR₁_nn)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr₀ : R₀ ≤ r := (le_max_left R₀ 0).trans hr.out.le
      rw [Complex.norm_exp]
      calc Real.exp (Φ (δ + (r : ℂ) * exp (I * (θ₀ : ℂ)))).re
          ≤ Real.exp (C - c * r) := Real.exp_le_exp.mpr (h_decay r hr₀)
        _ = Real.exp C * Real.exp (-c * r) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  have hsub : Ioi (0 : ℝ) ⊆ Icc 0 R₁ ∪ Ioi R₁ := fun r hr ↦ by
    rcases le_or_gt r R₁ with h | h
    · exact Or.inl ⟨hr.out.le, h⟩
    · exact Or.inr h
  exact (h_icc.union h_tail).mono_set hsub

private lemma tendsto_arc_real_exp_of_re_le
    {Φ : ℂ → ℂ} {U : Set ℂ} (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc θ₁ θ₂, δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    {C c R₀ : ℝ} (hc : 0 < c)
    (h_decay : ∀ R : ℝ, R₀ ≤ R → ∀ θ ∈ Icc θ₁ θ₂,
      (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤ C - c * R) :
    Tendsto (fun R : ℝ ↦
        R * ∫ θ in θ₁..θ₂, Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re)
      atTop (𝓝 0) := by
  have h_upper : Tendsto (fun R : ℝ ↦ (θ₂ - θ₁) * Real.exp C * R * Real.exp (-c * R))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun R : ℝ ↦ (c * R) * Real.exp (-(c * R))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hc)
    have h3 : Tendsto (fun R : ℝ ↦
          ((θ₂ - θ₁) * Real.exp C / c) * ((c * R) * Real.exp (-(c * R))))
        atTop (𝓝 (((θ₂ - θ₁) * Real.exp C / c) * 0)) := tendsto_const_nhds.mul h2
    rw [mul_zero] at h3
    refine h3.congr fun R ↦ ?_
    have hc_ne : c ≠ 0 := hc.ne'
    rw [neg_mul]
    field_simp [hc_ne]
  refine squeeze_zero' ?_ ?_ h_upper
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine mul_nonneg hR ?_
    exact intervalIntegral.integral_nonneg hθ (fun _ _ ↦ (Real.exp_pos _).le)
  · filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR₀ : R₀ ≤ R := (le_max_left R₀ 0).trans hR
    have hR_nn : 0 ≤ R := (le_max_right R₀ 0).trans hR
    have h_int_le :
        ∫ θ in θ₁..θ₂, Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤
          ∫ _θ in θ₁..θ₂, Real.exp (C - c * R) := by
      refine intervalIntegral.integral_mono_on hθ ?_ intervalIntegrable_const ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc hθ ?_
        have h_cont : ContinuousOn (fun θ : ℝ ↦
            Complex.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ))))) (Icc θ₁ θ₂) := by
          have hz : Continuous (fun θ : ℝ ↦ δ + (R : ℂ) * exp (I * (θ : ℂ))) :=
            continuous_const.add (continuous_const.mul
              (continuous_const.mul Complex.continuous_ofReal).cexp)
          exact hΦ.cexp.continuousOn.comp hz.continuousOn fun θ hθ' ↦ h_sub R hR_nn θ hθ'
        simpa only [Complex.norm_exp] using h_cont.norm
      · exact fun θ hθ' ↦ Real.exp_le_exp.mpr (h_decay R hR₀ θ hθ')
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_int_le
    calc R * ∫ θ in θ₁..θ₂, Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re
        ≤ R * ((θ₂ - θ₁) * Real.exp (C - c * R)) := mul_le_mul_of_nonneg_left h_int_le hR_nn
      _ = (θ₂ - θ₁) * Real.exp C * R * Real.exp (-c * R) := by
          rw [show C - c * R = C + -(c * R) by ring, Real.exp_add, neg_mul]; ring

/-- First-quadrant contour rotation for `z ↦ exp (Φ z)` under ray integrability and vanishing
`R * ∫ θ in 0..π/2, Real.exp (Φ (δ + R * exp (I * θ))).re`. -/
theorem firstQuadrant_cexp_integral_eq
    {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (δ + (p : ℂ)))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (δ + I * (q : ℂ)))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦
        R * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re)
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (δ + (p : ℂ))) =
      I * ∫ q in Ioi (0 : ℝ), exp (Φ (δ + I * (q : ℂ))) := by
  simpa only [smul_eq_mul] using firstQuadrant_integral_eq_of_tendsto hU hΦ.cexp h_sub h_re h_im
    (tendsto_arc_cexp_of_real_integral (by positivity) h_arc)

/-- Fourth-quadrant contour rotation for `z ↦ exp (Φ z)` under ray integrability and vanishing
`R * ∫ θ in (-π/2)..0, Real.exp (Φ (δ + R * exp (I * θ))).re`. -/
theorem fourthQuadrant_cexp_integral_eq
    {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    (h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (δ + (p : ℂ)))) (Ioi 0))
    (h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (δ - I * (q : ℂ)))) (Ioi 0))
    (h_arc : Tendsto (fun R : ℝ ↦
        R * ∫ θ in (-(Real.pi / 2))..(0 : ℝ),
          Real.exp (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re)
      atTop (𝓝 0)) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (δ + (p : ℂ))) =
      -I * ∫ q in Ioi (0 : ℝ), exp (Φ (δ - I * (q : ℂ))) := by
  simpa only [smul_eq_mul] using fourthQuadrant_integral_eq_of_tendsto hU hΦ.cexp h_sub h_re h_im
    (tendsto_arc_cexp_of_real_integral (neg_nonpos.mpr (by positivity)) h_arc)

/-- First-quadrant contour rotation for `z ↦ exp (Φ z)` under uniform linear real-part decay
`(Φ (δ + R * exp (I * θ))).re ≤ C - c * R` (`c > 0`) on the sector. -/
theorem firstQuadrant_cexp_integral_eq_of_re_le
    {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    {C c R₀ : ℝ} (hc : 0 < c)
    (h_decay : ∀ R : ℝ, R₀ ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤ C - c * R) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (δ + (p : ℂ))) =
      I * ∫ q in Ioi (0 : ℝ), exp (Φ (δ + I * (q : ℂ))) := by
  have h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (δ + (p : ℂ)))) (Ioi 0) := by
    simpa only [ofReal_zero, mul_zero, exp_zero, mul_one] using
      integrableOn_ray_cexp_of_re_le hΦ (θ₀ := 0)
        (fun r hr ↦ h_sub r hr 0 (left_mem_Icc.mpr (by positivity))) hc
        (fun r hr ↦ h_decay r hr 0 (left_mem_Icc.mpr (by positivity)))
  have h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (δ + I * (q : ℂ)))) (Ioi 0) := by
    simpa only [exp_I_mul_pi_div_two, mul_comm _ I] using
      integrableOn_ray_cexp_of_re_le hΦ (θ₀ := Real.pi / 2)
        (fun r hr ↦ h_sub r hr (Real.pi / 2) (right_mem_Icc.mpr (by positivity))) hc
        (fun r hr ↦ h_decay r hr (Real.pi / 2) (right_mem_Icc.mpr (by positivity)))
  exact firstQuadrant_cexp_integral_eq hU hΦ h_sub h_re h_im
    (tendsto_arc_real_exp_of_re_le hΦ (by positivity) h_sub hc h_decay)

/-- Fourth-quadrant contour rotation for `z ↦ exp (Φ z)` under uniform linear real-part decay
`(Φ (δ + R * exp (I * θ))).re ≤ C - c * R` (`c > 0`) on the sector. -/
theorem fourthQuadrant_cexp_integral_eq_of_re_le
    {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) {δ : ℂ}
    (h_sub : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      δ + (r : ℂ) * exp (I * (θ : ℂ)) ∈ U)
    {C c R₀ : ℝ} (hc : 0 < c)
    (h_decay : ∀ R : ℝ, R₀ ≤ R → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
      (Φ (δ + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤ C - c * R) :
    ∫ p in Ioi (0 : ℝ), exp (Φ (δ + (p : ℂ))) =
      -I * ∫ q in Ioi (0 : ℝ), exp (Φ (δ - I * (q : ℂ))) := by
  have h_re : IntegrableOn (fun p : ℝ ↦ exp (Φ (δ + (p : ℂ)))) (Ioi 0) := by
    simpa only [ofReal_zero, mul_zero, exp_zero, mul_one] using
      integrableOn_ray_cexp_of_re_le hΦ (θ₀ := 0)
        (fun r hr ↦ h_sub r hr 0 (right_mem_Icc.mpr (neg_nonpos.mpr (by positivity)))) hc
        (fun r hr ↦ h_decay r hr 0 (right_mem_Icc.mpr (neg_nonpos.mpr (by positivity))))
  have h_im : IntegrableOn (fun q : ℝ ↦ exp (Φ (δ - I * (q : ℂ)))) (Ioi 0) := by
    simpa only [exp_I_mul_neg_pi_div_two, mul_neg, ← sub_eq_add_neg, mul_comm _ I] using
      integrableOn_ray_cexp_of_re_le hΦ (θ₀ := -(Real.pi / 2))
        (fun r hr ↦ h_sub r hr (-(Real.pi / 2))
          (left_mem_Icc.mpr (neg_nonpos.mpr (by positivity)))) hc
        (fun r hr ↦ h_decay r hr (-(Real.pi / 2))
          (left_mem_Icc.mpr (neg_nonpos.mpr (by positivity))))
  exact fourthQuadrant_cexp_integral_eq hU hΦ h_sub h_re h_im
    (tendsto_arc_real_exp_of_re_le hΦ (neg_nonpos.mpr (by positivity)) h_sub hc h_decay)

end ComplexExp

section Witnesses

/-- Concrete first-quadrant rotation witness for `Φ z = -(1 - I) * z`: both ray integrals are
integrable on `Ioi 0`,
`∫ p in Ioi 0, exp (-(1 - I) * p) = I * ∫ q in Ioi 0, exp (-(1 - I) * (I * q))`,
and both equal `(1 + I) / 2`. -/
theorem firstQuadrant_exp_neg_one_witness :
    IntegrableOn (fun p : ℝ ↦ exp (-(1 - I) * (p : ℂ))) (Ioi 0) ∧
      IntegrableOn (fun q : ℝ ↦ exp (-(1 - I) * (I * (q : ℂ)))) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ), exp (-(1 - I) * (p : ℂ)) =
        I * ∫ q in Ioi (0 : ℝ), exp (-(1 - I) * (I * (q : ℂ))) ∧
      ∫ p in Ioi (0 : ℝ), exp (-(1 - I) * (p : ℂ)) = (1 + I) / 2 := by
  have ha : (-(1 - I) : ℂ).re < 0 := by simp
  have hb : (-(1 - I) * I : ℂ).re < 0 := by simp
  have h_re : IntegrableOn (fun p : ℝ ↦ exp (-(1 - I) * (p : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have h_im : IntegrableOn (fun q : ℝ ↦ exp (-(1 - I) * (I * (q : ℂ)))) (Ioi 0) := by
    simpa only [mul_assoc] using integrableOn_exp_mul_complex_Ioi hb 0
  have h_rot : ∫ p in Ioi (0 : ℝ), exp (-(1 - I) * (p : ℂ)) =
      I * ∫ q in Ioi (0 : ℝ), exp (-(1 - I) * (I * (q : ℂ))) := by
    have hΦ : DifferentiableOn ℂ (fun z : ℂ ↦ -(1 - I) * z) univ :=
      (differentiable_const _ |>.mul differentiable_id).differentiableOn
    have h_decay : ∀ R : ℝ, 0 ≤ R → ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        (-(1 - I) * ((0 : ℂ) + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤ 0 - 1 * R := by
      intro R _hR θ hθ
      have hre_eq : (-(1 - I) * ((0 : ℂ) + (R : ℂ) * exp (I * (θ : ℂ)))).re =
          -R * (Real.cos θ + Real.sin θ) := by
        rw [zero_add, mul_comm I (θ : ℂ), exp_ofReal_mul_I]
        simp only [mul_re, neg_re, sub_re, add_re, one_re, I_re, ofReal_re,
          neg_im, sub_im, add_im, one_im, I_im, ofReal_im, mul_im]
        ring
      have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨(neg_nonpos.mpr (by positivity)).trans hθ.1, hθ.2⟩
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (hθ.2.trans (half_le_self Real.pi_pos.le))
      have hsq : 1 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
        have hsin2 : 0 ≤ Real.sin (2 * θ) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hθ.1]) (by linarith [hθ.2])
        calc (1 : ℝ) ≤ 1 + Real.sin (2 * θ) := le_add_of_nonneg_right hsin2
          _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 + 2 * Real.sin θ * Real.cos θ := by
              rw [Real.cos_sq_add_sin_sq, Real.sin_two_mul]
          _ = (Real.cos θ + Real.sin θ) ^ 2 := by ring
      have hge : 1 ≤ Real.cos θ + Real.sin θ := by
        nlinarith [add_nonneg hcos hsin, hsq]
      rw [hre_eq, zero_sub, one_mul]
      nlinarith
    simpa only [zero_add] using firstQuadrant_cexp_integral_eq_of_re_le isOpen_univ hΦ
      (δ := 0) (fun _ _ _ _ ↦ mem_univ _) zero_lt_one h_decay
  have h_eval : ∫ p in Ioi (0 : ℝ), exp (-(1 - I) * (p : ℂ)) = (1 + I) / 2 := by
    rw [integral_exp_mul_complex_Ioi ha 0, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
    have hne : (1 - I : ℂ) ≠ 0 := fun h ↦ by have := congrArg re h; norm_num at this
    rw [div_eq_div_iff hne (by norm_num)]
    ring_nf
    simp [I_sq]
    norm_num
  exact ⟨h_re, h_im, h_rot, h_eval⟩

/-- Concrete fourth-quadrant rotation witness for `Φ z = -(1 + I) * z`: both ray integrals are
integrable on `Ioi 0`,
`∫ p in Ioi 0, exp (-(1 + I) * p) = -I * ∫ q in Ioi 0, exp (-(1 + I) * (-I * q))`,
and both equal `(1 - I) / 2`. -/
theorem fourthQuadrant_exp_neg_one_witness :
    IntegrableOn (fun p : ℝ ↦ exp (-(1 + I) * (p : ℂ))) (Ioi 0) ∧
      IntegrableOn (fun q : ℝ ↦ exp (-(1 + I) * (-I * (q : ℂ)))) (Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ), exp (-(1 + I) * (p : ℂ)) =
        -I * ∫ q in Ioi (0 : ℝ), exp (-(1 + I) * (-I * (q : ℂ))) ∧
      ∫ p in Ioi (0 : ℝ), exp (-(1 + I) * (p : ℂ)) = (1 - I) / 2 := by
  have ha : (-(1 + I) : ℂ).re < 0 := by simp
  have hb : (-(1 + I) * (-I) : ℂ).re < 0 := by simp
  have h_re : IntegrableOn (fun p : ℝ ↦ exp (-(1 + I) * (p : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have h_im : IntegrableOn (fun q : ℝ ↦ exp (-(1 + I) * (-I * (q : ℂ)))) (Ioi 0) := by
    simpa only [mul_assoc] using integrableOn_exp_mul_complex_Ioi hb 0
  have h_rot : ∫ p in Ioi (0 : ℝ), exp (-(1 + I) * (p : ℂ)) =
      -I * ∫ q in Ioi (0 : ℝ), exp (-(1 + I) * (-I * (q : ℂ))) := by
    have hΦ : DifferentiableOn ℂ (fun z : ℂ ↦ -(1 + I) * z) univ :=
      (differentiable_const _ |>.mul differentiable_id).differentiableOn
    have h_decay : ∀ R : ℝ, 0 ≤ R → ∀ θ ∈ Icc (-(Real.pi / 2)) (0 : ℝ),
        (-(1 + I) * ((0 : ℂ) + (R : ℂ) * exp (I * (θ : ℂ)))).re ≤ 0 - 1 * R := by
      intro R _hR θ hθ
      have hre_eq : (-(1 + I) * ((0 : ℂ) + (R : ℂ) * exp (I * (θ : ℂ)))).re =
          -R * (Real.cos (-θ) + Real.sin (-θ)) := by
        rw [zero_add, mul_comm I (θ : ℂ), exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        simp only [mul_re, neg_re, add_re, one_re, I_re, ofReal_re,
          neg_im, add_im, one_im, I_im, ofReal_im, mul_im]
        ring
      have hθ' : -θ ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨neg_nonneg.mpr hθ.2, neg_le.mp hθ.1⟩
      have hcos : 0 ≤ Real.cos (-θ) := Real.cos_nonneg_of_mem_Icc
        ⟨(neg_nonpos.mpr (by positivity)).trans hθ'.1, hθ'.2⟩
      have hsin : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1
        (hθ'.2.trans (half_le_self Real.pi_pos.le))
      have hsq : 1 ≤ (Real.cos (-θ) + Real.sin (-θ)) ^ 2 := by
        have hsin2 : 0 ≤ Real.sin (2 * (-θ)) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hθ'.1]) (by linarith [hθ'.2])
        calc (1 : ℝ) ≤ 1 + Real.sin (2 * (-θ)) := le_add_of_nonneg_right hsin2
          _ = Real.cos (-θ) ^ 2 + Real.sin (-θ) ^ 2 +
                2 * Real.sin (-θ) * Real.cos (-θ) := by
              rw [Real.cos_sq_add_sin_sq, Real.sin_two_mul]
          _ = (Real.cos (-θ) + Real.sin (-θ)) ^ 2 := by ring
      have hge : 1 ≤ Real.cos (-θ) + Real.sin (-θ) := by
        nlinarith [add_nonneg hcos hsin, hsq]
      rw [hre_eq, zero_sub, one_mul]
      nlinarith
    simpa only [zero_add, zero_sub, neg_mul] using
      fourthQuadrant_cexp_integral_eq_of_re_le isOpen_univ hΦ
        (δ := 0) (fun _ _ _ _ ↦ mem_univ _) zero_lt_one h_decay
  have h_eval : ∫ p in Ioi (0 : ℝ), exp (-(1 + I) * (p : ℂ)) = (1 - I) / 2 := by
    rw [integral_exp_mul_complex_Ioi ha 0, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
    have hne : (1 + I : ℂ) ≠ 0 := fun h ↦ by have := congrArg re h; norm_num at this
    rw [div_eq_div_iff hne (by norm_num)]
    ring_nf
    simp [I_sq]
    norm_num
  exact ⟨h_re, h_im, h_rot, h_eval⟩

end Witnesses

end Complex
