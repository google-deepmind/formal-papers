/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.AngularClass
public import PaperLib.Dynamics.Complex.HalfPlaneIteration.HyperbolicStep

import PaperLib.Dynamics.Complex.HalfPlaneIteration.Pommerenke

/-!
# Angular Regularity Sufficiency for Finite Shift

Pommerenke's linearizer sufficiency criterion and its first-moment Herglotz corollary: under
standard Lean axioms, any parabolic self-map of `𝔻` of positive hyperbolic step belonging to the
second-order angular regularity class `C_A^2(τ)` has finite shift.

## Main results

- `Complex.IsPositiveHyperbolicStepDiscAt.isFiniteShiftDiscAt_of_isAngularClassAt_two`: a
  parabolic holomorphic self-map of `𝔻` at `τ` of positive hyperbolic step and in `C_A^2(τ)` has
  finite shift at `τ`.
- `Complex.IsPositiveHyperbolicStepUHP.isFiniteShiftUHP_of_isAngularClassAt_two_uhpToDiscConj`:
  upper half-plane formulation via the Cayley conjugate `uhpToDiscConj`.
- `Complex.IsParabolicAtInf.isFiniteShiftUHP_of_isPositiveHyperbolicStepUHP_of_integrable_abs`:
  first-moment Herglotz sufficiency criterion on `ℍ`.
- `Complex.isFiniteShiftDiscAt_uhpToDiscConj_add_real`: concrete finite-shift disc witness from
  real translations `z ↦ z + β` (`β ≠ 0`).

## References

- C. Pommerenke, *On the iteration of analytic functions in a halfplane, I*, J. London Math. Soc.
  (1979).
- M. Abate, *Iteration Theory of Holomorphic Maps on Taut Manifolds*, Mediterranean Press, 1989.
* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate

namespace Complex

private lemma hasAngularDerivAt_one_of_isAngularClassAt_two {g γ : ℂ → ℂ} {τ c₁ c₂ : ℂ}
    (hτ : ‖τ‖ = 1)
    (hγ_rep : ∀ w ∈ ball (0 : ℂ) 1, g w = τ + c₁ * (w - τ) + (c₂ / 2) * (w - τ) ^ 2 + γ w)
    (hγ_lim : HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0) :
    HasAngularDerivAt g τ τ c₁ := by
  refine hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  have hwt : Tendsto (fun w : ℂ ↦ w - τ) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 τ)).mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x := τ))
  have hlim : Tendsto (fun w : ℂ ↦ c₁ + (c₂ / 2) * (w - τ) + (w - τ) * (γ w / (w - τ) ^ 2))
      (𝓝[stolzRegion τ M] τ) (𝓝 c₁) := by
    simpa using ((tendsto_const_nhds (x := c₁)).add
      ((tendsto_const_nhds (x := c₂ / 2)).mul hwt)).add
      (hwt.mul (hasNontangentialLimit_iff.mp hγ_lim M hM))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_ball := (mem_stolzRegion_iff.mp hw).1
  have hwτ : w - τ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (mem_ball_zero_iff.mp hw_ball).ne (by rw [h, hτ])
  have hτw : τ - w ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hwτ))
  rw [hγ_rep w hw_ball]
  field_simp [hwτ, hτw]
  ring

private lemma tendsto_sub_one_div_add_one_nhdsLT :
    Tendsto (fun y : ℝ ↦ (y - 1) / (y + 1)) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h_atTop : Tendsto (fun y : ℝ ↦ y + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h_lim : Tendsto (fun y : ℝ ↦ 1 - 2 / (y + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h_atTop)
    rw [sub_zero] at h_lim
    refine h_lim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
    have hy1 : y + 1 ≠ 0 := by linarith
    field_simp [hy1]
    ring
  · exact (eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ (div_lt_one (by linarith)).mpr (by linarith)

private lemma discToUHPConj_pure_im_sub_eq {g γ : ℂ → ℂ} {τ c₂ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo g (ball 0 1) (ball 0 1))
    (hrep : ∀ w ∈ ball (0 : ℂ) 1,
      g w = τ + (1 : ℂ) * (w - τ) + (c₂ / 2) * (w - τ) ^ 2 + γ w)
    {y : ℝ} (hy : 1 < y) :
    let r : ℝ := (y - 1) / (y + 1)
    discToUHPConj τ g ((y : ℂ) * I) - (y : ℂ) * I =
      2 * I * ((1 - (r : ℂ)) / (1 - τ⁻¹ * g (τ * (r : ℂ)))) *
        (c₂ * τ / 2 + τ * (γ (τ * (r : ℂ)) / (τ * (r : ℂ) - τ) ^ 2)) := by
  intro r
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hτr_ball : τ * (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hτ, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have h1r : 1 - (r : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hr1.ne (Complex.ofReal_injective h.symm)
  have h1φ : 1 - τ⁻¹ * g (τ * (r : ℂ)) ≠ 0 := by
    intro h
    have heq : ‖τ⁻¹ * g (τ * (r : ℂ))‖ = 1 := by
      rw [show τ⁻¹ * g (τ * (r : ℂ)) = 1 by linear_combination -h, norm_one]
    rw [norm_mul, norm_inv, hτ, inv_one, one_mul] at heq
    exact (mem_ball_zero_iff.mp (hm hτr_ball)).ne heq
  have hτg_ne : τ - g (τ * (r : ℂ)) ≠ 0 := by
    rw [show τ - g (τ * (r : ℂ)) = τ * (1 - τ⁻¹ * g (τ * (r : ℂ))) by
      field_simp [hτ0]]
    exact mul_ne_zero hτ0 h1φ
  have hyI_ne : (y : ℂ) * I + I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_im] at him
    linarith
  have hy1_ne : (y : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : y + 1 ≠ 0)
  have hu_eq : uhpToDisc τ ((y : ℂ) * I) = τ * (r : ℂ) := by
    rw [uhpToDisc_def]
    dsimp only [r]
    push_cast
    field_simp [hyI_ne, hy1_ne, Complex.I_ne_zero]
  have hzy_eq : (y : ℂ) * I = I * (1 + (r : ℂ)) / (1 - (r : ℂ)) := by
    dsimp only [r]
    push_cast
    field_simp [h1r, hy1_ne]
    ring
  have hfg_eq : discToUHPConj τ g ((y : ℂ) * I) =
      I * (1 + τ⁻¹ * g (τ * (r : ℂ))) / (1 - τ⁻¹ * g (τ * (r : ℂ))) := by
    rw [discToUHPConj_def, hu_eq, cayleyToUHP_def]
    field_simp [hτ0, h1φ, hτg_ne]
  have hstep1 : discToUHPConj τ g ((y : ℂ) * I) - (y : ℂ) * I =
      2 * I * (τ⁻¹ * g (τ * (r : ℂ)) - (r : ℂ)) /
        ((1 - τ⁻¹ * g (τ * (r : ℂ))) * (1 - (r : ℂ))) := by
    rw [hfg_eq, hzy_eq]
    field_simp [h1r, h1φ]
    ring
  have hstep2 : τ⁻¹ * g (τ * (r : ℂ)) - (r : ℂ) =
      (1 - (r : ℂ)) ^ 2 *
        (c₂ * τ / 2 + τ * (γ (τ * (r : ℂ)) / (τ * (r : ℂ) - τ) ^ 2)) := by
    rw [hrep (τ * (r : ℂ)) hτr_ball]
    have hsub_fac : τ * (r : ℂ) - τ = -τ * (1 - (r : ℂ)) := by ring
    rw [hsub_fac]
    field_simp [hτ0, h1r]
    ring
  rw [hstep1, hstep2]
  field_simp [h1r, h1φ]

private lemma tendsto_discToUHPConj_pure_im_sub {g γ : ℂ → ℂ} {τ c₂ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hg_ang : HasAngularDerivAt g τ τ 1)
    (hrep : ∀ w ∈ ball (0 : ℂ) 1,
      g w = τ + (1 : ℂ) * (w - τ) + (c₂ / 2) * (w - τ) ^ 2 + γ w)
    (hγ_lim : HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0) :
    Tendsto (fun y : ℝ ↦ discToUHPConj τ g ((y : ℂ) * I) - (y : ℂ) * I) atTop (𝓝 (I * c₂ * τ)) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  let r : ℝ → ℝ := fun y ↦ (y - 1) / (y + 1)
  have hr_lim : Tendsto r atTop (𝓝[<] 1) := tendsto_sub_one_div_add_one_nhdsLT
  have hinv_rad : Tendsto (fun t : ℝ ↦ (1 - (t : ℂ)) / (1 - τ⁻¹ * g (τ * (t : ℂ))))
      (𝓝[<] 1) (𝓝 1) := by
    have h_inv := hg_ang.tendsto_radial_div.inv₀ one_ne_zero
    rw [inv_one] at h_inv
    refine h_inv.congr fun t ↦ ?_
    rw [inv_div]
    field_simp [hτ0]
  have hq_lim : Tendsto (fun y : ℝ ↦ (1 - (r y : ℂ)) / (1 - τ⁻¹ * g (τ * (r y : ℂ))))
      atTop (𝓝 1) := hinv_rad.comp hr_lim
  have hγ_rad : Tendsto (fun y : ℝ ↦ γ (τ * (r y : ℂ)) / (τ * (r y : ℂ) - τ) ^ 2)
      atTop (𝓝 0) :=
    ((hγ_lim.tendsto_radial hτ).comp hr_lim).congr fun y ↦ by
      dsimp only [Function.comp_apply]
      rw [mul_comm]
  have hcomb : Tendsto (fun y : ℝ ↦ 2 * I * ((1 - (r y : ℂ)) / (1 - τ⁻¹ * g (τ * (r y : ℂ)))) *
      (c₂ * τ / 2 + τ * (γ (τ * (r y : ℂ)) / (τ * (r y : ℂ) - τ) ^ 2)))
      atTop (𝓝 (2 * I * 1 * (c₂ * τ / 2 + τ * 0))) :=
    ((tendsto_const_nhds.mul hq_lim).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hγ_rad)))
  rw [mul_one, mul_zero, add_zero, show 2 * I * (c₂ * τ / 2) = I * c₂ * τ by ring] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
  exact (discToUHPConj_pure_im_sub_eq hτ hm hrep hy).symm

private lemma linear_le_im_pommerenke_of_norm_sub_le {f σ : ℂ → ℂ} {M₀ Y₀ : ℝ}
    (hf_par : IsParabolicAtInf f) (hf_phs : IsPositiveHyperbolicStepUHP f)
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
    (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_abel : ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (uhpPommerenkeStep f I : ℂ))
    (hM₀ : 0 < M₀) (hY₀ : 1 ≤ Y₀)
    (hbd : ∀ y ≥ Y₀, ‖f ((y : ℂ) * I) - (y : ℂ) * I‖ ≤ M₀) :
    uhpPommerenkeStep f I ≠ 0 ∧
      ∀ y ≥ Y₀, (|uhpPommerenkeStep f I| / M₀) * y ≤ (σ ((y : ℂ) * I)).im := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  set b : ℝ := uhpPommerenkeStep f I
  have hb_ne : b ≠ 0 := hf_phs.forall_uhpPommerenkeStep_ne_zero I hI
  refine ⟨hb_ne, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  set z : ℂ := (y : ℂ) * I
  have hz : z ∈ upperHalfPlaneSet := by change 0 < z.im; simpa [z] using hy_pos
  have hfz : f z ∈ upperHalfPlaneSet := hf_par.1.2.1 hz
  have hσz : σ z ∈ upperHalfPlaneSet := hσ_maps hz
  have hσfz : σ (f z) ∈ upperHalfPlaneSet := hσ_maps hfz
  have hzim : z.im = y := by simp [z]
  have him_ge : y ≤ (f z).im := by simpa [hzim] using hf_par.im_le_im hz
  -- Step 1: Apply Schwarz–Pick contraction to σ and expand cosh (2 * d_ℍ).
  have hsp : uhpPoincareDist (σ (f z)) (σ z) ≤ uhpPoincareDist (f z) z :=
    uhpPoincareDist_map_le hσ_diff hσ_maps hfz hz
  have hcosh_le : Real.cosh (2 * uhpPoincareDist (σ (f z)) (σ z)) ≤
      Real.cosh (2 * uhpPoincareDist (f z) z) := by
    rw [Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg zero_le_two (uhpPoincareDist_nonneg _ _)),
      abs_of_nonneg (mul_nonneg zero_le_two (uhpPoincareDist_nonneg _ _))]
    linarith
  have hlhs : Real.cosh (2 * uhpPoincareDist (σ (f z)) (σ z)) =
      1 + b ^ 2 / (2 * (σ z).im ^ 2) := by
    rw [cosh_two_mul_uhpPoincareDist hσfz hσz, hσ_abel z hz]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_im,
      ofReal_im, add_zero]
    ring
  have hrhs : Real.cosh (2 * uhpPoincareDist (f z) z) =
      1 + ‖f z - z‖ ^ 2 / (2 * (f z).im * y) := by
    rw [cosh_two_mul_uhpPoincareDist hfz hz, hzim]
  rw [hlhs, hrhs, add_le_add_iff_left] at hcosh_le
  -- Step 2: Bound the RHS by M₀² / (2 * y²) and take square roots.
  have hfz_im : 0 < (f z).im := hfz
  have hσz_im : 0 < (σ z).im := hσz
  have hrhs_le : ‖f z - z‖ ^ 2 / (2 * (f z).im * y) ≤ M₀ ^ 2 / (2 * y ^ 2) :=
    div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hbd y hy) 2)
      (by positivity)
      (by nlinarith)
  have hsq_div : b ^ 2 / (2 * (σ z).im ^ 2) ≤ M₀ ^ 2 / (2 * y ^ 2) := hcosh_le.trans hrhs_le
  have hsq_mul : (|b| * y) ^ 2 ≤ (M₀ * (σ z).im) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hsq_div
    rw [mul_pow, sq_abs, mul_pow]
    linarith
  have hmul : |b| * y ≤ M₀ * (σ z).im :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_mul
  rw [div_mul_eq_mul_div, div_le_iff₀ hM₀]
  linarith

private lemma isFiniteShiftUHP_of_linearizer_linear_im_bound {f σ : ℂ → ℂ} {b c Y₀ : ℝ}
    (hf_par : IsParabolicAtInf f)
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
    (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_I : σ I = I)
    (hσ_abel : ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (b : ℂ))
    (hc_pos : 0 < c) (hY₀ : 1 ≤ Y₀)
    (hlow : ∀ y ≥ Y₀, c * y ≤ (σ ((y : ℂ) * I)).im) :
    IsFiniteShiftUHP f := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  -- Step 1: Extract the Nevanlinna representation of σ and bound its linear coefficient α ≥ c.
  obtain ⟨ν, α, hν_fin, _, hσ_rep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hσ_diff (fun z hz ↦ (hσ_maps hz).le)
  have hν_inst : IsFiniteMeasure ν := hν_fin
  have hnorm : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖) atTop atTop := by
    have heq : (fun y : ℝ ↦ ‖(y : ℂ) * I‖) = fun y : ℝ ↦ |y| := by
      ext y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [heq]
    exact Filter.tendsto_atTop_mono (fun y ↦ le_abs_self y) tendsto_id
  have hdiv_c : Tendsto (fun y : ℝ ↦ σ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (α : ℂ)) := by
    have hker0 := (hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id ν).tendsto_pure_im
    have hconst0 : Tendsto (fun y : ℝ ↦ ((σ I).re : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_const_nhds.div_atTop hnorm).congr fun y ↦ (norm_div _ _).symm)
    have hsum := ((tendsto_const_nhds (x := (α : ℂ))).add hker0).add hconst0
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    dsimp only
    have hz : (y : ℂ) * I ∈ upperHalfPlaneSet := by change 0 < ((y : ℂ) * I).im; simpa using hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [hσ_rep _ hz]
    field_simp [hy0, Complex.I_ne_zero]
  have hlim_im : Tendsto (fun y : ℝ ↦ (σ ((y : ℂ) * I)).im / y) atTop (𝓝 α) := by
    have hre : Tendsto (Complex.re ∘ fun y : ℝ ↦ σ ((y : ℂ) * I) / ((y : ℂ) * I))
        atTop (𝓝 α) := by
      simpa using Complex.continuous_re.continuousAt.tendsto.comp hdiv_c
    refine hre.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.div_re]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, mul_im,
      mul_one, add_zero, zero_add, Complex.normSq_apply]
    field_simp [hy.ne']
    ring
  have hα_ge : c ≤ α := by
    refine ge_of_tendsto hlim_im ((eventually_ge_atTop Y₀).mono fun y hy ↦ ?_)
    have hy_pos : 0 < y := by linarith
    exact (le_div_iff₀ hy_pos).mpr (hlow y hy)
  have hα_pos : 0 < α := lt_of_lt_of_le hc_pos hα_ge
  -- Step 2: Deduce α * z.im ≤ (σ z).im on ℍ and track Im (σ (f^[n] I)) = 1 along the orbit.
  have him_low : ∀ z ∈ upperHalfPlaneSet, α * z.im ≤ (σ z).im := fun z hz ↦ by
    rw [hσ_rep z hz]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    linarith [im_integral_nevanlinnaKernel_nonneg ν hz]
  have hσ_it : ∀ n : ℕ, σ (f^[n] I) = σ I + (n : ℂ) * (b : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hσ_abel _ (hf_par.1.2.1.iterate n hI), ih]
      push_cast
      ring
  refine isFiniteShiftUHP_iff.mpr ⟨hf_par, I, hI, α⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hfn_uhp : f^[n] I ∈ upperHalfPlaneSet := hf_par.1.2.1.iterate n hI
  have him_it_le := him_low (f^[n] I) hfn_uhp
  have him_it : (σ (f^[n] I)).im = 1 := by
    rw [hσ_it n, hσ_I]
    simp only [add_im, I_im, mul_im, natCast_re, ofReal_im, mul_zero, natCast_im, ofReal_re,
      zero_mul, add_zero]
  rw [him_it] at him_it_le
  rw [← one_div, le_div_iff₀' hα_pos]
  exact him_it_le

/-- **Pommerenke linearizer sufficiency criterion**: a parabolic holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` at `τ` having positive hyperbolic step and belonging to the angular
regularity class `C_A^2(τ)` has finite shift at `τ`. -/
theorem IsPositiveHyperbolicStepDiscAt.isFiniteShiftDiscAt_of_isAngularClassAt_two
    {g : ℂ → ℂ} {τ : ℂ} (hg_phs : IsPositiveHyperbolicStepDiscAt g τ)
    (hg_ca2 : IsAngularClassAt 2 g τ) : IsFiniteShiftDiscAt g τ := by
  -- Step 1: Unpack C_A^2(τ) and parabolicity, fixing c₁ = 1 and conjugating to f on ℍ.
  obtain ⟨hg_par, _⟩ := isPositiveHyperbolicStepDiscAt_iff.mp hg_phs
  obtain ⟨hg_diff, hg_maps, _, hg_ang⟩ := isParabolicDiscAt_iff.mp hg_par
  obtain ⟨hτ, _, _, c₁, c₂, γ, _, hγ_rep, hγ_lim⟩ := isAngularClassAt_two_iff.mp hg_ca2
  have hc1 : c₁ = 1 :=
    (hasAngularDerivAt_one_of_isAngularClassAt_two hτ hγ_rep hγ_lim).unique_deriv hg_ang
  subst hc1
  let f : ℂ → ℂ := discToUHPConj τ g
  have hf_par : IsParabolicAtInf f :=
    (isParabolicDiscAt_iff_isParabolicAtInf hτ hg_diff hg_maps).mp hg_par
  have hf_phs : IsPositiveHyperbolicStepUHP f :=
    (isPositiveHyperbolicStepDiscAt_iff_isPositiveHyperbolicStepUHP hτ hg_diff hg_maps).mp hg_phs
  -- Step 2: Bound ‖f (y * I) - y * I‖ ≤ M₀ for y ≥ Y₀ using the C_A^2(τ) asymptotics.
  have hlim_diff : Tendsto (fun y : ℝ ↦ f ((y : ℂ) * I) - (y : ℂ) * I) atTop (𝓝 (I * c₂ * τ)) :=
    tendsto_discToUHPConj_pure_im_sub hτ hg_maps hg_ang hγ_rep hγ_lim
  let M₀ : ℝ := ‖I * c₂ * τ‖ + 1
  have hM₀ : 0 < M₀ := by positivity
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hlim_diff 1 one_pos
  set Y₀ : ℝ := max Y₁ 1
  have hY₀ : 1 ≤ Y₀ := le_max_right Y₁ 1
  have hbd : ∀ y ≥ Y₀, ‖f ((y : ℂ) * I) - (y : ℂ) * I‖ ≤ M₀ := fun y hy ↦ by
    have hdist : ‖(f ((y : ℂ) * I) - (y : ℂ) * I) - I * c₂ * τ‖ < 1 := by
      have hdist_lt := hY₁ y ((le_max_left Y₁ 1).trans hy)
      rwa [Complex.dist_eq] at hdist_lt
    have htri : ‖f ((y : ℂ) * I) - (y : ℂ) * I‖ ≤
        ‖(f ((y : ℂ) * I) - (y : ℂ) * I) - I * c₂ * τ‖ + ‖I * c₂ * τ‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((f ((y : ℂ) * I) - (y : ℂ) * I) - I * c₂ * τ) (I * c₂ * τ)
    linarith
  -- Step 3: Apply Pommerenke's linearizer to get a linear lower bound on Im σ and finite shift.
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨σ, hσ_diff, hσ_maps, hσ_I, hσ_abel⟩ := hf_par.exists_pommerenke_linearizer hI
  obtain ⟨hb_ne, hlow⟩ := linear_le_im_pommerenke_of_norm_sub_le hf_par hf_phs hσ_diff hσ_maps
    hσ_abel hM₀ hY₀ hbd
  have hc_pos : 0 < |uhpPommerenkeStep f I| / M₀ := div_pos (abs_pos.mpr hb_ne) hM₀
  have hf_fs : IsFiniteShiftUHP f :=
    isFiniteShiftUHP_of_linearizer_linear_im_bound hf_par hσ_diff hσ_maps hσ_I hσ_abel hc_pos hY₀
      hlow
  exact (isFiniteShiftDiscAt_iff_isFiniteShiftUHP hτ hg_diff hg_maps).mpr hf_fs

/-- Upper half-plane Pommerenke sufficiency criterion: if `f` is parabolic at `∞` with positive
hyperbolic step and its Cayley conjugate `uhpToDiscConj τ f` belongs to `C_A^2(τ)` (in particular
`‖τ‖ = 1`), then `f` has finite shift at `∞`. -/
theorem IsPositiveHyperbolicStepUHP.isFiniteShiftUHP_of_isAngularClassAt_two_uhpToDiscConj
    {f : ℂ → ℂ} (hf_phs : IsPositiveHyperbolicStepUHP f) {τ : ℂ}
    (hca2 : IsAngularClassAt 2 (uhpToDiscConj τ f) τ) : IsFiniteShiftUHP f := by
  have hτ : ‖τ‖ = 1 := (isAngularClassAt_two_iff.mp hca2).1
  obtain ⟨hf_par, _⟩ := isPositiveHyperbolicStepUHP_iff.mp hf_phs
  have hf_diff := hf_par.1.1
  have hf_maps := hf_par.1.2.1
  have hg_phs : IsPositiveHyperbolicStepDiscAt (uhpToDiscConj τ f) τ :=
    (isPositiveHyperbolicStepUHP_iff_isPositiveHyperbolicStepDiscAt hτ hf_diff hf_maps).mp hf_phs
  exact (isFiniteShiftUHP_iff_isFiniteShiftDiscAt hτ hf_diff hf_maps).mpr
    (hg_phs.isFiniteShiftDiscAt_of_isAngularClassAt_two hca2)

/-- First-moment sufficiency criterion for parabolic maps on `ℍ`: if `f` is parabolic at `∞`
with positive hyperbolic step and finite first-moment Herglotz measure
`Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)`, then `f` has finite shift at `∞`. -/
theorem IsParabolicAtInf.isFiniteShiftUHP_of_isPositiveHyperbolicStepUHP_of_integrable_abs
    {f : ℂ → ℂ} (hf : IsParabolicAtInf f) (hf_phs : IsPositiveHyperbolicStepUHP f)
    (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) : IsFiniteShiftUHP f :=
  hf_phs.isFiniteShiftUHP_of_isAngularClassAt_two_uhpToDiscConj
    (hf.isAngularClassAt_two_uhpToDiscConj hmom norm_one).1

/-- Concrete finite-shift disc example: for any nonzero `β : ℝ` and unimodular `τ : ℂ`
(`‖τ‖ = 1`), the Cayley conjugate `uhpToDiscConj τ (fun z ↦ z + (β : ℂ))` has finite shift at
`τ`. -/
theorem isFiniteShiftDiscAt_uhpToDiscConj_add_real {β : ℝ} (hβ : β ≠ 0) {τ : ℂ}
    (hτ : ‖τ‖ = 1) :
    IsFiniteShiftDiscAt (uhpToDiscConj τ (fun z : ℂ ↦ z + (β : ℂ))) τ := by
  have hca2 := (isAngularClassAt_two_uhpToDiscConj_add_real hβ hτ).1
  have hp := (isParabolicAtInf_add_real hβ).1
  have hphs := (isPositiveHyperbolicStepUHP_iff_isPositiveHyperbolicStepDiscAt hτ
    hp.1.1 hp.1.2.1).mp (isPositiveHyperbolicStepUHP_add_real hβ)
  exact hphs.isFiniteShiftDiscAt_of_isAngularClassAt_two hca2

end Complex
