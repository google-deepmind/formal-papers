module

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Gaussian Scale-Mixture Strict Positivity, Regularity, Asymptotics, and Radial Laplacians

Domain-agnostic Gaussian scale-mixture strict positive definiteness and analytic, $C^2$,
far-field decay, and 2D radial-Laplacian properties for Gaussian, Generalized Inverse
Multiquadric (GIMQ), and general Matérn radial basis functions:

1. **General Gaussian scale-mixture criterion (`Matrix`)**:
   `Matrix.IsStrictlyPosDefKernel.of_gaussianScaleMixture` upgrades any symmetric kernel
   represented as $\alpha \int_0^\infty w(t) G_{s(t)}(x, z)\,\mathrm{d}t$ with continuous
   integrable positive weight $w > 0$ and continuous positive scale $s > 0$ on $(0, \infty)$ to a
   strictly positive-definite kernel on any real inner-product space.
2. **Gaussian profile (`RadialBasis`)**: analyticity on $\mathbb{R}$, $C^2$ regularity,
   exponential decay at $\infty$, exact 2D radial-Laplacian formula, and its limits at $0^+$
   ($-4$) and $+\infty$ ($0$).
3. **Generalized Inverse Multiquadric (`RadialBasis`)**: exact Gamma scale-mixture
   representation for $\alpha < 0$, unconditional strict positive definiteness of
   `RadialBasis.unnormalizedMultiquadricKernel`, real analyticity and $C^2$ regularity for
   $c \ne 0$, decay at $+\infty$ for $\alpha < 0$, exact 2D radial-Laplacian identity, and its
   limits at $0^+$ and $+\infty$.
4. **General Matérn RBF (`Real`)**: unconditional strict positive definiteness of
   `Real.maternProfile` and `Real.maternCorrelation` for $\nu > 0$, real analyticity on
   $(0, \infty)$, global $C^2(\mathbb{R})$ regularity for $\nu > 1$, decay at $+\infty$, and
   exact 2D radial-Laplacian integral representation with dominated-convergence limits at $0^+$
   and $+\infty$.

## Main declarations

* `Matrix.IsStrictlyPosDefKernel.of_gaussianScaleMixture`
* `RadialBasis.analyticOnNhd_exp_neg_sq`, `RadialBasis.contDiff_exp_neg_sq`,
  `RadialBasis.tendsto_exp_neg_sq_atTop`, `RadialBasis.radialLaplacian2D_exp_neg_sq`,
  `RadialBasis.tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero`,
  `RadialBasis.tendsto_radialLaplacian2D_exp_neg_sq_atTop`
* `RadialBasis.unnormalizedMultiquadric_eq_integral`,
  `RadialBasis.isStrictlyPosDefKernel_unnormalizedMultiquadricKernel`,
  `RadialBasis.analyticOnNhd_unnormalizedMultiquadric`,
  `RadialBasis.contDiff_unnormalizedMultiquadric`,
  `RadialBasis.tendsto_unnormalizedMultiquadric_atTop`,
  `RadialBasis.radialLaplacian2D_unnormalizedMultiquadric_eq`,
  `RadialBasis.tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero_of_ne_zero`,
  `RadialBasis.tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero`,
  `RadialBasis.tendsto_radialLaplacian2D_unnormalizedMultiquadric_one_nhdsGT_zero`,
  `RadialBasis.tendsto_radialLaplacian2D_unnormalizedMultiquadric_atTop`
* `Real.isStrictlyPosDefKernel_maternProfile`, `Real.maternCorrelation_eq_maternProfile`,
  `Real.isStrictlyPosDefKernel_maternCorrelation`, `Real.analyticOnNhd_besselK_Ioi`,
  `Real.analyticOnNhd_maternProfile_Ioi`, `Real.analyticOnNhd_maternCorrelation_Ioi`,
  `Real.hasDerivAt_deriv_maternProfile`, `Real.contDiff_maternProfile`,
  `Real.contDiff_maternCorrelation`, `Real.tendsto_maternProfile_atTop_nhds_zero`,
  `Real.tendsto_maternCorrelation_atTop`, `Real.radialLaplacian2D_maternProfile_eq_integral`,
  `Real.tendsto_radialLaplacian2D_maternProfile_nhdsGT_zero`,
  `Real.tendsto_radialLaplacian2D_maternProfile_atTop`,
  `Real.tendsto_radialLaplacian2D_maternCorrelation_nhdsGT_zero`,
  `Real.tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero`,
  `Real.tendsto_radialLaplacian2D_maternCorrelation_atTop`

## References

* Alvise Sommariva, Marco Vianello, *Unisolvence of unsymmetric random Kansa collocation by
  Gaussians and other analytic RBF vanishing at infinity*, arXiv:2405.18550 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real

/-! ### 1. General Gaussian Scale-Mixture Strict Positive Definiteness -/

namespace Matrix.IsStrictlyPosDefKernel

/-- **General Gaussian scale-mixture strict positive definiteness**: if a symmetric kernel
`K : V → V → ℝ` on a real inner-product space admits a representation
`K x z = α * ∫ t in Ioi 0, w t * RadialBasis.gaussianKernel (s t) x z` with `0 < α`,
continuous integrable strictly positive weight `w > 0` on `(0, ∞)`, and continuous strictly
positive scale `s > 0` on `(0, ∞)`, then `K` is strictly positive definite. -/
theorem of_gaussianScaleMixture
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : V → V → ℝ} (hsymm : ∀ x z, K x z = K z x)
    {α : ℝ} (hα : 0 < α) {w s : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ioi 0)) (hw_int : IntegrableOn w (Ioi 0))
    (hw_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < w t)
    (hs_cont : ContinuousOn s (Ioi 0)) (hs_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < s t)
    (hrep : ∀ x z : V,
      K x z = α * ∫ t in Ioi (0 : ℝ), w t * RadialBasis.gaussianKernel (s t) x z) :
    Matrix.IsStrictlyPosDefKernel K := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨hsymm, fun N x hx c hc ↦ ?_⟩
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    c j * c k * (w t * RadialBasis.gaussianKernel (s t) (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_eq : (fun t : ℝ ↦ RadialBasis.gaussianKernel (s t) (x j) (x k)) =
        fun t : ℝ ↦ Real.exp (-s t * ‖x j - x k‖ ^ 2) := by
      ext t
      exact RadialBasis.gaussianKernel_def (s t) (x j) (x k)
    have hgk_cont : ContinuousOn
        (fun t : ℝ ↦ RadialBasis.gaussianKernel (s t) (x j) (x k)) (Ioi 0) := by
      rw [hgk_eq]
      exact Real.continuous_exp.comp_continuousOn ((hs_cont.neg).mul continuousOn_const)
    refine (hw_int.const_mul |c j * c k|).mono'
      ((continuousOn_const.mul (hw_cont.mul hgk_cont)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hwt : 0 ≤ w t := (hw_pos t ht).le
    have hst : 0 ≤ s t := (hs_pos t ht).le
    have hgk_le : RadialBasis.gaussianKernel (s t) (x j) (x k) ≤ 1 := by
      rw [RadialBasis.gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x j - x k‖])
    have hgk_nn : 0 ≤ RadialBasis.gaussianKernel (s t) (x j) (x k) := by
      rw [RadialBasis.gaussianKernel_def]
      exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, show |g j k t| =
        |c j * c k| * (w t * RadialBasis.gaussianKernel (s t) (x j) (x k)) by
      simp only [g, abs_mul, abs_of_nonneg hwt, abs_of_nonneg hgk_nn]]
    calc |c j * c k| * (w t * RadialBasis.gaussianKernel (s t) (x j) (x k))
        ≤ |c j * c k| * (w t * 1) := by gcongr
      _ = |c j * c k| * w t := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, c j * c k * K (x j) (x k)) = α * ∫ t in Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, c j * c k * K (x j) (x k)
        = ∑ j, ∑ k, α * ∫ t in Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrep (x j) (x k), show g j k = fun t ↦ (c j * c k) *
              (w t * RadialBasis.gaussianKernel (s t) (x j) (x k)) from rfl,
              integral_const_mul]
            ring
      _ = α * ∑ j, ∑ k, ∫ t in Ioi (0 : ℝ), g j k t := by simp_rw [← Finset.mul_sum]
      _ = α * ∑ j, ∫ t in Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = α * ∫ t in Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]
  refine mul_pos hα ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t ht ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := V) (hs_pos t ht))).2 N x hx c hc
    rw [show F t = w t * ∑ j, ∑ k, c j * c k * RadialBasis.gaussianKernel (s t) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (hw_pos t ht) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

end Matrix.IsStrictlyPosDefKernel

/-! ### 2. Gaussian Radial Profile: Regularity, Decay, and Radial Laplacian -/

namespace RadialBasis

private lemma hasDerivAt_exp_neg_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).fun_neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

/-- Real analyticity of the unit Gaussian profile `r ↦ Real.exp (-r ^ 2)` on all of `ℝ`. -/
theorem analyticOnNhd_exp_neg_sq :
    AnalyticOnNhd ℝ (fun r : ℝ ↦ Real.exp (-r ^ 2)) Set.univ := by
  intro r _
  exact ((analyticAt_id.pow 2).neg).rexp'

/-- Global $C^2$ regularity of the unit Gaussian profile `r ↦ Real.exp (-r ^ 2)`. -/
theorem contDiff_exp_neg_sq : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-r ^ 2)) := by
  fun_prop

/-- Far-field decay of the unit Gaussian profile `r ↦ Real.exp (-r ^ 2)` as `r → ∞`. -/
theorem tendsto_exp_neg_sq_atTop :
    Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))

/-- Exact 2D radial Laplacian of the unit Gaussian profile at any `r ≠ 0`:
`f''(r) + f'(r) / r = 4 * Real.exp (-r ^ 2) * (r ^ 2 - 1)`. -/
theorem radialLaplacian2D_exp_neg_sq {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ Real.exp (-t ^ 2))) r +
        deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) r / r =
      4 * Real.exp (-r ^ 2) * (r ^ 2 - 1) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) = fun t : ℝ ↦ -2 * t * Real.exp (-t ^ 2) :=
    funext fun t ↦ (hasDerivAt_exp_neg_sq t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-t ^ 2))
      ((-2 + 4 * r ^ 2) * Real.exp (-r ^ 2)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
    exact (hlin.mul (hasDerivAt_exp_neg_sq r)).congr_deriv (by ring)
  rw [hd1, hd2.deriv]
  field_simp [hr]
  ring

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of the unit Gaussian profile: `-4`. -/
theorem tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ Real.exp (-t ^ 2))) r +
          deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) r / r)
      (𝓝[>] 0) (𝓝 (-4)) := by
  have hlim : Tendsto (fun r : ℝ ↦ 4 * Real.exp (-r ^ 2) * (r ^ 2 - 1)) (𝓝[>] 0) (𝓝 (-4)) := by
    have hc : Continuous (fun r : ℝ ↦ 4 * Real.exp (-r ^ 2) * (r ^ 2 - 1)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (radialLaplacian2D_exp_neg_sq hr.ne').symm

/-- Far-field limit `r → ∞` of the 2D radial Laplacian of the unit Gaussian profile: `0`. -/
theorem tendsto_radialLaplacian2D_exp_neg_sq_atTop :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ Real.exp (-t ^ 2))) r +
          deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) r / r)
      atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp hu
  have hlim : Tendsto (fun r : ℝ ↦ 4 * Real.exp (-r ^ 2) * (r ^ 2 - 1)) atTop (𝓝 0) := by
    have hrew : (fun r : ℝ ↦ 4 * Real.exp (-r ^ 2) * (r ^ 2 - 1)) =
        fun r : ℝ ↦ 4 * (r ^ 2 * Real.exp (-r ^ 2)) - 4 * Real.exp (-r ^ 2) := by
      ext r
      ring
    rw [hrew]
    simpa using (hterm1.const_mul 4).sub (tendsto_exp_neg_sq_atTop.const_mul 4)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (radialLaplacian2D_exp_neg_sq hr.ne').symm

/-! ### 3. Generalized Inverse Multiquadrics: Subordination, Regularity, and Radial Laplacian -/

/-- **Gaussian scale-mixture integral representation of `RadialBasis.unnormalizedMultiquadric`**:
for `α < 0`, `c ≠ 0`, and `r : ℝ`,
`(c ^ 2 + r ^ 2) ^ (α / 2) = (Γ(-α / 2))⁻¹ * ∫ t in Ioi 0, (t ^ (-α / 2 - 1) * exp (-c ^ 2 * t)) *
exp (-t * r ^ 2)`. -/
theorem unnormalizedMultiquadric_eq_integral {α c : ℝ} (hα : α < 0) (hc : c ≠ 0) (r : ℝ) :
    unnormalizedMultiquadric α c r =
      (Real.Gamma (-α / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t ^ (-α / 2 - 1) * Real.exp (-c ^ 2 * t)) * Real.exp (-t * r ^ 2) := by
  set s : ℝ := -α / 2
  have hs : 0 < s := by
    dsimp [s]
    linarith
  set k : ℝ := c ^ 2 + r ^ 2
  have hk : 0 < k := by positivity
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (s - 1)
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi g 0 hk
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hs] at hsub
  have hcongr : ∫ t in Ioi (0 : ℝ), g (k * t) =
      k ^ (s - 1) *
        ∫ t in Ioi (0 : ℝ), (t ^ (s - 1) * Real.exp (-c ^ 2 * t)) * Real.exp (-t * r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g]
    rw [Real.mul_rpow hk.le ht.le]
    have hexp : Real.exp (-(k * t)) = Real.exp (-c ^ 2 * t) * Real.exp (-t * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [k]
      ring
    rw [hexp]
    ring
  rw [hcongr] at hsub
  have hgamma_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hkpow_ne : k ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  have hint_val :
      ∫ t in Ioi (0 : ℝ), (t ^ (s - 1) * Real.exp (-c ^ 2 * t)) * Real.exp (-t * r ^ 2) =
        k ^ (-s) * Real.Gamma s := by
    have hk_eq : (k ^ (s - 1))⁻¹ * (k⁻¹ * Real.Gamma s) = k ^ (-s) * Real.Gamma s := by
      have h1 : (k ^ (s - 1))⁻¹ * k⁻¹ = k ^ (-s) := by
        rw [← Real.rpow_neg_one k, ← Real.rpow_neg hk.le, ← Real.rpow_add hk]
        congr 1
        ring
      linear_combination Real.Gamma s * h1
    calc ∫ t in Ioi (0 : ℝ), (t ^ (s - 1) * Real.exp (-c ^ 2 * t)) * Real.exp (-t * r ^ 2)
        = (k ^ (s - 1))⁻¹ *
            (k ^ (s - 1) *
              ∫ t in Ioi (0 : ℝ),
                (t ^ (s - 1) * Real.exp (-c ^ 2 * t)) * Real.exp (-t * r ^ 2)) := by
          rw [inv_mul_cancel_left₀ hkpow_ne]
      _ = (k ^ (s - 1))⁻¹ * (k⁻¹ * Real.Gamma s) := by rw [hsub]
      _ = k ^ (-s) * Real.Gamma s := hk_eq
  have h_half_eq : α / 2 = -s := by
    dsimp [s]
    ring
  rw [unnormalizedMultiquadric_def, h_half_eq,
    show c ^ 2 + r ^ 2 = k from rfl, hint_val]
  field_simp [hgamma_ne]

/-- **Unconditional strict positive definiteness of generalized inverse multiquadric kernels**:
for `α < 0` and `c ≠ 0`, `unnormalizedMultiquadricKernel α c` is strictly positive definite on
every real inner-product space `V`. -/
theorem isStrictlyPosDefKernel_unnormalizedMultiquadricKernel
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α c : ℝ} (hα : α < 0) (hc : c ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (unnormalizedMultiquadricKernel α c (E := V)) := by
  set s : ℝ := -α / 2
  have hs : 0 < s := by
    dsimp [s]
    linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let w : ℝ → ℝ := fun t ↦ t ^ (s - 1) * Real.exp (-c ^ 2 * t)
  have hw_cont : ContinuousOn w (Ioi 0) := by
    intro t (ht : 0 < t)
    have hpow := continuousAt_id.rpow_const (p := s - 1) (Or.inl ht.ne')
    have hexp : ContinuousAt (fun u : ℝ ↦ Real.exp (-c ^ 2 * u)) t := by fun_prop
    exact (hpow.mul hexp).continuousWithinAt
  have hw_int : IntegrableOn w (Ioi 0) := by
    have hgam := Real.GammaIntegral_convergent hs
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 hc2).mpr (by simpa using hgam)
    have hcongr : IntegrableOn (fun t : ℝ ↦ (c ^ 2) ^ (s - 1) * w t) (Ioi 0) :=
      hcomp.congr_fun (fun t (ht : 0 < t) ↦ by
        dsimp only [w]
        rw [Real.mul_rpow hc2.le ht.le]
        ring_nf) measurableSet_Ioi
    exact IntegrableOn.congr_fun (hcongr.const_mul ((c ^ 2) ^ (s - 1))⁻¹)
      (fun t _ ↦ inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hc2 (s - 1)).ne' _)
      measurableSet_Ioi
  refine Matrix.IsStrictlyPosDefKernel.of_gaussianScaleMixture
    (unnormalizedMultiquadricKernel_symm α c) (inv_pos.mpr (Real.Gamma_pos_of_pos hs))
    hw_cont hw_int (fun t (ht : 0 < t) ↦ mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
    continuousOn_id (fun _ ht ↦ ht) fun x z ↦ ?_
  rw [unnormalizedMultiquadricKernel_def, unnormalizedMultiquadric_eq_integral hα hc ‖x - z‖]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_)
  rw [gaussianKernel_def]
  rfl

/-- Real analyticity of `unnormalizedMultiquadric α c` on all of `ℝ` whenever `c ≠ 0`. -/
theorem analyticOnNhd_unnormalizedMultiquadric (α : ℝ) {c : ℝ} (hc : c ≠ 0) :
    AnalyticOnNhd ℝ (unnormalizedMultiquadric α c) Set.univ := by
  rw [show unnormalizedMultiquadric α c = fun r : ℝ ↦ (c ^ 2 + r ^ 2) ^ (α / 2) from
    funext (unnormalizedMultiquadric_def α c)]
  intro r _
  have hbase : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ 2 + z ^ 2) (r : ℂ) :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hcast : ∀ x : ℝ, (c : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((c ^ 2 + x ^ 2 : ℝ) : ℂ) := fun x ↦ by
    push_cast
    ring
  have hslit : (c : ℂ) ^ 2 + (r : ℂ) ^ 2 ∈ Complex.slitPlane := by
    rw [hcast r]
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have hre : AnalyticAt ℝ (fun x : ℝ ↦ (((c : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ ((α / 2 : ℝ) : ℂ)).re) r :=
    (hbase.cpow analyticAt_const hslit).re_ofReal
  refine hre.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hcast x, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]

/-- Global $C^2$ regularity of `unnormalizedMultiquadric α c` whenever `c ≠ 0`. -/
theorem contDiff_unnormalizedMultiquadric (α : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ContDiff ℝ 2 (unnormalizedMultiquadric α c) :=
  (analyticOnNhd_unnormalizedMultiquadric α hc).contDiff.of_le (by exact_mod_cast le_top)

/-- Far-field decay of `unnormalizedMultiquadric α c` as `r → ∞` for `α < 0`. -/
theorem tendsto_unnormalizedMultiquadric_atTop {α : ℝ} (hα : α < 0) (c : ℝ) :
    Tendsto (unnormalizedMultiquadric α c) atTop (𝓝 0) := by
  have hfun : unnormalizedMultiquadric α c = fun r : ℝ ↦ (c ^ 2 + r ^ 2) ^ (-(-α / 2)) := by
    ext r
    rw [unnormalizedMultiquadric_def]
    congr 2
    ring
  rw [hfun]
  have hpow : Tendsto (fun r : ℝ ↦ c ^ 2 + r ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  exact (tendsto_rpow_neg_atTop (by linarith : 0 < -α / 2)).comp hpow

private lemma hasDerivAt_sq_add_rpow (p c r : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c ^ 2 + t ^ 2) ^ p) (2 * p * r * (c ^ 2 + r ^ 2) ^ (p - 1)) r := by
  have hpos : 0 < c ^ 2 + r ^ 2 := by positivity
  have hbase : HasDerivAt (fun t : ℝ ↦ c ^ 2 + t ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_add (c ^ 2)).congr_deriv (by ring)
  exact (hbase.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)

/-- Exact 2D radial Laplacian of `unnormalizedMultiquadric (2 * β) c` at `r ≠ 0` when `c ≠ 0`:
`f''(r) + f'(r) / r = 4 * β * (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + β * r ^ 2)`. -/
theorem radialLaplacian2D_unnormalizedMultiquadric_eq (β : ℝ) {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    deriv (deriv (unnormalizedMultiquadric (2 * β) c)) r +
        deriv (unnormalizedMultiquadric (2 * β) c) r / r =
      4 * β * (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + β * r ^ 2) := by
  have hfun : unnormalizedMultiquadric (2 * β) c = fun t : ℝ ↦ (c ^ 2 + t ^ 2) ^ β := by
    ext t
    rw [unnormalizedMultiquadric_def, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hfun]
  have hd1 : deriv (fun t : ℝ ↦ (c ^ 2 + t ^ 2) ^ β) =
      fun t : ℝ ↦ 2 * β * t * (c ^ 2 + t ^ 2) ^ (β - 1) :=
    funext fun t ↦ (hasDerivAt_sq_add_rpow β c t hc).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * β * t * (c ^ 2 + t ^ 2) ^ (β - 1))
      (2 * β * (c ^ 2 + r ^ 2) ^ (β - 1) +
        4 * β * (β - 1) * r ^ 2 * (c ^ 2 + r ^ 2) ^ (β - 2)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * β * t) (2 * β) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * β)
    refine (hlin.mul (hasDerivAt_sq_add_rpow (β - 1) c r hc)).congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring]
    ring
  rw [hd1, hd2.deriv]
  dsimp only
  have hpos : 0 < c ^ 2 + r ^ 2 := by positivity
  have hpow : (c ^ 2 + r ^ 2) ^ (β - 1) = (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + r ^ 2) := by
    conv_lhs => rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow]
  field_simp [hr]
  ring

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of `unnormalizedMultiquadric (2 * β) c`
for any `c ≠ 0`: `4 * β * (c ^ 2) ^ (β - 1)`. -/
theorem tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero_of_ne_zero
    (β : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (unnormalizedMultiquadric (2 * β) c)) r +
          deriv (unnormalizedMultiquadric (2 * β) c) r / r)
      (𝓝[>] 0) (𝓝 (4 * β * (c ^ 2) ^ (β - 1))) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hcont : ContinuousAt
      (fun r : ℝ ↦ 4 * β * (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + β * r ^ 2)) 0 := by
    have h1 : ContinuousAt (fun r : ℝ ↦ c ^ 2 + r ^ 2) 0 := by fun_prop
    have hpow : ContinuousAt (fun r : ℝ ↦ (c ^ 2 + r ^ 2) ^ (β - 2)) 0 :=
      h1.rpow_const (Or.inl (by simpa using hc2.ne'))
    exact (continuousAt_const.mul hpow).mul (by fun_prop)
  have hval : 4 * β * (c ^ 2 + (0 : ℝ) ^ 2) ^ (β - 2) * (c ^ 2 + β * (0 : ℝ) ^ 2) =
      4 * β * (c ^ 2) ^ (β - 1) := by
    have hpow : (c ^ 2) ^ (β - 2) * c ^ 2 = (c ^ 2) ^ (β - 1) := by
      conv_rhs => rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add hc2, Real.rpow_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
    rw [mul_assoc, hpow]
  have hlim : Tendsto
      (fun r : ℝ ↦ 4 * β * (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + β * r ^ 2))
      (𝓝[>] 0) (𝓝 (4 * β * (c ^ 2) ^ (β - 1))) :=
    (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (radialLaplacian2D_unnormalizedMultiquadric_eq β hc hr.ne').symm

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of `unnormalizedMultiquadric (2 * β) c`
for `0 < c`: `4 * β * c ^ (2 * (β - 1))`. -/
theorem tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero
    (β : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (unnormalizedMultiquadric (2 * β) c)) r +
          deriv (unnormalizedMultiquadric (2 * β) c) r / r)
      (𝓝[>] 0) (𝓝 (4 * β * c ^ (2 * (β - 1)))) := by
  have h := tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero_of_ne_zero β hc.ne'
  have hpow_c : (c ^ 2) ^ (β - 1) = c ^ (2 * (β - 1)) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
    push_cast
    ring
  rwa [hpow_c] at h

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of `unnormalizedMultiquadric (2 * β) 1`:
`4 * β`. -/
theorem tendsto_radialLaplacian2D_unnormalizedMultiquadric_one_nhdsGT_zero (β : ℝ) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (unnormalizedMultiquadric (2 * β) 1)) r +
          deriv (unnormalizedMultiquadric (2 * β) 1) r / r)
      (𝓝[>] 0) (𝓝 (4 * β)) := by
  simpa using tendsto_radialLaplacian2D_unnormalizedMultiquadric_nhdsGT_zero β zero_lt_one

/-- Far-field limit `r → ∞` of the 2D radial Laplacian of `unnormalizedMultiquadric (2 * β) c`
for `β < 0` and `c ≠ 0`: `0`. -/
theorem tendsto_radialLaplacian2D_unnormalizedMultiquadric_atTop
    {β : ℝ} (hβ : β < 0) {c : ℝ} (hc : c ≠ 0) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (unnormalizedMultiquadric (2 * β) c)) r +
          deriv (unnormalizedMultiquadric (2 * β) c) r / r)
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun r : ℝ ↦ c ^ 2 + r ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  have ht1 : Tendsto (fun r : ℝ ↦ (c ^ 2 + r ^ 2) ^ (-(2 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hbase
  have ht2 : Tendsto (fun r : ℝ ↦ (c ^ 2 + r ^ 2) ^ (-(1 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hbase
  have hlim : Tendsto
      (fun r : ℝ ↦
        4 * β * ((1 - β) * c ^ 2 * (c ^ 2 + r ^ 2) ^ (-(2 - β)) +
          β * (c ^ 2 + r ^ 2) ^ (-(1 - β))))
      atTop (𝓝 0) := by
    simpa using ((ht1.const_mul ((1 - β) * c ^ 2)).add (ht2.const_mul β)).const_mul (4 * β)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [radialLaplacian2D_unnormalizedMultiquadric_eq β hc hr.ne']
  have hpos : 0 < c ^ 2 + r ^ 2 := by positivity
  have hpow : (c ^ 2 + r ^ 2) ^ (β - 2) * (c ^ 2 + r ^ 2) = (c ^ 2 + r ^ 2) ^ (β - 1) := by
    conv_rhs => rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [show -(2 - β) = β - 2 by ring, show -(1 - β) = β - 1 by ring, ← hpow]
  ring

end RadialBasis

/-! ### 4. General Matérn RBF: Strict Positive Definiteness, Regularity, and Radial Laplacian -/

namespace Real

/-- **Unconditional strict positive definiteness of `Real.maternProfile`**: for every `ν > 0`,
`(x, y) ↦ maternProfile ν ‖x - y‖` is strictly positive definite on every real inner-product
space `V`. -/
theorem isStrictlyPosDefKernel_maternProfile
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : ℝ} (hν : 0 < ν) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ maternProfile ν ‖x - y‖) := by
  have hw_cont : ContinuousOn (maternMixingDensity ν) (Ioi 0) := by
    have hfun : EqOn (maternMixingDensity ν)
        (fun a : ℝ ↦ (ν / 2) ^ ν / Gamma ν * a ^ (-ν - 1) * exp (-(ν / 2) / a)) (Ioi 0) :=
      fun _ ha ↦ maternMixingDensity_of_pos hν ha
    refine ContinuousOn.congr ?_ hfun
    intro a (ha : 0 < a)
    exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ha.ne'))).mul
      (continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id ha.ne'))).continuousWithinAt
  refine Matrix.IsStrictlyPosDefKernel.of_gaussianScaleMixture
    (fun x z ↦ by rw [norm_sub_rev]) one_pos hw_cont (integrableOn_maternMixingDensity_Ioi ν)
    (fun _ ha ↦ maternMixingDensity_pos hν ha) continuousOn_id (fun _ ha ↦ ha) fun x z ↦ ?_
  rw [maternProfile_eq_integral_exp_mul_maternMixingDensity hν ‖x - z‖, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [RadialBasis.gaussianKernel_def, mul_comm]
  rfl

/-- Rescaling identity connecting `Real.maternCorrelation` on `ℝ` and `Real.maternProfile`
for `0 < ν` and `0 < a`. -/
theorem maternCorrelation_eq_maternProfile {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (r : ℝ) :
    maternCorrelation ν a r = maternProfile ν (a * r / √(2 * ν)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [maternCorrelation_zero, mul_zero, zero_div, maternProfile_zero]
  · have hsqrt : 0 < √(2 * ν) := sqrt_pos.mpr (by positivity)
    have hs : a * r / √(2 * ν) ≠ 0 := div_ne_zero (mul_ne_zero ha.ne' hr) hsqrt.ne'
    rw [maternCorrelation_of_ne_zero ν a hr, maternProfile_of_ne_zero ν hs]
    have harg : √(2 * ν) * |a * r / √(2 * ν)| = a * ‖r‖ := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hsqrt, Real.norm_eq_abs]
      field_simp [hsqrt.ne']
    rw [harg]

/-- **Unconditional strict positive definiteness of `Real.maternCorrelation`**: for `0 < ν` and
`0 < a`, `(x, y) ↦ maternCorrelation ν a (x - y)` is strictly positive definite on every real
inner-product space `V`. -/
theorem isStrictlyPosDefKernel_maternCorrelation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ maternCorrelation ν a (x - y)) := by
  let c : ℝ := a / √(2 * ν)
  have hc : 0 < c := div_pos ha (sqrt_pos.mpr (by positivity))
  have hinj : Function.Injective (fun x : V ↦ c • x) := smul_right_injective V hc.ne'
  have heq : (fun x y : V ↦ maternCorrelation ν a (x - y)) =
      fun x y : V ↦ maternProfile ν ‖c • x - c • y‖ := by
    ext x y
    have hnorm : ‖c • x - c • y‖ = a * ‖x - y‖ / √(2 * ν) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      dsimp [c]
      ring
    have hcorr : maternCorrelation ν a (x - y) = maternCorrelation ν a (‖x - y‖ : ℝ) := by
      rw [maternCorrelation_def ν a (x - y), maternCorrelation_def ν a (‖x - y‖ : ℝ),
        Real.norm_of_nonneg (norm_nonneg _)]
    rw [hcorr, maternCorrelation_eq_maternProfile hν ha ‖x - y‖, hnorm]
  rw [heq]
  exact (isStrictlyPosDefKernel_maternProfile (V := V) hν).comp_injective hinj

/-- Real analyticity of `Real.besselK ν` on `(0, ∞)`. -/
theorem analyticOnNhd_besselK_Ioi (ν : ℝ) : AnalyticOnNhd ℝ (besselK ν) (Ioi 0) := by
  have hsub : Complex.ofReal '' Ioi (0 : ℝ) ⊆ {z : ℂ | 0 < z.re} := by
    rintro z ⟨x, hx, rfl⟩
    simpa using hx
  have hre := ((Complex.analyticOnNhd_besselK ν).mono hsub).re_ofReal
  intro x hx
  refine (hre x hx).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Complex.besselK_ofReal, Complex.ofReal_re]

/-- Real analyticity of `Real.maternProfile ν` on `(0, ∞)` for `0 < ν`. -/
theorem analyticOnNhd_maternProfile_Ioi {ν : ℝ} (hν : 0 < ν) :
    AnalyticOnNhd ℝ (maternProfile ν) (Ioi 0) := by
  intro r (hr : 0 < r)
  set c : ℝ := √(2 * ν)
  have hc : 0 < c := sqrt_pos.mpr (by positivity)
  have hcr : 0 < c * r := mul_pos hc hr
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z) (r : ℂ) :=
    analyticAt_const.mul analyticAt_id
  have hslit : (c : ℂ) * (r : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_mem_slitPlane.mpr hcr
  have hrpow : AnalyticAt ℝ (fun t : ℝ ↦ (c * t) ^ ν) r := by
    have hre : AnalyticAt ℝ (fun t : ℝ ↦ (((c : ℂ) * (t : ℂ)) ^ (ν : ℂ)).re) r :=
      (hlin.cpow (analyticAt_const (v := (ν : ℂ))) hslit).re_ofReal
    refine hre.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    have hct : 0 < c * t := mul_pos hc ht
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cpow hct.le, Complex.ofReal_re]
  have hK : AnalyticAt ℝ (fun t : ℝ ↦ besselK ν (c * t)) r :=
    (analyticOnNhd_besselK_Ioi ν (c * r) hcr).comp (analyticAt_const.mul analyticAt_id)
  have hprod : AnalyticAt ℝ
      (fun t : ℝ ↦ (2 ^ (1 - ν) / Gamma ν) * (c * t) ^ ν * besselK ν (c * t)) r :=
    (analyticAt_const.mul hrpow).mul hK
  refine hprod.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
  rw [maternProfile_of_ne_zero ν ht.ne', abs_of_pos ht]

/-- Real analyticity of `r ↦ Real.maternCorrelation ν a r` on `(0, ∞)` for `0 < ν` and `0 < a`. -/
theorem analyticOnNhd_maternCorrelation_Ioi {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    AnalyticOnNhd ℝ (fun r : ℝ ↦ maternCorrelation ν a r) (Ioi 0) := by
  have heq : (fun r : ℝ ↦ maternCorrelation ν a r) =
      fun r : ℝ ↦ maternProfile ν (a * r / √(2 * ν)) :=
    funext (maternCorrelation_eq_maternProfile hν ha)
  rw [heq]
  intro r (hr : 0 < r)
  have hpos : 0 < a * r / √(2 * ν) := div_pos (mul_pos ha hr) (sqrt_pos.mpr (by positivity))
  have hf : AnalyticAt ℝ (fun t : ℝ ↦ a * t / √(2 * ν)) r :=
    (analyticAt_const.mul analyticAt_id).div analyticAt_const (sqrt_pos.mpr (by positivity)).ne'
  exact (analyticOnNhd_maternProfile_Ioi hν _ hpos).comp
    (f := fun t : ℝ ↦ a * t / √(2 * ν)) hf

private lemma mul_exp_neg_le_one {x : ℝ} : x * exp (-x) ≤ 1 := by
  calc x * exp (-x) ≤ exp x * exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private lemma abs_two_mul_sub_one_mul_exp_neg_le_three {x : ℝ} (hx : 0 ≤ x) :
    |2 * x - 1| * exp (-x) ≤ 3 := by
  have htri : |2 * x - 1| ≤ 2 * x + 1 := by
    simpa [abs_of_nonneg hx] using abs_sub (2 * x) 1
  nlinarith [mul_exp_neg_le_one (x := x), exp_pos (-x),
    exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma abs_sub_one_mul_exp_neg_le_two {x : ℝ} (hx : 0 ≤ x) :
    |x - 1| * exp (-x) ≤ 2 := by
  have htri : |x - 1| ≤ x + 1 := by
    simpa [abs_of_nonneg hx] using abs_sub x 1
  nlinarith [mul_exp_neg_le_one (x := x), exp_pos (-x),
    exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma norm_second_deriv_maternIntegrand_pt {a : ℝ} (ha : 0 < a) (ν s : ℝ) :
    ‖2 * a * (2 * a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a‖ ≤
      6 * (a ^ (1 : ℝ) * maternMixingDensity ν a) := by
  have hmn : 0 ≤ maternMixingDensity ν a := maternMixingDensity_nonneg ν a
  rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos ha),
    abs_of_pos (exp_pos _), abs_of_nonneg hmn, rpow_one]
  have hbd := abs_two_mul_sub_one_mul_exp_neg_le_three (mul_nonneg ha.le (sq_nonneg s))
  rw [show 2 * a * s ^ 2 - 1 = 2 * (a * s ^ 2) - 1 by ring, neg_mul]
  calc 2 * a * |2 * (a * s ^ 2) - 1| * exp (-(a * s ^ 2)) * maternMixingDensity ν a
      = (2 * a * maternMixingDensity ν a) *
          (|2 * (a * s ^ 2) - 1| * exp (-(a * s ^ 2))) := by ring
    _ ≤ (2 * a * maternMixingDensity ν a) * 3 := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 6 * (a * maternMixingDensity ν a) := by ring

private lemma norm_second_deriv_maternIntegrand_le (ν s : ℝ) :
    ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖2 * a * (2 * a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a‖ ≤
        6 * (a ^ (1 : ℝ) * maternMixingDensity ν a) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
  exact norm_second_deriv_maternIntegrand_pt ha ν s

private lemma integrableOn_second_deriv_maternIntegrand {ν : ℝ} (hν : 1 < ν) (s : ℝ) :
    IntegrableOn
      (fun a : ℝ ↦ 2 * a * (2 * a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a)
      (Ioi 0) :=
  ((integrableOn_rpow_mul_maternMixingDensity_Ioi (by linarith) hν).const_mul 6).mono'
    ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
    (norm_second_deriv_maternIntegrand_le ν s)

/-- Second-derivative integral formula for `Real.maternProfile` when `1 < ν`. -/
theorem hasDerivAt_deriv_maternProfile {ν : ℝ} (hν : 1 < ν) (r : ℝ) :
    HasDerivAt (deriv (maternProfile ν))
      (∫ a in Ioi (0 : ℝ),
        2 * a * (2 * a * r ^ 2 - 1) * exp (-a * r ^ 2) * maternMixingDensity ν a) r := by
  have hν0 : 0 < ν := by linarith
  let F : ℝ → ℝ → ℝ := fun s a ↦ -2 * s * a * exp (-a * s ^ 2) * maternMixingDensity ν a
  let F' : ℝ → ℝ → ℝ :=
    fun s a ↦ 2 * a * (2 * a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a
  let bound : ℝ → ℝ := fun a ↦ 6 * (a ^ (1 : ℝ) * maternMixingDensity ν a)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν).const_mul 6
  have hderiv_eq : deriv (maternProfile ν) = fun s : ℝ ↦ ∫ a in Ioi (0 : ℝ), F s a := by
    ext s
    rw [(hasDerivAt_maternProfile hν s).deriv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    dsimp only [F]
    ring
  have hFr_int : IntegrableOn (F r) (Ioi 0) := by
    refine ((integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν).const_mul (2 * |r|)).mono'
      ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have hmn : 0 ≤ maternMixingDensity ν a := maternMixingDensity_nonneg ν a
    dsimp only [F]
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos ha,
      abs_of_pos (exp_pos _), abs_of_nonneg hmn, rpow_one]
    have hexp : exp (-a * r ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    nlinarith [mul_nonneg (abs_nonneg r) (mul_nonneg ha.le hmn)]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball r 1) (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun s ↦
      (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
    hFr_int
    ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
    ?_ hb_int ?_).2
  · rwa [hderiv_eq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a) s _
    exact norm_second_deriv_maternIntegrand_pt ha ν s
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _ s _
    dsimp only [F, F']
    have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u * a) (-2 * a) s := by
      have hfun_u : (fun u : ℝ ↦ -2 * u * a) = fun u : ℝ ↦ (-2 * a) * u := by
        ext u
        ring
      rw [hfun_u]
      simpa using (hasDerivAt_id s).const_mul (-2 * a)
    have hexp : HasDerivAt (fun u : ℝ ↦ exp (-a * u ^ 2)) (-2 * s * a * exp (-a * s ^ 2)) s := by
      have hp : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-2 * s * a) s := by
        simpa using ((hasDerivAt_pow 2 s).const_mul (-a)).congr_deriv (by ring)
      exact hp.exp.congr_deriv (by ring)
    exact ((hlin.mul hexp).mul_const (maternMixingDensity ν a)).congr_deriv (by ring)

/-- Global $C^2$ regularity of `Real.maternProfile ν` on `ℝ` for `1 < ν`. -/
theorem contDiff_maternProfile {ν : ℝ} (hν : 1 < ν) : ContDiff ℝ 2 (maternProfile ν) := by
  have hν0 : 0 < ν := by linarith
  have hdiff1 : Differentiable ℝ (maternProfile ν) := fun r ↦
    (hasDerivAt_maternProfile hν r).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (maternProfile ν)) := fun r ↦
    (hasDerivAt_deriv_maternProfile hν r).differentiableAt
  have hcont2 : Continuous (deriv (deriv (maternProfile ν))) := by
    have heq : deriv (deriv (maternProfile ν)) = fun r : ℝ ↦ ∫ a in Ioi (0 : ℝ),
        2 * a * (2 * a * r ^ 2 - 1) * exp (-a * r ^ 2) * maternMixingDensity ν a :=
      funext fun r ↦ (hasDerivAt_deriv_maternProfile hν r).deriv
    rw [heq]
    refine continuous_of_dominated
        (bound := fun a : ℝ ↦ 6 * (a ^ (1 : ℝ) * maternMixingDensity ν a)) ?_
        (fun r ↦ norm_second_deriv_maternIntegrand_le ν r)
        ((integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν).const_mul 6) ?_
    · intro r
      exact (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
      fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff1, by simp, contDiff_one_iff_deriv.mpr ⟨hdiff2, hcont2⟩⟩

/-- Global $C^2$ regularity of `r ↦ Real.maternCorrelation ν a r` on `ℝ` for `1 < ν` and `0 < a`. -/
theorem contDiff_maternCorrelation {ν a : ℝ} (hν : 1 < ν) (ha : 0 < a) :
    ContDiff ℝ 2 (fun r : ℝ ↦ maternCorrelation ν a r) := by
  have hν0 : 0 < ν := by linarith
  rw [show (fun r : ℝ ↦ maternCorrelation ν a r) = fun r : ℝ ↦ maternProfile ν (a * r / √(2 * ν))
    from funext (maternCorrelation_eq_maternProfile hν0 ha)]
  exact (contDiff_maternProfile hν).comp ((contDiff_const.mul contDiff_id).div_const _)

/-- Far-field decay `r → ∞` of `Real.maternProfile ν r` for `0 < ν`. -/
theorem tendsto_maternProfile_atTop_nhds_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (maternProfile ν) atTop (𝓝 0) := by
  have heq : maternProfile ν =
      fun r : ℝ ↦ ∫ a in Ioi (0 : ℝ), exp (-a * r ^ 2) * maternMixingDensity ν a :=
    funext (maternProfile_eq_integral_exp_mul_maternMixingDensity hν)
  rw [heq]
  have hdct : Tendsto
      (fun r : ℝ ↦ ∫ a in Ioi (0 : ℝ), exp (-a * r ^ 2) * maternMixingDensity ν a)
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (maternMixingDensity ν)
      (Eventually.of_forall fun r ↦
        (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ?_) (integrableOn_maternMixingDensity_Ioi ν) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
      have hmn : 0 ≤ maternMixingDensity ν a := maternMixingDensity_nonneg ν a
      rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hmn]
      exact mul_le_of_le_one_left hmn (exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
      have hu : Tendsto (fun r : ℝ ↦ a * r ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
      have hexp : Tendsto (fun r : ℝ ↦ exp (-a * r ^ 2)) atTop (𝓝 0) :=
        (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).congr fun r ↦ by
          dsimp only [Function.comp_def]
          rw [neg_mul]
      simpa using hexp.mul_const (maternMixingDensity ν a)
  simpa using hdct

/-- Far-field decay `r → ∞` of `Real.maternCorrelation ν a r` for `0 < ν` and `0 < a`. -/
theorem tendsto_maternCorrelation_atTop {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ maternCorrelation ν a r) atTop (𝓝 0) := by
  have hmap : Tendsto (fun r : ℝ ↦ a * r / √(2 * ν)) atTop atTop := by
    have hc : 0 < a / √(2 * ν) := div_pos ha (sqrt_pos.mpr (by positivity))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using tendsto_id.const_mul_atTop hc
  have hlim := (tendsto_maternProfile_atTop_nhds_zero hν).comp hmap
  refine hlim.congr fun r ↦ ?_
  exact (maternCorrelation_eq_maternProfile hν ha r).symm

/-- Exact Gaussian scale-mixture integral representation of the 2D radial Laplacian of
`Real.maternProfile ν` for `1 < ν` and `s ≠ 0`:
`M_ν''(s) + M_ν'(s) / s = 4 * ∫ a in Ioi 0, a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * μ_ν(a)`. -/
theorem radialLaplacian2D_maternProfile_eq_integral {ν s : ℝ} (hν : 1 < ν) (hs : s ≠ 0) :
    deriv (deriv (maternProfile ν)) s + deriv (maternProfile ν) s / s =
      4 * ∫ a in Ioi (0 : ℝ), a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a := by
  have hν0 : 0 < ν := by linarith
  have hb : IntegrableOn (fun a : ℝ ↦ a ^ (1 : ℝ) * maternMixingDensity ν a) (Ioi 0) :=
    integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν
  have hi1 := integrableOn_second_deriv_maternIntegrand hν s
  have hi2 : IntegrableOn
      (fun a : ℝ ↦ -2 * a * exp (-a * s ^ 2) * maternMixingDensity ν a) (Ioi 0) := by
    refine (hb.const_mul 2).mono'
      ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have hmn : 0 ≤ maternMixingDensity ν a := maternMixingDensity_nonneg ν a
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos ha,
      abs_of_pos (exp_pos _), abs_of_nonneg hmn, rpow_one]
    have hexp : exp (-a * s ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    nlinarith [mul_nonneg ha.le hmn]
  rw [(hasDerivAt_deriv_maternProfile hν s).deriv, (hasDerivAt_maternProfile hν s).deriv]
  have hdiv : (-2 * s * ∫ a in Ioi (0 : ℝ), a * exp (-a * s ^ 2) * maternMixingDensity ν a) / s =
      ∫ a in Ioi (0 : ℝ), -2 * a * exp (-a * s ^ 2) * maternMixingDensity ν a := by
    rw [show (-2 * s * ∫ a in Ioi (0 : ℝ), a * exp (-a * s ^ 2) * maternMixingDensity ν a) / s =
        (-2 : ℝ) * ∫ a in Ioi (0 : ℝ), a * exp (-a * s ^ 2) * maternMixingDensity ν a by
      field_simp [hs], ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
  rw [hdiv, ← integral_add hi1 hi2, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring

private lemma matern_radialLaplacian2D_dominated_bound {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun a : ℝ ↦ 2 * (a ^ (1 : ℝ) * maternMixingDensity ν a)) (Ioi 0) ∧
      (∀ s : ℝ, ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a‖ ≤
          2 * (a ^ (1 : ℝ) * maternMixingDensity ν a)) := by
  refine ⟨(integrableOn_rpow_mul_maternMixingDensity_Ioi (by linarith) hν).const_mul 2, fun s ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
  have hmn : 0 ≤ maternMixingDensity ν a := maternMixingDensity_nonneg ν a
  rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (exp_pos _),
    abs_of_nonneg hmn, rpow_one]
  have hbd := abs_sub_one_mul_exp_neg_le_two (mul_nonneg ha.le (sq_nonneg s))
  rw [neg_mul]
  nlinarith [mul_nonneg ha.le hmn]

/-- Origin limit `s → 0⁺` of the 2D radial Laplacian of `Real.maternProfile ν` for `1 < ν`:
`-2 * ν / (ν - 1)`. -/
theorem tendsto_radialLaplacian2D_maternProfile_nhdsGT_zero {ν : ℝ} (hν : 1 < ν) :
    Tendsto
      (fun s : ℝ ↦ deriv (deriv (maternProfile ν)) s + deriv (maternProfile ν) s / s)
      (𝓝[>] 0) (𝓝 (-2 * ν / (ν - 1))) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hb_int, hbd⟩ := matern_radialLaplacian2D_dominated_bound hν
  have hdct : Tendsto
      (fun s : ℝ ↦ ∫ a in Ioi (0 : ℝ),
        a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a)
      (𝓝[>] 0)
      (𝓝 (∫ a in Ioi (0 : ℝ), -(a ^ (1 : ℝ) * maternMixingDensity ν a))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a : ℝ ↦ 2 * (a ^ (1 : ℝ) * maternMixingDensity ν a))
      (Eventually.of_forall fun s ↦
        (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
      (Eventually.of_forall hbd) hb_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
    have hc : Continuous (fun s : ℝ ↦
        a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a) := by fun_prop
    simpa [rpow_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmom : ∫ a in Ioi (0 : ℝ), -(a ^ (1 : ℝ) * maternMixingDensity ν a) =
      -(ν / (2 * (ν - 1))) := by
    rw [integral_neg, integral_rpow_mul_maternMixingDensity_Ioi hν0 hν, rpow_one]
    have hgam : Gamma ν = (ν - 1) * Gamma (ν - 1) := by
      simpa [sub_add_cancel] using Gamma_add_one (s := ν - 1) (by linarith)
    have hgp : Gamma (ν - 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [hgam]
    field_simp [hgp, (show ν - 1 ≠ 0 by linarith)]
  have hlim : Tendsto
      (fun s : ℝ ↦ 4 * ∫ a in Ioi (0 : ℝ),
        a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a)
      (𝓝[>] 0) (𝓝 (-2 * ν / (ν - 1))) := by
    have h4 := hdct.const_mul 4
    have h4_eq : 4 * -(ν / (2 * (ν - 1))) = -2 * ν / (ν - 1) := by
      field_simp [(show ν - 1 ≠ 0 by linarith)]
      ring
    rw [hmom, h4_eq] at h4
    exact h4
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (radialLaplacian2D_maternProfile_eq_integral hν hs.ne').symm

/-- Far-field limit `s → ∞` of the 2D radial Laplacian of `Real.maternProfile ν` for `1 < ν`:
`0`. -/
theorem tendsto_radialLaplacian2D_maternProfile_atTop {ν : ℝ} (hν : 1 < ν) :
    Tendsto
      (fun s : ℝ ↦ deriv (deriv (maternProfile ν)) s + deriv (maternProfile ν) s / s)
      atTop (𝓝 0) := by
  obtain ⟨hb_int, hbd⟩ := matern_radialLaplacian2D_dominated_bound hν
  have hdct : Tendsto
      (fun s : ℝ ↦ ∫ a in Ioi (0 : ℝ),
        a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a)
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a : ℝ ↦ 2 * (a ^ (1 : ℝ) * maternMixingDensity ν a))
      (Eventually.of_forall fun s ↦
        (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
      (Eventually.of_forall hbd) hb_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    have hu : Tendsto (fun s : ℝ ↦ a * s ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
    have ht1 : Tendsto (fun s : ℝ ↦ (a * s ^ 2) * exp (-(a * s ^ 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp hu
    have ht2 : Tendsto (fun s : ℝ ↦ exp (-(a * s ^ 2))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    have hpt : Tendsto
        (fun s : ℝ ↦
          (a * maternMixingDensity ν a) *
            ((a * s ^ 2) * exp (-(a * s ^ 2)) - exp (-(a * s ^ 2))))
        atTop (𝓝 0) := by
      simpa using (ht1.sub ht2).const_mul (a * maternMixingDensity ν a)
    refine hpt.congr fun s ↦ ?_
    rw [neg_mul]
    ring
  simp only [integral_zero] at hdct
  have hlim : Tendsto
      (fun s : ℝ ↦ 4 * ∫ a in Ioi (0 : ℝ),
        a * (a * s ^ 2 - 1) * exp (-a * s ^ 2) * maternMixingDensity ν a)
      atTop (𝓝 0) := by
    simpa using hdct.const_mul 4
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (radialLaplacian2D_maternProfile_eq_integral hν hs.ne').symm

private lemma radialLaplacian2D_maternCorrelation_eq
    {ν a r : ℝ} (hν : 1 < ν) (ha : 0 < a) (hr : r ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ maternCorrelation ν a t)) r +
        deriv (fun t : ℝ ↦ maternCorrelation ν a t) r / r =
      (a ^ 2 / (2 * ν)) *
        (deriv (deriv (maternProfile ν)) (a * r / √(2 * ν)) +
          deriv (maternProfile ν) (a * r / √(2 * ν)) / (a * r / √(2 * ν))) := by
  have hν0 : 0 < ν := by linarith
  let c : ℝ := a / √(2 * ν)
  have hfun : (fun t : ℝ ↦ maternCorrelation ν a t) = fun t : ℝ ↦ maternProfile ν (c * t) := by
    ext t
    rw [maternCorrelation_eq_maternProfile hν0 ha t]
    dsimp [c]
    ring_nf
  have hd1 : deriv (fun t : ℝ ↦ maternProfile ν (c * t)) =
      fun t : ℝ ↦ c * deriv (maternProfile ν) (c * t) := by
    ext t
    have hdm := hasDerivAt_maternProfile hν (c * t)
    rw [← hdm.deriv] at hdm
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (hdm.comp t hlin).deriv.trans (mul_comm _ _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ c * deriv (maternProfile ν) (c * t))
      (c ^ 2 * deriv (deriv (maternProfile ν)) (c * r)) r := by
    have hdm2 := hasDerivAt_deriv_maternProfile hν (c * r)
    rw [← hdm2.deriv] at hdm2
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c r := by
      simpa using (hasDerivAt_id r).const_mul c
    exact ((hdm2.comp r hlin).const_mul c).congr_deriv (by ring)
  rw [hfun, hd1, hd2.deriv]
  dsimp only
  have hsqrt : √(2 * ν) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hc2 : c ^ 2 = a ^ 2 / (2 * ν) := by
    dsimp [c]
    rw [div_pow, sq_sqrt (by positivity)]
  have hcr_eq : c * r = a * r / √(2 * ν) := by
    dsimp [c]
    ring
  rw [hcr_eq, hc2]
  have hcr : a * r / √(2 * ν) ≠ 0 := div_ne_zero (mul_ne_zero ha.ne' hr) hsqrt
  dsimp [c]
  field_simp [hr, hcr, hsqrt]
  rw [mul_add, ← mul_assoc √(2 * ν) √(2 * ν), Real.mul_self_sqrt (by positivity)]
  ring

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of `r ↦ Real.maternCorrelation ν a r` for
`1 < ν` and `0 < a`: `a ^ 2 / (1 - ν)`. -/
theorem tendsto_radialLaplacian2D_maternCorrelation_nhdsGT_zero
    {ν a : ℝ} (hν : 1 < ν) (ha : 0 < a) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ maternCorrelation ν a t)) r +
          deriv (fun t : ℝ ↦ maternCorrelation ν a t) r / r)
      (𝓝[>] 0) (𝓝 (a ^ 2 / (1 - ν))) := by
  have hmap : Tendsto (fun r : ℝ ↦ a * r / √(2 * ν)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun r : ℝ ↦ a * r / √(2 * ν)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_pos (mul_pos ha hr) (sqrt_pos.mpr (by positivity))
  have hlim := ((tendsto_radialLaplacian2D_maternProfile_nhdsGT_zero hν).comp hmap).const_mul
    (a ^ 2 / (2 * ν))
  have hval : a ^ 2 / (2 * ν) * (-2 * ν / (ν - 1)) = a ^ 2 / (1 - ν) := by
    field_simp [(by linarith : ν ≠ 0), (by linarith : ν - 1 ≠ 0), (by linarith : 1 - ν ≠ 0)]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (radialLaplacian2D_maternCorrelation_eq hν ha hr.ne').symm

/-- Origin limit `r → 0⁺` of the 2D radial Laplacian of `r ↦ Real.maternCorrelation ν 1 r` for
`1 < ν`: `1 / (1 - ν)`. -/
theorem tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero {ν : ℝ} (hν : 1 < ν) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ maternCorrelation ν 1 t)) r +
          deriv (fun t : ℝ ↦ maternCorrelation ν 1 t) r / r)
      (𝓝[>] 0) (𝓝 (1 / (1 - ν))) := by
  simpa using tendsto_radialLaplacian2D_maternCorrelation_nhdsGT_zero hν zero_lt_one

/-- Far-field limit `r → ∞` of the 2D radial Laplacian of `r ↦ Real.maternCorrelation ν a r` for
`1 < ν` and `0 < a`: `0`. -/
theorem tendsto_radialLaplacian2D_maternCorrelation_atTop
    {ν a : ℝ} (hν : 1 < ν) (ha : 0 < a) :
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ maternCorrelation ν a t)) r +
          deriv (fun t : ℝ ↦ maternCorrelation ν a t) r / r)
      atTop (𝓝 0) := by
  have hmap : Tendsto (fun r : ℝ ↦ a * r / √(2 * ν)) atTop atTop := by
    have hsqrt : 0 < a / √(2 * ν) := div_pos ha (sqrt_pos.mpr (by positivity))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      tendsto_id.const_mul_atTop hsqrt
  have hlim : Tendsto
      (fun r : ℝ ↦
        (a ^ 2 / (2 * ν)) *
          (deriv (deriv (maternProfile ν)) (a * r / √(2 * ν)) +
            deriv (maternProfile ν) (a * r / √(2 * ν)) / (a * r / √(2 * ν))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_radialLaplacian2D_maternProfile_atTop hν).comp hmap).const_mul
      (a ^ 2 / (2 * ν))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (radialLaplacian2D_maternCorrelation_eq hν ha hr.ne').symm

end Real

end
