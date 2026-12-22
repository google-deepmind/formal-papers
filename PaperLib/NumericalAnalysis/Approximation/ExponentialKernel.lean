module

public import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Real Gaussian and Exponential Radial Kernel Positivity

This module establishes positive semidefiniteness of the real Gaussian radial kernel
$(a, b) \mapsto \exp(-c \|a - b\|^2)$ and the real exponential (Laplace / Mat\'ern-$1/2$) radial
kernel $(a, b) \mapsto \exp(-c \|a - b\|)$ for every $c \ge 0$ on an arbitrary real inner-product
space $V$, together with strict positive definiteness after adding any positive diagonal nugget
$\delta I$ ($\delta > 0$).

1. **Real Gaussian kernel (`Matrix`)**: obtained by taking real parts of
   `TauCeti.posSemidef_cexp_neg_mul_sq_norm`.
2. **Cauchy--Schlömilch / Gaussian--Laplace subordination (`MeasureTheory`)**: the improper
   integral identity
   $$\int_0^\infty e^{-t^2 - a^2 / t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{2} e^{-2a}
     \qquad (a \ge 0)$$
   proved via the involution $t \mapsto a / t$ and the half-line fundamental theorem of calculus,
   yielding the scale-mixture representation
   $$e^{-c r} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-t^2} e^{-(c^2 / (4 t^2)) r^2}\,\mathrm{d}t
   \qquad (c, r \ge 0).$$
3. **Real exponential kernel (`Matrix`)**: positive semidefiniteness of
   $(a, b) \mapsto \exp(-c \|a - b\|)$ via commuting finite sums with the subordination integral.
4. **Diagonal-nugget strict positive definiteness and witnesses (`Matrix`)**: adding $\delta I$
   ($\delta > 0$) to any positive-semidefinite matrix yields a strictly positive-definite matrix,
   with specializations to the Gaussian and exponential kernel matrices and positive/negative
   witnesses separating positive semidefiniteness from strict positive definiteness and testing
   parameter sharpness ($c < 0$).

## Main declarations

* `Matrix.posSemidef_rexp_neg_mul_sq_norm`, `Matrix.posSemidef_rexp_neg_mul_sq_norm_comp`,
  `Matrix.posSemidef_rexp_neg_sq_norm`: real Gaussian kernel positive semidefiniteness.
* `MeasureTheory.integral_Ioi_exp_neg_sq_sub_div_sq`,
  `MeasureTheory.rexp_neg_mul_eq_integral`: Cauchy--Schlömilch and Gaussian--Laplace
  subordination integral identities.
* `Matrix.posSemidef_rexp_neg_mul_norm`, `Matrix.posSemidef_rexp_neg_mul_norm_comp`,
  `Matrix.posSemidef_rexp_neg_norm`: real exponential kernel positive semidefiniteness.
* `Matrix.posDef_add_smul_one_of_posSemidef`,
  `Matrix.posDef_rexp_neg_mul_sq_norm_add_smul_one`,
  `Matrix.posDef_rexp_neg_mul_norm_add_smul_one`: diagonal-nugget strict positive definiteness.
* Positive and negative kernel witnesses on `ℝ` and general nontrivial normed spaces.

## References

* Jonghyeon Lee, Boumediene Hamzi, Boya Hou, Houman Owhadi, Gabriele Santin, et al., *Kernel
  Methods for the Approximation of the Eigenfunctions of the Koopman Operator*, arXiv:2412.16588
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ComplexOrder

/-! ### 1. Real Gaussian Kernel Positive Semidefiniteness -/

namespace Matrix

section RealGaussian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Positive semidefiniteness of the real Gaussian kernel**: for every `c ≥ 0`, the kernel
`(a, b) ↦ Real.exp (-(c * ‖a - b‖ ^ 2))` is positive semidefinite on any real inner-product space
`V`. -/
theorem posSemidef_rexp_neg_mul_sq_norm {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef fun a b : V ↦ Real.exp (-(c * ‖a - b‖ ^ 2)) := by
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp only [star_trivial, norm_sub_rev]
  · let y : V →₀ ℂ := x.mapRange Complex.ofReal Complex.ofReal_zero
    have hC := (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := V) hc).2 y
    have hre : 0 ≤ Complex.re (y.sum fun i yi ↦ y.sum fun j yj ↦
        star yi * Complex.exp (-(c * ‖i - j‖ ^ 2 : ℝ)) * yj) :=
      (Complex.nonneg_iff.mp hC).1
    have hsum :
        (y.sum fun i yi ↦ y.sum fun j yj ↦
          star yi * Complex.exp (-(c * ‖i - j‖ ^ 2 : ℝ)) * yj) =
          ((x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * Real.exp (-(c * ‖i - j‖ ^ 2)) * xj : ℝ) : ℂ) := by
      dsimp only [y]
      rw [Finsupp.sum_mapRange_index (by intro i; simp)]
      have hinner : ∀ (i : V) (xi : ℝ),
          ((Finsupp.mapRange Complex.ofReal Complex.ofReal_zero x).sum fun j yj ↦
            star (xi : ℂ) * Complex.exp (-(c * ‖i - j‖ ^ 2 : ℝ)) * yj) =
            ((x.sum fun j xj ↦
              star xi * Real.exp (-(c * ‖i - j‖ ^ 2)) * xj : ℝ) : ℂ) := by
        intro i xi
        rw [Finsupp.sum_mapRange_index (by intro j; simp)]
        simp only [Finsupp.sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, Complex.conj_ofReal, star_trivial, Complex.ofReal_exp,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      simp_rw [hinner]
      simp only [Finsupp.sum, Complex.ofReal_sum]
    rw [hsum, Complex.ofReal_re] at hre
    exact hre

/-- **Finite-point specialization of real Gaussian kernel PSD**: for any family `p : ι → V` and
`c ≥ 0`, the Gram matrix `(i, j) ↦ Real.exp (-(c * ‖p i - p j‖ ^ 2))` is positive
semidefinite. -/
theorem posSemidef_rexp_neg_mul_sq_norm_comp {ι : Type*} (p : ι → V) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef fun i j : ι ↦ Real.exp (-(c * ‖p i - p j‖ ^ 2)) :=
  (posSemidef_rexp_neg_mul_sq_norm (V := V) hc).submatrix p

/-- **Positive semidefiniteness of the unscaled real Gaussian kernel**
`(a, b) ↦ Real.exp (-(‖a - b‖ ^ 2))` on any real inner-product space `V`. -/
theorem posSemidef_rexp_neg_sq_norm :
    Matrix.PosSemidef fun a b : V ↦ Real.exp (-(‖a - b‖ ^ 2)) := by
  simpa only [one_mul] using posSemidef_rexp_neg_mul_sq_norm (V := V) zero_le_one

end RealGaussian

end Matrix

/-! ### 2. Cauchy--Schlömilch and Gaussian--Laplace Subordination Integral -/

namespace MeasureTheory

/-- Auxiliary half-line symmetry `∫ t in Ioi 0, (a / t ^ 2) * h t = ∫ t in Ioi 0, h t` for
`h t = Real.exp (-(t - a / t) ^ 2)` and `0 < a`. -/
private theorem integral_Ioi_div_sq_mul_exp_neg_sub_sq {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), (a / t ^ 2) * Real.exp (-(t - a / t) ^ 2) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t - a / t) ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ a / t
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-a / t ^ 2) (Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hinv := (hasDerivAt_inv ht0).const_mul a
    have heq : (fun x : ℝ ↦ a * x⁻¹) = f := by ext x; simp [f, div_eq_mul_inv]
    rw [heq] at hinv
    convert hinv.hasDerivWithinAt using 1
    ring
  have hf_inj : InjOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    simp only [f] at hxy
    field_simp at hxy
    exact hxy.symm
  have hf_img : f '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos ha ht
    · intro hy
      refine ⟨a / y, div_pos ha hy, ?_⟩
      field_simp
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun t ↦ Real.exp (-(t - a / t) ^ 2))
  rw [hf_img] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have habs : |-a / t ^ 2| = a / t ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos (sq_pos_of_pos ht)]
  have harg : (f t - a / f t) ^ 2 = (t - a / t) ^ 2 := by
    have : f t - a / f t = -(t - a / t) := by
      simp only [f]
      field_simp
      ring
    rw [this, neg_sq]
  rw [smul_eq_mul, habs, harg]

/-- **Cauchy--Schlömilch integral identity**: for every `a ≥ 0`,
`∫ t in Ioi 0, Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) = (Real.sqrt Real.pi / 2) * Real.exp (-2 * a)`. -/
theorem integral_Ioi_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * a) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa [div_one] using integral_gaussian_Ioi 1
  · let h : ℝ → ℝ := fun t ↦ Real.exp (-(t - a / t) ^ 2)
    have hfactor : ∀ t ∈ Ioi (0 : ℝ),
        Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) = Real.exp (-2 * a) * h t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfactor, integral_const_mul]
    suffices hI : ∫ t in Ioi (0 : ℝ), h t = Real.sqrt Real.pi / 2 by
      rw [hI, mul_comm]
    -- Evaluate `∫ t in Ioi 0, (1 + a / t ^ 2) * h t = √π` via FTC on `(0, ∞)`.
    let Φ : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, Real.exp (-x ^ 2)
    have hgauss_all : Integrable fun x : ℝ ↦ Real.exp (-x ^ 2) := by
      simpa using integrable_exp_neg_mul_sq one_pos
    have hΦ_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Ioi 0) :=
      hgauss_all.integrableOn
    have hΦ_int_Iic : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Iic 0) :=
      hgauss_all.integrableOn
    have hΦ_top : Tendsto Φ atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
      have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hΦ_int tendsto_id
      have hval : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
        simpa [div_one] using integral_gaussian_Ioi 1
      simpa [Φ, hval] using h1
    have hΦ_bot : Tendsto Φ atBot (𝓝 (-(Real.sqrt Real.pi / 2))) := by
      have h1 := (intervalIntegral_tendsto_integral_Iic (0 : ℝ) hΦ_int_Iic tendsto_id).neg
      have heq : (fun u : ℝ ↦ -(∫ x in id u..0, Real.exp (-x ^ 2))) = Φ := by
        ext u
        simp only [id_eq, Φ]
        rw [intervalIntegral.integral_symm u 0]
      have hval : ∫ x in Iic (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
        have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2))
        simp only [neg_zero, neg_sq] at hcomp
        rw [← hcomp]
        simpa [div_one] using integral_gaussian_Ioi 1
      rw [heq, hval] at h1
      exact h1
    have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (Real.exp (-u ^ 2)) u := by
      intro u
      have hcont : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2) := by fun_prop
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
    let u : ℝ → ℝ := fun t ↦ t - a / t
    have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (1 + a / t ^ 2) t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hinv := (hasDerivAt_inv ht0).const_mul a
      have hu' := (hasDerivAt_id t).sub hinv
      convert hu' using 1
      · ext x; simp [u, div_eq_mul_inv]
      · ring
    have hu_top : Tendsto u atTop atTop := by
      have h0 : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [u, sub_eq_add_neg] using tendsto_id.atTop_add h0.neg
    have hu_zero : Tendsto u (𝓝[>] 0) atBot := by
      have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hdiv : Tendsto (fun t : ℝ ↦ a / t) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using hinv.const_mul_atTop ha_pos
      have hneg : Tendsto (fun t : ℝ ↦ -(a / t)) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp hdiv
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
        continuousAt_id.continuousWithinAt
      simpa [u, sub_eq_add_neg] using hid.add_atBot hneg
    let G : ℝ → ℝ := Function.update (fun t ↦ Φ (u t)) 0 (-(Real.sqrt Real.pi / 2))
    have hG_cont : ContinuousWithinAt G (Ici 0) 0 := by
      rw [continuousWithinAt_update_same, Ici_sdiff_left]
      exact hΦ_bot.comp hu_zero
    have hG_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G ((1 + a / t ^ 2) * h t) t := by
      intro t ht
      have hcomp := (hΦ_deriv (u t)).comp t (hu_deriv t ht)
      have hev : (fun s ↦ Φ (u s)) =ᶠ[𝓝 t] G := by
        filter_upwards [eventually_ne_nhds (ne_of_gt ht)] with s hs
        exact (Function.update_of_ne hs (-(Real.sqrt Real.pi / 2)) (fun s ↦ Φ (u s))).symm
      refine hcomp.congr_of_eventuallyEq hev.symm |> fun hd ↦ ?_
      convert hd using 1
      simp only [h, u, mul_comm]
    have hG_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + a / t ^ 2) * h t := by
      intro t ht
      positivity
    have hG_top : Tendsto G atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
      refine (hΦ_top.comp hu_top).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with t ht
      exact (Function.update_of_ne ht (-(Real.sqrt Real.pi / 2)) (fun s ↦ Φ (u s))).symm
    have hsum_int : IntegrableOn (fun t : ℝ ↦ (1 + a / t ^ 2) * h t) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg hG_cont hG_deriv hG_nonneg hG_top
    have hsum_eq :
        ∫ t in Ioi (0 : ℝ), (1 + a / t ^ 2) * h t = Real.sqrt Real.pi := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg hG_cont hG_deriv hG_nonneg hG_top]
      simp only [G, Function.update_self]
      ring
    have hh_contAt : ∀ t ∈ Ioi (0 : ℝ), ContinuousAt h t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      exact Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.sub (continuousAt_const.div continuousAt_id ht0)).pow 2).neg
    have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun t ht ↦ (hh_contAt t ht).continuousWithinAt)
        measurableSet_Ioi
    have hh_int : IntegrableOn h (Ioi 0) := by
      refine hsum_int.mono' hh_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 ≤ h t := (Real.exp_pos _).le
      have h1 : 1 ≤ 1 + a / t ^ 2 := by
        have : 0 ≤ a / t ^ 2 := by positivity
        linarith
      rw [Real.norm_of_nonneg hpos]
      exact le_mul_of_one_le_left hpos h1
    have hdiv_meas :
        AEStronglyMeasurable (fun t ↦ (a / t ^ 2) * h t) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hc1 : ContinuousAt (fun s : ℝ ↦ a / s ^ 2) t :=
        continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)
      exact (hc1.mul (hh_contAt t ht)).continuousWithinAt
    have hdiv_int : IntegrableOn (fun t ↦ (a / t ^ 2) * h t) (Ioi 0) := by
      refine hsum_int.mono' hdiv_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos1 : 0 ≤ (a / t ^ 2) * h t := by positivity
      rw [Real.norm_of_nonneg hpos1]
      have hle : a / t ^ 2 ≤ 1 + a / t ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hadd : ∫ t in Ioi (0 : ℝ), (1 + a / t ^ 2) * h t =
        (∫ t in Ioi (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), (a / t ^ 2) * h t := by
      have : (fun t ↦ (1 + a / t ^ 2) * h t) = (fun t ↦ h t + (a / t ^ 2) * h t) := by
        ext t; ring
      rw [this, integral_add hh_int hdiv_int]
    rw [hadd, integral_Ioi_div_sq_mul_exp_neg_sub_sq ha_pos] at hsum_eq
    linarith

/-- **Gaussian--Laplace subordination representation**: for all `c ≥ 0` and `r ≥ 0`,
`Real.exp (-(c * r))` equals
`(2 / √π) * ∫ t in Ioi 0, Real.exp (-t ^ 2) * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * r ^ 2))`. -/
theorem rexp_neg_mul_eq_integral {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Real.exp (-(c * r)) =
      (2 / Real.sqrt Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * r ^ 2)) := by
  have ha : 0 ≤ c * r / 2 := by positivity
  have hI := integral_Ioi_exp_neg_sq_sub_div_sq ha
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2) * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * r ^ 2))) =
      fun t : ℝ ↦ Real.exp (-t ^ 2 - (c * r / 2) ^ 2 / t ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, hI]
  have harg : -2 * (c * r / 2) = -(c * r) := by ring
  rw [harg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end MeasureTheory

/-! ### 3. Real Exponential Kernel Positive Semidefiniteness -/

namespace Matrix

section RealExponential

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Positive semidefiniteness of the real exponential kernel**: for every `c ≥ 0`, the Laplace
(Mat\'ern-$1/2$) kernel `(a, b) ↦ Real.exp (-(c * ‖a - b‖))` is positive semidefinite on any real
inner-product space `V`. -/
theorem posSemidef_rexp_neg_mul_norm {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef fun a b : V ↦ Real.exp (-(c * ‖a - b‖)) := by
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp only [star_trivial, norm_sub_rev]
  · let g : V → V → ℝ → ℝ := fun i j t ↦
      x i * (Real.exp (-t ^ 2) * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2))) * x j
    have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
      simpa using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos
    have hg_int : ∀ i j : V, IntegrableOn (g i j) (Ioi 0) := by
      intro i j
      have hmeas : AEStronglyMeasurable (g i j) (volume.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt ht
        have hc1 : ContinuousAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) t := by fun_prop
        have hc2 : ContinuousAt (fun s : ℝ ↦
            Real.exp (-((c ^ 2 / (4 * s ^ 2)) * ‖i - j‖ ^ 2))) t := by
          refine Real.continuous_exp.continuousAt.comp
            (ContinuousAt.neg (ContinuousAt.mul ?_ continuousAt_const))
          exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
            (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht0))
        exact ((continuousAt_const.mul (hc1.mul hc2)).mul continuousAt_const).continuousWithinAt
      refine (hgauss.const_mul |x i * x j|).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hexp1 : 0 ≤ Real.exp (-t ^ 2) := (Real.exp_pos _).le
      have hexp2_le : Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hexp2_nonneg : 0 ≤ Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2)) :=
        (Real.exp_pos _).le
      rw [Real.norm_eq_abs]
      calc
        |g i j t| = |x i * x j| * (Real.exp (-t ^ 2) *
            Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2))) := by
          simp only [g, abs_mul]
          rw [abs_of_nonneg hexp1, abs_of_nonneg hexp2_nonneg]
          ring
        _ ≤ |x i * x j| * (Real.exp (-t ^ 2) * 1) := by gcongr
        _ = |x i * x j| * Real.exp (-t ^ 2) := by ring
    have hterm : ∀ i j : V,
        star (x i) * Real.exp (-(c * ‖i - j‖)) * x j =
          (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), g i j t := by
      intro i j
      rw [star_trivial, rexp_neg_mul_eq_integral hc (norm_nonneg (i - j))]
      have hconst : (fun t : ℝ ↦ g i j t) = fun t ↦ (x i * x j) *
          (Real.exp (-t ^ 2) * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2))) := by
        ext t; simp only [g]; ring
      rw [hconst, integral_const_mul]
      ring
    have hsum_eq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Real.exp (-(c * ‖i - j‖)) * xj) =
          (2 / Real.sqrt Real.pi) *
            ∫ t in Ioi (0 : ℝ), ∑ i ∈ x.support, ∑ j ∈ x.support, g i j t := by
      simp only [Finsupp.sum]
      calc
        ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * Real.exp (-(c * ‖i - j‖)) * x j
          = ∑ i ∈ x.support, ∑ j ∈ x.support,
              (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), g i j t := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
        _ = (2 / Real.sqrt Real.pi) *
              ∑ i ∈ x.support, ∑ j ∈ x.support, ∫ t in Ioi (0 : ℝ), g i j t := by
            simp_rw [← Finset.mul_sum]
        _ = (2 / Real.sqrt Real.pi) *
              ∑ i ∈ x.support, ∫ t in Ioi (0 : ℝ), ∑ j ∈ x.support, g i j t := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (integral_finsetSum x.support fun j _ ↦ hg_int i j).symm
        _ = (2 / Real.sqrt Real.pi) *
              ∫ t in Ioi (0 : ℝ), ∑ i ∈ x.support, ∑ j ∈ x.support, g i j t := by
            congr 1
            exact (integral_finsetSum x.support fun i _ ↦
              integrable_finsetSum x.support fun j _ ↦ hg_int i j).symm
    rw [hsum_eq]
    refine mul_nonneg (by positivity) (integral_nonneg fun t ↦ ?_)
    have hq := (posSemidef_rexp_neg_mul_sq_norm (V := V) (c := c ^ 2 / (4 * t ^ 2))
      (by positivity)).2 x
    have hfac : (∑ i ∈ x.support, ∑ j ∈ x.support, g i j t) =
        Real.exp (-t ^ 2) * (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * Real.exp (-((c ^ 2 / (4 * t ^ 2)) * ‖i - j‖ ^ 2)) * xj) := by
      simp only [Finsupp.sum, Finset.mul_sum, star_trivial, g]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac]
    exact mul_nonneg (Real.exp_pos _).le hq

/-- **Finite-point specialization of real exponential kernel PSD**: for any family `p : ι → V` and
`c ≥ 0`, the Gram matrix `(i, j) ↦ Real.exp (-(c * ‖p i - p j‖))` is positive semidefinite. -/
theorem posSemidef_rexp_neg_mul_norm_comp {ι : Type*} (p : ι → V) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef fun i j : ι ↦ Real.exp (-(c * ‖p i - p j‖)) :=
  (posSemidef_rexp_neg_mul_norm (V := V) hc).submatrix p

/-- **Positive semidefiniteness of the unscaled real exponential kernel**
`(a, b) ↦ Real.exp (-‖a - b‖)` on any real inner-product space `V`. -/
theorem posSemidef_rexp_neg_norm :
    Matrix.PosSemidef fun a b : V ↦ Real.exp (-‖a - b‖) := by
  simpa only [one_mul] using posSemidef_rexp_neg_mul_norm (V := V) zero_le_one

end RealExponential

/-! ### 4. Diagonal-Nugget Strict Positive Definiteness and Sharpness Witnesses -/

section DiagonalNugget

/-- Adding a positive scalar multiple `δ • 1` (`0 < δ`) of the identity matrix to any
positive-semidefinite matrix yields a strictly positive-definite matrix. -/
theorem posDef_add_smul_one_of_posSemidef {n R α : Type*}
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [AddLeftMono R]
    [CommSemiring α] [PartialOrder α] [StarRing α] [StarOrderedRing α] [Algebra α R]
    [StarModule α R] [PosSMulStrictMono α R] [DecidableEq n]
    {A : Matrix n n R} (hA : A.PosSemidef) {δ : α} (hδ : 0 < δ) :
    (A + δ • (1 : Matrix n n R)).PosDef :=
  Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hδ)

/-- **Nugget-regularized real Gaussian kernel matrix is strictly positive definite**: for any
`p : ι → V`, `c ≥ 0`, and `δ > 0`, `(K + δ • 1).PosDef` holds without requiring `p` to be
injective. -/
theorem posDef_rexp_neg_mul_sq_norm_add_smul_one {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]
    (p : ι → V) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ((Matrix.of fun i j : ι ↦ Real.exp (-(c * ‖p i - p j‖ ^ 2))) +
      δ • (1 : Matrix ι ι ℝ)).PosDef :=
  posDef_add_smul_one_of_posSemidef (posSemidef_rexp_neg_mul_sq_norm_comp p hc) hδ

/-- **Nugget-regularized real exponential kernel matrix is strictly positive definite**: for any
`p : ι → V`, `c ≥ 0`, and `δ > 0`, `(K + δ • 1).PosDef` holds without requiring `p` to be
injective. -/
theorem posDef_rexp_neg_mul_norm_add_smul_one {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]
    (p : ι → V) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ((Matrix.of fun i j : ι ↦ Real.exp (-(c * ‖p i - p j‖))) +
      δ • (1 : Matrix ι ι ℝ)).PosDef :=
  posDef_add_smul_one_of_posSemidef (posSemidef_rexp_neg_mul_norm_comp p hc) hδ

end DiagonalNugget

section Witnesses

/-- **Positive witness (coincident nodes with nugget)**: on `ℝ`, even when two nodes coincide
(`p = ![0, 0]`), adding a positive diagonal nugget (`δ = 1`) yields a strictly positive-definite
exponential kernel matrix. -/
theorem posDef_rexp_neg_norm_coincident_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 0
    ((Matrix.of fun i j : Fin 2 ↦ Real.exp (-‖p i - p j‖)) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  intro p
  simpa only [one_smul, one_mul] using
    posDef_rexp_neg_mul_norm_add_smul_one p (c := 1) (δ := 1) zero_le_one one_pos

/-- **Negative witness 1a (coincident nodes without nugget, Gaussian)**: whenever two distinct
indices map to the same point (`p i = p j`, `i ≠ j`), the unregularized Gaussian kernel matrix is
not strictly positive definite. -/
theorem not_posDef_rexp_neg_mul_sq_norm_of_eq {ι V : Type*} [NormedAddCommGroup V]
    (p : ι → V) {i j : ι} (hij : i ≠ j) (hp : p i = p j) (c : ℝ) :
    ¬ (Matrix.of fun a b : ι ↦ Real.exp (-(c * ‖p a - p b‖ ^ 2))).PosDef := by
  intro hpd
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hsub := hpd.submatrix hinj
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hv
  have hzero : star v ⬝ᵥ ((Matrix.of fun a b : ι ↦
      Real.exp (-(c * ‖p a - p b‖ ^ 2))).submatrix ![i, j] ![i, j]) *ᵥ v = 0 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hp]
  linarith

/-- **Negative witness 1b (coincident nodes without nugget, exponential)**: whenever two distinct
indices map to the same point (`p i = p j`, `i ≠ j`), the unregularized exponential kernel matrix
is not strictly positive definite. -/
theorem not_posDef_rexp_neg_mul_norm_of_eq {ι V : Type*} [NormedAddCommGroup V]
    (p : ι → V) {i j : ι} (hij : i ≠ j) (hp : p i = p j) (c : ℝ) :
    ¬ (Matrix.of fun a b : ι ↦ Real.exp (-(c * ‖p a - p b‖))).PosDef := by
  intro hpd
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hsub := hpd.submatrix hinj
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hv
  have hzero : star v ⬝ᵥ ((Matrix.of fun a b : ι ↦
      Real.exp (-(c * ‖p a - p b‖))).submatrix ![i, j] ![i, j]) *ᵥ v = 0 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hp]
  linarith

/-- **Concrete PSD-vs-PD separation witness on `ℝ`**: for coincident nodes
`p = fun _ : Fin 2 ↦ (0 : ℝ)`, the unregularized exponential kernel matrix is positive semidefinite
but not positive definite. -/
theorem posSemidef_and_not_posDef_rexp_neg_norm_coincident :
    let p : Fin 2 → ℝ := fun _ ↦ 0
    (Matrix.of fun i j : Fin 2 ↦ Real.exp (-‖p i - p j‖)).PosSemidef ∧
      ¬ (Matrix.of fun i j : Fin 2 ↦ Real.exp (-‖p i - p j‖)).PosDef := by
  intro p
  refine ⟨?_, ?_⟩
  · have hpsd := posSemidef_rexp_neg_mul_norm_comp p (c := 1) zero_le_one
    have heq : (Matrix.of fun i j : Fin 2 ↦ Real.exp (-‖p i - p j‖)) =
        fun i j : Fin 2 ↦ Real.exp (-(1 * ‖p i - p j‖)) := by
      ext i j
      simp [Matrix.of_apply]
    rw [heq]
    exact hpsd
  · simpa only [one_mul] using
      not_posDef_rexp_neg_mul_norm_of_eq p (i := 0) (j := 1) (by decide) rfl 1

/-- **Negative witness 2a (sharpness of `0 ≤ c`, Gaussian)**: for any nontrivial normed space `V`
and any `c < 0`, the Gaussian kernel `(a, b) ↦ Real.exp (-(c * ‖a - b‖ ^ 2))` fails positive
semidefiniteness because its off-diagonal entry at distinct points exceeds `1`. -/
theorem not_posSemidef_rexp_neg_mul_sq_norm_of_neg {V : Type*} [NormedAddCommGroup V]
    [Nontrivial V] {c : ℝ} (hc : c < 0) :
    ¬ Matrix.PosSemidef fun a b : V ↦ Real.exp (-(c * ‖a - b‖ ^ 2)) := by
  intro hpsd
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hdiag : ∀ x : V, Real.exp (-(c * ‖x - x‖ ^ 2)) = 1 := fun x ↦ by simp
  have hle : ‖Real.exp (-(c * ‖a - b‖ ^ 2))‖ ≤ 1 :=
    hpsd.norm_le_one_of_apply_self_eq_one (hdiag a) (hdiag b)
  have hpos_norm : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hgt : 1 < Real.exp (-(c * ‖a - b‖ ^ 2)) :=
    Real.one_lt_exp_iff.mpr (neg_pos.mpr (mul_neg_of_neg_of_pos hc (sq_pos_of_pos hpos_norm)))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  linarith

/-- **Negative witness 2b (sharpness of `0 ≤ c`, exponential)**: for any nontrivial normed space
`V` and any `c < 0`, the exponential kernel `(a, b) ↦ Real.exp (-(c * ‖a - b‖))` fails positive
semidefiniteness because its off-diagonal entry at distinct points exceeds `1`. -/
theorem not_posSemidef_rexp_neg_mul_norm_of_neg {V : Type*} [NormedAddCommGroup V]
    [Nontrivial V] {c : ℝ} (hc : c < 0) :
    ¬ Matrix.PosSemidef fun a b : V ↦ Real.exp (-(c * ‖a - b‖)) := by
  intro hpsd
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hdiag : ∀ x : V, Real.exp (-(c * ‖x - x‖)) = 1 := fun x ↦ by simp
  have hle : ‖Real.exp (-(c * ‖a - b‖))‖ ≤ 1 :=
    hpsd.norm_le_one_of_apply_self_eq_one (hdiag a) (hdiag b)
  have hpos_norm : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hgt : 1 < Real.exp (-(c * ‖a - b‖)) :=
    Real.one_lt_exp_iff.mpr (neg_pos.mpr (mul_neg_of_neg_of_pos hc hpos_norm))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  linarith

/-- **Concrete `2 × 2` negative witness on `ℝ` (`c = -1`)**: at nodes `![0, 1]` with `c = -1`, the
exponential kernel matrix has diagonal `1` and off-diagonal `Real.exp 1 > 1`, so it is not positive
semidefinite. -/
theorem not_posSemidef_rexp_neg_mul_norm_finTwo_neg_one :
    ¬ (Matrix.of fun i j : Fin 2 ↦
        Real.exp (-((-1 : ℝ) * ‖(![(0 : ℝ), 1] i) - (![(0 : ℝ), 1] j)‖))).PosSemidef := by
  intro hpsd
  have hle : ‖Real.exp (-((-1 : ℝ) *
      ‖(![(0 : ℝ), 1] (0 : Fin 2)) - (![(0 : ℝ), 1] (1 : Fin 2))‖))‖ ≤ 1 :=
    hpsd.norm_le_one_of_apply_self_eq_one (by simp) (by simp)
  have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, norm_neg, norm_one, mul_one,
    neg_neg, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  linarith

end Witnesses

end Matrix
