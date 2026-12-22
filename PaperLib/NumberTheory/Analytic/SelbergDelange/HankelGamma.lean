module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Analytic.Uniqueness
/-!
# Hankel Keyhole Contours and the Reciprocal Gamma Representation
Three-rectangle stadium keyhole machinery for the Selberg–Delange method (Tenenbaum, GSM 163,
Ch. II.5, §5.2–5.3; Titchmarsh, *The Theory of the Riemann Zeta-Function*, Ch. III).
Formalizes –.

## References

* Nicolas Robles, *Heath-Brown identities for fractional powers of $ζ$*, arXiv:2608.07198 (2026)
  (source licensed under CC BY 4.0).
-/
public section
namespace AnalyticNumberTheory
open Complex Filter MeasureTheory Metric Set Topology
open scoped Real
/-! ### General Stadium Keyhole Contour and Three-Rectangle Cauchy Deformation -/
/-- Normalized integral `(2 π i)⁻¹ ∫ f(s) ds` along the three-sided stadium keyhole around `[a, b]`
of half-height `ρ`: bottom `σ - i ρ`, cap `b + i t`, and reversed top `σ + i ρ`. -/
noncomputable def stadiumKeyholeIntegral (f : ℂ → ℂ) (a b ρ : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ σ in a..b, f ((σ : ℂ) - ρ * I)) +
    I * (∫ t in (-ρ)..ρ, f ((b : ℂ) + t * I)) - (∫ σ in a..b, f ((σ : ℂ) + ρ * I)))

/-- Defining equation of `stadiumKeyholeIntegral`. -/
theorem stadiumKeyholeIntegral_def (f : ℂ → ℂ) (a b ρ : ℝ) :
    stadiumKeyholeIntegral f a b ρ = (2 * π * I)⁻¹ * ((∫ σ in a..b, f ((σ : ℂ) - ρ * I)) +
      I * (∫ t in (-ρ)..ρ, f ((b : ℂ) + t * I)) - (∫ σ in a..b, f ((σ : ℂ) + ρ * I))) := (rfl)

/-- The stadium keyhole integral of the zero function vanishes. -/
@[simp] theorem stadiumKeyholeIntegral_zero (a b ρ : ℝ) :
    stadiumKeyholeIntegral (fun _ ↦ 0) a b ρ = 0 := by simp [stadiumKeyholeIntegral_def]

/-- Scalar homogeneity of `stadiumKeyholeIntegral`. -/
theorem stadiumKeyholeIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b ρ : ℝ) :
    stadiumKeyholeIntegral (fun s ↦ c * f s) a b ρ = c * stadiumKeyholeIntegral f a b ρ := by
  simp only [stadiumKeyholeIntegral_def, intervalIntegral.integral_const_mul]; ring

/-- Additivity of `stadiumKeyholeIntegral` for functions integrable along the keyhole edges. -/
theorem stadiumKeyholeIntegral_add {f g : ℂ → ℂ} {a b ρ : ℝ}
    (hf_bot : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) - ρ * I)) volume a b)
    (hg_bot : IntervalIntegrable (fun σ : ℝ ↦ g ((σ : ℂ) - ρ * I)) volume a b)
    (hf_cap : IntervalIntegrable (fun t : ℝ ↦ f ((b : ℂ) + t * I)) volume (-ρ) ρ)
    (hg_cap : IntervalIntegrable (fun t : ℝ ↦ g ((b : ℂ) + t * I)) volume (-ρ) ρ)
    (hf_top : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + ρ * I)) volume a b)
    (hg_top : IntervalIntegrable (fun σ : ℝ ↦ g ((σ : ℂ) + ρ * I)) volume a b) :
    stadiumKeyholeIntegral (fun s ↦ f s + g s) a b ρ =
      stadiumKeyholeIntegral f a b ρ + stadiumKeyholeIntegral g a b ρ := by
  simp only [stadiumKeyholeIntegral_def, intervalIntegral.integral_add hf_bot hg_bot,
    intervalIntegral.integral_add hf_cap hg_cap, intervalIntegral.integral_add hf_top hg_top]; ring

private lemma inv_two_pi_I_mul_I : (2 * (π : ℂ) * I)⁻¹ * I = ((2 * π : ℝ) : ℂ)⁻¹ := by
  push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]

private lemma norm_stadiumKeyholeIntegral_le {f : ℂ → ℂ} {a b ρ B₁ B₂ : ℝ}
    (hb : ‖∫ σ in a..b, f ((σ : ℂ) - ρ * I)‖ ≤ B₁) (hc : ‖∫ t in (-ρ)..ρ, f ((b : ℂ) + t * I)‖ ≤ B₂)
    (ht : ‖∫ σ in a..b, f ((σ : ℂ) + ρ * I)‖ ≤ B₁) :
    ‖stadiumKeyholeIntegral f a b ρ‖ ≤ (2 * π)⁻¹ * (2 * B₁ + B₂) := by
  rw [stadiumKeyholeIntegral_def, norm_mul, norm_inv,
    show ‖(2 * (π : ℂ) * I)‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
  have h1 := norm_add_le (∫ σ in a..b, f ((σ : ℂ) - ρ * I))
    (I * ∫ t in (-ρ)..ρ, f ((b : ℂ) + t * I))
  rw [norm_mul, norm_I, one_mul] at h1
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)

/-- **Three-rectangle stadium keyhole Cauchy deformation**: deforms `(2 π)⁻¹ ∫_{-T}^T f(c + i t) dt`
onto `stadiumKeyholeIntegral f a b ρ` plus top, bottom, and split left boundary integrals. -/
theorem vertical_integral_eq_stadiumKeyhole_add_outer (f : ℂ → ℂ) {a b c ρ T : ℝ}
    (htop : DifferentiableOn ℂ f (uIcc a c ×ℂ uIcc ρ T))
    (hbot : DifferentiableOn ℂ f (uIcc a c ×ℂ uIcc (-T) (-ρ)))
    (hright : DifferentiableOn ℂ f (uIcc b c ×ℂ uIcc (-ρ) ρ)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, f ((c : ℂ) + t * I) =
      stadiumKeyholeIntegral f a b ρ + (2 * π * I)⁻¹ *
          ((∫ σ in a..c, f ((σ : ℂ) + T * I)) - (∫ σ in a..c, f ((σ : ℂ) - T * I))) +
        ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f ((a : ℂ) + t * I)) +
          (∫ t in ρ..T, f ((a : ℂ) + t * I))) := by
  have hH : ∀ {x₁ x₂ y₁ y₂ y : ℝ}, ContinuousOn f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂) → y ∈ uIcc y₁ y₂ →
      IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + y * I)) volume x₁ x₂ := fun hf hy ↦
    (hf.comp (by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ) + _).continuousOn
      fun _ hσ ↦ ⟨by simpa using hσ, by simpa using hy⟩).intervalIntegrable
  have hV : ∀ {x₁ x₂ y₁ y₂ x : ℝ}, ContinuousOn f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂) → x ∈ uIcc x₁ x₂ →
      IntervalIntegrable (fun t : ℝ ↦ f ((x : ℂ) + t * I)) volume y₁ y₂ := fun hf hx ↦
    (hf.comp (by fun_prop : Continuous fun t : ℝ ↦ _ + (t : ℂ) * _).continuousOn
      fun _ ht ↦ ⟨by simpa using hx, by simpa using ht⟩).intervalIntegrable
  have h1 := integral_boundary_rect_eq_zero_of_differentiableOn f ((a : ℂ) + ρ * I)
    ((c : ℂ) + T * I) (by simpa using htop)
  have h2 := integral_boundary_rect_eq_zero_of_differentiableOn f ((a : ℂ) + ((-T : ℝ) : ℂ) * I)
    ((c : ℂ) + ((-ρ : ℝ) : ℂ) * I) (by simpa using hbot)
  have h3 := integral_boundary_rect_eq_zero_of_differentiableOn f ((b : ℂ) + ((-ρ : ℝ) : ℂ) * I)
    ((c : ℂ) + ρ * I) (by simpa using hright)
  simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, sub_zero, add_im, sub_im, mul_im, zero_add, zero_sub, smul_eq_mul, ofReal_neg,
    neg_mul, ← sub_eq_add_neg] at h1 h2 h3
  have hsub : ∀ {y : ℝ}, IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + y * I)) volume a c →
      IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + y * I)) volume b c →
      (∫ σ in a..c, f ((σ : ℂ) + y * I)) - (∫ σ in b..c, f ((σ : ℂ) + y * I)) =
        ∫ σ in a..b, f ((σ : ℂ) + y * I) := fun hac hbc ↦ by
    rw [intervalIntegral.integral_symm c b, sub_neg_eq_add,
      intervalIntegral.integral_add_adjacent_intervals hac hbc.symm]
  have htop_m := hsub (hH htop.continuousOn left_mem_uIcc) (hH hright.continuousOn right_mem_uIcc)
  have hbot_m : (∫ σ in a..c, f ((σ : ℂ) - ρ * I)) - (∫ σ in b..c, f ((σ : ℂ) - ρ * I)) =
      ∫ σ in a..b, f ((σ : ℂ) - ρ * I) := by
    simpa [sub_eq_add_neg] using
      hsub (hH hbot.continuousOn right_mem_uIcc) (hH hright.continuousOn left_mem_uIcc)
  have hvc1 := hV hbot.continuousOn right_mem_uIcc
  have hvc2 := hV hright.continuousOn right_mem_uIcc
  have hvc_m : (∫ t in (-T)..(-ρ), f ((c : ℂ) + t * I)) + (∫ t in (-ρ)..ρ, f ((c : ℂ) + t * I)) +
      (∫ t in ρ..T, f ((c : ℂ) + t * I)) = ∫ t in (-T)..T, f ((c : ℂ) + t * I) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hvc1 hvc2,
      intervalIntegral.integral_add_adjacent_intervals (hvc1.trans hvc2)
        (hV htop.continuousOn right_mem_uIcc)]
  rw [stadiumKeyholeIntegral_def, ← inv_two_pi_I_mul_I]
  linear_combination (2 * π * I)⁻¹ * (h1 + h2 + h3 - htop_m + hbot_m - I * hvc_m)

/-! ### Normalized Hankel Integrand and Reciprocal Gamma Identity -/

/-- The normalized Hankel integrand `u ↦ exp u * u ^ (-z)`. -/
noncomputable def hankelIntegrand (z u : ℂ) : ℂ := exp u * u ^ (-z)

/-- Defining equation of `hankelIntegrand`. -/
theorem hankelIntegrand_def (z u : ℂ) : hankelIntegrand z u = exp u * u ^ (-z) := (rfl)

/-- At `z = 0`, `hankelIntegrand 0 u` simplifies to `Complex.exp u`. -/
@[simp] theorem hankelIntegrand_zero (u : ℂ) : hankelIntegrand 0 u = exp u := by
  simp [hankelIntegrand_def]

/-- Finite-lip stadium keyhole integral of `exp u * u ^ (-z)` with left cutoff `-R`, width `ρ`. -/
noncomputable def hankelPowerKeyhole (R ρ : ℝ) (z : ℂ) : ℂ :=
  stadiumKeyholeIntegral (hankelIntegrand z) (-R) ρ ρ

/-- Defining equation of `hankelPowerKeyhole`. -/
theorem hankelPowerKeyhole_def (R ρ : ℝ) (z : ℂ) :
    hankelPowerKeyhole R ρ z = stadiumKeyholeIntegral (hankelIntegrand z) (-R) ρ ρ := (rfl)

/-- Infinite-lip stadium keyhole integral of `exp u * u ^ (-z)` of half-width `ρ > 0`. -/
noncomputable def hankelStadiumIntegral (ρ : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ σ in Iic ρ, hankelIntegrand z ((σ : ℂ) - ρ * I)) +
    I * (∫ t in (-ρ)..ρ, hankelIntegrand z ((ρ : ℂ) + t * I)) -
    (∫ σ in Iic ρ, hankelIntegrand z ((σ : ℂ) + ρ * I)))

/-- Defining equation of `hankelStadiumIntegral`. -/
theorem hankelStadiumIntegral_def (ρ : ℝ) (z : ℂ) :
    hankelStadiumIntegral ρ z = (2 * π * I)⁻¹ *
      ((∫ σ in Iic ρ, hankelIntegrand z ((σ : ℂ) - ρ * I)) +
        I * (∫ t in (-ρ)..ρ, hankelIntegrand z ((ρ : ℂ) + t * I)) -
        (∫ σ in Iic ρ, hankelIntegrand z ((σ : ℂ) + ρ * I))) := (rfl)

/-- Canonical unit-width (`ρ = 1`) Hankel stadium contour integral representing `(Γ(z))⁻¹`. -/
noncomputable def hankelGammaIntegral (z : ℂ) : ℂ := hankelStadiumIntegral 1 z

/-- Defining equation of `hankelGammaIntegral`. -/
theorem hankelGammaIntegral_def (z : ℂ) : hankelGammaIntegral z = hankelStadiumIntegral 1 z := (rfl)

private lemma norm_ofReal_add_mul_I_le (x y : ℝ) : ‖(x : ℂ) + y * I‖ ≤ |x| + |y| := by
  simpa using norm_add_le (x : ℂ) (y * I)

private lemma setIntegral_Iic_eq_add_Ioc {a b : ℝ} {g : ℝ → ℂ} (hab : a ≤ b)
    (hg : IntegrableOn g (Iic b)) :
    ∫ σ in Iic b, g σ = (∫ σ in Iic a, g σ) + ∫ σ in Ioc a b, g σ := by
  rw [← Iic_union_Ioc_eq_Iic hab]
  exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1])
    measurableSet_Ioc (hg.mono_set (Iic_subset_Iic.mpr hab)) (hg.mono_set Ioc_subset_Iic_self)

private lemma norm_cpow_neg_le {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    ‖u ^ (-z)‖ ≤ ‖u‖ ^ (-z.re) * Real.exp (π * |z.im|) := by
  rw [cpow_def_of_ne_zero hu, norm_exp,
    show (log u * -z).re = -z.re * Real.log ‖u‖ + z.im * arg u by simp [log_re, log_im]; ring,
    Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hu), mul_comm (-z.re)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, mul_comm]; gcongr; exact abs_arg_le_pi u) (Real.exp_pos _).le

private lemma norm_hankelIntegrand_le {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    ‖hankelIntegrand z u‖ ≤ Real.exp u.re * ‖u‖ ^ (-z.re) * Real.exp (π * |z.im|) := by
  rw [hankelIntegrand_def, norm_mul, norm_exp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_cpow_neg_le hu z) (Real.exp_pos _).le

private lemma exp_mul_pow_le_exp_half {ρ A σ : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hσ : σ ≤ ρ) (m : ℕ) :
    Real.exp σ * (|σ| + A) ^ m ≤
      Real.exp ((2 * ρ + A) / 2) * (2 ^ m * (m.factorial : ℝ)) * Real.exp ((1 / 2 : ℝ) * σ) := by
  set v : ℝ := 2 * ρ + A - σ
  have hv_ge : |σ| + A ≤ v := by
    rcases le_or_gt σ 0 with h | h <;> [rw [abs_of_nonpos h]; rw [abs_of_pos h]] <;> linarith
  have hfac := Real.pow_div_factorial_le_exp (v / 2) (by linarith [abs_nonneg σ]) m
  rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)] at hfac
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hv_ge m).trans
    (show v ^ m ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (v / 2) by linarith))
    (Real.exp_pos σ).le).trans_eq ?_
  have he : Real.exp σ * Real.exp (v / 2) = Real.exp ((2 * ρ + A) / 2) * Real.exp ((1 / 2) * σ) :=
    by rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [v]; ring
  linear_combination (2 ^ m * (m.factorial : ℝ)) * he

private noncomputable def hankelBoundConst (A : ℝ) (z : ℂ) : ℝ :=
  Real.exp (A / 2) * (2 ^ ⌈max (-z.re) 0⌉₊ * ((⌈max (-z.re) 0⌉₊).factorial : ℝ)) *
    Real.exp (π * |z.im|)

private lemma norm_hankelIntegrand_horiz_le {A σ y : ℝ} (hA : 0 ≤ A) (hy : |y| ≤ A) (hσ : σ ≤ 0)
    (h1 : 1 ≤ |σ| ∨ 1 ≤ |y|) (z : ℂ) :
    ‖hankelIntegrand z ((σ : ℂ) + y * I)‖ ≤ hankelBoundConst A z * Real.exp ((1 / 2 : ℝ) * σ) := by
  set u : ℂ := (σ : ℂ) + y * I; set m : ℕ := ⌈max (-z.re) 0⌉₊
  have hu1 : 1 ≤ ‖u‖ := h1.elim (fun h ↦ h.trans <| by simpa [u] using abs_re_le_norm u)
    (fun h ↦ h.trans <| by simpa [u] using abs_im_le_norm u)
  have hrpow : ‖u‖ ^ (-z.re) ≤ (|σ| + A) ^ m :=
    (Real.rpow_le_rpow_of_exponent_le hu1 ((le_max_left _ _).trans (Nat.le_ceil _))).trans <| by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_ofReal_add_mul_I_le σ y).trans (by linarith)) m
  have hexp := exp_mul_pow_le_exp_half le_rfl hA hσ m; rw [mul_zero, zero_add] at hexp
  have := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (π * |z.im|)).le
  refine ((show u.re = σ by simp [u]) ▸ norm_hankelIntegrand_le (norm_pos_iff.mp (by linarith))
    z).trans <| (show Real.exp σ * ‖u‖ ^ (-z.re) * Real.exp (π * |z.im|) ≤
      Real.exp σ * (|σ| + A) ^ m * Real.exp (π * |z.im|) by gcongr).trans ?_
  simp only [hankelBoundConst]; linarith

private lemma continuous_hankelIntegrand_comp {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hslit : ∀ t, γ t ∈ slitPlane) (z : ℂ) : Continuous fun t : ℝ ↦ hankelIntegrand z (γ t) :=
  (continuous_exp.comp hγ).mul <| continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_cpow_const (hslit t)).comp hγ.continuousAt

private lemma integrableOn_hankelIntegrand_Iic {ρ y : ℝ} (hy : y ≠ 0) (z : ℂ) :
    IntegrableOn (fun σ : ℝ ↦ hankelIntegrand z ((σ : ℂ) + y * I)) (Iic ρ) := by
  have hcont := continuous_hankelIntegrand_comp (γ := fun σ : ℝ ↦ (σ : ℂ) + y * I)
    (by fun_prop) (fun _ ↦ Or.inr (by simpa using hy)) z
  have hleft : IntegrableOn (fun σ : ℝ ↦ hankelIntegrand z ((σ : ℂ) + y * I)) (Iic (-1)) := by
    refine ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) (-1)).const_mul
      (hankelBoundConst |y| z)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with σ hσ
    exact norm_hankelIntegrand_horiz_le (abs_nonneg y) le_rfl (by linarith [mem_Iic.mp hσ])
      (Or.inl (by rw [abs_of_nonpos (by linarith [mem_Iic.mp hσ])]; linarith [mem_Iic.mp hσ])) z
  exact (hleft.union hcont.integrableOn_Icc).mono_set
    fun σ hσ ↦ (le_total σ (-1)).imp id fun h ↦ ⟨h, hσ⟩

private lemma hankelStadiumIntegral_eq_of_le {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (z : ℂ) :
    hankelStadiumIntegral ρ₁ z = hankelStadiumIntegral ρ₂ z := by
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ
  have htend : ∀ {ρ : ℝ}, 0 < ρ →
      Tendsto (fun R : ℝ ↦ hankelPowerKeyhole R ρ z) atTop (𝓝 (hankelStadiumIntegral ρ z)) :=
    fun {ρ} hρ' ↦ by
      have hb : IntegrableOn (fun σ : ℝ ↦ hankelIntegrand z ((σ : ℂ) - ρ * I)) (Iic ρ) := by
        simpa [sub_eq_add_neg] using integrableOn_hankelIntegrand_Iic (neg_ne_zero.mpr hρ'.ne') z
      simpa only [hankelPowerKeyhole_def, stadiumKeyholeIntegral_def, hankelStadiumIntegral_def]
        using (((intervalIntegral_tendsto_integral_Iic ρ hb tendsto_neg_atTop_atBot).add
          tendsto_const_nhds).sub (intervalIntegral_tendsto_integral_Iic ρ
            (integrableOn_hankelIntegrand_Iic hρ'.ne' z) tendsto_neg_atTop_atBot)).const_mul _
  have hdiff_eq : ∀ R : ℝ, hankelPowerKeyhole R ρ₂ z - hankelPowerKeyhole R ρ₁ z =
      ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-ρ₂)..(-ρ₁), hankelIntegrand z (((-R : ℝ) : ℂ) + t * I)) +
        (∫ t in ρ₁..ρ₂, hankelIntegrand z (((-R : ℝ) : ℂ) + t * I))) := fun R ↦ by
    have hD : ∀ {S : Set ℂ}, (∀ u ∈ S, u ∈ slitPlane) → DifferentiableOn ℂ (hankelIntegrand z) S :=
      fun hS u hu ↦ (differentiableAt_exp.mul
        (differentiableAt_id.cpow_const (hS u hu))).differentiableWithinAt
    have hdef := vertical_integral_eq_stadiumKeyhole_add_outer (hankelIntegrand z)
      (a := -R) (b := ρ₁) (c := ρ₂) (ρ := ρ₁) (T := ρ₂)
      (hD fun u hu ↦ Or.inr (by rw [uIcc_of_le hρ] at hu; linarith [hu.2.1]))
      (hD fun u hu ↦ Or.inr (by rw [uIcc_of_le (neg_le_neg hρ)] at hu; linarith [hu.2.2]))
      (hD fun u hu ↦ Or.inl (by rw [uIcc_of_le hρ] at hu; linarith [hu.1.1]))
    rw [hankelPowerKeyhole_def, hankelPowerKeyhole_def, stadiumKeyholeIntegral_def,
      ← inv_two_pi_I_mul_I]; rw [← inv_two_pi_I_mul_I] at hdef; linear_combination hdef
  have htend_seg : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Ioc a b, |t| ≤ ρ₂) →
      Tendsto (fun R : ℝ ↦ ∫ t in a..b, hankelIntegrand z (((-R : ℝ) : ℂ) + t * I)) atTop (𝓝 0) :=
    fun {a b} hab hmem ↦ squeeze_zero_norm'
      (a := fun R : ℝ ↦ hankelBoundConst ρ₂ z * Real.exp ((1 / 2 : ℝ) * -R) * (b - a))
      (eventually_atTop.mpr ⟨1, fun R hR ↦ by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ hankelIntegrand z (((-R : ℝ) : ℂ) + t * I))
          (C := hankelBoundConst ρ₂ z * Real.exp ((1 / 2 : ℝ) * -R)) fun t ht ↦
            norm_hankelIntegrand_horiz_le hρ₂.le (hmem t (uIoc_of_le hab ▸ ht)) (by linarith)
              (Or.inl (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) z
        rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h; exact h⟩)
      (by simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot
        (by norm_num : (0 : ℝ) < 1 / 2) tendsto_neg_atTop_atBot)).const_mul _).mul_const (b - a))
  refine (sub_eq_zero.mp (tendsto_nhds_unique ((htend hρ₂).sub (htend hρ₁)) ?_)).symm
  simp_rw [hdiff_eq]; simpa using ((htend_seg (neg_le_neg hρ) fun t ht ↦
    abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩).add
    (htend_seg hρ fun t ht ↦ abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).const_mul _

/-- Radius independence of the infinite-lip Hankel stadium contour integral for all `ρ₁, ρ₂ > 0`. -/
theorem hankelStadiumIntegral_eq_of_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (z : ℂ) :
    hankelStadiumIntegral ρ₁ z = hankelStadiumIntegral ρ₂ z :=
  (le_total ρ₁ ρ₂).elim (fun h ↦ hankelStadiumIntegral_eq_of_le hρ₁ h z)
    (fun h ↦ (hankelStadiumIntegral_eq_of_le hρ₂ h z).symm)

private lemma tendsto_hankelIntegrand_horiz_zero {σ s : ℝ} (hσ : σ < 0) (hs : s = 1 ∨ s = -1)
    (z : ℂ) : Tendsto (fun ρ : ℝ ↦ hankelIntegrand z ((σ : ℂ) + (s * ρ : ℝ) * I)) (𝓝[>] 0)
      (𝓝 (exp (-(s : ℂ) * π * z * I) * (exp (σ : ℂ) * ((-σ : ℝ) : ℂ) ^ (-z)))) := by
  have hpos : 0 < -σ := by linarith
  set u : ℝ → ℂ := fun ρ ↦ (σ : ℂ) + (s * ρ : ℝ) * I
  have hu_t : Tendsto u (𝓝[>] 0) (𝓝 (σ : ℂ)) := by
    simpa [u] using ((by fun_prop : Continuous u).tendsto 0).mono_left nhdsWithin_le_nhds
  have hn_t : Tendsto (fun ρ ↦ ‖u ρ‖) (𝓝[>] 0) (𝓝 (-σ)) := by simpa [abs_of_neg hσ] using hu_t.norm
  have harg_t : Tendsto (fun ρ ↦ arg (u ρ)) (𝓝[>] 0) (𝓝 (s * π)) := by
    refine Tendsto.congr' (f₁ := fun ρ ↦ Real.arcsin (-(s * ρ) / ‖u ρ‖) + s * π) ?_ (by
      have h := (((by fun_prop : Continuous fun ρ : ℝ ↦ -(s * ρ)).tendsto 0).mono_left
        nhdsWithin_le_nhds).div hn_t hpos.ne'
      rw [mul_zero, neg_zero, zero_div] at h
      simpa [Real.arcsin_zero] using ((Real.continuous_arcsin.tendsto 0).comp h).add_const _)
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [Complex.arg]; rcases hs with rfl | rfl
    · simp [u, not_le.mpr hσ, hρ.le]
    · simp [u, not_le.mpr hσ, not_le.mpr hρ, sub_eq_add_neg]
  have hlog_t : Tendsto (fun ρ ↦ log (u ρ)) (𝓝[>] 0)
      (𝓝 ((Real.log (-σ) : ℂ) + (s : ℂ) * π * I)) := by
    simpa [Complex.log, mul_assoc] using ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_log hpos.ne').tendsto.comp hn_t)).add
      (((Complex.continuous_ofReal.tendsto _).comp harg_t).mul_const I)
  refine Tendsto.congr' (f₁ := fun ρ ↦ exp (u ρ) * exp (log (u ρ) * -z)) ?_ (by
    have hlim := ((continuous_exp.tendsto _).comp hu_t).mul
      ((continuous_exp.tendsto _).comp (hlog_t.mul_const (-z)))
    rwa [show exp (σ : ℂ) * exp (((Real.log (-σ) : ℂ) + (s : ℂ) * π * I) * -z) =
        exp (-(s : ℂ) * π * z * I) * (exp (σ : ℂ) * ((-σ : ℝ) : ℂ) ^ (-z)) by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), ← ofReal_log hpos.le,
        ← exp_add, ← exp_add, ← exp_add]; congr 1; ring] at hlim)
  filter_upwards with ρ; rw [hankelIntegrand_def, cpow_def_of_ne_zero fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith]

private lemma hankelGammaIntegral_eq_inv_Gamma_of_Ioo {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    hankelGammaIntegral z = (Gamma z)⁻¹ := by
  set p : ℝ := -z.re; set K : ℝ := Real.exp 1 * (2 : ℝ) ^ p * Real.exp (π * |z.im|)
  have hp0 : 0 < p := (by linarith); have hp1 : p < 1 := (by linarith)
  have hsmall : ∀ {a b : ℝ → ℝ} {γ : ℝ → ℝ → ℂ}, (∀ ρ ∈ Ioo (0 : ℝ) 1, |b ρ - a ρ| ≤ 2 * ρ ∧
      ∀ t ∈ uIoc (a ρ) (b ρ), γ ρ t ≠ 0 ∧ (γ ρ t).re ≤ 1 ∧ ‖γ ρ t‖ ≤ 2 * ρ) →
      Tendsto (fun ρ ↦ ∫ t in a ρ..b ρ, hankelIntegrand z (γ ρ t)) (𝓝[>] 0) (𝓝 0) :=
    fun {a b γ} hγ ↦ by
    refine squeeze_zero_norm' ?_ (by simpa [Real.zero_rpow (by linarith : 1 + p ≠ 0)] using
      (((Real.continuous_rpow_const (by linarith : 0 ≤ 1 + p)).tendsto 0).mono_left
        nhdsWithin_le_nhds).const_mul (2 * K))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * ρ ^ p) fun t ht ↦ by
      obtain ⟨hne, hre, hle⟩ := (hγ ρ hρ).2 t ht
      exact (norm_hankelIntegrand_le hne z).trans <|
        (show Real.exp (γ ρ t).re * ‖γ ρ t‖ ^ p * Real.exp (π * |z.im|) ≤
          Real.exp 1 * (2 * ρ) ^ p * Real.exp (π * |z.im|) by gcongr).trans_eq <| by
          rw [Real.mul_rpow zero_le_two hρ.1.le]; simp only [K]; ring
    exact (hbd.trans (mul_le_mul_of_nonneg_left (hγ ρ hρ).1 (show 0 ≤ K * ρ ^ p by
      simp only [K]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1.le p)))).trans_eq <|
      by rw [Real.rpow_add hρ.1, Real.rpow_one]; ring
  have hcap : Tendsto (fun ρ : ℝ ↦ ∫ t in (-ρ)..ρ, hankelIntegrand z ((ρ : ℂ) + t * I))
      (𝓝[>] 0) (𝓝 0) := hsmall fun ρ hρ ↦
    ⟨by rw [sub_neg_eq_add, abs_of_pos (by linarith [hρ.1])]; linarith, fun t ht ↦ by
      rw [uIoc_of_le (by linarith [hρ.1] : -ρ ≤ ρ)] at ht
      have := norm_ofReal_add_mul_I_le ρ t; rw [abs_of_pos hρ.1] at this
      exact ⟨fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hρ.1],
        by simpa using hρ.2.le, by linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩]⟩⟩
  have hIic_lim : ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (fun ρ : ℝ ↦
      ∫ σ in Iic ρ, hankelIntegrand z ((σ : ℂ) + (s * ρ : ℝ) * I)) (𝓝[>] 0)
      (𝓝 (exp (-(s : ℂ) * π * z * I) * Gamma (1 - z))) := fun s hs ↦ by
    have ⟨hsabs, hsne⟩ : |s| = 1 ∧ s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hseg : Tendsto (fun ρ : ℝ ↦ ∫ σ in Ioc (0 : ℝ) ρ,
        hankelIntegrand z ((σ : ℂ) + (s * ρ : ℝ) * I)) (𝓝[>] 0) (𝓝 0) := by
      refine (hsmall (a := fun _ ↦ 0) (b := fun ρ ↦ ρ) (γ := fun ρ σ ↦ (σ : ℂ) + (s * ρ : ℝ) * I)
        fun ρ hρ ↦ ⟨by simp [abs_of_pos hρ.1]; linarith [hρ.1], fun σ hσ ↦ by
          rw [uIoc_of_le hρ.1.le] at hσ; have := norm_ofReal_add_mul_I_le σ (s * ρ)
          rw [abs_mul, hsabs, one_mul, abs_of_pos hσ.1, abs_of_pos hρ.1] at this
          exact ⟨fun h ↦ by have := congrArg Complex.im h; simp [hsne, hρ.1.ne'] at this,
            by simpa using hσ.2.trans hρ.2.le, by linarith [hσ.2]⟩⟩).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      exact intervalIntegral.integral_of_le hρ.le
    set C0 : ℝ := Real.exp 1 * 2 * Real.exp (π * |z.im|)
    have hdom := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Iic (0 : ℝ)))
      (F := fun ρ σ ↦ hankelIntegrand z ((σ : ℂ) + (s * ρ : ℝ) * I))
      (bound := fun σ : ℝ ↦ C0 * Real.exp ((1 / 2 : ℝ) * σ))
      (f := fun σ : ℝ ↦ exp (-(s : ℂ) * π * z * I) * (exp (σ : ℂ) * ((-σ : ℝ) : ℂ) ^ (-z)))
      (by filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
          exact (continuous_hankelIntegrand_comp (by fun_prop)
            (fun _ ↦ Or.inr (by simpa using mul_ne_zero hsne hρ.ne')) z).aestronglyMeasurable)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
          filter_upwards [ae_restrict_mem measurableSet_Iic] with σ hσ
          set u : ℂ := (σ : ℂ) + (s * ρ : ℝ) * I
          have hu_le : ‖u‖ ≤ |σ| + 2 := by
            have := norm_ofReal_add_mul_I_le σ (s * ρ)
            rw [abs_mul, hsabs, one_mul, abs_of_pos hρ.1] at this; linarith [hρ.2]
          have hrpow : ‖u‖ ^ p ≤ |σ| + 2 := (Real.rpow_le_rpow (norm_nonneg _) hu_le hp0.le).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg σ]) hp1.le).trans_eq
              (Real.rpow_one _))
          have hexp := exp_mul_pow_le_exp_half le_rfl (by norm_num : (0 : ℝ) ≤ 2) hσ 1
          rw [show (2 * (0 : ℝ) + 2) / 2 = 1 by norm_num, pow_one, pow_one, Nat.factorial_one,
            Nat.cast_one, mul_one] at hexp
          refine ((show u.re = σ by simp [u]) ▸ norm_hankelIntegrand_le (fun h ↦ by
            have := congrArg Complex.im h; simp [u, hsne, hρ.1.ne'] at this) z).trans <|
            (show Real.exp σ * ‖u‖ ^ p * Real.exp (π * |z.im|) ≤
              Real.exp σ * (|σ| + 2) * Real.exp (π * |z.im|) by gcongr).trans <|
            (mul_le_mul_of_nonneg_right hexp (Real.exp_pos (π * |z.im|)).le).trans_eq
              (by simp only [C0]; ring))
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul C0)
      (by rw [ae_restrict_iff' measurableSet_Iic]
          filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with σ hσ hle
          exact tendsto_hankelIntegrand_horiz_zero (lt_of_le_of_ne hle hσ) hs z)
    have hgam : ∫ σ in Iic (0 : ℝ),
        exp (-(s : ℂ) * π * z * I) * (exp (σ : ℂ) * ((-σ : ℝ) : ℂ) ^ (-z)) =
        exp (-(s : ℂ) * π * z * I) * Gamma (1 - z) := by
      have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun v : ℝ ↦ exp (-v) * (v : ℂ) ^ (-z))
      simp only [neg_zero] at hcomp
      rw [integral_const_mul, Gamma_eq_integral (by simp; linarith : 0 < (1 - z).re), GammaIntegral]
      congr 1; rw [show ∫ σ in Iic (0 : ℝ), exp (σ : ℂ) * ((-σ : ℝ) : ℂ) ^ (-z) =
          ∫ σ in Iic (0 : ℝ), exp (-((-σ : ℝ) : ℂ)) * ((-σ : ℝ) : ℂ) ^ (-z) from
        setIntegral_congr_fun measurableSet_Iic fun σ _ ↦ by simp, hcomp]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [Complex.ofReal_exp]
    have hsum := (hgam ▸ hdom).add hseg; rw [add_zero] at hsum; refine Tendsto.congr' ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact (setIntegral_Iic_eq_add_Ioc hρ.le
      (integrableOn_hankelIntegrand_Iic (mul_ne_zero hsne hρ.ne') z)).symm
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcomb : Tendsto (fun ρ : ℝ ↦ hankelStadiumIntegral ρ z) (𝓝[>] 0)
      (𝓝 ((sin (π * z) / π) * Gamma (1 - z))) := by
    have h := ((((hIic_lim (-1) (Or.inr rfl)).add (hcap.const_mul I)).sub
      (hIic_lim 1 (Or.inl rfl))).const_mul (2 * π * I)⁻¹).congr
      (f₂ := fun ρ ↦ hankelStadiumIntegral ρ z) fun ρ ↦ by
        rw [hankelStadiumIntegral_def]; simp only [ofReal_neg, one_mul, neg_mul, ← sub_eq_add_neg]
    rwa [show (2 * π * I)⁻¹ * ((exp (-((-1 : ℝ) : ℂ) * π * z * I) * Gamma (1 - z) + I * 0) -
          exp (-((1 : ℝ) : ℂ) * π * z * I) * Gamma (1 - z)) = (sin (π * z) / π) * Gamma (1 - z) by
      have hsin : exp (π * z * I) - exp (-(π * z * I)) = 2 * I * sin (π * z) := by
        rw [Complex.sin, show -(π * z * I) = -(π * z) * I by ring]
        field_simp [I_ne_zero]; ring_nf; rw [I_sq]; ring
      simp only [ofReal_neg, ofReal_one, neg_neg, one_mul, neg_mul, mul_zero, add_zero, ← sub_mul]
      rw [hsin]; field_simp [hpi, I_ne_zero]] at h
  rw [tendsto_nhds_unique ((tendsto_const_nhds (x := hankelGammaIntegral z)).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact (hankelStadiumIntegral_eq_of_pos hρ zero_lt_one z).symm) hcomb]
  have hsin0 : sin (π * z) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h0
    have hk_re : (k : ℝ) = z.re := by
      simpa using congrArg Complex.re (mul_left_cancel₀ hpi (by rw [hk, mul_comm]) : z = k).symm
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have h2 : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    omega
  refine eq_inv_of_mul_eq_one_right ?_
  rw [mul_left_comm, Gamma_mul_Gamma_one_sub z]; field_simp [hpi, hsin0]

private lemma differentiable_hankel_setIntegral {S : Set ℝ} {γ : ℝ → ℂ} (hS : MeasurableSet S)
    (hγ : Continuous γ) (hslit : ∀ t, γ t ∈ slitPlane) (h1 : ∀ t ∈ S, 1 ≤ ‖γ t‖)
    (hint : ∀ z, IntegrableOn (fun t ↦ hankelIntegrand z (γ t)) S)
    (hdom : ∀ z₀ : ℂ, ∃ g : ℝ → ℝ, IntegrableOn g S ∧
      ∀ t ∈ S, Real.exp (γ t).re * (‖γ t‖ + 1) ^ (⌈‖z₀‖ + 1⌉₊ + 1) ≤ g t) :
    Differentiable ℂ fun z : ℂ ↦ ∫ t in S, hankelIntegrand z (γ t) := fun z₀ ↦ by
  obtain ⟨g, hg_int, hg_le⟩ := hdom z₀; set B : ℝ := ‖z₀‖ + 1; set M : ℕ := ⌈B⌉₊
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S) (s := ball z₀ 1)
    (F := fun z t ↦ hankelIntegrand z (γ t)) (F' := fun z t ↦ -log (γ t) * hankelIntegrand z (γ t))
    (bound := fun t ↦ (1 + π) * Real.exp (π * B) * g t) (ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun z ↦ (continuous_hankelIntegrand_comp hγ hslit z).aestronglyMeasurable)
    (hint z₀) ((hγ.clog hslit).neg.mul (continuous_hankelIntegrand_comp hγ hslit
      z₀)).aestronglyMeasurable ?_ (hg_int.const_mul _) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem hS] with t ht z hz
    have hu : 1 ≤ ‖γ t‖ := h1 t ht
    have hz_norm : ‖z‖ ≤ B := by linarith [mem_ball_iff_norm.mp hz,
      show ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ by simpa using norm_add_le (z - z₀) z₀]
    have hlog_le : ‖log (γ t)‖ ≤ (1 + π) * (‖γ t‖ + 1) := by
      have : ‖log (γ t)‖ ≤ ‖γ t‖ + π := by
        rw [Complex.log]; exact (norm_ofReal_add_mul_I_le _ _).trans <| add_le_add
          (by rw [abs_of_nonneg (Real.log_nonneg hu)]
              linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖γ t‖)]) (abs_arg_le_pi _)
      nlinarith [norm_nonneg (γ t), Real.pi_pos]
    have hrpow : ‖γ t‖ ^ (-z.re) ≤ (‖γ t‖ + 1) ^ M :=
      (Real.rpow_le_rpow_of_exponent_le hu (((neg_le_abs z.re).trans (abs_re_le_norm z)).trans
        (hz_norm.trans (Nat.le_ceil B)))).trans_eq (Real.rpow_natCast _ _) |>.trans
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) M)
    have hz_im : |z.im| ≤ B := (abs_im_le_norm z).trans hz_norm; rw [norm_mul, norm_neg]
    exact ((mul_le_mul hlog_le ((norm_hankelIntegrand_le (norm_pos_iff.mp (by linarith)) z).trans
      (by gcongr : Real.exp (γ t).re * ‖γ t‖ ^ (-z.re) * Real.exp (π * |z.im|) ≤
        Real.exp (γ t).re * (‖γ t‖ + 1) ^ M * Real.exp (π * B))) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [pow_succ]; ring)).trans <|
      mul_le_mul_of_nonneg_left (hg_le t ht) (by positivity)
  · filter_upwards with t z _; have hne : γ t ≠ 0 := slitPlane_ne_zero (hslit t)
    rw [show (fun w : ℂ ↦ hankelIntegrand w (γ t)) = fun w ↦ exp (γ t) * exp (log (γ t) * -w) by
      ext w; rw [hankelIntegrand_def, cpow_def_of_ne_zero hne]]
    refine (((hasDerivAt_id z).neg.const_mul (log (γ t))).cexp.const_mul (exp (γ t))).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, hankelIntegrand_def, cpow_def_of_ne_zero hne]; ring

/-- Entireness of `hankelGammaIntegral`. -/
theorem differentiable_hankelGammaIntegral : Differentiable ℂ hankelGammaIntegral := by
  have hhoriz : ∀ y : ℝ, |y| = 1 → Differentiable ℂ fun z : ℂ ↦
      ∫ σ in Iic (1 : ℝ), hankelIntegrand z ((σ : ℂ) + y * I) := fun y hy ↦ by
    have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy
    refine differentiable_hankel_setIntegral measurableSet_Iic (by fun_prop)
      (fun _ ↦ Or.inr (by simpa using hy_ne))
      (fun σ _ ↦ by simpa [hy] using abs_im_le_norm ((σ : ℂ) + y * I))
      (integrableOn_hankelIntegrand_Iic hy_ne) fun z₀ ↦ by
        set M : ℕ := ⌈‖z₀‖ + 1⌉₊ + 1
        exact ⟨fun σ ↦ Real.exp 2 * (2 ^ M * (M.factorial : ℝ)) * Real.exp ((1 / 2 : ℝ) * σ),
          (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 1).const_mul _, fun σ hσ ↦ by
            have hexp := exp_mul_pow_le_exp_half zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hσ M
            rw [show (2 * (1 : ℝ) + 2) / 2 = 2 by norm_num] at hexp
            simpa using (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith [norm_ofReal_add_mul_I_le σ y, hy]) _) (Real.exp_pos _).le).trans hexp⟩
  have hbot : Differentiable ℂ fun z : ℂ ↦
      ∫ σ in Iic (1 : ℝ), hankelIntegrand z ((σ : ℂ) - ((1 : ℝ) : ℂ) * I) := by
    simpa [sub_eq_add_neg] using hhoriz (-1) (by norm_num)
  have hcap : Differentiable ℂ fun z : ℂ ↦
      ∫ t in (-1 : ℝ)..1, hankelIntegrand z (((1 : ℝ) : ℂ) + t * I) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine differentiable_hankel_setIntegral measurableSet_Ioc (by fun_prop)
      (fun _ ↦ Or.inl (by simp)) (fun t _ ↦ by simpa using abs_re_le_norm (1 + t * I))
      (fun z ↦ (continuous_hankelIntegrand_comp (by fun_prop) (fun _ ↦ Or.inl (by simp))
        z).integrableOn_Ioc) fun z₀ ↦
      ⟨fun _ ↦ Real.exp 1 * (3 : ℝ) ^ (⌈‖z₀‖ + 1⌉₊ + 1), integrableOn_const (by simp), fun t ht ↦ by
        have := norm_ofReal_add_mul_I_le 1 t; simp only [abs_one] at this
        simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩] : ‖((1 : ℝ) : ℂ) + t * I‖ + 1 ≤ 3) _)
          (Real.exp_pos _).le⟩
  exact fun z ↦ (((hbot z).add ((hcap z).const_mul I)).sub (hhoriz 1 (by norm_num) z)).const_mul _

/-- **Hankel's reciprocal Gamma representation**: `hankelGammaIntegral z = (Complex.Gamma z)⁻¹`. -/
theorem hankelGammaIntegral_eq_inv_Gamma (z : ℂ) : hankelGammaIntegral z = (Gamma z)⁻¹ :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_hankelGammaIntegral)
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_one_div_Gamma)
    isPreconnected_univ (mem_univ (-1 / 2 : ℂ)) (by
      filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (by norm_num : -1 < (-1 / 2 : ℂ).re ∧ (-1 / 2 : ℂ).re < 0)] with w hw
      exact hankelGammaIntegral_eq_inv_Gamma_of_Ioo hw.1 hw.2) (mem_univ z)

/-- **Hankel's reciprocal Gamma representation at arbitrary width `ρ > 0`**. -/
theorem hankelStadiumIntegral_eq_inv_Gamma {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    hankelStadiumIntegral ρ z = (Gamma z)⁻¹ :=
  (hankelStadiumIntegral_eq_of_pos hρ zero_lt_one z).trans (hankelGammaIntegral_eq_inv_Gamma z)

/-- **Exponential tail bound for truncating `hankelPowerKeyhole R 1 z`**. -/
theorem norm_hankelPowerKeyhole_sub_inv_Gamma_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ‖hankelPowerKeyhole R 1 z - (Gamma z)⁻¹‖ ≤
      (2 * Real.exp (1 / 2) / π) * (2 ^ ⌈max (-z.re) 0⌉₊ * ((⌈max (-z.re) 0⌉₊).factorial : ℝ)) *
        Real.exp (π * |z.im|) * Real.exp (-R / 2) := by
  rw [← hankelGammaIntegral_eq_inv_Gamma, hankelGammaIntegral_def, hankelPowerKeyhole_def,
    stadiumKeyholeIntegral_def, hankelStadiumIntegral_def]
  have hle : -R ≤ 1 := by linarith
  have hsplit : ∀ {g : ℝ → ℂ}, IntegrableOn g (Iic 1) →
      (∫ σ in (-R)..1, g σ) - (∫ σ in Iic (1 : ℝ), g σ) = -(∫ σ in Iic (-R), g σ) := fun hg ↦ by
    rw [intervalIntegral.integral_of_le hle, setIntegral_Iic_eq_add_Ioc hle hg]; ring
  have htail : ∀ y : ℝ, |y| = 1 → ‖∫ σ in Iic (-R), hankelIntegrand z ((σ : ℂ) + y * I)‖ ≤
      hankelBoundConst 1 z * (2 * Real.exp (-R / 2)) := fun y hy ↦
    (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
      ((integrableOn_hankelIntegrand_Iic (ρ := 1) (fun h ↦ by simp [h] at hy) z).mono_set
        (Iic_subset_Iic.mpr hle)).norm ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2)
        (-R)).const_mul (hankelBoundConst 1 z)) measurableSet_Iic fun σ hσ ↦
        norm_hankelIntegrand_horiz_le zero_le_one hy.le (by linarith [mem_Iic.mp hσ])
          (Or.inr hy.ge) z).trans_eq <| by
        rw [integral_const_mul, integral_exp_mul_Iic (by norm_num),
          show (1 / 2 : ℝ) * -R = -R / 2 by ring]; ring
  have hneg1 : IntegrableOn (fun σ : ℝ ↦ hankelIntegrand z ((σ : ℂ) - ((1 : ℝ) : ℂ) * I)) (Iic 1) :=
    by simpa [sub_eq_add_neg] using integrableOn_hankelIntegrand_Iic (by norm_num : (-1 : ℝ) ≠ 0) z
  rw [show ∀ a₁ a₂ b₁ b₂ c : ℂ, (2 * π * I)⁻¹ * (a₁ + c - b₁) - (2 * π * I)⁻¹ * (a₂ + c - b₂) =
      (2 * π * I)⁻¹ * ((a₁ - a₂) - (b₁ - b₂)) from fun _ _ _ _ _ ↦ by ring,
    hsplit hneg1, hsplit (integrableOn_hankelIntegrand_Iic one_ne_zero z), norm_mul, norm_inv,
    show ‖(2 * (π : ℂ) * I)‖ = 2 * π by simp [abs_of_pos Real.pi_pos],
    sub_neg_eq_add, neg_add_eq_sub]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (htail 1 (by norm_num))
    (by simpa [sub_eq_add_neg] using htail (-1) (by norm_num)))) (by positivity)).trans_eq
    (by simp only [hankelBoundConst]; field_simp [Real.pi_ne_zero]; ring)

/-! ### Slit Keyhole Around `s = 1`: Scaling, Remainder Bounds, and Deformation -/

/-- Stadium keyhole integral of `(s - 1) ^ (-w) * h s * x ^ (s + 1)` around `[1 - r, 1]`. -/
noncomputable def slitKeyholeIntegral (r ρ : ℝ) (w : ℂ) (x : ℝ) (h : ℂ → ℂ) : ℂ :=
  stadiumKeyholeIntegral (fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)) (1 - r) (1 + ρ) ρ

/-- Defining equation of `slitKeyholeIntegral`. -/
theorem slitKeyholeIntegral_def (r ρ : ℝ) (w : ℂ) (x : ℝ) (h : ℂ → ℂ) :
    slitKeyholeIntegral r ρ w x h = stadiumKeyholeIntegral
      (fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)) (1 - r) (1 + ρ) ρ := (rfl)

/-- The slit keyhole integral of the zero function vanishes. -/
@[simp] theorem slitKeyholeIntegral_zero (r ρ : ℝ) (w : ℂ) (x : ℝ) :
    slitKeyholeIntegral r ρ w x (fun _ ↦ 0) = 0 := by simp [slitKeyholeIntegral_def]

/-- Scalar homogeneity of `slitKeyholeIntegral` in `h`. -/
theorem slitKeyholeIntegral_const_mul (r ρ : ℝ) (w c : ℂ) (x : ℝ) (h : ℂ → ℂ) :
    slitKeyholeIntegral r ρ w x (fun s ↦ c * h s) = c * slitKeyholeIntegral r ρ w x h := by
  simpa [slitKeyholeIntegral_def, mul_left_comm, mul_assoc] using stadiumKeyholeIntegral_const_mul c
    (fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)) (1 - r) (1 + ρ) ρ

private lemma slit_edge_intervalIntegrable {r ρ x : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (hx : 0 < x)
    (w : ℂ) {h : ℂ → ℂ} (hh : ContinuousOn h (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ)) :
    let f : ℂ → ℂ := fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)
    IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) - ρ * I)) volume (1 - r) (1 + ρ) ∧
    IntervalIntegrable (fun t : ℝ ↦ f (((1 + ρ : ℝ) : ℂ) + t * I)) volume (-ρ) ρ ∧
    IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + ρ * I)) volume (1 - r) (1 + ρ) := by
  have hle_x : 1 - r ≤ 1 + ρ := (by linarith); have hle_y : -ρ ≤ ρ := (by linarith)
  have hmk : ∀ {a b : ℝ} {γ : ℝ → ℂ}, Continuous γ →
      (∀ t ∈ uIcc a b, γ t ∈ Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) →
      (∀ t ∈ uIcc a b, γ t - 1 ∈ slitPlane) →
      IntervalIntegrable (fun t ↦ (γ t - 1) ^ (-w) * h (γ t) * (x : ℂ) ^ (γ t + 1)) volume a b :=
    fun {a b γ} hγ hmem hslit ↦ ContinuousOn.intervalIntegrable fun t ht ↦
      (((continuousAt_cpow_const (b := -w) (hslit t ht)).comp (f := fun t ↦ γ t - 1)
        (by fun_prop)).continuousWithinAt.mul ((hh (γ t) (hmem t ht)).comp hγ.continuousWithinAt
        hmem)).mul ((continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')).comp
        (f := fun t ↦ γ t + 1) (by fun_prop)).continuousWithinAt
  exact ⟨hmk (by fun_prop) (fun _ hσ ↦ ⟨by simpa [uIcc_of_le hle_x] using hσ, by simp [hle_y]⟩)
      (fun _ _ ↦ Or.inr (by simp [hρ.ne'])),
    hmk (by fun_prop) (fun _ ht ↦ ⟨by simp [hle_x], by simpa [uIcc_of_le hle_y] using ht⟩)
      (fun _ _ ↦ Or.inl (by simp [hρ])),
    hmk (by fun_prop) (fun _ hσ ↦ ⟨by simpa [uIcc_of_le hle_x] using hσ, by simp [hle_y]⟩)
      (fun _ _ ↦ Or.inr (by simp [hρ.ne']))⟩

/-- Additivity of `slitKeyholeIntegral` in `h` for functions continuous on the stadium box. -/
theorem slitKeyholeIntegral_add {r ρ x : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (hx : 0 < x) (w : ℂ)
    {h₁ h₂ : ℂ → ℂ} (hh₁ : ContinuousOn h₁ (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ))
    (hh₂ : ContinuousOn h₂ (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ)) :
    slitKeyholeIntegral r ρ w x (fun s ↦ h₁ s + h₂ s) =
      slitKeyholeIntegral r ρ w x h₁ + slitKeyholeIntegral r ρ w x h₂ := by
  have ⟨hb1, hc1, ht1⟩ := slit_edge_intervalIntegrable hr hρ hx w hh₁
  have ⟨hb2, hc2, ht2⟩ := slit_edge_intervalIntegrable hr hρ hx w hh₂
  simpa only [slitKeyholeIntegral_def, mul_add, add_mul] using
    stadiumKeyholeIntegral_add hb1 hb2 hc1 hc2 ht1 ht2

/-- Finite-sum linearity of `slitKeyholeIntegral` in `h`. -/
theorem slitKeyholeIntegral_finset_sum {ι : Type*} (s_fin : Finset ι) {r ρ x : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hx : 0 < x) (w : ℂ) {H : ι → ℂ → ℂ}
    (hH : ∀ i ∈ s_fin, ContinuousOn (H i) (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ)) :
    slitKeyholeIntegral r ρ w x (fun s ↦ ∑ i ∈ s_fin, H i s) =
      ∑ i ∈ s_fin, slitKeyholeIntegral r ρ w x (H i) := by
  classical
  have hE : ContinuousOn (fun s ↦ ∑ i ∈ s_fin, H i s) (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) ∧
      slitKeyholeIntegral r ρ w x (fun s ↦ ∑ i ∈ s_fin, H i s) =
        ∑ i ∈ s_fin, slitKeyholeIntegral r ρ w x (H i) := by
    induction s_fin using Finset.induction with
    | empty => simp [continuousOn_const]
    | insert a t ha ih =>
      obtain ⟨hct, heq⟩ := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
      have hca := hH a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert ha]
      exact ⟨hca.add hct, by rw [slitKeyholeIntegral_add hr hρ hx w hca hct, heq]⟩
  exact hE.2

/-- **Monomial scaling identity**: for `0 < ρ`, `1 < x`, `w : ℂ`, and `k : ℕ`, evaluating
`slitKeyholeIntegral` on `(s - 1) ^ k` rescales cleanly to `hankelPowerKeyhole`. -/
theorem slitKeyholeIntegral_sub_one_pow {r ρ x : ℝ} (hρ : 0 < ρ) (hx : 1 < x) (w : ℂ) (k : ℕ) :
    slitKeyholeIntegral r ρ w x (fun s ↦ (s - 1) ^ k) =
      (x : ℂ) ^ 2 * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ))) *
        hankelPowerKeyhole (r * Real.log x) (ρ * Real.log x) (w - (k : ℂ)) := by
  set L : ℝ := Real.log x; have hL : 0 < L := Real.log_pos hx
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hx0 : 0 < x := lt_trans zero_lt_one hx; have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  set f : ℂ → ℂ := fun s ↦ (s - 1) ^ (-w) * (s - 1) ^ k * (x : ℂ) ^ (s + 1)
  have hpt : ∀ {s : ℂ}, s - 1 ≠ 0 → f s = (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - (k : ℂ))) *
      hankelIntegrand (w - (k : ℂ)) ((s - 1) * (L : ℂ)) := fun {s} hs ↦ by
    have hlog : log ((s - 1) * (L : ℂ)) = log (s - 1) + log (L : ℂ) := by
      rw [Complex.log, Complex.log, mul_comm (s - 1), arg_ofReal_mul hL (s - 1), norm_mul,
        norm_real, Real.norm_eq_abs, abs_of_pos hL,
        Real.log_mul hL.ne' (norm_ne_zero_iff.mpr hs), ofReal_add, ← ofReal_log hL.le]; ring
    simp only [f, hankelIntegrand_def]
    rw [show s + 1 = 2 + (s - 1) by ring, cpow_add _ _ hxC, cpow_ofNat, cpow_def_of_ne_zero hxC,
      ← ofReal_log hx0.le, ← cpow_natCast (s - 1) k, ← cpow_add _ _ hs, cpow_def_of_ne_zero hs,
      cpow_def_of_ne_zero hLC, cpow_def_of_ne_zero (mul_ne_zero hs hLC), hlog,
      mul_left_comm _ ((x : ℂ) ^ 2), mul_assoc ((x : ℂ) ^ 2), ← exp_add, ← exp_add, ← exp_add]
    congr 2; ring
  have hsc : ∀ {a b d : ℝ} {g : ℝ → ℂ},
      (∫ t in a..b, (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - (k : ℂ))) * g (L * t + d)) =
        (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - 1 - (k : ℂ))) * ∫ u in (L * a + d)..(L * b + d), g u :=
    fun {a b d g} ↦ by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add (f := g) hL.ne' d, real_smul, ofReal_inv,
        ← mul_assoc, mul_assoc ((x : ℂ) ^ 2), ← cpow_neg_one (L : ℂ), ← cpow_add _ _ hLC,
        show w - (k : ℂ) + -1 = w - 1 - (k : ℂ) by ring]
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 → ∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) + y * I) =
      (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - 1 - (k : ℂ))) * ∫ u in (-(r * L))..(ρ * L),
        hankelIntegrand (w - (k : ℂ)) ((u : ℂ) + (y * L : ℝ) * I) := fun {y} hy ↦ by
    simp_rw [show ∀ σ : ℝ, f ((σ : ℂ) + y * I) = (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - (k : ℂ))) *
      hankelIntegrand (w - (k : ℂ)) (((L * σ + (-L) : ℝ) : ℂ) + (y * L : ℝ) * I) from fun σ ↦ by
        rw [hpt (fun h ↦ hy (by simpa using congrArg Complex.im h))]; congr 2; push_cast; ring]
    simpa [show L * (1 - r) + -L = -(r * L) by ring, show L * (1 + ρ) + -L = ρ * L by ring] using
      hsc (g := fun u : ℝ ↦ hankelIntegrand (w - (k : ℂ)) ((u : ℂ) + (y * L : ℝ) * I))
        (a := 1 - r) (b := 1 + ρ) (d := -L)
  have hcap : ∫ t in (-ρ)..ρ, f (((1 + ρ : ℝ) : ℂ) + t * I) =
      (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - 1 - (k : ℂ))) * ∫ v in (-(ρ * L))..(ρ * L),
        hankelIntegrand (w - (k : ℂ)) (((ρ * L : ℝ) : ℂ) + v * I) := by
    simp_rw [show ∀ t : ℝ, f (((1 + ρ : ℝ) : ℂ) + t * I) = (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - (k : ℂ))) *
      hankelIntegrand (w - (k : ℂ)) (((ρ * L : ℝ) : ℂ) + (L * t + 0 : ℝ) * I) from fun t ↦ by
        rw [hpt (fun h ↦ hρ.ne' (by have := congrArg Complex.re h; simp at this; linarith))]
        congr 2; push_cast; ring]
    have h := hsc (g := fun v : ℝ ↦ hankelIntegrand (w - (k : ℂ)) (((ρ * L : ℝ) : ℂ) + v * I))
      (a := -ρ) (b := ρ) (d := 0)
    rwa [show L * -ρ + 0 = -(ρ * L) by ring, show L * ρ + 0 = ρ * L by ring] at h
  change stadiumKeyholeIntegral f (1 - r) (1 + ρ) ρ = _
  rw [hankelPowerKeyhole_def, stadiumKeyholeIntegral_def, stadiumKeyholeIntegral_def,
    show ∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) - ρ * I) =
      (x : ℂ) ^ 2 * ((L : ℂ) ^ (w - 1 - (k : ℂ))) * ∫ u in (-(r * L))..(ρ * L),
        hankelIntegrand (w - (k : ℂ)) ((u : ℂ) - (ρ * L : ℝ) * I) by
      simpa [sub_eq_add_neg, neg_mul] using hhoriz (neg_ne_zero.mpr hρ.ne'),
    hhoriz hρ.ne', hcap]; ring

/-- The stadium box `[1 - r, 1 + ρ] × [-ρ, ρ]` lies inside `closedBall 1 R` if `max r ρ + ρ ≤ R`. -/
theorem stadiumBox_subset_closedBall {r ρ R : ℝ} (hR : max r ρ + ρ ≤ R) :
    Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ ⊆ closedBall (1 : ℂ) R := fun s hs ↦ by
  rw [mem_closedBall, Complex.dist_eq]
  have hre : |(s - 1).re| ≤ max r ρ := abs_le.mpr
    ⟨by simp; linarith [hs.1.1, le_max_left r ρ], by simp; linarith [hs.1.2, le_max_right r ρ]⟩
  exact (norm_le_abs_re_add_abs_im (s - 1)).trans <| by
    linarith [abs_le.mpr (show -ρ ≤ (s - 1).im ∧ (s - 1).im ≤ ρ by simp [hs.2.1, hs.2.2])]

/-- **Uniform remainder bound for `slitKeyholeIntegral`** at half-width `(Real.log x)⁻¹`. -/
theorem norm_slitKeyholeIntegral_le {r B x : ℝ} {w : ℂ} {J : ℕ} {h : ℂ → ℂ}
    (hr : 0 ≤ r) (hx : 1 < x) (hw : ‖w‖ ≤ 1) (hB : 0 ≤ B)
    (hcont : ContinuousOn h
      (Icc (1 - r) (1 + (Real.log x)⁻¹) ×ℂ Icc (-(Real.log x)⁻¹) (Real.log x)⁻¹))
    (hbound : ∀ s ∈ Icc (1 - r) (1 + (Real.log x)⁻¹) ×ℂ Icc (-(Real.log x)⁻¹) (Real.log x)⁻¹,
      ‖h s‖ ≤ B * ‖s - 1‖ ^ J) :
    ‖slitKeyholeIntegral r (Real.log x)⁻¹ w x h‖ ≤
      (3 * Real.exp (π + 2) / π) * ((2 : ℝ) ^ (J + 1) * ((J + 1).factorial : ℝ)) *
        B * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  set L : ℝ := Real.log x; set ρ : ℝ := L⁻¹
  have hL : 0 < L := Real.log_pos hx; have hρ : 0 < ρ := inv_pos.mpr hL
  have hx0 : 0 < x := lt_trans zero_lt_one hx; have hle_x : 1 - r ≤ 1 + ρ := by linarith
  have hw_re : -1 ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  have hw_im : |w.im| ≤ 1 := (abs_im_le_norm w).trans hw
  set f : ℂ → ℂ := fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)
  set K : ℝ := B * Real.exp π * x ^ 2 * L ^ (w.re - (J : ℝ))
  set F : ℝ := (2 : ℝ) ^ (J + 1) * ((J + 1).factorial : ℝ)
  set M0 : ℝ := B * Real.exp (π + 2) * x ^ 2 * L ^ (w.re - 1 - (J : ℝ))
  have hL_pow : L ^ (w.re - (J : ℝ)) * L⁻¹ = L ^ (w.re - 1 - (J : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; congr 1; ring
  have hpt : ∀ {s : ℂ}, s ∈ Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ → ρ ≤ ‖s - 1‖ →
      ‖f s‖ ≤ K * ((‖s - 1‖ * L) ^ (J + 1) * Real.exp ((s.re - 1) * L)) := fun {s} hs hdist ↦ by
    have hs_ne : s - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ hdist)
    have hpow_x : ‖(x : ℂ) ^ (s + 1)‖ = x ^ 2 * Real.exp ((s.re - 1) * L) := by
      rw [norm_cpow_eq_rpow_re_of_pos hx0, add_re, one_re, ← Real.rpow_two x,
        Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
      congr 1; simp only [L]; ring
    have hrpow : ‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J ≤
        L ^ (w.re - (J : ℝ)) * (‖s - 1‖ * L) ^ (J + 1) := by
      rw [show ‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J =
          L ^ (w.re - (J : ℝ)) * (‖s - 1‖ * L) ^ ((J : ℝ) - w.re) by
        rw [← Real.rpow_natCast ‖s - 1‖ J, ← Real.rpow_add (norm_pos_iff.mpr hs_ne),
          Real.mul_rpow (norm_nonneg _) hL.le, ← mul_assoc, mul_comm (L ^ _), mul_assoc,
          ← Real.rpow_add hL, show w.re - (J : ℝ) + ((J : ℝ) - w.re) = 0 by ring, Real.rpow_zero,
          mul_one, show -w.re + (J : ℝ) = (J : ℝ) - w.re by ring]]
      gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by
        simpa [ρ, inv_mul_cancel₀ hL.ne'] using mul_le_mul_of_nonneg_right hdist hL.le)
        (by push_cast; linarith)).trans_eq (Real.rpow_natCast _ _)
    simp only [f, norm_mul, hpow_x]
    have hcp : ‖(s - 1) ^ (-w)‖ ≤ ‖s - 1‖ ^ (-w.re) * Real.exp π := (norm_cpow_neg_le hs_ne w).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity))
    have h1 : ‖(s - 1) ^ (-w)‖ * ‖h s‖ * (x ^ 2 * Real.exp ((s.re - 1) * L)) ≤
        (B * Real.exp π * x ^ 2 * Real.exp ((s.re - 1) * L)) * (‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hcp (hbound s hs) (norm_nonneg _) (by positivity))
        (by positivity)).trans_eq (by ring)
    exact h1.trans <| (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
      (by simp only [K]; ring)
  have ⟨hb_int, _, ht_int⟩ := slit_edge_intervalIntegrable hr hρ hx0 w hcont
  have hhoriz_bd : ∀ {y : ℝ}, |y| = ρ →
      IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + y * I)) volume (1 - r) (1 + ρ) →
      ‖∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) + y * I)‖ ≤ 2 * M0 * F :=
    fun {y} hy hint_f ↦ (intervalIntegral.norm_integral_le_integral_norm hle_x).trans <|
    (intervalIntegral.integral_mono_on hle_x hint_f.norm ((by fun_prop : Continuous fun σ : ℝ ↦
      K * (Real.exp (3 / 2) * F * Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))))).intervalIntegrable _ _)
      fun σ hσ ↦ by
        set s : ℂ := (σ : ℂ) + y * I
        have hs_le : ‖s - 1‖ * L ≤ |L * (σ - 1)| + 1 :=
          (mul_le_mul_of_nonneg_right (show ‖s - 1‖ ≤ |σ - 1| + ρ by
            rw [show s - 1 = ((σ - 1 : ℝ) : ℂ) + y * I by simp [s]; ring]
            simpa [hy] using norm_ofReal_add_mul_I_le (σ - 1) y) hL.le).trans_eq <| by
            rw [add_mul, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL, inv_mul_cancel₀ hL.ne']
            congr 2; ring
        have hexp := exp_mul_pow_le_exp_half zero_le_one zero_le_one (show L * (σ - 1) ≤ 1 by
          have := mul_le_mul_of_nonneg_left hσ.2 hL.le
          rw [mul_add, mul_one, mul_inv_cancel₀ hL.ne'] at this; linarith) (J + 1)
        rw [show (2 * (1 : ℝ) + 1) / 2 = 3 / 2 by norm_num, mul_comm (Real.exp _)] at hexp
        refine (hpt ⟨by simpa [s] using hσ, by simpa [s] using abs_le.mp hy.le⟩
          (by simpa [s, hy] using abs_im_le_norm (s - 1))).trans ?_
        rw [show (s.re - 1) * L = L * (σ - 1) by simp [s]; ring]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hs_le _) (Real.exp_pos _).le).trans hexp)
          (by positivity)).trans <| by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      have hint_e : ∫ σ in (1 - r)..(1 + ρ), Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))) ≤
          2 * L⁻¹ * Real.exp (1 / 2) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦
          ((((((hasDerivAt_id' σ).sub_const 1).const_mul L).const_mul (1 / 2 : ℝ)).exp).const_mul
            (2 * L⁻¹)).congr_deriv (by field_simp [hL.ne']))
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          show (1 / 2 : ℝ) * (L * (1 + ρ - 1)) = 1 / 2 by
            rw [add_sub_cancel_left, mul_inv_cancel₀ hL.ne', mul_one]]
        nlinarith [Real.exp_pos ((1 / 2 : ℝ) * (L * (1 - r - 1))), inv_pos.mpr hL]
      have hexp2 : Real.exp π * (Real.exp (3 / 2) * Real.exp (1 / 2)) = Real.exp (π + 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      exact (by gcongr : K * (Real.exp (3 / 2) * (F *
        ∫ σ in (1 - r)..(1 + ρ), Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))))) ≤
        K * (Real.exp (3 / 2) * (F * (2 * L⁻¹ * Real.exp (1 / 2))))).trans_eq <| by
        simp only [K, M0]; rw [← hexp2, ← hL_pow]; ring
  have hcap_bd : ‖∫ t in (-ρ)..ρ, f (((1 + ρ : ℝ) : ℂ) + t * I)‖ ≤ 2 * M0 * F := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ f (((1 + ρ : ℝ) : ℂ) + t * I)) (C := K * Real.exp 2 * F) fun t ht ↦ by
        rw [uIoc_of_le (by linarith : -ρ ≤ ρ)] at ht; set s : ℂ := ((1 + ρ : ℝ) : ℂ) + t * I
        have hs_le : ‖s - 1‖ * L ≤ 2 := (mul_le_mul_of_nonneg_right (show ‖s - 1‖ ≤ ρ + ρ by
          rw [show s - 1 = (ρ : ℂ) + t * I by simp [s]; ring]
          have h2 := norm_ofReal_add_mul_I_le ρ t; rw [abs_of_pos hρ] at h2
          linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩]) hL.le).trans_eq <| by
            rw [add_mul, inv_mul_cancel₀ hL.ne']; norm_num
        refine (hpt ⟨by simp [s, hle_x], by simpa [s] using ⟨ht.1.le, ht.2⟩⟩
          (by simpa [s, abs_of_pos hρ] using abs_re_le_norm (s - 1))).trans ?_
        rw [show (s.re - 1) * L = 1 by simp [s, ρ, inv_mul_cancel₀ hL.ne']]
        have hF : (‖s - 1‖ * L) ^ (J + 1) ≤ F := (pow_le_pow_left₀ (by positivity) hs_le _).trans
          (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (J + 1)))
        have hexp1 : Real.exp (1 : ℝ) ≤ Real.exp (2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hF hexp1 (Real.exp_pos _).le (by positivity))
          (by simp only [K]; positivity)).trans_eq (by ring)
    rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < ρ + ρ)] at hbd
    exact hbd.trans_eq <| by simp only [K, M0, ρ]; rw [Real.exp_add, ← hL_pow]; ring
  have hbot_bd : ‖∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) - ρ * I)‖ ≤ 2 * M0 * F := by
    simpa [sub_eq_add_neg] using hhoriz_bd (y := -ρ) (by rw [abs_neg, abs_of_pos hρ])
      (by simpa [f, sub_eq_add_neg] using hb_int)
  exact (norm_stadiumKeyholeIntegral_le hbot_bd hcap_bd
    (hhoriz_bd (y := ρ) (abs_of_pos hρ) ht_int)).trans_eq <| by
    simp only [M0]; field_simp [Real.pi_ne_zero]; ring

/-- **Cauchy stadium keyhole deformation around `s = 1`** onto `slitKeyholeIntegral r ρ w x h`. -/
theorem slitKeyhole_vertical_integral_eq {r ρ c T x : ℝ} {w : ℂ} {h : ℂ → ℂ}
    (hr : 0 < r) (hρ : 0 < ρ) (hc : 1 + ρ ≤ c) (hT : ρ ≤ T) (hx : 0 < x)
    (hh : DifferentiableOn ℂ h (Icc (1 - r) c ×ℂ Icc (-T) T)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, ((c : ℂ) + t * I - 1) ^ (-w) *
        h ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + 1) =
      slitKeyholeIntegral r ρ w x h + (2 * π * I)⁻¹ *
          ((∫ σ in (1 - r)..c, ((σ : ℂ) + T * I - 1) ^ (-w) * h ((σ : ℂ) + T * I) *
              (x : ℂ) ^ ((σ : ℂ) + T * I + 1)) -
            (∫ σ in (1 - r)..c, ((σ : ℂ) - T * I - 1) ^ (-w) * h ((σ : ℂ) - T * I) *
              (x : ℂ) ^ ((σ : ℂ) - T * I + 1))) +
        ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), (((1 - r : ℝ) : ℂ) + t * I - 1) ^ (-w) *
              h (((1 - r : ℝ) : ℂ) + t * I) * (x : ℂ) ^ (((1 - r : ℝ) : ℂ) + t * I + 1)) +
            (∫ t in ρ..T, (((1 - r : ℝ) : ℂ) + t * I - 1) ^ (-w) *
              h (((1 - r : ℝ) : ℂ) + t * I) * (x : ℂ) ^ (((1 - r : ℝ) : ℂ) + t * I + 1))) := by
  have hrect : ∀ {a₁ b₁ a₂ b₂ : ℝ}, 1 - r ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ c → -T ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ T →
      (∀ s ∈ Icc a₁ b₁ ×ℂ Icc a₂ b₂, s - 1 ∈ slitPlane) →
      DifferentiableOn ℂ (fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1))
        (uIcc a₁ b₁ ×ℂ uIcc a₂ b₂) := fun {a₁ b₁ a₂ b₂} ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hslit ↦ by
    rw [uIcc_of_le hab₁, uIcc_of_le hab₂]
    have hsub : Icc a₁ b₁ ×ℂ Icc a₂ b₂ ⊆ Icc (1 - r) c ×ℂ Icc (-T) T := fun _ hz ↦
      ⟨Icc_subset_Icc ha₁ hb₁ hz.1, Icc_subset_Icc ha₂ hb₂ hz.2⟩
    exact fun s hs ↦ (((differentiableAt_id.sub (differentiableAt_const 1)).cpow_const
      (hslit s hs)).differentiableWithinAt.mul (hh.mono hsub s hs)).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).differentiableWithinAt
  simpa only [slitKeyholeIntegral_def] using vertical_integral_eq_stadiumKeyhole_add_outer
    (fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1))
    (hrect le_rfl (by linarith) le_rfl (by linarith) hT le_rfl fun _ hs ↦
      Or.inr (by simp; linarith [hs.2.1]))
    (hrect le_rfl (by linarith) le_rfl le_rfl (by linarith) (by linarith) fun _ hs ↦
      Or.inr (by simp; linarith [hs.2.2]))
    (hrect (by linarith) hc le_rfl (by linarith) (by linarith) (by linarith) fun _ hs ↦
      Or.inl (by simp; linarith [hs.1.1]))
end AnalyticNumberTheory
end
