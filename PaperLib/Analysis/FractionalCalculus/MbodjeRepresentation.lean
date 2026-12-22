module

public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Mbodje Diffusive Representation of Fractional Integrals and Power Weights

Constructs and develops the Mbodje diffusive representation for fractional powers and fractional
integrators on $\mathbb{R}$, including the Mbodje normalization constant $\mu(\alpha) =
\sin(\alpha \pi)/\pi$ and symmetric weight $w_\alpha(\xi) = |\xi|^{(2\alpha - 1)/2}$:
1. Algebraic, positivity, parity, and symmetry properties of `mbodjeConstant` and `mbodjeWeight`.
2. The Gaussian Laplace integral identity
   $\int_{\mathbb{R}} w_\alpha(\xi)^2 \mathrm{e}^{-u \xi^2}\,\mathrm{d}\xi =
   u^{-\alpha}\Gamma(\alpha)$,
   the $1 - \alpha$ dual kernel identity, and Mbodje's diffusive realization of the left-sided
   Riemann–Liouville fractional integral on compact intervals.
3. The real resolvent integral identity
   $\mu(\alpha) \int_{\mathbb{R}} w_\alpha(\xi)^2 (\xi^2 + a)^{-1}\,\mathrm{d}\xi = a^{\alpha - 1}$
   for $0 < \alpha < 1$ and $a > 0$, together with endpoint-sharpness non-integrability witnesses
   for $\alpha \le 0$ and $\alpha \ge 1$.
4. Holomorphic continuation of the complex resolvent integral to the slit plane
   $\mathbb{C} \setminus (-\infty, 0]$ via dominated differentiation under the integral sign and
   uniqueness of analytic continuation, plus a non-integrability witness at $z = -1$.

## Main declarations

- `MeasureTheory.mbodjeConstant`, `MeasureTheory.mbodjeWeight`: normalization constant and
  symmetric diffusive weight.
- `MeasureTheory.integrable_mbodjeWeight_sq_mul_exp`,
  `MeasureTheory.not_integrable_mbodjeWeight_sq_mul_exp_of_nonpos`,
  `MeasureTheory.integral_mbodjeWeight_sq_mul_exp`,
  `MeasureTheory.mbodjeConstant_mul_integral_mbodjeWeight_sq_mul_exp`,
  `MeasureTheory.mbodjeConstant_mul_integral_mbodjeWeight_one_sub_sq_mul_exp`,
  `MeasureTheory.integrable_mbodje_diffusive_state_rl`,
  `MeasureTheory.mbodje_diffusive_riemannLiouvilleIntegral`: Gaussian diffusive representation and
  diffusive realization of the Riemann–Liouville fractional integral.
- `MeasureTheory.integrable_mbodjeWeight_sq_div_sq_add`,
  `MeasureTheory.not_integrable_mbodjeWeight_sq_div_sq_add_of_nonpos`,
  `MeasureTheory.not_integrable_mbodjeWeight_sq_div_sq_add_of_one_le`,
  `MeasureTheory.memLp_mbodjeWeight_div_sqrt_sq_add`,
  `MeasureTheory.integral_mbodjeWeight_sq_div_sq_add`,
  `MeasureTheory.integral_mbodjeWeight_sq_mul_div_sq_add`: real resolvent representation and sharp
  endpoint witnesses.
- `MeasureTheory.integrable_mbodjeWeight_sq_div_sq_add_complex`,
  `MeasureTheory.not_integrable_mbodjeWeight_sq_div_sq_add_complex_neg_one`,
  `MeasureTheory.hasDerivAt_integral_mbodjeWeight_sq_div_sq_add_complex`,
  `MeasureTheory.analyticOnNhd_integral_mbodjeWeight_sq_div_sq_add_complex`,
  `MeasureTheory.integral_mbodjeWeight_sq_div_sq_add_complex`,
  `MeasureTheory.integral_mbodjeWeight_sq_mul_div_sq_add_complex`: complex slit-plane resolvent
  continuation and witness off the slit plane.

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal NNReal Real Topology

namespace MeasureTheory

/-! ### Mbodje Normalization Constant and Symmetric Diffusive Weight -/

section Definitions

/-- Mbodje normalization constant $\mu(\alpha) = \frac{\sin(\alpha \pi)}{\pi}$. -/
noncomputable def mbodjeConstant (α : ℝ) : ℝ :=
  Real.sin (α * Real.pi) / Real.pi

/-- Definitional unfolding of `MeasureTheory.mbodjeConstant`. -/
lemma mbodjeConstant_def (α : ℝ) :
    mbodjeConstant α = Real.sin (α * Real.pi) / Real.pi := rfl

/-- At $\alpha = 0$, the Mbodje normalization constant vanishes. -/
@[simp, grind =]
lemma mbodjeConstant_zero : mbodjeConstant 0 = 0 := by
  simp [mbodjeConstant_def]

/-- At $\alpha = 1$, the Mbodje normalization constant vanishes. -/
@[simp, grind =]
lemma mbodjeConstant_one : mbodjeConstant 1 = 0 := by
  simp [mbodjeConstant_def]

/-- At $\alpha = 1/2$, $\mu(1/2) = \pi^{-1}$. -/
lemma mbodjeConstant_one_half : mbodjeConstant (1 / 2) = Real.pi⁻¹ := by
  rw [mbodjeConstant_def, one_div, inv_mul_eq_div, Real.sin_pi_div_two, one_div]

/-- Simp-normal form of `mbodjeConstant_one_half` at $\alpha = 2^{-1}$. -/
@[simp, grind =]
lemma mbodjeConstant_inv_two : mbodjeConstant (2⁻¹ : ℝ) = Real.pi⁻¹ := by
  simpa only [one_div] using mbodjeConstant_one_half

/-- Symmetry of the Mbodje constant under $\alpha \mapsto 1 - \alpha$. -/
@[simp, grind =]
lemma mbodjeConstant_one_sub (α : ℝ) : mbodjeConstant (1 - α) = mbodjeConstant α := by
  rw [mbodjeConstant_def, mbodjeConstant_def, sub_mul, one_mul, Real.sin_pi_sub]

/-- Strict positivity of `mbodjeConstant α` for $0 < \alpha < 1$. -/
theorem mbodjeConstant_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < mbodjeConstant α := by
  rw [mbodjeConstant_def]
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα1)
  exact div_pos hsin Real.pi_pos

/-- Nonnegativity of `mbodjeConstant α` for $0 \le \alpha \le 1$. -/
theorem mbodjeConstant_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ mbodjeConstant α := by
  rw [mbodjeConstant_def]
  have hsin : 0 ≤ Real.sin (α * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hα0 Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le hα1)
  exact div_nonneg hsin Real.pi_pos.le

/-- Nonvanishing of `mbodjeConstant α` for $0 < \alpha < 1$. -/
lemma mbodjeConstant_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : mbodjeConstant α ≠ 0 :=
  (mbodjeConstant_pos hα0 hα1).ne'

/-- Symmetric Mbodje diffusive weight $w_\alpha(\xi) = |\xi|^{(2\alpha - 1)/2}$ on $\mathbb{R}$. -/
noncomputable def mbodjeWeight (α ξ : ℝ) : ℝ :=
  |ξ| ^ ((2 * α - 1) / 2)

/-- Definitional unfolding of `MeasureTheory.mbodjeWeight`. -/
lemma mbodjeWeight_def (α ξ : ℝ) :
    mbodjeWeight α ξ = |ξ| ^ ((2 * α - 1) / 2) := rfl

/-- Evenness of `mbodjeWeight α`. -/
@[simp, grind =]
lemma mbodjeWeight_neg (α ξ : ℝ) : mbodjeWeight α (-ξ) = mbodjeWeight α ξ := by
  simp [mbodjeWeight_def]

/-- Nonnegativity of `mbodjeWeight α ξ` for all $\alpha, \xi \in \mathbb{R}$. -/
lemma mbodjeWeight_nonneg (α ξ : ℝ) : 0 ≤ mbodjeWeight α ξ :=
  Real.rpow_nonneg (abs_nonneg ξ) _

/-- Strict positivity of `mbodjeWeight α ξ` off $\xi = 0$. -/
theorem mbodjeWeight_pos {α ξ : ℝ} (hξ : ξ ≠ 0) : 0 < mbodjeWeight α ξ :=
  Real.rpow_pos_of_pos (abs_pos.mpr hξ) _

/-- At $\xi = 0$ with $\alpha \neq 1/2$, `mbodjeWeight α 0 = 0`. -/
lemma mbodjeWeight_zero {α : ℝ} (hα : α ≠ 1 / 2) : mbodjeWeight α 0 = 0 := by
  have hexp : (2 * α - 1) / 2 ≠ 0 := by
    intro h
    apply hα
    linarith
  rw [mbodjeWeight_def, abs_zero, Real.zero_rpow hexp]

/-- At $\alpha = 1/2$, the diffusive weight is identically $1$. -/
lemma mbodjeWeight_one_half (ξ : ℝ) : mbodjeWeight (1 / 2) ξ = 1 := by
  rw [mbodjeWeight_def]
  norm_num

/-- Simp-normal form of `mbodjeWeight_one_half` at $\alpha = 2^{-1}$. -/
@[simp, grind =]
lemma mbodjeWeight_inv_two (ξ : ℝ) : mbodjeWeight (2⁻¹ : ℝ) ξ = 1 := by
  simpa only [one_div] using mbodjeWeight_one_half ξ

/-- Squaring `mbodjeWeight α ξ` removes the half-exponent:
`mbodjeWeight α ξ ^ 2 = |ξ| ^ (2 * α - 1)`. -/
@[simp, grind =]
lemma mbodjeWeight_sq (α ξ : ℝ) : (mbodjeWeight α ξ) ^ 2 = |ξ| ^ (2 * α - 1) := by
  rw [mbodjeWeight_def, ← Real.rpow_natCast (|ξ| ^ ((2 * α - 1) / 2)) 2,
    ← Real.rpow_mul (abs_nonneg ξ)]
  congr 1
  push_cast
  ring

/-- Measurability of `mbodjeWeight α`. -/
@[fun_prop]
lemma measurable_mbodjeWeight (α : ℝ) : Measurable (mbodjeWeight α) :=
  continuous_abs.measurable.pow_const _

/-- Almost-everywhere strong measurability of `mbodjeWeight α`. -/
@[fun_prop]
lemma aestronglyMeasurable_mbodjeWeight (α : ℝ) :
    AEStronglyMeasurable (mbodjeWeight α) volume :=
  (measurable_mbodjeWeight α).aestronglyMeasurable

end Definitions

/-! ### Gaussian Integral Identity and Diffusive Realization of Fractional Integrals -/

section GaussianAndFractionalIntegral

private lemma integrable_abs_rpow_mul_of_integrableOn {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun ξ : ℝ ↦ ξ ^ s * f |ξ|) (Ioi 0)) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ s * f |ξ|) volume := by
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s * f |ξ|) (Ioi 0) :=
    hf.congr_fun (fun ξ (hξ : 0 < ξ) ↦ by dsimp only; rw [abs_of_pos hξ]) measurableSet_Ioi
  have hIic : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s * f |ξ|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding fun ξ : ℝ ↦ -ξ := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hIoi
  have huniv : (Iic (0 : ℝ) ∪ Ioi 0 : Set ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← huniv]
  exact hIic.union hIoi

/-- Integrability of the Gaussian-damped Mbodje weight `(mbodjeWeight α ξ) ^ 2 * exp (-u * ξ ^ 2)`
for all $\alpha > 0$ and $u > 0$. -/
theorem integrable_mbodjeWeight_sq_mul_exp {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2)) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * α - 1) * Real.exp (-u * ξ ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hu (by linarith)
  have hcongr : (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2)) =
      fun ξ : ℝ ↦ |ξ| ^ (2 * α - 1) * Real.exp (-u * |ξ| ^ 2) := by
    ext ξ
    rw [mbodjeWeight_sq, sq_abs]
  rw [hcongr]
  refine integrable_abs_rpow_mul_of_integrableOn (f := fun y : ℝ ↦ Real.exp (-u * y ^ 2)) ?_
  simpa only [sq_abs] using hpos

/-- Sharpness witness for `integrable_mbodjeWeight_sq_mul_exp`: for $\alpha \le 0$ and $u > 0$,
the Gaussian-damped Mbodje kernel is not integrable near $\xi = 0$. -/
theorem not_integrable_mbodjeWeight_sq_mul_exp_of_nonpos {α u : ℝ} (hα : α ≤ 0) (hu : 0 < u) :
    ¬ Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2)) volume := by
  intro hint
  have hIoo : IntegrableOn (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2))
      (Ioo 0 1) := hint.integrableOn
  have hlow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * α - 1)) (Ioo 0 1) := by
    refine (hIoo.const_mul (Real.exp u)).mono'
      ((continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Ioo 0 1) ↦ Or.inl hξ.1.ne').aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hξsq : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    have hsq : -u ≤ -u * ξ ^ 2 := by nlinarith
    have hexp : Real.exp (-u) ≤ Real.exp (-u * ξ ^ 2) := Real.exp_le_exp.mpr hsq
    have hmul_exp : 1 ≤ Real.exp u * Real.exp (-u * ξ ^ 2) := by
      calc (1 : ℝ) = Real.exp u * Real.exp (-u) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp u * Real.exp (-u * ξ ^ 2) :=
            mul_le_mul_of_nonneg_left hexp (Real.exp_pos u).le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    calc ξ ^ (2 * α - 1)
        = ξ ^ (2 * α - 1) * 1 := (mul_one _).symm
      _ ≤ ξ ^ (2 * α - 1) * (Real.exp u * Real.exp (-u * ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul_exp (Real.rpow_nonneg hξ0.le _)
      _ = Real.exp u * ((mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2)) := by
          rw [mbodjeWeight_sq, abs_of_pos hξ0]; ring
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hlow
  linarith

/-- **Mbodje Gaussian integral identity**: for $\alpha > 0$ and $u > 0$,
$\int_{\mathbb{R}} w_\alpha(\xi)^2 \mathrm{e}^{-u \xi^2}\,\mathrm{d}\xi =
u^{-\alpha}\Gamma(\alpha)$. -/
theorem integral_mbodjeWeight_sq_mul_exp {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2) = u ^ (-α) * Real.Gamma α := by
  have heven : (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2)) =
      fun ξ : ℝ ↦ |ξ| ^ (2 * α - 1) * Real.exp (-u * |ξ| ^ 2) := by
    ext ξ
    rw [mbodjeWeight_sq, sq_abs]
  rw [heven, integral_comp_abs
    (f := fun ξ : ℝ ↦ ξ ^ (2 * α - 1) * Real.exp (-u * ξ ^ 2))]
  have hIoi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * α - 1) (b := u)
    zero_lt_two (by linarith) hu
  simp only [Real.rpow_two, show -((2 * α - 1) + 1) / 2 = -α by ring,
    show ((2 * α - 1) + 1) / 2 = α by ring] at hIoi
  rw [hIoi]
  ring

/-- Normalized Gaussian Laplace identity for $0 < \alpha < 1$ and $u > 0$:
$\mu(\alpha) \int_{\mathbb{R}} w_\alpha(\xi)^2 \mathrm{e}^{-u \xi^2}\,\mathrm{d}\xi =
u^{-\alpha} / \Gamma(1 - \alpha)$. -/
theorem mbodjeConstant_mul_integral_mbodjeWeight_sq_mul_exp {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 * Real.exp (-u * ξ ^ 2) =
      u ^ (-α) / Real.Gamma (1 - α) := by
  rw [integral_mbodjeWeight_sq_mul_exp hα0 hu, mbodjeConstant_def]
  have hrefl := Real.Gamma_mul_Gamma_one_sub α
  have hsin : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [mul_comm α Real.pi]
  calc (Real.sin (Real.pi * α) / Real.pi) * (u ^ (-α) * Real.Gamma α)
      = u ^ (-α) * (Real.sin (Real.pi * α) / Real.pi * Real.Gamma α) := by ring
    _ = u ^ (-α) * ((Real.Gamma α * Real.Gamma (1 - α))⁻¹ * Real.Gamma α) := by
        rw [hrefl, inv_div]
    _ = u ^ (-α) / Real.Gamma (1 - α) := by field_simp

/-- Dual Gaussian Laplace representation of the Riemann–Liouville kernel: for $0 < \alpha < 1$
and $u > 0$,
$\mu(\alpha) \int_{\mathbb{R}} w_{1 - \alpha}(\xi)^2 \mathrm{e}^{-u \xi^2}\,\mathrm{d}\xi =
\frac{u^{\alpha - 1}}{\Gamma(\alpha)}$. -/
theorem mbodjeConstant_mul_integral_mbodjeWeight_one_sub_sq_mul_exp {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-u * ξ ^ 2) =
      u ^ (α - 1) / Real.Gamma α := by
  have h := mbodjeConstant_mul_integral_mbodjeWeight_sq_mul_exp (sub_pos.mpr hα1)
    (sub_lt_self 1 hα0) hu
  rw [mbodjeConstant_one_sub, sub_sub_cancel, neg_sub] at h
  exact h

private lemma integrable_mbodje_rl_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hax : a ≤ x) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a x)) :
    Integrable (Function.uncurry fun (t : ℝ) (ξ : ℝ) ↦
      (mbodjeWeight (1 - α) ξ) ^ 2 • (Real.exp (-(x - t) * ξ ^ 2) • f t))
      ((volume.restrict (Ioo a x)).prod volume) := by
  have hcomp : IsCompact (Icc a x) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (continuous_norm.comp_continuousOn hf)
  set C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hbound : ∀ t ∈ Ioo a x, ‖f t‖ ≤ C := fun t ht ↦
    (le_trans (mem_upperBounds.1 hM _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
      (le_max_left M 0))
  have haes : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (ξ : ℝ) ↦
      (mbodjeWeight (1 - α) ξ) ^ 2 • (Real.exp (-(x - t) * ξ ^ 2) • f t))
      ((volume.restrict (Ioo a x)).prod volume) := by
    have hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1)
        ((volume.restrict (Ioo a x)).prod volume) :=
      (hf.aestronglyMeasurable_of_subset_isCompact hcomp measurableSet_Ioo
        Ioo_subset_Icc_self).comp_fst
    have hweight : Measurable (fun p : ℝ × ℝ ↦ (mbodjeWeight (1 - α) p.2) ^ 2) :=
      ((measurable_mbodjeWeight (1 - α)).pow_const 2).comp measurable_snd
    have hexp : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-(x - p.1) * p.2 ^ 2)) :=
      (((measurable_const.sub measurable_fst).neg.mul (measurable_snd.pow_const 2)).exp)
    exact (hweight.aestronglyMeasurable.smul (hexp.aestronglyMeasurable.smul hf_meas))
  rw [integrable_prod_iff haes]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    refine ((integrable_mbodjeWeight_sq_mul_exp (sub_pos.mpr hα1) hxt).smul_const (f t)).congr
      (ae_of_all _ fun ξ ↦ ?_)
    simp [smul_smul]
  · have hnorm_int : IntegrableOn (fun t : ℝ ↦ C * ((x - t) ^ (α - 1) * Real.Gamma (1 - α)))
        (Ioo a x) := by
      have hpow : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
          (a := 0) (b := x - a)).comp_sub_left x
        simpa [sub_zero, sub_sub_cancel] using h0.symm
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp hpow).mul_const
        (Real.Gamma (1 - α))).const_mul C
    obtain ⟨g, hg_meas, hg_ae⟩ := haes.norm.integral_prod_right'
    refine hnorm_int.mono' (hg_meas.aestronglyMeasurable.congr hg_ae.symm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have hcalc : (∫ ξ : ℝ, ‖(mbodjeWeight (1 - α) ξ) ^ 2 •
        (Real.exp (-(x - t) * ξ ^ 2) • f t)‖) ≤
        C * ((x - t) ^ (α - 1) * Real.Gamma (1 - α)) := by
      calc (∫ ξ : ℝ, ‖(mbodjeWeight (1 - α) ξ) ^ 2 • (Real.exp (-(x - t) * ξ ^ 2) • f t)‖)
          = ∫ ξ : ℝ, ((mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-(x - t) * ξ ^ 2)) * ‖f t‖ := by
            refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
            dsimp only
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
        _ = (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-(x - t) * ξ ^ 2)) * ‖f t‖ :=
            integral_mul_const _ _
        _ ≤ (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-(x - t) * ξ ^ 2)) * C := by
            refine mul_le_mul_of_nonneg_left (hbound t ht) ?_
            exact integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        _ = C * ((x - t) ^ (α - 1) * Real.Gamma (1 - α)) := by
            rw [integral_mbodjeWeight_sq_mul_exp (sub_pos.mpr hα1) hxt, neg_sub, mul_comm]
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hcalc

/-- Integrability of the Mbodje diffusive frequency integral representing the left-sided
Riemann–Liouville fractional integral on $(a, x)$. -/
theorem integrable_mbodje_diffusive_state_rl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hax : a ≤ x)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a x)) :
    Integrable (fun ξ : ℝ ↦
      (mbodjeWeight (1 - α) ξ) ^ 2 • ∫ t in Ioo a x, Real.exp (-(x - t) * ξ ^ 2) • f t)
      volume := by
  have hprod := integrable_mbodje_rl_prod hα0 hα1 hax hf
  refine hprod.integral_prod_right.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  rw [integral_smul]

/-- **Mbodje diffusive representation of the Riemann–Liouville fractional integral**: for
$0 < \alpha < 1$, $a \le x$, and $f \in C([a, x]; E)$ into a real Banach space $E$,
\[
  \mu(\alpha) \int_{\mathbb{R}} w_{1 - \alpha}(\xi)^2
    \left(\int_a^x \mathrm{e}^{-(x - t)\xi^2} f(t)\,\mathrm{d}t\right)\mathrm{d}\xi
  = \int_a^x \frac{(x - t)^{\alpha - 1}}{\Gamma(\alpha)} f(t)\,\mathrm{d}t.
\] -/
theorem mbodje_diffusive_riemannLiouvilleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α a x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hax : a ≤ x)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a x)) :
    mbodjeConstant α •
        ∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 •
          ∫ t in Ioo a x, Real.exp (-(x - t) * ξ ^ 2) • f t =
      ∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • f t := by
  have hprod := integrable_mbodje_rl_prod hα0 hα1 hax hf
  have hswap := integral_integral_swap hprod
  have hLHS : (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 •
      ∫ t in Ioo a x, Real.exp (-(x - t) * ξ ^ 2) • f t) =
      ∫ t in Ioo a x, (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-(x - t) * ξ ^ 2)) •
        f t := by
    calc (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 •
          ∫ t in Ioo a x, Real.exp (-(x - t) * ξ ^ 2) • f t)
        = ∫ ξ : ℝ, ∫ t in Ioo a x,
            (mbodjeWeight (1 - α) ξ) ^ 2 • (Real.exp (-(x - t) * ξ ^ 2) • f t) := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          exact (integral_smul _ _).symm
      _ = ∫ t in Ioo a x, ∫ ξ : ℝ,
            (mbodjeWeight (1 - α) ξ) ^ 2 • (Real.exp (-(x - t) * ξ ^ 2) • f t) := hswap.symm
      _ = ∫ t in Ioo a x,
            (∫ ξ : ℝ, (mbodjeWeight (1 - α) ξ) ^ 2 * Real.exp (-(x - t) * ξ ^ 2)) • f t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          simp_rw [smul_smul, integral_smul_const]
  rw [hLHS, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [smul_smul, mbodjeConstant_mul_integral_mbodjeWeight_one_sub_sq_mul_exp hα0 hα1
    (sub_pos.mpr ht.2)]

end GaussianAndFractionalIntegral

/-! ### Real Resolvent Representation on $(0, \infty)$ -/

section RealResolvent

/-- Integrability of `(mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)` on $\mathbb{R}$ for $0 < \alpha < 1$
and $a > 0$. -/
theorem integrable_mbodjeWeight_sq_div_sq_add {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * α - 1) / (ξ ^ 2 + a)) (Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_div_sq_add_sq (s := 2 * α) (t := √a)
      (by linarith) (by linarith) (Real.sqrt_pos.mpr ha).ne'
    simpa only [Real.sq_sqrt ha.le] using h
  have hcongr : (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) =
      fun ξ : ℝ ↦ |ξ| ^ (2 * α - 1) * (|ξ| ^ 2 + a)⁻¹ := by
    ext ξ
    rw [mbodjeWeight_sq, sq_abs, div_eq_mul_inv]
  rw [hcongr]
  refine integrable_abs_rpow_mul_of_integrableOn (f := fun y : ℝ ↦ (y ^ 2 + a)⁻¹) ?_
  simpa only [sq_abs, ← div_eq_mul_inv] using hpos

/-- Endpoint sharpness at $\alpha \le 0$: `(mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)` fails to be
integrable near $\xi = 0$. -/
theorem not_integrable_mbodjeWeight_sq_div_sq_add_of_nonpos {α a : ℝ}
    (hα : α ≤ 0) (ha : 0 < a) :
    ¬ Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) volume := by
  intro hint
  have hIoo : IntegrableOn (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) (Ioo 0 1) :=
    hint.integrableOn
  have hlow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * α - 1)) (Ioo 0 1) := by
    refine (hIoo.const_mul (1 + a)).mono'
      ((continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Ioo 0 1) ↦ Or.inl hξ.1.ne').aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hξsq : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    have hden : ξ ^ 2 + a ≤ 1 + a := by linarith
    have hden_pos : 0 < ξ ^ 2 + a := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    calc ξ ^ (2 * α - 1)
        = (ξ ^ 2 + a) * (ξ ^ (2 * α - 1) / (ξ ^ 2 + a)) := by field_simp
      _ ≤ (1 + a) * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) := by
          rw [mbodjeWeight_sq, abs_of_pos hξ0]
          exact mul_le_mul_of_nonneg_right hden (div_nonneg (Real.rpow_nonneg hξ0.le _) hden_pos.le)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hlow
  linarith

/-- Endpoint sharpness at $1 \le \alpha$: `(mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)` fails to be
integrable at infinity. -/
theorem not_integrable_mbodjeWeight_sq_div_sq_add_of_one_le {α a : ℝ}
    (hα : 1 ≤ α) (ha : 0 < a) :
    ¬ Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) volume := by
  intro hint
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a))
      (Ioi (max 1 a)) := hint.integrableOn
  have hlow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * α - 3)) (Ioi (max 1 a)) := by
    refine (hIoi.const_mul 2).mono'
      ((continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Ioi (max 1 a)) ↦
        Or.inl (lt_of_lt_of_le (by positivity : (0 : ℝ) < max 1 a) hξ.le).ne').aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ1 : 1 < ξ := lt_of_le_of_lt (le_max_left 1 a) hξ
    have hξa : a < ξ := lt_of_le_of_lt (le_max_right 1 a) hξ
    have hξ0 : 0 < ξ := zero_lt_one.trans hξ1
    have hden : ξ ^ 2 + a ≤ 2 * ξ ^ 2 := by
      have ha_sq : a ≤ ξ ^ 2 := le_trans hξa.le (le_self_pow₀ hξ1.le two_ne_zero)
      linarith
    have hpow_eq : ξ ^ (2 * α - 3) * ξ ^ 2 = ξ ^ (2 * α - 1) := by
      rw [← Real.rpow_natCast ξ 2, ← Real.rpow_add hξ0]
      congr 1
      push_cast
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    calc ξ ^ (2 * α - 3)
        = (2 * ξ ^ 2) * (ξ ^ (2 * α - 3) / (2 * ξ ^ 2)) := by field_simp
      _ = 2 * (ξ ^ (2 * α - 1) / (2 * ξ ^ 2)) := by
          rw [← hpow_eq]; field_simp
      _ ≤ 2 * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) := by
          rw [mbodjeWeight_sq, abs_of_pos hξ0]
          gcongr
  rw [integrableOn_Ioi_rpow_iff (by positivity)] at hlow
  linarith

/-- The normalized resolvent factor `ξ ↦ mbodjeWeight α ξ / √(ξ ^ 2 + a)` lies in $L^2(\mathbb{R})$
for $0 < \alpha < 1$ and $a > 0$. -/
theorem memLp_mbodjeWeight_div_sqrt_sq_add {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    MemLp (fun ξ : ℝ ↦ mbodjeWeight α ξ / Real.sqrt (ξ ^ 2 + a)) 2 volume := by
  have haes : AEStronglyMeasurable (fun ξ : ℝ ↦ mbodjeWeight α ξ / Real.sqrt (ξ ^ 2 + a))
      volume :=
    ((measurable_mbodjeWeight α).div
      ((continuous_pow 2 |>.add continuous_const).sqrt.measurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haes]
  refine (integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 ha).congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- **Real Mbodje resolvent identity**: for $0 < \alpha < 1$ and $a > 0$,
\[
  \mu(\alpha) \int_{\mathbb{R}} \frac{w_\alpha(\xi)^2}{\xi^2 + a}\,\mathrm{d}\xi = a^{\alpha - 1}.
\] -/
theorem integral_mbodjeWeight_sq_div_sq_add {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a) = a ^ (α - 1) := by
  have heven : (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) =
      fun ξ : ℝ ↦ |ξ| ^ (2 * α - 1) / (|ξ| ^ 2 + a) := by
    ext ξ
    rw [mbodjeWeight_sq, sq_abs]
  rw [heven, integral_comp_abs (f := fun ξ : ℝ ↦ ξ ^ (2 * α - 1) / (ξ ^ 2 + a))]
  have hIoi := TauCeti.integral_rpow_div_sq_add_sq (s := 2 * α) (by linarith) (by linarith) (√a)
  simp only [Real.sq_sqrt ha.le] at hIoi
  have habs_sqrt : |√a| ^ (2 * α - 2) = a ^ (α - 1) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg a), Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have hsin_eq : Real.sin (Real.pi * (2 * α) / 2) = Real.sin (α * Real.pi) := by
    congr 1
    ring
  rw [habs_sqrt, hsin_eq] at hIoi
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα1)
  rw [hIoi, mbodjeConstant_def]
  field_simp [hsin_pos.ne', Real.pi_pos.ne']

/-- Real Mbodje representation of the positive power $a^\alpha$ for $0 < \alpha < 1$ and $a > 0$. -/
theorem integral_mbodjeWeight_sq_mul_div_sq_add {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    mbodjeConstant α * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 * (a / (ξ ^ 2 + a)) = a ^ α := by
  have hcongr : (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 * (a / (ξ ^ 2 + a))) =
      fun ξ : ℝ ↦ a * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a)) := by
    ext ξ; ring
  rw [hcongr, integral_const_mul, ← mul_assoc, mul_comm (mbodjeConstant α) a, mul_assoc,
    integral_mbodjeWeight_sq_div_sq_add hα0 hα1 ha, ← Real.rpow_one_add' ha.le]
  · congr 1; ring
  · linarith

end RealResolvent

/-! ### Complex Slit-Plane Resolvent Representation -/

section ComplexResolvent

private lemma exists_pos_forall_mem_ball_mul_one_add_sq_le_norm_sq_add {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    ∃ c > 0, ∀ w ∈ Metric.ball z c, ∀ ξ : ℝ, c * (1 + ξ ^ 2) ≤ ‖(ξ : ℂ) ^ 2 + w‖ := by
  obtain ⟨c, hc, hbound⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  refine ⟨c, hc, fun w hw ξ ↦ ?_⟩
  have h : c * (1 + ξ ^ 2) ≤ ‖w + ((ξ ^ 2 : ℝ) : ℂ)‖ := hbound w hw ⟨ξ ^ 2, sq_nonneg ξ⟩
  simpa only [Complex.ofReal_pow, add_comm w ((ξ : ℂ) ^ 2)] using h

/-- Integrability of the complex Mbodje resolvent kernel
$\xi \mapsto w_\alpha(\xi)^2 / (\xi^2 + z)$ on $\mathbb{R}$ for $0 < \alpha < 1$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem integrable_mbodjeWeight_sq_div_sq_add_complex {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Integrable (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z)) volume := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_sq_le_norm_sq_add hz
  have hdom := (integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul c⁻¹
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z)) :=
      (Complex.continuous_ofReal.measurable.comp ((measurable_mbodjeWeight α).pow_const 2)).div
        ((Complex.continuous_ofReal.pow 2).add continuous_const).measurable
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun ξ ↦ ?_
    have hlow := hbound z (Metric.mem_ball_self hc) ξ
    have hpos_den : 0 < c * (1 + ξ ^ 2) := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    calc (mbodjeWeight α ξ) ^ 2 * ‖(ξ : ℂ) ^ 2 + z‖⁻¹
        ≤ (mbodjeWeight α ξ) ^ 2 * (c * (1 + ξ ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos_den hlow) (sq_nonneg _)
      _ = c⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by
          rw [mul_inv, add_comm 1 (ξ ^ 2)]; ring

/-- Sharpness witness off the slit plane: at $z = -1 \notin \mathbb{C} \setminus (-\infty, 0]$,
the complex Mbodje resolvent kernel fails to be integrable near $\xi = 1$. -/
theorem not_integrable_mbodjeWeight_sq_div_sq_add_complex_neg_one (α : ℝ) :
    ¬ Integrable (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (-1)))
      volume := by
  intro hint
  have hIcc : IntervalIntegrable
      (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (-1))) volume (1 / 2) 2 :=
    hint.intervalIntegrable
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
    (a := 1 / 2) (b := 2) ?_ (by norm_num) (by rw [uIcc_of_le (by norm_num)]; norm_num) hIcc
  set m : ℝ := min ((1 / 2 : ℝ) ^ (2 * α - 1)) ((2 : ℝ) ^ (2 * α - 1))
  have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
  refine Asymptotics.IsBigO.of_bound (3 / m) ?_
  have hmem : Ioo (1 / 2 : ℝ) 2 ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hmem, self_mem_nhdsWithin] with ξ ⟨hξ12, hξ2⟩ hξ_ne
  have hξ0 : 0 < ξ := by linarith
  have hξ_sub_ne : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ_ne
  have hm_le : m ≤ (mbodjeWeight α ξ) ^ 2 := by
    rw [mbodjeWeight_sq, abs_of_pos hξ0]
    rcases le_total 0 (2 * α - 1) with hexp | hexp
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow (by norm_num) hξ12.le hexp)
    · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos hξ0 hξ2.le hexp)
  have hfac : (ξ : ℂ) ^ 2 + (-1) = (((ξ - 1) * (ξ + 1) : ℝ) : ℂ) := by
    push_cast; ring
  have hden_pos : 0 < |ξ - 1| * (ξ + 1) := mul_pos (abs_pos.mpr hξ_sub_ne) (by linarith)
  rw [hfac, norm_inv, Real.norm_eq_abs, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
    abs_of_pos (by linarith : 0 < ξ + 1)]
  calc |ξ - 1|⁻¹
      = (ξ + 1) * (|ξ - 1| * (ξ + 1))⁻¹ := by
          rw [mul_inv, mul_comm (ξ + 1), mul_assoc, inv_mul_cancel₀ (by linarith : ξ + 1 ≠ 0),
            mul_one]
    _ ≤ 3 * (|ξ - 1| * (ξ + 1))⁻¹ := by gcongr; linarith
    _ = (3 / m) * (m / (|ξ - 1| * (ξ + 1))) := by field_simp
    _ ≤ (3 / m) * ((mbodjeWeight α ξ) ^ 2 / (|ξ - 1| * (ξ + 1))) := by gcongr

/-- Complex derivative of the Mbodje resolvent integral on the slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_integral_mbodjeWeight_sq_div_sq_add_complex {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w))
      (-∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z) ^ 2) z := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_ball_mul_one_add_sq_le_norm_sq_add hz
  have hne (w : ℂ) (hw : w ∈ Metric.ball z c) (ξ : ℝ) : (ξ : ℂ) ^ 2 + w ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le (by positivity) (hbound w hw ξ)
  have hmeas (w : ℂ) : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w)) volume :=
    ((Complex.continuous_ofReal.measurable.comp ((measurable_mbodjeWeight α).pow_const 2)).div
      ((Complex.continuous_ofReal.pow 2).add continuous_const).measurable).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun ξ : ℝ ↦ -(((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z) ^ 2) volume :=
    ((Complex.continuous_ofReal.measurable.comp ((measurable_mbodjeWeight α).pow_const 2)).neg.div
      (((Complex.continuous_ofReal.pow 2).add continuous_const).pow
        2).measurable).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (ξ : ℝ) ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w))
    (F' := fun (w : ℂ) (ξ : ℝ) ↦ -(((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w) ^ 2)
    (bound := fun ξ : ℝ ↦ (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)))
    (Metric.ball_mem_nhds z hc) (Eventually.of_forall hmeas)
    (integrable_mbodjeWeight_sq_div_sq_add_complex hα0 hα1 hz) hmeas'
    (ae_of_all _ fun ξ w hw ↦ ?_)
    ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 zero_lt_one).const_mul (c ^ 2)⁻¹)
    (ae_of_all _ fun ξ w hw ↦ ?_)
  · simpa only [neg_div, integral_neg] using key.2
  · have hlow := hbound w hw ξ
    have h1ξ : 1 ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
    have hden_le : c ^ 2 * (ξ ^ 2 + 1) ≤ ‖(ξ : ℂ) ^ 2 + w‖ ^ 2 := by
      calc c ^ 2 * (ξ ^ 2 + 1) = c ^ 2 * (1 + ξ ^ 2) := by rw [add_comm]
        _ ≤ c ^ 2 * (1 + ξ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)
        _ = (c * (1 + ξ ^ 2)) ^ 2 := by ring
        _ ≤ ‖(ξ : ℂ) ^ 2 + w‖ ^ 2 := by gcongr
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_pow,
      div_eq_mul_inv]
    calc (mbodjeWeight α ξ) ^ 2 * (‖(ξ : ℂ) ^ 2 + w‖ ^ 2)⁻¹
        ≤ (mbodjeWeight α ξ) ^ 2 * (c ^ 2 * (ξ ^ 2 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden_le) (sq_nonneg _)
      _ = (c ^ 2)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + 1)) := by
          rw [mul_inv]; ring
  · have hinv : HasDerivAt (fun w : ℂ ↦ ((ξ : ℂ) ^ 2 + w)⁻¹) (-(((ξ : ℂ) ^ 2 + w) ^ 2)⁻¹) w :=
      (((hasDerivAt_id w).const_add ((ξ : ℂ) ^ 2)).inv (hne w hw ξ)).congr_deriv (by
        simp only [id_eq, neg_div, one_div])
    simpa only [div_eq_mul_inv, mul_neg, neg_mul, neg_div] using
      hinv.const_mul (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ)

/-- Holomorphy of the complex Mbodje resolvent integral on `Complex.slitPlane`. -/
theorem analyticOnNhd_integral_mbodjeWeight_sq_div_sq_add_complex {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z))
      Complex.slitPlane :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1
      hz).differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane

/-- **Complex slit-plane Mbodje resolvent identity**: for $0 < \alpha < 1$ and every
$z \in \mathbb{C} \setminus (-\infty, 0]$,
\[
  \mu(\alpha) \int_{\mathbb{R}} \frac{w_\alpha(\xi)^2}{\xi^2 + z}\,\mathrm{d}\xi = z^{\alpha - 1}.
\] -/
theorem integral_mbodjeWeight_sq_div_sq_add_complex {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ((mbodjeConstant α : ℝ) : ℂ) *
        ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z) =
      z ^ ((α - 1 : ℝ) : ℂ) := by
  have hL : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ((mbodjeConstant α : ℝ) : ℂ) *
        ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + w))
      Complex.slitPlane :=
    analyticOnNhd_const.mul (analyticOnNhd_integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1)
  have hR : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ ((α - 1 : ℝ) : ℂ)) Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_id.cpow_const hw).differentiableWithinAt)
      Complex.isOpen_slitPlane
  refine hL.eqOn_slitPlane_of_ofReal_pos_eq hR (fun a ha ↦ ?_) hz
  have hreal := integral_mbodjeWeight_sq_div_sq_add hα0 hα1 ha
  have hlift : (∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + (a : ℂ))) =
      ((∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + a) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    push_cast
    rfl
  rw [hlift, ← Complex.ofReal_mul, hreal, Complex.ofReal_cpow ha.le]

/-- Complex slit-plane Mbodje representation of $z^\alpha$ for $0 < \alpha < 1$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem integral_mbodjeWeight_sq_mul_div_sq_add_complex {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ((mbodjeConstant α : ℝ) : ℂ) *
        ∫ ξ : ℝ, (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) * (z / ((ξ : ℂ) ^ 2 + z)) =
      z ^ (α : ℂ) := by
  have hcongr : (fun ξ : ℝ ↦ (((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) * (z / ((ξ : ℂ) ^ 2 + z))) =
      fun ξ : ℝ ↦ z * ((((mbodjeWeight α ξ) ^ 2 : ℝ) : ℂ) / ((ξ : ℂ) ^ 2 + z)) := by
    ext ξ; ring
  rw [hcongr, integral_const_mul, ← mul_assoc, mul_comm ((mbodjeConstant α : ℝ) : ℂ) z, mul_assoc,
    integral_mbodjeWeight_sq_div_sq_add_complex hα0 hα1 hz]
  conv_lhs => lhs; rw [← Complex.cpow_one z]
  rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz)]
  congr 1
  push_cast
  ring

end ComplexResolvent

end MeasureTheory
