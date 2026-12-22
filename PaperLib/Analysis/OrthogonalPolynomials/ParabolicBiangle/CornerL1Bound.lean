module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.CornerKernel

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.CesaroKernelBounds
import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductTranslate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Corner Cesàro Kernel $L^1$ Bound on the Parabolic Biangle

This module establishes the pushforward density domination for the corner kernel argument
$\xi(x, t)$ on the parabolic biangle $\Pi = \{(x_1, x_2) \in \mathbb{R}^2 : x_1^2 \le x_2 \le 1\}$
and deduces the full zu Castell–Filbir–Xu (2009) uniform $L^1(\mu_{a,b})$ bound for the corner
Cesàro $(C, \delta)$ reproducing kernel $\mathbf{K}_n^{a,b;\delta}((1, 1), \cdot)$ whenever
$a > -1$, $b > -1/2$, and $\delta > a + b + 3/2$, proved completely under standard Lean axioms.

## Main results

* `PaperLib.ParabolicBiangle.integral_parabolicCornerArg_le`: pushforward density domination
  reducing the double integral against `parabolicMeasure a b` and
  `Polynomial.jacobiWeight (a + b + 1) b` to a univariate weighted integral against
  $(1 - u)^{a + b + 1/2} (1 + u)^b$ on $[-1, 1]$.
* `PaperLib.ParabolicBiangle.castell_filbir_xu_corner_l1_bdd`: uniform $L^1(\mu_{a,b})$ bound for
  the corner Cesàro $(C, \delta)$ kernel for all $a > -1$, $b > -1/2$, and $\delta > a + b + 3/2$.

## References

* W. zu Castell, F. Filbir, and Y. Xu, *Cesàro means of Jacobi expansions on the parabolic
  biangle*, Journal of Approximation Theory 159 (2009), 167–179.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ParabolicBiangle PaperLib.Polynomial Polynomial Set
open scoped Nat Topology ENNReal

namespace PaperLib.ParabolicBiangle

private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hint : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hint hf]
  · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le

private lemma jacobiWeight_nonneg_Icc {α β t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ jacobiWeight α β t := by
  rw [jacobiWeight_def]
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    (Real.rpow_nonneg (by linarith [ht.1]) _)

private lemma intervalIntegrable_mul_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t ↦ f t * jacobiWeight α β t) volume (-1) 1 :=
  (intervalIntegrable_jacobiWeight_mul hα hβ hf).congr fun _ _ ↦ by rw [jacobiWeight_def]; ring

private lemma lintegral_Ioo_comp_affine {m : ℝ} (hm : 0 < m) (c d k : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (m * c + k) (m * d + k), f y =
      ENNReal.ofReal m * ∫⁻ x in Ioo c d, f (m * x + k) := by
  have himg : (fun x : ℝ ↦ m * x + k) '' Ioo c d = Ioo (m * c + k) (m * d + k) := by
    ext y; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
      fun hy ↦ ⟨(y - k) / m, ⟨(lt_div_iff₀ hm).mpr (by linarith [hy.1]),
        (div_lt_iff₀ hm).mpr (by linarith [hy.2])⟩, by field_simp [hm.ne']; ring⟩⟩
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo c d)
    (f := fun x : ℝ ↦ m * x + k) (f' := fun _ ↦ m) measurableSet_Ioo
    (fun x _ ↦ (((hasDerivAt_id x).const_mul m).add_const k).hasDerivWithinAt.congr_deriv
      (by ring)) (fun _ _ _ _ h ↦ mul_left_cancel₀ hm.ne' (by linarith)) f
  rw [himg] at hjac; rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [abs_of_pos hm]

private lemma lintegral_Ioi_comp_mul {m : ℝ} (hm : 0 < m) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi (0 : ℝ), f y = ENNReal.ofReal m * ∫⁻ x in Ioi (0 : ℝ), f (m * x) := by
  have himg : (fun x : ℝ ↦ m * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ mul_pos hm hx,
      fun hy ↦ ⟨y / m, div_pos hy hm, mul_div_cancel₀ y hm.ne'⟩⟩
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun x : ℝ ↦ m * x) (f' := fun _ ↦ m) measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id x).const_mul m).hasDerivWithinAt.congr_deriv (by ring))
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hm.ne' h) f
  rw [himg] at hjac; rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [abs_of_pos hm]

private lemma lintegral_Ioo_comp_sub_left (c a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (c - b) (c - a), f y = ∫⁻ x in Ioo a b, f (c - x) := by
  have himg : (fun x : ℝ ↦ c - x) '' Ioo a b = Ioo (c - b) (c - a) := by
    ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hy ↦ ⟨c - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩⟩
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo a b)
    (f := fun x : ℝ ↦ c - x) (f' := fun _ ↦ -1) measurableSet_Ioo
    (fun x _ ↦ ((hasDerivAt_id x).const_sub c).hasDerivWithinAt) (fun _ _ _ _ h ↦ by linarith) f
  rw [himg] at hjac; rw [hjac]
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp

private lemma lintegral_Ioo_rpow_one_sub {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (w ^ u * (1 - w) ^ v) =
      ENNReal.ofReal (jacobiBetaConst u v)⁻¹ := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ u * (1 - s) ^ v) volume 0 1 := by
    simpa [add_sub_cancel_right] using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := u + 1) (b := v + 1) (by linarith) (by linarith) (u := 0) (v := 1)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun s : ℝ ↦ s ^ u * (1 - s) ^ v :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi) hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_rpow_one_sub_rpow hu hv]

private lemma lintegral_Ioo_rpow_zero_one {p : ℝ} (hp : -1 < p) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ p) = ENNReal.ofReal (p + 1)⁻¹ := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hp
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u : ℝ ↦ u ^ p :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hu ↦ Real.rpow_nonneg hu.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi) hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]

private lemma lintegral_Ioo_one_sub_rpow {a R : ℝ} (ha : -1 < a) (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ w in Ioo R 1, ENNReal.ofReal ((1 - w) ^ a) =
      ENNReal.ofReal ((a + 1)⁻¹ * (1 - R) ^ (a + 1)) := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR.2
  have h1 : ∫⁻ w in Ioo R 1, ENNReal.ofReal ((1 - w) ^ a) =
      ∫⁻ s in Ioo (0 : ℝ) (1 - R), ENNReal.ofReal (s ^ a) := by
    have hsub := lintegral_Ioo_comp_sub_left 1 0 (1 - R) (fun w ↦ ENNReal.ofReal ((1 - w) ^ a))
    simp only [sub_sub_cancel, sub_zero] at hsub; exact hsub
  have h2 := lintegral_Ioo_comp_affine h1R 0 1 0 (fun s ↦ ENNReal.ofReal (s ^ a))
  simp only [mul_zero, add_zero, mul_one] at h2
  have h3 : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (((1 - R) * u) ^ a) =
      ENNReal.ofReal ((1 - R) ^ a) * ENNReal.ofReal (a + 1)⁻¹ := by
    rw [← lintegral_Ioo_rpow_zero_one ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [Real.mul_rpow h1R.le hu.1.le, ENNReal.ofReal_mul (Real.rpow_nonneg h1R.le _)]
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul h1R.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_comm (1 - R), ← Real.rpow_add_one h1R.ne', mul_comm]

private lemma lintegral_Ioi_one_rpow_neg_three_halves :
    ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-(3 / 2 : ℝ))) = ENNReal.ofReal 2 := by
  have hon := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := 1) (by norm_num) zero_lt_one
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ Real.rpow_nonneg (zero_le_one.trans hu.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hon hnn,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num

private lemma lintegral_Ioo_neg_one_one_one_sub_sq {b : ℝ} (hb : -1 / 2 < b) :
    ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (b - 1 / 2)) =
      ENNReal.ofReal (gegenbauerWeightConst b)⁻¹ := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (b - 1 / 2)) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul (α := b - 1 / 2) (β := b - 1 / 2) (f := fun _ ↦ 1)
      (by linarith) (by linarith) continuousOn_const).congr fun u hu ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        rw [mul_one, show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
          Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1])]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun u : ℝ ↦ (1 - u ^ 2) ^ (b - 1 / 2) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hu ↦
      Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hi) hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral_one_sub_sq_rpow hb]

private lemma lintegral_Ioo_split {a c b : ℝ} (hac : a < c) (hcb : c < b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a b, f x = (∫⁻ x in Ioo a c, f x) + ∫⁻ x in Ioo c b, f x := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc,
    setLIntegral_congr Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hac.le hcb.le,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma lintegral_Ioi_split_one (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), f u = (∫⁻ u in Ioo (0 : ℝ) 1, f u) + ∫⁻ u in Ioi (1 : ℝ), f u := by
  rw [setLIntegral_congr (s := Ioo (0 : ℝ) 1) Ioo_ae_eq_Ioc, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]

private lemma rpow_neg_le_of_inv_le {x c r : ℝ} (hc : 0 < c) (hcx : c⁻¹ ≤ x) (hr : 0 ≤ r) :
    x ^ (-r) ≤ c ^ r := by
  rw [show c ^ r = c⁻¹ ^ (-r) by rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]]
  exact Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hc) hcx (neg_nonpos.mpr hr)

private lemma lintegral_w_bound {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    ∃ Cw > (0 : ℝ), ∀ R ∈ Ioo (0 : ℝ) 1,
      ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - R * w) ^ (-(a + b + 1)) * w ^ b * (1 - w) ^ a) ≤
        ENNReal.ofReal (Cw * (1 - R) ^ (-max (b + 1 / 4) 0)) := by
  set α := a + b + 1; set θ := max (b + 1 / 4) 0
  have ha1 : 0 < a + 1 := by linarith
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have hb_lt_θ : b < θ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB1 : 0 < (jacobiBetaConst b a)⁻¹ := inv_pos.mpr (jacobiBetaConst_pos (by linarith) ha)
  have hB2 : 0 < (jacobiBetaConst b (θ - b - 1))⁻¹ :=
    inv_pos.mpr (jacobiBetaConst_pos (by linarith) (by linarith))
  set M_b : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ b)
  have hMb : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Cw : ℝ := (2 : ℝ) ^ max α 0 * (jacobiBetaConst b a)⁻¹ +
    M_b * (a + 1)⁻¹ + (jacobiBetaConst b (θ - b - 1))⁻¹
  have hCw_pos : 0 < Cw := by positivity
  refine ⟨Cw, hCw_pos, fun R hR ↦ ?_⟩
  have h1R : 0 < 1 - R := sub_pos.mpr hR.2; have h1R_le : 1 - R ≤ 1 := by linarith [hR.1]
  have h1_le_pow : (1 : ℝ) ≤ (1 - R) ^ (-θ) := by
    rw [Real.rpow_neg h1R.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1R θ)).mpr (Real.rpow_le_one h1R.le h1R_le hθ_nn)
  let f (w : ℝ) : ℝ := (1 - R * w) ^ (-α) * w ^ b * (1 - w) ^ a
  change ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (f w) ≤ _
  by_cases hα : α ≤ 0
  · have hstep : ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (f w) ≤
        ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (w ^ b * (1 - w) ^ a) :=
      setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ENNReal.ofReal_le_ofReal (by
        have h1 : (1 - R * w) ^ (-α) ≤ 1 := Real.rpow_le_one
          (by nlinarith [hR.1, hR.2, hw.1, hw.2]) (by nlinarith [hR.1, hw.1]) (by linarith)
        have hwb : 0 ≤ w ^ b * (1 - w) ^ a :=
          mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _)
        calc f w = (1 - R * w) ^ (-α) * (w ^ b * (1 - w) ^ a) := by dsimp only [f]; ring
          _ ≤ 1 * (w ^ b * (1 - w) ^ a) := mul_le_mul_of_nonneg_right h1 hwb
          _ = w ^ b * (1 - w) ^ a := one_mul _)
    refine hstep.trans ?_; rw [lintegral_Ioo_rpow_one_sub (by linarith) ha]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_mul_of_one_le_right hCw_pos.le h1_le_pow))
    have : (jacobiBetaConst b a)⁻¹ ≤ (2 : ℝ) ^ max α 0 * (jacobiBetaConst b a)⁻¹ :=
      le_mul_of_one_le_left hB1.le (Real.one_le_rpow one_le_two (le_max_right _ _))
    dsimp only [Cw]; linarith [mul_pos hMb (inv_pos.mpr ha1)]
  · push Not at hα
    by_cases hRhalf : R ≤ 1 / 2
    · have hstep : ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (f w) ≤
          ENNReal.ofReal ((2 : ℝ) ^ α) *
            ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (w ^ b * (1 - w) ^ a) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 - R * w) ^ (-α) ≤ (2 : ℝ) ^ α :=
          rpow_neg_le_of_inv_le zero_lt_two (by nlinarith [hR.1, hRhalf, hw.1, hw.2]) hα.le
        have hwb : 0 ≤ w ^ b * (1 - w) ^ a :=
          mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _)
        calc f w = (1 - R * w) ^ (-α) * (w ^ b * (1 - w) ^ a) := by dsimp only [f]; ring
          _ ≤ (2 : ℝ) ^ α * (w ^ b * (1 - w) ^ a) := mul_le_mul_of_nonneg_right h1 hwb
      refine hstep.trans ?_
      rw [lintegral_Ioo_rpow_one_sub (by linarith) ha, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_mul_of_one_le_right hCw_pos.le h1_le_pow))
      dsimp only [Cw]; rw [max_eq_left hα.le]; linarith [mul_pos hMb (inv_pos.mpr ha1)]
    · push Not at hRhalf; rw [lintegral_Ioo_split hR.1 hR.2]
      have hJ1 : ∫⁻ w in Ioo (0 : ℝ) R, ENNReal.ofReal (f w) ≤
          ENNReal.ofReal ((jacobiBetaConst b (θ - b - 1))⁻¹ * (1 - R) ^ (-θ)) := by
        have hmono : ∫⁻ w in Ioo (0 : ℝ) R, ENNReal.ofReal (f w) ≤
            ENNReal.ofReal ((1 - R) ^ (-θ)) *
              ∫⁻ w in Ioo (0 : ℝ) R, ENNReal.ofReal (w ^ b * (1 - w) ^ (θ - b - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1R.le _)]; refine ENNReal.ofReal_le_ofReal ?_
          have h1w : 0 < 1 - w := by linarith [hw.2, hR.2]
          have hpow1 : (1 - R * w) ^ (-α) ≤ (1 - w) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos h1w (by nlinarith [hR.2, hw.1]) (by linarith)
          have hpow2 : (1 - w) ^ (-θ) ≤ (1 - R) ^ (-θ) :=
            Real.rpow_le_rpow_of_nonpos h1R (by linarith [hw.2]) (by linarith)
          have hcomb : (1 - w) ^ (-α) * (1 - w) ^ a = (1 - w) ^ (-θ) * (1 - w) ^ (θ - b - 1) := by
            rw [← Real.rpow_add h1w, ← Real.rpow_add h1w]; congr 1; dsimp only [α]; ring
          calc f w = (1 - R * w) ^ (-α) * (w ^ b * (1 - w) ^ a) := by dsimp only [f]; ring
            _ ≤ (1 - w) ^ (-α) * (w ^ b * (1 - w) ^ a) := mul_le_mul_of_nonneg_right hpow1
                (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg h1w.le _))
            _ = (1 - w) ^ (-θ) * (w ^ b * (1 - w) ^ (θ - b - 1)) := by
                linear_combination w ^ b * hcomb
            _ ≤ (1 - R) ^ (-θ) * (w ^ b * (1 - w) ^ (θ - b - 1)) := mul_le_mul_of_nonneg_right hpow2
                (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg h1w.le _))
        have hext : ∫⁻ w in Ioo (0 : ℝ) R, ENNReal.ofReal (w ^ b * (1 - w) ^ (θ - b - 1)) ≤
            ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (w ^ b * (1 - w) ^ (θ - b - 1)) :=
          lintegral_mono_set (Ioo_subset_Ioo_right hR.2.le)
        calc _ ≤ ENNReal.ofReal ((1 - R) ^ (-θ)) *
                ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (w ^ b * (1 - w) ^ (θ - b - 1)) :=
              hmono.trans (by gcongr)
          _ = ENNReal.ofReal ((jacobiBetaConst b (θ - b - 1))⁻¹ * (1 - R) ^ (-θ)) := by
              rw [lintegral_Ioo_rpow_one_sub (by linarith) (by linarith),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg h1R.le _), mul_comm]
      have hJ2 : ∫⁻ w in Ioo R 1, ENNReal.ofReal (f w) ≤
          ENNReal.ofReal (M_b * (a + 1)⁻¹ * (1 - R) ^ (-θ)) := by
        have hmono : ∫⁻ w in Ioo R 1, ENNReal.ofReal (f w) ≤
            ENNReal.ofReal ((1 - R) ^ (-α) * M_b) *
              ∫⁻ w in Ioo R 1, ENNReal.ofReal ((1 - w) ^ a) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1R.le _) hMb.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow1 : (1 - R * w) ^ (-α) ≤ (1 - R) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos h1R (by nlinarith [hR.1, hw.2]) (by linarith)
          have hwb : w ^ b ≤ M_b := by
            by_cases hb0 : 0 ≤ b
            · exact (Real.rpow_le_one (by linarith [hRhalf,
              hw.1]) hw.2.le hb0).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
                (by linarith [hRhalf, hw.1]) (le_of_not_ge hb0)).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hpow1 hwb
            (Real.rpow_nonneg (by linarith [hRhalf, hw.1]) _) (Real.rpow_nonneg h1R.le _))
            (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _)
        refine hmono.trans ?_
        rw [lintegral_Ioo_one_sub_rpow ha hR,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h1R.le _) hMb.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcomb : (1 - R) ^ (-α) * (1 - R) ^ (a + 1) = (1 - R) ^ (-b) := by
          rw [← Real.rpow_add h1R]; congr 1; dsimp only [α]; ring
        have hpow_le : (1 - R) ^ (-b) ≤ (1 - R) ^ (-θ) :=
          Real.rpow_le_rpow_of_exponent_ge h1R h1R_le (by linarith)
        calc (1 - R) ^ (-α) * M_b * ((a + 1)⁻¹ * (1 - R) ^ (a + 1))
            = M_b * (a + 1)⁻¹ * (1 - R) ^ (-b) := by linear_combination M_b * (a + 1)⁻¹ * hcomb
          _ ≤ M_b * (a + 1)⁻¹ * (1 - R) ^ (-θ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      refine (add_le_add hJ1 hJ2).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hB2.le (Real.rpow_nonneg h1R.le _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg h1R.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hterm_nn : 0 ≤ (2 : ℝ) ^ max α 0 * (jacobiBetaConst b a)⁻¹ := by positivity
      have hrp_nn : 0 ≤ (1 - R) ^ (-θ) := Real.rpow_nonneg h1R.le _
      dsimp only [Cw]; nlinarith

private lemma lintegral_Ioi_zero_rpow_add_one {p : ℝ} (hp : -1 < p) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ p * (1 + u) ^ (-(p + 3 / 2))) ≤
      ENNReal.ofReal ((p + 1)⁻¹ + 2) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [lintegral_Ioi_split_one]
  have h1 : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ p * (1 + u) ^ (-(p + 3 / 2))) ≤
      ENNReal.ofReal (p + 1)⁻¹ := by
    rw [← lintegral_Ioo_rpow_zero_one hp]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hq : (1 + u) ^ (-(p + 3 / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith)
    exact (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hu.1.le _)).trans_eq (mul_one _)
  have h2 : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ p * (1 + u) ^ (-(p + 3 / 2))) ≤
      ENNReal.ofReal 2 := by
    rw [← lintegral_Ioi_one_rpow_neg_three_halves]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hq : (1 + u) ^ (-(p + 3 / 2)) ≤ u ^ (-(p + 3 / 2)) :=
      Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith)
    calc u ^ p * (1 + u) ^ (-(p + 3 / 2)) ≤ u ^ p * u ^ (-(p + 3 / 2)) :=
          mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hu_pos]; congr 1; ring
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (inv_nonneg.mpr hp1.le) zero_le_two]

private lemma lintegral_z1_lo_bound {b : ℝ} (hb : -1 / 2 < b) {z₂ : ℝ}
    (hz₂ : z₂ ∈ Ioo (0 : ℝ) 1) (hz₂_half : z₂ ≤ 1 / 2) :
    let θ := max (b + 1 / 4) 0
    ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
        ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - z₁) ^ (-(b + 1)) *
          (1 - (1 - z₂) / (2 * (1 - z₁))) ^ (-θ)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ * (gegenbauerWeightConst b)⁻¹ *
        (1 - z₂) ^ (-(1 / 2 : ℝ)) * z₂ ^ b) := by
  intro θ
  have hθ_nn : 0 ≤ θ := le_max_right _ _; have h1z₂ : 0 < 1 - z₂ := sub_pos.mpr hz₂.2
  have hsqrt_pos : 0 < Real.sqrt z₂ := Real.sqrt_pos.mpr hz₂.1
  have hsq : Real.sqrt z₂ ^ 2 = z₂ := Real.sq_sqrt hz₂.1.le
  have hsqrt_le : Real.sqrt z₂ ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hG : 0 < (gegenbauerWeightConst b)⁻¹ := inv_pos.mpr (gegenbauerWeightConst_pos hb)
  have h1_le_half : (1 : ℝ) ≤ (1 - z₂) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1z₂.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1z₂ _)).mpr
      (Real.rpow_le_one h1z₂.le (by linarith [hz₂.1]) (by norm_num))
  let F (z₁ : ℝ) : ℝ := (z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - z₁) ^ (-(b + 1)) *
    (1 - (1 - z₂) / (2 * (1 - z₁))) ^ (-θ)
  have hmono : ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂), ENNReal.ofReal (F z₁) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ) *
        ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂), ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b -
          1 / 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun z₁ hz₁ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have h1z₁_pow : (1 - z₁) ^ (-(b + 1)) ≤ (4 : ℝ) ^ (b + 1) :=
      rpow_neg_le_of_inv_le (by norm_num) (by linarith [hz₁.2, hsqrt_le]) (by linarith)
    have h1R_ge : (64 : ℝ)⁻¹ ≤ 1 - (1 - z₂) / (2 * (1 - z₁)) := by
      have h1R_eq : 1 - (1 - z₂) / (2 * (1 - z₁)) =
          ((1 - Real.sqrt z₂) ^ 2 + 2 * (Real.sqrt z₂ - z₁)) / (2 * (1 - z₁)) := by
        field_simp [(by linarith [hz₁.2, hsqrt_le] : 1 - z₁ ≠ 0)]; linear_combination -hsq
      rw [h1R_eq, le_div_iff₀ (by linarith [hz₁.2, hsqrt_le])]; nlinarith [hz₁.1, hz₁.2, hsqrt_le]
    have h1R_pow := rpow_neg_le_of_inv_le (by norm_num) h1R_ge hθ_nn
    have hzdiff_nn : 0 ≤ (z₂ - z₁ ^ 2) ^ (b - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [hz₁.1, hz₁.2, hsq]) _
    calc F z₁ = (z₂ - z₁ ^ 2) ^ (b - 1 / 2) *
            ((1 - z₁) ^ (-(b + 1)) * (1 - (1 - z₂) / (2 * (1 - z₁))) ^ (-θ)) := by
          dsimp only [F]; ring
      _ ≤ (z₂ - z₁ ^ 2) ^ (b - 1 / 2) * ((4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1z₁_pow h1R_pow (by positivity) (by positivity)) hzdiff_nn
      _ = (4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ * (z₂ - z₁ ^ 2) ^ (b - 1 / 2) := by ring
  have heval : ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
        ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2)) =
      ENNReal.ofReal ((gegenbauerWeightConst b)⁻¹ * z₂ ^ b) := by
    have hsub := lintegral_Ioo_comp_affine hsqrt_pos (-1) 1 0
      (fun z₁ ↦ ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2)))
    simp only [mul_neg_one, add_zero, mul_one] at hsub
    have hpull : ∫⁻ u in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((z₂ - (Real.sqrt z₂ * u) ^ 2) ^ (b - 1 / 2)) =
        ENNReal.ofReal (z₂ ^ (b - 1 / 2)) *
          ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (b - 1 / 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz₂.1.le _)]; congr 1
      rw [mul_pow, hsq, show z₂ - z₂ * u ^ 2 = z₂ * (1 - u ^ 2) by ring,
        Real.mul_rpow hz₂.1.le (by nlinarith [hu.1, hu.2])]
    rw [hsub, hpull, lintegral_Ioo_neg_one_one_one_sub_sq hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hz₂.1.le _), ← ENNReal.ofReal_mul hsqrt_pos.le]
    congr 1; rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hz₂.1,
      show (1 / 2 : ℝ) + (b - 1 / 2) = b by ring, mul_comm]
  refine hmono.trans ?_; rw [heval, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ * ((gegenbauerWeightConst b)⁻¹ * z₂ ^ b)
      ≤ (4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ * ((gegenbauerWeightConst b)⁻¹ * z₂ ^ b) *
          (1 - z₂) ^ (-(1 / 2 : ℝ)) :=
        le_mul_of_one_le_right
          (mul_nonneg (by positivity) (mul_nonneg hG.le (Real.rpow_nonneg hz₂.1.le _))) h1_le_half
    _ = _ := by ring

private lemma lintegral_z1_hi_bound {b : ℝ} (hb : -1 / 2 < b) {z₂ : ℝ}
    (hz₂ : z₂ ∈ Ioo (0 : ℝ) 1) (hz₂_half : 1 / 2 < z₂) :
    let θ := max (b + 1 / 4) 0
    let M1 := max ((1 / 2 : ℝ) ^ (b - 1 / 2)) ((2 : ℝ) ^ (b - 1 / 2))
    let M2 := max (1 : ℝ) ((2 : ℝ) ^ b); let p := b - θ - 1 / 2
    ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
        ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - z₁) ^ (-(b + 1)) *
          (1 - (1 - z₂) / (2 * (1 - z₁))) ^ (-θ)) ≤
      ENNReal.ofReal (M2 * (2 * M1 * ((p + 1)⁻¹ + 2) + (2 : ℝ) ^ (b + 1) * M1 * (b + 1 / 2)⁻¹) *
        (1 - z₂) ^ (-(1 / 2 : ℝ)) * z₂ ^ b) := by
  intro θ M1 M2 p
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have hθ_lt : θ < b + 1 / 2 := max_lt (by linarith) (by linarith)
  have hp : -1 < p := (by dsimp only [p]; linarith); have hp1 : 0 < p + 1 := (by linarith)
  have hb12 : 0 < b + 1 / 2 := (by linarith); have hM1 : 0 < M1 :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h1z₂ : 0 < 1 - z₂ := sub_pos.mpr hz₂.2; have hsqrt_pos : 0 < Real.sqrt z₂ :=
    Real.sqrt_pos.mpr hz₂.1
  have hsqrt_lt1 : Real.sqrt z₂ < 1 := (by simpa using Real.sqrt_lt_sqrt hz₂.1.le hz₂.2)
  have hsqrt_gt_half : (1 / 2 : ℝ) < Real.sqrt z₂ := (by rw [Real.lt_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt z₂ ^ 2 = z₂ := Real.sq_sqrt hz₂.1.le
  set η : ℝ := 1 - Real.sqrt z₂; have hη_pos : 0 < η := sub_pos.mpr hsqrt_lt1
  have h1_le_half : (1 : ℝ) ≤ (1 - z₂) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1z₂.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1z₂ _)).mpr
      (Real.rpow_le_one h1z₂.le (by linarith [hz₂.1]) (by norm_num))
  have hη_rpow : η ^ (-(1 / 2 : ℝ)) ≤ 2 * (1 - z₂) ^ (-(1 / 2 : ℝ)) := by
    have hle : (1 - z₂) / 2 ≤ η := by
      have : 1 - z₂ = η * (1 + Real.sqrt z₂) := by dsimp only [η]; linear_combination hsq
      nlinarith [hsqrt_lt1]
    calc η ^ (-(1 / 2 : ℝ)) ≤ ((1 - z₂) / 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hle (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - z₂) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow h1z₂.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
      _ ≤ 2 * (1 - z₂) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
            (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
            (Real.rpow_nonneg h1z₂.le _)
  have hzb_ge : (1 : ℝ) ≤ M2 * z₂ ^ b := by
    by_cases hb0 : 0 ≤ b
    · have hz : (1 / 2 : ℝ) ^ b ≤ z₂ ^ b := Real.rpow_le_rpow (by norm_num) hz₂_half.le hb0
      have : (1 : ℝ) ≤ (2 : ℝ) ^ b * z₂ ^ b := by
        calc (1 : ℝ) = (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b := by
              rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ b * z₂ ^ b := mul_le_mul_of_nonneg_left hz (by positivity)
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz₂.1 hz₂.2.le
        (le_of_not_ge hb0)).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  let F (z₁ : ℝ) : ℝ := (z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - z₁) ^ (-(b + 1)) *
    (1 - (1 - z₂) / (2 * (1 - z₁))) ^ (-θ)
  have hsub_s : ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂), ENNReal.ofReal (F z₁) =
      ∫⁻ s in Ioo (0 : ℝ) (2 * Real.sqrt z₂), ENNReal.ofReal (F (Real.sqrt z₂ - s)) := by
    have h := lintegral_Ioo_comp_sub_left (Real.sqrt z₂) 0 (2 * Real.sqrt z₂)
      (fun z₁ ↦ ENNReal.ofReal (F z₁))
    rwa [show Real.sqrt z₂ - 2 * Real.sqrt z₂ = -Real.sqrt z₂ by ring, sub_zero] at h
  have hpt_s : ∀ s ∈ Ioo (0 : ℝ) (2 * Real.sqrt z₂), F (Real.sqrt z₂ - s) ≤
      (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) * s ^ (b - θ - 1 / 2) * (η + s) ^ (θ - b - 1) :=
    fun s hs ↦ by
      dsimp only [F]
      have h1z : 1 - (Real.sqrt z₂ - s) = η + s := by dsimp only [η]; ring
      have hηs : 0 < η + s := add_pos hη_pos hs.1
      have hzdiff : z₂ - (Real.sqrt z₂ - s) ^ 2 = s * (2 * Real.sqrt z₂ - s) := by
        linear_combination -hsq
      have h1R_ge : s / (η + s) ≤ 1 - (1 - z₂) / (2 * (1 - (Real.sqrt z₂ - s))) := by
        have h1R_eq : 1 - (1 - z₂) / (2 * (1 - (Real.sqrt z₂ - s))) =
            (η ^ 2 + 2 * s) / (2 * (η + s)) := by
          rw [h1z]; field_simp [hηs.ne']; dsimp only [η]; linear_combination -hsq
        rw [h1R_eq, div_le_div_iff₀ hηs (by linarith)]; nlinarith [sq_nonneg η, hηs]
      have h1R_pow : (1 - (1 - z₂) / (2 * (1 - (Real.sqrt z₂ - s)))) ^ (-θ) ≤
          (η + s) ^ θ * s ^ (-θ) :=
        (Real.rpow_le_rpow_of_nonpos (div_pos hs.1 hηs) h1R_ge (by linarith)).trans_eq (by
          rw [Real.div_rpow hs.1.le hηs.le, Real.rpow_neg hηs.le, div_inv_eq_mul, mul_comm])
      have hmul1 : (1 - (Real.sqrt z₂ - s)) ^ (-(b + 1)) *
            (1 - (1 - z₂) / (2 * (1 - (Real.sqrt z₂ - s)))) ^ (-θ) ≤
          s ^ (-θ) * (η + s) ^ (θ - b - 1) := by
        rw [h1z] at h1R_pow ⊢
        calc (η + s) ^ (-(b + 1)) * (1 - (1 - z₂) / (2 * (η + s))) ^ (-θ)
            ≤ (η + s) ^ (-(b + 1)) * ((η + s) ^ θ * s ^ (-θ)) :=
              mul_le_mul_of_nonneg_left h1R_pow (Real.rpow_nonneg hηs.le _)
          _ = s ^ (-θ) * ((η + s) ^ (-(b + 1)) * (η + s) ^ θ) := by ring
          _ = s ^ (-θ) * (η + s) ^ (θ - b - 1) := by rw [← Real.rpow_add hηs]; congr 2; ring
      rw [hzdiff, Real.mul_rpow hs.1.le (sub_nonneg.mpr hs.2.le), mul_assoc]
      calc s ^ (b - 1 / 2) * (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) *
            ((1 - (Real.sqrt z₂ - s)) ^ (-(b + 1)) *
              (1 - (1 - z₂) / (2 * (1 - (Real.sqrt z₂ - s)))) ^ (-θ))
          ≤ s ^ (b - 1 / 2) * (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) *
            (s ^ (-θ) * (η + s) ^ (θ - b - 1)) :=
            mul_le_mul_of_nonneg_left hmul1 (mul_nonneg (Real.rpow_nonneg hs.1.le _)
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
        _ = (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) * (s ^ (b - 1 / 2) * s ^ (-θ)) *
            (η + s) ^ (θ - b - 1) := by ring
        _ = _ := by rw [← Real.rpow_add hs.1]; congr 3; ring
  have hM1_bound : ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → y ≤ 2 → y ^ (b - 1 / 2) ≤ M1 := fun y hy1 hy2 ↦ by
    by_cases h0 : 0 ≤ b - 1 / 2
    · exact (Real.rpow_le_rpow (by linarith) hy2 h0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 (le_of_not_ge h0)).trans
        (le_max_left _ _)
  change ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂), ENNReal.ofReal (F z₁) ≤ _
  rw [hsub_s, lintegral_Ioo_split hsqrt_pos (by linarith : Real.sqrt z₂ < 2 * Real.sqrt z₂)]
  have hS1 : ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt z₂), ENNReal.ofReal (F (Real.sqrt z₂ - s)) ≤
      ENNReal.ofReal (2 * M1 * ((p + 1)⁻¹ + 2) * (1 - z₂) ^ (-(1 / 2 : ℝ))) := by
    have h1 : ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt z₂), ENNReal.ofReal (F (Real.sqrt z₂ - s)) ≤
        ENNReal.ofReal M1 * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ p * (η + s) ^ (-(p + 3 / 2))) := by
      calc ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt z₂), ENNReal.ofReal (F (Real.sqrt z₂ - s))
          ≤ ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt z₂),
              ENNReal.ofReal (M1 * (s ^ p * (η + s) ^ (-(p + 3 / 2)))) := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦
              ENNReal.ofReal_le_ofReal ((hpt_s s ⟨hs.1, by linarith [hs.2]⟩).trans ?_)
            have hy := hM1_bound (2 * Real.sqrt z₂ - s) (by linarith [hs.2, hsqrt_gt_half])
              (by linarith [hs.1, hsqrt_lt1])
            rw [show θ - b - 1 = -(p + 3 / 2) by dsimp only [p]; ring]
            have hnn : 0 ≤ s ^ p * (η + s) ^ (-(p + 3 / 2)) :=
              mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [hs.1]) _)
            calc (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) * s ^ (b - θ - 1 / 2) *
                  (η + s) ^ (-(p + 3 / 2))
                = (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) * (s ^ p * (η + s) ^ (-(p + 3 / 2))) := by
                  dsimp only [p]; ring
              _ ≤ M1 * (s ^ p * (η + s) ^ (-(p + 3 / 2))) := mul_le_mul_of_nonneg_right hy hnn
        _ ≤ ENNReal.ofReal M1 * ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ p * (η + s) ^ (-(p + 3 / 2))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact (setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
              ENNReal.ofReal_mul hM1.le).le.trans (lintegral_mono_set Ioo_subset_Ioi_self)
    have hscale : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ p * (η + s) ^ (-(p + 3 / 2))) =
        ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) *
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ p * (1 + u) ^ (-(p + 3 / 2))) := by
      rw [lintegral_Ioi_comp_mul hη_pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul hη_pos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _)]
      congr 1; rw [Real.mul_rpow hη_pos.le hu.le, show η + η * u = η * (1 + u) by ring,
        Real.mul_rpow hη_pos.le (by linarith [Set.mem_Ioi.mp hu])]
      have hηcomb : η * (η ^ p * η ^ (-(p + 3 / 2))) = η ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hη_pos, mul_comm η, ← Real.rpow_add_one hη_pos.ne']; congr 1; ring
      linear_combination u ^ p * (1 + u) ^ (-(p + 3 / 2)) * hηcomb
    have h2 := lintegral_Ioi_zero_rpow_add_one hp
    calc _ ≤ ENNReal.ofReal M1 * (ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal ((p + 1)⁻¹ + 2)) := h1.trans (by rw [hscale]; gcongr)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _), ← ENNReal.ofReal_mul hM1.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc M1 * (η ^ (-(1 / 2 : ℝ)) * ((p + 1)⁻¹ + 2))
              = M1 * ((p + 1)⁻¹ + 2) * η ^ (-(1 / 2 : ℝ)) := by ring
            _ ≤ M1 * ((p + 1)⁻¹ + 2) * (2 * (1 - z₂) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hη_rpow (by positivity)
            _ = 2 * M1 * ((p + 1)⁻¹ + 2) * (1 - z₂) ^ (-(1 / 2 : ℝ)) := by ring
  have hS2 : ∫⁻ s in Ioo (Real.sqrt z₂) (2 * Real.sqrt z₂), ENNReal.ofReal (F (Real.sqrt z₂ - s)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (b + 1) * M1 * (b + 1 / 2)⁻¹ * (1 - z₂) ^ (-(1 / 2 : ℝ))) := by
    have h1 : ∫⁻ s in Ioo (Real.sqrt z₂) (2 * Real.sqrt z₂),
          ENNReal.ofReal (F (Real.sqrt z₂ - s)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (b + 1) * M1) *
          ∫⁻ s in Ioo (Real.sqrt z₂) (2 * Real.sqrt z₂),
            ENNReal.ofReal ((2 * Real.sqrt z₂ - s) ^ (b - 1 / 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hpt_s s ⟨lt_trans hsqrt_pos hs.1, hs.2⟩).trans ?_)
      have hs_ge : (1 / 2 : ℝ) ≤ s := by linarith [hs.1, hsqrt_gt_half]
      have hs_pos : 0 < s := by linarith
      have hsb := hM1_bound s hs_ge (by linarith [hs.2, hsqrt_lt1])
      have hsθ := rpow_neg_le_of_inv_le zero_lt_two (by linarith : (2 : ℝ)⁻¹ ≤ s) hθ_nn
      have hηs_pow : (η + s) ^ (θ - b - 1) ≤ (2 : ℝ) ^ (b + 1 - θ) := by
        rw [show θ - b - 1 = -(b + 1 - θ) by ring]
        exact rpow_neg_le_of_inv_le zero_lt_two (by linarith) (by linarith)
      have h2comb : (2 : ℝ) ^ θ * (2 : ℝ) ^ (b + 1 - θ) = (2 : ℝ) ^ (b + 1) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have hsp_eq : s ^ (b - θ - 1 / 2) = s ^ (b - 1 / 2) * s ^ (-θ) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      calc (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) * s ^ (b - θ - 1 / 2) * (η + s) ^ (θ - b - 1)
          = (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) *
            (s ^ (b - 1 / 2) * (s ^ (-θ) * (η + s) ^ (θ - b - 1))) := by rw [hsp_eq]; ring
        _ ≤ (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) *
            (M1 * ((2 : ℝ) ^ θ * (2 : ℝ) ^ (b + 1 - θ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsb
              (mul_le_mul hsθ hηs_pow (by positivity) (by positivity)) (by positivity) hM1.le)
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        _ = (2 : ℝ) ^ (b + 1) * M1 * (2 * Real.sqrt z₂ - s) ^ (b - 1 / 2) := by rw [h2comb]; ring
    have h2 : ∫⁻ s in Ioo (Real.sqrt z₂) (2 * Real.sqrt z₂),
          ENNReal.ofReal ((2 * Real.sqrt z₂ - s) ^ (b - 1 / 2)) ≤
        ENNReal.ofReal (b + 1 / 2)⁻¹ := by
      have hsub := lintegral_Ioo_comp_sub_left (2 * Real.sqrt z₂) 0 (Real.sqrt z₂)
        (fun s ↦ ENNReal.ofReal ((2 * Real.sqrt z₂ - s) ^ (b - 1 / 2)))
      rw [show 2 * Real.sqrt z₂ - Real.sqrt z₂ = Real.sqrt z₂ by ring, sub_zero] at hsub
      rw [hsub, setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [sub_sub_cancel]]
      refine (lintegral_mono_set (Ioo_subset_Ioo_right hsqrt_lt1.le)).trans ?_
      rw [lintegral_Ioo_rpow_zero_one (by linarith), show b - 1 / 2 + 1 = b + 1 / 2 by ring]
    calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (b + 1) * M1) * ENNReal.ofReal (b + 1 / 2)⁻¹ :=
          h1.trans (by gcongr)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) h1_le_half)
  refine (add_le_add hS1 hS2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg h1z₂.le _))
    (mul_nonneg (by positivity) (Real.rpow_nonneg h1z₂.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  set S_tot : ℝ := 2 * M1 * ((p + 1)⁻¹ + 2) + (2 : ℝ) ^ (b + 1) * M1 * (b + 1 / 2)⁻¹
  calc 2 * M1 * ((p + 1)⁻¹ + 2) * (1 - z₂) ^ (-(1 / 2 : ℝ)) +
        (2 : ℝ) ^ (b + 1) * M1 * (b + 1 / 2)⁻¹ * (1 - z₂) ^ (-(1 / 2 : ℝ))
      = S_tot * (1 - z₂) ^ (-(1 / 2 : ℝ)) := by dsimp only [S_tot]; ring
    _ ≤ S_tot * (1 - z₂) ^ (-(1 / 2 : ℝ)) * (M2 * z₂ ^ b) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) (Real.rpow_nonneg h1z₂.le _)) hzb_ge
    _ = _ := by dsimp only [S_tot]; ring

private lemma lintegral_z1_bound {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    ∃ CK > (0 : ℝ), ∀ z₂ ∈ Ioo (0 : ℝ) 1,
      ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
        ∫⁻ v in Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁))),
          ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-(a + b + 1)) * v ^ b *
            ((1 - z₂) - 2 * v * (1 - z₁)) ^ a) ≤
        ENNReal.ofReal (CK * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b) := by
  set α := a + b + 1; set θ := max (b + 1 / 4) 0; obtain ⟨Cw, hCw, hw_bnd⟩ :=
    lintegral_w_bound ha hb
  have hG : 0 < (gegenbauerWeightConst b)⁻¹ := inv_pos.mpr (gegenbauerWeightConst_pos hb)
  set M1 : ℝ := max ((1 / 2 : ℝ) ^ (b - 1 / 2)) ((2 : ℝ) ^ (b - 1 / 2))
  set M2 : ℝ := max (1 : ℝ) ((2 : ℝ) ^ b); set p : ℝ := b - θ - 1 / 2
  set C_lo : ℝ := (4 : ℝ) ^ (b + 1) * (64 : ℝ) ^ θ * (gegenbauerWeightConst b)⁻¹
  set C_hi : ℝ := M2 * (2 * M1 * ((p + 1)⁻¹ + 2) + (2 : ℝ) ^ (b + 1) * M1 * (b + 1 / 2)⁻¹)
  have hClo : 0 < C_lo := by positivity
  set CK : ℝ := Cw * (2 : ℝ) ^ (-(b + 1)) * max C_lo C_hi
  have hCK : 0 < CK := by
    have : 0 < max C_lo C_hi := lt_of_lt_of_le hClo (le_max_left _ _); positivity
  refine ⟨CK, hCK, fun z₂ hz₂ ↦ ?_⟩
  have h1z₂ : 0 < 1 - z₂ := sub_pos.mpr hz₂.2
  have hsqrt_lt1 : Real.sqrt z₂ < 1 := by simpa using Real.sqrt_lt_sqrt hz₂.1.le hz₂.2
  have hsq : Real.sqrt z₂ ^ 2 = z₂ := Real.sq_sqrt hz₂.1.le
  let R (z₁ : ℝ) : ℝ := (1 - z₂) / (2 * (1 - z₁))
  have hstep1 : ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
        ∫⁻ v in Ioo (0 : ℝ) (R z₁),
          ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-α) * v ^ b *
            ((1 - z₂) - 2 * v * (1 - z₁)) ^ a) ≤
      ENNReal.ofReal (Cw * (2 : ℝ) ^ (-(b + 1)) * (1 - z₂) ^ α) *
        ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
          ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - z₁) ^ (-(b + 1)) *
            (1 - R z₁) ^ (-θ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun z₁ hz₁ ↦ ?_
    have h1z₁ : 0 < 1 - z₁ := by linarith [hz₁.2, hsqrt_lt1]
    have hR_pos : 0 < R z₁ := div_pos h1z₂ (by linarith)
    have hR_lt1 : R z₁ < 1 := by
      rw [div_lt_one (by linarith)]
      have : 0 < (1 - Real.sqrt z₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_lt1)
      nlinarith [hsq, hz₁.2]
    have hsub := lintegral_Ioo_comp_affine hR_pos 0 1 0 (fun v ↦ ENNReal.ofReal
      ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-α) * v ^ b *
        ((1 - z₂) - 2 * v * (1 - z₁)) ^ a))
    simp only [mul_zero, add_zero, mul_one] at hsub
    have hzdiff : 0 ≤ z₂ - z₁ ^ 2 := by nlinarith [hz₁.1, hz₁.2, hsq]
    have hfac : ∫⁻ w in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - R z₁ * w) ^ (-α) *
            (R z₁ * w) ^ b * ((1 - z₂) - 2 * (R z₁ * w) * (1 - z₁)) ^ a) =
        ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * R z₁ ^ b * (1 - z₂) ^ a) *
          ∫⁻ w in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - R z₁ * w) ^ (-α) * w ^ b * (1 - w) ^ a) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hlin : (1 - z₂) - 2 * (R z₁ * w) * (1 - z₁) = (1 - z₂) * (1 - w) := by
        dsimp only [R]; field_simp [h1z₁.ne']
      rw [hlin, Real.mul_rpow hR_pos.le hw.1.le, Real.mul_rpow h1z₂.le (sub_nonneg.mpr hw.2.le)]
      ring
    have hwb := hw_bnd (R z₁) ⟨hR_pos, hR_lt1⟩
    have hmul : ENNReal.ofReal (R z₁) * (ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * R z₁ ^ b *
          (1 - z₂) ^ a) * ∫⁻ w in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - R z₁ * w) ^ (-α) * w ^ b * (1 - w) ^ a)) ≤
        ENNReal.ofReal (R z₁) * (ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * R z₁ ^ b *
          (1 - z₂) ^ a) * ENNReal.ofReal (Cw * (1 - R z₁) ^ (-θ))) := by gcongr
    rw [hsub, hfac]; refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hRpow : R z₁ * R z₁ ^ b * (1 - z₂) ^ a =
        (2 : ℝ) ^ (-(b + 1)) * (1 - z₂) ^ α * (1 - z₁) ^ (-(b + 1)) := by
      rw [mul_comm (R z₁), ← Real.rpow_add_one hR_pos.ne']; dsimp only [R]
      rw [Real.div_rpow h1z₂.le (by linarith), Real.mul_rpow zero_le_two h1z₁.le, div_eq_mul_inv,
        mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg h1z₁.le]
      have hpow_z : (1 - z₂) ^ (b + 1) * (1 - z₂) ^ a = (1 - z₂) ^ α := by
        rw [← Real.rpow_add h1z₂]; congr 1; dsimp only [α]; ring
      linear_combination (2 : ℝ) ^ (-(b + 1)) * (1 - z₁) ^ (-(b + 1)) * hpow_z
    linear_combination Cw * (z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - R z₁) ^ (-θ) * hRpow
  have hL : ∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂), ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b -
    1 / 2) *
        (1 - z₁) ^ (-(b + 1)) * (1 - R z₁) ^ (-θ)) ≤
      ENNReal.ofReal (max C_lo C_hi * (1 - z₂) ^ (-(1 / 2 : ℝ)) * z₂ ^ b) := by
    by_cases hz₂_half : z₂ ≤ 1 / 2
    · exact (lintegral_z1_lo_bound hb hz₂ hz₂_half).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg h1z₂.le _)) (Real.rpow_nonneg hz₂.1.le _)))
    · exact (lintegral_z1_hi_bound hb hz₂ (lt_of_not_ge hz₂_half)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg h1z₂.le _)) (Real.rpow_nonneg hz₂.1.le _)))
  calc _ ≤ ENNReal.ofReal (Cw * (2 : ℝ) ^ (-(b + 1)) * (1 - z₂) ^ α) *
            ENNReal.ofReal (max C_lo C_hi * (1 - z₂) ^ (-(1 / 2 : ℝ)) * z₂ ^ b) :=
          hstep1.trans (by gcongr)
    _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hzpow : (1 - z₂) ^ α * (1 - z₂) ^ (-(1 / 2 : ℝ)) = (1 - z₂) ^ (a + b + 1 / 2) := by
            rw [← Real.rpow_add h1z₂]; congr 1; dsimp only [α]; ring
          dsimp only [CK]
          linear_combination Cw * (2 : ℝ) ^ (-(b + 1)) * max C_lo C_hi * z₂ ^ b * hzpow

private lemma mem_changeVarDomain_iff (v z₁ z₂ : ℝ) :
    (v ∈ Ioo (0 : ℝ) 1 ∧ z₁ ∈ Ioo (2 * v - 1) 1 ∧ z₂ ∈ Ioo (z₁ ^ 2) (1 - 2 * v * (1 - z₁))) ↔
      (z₂ ∈ Ioo (0 : ℝ) 1 ∧ z₁ ∈ Ioo (-Real.sqrt z₂) (Real.sqrt z₂) ∧
        v ∈ Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁)))) := by
  constructor
  · rintro ⟨⟨hv0, hv1⟩, ⟨hz1_lo, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩
    have hz2_pos : 0 < z₂ := lt_of_le_of_lt (sq_nonneg z₁) hz2_lo
    have habs : |z₁| < Real.sqrt z₂ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg z₁) hz2_lo
    refine ⟨⟨hz2_pos, by nlinarith⟩, abs_lt.mp habs, ⟨hv0, ?_⟩⟩
    rw [lt_div_iff₀ (by linarith)]; linarith
  · rintro ⟨⟨hz2_pos, hz2_lt1⟩, ⟨hz1_lo, hz1_hi⟩, ⟨hv0, hv_hi⟩⟩
    have hsqrt_lt1 : Real.sqrt z₂ < 1 := by simpa using Real.sqrt_lt_sqrt hz2_pos.le hz2_lt1
    have hsq : Real.sqrt z₂ ^ 2 = z₂ := Real.sq_sqrt hz2_pos.le
    have h1z1 : 0 < 1 - z₁ := by linarith
    have hz1_sq : z₁ ^ 2 < z₂ := by nlinarith [hz1_lo, hz1_hi, hsq]
    have h2v : v * (2 * (1 - z₁)) < 1 - z₂ := (lt_div_iff₀ (by linarith)).mp hv_hi
    have hv1 : v < 1 := by
      have : 0 < (1 - Real.sqrt z₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_lt1)
      nlinarith [hsq, hz1_hi, h2v]
    have h2v_lo : 2 * v - 1 < z₁ := by
      have : 2 * v * (1 - z₁) < (1 - z₁) * (1 + z₁) := by nlinarith [hz1_sq, h2v]
      nlinarith [h1z1]
    exact ⟨⟨hv0, hv1⟩, ⟨h2v_lo, by linarith⟩, ⟨hz1_sq, by linarith⟩⟩

private lemma lintegral_parabolicBiangle_eq_iterated {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in parabolicBiangle, F x =
      ∫⁻ x₁ in Ioo (-1 : ℝ) 1, ∫⁻ x₂ in Ioo (x₁ ^ 2) 1, F (x₁, x₂) := by
  rw [← lintegral_indicator measurableSet_parabolicBiangle,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod _ (hF.indicator measurableSet_parabolicBiangle).aemeasurable]
  have hae1 : ∀ᵐ x₁ ∂volume,
      ∫⁻ x₂, parabolicBiangle.indicator F (x₁, x₂) =
        (Ioo (-1 : ℝ) 1).indicator (fun x₁ ↦ ∫⁻ x₂ in Ioo (x₁ ^ 2) 1, F (x₁, x₂)) x₁ := by
    filter_upwards [show ∀ᵐ x₁ : ℝ ∂volume, x₁ ≠ -1 by rw [ae_iff]; simp,
      show ∀ᵐ x₁ : ℝ ∂volume, x₁ ≠ 1 by rw [ae_iff]; simp] with x₁ hx1m hx1p
    by_cases hx₁ : x₁ ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx₁, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      filter_upwards [show ∀ᵐ x₂ : ℝ ∂volume, x₂ ≠ x₁ ^ 2 by rw [ae_iff]; simp,
        show ∀ᵐ x₂ : ℝ ∂volume, x₂ ≠ 1 by rw [ae_iff]; simp] with x₂ hx2a hx2b
      by_cases h2 : x₂ ∈ Ioo (x₁ ^ 2) 1
      · rw [Set.indicator_of_mem h2,
          Set.indicator_of_mem (mem_parabolicBiangle_iff.mpr ⟨h2.1.le, h2.2.le⟩)]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem]
        intro hmem; rcases mem_parabolicBiangle_iff.mp hmem with ⟨hlo, hhi⟩
        exact h2 ⟨lt_of_le_of_ne hlo (Ne.symm hx2a), lt_of_le_of_ne hhi hx2b⟩
    · rw [Set.indicator_of_notMem hx₁]
      have h0 : ∀ x₂ : ℝ, parabolicBiangle.indicator F (x₁, x₂) = 0 := fun x₂ ↦
        Set.indicator_of_notMem (fun hmem ↦ by
          have hcc := fst_mem_Icc_of_mem_parabolicBiangle hmem
          exact hx₁ ⟨lt_of_le_of_ne hcc.1 (Ne.symm hx1m), lt_of_le_of_ne hcc.2 hx1p⟩) _
      simp [h0]
  rw [lintegral_congr_ae hae1, lintegral_indicator measurableSet_Ioo]

private lemma lintegral_corner_change_of_vars {a b : ℝ} {g : ℝ → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ u, 0 ≤ g u) :
    ∫⁻ x in parabolicBiangle,
        (∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (g (parabolicCornerArg x (2 * v - 1)) *
            (1 - v) ^ (a + b + 1) * v ^ b * parabolicWeight a b x)) =
      ∫⁻ z₂ in Ioo (0 : ℝ) 1, ENNReal.ofReal (g (2 * z₂ - 1)) *
        (∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
          ∫⁻ v in Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁))),
            ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-(a + b + 1)) * v ^ b *
              ((1 - z₂) - 2 * v * (1 - z₁)) ^ a)) := by
  set α := a + b + 1
  have hmeas_xv : Measurable fun p : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (g (parabolicCornerArg p.1 (2 * p.2 - 1)) *
        (1 - p.2) ^ α * p.2 ^ b * parabolicWeight a b p.1) := by
    have hc_arg : Continuous fun p : (ℝ × ℝ) × ℝ ↦ parabolicCornerArg p.1 (2 * p.2 - 1) := by
      simp_rw [parabolicCornerArg_def]; fun_prop
    exact ((hg_m.comp hc_arg.measurable).mul (by fun_prop) |>.mul (by fun_prop) |>.mul
      ((measurable_parabolicWeight a b).comp measurable_fst)).ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas_xv.aemeasurable]
  let Φ (v z₁ z₂ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (g (2 * z₂ - 1) *
    (z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-α) * v ^ b * ((1 - z₂) - 2 * v * (1 - z₁)) ^ a)
  have hinner_v : ∫⁻ v in Ioo (0 : ℝ) 1,
        (∫⁻ x in parabolicBiangle,
          ENNReal.ofReal (g (parabolicCornerArg x (2 * v - 1)) *
            (1 - v) ^ α * v ^ b * parabolicWeight a b x)) =
      ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ z₁ in Ioo (2 * v - 1) 1,
        ∫⁻ z₂ in Ioo (z₁ ^ 2) (1 - 2 * v * (1 - z₁)), Φ v z₁ z₂ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    have h1v2 : 0 < (1 - v) ^ 2 := sq_pos_of_pos h1v
    have hmv : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (g (parabolicCornerArg x (2 * v - 1)) *
        (1 - v) ^ α * v ^ b * parabolicWeight a b x) :=
      hmeas_xv.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_parabolicBiangle_eq_iterated hmv]
    have hx2_sub : ∫⁻ x₁ in Ioo (-1 : ℝ) 1, ∫⁻ x₂ in Ioo (x₁ ^ 2) 1,
          ENNReal.ofReal (g (parabolicCornerArg (x₁, x₂) (2 * v - 1)) *
            (1 - v) ^ α * v ^ b * parabolicWeight a b (x₁, x₂)) =
        ∫⁻ x₁ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 - v) *
          ∫⁻ z₂ in Ioo ((v + (1 - v) * x₁) ^ 2) (1 - 2 * v * (1 - (v + (1 - v) * x₁))),
            Φ v (v + (1 - v) * x₁) z₂ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x₁ _ ↦ ?_
      set z₁ := v + (1 - v) * x₁; set k := z₁ ^ 2 - (1 - v) ^ 2 * x₁ ^ 2
      have haff := lintegral_Ioo_comp_affine h1v2 (x₁ ^ 2) 1 k (fun z₂ ↦ Φ v z₁ z₂)
      rw [show (1 - v) ^ 2 * x₁ ^ 2 + k = z₁ ^ 2 by dsimp only [k]; ring,
        show (1 - v) ^ 2 * 1 + k = 1 - 2 * v * (1 - z₁) by dsimp only [k, z₁]; ring] at haff
      rw [haff, ← mul_assoc, ← ENNReal.ofReal_mul h1v.le,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
      dsimp only [Φ]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      set z₂ := (1 - v) ^ 2 * x₂ + k
      have harg : parabolicCornerArg (x₁, x₂) (2 * v - 1) = 2 * z₂ - 1 := by
        rw [parabolicCornerArg_def]; dsimp only [z₂, k, z₁]; ring
      have hdiff1 : z₂ - z₁ ^ 2 = (1 - v) ^ 2 * (x₂ - x₁ ^ 2) := by dsimp only [z₂, k]; ring
      have hdiff2 : (1 - z₂) - 2 * v * (1 - z₁) = (1 - v) ^ 2 * (1 - x₂) := by
        dsimp only [z₂, k, z₁]; ring
      have hsq_rpow (r : ℝ) : ((1 - v) ^ 2) ^ r = (1 - v) ^ (2 * r) := by
        rw [← Real.rpow_natCast (1 - v) 2, ← Real.rpow_mul h1v.le]; norm_num
      have hexp : (1 - v) * (1 - v) ^ 2 * ((1 - v) ^ (2 * (b - 1 / 2)) * (1 - v) ^ (-α) *
          (1 - v) ^ (2 * a)) = (1 - v) ^ α := by
        rw [show (1 - v) * (1 - v) ^ 2 = (1 - v) ^ (3 : ℝ) by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
          ← Real.rpow_add h1v, ← Real.rpow_add h1v, ← Real.rpow_add h1v]
        congr 1; dsimp only [α]; ring
      rw [harg, hdiff1, hdiff2, parabolicWeight_def,
        Real.mul_rpow h1v2.le (sub_nonneg.mpr hx₂.1.le),
        Real.mul_rpow h1v2.le (sub_nonneg.mpr hx₂.2.le), hsq_rpow, hsq_rpow]
      linear_combination g (2 * z₂ - 1) * (x₂ - x₁ ^ 2) ^ (b - 1 / 2) * v ^ b *
        (1 - x₂) ^ a * hexp.symm
    have haff1 := lintegral_Ioo_comp_affine h1v (-1) 1 v (fun z₁ ↦
      ∫⁻ z₂ in Ioo (z₁ ^ 2) (1 - 2 * v * (1 - z₁)), Φ v z₁ z₂)
    rw [show (1 - v) * (-1) + v = 2 * v - 1 by ring, show (1 - v) * 1 + v = 1 by ring] at haff1
    rw [hx2_sub, haff1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x₁ _ ↦ by
      rw [show (1 - v) * x₁ + v = v + (1 - v) * x₁ by ring]
  rw [hinner_v]
  let S : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (2 * p.1 - 1) 1 ∧
      p.2.2 ∈ Ioo (p.2.1 ^ 2) (1 - 2 * p.1 * (1 - p.2.1))}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter <|
    ((measurableSet_lt (by fun_prop) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)).inter <|
    (measurableSet_lt (by fun_prop) (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (by fun_prop))
  let Ψ : ℝ × ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ Φ p.1 p.2.1 p.2.2
  have hΨ_meas : Measurable Ψ :=
    ((((hg_m.comp (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop) |>.mul
      (by fun_prop)).ennreal_ofReal.indicator hS_meas
  have hlhs_eq : ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ z₁ in Ioo (2 * v - 1) 1,
        ∫⁻ z₂ in Ioo (z₁ ^ 2) (1 - 2 * v * (1 - z₁)), Φ v z₁ z₂ =
      ∫⁻ v, ∫⁻ z₁, ∫⁻ z₂, Ψ (v, z₁, z₂) := by
    rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun z₁ ↦ ?_
      by_cases hz₁ : z₁ ∈ Ioo (2 * v - 1) 1
      · rw [Set.indicator_of_mem hz₁, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun z₂ ↦ ?_
        by_cases hz₂ : z₂ ∈ Ioo (z₁ ^ 2) (1 - 2 * v * (1 - z₁))
        · rw [Set.indicator_of_mem hz₂]; dsimp only [Ψ]
          rw [Set.indicator_of_mem (⟨hv, hz₁, hz₂⟩ : (v, z₁, z₂) ∈ S)]
        · rw [Set.indicator_of_notMem hz₂]; dsimp only [Ψ]
          rw [Set.indicator_of_notMem (fun h : (v, z₁, z₂) ∈ S ↦ hz₂ h.2.2)]
      · rw [Set.indicator_of_notMem hz₁]
        simp [fun z₂ ↦ Set.indicator_of_notMem (s := S) (a := (v, z₁, z₂)) (fun h ↦ hz₁ h.2.1)
          (fun p ↦ Φ p.1 p.2.1 p.2.2), Ψ]
    · rw [Set.indicator_of_notMem hv]
      simp [fun z₁ z₂ ↦ Set.indicator_of_notMem (s := S) (a := (v, z₁, z₂)) (fun h ↦ hv h.1)
        (fun p ↦ Φ p.1 p.2.1 p.2.2), Ψ]
  have hrhs_eq : ∫⁻ z₂, ∫⁻ z₁, ∫⁻ v, Ψ (v, z₁, z₂) =
      ∫⁻ z₂ in Ioo (0 : ℝ) 1, ENNReal.ofReal (g (2 * z₂ - 1)) *
        (∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
          ∫⁻ v in Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁))),
            ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-α) * v ^ b *
              ((1 - z₂) - 2 * v * (1 - z₁)) ^ a)) := by
    rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun z₂ ↦ ?_
    by_cases hz₂ : z₂ ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun z₁ ↦ ?_
      by_cases hz₁ : z₁ ∈ Ioo (-Real.sqrt z₂) (Real.sqrt z₂)
      · rw [Set.indicator_of_mem hz₁, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁)))
        · rw [Set.indicator_of_mem hv, show Ψ (v, z₁, z₂) = Φ v z₁ z₂ from
              Set.indicator_of_mem (s := S) (a := (v, z₁, z₂))
                ((mem_changeVarDomain_iff v z₁ z₂).mpr ⟨hz₂, hz₁, hv⟩) _]
          dsimp only [Φ]; rw [← ENNReal.ofReal_mul (hg_nn _)]; congr 1; ring
        · rw [Set.indicator_of_notMem hv]; dsimp only [Ψ]
          rw [Set.indicator_of_notMem (fun h : (v, z₁, z₂) ∈ S ↦
            hv ((mem_changeVarDomain_iff v z₁ z₂).mp h).2.2)]
      · rw [Set.indicator_of_notMem hz₁]
        simp [fun v ↦ Set.indicator_of_notMem (s := S) (a := (v, z₁, z₂))
          (fun h ↦ hz₁ ((mem_changeVarDomain_iff v z₁ z₂).mp h).2.1)
          (fun p ↦ Φ p.1 p.2.1 p.2.2), Ψ]
    · rw [Set.indicator_of_notMem hz₂]
      simp [fun z₁ v ↦ Set.indicator_of_notMem (s := S) (a := (v, z₁, z₂))
        (fun h ↦ hz₂ ((mem_changeVarDomain_iff v z₁ z₂).mp h).1)
        (fun p ↦ Φ p.1 p.2.1 p.2.2), Ψ]
  rw [hlhs_eq, ← hrhs_eq]
  have h1 : ∫⁻ v, ∫⁻ z₁, ∫⁻ z₂, Ψ (v, z₁, z₂) = ∫⁻ z₁, ∫⁻ v, ∫⁻ z₂, Ψ (v, z₁, z₂) :=
    lintegral_lintegral_swap ((hΨ_meas.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right').aemeasurable
  have h2 : ∫⁻ z₁, ∫⁻ v, ∫⁻ z₂, Ψ (v, z₁, z₂) = ∫⁻ z₁, ∫⁻ z₂, ∫⁻ v, Ψ (v, z₁, z₂) :=
    lintegral_congr fun z₁ ↦ lintegral_lintegral_swap
      (hΨ_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  have h3 : ∫⁻ z₁, ∫⁻ z₂, ∫⁻ v, Ψ (v, z₁, z₂) = ∫⁻ z₂, ∫⁻ z₁, ∫⁻ v, Ψ (v, z₁, z₂) :=
    lintegral_lintegral_swap ((hΨ_meas.comp (measurable_snd.prodMk
      (measurable_fst.fst.prodMk measurable_fst.snd))).lintegral_prod_right').aemeasurable
  rw [h1, h2, h3]

/-- **Pushforward density domination for `parabolicCornerArg`**: for all real `-1 < a` and
`-1 / 2 < b`, there exists a constant `C > 0` depending only on `a` and `b` such that for every
nonnegative function `g` continuous on `[-1, 1]`, the double integral of
`g (parabolicCornerArg x t) * Polynomial.jacobiWeight (a + b + 1) b t` against
`parabolicMeasure a b` is bounded by `C` times the univariate weighted integral of `g` against
`(1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b` on `[-1, 1]`. -/
theorem integral_parabolicCornerArg_le {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    ∃ C > (0 : ℝ), ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc (-1 : ℝ) 1) →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g u) →
      ∫ x, (∫ t in (-1 : ℝ)..1,
          g (parabolicCornerArg x t) * Polynomial.jacobiWeight (a + b + 1) b t)
        ∂(parabolicMeasure a b) ≤
        C * ∫ u in (-1 : ℝ)..1, g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b := by
  set α := a + b + 1; have hα : -1 < α := (by dsimp only [α]; linarith)
  have hb' : -1 < b := (by linarith); obtain ⟨CK, hCK, hK_bnd⟩ := lintegral_z1_bound ha hb
  have hc_pos := parabolicNormConst_pos ha hb
  set C : ℝ := parabolicNormConst a b * (2 : ℝ) ^ (α + b + 1) * CK *
    (2 : ℝ) ^ (-(a + 2 * b + 3 / 2))
  refine ⟨C, by positivity, fun {g} hg_cont hg_nn ↦ ?_⟩
  let g' : ℝ → ℝ := fun u ↦ g (max (-1 : ℝ) (min 1 u))
  have hg'_eq : ∀ u ∈ Icc (-1 : ℝ) 1, g' u = g u := fun u hu ↦ by
    dsimp only [g']; rw [min_eq_right hu.2, max_eq_right hu.1]
  have hg'_nn : ∀ u : ℝ, 0 ≤ g' u := fun u ↦
    hg_nn _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg'_cont : Continuous g' := hg_cont.comp_continuous (by fun_prop) fun u ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [integral_parabolicMeasure_eq ha hb]
  have hnn_outer : 0 ≤ᵐ[volume.restrict parabolicBiangle] fun x : ℝ × ℝ ↦
      (∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t) *
        parabolicWeight a b x :=
    (ae_restrict_mem measurableSet_parabolicBiangle).mono fun x hx ↦
      mul_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (hg_nn _ (parabolicCornerArg_mem_Icc hx ht)) (jacobiWeight_nonneg_Icc ht))
        (parabolicWeight_nonneg a b hx)
  have hrhs_int : IntervalIntegrable (fun u : ℝ ↦ g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b)
      volume (-1) 1 :=
    (intervalIntegrable_mul_jacobiWeight (α := a + b + 1 / 2) (β := b) (by linarith) hb'
      hg_cont).congr fun _ _ ↦ by rw [jacobiWeight_def]; ring
  have hrhs_nn : 0 ≤ ∫ u in (-1 : ℝ)..1, g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦
      mul_nonneg (mul_nonneg (hg_nn u hu) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
        (Real.rpow_nonneg (by linarith [hu.1]) _)
  suffices h_enn : ∫⁻ x in parabolicBiangle,
        ENNReal.ofReal ((∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t) *
          parabolicWeight a b x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (α + b + 1) * CK * (2 : ℝ) ^ (-(a + 2 * b + 3 / 2)) *
        ∫ u in (-1 : ℝ)..1, g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b) by
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_integral_le_lintegral_ofReal hnn_outer).trans h_enn)
    have h3 := mul_le_mul_of_nonneg_left h2 hc_pos.le
    dsimp only [C]; linarith
  have hstep_v : ∫⁻ x in parabolicBiangle,
        ENNReal.ofReal ((∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t) *
          parabolicWeight a b x) =
      ENNReal.ofReal ((2 : ℝ) ^ (α + b + 1)) * ∫⁻ x in parabolicBiangle,
        ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (g' (parabolicCornerArg x (2 * v - 1)) *
            (1 - v) ^ α * v ^ b * parabolicWeight a b x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_parabolicBiangle fun x hx ↦ ?_
    have hc_arg : Continuous (parabolicCornerArg x) := by
      rw [show parabolicCornerArg x = _ from funext (parabolicCornerArg_def x)]; fun_prop
    have hint_t : IntervalIntegrable (fun t ↦ g (parabolicCornerArg x t) * jacobiWeight α b t)
        volume (-1) 1 :=
      intervalIntegrable_mul_jacobiWeight hα hb'
        (hg_cont.comp hc_arg.continuousOn fun t ht ↦ parabolicCornerArg_mem_Icc hx ht)
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t : ℝ ↦ g (parabolicCornerArg x t) * jacobiWeight α b t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        mul_nonneg (hg_nn _ (parabolicCornerArg_mem_Icc hx ⟨ht.1.le, ht.2.le⟩))
          (jacobiWeight_nonneg_Icc ⟨ht.1.le, ht.2.le⟩)
    have ht_nn : 0 ≤ ∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (hg_nn _ (parabolicCornerArg_mem_Icc hx ht)) (jacobiWeight_nonneg_Icc ht)
    rw [ENNReal.ofReal_mul ht_nn, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hint_t)
        hnn_t,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have haff := lintegral_Ioo_comp_affine zero_lt_two 0 1 (-1)
      (fun t ↦ ENNReal.ofReal (g (parabolicCornerArg x t) * jacobiWeight α b t) *
        ENNReal.ofReal (parabolicWeight a b x))
    simp only [mul_zero, zero_add, mul_one, show (2 : ℝ) + -1 = 1 by norm_num] at haff
    rw [haff, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have ht_mem : 2 * v - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hjw : jacobiWeight α b (2 * v - 1) = (2 : ℝ) ^ (α + b) * (1 - v) ^ α * v ^ b := by
      rw [jacobiWeight_def, show 1 - (2 * v - 1) = 2 * (1 - v) by ring,
        show 1 + (2 * v - 1) = 2 * v by ring,
        Real.mul_rpow zero_le_two (sub_nonneg.mpr hv.2.le), Real.mul_rpow zero_le_two hv.1.le]
      have h2 : (2 : ℝ) ^ α * (2 : ℝ) ^ b = (2 : ℝ) ^ (α + b) :=
        (Real.rpow_add zero_lt_two _ _).symm
      linear_combination (1 - v) ^ α * v ^ b * h2
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (α + b) = (2 : ℝ) ^ (α + b + 1) := by
      rw [mul_comm, ← Real.rpow_add_one two_ne_zero]
    rw [show 2 * v + -1 = 2 * v - 1 by ring, hjw,
      ← ENNReal.ofReal_mul (mul_nonneg (hg_nn _ (parabolicCornerArg_mem_Icc hx ht_mem))
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _))
          (Real.rpow_nonneg hv.1.le _))),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
      hg'_eq _ (parabolicCornerArg_mem_Icc hx ht_mem)]
    congr 1
    linear_combination g (parabolicCornerArg x (2 * v - 1)) * (1 - v) ^ α * v ^ b *
      parabolicWeight a b x * h2pow
  rw [hstep_v, lintegral_corner_change_of_vars hg'_cont.measurable hg'_nn]
  have hstep_K : ∫⁻ z₂ in Ioo (0 : ℝ) 1, ENNReal.ofReal (g' (2 * z₂ - 1)) *
        (∫⁻ z₁ in Ioo (-Real.sqrt z₂) (Real.sqrt z₂),
          ∫⁻ v in Ioo (0 : ℝ) ((1 - z₂) / (2 * (1 - z₁))),
            ENNReal.ofReal ((z₂ - z₁ ^ 2) ^ (b - 1 / 2) * (1 - v) ^ (-α) * v ^ b *
              ((1 - z₂) - 2 * v * (1 - z₁)) ^ a)) ≤
      ENNReal.ofReal CK * ∫⁻ z₂ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (g' (2 * z₂ - 1) * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun z₂ hz₂ ↦ ?_
    have hK := hK_bnd z₂ hz₂
    calc _ ≤ ENNReal.ofReal (g' (2 * z₂ - 1)) *
              ENNReal.ofReal (CK * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b) := by gcongr
      _ = _ := by
            rw [← ENNReal.ofReal_mul (hg'_nn _), ← ENNReal.ofReal_mul hCK.le]; congr 1; ring
  have hstep_u : ∫⁻ z₂ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (g' (2 * z₂ - 1) * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(a + 2 * b + 3 / 2))) *
        ENNReal.ofReal (∫ u in (-1 : ℝ)..1, g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b) := by
    have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun u : ℝ ↦ g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b :=
      (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        mul_nonneg (mul_nonneg (hg_nn u ⟨hu.1.le, hu.2.le⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Real.rpow_nonneg (by linarith [hu.1]) _)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hrhs_int)
        hnn_u]
    have haff := lintegral_Ioo_comp_affine zero_lt_two 0 1 (-1)
      (fun u ↦ ENNReal.ofReal (g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b))
    simp only [mul_zero, zero_add, mul_one, show (2 : ℝ) + -1 = 1 by norm_num] at haff
    rw [haff, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ hz₂ ↦ ?_
    have hu_mem : 2 * z₂ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩
    rw [show 2 * z₂ + -1 = 2 * z₂ - 1 by ring, hg'_eq _ hu_mem,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 1 - (2 * z₂ - 1) = 2 * (1 - z₂) by ring, show 1 + (2 * z₂ - 1) = 2 * z₂ by ring,
      Real.mul_rpow zero_le_two (sub_nonneg.mpr hz₂.2.le), Real.mul_rpow zero_le_two hz₂.1.le]
    have h2 : (2 : ℝ) ^ (-(a + 2 * b + 3 / 2)) * 2 *
        ((2 : ℝ) ^ (a + b + 1 / 2) * (2 : ℝ) ^ b) = 1 := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add_one two_ne_zero,
        ← Real.rpow_add zero_lt_two, show -(a + 2 * b + 3 / 2) + 1 + (a + b + 1 / 2 + b) = 0 by
          ring, Real.rpow_zero]
    linear_combination g (2 * z₂ - 1) * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b * h2.symm
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (α + b + 1)) * (ENNReal.ofReal CK *
            ∫⁻ z₂ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (g' (2 * z₂ - 1) * (1 - z₂) ^ (a + b + 1 / 2) * z₂ ^ b)) := by gcongr
    _ = _ := by
          rw [hstep_u, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **zu Castell–Filbir–Xu (2009) corner Cesàro kernel $L^1$ bound**: for all real `-1 < a`,
`-1 / 2 < b`, and `a + b + 3 / 2 < δ`, the `L¹(parabolicMeasure a b)` norm of the corner
Cesàro `(C, δ)` kernel `parabolicCesaroKernel a b δ n parabolicCorner` is uniformly bounded
over all `n : ℕ`. -/
theorem castell_filbir_xu_corner_l1_bdd
    {a b δ : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (hδ : a + b + 3 / 2 < δ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      ∫ x, |parabolicCesaroKernel a b δ n parabolicCorner x| ∂(parabolicMeasure a b) ≤ C := by
  have hδ0 : 0 < δ := (by linarith); set α := a + b + 1
  have hα : -1 / 2 < α := (by dsimp only [α]; linarith); have hα' : -1 < α := (by linarith)
  have hb' : -1 < b := (by linarith); have hγ : α - 1 / 2 < δ - 1 := (by dsimp only [α]; linarith)
  obtain ⟨C₁, hC₁, hpush⟩ := integral_parabolicCornerArg_le ha hb
  obtain ⟨C₂, hC₂, hjac⟩ := exists_pos_integral_abs_jacobiCesaroKernel_weighted_le hα hb hγ
  have hjwc : 0 < jacobiWeightNormConst α b := jacobiWeightNormConst_pos hα' hb'
  set C : ℝ := max 1 (δ * jacobiWeightNormConst α b * C₁ * C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  rcases n with _ | m
  · rw [integral_parabolicMeasure_abs_parabolicCesaroKernel_zero ha hb δ]; exact le_max_left _ _
  · set n := m + 1; have hn : 1 ≤ n := Nat.succ_pos m
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcoef_le : δ / ((n : ℝ) + δ) ≤ δ * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos (by linarith)) hδ0.le
    let g : ℝ → ℝ := fun u ↦ |jacobiCesaroKernel α b (δ - 1) n 1 u|
    have hg_cont : Continuous g := by
      refine Continuous.abs ?_
      have hfun : (fun u : ℝ ↦ jacobiCesaroKernel α b (δ - 1) n 1 u) = fun u ↦
          (Ring.choose (δ - 1 + (n : ℝ)) n)⁻¹ * ∑ k ∈ range (n + 1),
            Ring.choose (δ - 1 + ((n - k : ℕ) : ℝ)) (n - k) * ((jacobiPoly ℝ α b k).eval 1 *
              (jacobiPoly ℝ α b k).eval u / normalizedJacobiNormSq α b k) :=
        funext fun u ↦ jacobiCesaroKernel_def α b (δ - 1) n 1 u
      change Continuous (fun u ↦ _); rw [hfun]; fun_prop
    have hK_cont : ContinuousOn (fun x ↦ |parabolicCesaroKernel a b δ n parabolicCorner x|)
        parabolicBiangle := by
      refine ContinuousOn.abs ?_
      change ContinuousOn (fun x ↦ parabolicCesaroKernel a b δ n parabolicCorner x) parabolicBiangle
      have hfun : (fun x : ℝ × ℝ ↦ parabolicCesaroKernel a b δ n parabolicCorner x) = fun x ↦
          (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ range (n + 1),
            Ring.choose (δ - 1 + ((n - k : ℕ) : ℝ)) (n - k) *
              parabolicSumKernel a b k parabolicCorner x :=
        funext fun x ↦ parabolicCesaroKernel_def a b δ n parabolicCorner x
      rw [hfun]; refine ContinuousOn.const_mul ?_ _; classical
      induction (range (n + 1)) using Finset.induction with
      | empty => simp [continuousOn_const]
      | insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact ((continuousOn_parabolicSumKernel_right a b k parabolicCorner).const_mul _).add ih
    have hint_lhs : Integrable (fun x ↦ |parabolicCesaroKernel a b δ n parabolicCorner x|)
        (parabolicMeasure a b) := integrable_parabolicMeasure_of_continuousOn ha hb hK_cont
    have hint_rhs : Integrable (fun x ↦ ∫ t in (-1 : ℝ)..1,
          g (parabolicCornerArg x t) * jacobiWeight α b t) (parabolicMeasure a b) := by
      have := isProbabilityMeasure_parabolicMeasure ha hb
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      have hmeas_int : AEStronglyMeasurable
          (fun x : ℝ × ℝ ↦ ∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t)
          (parabolicMeasure a b) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hjoint : StronglyMeasurable fun p : (ℝ × ℝ) × ℝ ↦
            g (parabolicCornerArg p.1 p.2) * jacobiWeight α b p.2 := by
          have hc_arg : Continuous fun p : (ℝ × ℝ) × ℝ ↦ parabolicCornerArg p.1 p.2 := by
            simp_rw [parabolicCornerArg_def]; fun_prop
          exact (hg_cont.comp hc_arg).stronglyMeasurable.mul
            (by rw [show jacobiWeight α b = fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ b from
                  funext (jacobiWeight_def α b)]
                exact (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦
                  (1 - p.2) ^ α * (1 + p.2) ^ b).stronglyMeasurable)
        exact hjoint.integral_prod_right.aestronglyMeasurable
      refine Integrable.mono' (integrable_const (Mg * (jacobiWeightNormConst α b)⁻¹)) hmeas_int ?_
      filter_upwards [ae_parabolicMeasure_mem a b] with x hx
      have hnn_x : 0 ≤ ∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
          mul_nonneg (abs_nonneg _) (jacobiWeight_nonneg_Icc ht)
      rw [Real.norm_of_nonneg hnn_x, ← intervalIntegral_jacobiWeight hα' hb',
        ← intervalIntegral.integral_const_mul]
      have hc_arg : Continuous (parabolicCornerArg x) := by
        rw [show parabolicCornerArg x = _ from funext (parabolicCornerArg_def x)]; fun_prop
      refine intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (by norm_num)
        (intervalIntegrable_mul_jacobiWeight hα' hb' (hg_cont.comp hc_arg).continuousOn)
        (intervalIntegrable_mul_jacobiWeight hα' hb' continuousOn_const)
        fun t ht ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hMg _ (parabolicCornerArg_mem_Icc hx ht)))
          (jacobiWeight_nonneg_Icc ht)
    have hae_le : ∀ᵐ x ∂(parabolicMeasure a b),
        |parabolicCesaroKernel a b δ n parabolicCorner x| ≤
          (δ / ((n : ℝ) + δ)) * jacobiWeightNormConst α b *
            ∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t := by
      filter_upwards [ae_parabolicMeasure_mem a b] with x hx
      rw [parabolicCesaroKernel_corner_eq ha hb hδ0 hx n, abs_mul, abs_mul,
        abs_of_pos (div_pos hδ0 (by positivity)), abs_of_pos hjwc]
      refine mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans_eq ?_) (by positivity)
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg_Icc ht)]
    have hstep1 : ∫ x, |parabolicCesaroKernel a b δ n parabolicCorner x| ∂(parabolicMeasure a b) ≤
        (δ / ((n : ℝ) + δ)) * jacobiWeightNormConst α b *
          ∫ x, (∫ t in (-1 : ℝ)..1, g (parabolicCornerArg x t) * jacobiWeight α b t)
            ∂(parabolicMeasure a b) := by
      rw [← MeasureTheory.integral_const_mul]
      exact integral_mono_ae hint_lhs (hint_rhs.const_mul _) hae_le
    set I_u := ∫ u in (-1 : ℝ)..1, g u * (1 - u) ^ (a + b + 1 / 2) * (1 + u) ^ b
    have hI_nn : 0 ≤ I_u := intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
        (Real.rpow_nonneg (by linarith [hu.1]) _)
    have hI_eq : I_u = ∫ u in (-1 : ℝ)..1, |jacobiCesaroKernel α b (δ - 1) n 1 u| *
        (1 - u) ^ (α - 1 / 2) * (1 + u) ^ b := by
      dsimp only [I_u]; congr 1; ext u; dsimp only [g, α]; ring_nf
    calc ∫ x, |parabolicCesaroKernel a b δ n parabolicCorner x| ∂(parabolicMeasure a b)
        ≤ (δ / ((n : ℝ) + δ)) * jacobiWeightNormConst α b * (C₁ * I_u) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hpush hg_cont.continuousOn fun _ _ ↦ abs_nonneg _) (by positivity))
      _ ≤ (δ * (n : ℝ)⁻¹) * jacobiWeightNormConst α b * (C₁ * I_u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hjwc.le)
            (mul_nonneg hC₁.le hI_nn)
      _ = δ * jacobiWeightNormConst α b * C₁ * ((n : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1,
            |jacobiCesaroKernel α b (δ - 1) n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ b) := by
          rw [hI_eq]; ring
      _ ≤ δ * jacobiWeightNormConst α b * C₁ * C₂ :=
          mul_le_mul_of_nonneg_left (hjac n hn) (by positivity)
      _ ≤ C := le_max_right _ _

end PaperLib.ParabolicBiangle
