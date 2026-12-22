module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sectorial Bromwich Contour Deformation and Hankel $O(t^{-(1 + 2\alpha)})$ Decay

Develops complex fractional-power sectorial estimates and Bromwich contour deformation theorems
for functions $F : \mathbb{C} \to \mathbb{C}$ holomorphic on the cut sector
$\{s \in \mathbb{C} \setminus (-\infty, 0] : \mathrm{Re}(s^\alpha) > 0\}$ ($0 < \alpha < 1$):

1. **Fractional-power sectorial lemmas (`Complex`)**: open-right-half-plane and sectorial lower
   bounds on $\mathrm{Re}(s^\alpha)$, and openness of the cut sector
   $\{s \in \mathbb{C} \setminus (-\infty, 0] : \mathrm{Re}(s^\alpha) > 0\}$.
2. **Imaginary-axis shift (`Complex.verticalLineIntegral_eq_im_axis`)**: deforms the vertical
   Bromwich integral along $\mathrm{Re}\,s = a > 0$ onto the imaginary axis by Cauchy's rectangle
   theorem and dominated convergence.
3. **Hankel ray decay (`Complex.hankel_decay_of_sector`)**: deforms the half-imaginary-axis integral
   onto a log-polar Hankel ray $\arg s = \varphi \in (\pi/2, \pi)$ with $\alpha\varphi < \pi/2$,
   proving the sharp $O(t^{-(1 + 2\alpha)})$ real-part decay rate from the $O(|s|^{2\alpha})$
   expansion of $F(s) - c_0$ at $0$.

## Main declarations

* `Complex.re_cpow_pos_of_re_pos`, `Complex.cpow_re_ge_cos_of_abs_arg_le`,
  `Complex.isOpen_sector_slitPlane`
* `Complex.verticalLineIntegral_eq_im_axis`
* `Complex.hankel_decay_of_sector`

## References

* Soura Sana, Bankim C. Mandal, *Dirichlet-Neumann Waveform Relaxation Algorithm for Time
  Fractional Diffusion Equation in Heterogeneous Media*, arXiv:2301.12909 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Section 1: Fractional-Power Sectorial Bounds and Openness -/

/-- Positivity of `(s ^ (α : ℂ)).re` on `{s : ℂ | 0 < s.re}` for `0 < α < 1`. -/
theorem re_cpow_pos_of_re_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {s : ℂ} (hs : 0 < s.re) :
    0 < (s ^ (α : ℂ)).re := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have harg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  rw [Complex.cpow_ofReal_re]
  have hcos : 0 < Real.cos (s.arg * α) := by
    rw [← Real.cos_abs]
    have hlt : |s.arg * α| < π / 2 := by rw [abs_mul, abs_of_pos hα₀]; nlinarith [Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (s.arg * α), Real.pi_pos], hlt⟩
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α) hcos

/-- Sectorial lower bound `Real.cos (α * φ) * ‖s‖ ^ α ≤ (s ^ (α : ℂ)).re` for `|s.arg| ≤ φ`
with `α * φ < π / 2`. -/
theorem cpow_re_ge_cos_of_abs_arg_le {α φ : ℝ} (hα₀ : 0 < α) (hαφ : α * φ < π / 2)
    {s : ℂ} (_hs0 : s ≠ 0) (hsφ : |s.arg| ≤ φ) :
    Real.cos (α * φ) * ‖s‖ ^ α ≤ (s ^ (α : ℂ)).re ∧
      0 < Real.cos (α * φ) ∧ ‖s ^ (α : ℂ)‖ = ‖s‖ ^ α := by
  have hφ₀ : 0 ≤ φ := (abs_nonneg s.arg).trans hsφ
  have hcos_pos : 0 < Real.cos (α * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαφ⟩
  have hle : Real.cos (α * φ) ≤ Real.cos (s.arg * α) := by
    rw [← Real.cos_abs (s.arg * α)]
    have hmul_abs : |s.arg * α| ≤ α * φ := by rw [abs_mul, abs_of_pos hα₀]; nlinarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hmul_abs
  exact ⟨by rw [Complex.cpow_ofReal_re]; nlinarith [Real.rpow_nonneg (norm_nonneg s) α],
    hcos_pos, Complex.norm_cpow_real s α⟩

/-- Openness of the cut sector `{s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re}`. -/
theorem isOpen_sector_slitPlane (α : ℝ) :
    IsOpen {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re} := by
  rw [isOpen_iff_mem_nhds]
  intro s ⟨hs1, hs2⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ (z ^ (α : ℂ)).re) s :=
    Complex.continuous_re.continuousAt.comp
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const hs1).continuousAt
  exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hs1)
    (hcont.eventually (Ioi_mem_nhds hs2))

/-! ### Section 2: Imaginary-Axis Shift and Sectorial Hankel Decay -/

private lemma integrable_exp_neg_abs_rpow {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Integrable (fun y : ℝ ↦ Real.exp (-κ * |y| ^ α)) volume := by
  have hi1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * |y| ^ α)) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := α) (b := κ) (by norm_num) hα
      hκ).congr_fun (fun y hy ↦ by simp [abs_of_pos hy, neg_mul]) measurableSet_Ioi
  have hi2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * |y| ^ α)) (Iio 0) volume := by
    have hc := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hi1
    exact (hc.congr_fun (fun y _ ↦ by simp [abs_neg]) (by
      rw [show (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp]
      exact measurableSet_Iio)).mono_set fun y hy ↦ by simp [mem_Iio.mp hy]
  have hi3 : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * |y| ^ α)) (Ici 0) volume :=
    (hi1.union (integrableOn_singleton (μ := volume) (x := (0 : ℝ)) (hx := by simp))).mono_set
      fun y hy ↦ by rcases (mem_Ici.mp hy).eq_or_lt with rfl | hy' <;> simp [*]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]; exact hi2.union hi3

/-- Cauchy deformation of a vertical Bromwich integral along `Re s = a > 0` onto the imaginary
axis `s = i y`. -/
theorem verticalLineIntegral_eq_im_axis {α C₁ κ r₀ M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₁ : 0 < C₁) (hκ : 0 < κ) (_hr₀ : 0 < r₀) (hM : 0 < M) {F : ℂ → ℂ} {t a : ℝ} (ht : 0 < t)
    (ha : 0 < a)
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re})
    (hF_tail : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ π / 2 → r₀ ≤ ‖s‖ →
      ‖F s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α))
    (hF_bd : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ π / 2 → ‖F s‖ ≤ M) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s) =
      (1 / (2 * (π : ℂ))) * ∫ y : ℝ, Complex.exp ((I * (y : ℂ)) * (t : ℂ)) * F (I * (y : ℂ)) := by
  let U : Set ℂ := {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re}
  have hU_open : IsOpen U := isOpen_sector_slitPlane α
  let g : ℝ → ℝ := fun y ↦
    Real.exp (a * t) * if |y| < r₀ then M else C₁ * Real.exp (-κ * |y| ^ α)
  have hg_meas : Measurable g := by
    refine measurable_const.mul (Measurable.ite (measurableSet_lt continuous_abs.measurable
      measurable_const) measurable_const ?_)
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.pow_const α)))
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun y : ℝ ↦ Real.exp (a * t) * (if |y| < r₀ then M else 0)) volume := by
      have : (fun y : ℝ ↦ Real.exp (a * t) * (if |y| < r₀ then M else 0)) =
          (Ioo (-r₀) r₀).indicator (fun _ ↦ Real.exp (a * t) * M) := by
        ext y; by_cases hy : |y| < r₀
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), indicator_of_mem (abs_lt.mp hy)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero,
            indicator_of_notMem (mt abs_lt.mpr hy)]
      rw [this, integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (a * t) * (C₁ * Real.exp (-κ * |y| ^ α)))
        volume := by
      simpa only [mul_assoc] using
        ((integrable_exp_neg_abs_rpow hα₀ hκ).const_mul C₁).const_mul (Real.exp (a * t))
    refine (h1.add h2).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [g]; split_ifs <;> positivity)]
    dsimp [g]; split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hunif : ∀ {x y : ℝ}, 0 ≤ x → x ≤ a → (x : ℂ) + (y : ℂ) * I ≠ 0 →
      ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) * (t : ℂ)) * F ((x : ℂ) + (y : ℂ) * I)‖ ≤ g y := by
    intro x y hx hxa hs0
    let s : ℂ := (x : ℂ) + (y : ℂ) * I
    have hre_nn : 0 ≤ s.re := by simpa [s] using hx
    have harg : |s.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre_nn
    have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ ≤ Real.exp (a * t) := by
      rw [Complex.norm_exp, show (s * (t : ℂ)).re = x * t by simp [s]]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hy_norm : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    rw [norm_mul]; dsimp [g]
    split_ifs with hyr
    · exact mul_le_mul hexp_le (hF_bd s hs0 harg) (norm_nonneg _) (Real.exp_pos _).le
    · have hrs : r₀ ≤ ‖s‖ := (not_lt.mp hyr).trans hy_norm
      have hexp_F : Real.exp (-κ * ‖s‖ ^ α) ≤ Real.exp (-κ * |y| ^ α) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow (abs_nonneg y) hy_norm hα₀.le])
      exact mul_le_mul hexp_le
        ((hF_tail s hs0 harg hrs).trans (mul_le_mul_of_nonneg_left hexp_F hC₁.le))
        (norm_nonneg _) (Real.exp_pos _).le
  have hint_line : ∀ c : ℝ, 0 < c → c ≤ a →
      Integrable (fun y : ℝ ↦ Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        F ((c : ℂ) + (y : ℂ) * I)) volume := fun c hc hca ↦ by
    have hcont : Continuous fun y : ℝ ↦ Complex.exp (((c : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        F ((c : ℂ) + (y : ℂ) * I) := by
      refine (Complex.continuous_exp.comp (by fun_prop)).mul
        (continuous_iff_continuousAt.mpr fun y ↦ ?_)
      have hsU : (c : ℂ) + (y : ℂ) * I ∈ U :=
        ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hc])),
          re_cpow_pos_of_re_pos hα₀ hα₁ (by simp [hc])⟩
      have hg : ContinuousAt (fun z : ℝ ↦ (c : ℂ) + (z : ℂ) * I) y :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ContinuousAt.comp (f := fun z : ℝ ↦ (c : ℂ) + (z : ℂ) * I)
        ((hF_diff _ hsU).differentiableAt (hU_open.mem_nhds hsU)).continuousAt hg
    refine hg_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hs0 : (c : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact hunif hc.le hca hs0
  have hshift : ∀ {ε : ℝ}, 0 < ε → ε ≤ a →
      verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s) =
        verticalLineIntegral ε (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s) := by
    intro ε hε hεa
    have hcauchy : ∀ Y : ℝ,
        (∫ x in ε..a, Complex.exp (((x : ℂ) + (-Y : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + (-Y : ℂ) * I)) -
        (∫ x in ε..a, Complex.exp (((x : ℂ) + (Y : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + (Y : ℂ) * I)) +
        I • (∫ y in -Y..Y, Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((a : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in -Y..Y, Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((ε : ℂ) + (y : ℂ) * I)) = 0 := fun Y ↦ by
      have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun s ↦ Complex.exp (s * (t : ℂ)) * F s) ⟨ε, -Y⟩ ⟨a, Y⟩ fun s hs ↦ by
          have hre : ε ≤ s.re := by
            have := hs.1; rw [uIcc_of_le hεa] at this; exact this.1
          have hsU : s ∈ U := ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (hε.trans_le hre)),
            re_cpow_pos_of_re_pos hα₀ hα₁ (hε.trans_le hre)⟩
          exact ((Complex.differentiableAt_exp.comp s
            ((differentiableAt_id (𝕜 := ℂ)).mul_const (t : ℂ))).differentiableWithinAt).mul
              ((hF_diff s hsU).differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt
      simpa using hr
    have hhoriz_lim : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        Tendsto (fun Y : ℝ ↦ ∫ x in ε..a,
          Complex.exp (((x : ℂ) + ((σ * Y : ℝ) : ℂ) * I) * (t : ℂ)) *
            F ((x : ℂ) + ((σ * Y : ℝ) : ℂ) * I)) atTop (𝓝 0) := fun σ hσ ↦ by
      refine squeeze_zero_norm' ?_ (by
        have hexp : Tendsto (fun Y : ℝ ↦ Real.exp (-κ * Y ^ α)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hκ)
            (tendsto_rpow_atTop hα₀))
        simpa using hexp.const_mul ((a - ε) * (Real.exp (a * t) * C₁)))
      filter_upwards [eventually_ge_atTop (max r₀ 1)] with Y hY
      have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hY)
      have hYr₀ : r₀ ≤ Y := le_trans (le_max_left _ _) hY
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := a)
        (C := Real.exp (a * t) * C₁ * Real.exp (-κ * Y ^ α))
        (f := fun x : ℝ ↦ Complex.exp (((x : ℂ) + ((σ * Y : ℝ) : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + ((σ * Y : ℝ) : ℂ) * I)) fun x hx ↦ by
        rw [uIoc_of_le hεa] at hx
        have hs0 : (x : ℂ) + ((σ * Y : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hx.1]
        have h1 := hunif (hε.le.trans hx.1.le) hx.2 hs0
        have hsy : |σ * Y| = Y := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hY0]
        dsimp only [g] at h1
        rw [hsy, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hYr₀)), ← mul_assoc] at h1
        exact h1
      rw [abs_of_nonneg (sub_nonneg.mpr hεa), neg_mul] at hbd
      exact hbd.trans_eq (by ring)
    have htop := hhoriz_lim 1 (Or.inl rfl)
    have hbot := hhoriz_lim (-1) (Or.inr rfl)
    have hva : Tendsto (fun Y : ℝ ↦ I • ∫ y in -Y..Y,
        Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) * F ((a : ℂ) + (y : ℂ) * I))
        atTop (𝓝 (I • ∫ y : ℝ, Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((a : ℂ) + (y : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral (hint_line a ha le_rfl)
        tendsto_neg_atTop_atBot tendsto_id).const_smul I
    have hvε : Tendsto (fun Y : ℝ ↦ I • ∫ y in -Y..Y,
        Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) * F ((ε : ℂ) + (y : ℂ) * I))
        atTop (𝓝 (I • ∫ y : ℝ, Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((ε : ℂ) + (y : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral (hint_line ε hε hεa)
        tendsto_neg_atTop_atBot tendsto_id).const_smul I
    have hlim0 : Tendsto (fun Y : ℝ ↦
        (∫ x in ε..a, Complex.exp (((x : ℂ) + (-Y : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + (-Y : ℂ) * I)) -
        (∫ x in ε..a, Complex.exp (((x : ℂ) + (Y : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + (Y : ℂ) * I)) +
        I • (∫ y in -Y..Y, Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((a : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in -Y..Y, Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((ε : ℂ) + (y : ℂ) * I)))
        atTop (𝓝 (0 - 0 + I • (∫ y : ℝ, Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((a : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ, Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((ε : ℂ) + (y : ℂ) * I)))) :=
      (((by simpa using hbot : Tendsto (fun Y : ℝ ↦ ∫ x in ε..a,
        Complex.exp (((x : ℂ) + (-Y : ℂ) * I) * (t : ℂ)) *
          F ((x : ℂ) + (-Y : ℂ) * I)) atTop (𝓝 0)).sub
        (by simpa using htop)).add hva).sub hvε
    have heq0 := tendsto_nhds_unique (hlim0.congr fun Y ↦ hcauchy Y) tendsto_const_nhds
    simp only [sub_zero, zero_add, smul_eq_mul] at heq0
    have heq_I : I * ((∫ y : ℝ, Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        F ((a : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, Complex.exp (((ε : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((ε : ℂ) + (y : ℂ) * I))) = 0 := by linear_combination heq0
    have heq_int := sub_eq_zero.mp ((mul_eq_zero.mp heq_I).resolve_left Complex.I_ne_zero)
    rw [verticalLineIntegral_def, verticalLineIntegral_def, heq_int]
  let ε : ℕ → ℝ := fun n ↦ min a (1 / ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ lt_min ha (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ a := fun n ↦ min_le_left _ _
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat).congr
      (fun _ ↦ rfl) |>.mono_right (by rw [min_eq_right ha.le])
  have hdom : Tendsto (fun n : ℕ ↦ ∫ y : ℝ,
      Complex.exp (((ε n : ℂ) + (y : ℂ) * I) * (t : ℂ)) * F ((ε n : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, Complex.exp ((I * (y : ℂ)) * (t : ℂ)) * F (I * (y : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hint_line (ε n) (hε_pos n) (hε_le n)).aestronglyMeasurable) hg_int
      (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · exact hunif (hε_pos n).le (hε_le n) fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hε_pos n]
    · have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff, show {y : ℝ | ¬y ≠ 0} = {0} by ext; simp]; exact Real.volume_singleton
      filter_upwards [hae] with y hy
      have hsU : I * (y : ℂ) ∈ U := by
        have harg : (I * (y : ℂ)).arg = if 0 < y then π / 2 else -(π / 2) := by
          by_cases hy0 : 0 < y
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h), mul_comm,
              Complex.arg_ofReal_mul hy0 I, Complex.arg_I]
          · have hyn : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]
            have : I * (y : ℂ) = (-y : ℝ) * (-I) := by push_cast; ring
            rw [this]; simpa [Complex.arg_neg_I] using
              Complex.arg_ofReal_mul (by linarith : 0 < -y) (-I)
        have hcos : 0 < ((I * (y : ℂ)) ^ (α : ℂ)).re := by
          have hs0 : I * (y : ℂ) ≠ 0 :=
            mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
          rw [Complex.cpow_ofReal_re]
          refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α) ?_
          have hcos' : 0 < Real.cos (π / 2 * α) :=
            Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          split_ifs at harg <;> simp [harg, neg_mul, Real.cos_neg, hcos']
        exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hy)), hcos⟩
      have hF_cont : ContinuousAt F (I * (y : ℂ)) :=
        ((hF_diff _ hsU).differentiableAt (hU_open.mem_nhds hsU)).continuousAt
      have hlim_arg : Tendsto (fun n : ℕ ↦ (ε n : ℂ) + (y : ℂ) * I) atTop (𝓝 (I * (y : ℂ))) := by
        have := (Complex.continuous_ofReal.tendsto 0 |>.comp hε_tend).add
          (tendsto_const_nhds (x := (y : ℂ) * I))
        simpa [zero_add, mul_comm] using this
      exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const)).mul
        hF_cont).tendsto.comp hlim_arg
  have heq_seq : ∀ n : ℕ, verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s) =
      (1 / (2 * (π : ℂ))) * ∫ y : ℝ, Complex.exp (((ε n : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        F ((ε n : ℂ) + (y : ℂ) * I) := fun n ↦ by
    rw [hshift (hε_pos n) (hε_le n), verticalLineIntegral_def]
  exact tendsto_nhds_unique tendsto_const_nhds
    ((hdom.const_mul (1 / (2 * (π : ℂ)))).congr fun n ↦ (heq_seq n).symm)

private lemma integral_cexp_mul_Ioi_of_re_neg {c : ℂ} (hc : c.re < 0) :
    (∫ r in Ioi (0 : ℝ), Complex.exp (c * (r : ℂ))) = -c⁻¹ := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hint : IntegrableOn (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi hc 0).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by
        rw [Complex.norm_exp, show (c * (r : ℂ)).re = c.re * r by simp])
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
      (Complex.exp (c * (r : ℂ))) r := fun r _ ↦
    ((((hasDerivAt_id r).ofReal_comp.const_mul c).cexp.div_const c)).congr_deriv (by simp [hc0])
  have htend : Tendsto (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c) atTop (𝓝 0) :=
    squeeze_zero_norm (fun x ↦ by
      rw [norm_div, Complex.norm_exp, show (c * (x : ℂ)).re = c.re * x by simp]) (by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hc tendsto_id)).div_const ‖c‖)
  simpa [hc0, div_eq_mul_inv] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

private lemma tendsto_self_mul_exp_neg_rpow {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-κ * R ^ α)) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil (1 / α)
  have hk_ge : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil (1 / α))
  have hlim : Tendsto (fun R : ℝ ↦ κ ^ (-k : ℤ) *
      ((κ * R ^ α) ^ k * Real.exp (-(κ * R ^ α)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Tendsto.const_mul_atTop hκ (tendsto_rpow_atTop hα))).const_mul (κ ^ (-k : ℤ))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hpow_le : R ≤ (R ^ α) ^ k := by
    calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ R ^ ((k : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hR hk_ge
      _ = (R ^ α) ^ k := by
          rw [mul_comm, Real.rpow_mul hR_pos.le, Real.rpow_natCast]
  have hmul_eq : (R ^ α) ^ k = κ ^ (-k : ℤ) * (κ * R ^ α) ^ k := by
    rw [mul_pow, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hκ k).ne', one_mul]
  rw [Real.norm_of_nonneg (mul_nonneg hR_pos.le (Real.exp_pos _).le)]
  calc R * Real.exp (-κ * R ^ α)
      ≤ (R ^ α) ^ k * Real.exp (-κ * R ^ α) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = κ ^ (-k : ℤ) * ((κ * R ^ α) ^ k * Real.exp (-(κ * R ^ α))) := by
        rw [hmul_eq, neg_mul]; ring

/-- Sectorial Hankel $O(t^{-(1 + 2\alpha)})$ decay estimate for the real part of a Bromwich
vertical-line integral when $F(s) - c_0 = O(|s|^{2\alpha})$ near $s = 0$ on a sector
$|\arg s| \le \varphi \in (\pi/2, \pi)$ with $\alpha\varphi < \pi/2$. -/
theorem hankel_decay_of_sector {α C₁ κ r₀ M C₂ c₀ t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₁ : 0 < C₁) (hκ : 0 < κ) (hr₀ : 0 < r₀) (hM : 0 < M) (hC₂ : 0 < C₂)
    (ht : 0 < t) (ha : 0 < a) {F : ℂ → ℂ} {φ : ℝ} (hφ1 : π / 2 < φ) (hφ2 : φ < π)
    (hαφ : α * φ < π / 2)
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re})
    (hF_tail : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → r₀ ≤ ‖s‖ →
      ‖F s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α))
    (hF_bd : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖F s‖ ≤ M)
    (hF_zero : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖F s - (c₀ : ℂ)‖ ≤ C₂ * ‖s‖ ^ (2 * α))
    (hF_conj : ∀ s : ℂ, s ∈ Complex.slitPlane → F (starRingEnd ℂ s) = starRingEnd ℂ (F s)) :
    |(verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s)).re| ≤
      (C₂ * Real.Gamma (2 * α + 1) / (π * (-Real.cos φ) ^ (2 * α + 1))) *
        t ^ (-(1 + 2 * α)) := by
  let U : Set ℂ := {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re}
  have hU_open : IsOpen U := isOpen_sector_slitPlane α
  have hpi2_le : π / 2 ≤ φ := hφ1.le
  have hcos_neg : Real.cos φ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ1 (by linarith [Real.pi_pos])
  have him_axis := verticalLineIntegral_eq_im_axis hα₀ hα₁ hC₁ hκ hr₀ hM ht ha hF_diff
    (fun s hs0 harg ↦ hF_tail s hs0 (harg.trans hpi2_le))
    (fun s hs0 harg ↦ hF_bd s hs0 (harg.trans hpi2_le))
  let h : ℝ → ℂ := fun y ↦ Complex.exp ((I * (y : ℂ)) * (t : ℂ)) * F (I * (y : ℂ))
  have hI_ray_mem : ∀ {r θ : ℝ}, 0 < r → θ ∈ Icc (π / 2) φ →
      (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ U ∧
        ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r ∧
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).arg = θ := fun {r θ} hr hθ ↦ by
    let s : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hnorm : ‖s‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : s.arg = θ := by
      dsimp only [s]
      rw [Complex.exp_mul_I, Complex.arg_ofReal_mul hr,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, hθ.1],
          by linarith [hθ.2, hφ2]⟩]
    have hs0 : s ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hr
    have hθ_abs : |s.arg| ≤ φ := by
      rw [harg, abs_of_nonneg (by linarith [Real.pi_pos, hθ.1])]; exact hθ.2
    have hslit : s ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; linarith [hθ.2, hφ2], hs0⟩
    have hcp := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 hθ_abs
    exact ⟨⟨hslit, (mul_pos hcp.2.1 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α)).trans_le
      hcp.1⟩, hnorm, harg⟩
  have hIy_mem : ∀ {y : ℝ}, y ≠ 0 → I * (y : ℂ) ∈ U ∧ |(I * (y : ℂ)).arg| ≤ π / 2 ∧
      I * (y : ℂ) ≠ 0 := fun {y} hy ↦ by
    have hs0 : I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
    have harg : |(I * (y : ℂ)).arg| ≤ π / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by simp)
    have hcp := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 (harg.trans hpi2_le)
    exact ⟨⟨Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hy)),
      (mul_pos hcp.2.1 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α)).trans_le hcp.1⟩,
      harg, hs0⟩
  let g0 : ℝ → ℝ := fun y ↦ if |y| < r₀ then M else C₁ * Real.exp (-κ * |y| ^ α)
  have hg0_int : Integrable g0 volume := by
    have h1 : Integrable (fun y : ℝ ↦ if |y| < r₀ then M else 0) volume := by
      have : (fun y : ℝ ↦ if |y| < r₀ then M else 0) =
          (Ioo (-r₀) r₀).indicator (fun _ ↦ M) := by
        ext y; by_cases hy : |y| < r₀
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), indicator_of_mem (abs_lt.mp hy)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), indicator_of_notMem (mt abs_lt.mpr hy)]
      rw [this, integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h2 : Integrable (fun y : ℝ ↦ C₁ * Real.exp (-κ * |y| ^ α)) volume :=
      (integrable_exp_neg_abs_rpow hα₀ hκ).const_mul C₁
    have hm : Measurable g0 := Measurable.ite
      (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.pow_const α))))
    refine (h1.add h2).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [g0]; split_ifs <;> positivity)]
    dsimp [g0]; split_ifs <;> linarith [hM.le, mul_nonneg hC₁.le (Real.exp_pos (-κ * |y| ^ α)).le]
  have hcont_off : ∀ {y : ℝ}, y ≠ 0 → ContinuousAt h y := fun {y} hy ↦ by
    have hF_cont : ContinuousAt F (I * (y : ℂ)) :=
      ((hF_diff _ (hIy_mem hy).1).differentiableAt (hU_open.mem_nhds (hIy_mem hy).1)).continuousAt
    have hg : ContinuousAt (fun z : ℝ ↦ I * (z : ℂ)) y :=
      continuousAt_const.mul Complex.continuous_ofReal.continuousAt
    exact ((Complex.continuous_exp.continuousAt.comp (hg.mul continuousAt_const)).mul
      (ContinuousAt.comp (f := fun z : ℝ ↦ I * (z : ℂ)) hF_cont hg))
  have hnorm_h_le : ∀ {y : ℝ}, y ≠ 0 → ‖h y‖ ≤ g0 y := fun {y} hy ↦ by
    obtain ⟨_, harg, hs0⟩ := hIy_mem hy
    have hnorm_s : ‖I * (y : ℂ)‖ = |y| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_1 : ‖Complex.exp ((I * (y : ℂ)) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show ((I * (y : ℂ)) * (t : ℂ)).re = 0 by simp, Real.exp_zero]
    rw [show ‖h y‖ = ‖Complex.exp ((I * (y : ℂ)) * (t : ℂ))‖ * ‖F (I * (y : ℂ))‖ from
      norm_mul _ _, hexp_1, one_mul]
    dsimp only [g0]; split_ifs with hyr
    · exact hF_bd _ hs0 (harg.trans hpi2_le)
    · rw [← hnorm_s]; exact hF_tail _ hs0 (harg.trans hpi2_le) (hnorm_s ▸ not_lt.mp hyr)
  have hh_Ioi : IntegrableOn h (Ioi 0) volume :=
    hg0_int.integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable
        (fun y hy ↦ (hcont_off (mem_Ioi.mp hy).ne').continuousWithinAt) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hnorm_h_le (mem_Ioi.mp hy).ne')
  have hh_Iio : IntegrableOn h (Iio 0) volume :=
    hg0_int.integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable
        (fun y hy ↦ (hcont_off (mem_Iio.mp hy).ne).continuousWithinAt) measurableSet_Iio)
      (ae_restrict_of_forall_mem measurableSet_Iio fun y hy ↦ hnorm_h_le (mem_Iio.mp hy).ne)
  have hsymm : ∀ y ∈ Ioi (0 : ℝ), h (-y) = starRingEnd ℂ (h y) := fun y hy ↦ by
    have hs_slit : I * (y : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using (mem_Ioi.mp hy).ne'))
    have hconj_s : I * ((-y : ℝ) : ℂ) = starRingEnd ℂ (I * (y : ℂ)) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hconj_e : Complex.exp ((I * ((-y : ℝ) : ℂ)) * (t : ℂ)) =
        starRingEnd ℂ (Complex.exp ((I * (y : ℂ)) * (t : ℂ))) := by
      rw [← Complex.exp_conj, map_mul, hconj_s, Complex.conj_ofReal]
    dsimp only [h]; rw [hconj_e, hconj_s, hF_conj _ hs_slit, map_mul]
  have hint_re_eq : (∫ y : ℝ, h y).re = 2 * (∫ y in Ioi (0 : ℝ), h y).re := by
    have hh_Ici : IntegrableOn h (Ici 0) volume :=
      (hh_Ioi.union (integrableOn_singleton (μ := volume) (x := (0 : ℝ)) (hx := by simp))).mono_set
        fun y hy ↦ by rcases (mem_Ici.mp hy).eq_or_lt with rfl | hy' <;> simp [*]
    have hunion : (∫ y : ℝ, h y) = (∫ y in Iio (0 : ℝ), h y) + ∫ y in Ici (0 : ℝ), h y := by
      rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
        setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hh_Iio hh_Ici]
    have hIio_eq : (∫ y in Iio (0 : ℝ), h y) = starRingEnd ℂ (∫ y in Ioi (0 : ℝ), h y) := by
      have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding h (Iio (0 : ℝ))
      rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 by ext x; simp] at hc
      rw [← hc, setIntegral_congr_fun measurableSet_Ioi hsymm, integral_conj]
    have hIci_eq : (∫ y in Ici (0 : ℝ), h y) = ∫ y in Ioi (0 : ℝ), h y :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hunion, hIio_eq, hIci_eq, Complex.add_re, Complex.conj_re]; ring
  let q : ℂ := Complex.exp ((φ : ℂ) * I)
  let hφ_fn : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * q * (t : ℂ)) * F ((r : ℂ) * q)
  have hφ_int : IntegrableOn hφ_fn (Ioi 0) volume := by
    have hcont : ContinuousOn hφ_fn (Ioi 0) := fun r hr ↦ by
      have hm := (hI_ray_mem (mem_Ioi.mp hr) ⟨hpi2_le, le_rfl⟩).1
      have hFc : ContinuousAt F ((r : ℂ) * q) :=
        ((hF_diff _ hm).differentiableAt (hU_open.mem_nhds hm)).continuousAt
      have hray : ContinuousAt (fun z : ℝ ↦ (z : ℂ) * q) r :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      exact ((Complex.continuous_exp.continuousAt.comp (hray.mul continuousAt_const)).mul
        (ContinuousAt.comp (f := fun z : ℝ ↦ (z : ℂ) * q) hFc hray)).continuousWithinAt
    refine ((integrableOn_exp_mul_Ioi (a := t * Real.cos φ) (mul_neg_of_pos_of_neg ht hcos_neg)
      0).const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    have hm := hI_ray_mem (mem_Ioi.mp hr) ⟨hpi2_le, le_rfl⟩
    have hs0 : (r : ℂ) * q ≠ 0 := by
      rw [← norm_pos_iff, hm.2.1]; exact mem_Ioi.mp hr
    have hre_eq : ((r : ℂ) * q * (t : ℂ)).re = (t * Real.cos φ) * r := by
      have hqt : (r : ℂ) * q * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
        dsimp only [q]; push_cast; ring
      rw [hqt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
    rw [norm_mul, Complex.norm_exp, hre_eq, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (hF_bd _ hs0 (by rw [hm.2.2, abs_of_pos (by linarith [Real.pi_pos])])) (Real.exp_pos _).le
  have hIoi_lim : ∀ {f : ℝ → ℂ}, IntegrableOn f (Ioi 0) volume →
      Tendsto (fun n : ℕ ↦ ∫ y in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), f y)
        atTop (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := fun {f} hf ↦ by
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    have hεR : ∀ n : ℕ, ε n ≤ R n := fun n ↦ by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      exact ((div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr h1).trans h1
    have heq : ∀ n : ℕ, (∫ y in ε n..R n, f y) =
        ∫ y in Ioi (0 : ℝ), (Ioc (ε n) (R n)).indicator f y := fun n ↦ by
      have hsub : Ioi (0 : ℝ) ∩ Ioc (ε n) (R n) = Ioc (ε n) (R n) :=
        inter_eq_right.mpr fun _ hx ↦ lt_of_le_of_lt (by positivity) hx.1
      conv_lhs => rw [intervalIntegral.integral_of_le (hεR n), ← hsub]
      rw [← setIntegral_indicator measurableSet_Ioc]
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [ε]; push_cast; ring
    have hR_tend : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine (tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun n ↦ (hf.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self f y)
      hf.norm ?_).congr fun n ↦ (heq n).symm
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have h1 := (hε_tend.eventually (gt_mem_nhds hy)).and
      (hR_tend.eventually (eventually_ge_atTop y))
    exact tendsto_const_nhds.congr' (h1.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  let G : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w * (t : ℂ) + w) * F (Complex.exp w)
  have hG_diff : ∀ w : ℂ, w.im ∈ Icc (π / 2) φ → DifferentiableAt ℂ G w := fun w hw ↦ by
    have hs_eq : Complex.exp w =
        ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [Complex.exp_add, Complex.ofReal_exp]
    have hsU : Complex.exp w ∈ U := hs_eq ▸ (hI_ray_mem (Real.exp_pos w.re) hw).1
    have hFd : DifferentiableAt ℂ F (Complex.exp w) :=
      (hF_diff _ hsU).differentiableAt (hU_open.mem_nhds hsU)
    exact ((Complex.differentiableAt_exp.comp w
      (((Complex.differentiableAt_exp).mul_const _).add differentiableAt_id)).mul
      (hFd.comp w Complex.differentiableAt_exp))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hcauchy : ∀ n : ℕ,
      I * (∫ y in ε n..R n, h y) - q * (∫ r in ε n..R n, hφ_fn r) +
      I • (∫ θ in (π / 2)..φ, G ((Real.log (R n) : ℂ) + (θ : ℂ) * I)) -
      I • (∫ θ in (π / 2)..φ, G ((Real.log (ε n) : ℂ) + (θ : ℂ) * I)) = 0 := fun n ↦ by
    have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ⟨Real.log (ε n), π / 2⟩ ⟨Real.log (R n), φ⟩ fun w hw ↦ by
        have hwim : w.im ∈ Icc (π / 2) φ := by simpa [uIcc_of_le hpi2_le] using hw.2
        exact (hG_diff w hwim).differentiableWithinAt
    have hedge : ∀ {θ : ℝ}, θ ∈ Icc (π / 2) φ →
        (∫ u in Real.log (ε n)..Real.log (R n), G ((u : ℂ) + (θ : ℂ) * I)) =
          Complex.exp ((θ : ℂ) * I) * ∫ r in ε n..R n,
            Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)) *
              F ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := fun {θ} hθ ↦ by
      let qθ : ℂ := Complex.exp ((θ : ℂ) * I)
      let gθ : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * qθ * (t : ℂ)) * F ((r : ℂ) * qθ)
      have hcont : ContinuousOn (fun r : ℝ ↦ qθ * gθ r)
          (Real.exp '' uIcc (Real.log (ε n)) (Real.log (R n))) := by
        rintro r ⟨u, _, rfl⟩
        have hm := (hI_ray_mem (Real.exp_pos u) hθ).1
        have hFc : ContinuousAt F ((Real.exp u : ℂ) * qθ) :=
          ((hF_diff _ hm).differentiableAt (hU_open.mem_nhds hm)).continuousAt
        have hray : ContinuousAt (fun z : ℝ ↦ (z : ℂ) * qθ) (Real.exp u) :=
          Complex.continuous_ofReal.continuousAt.mul continuousAt_const
        exact (continuousAt_const.mul ((Complex.continuous_exp.continuousAt.comp
          (hray.mul continuousAt_const)).mul
          (ContinuousAt.comp (f := fun z : ℝ ↦ (z : ℂ) * qθ) hFc hray))).continuousWithinAt
      have hsub := intervalIntegral.integral_deriv_smul_comp' (a := Real.log (ε n))
        (b := Real.log (R n)) (f := Real.exp) (f' := Real.exp) (g := fun r ↦ qθ * gθ r)
        (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hcont
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity),
        intervalIntegral.integral_const_mul] at hsub
      have hL : (∫ u in Real.log (ε n)..Real.log (R n), G ((u : ℂ) + (θ : ℂ) * I)) =
          ∫ x in Real.log (ε n)..Real.log (R n),
            Real.exp x • ((fun r ↦ qθ * gθ r) ∘ Real.exp) x := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp_w : Complex.exp ((u : ℂ) + (θ : ℂ) * I) = (Real.exp u : ℂ) * qθ := by
          rw [Complex.exp_add, ← Complex.ofReal_exp]
        dsimp only [G, gθ, Function.comp_apply]
        rw [hexp_w, Complex.exp_add, hexp_w, Complex.real_smul]; ring
      rw [hL, hsub]
    have hbot := hedge ⟨le_rfl, hpi2_le⟩
    have hqI : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hbot' : (∫ u in Real.log (ε n)..Real.log (R n), G ((u : ℂ) + ((π : ℂ) / 2) * I)) =
        I * ∫ y in ε n..R n, h y := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, hbot, hqI]; congr 1
      exact intervalIntegral.integral_congr fun r _ ↦ by dsimp [h]; rw [mul_comm (r : ℂ) I]
    have htop := hedge ⟨hpi2_le, le_rfl⟩
    simpa [hbot', htop, q, hφ_fn] using hr
  have hleft_lim : Tendsto (fun n : ℕ ↦
      I • ∫ θ in (π / 2)..φ, G ((Real.log (ε n) : ℂ) + (θ : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (by
      have hε_tend : Tendsto ε atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp [ε]; push_cast; ring
      simpa using (hε_tend.const_mul M).const_mul (φ - π / 2))
    intro n
    rw [norm_smul, Complex.norm_I, one_mul]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := π / 2) (b := φ)
      (C := ε n * M) (f := fun θ : ℝ ↦ G ((Real.log (ε n) : ℂ) + (θ : ℂ) * I)) fun θ hθ ↦ by
      rw [uIoc_of_le hpi2_le] at hθ
      have hθm : θ ∈ Icc (π / 2) φ := ⟨hθ.1.le, hθ.2⟩
      have hcos_le : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (hθ.2.trans (by linarith [hφ2, Real.pi_pos]))
      have hexp_w : Complex.exp ((Real.log (ε n) : ℂ) + (θ : ℂ) * I) =
          ((ε n : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
      have hm := hI_ray_mem (r := ε n) (by positivity) hθm
      have hs0 : (ε n : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := by
        rw [← norm_pos_iff, hm.2.1]; positivity
      have hre_t : ((ε n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)).re ≤ 0 := by
        rw [show (ε n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ) =
            ((ε n * t : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) ht.le) hcos_le
      have hG_eq : G ((Real.log (ε n) : ℂ) + (θ : ℂ) * I) =
          Complex.exp ((ε n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)) *
            (((ε n : ℂ) * Complex.exp ((θ : ℂ) * I)) *
              F ((ε n : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
        dsimp only [G]; rw [Complex.exp_add, hexp_w]; ring
      rw [hG_eq, norm_mul, norm_mul, Complex.norm_exp, hm.2.1]
      have h1 : Real.exp ((ε n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre_t
      have h2 := hF_bd _ hs0
        (by rw [hm.2.2, abs_of_pos (by linarith [Real.pi_pos, hθ.1])]; exact hθ.2)
      calc Real.exp _ * (ε n * ‖F _‖) ≤ 1 * (ε n * M) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) zero_le_one
        _ = ε n * M := one_mul _
    rw [abs_of_nonneg (sub_nonneg.mpr hpi2_le)] at hbd
    exact hbd.trans_eq (by ring)
  have hright_lim : Tendsto (fun n : ℕ ↦
      I • ∫ θ in (π / 2)..φ, G ((Real.log (R n) : ℂ) + (θ : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hlim := (tendsto_self_mul_exp_neg_rpow hα₀ hκ).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds : Tendsto R atTop atTop)
      simpa using (hlim.const_mul C₁).const_mul (φ - π / 2))
    filter_upwards [eventually_ge_atTop (Nat.ceil r₀)] with n hn
    have hRn : r₀ ≤ R n :=
      (Nat.le_ceil r₀).trans (by dsimp only [R]; exact_mod_cast (by omega : Nat.ceil r₀ ≤ n + 2))
    rw [norm_smul, Complex.norm_I, one_mul]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := π / 2) (b := φ)
      (C := R n * (C₁ * Real.exp (-κ * (R n) ^ α)))
      (f := fun θ : ℝ ↦ G ((Real.log (R n) : ℂ) + (θ : ℂ) * I)) fun θ hθ ↦ by
      rw [uIoc_of_le hpi2_le] at hθ
      have hθm : θ ∈ Icc (π / 2) φ := ⟨hθ.1.le, hθ.2⟩
      have hcos_le : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (hθ.2.trans (by linarith [hφ2, Real.pi_pos]))
      have hexp_w : Complex.exp ((Real.log (R n) : ℂ) + (θ : ℂ) * I) =
          ((R n : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
      have hm := hI_ray_mem (r := R n) (by positivity) hθm
      have hs0 : (R n : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := by
        rw [← norm_pos_iff, hm.2.1]; positivity
      have hre_t : ((R n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)).re ≤ 0 := by
        rw [show (R n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ) =
            ((R n * t : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) ht.le) hcos_le
      have hG_eq : G ((Real.log (R n) : ℂ) + (θ : ℂ) * I) =
          Complex.exp ((R n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)) *
            (((R n : ℂ) * Complex.exp ((θ : ℂ) * I)) *
              F ((R n : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
        dsimp only [G]; rw [Complex.exp_add, hexp_w]; ring
      rw [hG_eq, norm_mul, norm_mul, Complex.norm_exp, hm.2.1]
      have h1 : Real.exp ((R n : ℂ) * Complex.exp ((θ : ℂ) * I) * (t : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre_t
      have h2 := hF_tail _ hs0
        (by rw [hm.2.2, abs_of_pos (by linarith [Real.pi_pos, hθ.1])]; exact hθ.2)
        (by rw [hm.2.1]; exact hRn)
      rw [hm.2.1] at h2
      calc Real.exp _ * (R n * ‖F _‖) ≤ 1 * (R n * (C₁ * Real.exp (-κ * (R n) ^ α))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) zero_le_one
        _ = R n * (C₁ * Real.exp (-κ * (R n) ^ α)) := one_mul _
    rw [abs_of_nonneg (sub_nonneg.mpr hpi2_le), neg_mul] at hbd
    dsimp only [R] at hbd ⊢
    exact hbd.trans_eq (by ring)
  have hcontour : I * ∫ y in Ioi (0 : ℝ), h y = q * ∫ r in Ioi (0 : ℝ), hφ_fn r := by
    have hlim_all := ((((hIoi_lim hh_Ioi).const_mul I).sub
      ((hIoi_lim hφ_int).const_mul q)).add hright_lim).sub hleft_lim
    have heq := tendsto_nhds_unique
      (hlim_all.congr fun n ↦ by dsimp only [ε, R]; exact hcauchy n) tendsto_const_nhds
    simp only [add_zero, sub_zero] at heq
    exact sub_eq_zero.mp heq
  let hsub : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * q * (t : ℂ)) * (F ((r : ℂ) * q) - (c₀ : ℂ))
  let hc0_fn : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * q * (t : ℂ)) * (c₀ : ℂ)
  have hc0_re_neg : (q * (t : ℂ)).re < 0 := by
    rw [show q * (t : ℂ) = (t : ℂ) * Complex.exp ((φ : ℂ) * I) by dsimp only [q]; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_neg_of_pos_of_neg ht hcos_neg
  have hc0_int : IntegrableOn hc0_fn (Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (a := t * Real.cos φ) (mul_neg_of_pos_of_neg ht hcos_neg)
      0).const_mul |c₀|).mono' (Continuous.aestronglyMeasurable (by dsimp [hc0_fn]; fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by
        dsimp only [hc0_fn]; rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          show ((r : ℂ) * q * (t : ℂ)).re = (t * Real.cos φ) * r by
            have hqt : (r : ℂ) * q * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
              dsimp only [q]; push_cast; ring
            rw [hqt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring,
          mul_comm |c₀|])
  have hc0_val : q * ∫ r in Ioi (0 : ℝ), hc0_fn r = -((c₀ / t : ℝ) : ℂ) := by
    have heq : (∫ r in Ioi (0 : ℝ), hc0_fn r) =
        (c₀ : ℂ) * ∫ r in Ioi (0 : ℝ), Complex.exp ((q * (t : ℂ)) * (r : ℂ)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        dsimp only [hc0_fn]; rw [mul_comm _ (c₀ : ℂ)]; congr 2; ring
    rw [heq, integral_cexp_mul_Ioi_of_re_neg hc0_re_neg]
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp [hq_ne, ht_ne]
  have hsub_int : IntegrableOn hsub (Ioi 0) volume :=
    (hφ_int.sub hc0_int).congr_fun
      (fun r _ ↦ by dsimp only [Pi.sub_apply, hφ_fn, hc0_fn, hsub]; ring) measurableSet_Ioi
  have hsplit_int : ∫ r in Ioi (0 : ℝ), hφ_fn r =
      (∫ r in Ioi (0 : ℝ), hsub r) + ∫ r in Ioi (0 : ℝ), hc0_fn r := by
    rw [← integral_add hsub_int hc0_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      dsimp only [hφ_fn, hsub, hc0_fn]; ring
  have hre_eq_im : (∫ y in Ioi (0 : ℝ), h y).re = (q * ∫ r in Ioi (0 : ℝ), hsub r).im := by
    have h1 := congrArg Complex.im hcontour
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h1
    rw [h1, hsplit_int, mul_add, Complex.add_im, hc0_val, Complex.neg_im, Complex.ofReal_im,
      neg_zero, add_zero]
  have hsub_bound : ‖∫ r in Ioi (0 : ℝ), hsub r‖ ≤
      (C₂ * Real.Gamma (2 * α + 1) / (-Real.cos φ) ^ (2 * α + 1)) * t ^ (-(1 + 2 * α)) := by
    have hint_rpow : IntegrableOn
        (fun r : ℝ ↦ C₂ * (Real.exp (-((-Real.cos φ * t) * r)) * r ^ (2 * α))) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < 2 * α)
        (mul_pos (neg_pos.mpr hcos_neg) ht)).const_mul C₂
    have hle1 : ‖∫ r in Ioi (0 : ℝ), hsub r‖ ≤
        ∫ r in Ioi (0 : ℝ), C₂ * (Real.exp (-((-Real.cos φ * t) * r)) * r ^ (2 * α)) :=
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hsub_int.norm
        hint_rpow measurableSet_Ioi fun r hr ↦ by
          have hr_pos : 0 < r := mem_Ioi.mp hr
          have hm := hI_ray_mem hr_pos ⟨hpi2_le, le_rfl⟩
          have hs0 : (r : ℂ) * q ≠ 0 := by rw [← norm_pos_iff, hm.2.1]; exact hr_pos
          have hre_eq : ((r : ℂ) * q * (t : ℂ)).re = -((-Real.cos φ * t) * r) := by
            have hqt : (r : ℂ) * q * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
              dsimp only [q]; push_cast; ring
            rw [hqt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
          dsimp only [hsub]
          rw [norm_mul, Complex.norm_exp, hre_eq]
          have hzero := hF_zero _ hs0 (by rw [hm.2.2, abs_of_pos (by linarith [Real.pi_pos])])
          rw [hm.2.1] at hzero
          exact (mul_le_mul_of_nonneg_left hzero (Real.exp_pos _).le).trans_eq (by ring))
    rw [integral_const_mul, integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < 2 * α)
      (mul_pos (neg_pos.mpr hcos_neg) ht)] at hle1
    refine hle1.trans_eq ?_
    have hcos_pos : 0 < -Real.cos φ := neg_pos.mpr hcos_neg
    rw [Real.mul_rpow hcos_pos.le ht.le, Real.rpow_neg ht.le,
      show 1 + 2 * α = 2 * α + 1 by ring]
    field_simp [ht.ne', hcos_pos.ne']
  have hnorm_q : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hpi_re : (verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * F s)).re =
      (1 / π) * (∫ y in Ioi (0 : ℝ), h y).re := by
    rw [him_axis]
    have hconst : (1 / (2 * (π : ℂ))) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; rfl
    rw [hconst, Complex.re_ofReal_mul, hint_re_eq]; ring
  rw [hpi_re, abs_mul, abs_of_pos (by positivity : 0 < 1 / π), hre_eq_im]
  calc (1 / π) * |(q * ∫ r in Ioi (0 : ℝ), hsub r).im|
      ≤ (1 / π) * ‖q * ∫ r in Ioi (0 : ℝ), hsub r‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
    _ = (1 / π) * ‖∫ r in Ioi (0 : ℝ), hsub r‖ := by rw [norm_mul, hnorm_q, one_mul]
    _ ≤ (1 / π) * ((C₂ * Real.Gamma (2 * α + 1) / (-Real.cos φ) ^ (2 * α + 1)) *
          t ^ (-(1 + 2 * α))) :=
        mul_le_mul_of_nonneg_left hsub_bound (by positivity)
    _ = (C₂ * Real.Gamma (2 * α + 1) / (π * (-Real.cos φ) ^ (2 * α + 1))) *
          t ^ (-(1 + 2 * α)) := by ring

end Complex
