module

public import PaperLib.Analysis.Fourier.BandLimited

import PaperLib.Analysis.Fourier.BandLimitedBernstein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Sharp Bernstein Inequality and Riesz Interpolation Formula

For an entire function $F \colon \mathbb{C} \to \mathbb{C}$ of exponential type $\sigma \ge 0$
bounded on $\mathbb{C}$ by $|F(z)| \le M e^{\sigma |\mathrm{Im}\,z|}$, Cauchy's estimate on
circles of radius $N / \sigma$ yields $|F^{(N)}(x)| \le (\sigma e)^N M$ on $\mathbb{R}$. By
contour integration of $F(x + w) / (w^2 \cos(\sigma w))$ over expanding rectangles
$[-R_N, R_N] \times [-R_N, R_N]$ with $R_N = N\pi / \sigma$, this module establishes Riesz's
trigonometric interpolation formula for $F'(x)$ and removes the extraneous $e^N$ factor to obtain
the sharp Bernstein inequality $|F^{(N)}(x)| \le \sigma^N M$:

1. **Riesz trigonometric interpolation formula**:
   `Complex.deriv_eq_tendsto_riesz_of_exp_type` proves that for $\sigma > 0$,
   \[
     F'(x) = \lim_{N \to \infty} \frac{4\sigma}{\pi^2}
       \sum_{k = -N}^{N - 1} \frac{(-1)^k}{(2k + 1)^2}\,
       F\!\left(x + \frac{(2k + 1)\pi}{2\sigma}\right).
   \]
2. **Sharp Bernstein derivative inequalities for exponential-type entire functions**:
   `Complex.norm_deriv_le_of_exp_type`, `Complex.norm_deriv_le_mul_exp_of_exp_type`,
   `Complex.norm_iteratedDeriv_sharp_le_of_exp_type`, and
   `Complex.norm_iteratedDeriv_real_sharp_le_of_exp_type` deduce $|F'(x)| \le \sigma M$ from
   $\sum_{k \in \mathbb{Z}} (2k + 1)^{-2} = \pi^2 / 4$, propagate it to
   $|F'(z)| \le \sigma M e^{\sigma |\mathrm{Im}\,z|}$ on $\mathbb{C}$ via Phragmén–Lindelöf
   propagation, and iterate to $|F^{(N)}(x)| \le \sigma^N M$ for all $N \in \mathbb{N}$.
3. **Sharp Bernstein inequalities for complex and real band-limited functions**:
   `MeasureTheory.IsBandLimited.norm_deriv_le`,
   `MeasureTheory.IsBandLimited.norm_iteratedDeriv_sharp_le`,
   `MeasureTheory.IsRealBandLimited.bddAbove_abs`,
   `MeasureTheory.IsRealBandLimited.norm_deriv_le`, and
   `MeasureTheory.IsRealBandLimited.norm_iteratedDeriv_sharp_le` specialize the sharp derivative
   estimates to continuous complex- and real-valued $\sigma$-band-limited functions.
4. **Non-vacuity and sharpness witness**:
   `MeasureTheory.norm_deriv_sinc_le` establishes $|\mathrm{sinc}'(x)| \le 1$ on $\mathbb{R}$.

## Main declarations

* `Complex.deriv_eq_tendsto_riesz_of_exp_type`
* `Complex.norm_deriv_le_of_exp_type`, `Complex.norm_deriv_le_mul_exp_of_exp_type`,
  `Complex.norm_iteratedDeriv_sharp_le_of_exp_type`,
  `Complex.norm_iteratedDeriv_real_sharp_le_of_exp_type`
* `MeasureTheory.IsBandLimited.norm_deriv_le`,
  `MeasureTheory.IsBandLimited.norm_iteratedDeriv_sharp_le`
* `MeasureTheory.IsRealBandLimited.bddAbove_abs`,
  `MeasureTheory.IsRealBandLimited.norm_deriv_le`,
  `MeasureTheory.IsRealBandLimited.norm_iteratedDeriv_sharp_le`
* `MeasureTheory.norm_deriv_sinc_le`

## References

* Ruiming Guo, Ayush Bhandari, *Asynchronous Multi-Channel USF: Modified CRT for Modulo
  Unfolding*, arXiv:2606.21012 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Complex

/-! ### 1. Cosine Bounds, Zeros, and Residues for the Riesz Kernel -/

private theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_cos_ofReal_add_mul_I_sq (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
  have hcos_eq : Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) +
        ((-(Real.sin a * Real.sinh b) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I]
    push_cast
    simp [sub_eq_add_neg]
  rw [hcos_eq, sq_norm_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hch : Real.cosh b ^ 2 = 1 + Real.sinh b ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq b]
  have hcs : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  calc (Real.cos a * Real.cosh b + (-(Real.sin a * Real.sinh b) * 0 - 0 * 1)) ^ 2 +
        (0 + (-(Real.sin a * Real.sinh b) * 1 + 0 * 0)) ^ 2
      = Real.cos a ^ 2 * Real.cosh b ^ 2 + Real.sin a ^ 2 * Real.sinh b ^ 2 := by ring
    _ = Real.cos a ^ 2 * (1 + Real.sinh b ^ 2) + Real.sin a ^ 2 * Real.sinh b ^ 2 := by rw [hch]
    _ = Real.cos a ^ 2 + (Real.cos a ^ 2 + Real.sin a ^ 2) * Real.sinh b ^ 2 := by ring
    _ = Real.cos a ^ 2 + Real.sinh b ^ 2 := by rw [hcs, one_mul]

private theorem sinh_abs_le_norm_cos_ofReal_add_mul_I (a b : ℝ) :
    Real.sinh |b| ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have h1 : Real.sinh |b| ^ 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_cos_ofReal_add_mul_I_sq]
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]; linarith [sq_nonneg (Real.cos a)]
    · rw [abs_of_nonpos hb, Real.sinh_neg]; linarith [sq_nonneg (Real.cos a)]
  have hnn : 0 ≤ Real.sinh |b| := by
    rw [Real.sinh_eq]
    have hle : Real.exp (-|b|) ≤ Real.exp |b| := Real.exp_le_exp.mpr (by linarith [abs_nonneg b])
    linarith
  exact (pow_le_pow_iff_left₀ hnn (norm_nonneg _) two_ne_zero).mp h1

private theorem cosh_le_norm_cos_int_mul_pi_add_mul_I (n : ℤ) (b : ℝ) :
    Real.cosh b ≤ ‖Complex.cos ((((n : ℝ) * Real.pi : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hcos : |Real.cos ((n : ℝ) * Real.pi)| = 1 := by
    rw [Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]
  have h1 : Real.cosh b ^ 2 ≤
      ‖Complex.cos ((((n : ℝ) * Real.pi : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_cos_ofReal_add_mul_I_sq]
    have hcos_sq : Real.cos ((n : ℝ) * Real.pi) ^ 2 = 1 := by
      rw [← sq_abs, hcos, one_pow]
    rw [hcos_sq]
    linarith [Real.cosh_sq_sub_sinh_sq b]
  exact (pow_le_pow_iff_left₀ (Real.cosh_pos b).le (norm_nonneg _) two_ne_zero).mp h1

private theorem exp_abs_div_two_le_cosh (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-y)]
  · rw [abs_of_nonpos hy]; linarith [Real.exp_pos y]

private theorem exp_le_four_mul_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp u ≤ 4 * Real.sinh u := by
  rw [Real.sinh_eq]
  have hexp2 : 2 ≤ Real.exp (2 * u) := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ 2 * u + 1 := by linarith
      _ ≤ Real.exp (2 * u) := Real.add_one_le_exp (2 * u)
  have hneg : Real.exp (-u) ≤ Real.exp u / 2 := by
    rw [le_div_iff₀ (by norm_num), Real.exp_neg, mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos u), ← Real.exp_add]
    have h2u : u + u = 2 * u := by ring
    rw [h2u]
    linarith
  linarith

private theorem cos_ofReal_mul_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    Complex.cos ((σ : ℂ) * w) = 0 ↔
      ∃ k : ℤ, w = (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ) := by
  constructor
  · intro hcos
    have hw_split : (σ : ℂ) * w = ((σ * w.re : ℝ) : ℂ) + ((σ * w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hsq : ‖Complex.cos ((σ : ℂ) * w)‖ ^ 2 = 0 := by simp [hcos]
    rw [hw_split, norm_cos_ofReal_add_mul_I_sq] at hsq
    have hsinh0 : Real.sinh (σ * w.im) = 0 := by
      nlinarith [sq_nonneg (Real.cos (σ * w.re)), sq_nonneg (Real.sinh (σ * w.im))]
    have hcos0 : Real.cos (σ * w.re) = 0 := by
      nlinarith [sq_nonneg (Real.cos (σ * w.re)), sq_nonneg (Real.sinh (σ * w.im))]
    have hsw : σ * w.im = 0 := by
      rw [Real.sinh_eq, sub_div, sub_eq_zero] at hsinh0
      have hlin := Real.exp_injective (by linarith : Real.exp (σ * w.im) = Real.exp (-(σ * w.im)))
      linarith
    have him0 : w.im = 0 := (mul_eq_zero.mp hsw).resolve_left hσ.ne'
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    refine ⟨k, Complex.ext ?_ him0⟩
    simp only [Complex.ofReal_re]
    have h2σ : (2 * σ : ℝ) ≠ 0 := by positivity
    calc w.re = (σ * w.re) / σ := (mul_div_cancel_left₀ w.re hσ.ne').symm
      _ = ((2 * (k : ℝ) + 1) * Real.pi / 2) / σ := by rw [hk]
      _ = (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) := by field_simp [hσ.ne', h2σ]
  · rintro ⟨k, rfl⟩
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_eq_zero, Real.cos_eq_zero_iff]
    refine ⟨k, ?_⟩
    field_simp [hσ.ne']

private theorem deriv_cos_ofReal_mul_at_pole (σ : ℝ) (k : ℤ) :
    deriv (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w))
      (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ) =
      -(σ : ℂ) * (-1 : ℂ) ^ k := by
  by_cases hσ : σ = 0
  · subst hσ; simp
  · set w_k : ℂ := (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)
    have hlin : HasDerivAt (fun w : ℂ ↦ (σ : ℂ) * w) (σ : ℂ) w_k := by
      simpa using (hasDerivAt_id w_k).const_mul (σ : ℂ)
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w))
        (-Complex.sin ((σ : ℂ) * w_k) * (σ : ℂ)) w_k :=
      (Complex.hasDerivAt_cos ((σ : ℂ) * w_k)).comp w_k hlin
    have harg : (σ : ℂ) * w_k = (Real.pi : ℂ) / 2 + (k : ℂ) * (Real.pi : ℂ) := by
      dsimp only [w_k]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hσ]
      ring
    have hsin : Complex.sin ((σ : ℂ) * w_k) = (-1 : ℂ) ^ k := by
      rw [harg, add_comm, Complex.sin_add_pi_div_two, ← Complex.ofReal_intCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
      push_cast
      rfl
    rw [hd.deriv, hsin]
    ring

private theorem residue_div_sq_mul_cos_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) (σ : ℝ) :
    TauCeti.Contour.residue (fun w ↦ G w / (w ^ 2 * Complex.cos ((σ : ℂ) * w))) 0 =
      deriv G 0 := by
  let h₀ : ℂ → ℂ := fun w ↦ G w / Complex.cos ((σ : ℂ) * w)
  have hcos_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w)) :=
    (differentiable_id.const_mul (σ : ℂ)).ccos
  have hcos0 : Complex.cos ((σ : ℂ) * 0) ≠ 0 := by simp
  have h_open : IsOpen {w : ℂ | Complex.cos ((σ : ℂ) * w) ≠ 0} :=
    isOpen_ne.preimage hcos_diff.continuous
  have hh₀_an : AnalyticAt ℂ h₀ 0 :=
    (hG.differentiableOn.div hcos_diff.differentiableOn fun _ hw ↦ hw).analyticAt
      (h_open.mem_nhds hcos0)
  have hfun : (fun w ↦ G w / (w ^ 2 * Complex.cos ((σ : ℂ) * w))) =
      fun w ↦ h₀ w / (w - 0) ^ (1 + 1) := by
    ext w
    dsimp only [h₀]
    rw [sub_zero, pow_two, div_div, mul_comm (Complex.cos ((σ : ℂ) * w)) (w * w), ← pow_two]
  rw [hfun, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hh₀_an 1, iteratedDeriv_one]
  have hd_cos : HasDerivAt (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w)) 0 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w))
        (-Complex.sin ((σ : ℂ) * 0) * (σ : ℂ)) 0 :=
      (Complex.hasDerivAt_cos ((σ : ℂ) * 0)).comp 0
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (σ : ℂ))
    simpa using h1
  have hd_quot : HasDerivAt h₀
      ((deriv G 0 * Complex.cos ((σ : ℂ) * 0) - G 0 * 0) / Complex.cos ((σ : ℂ) * 0) ^ 2) 0 :=
    (hG 0).hasDerivAt.div hd_cos hcos0
  rw [hd_quot.deriv]
  simp

private theorem residue_div_sq_mul_cos_pole {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    TauCeti.Contour.residue (fun w ↦ G w / (w ^ 2 * Complex.cos ((σ : ℂ) * w)))
      (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ) =
      -(4 * σ / Real.pi ^ 2 : ℂ) * ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
        G (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ) := by
  set w_k : ℂ := (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)
  let D : ℂ → ℂ := fun w ↦ Complex.cos ((σ : ℂ) * w)
  have hD_diff : Differentiable ℂ D := (differentiable_id.const_mul (σ : ℂ)).ccos
  have hD_zero : D w_k = 0 :=
    (cos_ofReal_mul_eq_zero_iff hσ w_k).mpr ⟨k, rfl⟩
  have hD_deriv : deriv D w_k = -(σ : ℂ) * (-1 : ℂ) ^ k :=
    deriv_cos_ofReal_mul_at_pole σ k
  have hD_deriv_ne : deriv D w_k ≠ 0 := by
    rw [hD_deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hσ.ne'))
      (zpow_ne_zero k (by norm_num))
  have hw_k_ne : w_k ≠ 0 := by
    dsimp only [w_k]
    rw [ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero]
    push Not
    refine ⟨⟨?_, Real.pi_ne_zero⟩, by positivity⟩
    exact_mod_cast (by omega : (2 : ℤ) * k + 1 ≠ 0)
  have hmero : MeromorphicAt (fun w ↦ G w / (w ^ 2 * D w)) w_k :=
    (hG.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt.div
      (((differentiable_id.pow 2).differentiableOn.analyticAt Filter.univ_mem).meromorphicAt.mul
        (hD_diff.differentiableOn.analyticAt Filter.univ_mem).meromorphicAt)
  have hslope : Tendsto (fun w ↦ (w - w_k) / D w) (𝓝[≠] w_k) (𝓝 ((deriv D w_k)⁻¹)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hD_diff w_k).hasDerivAt
    have h2 : Tendsto (fun w ↦ D w / (w - w_k)) (𝓝[≠] w_k) (𝓝 (deriv D w_k)) := by
      refine h1.congr fun w ↦ ?_
      rw [slope_def_field, hD_zero, sub_zero]
    refine (h2.inv₀ hD_deriv_ne).congr fun w ↦ ?_
    rw [inv_div]
  have hnum_cont : ContinuousAt (fun w : ℂ ↦ G w / w ^ 2) w_k :=
    hG.continuous.continuousAt.div (continuous_id.pow 2).continuousAt (pow_ne_zero 2 hw_k_ne)
  have hlim : Tendsto (fun w ↦ (w - w_k) * (G w / (w ^ 2 * D w))) (𝓝[≠] w_k)
      (𝓝 ((G w_k / w_k ^ 2) * (deriv D w_k)⁻¹)) := by
    refine ((hnum_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope).congr fun w ↦ ?_
    ring
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim, hD_deriv]
  have h2k_ne : (2 * (k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by omega : (2 : ℤ) * k + 1 ≠ 0)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hneg1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    simp
  dsimp only [w_k]
  push_cast
  field_simp [h2k_ne, hpi_ne, hσ_ne]
  rw [hneg1]
  ring

/-! ### 2. Rectangular Contour Evaluation and Asymptotic Decay -/

private theorem pole_mem_Ioo_rect {σ : ℝ} (hσ : 0 < σ) {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ)) :
    (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ) ∈
      Ioo (-((N : ℝ) * Real.pi / σ)) ((N : ℝ) * Real.pi / σ) ×ℂ
        Ioo (-((N : ℝ) * Real.pi / σ)) ((N : ℝ) * Real.pi / σ) := by
  rw [Finset.mem_Ico] at hk
  have hN_pos : (0 : ℝ) < (N : ℝ) * Real.pi / σ := by
    have hN_cast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  rw [Complex.mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨⟨?_, ?_⟩, ⟨neg_lt_zero.mpr hN_pos, hN_pos⟩⟩
  · have hlow : (-2 * (N : ℝ) : ℝ) < 2 * (k : ℝ) + 1 := by
      exact_mod_cast (by omega : -2 * (N : ℤ) < 2 * k + 1)
    calc -((N : ℝ) * Real.pi / σ) = (-2 * (N : ℝ)) * Real.pi / (2 * σ) := by ring
      _ < (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) := by gcongr
  · have hhigh : 2 * (k : ℝ) + 1 < 2 * (N : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 1 < 2 * (N : ℤ))
    calc (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) < (2 * (N : ℝ)) * Real.pi / (2 * σ) := by gcongr
      _ = (N : ℝ) * Real.pi / σ := by ring

private theorem integral_rectBoundary_div_sq_mul_cos_eq
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    let R : ℝ := (N : ℝ) * Real.pi / σ
    let z_N : ℂ := (-R : ℂ) - (R : ℂ) * Complex.I
    let w_N : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    (∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z_N w_N) t •
        (G (Complex.rectBoundary z_N w_N t) /
          (Complex.rectBoundary z_N w_N t ^ 2 *
            Complex.cos ((σ : ℂ) * Complex.rectBoundary z_N w_N t)))) =
      2 * (Real.pi : ℂ) * Complex.I *
        (deriv G 0 -
          (4 * σ / Real.pi ^ 2 : ℂ) *
            ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
                G (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)) := by
  intro R z_N w_N
  have hR_pos : 0 < R := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [R]; positivity
  let pole : ℤ → ℂ := fun k ↦ (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)
  let I_N : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  let S_N : Finset ℂ := insert 0 (I_N.image pole)
  let U_N : Set ℂ :=
    Ioo (-(R + Real.pi / (4 * σ))) (R + Real.pi / (4 * σ)) ×ℂ Ioo (-(R + 1)) (R + 1)
  have hU_open : IsOpen U_N := isOpen_Ioo.reProdIm isOpen_Ioo
  have hz_re : z_N.re = -R := by simp [z_N]
  have hz_im : z_N.im = -R := by simp [z_N]
  have hw_re : w_N.re = R := by simp [w_N]
  have hw_im : w_N.im = R := by simp [w_N]
  have hrect_sub : Complex.Rectangle z_N w_N ⊆ U_N := by
    intro w hw
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      uIcc_of_le (by linarith : -R ≤ R)] at hw
    rw [Complex.mem_reProdIm]
    have hpi4 : 0 < Real.pi / (4 * σ) := by positivity
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  let g : ℂ → ℂ := fun w ↦ G w / (w ^ 2 * Complex.cos ((σ : ℂ) * w))
  have hcos_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w)) :=
    (differentiable_id.const_mul (σ : ℂ)).ccos
  have hg_diff : DifferentiableOn ℂ g (U_N \ (↑S_N : Set ℂ)) := by
    intro w hw
    have hne : w ^ 2 * Complex.cos ((σ : ℂ) * w) ≠ 0 := by
      intro hzero
      rcases mul_eq_zero.mp hzero with hw0 | hcos0
      · have hw_zero : w = 0 := by simpa using hw0
        exact hw.2 (Finset.mem_coe.mpr (hw_zero ▸ Finset.mem_insert_self 0 _))
      · obtain ⟨k, rfl⟩ := (cos_ofReal_mul_eq_zero_iff hσ w).mp hcos0
        have hwU := hw.1
        rw [Complex.mem_reProdIm, Complex.ofReal_re] at hwU
        have hk_mem : k ∈ I_N := by
          rw [Finset.mem_Ico]
          have h2σ : (0 : ℝ) < 2 * σ := by positivity
          have hlow : (-2 * (N : ℝ) - 1 / 2 : ℝ) < 2 * (k : ℝ) + 1 := by
            have h1 := (div_lt_div_iff_of_pos_right h2σ).mp (by
              calc (-2 * (N : ℝ) - 1 / 2) * Real.pi / (2 * σ)
                  = -(R + Real.pi / (4 * σ)) := by dsimp only [R]; ring
                _ < (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) := hwU.1.1)
            exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp h1
          have hhigh : 2 * (k : ℝ) + 1 < 2 * (N : ℝ) + 1 / 2 := by
            have h1 := (div_lt_div_iff_of_pos_right h2σ).mp (by
              calc (2 * (k : ℝ) + 1) * Real.pi / (2 * σ)
                  < R + Real.pi / (4 * σ) := hwU.1.2
                _ = (2 * (N : ℝ) + 1 / 2) * Real.pi / (2 * σ) := by dsimp only [R]; ring)
            exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp h1
          have hlow' : ((-2 * (N : ℤ) - 1 : ℤ) : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          have hlt1 : -2 * (N : ℤ) - 1 < 2 * k + 1 := Int.cast_lt.mp hlow'
          have hhigh' : ((2 * k + 1 : ℤ) : ℝ) < ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          have hlt2 : 2 * k + 1 < 2 * (N : ℤ) + 1 := Int.cast_lt.mp hhigh'
          omega
        exact hw.2 (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole hk_mem)))
    exact ((hG w).div
      (((differentiable_id.pow 2) w).mul (hcos_diff w))
      hne).differentiableWithinAt
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z_N w_N t ∈ U_N := fun t _ ↦
    hrect_sub (Complex.rectBoundary_mem_rectangle t)
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z_N w_N t ∉ (↑S_N : Set ℂ) := by
    intro t _ htS
    have hfr : Complex.rectBoundary z_N w_N t ∈ frontier (Complex.Rectangle z_N w_N) :=
      Complex.rectBoundary_mem_frontier t
    have hint : Complex.rectBoundary z_N w_N t ∈ Ioo z_N.re w_N.re ×ℂ Ioo z_N.im w_N.im := by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp htS) with h0 | hmem
      · rw [h0, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨neg_lt_zero.mpr hR_pos, hR_pos⟩, ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩⟩
      · obtain ⟨k, hk, hpk⟩ := Finset.mem_image.mp hmem
        rw [← hpk, hz_re, hw_re, hz_im, hw_im]
        exact pole_mem_Ioo_rect hσ hk
    rw [← Complex.interior_rectangle (by linarith) (by linarith)] at hint
    exact Set.disjoint_left.1 disjoint_interior_frontier hint hfr
  have hclosed : Complex.rectBoundary z_N w_N 0 = Complex.rectBoundary z_N w_N 4 :=
    (Complex.rectBoundary_zero z_N w_N).trans (Complex.rectBoundary_four z_N w_N).symm
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hg_diff
    (Complex.isPiecewiseC1On_rectBoundary z_N w_N).absolutelyContinuousOnInterval hγ_mem hclosed
    hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
  have hpole_inj : Function.Injective pole := by
    intro k₁ k₂ heq
    have hre := congrArg Complex.re heq
    dsimp only [pole] at hre
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    have h2σ : (2 * σ : ℝ) ≠ 0 := by positivity
    have h1 : (2 * (k₁ : ℝ) + 1) * Real.pi = (2 * (k₂ : ℝ) + 1) * Real.pi :=
      (div_left_inj₀ h2σ).mp hre
    have h2 : 2 * (k₁ : ℝ) + 1 = 2 * (k₂ : ℝ) + 1 :=
      (mul_left_inj' Real.pi_ne_zero).mp h1
    exact Int.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hzero_not_mem : (0 : ℂ) ∉ I_N.image pole := by
    rw [Finset.mem_image]
    rintro ⟨k, _, hk0⟩
    have hre := congrArg Complex.re hk0
    dsimp only [pole] at hre
    rw [Complex.ofReal_re, Complex.zero_re, div_eq_zero_iff, mul_eq_zero] at hre
    rcases hre with (h2k | hpi) | h2σ
    · exact (by omega : (2 : ℤ) * k + 1 ≠ 0) (by exact_mod_cast h2k)
    · exact Real.pi_ne_zero hpi
    · linarith [show (0 : ℝ) < 2 * σ by positivity]
  have hsum_split : ∑ s ∈ S_N, TauCeti.Contour.windingNumber (Complex.rectBoundary z_N w_N) 0 4 s *
      TauCeti.Contour.residue g s =
      deriv G 0 +
        ∑ k ∈ I_N, -(4 * σ / Real.pi ^ 2 : ℂ) * ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
          G (pole k) := by
    dsimp only [S_N]
    rw [Finset.sum_insert hzero_not_mem, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hpole_inj h)]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_N w_N) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨neg_lt_zero.mpr hR_pos, hR_pos⟩, ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩⟩)
    rw [hw0, one_mul, residue_div_sq_mul_cos_zero hG σ]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hwk : TauCeti.Contour.windingNumber (Complex.rectBoundary z_N w_N) 0 4 (pole k) = 1 := by
      refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
      rw [hz_re, hw_re, hz_im, hw_im]
      exact pole_mem_Ioo_rect hσ hk
    rw [hwk, one_mul]
    exact residue_div_sq_mul_cos_pole hG hσ k
  rw [hres]
  simp only [smul_eq_mul]
  rw [hsum_split]
  have h_neg_sum : ∑ k ∈ I_N,
      -(4 * σ / Real.pi ^ 2 : ℂ) * ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) * G (pole k) =
      -((4 * σ / Real.pi ^ 2 : ℂ) *
        ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
            G (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [pole]
    ring
  rw [h_neg_sum, ← sub_eq_add_neg]

private theorem norm_integral_rectBoundary_div_sq_mul_cos_le
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖G z‖ ≤ M * Real.exp (σ * |z.im|)) {N : ℕ} (hN : 1 ≤ N) :
    let R : ℝ := (N : ℝ) * Real.pi / σ
    let z_N : ℂ := (-R : ℂ) - (R : ℂ) * Complex.I
    let w_N : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    ‖∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z_N w_N) t •
        (G (Complex.rectBoundary z_N w_N t) /
          (Complex.rectBoundary z_N w_N t ^ 2 *
            Complex.cos ((σ : ℂ) * Complex.rectBoundary z_N w_N t)))‖ ≤
      (24 * M * σ / Real.pi) / (N : ℝ) := by
  intro R z_N w_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hNpi_ge_one : 1 ≤ (N : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
  have hz_re : z_N.re = -R := by simp [z_N]
  have hz_im : z_N.im = -R := by simp [z_N]
  have hw_re : w_N.re = R := by simp [w_N]
  have hw_im : w_N.im = R := by simp [w_N]
  let g : ℂ → ℂ := fun w ↦ G w / (w ^ 2 * Complex.cos ((σ : ℂ) * w))
  have hcos_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.cos ((σ : ℂ) * w)) :=
    (differentiable_id.const_mul (σ : ℂ)).ccos
  have hfr_ne : ∀ w ∈ frontier (Complex.Rectangle z_N w_N),
      w ^ 2 * Complex.cos ((σ : ℂ) * w) ≠ 0 := by
    intro w hw hzero
    rcases mul_eq_zero.mp hzero with hw0 | hcos0
    · have hw_zero : w = 0 := by simpa using hw0
      have hint : (0 : ℂ) ∈ interior (Complex.Rectangle z_N w_N) := by
        rw [Complex.interior_rectangle (by linarith) (by linarith), Complex.mem_reProdIm,
          hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨neg_lt_zero.mpr hR_pos, hR_pos⟩, ⟨neg_lt_zero.mpr hR_pos, hR_pos⟩⟩
      exact Set.disjoint_left.1 disjoint_interior_frontier hint (hw_zero ▸ hw)
    · obtain ⟨k, rfl⟩ := (cos_ofReal_mul_eq_zero_iff hσ w).mp hcos0
      rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
        Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im] at hw
      rcases hw with ⟨_, him⟩ | ⟨hre, _⟩
      · simp only [Complex.ofReal_im, mem_insert_iff, mem_singleton_iff] at him
        rcases him with h1 | h2 <;> linarith
      · simp only [Complex.ofReal_re, mem_insert_iff, mem_singleton_iff] at hre
        have h2σ : (2 * σ : ℝ) ≠ 0 := by positivity
        rcases hre with h1 | h2
        · have h3 : (2 * (k : ℝ) + 1) * Real.pi = (-2 * (N : ℝ)) * Real.pi :=
            (div_left_inj₀ h2σ).mp (by
              calc (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) = -R := h1
                _ = (-2 * (N : ℝ)) * Real.pi / (2 * σ) := by dsimp only [R]; ring)
          have h4 : 2 * (k : ℝ) + 1 = -2 * (N : ℝ) := (mul_left_inj' Real.pi_ne_zero).mp h3
          exact (by omega : (2 : ℤ) * k + 1 ≠ -2 * (N : ℤ)) (by exact_mod_cast h4)
        · have h3 : (2 * (k : ℝ) + 1) * Real.pi = (2 * (N : ℝ)) * Real.pi :=
            (div_left_inj₀ h2σ).mp (by
              calc (2 * (k : ℝ) + 1) * Real.pi / (2 * σ) = R := h2
                _ = (2 * (N : ℝ)) * Real.pi / (2 * σ) := by dsimp only [R]; ring)
          have h4 : 2 * (k : ℝ) + 1 = 2 * (N : ℝ) := (mul_left_inj' Real.pi_ne_zero).mp h3
          exact (by omega : (2 : ℤ) * k + 1 ≠ 2 * (N : ℤ)) (by exact_mod_cast h4)
  have hg_cont : ContinuousOn g (frontier (Complex.Rectangle z_N w_N)) := fun w hw ↦
    ((hG w).div
      (((differentiable_id.pow 2) w).mul (hcos_diff w))
      (hfr_ne w hw)).continuousAt.continuousWithinAt
  have hint_rect := Complex.integral_rectBoundary hg_cont
  rw [hz_re, hw_re, hz_im, hw_im] at hint_rect
  have h_horiz : ∀ s : ℝ, |s| = R →
      ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 8 * M / R := by
    intro s hs
    have hpt : ∀ x ∈ uIoc (-R) R, ‖g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 4 * M / R ^ 2 := by
      intro x _
      set w : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
      have hw_im' : w.im = s := by simp [w]
      have hw_norm : R ≤ ‖w‖ := by
        rw [← hs, ← hw_im']
        exact Complex.abs_im_le_norm w
      have hw_sq : R ^ 2 ≤ ‖w ^ 2‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ hR_pos.le hw_norm 2
      have hG_bd : ‖G w‖ ≤ M * Real.exp ((N : ℝ) * Real.pi) := by
        calc ‖G w‖ ≤ M * Real.exp (σ * |w.im|) := hbound w
          _ = M * Real.exp ((N : ℝ) * Real.pi) := by
              rw [hw_im', hs]
              dsimp only [R]
              rw [mul_div_cancel₀ _ hσ.ne']
      have hcos_bd : Real.sinh ((N : ℝ) * Real.pi) ≤ ‖Complex.cos ((σ : ℂ) * w)‖ := by
        have harg : (σ : ℂ) * w = ((σ * x : ℝ) : ℂ) + ((σ * s : ℝ) : ℂ) * Complex.I := by
          dsimp only [w]; push_cast; ring
        have habs : |σ * s| = (N : ℝ) * Real.pi := by
          rw [abs_mul, abs_of_pos hσ, hs]
          dsimp only [R]
          exact mul_div_cancel₀ _ hσ.ne'
        rw [harg, ← habs]
        exact sinh_abs_le_norm_cos_ofReal_add_mul_I (σ * x) (σ * s)
      have hsinh_pos : 0 < Real.sinh ((N : ℝ) * Real.pi) := by
        rw [Real.sinh_eq]
        have hlt : Real.exp (-((N : ℝ) * Real.pi)) < Real.exp ((N : ℝ) * Real.pi) :=
          Real.exp_lt_exp.mpr (by linarith)
        linarith
      dsimp only [g]
      rw [norm_div, norm_mul]
      calc ‖G w‖ / (‖w ^ 2‖ * ‖Complex.cos ((σ : ℂ) * w)‖)
          ≤ (M * Real.exp ((N : ℝ) * Real.pi)) /
              (R ^ 2 * Real.sinh ((N : ℝ) * Real.pi)) := by
            gcongr
        _ ≤ (M * (4 * Real.sinh ((N : ℝ) * Real.pi))) /
              (R ^ 2 * Real.sinh ((N : ℝ) * Real.pi)) := by
            gcongr
            exact exp_le_four_mul_sinh hNpi_ge_one
        _ = 4 * M / R ^ 2 := by
            field_simp [hR_pos.ne', hsinh_pos.ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_neg_eq_add, abs_of_pos (by linarith)] at hbd
    calc ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + (s : ℂ) * Complex.I)‖
        ≤ (4 * M / R ^ 2) * (R + R) := hbd
      _ = 8 * M / R := by field_simp [hR_pos.ne']; ring
  have h_vert : ∀ s : ℝ, s = R ∨ s = -R →
      ‖∫ y : ℝ in (-R)..R, g ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 4 * M / R := by
    intro s hs
    have hpt : ∀ y ∈ uIoc (-R) R, ‖g ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * M / R ^ 2 := by
      intro y _
      set w : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
      have hw_re' : w.re = s := by simp [w]
      have hw_im' : w.im = y := by simp [w]
      have hs_abs : |s| = R := by
        rcases hs with rfl | rfl
        · exact abs_of_pos hR_pos
        · exact abs_neg R ▸ abs_of_pos hR_pos
      have hw_norm : R ≤ ‖w‖ := by
        rw [← hs_abs, ← hw_re']
        exact Complex.abs_re_le_norm w
      have hw_sq : R ^ 2 ≤ ‖w ^ 2‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ hR_pos.le hw_norm 2
      have hG_bd : ‖G w‖ ≤ M * Real.exp (σ * |y|) := by
        simpa [hw_im'] using hbound w
      have hcos_bd : Real.exp (σ * |y|) / 2 ≤ ‖Complex.cos ((σ : ℂ) * w)‖ := by
        have harg : (σ : ℂ) * w = ((σ * s : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * Complex.I := by
          dsimp only [w]; push_cast; ring
        have habs : |σ * y| = σ * |y| := by rw [abs_mul, abs_of_pos hσ]
        rw [harg, ← habs]
        refine (exp_abs_div_two_le_cosh (σ * y)).trans ?_
        rcases hs with rfl | rfl
        · have hσR : σ * R = ((N : ℤ) : ℝ) * Real.pi := by
            dsimp only [R]; push_cast; exact mul_div_cancel₀ _ hσ.ne'
          rw [hσR]
          exact cosh_le_norm_cos_int_mul_pi_add_mul_I (N : ℤ) (σ * y)
        · have hσR : σ * (-R) = ((-(N : ℤ) : ℤ) : ℝ) * Real.pi := by
            dsimp only [R]; push_cast; field_simp [hσ.ne']
          rw [hσR]
          exact cosh_le_norm_cos_int_mul_pi_add_mul_I (-(N : ℤ)) (σ * y)
      have hexp_pos : 0 < Real.exp (σ * |y|) / 2 := by positivity
      dsimp only [g]
      rw [norm_div, norm_mul]
      calc ‖G w‖ / (‖w ^ 2‖ * ‖Complex.cos ((σ : ℂ) * w)‖)
          ≤ (M * Real.exp (σ * |y|)) / (R ^ 2 * (Real.exp (σ * |y|) / 2)) := by
            gcongr
        _ = 2 * M / R ^ 2 := by
            field_simp [hR_pos.ne', (Real.exp_pos (σ * |y|)).ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_neg_eq_add, abs_of_pos (by linarith)] at hbd
    calc ‖∫ y : ℝ in (-R)..R, g ((s : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (2 * M / R ^ 2) * (R + R) := hbd
      _ = 4 * M / R := by field_simp [hR_pos.ne']; ring
  have hb1 := h_horiz (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hb2 := h_horiz R (abs_of_pos hR_pos)
  have hb3 := h_vert R (Or.inl rfl)
  have hb4 := h_vert (-R) (Or.inr rfl)
  rw [show (fun t ↦ deriv (Complex.rectBoundary z_N w_N) t •
      (G (Complex.rectBoundary z_N w_N t) /
        (Complex.rectBoundary z_N w_N t ^ 2 *
          Complex.cos ((σ : ℂ) * Complex.rectBoundary z_N w_N t)))) =
      fun t ↦ deriv (Complex.rectBoundary z_N w_N) t • g (Complex.rectBoundary z_N w_N t) from rfl,
    hint_rect]
  have htri :
      ‖(∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
          ‖∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
    calc ‖(∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
            Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ‖(∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
              (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
              Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ ≤ ‖(∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
              (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)‖ +
            ‖∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
          simp
  calc ‖(∫ x : ℝ in (-R)..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-R)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-R)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ 8 * M / R + 8 * M / R + 4 * M / R + 4 * M / R := by
        simpa [Complex.ofReal_neg] using htri.trans (by linarith)
    _ = 24 * M / R := by ring
    _ = (24 * M * σ / Real.pi) / (N : ℝ) := by
        dsimp only [R]
        field_simp [hσ.ne', Real.pi_ne_zero, hN_pos.ne']

/-! ### 3. Riesz Interpolation Formula -/

/-- **Riesz's trigonometric interpolation formula**: if `F : ℂ → ℂ` is entire and satisfies
`‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 < σ` and `0 ≤ M`, then for every `x : ℝ`,
`deriv F (x : ℂ)` is the limit as `N → ∞` of the symmetric Riesz sampling sums
`(4 * σ / Real.pi ^ 2) * ∑ k ∈ Finset.Ico (-N) N, ((-1) ^ k / (2 * k + 1) ^ 2) *`
`F (x + (2 * k + 1) * π / (2 * σ))`. -/
theorem deriv_eq_tendsto_riesz_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) (x : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (4 * σ / Real.pi ^ 2 : ℂ) *
        ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
            F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ)))
      Filter.atTop (nhds (deriv F (x : ℂ))) := by
  let G : ℂ → ℂ := fun w ↦ F ((x : ℂ) + w)
  have hG : Differentiable ℂ G := hF.comp (differentiable_id.const_add (x : ℂ))
  have hG_bound : ∀ w : ℂ, ‖G w‖ ≤ M * Real.exp (σ * |w.im|) := fun w ↦ by
    simpa [G] using hbound ((x : ℂ) + w)
  have hderivG : deriv G 0 = deriv F (x : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (x : ℂ) + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (x : ℂ)
    have hd : HasDerivAt G (deriv F ((x : ℂ) + 0) * 1) 0 :=
      ((hF _).hasDerivAt).comp 0 hlin
    simpa using hd.deriv
  rw [← hderivG, tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 12 * M * σ / Real.pi ^ 2
  have h_bound_N : ∀ N : ℕ, 1 ≤ N →
      ‖(4 * σ / Real.pi ^ 2 : ℂ) *
          (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
              G (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)) -
        deriv G 0‖ ≤ C / (N : ℝ) := by
    intro N hN
    have heq := integral_rectBoundary_div_sq_mul_cos_eq hG hσ hN
    have hbd := norm_integral_rectBoundary_div_sq_mul_cos_le hG hσ hM hG_bound hN
    dsimp only at heq hbd
    rw [heq, norm_mul, norm_mul, norm_mul] at hbd
    have h2piI : ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ = 2 * Real.pi := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [h2piI, norm_sub_rev] at hbd
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc ‖(4 * σ / Real.pi ^ 2 : ℂ) *
            (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
                G (((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ) : ℂ)) -
          deriv G 0‖
        ≤ ((24 * M * σ / Real.pi) / (N : ℝ)) / (2 * Real.pi) := by
          rw [le_div_iff₀' h2pi_pos]
          exact hbd
      _ = C / (N : ℝ) := by
          dsimp only [C]
          field_simp [Real.pi_ne_zero]
          ring
  have hlim0 : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_ge_atTop 1] with N hN
  simpa [G] using h_bound_N N hN

/-! ### 4. Sharp Bernstein Derivative Inequalities for Exponential-Type Functions -/

private theorem sum_range_two_mul_sq (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), (1 : ℝ) / (k : ℝ) ^ 2 =
      (∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ)) ^ 2)) +
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring

private theorem sum_range_inv_two_mul_add_one_sq_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 8 := by
  have ht : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) :=
    ht.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have ht_odd : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 8)) := by
    have hdiff : Tendsto (fun M : ℕ ↦
        (∑ k ∈ Finset.range (2 * M), (1 : ℝ) / (k : ℝ) ^ 2) -
          (1 / 4 : ℝ) * (∑ n ∈ Finset.range M, (1 : ℝ) / (n : ℝ) ^ 2))
        atTop (nhds (Real.pi ^ 2 / 6 - (1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) :=
      ht2.sub (ht.const_mul (1 / 4 : ℝ))
    have heq : (fun M : ℕ ↦
        (∑ k ∈ Finset.range (2 * M), (1 : ℝ) / (k : ℝ) ^ 2) -
          (1 / 4 : ℝ) * (∑ n ∈ Finset.range M, (1 : ℝ) / (n : ℝ) ^ 2)) =
        fun M : ℕ ↦ ∑ n ∈ Finset.range M, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) := by
      ext M
      rw [sum_range_two_mul_sq M, Finset.mul_sum]
      have heven : ∑ n ∈ Finset.range M, (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) =
          ∑ n ∈ Finset.range M, (1 : ℝ) / ((2 * (n : ℝ)) ^ 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      rw [heven]
      ring
    rw [heq] at hdiff
    convert hdiff using 2
    ring
  refine ge_of_tendsto ht_odd (Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ ?_⟩)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun _ _ _ ↦ by positivity)

private theorem sum_Ico_inv_two_mul_add_one_sq_le (N : ℕ) :
    ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
      Real.pi ^ 2 / 4 := by
  have hsplit : Finset.Ico (-(N : ℤ)) (N : ℤ) =
      Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
    Finset.Ico_disjoint_Ico_consecutive (-(N : ℤ)) 0 (N : ℤ)
  rw [hsplit, Finset.sum_union hdisj]
  have hpos_sum : ∑ k ∈ Finset.Ico 0 (N : ℤ), (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) =
      ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) := by
    refine Finset.sum_bij (fun k hk ↦ k.toNat) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun n hn ↦ ⟨(n : ℤ), Finset.mem_Ico.mpr ⟨by omega, by
        rw [Finset.mem_range] at hn; omega⟩, by simp⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · rw [Finset.mem_Ico] at hk
      have hk_eq : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by
        rw [Int.toNat_of_nonneg hk.1]
      rw [← hk_eq]
      push_cast
      rfl
  have hneg_sum : ∑ k ∈ Finset.Ico (-(N : ℤ)) 0, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) =
      ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) := by
    refine Finset.sum_bij (fun k _ ↦ (-k - 1).toNat) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun n hn ↦ ⟨-((n : ℤ) + 1), Finset.mem_Ico.mpr ⟨by
        rw [Finset.mem_range] at hn; omega, by omega⟩, by
        have : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by ring
        rw [this]; simp⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · rw [Finset.mem_Ico] at hk
      have hk_eq : ((-k - 1).toNat : ℝ) = (-k - 1 : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k - 1)
      rw [hk_eq]
      push_cast
      ring
  rw [hpos_sum, hneg_sum]
  have hle := sum_range_inv_two_mul_add_one_sq_le N
  linarith

/-- **Sharp Bernstein first-derivative bound on `ℝ` for entire functions of exponential type**:
if `F : ℂ → ℂ` is entire and satisfies `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`,
then `‖deriv F (x : ℂ)‖ ≤ σ * M` for all `x : ℝ`. -/
theorem norm_deriv_le_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) (x : ℝ) :
    ‖deriv F (x : ℂ)‖ ≤ σ * M := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (F 0)).trans (hbound 0)
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have h1 := Complex.norm_iteratedDeriv_le_of_exp_type hF le_rfl hbound 1 x
    simpa [iteratedDeriv_one] using h1
  · let S : ℕ → ℂ := fun N ↦ (4 * σ / Real.pi ^ 2 : ℂ) *
      ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
          F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))
    have hlim := (deriv_eq_tendsto_riesz_of_exp_type hF hσ_pos hM hbound x).norm
    refine le_of_tendsto' hlim fun N ↦ ?_
    have hcoeff : ‖(4 * σ / Real.pi ^ 2 : ℂ)‖ = 4 * σ / Real.pi ^ 2 := by
      rw [show (4 * σ / Real.pi ^ 2 : ℂ) = ((4 * σ / Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum_bd : ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
          F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖ ≤
        (Real.pi ^ 2 / 4) * M := by
      calc ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
                F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖
          ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ‖((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
                F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ((1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) * M := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, norm_pow,
              show (2 * (k : ℂ) + 1 : ℂ) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have hF_real : ‖F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖ ≤ M := by
              have him : ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ)).im = 0 := by
                simp only [Complex.add_im, Complex.ofReal_im, add_zero]
              calc ‖F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖
                  ≤ M * Real.exp
                      (σ * |((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ)).im|) :=
                    hbound _
                _ = M := by rw [him]; simp
            exact mul_le_mul_of_nonneg_left hF_real (by positivity)
        _ = (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.pi ^ 2 / 4) * M :=
            mul_le_mul_of_nonneg_right (sum_Ico_inv_two_mul_add_one_sq_le N) hM
    simp only [norm_mul, hcoeff]
    calc (4 * σ / Real.pi ^ 2) *
            ‖∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              ((-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2)) *
                F ((x : ℂ) + ((2 * (k : ℝ) + 1) * Real.pi / (2 * σ) : ℝ))‖
        ≤ (4 * σ / Real.pi ^ 2) * ((Real.pi ^ 2 / 4) * M) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = σ * M := by field_simp [Real.pi_ne_zero]

/-- **Full-plane Bernstein derivative bound**: if `F : ℂ → ℂ` is entire and satisfies
`‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`, then `deriv F` satisfies
`‖deriv F z‖ ≤ σ * M * Real.exp (σ * |z.im|)` for all `z : ℂ`. -/
theorem norm_deriv_le_mul_exp_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) (z : ℂ) :
    ‖deriv F z‖ ≤ σ * M * Real.exp (σ * |z.im|) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (F 0)).trans (hbound 0)
  have h_global : ∀ w : ℂ, ‖deriv F w‖ ≤ (M * Real.exp σ) * Real.exp (σ * |w.im|) := by
    intro w
    have h_sphere : ∀ ζ ∈ Metric.sphere w 1,
        ‖F ζ‖ ≤ (M * Real.exp σ) * Real.exp (σ * |w.im|) := by
      intro ζ hζ
      have hdist : ‖ζ - w‖ = 1 := by simpa [dist_eq_norm] using hζ
      have him : |ζ.im| ≤ |w.im| + 1 := by
        have h1 : |ζ.im - w.im| ≤ 1 := by
          have : (ζ - w).im = ζ.im - w.im := by simp
          rw [← this, ← hdist]
          exact Complex.abs_im_le_norm (ζ - w)
        linarith [abs_sub_abs_le_abs_sub ζ.im w.im]
      calc ‖F ζ‖ ≤ M * Real.exp (σ * |ζ.im|) := hbound ζ
        _ ≤ M * Real.exp (σ * (|w.im| + 1)) := by gcongr
        _ = (M * Real.exp σ) * Real.exp (σ * |w.im|) := by
            rw [mul_add, mul_one, Real.exp_add]
            ring
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      1 zero_lt_one hF.diffContOnCl h_sphere
    simpa [iteratedDeriv_one] using hcauchy
  exact Complex.norm_le_mul_exp_of_exp_type hF.deriv
    (norm_deriv_le_of_exp_type hF hσ hbound) h_global z

/-- **Sharp Bernstein iterated derivative bound for entire functions of exponential type**: if
`F : ℂ → ℂ` is entire and satisfies `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`, then
`‖iteratedDeriv N F (x : ℂ)‖ ≤ σ ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem norm_iteratedDeriv_sharp_le_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N F (x : ℂ)‖ ≤ σ ^ N * M := by
  induction N generalizing F M with
  | zero => simpa using hbound (x : ℂ)
  | succ N ih =>
    rw [iteratedDeriv_succ']
    calc ‖iteratedDeriv N (deriv F) (x : ℂ)‖
        ≤ σ ^ N * (σ * M) := ih hF.deriv (norm_deriv_le_mul_exp_of_exp_type hF hσ hbound)
      _ = σ ^ (N + 1) * M := by rw [pow_succ']; ring

private theorem differentiable_iteratedDeriv_of_differentiable
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (N : ℕ) :
    Differentiable ℂ (iteratedDeriv N F) := by
  induction N with
  | zero => simpa using hF
  | succ N ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private theorem iteratedDeriv_comp_ofReal
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (N : ℕ) (x : ℝ) :
    iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x = iteratedDeriv N F (x : ℂ) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : (iteratedDeriv N fun t : ℝ ↦ F (t : ℂ)) =
        fun t : ℝ ↦ iteratedDeriv N F (t : ℂ) := funext ih
    rw [heq]
    have hdiff := differentiable_iteratedDeriv_of_differentiable hF N (x : ℂ)
    exact hdiff.hasDerivAt.comp_ofReal.deriv

/-- **Sharp Bernstein bound for the real restriction of an entire function of exponential type**:
if `F : ℂ → ℂ` is entire and satisfies `‖F z‖ ≤ M * Real.exp (σ * |z.im|)` on `ℂ` with `0 ≤ σ`,
then `‖iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x‖ ≤ σ ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem norm_iteratedDeriv_real_sharp_le_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|)) (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x‖ ≤ σ ^ N * M := by
  rw [iteratedDeriv_comp_ofReal hF N x]
  exact norm_iteratedDeriv_sharp_le_of_exp_type hF hσ hbound N x

end Complex

namespace MeasureTheory

/-! ### 5. Sharp Bernstein Inequalities for Band-Limited Functions -/

/-- **Sharp Bernstein iterated derivative bound for complex band-limited functions**: if
`f : ℝ → ℂ` is continuous, `σ`-band-limited (`0 ≤ σ`), and satisfies `‖f x‖ ≤ M` for all `x : ℝ`,
then `‖iteratedDeriv N f x‖ ≤ σ ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem IsBandLimited.norm_iteratedDeriv_sharp_le
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (N : ℕ) (x : ℝ) :
    ‖iteratedDeriv N f x‖ ≤ σ ^ N * M := by
  obtain ⟨F, hF_diff, hF_eq, hF_bd⟩ := hf.exists_entire_tight_exp_bound hσ hcont hM
  have hfeq : f = fun t : ℝ ↦ F (t : ℂ) := funext fun t ↦ (hF_eq t).symm
  rw [hfeq]
  exact Complex.norm_iteratedDeriv_real_sharp_le_of_exp_type hF_diff hσ hF_bd N x

/-- **Sharp Bernstein first-derivative bound for complex band-limited functions**: if
`f : ℝ → ℂ` is continuous, `σ`-band-limited (`0 ≤ σ`), and satisfies `‖f x‖ ≤ M` for all `x : ℝ`,
then `‖deriv f x‖ ≤ σ * M` for all `x : ℝ`. -/
theorem IsBandLimited.norm_deriv_le
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ} (hf : IsBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖deriv f x‖ ≤ σ * M := by
  simpa using hf.norm_iteratedDeriv_sharp_le hσ hcont hM 1 x

private theorem iteratedDeriv_ofReal_comp
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (N : ℕ) (x : ℝ) :
    iteratedDeriv N (fun t : ℝ ↦ (f t : ℂ)) x = Complex.ofReal (iteratedDeriv N f x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : (iteratedDeriv N fun t : ℝ ↦ (f t : ℂ)) =
        fun t : ℝ ↦ Complex.ofReal (iteratedDeriv N f t) := funext ih
    rw [heq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv N f) x :=
      (hf.differentiable_iteratedDeriv N (WithTop.coe_lt_top (N : ℕ∞))) x
    exact (((Complex.ofRealCLM.hasDerivAt (x := iteratedDeriv N f x)).scomp x
      hdiff.hasDerivAt).deriv).trans (by simp [Complex.real_smul])

/-- **Boundedness of continuous real band-limited functions**: every continuous real
`σ`-band-limited function `f : ℝ → ℝ` has bounded absolute value on `ℝ`. -/
theorem IsRealBandLimited.bddAbove_abs
    {σ : ℝ} {f : ℝ → ℝ} (hf : IsRealBandLimited σ f) (hcont : Continuous f) :
    BddAbove (Set.range fun t : ℝ ↦ |f t|) := by
  rcases lt_or_ge σ 0 with hσ | hσ
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h0 : f = 0 :=
      (hcont.ae_eq_iff_eq (μ := volume) continuous_const).mp (hf.ae_eq_zero_of_lt_zero hσ)
    simp [h0]
  · obtain ⟨F, _, ⟨C, _, hC_bd⟩, _, hF_eq⟩ := hf.toIsBandLimited.exists_entire_exp_bound hσ
    have hcontC : Continuous (fun t : ℝ ↦ (f t : ℂ)) :=
      Complex.continuous_ofReal.comp hcont
    refine ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht := hF_eq hcontC t
    calc |f t| = ‖(f t : ℂ)‖ := (Complex.norm_real (f t)).symm
      _ = ‖F (t : ℂ)‖ := by rw [ht]
      _ ≤ C * Real.exp (σ * |(t : ℂ).im|) := hC_bd (t : ℂ)
      _ = C := by simp

/-- **Sharp Bernstein iterated derivative bound for real band-limited functions**: if
`f : ℝ → ℝ` is continuous, `σ`-band-limited (`0 ≤ σ`), and satisfies `|f x| ≤ M` for all `x : ℝ`,
then `|iteratedDeriv N f x| ≤ σ ^ N * M` for all `N : ℕ` and `x : ℝ`. -/
theorem IsRealBandLimited.norm_iteratedDeriv_sharp_le
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf : IsRealBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, |f x| ≤ M) (N : ℕ) (x : ℝ) :
    |iteratedDeriv N f x| ≤ σ ^ N * M := by
  have hcontC : Continuous (fun t : ℝ ↦ (f t : ℂ)) := Complex.continuous_ofReal.comp hcont
  have hMC : ∀ t : ℝ, ‖(f t : ℂ)‖ ≤ M := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM t
  have hsmooth : ContDiff ℝ ⊤ f := by
    have hsmoothC : ContDiff ℝ ⊤ (fun t : ℝ ↦ (f t : ℂ)) :=
      hf.toIsBandLimited.contDiff_top_of_continuous hcontC
    simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hsmoothC
  have h1 := hf.toIsBandLimited.norm_iteratedDeriv_sharp_le hσ hcontC hMC N x
  rw [iteratedDeriv_ofReal_comp hsmooth N x, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- **Sharp Bernstein first-derivative bound for real band-limited functions**: if `f : ℝ → ℝ` is
continuous, `σ`-band-limited (`0 ≤ σ`), and satisfies `|f x| ≤ M` for all `x : ℝ`, then
`|deriv f x| ≤ σ * M` for all `x : ℝ`. -/
theorem IsRealBandLimited.norm_deriv_le
    {σ M : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℝ} (hf : IsRealBandLimited σ f)
    (hcont : Continuous f) (hM : ∀ x : ℝ, |f x| ≤ M) (x : ℝ) :
    |deriv f x| ≤ σ * M := by
  simpa using hf.norm_iteratedDeriv_sharp_le hσ hcont hM 1 x

/-! ### 6. Non-Vacuity and Sharpness Witness -/

/-- **Non-vacuity witness on `Real.sinc`**: `Real.sinc` is continuous, `1`-band-limited, and
bounded by `1` on `ℝ`, so `|deriv Real.sinc x| ≤ 1` for all `x : ℝ`. -/
theorem norm_deriv_sinc_le (x : ℝ) : |deriv Real.sinc x| ≤ 1 := by
  simpa using isRealBandLimited_sinc.norm_deriv_le zero_le_one
    Real.continuous_sinc Real.abs_sinc_le_one x

end MeasureTheory
