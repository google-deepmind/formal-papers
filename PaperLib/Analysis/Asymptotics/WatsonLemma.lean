module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Watson's Lemma on Closed Right-Half-Plane Sectors

This module formalizes real-part coercivity on the canonical closed sectors
`Complex.closedSector θ` ($\overline{\Sigma}_\theta = \{0\} \cup \{z \in \mathbb{C} :
|\arg z| \le \theta\}$), complex factorial Laplace monomial integrals on $(0, \infty)$,
right-hand Taylor asymptotic criteria at $0^+$, Watson's lemma for complex Laplace transforms
uniformly on $\overline{\Sigma}_\theta$ ($\theta \in (0, \pi / 2)$) for exponentially integrable
and $L^1(0, \infty)$ amplitudes, an all-orders exponential benchmark, and a sharp counterexample
showing that uniform $O(|z|^{-2})$ remainder decay fails at the half-plane boundary
$\theta = \pi / 2$.

## Main declarations

- **Sector geometry (`Complex`)**: `Complex.ofReal_mem_closedSector`,
  `Complex.norm_mul_cos_le_re_of_mem_closedSector`, `Complex.re_nonneg_of_mem_closedSector`,
  `Complex.re_pos_of_mem_closedSector`, `Complex.mem_slitPlane_of_mem_closedSector`.
- **Complex factorial Laplace monomials (`MeasureTheory`)**:
  `MeasureTheory.integrableOn_pow_mul_cexp_Ioi`, `MeasureTheory.integral_pow_mul_cexp_Ioi`,
  `MeasureTheory.integrableOn_pow_div_factorial_mul_cexp_Ioi`,
  `MeasureTheory.integral_pow_div_factorial_mul_cexp_Ioi`.
- **Right-hand Taylor asymptotics at $0^+$ (`MeasureTheory`)**:
  `MeasureTheory.norm_sub_sum_iteratedDerivWithin_le_of_norm_iteratedDeriv_le`,
  `MeasureTheory.isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_norm_iteratedDeriv_le`,
  `MeasureTheory.isBigO_sub_sum_smul_iteratedDerivWithin_nhdsGT_of_contDiffOn`,
  `MeasureTheory.isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn`,
  `MeasureTheory.isBigO_complex_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn`.
- **Watson's lemma on $\overline{\Sigma}_\theta$ (`MeasureTheory`)**:
  `MeasureTheory.isBigO_laplace_sub_sum_closedSector_of_exp_integrableOn`,
  `MeasureTheory.isBigO_laplace_sub_sum_closedSector_pow_of_exp_integrableOn`,
  `MeasureTheory.isBigO_laplace_sub_sum_closedSector`,
  `MeasureTheory.isBigO_laplace_sub_sum_closedSector_pow`,
  `MeasureTheory.isBigO_ofReal_laplace_sub_sum_closedSector`,
  `MeasureTheory.isBigO_ofReal_laplace_sub_sum_closedSector_pow`.
- **Positive & boundary-sharpness witnesses (`MeasureTheory`)**:
  `MeasureTheory.integral_exp_neg_mul_cexp_Ioi`,
  `MeasureTheory.integrableOn_and_isBigO_laplace_exp_neg_closedSector`,
  `MeasureTheory.integrableOn_indicator_Ioc_one_Ioi`,
  `MeasureTheory.isBigO_indicator_Ioc_one_sub_one_nhdsGT`,
  `MeasureTheory.not_isBigO_laplace_indicator_Ioc_one_closedSector_pi_div_two`.

## References

* Alexey Kuznetsov, Armin Mohammadioroojeh, *Approximating functions on ${\mathbb R}^+$ by
  exponential sums*, arXiv:2508.19095 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology BigOperators

/-! ### 1. Coercivity and Inclusion Properties of Closed Sectors -/

namespace Complex

/-- For $x \ge 0$ and $\theta \ge 0$, the nonnegative real $x$ belongs to
`Complex.closedSector θ`. -/
theorem ofReal_mem_closedSector {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    (x : ℂ) ∈ closedSector θ :=
  mem_closedSector_iff.mpr (Or.inr (by rw [arg_ofReal_of_nonneg hx, abs_zero]; exact hθ))

/-- Sectorial real-part lower bound: for $\theta \le \pi$ and $z \in \overline{\Sigma}_\theta$,
$\|z\| \cos\theta \le \mathrm{Re}\,z$. -/
theorem norm_mul_cos_le_re_of_mem_closedSector {θ : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ}
    (hz : z ∈ closedSector θ) :
    ‖z‖ * Real.cos θ ≤ z.re := by
  rw [mem_closedSector_iff] at hz
  rcases hz with rfl | harg
  · simp
  · have hcos : Real.cos θ ≤ Real.cos z.arg := by
      rw [← Real.cos_abs z.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) hθ harg
    rw [← norm_mul_cos_arg z]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg z)

/-- For $\theta \le \pi / 2$, every point of $\overline{\Sigma}_\theta$ has nonnegative real
part. -/
theorem re_nonneg_of_mem_closedSector {θ : ℝ} (hθ : θ ≤ Real.pi / 2) {z : ℂ}
    (hz : z ∈ closedSector θ) :
    0 ≤ z.re := by
  rw [mem_closedSector_iff] at hz
  rcases hz with rfl | harg
  · simp
  · have hθ0 : 0 ≤ θ := (abs_nonneg z.arg).trans harg
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
    exact (mul_nonneg (norm_nonneg z) hcos).trans
      (norm_mul_cos_le_re_of_mem_closedSector (by linarith [Real.pi_pos])
        (mem_closedSector_iff.mpr (Or.inr harg)))

/-- For $\theta < \pi / 2$, every nonzero point of $\overline{\Sigma}_\theta$ has strictly positive
real part. -/
theorem re_pos_of_mem_closedSector {θ : ℝ} (hθ : θ < Real.pi / 2) {z : ℂ}
    (hz : z ∈ closedSector θ) (hz0 : z ≠ 0) :
    0 < z.re := by
  have harg : |z.arg| ≤ θ := (mem_closedSector_iff.mp hz).resolve_left hz0
  have hθ0 : 0 ≤ θ := (abs_nonneg z.arg).trans harg
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  exact (mul_pos (norm_pos_iff.mpr hz0) hcos).trans_le
    (norm_mul_cos_le_re_of_mem_closedSector (by linarith [Real.pi_pos]) hz)

/-- For $\theta < \pi$, every nonzero point of $\overline{\Sigma}_\theta$ belongs to the complex
slit plane. -/
theorem mem_slitPlane_of_mem_closedSector {θ : ℝ} (hθ : θ < Real.pi) {z : ℂ}
    (hz : z ∈ closedSector θ) (hz0 : z ≠ 0) :
    z ∈ slitPlane :=
  mem_slitPlane_of_abs_arg_lt (((mem_closedSector_iff.mp hz).resolve_left hz0).trans_lt hθ) hz0

end Complex

/-! ### 2. Complex Factorial Laplace Monomial Integrals -/

namespace MeasureTheory

section MonomialIntegrals

/-- For $z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$ and $j \in \mathbb{N}$, the monomial Laplace
integrand $x \mapsto x^j \mathrm{e}^{-z x}$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_pow_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ j * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) volume := by
  have hreal : IntegrableOn (fun x : ℝ ↦ x ^ j * Real.exp (-(z.re * x))) (Set.Ioi 0) volume := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1)
      (by positivity) hz).congr_fun (fun x (_ : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ j * Complex.exp (-z * (x : ℂ)))
      (volume.restrict (Set.Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine hreal.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
    Complex.re_mul_ofReal, Complex.neg_re, neg_mul]

/-- Complex factorial Laplace monomial integral: for $\mathrm{Re}\,z > 0$ and $j \in \mathbb{N}$,
$\int_0^\infty x^j \mathrm{e}^{-z x}\,\mathrm{d}x = j! / z^{j + 1}$. -/
theorem integral_pow_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ j * Complex.exp (-z * (x : ℂ))) =
      (j.factorial : ℂ) / z ^ (j + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  induction j with
  | zero =>
    have h0 := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    simpa [pow_one, div_neg, neg_div] using h0
  | succ j ih =>
    let G : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (j + 1) / z) * Complex.exp (-z * (x : ℂ))
    let G' : ℝ → ℂ := fun x ↦
      (x : ℂ) ^ (j + 1) * Complex.exp (-z * (x : ℂ)) -
        (((j + 1 : ℕ) : ℂ) / z) * ((x : ℂ) ^ j * Complex.exp (-z * (x : ℂ)))
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' x) x := fun x _ ↦ by
      have hx_cast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have hpow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ (j + 1) / z))
          (-((((j + 1 : ℕ) : ℂ) * (x : ℂ) ^ j) / z)) x := by
        refine ((hx_cast.pow (j + 1)).div_const z).neg.congr_deriv ?_
        push_cast; ring
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (x : ℂ)) * (-z)) x := by
        have hm : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) x := by
          simpa [mul_one] using hx_cast.const_mul (-z)
        exact hm.cexp
      refine (hpow.mul hexp).congr_deriv ?_
      dsimp only [G']
      field_simp [hz0]
      ring
    have hint1 := integrableOn_pow_mul_cexp_Ioi hz (j + 1)
    have hint2 := (integrableOn_pow_mul_cexp_Ioi hz j).const_mul (((j + 1 : ℕ) : ℂ) / z)
    have hintG' : IntegrableOn G' (Set.Ioi 0) volume := hint1.sub hint2
    have htend : Tendsto G atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun x : ℝ ↦ ‖z‖⁻¹ * (x ^ (j + 1) * Real.exp (-(z.re * x))))
          atTop (𝓝 0) := by
        have hcomp : Tendsto (fun x : ℝ ↦ (z.re * x) ^ (j + 1) * Real.exp (-(z.re * x)))
            atTop (𝓝 0) :=
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)).comp
            (tendsto_id.const_mul_atTop hz)
        have hscale := hcomp.const_mul (‖z‖⁻¹ * (z.re ^ (j + 1))⁻¹)
        rw [mul_zero] at hscale
        refine hscale.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, id_eq]
        rw [mul_pow]
        field_simp [hz.ne']
      refine hdom.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [G]
      rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx,
        Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, neg_mul]
      ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintG' htend
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero] at hftc
    dsimp only [G'] at hftc
    rw [integral_sub hint1 hint2, integral_const_mul, sub_eq_zero] at hftc
    rw [hftc, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hz0]
    ring

/-- For $z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$ and $j \in \mathbb{N}$, the normalized
factorial Laplace integrand $x \mapsto \frac{x^j}{j!}\,\mathrm{e}^{-z x}$ is Lebesgue integrable on
$(0, \infty)$. -/
theorem integrableOn_pow_div_factorial_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)))
      (Set.Ioi 0) volume := by
  have heq : (fun x : ℝ ↦ ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) =
      fun x : ℝ ↦ (j.factorial : ℂ)⁻¹ * ((x : ℂ) ^ j * Complex.exp (-z * (x : ℂ))) := by
    ext x; push_cast; ring
  rw [heq]
  exact (integrableOn_pow_mul_cexp_Ioi hz j).const_mul ((j.factorial : ℂ)⁻¹)

/-- Normalized complex factorial Laplace monomial integral: for $\mathrm{Re}\,z > 0$ and
$j \in \mathbb{N}$,
$\int_0^\infty \frac{x^j}{j!}\,\mathrm{e}^{-z x}\,\mathrm{d}x = z^{-(j + 1)}$. -/
theorem integral_pow_div_factorial_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ),
      ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) =
      (z ^ (j + 1))⁻¹ := by
  have hfact : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have heq : (fun x : ℝ ↦ ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) =
      fun x : ℝ ↦ (j.factorial : ℂ)⁻¹ * ((x : ℂ) ^ j * Complex.exp (-z * (x : ℂ))) := by
    ext x; push_cast; ring
  rw [heq, integral_const_mul, integral_pow_mul_cexp_Ioi hz j]
  field_simp [hfact]

end MonomialIntegrals

/-! ### 3. Right-Hand Taylor Asymptotic Criteria at $0^+$ -/

section RightTaylorAsymptotics

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) {a b : ℝ} :
    ∀ (k : ℕ) {y : ℝ}, y ∈ Set.Ioo a b →
      iteratedDerivWithin k f (Set.Icc a b) y = iteratedDeriv k f y
  | 0, _, _ => by simp
  | k + 1, y, hy => by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦
        iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f k hz)

/-- Pointwise right-hand Taylor remainder bound on $(0, c)$: if $f \colon \mathbb{R} \to E$ is
$C^m$ on $[0, c]$, $f^{(m)}$ is differentiable on $(0, c)$, and $\|f^{(m + 1)}(y)\| \le M$ on
$(0, c)$, then $\bigl\|f(x) - \sum_{j=0}^{m} \frac{x^j}{j!}\,f_+^{(j)}(0)\bigr\| \le
\frac{M}{m!}\,x^{m + 1}$ for every $x \in (0, c)$. -/
theorem norm_sub_sum_iteratedDerivWithin_le_of_norm_iteratedDeriv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c M : ℝ} {m : ℕ}
    (hc : 0 < c) (hf : ContDiffOn ℝ m f (Set.Icc 0 c))
    (hf_diff : DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioo 0 c))
    (hM : ∀ y ∈ Set.Ioo 0 c, ‖iteratedDeriv (m + 1) f y‖ ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 c) :
    ‖f x - ∑ j ∈ Finset.range (m + 1),
        (x ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Set.Icc 0 c) 0‖ ≤
      M * x ^ (m + 1) / (m.factorial : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (x / 2) ⟨half_pos hx.1, by linarith [hx.2]⟩)
  have hf_diff_within : DifferentiableOn ℝ (iteratedDerivWithin m f (Set.Icc 0 c))
      (Set.Ioo 0 c) :=
    hf_diff.congr fun y hy ↦ iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f m hy
  let T : ℝ → E := fun t ↦ taylorWithinEval f m (Set.Icc 0 c) t x
  have hT_cont : ContinuousOn T (Set.Icc 0 c) :=
    continuousOn_taylorWithinEval (uniqueDiffOn_Icc hc) hf
  have hT_x : T x = f x := taylorWithinEval_self f m (Set.Icc 0 c) x
  have hT_0 : T 0 = ∑ j ∈ Finset.range (m + 1),
      (x ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Set.Icc 0 c) 0 := by
    dsimp only [T]
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_zero, div_eq_inv_mul]
  let K : ℝ := (m.factorial : ℝ)⁻¹ * x ^ m * M
  have hbound_δ : ∀ δ ∈ Set.Ioo 0 x, ‖f x - T δ‖ ≤ K * (x - δ) := fun δ hδ ↦ by
    have hderiv_seg : ∀ t ∈ Set.Icc δ x,
        HasDerivWithinAt T
          (((m.factorial : ℝ)⁻¹ * (x - t) ^ m) • iteratedDerivWithin (m + 1) f (Set.Icc 0 c) t)
          (Set.Icc δ x) t := fun t ht ↦
      (taylorWithinEval_hasDerivAt_Ioo x ⟨hδ.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
        hf hf_diff_within).hasDerivWithinAt
    have hnorm_seg : ∀ t ∈ Set.Ico δ x,
        ‖(((m.factorial : ℝ)⁻¹ * (x - t) ^ m) •
          iteratedDerivWithin (m + 1) f (Set.Icc 0 c) t)‖ ≤ K := fun t ht ↦ by
      have ht_Ioo : t ∈ Set.Ioo 0 c := ⟨hδ.1.trans_le ht.1, ht.2.trans hx.2⟩
      have hxt_nn : 0 ≤ x - t := sub_nonneg.mpr ht.2.le
      have hxt_le : x - t ≤ x := by linarith [hδ.1, ht.1]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (pow_nonneg hxt_nn m)),
        iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f (m + 1) ht_Ioo]
      dsimp only [K]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxt_nn hxt_le m)
        (inv_nonneg.mpr (Nat.cast_nonneg _))) (hM t ht_Ioo) (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hx.1.le m))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv_seg hnorm_seg x
      (right_mem_Icc.mpr hδ.2.le)
    rwa [hT_x] at hmvt
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ‖f x - T δ‖) (𝓝[>] 0) (𝓝 ‖f x - T 0‖) := by
    have hmem_nhds : Set.Icc (0 : ℝ) c ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT hc) Ioc_subset_Icc_self
    have hT0_lim : Tendsto T (𝓝[>] 0) (𝓝 (T 0)) :=
      (hT_cont 0 ⟨le_rfl, hc.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_nhds)
    exact (tendsto_const_nhds.sub hT0_lim).norm
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ K * (x - δ)) (𝓝[>] 0) (𝓝 (K * x)) := by
    have hid0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))
    simpa only [sub_zero] using ((tendsto_const_nhds (x := x)).sub hid0).const_mul K
  have hle : ‖f x - T 0‖ ≤ K * x :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx.1) hbound_δ)
  rw [← hT_0]
  refine hle.trans_eq ?_
  dsimp only [K]
  rw [pow_succ]
  ring

/-- Right-hand Taylor $O(x^{m + 1})$ asymptotic criterion under boundedness of $f^{(m + 1)}$ on
$(0, c)$. -/
theorem isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_norm_iteratedDeriv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c M : ℝ} {m : ℕ}
    (hc : 0 < c) (hf : ContDiffOn ℝ m f (Set.Icc 0 c))
    (hf_diff : DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioo 0 c))
    (hM : ∀ y ∈ Set.Ioo 0 c, ‖iteratedDeriv (m + 1) f y‖ ≤ M) :
    (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range (m + 1),
      (x ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Set.Icc 0 c) 0)
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ (m + 1)) := by
  rw [isBigO_iff]
  refine ⟨M / (m.factorial : ℝ), Filter.eventually_of_mem (Ioo_mem_nhdsGT hc) fun x hx ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg hx.1.le (m + 1)), div_mul_eq_mul_div]
  exact norm_sub_sum_iteratedDerivWithin_le_of_norm_iteratedDeriv_le hc hf hf_diff hM hx

/-- Vector-valued right-hand Taylor $O(x^n)$ asymptotic criterion at $0^+$ for functions of class
$C^n$ on $[0, c]$ ($c > 0$). -/
theorem isBigO_sub_sum_smul_iteratedDerivWithin_nhdsGT_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c : ℝ} {n : ℕ}
    (hc : 0 < c) (hf : ContDiffOn ℝ n f (Set.Icc 0 c)) :
    (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      (x ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Set.Icc 0 c) 0)
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n) := by
  cases n with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    rw [isBigO_iff]
    refine ⟨C, Filter.eventually_of_mem (Ioc_mem_nhdsGT hc) fun x hx ↦ ?_⟩
    simpa using hC x (Ioc_subset_Icc_self hx)
  | succ m =>
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (by simpa using hf)
    rw [isBigO_iff]
    refine ⟨C, Filter.eventually_of_mem (Ioc_mem_nhdsGT hc) fun x hx ↦ ?_⟩
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (x ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Set.Icc 0 c) 0 =
        taylorWithinEval f m (Set.Icc 0 c) 0 x := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_zero, div_eq_inv_mul]
    rw [hsum, Real.norm_of_nonneg (pow_nonneg hx.1.le (m + 1))]
    simpa [sub_zero] using hC x (Ioc_subset_Icc_self hx)

/-- Real-valued right-hand Taylor $O(x^n)$ asymptotic criterion at $0^+$ for $f \colon \mathbb{R}
\to \mathbb{R}$ of class $C^n$ on $[0, c]$ ($c > 0$). -/
theorem isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn
    {f : ℝ → ℝ} {c : ℝ} {n : ℕ} (hc : 0 < c) (hf : ContDiffOn ℝ n f (Set.Icc 0 c)) :
    (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      iteratedDerivWithin j f (Set.Icc 0 c) 0 * (x ^ j / (j.factorial : ℝ)))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n) := by
  refine (isBigO_sub_sum_smul_iteratedDerivWithin_nhdsGT_of_contDiffOn hc hf).congr_left fun x ↦ ?_
  refine congrArg (f x - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_eq_mul, mul_comm]

/-- Complex-valued right-hand Taylor $O(x^n)$ asymptotic criterion at $0^+$ for
$f \colon \mathbb{R} \to \mathbb{C}$ of class $C^n$ on $[0, c]$ ($c > 0$). -/
theorem isBigO_complex_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn
    {f : ℝ → ℂ} {c : ℝ} {n : ℕ} (hc : 0 < c) (hf : ContDiffOn ℝ n f (Set.Icc 0 c)) :
    (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      iteratedDerivWithin j f (Set.Icc 0 c) 0 * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n) := by
  refine (isBigO_sub_sum_smul_iteratedDerivWithin_nhdsGT_of_contDiffOn hc hf).congr_left fun x ↦ ?_
  refine congrArg (f x - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Complex.real_smul, mul_comm]

end RightTaylorAsymptotics

/-! ### 4. Watson's Lemma on Closed Right-Half-Plane Sectors -/

section SectorWatsonsLemma

private lemma integrableOn_mul_cexp_Ioi_of_re_ge {f : ℝ → ℂ} {σ₀ : ℝ}
    (hf_int : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-(σ₀ : ℂ) * (x : ℂ)))
      (Set.Ioi 0) volume)
    {z : ℂ} (hz : σ₀ ≤ z.re) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) volume := by
  have hident : ∀ x : ℝ, f x * Complex.exp (-z * (x : ℂ)) =
      Complex.exp (-(z - σ₀) * (x : ℂ)) * (f x * Complex.exp (-(σ₀ : ℂ) * (x : ℂ))) := fun x ↦ by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    simp_rw [hident]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_int.aestronglyMeasurable
  refine hf_int.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [hident x, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.sub_re,
    Complex.ofReal_re]
  have hexp_le : Real.exp (-(z.re - σ₀) * x) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
  exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

private lemma exp_neg_mul_le_factorial_div_pow_mul_inv_pow {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (m : ℕ) :
    Real.exp (-c * r) ≤ ((m.factorial : ℝ) / c ^ m) * (r ^ m)⁻¹ := by
  have hfact : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow := Real.pow_div_factorial_le_exp (c * r) (mul_pos hc hr).le m
  rw [neg_mul, Real.exp_neg]
  have h1 : (Real.exp (c * r))⁻¹ ≤ ((c * r) ^ m / (m.factorial : ℝ))⁻¹ :=
    inv_anti₀ (div_pos (pow_pos (mul_pos hc hr) m) hfact) hpow
  refine h1.trans_eq ?_
  rw [inv_div, mul_pow]
  field_simp [hc.ne', hr.ne']

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors (exponentially integrable form).**
Let $\theta \in (0, \pi / 2)$, $\sigma_0 \in \mathbb{R}$, $n \in \mathbb{N}$, and
$\xi \colon \mathbb{N} \to \mathbb{C}$. If $x \mapsto f(x)\,\mathrm{e}^{-\sigma_0 x}$ is Lebesgue
integrable on $(0, \infty)$ and
$f(x) - \sum_{j=0}^{n-1} \xi(j)\,\frac{x^j}{j!} = O(x^n)$ as $x \to 0^+$, then
$\int_0^\infty f(x)\,\mathrm{e}^{-z x}\,\mathrm{d}x - \sum_{j=0}^{n-1} \xi(j)\,z^{-(j+1)} =
O(\|z\|^{-(n + 1)})$ along
$\mathrm{cocompact}\,\mathbb{C} \sqcap \mathcal{P}(\overline{\Sigma}_\theta)$. -/
theorem isBigO_laplace_sub_sum_closedSector_of_exp_integrableOn
    {f : ℝ → ℂ} {σ₀ : ℝ} {n : ℕ} {ξ : ℕ → ℂ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-(σ₀ : ℂ) * (x : ℂ)))
      (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, ξ j * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (‖z‖ ^ (n + 1))⁻¹) := by
  let κ : ℝ := Real.cos θ
  have hκ : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  let P : ℝ → ℂ := fun x ↦ ∑ j ∈ Finset.range n, ξ j * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ)
  let R : ℝ → ℂ := fun x ↦ f x - P x
  obtain ⟨C₀, hC₀_ev⟩ := isBigO_iff.mp hf_asymp
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC₀_ev
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hR_bound : ∀ x ∈ Set.Ioc 0 δ, ‖R x‖ ≤ C * x ^ n := fun x hx ↦ by
    have h1 : ‖R x‖ ≤ C₀ * ‖x ^ n‖ := hδ_sub hx
    rw [Real.norm_of_nonneg (pow_nonneg hx.1.le n)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx.1.le n))
  let σ₁ : ℝ := max σ₀ 1
  have hσ₁_pos : 0 < σ₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hR_decomp : ∀ {z : ℂ}, σ₁ ≤ z.re →
      IntegrableOn (fun x : ℝ ↦ R x * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) volume ∧
        (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) -
          ∑ j ∈ Finset.range n, ξ j * (z ^ (j + 1))⁻¹ =
          ∫ x in Set.Ioi (0 : ℝ), R x * Complex.exp (-z * (x : ℂ)) := by
    intro z hz
    have hz_pos : 0 < z.re := hσ₁_pos.trans_le hz
    have hf_z : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) (Set.Ioi 0) volume :=
      integrableOn_mul_cexp_Ioi_of_re_ge hf_int ((le_max_left _ _).trans hz)
    have hsum_int : IntegrableOn
        (fun x : ℝ ↦ ∑ j ∈ Finset.range n,
          ξ j * (((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))))
        (Set.Ioi 0) volume :=
      integrable_finsetSum _ fun j _ ↦
        (integrableOn_pow_div_factorial_mul_cexp_Ioi hz_pos j).const_mul (ξ j)
    have hfun : (fun x : ℝ ↦ R x * Complex.exp (-z * (x : ℂ))) =
        fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ)) -
          ∑ j ∈ Finset.range n,
            ξ j * (((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) := by
      ext x
      dsimp only [R, P]
      rw [sub_mul, Finset.sum_mul]
      exact congrArg (f x * Complex.exp (-z * (x : ℂ)) - ·)
        (Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _)
    rw [hfun]
    refine ⟨hf_z.sub hsum_int, ?_⟩
    rw [integral_sub hf_z hsum_int, integral_finsetSum _ fun j _ ↦
      (integrableOn_pow_div_factorial_mul_cexp_Ioi hz_pos j).const_mul (ξ j)]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_const_mul, integral_pow_div_factorial_mul_cexp_Ioi hz_pos j]
  have hR_σ₁ : IntegrableOn (fun x : ℝ ↦ R x * Complex.exp (-(σ₁ : ℂ) * (x : ℂ)))
      (Set.Ioi δ) volume :=
    ((hR_decomp (z := (σ₁ : ℂ)) (by simp)).1).mono_set (Ioi_subset_Ioi hδ_pos.le)
  let I_δ : ℝ := ∫ x in Set.Ioi δ, ‖R x * Complex.exp (-(σ₁ : ℂ) * (x : ℂ))‖
  have hI_δ_nn : 0 ≤ I_δ := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  let M : ℝ := 2 * σ₁ / κ
  let c₁ : ℝ := κ * δ / 2
  have hc₁_pos : 0 < c₁ := div_pos (mul_pos hκ hδ_pos) zero_lt_two
  let K_head : ℝ := C * (n.factorial : ℝ) / κ ^ (n + 1)
  let K_tail : ℝ := I_δ * (((n + 1).factorial : ℝ) / c₁ ^ (n + 1))
  rw [isBigO_iff]
  refine ⟨K_head + K_tail, ?_⟩
  have hmem : (Metric.closedBall (0 : ℂ) M)ᶜ ∩ Complex.closedSector θ ∈
      Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ) :=
    Filter.inter_mem_inf (isCompact_closedBall (0 : ℂ) M).compl_mem_cocompact
      (Filter.mem_principal_self _)
  refine Filter.eventually_of_mem hmem fun z ⟨hz_ball, hz_sec⟩ ↦ ?_
  have hz_norm_gt : M < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hM_pos : 0 < M := div_pos (mul_pos zero_lt_two hσ₁_pos) hκ
  have hz_norm_pos : 0 < ‖z‖ := hM_pos.trans hz_norm_gt
  have hz_re_ge_cos : ‖z‖ * κ ≤ z.re :=
    Complex.norm_mul_cos_le_re_of_mem_closedSector (by linarith [Real.pi_pos, hθ.2]) hz_sec
  have h2σ₁_lt : 2 * σ₁ < z.re := by
    have hMκ : M * κ = 2 * σ₁ := div_mul_cancel₀ (2 * σ₁) hκ.ne'
    linarith [mul_lt_mul_of_pos_right hz_norm_gt hκ]
  have hz_re_ge_σ₁ : σ₁ ≤ z.re := by linarith
  have hz_re_pos : 0 < z.re := by linarith
  have hz_diff_ge : κ / 2 * ‖z‖ ≤ z.re - σ₁ := by linarith
  obtain ⟨hR_int_z, hdecomp_z⟩ := hR_decomp hz_re_ge_σ₁
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), R x * Complex.exp (-z * (x : ℂ))) =
      (∫ x in Set.Ioc 0 δ, R x * Complex.exp (-z * (x : ℂ))) +
        ∫ x in Set.Ioi δ, R x * Complex.exp (-z * (x : ℂ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hR_int_z.mono_set Ioc_subset_Ioi_self)
      (hR_int_z.mono_set (Ioi_subset_Ioi hδ_pos.le))]
  -- Bound the head integral over `(0, δ]`
  have hhead_le : ‖∫ x in Set.Ioc 0 δ, R x * Complex.exp (-z * (x : ℂ))‖ ≤
      K_head * (‖z‖ ^ (n + 1))⁻¹ := by
    have hint_pow : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(z.re * x)))
        (Set.Ioi 0) volume := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1)
        (by positivity) hz_re_pos).congr_fun (fun x (_ : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hint_maj : IntegrableOn (fun x : ℝ ↦ C * (x ^ n * Real.exp (-(z.re * x))))
        (Set.Ioi 0) volume := hint_pow.const_mul C
    have hint_rpow_eq : (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(z.re * x))) =
        (n.factorial : ℝ) / z.re ^ (n + 1) := by
      have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hz_re_pos
      have hcongr : (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(z.re * x))) =
          ∫ x in Set.Ioi (0 : ℝ), x ^ ((n : ℝ) + 1 - 1) * Real.exp (-(z.re * x)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
          rw [add_sub_cancel_right, Real.rpow_natCast]
      rw [hcongr, h1, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow hz_re_pos.le,
        show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        div_eq_inv_mul]
    calc ‖∫ x in Set.Ioc 0 δ, R x * Complex.exp (-z * (x : ℂ))‖
        ≤ ∫ x in Set.Ioc 0 δ, ‖R x * Complex.exp (-z * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioc 0 δ, C * (x ^ n * Real.exp (-(z.re * x))) := by
          refine integral_mono_ae (hR_int_z.mono_set Ioc_subset_Ioi_self).norm
            (hint_maj.mono_set Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, neg_mul,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hR_bound x hx) (Real.exp_pos _).le
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), C * (x ^ n * Real.exp (-(z.re * x))) := by
          refine setIntegral_mono_set hint_maj ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          positivity
      _ = C * ((n.factorial : ℝ) / z.re ^ (n + 1)) := by
          rw [integral_const_mul, hint_rpow_eq]
      _ ≤ K_head * (‖z‖ ^ (n + 1))⁻¹ := by
          dsimp only [K_head]
          have hpow_le : (‖z‖ * κ) ^ (n + 1) ≤ z.re ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) hz_re_ge_cos (n + 1)
          have hdiv_le : (n.factorial : ℝ) / z.re ^ (n + 1) ≤
              (n.factorial : ℝ) / (‖z‖ * κ) ^ (n + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (pow_pos (mul_pos hz_norm_pos hκ) (n + 1)) hpow_le
          refine (mul_le_mul_of_nonneg_left hdiv_le hC_nn).trans_eq ?_
          rw [mul_pow]
          field_simp [hκ.ne', hz_norm_pos.ne']
  -- Bound the tail integral over `(δ, ∞)`
  have htail_le : ‖∫ x in Set.Ioi δ, R x * Complex.exp (-z * (x : ℂ))‖ ≤
      K_tail * (‖z‖ ^ (n + 1))⁻¹ := by
    calc ‖∫ x in Set.Ioi δ, R x * Complex.exp (-z * (x : ℂ))‖
        ≤ ∫ x in Set.Ioi δ, ‖R x * Complex.exp (-z * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi δ, Real.exp (-c₁ * ‖z‖) *
            ‖R x * Complex.exp (-(σ₁ : ℂ) * (x : ℂ))‖ := by
          refine integral_mono_ae (hR_int_z.mono_set (Ioi_subset_Ioi hδ_pos.le)).norm
            (hR_σ₁.norm.const_mul (Real.exp (-c₁ * ‖z‖))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : δ < x)
          have hsplit_exp : R x * Complex.exp (-z * (x : ℂ)) =
              Complex.exp (-(z - σ₁) * (x : ℂ)) *
                (R x * Complex.exp (-(σ₁ : ℂ) * (x : ℂ))) := by
            rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
          rw [hsplit_exp, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
            Complex.sub_re, Complex.ofReal_re]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          dsimp only [c₁]
          have h1 : κ / 2 * ‖z‖ * δ ≤ (z.re - σ₁) * x :=
            mul_le_mul hz_diff_ge hx.le hδ_pos.le (by linarith)
          linarith
      _ = Real.exp (-c₁ * ‖z‖) * I_δ := integral_const_mul _ _
      _ ≤ (((((n + 1).factorial : ℝ) / c₁ ^ (n + 1)) * (‖z‖ ^ (n + 1))⁻¹) * I_δ) :=
          mul_le_mul_of_nonneg_right
            (exp_neg_mul_le_factorial_div_pow_mul_inv_pow hc₁_pos hz_norm_pos (n + 1)) hI_δ_nn
      _ = K_tail * (‖z‖ ^ (n + 1))⁻¹ := by dsimp only [K_tail]; ring
  rw [hdecomp_z, hsplit, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hz_norm_pos.le (n + 1)))]
  calc ‖(∫ x in Set.Ioc 0 δ, R x * Complex.exp (-z * (x : ℂ))) +
        ∫ x in Set.Ioi δ, R x * Complex.exp (-z * (x : ℂ))‖
      ≤ ‖∫ x in Set.Ioc 0 δ, R x * Complex.exp (-z * (x : ℂ))‖ +
          ‖∫ x in Set.Ioi δ, R x * Complex.exp (-z * (x : ℂ))‖ := norm_add_le _ _
    _ ≤ K_head * (‖z‖ ^ (n + 1))⁻¹ + K_tail * (‖z‖ ^ (n + 1))⁻¹ := add_le_add hhead_le htail_le
    _ = (K_head + K_tail) * (‖z‖ ^ (n + 1))⁻¹ := by ring

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors (complex-power scale, exponentially
integrable form).** Equivalent $O(z^{-(n + 1)})$ formulation of
`isBigO_laplace_sub_sum_closedSector_of_exp_integrableOn`. -/
theorem isBigO_laplace_sub_sum_closedSector_pow_of_exp_integrableOn
    {f : ℝ → ℂ} {σ₀ : ℝ} {n : ℕ} {ξ : ℕ → ℂ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-(σ₀ : ℂ) * (x : ℂ)))
      (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, ξ j * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (z ^ (n + 1))⁻¹) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    (isBigO_laplace_sub_sum_closedSector_of_exp_integrableOn hθ hf_int hf_asymp)
  rw [isBigO_iff]
  refine ⟨C, hC.mono fun z hz ↦ ?_⟩
  rwa [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (n + 1))),
    ← norm_pow, ← norm_inv] at hz

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors ($L^1(0, \infty)$ specialization).**
If $f \in L^1((0, \infty), \mathbb{C})$ satisfies
$f(x) - \sum_{j=0}^{n-1} \xi(j)\,\frac{x^j}{j!} = O(x^n)$ as $x \to 0^+$ and
$\theta \in (0, \pi / 2)$, then
$\int_0^\infty f(x)\,\mathrm{e}^{-z x}\,\mathrm{d}x - \sum_{j=0}^{n-1} \xi(j)\,z^{-(j+1)} =
O(\|z\|^{-(n + 1)})$ along
$\mathrm{cocompact}\,\mathbb{C} \sqcap \mathcal{P}(\overline{\Sigma}_\theta)$. -/
theorem isBigO_laplace_sub_sum_closedSector
    {f : ℝ → ℂ} {n : ℕ} {ξ : ℕ → ℂ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, ξ j * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (‖z‖ ^ (n + 1))⁻¹) :=
  isBigO_laplace_sub_sum_closedSector_of_exp_integrableOn (σ₀ := 0) hθ
    (by simpa using hf_int) hf_asymp

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors ($L^1(0, \infty)$ complex-power form).** -/
theorem isBigO_laplace_sub_sum_closedSector_pow
    {f : ℝ → ℂ} {n : ℕ} {ξ : ℕ → ℂ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, ξ j * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (z ^ (n + 1))⁻¹) :=
  isBigO_laplace_sub_sum_closedSector_pow_of_exp_integrableOn (σ₀ := 0) hθ
    (by simpa using hf_int) hf_asymp

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors (real-valued $L^1(0, \infty)$ amplitude).**
Specialization to $f \colon \mathbb{R} \to \mathbb{R}$ and real Taylor coefficients
$\xi \colon \mathbb{N} \to \mathbb{R}$. -/
theorem isBigO_ofReal_laplace_sub_sum_closedSector
    {f : ℝ → ℝ} {n : ℕ} {ξ : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * (x ^ j / (j.factorial : ℝ)))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), (f x : ℂ) * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, (ξ j : ℂ) * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (‖z‖ ^ (n + 1))⁻¹) := by
  have hf_int_c : IntegrableOn (fun x : ℝ ↦ (f x : ℂ)) (Set.Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp hf_int
  have hf_asymp_c : (fun x : ℝ ↦ (f x : ℂ) - ∑ j ∈ Finset.range n,
      (ξ j : ℂ) * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp hf_asymp
    rw [isBigO_iff]
    refine ⟨C, hC.mono fun x hx ↦ ?_⟩
    have hcast : (f x : ℂ) - ∑ j ∈ Finset.range n,
        (ξ j : ℂ) * ((x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) =
        ((f x - ∑ j ∈ Finset.range n, ξ j * (x ^ j / (j.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rwa [hcast, Complex.norm_real]
  exact isBigO_laplace_sub_sum_closedSector hθ hf_int_c hf_asymp_c

/-- **Watson's Lemma on Closed Right-Half-Plane Sectors (real-valued $L^1(0, \infty)$ amplitude,
complex-power scale).** -/
theorem isBigO_ofReal_laplace_sub_sum_closedSector_pow
    {f : ℝ → ℝ} {n : ℕ} {ξ : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_asymp : (fun x : ℝ ↦ f x - ∑ j ∈ Finset.range n,
      ξ j * (x ^ j / (j.factorial : ℝ)))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) :
    (fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), (f x : ℂ) * Complex.exp (-z * (x : ℂ))) -
      ∑ j ∈ Finset.range n, (ξ j : ℂ) * (z ^ (j + 1))⁻¹)
        =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
          (fun z : ℂ ↦ (z ^ (n + 1))⁻¹) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    (isBigO_ofReal_laplace_sub_sum_closedSector hθ hf_int hf_asymp)
  rw [isBigO_iff]
  refine ⟨C, hC.mono fun z hz ↦ ?_⟩
  rwa [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) (n + 1))),
    ← norm_pow, ← norm_inv] at hz

end SectorWatsonsLemma

/-! ### 5. Positive Exponential Benchmark and Boundary Sharpness at $\theta = \pi / 2$ -/

section SharpnessWitnesses

private lemma iteratedDeriv_exp_neg :
    ∀ j : ℕ, iteratedDeriv j (fun x : ℝ ↦ Real.exp (-x)) =
      fun x : ℝ ↦ (-1 : ℝ) ^ j * Real.exp (-x)
  | 0 => by ext x; simp
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_exp_neg j]
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ j * Real.exp (-t))
        ((-1 : ℝ) ^ j * (Real.exp (-x) * (-1))) x :=
      ((hasDerivAt_id x).neg.exp).const_mul ((-1 : ℝ) ^ j)
    rw [hd.deriv, pow_succ]
    ring

/-- Explicit complex Laplace transform of the exponential benchmark $f(x) = \mathrm{e}^{-x}$ on
$\mathrm{Re}\,z > 0$: $\int_0^\infty \mathrm{e}^{-x}\mathrm{e}^{-z x}\,\mathrm{d}x =
(z + 1)^{-1}$. -/
theorem integral_exp_neg_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * Complex.exp (-z * (x : ℂ))) = (z + 1)⁻¹ := by
  have hz1 : 0 < (z + 1).re := by simp; linarith
  have heq : (fun x : ℝ ↦ (Real.exp (-x) : ℂ) * Complex.exp (-z * (x : ℂ))) =
      fun x : ℝ ↦ (x : ℂ) ^ 0 * Complex.exp (-(z + 1) * (x : ℂ)) := by
    ext x
    rw [pow_zero, one_mul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1; ring
  rw [heq, integral_pow_mul_cexp_Ioi hz1 0]
  simp [one_div]

/-- **Positive non-degenerate witness ($f(x) = \mathrm{e}^{-x}$).** For every
$\theta \in (0, \pi / 2)$ and every order $n \in \mathbb{N}$, $f(x) = \mathrm{e}^{-x}$ jointly
satisfies $L^1(0, \infty)$ integrability, the order-$n$ right-hand Taylor asymptotic expansion at
$0^+$ with $\xi_j = (-1)^j$, and the uniform sectorial Laplace asymptotic expansion on
$\overline{\Sigma}_\theta$. -/
theorem integrableOn_and_isBigO_laplace_exp_neg_closedSector
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) volume ∧
      ((fun x : ℝ ↦ Real.exp (-x) - ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ j * (x ^ j / (j.factorial : ℝ)))
          =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n)) ∧
      ((fun z : ℂ ↦ (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * Complex.exp (-z * (x : ℂ))) -
        ∑ j ∈ Finset.range n, ((-1 : ℂ) ^ j) * (z ^ (j + 1))⁻¹)
          =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector θ)]
            (fun z : ℂ ↦ (‖z‖ ^ (n + 1))⁻¹)) := by
  have hf_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := Real.contDiff_exp.comp contDiff_neg
  have hg_on : ContDiffOn ℝ n g (Set.Icc 0 1) :=
    (hg_smooth.of_le (by exact_mod_cast le_top)).contDiffOn
  have hderiv0 : ∀ j : ℕ, iteratedDerivWithin j g (Set.Icc 0 1) 0 = (-1 : ℝ) ^ j := fun j ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg_smooth.contDiffAt.of_le (by exact_mod_cast le_top)) (left_mem_Icc.mpr zero_le_one),
      iteratedDeriv_exp_neg j]
    simp
  have hf_asymp : (fun x : ℝ ↦ Real.exp (-x) - ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * (x ^ j / (j.factorial : ℝ)))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ n) := by
    refine (isBigO_sub_sum_iteratedDerivWithin_nhdsGT_of_contDiffOn zero_lt_one hg_on).congr_left
      fun x ↦ ?_
    refine congrArg (Real.exp (-x) - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hderiv0 j]
  have hf_lap := isBigO_ofReal_laplace_sub_sum_closedSector
    (ξ := fun j ↦ (-1 : ℝ) ^ j) hθ hf_int hf_asymp
  refine ⟨hf_int, hf_asymp, hf_lap.congr_left fun z ↦ ?_⟩
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  push_cast; rfl

/-- The indicator function $\mathbf{1}_{(0, 1]} \colon \mathbb{R} \to \mathbb{C}$ is Lebesgue
integrable on $(0, \infty)$. -/
theorem integrableOn_indicator_Ioc_one_Ioi :
    IntegrableOn (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) (Set.Ioi 0) volume := by
  have hint : IntegrableOn (1 : ℝ → ℂ) (Set.Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by simp)
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint).integrableOn

/-- The indicator function $\mathbf{1}_{(0, 1]} \colon \mathbb{R} \to \mathbb{C}$ satisfies the
first-order right-hand asymptotic $\mathbf{1}_{(0, 1]}(x) - 1 = O(x^1)$ as $x \to 0^+$. -/
theorem isBigO_indicator_Ioc_one_sub_one_nhdsGT :
    (fun x : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ) x - 1)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 1) := by
  rw [isBigO_iff]
  refine ⟨0, Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun x hx ↦ ?_⟩
  simp [Set.indicator_of_mem hx]

/-- **Boundary-sharpness counterexample at $\theta = \pi / 2$.** Although
$f = \mathbf{1}_{(0, 1]} \colon \mathbb{R} \to \mathbb{C}$ belongs to $L^1(0, \infty)$ and satisfies
$f(x) - 1 = O(x^1)$ as $x \to 0^+$, its Laplace remainder
$\int_0^\infty f(x)\,\mathrm{e}^{-z x}\,\mathrm{d}x - z^{-1}$ is **not** $O(\|z\|^{-2})$ on the
closed right half-plane $\overline{\Sigma}_{\pi / 2}$. -/
theorem not_isBigO_laplace_indicator_Ioc_one_closedSector_pi_div_two :
    ¬ ((fun z : ℂ ↦
        (∫ x in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ) x * Complex.exp (-z * (x : ℂ))) - z⁻¹)
          =O[Filter.cocompact ℂ ⊓ Filter.principal (Complex.closedSector (Real.pi / 2))]
            (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹)) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)
  intro hbig
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hbig
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (Filter.mem_inf_principal.mp hC_ev)
  obtain ⟨R, hR_ball⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨k, hk⟩ := exists_nat_gt (max R (max C 0))
  let y : ℝ := (k : ℝ) + 1
  have hy_gt_k : (k : ℝ) < y := lt_add_one (k : ℝ)
  have hy_gt_max : max R (max C 0) < y := hk.trans hy_gt_k
  have hy_pos : 0 < y := by positivity
  let z : ℂ := (y : ℂ) * Complex.I
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') Complex.I_ne_zero
  have hz_norm : ‖z‖ = y := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, Complex.norm_I, mul_one]
  have hz_sec : z ∈ Complex.closedSector (Real.pi / 2) := by
    rw [Complex.mem_closedSector_iff]
    refine Or.inr ?_
    dsimp only [z]
    rw [Complex.arg_ofReal_mul hy_pos Complex.I, Complex.arg_I,
      abs_of_pos (half_pos Real.pi_pos)]
  have hz_not_K : z ∉ K := fun hzK ↦ by
    have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_ball hzK
    linarith [le_max_left R (max C 0)]
  have hbound :
      ‖(∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) - z⁻¹‖ ≤
        C * ‖(‖z‖ ^ 2)⁻¹‖ :=
    hK_sub hz_not_K hz_sec
  -- Evaluate the Laplace integral of `1_{(0, 1]}` at `z = y * I`
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-z * (x : ℂ))) =
      (1 - Complex.exp (-z)) / z := by
    have hind : (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) =
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) := by
      ext x; dsimp only [f]; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hx]
    rw [hind, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℂ := fun x ↦ -z⁻¹ * Complex.exp (-z * (x : ℂ))
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
      have hm : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) x := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
      refine (hm.cexp.const_mul (-z⁻¹)).congr_deriv ?_
      field_simp [hz0]
    have hint_ivl : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl]
    dsimp only [F]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hz0]
    ring
  have hrem_eq : (1 - Complex.exp (-z)) / z - z⁻¹ = -Complex.exp (-z) / z := by
    field_simp [hz0]; ring
  have hexp_norm : ‖Complex.exp (-z)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-z).re = 0 := by simp [z]
    rw [hre, Real.exp_zero]
  rw [hint_eq, hrem_eq, norm_div, norm_neg, hexp_norm, hz_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg y))] at hbound
  have hy_le_C : y ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg y)
    have hlhs : 1 / y * y ^ 2 = y := by field_simp [hy_pos.ne']
    have hrhs : C * (y ^ 2)⁻¹ * y ^ 2 = C := by field_simp [hy_pos.ne']
    linarith
  have hC_lt_y : C < y := ((le_max_left C 0).trans (le_max_right R (max C 0))).trans_lt hy_gt_max
  linarith

end SharpnessWitnesses

end MeasureTheory
