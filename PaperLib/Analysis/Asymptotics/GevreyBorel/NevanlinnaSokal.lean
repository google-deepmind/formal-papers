module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Nevanlinna--Sokal Uniqueness Theorem

This module proves the complex Nevanlinna--Sokal uniqueness theorem for holomorphic functions on
complex Borel discs `Asymptotics.borelDisc` admitting uniform Gevrey-$1$ asymptotic expansions
`Asymptotics.HasUniformGevrey1On` in complex Banach spaces, together with its sharpness
counterexample $z \mapsto e^{-1/z}$:

1. **Nevanlinna--Sokal Uniqueness Theorem**:
   `Asymptotics.eqOn_zero_of_hasUniformGevrey1On_borelDisc` and
   `Asymptotics.eqOn_of_hasUniformGevrey1On_borelDisc`, proved via exponential decay on a
   shifted reciprocal right half-plane, Cauchy rectangle contour shifting, the identity theorem,
   and Fourier inversion.
2. **Sharpness counterexample**: `Asymptotics.not_hasUniformGevrey1On_exp_neg_inv_zero` shows that
   $z \mapsto e^{-1/z}$ does not satisfy a uniform Gevrey-$1$ zero asymptotic bound on
   `Asymptotics.borelDisc 0 R` for any $R > 0$.

## Main declarations

- `Asymptotics.eqOn_zero_of_hasUniformGevrey1On_borelDisc`: Nevanlinna--Sokal uniqueness theorem
  (zero asymptotic expansion case).
- `Asymptotics.eqOn_of_hasUniformGevrey1On_borelDisc`: Nevanlinna--Sokal uniqueness theorem
  (two-function equality case).
- `Asymptotics.eqOn_zero_of_hasUniformGevrey1On_laplaceHalfPlane`,
  `Asymptotics.eqOn_of_hasUniformGevrey1On_laplaceHalfPlane`: $\theta = 0$ specializations to
  `laplaceHalfPlane R⁻¹`.
- `Asymptotics.not_hasUniformGevrey1On_exp_neg_inv_zero`: sharpness counterexample showing that
  $z \mapsto e^{-1/z}$ fails `Asymptotics.HasUniformGevrey1On (borelDisc 0 R) _ 0`.

## References

* É. Borel, *Mémoire sur les séries divergentes*, Ann. Sci. Éc. Norm. Supér. (3) **16** (1899),
  DOI `10.24033/asens.463`.
* G. N. Watson, *A theory of asymptotic series*, Philos. Trans. R. Soc. Lond. Ser. A **211**
  (1912), DOI `10.1098/rsta.1912.0007`.
* F. Nevanlinna, *Zur Theorie der asymptotischen Potenzreihen*, Ann. Acad. Sci. Fenn. Ser. A
  **12** (1919), no. 3, 1–81.
* A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. **21**
  (1980), DOI `10.1063/1.524408`.
* W. Balser, *From Divergent Power Series to Analytic Functions*, Springer, 1994,
  DOI `10.1007/bfb0073564`.
* O. Costin, *Asymptotics and Borel Summability*, Chapman & Hall/CRC, 2008,
  DOI `10.1201/9781420070323`.
-/

public section

open Filter Finset MeasureTheory Metric Set Real
open scoped Topology BigOperators FourierTransform Interval

namespace Asymptotics

/-! ### Nevanlinna--Sokal Uniqueness Theorem -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (c * y)) (Iic 0) :=
    integrableOn_exp_mul_Iic hc 0
  have hpos : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Ioi 0) :=
    h1.congr_fun (fun y (hy : 0 < y) ↦ by simp [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Iic 0) :=
    h2.congr_fun (fun y (hy : y ≤ 0) ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_abs_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ |y| * Real.exp (-c * |y|)) := by
  have hhalf : 0 < c / 2 := half_pos hc
  refine ((integrable_exp_neg_mul_abs hhalf).const_mul (2 / c)).mono'
    (by fun_prop : Continuous fun y : ℝ ↦ |y| * Real.exp (-c * |y|)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (c / 2) * |y| ≤ Real.exp ((c / 2) * |y|) := by
    linarith [Real.add_one_le_exp ((c / 2) * |y|)]
  have h1 : |y| ≤ (2 / c) * Real.exp ((c / 2) * |y|) := by
    have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 / c)
    calc |y| = (2 / c) * ((c / 2) * |y|) := by field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp ((c / 2) * |y|) := this
  calc |y| * Real.exp (-c * |y|)
      ≤ ((2 / c) * Real.exp ((c / 2) * |y|)) * Real.exp (-c * |y|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 / c) * Real.exp (-(c / 2) * |y|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ih.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k)

private lemma eqOn_zero_of_hasUniformGevrey1On_borelDisc_zero {R : ℝ} (hR : 0 < R)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (borelDisc 0 R))
    (hzero : HasUniformGevrey1On (borelDisc 0 R) f 0) :
    EqOn f 0 (borelDisc 0 R) := by
  obtain ⟨C, hC, M, hM, hbound⟩ := hasUniformGevrey1On_iff.mp hzero
  have hbound' : ∀ n : ℕ, ∀ z ∈ borelDisc 0 R,
      ‖f z‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n :=
    fun n z hz ↦ by simpa using hbound n z hz
  -- Transfer to the half-plane `U = {u | -(1/R) < u.re}` via `u ↦ (u + 2/R)⁻¹`.
  let s₀ : ℝ := 2 / R
  have hs₀ : 0 < s₀ := by positivity
  let U : Set ℂ := {u : ℂ | -(1 / R) < u.re}
  let h : ℂ → E := fun u ↦ f ((u + (s₀ : ℂ))⁻¹)
  have hmaps : MapsTo (fun u : ℂ ↦ (u + (s₀ : ℂ))⁻¹) U (borelDisc 0 R) := by
    intro u (hu : -(1 / R) < u.re)
    have hre : 1 / R < (u + (s₀ : ℂ)).re := by
      have h2 : 2 / R = 1 / R + 1 / R := by ring
      simp only [Complex.add_re, Complex.ofReal_re, s₀, h2]; linarith
    have hne : u + (s₀ : ℂ) ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hre; linarith [one_div_pos.mpr hR]
    rw [mem_borelDisc_iff]
    refine ⟨inv_ne_zero hne, ?_⟩
    simpa [one_div] using hre
  have hh_diff : DifferentiableOn ℂ h U := by
    refine hf.comp (fun u (hu : -(1 / R) < u.re) ↦ ?_) hmaps
    have hne : u + (s₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (u + (s₀ : ℂ)).re = 0 := by rw [h0]; rfl
      have h2 : 2 / R = 1 / R + 1 / R := by ring
      simp only [Complex.add_re, Complex.ofReal_re, s₀, h2] at hre
      linarith [one_div_pos.mpr hR]
    exact ((differentiableAt_id.add_const (s₀ : ℂ)).inv hne).differentiableWithinAt
  -- Exponential decay of `h u` on `{0 ≤ u.re}` with rate `α = 1 / (Real.exp 1 * M)`.
  let α : ℝ := 1 / (Real.exp 1 * M)
  have hα : 0 < α := by positivity
  let C₁ : ℝ := C * Real.exp 1
  have hC₁ : 0 < C₁ := by positivity
  have hh_decay : ∀ u : ℂ, 0 ≤ u.re → ‖h u‖ ≤ C₁ * Real.exp (-α * ‖u‖) := by
    intro u hu_re
    have huU : u ∈ U := by
      change -(1 / R) < u.re; linarith [one_div_pos.mpr hR]
    have hnorm_le : ‖u‖ ≤ ‖u + (s₀ : ℂ)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      nlinarith
    let n : ℕ := Nat.floor (α * ‖u‖)
    have hn_le : (n : ℝ) ≤ α * ‖u‖ := Nat.floor_le (by positivity)
    have hn_gt : α * ‖u‖ - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (α * ‖u‖)]
    have hmain := hbound' n _ (hmaps huU)
    by_cases hn0 : n = 0
    · have hαu : α * ‖u‖ ≤ 1 := by
        have hlt : α * ‖u‖ < ((0 : ℕ) : ℝ) + 1 := hn0 ▸ Nat.lt_floor_add_one (α * ‖u‖)
        simp only [Nat.cast_zero, zero_add] at hlt
        exact hlt.le
      calc ‖h u‖ ≤ C * M ^ 0 * ((0 : ℕ).factorial : ℝ) * ‖(u + (s₀ : ℂ))⁻¹‖ ^ 0 :=
            hn0 ▸ hmain
        _ = C := by simp
        _ ≤ C * Real.exp (1 - α * ‖u‖) :=
            le_mul_of_one_le_right hC.le (Real.one_le_exp (by linarith))
        _ = C₁ * Real.exp (-α * ‖u‖) := by
            dsimp [C₁]; rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
    · have hu_pos : 0 < ‖u‖ := by
        by_contra h0
        have hu0 : ‖u‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        exact hn0 (by simp [n, hu0])
      have hu_add_pos : 0 < ‖u + (s₀ : ℂ)‖ := hu_pos.trans_le hnorm_le
      have hfac_bound : M ^ n * (n.factorial : ℝ) * ‖(u + (s₀ : ℂ))⁻¹‖ ^ n ≤
          Real.exp (-(n : ℝ)) := by
        have hstep1 : M ^ n * (n.factorial : ℝ) * ‖(u + (s₀ : ℂ))⁻¹‖ ^ n ≤
            (M * (n : ℝ) / ‖u‖) ^ n := by
          rw [norm_inv, div_pow, mul_pow]
          have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := factorial_le_pow_self n
          have h2 : ‖u + (s₀ : ℂ)‖⁻¹ ^ n ≤ ‖u‖⁻¹ ^ n :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ hu_pos hnorm_le) n
          calc M ^ n * (n.factorial : ℝ) * ‖u + (s₀ : ℂ)‖⁻¹ ^ n
              ≤ M ^ n * (n : ℝ) ^ n * ‖u‖⁻¹ ^ n :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                  (by positivity) (by positivity)
            _ = M ^ n * (n : ℝ) ^ n / ‖u‖ ^ n := by rw [inv_pow, div_eq_mul_inv]
        have hstep2 : M * (n : ℝ) / ‖u‖ ≤ (Real.exp 1)⁻¹ := by
          rw [div_le_iff₀ hu_pos]
          calc M * (n : ℝ) ≤ M * (α * ‖u‖) := mul_le_mul_of_nonneg_left hn_le hM.le
            _ = (Real.exp 1)⁻¹ * ‖u‖ := by
                dsimp [α]; field_simp [hM.ne', (Real.exp_pos 1).ne']
        calc M ^ n * (n.factorial : ℝ) * ‖(u + (s₀ : ℂ))⁻¹‖ ^ n
            ≤ (M * (n : ℝ) / ‖u‖) ^ n := hstep1
          _ ≤ ((Real.exp 1)⁻¹) ^ n := pow_le_pow_left₀ (by positivity) hstep2 n
          _ = Real.exp (-(n : ℝ)) := by
              rw [← Real.exp_neg, ← Real.exp_natCast_mul, mul_neg_one]
      calc ‖h u‖ ≤ C * (M ^ n * (n.factorial : ℝ) * ‖(u + (s₀ : ℂ))⁻¹‖ ^ n) := by
            simpa [mul_assoc] using hmain
        _ ≤ C * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hfac_bound hC.le
        _ ≤ C * Real.exp (1 - α * ‖u‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
        _ = C₁ * Real.exp (-α * ‖u‖) := by
            dsimp [C₁]; rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
  -- Define the Fourier-strip function `F z = ∫ y : ℝ, exp (I * z * y) • h (y * I)`.
  let F : ℂ → E := fun z ↦
    ∫ y : ℝ, Complex.exp (Complex.I * z * (y : ℂ)) • h ((y : ℂ) * Complex.I)
  let Sα : Set ℂ := {z : ℂ | |z.im| < α}
  have hh_cont_axis : Continuous (fun y : ℝ ↦ h ((y : ℂ) * Complex.I)) :=
    hh_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      change -(1 / R) < ((y : ℂ) * Complex.I).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, neg_lt_zero]
      exact one_div_pos.mpr hR
  have hh_axis_bound : ∀ y : ℝ, ‖h ((y : ℂ) * Complex.I)‖ ≤ C₁ * Real.exp (-α * |y|) := fun y ↦ by
    have hre : 0 ≤ ((y : ℂ) * Complex.I).re := by simp
    simpa [norm_mul, Complex.norm_I] using hh_decay ((y : ℂ) * Complex.I) hre
  -- Show `F` is holomorphic on the strip `Sα = {|z.im| < α}`.
  have hF_diff : DifferentiableOn ℂ F Sα := by
    intro z₀ (hz₀ : |z₀.im| < α)
    let δ : ℝ := (α - |z₀.im|) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀)
    have hrate : 0 < δ := hδ
    let G : ℂ → ℝ → E :=
      fun z y ↦ Complex.exp (Complex.I * z * (y : ℂ)) • h ((y : ℂ) * Complex.I)
    let G' : ℂ → ℝ → E :=
      fun z y ↦ (Complex.I * (y : ℂ) * Complex.exp (Complex.I * z * (y : ℂ))) •
        h ((y : ℂ) * Complex.I)
    have hG_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume :=
      Filter.Eventually.of_forall fun z ↦
        ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * z * (y : ℂ))).smul
          hh_cont_axis).aestronglyMeasurable
    have hG_int : Integrable (G z₀) volume := by
      refine ((integrable_exp_neg_mul_abs (sub_pos.mpr hz₀)).const_mul C₁).mono'
        (hG_meas.self_of_nhds) ?_
      filter_upwards with y
      have hexp_re : (Complex.I * z₀ * (y : ℂ)).re = -z₀.im * y := by simp
      rw [norm_smul, Complex.norm_exp, hexp_re]
      have h1 : -z₀.im * y ≤ |z₀.im| * |y| := by
        calc -z₀.im * y ≤ |-z₀.im * y| := le_abs_self _
          _ = |z₀.im| * |y| := by rw [abs_mul, abs_neg]
      calc Real.exp (-z₀.im * y) * ‖h ((y : ℂ) * Complex.I)‖
          ≤ Real.exp (|z₀.im| * |y|) * (C₁ * Real.exp (-α * |y|)) :=
            mul_le_mul (Real.exp_le_exp.mpr h1) (hh_axis_bound y) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = C₁ * Real.exp (-(α - |z₀.im|) * |y|) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hG'_meas : AEStronglyMeasurable (G' z₀) volume :=
      ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.I * (y : ℂ) * Complex.exp (Complex.I * z₀ * (y : ℂ))).smul
        hh_cont_axis).aestronglyMeasurable
    have hbound_int : Integrable (fun y : ℝ ↦ C₁ * (|y| * Real.exp (-δ * |y|))) volume :=
      (integrable_abs_mul_exp_neg_mul_abs hrate).const_mul C₁
    have hG'_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ δ,
        ‖G' z y‖ ≤ C₁ * (|y| * Real.exp (-δ * |y|)) := by
      filter_upwards with y z hz
      have hzim : |z.im| ≤ |z₀.im| + δ := by
        have h1 : |z.im - z₀.im| < δ := by
          simpa using (Complex.abs_im_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.mp hz)
        linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
      have hexp_re : (Complex.I * z * (y : ℂ)).re = -z.im * y := by simp
      have h1 : -z.im * y ≤ (|z₀.im| + δ) * |y| := by
        calc -z.im * y ≤ |-z.im * y| := le_abs_self _
          _ = |z.im| * |y| := by rw [abs_mul, abs_neg]
          _ ≤ (|z₀.im| + δ) * |y| := mul_le_mul_of_nonneg_right hzim (abs_nonneg y)
      dsimp [G']
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, hexp_re]
      calc |y| * Real.exp (-z.im * y) * ‖h ((y : ℂ) * Complex.I)‖
          ≤ |y| * Real.exp ((|z₀.im| + δ) * |y|) * (C₁ * Real.exp (-α * |y|)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (abs_nonneg y))
              (hh_axis_bound y) (norm_nonneg _) (by positivity)
        _ = C₁ * (|y| * Real.exp (-δ * |y|)) := by
            rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]
            have hδ_eq : (|z₀.im| + δ) * |y| + -α * |y| = -δ * |y| := by
              dsimp [δ]; ring
            rw [hδ_eq]; ring
    have hG_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (G · y) (G' z y) z := by
      filter_upwards with y z _
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (y : ℂ)) (Complex.I * (y : ℂ)) z := by
        simpa [mul_assoc] using ((hasDerivAt_id z).const_mul Complex.I).mul_const (y : ℂ)
      convert h1.cexp.smul_const (h ((y : ℂ) * Complex.I)) using 1
      simp [G', mul_comm, mul_left_comm]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hδ)
      hG_meas hG_int hG'_meas hG'_bound hbound_int
      hG_diff).2.differentiableAt.differentiableWithinAt
  -- For every real `a < 0`, Cauchy's rectangle theorem shifts `Re u = 0` to `Re u = X → ∞`,
  -- proving `F (a : ℂ) = 0`.
  have hF_neg : ∀ a : ℝ, a < 0 → F (a : ℂ) = 0 := by
    intro a ha
    let g : ℂ → E := fun u ↦ Complex.exp ((a : ℂ) * u) • h u
    have hg_diff : DifferentiableOn ℂ g U :=
      (Differentiable.differentiableOn (by fun_prop)).smul hh_diff
    have hg_bound : ∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ C₁ * Real.exp (a * u.re - α * ‖u‖) :=
        fun u hu ↦ by
      dsimp [g]
      rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
      calc Real.exp (a * u.re) * ‖h u‖
          ≤ Real.exp (a * u.re) * (C₁ * Real.exp (-α * ‖u‖)) :=
            mul_le_mul_of_nonneg_left (hh_decay u hu) (Real.exp_pos _).le
        _ = C₁ * Real.exp (a * u.re - α * ‖u‖) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    -- Show `‖F (a : ℂ)‖ ≤ C₁ * (2 / α) * exp (a * X)` for every `X > 0`.
    have hnorm_le_X : ∀ X : ℝ, 0 < X → ‖F (a : ℂ)‖ ≤ C₁ * (2 / α) * Real.exp (a * X) := by
      intro X hX
      -- For each `Y > 0`, apply Cauchy's theorem on `[0, X] × [-Y, Y]`.
      have hrect : ∀ Y : ℝ, 0 < Y →
          ‖∫ y in (-Y)..Y, g ((y : ℂ) * Complex.I)‖ ≤
            2 * X * C₁ * Real.exp (-α * Y) +
              (∫ y in (-Y)..Y, C₁ * Real.exp (a * X - α * |y|)) := by
        intro Y hY
        have hsub : [[(0 : ℝ), X]] ×ℂ [[(-Y : ℝ), Y]] ⊆ U := by
          intro w hw
          have hx0 : 0 ≤ w.re := by
            have := hw.1; rw [Set.uIcc_of_le hX.le] at this; exact this.1
          change -(1 / R) < w.re; linarith [one_div_pos.mpr hR]
        have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
          ((0 : ℝ) + (-Y : ℝ) * Complex.I) ((X : ℝ) + (Y : ℝ) * Complex.I)
          (by
            refine hg_diff.mono ?_
            simpa using hsub)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, Complex.ofReal_zero] at hcauchy
        have hI_eq :
            Complex.I • (∫ y in (-Y)..Y, g ((y : ℂ) * Complex.I)) =
              (∫ x in (0 : ℝ)..X, g ((x : ℂ) + (-Y : ℝ) * Complex.I)) -
              (∫ x in (0 : ℝ)..X, g ((x : ℂ) + (Y : ℝ) * Complex.I)) +
              Complex.I • (∫ y in (-Y)..Y, g ((X : ℂ) + (y : ℂ) * Complex.I)) :=
          (eq_of_sub_eq_zero hcauchy).symm
        have hnorm_eq : ‖∫ y in (-Y)..Y, g ((y : ℂ) * Complex.I)‖ =
            ‖Complex.I • (∫ y in (-Y)..Y, g ((y : ℂ) * Complex.I))‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
        rw [hnorm_eq, hI_eq]
        have hbot : ‖∫ x in (0 : ℝ)..X, g ((x : ℂ) + (-Y : ℝ) * Complex.I)‖ ≤
            X * (C₁ * Real.exp (-α * Y)) := by
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := X)
            (C := C₁ * Real.exp (-α * Y)) fun x hx ↦ by
              rw [Set.uIoc_of_le hX.le] at hx
              have hre : 0 ≤ ((x : ℂ) + (-Y : ℝ) * Complex.I).re := by simp [hx.1.le]
              have him_le : Y ≤ ‖(x : ℂ) + (-Y : ℝ) * Complex.I‖ := by
                have := Complex.abs_im_le_norm ((x : ℂ) + (-Y : ℝ) * Complex.I)
                simpa [abs_of_pos hY] using this
              calc ‖g ((x : ℂ) + (-Y : ℝ) * Complex.I)‖
                  ≤ C₁ * Real.exp (a * x - α * ‖(x : ℂ) + (-Y : ℝ) * Complex.I‖) := by
                    simpa using hg_bound _ hre
                _ ≤ C₁ * Real.exp (-α * Y) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1.le]))
                      hC₁.le
          simpa [abs_of_pos hX, mul_comm] using hbd
        have htop : ‖∫ x in (0 : ℝ)..X, g ((x : ℂ) + (Y : ℝ) * Complex.I)‖ ≤
            X * (C₁ * Real.exp (-α * Y)) := by
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := X)
            (C := C₁ * Real.exp (-α * Y)) fun x hx ↦ by
              rw [Set.uIoc_of_le hX.le] at hx
              have hre : 0 ≤ ((x : ℂ) + (Y : ℝ) * Complex.I).re := by simp [hx.1.le]
              have him_le : Y ≤ ‖(x : ℂ) + (Y : ℝ) * Complex.I‖ := by
                have := Complex.abs_im_le_norm ((x : ℂ) + (Y : ℝ) * Complex.I)
                simpa [abs_of_pos hY] using this
              calc ‖g ((x : ℂ) + (Y : ℝ) * Complex.I)‖
                  ≤ C₁ * Real.exp (a * x - α * ‖(x : ℂ) + (Y : ℝ) * Complex.I‖) := by
                    simpa using hg_bound _ hre
                _ ≤ C₁ * Real.exp (-α * Y) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1.le]))
                      hC₁.le
          simpa [abs_of_pos hX, mul_comm] using hbd
        have hright : ‖Complex.I • ∫ y in (-Y)..Y, g ((X : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            ∫ y in (-Y)..Y, C₁ * Real.exp (a * X - α * |y|) := by
          rw [norm_smul, Complex.norm_I, one_mul]
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
          · filter_upwards with y _
            have hre : 0 ≤ ((X : ℂ) + (y : ℂ) * Complex.I).re := by simp [hX.le]
            have him_le : |y| ≤ ‖(X : ℂ) + (y : ℂ) * Complex.I‖ := by
              simpa using Complex.abs_im_le_norm ((X : ℂ) + (y : ℂ) * Complex.I)
            calc ‖g ((X : ℂ) + (y : ℂ) * Complex.I)‖
                ≤ C₁ * Real.exp (a * X - α * ‖(X : ℂ) + (y : ℂ) * Complex.I‖) := by
                  simpa using hg_bound _ hre
              _ ≤ C₁ * Real.exp (a * X - α * |y|) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₁.le
          · exact (by fun_prop : Continuous fun y : ℝ ↦
              C₁ * Real.exp (a * X - α * |y|)).intervalIntegrable _ _
        calc ‖(∫ x in (0 : ℝ)..X, g ((x : ℂ) + (-Y : ℝ) * Complex.I)) -
                (∫ x in (0 : ℝ)..X, g ((x : ℂ) + (Y : ℝ) * Complex.I)) +
                Complex.I • ∫ y in (-Y)..Y, g ((X : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ ‖∫ x in (0 : ℝ)..X, g ((x : ℂ) + (-Y : ℝ) * Complex.I)‖ +
              ‖∫ x in (0 : ℝ)..X, g ((x : ℂ) + (Y : ℝ) * Complex.I)‖ +
              ‖Complex.I • ∫ y in (-Y)..Y, g ((X : ℂ) + (y : ℂ) * Complex.I)‖ := by
              calc _ ≤ ‖(∫ x in (0 : ℝ)..X, g ((x : ℂ) + (-Y : ℝ) * Complex.I)) -
                        (∫ x in (0 : ℝ)..X, g ((x : ℂ) + (Y : ℝ) * Complex.I))‖ +
                        ‖Complex.I • ∫ y in (-Y)..Y, g ((X : ℂ) + (y : ℂ) * Complex.I)‖ :=
                      norm_add_le _ _
                _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
          _ ≤ 2 * X * C₁ * Real.exp (-α * Y) +
                ∫ y in (-Y)..Y, C₁ * Real.exp (a * X - α * |y|) := by linarith
      -- Let `Y → +∞`.
      have hg_int_axis : Integrable (fun y : ℝ ↦ g ((y : ℂ) * Complex.I)) := by
        refine ((integrable_exp_neg_mul_abs hα).const_mul C₁).mono'
          ((by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp ((a : ℂ) * ((y : ℂ) * Complex.I))).smul
            hh_cont_axis).aestronglyMeasurable ?_
        filter_upwards with y
        have hre : ((a : ℂ) * ((y : ℂ) * Complex.I)).re = 0 := by simp
        rw [norm_smul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
        exact hh_axis_bound y
      have hF_eq_g : F (a : ℂ) = ∫ y : ℝ, g ((y : ℂ) * Complex.I) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp [g]; congr 2; ring
      have hlim_lhs : Tendsto (fun Y : ℝ ↦ ‖∫ y in (-Y)..Y, g ((y : ℂ) * Complex.I)‖)
          atTop (𝓝 ‖F (a : ℂ)‖) := by
        rw [hF_eq_g]
        exact (intervalIntegral_tendsto_integral hg_int_axis tendsto_neg_atTop_atBot
          tendsto_id).norm
      have hrhs_int : Integrable (fun y : ℝ ↦ C₁ * Real.exp (a * X - α * |y|)) := by
        have heq : (fun y : ℝ ↦ C₁ * Real.exp (a * X - α * |y|)) =
            fun y : ℝ ↦ (C₁ * Real.exp (a * X)) * Real.exp (-α * |y|) := by
          ext y; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
        rw [heq]
        exact (integrable_exp_neg_mul_abs hα).const_mul _
      have hint_exp_abs : ∫ y : ℝ, Real.exp (-α * |y|) = 2 / α := by
        have h1 : ∫ y in Ioi (0 : ℝ), Real.exp (-α * |y|) = α⁻¹ := by
          have hcongr : ∫ y in Ioi (0 : ℝ), Real.exp (-α * |y|) =
              ∫ y in Ioi (0 : ℝ), Real.exp (-α * y) :=
            setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by simp [abs_of_pos hy]
          rw [hcongr, integral_exp_mul_Ioi (neg_neg_of_pos hα) 0]
          simp
        have h2 : ∫ y in Iic (0 : ℝ), Real.exp (-α * |y|) = α⁻¹ := by
          have hcongr : ∫ y in Iic (0 : ℝ), Real.exp (-α * |y|) =
              ∫ y in Iic (0 : ℝ), Real.exp (α * y) :=
            setIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ 0) ↦ by
              rw [abs_of_nonpos hy]; ring_nf
          rw [hcongr, integral_exp_mul_Iic hα 0]
          simp
        have hsplit : ∫ y : ℝ, Real.exp (-α * |y|) =
            (∫ y in Iic (0 : ℝ), Real.exp (-α * |y|)) +
            (∫ y in Ioi (0 : ℝ), Real.exp (-α * |y|)) := by
          rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
            setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              (integrable_exp_neg_mul_abs hα).integrableOn
              (integrable_exp_neg_mul_abs hα).integrableOn]
        rw [hsplit, h1, h2]; ring
      have hrhs_val : ∫ y : ℝ, C₁ * Real.exp (a * X - α * |y|) =
          C₁ * (2 / α) * Real.exp (a * X) := by
        have heq : (fun y : ℝ ↦ C₁ * Real.exp (a * X - α * |y|)) =
            fun y : ℝ ↦ (C₁ * Real.exp (a * X)) * Real.exp (-α * |y|) := by
          ext y; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
        rw [heq, integral_const_mul, hint_exp_abs]; ring
      have hlim_rhs : Tendsto
          (fun Y : ℝ ↦ 2 * X * C₁ * Real.exp (-α * Y) +
            ∫ y in (-Y)..Y, C₁ * Real.exp (a * X - α * |y|))
          atTop (𝓝 (0 + C₁ * (2 / α) * Real.exp (a * X))) := by
        refine Tendsto.add ?_ ?_
        · simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (2 * X * C₁)
        · rw [← hrhs_val]
          exact intervalIntegral_tendsto_integral hrhs_int tendsto_neg_atTop_atBot tendsto_id
      rw [zero_add] at hlim_rhs
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (eventually_atTop.mpr ⟨1, fun Y hY ↦ hrect Y (by linarith)⟩)
    -- Let `X → +∞` to get `‖F (a : ℂ)‖ ≤ 0`.
    have hlim_X : Tendsto (fun X : ℝ ↦ C₁ * (2 / α) * Real.exp (a * X)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg ha)).const_mul (C₁ * (2 / α))
    have hnorm0 : ‖F (a : ℂ)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_X
        (eventually_atTop.mpr ⟨1, fun X hX ↦ hnorm_le_X X (by linarith)⟩)
    exact norm_le_zero_iff.mp hnorm0
  -- Identity theorem on the strip `Sα`: `F` vanishes identically on `Sα`, hence on all of `ℝ`.
  have hSα_open : IsOpen Sα :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSα_conn : IsPreconnected Sα := by
    have hEq : Sα = {z : ℂ | -α < z.im} ∩ {z : ℂ | z.im < α} := by
      ext z; simp [Sα, abs_lt]
    rw [hEq]
    exact ((convex_halfSpace_im_gt (-α)).inter (convex_halfSpace_im_lt α)).isPreconnected
  have hF_an : AnalyticOnNhd ℂ F Sα := hF_diff.analyticOnNhd hSα_open
  have h0_an : AnalyticOnNhd ℂ (0 : ℂ → E) Sα := analyticOnNhd_const
  have hfreq : ∃ᶠ z in 𝓝[≠] ((-1 : ℝ) : ℂ), F z = (0 : ℂ → E) z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    let a : ℝ := -1 - min (ε / 2) (1 / 2)
    have ha_neg : a < 0 := by dsimp [a]; linarith
    have ha_ne : (a : ℂ) ≠ ((-1 : ℝ) : ℂ) := by
      intro heq
      have : a = -1 := Complex.ofReal_injective heq
      linarith
    refine ⟨(a : ℂ), ?_, hF_neg a ha_neg, ha_ne⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsub : a - (-1 : ℝ) = -min (ε / 2) (1 / 2) := by dsimp [a]; ring
    rw [hsub, abs_neg, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hF_zero_Sα : EqOn F 0 Sα :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF_an h0_an hSα_conn
      (by simp [Sα, hα]) hfreq
  -- Apply Fourier inversion to `ψ(y) = h(y * I)` since `𝓕 ψ (w) = F (-2π w) = 0`.
  let ψ : ℝ → E := fun y ↦ h ((y : ℂ) * Complex.I)
  have hψ_cont : Continuous ψ := hh_cont_axis
  have hψ_int : Integrable ψ :=
    ((integrable_exp_neg_mul_abs hα).const_mul C₁).mono' hψ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hh_axis_bound)
  have h𝓕ψ_zero : 𝓕 ψ = 0 := by
    ext w
    rw [Real.fourier_eq', Pi.zero_apply]
    have hEq : (∫ y : ℝ, Complex.exp (((-2 * π * inner ℝ y w : ℝ) : ℂ) * Complex.I) • ψ y) =
        F ((-2 * π * w : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp [ψ]
      congr 2
      simp only [conj_trivial]
      push_cast; ring
    rw [hEq]
    exact hF_zero_Sα (by simp [Sα, hα])
  have hψ_zero : ψ = 0 := by
    have hinv := hψ_cont.fourierInv_fourier_eq hψ_int (h𝓕ψ_zero ▸ integrable_zero _ _ _)
    rw [h𝓕ψ_zero] at hinv
    have h0 : 𝓕⁻ (0 : ℝ → E) = 0 := by
      ext y; simp [Real.fourierInv_eq']
    rw [h0] at hinv
    exact hinv.symm
  -- Identity theorem on `U` gives `h = 0` on `U`, hence `f = 0` on `borelDisc 0 R`.
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-(1 / R))).isPreconnected
  have hh_freq : ∃ᶠ u in 𝓝[≠] (0 : ℂ), h u = (0 : ℂ → E) u := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, congrFun hψ_zero (ε / 2), ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), Complex.norm_I, mul_one]
      exact half_lt_self hε
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hε).ne') Complex.I_ne_zero
  have hh_zero : EqOn h 0 U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hh_diff.analyticOnNhd hU_open)
      analyticOnNhd_const hU_conn (by
        change -(1 / R) < (0 : ℂ).re; simp only [Complex.zero_re, neg_lt_zero]
        exact one_div_pos.mpr hR) hh_freq
  -- Finally, `f = 0` on `borelDisc 0 R` since `borelDisc 0 R` is open and preconnected and
  -- `z ↦ z⁻¹ - s₀` maps `borelDisc 0 (R / 2)` into `U`.
  have hf_small : ∀ z ∈ borelDisc 0 (R / 2), f z = 0 := by
    intro z hz
    have huU : z⁻¹ - (s₀ : ℂ) ∈ U := by
      change -(1 / R) < (z⁻¹ - (s₀ : ℂ)).re
      have hzre : 2 / R < (z⁻¹).re := by
        have hz' := (mem_borelDisc_iff.mp hz).2
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_div] at hz'
        have heq : (R / 2)⁻¹ = 2 / R := by field_simp [hR.ne']
        linarith
      simp only [Complex.sub_re, Complex.ofReal_re, s₀]
      linarith [one_div_pos.mpr hR]
    have hval := hh_zero huU
    simpa [h, sub_add_cancel, inv_inv] using hval
  let z₀ : ℂ := ((R / 4 : ℝ) : ℂ)
  have hz₀_small : z₀ ∈ borelDisc 0 (R / 2) := by
    simpa [z₀] using ofReal_mul_exp_mem_borelDisc (θ := 0) (R := R / 2) (r := R / 4)
      (by linarith) (by linarith)
  have hz₀_mem : z₀ ∈ borelDisc 0 R :=
    borelDisc_mono (by linarith) (by linarith) hz₀_small
  have hev : f =ᶠ[𝓝 z₀] (0 : ℂ → E) :=
    Eventually.mono ((isOpen_borelDisc 0 (R / 2)).mem_nhds hz₀_small) hf_small
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.analyticOnNhd (isOpen_borelDisc 0 R))
    analyticOnNhd_const (isPreconnected_borelDisc 0 R) hz₀_mem hev

/-- **Nevanlinna--Sokal Uniqueness Theorem (zero case)**: a holomorphic function on
`borelDisc θ R` ($R > 0$) with values in a complex Banach space `E` and a uniform Gevrey-$1$ zero
asymptotic expansion vanishes identically on `borelDisc θ R`. -/
theorem eqOn_zero_of_hasUniformGevrey1On_borelDisc {θ R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (borelDisc θ R))
    (hzero : HasUniformGevrey1On (borelDisc θ R) f 0) :
    EqOn f 0 (borelDisc θ R) := by
  let g : ℂ → E := fun w ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * w)
  have hmaps : MapsTo (fun w : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * w)
      (borelDisc 0 R) (borelDisc θ R) := by
    intro w hw
    rw [mem_borelDisc_rotate_iff, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
    exact hw
  have hg_diff : DifferentiableOn ℂ g (borelDisc 0 R) :=
    hf.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmaps
  have hg_zero : HasUniformGevrey1On (borelDisc 0 R) g 0 := by
    have hrot := hzero.rotate θ
    have hcoef : (fun k : ℕ ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k • (0 : ℕ → E) k) = 0 := by
      ext k; simp
    rw [hcoef] at hrot
    exact hrot.mono_set hmaps
  have hg_eq : EqOn g 0 (borelDisc 0 R) :=
    eqOn_zero_of_hasUniformGevrey1On_borelDisc_zero hR hg_diff hg_zero
  intro z hz
  have h1 := hg_eq (mem_borelDisc_rotate_iff.mp hz)
  simpa [g, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] using h1

/-- **Nevanlinna--Sokal Uniqueness Theorem**: two holomorphic functions on `borelDisc θ R`
($R > 0$) with values in a complex Banach space `E` sharing the same uniform Gevrey-$1$
asymptotic expansion coincide on `borelDisc θ R`. -/
theorem eqOn_of_hasUniformGevrey1On_borelDisc {θ R : ℝ} (hR : 0 < R) {f g : ℂ → E} {c : ℕ → E}
    (hf : DifferentiableOn ℂ f (borelDisc θ R))
    (hg : DifferentiableOn ℂ g (borelDisc θ R))
    (hfc : HasUniformGevrey1On (borelDisc θ R) f c)
    (hgc : HasUniformGevrey1On (borelDisc θ R) g c) :
    EqOn f g (borelDisc θ R) := by
  have hsub_zero : HasUniformGevrey1On (borelDisc θ R) (fun z ↦ f z - g z) 0 := by
    simpa [sub_self] using hfc.sub hgc
  have h0 := eqOn_zero_of_hasUniformGevrey1On_borelDisc hR (hf.sub hg) hsub_zero
  intro z hz
  exact sub_eq_zero.mp (h0 hz)

/-- **Nevanlinna--Sokal Uniqueness Theorem** at angle $\theta = 0$ on `laplaceHalfPlane R⁻¹`
($R > 0$, zero asymptotic expansion case). -/
theorem eqOn_zero_of_hasUniformGevrey1On_laplaceHalfPlane {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹))
    (hzero : HasUniformGevrey1On (laplaceHalfPlane R⁻¹) f 0) :
    EqOn f 0 (laplaceHalfPlane R⁻¹) := by
  have hdisc : borelDisc 0 R = laplaceHalfPlane R⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  rw [← hdisc] at hf hzero ⊢
  exact eqOn_zero_of_hasUniformGevrey1On_borelDisc hR hf hzero

/-- **Nevanlinna--Sokal Uniqueness Theorem** at angle $\theta = 0$ on `laplaceHalfPlane R⁻¹`
($R > 0$, two-function equality case). -/
theorem eqOn_of_hasUniformGevrey1On_laplaceHalfPlane {R : ℝ} (hR : 0 < R) {f g : ℂ → E}
    {c : ℕ → E} (hf : DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹))
    (hg : DifferentiableOn ℂ g (laplaceHalfPlane R⁻¹))
    (hfc : HasUniformGevrey1On (laplaceHalfPlane R⁻¹) f c)
    (hgc : HasUniformGevrey1On (laplaceHalfPlane R⁻¹) g c) :
    EqOn f g (laplaceHalfPlane R⁻¹) := by
  have hdisc : borelDisc 0 R = laplaceHalfPlane R⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  rw [← hdisc] at hf hg hfc hgc ⊢
  exact eqOn_of_hasUniformGevrey1On_borelDisc hR hf hg hfc hgc

end Uniqueness

/-! ### Sharpness Counterexample -/

section Sharpness

/-- Sharpness of the Nevanlinna--Sokal hypothesis on `borelDisc 0 R` ($R > 0$): the function
$z \mapsto e^{-1/z}$ does not admit the zero uniform Gevrey-$1$ asymptotic expansion on
`borelDisc 0 R`. -/
theorem not_hasUniformGevrey1On_exp_neg_inv_zero {R : ℝ} (hR : 0 < R) :
    ¬ HasUniformGevrey1On (borelDisc 0 R) (fun z : ℂ ↦ Complex.exp (-z⁻¹)) 0 := by
  intro h
  obtain ⟨C, hC, M, hM, hbound⟩ := hasUniformGevrey1On_iff.mp h
  let s : ℝ := 2 / R
  let k : ℝ := C * M * Real.exp s + 1
  have hk : 0 < k := by positivity
  let w : ℂ := (s : ℂ) + (k : ℂ) * Complex.I
  have hw_re : w.re = s := by simp [w]
  have hw_im : w.im = k := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw_re
    have hs : 0 < s := by positivity
    linarith
  let z : ℂ := w⁻¹
  have hz_mem : z ∈ borelDisc 0 R := by
    rw [mem_borelDisc_iff]
    refine ⟨inv_ne_zero hw_ne, ?_⟩
    have hdiv : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) / z = w := by
      simp [z]
    rw [hdiv, hw_re]
    exact div_lt_div_of_pos_right one_lt_two hR
  have h1 := hbound 1 z hz_mem
  simp only [Finset.range_one, Finset.sum_singleton, smul_zero, Pi.zero_apply,
    sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1
  have hexp_norm : ‖Complex.exp (-z⁻¹)‖ = Real.exp (-s) := by
    have hzinv : -z⁻¹ = -w := by simp [z]
    rw [hzinv, Complex.norm_exp, Complex.neg_re, hw_re]
  have hk_le_w : k ≤ ‖w‖ := by
    have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    rw [hw_im, abs_of_pos hk] at him
    exact him
  have hz_norm_le : ‖z‖ ≤ k⁻¹ := by
    rw [show z = w⁻¹ by rfl, norm_inv]
    exact inv_anti₀ hk hk_le_w
  have hcm_le : Real.exp (-s) ≤ C * M * k⁻¹ := by
    calc Real.exp (-s) = ‖Complex.exp (-z⁻¹)‖ := hexp_norm.symm
      _ ≤ C * M * ‖z‖ := h1
      _ ≤ C * M * k⁻¹ := mul_le_mul_of_nonneg_left hz_norm_le (by positivity)
  have hmul : k * Real.exp (-s) ≤ C * M := by
    have hmul' := mul_le_mul_of_nonneg_left hcm_le hk.le
    have hk_ne : k ≠ 0 := hk.ne'
    calc k * Real.exp (-s) ≤ k * (C * M * k⁻¹) := hmul'
      _ = C * M := by field_simp [hk_ne]
  have hgt : C * M < k * Real.exp (-s) := by
    dsimp [k]
    rw [add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
    linarith [Real.exp_pos (-s)]
  linarith

end Sharpness

end Asymptotics
