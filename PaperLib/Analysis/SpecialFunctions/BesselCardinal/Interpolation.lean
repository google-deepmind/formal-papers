module

public import PaperLib.Analysis.SpecialFunctions.BesselCardinal.HermiteBasis

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Bernstein
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Grozev–Rahman Hermite Cardinal Interpolation at First-Order Bessel Zeros

This module proves the **Grozev–Rahman Hermite cardinal interpolation theorem** at the nonnegative
zeros `Real.besselJNatZero 1 r` ($j_{1,0} = 0 < j_{1,1} < j_{1,2} < \cdots$) of $J_1$: every even
entire function $F : \mathbb{C} \to \mathbb{C}$ of exponential type at most $2$ satisfying cubic
real-axis decay $\|F(t)\| \le C |t|^{-3}$ ($|t| \ge 1$) equals its globally convergent
Bessel–Hermite series
$$F(z) = \sum_{r = 0}^\infty \bigl(F(j_{1,r})\,A_r(z) + F'(j_{1,r})\,B_r(z)\bigr),$$
and the weighted half-line integrals of its summands converge absolutely.

## Main declarations

* `Complex.deriv_cubic_decay_of_expType_two`: Phragmén–Lindelöf and Bernstein derivative bound
  showing that an entire function of exponential type at most $2$ with $O(|t|^{-3})$ decay on
  $\mathbb{R}$ has derivative $F'(t) = O(|t|^{-3})$ on $\mathbb{R}$.
* `Complex.besselHermite_interpolant_properties`: global convergence, holomorphicity, and exact
  value/derivative interpolation of the Bessel–Hermite cardinal series at every node $j_{1,s}$.
* `Complex.summable_integral_norm_besselHermite_term_mul`: weighted $L^1(0, \infty)$ integrability
  of each Bessel–Hermite summand and absolute summability of their half-line $L^1(u\,\mathrm{d}u)$
  norms.
* `Complex.eq_tsum_besselHermite_of_expType_two`: **Grozev–Rahman Hermite cardinal interpolation
  theorem** on $\mathbb{C}$ for even entire functions of exponential type at most $2$ with cubic
  real-axis decay.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Metric Bornology
open scoped Topology Real

namespace Complex

/-! ### 1. Phragmén–Lindelöf and Bernstein Cubic Derivative Decay -/

/-- Any entire function `F : ℂ → ℂ` of exponential type at most `2` satisfying
`‖F t‖ ≤ C * |t| ^ (-3 : ℤ)` for `1 ≤ |t|` also satisfies `‖deriv F t‖ ≤ D * |t| ^ (-3 : ℤ)`
for `1 ≤ |t|`. -/
theorem deriv_cubic_decay_of_expType_two {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) :
    ∃ D ≥ 0, ∀ t : ℝ, 1 ≤ |t| → ‖deriv F (t : ℂ)‖ ≤ D * |t| ^ (-3 : ℤ) := by
  obtain ⟨C₁, hC₁⟩ := hF_exp; obtain ⟨C₂, hC₂⟩ := hF_decay
  set M₁ : ℝ := max C₁ 0; set M₂ : ℝ := max C₂ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _; have hM₂ : 0 ≤ M₂ := le_max_right _ _
  obtain ⟨B₀, hB₀, hFB₀⟩ : ∃ B₀ ≥ 0, ∀ t : ℝ, |t| ≤ 1 → ‖F (t : ℂ)‖ ≤ B₀ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((hF_diff.continuous.comp continuous_ofReal).continuousOn)
    exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t (abs_le.mp ht)).trans (le_max_left _ _)⟩
  set B : ℝ := max B₀ M₂
  have hB : 0 ≤ B := le_trans hB₀ (le_max_left _ _)
  let g : ℂ → ℂ := fun w ↦ (w / 2) ^ 3 * F (w / 2)
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_id.div_const 2).pow 3).mul (hF_diff.comp (differentiable_id.div_const 2))
  have hg_bdd : ∀ s : ℝ, ‖g (s : ℂ)‖ ≤ B := fun s ↦ by
    dsimp only [g]
    rw [norm_mul, norm_pow, show ((s : ℂ) / 2) = (((s / 2 : ℝ) : ℂ)) by push_cast; ring,
      norm_real, Real.norm_eq_abs]
    by_cases hs : 1 ≤ |s / 2|
    · have h1 := (hC₂ (s / 2) hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
      have hpos : 0 < |s / 2| := by linarith
      calc |s / 2| ^ 3 * ‖F ((s / 2 : ℝ) : ℂ)‖
          ≤ |s / 2| ^ 3 * (M₂ * |s / 2| ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M₂ := by rw [zpow_neg, zpow_ofNat]; field_simp [hpos.ne']
        _ ≤ B := le_max_right _ _
    · push Not at hs
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) hs.le) (hFB₀ (s / 2) hs.le)
        (norm_nonneg _) zero_le_one).trans (by linarith [le_max_left B₀ M₂])
  have hcube_exp : ∀ x : ℝ, 0 ≤ x → x ^ 3 ≤ 6 * Real.exp x := fun x hx ↦ by
    have h := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h ⊢; nlinarith [sq_nonneg x]
  have hphrag : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ w : ℂ, 0 ≤ σ * w.im →
      ‖g w‖ ≤ B * Real.exp (σ * w.im) := by
    intro σ hσ w hw
    let h : ℂ → ℂ := fun u ↦ exp (-u) * g ((σ : ℂ) * I * u)
    have hh_diff : Differentiable ℂ h :=
      (differentiable_id.neg.cexp).mul (hg_diff.comp (differentiable_id.const_mul _))
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hgrowth : ∀ u : ℂ, 0 ≤ u.re → ‖h u‖ ≤ (‖u‖ / 2) ^ 3 * M₁ := fun u hu ↦ by
      dsimp only [h, g]
      rw [norm_mul, norm_mul, norm_pow, norm_exp, neg_re, norm_div, Complex.norm_ofNat,
        norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hσ_abs, one_mul, norm_I, one_mul]
      have hF_bd := (hC₁ ((σ : ℂ) * I * u / 2)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.exp_pos _).le)
      have him_eq : ((σ : ℂ) * I * u / 2).im = σ * u.re / 2 := by simp
      rw [him_eq, show 2 * |σ * u.re / 2| = u.re by
        rw [abs_div, abs_mul, hσ_abs, one_mul, abs_of_nonneg hu, abs_of_pos two_pos]; ring]
        at hF_bd
      calc Real.exp (-u.re) * ((‖u‖ / 2) ^ 3 * ‖F ((σ : ℂ) * I * u / 2)‖)
          ≤ Real.exp (-u.re) * ((‖u‖ / 2) ^ 3 * (M₁ * Real.exp u.re)) := by gcongr
        _ = (‖u‖ / 2) ^ 3 * M₁ * (Real.exp (-u.re) * Real.exp u.re) := by ring
        _ = (‖u‖ / 2) ^ 3 * M₁ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have him_bd : ∀ y : ℝ, ‖h ((y : ℂ) * I)‖ ≤ B := fun y ↦ by
      dsimp only [h]
      rw [norm_mul, norm_exp, show (-((y : ℂ) * I)).re = 0 by simp, Real.exp_zero, one_mul,
        show (σ : ℂ) * I * ((y : ℂ) * I) = ((-(σ * y) : ℝ) : ℂ) by
          push_cast; linear_combination (σ : ℂ) * (y : ℂ) * I_sq]
      exact hg_bdd (-(σ * y))
    set u₀ : ℂ := ((σ * w.im : ℝ) : ℂ) + ((-(σ * w.re) : ℝ) : ℂ) * I
    have hu₀_re : 0 ≤ u₀.re := by simp [u₀, hw]
    have h_eps : ∀ ε : ℝ, 0 < ε → ‖exp (-(ε : ℂ) * u₀) * h u₀‖ ≤ B := fun ε hε ↦ by
      let hε_fun : ℂ → ℂ := fun u ↦ exp (-(ε : ℂ) * u) * h u
      have hdε : DiffContOnCl ℂ hε_fun {u : ℂ | 0 < u.re} :=
        ((differentiable_id.const_mul _).cexp.mul hh_diff).diffContOnCl
      have hexp_O : ∃ c < (2 : ℝ), ∃ K,
          hε_fun =O[cobounded ℂ ⊓ 𝓟 {u : ℂ | 0 < u.re}] fun u ↦ Real.exp (K * ‖u‖ ^ c) := by
        refine ⟨1, one_lt_two, 1, Asymptotics.IsBigO.of_bound (6 * M₁) ?_⟩
        rw [Filter.eventually_inf_principal]
        exact Eventually.of_forall fun u (hu : 0 < u.re) ↦ by
          dsimp only [hε_fun]
          rw [norm_mul, norm_exp, show (-(ε : ℂ) * u).re = -ε * u.re by simp,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one, one_mul]
          have h1 : Real.exp (-ε * u.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have h2 : (‖u‖ / 2) ^ 3 ≤ 6 * Real.exp ‖u‖ :=
            (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg u] : ‖u‖ / 2 ≤ ‖u‖) 3).trans
              (hcube_exp ‖u‖ (norm_nonneg u))
          calc Real.exp (-ε * u.re) * ‖h u‖ ≤ 1 * ((‖u‖ / 2) ^ 3 * M₁) :=
                mul_le_mul h1 (hgrowth u hu.le) (norm_nonneg _) zero_le_one
            _ ≤ 6 * M₁ * Real.exp ‖u‖ := by nlinarith
      have hre_tend : Tendsto (fun x : ℝ ↦ hε_fun (x : ℂ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun x : ℝ ↦
            (M₁ / (8 * ε ^ 3)) * ((ε * x) ^ 3 * Real.exp (-(ε * x)))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
          dsimp only [hε_fun]
          rw [norm_mul, norm_exp, show (-(ε : ℂ) * (x : ℂ)).re = -(ε * x) by simp]
          have hg0 := hgrowth (x : ℂ) (by simpa using hx)
          rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at hg0
          calc Real.exp (-(ε * x)) * ‖h (x : ℂ)‖
              ≤ Real.exp (-(ε * x)) * ((x / 2) ^ 3 * M₁) := by gcongr
            _ = (M₁ / (8 * ε ^ 3)) * ((ε * x) ^ 3 * Real.exp (-(ε * x))) := by
                field_simp [hε.ne']; ring
        · simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
            (tendsto_id.const_mul_atTop hε)).const_mul (M₁ / (8 * ε ^ 3))
      have him_ε : ∀ y : ℝ, ‖hε_fun ((y : ℂ) * I)‖ ≤ B := fun y ↦ by
        dsimp only [hε_fun]
        rw [norm_mul, norm_exp, show (-(ε : ℂ) * ((y : ℂ) * I)).re = 0 by simp,
          Real.exp_zero, one_mul]
        exact him_bd y
      exact PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real (f := hε_fun) hdε hexp_O
        hre_tend him_ε hu₀_re
    have hu₀_bd : ‖h u₀‖ ≤ B := by
      let f_eps : ℝ → ℝ := fun ε ↦ ‖exp (-(ε : ℂ) * u₀) * h u₀‖
      have hc : Continuous f_eps := by fun_prop
      have htend : Tendsto (fun k : ℕ ↦ f_eps (1 / ((k : ℝ) + 1))) atTop (𝓝 (f_eps 0)) :=
        (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : f_eps 0 = ‖h u₀‖ := by simp [f_eps]
      rw [← h0]
      exact le_of_tendsto htend (Eventually.of_forall fun k ↦ h_eps _ (by positivity))
    have harg_w : (σ : ℂ) * I * u₀ = w := by
      rcases hσ with rfl | rfl <;> (dsimp only [u₀]; apply Complex.ext <;> simp)
    dsimp only [h] at hu₀_bd
    rw [norm_mul, norm_exp, show (-u₀).re = -(σ * w.im) by simp [u₀], harg_w] at hu₀_bd
    calc ‖g w‖ = Real.exp (σ * w.im) * (Real.exp (-(σ * w.im)) * ‖g w‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (σ * w.im) * B := mul_le_mul_of_nonneg_left hu₀_bd (Real.exp_pos _).le
      _ = B * Real.exp (σ * w.im) := mul_comm _ _
  have hg_type : ∃ M : ℝ, ∀ w : ℂ, ‖g w‖ ≤ M * Real.exp |w.im| := by
    refine ⟨B, fun w ↦ ?_⟩
    rcases le_total 0 w.im with hw | hw
    · simpa [abs_of_nonneg hw] using hphrag 1 (Or.inl rfl) w (by linarith)
    · simpa [abs_of_nonpos hw] using hphrag (-1) (Or.inr rfl) w (by linarith)
  refine ⟨2 * B + 3 * M₂, by positivity, fun t ht ↦ ?_⟩
  have hbern := norm_deriv_le_of_exponentialType_one hg_diff hg_type hg_bdd (2 * t)
  have hdg : HasDerivAt g
      ((3 / 2) * (t : ℂ) ^ 2 * F (t : ℂ) + (1 / 2) * (t : ℂ) ^ 3 * deriv F (t : ℂ))
      ((2 * t : ℝ) : ℂ) := by
    have hdiv : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) ((2 * t : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id _).div_const (2 : ℂ)
    have h1 : HasDerivAt (fun w : ℂ ↦ (w / 2) ^ 3) ((3 / 2) * (t : ℂ) ^ 2) ((2 * t : ℝ) : ℂ) :=
      (hdiv.pow 3).congr_deriv (by push_cast; ring)
    have ht_eq : ((2 * t : ℝ) : ℂ) / 2 = (t : ℂ) := by push_cast; ring
    have hF_comp : HasDerivAt (fun w : ℂ ↦ F (w / 2)) (deriv F (t : ℂ) * (1 / 2))
        ((2 * t : ℝ) : ℂ) := by
      have hF_at : HasDerivAt F (deriv F (t : ℂ)) (((2 * t : ℝ) : ℂ) / 2) := by
        rw [ht_eq]; exact (hF_diff (t : ℂ)).hasDerivAt
      exact (HasDerivAt.comp ((2 * t : ℝ) : ℂ) hF_at hdiv).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (h1.mul hF_comp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp only [ht_eq]; ring)
  rw [hdg.deriv] at hbern
  have ht_pos : 0 < |t| := by linarith
  have hF_bd : ‖F (t : ℂ)‖ ≤ M₂ * |t| ^ (-3 : ℤ) :=
    (hC₂ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
  have htri : ‖(1 / 2 : ℂ) * (t : ℂ) ^ 3 * deriv F (t : ℂ)‖ ≤
      B + ‖(3 / 2 : ℂ) * (t : ℂ) ^ 2 * F (t : ℂ)‖ := by
    have h := norm_add_le ((3 / 2 : ℂ) * (t : ℂ) ^ 2 * F (t : ℂ) +
      (1 / 2 : ℂ) * (t : ℂ) ^ 3 * deriv F (t : ℂ)) (-((3 / 2 : ℂ) * (t : ℂ) ^ 2 * F (t : ℂ)))
    rw [add_neg_cancel_comm, norm_neg] at h; linarith
  have hterm1 : ‖(1 / 2 : ℂ) * (t : ℂ) ^ 3 * deriv F (t : ℂ)‖ =
      (1 / 2) * |t| ^ 3 * ‖deriv F (t : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_div, norm_one,
      Complex.norm_ofNat]
  have hterm2 : ‖(3 / 2 : ℂ) * (t : ℂ) ^ 2 * F (t : ℂ)‖ ≤ (3 / 2) * M₂ := by
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_div, Complex.norm_ofNat,
      Complex.norm_ofNat]
    calc (3 / 2) * |t| ^ 2 * ‖F (t : ℂ)‖
        ≤ (3 / 2) * |t| ^ 2 * (M₂ * |t| ^ (-3 : ℤ)) := by gcongr
      _ = (3 / 2) * M₂ * |t|⁻¹ := by rw [zpow_neg, zpow_ofNat]; field_simp [ht_pos.ne']
      _ ≤ (3 / 2) * M₂ * 1 := by gcongr; exact inv_le_one_of_one_le₀ ht
      _ = (3 / 2) * M₂ := mul_one _
  rw [hterm1] at htri
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht_pos 3)]
  linarith

/-! ### 2. Global Exponential-Type Bounds on `besselHermiteKernel`, `A_r`, and `B_r` -/

private lemma norm_besselJNormalized_one_sq_le (w : ℂ) :
    ‖besselJNormalized 1 (w ^ 2)‖ ≤ 2 * Real.exp 1 * Real.exp |w.im| := by
  by_cases hw1 : ‖w‖ ≤ 1
  · have hsph : ∀ ζ ∈ frontier (ball (0 : ℂ) 1),
        ‖besselJNormalized 1 (ζ ^ 2)‖ ≤ 2 * Real.exp 1 := fun ζ hζ ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
      have hrel := besselJ_one_eq_half_mul_besselJNormalized ζ
      have heq : besselJNormalized 1 (ζ ^ 2) = 2 * besselJ 1 ζ / ζ := by
        field_simp [hζ0]; linear_combination -2 * hrel
      rw [heq, norm_div, norm_mul, Complex.norm_ofNat, hζ, div_one]
      have hJ1 : ‖besselJ (1 : ℤ) ζ‖ ≤ Real.exp |ζ.im| := norm_besselJ_int_le_exp_abs_im 1 ζ
      simp only [Int.cast_one] at hJ1
      exact mul_le_mul_of_nonneg_left
        (hJ1.trans (Real.exp_le_exp.mpr ((abs_im_le_norm ζ).trans_eq hζ))) zero_le_two
    have hle1 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (((differentiable_besselJNormalized 1).comp (differentiable_pow 2)).diffContOnCl)
      hsph (by rwa [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff])
    exact hle1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg _)))
  · push Not at hw1
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1; linarith
    have hrel := besselJ_one_eq_half_mul_besselJNormalized w
    have heq : besselJNormalized 1 (w ^ 2) = 2 * besselJ 1 w / w := by
      field_simp [hw0]; linear_combination -2 * hrel
    rw [heq, norm_div, norm_mul, Complex.norm_ofNat]
    have hJ1 : ‖besselJ (1 : ℤ) w‖ ≤ Real.exp |w.im| := norm_besselJ_int_le_exp_abs_im 1 w
    simp only [Int.cast_one] at hJ1
    calc 2 * ‖besselJ 1 w‖ / ‖w‖ ≤ 2 * Real.exp |w.im| / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ1 zero_le_two)
            zero_lt_one hw1.le
      _ = 2 * 1 * Real.exp |w.im| := by ring
      _ ≤ 2 * Real.exp 1 * Real.exp |w.im| := by gcongr; exact Real.one_le_exp zero_le_one

private lemma three_lt_besselJNatZero_one {r : ℕ} (hr : 1 ≤ r) :
    3 < Real.besselJNatZero 1 r := by
  have hpi := Real.pi_mul_le_besselJNatZero_one r
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith [Real.pi_gt_three]

private lemma norm_besselHermiteKernel_le_of_one_le_dist {r : ℕ} (hr : 1 ≤ r) {w : ℂ}
    (h1 : 1 ≤ ‖w - (Real.besselJNatZero 1 r : ℂ)‖)
    (h2 : 1 ≤ ‖w + (Real.besselJNatZero 1 r : ℂ)‖) :
    ‖besselHermiteKernel r w‖ ≤ 4 * Real.exp |w.im| ∧
      ‖besselHermiteKernel r w‖ ≤
        2 * (1 + ‖w‖) * Real.exp |w.im| / Real.besselJNatZero 1 r := by
  set σ : ℝ := Real.besselJNatZero 1 r
  have hσ_gt3 : 3 < σ := three_lt_besselJNatZero_one hr
  have hσ_pos : 0 < σ := by linarith
  have hfac : w ^ 2 - (σ : ℂ) ^ 2 = (w - (σ : ℂ)) * (w + (σ : ℂ)) := by ring
  have hden_ge_σ : σ ≤ ‖w ^ 2 - (σ : ℂ) ^ 2‖ := by
    rw [hfac, norm_mul]
    rcases le_total 0 w.re with hw | hw
    · have hp : σ ≤ ‖w + (σ : ℂ)‖ :=
        (show σ ≤ (w + (σ : ℂ)).re by simp [hw]).trans (re_le_norm _)
      nlinarith
    · have hm : σ ≤ ‖w - (σ : ℂ)‖ := by
        rw [norm_sub_rev]
        exact (show σ ≤ ((σ : ℂ) - w).re by simp; linarith).trans (re_le_norm _)
      nlinarith
  have hsq_ne : w ^ 2 ≠ (σ : ℂ) ^ 2 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hden_ge_σ; linarith
  have hJ1 : ‖besselJ 1 w‖ ≤ Real.exp |w.im| := by simpa using norm_besselJ_int_le_exp_abs_im 1 w
  rw [besselHermiteKernel_eq_div_of_sq_ne hr hsq_ne, norm_div, norm_mul, norm_mul,
    Complex.norm_ofNat]
  refine ⟨?_, ?_⟩
  · by_cases hw2σ : ‖w‖ ≤ 2 * σ
    · calc 2 * ‖w‖ * ‖besselJ 1 w‖ / ‖w ^ 2 - (σ : ℂ) ^ 2‖
          ≤ (2 * (2 * σ) * Real.exp |w.im|) / σ :=
            div_le_div₀ (by positivity) (by gcongr) hσ_pos hden_ge_σ
        _ = 4 * Real.exp |w.im| := by field_simp [hσ_pos.ne']; ring
    · push Not at hw2σ
      have hden_ge_w : ‖w‖ ≤ ‖w ^ 2 - (σ : ℂ) ^ 2‖ := by
        have htri := norm_sub_norm_le (w ^ 2) ((σ : ℂ) ^ 2)
        rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos] at htri
        have hsq4 : σ ^ 2 ≤ ‖w‖ ^ 2 / 4 := by nlinarith
        nlinarith
      calc 2 * ‖w‖ * ‖besselJ 1 w‖ / ‖w ^ 2 - (σ : ℂ) ^ 2‖
          ≤ (2 * ‖w‖ * Real.exp |w.im|) / ‖w‖ :=
            div_le_div₀ (by positivity) (by gcongr) (by linarith) hden_ge_w
        _ = 2 * Real.exp |w.im| := by field_simp [(by linarith : ‖w‖ ≠ 0)]
        _ ≤ 4 * Real.exp |w.im| := by nlinarith [Real.exp_pos |w.im|]
  · exact div_le_div₀ (by positivity)
      (mul_le_mul (by linarith [norm_nonneg w]) hJ1 (norm_nonneg _) (by positivity))
      hσ_pos hden_ge_σ

private lemma norm_besselHermiteKernel_le_global {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    ‖besselHermiteKernel r w‖ ≤ 4 * Real.exp 2 * Real.exp |w.im| ∧
      ‖besselHermiteKernel r w‖ ≤
        6 * Real.exp 2 * (1 + ‖w‖) * Real.exp |w.im| / Real.besselJNatZero 1 r := by
  set σ : ℝ := Real.besselJNatZero 1 r
  have hσ_gt3 : 3 < σ := three_lt_besselJNatZero_one hr
  have hσ_pos : 0 < σ := by linarith
  have hball_pos : ∀ z : ℂ, ‖z - (σ : ℂ)‖ < 1 →
      ‖besselHermiteKernel r z‖ ≤ 4 * Real.exp 2 * Real.exp |z.im| ∧
        ‖besselHermiteKernel r z‖ ≤ 6 * Real.exp 2 * (1 + ‖z‖) * Real.exp |z.im| / σ := by
    intro z hz
    have hmem_cl : z ∈ closure (ball (σ : ℂ) 1) :=
      subset_closure (by rwa [mem_ball, dist_eq_norm])
    have hdc : DiffContOnCl ℂ (besselHermiteKernel r) (ball (σ : ℂ) 1) :=
      (differentiable_besselHermiteKernel r).diffContOnCl
    have hfront : ∀ ζ ∈ frontier (ball (σ : ℂ) 1),
        1 ≤ ‖ζ - (σ : ℂ)‖ ∧ 1 ≤ ‖ζ + (σ : ℂ)‖ ∧
          Real.exp |ζ.im| ≤ Real.exp 2 * Real.exp |z.im| ∧
          1 + ‖ζ‖ ≤ 3 * (1 + ‖z‖) := fun ζ hζ ↦ by
      rw [frontier_ball (σ : ℂ) one_ne_zero, mem_sphere, dist_eq_norm] at hζ
      have hζ_plus : 1 ≤ ‖ζ + (σ : ℂ)‖ := by
        have htri := norm_sub_norm_le ((2 : ℂ) * (σ : ℂ)) ((σ : ℂ) - ζ)
        rw [show (2 : ℂ) * (σ : ℂ) - ((σ : ℂ) - ζ) = ζ + (σ : ℂ) by ring, norm_mul,
          Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos, norm_sub_rev,
          hζ] at htri
        linarith
      have hdist_ζz : ‖ζ - z‖ ≤ 2 := by
        calc ‖ζ - z‖ = ‖(ζ - (σ : ℂ)) - (z - (σ : ℂ))‖ := by ring_nf
          _ ≤ ‖ζ - (σ : ℂ)‖ + ‖z - (σ : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by linarith
          _ = 2 := by norm_num
      have him_le : |ζ.im| ≤ 2 + |z.im| := by
        have h1 : |ζ.im| - |z.im| ≤ |(ζ - z).im| := by
          simpa [sub_im] using abs_sub_abs_le_abs_sub ζ.im z.im
        linarith [abs_im_le_norm (ζ - z)]
      exact ⟨by linarith, hζ_plus,
        by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr him_le,
        by linarith [norm_sub_norm_le ζ z, norm_nonneg z]⟩
    refine ⟨norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun ζ hζ ↦ ?_) hmem_cl,
      norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun ζ hζ ↦ ?_) hmem_cl⟩
    · obtain ⟨hd1, hd2, hexp_le, _⟩ := hfront ζ hζ
      calc ‖besselHermiteKernel r ζ‖
          ≤ 4 * Real.exp |ζ.im| := (norm_besselHermiteKernel_le_of_one_le_dist hr hd1 hd2).1
        _ ≤ 4 * (Real.exp 2 * Real.exp |z.im|) := by gcongr
        _ = 4 * Real.exp 2 * Real.exp |z.im| := by ring
    · obtain ⟨hd1, hd2, hexp_le, hnorm_le⟩ := hfront ζ hζ
      calc ‖besselHermiteKernel r ζ‖
          ≤ 2 * (1 + ‖ζ‖) * Real.exp |ζ.im| / σ :=
            (norm_besselHermiteKernel_le_of_one_le_dist hr hd1 hd2).2
        _ ≤ 2 * (3 * (1 + ‖z‖)) * (Real.exp 2 * Real.exp |z.im|) / σ := by gcongr
        _ = 6 * Real.exp 2 * (1 + ‖z‖) * Real.exp |z.im| / σ := by ring
  by_cases h1 : ‖w - (σ : ℂ)‖ < 1
  · exact hball_pos w h1
  · by_cases h2 : ‖w + (σ : ℂ)‖ < 1
    · have hneg : ‖(-w) - (σ : ℂ)‖ < 1 := by
        rwa [show (-w) - (σ : ℂ) = -(w + (σ : ℂ)) by ring, norm_neg]
      simpa [besselHermiteKernel_neg, norm_neg, neg_im, abs_neg] using hball_pos (-w) hneg
    · push Not at h1 h2
      obtain ⟨hb1, hb2⟩ := norm_besselHermiteKernel_le_of_one_le_dist hr h1 h2
      have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
      refine ⟨hb1.trans ?_, hb2.trans ?_⟩
      · calc 4 * Real.exp |w.im| = 4 * 1 * Real.exp |w.im| := by ring
          _ ≤ 4 * Real.exp 2 * Real.exp |w.im| := by gcongr
      · calc 2 * (1 + ‖w‖) * Real.exp |w.im| / σ
            ≤ 6 * 1 * (1 + ‖w‖) * Real.exp |w.im| / σ := by
              gcongr; linarith [norm_nonneg w, Real.exp_pos |w.im|]
          _ ≤ 6 * Real.exp 2 * (1 + ‖w‖) * Real.exp |w.im| / σ := by gcongr

private lemma norm_besselHermiteA_le_global (r : ℕ) (w : ℂ) :
    ‖besselHermiteA r w‖ ≤ 96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by
  cases r with
  | zero =>
    rw [besselHermiteA_zero, norm_pow]
    have h0 := norm_besselJNormalized_one_sq_le w
    have hsq : ‖besselJNormalized 1 (w ^ 2)‖ ^ 2 ≤ 4 * Real.exp 2 * Real.exp (2 * |w.im|) := by
      calc ‖besselJNormalized 1 (w ^ 2)‖ ^ 2
          ≤ (2 * Real.exp 1 * Real.exp |w.im|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        _ = 4 * (Real.exp 1 * Real.exp 1) * (Real.exp |w.im| * Real.exp |w.im|) := by ring
        _ = 4 * Real.exp 2 * Real.exp (2 * |w.im|) := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num [two_mul]
    have he2 : Real.exp 2 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    calc ‖besselJNormalized 1 (w ^ 2)‖ ^ 2
        ≤ 4 * Real.exp 2 * 1 * Real.exp (2 * |w.im|) := by linarith
      _ ≤ 96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by
          gcongr
          · norm_num
          · linarith [norm_nonneg w]
  | succ k =>
    set σ : ℝ := Real.besselJNatZero 1 (k + 1)
    have hσ_pos : 0 < σ := Real.besselJNatZero_pos 1 (Nat.succ_pos k)
    obtain ⟨hk1, hk2⟩ := norm_besselHermiteKernel_le_global (Nat.succ_pos k) w
    have hJ0_inv := Real.inv_besselJ_zero_sq_besselJNatZero_one_le (Nat.succ_pos k)
    rw [besselHermiteA_succ, norm_pow, norm_div, norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    calc ‖besselHermiteKernel (k + 1) w‖ ^ 2 / Real.besselJ 0 σ ^ 2
        = ‖besselHermiteKernel (k + 1) w‖ * ‖besselHermiteKernel (k + 1) w‖ *
            (1 / Real.besselJ 0 σ ^ 2) := by ring
      _ ≤ (4 * Real.exp 2 * Real.exp |w.im|) *
            (6 * Real.exp 2 * (1 + ‖w‖) * Real.exp |w.im| / σ) * (4 * σ) := by
          refine mul_le_mul (mul_le_mul hk1 hk2 (norm_nonneg _) (by positivity)) hJ0_inv
            (by positivity) (by positivity)
      _ = 96 * (Real.exp 2 * Real.exp 2) * (1 + ‖w‖) *
            (Real.exp |w.im| * Real.exp |w.im|) := by field_simp [hσ_pos.ne']; ring
      _ = 96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num [two_mul]

private lemma norm_besselHermiteB_succ_le_global (k : ℕ) (w : ℂ) :
    ‖besselHermiteB (k + 1) w‖ ≤
      24 * Real.exp 3 * Real.besselJNatZero 1 (k + 1) * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by
  set σ : ℝ := Real.besselJNatZero 1 (k + 1)
  have hσ_pos : 0 < σ := Real.besselJNatZero_pos 1 (Nat.succ_pos k)
  have hJ0_inv := Real.inv_besselJ_zero_sq_besselJNatZero_one_le (Nat.succ_pos k)
  have hJN := norm_besselJNormalized_one_sq_le w
  have hk2 := (norm_besselHermiteKernel_le_global (Nat.succ_pos k) w).2
  rw [besselHermiteB_succ, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ_pos, sq_abs]
  calc σ / (2 * Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 (w ^ 2)‖ *
        ‖besselHermiteKernel (k + 1) w‖
      = (σ / 2) * (1 / Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 (w ^ 2)‖ *
          ‖besselHermiteKernel (k + 1) w‖ := by ring
    _ ≤ (σ / 2) * (4 * σ) * (2 * Real.exp 1 * Real.exp |w.im|) *
          (6 * Real.exp 2 * (1 + ‖w‖) * Real.exp |w.im| / σ) := by gcongr
    _ = 24 * (Real.exp 1 * Real.exp 2) * σ * (1 + ‖w‖) *
          (Real.exp |w.im| * Real.exp |w.im|) := by field_simp [hσ_pos.ne']; ring
    _ = 24 * Real.exp 3 * σ * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num [two_mul]

/-! ### 3. Convergence and Nodal Interpolation of the Bessel–Hermite Series -/

private lemma exists_besselHermite_coeff_majorant {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) :
    ∃ c : ℕ → ℝ, (∀ r, 0 ≤ c r) ∧ Summable c ∧
      (∀ (r : ℕ) (w : ℂ),
        ‖F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r w +
          deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r w‖ ≤
          c r * ((1 + ‖w‖) * Real.exp (2 * |w.im|))) ∧
      (∀ (r : ℕ) (t : ℝ), 1 ≤ t →
        ‖F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r (t : ℂ) +
          deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r (t : ℂ)‖ ≤ c r) := by
  obtain ⟨C₀, hC₀⟩ := hF_decay
  obtain ⟨D₀, hD₀, hFD₀⟩ := deriv_cubic_decay_of_expType_two hF_diff hF_exp ⟨C₀, hC₀⟩
  set M_F : ℝ := max C₀ 0; have hM_F : 0 ≤ M_F := le_max_right _ _
  set K_coeff : ℝ := 96 * Real.exp 4 * M_F + 48 * Real.exp 3 * D₀
  let c : ℕ → ℝ := fun r ↦
    match r with
    | 0 => 96 * Real.exp 4 * ‖F 0‖
    | k + 1 => K_coeff / (π ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hc_nn : ∀ r, 0 ≤ c r := fun r ↦ by cases r <;> positivity
  have hc_sum : Summable c := by
    rw [← summable_nat_add_iff 1]
    exact ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
      |>.mul_left (K_coeff / π ^ 2)).congr fun k ↦ by dsimp only [c, Function.comp_apply]; ring
  have hsucc_coeff : ∀ k : ℕ,
      let σ := Real.besselJNatZero 1 (k + 1)
      3 < σ ∧ ‖F (σ : ℂ)‖ ≤ M_F / σ ^ 3 ∧ ‖deriv F (σ : ℂ)‖ ≤ D₀ / σ ^ 3 ∧
        π ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ σ ^ 2 := fun k ↦ by
    set σ : ℝ := Real.besselJNatZero 1 (k + 1)
    have hσ_gt3 : 3 < σ := three_lt_besselJNatZero_one (Nat.succ_pos k)
    have hσ_pos : 0 < σ := by linarith
    have hσ_abs1 : 1 ≤ |σ| := by rw [abs_of_pos hσ_pos]; linarith
    have hFσ : ‖F (σ : ℂ)‖ ≤ M_F / σ ^ 3 := by
      have h1 := (hC₀ σ hσ_abs1).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
      rwa [abs_of_pos hσ_pos, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h1
    have hdFσ : ‖deriv F (σ : ℂ)‖ ≤ D₀ / σ ^ 3 := by
      have h1 := hFD₀ σ hσ_abs1
      rwa [abs_of_pos hσ_pos, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h1
    have hpi_sq : π ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ σ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) (Real.pi_mul_le_besselJNatZero_one (k + 1)) 2
      linarith
    exact ⟨hσ_gt3, hFσ, hdFσ, hpi_sq⟩
  refine ⟨c, hc_nn, hc_sum, fun r w ↦ ?_, fun r t ht ↦ ?_⟩
  · cases r with
    | zero =>
      simp only [Real.besselJNatZero_zero, ofReal_zero, besselHermiteB_zero, mul_zero, add_zero,
        norm_mul, c]
      calc ‖F 0‖ * ‖besselHermiteA 0 w‖
          ≤ ‖F 0‖ * (96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
            gcongr; exact norm_besselHermiteA_le_global 0 w
        _ = 96 * Real.exp 4 * ‖F 0‖ * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by ring
    | succ k =>
      set σ : ℝ := Real.besselJNatZero 1 (k + 1)
      obtain ⟨hσ_gt3, hFσ, hdFσ, hpi_sq⟩ := hsucc_coeff k
      have hσ_pos : 0 < σ := by linarith
      have hσ_sq_le : σ ^ 2 ≤ σ ^ 3 := by nlinarith
      have ht1 : ‖F (σ : ℂ) * besselHermiteA (k + 1) w‖ ≤
          (96 * Real.exp 4 * M_F / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
        rw [norm_mul]
        calc ‖F (σ : ℂ)‖ * ‖besselHermiteA (k + 1) w‖
            ≤ (M_F / σ ^ 3) * (96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
              gcongr; exact norm_besselHermiteA_le_global (k + 1) w
          _ ≤ (M_F / σ ^ 2) * (96 * Real.exp 4 * (1 + ‖w‖) * Real.exp (2 * |w.im|)) := by gcongr
          _ = (96 * Real.exp 4 * M_F / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by ring
      have ht2 : ‖deriv F (σ : ℂ) * besselHermiteB (k + 1) w‖ ≤
          (48 * Real.exp 3 * D₀ / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
        rw [norm_mul]
        calc ‖deriv F (σ : ℂ)‖ * ‖besselHermiteB (k + 1) w‖
            ≤ (D₀ / σ ^ 3) * (24 * Real.exp 3 * σ * (1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
              gcongr; exact norm_besselHermiteB_succ_le_global k w
          _ = (24 * Real.exp 3 * D₀ / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
              field_simp [hσ_pos.ne']
          _ ≤ (48 * Real.exp 3 * D₀ / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by
              gcongr; norm_num
      calc ‖F (σ : ℂ) * besselHermiteA (k + 1) w + deriv F (σ : ℂ) * besselHermiteB (k + 1) w‖
          ≤ (96 * Real.exp 4 * M_F / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) +
              (48 * Real.exp 3 * D₀ / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) :=
            (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (K_coeff / σ ^ 2) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by dsimp only [K_coeff]; ring
        _ ≤ (K_coeff / (π ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
              ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := by gcongr
  · have ht_pos : 0 < t := by linarith
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
    have hJN_t : ‖besselJNormalized 1 ((t : ℂ) ^ 2)‖ ≤ 2 / t := by
      have hrel := besselJ_one_eq_half_mul_besselJNormalized (t : ℂ)
      have heq : besselJNormalized 1 ((t : ℂ) ^ 2) = 2 * besselJ 1 (t : ℂ) / (t : ℂ) := by
        field_simp [ht0]; linear_combination -2 * hrel
      rw [heq, norm_div, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos, show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num,
        ← Real.ofReal_besselJ_intCast 1 t, norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (by linarith [Real.abs_besselJ_int_le_one 1 t]) ht_pos.le
    cases r with
    | zero =>
      simp only [Real.besselJNatZero_zero, ofReal_zero, besselHermiteB_zero, mul_zero, add_zero,
        norm_mul, besselHermiteA_zero, norm_pow, c]
      have hsq4 : ‖besselJNormalized 1 ((t : ℂ) ^ 2)‖ ^ 2 ≤ 4 := by
        have hle2 := hJN_t.trans (div_le_self zero_le_two ht)
        nlinarith [norm_nonneg (besselJNormalized 1 ((t : ℂ) ^ 2))]
      exact (mul_le_mul_of_nonneg_left hsq4 (norm_nonneg _)).trans
        (by nlinarith [norm_nonneg (F 0), Real.one_le_exp (x := 4) (by norm_num)])
    | succ k =>
      set σ : ℝ := Real.besselJNatZero 1 (k + 1)
      obtain ⟨hσ_gt3, hFσ, hdFσ, hpi_sq⟩ := hsucc_coeff k
      have hσ_pos : 0 < σ := by linarith
      have hJ0_inv := Real.inv_besselJ_zero_sq_besselJNatZero_one_le (Nat.succ_pos k)
      obtain ⟨hk1, hk2⟩ := norm_besselHermiteKernel_le_global (Nat.succ_pos k) (t : ℂ)
      simp only [ofReal_im, abs_zero, Real.exp_zero, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos] at hk1 hk2
      have hk2' : ‖besselHermiteKernel (k + 1) (t : ℂ)‖ ≤ 6 * Real.exp 2 * (1 + t) / σ := hk2
      have hA_t : ‖besselHermiteA (k + 1) (t : ℂ)‖ ≤ 64 * Real.exp 4 * σ := by
        rw [besselHermiteA_succ, norm_pow, norm_div, norm_real, Real.norm_eq_abs, div_pow, sq_abs]
        calc ‖besselHermiteKernel (k + 1) (t : ℂ)‖ ^ 2 / Real.besselJ 0 σ ^ 2
            = ‖besselHermiteKernel (k + 1) (t : ℂ)‖ ^ 2 * (1 / Real.besselJ 0 σ ^ 2) := by ring
          _ ≤ (4 * Real.exp 2) ^ 2 * (4 * σ) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk1 2) hJ0_inv
                (by positivity) (by positivity)
          _ = 64 * Real.exp 4 * σ := by
              rw [show (4 * Real.exp 2) ^ 2 * (4 * σ) = 64 * (Real.exp 2 * Real.exp 2) * σ by ring,
                ← Real.exp_add]; norm_num
      have hB_t : ‖besselHermiteB (k + 1) (t : ℂ)‖ ≤ 48 * Real.exp 3 * σ := by
        rw [besselHermiteB_succ, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat,
          norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ_pos,
          sq_abs]
        have h1t : (1 + t) / t ≤ 2 := by rw [div_le_iff₀ ht_pos]; linarith
        have he23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
        calc σ / (2 * Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 ((t : ℂ) ^ 2)‖ *
              ‖besselHermiteKernel (k + 1) (t : ℂ)‖
            = (σ / 2) * (1 / Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 ((t : ℂ) ^ 2)‖ *
                ‖besselHermiteKernel (k + 1) (t : ℂ)‖ := by ring
          _ ≤ (σ / 2) * (4 * σ) * (2 / t) * (6 * Real.exp 2 * (1 + t) / σ) := by gcongr
          _ = 24 * Real.exp 2 * σ * ((1 + t) / t) := by
              field_simp [hσ_pos.ne', ht_pos.ne']; norm_num
          _ ≤ 48 * Real.exp 3 * σ := by nlinarith [mul_pos (Real.exp_pos 2) hσ_pos]
      calc ‖F (σ : ℂ) * besselHermiteA (k + 1) (t : ℂ) +
              deriv F (σ : ℂ) * besselHermiteB (k + 1) (t : ℂ)‖
          ≤ ‖F (σ : ℂ)‖ * ‖besselHermiteA (k + 1) (t : ℂ)‖ +
              ‖deriv F (σ : ℂ)‖ * ‖besselHermiteB (k + 1) (t : ℂ)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (M_F / σ ^ 3) * (64 * Real.exp 4 * σ) +
              (D₀ / σ ^ 3) * (48 * Real.exp 3 * σ) := by gcongr
        _ ≤ (M_F / σ ^ 3) * (96 * Real.exp 4 * σ) +
              (D₀ / σ ^ 3) * (48 * Real.exp 3 * σ) := by gcongr; norm_num
        _ = K_coeff / σ ^ 2 := by dsimp only [K_coeff]; field_simp [hσ_pos.ne']
        _ ≤ K_coeff / (π ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by gcongr

/-- For every entire function `F : ℂ → ℂ` of exponential type at most `2` with cubic real-axis
decay, the Bessel–Hermite series `∑' r, (F(j_{1,r}) A_r(z) + F'(j_{1,r}) B_r(z))` converges at
every `z : ℂ` to an entire function matching `F(j_{1,s})` at every `s : ℕ` and `F'(j_{1,s})` at
every `s ≥ 1` (with derivative `0` at `j_{1,0} = 0`). -/
theorem besselHermite_interpolant_properties {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) :
    let term : ℕ → ℂ → ℂ := fun r z ↦
      F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r z +
        deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r z
    (∀ z : ℂ, Summable fun r ↦ term r z) ∧
    Differentiable ℂ (fun z ↦ ∑' r : ℕ, term r z) ∧
    (∀ s : ℕ, ∑' r : ℕ, term r (Real.besselJNatZero 1 s : ℂ) =
      F (Real.besselJNatZero 1 s : ℂ)) ∧
    (∀ s : ℕ, deriv (fun z ↦ ∑' r : ℕ, term r z) (Real.besselJNatZero 1 s : ℂ) =
      if s = 0 then 0 else deriv F (Real.besselJNatZero 1 s : ℂ)) := by
  intro term
  obtain ⟨c, hc_nn, hc_sum, hc_bd, _⟩ :=
    exists_besselHermite_coeff_majorant hF_diff hF_exp hF_decay
  have hterm_diff : ∀ (R : ℝ) (r : ℕ), DifferentiableOn ℂ (term r) (ball (0 : ℂ) R) := fun _ r ↦
    (((differentiable_besselHermiteA r).const_mul _).add
      ((differentiable_besselHermiteB r).const_mul _)).differentiableOn
  have hball_sum : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (r : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) R → ‖term r w‖ ≤ u r := fun R _ ↦ by
    refine ⟨fun r ↦ c r * ((1 + R) * Real.exp (2 * R)),
      hc_sum.mul_right ((1 + R) * Real.exp (2 * R)), fun r w hw ↦ ?_⟩
    have hw_le : ‖w‖ ≤ R := (by simpa [dist_eq_norm] using hw : ‖w‖ < R).le
    have him_le : |w.im| ≤ R := (abs_im_le_norm w).trans hw_le
    calc ‖term r w‖ ≤ c r * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) := hc_bd r w
      _ ≤ c r * ((1 + R) * Real.exp (2 * R)) := by gcongr; exact hc_nn r
  have hsum_all : ∀ z : ℂ, Summable fun r ↦ term r z := fun z ↦ by
    obtain ⟨u, hu, hbd⟩ := hball_sum (‖z‖ + 1) (by positivity)
    exact Summable.of_norm_bounded hu fun r ↦ hbd r z (by simp [dist_eq_norm])
  have hdiff_G : Differentiable ℂ (fun z ↦ ∑' r : ℕ, term r z) := fun z ↦ by
    obtain ⟨u, hu, hbd⟩ := hball_sum (‖z‖ + 1) (by positivity)
    exact (differentiableOn_tsum_of_summable_norm hu (hterm_diff _) isOpen_ball hbd)
      |>.differentiableAt (isOpen_ball.mem_nhds (by simp [dist_eq_norm]))
  refine ⟨hsum_all, hdiff_G, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hterm_at : (fun r ↦ term r (Real.besselJNatZero 1 s : ℂ)) =
        fun r ↦ if r = s then F (Real.besselJNatZero 1 s : ℂ) else 0 := funext fun r ↦ by
      dsimp only [term]
      rw [besselHermiteA_besselJNatZero, besselHermiteB_besselJNatZero, mul_zero, add_zero]
      split_ifs with hrs <;> simp [hrs]
    rw [hterm_at, tsum_ite_eq]
  · set x : ℂ := (Real.besselJNatZero 1 s : ℂ)
    obtain ⟨u, hu, hbd⟩ := hball_sum (‖x‖ + 1) (by positivity)
    have hhas := hasSum_deriv_of_summable_norm hu (hterm_diff _) isOpen_ball hbd
      (by simp [dist_eq_norm] : x ∈ ball (0 : ℂ) (‖x‖ + 1))
    rw [← hhas.tsum_eq]
    have hd_at : (fun r ↦ deriv (term r) x) =
        fun r ↦ if r = s then (if s = 0 then 0 else deriv F x) else 0 := funext fun r ↦ by
      have h1 : HasDerivAt (term r)
          (F (Real.besselJNatZero 1 r : ℂ) * deriv (besselHermiteA r) x +
            deriv F (Real.besselJNatZero 1 r : ℂ) * deriv (besselHermiteB r) x) x :=
        (((differentiable_besselHermiteA r x).hasDerivAt.const_mul _).add
          ((differentiable_besselHermiteB r x).hasDerivAt.const_mul _)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [h1.deriv, deriv_besselHermiteA_besselJNatZero, mul_zero, zero_add]
      cases r with
      | zero =>
        rw [show besselHermiteB 0 = fun _ ↦ 0 from funext besselHermiteB_zero,
          deriv_const, mul_zero]
        cases s <;> rfl
      | succ k =>
        rw [deriv_besselHermiteB_besselJNatZero (Nat.succ_pos k) s]
        split_ifs with hks hs0
        · simp [← hks] at hs0
        · rw [mul_one]; exact congrArg (fun n ↦ deriv F (Real.besselJNatZero 1 n : ℂ)) hks
        · simp
    rw [hd_at, tsum_ite_eq]

/-! ### 4. Weighted Half-Line `L^1` Summability of the Bessel–Hermite Series -/

private lemma exists_integral_norm_besselHermiteB_mul_le :
    ∃ C_B ≥ 0, ∀ r : ℕ, 1 ≤ r →
      ∫ u in Ioi (0 : ℝ), ‖besselHermiteB r (u : ℂ) * (u : ℂ)‖ ≤
        C_B * Real.besselJNatZero 1 r * Real.sqrt (Real.besselJNatZero 1 r) := by
  obtain ⟨K, hK_pos, hJ1_K⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 1
  set C_B : ℝ := 48 * Real.exp 3 + 24 * K ^ 2 + 192 * K * Real.exp 2
  refine ⟨C_B, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  set σ : ℝ := Real.besselJNatZero 1 (k + 1)
  have hσ_gt3 : 3 < σ := three_lt_besselJNatZero_one (Nat.succ_pos k)
  have hσ_pos : 0 < σ := by linarith
  have hσ_sqrt_ge1 : 1 ≤ Real.sqrt σ := Real.one_le_sqrt.mpr (by linarith)
  let h : ℝ → ℝ := fun u ↦ ‖besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖
  have hh_int : IntegrableOn h (Ioi 0) := by
    refine ((integrableOn_besselHermiteB_re_mul (k + 1)).norm).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp only [h]
    have hreal : besselHermiteB (k + 1) (u : ℂ) = ((besselHermiteB (k + 1) (u : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [besselHermiteB_ofReal_im])
    calc ‖(besselHermiteB (k + 1) (u : ℂ)).re * u‖
        = ‖(((besselHermiteB (k + 1) (u : ℂ)).re * u : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖ := by rw [ofReal_mul, ← hreal]
  have hJ1_sq_le : ∀ u : ℝ, 1 ≤ u → Real.besselJ 1 u ^ 2 ≤ K ^ 2 / u := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hJ1_K u hu) 2
    rwa [sq_abs, mul_pow, ← Real.rpow_natCast (u ^ _), Nat.cast_ofNat,
      ← Real.rpow_mul hu_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one, ← div_eq_mul_inv] at hsq
  have hJ0_inv : 1 / Real.besselJ 0 σ ^ 2 ≤ 4 * σ :=
    Real.inv_besselJ_zero_sq_besselJNatZero_one_le (Nat.succ_pos k)
  have hint_split1 : ∫ u in Ioi (0 : ℝ), h u =
      (∫ u in Ioc (0 : ℝ) (σ + 1), h u) + ∫ u in Ioi (σ + 1), h u := by
    rw [(Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ σ + 1)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hh_int.mono_set Ioc_subset_Ioi_self) (hh_int.mono_set (Ioi_subset_Ioi (by linarith)))]
  have hint_0_σ1 : IntervalIntegrable h volume 0 (σ + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hh_int.mono_set Ioc_subset_Ioi_self)
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ σ + 1 → IntervalIntegrable h volume a b :=
    fun a b ha hab hb ↦ hint_0_σ1.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
      exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hint_0_1 := hint_sub 0 1 le_rfl zero_le_one (by linarith)
  have hint_1_σm1 := hint_sub 1 (σ - 1) zero_le_one (by linarith) (by linarith)
  have hint_σm1_σp1 := hint_sub (σ - 1) (σ + 1) (by linarith) (by linarith) le_rfl
  have hIoc_eq : ∫ u in Ioc (0 : ℝ) (σ + 1), h u =
      (∫ u in (0 : ℝ)..1, h u) + (∫ u in (1 : ℝ)..(σ - 1), h u) +
        ∫ u in (σ - 1)..(σ + 1), h u := by
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ σ + 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_0_1.trans hint_1_σm1) hint_σm1_σp1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0_1 hint_1_σm1]
  have hB_off : ∀ u : ℝ, 0 < u → u ^ 2 ≠ σ ^ 2 →
      h u = 2 * σ / Real.besselJ 0 σ ^ 2 * (Real.besselJ 1 u ^ 2 / |u ^ 2 - σ ^ 2|) * u := by
    intro u hu_pos hne_re
    have hsq_ne : (u : ℂ) ^ 2 ≠ (σ : ℂ) ^ 2 := fun heq ↦ hne_re (by exact_mod_cast heq)
    dsimp only [h]
    rw [norm_mul, besselHermiteB_eq_div_of_sq_ne (Nat.succ_pos k) hsq_ne, norm_mul, norm_div,
      norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, show Real.besselJNatZero 1 k.succ = σ from rfl,
      abs_of_pos hσ_pos, sq_abs, norm_real, Real.norm_eq_abs, abs_of_pos hu_pos,
      show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, ← Real.ofReal_besselJ_intCast 1 u, Int.cast_one,
      norm_real, Real.norm_eq_abs, sq_abs,
      show (u : ℂ) ^ 2 - (σ : ℂ) ^ 2 = (((u ^ 2 - σ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      norm_real, Real.norm_eq_abs]
  have hbd1 : ∫ u in (0 : ℝ)..1, h u ≤ 48 * Real.exp 3 * σ * Real.sqrt σ := by
    calc ∫ u in (0 : ℝ)..1, h u
        ≤ ∫ _ in (0 : ℝ)..1, (48 * Real.exp 3 * σ * Real.sqrt σ) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_0_1
            intervalIntegrable_const fun u ⟨hu0, hu1⟩ ↦ ?_
          dsimp only [h]
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
          have hb := norm_besselHermiteB_succ_le_global k (u : ℂ)
          simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, norm_real,
            Real.norm_eq_abs, abs_of_nonneg hu0] at hb
          change ‖besselHermiteB (k + 1) (u : ℂ)‖ ≤ 24 * Real.exp 3 * σ * (1 + u) at hb
          calc ‖besselHermiteB (k + 1) (u : ℂ)‖ * u
              ≤ (24 * Real.exp 3 * σ * (1 + u)) * 1 := mul_le_mul hb hu1 hu0 (by positivity)
            _ ≤ 48 * Real.exp 3 * σ * 1 := by nlinarith [mul_pos (Real.exp_pos 3) hσ_pos]
            _ ≤ 48 * Real.exp 3 * σ * Real.sqrt σ := by gcongr
      _ = 48 * Real.exp 3 * σ * Real.sqrt σ := by simp
  have hbd2 : ∫ u in (1 : ℝ)..(σ - 1), h u ≤ 16 * K ^ 2 * σ * Real.sqrt σ := by
    let maj2 : ℝ → ℝ := fun u ↦ (8 * K ^ 2 * σ) * (1 / Real.sqrt (σ - u))
    have hc_inv_sqrt : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (σ - u)) (uIcc 1 (σ - 1)) := by
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ σ - 1)]
      exact fun u hu ↦ (continuousAt_const.div
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt)
        (Real.sqrt_pos.mpr (by linarith [hu.2] : 0 < σ - u)).ne').continuousWithinAt
    have hftc2 : ∫ u in (1 : ℝ)..(σ - 1), (1 / Real.sqrt (σ - u)) =
        2 * Real.sqrt (σ - 1) - 2 := by
      have hd : ∀ u ∈ uIcc (1 : ℝ) (σ - 1),
          HasDerivAt (fun t : ℝ ↦ -2 * Real.sqrt (σ - t)) (1 / Real.sqrt (σ - u)) u := by
        intro u hu
        rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ σ - 1)] at hu
        have hpos : 0 < σ - u := by linarith [hu.2]
        have hsub : HasDerivAt (fun t : ℝ ↦ σ - t) (-1) u :=
          ((hasDerivAt_const u σ).sub (hasDerivAt_id u)).congr_deriv (by ring)
        exact ((hsub.sqrt hpos.ne').const_mul (-2)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv_sqrt.intervalIntegrable,
        show σ - (σ - 1) = 1 by ring, Real.sqrt_one]; ring
    calc ∫ u in (1 : ℝ)..(σ - 1), h u
        ≤ ∫ u in (1 : ℝ)..(σ - 1), maj2 u := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_1_σm1
            (continuousOn_const.mul hc_inv_sqrt).intervalIntegrable fun u ⟨hu1, hu2⟩ ↦ ?_
          dsimp only [maj2]
          have hu_pos : 0 < u := by linarith
          have hpos_sub : 0 < σ - u := by linarith
          have hsqrt_pos : 0 < Real.sqrt (σ - u) := Real.sqrt_pos.mpr hpos_sub
          rw [hB_off u hu_pos (by nlinarith), abs_of_neg (by nlinarith : u ^ 2 - σ ^ 2 < 0),
            neg_sub]
          have hden : Real.sqrt (σ - u) * σ ≤ σ ^ 2 - u ^ 2 := by
            have hsqrt_le : Real.sqrt (σ - u) ≤ σ - u := by
              have hsq : Real.sqrt (σ - u) ^ 2 ≤ (σ - u) ^ 2 := by
                rw [Real.sq_sqrt hpos_sub.le]; nlinarith
              nlinarith [Real.sqrt_nonneg (σ - u)]
            calc Real.sqrt (σ - u) * σ ≤ (σ - u) * σ := by gcongr
              _ ≤ (σ - u) * (σ + u) := mul_le_mul_of_nonneg_left (by linarith) hpos_sub.le
              _ = σ ^ 2 - u ^ 2 := by ring
          calc 2 * σ / Real.besselJ 0 σ ^ 2 * (Real.besselJ 1 u ^ 2 / (σ ^ 2 - u ^ 2)) * u
              = 2 * σ * (1 / Real.besselJ 0 σ ^ 2) * (Real.besselJ 1 u ^ 2 * u) /
                  (σ ^ 2 - u ^ 2) := by ring
            _ ≤ 2 * σ * (4 * σ) * (K ^ 2 / u * u) / (Real.sqrt (σ - u) * σ) := by
                refine div_le_div₀ (by positivity) ?_ (mul_pos hsqrt_pos hσ_pos) hden
                exact mul_le_mul (mul_le_mul_of_nonneg_left hJ0_inv (by positivity))
                  (mul_le_mul_of_nonneg_right (hJ1_sq_le u hu1) hu_pos.le)
                  (by positivity) (by positivity)
            _ = (8 * K ^ 2 * σ) * (1 / Real.sqrt (σ - u)) := by
                field_simp [hσ_pos.ne', hu_pos.ne', hsqrt_pos.ne']; norm_num
      _ = (8 * K ^ 2 * σ) * (2 * Real.sqrt (σ - 1) - 2) := by
          dsimp only [maj2]; rw [intervalIntegral.integral_const_mul, hftc2]
      _ ≤ (8 * K ^ 2 * σ) * (2 * Real.sqrt σ) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.sqrt_le_sqrt (by linarith : σ - 1 ≤ σ)]) (by positivity)
      _ = 16 * K ^ 2 * σ * Real.sqrt σ := by ring
  have hbd3 : ∫ u in (σ - 1)..(σ + 1), h u ≤ 192 * K * Real.exp 2 * σ * Real.sqrt σ := by
    calc ∫ u in (σ - 1)..(σ + 1), h u
        ≤ ∫ _ in (σ - 1)..(σ + 1), (96 * K * Real.exp 2 * σ * Real.sqrt σ) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_σm1_σp1
            intervalIntegrable_const fun u ⟨hu1, hu2⟩ ↦ ?_
          dsimp only [h]
          have hu_ge1 : 1 ≤ u := by linarith
          have hu_pos : 0 < u := by linarith
          have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu_pos.ne'
          have hJN_u : ‖besselJNormalized 1 ((u : ℂ) ^ 2)‖ ≤ 2 * K / (u * Real.sqrt u) := by
            have hrel := besselJ_one_eq_half_mul_besselJNormalized (u : ℂ)
            have heq : besselJNormalized 1 ((u : ℂ) ^ 2) = 2 * besselJ 1 (u : ℂ) / (u : ℂ) := by
              field_simp [hu0]; linear_combination -2 * hrel
            rw [heq, norm_div, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
              abs_of_pos hu_pos, show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num,
              ← Real.ofReal_besselJ_intCast 1 u, Int.cast_one, norm_real, Real.norm_eq_abs]
            have hJ1u := hJ1_K u hu_ge1
            rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hJ1u
            calc 2 * |Real.besselJ 1 u| / u ≤ 2 * (K / Real.sqrt u) / u := by gcongr
              _ = 2 * K / (u * Real.sqrt u) := by ring
          have hk2 := (norm_besselHermiteKernel_le_global (Nat.succ_pos k) (u : ℂ)).2
          simp only [ofReal_im, abs_zero, Real.exp_zero, mul_one, norm_real, Real.norm_eq_abs,
            abs_of_pos hu_pos] at hk2
          change ‖besselHermiteKernel (k + 1) (u : ℂ)‖ ≤ 6 * Real.exp 2 * (1 + u) / σ at hk2
          rw [norm_mul, besselHermiteB_succ, norm_mul, norm_mul, norm_div, norm_mul,
            Complex.norm_ofNat, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hσ_pos, sq_abs, norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
          have h1u : (1 + u) / Real.sqrt u ≤ 4 * Real.sqrt σ := by
            have h2 : Real.sqrt u ≤ 2 * Real.sqrt σ := by
              calc Real.sqrt u ≤ Real.sqrt (4 * σ) := Real.sqrt_le_sqrt (by linarith)
                _ = 2 * Real.sqrt σ := by
                    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                      Real.sqrt_sq zero_le_two]
            calc (1 + u) / Real.sqrt u ≤ (2 * u) / Real.sqrt u := by gcongr; linarith
              _ = 2 * Real.sqrt u := by rw [mul_div_assoc, Real.div_sqrt]
              _ ≤ 4 * Real.sqrt σ := by linarith
          calc σ / (2 * Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 ((u : ℂ) ^ 2)‖ *
                ‖besselHermiteKernel (k + 1) (u : ℂ)‖ * u
              = (σ / 2) * (1 / Real.besselJ 0 σ ^ 2) * ‖besselJNormalized 1 ((u : ℂ) ^ 2)‖ *
                  ‖besselHermiteKernel (k + 1) (u : ℂ)‖ * u := by ring
            _ ≤ (σ / 2) * (4 * σ) * (2 * K / (u * Real.sqrt u)) *
                  (6 * Real.exp 2 * (1 + u) / σ) * u := by gcongr
            _ = 24 * K * Real.exp 2 * σ * ((1 + u) / Real.sqrt u) := by
                field_simp [hσ_pos.ne', hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']; norm_num
            _ ≤ 24 * K * Real.exp 2 * σ * (4 * Real.sqrt σ) := by gcongr
            _ = 96 * K * Real.exp 2 * σ * Real.sqrt σ := by ring
      _ = 192 * K * Real.exp 2 * σ * Real.sqrt σ := by simp; ring
  have hbd4 : ∫ u in Ioi (σ + 1), h u ≤ 8 * K ^ 2 * σ * Real.sqrt σ := by
    let g_anti : ℝ → ℝ := fun u ↦ -2 * (u - σ) ^ (-(1 / 2 : ℝ))
    let g_der : ℝ → ℝ := fun u ↦ (u - σ) ^ (-(3 / 2 : ℝ))
    have h_deriv : ∀ u ∈ Ici (σ + 1), HasDerivAt g_anti (g_der u) u := fun u (hu : σ + 1 ≤ u) ↦ by
      have hpos : 0 < u - σ := by linarith
      have hsub : HasDerivAt (fun t : ℝ ↦ t - σ) 1 u := by simpa using (hasDerivAt_id u).sub_const σ
      exact ((hsub.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul (-2))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
          (by dsimp only [g_der]; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
    have h_nonneg : ∀ u ∈ Ioi (σ + 1), 0 ≤ g_der u := fun u (hu : σ + 1 < u) ↦
      Real.rpow_nonneg (by linarith) _
    have h_tend : Tendsto g_anti atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (u - σ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          ((tendsto_atTop_add_const_right atTop (-σ) tendsto_id).congr fun u ↦
            (sub_eq_add_neg u σ).symm)
      rw [show (0 : ℝ) = -2 * 0 by ring]; exact h1.const_mul (-2)
    have hg_int : IntegrableOn g_der (Ioi (σ + 1)) :=
      integrableOn_Ioi_deriv_of_nonneg' h_deriv h_nonneg h_tend
    have hg_val : ∫ u in Ioi (σ + 1), g_der u = 2 := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' h_deriv h_nonneg h_tend]; simp [g_anti]
    calc ∫ u in Ioi (σ + 1), h u
        ≤ ∫ u in Ioi (σ + 1), (4 * K ^ 2 * σ * Real.sqrt σ) * g_der u := by
          refine setIntegral_mono_on (hh_int.mono_set (Ioi_subset_Ioi (by linarith)))
            (hg_int.const_mul _) measurableSet_Ioi fun u (hu : σ + 1 < u) ↦ ?_
          dsimp only [g_der]
          have hu_ge1 : 1 ≤ u := by linarith
          have hu_pos : 0 < u := by linarith
          have hv_pos : 0 < u - σ := by linarith
          rw [hB_off u hu_pos (by nlinarith), abs_of_pos (by nlinarith : 0 < u ^ 2 - σ ^ 2)]
          have hamgm : 2 * Real.sqrt (u - σ) * Real.sqrt σ ≤ u + σ := by
            have hsq := sq_nonneg (Real.sqrt (u - σ) - Real.sqrt σ)
            rw [sub_sq, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hσ_pos.le] at hsq; linarith
          have hden : 2 * Real.sqrt σ * ((u - σ) * Real.sqrt (u - σ)) ≤ u ^ 2 - σ ^ 2 := by
            calc 2 * Real.sqrt σ * ((u - σ) * Real.sqrt (u - σ))
                = (u - σ) * (2 * Real.sqrt (u - σ) * Real.sqrt σ) := by ring
              _ ≤ (u - σ) * (u + σ) := by gcongr
              _ = u ^ 2 - σ ^ 2 := by ring
          rw [Real.rpow_neg hv_pos.le, ← one_div,
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
          calc 2 * σ / Real.besselJ 0 σ ^ 2 * (Real.besselJ 1 u ^ 2 / (u ^ 2 - σ ^ 2)) * u
              = 2 * σ * (1 / Real.besselJ 0 σ ^ 2) * (Real.besselJ 1 u ^ 2 * u) /
                  (u ^ 2 - σ ^ 2) := by ring
            _ ≤ 2 * σ * (4 * σ) * (K ^ 2 / u * u) /
                  (2 * Real.sqrt σ * ((u - σ) * Real.sqrt (u - σ))) := by
                refine div_le_div₀ (by positivity) ?_ (by positivity) hden
                exact mul_le_mul (mul_le_mul_of_nonneg_left hJ0_inv (by positivity))
                  (mul_le_mul_of_nonneg_right (hJ1_sq_le u hu_ge1) hu_pos.le)
                  (by positivity) (by positivity)
            _ = (4 * K ^ 2 * σ * Real.sqrt σ) * (1 / ((u - σ) * Real.sqrt (u - σ))) := by
                field_simp [hσ_pos.ne', hu_pos.ne', hv_pos.ne',
                  (Real.sqrt_pos.mpr hσ_pos).ne', (Real.sqrt_pos.mpr hv_pos).ne']
                rw [Real.sq_sqrt hσ_pos.le]
      _ = 8 * K ^ 2 * σ * Real.sqrt σ := by rw [integral_const_mul, hg_val]; ring
  rw [hint_split1, hIoc_eq]; dsimp only [C_B]; linarith

/-- For every entire function `F : ℂ → ℂ` of exponential type at most `2` with cubic real-axis
decay, each weighted Bessel–Hermite summand `u ↦ (F(j_{1,r}) A_r(u) + F'(j_{1,r}) B_r(u)) * u`
is integrable on `(0, ∞)` and the series of its half-line `L^1` norms is summable. -/
theorem summable_integral_norm_besselHermite_term_mul {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) :
    let term : ℕ → ℂ → ℂ := fun r z ↦
      F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r z +
        deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r z
    (∀ r : ℕ, IntegrableOn (fun u : ℝ ↦ term r (u : ℂ) * (u : ℂ)) (Ioi 0)) ∧
      Summable (fun r : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖term r (u : ℂ) * (u : ℂ)‖) := by
  intro term
  obtain ⟨C₀, hC₀⟩ := hF_decay
  obtain ⟨D₀, hD₀, hFD₀⟩ := deriv_cubic_decay_of_expType_two hF_diff hF_exp ⟨C₀, hC₀⟩
  set M_F : ℝ := max C₀ 0; have hM_F : 0 ≤ M_F := le_max_right _ _
  obtain ⟨C_B, hC_B, hB_int_le⟩ := exists_integral_norm_besselHermiteB_mul_le
  have hint_A : ∀ r : ℕ,
      IntegrableOn (fun u : ℝ ↦ F (Real.besselJNatZero 1 r : ℂ) *
        besselHermiteA r (u : ℂ) * (u : ℂ)) (Ioi 0) := fun r ↦ by
    have hcont : Continuous fun u : ℝ ↦
        F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r (u : ℂ) * (u : ℂ) :=
      ((continuous_const.mul ((differentiable_besselHermiteA r).continuous.comp
        continuous_ofReal)).mul continuous_ofReal)
    change Integrable _ _; rw [← integrable_norm_iff hcont.aestronglyMeasurable]
    refine ((integrableOn_besselHermiteA_re_mul r).const_mul
      ‖F (Real.besselJNatZero 1 r : ℂ)‖).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, norm_mul, norm_besselHermiteA_ofReal, norm_real, Real.norm_eq_abs,
      abs_of_pos hu, mul_assoc]
  have hint_B : ∀ r : ℕ,
      IntegrableOn (fun u : ℝ ↦ deriv F (Real.besselJNatZero 1 r : ℂ) *
        besselHermiteB r (u : ℂ) * (u : ℂ)) (Ioi 0) := fun r ↦ by
    have hcont : Continuous fun u : ℝ ↦
        deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r (u : ℂ) * (u : ℂ) :=
      ((continuous_const.mul ((differentiable_besselHermiteB r).continuous.comp
        continuous_ofReal)).mul continuous_ofReal)
    change Integrable _ _; rw [← integrable_norm_iff hcont.aestronglyMeasurable]
    refine (((integrableOn_besselHermiteB_re_mul r).norm).const_mul
      ‖deriv F (Real.besselJNatZero 1 r : ℂ)‖).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hreal : besselHermiteB r (u : ℂ) = ((besselHermiteB r (u : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [besselHermiteB_ofReal_im])
    have hnorm_B : ‖besselHermiteB r (u : ℂ) * (u : ℂ)‖ =
        ‖(besselHermiteB r (u : ℂ)).re * u‖ := by
      rw [← Complex.norm_real ((besselHermiteB r (u : ℂ)).re * u), ofReal_mul, ← hreal]
    rw [← hnorm_B, ← norm_mul, ← mul_assoc]
  have hint_term : ∀ r : ℕ, IntegrableOn (fun u : ℝ ↦ term r (u : ℂ) * (u : ℂ)) (Ioi 0) :=
    fun r ↦ ((hint_A r).add (hint_B r)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [term, Pi.add_apply]; ring)
  refine ⟨hint_term, ?_⟩
  rw [← summable_nat_add_iff 1]
  have hmaj_sum : Summable (fun k : ℕ ↦
      ((8 * M_F + C_B * D₀) * π ^ (-(3 / 2 : ℝ))) * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    norm_nonneg _) (fun k ↦ ?_) hmaj_sum
  set σ : ℝ := Real.besselJNatZero 1 (k + 1)
  have hσ_pi : ((k + 1 : ℕ) : ℝ) * π ≤ σ := Real.pi_mul_le_besselJNatZero_one (k + 1)
  have hσ_gt3 : 3 < σ := three_lt_besselJNatZero_one (Nat.succ_pos k)
  have hσ_pos : 0 < σ := by linarith
  have hσ_abs1 : 1 ≤ |σ| := by rw [abs_of_pos hσ_pos]; linarith
  have hFσ : ‖F (σ : ℂ)‖ ≤ M_F / σ ^ 3 := by
    have h1 := (hC₀ σ hσ_abs1).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
    rwa [abs_of_pos hσ_pos, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h1
  have hdFσ : ‖deriv F (σ : ℂ)‖ ≤ D₀ / σ ^ 3 := by
    have h1 := hFD₀ σ hσ_abs1
    rwa [abs_of_pos hσ_pos, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h1
  have hJ0_inv := Real.inv_besselJ_zero_sq_besselJNatZero_one_le (Nat.succ_pos k)
  have hA_norm_int : ∫ u in Ioi (0 : ℝ),
      ‖F (σ : ℂ) * besselHermiteA (k + 1) (u : ℂ) * (u : ℂ)‖ ≤ 8 * M_F / σ ^ 2 := by
    have hcongr : ∫ u in Ioi (0 : ℝ),
        ‖F (σ : ℂ) * besselHermiteA (k + 1) (u : ℂ) * (u : ℂ)‖ =
        ‖F (σ : ℂ)‖ * ∫ u in Ioi (0 : ℝ), (besselHermiteA (k + 1) (u : ℂ)).re * u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [norm_mul, norm_mul, norm_besselHermiteA_ofReal, norm_real, Real.norm_eq_abs,
        abs_of_pos hu, mul_assoc]
    rw [hcongr, integral_Ioi_besselHermiteA_re_mul]
    calc ‖F (σ : ℂ)‖ * (2 / Real.besselJ 0 σ ^ 2)
        = ‖F (σ : ℂ)‖ * (2 * (1 / Real.besselJ 0 σ ^ 2)) := by ring
      _ ≤ (M_F / σ ^ 3) * (2 * (4 * σ)) := by gcongr
      _ = 8 * M_F / σ ^ 2 := by field_simp [hσ_pos.ne']; ring
  have hB_norm_int : ∫ u in Ioi (0 : ℝ),
      ‖deriv F (σ : ℂ) * besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖ ≤
      C_B * D₀ / (σ * Real.sqrt σ) := by
    have hcongr : ∫ u in Ioi (0 : ℝ),
        ‖deriv F (σ : ℂ) * besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖ =
        ‖deriv F (σ : ℂ)‖ * ∫ u in Ioi (0 : ℝ), ‖besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_assoc, norm_mul]
    rw [hcongr]
    have hs_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
    calc ‖deriv F (σ : ℂ)‖ * ∫ u in Ioi (0 : ℝ), ‖besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖
        ≤ (D₀ / σ ^ 3) * (C_B * σ * Real.sqrt σ) :=
          mul_le_mul hdFσ (hB_int_le (k + 1) (Nat.succ_pos k))
            (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = C_B * D₀ / (σ * Real.sqrt σ) := by
          field_simp [hσ_pos.ne', hs_ne]; rw [Real.sq_sqrt hσ_pos.le]; ring
  have htri_int : ∫ u in Ioi (0 : ℝ), ‖term (k + 1) (u : ℂ) * (u : ℂ)‖ ≤
      (∫ u in Ioi (0 : ℝ), ‖F (σ : ℂ) * besselHermiteA (k + 1) (u : ℂ) * (u : ℂ)‖) +
        ∫ u in Ioi (0 : ℝ), ‖deriv F (σ : ℂ) * besselHermiteB (k + 1) (u : ℂ) * (u : ℂ)‖ := by
    rw [← integral_add (hint_A (k + 1)).norm (hint_B (k + 1)).norm]
    refine setIntegral_mono_on (hint_term (k + 1)).norm
      ((hint_A (k + 1)).norm.add (hint_B (k + 1)).norm) measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [term, Pi.add_apply]; rw [add_mul]; exact norm_add_le _ _
  have hσ_rpow : σ * Real.sqrt σ = σ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hσ_pos,
      Real.rpow_one]
  have hσ_sq_ge : σ * Real.sqrt σ ≤ σ ^ 2 := by
    have hsq : Real.sqrt σ ^ 2 ≤ σ ^ 2 := by rw [Real.sq_sqrt hσ_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg σ]
  have hrpow_pi : (((k + 1 : ℕ) : ℝ) * π) ^ (3 / 2 : ℝ) ≤ σ ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hσ_pi (by norm_num)
  calc ∫ u in Ioi (0 : ℝ), ‖term (k + 1) (u : ℂ) * (u : ℂ)‖
      ≤ 8 * M_F / σ ^ 2 + C_B * D₀ / (σ * Real.sqrt σ) := by linarith
    _ ≤ 8 * M_F / (σ * Real.sqrt σ) + C_B * D₀ / (σ * Real.sqrt σ) := by gcongr
    _ = (8 * M_F + C_B * D₀) * (σ ^ (3 / 2 : ℝ))⁻¹ := by rw [← hσ_rpow]; ring
    _ ≤ (8 * M_F + C_B * D₀) * ((((k + 1 : ℕ) : ℝ) * π) ^ (3 / 2 : ℝ))⁻¹ := by gcongr
    _ = ((8 * M_F + C_B * D₀) * π ^ (-(3 / 2 : ℝ))) *
          (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.mul_rpow (by positivity) Real.pi_pos.le, mul_inv,
          Real.rpow_neg Real.pi_pos.le]; ring

/-! ### 5. Grozev–Rahman Hermite Cardinal Interpolation Theorem -/

private lemma deriv_comp_neg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (fun w ↦ f (-w)) z = -deriv f (-z) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ f (-w)) (deriv f (-z) * (-1)) z :=
    ((hf (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [h1.deriv]; ring

/-- **Grozev–Rahman Hermite Cardinal Interpolation Theorem**: every even entire function
`F : ℂ → ℂ` of exponential type at most `2` satisfying `‖F t‖ ≤ C * |t| ^ (-3 : ℤ)` for `1 ≤ |t|`
is identically equal on `ℂ` to its Bessel–Hermite series at the nonnegative zeros of `J_1`:
`F z = ∑' r : ℕ, (F(j_{1,r}) * besselHermiteA r z + deriv F(j_{1,r}) * besselHermiteB r z)`. -/
theorem eq_tsum_besselHermite_of_expType_two {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_even : ∀ z, F (-z) = F z)
    (hF_exp : ∃ C, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (2 * |z.im|))
    (hF_decay : ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖F (t : ℂ)‖ ≤ C * |t| ^ (-3 : ℤ)) (z : ℂ) :
    F z = ∑' r : ℕ, (F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r z +
      deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r z) := by
  let term : ℕ → ℂ → ℂ := fun r w ↦
    F (Real.besselJNatZero 1 r : ℂ) * besselHermiteA r w +
      deriv F (Real.besselJNatZero 1 r : ℂ) * besselHermiteB r w
  let G : ℂ → ℂ := fun w ↦ ∑' r : ℕ, term r w
  obtain ⟨hsum_all, hG_diff, hG_val, hG_deriv⟩ :=
    besselHermite_interpolant_properties hF_diff hF_exp hF_decay
  have hG_even : ∀ w, G (-w) = G w := fun w ↦ by
    dsimp only [G]; congr 1; ext r
    simp only [term, besselHermiteA_neg, besselHermiteB_neg]
  have hF_deriv_zero : deriv F 0 = 0 := by
    have h1 := deriv_comp_neg hF_diff 0
    rw [show (fun w : ℂ ↦ F (-w)) = F from funext hF_even, neg_zero] at h1
    have h2 : (2 : ℂ) * deriv F 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  let H : ℂ → ℂ := fun w ↦ F w - G w
  have hH_diff : Differentiable ℂ H := hF_diff.sub hG_diff
  have hH_even : ∀ w, H (-w) = H w := fun w ↦ by simp [H, hF_even, hG_even]
  have hH_val : ∀ r : ℕ, H (Real.besselJNatZero 1 r : ℂ) = 0 := fun r ↦ by
    dsimp only [H, G]; rw [hG_val r, sub_self]
  have hH_deriv : ∀ r : ℕ, deriv H (Real.besselJNatZero 1 r : ℂ) = 0 := fun r ↦ by
    have hd : HasDerivAt H (deriv F _ - deriv G _) (Real.besselJNatZero 1 r : ℂ) :=
      (hF_diff _).hasDerivAt.sub (hG_diff _).hasDerivAt
    rw [hd.deriv, hG_deriv r]
    cases r with | zero => simp [hF_deriv_zero] | succ _ => simp
  have hH_val_all : ∀ w : ℂ, besselJ 1 w = 0 → H w = 0 ∧ deriv H w = 0 := fun w hw ↦ by
    obtain ⟨r, rfl | rfl⟩ := (besselJ_one_eq_zero_iff w).mp hw
    · exact ⟨hH_val r, hH_deriv r⟩
    · refine ⟨by rw [hH_even, hH_val r], ?_⟩
      have h1 := deriv_comp_neg hH_diff (Real.besselJNatZero 1 r : ℂ)
      rw [show (fun u : ℂ ↦ H (-u)) = H from funext hH_even, hH_deriv r] at h1
      exact neg_eq_zero.mp h1.symm
  have hJ1_diff : Differentiable ℂ (besselJ 1) := fun w ↦ by
    simpa using (analyticAt_besselJ_int 1 w).differentiableAt
  have hJ1_deriv_ne : ∀ w : ℂ, besselJ 1 w = 0 → deriv (besselJ 1) w ≠ 0 := fun w hw ↦ by
    have hpos : ∀ r : ℕ, deriv (besselJ 1) (Real.besselJNatZero 1 r : ℂ) ≠ 0 := fun r ↦ by
      cases r with
      | zero =>
        have hd0 : deriv (besselJ 1) 0 = 1 / 2 := by
          rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, deriv_besselJ_int_eq_sub_div,
            Int.cast_one, sub_self, show (1 : ℂ) + 1 = 2 by ring]
          have h0 : besselJ 0 0 = 1 := by simp [besselJ_zero]
          have h2 : besselJ 2 0 = 0 := by simp [besselJ_zero]
          rw [h0, h2]; ring
        simp [hd0]
      | succ k =>
        rw [deriv_besselJ_one_besselJNatZero (Nat.succ_pos k)]
        exact ofReal_ne_zero.mpr (Real.besselJ_zero_besselJNatZero_one_ne_zero (k + 1))
    obtain ⟨r, rfl | rfl⟩ := (besselJ_one_eq_zero_iff w).mp hw
    · exact hpos r
    · have hodd : (fun u : ℂ ↦ besselJ 1 (-u)) = fun u ↦ -besselJ 1 u := funext fun u ↦ by
        simpa using besselJ_int_neg 1 u
      have h1 := deriv_comp_neg hJ1_diff (Real.besselJNatZero 1 r : ℂ)
      have hneg_d : deriv (fun u : ℂ ↦ -besselJ 1 u) (Real.besselJNatZero 1 r : ℂ) =
          -deriv (besselJ 1) (Real.besselJNatZero 1 r : ℂ) :=
        ((hJ1_diff _).hasDerivAt.neg).deriv
      rw [hodd, hneg_d] at h1
      intro hz; rw [hz, neg_zero] at h1; exact hpos r (neg_eq_zero.mp h1)
  let Q : ℂ → ℂ := fun w ↦ if besselJ 1 w = 0 then
    (deriv (deriv H) w) / (2 * deriv (besselJ 1) w ^ 2) else H w / besselJ 1 w ^ 2
  have hQ_diff : Differentiable ℂ Q := fun w₀ ↦ by
    by_cases hw₀ : besselJ 1 w₀ = 0
    · have hH_at := hH_val_all w₀ hw₀; have hdJ1_ne := hJ1_deriv_ne w₀ hw₀
      have hJ1_an : AnalyticAt ℂ (besselJ 1) w₀ := by simpa using analyticAt_besselJ_int 1 w₀
      let H₁ : ℂ → ℂ := dslope H w₀; let H₂ : ℂ → ℂ := dslope H₁ w₀
      let J₁ : ℂ → ℂ := dslope (besselJ 1) w₀
      have hH₁_diff : Differentiable ℂ H₁ := fun _ ↦
        ((differentiableOn_dslope (s := univ) univ_mem).mpr
          hH_diff.differentiableOn).differentiableAt univ_mem
      have hH₂_an : AnalyticAt ℂ H₂ w₀ :=
        ((differentiableOn_dslope (s := univ) univ_mem).mpr
          hH₁_diff.differentiableOn).analyticOnNhd isOpen_univ w₀ trivial
      have hJ₁_an : AnalyticAt ℂ J₁ w₀ :=
        ((differentiableOn_dslope (s := univ) univ_mem).mpr
          hJ1_diff.differentiableOn).analyticOnNhd isOpen_univ w₀ trivial
      have hH₁_zero : H₁ w₀ = 0 := by simp [H₁, dslope_same, hH_at.2]
      have hJ₁_ne : J₁ w₀ ≠ 0 := by simp [J₁, dslope_same, hdJ1_ne]
      have hne_nhds : ∀ᶠ w in 𝓝[≠] w₀, besselJ 1 w ≠ 0 :=
        (hJ1_an.eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h0 ↦
          hdJ1_ne (by
            have h0' : besselJ 1 =ᶠ[𝓝 w₀] 0 := h0
            simpa using h0'.deriv.eq_of_nhds)
      have hJ1_ev : ∀ᶠ w in 𝓝 w₀, w ≠ w₀ → besselJ 1 w ≠ 0 :=
        eventually_nhdsWithin_iff.mp hne_nhds
      have hev_eq : (fun w ↦ H₂ w / J₁ w ^ 2) =ᶠ[𝓝 w₀] Q := by
        filter_upwards [hJ1_ev] with w hw
        rcases eq_or_ne w w₀ with rfl | hww₀
        · simp only [Q, hw₀, ↓reduceIte]
          have hident : deriv H = fun t ↦ H₁ t + (t - w) * deriv H₁ t := funext fun t ↦ by
            have hH_f : H = fun u ↦ (u - w) * H₁ u := funext fun u ↦ by
              have h := sub_smul_dslope H w u
              rw [smul_eq_mul, hH_at.1, sub_zero] at h; exact h.symm
            have hp : HasDerivAt (fun u ↦ (u - w) * H₁ u) (1 * H₁ t + (t - w) * deriv H₁ t) t :=
              (((hasDerivAt_id t).sub_const w).mul (hH₁_diff t).hasDerivAt).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)
            rw [hH_f, hp.deriv, one_mul]
          have hd_H₁ : deriv (deriv H) w = 2 * H₂ w := by
            rw [hident]
            have h2 : HasDerivAt (fun t ↦ H₁ t + (t - w) * deriv H₁ t)
                (deriv H₁ w + (1 * deriv H₁ w + (w - w) * deriv (deriv H₁) w)) w :=
              (hH₁_diff w).hasDerivAt.add (((hasDerivAt_id w).sub_const w).mul
                (hH₁_diff.analyticAt w).deriv.differentiableAt.hasDerivAt)
            have h2' := h2.deriv; rw [sub_self, zero_mul, add_zero, one_mul] at h2'
            rw [h2', show H₂ w = deriv H₁ w from dslope_same _ _]; ring
          rw [hd_H₁, show J₁ w = deriv (besselJ 1) w from dslope_same _ _]; ring
        · have hJne : besselJ 1 w ≠ 0 := hw hww₀; simp only [Q, hJne, ↓reduceIte]
          have hH_eq : H w = (w - w₀) ^ 2 * H₂ w := by
            have h1 := sub_smul_dslope H w₀ w; rw [smul_eq_mul, hH_at.1, sub_zero] at h1
            have h2 := sub_smul_dslope H₁ w₀ w; rw [smul_eq_mul, hH₁_zero, sub_zero] at h2
            rw [← h1]; dsimp only [H₁, H₂] at h2 ⊢; rw [← h2]; ring
          have hJ_eq : besselJ 1 w = (w - w₀) * J₁ w := by
            have h := sub_smul_dslope (besselJ 1) w₀ w
            rw [smul_eq_mul, hw₀, sub_zero] at h; exact h.symm
          rw [hH_eq, hJ_eq, mul_pow]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hww₀)]
      exact (hH₂_an.div (hJ₁_an.pow 2) (pow_ne_zero 2 hJ₁_ne)).differentiableAt
        |>.congr_of_eventuallyEq hev_eq.symm
    · have hev : Q =ᶠ[𝓝 w₀] fun w ↦ H w / besselJ 1 w ^ 2 := by
        filter_upwards [(hJ1_diff w₀).continuousAt.eventually_ne hw₀] with w hw; simp [Q, hw]
      exact ((hH_diff w₀).div ((hJ1_diff w₀).pow 2) (pow_ne_zero 2 hw₀)).congr_of_eventuallyEq hev
  obtain ⟨c, hc_nn, hc_sum, hc_bd, hc_real⟩ :=
    exists_besselHermite_coeff_majorant hF_diff hF_exp hF_decay
  obtain ⟨C₁, hC₁⟩ := hF_exp; set C_H : ℝ := max C₁ 0 + ∑' r, c r
  have hC_H_nn : 0 ≤ C_H := add_nonneg (le_max_right _ _) (tsum_nonneg hc_nn)
  have hH_global : ∀ w : ℂ, ‖H w‖ ≤ C_H * (1 + ‖w‖) * Real.exp (2 * |w.im|) := fun w ↦ by
    have hFw : ‖F w‖ ≤ max C₁ 0 * (1 + ‖w‖) * Real.exp (2 * |w.im|) :=
      (hC₁ w).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (by calc max C₁ 0 * Real.exp (2 * |w.im|) = max C₁ 0 * 1 * Real.exp (2 * |w.im|) := by ring
          _ ≤ max C₁ 0 * (1 + ‖w‖) * Real.exp (2 * |w.im|) := by gcongr; linarith [norm_nonneg w]))
    have hGw : ‖G w‖ ≤ (∑' r, c r) * ((1 + ‖w‖) * Real.exp (2 * |w.im|)) :=
      (norm_tsum_le_tsum_norm (hsum_all w).norm).trans
        (((hsum_all w).norm.tsum_le_tsum (fun r ↦ hc_bd r w) (hc_sum.mul_right _)).trans_eq
          tsum_mul_right)
    exact (norm_sub_le _ _).trans (by dsimp only [C_H]; linarith)
  have hQ_sq : ∀ N : ℕ, 2 ≤ N → ∀ w : ℂ, ‖w‖ < ((N : ℝ) + 3 / 4) * π →
      ‖Q w‖ ≤ 384 * π * C_H * (((N : ℝ) + 3 / 4) * π) ^ 2 := fun N hN w hw ↦ by
    set R_N : ℝ := ((N : ℝ) + 3 / 4) * π
    have hR_gt6 : 6 < R_N := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [R_N]; nlinarith [Real.pi_gt_three]
    let f_max : ℂ → ℝ := fun ζ ↦ max |ζ.re| |ζ.im|
    have hf_cont : Continuous f_max :=
      (continuous_abs.comp continuous_re).max (continuous_abs.comp continuous_im)
    let U_N : Set ℂ := {ζ : ℂ | f_max ζ < R_N}
    have hU_open : IsOpen U_N := isOpen_lt hf_cont continuous_const
    have hU_bdd : IsBounded U_N :=
      (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * R_N)).subset fun ζ (hζ : f_max ζ < R_N) ↦ by
        rw [mem_closedBall_zero_iff]
        linarith [norm_le_abs_re_add_abs_im ζ, le_max_left |ζ.re| |ζ.im|,
          le_max_right |ζ.re| |ζ.im|]
    have hw_mem : w ∈ closure U_N := subset_closure
      ((max_le (abs_re_le_norm w) (abs_im_le_norm w)).trans_lt hw)
    refine norm_le_of_forall_mem_frontier_norm_le hU_bdd hQ_diff.diffContOnCl (fun ζ hζ ↦ ?_) hw_mem
    have hζ_cl : f_max ζ ≤ R_N :=
      closure_minimal (fun _ hlt ↦ le_of_lt hlt) (isClosed_le hf_cont continuous_const) hζ.1
    have hζ2 := hζ.2; rw [hU_open.interior_eq] at hζ2
    have hsq : max |ζ.re| |ζ.im| = R_N := le_antisymm hζ_cl (not_lt.mp hζ2)
    have hlow := besselJ_one_lower_bound_on_square hN hsq
    have hζ_ge : R_N ≤ ‖ζ‖ := hsq ▸ max_le (abs_re_le_norm ζ) (abs_im_le_norm ζ)
    have hζ_pos : 0 < ‖ζ‖ := by linarith
    have hζ_le : ‖ζ‖ ≤ 2 * R_N := by
      linarith [norm_le_abs_re_add_abs_im ζ, (le_max_left _ |ζ.im|).trans_eq hsq,
        (le_max_right |ζ.re| _).trans_eq hsq]
    have hlow_pos : 0 < Real.exp |ζ.im| / (8 * Real.sqrt (π * ‖ζ‖)) := by
      have : 0 < Real.sqrt (π * ‖ζ‖) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hζ_pos)
      positivity
    have hJ1_ne : besselJ 1 ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlow; linarith
    have hJ1_sq_ge : Real.exp (2 * |ζ.im|) / (128 * π * R_N) ≤ ‖besselJ 1 ζ‖ ^ 2 := by
      have hsq' := pow_le_pow_left₀ hlow_pos.le hlow 2
      rw [div_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_pow,
        Real.sq_sqrt (mul_pos Real.pi_pos hζ_pos).le] at hsq'
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (by nlinarith [Real.pi_pos])).trans hsq'
    have h1ζ : 1 + ‖ζ‖ ≤ 3 * R_N := by linarith
    dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ1_ne, norm_div, norm_pow]
    calc ‖H ζ‖ / ‖besselJ 1 ζ‖ ^ 2
        ≤ (C_H * (3 * R_N) * Real.exp (2 * |ζ.im|)) /
            (Real.exp (2 * |ζ.im|) / (128 * π * R_N)) :=
          div_le_div₀ (by positivity) ((hH_global ζ).trans (by gcongr)) (by positivity) hJ1_sq_ge
      _ = 384 * π * C_H * R_N ^ 2 := by
          field_simp [(Real.exp_pos (2 * |ζ.im|)).ne', Real.pi_ne_zero, (by linarith : R_N ≠ 0)]
          ring
  set C_Q : ℝ := 6144 * π ^ 3 * C_H
  have hQ_quad : ∀ w : ℂ, ‖Q w‖ ≤ C_Q * (1 + ‖w‖) ^ 2 := fun w ↦ by
    set N : ℕ := Nat.ceil ‖w‖ + 2
    have hw_lt : ‖w‖ < ((N : ℝ) + 3 / 4) * π := by
      have h2 : ((N : ℝ) + 3 / 4) * 1 < ((N : ℝ) + 3 / 4) * π := by
        gcongr; linarith [Real.pi_gt_three]
      dsimp only [N] at h2 ⊢; push_cast at h2 ⊢; linarith [Nat.le_ceil ‖w‖]
    have hRN_le : ((N : ℝ) + 3 / 4) * π ≤ 4 * π * (1 + ‖w‖) := by
      have h2 : (N : ℝ) + 3 / 4 ≤ 4 * (1 + ‖w‖) := by
        dsimp only [N]; push_cast
        linarith [Nat.ceil_lt_add_one (norm_nonneg w), norm_nonneg w]
      nlinarith [Real.pi_pos]
    calc ‖Q w‖ ≤ 384 * π * C_H * (((N : ℝ) + 3 / 4) * π) ^ 2 := hQ_sq N (by omega) w hw_lt
      _ ≤ 384 * π * C_H * (4 * π * (1 + ‖w‖)) ^ 2 := by gcongr
      _ = C_Q * (1 + ‖w‖) ^ 2 := by dsimp only [C_Q]; ring
  have hdQ_diff : Differentiable ℂ (deriv Q) := fun w ↦
    (hQ_diff.analyticAt w).deriv.differentiableAt
  have hdQ_lin : ∀ w : ℂ, ‖deriv Q w‖ ≤ 4 * C_Q * (1 + ‖w‖) := fun w ↦ by
    set R : ℝ := 1 + ‖w‖; have hR : 0 < R := by positivity
    have hsph : ∀ ζ ∈ sphere w R, ‖Q ζ‖ ≤ 4 * C_Q * R ^ 2 := fun ζ hζ ↦ by
      rw [mem_sphere, dist_eq_norm] at hζ
      have h1ζ : 1 + ‖ζ‖ ≤ 2 * R := by have := norm_sub_norm_le ζ w; dsimp only [R]; linarith
      exact (hQ_quad ζ).trans (by calc C_Q * (1 + ‖ζ‖) ^ 2 ≤ C_Q * (2 * R) ^ 2 := by gcongr
        _ = 4 * C_Q * R ^ 2 := by ring)
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le hR hQ_diff.diffContOnCl hsph).trans_eq
      (by field_simp [hR.ne'])
  have hddQ_bdd : ∀ w : ℂ, ‖deriv (deriv Q) w‖ ≤ 8 * C_Q := fun w ↦ by
    set R : ℝ := 1 + ‖w‖; have hR : 0 < R := by positivity
    have hsph : ∀ ζ ∈ sphere w R, ‖deriv Q ζ‖ ≤ 8 * C_Q * R := fun ζ hζ ↦ by
      rw [mem_sphere, dist_eq_norm] at hζ
      have h1ζ : 1 + ‖ζ‖ ≤ 2 * R := by have := norm_sub_norm_le ζ w; dsimp only [R]; linarith
      exact (hdQ_lin ζ).trans (by calc 4 * C_Q * (1 + ‖ζ‖) ≤ 4 * C_Q * (2 * R) := by gcongr
        _ = 8 * C_Q * R := by ring)
    exact (norm_deriv_le_of_forall_mem_sphere_norm_le hR hdQ_diff.diffContOnCl hsph).trans_eq
      (by field_simp [hR.ne'])
  have hddQ_diff : Differentiable ℂ (deriv (deriv Q)) := fun w ↦
    (hdQ_diff.analyticAt w).deriv.differentiableAt
  have hddQ_const : ∀ w : ℂ, deriv (deriv Q) w = deriv (deriv Q) 0 := fun w ↦
    hddQ_diff.apply_eq_apply_of_bounded
      (isBounded_closedBall.subset fun ζ hζ ↦ by
        rcases hζ with ⟨u, rfl⟩; rw [mem_closedBall_zero_iff]; exact hddQ_bdd u) w 0
  set c₂ : ℂ := deriv (deriv Q) 0 / 2; set c₁ : ℂ := deriv Q 0; set c₀ : ℂ := Q 0
  have hdQ_eq : ∀ w : ℂ, deriv Q w = c₁ + 2 * c₂ * w := fun w ↦ by
    let g₁ : ℂ → ℂ := fun u ↦ deriv Q u - 2 * c₂ * u
    have hg₁_diff : Differentiable ℂ g₁ := hdQ_diff.sub (differentiable_id.const_mul (2 * c₂))
    have hg₁_der : ∀ u : ℂ, deriv g₁ u = 0 := fun u ↦ by
      have hd : HasDerivAt g₁ (deriv (deriv Q) u - 2 * c₂) u :=
        ((hdQ_diff u).hasDerivAt.sub
          (((hasDerivAt_id u).const_mul (2 * c₂)).congr_deriv (by ring))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv, hddQ_const u]; dsimp only [c₂]; ring
    have heq := is_const_of_deriv_eq_zero hg₁_diff hg₁_der w 0
    dsimp only [g₁, c₁] at heq ⊢; linear_combination heq
  have hQ_poly : ∀ w : ℂ, Q w = c₀ + c₁ * w + c₂ * w ^ 2 := fun w ↦ by
    let g₀ : ℂ → ℂ := fun u ↦ Q u - (c₀ + c₁ * u + c₂ * u ^ 2)
    have hg₀_diff : Differentiable ℂ g₀ :=
      hQ_diff.sub (((differentiable_const c₀).add (differentiable_id.const_mul c₁)).add
        ((differentiable_pow 2).const_mul c₂))
    have hg₀_der : ∀ u : ℂ, deriv g₀ u = 0 := fun u ↦ by
      have hd_p : HasDerivAt (fun t : ℂ ↦ c₀ + c₁ * t + c₂ * t ^ 2) (c₁ + 2 * c₂ * u) u :=
        (((hasDerivAt_const u c₀).add ((hasDerivAt_id u).const_mul c₁)).add
          (((hasDerivAt_pow 2 u).const_mul c₂))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hd : HasDerivAt g₀ (deriv Q u - (c₁ + 2 * c₂ * u)) u :=
        ((hQ_diff u).hasDerivAt.sub hd_p).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv, hdQ_eq u, sub_self]
    have heq := is_const_of_deriv_eq_zero hg₀_diff hg₀_der w 0
    dsimp only [g₀, c₀] at heq ⊢; linear_combination heq
  have hc₁_zero : c₁ = 0 := by
    have hJ1_one_ne : besselJ 1 (1 : ℂ) ≠ 0 := fun h0 ↦ by
      obtain ⟨r, hr | hr⟩ := (besselJ_one_eq_zero_iff 1).mp h0 <;> cases r with
      | zero => simp at hr
      | succ k =>
        first
        | (have h1 : (1 : ℝ) = Real.besselJNatZero 1 (k + 1) := by exact_mod_cast hr
           linarith [three_lt_besselJNatZero_one (Nat.succ_pos k)])
        | (have h1 : (1 : ℝ) = -Real.besselJNatZero 1 (k + 1) := by exact_mod_cast hr
           linarith [Real.besselJNatZero_pos 1 (Nat.succ_pos k)])
    have hodd : besselJ 1 (-1 : ℂ) = -besselJ 1 (1 : ℂ) := by simpa using besselJ_int_neg 1 1
    have hJ1_neg_one_ne : besselJ 1 (-1 : ℂ) ≠ 0 := by rw [hodd]; exact neg_ne_zero.mpr hJ1_one_ne
    have hQ_one : Q (-1) = Q 1 := by
      dsimp only [Q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ1_neg_one_ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hJ1_one_ne, hH_even 1, hodd, neg_sq]
    have hp1 := hQ_poly 1; have hpm1 := hQ_poly (-1); rw [hQ_one] at hpm1
    exact (mul_eq_zero.mp (show (2 : ℂ) * c₁ = 0 by linear_combination hpm1 - hp1)).resolve_left
      two_ne_zero
  obtain ⟨C₀, hC₀⟩ := hF_decay
  set M_real : ℝ := max C₀ 0 + ∑' r, c r
  have hM_real_nn : 0 ≤ M_real := add_nonneg (le_max_right _ _) (tsum_nonneg hc_nn)
  have hH_real_bdd : ∀ t : ℝ, 1 ≤ t → ‖H (t : ℂ)‖ ≤ M_real := fun t ht ↦ by
    have ht_abs : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; exact ht
    have hFt : ‖F (t : ℂ)‖ ≤ max C₀ 0 := by
      have h1 := (hC₀ t ht_abs).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
      have hzpow : |t| ^ (-3 : ℤ) ≤ 1 := by
        rw [zpow_neg, zpow_ofNat]; exact inv_le_one_of_one_le₀ (one_le_pow₀ ht_abs)
      nlinarith [le_max_right C₀ 0]
    have hGt : ‖G (t : ℂ)‖ ≤ ∑' r, c r :=
      (norm_tsum_le_tsum_norm (hsum_all (t : ℂ)).norm).trans
        ((hsum_all (t : ℂ)).norm.tsum_le_tsum (fun r ↦ hc_real r t ht) hc_sum)
    exact (norm_sub_le _ _).trans (by dsimp only [M_real]; linarith)
  have hc₂_zero : c₂ = 0 := by
    let t_seq : ℕ → ℝ := fun N ↦ (((N + 2 : ℕ) : ℝ) + 3 / 4) * π
    have ht_pos : ∀ N : ℕ, 1 ≤ t_seq N := fun N ↦ by
      have hN : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 N
      dsimp only [t_seq]; nlinarith [Real.pi_gt_three]
    have ht_tend : Tendsto t_seq atTop atTop :=
      Tendsto.atTop_mul_const Real.pi_pos
        (Tendsto.atTop_add (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
          tendsto_const_nhds)
    have hlim1 : Tendsto (fun N : ℕ ↦ Q (t_seq N : ℂ) / (t_seq N : ℂ) ^ 2) atTop (𝓝 c₂) := by
      have hrew : (fun N : ℕ ↦ Q (t_seq N : ℂ) / (t_seq N : ℂ) ^ 2) =
          fun N : ℕ ↦ c₀ * (((t_seq N ^ 2)⁻¹ : ℝ) : ℂ) + c₂ := funext fun N ↦ by
        have hne : (t_seq N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [ht_pos N])
        rw [hQ_poly, hc₁_zero, zero_mul, add_zero]; push_cast; field_simp [hne]
      rw [hrew]
      have hinv : Tendsto (fun N : ℕ ↦ (t_seq N ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_tend)
      simpa using ((continuous_ofReal.tendsto 0).comp hinv |>.const_mul c₀).add tendsto_const_nhds
    have hlim0 : Tendsto (fun N : ℕ ↦ Q (t_seq N : ℂ) / (t_seq N : ℂ) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (64 * π * M_real) * (t_seq N)⁻¹) (fun N ↦ ?_) ?_
      · set t := t_seq N; have ht1 : 1 ≤ t := ht_pos N; have ht0 : 0 < t := by linarith
        have hsq : max |(t : ℂ).re| |(t : ℂ).im| = (((N + 2 : ℕ) : ℝ) + 3 / 4) * π := by
          rw [ofReal_re, ofReal_im, abs_zero, abs_of_pos ht0, max_eq_left ht0.le]
        have hlow := besselJ_one_lower_bound_on_square (Nat.le_add_left 2 N) hsq
        simp only [ofReal_im, abs_zero, Real.exp_zero, norm_real, Real.norm_eq_abs,
          abs_of_pos ht0] at hlow
        have hlow_pos : 0 < 1 / (8 * Real.sqrt (π * t)) := by
          have : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht0)
          positivity
        have hJ1_ne : besselJ 1 (t : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlow; linarith
        have hJ1_sq : 1 / (64 * π * t) ≤ ‖besselJ 1 (t : ℂ)‖ ^ 2 := by
          have hsq' := pow_le_pow_left₀ hlow_pos.le hlow 2
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos ht0).le,
            show (8 : ℝ) ^ 2 * (π * t) = 64 * π * t by ring] at hsq'
          exact hsq'
        rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        dsimp only [Q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ1_ne, norm_div, norm_pow]
        calc (‖H (t : ℂ)‖ / ‖besselJ 1 (t : ℂ)‖ ^ 2) / t ^ 2
            ≤ (M_real / (1 / (64 * π * t))) / t ^ 2 := by gcongr; exact hH_real_bdd t ht1
          _ = (64 * π * M_real) * t⁻¹ := by field_simp [ht0.ne', Real.pi_ne_zero]
      · simpa using (tendsto_inv_atTop_zero.comp ht_tend).const_mul (64 * π * M_real)
    exact tendsto_nhds_unique hlim1 hlim0
  have hH_eq_c0 : ∀ w : ℂ, H w = c₀ * besselJ 1 w ^ 2 := fun w ↦ by
    by_cases hw0 : besselJ 1 w = 0
    · rw [(hH_val_all w hw0).1, hw0, zero_pow two_ne_zero, mul_zero]
    · have hQp := hQ_poly w
      rw [hc₁_zero, hc₂_zero] at hQp; simp only [zero_mul, add_zero] at hQp
      dsimp only [Q] at hQp; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0] at hQp
      exact (div_eq_iff (pow_ne_zero 2 hw0)).mp hQp
  have hc₀_zero : c₀ = 0 := by
    by_contra hc₀_ne
    obtain ⟨hint_term, hsum_int_norm⟩ :=
      summable_integral_norm_besselHermite_term_mul hF_diff ⟨C₁, hC₁⟩ ⟨C₀, hC₀⟩
    have hG_int : IntegrableOn (fun u : ℝ ↦ G (u : ℂ) * (u : ℂ)) (Ioi 0) := by
      have htsum_eq : (fun u : ℝ ↦ G (u : ℂ) * (u : ℂ)) =
          fun u : ℝ ↦ ∑' r : ℕ, term r (u : ℂ) * (u : ℂ) := funext fun u ↦ by
        dsimp only [G]; rw [← tsum_mul_right]
      rw [htsum_eq]
      refine ⟨AEStronglyMeasurable.tsum fun r ↦ (hint_term r).1, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hl_eq : ∀ r : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖term r (u : ℂ) * (u : ℂ)‖ₑ =
          ‖∫ u in Ioi (0 : ℝ), ‖term r (u : ℂ) * (u : ℂ)‖‖ₑ := fun r ↦ by
        have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), ‖term r (u : ℂ) * (u : ℂ)‖ :=
          setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
        dsimp [eNorm]
        rw [lintegral_coe_eq_integral _ (hint_term r).norm, ← ENNReal.ofReal_coe_nnreal]
        simp only [coe_nnNorm, Real.norm_of_nonneg hnn]
      calc ∫⁻ u in Ioi (0 : ℝ), ‖∑' r : ℕ, term r (u : ℂ) * (u : ℂ)‖ₑ
          ≤ ∫⁻ u in Ioi (0 : ℝ), ∑' r : ℕ, ‖term r (u : ℂ) * (u : ℂ)‖ₑ :=
            lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
        _ = ∑' r : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖term r (u : ℂ) * (u : ℂ)‖ₑ :=
            lintegral_tsum fun r ↦ (hint_term r).1.eNorm
        _ < ⊤ := by
            rw [funext hl_eq, lt_top_iff_ne_top]
            exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum_int_norm.abs)
    have hF_int : IntegrableOn (fun u : ℝ ↦ F (u : ℂ) * (u : ℂ)) (Ioi 0) := by
      rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
      refine ⟨((hF_diff.continuous.comp continuous_ofReal).mul continuous_ofReal).continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (max C₀ 0)).mono'
        (((hF_diff.continuous.comp continuous_ofReal).mul continuous_ofReal).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu_abs : 1 ≤ |u| := by rw [abs_of_pos (by linarith)]; exact hu.le
      have hFu := (hC₀ u hu_abs).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
      rw [abs_of_pos (by linarith : 0 < u)] at hFu
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < u)]
      calc ‖F (u : ℂ)‖ * u ≤ (max C₀ 0 * u ^ (-3 : ℤ)) * u :=
            mul_le_mul_of_nonneg_right hFu (by linarith)
        _ = max C₀ 0 * u ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
              zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
            field_simp [(by linarith : u ≠ 0)]
    have hH_int : IntegrableOn (fun u : ℝ ↦ H (u : ℂ) * (u : ℂ)) (Ioi 0) :=
      (hF_int.sub hG_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [H, Pi.sub_apply]; ring)
    have hJ1_int : IntegrableOn (fun u : ℝ ↦ Real.besselJ 1 u ^ 2 * u) (Ioi 0) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ ((Real.besselJ 1 u ^ 2 * u : ℝ) : ℂ)) (Ioi 0) := by
        refine (hH_int.const_mul c₀⁻¹).congr (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hH_eq_c0 (u : ℂ), show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num,
          ← Real.ofReal_besselJ_intCast 1 u, Int.cast_one]
        push_cast; field_simp [hc₀_ne]
      exact (reCLM.integrable_comp h1).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_apply, reCLM_apply, ofReal_re])
    set I_tot : ℝ := ∫ u in Ioi (0 : ℝ), Real.besselJ 1 u ^ 2 * u
    set r₀ : ℕ := Nat.ceil (8 * |I_tot|) + 1
    have hr₀ : 1 ≤ r₀ := by omega
    set σ₀ : ℝ := Real.besselJNatZero 1 r₀
    have hσ₀_pos : 0 < σ₀ := Real.besselJNatZero_pos 1 hr₀
    have hle_tot : ∫ u in (0 : ℝ)..σ₀, u * Real.besselJ 1 u ^ 2 ≤ I_tot := by
      rw [intervalIntegral.integral_of_le hσ₀_pos.le,
        show (∫ u in Ioc (0 : ℝ) σ₀, u * Real.besselJ 1 u ^ 2) =
          ∫ u in Ioc (0 : ℝ) σ₀, Real.besselJ 1 u ^ 2 * u from
          setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _]
      refine setIntegral_mono_set hJ1_int ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (sq_nonneg _) hu.le
    have hlom := Real.integral_mul_besselJ_natCast_sq 1 σ₀
    simp only [Nat.cast_one] at hlom
    have hd_real : deriv (Real.besselJ 1) σ₀ = Real.besselJ 0 σ₀ := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Real.deriv_besselJ_int 1 hσ₀_pos.ne',
        Int.cast_one, Real.besselJ_one_besselJNatZero r₀, mul_zero, zero_sub]
      have hrec := Real.two_mul_self_mul_besselJ 1 σ₀
      rw [Real.besselJ_one_besselJNatZero r₀, mul_zero, show (1 : ℝ) - 1 = 0 by norm_num] at hrec
      have hsum : Real.besselJ 0 σ₀ + Real.besselJ (1 + 1) σ₀ = 0 :=
        (mul_eq_zero.mp (show σ₀ * _ = 0 by linear_combination -hrec)).resolve_left hσ₀_pos.ne'
      linarith
    rw [Real.besselJ_one_besselJNatZero r₀, zero_pow two_ne_zero, mul_zero, add_zero,
      hd_real] at hlom
    have hlow_lom : σ₀ / 8 < ∫ u in (0 : ℝ)..σ₀, u * Real.besselJ 1 u ^ 2 := by
      rw [hlom]
      have hmul := mul_lt_mul_of_pos_left (Real.besselJ_zero_sq_at_zero_ge hr₀)
        (by positivity : 0 < (1 / 2) * σ₀ ^ 2)
      have hsimpl : (1 / 2) * σ₀ ^ 2 * (1 / (4 * σ₀)) = σ₀ / 8 := by field_simp [hσ₀_pos.ne']; ring
      linarith
    have hσ₀_gt : 8 * I_tot < σ₀ := by
      have hpi := Real.pi_mul_le_besselJNatZero_one r₀
      have hceil : 8 * |I_tot| < (r₀ : ℝ) := by
        dsimp only [r₀]; push_cast; linarith [Nat.le_ceil (8 * |I_tot|)]
      nlinarith [Real.pi_gt_three, le_abs_self I_tot]
    linarith
  have hHz := hH_eq_c0 z
  rw [hc₀_zero, zero_mul] at hHz
  exact sub_eq_zero.mp hHz

end Complex

end
