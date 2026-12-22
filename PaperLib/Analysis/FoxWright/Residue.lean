module

public import PaperLib.Analysis.FoxWright.FoxH

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Residue Telescope and Wright Series Representation for Single-Channel Fox $H_{1,1}^{1,0}$

Establishes the residue-series reduction of the Mellin–Barnes single-channel Fox $H$-function
`Real.foxH1110` (defined in `PaperLib.Analysis.FoxWright.FoxH`) to the two-parameter Wright
function `Real.wright` and Mainardi kernel `Real.mainardi`:

1. **Simple-pole residue shift**: `dslope` holomorphicity and rectangular Cauchy–Goursat contour
   shifting across each negative-integer pole $s = -k$ ($k \in \mathbb{N}$) of $\Gamma(s)$ in the
   normalized $(b_1, B_1) = (0, 1)$ channel.
2. **Shifted vertical-line vanishing**: Euler reflection and uniform sectorial Stirling decay
   showing that the residual vertical integral along $\mathrm{Re}(s) = -N - 1/2$ vanishes as
   $N \to \infty$.
3. **Wright series representation and specializations**:
   `Real.foxH1110_eq_wright`, `Real.foxH1110_eq_tsum`, `Real.foxH1110_unit_lower`,
   `Real.foxH1110_inv_lower`, `Real.foxH1110_mainardi`, and the Gaussian witness
   `Real.foxH1110_one_half_zero_one`.

## Main declarations

* `Real.foxH1110_eq_wright`, `Real.foxH1110_eq_tsum`: exact Wright-function and infinite-series
  representations of `Real.foxH1110` for $0 < A_1 < B_1$ and $x > 0$.
* `Real.foxH1110_unit_lower`, `Real.foxH1110_inv_lower`, `Real.foxH1110_mainardi`: unit-lower,
  generalized-gamma, and Mainardi specializations.
* `Real.foxH1110_one_half_zero_one`: explicit evaluation
  $H_{1,1}^{1,0}(x \mid (1/2, 1/2); (0, 1)) = \pi^{-1/2} \mathrm{e}^{-x^2 / 4}$ for $x > 0$.

## References

* José Luís da Silva, Mohamed Erraoui, *Identification of the residual term in multiplicative
  self-decomposition using Fox $H$-functions*, arXiv:2507.23467 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open Complex (normFoxHKernel normFoxHKernel_def normFoxHKernel_apply
  gamma_add_nat_eq_prod_mul
  exists_norm_normFoxHKernel_le_exp_of_one_le_abs integrable_exp_neg_mul_abs_foxH
  continuous_normFoxHKernel_vertical verticalIntegrable_normFoxHKernel_of_ne)
open scoped Interval Nat Real Topology

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz
  rw [← Real.arctan_tan harg.1 harg.2, Real.tan_eq_sin_div_cos,
    ← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, mul_div_mul_left _ _ hn.ne']

private lemma im_mul_arctan_div_eq_abs (a y : ℝ) :
    y * Real.arctan (y / a) = |y| * Real.arctan (|y| / a) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, neg_div, Real.arctan_neg, mul_neg, neg_mul, neg_neg]

private def foxHResidueNum (α μ x : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s + (k : ℂ) + 1) *
    (∏ j ∈ Finset.range k, (s + (j : ℂ)))⁻¹ *
    (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹ * (x : ℂ) ^ (-s)

private lemma foxHResidueNum_at_neg_nat (α μ x : ℝ) (k : ℕ) :
    foxHResidueNum α μ x k (-(k : ℂ)) =
      (-x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * (k : ℂ) + (μ : ℂ))) := by
  have hprod : ∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ']
      have hshift : ∏ i ∈ Finset.range k, (-((k + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ)) =
          ∏ i ∈ Finset.range k, (-(k : ℂ) + (i : ℂ)) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hshift, ih, Nat.cast_zero, add_zero, Nat.factorial_succ, pow_succ]; push_cast; ring
  have hcpow : (x : ℂ) ^ (-(-(k : ℂ))) = (x : ℂ) ^ k := by rw [neg_neg, Complex.cpow_natCast]
  have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [foxHResidueNum, neg_add_cancel, zero_add, Complex.Gamma_one, one_mul, hprod, hcpow,
    show (μ : ℂ) + (α : ℂ) * -(k : ℂ) = -(α : ℂ) * (k : ℂ) + (μ : ℂ) by ring,
    show (-x : ℂ) = (-1 : ℂ) * (x : ℂ) by ring, mul_pow, inv_mul_eq_div, div_eq_mul_inv, mul_inv,
    mul_comm ((-1 : ℂ) ^ k)⁻¹]
  have hinv_neg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow]; congr 1; norm_num
  rw [hinv_neg1]; field_simp [hk_fac]

private lemma differentiableAt_finset_prod_add_nat (s : ℂ) (k : ℕ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range k, (w + (j : ℂ))) s := by
  induction k with
  | zero => simp [differentiableAt_const]
  | succ k ih =>
    have hmul := ih.mul (differentiableAt_id.add (differentiableAt_const (k : ℂ)))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    exact Finset.prod_range_succ (fun j : ℕ ↦ w + (j : ℂ)) k

private lemma foxHResidueNum_differentiableOn {α μ x : ℝ} (hx : 0 < x) (k : ℕ) :
    DifferentiableOn ℂ (foxHResidueNum α μ x k)
      {s : ℂ | -(k : ℝ) - 3 / 4 < s.re ∧ s.re < -(k : ℝ) + 3 / 4} := by
  intro s hs
  have hG1 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (w + (k : ℂ) + 1)) s :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))
  have hprod_ne : ∏ j ∈ Finset.range k, (s + (j : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj
    have hj_lt : (j : ℝ) ≤ (k : ℝ) - 1 := by
      have : j + 1 ≤ k := Finset.mem_range.mp hj
      exact_mod_cast (by omega : (j : ℤ) ≤ (k : ℤ) - 1)
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hs.2]
  have hGinv : DifferentiableAt ℂ (fun w ↦ (Complex.Gamma ((μ : ℂ) + (α : ℂ) * w))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma _).comp s
      (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
  have hpow : DifferentiableAt ℂ (fun w ↦ (x : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (((hG1.mul ((differentiableAt_finset_prod_add_nat s k).inv hprod_ne)).mul hGinv).mul
    hpow).differentiableWithinAt

private lemma foxHResidueNum_div_eq {α μ x : ℝ} (k : ℕ) {s : ℂ}
    (hs_mem : s ∈ {w : ℂ | -(k : ℝ) - 3 / 4 < w.re ∧ w.re < -(k : ℝ) + 3 / 4})
    (hs : s ≠ -(k : ℂ)) :
    foxHResidueNum α μ x k s / (s + (k : ℂ)) = normFoxHKernel α μ s * (x : ℂ) ^ (-s) := by
  have hsk : s + (k : ℂ) ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_left h)
  have hj_ne (j : ℕ) (hj : j < k) : s + (j : ℂ) ≠ 0 := by
    have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : (j : ℤ) ≤ (k : ℤ) - 1)
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hs_mem.2]
  have hGk1 : Complex.Gamma (s + (k : ℂ) + 1) =
      (∏ j ∈ Finset.range (k + 1), (s + (j : ℂ))) * Complex.Gamma s := by
    rw [show s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    refine gamma_add_nat_eq_prod_mul s (k + 1) fun j hj ↦ ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
    · exact hsk
    · exact hj_ne j hj_lt
  have hprod_ne : ∏ j ∈ Finset.range k, (s + (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hj_ne j (Finset.mem_range.mp hj)
  rw [foxHResidueNum, hGk1, Finset.prod_range_succ, normFoxHKernel_apply, div_eq_mul_inv]
  field_simp [hsk, hprod_ne]

private lemma integral_odd_real_eq_zero (r : ℝ) (g : ℝ → ℝ) (hg : ∀ t : ℝ, g (-t) = -g t) :
    ∫ t in (-r)..r, g t = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg g (a := -r) (b := r)
  rw [neg_neg] at hcomp
  have hneg : (∫ t in (-r)..r, g (-t)) = -∫ t in (-r)..r, g t := by
    simp_rw [hg, intervalIntegral.integral_neg]
  linarith

/-- Rectangular boundary integral of `(s + k)⁻¹` around `[-(k : ℝ) - 1 / 2, -(k : ℝ) + 1 / 2] ×
[-R, R]` equals `2 * π * I` for every `R > 0`. -/
private lemma integral_boundary_rect_add_nat_inv (k : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ σ in (-(k : ℝ) - 1 / 2)..(-(k : ℝ) + 1 / 2),
        ((σ : ℂ) + (-R : ℝ) * Complex.I + (k : ℂ))⁻¹) -
      (∫ σ in (-(k : ℝ) - 1 / 2)..(-(k : ℝ) + 1 / 2),
        ((σ : ℂ) + (R : ℝ) * Complex.I + (k : ℂ))⁻¹) +
      Complex.I * (∫ t in (-R)..R, ((((-(k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        (k : ℂ))⁻¹) -
      Complex.I * (∫ t in (-R)..R, ((((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        (k : ℂ))⁻¹) =
      2 * Real.pi * Complex.I := by
  have hinv_split (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) :
      ((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
        ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I := by
    have hmul : ((a : ℂ) + (b : ℂ) * Complex.I) *
        (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      have hsq : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hab.ne'
      field_simp [hsq]; linear_combination -((b : ℂ) ^ 2) * Complex.I_sq
    exact inv_eq_of_mul_eq_one_right hmul
  have hint_arctan (a b u : ℝ) (hu : u ≠ 0) :
      (∫ τ in a..b, ((τ / (τ ^ 2 + u ^ 2) : ℝ) : ℂ) -
          ((u / (τ ^ 2 + u ^ 2) : ℝ) : ℂ) * Complex.I) =
        ((∫ τ in a..b, τ / (τ ^ 2 + u ^ 2) : ℝ) : ℂ) -
          ((Real.arctan (b / u) - Real.arctan (a / u) : ℝ) : ℂ) * Complex.I := by
    have hc1 : Continuous (fun τ : ℝ ↦ ((τ / (τ ^ 2 + u ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun τ ↦ by positivity [hu])
    have hc2 : Continuous (fun τ : ℝ ↦ ((u / (τ ^ 2 + u ^ 2) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun τ ↦ by positivity [hu])).mul continuous_const
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
    congr 2; congr 1
    have hderiv (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / u)) (u / (τ ^ 2 + u ^ 2)) τ := by
      have h := ((hasDerivAt_id τ).div_const u).arctan
      refine h.congr_deriv ?_; simp only [id_eq]
      have hpos : u ^ 2 + τ ^ 2 ≠ 0 := by positivity [hu]
      field_simp [hu, hpos]; ring
    have hcont : ContinuousOn (fun τ : ℝ ↦ u / (τ ^ 2 + u ^ 2)) [[a, b]] :=
      continuousOn_of_forall_continuousAt fun τ _ ↦ ContinuousAt.div continuousAt_const
        (by fun_prop) (by positivity [hu])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) hcont.intervalIntegrable
  have hhor (u : ℝ) (hu : u ≠ 0) :
      (∫ σ in (-(k : ℝ) - 1 / 2)..(-(k : ℝ) + 1 / 2),
          ((σ : ℂ) + (u : ℂ) * Complex.I + (k : ℂ))⁻¹) =
        ((-2 * Real.arctan (1 / (2 * u)) : ℝ) : ℂ) * Complex.I := by
    have hshift :
        (∫ σ in (-(k : ℝ) - 1 / 2)..(-(k : ℝ) + 1 / 2),
          ((σ : ℂ) + (u : ℂ) * Complex.I + (k : ℂ))⁻¹) =
          ∫ τ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ((τ : ℂ) + (u : ℂ) * Complex.I)⁻¹ := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ ↦ ((τ : ℂ) + (u : ℂ) * Complex.I)⁻¹) (k : ℝ) (a := -(k : ℝ) - 1 / 2)
        (b := -(k : ℝ) + 1 / 2)
      rw [show -(k : ℝ) - 1 / 2 + (k : ℝ) = -(1 / 2 : ℝ) by ring,
        show -(k : ℝ) + 1 / 2 + (k : ℝ) = 1 / 2 by ring] at h1
      refine (intervalIntegral.integral_congr fun σ _ ↦ ?_).trans h1
      congr 1; push_cast; ring
    rw [hshift, intervalIntegral.integral_congr fun τ _ ↦ hinv_split τ u (by positivity [hu]),
      hint_arctan (-(1 / 2)) (1 / 2) u hu,
      integral_odd_real_eq_zero (1 / 2) (fun τ ↦ τ / (τ ^ 2 + u ^ 2)) fun τ ↦ by ring]
    rw [neg_div, Real.arctan_neg, sub_neg_eq_add, show (1 / 2 : ℝ) / u = 1 / (2 * u) by ring]
    push_cast; ring
  have hvert (c : ℝ) (hc : c ≠ 0) :
      (∫ t in (-R)..R, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
        ((2 * Real.arctan (R / c) : ℝ) : ℂ) := by
    have hsplit : (∫ t in (-R)..R, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
        ∫ t in (-R)..R, ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) -
          ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I :=
      intervalIntegral.integral_congr fun t _ ↦ hinv_split c t (by positivity [hc])
    have hc1 : Continuous (fun t : ℝ ↦ ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun t ↦ by positivity [hc])
    have hc2 : Continuous (fun t : ℝ ↦ ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) fun t ↦ by positivity [hc])).mul continuous_const
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal,
      integral_odd_real_eq_zero R (fun t ↦ t / (c ^ 2 + t ^ 2)) fun t ↦ by ring,
      Complex.ofReal_zero, zero_mul, sub_zero]
    congr 1
    have hderiv (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ Real.arctan (τ / c)) (c / (c ^ 2 + t ^ 2)) t := by
      have h := ((hasDerivAt_id t).div_const c).arctan
      refine h.congr_deriv ?_; simp only [id_eq]
      have hpos : c ^ 2 + t ^ 2 ≠ 0 := by positivity [hc]
      field_simp [hc, hpos]
    have hcont : ContinuousOn (fun t : ℝ ↦ c / (c ^ 2 + t ^ 2)) [[-R, R]] :=
      continuousOn_of_forall_continuousAt fun t _ ↦ ContinuousAt.div continuousAt_const
        (by fun_prop) (by positivity [hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hderiv t) hcont.intervalIntegrable,
      neg_div, Real.arctan_neg, sub_neg_eq_add]; ring
  have h1 : (∫ t in (-R)..R, ((((-(k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ))⁻¹) =
      ∫ t in (-R)..R, (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring
  have h2 : (∫ t in (-R)..R, ((((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ))⁻¹) =
      ∫ t in (-R)..R, (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring
  rw [hhor (-R) (neg_ne_zero.mpr hR.ne'), hhor R hR.ne', h1, h2,
    hvert (1 / 2) (by norm_num), hvert (-(1 / 2)) (by norm_num)]
  have hcomp : Real.arctan (2 * R) + Real.arctan (2 * R)⁻¹ = Real.pi / 2 :=
    by rw [Real.arctan_inv_of_pos (by positivity)]; ring
  have hcomp_c : (Real.arctan (2 * R) : ℂ) + (Real.arctan (2 * R)⁻¹ : ℂ) = (Real.pi : ℂ) / 2 := by
    exact_mod_cast hcomp
  rw [show (1 : ℝ) / (2 * -R) = -((2 * R)⁻¹) by ring,
    show (1 : ℝ) / (2 * R) = (2 * R)⁻¹ by ring, show R / (1 / 2 : ℝ) = 2 * R by ring,
    show R / -(1 / 2 : ℝ) = -(2 * R) by ring, Real.arctan_neg, Real.arctan_neg]
  push_cast
  linear_combination (4 * Complex.I) * hcomp_c

private lemma mellinInv_normFoxHKernel_sub_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ x : ℝ) (hx : 0 < x) (k : ℕ) :
    mellinInv (-(k : ℝ) + 1 / 2) (normFoxHKernel α μ) x -
        mellinInv (-(k : ℝ) - 1 / 2) (normFoxHKernel α μ) x =
      (-x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * (k : ℂ) + (μ : ℂ))) := by
  let c₁ : ℝ := -(k : ℝ) - 1 / 2
  let c₂ : ℝ := -(k : ℝ) + 1 / 2
  let r_k : ℂ :=
    (-x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * (k : ℂ) + (μ : ℂ)))
  let U_k : Set ℂ := {s : ℂ | -(k : ℝ) - 3 / 4 < s.re ∧ s.re < -(k : ℝ) + 3 / 4}
  have hQ_diff : DifferentiableOn ℂ (dslope (foxHResidueNum α μ x k) (-(k : ℂ))) U_k :=
    (Complex.differentiableOn_dslope
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (by simp))).mpr (foxHResidueNum_differentiableOn hx k)
  have hQ_eq {s : ℂ} (hs_mem : s ∈ U_k) (hs : s ≠ -(k : ℂ)) :
      dslope (foxHResidueNum α μ x k) (-(k : ℂ)) s =
        normFoxHKernel α μ s * (x : ℂ) ^ (-s) - r_k * (s + (k : ℂ))⁻¹ := by
    rw [dslope_of_ne _ hs, slope_def_field, foxHResidueNum_at_neg_nat α μ x k,
      show s - -(k : ℂ) = s + (k : ℂ) by ring, sub_div,
      foxHResidueNum_div_eq k hs_mem hs, div_eq_mul_inv]
  have hrect_zero (R : ℝ) :
      (∫ σ in c₁..c₂, dslope (foxHResidueNum α μ x k) (-(k : ℂ)) ((σ : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ σ in c₁..c₂,
          dslope (foxHResidueNum α μ x k) (-(k : ℂ)) ((σ : ℂ) + (R : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R,
          dslope (foxHResidueNum α μ x k) (-(k : ℂ)) ((c₂ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-R)..R,
          dslope (foxHResidueNum α μ x k) (-(k : ℂ)) ((c₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    let z : ℂ := (c₁ : ℂ) + (-R : ℝ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (R : ℝ) * Complex.I
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U_k := by
      rintro s ⟨hsre, _⟩
      have hzr : z.re = c₁ := by simp [z]
      have hwr : w.re = c₂ := by simp [w]
      rw [hzr, hwr, uIcc_of_le (by dsimp [c₁, c₂]; linarith)] at hsre
      exact ⟨by dsimp [c₁] at hsre; linarith [hsre.1], by dsimp [c₂] at hsre; linarith [hsre.2]⟩
    simpa [z, w, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (dslope (foxHResidueNum α μ x k) (-(k : ℂ))) z w (hQ_diff.mono hsub)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow_diff : Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hx0)
  have hΦ_int (c : ℝ) (hck : c ≠ -(k : ℝ))
      (hc_mem : c ∈ Ioo (-(k : ℝ) - 3 / 4) (-(k : ℝ) + 3 / 4)) :
      Complex.VerticalIntegrable (normFoxHKernel α μ) c :=
    verticalIntegrable_normFoxHKernel_of_ne hα0 hα1 μ c fun m hm ↦ by
      rcases eq_or_ne m k with rfl | hmk
      · exact hck hm
      · have hlt : m + 1 ≤ k ∨ k + 1 ≤ m := by omega
        rcases hlt with h | h
        · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
          linarith [hc_mem.2]
        · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
          linarith [hc_mem.1]
  have hΦ_1 : Complex.VerticalIntegrable (normFoxHKernel α μ) c₁ :=
    hΦ_int c₁ (by dsimp [c₁]; linarith) (by dsimp [c₁]; constructor <;> linarith)
  have hΦ_2 : Complex.VerticalIntegrable (normFoxHKernel α μ) c₂ :=
    hΦ_int c₂ (by dsimp [c₂]; linarith) (by dsimp [c₂]; constructor <;> linarith)
  have hV_split (c : ℝ) (hc : c ∈ Ioo (-(k : ℝ) - 3 / 4) (-(k : ℝ) + 3 / 4))
      (hck : c ≠ -(k : ℝ)) (R : ℝ) :
      (∫ t in (-R)..R, dslope (foxHResidueNum α μ x k) (-(k : ℂ))
          ((c : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in (-R)..R, normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) -
          r_k * (∫ t in (-R)..R, ((c : ℂ) + (t : ℂ) * Complex.I + (k : ℂ))⁻¹) := by
    have hs_mem (t : ℝ) : ((c : ℂ) + (t : ℂ) * Complex.I) ∈ U_k := by simpa [U_k] using hc
    have hs_ne (t : ℝ) : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ -(k : ℂ) := fun h ↦ by
      have hre : c = -(k : ℝ) := by simpa using congrArg Complex.re h
      exact hck hre
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) volume (-R) R := by
      have hne : ∀ m : ℕ, c ≠ -(m : ℝ) := fun m hm ↦ by
        rcases eq_or_ne m k with rfl | hmk
        · exact hck hm
        · have hlt : m + 1 ≤ k ∨ k + 1 ≤ m := by omega
          rcases hlt with h | h
          · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
            linarith [hc.2]
          · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
            linarith [hc.1]
      have harg : Continuous (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      exact ((continuous_normFoxHKernel_vertical α μ c hne).mul
        (hpow_diff.continuous.comp harg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ r_k * ((c : ℂ) + (t : ℂ) * Complex.I + (k : ℂ))⁻¹) volume (-R) R := by
      refine (continuousOn_of_forall_continuousAt fun t _ ↦ ContinuousAt.mul continuousAt_const
        (ContinuousAt.inv₀ (by fun_prop) fun h0 ↦ ?_)).intervalIntegrable
      have hre : c + (k : ℝ) = 0 := by simpa using congrArg Complex.re h0
      exact hck (by linarith)
    rw [intervalIntegral.integral_congr (fun t _ ↦ hQ_eq (hs_mem t) (hs_ne t)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hH_split (u : ℝ) (hu : u ≠ 0) :
      (∫ σ in c₁..c₂, dslope (foxHResidueNum α μ x k) (-(k : ℂ)) ((σ : ℂ) + (u : ℂ) * Complex.I)) =
        (∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (u : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I))) -
          r_k * (∫ σ in c₁..c₂, ((σ : ℂ) + (u : ℂ) * Complex.I + (k : ℂ))⁻¹) := by
    have hs_mem {σ : ℝ} (hσ : σ ∈ [[c₁, c₂]]) : ((σ : ℂ) + (u : ℂ) * Complex.I) ∈ U_k := by
      rw [uIcc_of_le (by dsimp [c₁, c₂]; linarith)] at hσ
      simpa [U_k] using ⟨by dsimp [c₁] at hσ; linarith [hσ.1], by dsimp [c₂] at hσ; linarith [hσ.2]⟩
    have hs_ne (σ : ℝ) : ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ -(k : ℂ) := fun h ↦ by
      have him : u = 0 := by simpa using congrArg Complex.im h
      exact hu him
    have hi1 : IntervalIntegrable
        (fun σ : ℝ ↦ normFoxHKernel α μ ((σ : ℂ) + (u : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I))) volume c₁ c₂ := by
      refine (continuousOn_of_forall_continuousAt fun σ _ ↦ ?_).intervalIntegrable
      have hG : ContinuousAt Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I) :=
        (Complex.differentiableAt_Gamma _ fun m hm ↦ by
          have him : u = 0 := by simpa using congrArg Complex.im hm
          exact hu him).continuousAt
      have hinv : ContinuousAt (fun s ↦ (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹)
          ((σ : ℂ) + (u : ℂ) * Complex.I) :=
        (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp
          (continuousAt_const.add (continuousAt_id.const_mul _))
      have hkern : ContinuousAt (normFoxHKernel α μ) ((σ : ℂ) + (u : ℂ) * Complex.I) := by
        have : normFoxHKernel α μ = fun s ↦
            Complex.Gamma s * (Complex.Gamma ((μ : ℂ) + (α : ℂ) * s))⁻¹ := by
          ext s; rw [normFoxHKernel_apply, div_eq_mul_inv]
        rw [this]; exact hG.mul hinv
      have harg : Continuous (fun σ : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
      exact (ContinuousAt.comp (g := normFoxHKernel α μ)
        (f := fun σ : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) hkern harg.continuousAt).mul
        (ContinuousAt.comp (g := fun s : ℂ ↦ (x : ℂ) ^ (-s))
          (f := fun σ : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I)
          hpow_diff.continuous.continuousAt harg.continuousAt)
    have hi2 : IntervalIntegrable
        (fun σ : ℝ ↦ r_k * ((σ : ℂ) + (u : ℂ) * Complex.I + (k : ℂ))⁻¹) volume c₁ c₂ := by
      refine (continuousOn_of_forall_continuousAt fun σ _ ↦ ContinuousAt.mul continuousAt_const
        (ContinuousAt.inv₀ (by fun_prop) fun h0 ↦ ?_)).intervalIntegrable
      have him : u = 0 := by simpa using congrArg Complex.im h0
      exact hu him
    rw [intervalIntegral.integral_congr (fun σ hσ ↦ hQ_eq (hs_mem hσ) (hs_ne σ)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hmain_eq (R : ℝ) (hR : 1 ≤ R) :
      Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₂ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) -
        Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I))) -
        2 * Real.pi * Complex.I * r_k =
        (∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (R : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (R : ℂ) * Complex.I))) -
        (∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (-R : ℝ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (-R : ℝ) * Complex.I))) := by
    have hrz := hrect_zero R
    rw [hH_split (-R) (by linarith), hH_split R (by linarith),
      hV_split c₂ (by dsimp [c₂]; constructor <;> linarith) (by dsimp [c₂]; linarith) R,
      hV_split c₁ (by dsimp [c₁]; constructor <;> linarith) (by dsimp [c₁]; linarith) R] at hrz
    have h2pi := integral_boundary_rect_add_nat_inv k (by linarith : 0 < R)
    linear_combination hrz + r_k * h2pi
  let η : ℝ := Real.pi * (1 - α) / 4
  have hη : 0 < η := by positivity [Real.pi_pos, sub_pos.mpr hα1]
  have hθ_lt : η < Real.pi * (1 - α) / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos (sub_pos.mpr hα1)]
  obtain ⟨M₀, _, hbd₀⟩ := exists_norm_normFoxHKernel_le_exp_of_one_le_abs hα0 hα1 μ c₁ c₂ η hθ_lt
  let Xmax : ℝ := max (x ^ (-c₁)) (x ^ (-c₂))
  have hhoriz_lim (s_fn : ℝ → ℝ) (hs_top : Tendsto (fun R : ℝ ↦ |s_fn R|) atTop atTop) :
      Tendsto (fun R : ℝ ↦ ∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (s_fn R : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have h0 :
        Tendsto (fun R : ℝ ↦ M₀ * Xmax * |c₂ - c₁| * Real.exp (-η * |s_fn R|)) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hη))).comp hs_top).const_mul (M₀ * Xmax * |c₂ - c₁|)
      simpa [mul_zero] using h1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hs_top.eventually_ge_atTop 1] with R hR1
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁) (b := c₂)
      (f := fun σ : ℝ ↦ normFoxHKernel α μ ((σ : ℂ) + (s_fn R : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I)))
      (C := M₀ * Xmax * Real.exp (-η * |s_fn R|)) fun σ hσ ↦ by
      have hσ' : σ ∈ Icc c₁ c₂ := by
        rw [uIoc_of_le (by dsimp [c₁, c₂]; linarith)] at hσ; exact Ioc_subset_Icc_self hσ
      have hx_bd : ‖(x : ℂ) ^ (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I))‖ ≤ Xmax := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        have hre : (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I)).re = -σ := by simp
        rw [hre]
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hσ'.1)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (neg_le_neg hσ'.2)).trans
            (le_max_right _ _)
      rw [norm_mul]
      calc ‖normFoxHKernel α μ ((σ : ℂ) + (s_fn R : ℂ) * Complex.I)‖ *
              ‖(x : ℂ) ^ (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I))‖
          ≤ (M₀ * Real.exp (-η * |s_fn R|)) * Xmax :=
            mul_le_mul (hbd₀ σ hσ' (s_fn R) hR1) hx_bd (norm_nonneg _) (by positivity)
        _ = M₀ * Xmax * Real.exp (-η * |s_fn R|) := by ring
    exact hbd_int.trans_eq (by ring)
  have hRHS_lim : Tendsto (fun R : ℝ ↦
      (∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (R : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (R : ℂ) * Complex.I))) -
        (∫ σ in c₁..c₂, normFoxHKernel α μ ((σ : ℂ) + (-R : ℝ) * Complex.I) *
          (x : ℂ) ^ (-((σ : ℂ) + (-R : ℝ) * Complex.I)))) atTop (𝓝 0) := by
    simpa [sub_self] using (hhoriz_lim id tendsto_abs_atTop_atTop).sub
      (hhoriz_lim (fun R ↦ -R)
        ((tendsto_abs_atTop_atTop.comp tendsto_id).congr fun R ↦ (abs_neg R).symm))
  have hLHS_lim : Tendsto (fun R : ℝ ↦
      Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₂ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) -
        Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I))) -
        2 * Real.pi * Complex.I * r_k) atTop
      (𝓝 (Complex.I * (2 * Real.pi * mellinInv c₂ (normFoxHKernel α μ) x) -
        Complex.I * (2 * Real.pi * mellinInv c₁ (normFoxHKernel α μ) x) -
        2 * Real.pi * Complex.I * r_k)) := by
    have hV_lim (c : ℝ) (hc : Complex.VerticalIntegrable (normFoxHKernel α μ) c) :
        Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) atTop
          (𝓝 (2 * Real.pi * mellinInv c (normFoxHKernel α μ) x)) := by
      have hm := (MeasureTheory.tendsto_intervalIntegral_mellinInv (c := c) hx hc).const_mul
        (2 * Real.pi : ℂ)
      refine hm.congr fun R ↦ ?_
      have hcomm : (∫ t in (-R)..R, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
            normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t in (-R)..R, normFoxHKernel α μ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [smul_eq_mul, mul_comm]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [Complex.real_smul, one_div]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, hcomm]
    exact (((hV_lim c₂ hΦ_2).const_mul Complex.I).sub
      ((hV_lim c₁ hΦ_1).const_mul Complex.I)).sub_const _
  have hRHS_lim' : Tendsto (fun R : ℝ ↦
      Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₂ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) -
        Complex.I * (∫ t in (-R)..R, normFoxHKernel α μ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I))) -
        2 * Real.pi * Complex.I * r_k) atTop (𝓝 0) :=
    hRHS_lim.congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hmain_eq R hR).symm)
  have heq0 := tendsto_nhds_unique hLHS_lim hRHS_lim'
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have heq1 : 2 * Real.pi * Complex.I *
      (mellinInv c₂ (normFoxHKernel α μ) x - mellinInv c₁ (normFoxHKernel α μ) x - r_k) = 0 := by
    linear_combination heq0
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq1).resolve_left h2piI)

private lemma mellinInv_normFoxHKernel_telescope {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ x : ℝ) (hx : 0 < x) (N : ℕ) :
    mellinInv (1 / 2) (normFoxHKernel α μ) x -
        mellinInv (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) x =
      ∑ k ∈ Finset.range (N + 1),
        (-x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * (k : ℂ) + (μ : ℂ))) := by
  induction N with
  | zero => simpa using mellinInv_normFoxHKernel_sub_step hα0 hα1 μ x hx 0
  | succ N ih =>
    have hstep := mellinInv_normFoxHKernel_sub_step hα0 hα1 μ x hx (N + 1)
    have heq : -((N + 1 : ℕ) : ℝ) + 1 / 2 = -(N : ℝ) - 1 / 2 := by push_cast; ring
    rw [heq] at hstep
    rw [Finset.sum_range_succ, ← ih, ← hstep]; ring

private lemma complex_sin_sub_nat_mul_pi (w : ℂ) (N : ℕ) :
    Complex.sin (w - (N : ℂ) * Real.pi) = (-1 : ℂ) ^ N * Complex.sin w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, Complex.sin_sub_pi, ih, pow_succ]
    ring

private lemma norm_Gamma_neg_nat_sub_half (N : ℕ) (t : ℝ) :
    ‖Complex.Gamma ((-(N : ℝ) - 1 / 2 : ℝ) + (t : ℂ) * Complex.I)‖ =
      Real.pi / (Real.cosh (Real.pi * t) *
        ‖Complex.Gamma (((N : ℝ) + 3 / 2 : ℝ) - (t : ℂ) * Complex.I)‖) := by
  let s : ℂ := ((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs1 : 1 - s = (((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have h1_re : 0 < (1 - s).re := by
    rw [hs1]
    have : ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I).re = (N : ℝ) + 3 / 2 := by simp
    rw [this]; positivity
  have hGs1 : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1_re
  have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * s)‖ = Real.cosh (Real.pi * t) := by
    have hs0 : (Real.pi : ℂ) * s =
        ((Real.pi * t : ℝ) * Complex.I - (Real.pi / 2 : ℂ)) - (N : ℂ) * Real.pi := by
      dsimp [s]; push_cast; ring
    rw [hs0, complex_sin_sub_nat_mul_pi, Complex.sin_sub_pi_div_two, norm_mul, norm_neg, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      Complex.norm_of_nonneg (Real.cosh_pos _).le]
  have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hsin_norm; linarith
  have hG_eq : Complex.Gamma s =
      Real.pi / (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma (1 - s)) := by
    rw [eq_div_iff (mul_ne_zero hsin_ne hGs1), mul_left_comm, mul_comm (Complex.Gamma s),
      mul_comm (Complex.Gamma (1 - s)), hrefl, mul_div_cancel₀ _ hsin_ne]
  rw [show ((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = s from rfl, hG_eq, norm_div,
    norm_mul, hsin_norm, Complex.norm_of_nonneg Real.pi_pos.le, hs1]

private lemma norm_sin_pi_mul_le_exp (z : ℂ) :
    ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-((Real.pi : ℂ) * z) * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre : (-((Real.pi : ℂ) * z) * Complex.I).re = Real.pi * z.im := by simp
    rw [hre]; exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
  have h2 : ‖Complex.exp (((Real.pi : ℂ) * z) * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre : (((Real.pi : ℂ) * z) * Complex.I).re = -(Real.pi * z.im) := by simp
    rw [hre, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
  linarith [norm_sub_le (Complex.exp (-((Real.pi : ℂ) * z) * Complex.I))
    (Complex.exp (((Real.pi : ℂ) * z) * Complex.I))]

private lemma norm_inv_Gamma_le_exp_mul_norm_Gamma_one_sub {w : ℂ} (hw : 0 < (1 - w).re) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ Real.exp (Real.pi * |w.im|) / Real.pi * ‖Complex.Gamma (1 - w)‖ := by
  by_cases hGw : Complex.Gamma w = 0
  · rw [hGw, inv_zero, norm_zero]; positivity
  · have hG1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
    have hrefl := Complex.Gamma_mul_Gamma_one_sub w
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hrefl; exact mul_ne_zero hGw hG1 hrefl
    have hinv : (Complex.Gamma w)⁻¹ =
        Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ) * Complex.Gamma (1 - w) := by
      rw [eq_div_iff hsin] at hrefl; field_simp [hGw, hpi]; linear_combination -hrefl
    rw [hinv, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_sin_pi_mul_le_exp w) Real.pi_pos.le) (norm_nonneg _)

private lemma log_norm_Gamma_div_Gamma_le_of_re_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hrel : A₁ ≤ α * A₂) (t : ℝ) :
    Real.log (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
        ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖) ≤
      (A₁ - 1 / 2) * Real.log (A₂ * √(1 + (t / A₂) ^ 2)) -
        (A₂ - 1 / 2) * Real.log (A₂ * √(1 + (t / A₂) ^ 2)) +
      (A₁ - 1 / 2) * Real.log α +
      (A₂ - A₁) + (Real.pi / 2) * (1 - α) * |t| + 4 := by
  let u : ℂ := (A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I
  let v : ℂ := (A₂ : ℂ) - (t : ℂ) * Complex.I
  have hu_pos : 0 < u.re := by simp [u]; linarith
  have hv_pos : 0 < v.re := by simp [v]; linarith
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_pos
  have hGu_pos : 0 < ‖Complex.Gamma u‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hu_pos)
  have hGv_pos : 0 < ‖Complex.Gamma v‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hv_pos)
  have harg_u : |u.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_pos)]
  have harg_v : |v.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv_pos)]
  have hstu := (abs_lt.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2)
    (by positivity) harg_u hu_ne)).2
  have hstv := (abs_lt.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := Real.pi / 2)
    (by positivity) harg_v hv_ne)).1
  have hsin_sq : 12 * Real.sin (Real.pi / 2 / 2) ^ 2 = 6 := by
    rw [show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsin_sq] at hstu hstv
  have hnorm_u1 : 1 ≤ ‖u‖ := hA₁.trans (by simpa [u] using Complex.re_le_norm u)
  have hnorm_v1 : 1 ≤ ‖v‖ := hA₂.trans (by simpa [v] using Complex.re_le_norm v)
  have herru : 1 / (6 * ‖u‖) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have herrv : 1 / (6 * ‖v‖) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hv_norm_eq : ‖v‖ = A₂ * √(1 + (t / A₂) ^ 2) := by
    have hv_sq : ‖v‖ ^ 2 = (A₂ * √(1 + (t / A₂) ^ 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : v.re = A₂ := by simp [v]
      have him : v.im = -t := by simp [v]
      rw [hre, him, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [show A₂ ≠ 0 by linarith]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hv_sq
  have hu_norm_le : ‖u‖ ≤ α * ‖v‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (α * ‖v‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hure : u.re = A₁ := by simp [u]
      have huim : u.im = -(α * t) := by simp [u]
      have hvre : v.re = A₂ := by simp [v]
      have hvim : v.im = -t := by simp [v]
      rw [hure, huim, hvre, hvim]; nlinarith [sq_nonneg t]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hre_u : u.re = A₁ := by simp [u]
  have hre_v : v.re = A₂ := by simp [v]
  have hlog_u_mul : (A₁ - 1 / 2) * Real.log ‖u‖ ≤
      (A₁ - 1 / 2) * Real.log (A₂ * √(1 + (t / A₂) ^ 2)) + (A₁ - 1 / 2) * Real.log α := by
    have h1 : (A₁ - 1 / 2) * Real.log ‖u‖ ≤ (A₁ - 1 / 2) * Real.log (α * ‖v‖) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr hu_ne) hu_norm_le)
        (by linarith)
    rw [Real.log_mul hα0.ne' (norm_pos_iff.mpr hv_ne).ne', hv_norm_eq] at h1
    linarith
  have hang_diff : -u.im * u.arg + v.im * v.arg ≤ (Real.pi / 2) * (1 - α) * |t| := by
    have hu_im : u.im = -(α * t) := by simp [u]
    have hv_im : v.im = -t := by simp [v]
    rw [arg_eq_arctan_of_re_pos hu_pos, arg_eq_arctan_of_re_pos hv_pos, hu_im, hv_im, hre_u, hre_v]
    have hs1 : -(-(α * t)) * Real.arctan (-(α * t) / A₁) =
        -(α * (|t| * Real.arctan (α * |t| / A₁))) := by
      rw [neg_neg, neg_div, Real.arctan_neg, mul_neg, im_mul_arctan_div_eq_abs A₁ (α * t),
        abs_mul, abs_of_pos hα0, mul_assoc]
    have hs2 : (-t) * Real.arctan ((-t) / A₂) = |t| * Real.arctan (|t| / A₂) := by
      have h := im_mul_arctan_div_eq_abs A₂ (-t); rw [abs_neg] at h; exact h
    rw [hs1, hs2]
    have harctan_le : Real.arctan (|t| / A₂) ≤ Real.arctan (α * |t| / A₁) := by
      refine Real.arctan_le_arctan_iff.mpr ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [abs_nonneg t]
    have h_u_bd : Real.arctan (α * |t| / A₁) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    calc -(α * (|t| * Real.arctan (α * |t| / A₁))) + |t| * Real.arctan (|t| / A₂)
        ≤ -(α * (|t| * Real.arctan (α * |t| / A₁))) + |t| * Real.arctan (α * |t| / A₁) := by
          gcongr
      _ = (1 - α) * |t| * Real.arctan (α * |t| / A₁) := by ring
      _ ≤ (1 - α) * |t| * (Real.pi / 2) := by gcongr
      _ = (Real.pi / 2) * (1 - α) * |t| := by ring
  rw [Real.log_div hGu_pos.ne' hGv_pos.ne']
  rw [hre_u] at hstu; rw [hre_v] at hstv
  rw [hv_norm_eq] at hstv
  have hstu' : Real.log ‖Complex.Gamma u‖ ≤
      (A₁ - 1 / 2) * Real.log ‖u‖ - u.im * u.arg - A₁ + Real.log (2 * Real.pi) / 2 + 2 := by
    linarith
  have hstv' : (A₂ - 1 / 2) * Real.log (A₂ * √(1 + (t / A₂) ^ 2)) - v.im * v.arg - A₂ +
      Real.log (2 * Real.pi) / 2 - 2 ≤ Real.log ‖Complex.Gamma v‖ := by
    have h1 := herrv; rw [hv_norm_eq] at h1; linarith
  linarith

private lemma prod_add_nat_norm_le {M : ℕ} {A₂ : ℝ} (hA₂ : 1 ≤ A₂) (hMA₂ : (M : ℝ) ≤ A₂) (t : ℝ) :
    ∏ j ∈ Finset.range M, ‖((A₂ - (M : ℝ) : ℝ) : ℂ) + (j : ℂ) - (t : ℂ) * Complex.I‖ ≤
      (A₂ * √(1 + (t / A₂) ^ 2)) ^ M := by
  have hcard : (A₂ * √(1 + (t / A₂) ^ 2)) ^ M =
      ∏ _j ∈ Finset.range M, (A₂ * √(1 + (t / A₂) ^ 2)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hcard]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
  have hj_lt : (j : ℝ) < (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsq : ‖((A₂ - (M : ℝ) : ℝ) : ℂ) + (j : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 ≤
      (A₂ * √(1 + (t / A₂) ^ 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
    have hre :
        (((A₂ - (M : ℝ) : ℝ) : ℂ) + (j : ℂ) - (t : ℂ) * Complex.I).re = A₂ - M + j := by simp
    have him : (((A₂ - (M : ℝ) : ℝ) : ℂ) + (j : ℂ) - (t : ℂ) * Complex.I).im = -t := by simp
    rw [hre, him]
    have h_abs_re : (A₂ - M + j) ^ 2 ≤ A₂ ^ 2 := by nlinarith
    have h_rhs : A₂ ^ 2 * (1 + (t / A₂) ^ 2) = A₂ ^ 2 + t ^ 2 := by
      field_simp [show A₂ ≠ 0 by linarith]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma tendsto_mellinInv_normFoxHKernel_neg_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ mellinInv (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) x) atTop (𝓝 0) := by
  let M : ℕ := ⌈(|μ| + 2) / α⌉₊ + 2
  have hαM : |μ| + 2 ≤ α * (M : ℝ) := by
    have h1 : (|μ| + 2) / α ≤ (M : ℝ) := (Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith)
    rw [mul_comm]; exact (div_le_iff₀ hα0).mp h1
  let N₀ : ℕ := ⌈(|μ| + 1) / α⌉₊ + 1
  have hN₀_bd (N : ℕ) (hN : N₀ ≤ N) : 1 ≤ α * ((N : ℝ) + 1 / 2) + (1 - μ) := by
    have h1 : (|μ| + 1) / α ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(|μ| + 1) / α⌉₊ ≤ N))
    have h2 : |μ| + 1 ≤ α * (N : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hα0).mp h1
    linarith [le_abs_self μ, neg_le_abs μ, hα0]
  let η : ℝ := Real.pi * (1 - α) / 2
  have hη : 0 < η := by positivity [Real.pi_pos, sub_pos.mpr hα1]
  have hint_exp := integrable_exp_neg_mul_abs_foxH hη
  let I₀ : ℝ := ∫ t : ℝ, Real.exp (-η * |t|)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let Nlin_fn (N : ℕ) : ℝ := (|μ| + (M : ℝ) + 4) +
    (1 - α) * ((N : ℝ) + 1 / 2) * (1 - Real.log ((N : ℝ) + 3 / 2 + (M : ℝ))) +
    (|μ| + 1) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ))
  let E_N (N : ℕ) : ℝ :=
    (2 * Real.pi)⁻¹ * (x ^ ((N : ℝ) + 1 / 2)) * 2 * Real.exp (Nlin_fn N) * I₀
  have hN_bound : ∀ᶠ N : ℕ in atTop,
      ‖mellinInv (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) x‖ ≤ E_N N := by
    filter_upwards [eventually_ge_atTop N₀,
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop'
        (sub_pos.mpr hα1)).eventually_gt_atTop ((M : ℝ) + 2)] with N hN hNM
    let A₁ : ℝ := α * ((N : ℝ) + 1 / 2) + (1 - μ)
    let A₂ : ℝ := (N : ℝ) + 3 / 2 + (M : ℝ)
    have hA₁ : 1 ≤ A₁ := hN₀_bd N hN
    have hA₂ : 1 ≤ A₂ := by dsimp [A₂]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hrel : A₁ ≤ α * A₂ := by dsimp [A₁, A₂]; linarith [neg_le_abs μ, le_abs_self μ]
    have hpt (t : ℝ) :
        ‖normFoxHKernel α μ (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2 * Real.exp (Nlin_fn N) * Real.exp (-η * |t|) := by
      let s : ℂ := ((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      let w : ℂ := (μ : ℂ) + (α : ℂ) * s
      have hw_1 : 1 - w = (A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I := by
        dsimp [w, s, A₁]; push_cast; ring
      have hw_re : 0 < (1 - w).re := by rw [hw_1]; simp; linarith
      have hw_im : |w.im| = α * |t| := by dsimp [w, s]; simp [abs_mul, abs_of_pos hα0]
      have hG_s := norm_Gamma_neg_nat_sub_half N t
      have hG_w' := norm_inv_Gamma_le_exp_mul_norm_Gamma_one_sub hw_re
      rw [hw_1, hw_im] at hG_w'
      have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
        rw [Real.cosh_eq]
        rcases le_or_gt 0 t with ht | ht
        · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
        · rw [abs_of_neg ht, mul_neg]; linarith [Real.exp_pos (Real.pi * t)]
      have hshift_N :
          Complex.Gamma (((N : ℝ) + 3 / 2 + (M : ℝ) : ℝ) - (t : ℂ) * Complex.I) =
            (∏ j ∈ Finset.range M,
              ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I + (j : ℂ))) *
              Complex.Gamma (((N : ℝ) + 3 / 2 : ℝ) - (t : ℂ) * Complex.I) := by
        rw [show (((N : ℝ) + 3 / 2 + (M : ℝ) : ℝ) : ℂ) - (t : ℂ) * Complex.I =
            ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) + (M : ℂ) by push_cast; ring]
        refine gamma_add_nat_eq_prod_mul _ M fun j _ h0 ↦ ?_
        have := congrArg Complex.re h0; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
      have hprod_le := prod_add_nat_norm_le (M := M) hA₂
        (by dsimp [A₂]; linarith [Nat.cast_nonneg (α := ℝ) N]) t
      have heq_prod :
          (∏ j ∈ Finset.range M, ‖(((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I + (j : ℂ)‖) =
          ∏ j ∈ Finset.range M, ‖((A₂ - (M : ℝ) : ℝ) : ℂ) + (j : ℂ) - (t : ℂ) * Complex.I‖ := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; dsimp [A₂]; push_cast; ring
      have hG_denom_le :
          ‖Complex.Gamma (((N : ℝ) + 3 / 2 + (M : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ ≤
            (A₂ * √(1 + (t / A₂) ^ 2)) ^ M *
              ‖Complex.Gamma (((N : ℝ) + 3 / 2 : ℝ) - (t : ℂ) * Complex.I)‖ := by
        rw [hshift_N, norm_mul, Complex.norm_prod, heq_prod]
        exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hGu_pos : 0 < ‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      have hGv_pos : 0 < ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      have hGv0_pos : 0 < ‖Complex.Gamma (((N : ℝ) + 3 / 2 : ℝ) - (t : ℂ) * Complex.I)‖ := by
        refine norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ?_)
        have hre : ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I).re = (N : ℝ) + 3 / 2 := by
          simp
        rw [hre]; positivity
      let Rnorm : ℝ := A₂ * √(1 + (t / A₂) ^ 2)
      have hRnorm_ge : A₂ ≤ Rnorm := le_mul_of_one_le_right (by linarith)
        (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (t / A₂)]))
      have hRnorm_pos : 0 < Rnorm := lt_of_lt_of_le (by linarith) hRnorm_ge
      have hkern_step :
          ‖normFoxHKernel α μ s‖ ≤
            2 * Real.exp (-(Real.pi * (1 - α) * |t|)) *
              (Rnorm ^ M * (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
                ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖)) := by
        rw [normFoxHKernel_apply, div_eq_mul_inv, norm_mul]
        have h1 : ‖Complex.Gamma s‖ ≤ 2 * Real.pi / Real.exp (Real.pi * |t|) *
            (Rnorm ^ M / ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖) := by
          rw [show s = ((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I from rfl, hG_s,
            div_le_iff₀ (mul_pos (Real.cosh_pos _) hGv0_pos)]
          have h_left : Real.pi ≤ 2 * Real.pi / Real.exp (Real.pi * |t|) *
              Real.cosh (Real.pi * t) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]; nlinarith [Real.pi_pos, hcosh]
          calc Real.pi ≤ 2 * Real.pi / Real.exp (Real.pi * |t|) * Real.cosh (Real.pi * t) := h_left
            _ = (2 * Real.pi / Real.exp (Real.pi * |t|) * Real.cosh (Real.pi * t)) * 1 :=
                (mul_one _).symm
            _ ≤ (2 * Real.pi / Real.exp (Real.pi * |t|) * Real.cosh (Real.pi * t)) *
                  ((Rnorm ^ M * ‖Complex.Gamma (((N : ℝ) + 3 / 2 : ℝ) - (t : ℂ) * Complex.I)‖) /
                    ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖) := by
                refine mul_le_mul_of_nonneg_left ((one_le_div hGv_pos).mpr hG_denom_le)
                  (by positivity)
            _ = _ := by field_simp [hGv_pos.ne']
        calc ‖Complex.Gamma s‖ * ‖(Complex.Gamma w)⁻¹‖
            ≤ (2 * Real.pi / Real.exp (Real.pi * |t|) *
                (Rnorm ^ M / ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖)) *
                (Real.exp (Real.pi * (α * |t|)) / Real.pi *
                ‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖) :=
              mul_le_mul h1 hG_w' (norm_nonneg _) (by positivity)
          _ = 2 * (Real.exp (Real.pi * (α * |t|)) / Real.exp (Real.pi * |t|)) *
                (Rnorm ^ M * (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
                  ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖)) := by
              field_simp [Real.pi_pos.ne']
          _ = 2 * Real.exp (-(Real.pi * (1 - α) * |t|)) *
                (Rnorm ^ M * (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
                  ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖)) := by
              rw [← Real.exp_sub]; congr 3; ring
      have hst_div := log_norm_Gamma_div_Gamma_le_of_re_le hα0 hα1 hA₁ hA₂ hrel t
      have hlogR_pos : 0 ≤ Real.log Rnorm := Real.log_nonneg (hA₂.trans hRnorm_ge)
      have hA₂_le_R : Real.log A₂ ≤ Real.log Rnorm := Real.log_le_log (by linarith) hRnorm_ge
      have hlog_alpha_bd : (A₁ - 1 / 2) * Real.log α ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos hα0.le hα1.le)
      have h_Rnorm_exp : Rnorm ^ M *
          (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
            ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖) ≤
          Real.exp ((Real.pi / 2) * (1 - α) * |t| + Nlin_fn N) := by
        have hpos : 0 < Rnorm ^ M *
            (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
              ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖) :=
          mul_pos (pow_pos hRnorm_pos M) (div_pos hGu_pos hGv_pos)
        rw [← Real.exp_log hpos,
          Real.log_mul (pow_pos hRnorm_pos M).ne' (div_pos hGu_pos hGv_pos).ne', Real.log_pow]
        apply Real.exp_le_exp.mpr
        have h2 : A₁ - A₂ + (M : ℝ) = -((1 - α) * ((N : ℝ) + 1 / 2) + μ) := by
          dsimp [A₁, A₂]; ring
        have h3 : (A₁ - A₂ + (M : ℝ)) ≤ -((1 - α) * ((N : ℝ) + 1 / 2) - (|μ| + 1)) := by
          rw [h2]; linarith [neg_le_abs μ, le_abs_self μ]
        have h4 : -((1 - α) * ((N : ℝ) + 1 / 2) - (|μ| + 1)) ≤ 0 := by
          have hμM : |μ| + 2 ≤ (M : ℝ) := hαM.trans (mul_le_of_le_one_left (by positivity) hα1.le)
          linarith [hα1, (hNM : (M : ℝ) + 2 < (1 - α) * (N : ℝ))]
        have h5 : (A₁ - A₂ + (M : ℝ)) * Real.log Rnorm ≤
            -((1 - α) * ((N : ℝ) + 1 / 2) - (|μ| + 1)) * Real.log A₂ :=
          (mul_le_mul_of_nonneg_right h3 hlogR_pos).trans (mul_le_mul_of_nonpos_left hA₂_le_R h4)
        have h6 : A₂ - A₁ ≤ (1 - α) * ((N : ℝ) + 1 / 2) + (|μ| + (M : ℝ)) := by
          dsimp [A₁, A₂]; linarith [le_abs_self μ, neg_le_abs μ]
        dsimp only [Nlin_fn]
        linarith
      refine hkern_step.trans ?_
      calc 2 * Real.exp (-(Real.pi * (1 - α) * |t|)) *
              (Rnorm ^ M * (‖Complex.Gamma ((A₁ : ℂ) - ((α * t : ℝ) : ℂ) * Complex.I)‖ /
                ‖Complex.Gamma ((A₂ : ℂ) - (t : ℂ) * Complex.I)‖))
          ≤ 2 * Real.exp (-(Real.pi * (1 - α) * |t|)) *
              Real.exp ((Real.pi / 2) * (1 - α) * |t| + Nlin_fn N) := by gcongr
        _ = 2 * Real.exp (Nlin_fn N) * Real.exp (-η * |t|) := by
            rw [mul_assoc, ← Real.exp_add, mul_assoc 2, ← Real.exp_add]; congr 2; dsimp [η]; ring
    have hnorm_le := MeasureTheory.norm_mellinInv_le (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) hx
    have hcont := continuous_normFoxHKernel_vertical α μ (-(N : ℝ) - 1 / 2) fun m hm ↦ by
      have h1 : ((2 * N + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 2 * N + 1 = 2 * m := Nat.cast_injective h1
      omega
    have hint_le : (∫ t : ℝ,
        ‖normFoxHKernel α μ (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        2 * Real.exp (Nlin_fn N) * I₀ := by
      have hint_lhs : Integrable (fun t : ℝ ↦
          ‖normFoxHKernel α μ (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) volume :=
        (hint_exp.const_mul (2 * Real.exp (Nlin_fn N))).mono' hcont.norm.aestronglyMeasurable
          (.of_forall fun t ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpt t)
      calc (∫ t : ℝ, ‖normFoxHKernel α μ (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ ∫ t : ℝ, 2 * Real.exp (Nlin_fn N) * Real.exp (-η * |t|) :=
            MeasureTheory.integral_mono hint_lhs (hint_exp.const_mul _) hpt
        _ = 2 * Real.exp (Nlin_fn N) * I₀ := MeasureTheory.integral_const_mul _ _
    have hx_eq : x ^ (-(-(N : ℝ) - 1 / 2)) = x ^ ((N : ℝ) + 1 / 2) := by congr 1; ring
    rw [hx_eq] at hnorm_le
    refine hnorm_le.trans ?_
    calc (2 * Real.pi)⁻¹ * x ^ ((N : ℝ) + 1 / 2) *
            ∫ t : ℝ, ‖normFoxHKernel α μ (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * x ^ ((N : ℝ) + 1 / 2) * (2 * Real.exp (Nlin_fn N) * I₀) := by gcongr
      _ = E_N N := by dsimp only [E_N]; ring
  have hE_lim : Tendsto E_N atTop (𝓝 0) := by
    let C₀ : ℝ := |Real.log x| + 2 + (|μ| + 1)
    let C_rem : ℝ := (|μ| + (M : ℝ) + 5) + |Real.log x| / 2 + (|μ| + 1) * ((M : ℝ) + 1 / 2)
    have hlog_A₂ : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3 / 2 + (M : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    have hcoeff_atTop :
        Tendsto (fun N : ℕ ↦ (1 - α) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) - C₀) atTop atTop :=
      (hlog_A₂.const_mul_atTop (sub_pos.mpr hα1)).atTop_add tendsto_const_nhds
    have hneg_ev : ∀ᶠ N : ℕ in atTop,
        ((N : ℝ) + 1 / 2) * Real.log x + Nlin_fn N ≤ -(N : ℝ) + C_rem := by
      filter_upwards [hcoeff_atTop.eventually_ge_atTop 1,
        hlog_A₂.eventually_ge_atTop 1] with N hC hL1
      have hlogx_le : ((N : ℝ) + 1 / 2) * Real.log x ≤
          (N : ℝ) * |Real.log x| + |Real.log x| / 2 := by
        have := le_abs_self (Real.log x); nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hlog_le : Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) ≤ (N : ℝ) + (M : ℝ) + 1 / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) + 3 / 2 + (M : ℝ))
        linarith
      have hμ_le : (|μ| + 1) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) ≤
          (|μ| + 1) * (N : ℝ) + (|μ| + 1) * ((M : ℝ) + 1 / 2) := by
        have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ |μ| + 1); linarith
      have h1_α : (1 - α) * ((N : ℝ) + 1 / 2) * (1 - Real.log ((N : ℝ) + 3 / 2 + (M : ℝ))) ≤
          (1 - α) * (N : ℝ) - (1 - α) * (N : ℝ) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) +
            (1 - α) / 2 := by
        have h1 : 1 - Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) ≤ 0 := by linarith
        nlinarith [sub_pos.mpr hα1, Nat.cast_nonneg (α := ℝ) N]
      have hmain : (N : ℝ) * |Real.log x| + (1 - α) * (N : ℝ) + (|μ| + 1) * (N : ℝ) -
          (1 - α) * (N : ℝ) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) ≤ -(N : ℝ) := by
        have h_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        have hC' : C₀ + 1 ≤ (1 - α) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) := by linarith
        have hm := mul_le_mul_of_nonneg_left hC' h_nonneg
        have hm' : (N : ℝ) * |Real.log x| + 2 * (N : ℝ) + (|μ| + 1) * (N : ℝ) + (N : ℝ) ≤
            (1 - α) * (N : ℝ) * Real.log ((N : ℝ) + 3 / 2 + (M : ℝ)) := by
          dsimp only [C₀] at hm; linarith
        have h1_neg : (1 - α) * (N : ℝ) ≤ 1 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) h_nonneg
        linarith
      dsimp only [Nlin_fn, C_rem]
      linarith [hα0]
    have hE_le : ∀ᶠ N : ℕ in atTop,
        E_N N ≤ ((2 * Real.pi)⁻¹ * 2 * Real.exp C_rem * I₀) * Real.exp (-(N : ℝ)) := by
      filter_upwards [hneg_ev] with N hN
      dsimp only [E_N]; rw [Real.rpow_def_of_pos hx]
      have hexp_eq : Real.exp (Real.log x * ((N : ℝ) + 1 / 2)) * Real.exp (Nlin_fn N) =
          Real.exp (((N : ℝ) + 1 / 2) * Real.log x + Nlin_fn N) := by
        rw [← Real.exp_add, mul_comm (Real.log x)]
      calc (2 * Real.pi)⁻¹ * Real.exp (Real.log x * ((N : ℝ) + 1 / 2)) * 2 *
              Real.exp (Nlin_fn N) * I₀
          = (2 * Real.pi)⁻¹ * 2 *
              (Real.exp (Real.log x * ((N : ℝ) + 1 / 2)) * Real.exp (Nlin_fn N)) * I₀ := by ring
        _ = (2 * Real.pi)⁻¹ * 2 * Real.exp (((N : ℝ) + 1 / 2) * Real.log x + Nlin_fn N) * I₀ := by
            rw [hexp_eq]
        _ ≤ (2 * Real.pi)⁻¹ * 2 * Real.exp (-(N : ℝ) + C_rem) * I₀ := by gcongr
        _ = ((2 * Real.pi)⁻¹ * 2 * Real.exp C_rem * I₀) * Real.exp (-(N : ℝ)) := by
            rw [Real.exp_add]; ring
    have h_exp_neg : Tendsto (fun N : ℕ ↦ ((2 * Real.pi)⁻¹ * 2 * Real.exp C_rem * I₀) *
        Real.exp (-(N : ℝ))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul
        ((2 * Real.pi)⁻¹ * 2 * Real.exp C_rem * I₀)
      simpa using h1
    have hE_nn : ∀ N : ℕ, 0 ≤ E_N N := fun N ↦ by
      dsimp only [E_N]; positivity [Real.pi_pos, Real.rpow_pos_of_pos hx ((N : ℝ) + 1 / 2)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_neg
      (.of_forall hE_nn) hE_le
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_lim
      (.of_forall fun _ ↦ norm_nonneg _) hN_bound)

private lemma mellinInv_normFoxHKernel_eq_wright {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ x : ℝ) (hx : 0 < x) :
    mellinInv (1 / 2) (normFoxHKernel α μ) x = (Real.wright (-α) μ (-x) : ℂ) := by
  have hlam : -1 < -α := by linarith
  have hhasSum := (Complex.hasSum_wright hlam (μ : ℂ) (-x : ℂ)).tendsto_sum_nat
  have htel : Tendsto (fun N : ℕ ↦
      mellinInv (1 / 2) (normFoxHKernel α μ) x -
        mellinInv (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) x) atTop
      (𝓝 (mellinInv (1 / 2) (normFoxHKernel α μ) x - 0)) :=
    tendsto_const_nhds.sub (tendsto_mellinInv_normFoxHKernel_neg_atTop hα0 hα1 μ x hx)
  rw [sub_zero] at htel
  have hfun_eq : (fun N : ℕ ↦
      mellinInv (1 / 2) (normFoxHKernel α μ) x -
        mellinInv (-(N : ℝ) - 1 / 2) (normFoxHKernel α μ) x) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        (-x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((-α : ℂ) * k + (μ : ℂ))) := by
    ext N
    rw [mellinInv_normFoxHKernel_telescope hα0 hα1 μ x hx N]
  rw [hfun_eq] at htel
  have heq : mellinInv (1 / 2) (normFoxHKernel α μ) x = Complex.wright (-α) (μ : ℂ) (-x : ℂ) :=
    tendsto_nhds_unique htel
      (by simpa [Function.comp_def] using hhasSum.comp (tendsto_add_atTop_nat 1))
  rw [heq, ← Complex.ofReal_neg, ← Complex.ofReal_wright]

namespace Real

/-- **Simple-pole residue series representation** of `Real.foxH1110`: for $0 < A_1 < B_1$ and
$x > 0$,
$$H_{1,1}^{1,0}\!\left(x \,\middle|\, \genfrac{}{}{0pt}{}{(a_1, A_1)}{(b_1, B_1)}\right)
  = B_1^{-1} x^{b_1 / B_1}
    W_{-A_1 / B_1,\, a_1 - A_1 b_1 / B_1}\!\bigl(-x^{1 / B_1}\bigr).$$ -/
theorem foxH1110_eq_wright {a₁ A₁ b₁ B₁ x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) (hx : 0 < x) :
    foxH1110 a₁ A₁ b₁ B₁ x =
      B₁⁻¹ * x ^ (b₁ / B₁) *
        Real.wright (-A₁ / B₁) (a₁ - A₁ * b₁ / B₁) (-x ^ B₁⁻¹) := by
  have hB₁ : 0 < B₁ := hA₁.trans hAB
  let α : ℝ := A₁ / B₁
  let μ : ℝ := a₁ - A₁ * b₁ / B₁
  have hα0 : 0 < α := div_pos hA₁ hB₁
  have hα1 : α < 1 := (div_lt_one hB₁).mpr hAB
  have hc : -b₁ / B₁ < (1 / 2 - b₁) / B₁ :=
    div_lt_div_of_pos_right (by linarith) hB₁
  have heq_mellin := foxH1110_eq_mellinInv (a₁ := a₁) hA₁ hAB hc hx
  have hnorm := Complex.mellinInv_foxHKernel_eq_norm a₁ A₁ b₁ hB₁ ((1 / 2 - b₁) / B₁) hx
  rw [show b₁ + B₁ * ((1 / 2 - b₁) / B₁) = 1 / 2 by field_simp [hB₁.ne']; ring] at hnorm
  have hwright := mellinInv_normFoxHKernel_eq_wright hα0 hα1 μ (x ^ B₁⁻¹)
    (Real.rpow_pos_of_pos hx B₁⁻¹)
  have heq_c : (foxH1110 a₁ A₁ b₁ B₁ x : ℂ) =
      ((B₁⁻¹ * x ^ (b₁ / B₁) * Real.wright (-α) μ (-x ^ B₁⁻¹) : ℝ) : ℂ) := by
    rw [heq_mellin, hnorm, Complex.ofReal_mul (B₁⁻¹ * x ^ (b₁ / B₁))]
    have h1 : mellinInv (1 / 2) (Complex.foxHKernel (a₁ - A₁ * b₁ / B₁) (A₁ / B₁) 0 1)
        (x ^ B₁⁻¹) = (Real.wright (-α) μ (-x ^ B₁⁻¹) : ℂ) := by
      simpa [α, μ, normFoxHKernel_def] using hwright
    rw [h1]
  simpa [α, μ, neg_div] using Complex.ofReal_injective heq_c

/-- Series form of `Real.foxH1110` for $0 < A_1 < B_1$ and $x > 0$:
$H_{1,1}^{1,0}(x) = B_1^{-1} x^{b_1 / B_1} \sum_{l=0}^\infty \frac{(-1)^l x^{l / B_1}}{l!\,
\Gamma(a_1 - A_1 (b_1 + l) / B_1)}$. -/
theorem foxH1110_eq_tsum {a₁ A₁ b₁ B₁ x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁) (hx : 0 < x) :
    foxH1110 a₁ A₁ b₁ B₁ x =
      B₁⁻¹ * x ^ (b₁ / B₁) *
        ∑' l : ℕ, (-1 : ℝ) ^ l * x ^ ((l : ℝ) / B₁) /
          ((l.factorial : ℝ) * Real.Gamma (a₁ - A₁ * (b₁ + l) / B₁)) := by
  rw [foxH1110_eq_wright hA₁ hAB hx, Real.wright_def]
  congr 2; ext l
  have h1 : (-x ^ B₁⁻¹) ^ l = (-1 : ℝ) ^ l * x ^ ((l : ℝ) / B₁) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Real.rpow_mul_natCast hx.le,
      show B₁⁻¹ * (l : ℕ) = (l : ℝ) / B₁ by ring]
  have h2 : (-A₁ / B₁) * (l : ℝ) + (a₁ - A₁ * b₁ / B₁) = a₁ - A₁ * (b₁ + l) / B₁ := by ring
  rw [h1, h2]

/-- Unit-lower specialization ($B_1 = 1$) used in gamma multiplicative self-decomposition:
for $0 < \alpha < 1$, $r \in \mathbb{R}$, and $x > 0$,
$H_{1,1}^{1,0}(x \mid (r - \alpha, \alpha); (r - 1, 1)) = x^{r - 1} W_{-\alpha, r(1 - \alpha)}(-x)$.
-/
theorem foxH1110_unit_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r x : ℝ) (hx : 0 < x) :
    foxH1110 (r - α) α (r - 1) 1 x = x ^ (r - 1) * Real.wright (-α) (r * (1 - α)) (-x) := by
  rw [foxH1110_eq_wright hα0 hα1 hx]
  simp only [inv_one, one_mul, div_one, Real.rpow_one]
  congr 1; ring_nf

/-- Generalized-gamma specialization ($A_1 = \alpha / b$, $B_1 = 1 / b$): for $0 < \alpha < 1$,
$b > 0$, $a \in \mathbb{R}$, and $x > 0$,
$H_{1,1}^{1,0}(x \mid ((a + 1 - \alpha)/b, \alpha/b); (a/b, 1/b)) =
b x^a W_{-\alpha, (a + 1)(1 - \alpha) / b}(-x^b)$. -/
theorem foxH1110_inv_lower {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) (a x : ℝ)
    (hx : 0 < x) :
    foxH1110 ((a + 1 - α) / b) (α / b) (a / b) (1 / b) x =
      b * x ^ a * Real.wright (-α) ((a + 1) * (1 - α) / b) (-x ^ b) := by
  have hA₁ : 0 < α / b := div_pos hα0 hb
  have hAB : α / b < 1 / b := div_lt_div_of_pos_right hα1 hb
  rw [foxH1110_eq_wright hA₁ hAB hx]
  have h1 : (1 / b)⁻¹ = b := (inv_div 1 b).trans (div_one b)
  have h2 : (a / b) / (1 / b) = a := by field_simp [hb.ne']
  have h3 : -(α / b) / (1 / b) = -α := by field_simp [hb.ne']
  have h4 : (a + 1 - α) / b - (α / b) * (a / b) / (1 / b) = (a + 1) * (1 - α) / b := by
    field_simp [hb.ne']; ring
  rw [h1, h2, h3, h4]

/-- Mainardi $M$-Wright specialization: for $0 < \beta < 1$ and $x > 0$,
$H_{1,1}^{1,0}(x \mid (1 - \beta, \beta); (0, 1)) = M_\beta(x)$. -/
theorem foxH1110_mainardi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ} (hx : 0 < x) :
    foxH1110 (1 - β) β 0 1 x = Real.mainardi β x := by
  rw [foxH1110_eq_wright hβ0 hβ1 hx, Real.mainardi_def]; simp

/-- Explicit Gaussian evaluation witness: for $x > 0$,
$H_{1,1}^{1,0}(x \mid (1/2, 1/2); (0, 1)) = \pi^{-1/2} \mathrm{e}^{-x^2 / 4}$. -/
theorem foxH1110_one_half_zero_one {x : ℝ} (hx : 0 < x) :
    foxH1110 (1 / 2) (1 / 2) 0 1 x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) := by
  have h := foxH1110_mainardi (β := 1 / 2) (by norm_num) (by norm_num) hx
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [h, Real.mainardi_one_half]

end Real
