module

public import PaperLib.Analysis.BanachLocalTheory.SteinhausMoment

import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sawa's Constant and Dominant-Coordinate Steinhaus Lower Bound

This module defines Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine constant $S_2 = 2/\sqrt{\pi}$
and proves Regime 1 of Sawa's lower bound: when a normalized nonnegative scalar family
$b : \iota \to [0, \infty)$ ($\sum_i b_i^2 = 1$) has a dominant coordinate $b_{i_0} \ge 4/5$,
conditioning on $z_{i_0}$ gives $\mathcal{S}_1(b) \ge \sqrt{\pi}/2$.

## Main declarations

- `BanachLocalTheory.sawaConst`, `BanachLocalTheory.sawaConst_def`,
  `BanachLocalTheory.sawaConst_pos`, `BanachLocalTheory.one_lt_sawaConst`: Sawa's sharp
  $L^1$--$L^2$ Steinhaus constant $S_2 = 2 / \sqrt{\pi}$.
- `BanachLocalTheory.sawa_large_coord`: Regime 1 lower bound $\sqrt{\pi}/2 \le \mathcal{S}_1(b)$
  when $b_{i_0} \ge 4/5$.

## References

* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace BanachLocalTheory

open TauCeti

section SawaLarge

/-- **Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine constant** $S_2 = 2 / \sqrt{\pi}$. -/
def sawaConst : ℝ :=
  2 / √Real.pi

/-- Defining formula for `BanachLocalTheory.sawaConst`. -/
theorem sawaConst_def : sawaConst = 2 / √Real.pi := by
  rw [sawaConst]

/-- Sawa's constant `2 / √π` is strictly positive. -/
theorem sawaConst_pos : 0 < sawaConst := by
  rw [sawaConst_def]
  positivity

/-- Strict lower bound `1 < sawaConst` (since `π < 4`). -/
theorem one_lt_sawaConst : 1 < sawaConst := by
  rw [sawaConst_def, one_lt_div (Real.sqrt_pos.2 Real.pi_pos)]
  calc √Real.pi < √4 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

private def sawaCircleAvg (r : ℝ) : ℝ :=
  ∫ ζ : Circle, ‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ ∂TauCeti.haarProb Circle

private lemma integral_circle_inv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Circle → G) :
    ∫ ζ : Circle, f ζ⁻¹ ∂TauCeti.haarProb Circle =
      ∫ ζ : Circle, f ζ ∂TauCeti.haarProb Circle := by
  rw [Circle.integral_haarProb_eq_neg_pi_pi, Circle.integral_haarProb_eq_neg_pi_pi]
  congr 1
  have hneg : (fun θ : ℝ ↦ f (Circle.exp θ)⁻¹) =
      fun θ : ℝ ↦ f (Circle.exp (-θ)) := funext fun θ ↦ by
    congr 1; apply Subtype.ext
    rw [Circle.coe_inv, Circle.coe_exp, Circle.coe_exp]; simp [Complex.exp_neg]
  rw [hneg, intervalIntegral.integral_comp_neg (fun θ ↦ f (Circle.exp θ))]
  ring_nf

private lemma sawaCircleAvg_eq_add_mul (r : ℝ) :
    sawaCircleAvg r = ∫ ζ : Circle, ‖(r : ℂ) + (ζ : ℂ)‖ ∂TauCeti.haarProb Circle := by
  rw [sawaCircleAvg, ← integral_circle_inv]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  have h1 : (ζ : ℂ) * ((1 : ℂ) + (r : ℂ) * (ζ : ℂ)⁻¹) = (r : ℂ) + (ζ : ℂ) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (ζ : ℂ) (r : ℂ), mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero ζ), mul_one, add_comm]
  rw [Circle.coe_inv, ← h1, norm_mul, Circle.norm_coe, one_mul]

private lemma sawaCircleAvg_symm {r : ℝ} (hr : 0 < r) :
    sawaCircleAvg r = r * sawaCircleAvg r⁻¹ := by
  rw [sawaCircleAvg, sawaCircleAvg_eq_add_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  calc ‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖
      = ‖(r : ℂ) * (((r⁻¹ : ℝ) : ℂ) + (ζ : ℂ))‖ := by
        congr 1; push_cast
        rw [mul_add, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    _ = r * ‖((r⁻¹ : ℝ) : ℂ) + (ζ : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma sawaCircleAvg_mul_add {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ∫ ζ : Circle, ‖(a : ℂ) * (ζ : ℂ) + w‖ ∂TauCeti.haarProb Circle =
      a * sawaCircleAvg (‖w‖ / a) := by
  by_cases hw : w = 0
  · subst hw; simp [sawaCircleAvg, ha.le, integral_const, probReal_univ]
  · let u : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 hw)])⟩
    have hmp := MeasureTheory.measurePreserving_mul_left (TauCeti.haarProb Circle) u
    have hu : (u : ℂ) * ((‖w‖ : ℝ) : ℂ) = w :=
      div_mul_cancel₀ w (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
    rw [← hmp.integral_comp (Homeomorph.mulLeft u).measurableEmbedding, sawaCircleAvg_eq_add_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [Homeomorph.coe_mulLeft]
    calc ‖(a : ℂ) * ((u * ζ : Circle) : ℂ) + w‖
        = ‖(u : ℂ) * ((a : ℂ) * (((‖w‖ / a : ℝ) : ℂ) + (ζ : ℂ)))‖ := by
          congr 1
          have h1 : (a : ℂ) * ((u * ζ : Circle) : ℂ) = (u : ℂ) * ((a : ℂ) * (ζ : ℂ)) := by
            rw [Circle.coe_mul]; ring
          have h2 : (a : ℂ) * ((‖w‖ / a : ℝ) : ℂ) = (‖w‖ : ℂ) := by
            push_cast; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne')
          conv_lhs => rw [h1, ← hu, ← h2]
          ring
      _ = a * ‖((‖w‖ / a : ℝ) : ℂ) + (ζ : ℂ)‖ := by
          rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ha.le]

private lemma integral_im_pow_haarProb :
    (∫ ζ : Circle, (ζ : ℂ).im ^ 2 ∂TauCeti.haarProb Circle = 1 / 2) ∧
    (∫ ζ : Circle, (ζ : ℂ).im ^ 4 ∂TauCeti.haarProb Circle = 3 / 8) := by
  have hint_z (k : ℤ) : Integrable (fun ζ : Circle ↦ (ζ : ℂ) ^ k) (TauCeti.haarProb Circle) :=
    (Continuous.integrable_of_hasCompactSupport
      (by fun_prop (disch := intro w; exact Or.inl (Circle.coe_ne_zero _)))
      (HasCompactSupport.of_compactSpace _))
  have him (ζ : Circle) : 2 * Complex.I * ((ζ : ℂ).im : ℂ) = (ζ : ℂ) - (ζ : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.ext_iff]
    simp [Complex.conj_re, Complex.conj_im]; ring
  constructor
  · apply Complex.ofReal_injective
    trans ∫ ζ : Circle, (((ζ : ℂ).im ^ 2 : ℝ) : ℂ) ∂TauCeti.haarProb Circle
    · exact (integral_ofReal (μ := TauCeti.haarProb Circle)).symm
    have hcongr : (fun ζ : Circle ↦ (((ζ : ℂ).im ^ 2 : ℝ) : ℂ)) = fun ζ : Circle ↦
        -(1 / 4 : ℂ) * ((ζ : ℂ) ^ (2 : ℤ) - 2 + (ζ : ℂ) ^ (-2 : ℤ)) := funext fun ζ ↦ by
      have hsq := congrArg (· ^ 2) (him ζ)
      have hne := Circle.coe_ne_zero ζ
      calc (((ζ : ℂ).im ^ 2 : ℝ) : ℂ)
          = (2 * Complex.I * ((ζ : ℂ).im : ℂ)) ^ 2 * -(1 / 4 : ℂ) := by
            rw [mul_pow, mul_pow, Complex.I_sq]; push_cast; ring
        _ = ((ζ : ℂ) - (ζ : ℂ)⁻¹) ^ 2 * -(1 / 4 : ℂ) := by rw [hsq]
        _ = -(1 / 4 : ℂ) * ((ζ : ℂ) ^ (2 : ℤ) - 2 + (ζ : ℂ) ^ (-2 : ℤ)) := by
            rw [sub_sq, zpow_two, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast,
              inv_pow, mul_assoc, mul_inv_cancel₀ hne]; ring
    have hint12 : Integrable (fun ζ : Circle ↦ (ζ : ℂ) ^ (2 : ℤ) - 2) (TauCeti.haarProb Circle) :=
      (hint_z 2).sub (integrable_const 2)
    rw [hcongr, integral_const_mul,
      integral_add (f := fun ζ : Circle ↦ (ζ : ℂ) ^ (2 : ℤ) - 2)
        (g := fun ζ : Circle ↦ (ζ : ℂ) ^ (-2 : ℤ)) hint12 (hint_z (-2)),
      integral_sub (f := fun ζ : Circle ↦ (ζ : ℂ) ^ (2 : ℤ))
        (g := fun _ : Circle ↦ (2 : ℂ)) (hint_z 2) (integrable_const 2),
      integral_const, probReal_univ, one_smul, Circle.integral_zpow_haarProb,
      Circle.integral_zpow_haarProb]
    norm_num
  · apply Complex.ofReal_injective
    trans ∫ ζ : Circle, (((ζ : ℂ).im ^ 4 : ℝ) : ℂ) ∂TauCeti.haarProb Circle
    · exact (integral_ofReal (μ := TauCeti.haarProb Circle)).symm
    have hcongr : (fun ζ : Circle ↦ (((ζ : ℂ).im ^ 4 : ℝ) : ℂ)) = fun ζ : Circle ↦
        (1 / 16 : ℂ) * ((ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6 -
          4 * (ζ : ℂ) ^ (-2 : ℤ) + (ζ : ℂ) ^ (-4 : ℤ)) := funext fun ζ ↦ by
      have h4 := congrArg (· ^ 4) (him ζ)
      have hne := Circle.coe_ne_zero ζ
      have hz2 : (ζ : ℂ) ^ (2 : ℤ) = (ζ : ℂ) ^ 2 := by norm_cast
      have hz4 : (ζ : ℂ) ^ (4 : ℤ) = (ζ : ℂ) ^ 4 := by norm_cast
      have hzm2 : (ζ : ℂ) ^ (-2 : ℤ) = ((ζ : ℂ)⁻¹) ^ 2 := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
      have hzm4 : (ζ : ℂ) ^ (-4 : ℤ) = ((ζ : ℂ)⁻¹) ^ 4 := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
      have hc : ((ζ : ℂ) - (ζ : ℂ)⁻¹) ^ 4 =
          (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6 -
            4 * (ζ : ℂ) ^ (-2 : ℤ) + (ζ : ℂ) ^ (-4 : ℤ) := by
        rw [hz2, hzm2, hz4, hzm4]
        calc ((ζ : ℂ) - (ζ : ℂ)⁻¹) ^ 4
            = (ζ : ℂ) ^ 4 - 4 * ((ζ : ℂ) * ((ζ : ℂ) * (ζ : ℂ)⁻¹)) * (ζ : ℂ) +
                6 * ((ζ : ℂ) * (ζ : ℂ)⁻¹) ^ 2 -
                4 * ((ζ : ℂ) * (ζ : ℂ)⁻¹) * ((ζ : ℂ)⁻¹) ^ 2 + ((ζ : ℂ)⁻¹) ^ 4 := by ring
          _ = (ζ : ℂ) ^ 4 - 4 * (ζ : ℂ) ^ 2 + 6 - 4 * ((ζ : ℂ)⁻¹) ^ 2 + ((ζ : ℂ)⁻¹) ^ 4 := by
              rw [mul_inv_cancel₀ hne]; ring
      calc (((ζ : ℂ).im ^ 4 : ℝ) : ℂ)
          = (2 * Complex.I * ((ζ : ℂ).im : ℂ)) ^ 4 * (1 / 16 : ℂ) := by
            rw [mul_pow, mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
            push_cast; ring
        _ = ((ζ : ℂ) - (ζ : ℂ)⁻¹) ^ 4 * (1 / 16 : ℂ) := by rw [h4]
        _ = (1 / 16 : ℂ) * ((ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6 -
              4 * (ζ : ℂ) ^ (-2 : ℤ) + (ζ : ℂ) ^ (-4 : ℤ)) := by rw [hc]; ring
    have ha1 : Integrable (fun ζ : Circle ↦ (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ))
        (TauCeti.haarProb Circle) := (hint_z 4).sub ((hint_z 2).const_mul 4)
    have ha2 : Integrable (fun ζ : Circle ↦ (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6)
        (TauCeti.haarProb Circle) := ha1.add (integrable_const 6)
    have ha3 : Integrable (fun ζ : Circle ↦
        (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6 - 4 * (ζ : ℂ) ^ (-2 : ℤ))
        (TauCeti.haarProb Circle) := ha2.sub ((hint_z (-2)).const_mul 4)
    rw [hcongr, integral_const_mul,
      integral_add (f := fun ζ : Circle ↦
        (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6 - 4 * (ζ : ℂ) ^ (-2 : ℤ))
        (g := fun ζ : Circle ↦ (ζ : ℂ) ^ (-4 : ℤ)) ha3 (hint_z (-4)),
      integral_sub (f := fun ζ : Circle ↦ (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ) + 6)
        (g := fun ζ : Circle ↦ 4 * (ζ : ℂ) ^ (-2 : ℤ)) ha2 ((hint_z (-2)).const_mul 4),
      integral_add (f := fun ζ : Circle ↦ (ζ : ℂ) ^ (4 : ℤ) - 4 * (ζ : ℂ) ^ (2 : ℤ))
        (g := fun _ : Circle ↦ (6 : ℂ)) ha1 (integrable_const 6),
      integral_sub (f := fun ζ : Circle ↦ (ζ : ℂ) ^ (4 : ℤ))
        (g := fun ζ : Circle ↦ 4 * (ζ : ℂ) ^ (2 : ℤ)) (hint_z 4) ((hint_z 2).const_mul 4),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [Circle.integral_zpow_haarProb]; norm_num

private lemma sawaCircleAvg_ge_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 + r ^ 2 / 4 - 3 / 64 * r ^ 4 ≤ sawaCircleAvg r := by
  have hneg : ∫ ζ : Circle, ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ∂TauCeti.haarProb Circle =
      sawaCircleAvg r := by
    have hmp := MeasureTheory.measurePreserving_mul_left (TauCeti.haarProb Circle) (-1)
    rw [sawaCircleAvg, ← hmp.integral_comp (Homeomorph.mulLeft (-1)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have h1 : ((-1 : Circle) * ζ : Circle) = -ζ := by simp
    have h2 : ((-ζ : Circle) : ℂ) = -(ζ : ℂ) := rfl
    dsimp only [Homeomorph.coe_mulLeft]
    rw [h1, h2, mul_neg, sub_neg_eq_add]
  have hint1 : Integrable (fun ζ : Circle ↦ ‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖)
      (TauCeti.haarProb Circle) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hint2 : Integrable (fun ζ : Circle ↦ ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖)
      (TauCeti.haarProb Circle) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have havg_eq : sawaCircleAvg r = ∫ ζ : Circle,
      (‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ + ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) / 2
      ∂TauCeti.haarProb Circle := by
    rw [integral_div, integral_add hint1 hint2, ← sawaCircleAvg, hneg]; ring
  have hpt (ζ : Circle) :
      1 + r ^ 2 / 2 * (ζ : ℂ).im ^ 2 - r ^ 4 / 8 * (ζ : ℂ).im ^ 4 ≤
        (‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ + ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) / 2 := by
    set x := (ζ : ℂ).re
    set y := (ζ : ℂ).im
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hn : Complex.normSq (ζ : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]; ring
      simpa [Complex.normSq_apply, sq] using hn
    have hp_sq : ‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ ^ 2 = 1 + r ^ 2 + 2 * r * x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x]; nlinarith [hxy]
    have hm_sq : ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 = 1 + r ^ 2 - 2 * r * x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x]; nlinarith [hxy]
    have hcross_nn : 0 ≤ 1 + r ^ 2 - 2 * r ^ 2 * x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, hxy]
      nlinarith [sq_nonneg r]
    have hcross_sq : (1 + r ^ 2 - 2 * r ^ 2 * x ^ 2) ^ 2 ≤
        (‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ * ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) ^ 2 := by
      rw [mul_pow, hp_sq, hm_sq]
      have hdiff : (1 + r ^ 2 + 2 * r * x) * (1 + r ^ 2 - 2 * r * x) -
          (1 + r ^ 2 - 2 * r ^ 2 * x ^ 2) ^ 2 = 4 * r ^ 4 * x ^ 2 * y ^ 2 := by
        linear_combination -4 * r ^ 4 * x ^ 2 * hxy
      linarith [show 0 ≤ 4 * r ^ 4 * x ^ 2 * y ^ 2 by positivity]
    have hcross : 1 + r ^ 2 - 2 * r ^ 2 * x ^ 2 ≤
        ‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ * ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖ :=
      le_of_sq_le_sq hcross_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum_sq : 1 + r ^ 2 * y ^ 2 ≤
        ((‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ + ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) / 2) ^ 2 := by
      nlinarith [hp_sq, hm_sq, hcross, hxy]
    have hsqrt : √(1 + r ^ 2 * y ^ 2) ≤
        (‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ + ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, hsum_sq⟩
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hy2_le : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, hxy]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hlin_sq : (1 + r ^ 2 / 2 * y ^ 2 - r ^ 4 / 8 * y ^ 4) ^ 2 ≤ 1 + r ^ 2 * y ^ 2 := by
      set u := r ^ 2 * y ^ 2
      have hu0 : 0 ≤ u := mul_nonneg (sq_nonneg r) hy2
      have hu1 : u ≤ 1 := by nlinarith
      have hdiff : 1 + u - (1 + r ^ 2 / 2 * y ^ 2 - r ^ 4 / 8 * y ^ 4) ^ 2 =
          u ^ 3 * (8 - u) / 64 := by dsimp [u]; ring
      have h8 : 0 ≤ u ^ 3 * (8 - u) / 64 :=
        div_nonneg (mul_nonneg (pow_nonneg hu0 3) (by linarith)) (by norm_num)
      linarith
    have hle_sqrt : 1 + r ^ 2 / 2 * y ^ 2 - r ^ 4 / 8 * y ^ 4 ≤ √(1 + r ^ 2 * y ^ 2) :=
      le_of_sq_le_sq (hlin_sq.trans (Real.sq_sqrt (by positivity)).symm.le) (Real.sqrt_nonneg _)
    exact hle_sqrt.trans hsqrt
  have hint_im2 : Integrable (fun ζ : Circle ↦ (ζ : ℂ).im ^ 2) (TauCeti.haarProb Circle) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hint_im4 : Integrable (fun ζ : Circle ↦ (ζ : ℂ).im ^ 4) (TauCeti.haarProb Circle) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hint_lb : Integrable (fun ζ : Circle ↦
      1 + r ^ 2 / 2 * (ζ : ℂ).im ^ 2 - r ^ 4 / 8 * (ζ : ℂ).im ^ 4) (TauCeti.haarProb Circle) :=
    ((integrable_const 1).add (hint_im2.const_mul _)).sub (hint_im4.const_mul _)
  have hmono := integral_mono hint_lb ((hint1.add hint2).div_const 2) hpt
  change (∫ ζ : Circle, (1 + r ^ 2 / 2 * (ζ : ℂ).im ^ 2) - r ^ 4 / 8 * (ζ : ℂ).im ^ 4
      ∂TauCeti.haarProb Circle) ≤
    ∫ ζ : Circle, (‖(1 : ℂ) + (r : ℂ) * (ζ : ℂ)‖ + ‖(1 : ℂ) - (r : ℂ) * (ζ : ℂ)‖) / 2
      ∂TauCeti.haarProb Circle at hmono
  rw [← havg_eq,
    integral_sub (f := fun ζ : Circle ↦ 1 + r ^ 2 / 2 * (ζ : ℂ).im ^ 2)
      (g := fun ζ : Circle ↦ r ^ 4 / 8 * (ζ : ℂ).im ^ 4)
      ((integrable_const 1).add (hint_im2.const_mul _)) (hint_im4.const_mul _),
    integral_add (f := fun _ : Circle ↦ (1 : ℝ))
      (g := fun ζ : Circle ↦ r ^ 2 / 2 * (ζ : ℂ).im ^ 2)
      (integrable_const 1) (hint_im2.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_im_pow_haarProb.1, integral_im_pow_haarProb.2] at hmono
  linarith

private lemma sawaCircleAvg_ge (r : ℝ) (hr : 0 ≤ r) :
    1 + r ^ 2 / 4 - 3 / 64 * r ^ 4 ≤ sawaCircleAvg r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact sawaCircleAvg_ge_of_le_one hr hr1
  · have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hsym := sawaCircleAvg_ge_of_le_one (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
    rw [sawaCircleAvg_symm hr_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hr_pos.le)
    set t := r - 1
    have ht : 0 ≤ t := sub_nonneg.2 hr1.le
    rw [← sub_nonneg, show r * (1 + r⁻¹ ^ 2 / 4 - 3 / 64 * r⁻¹ ^ 4) -
      (1 + r ^ 2 / 4 - 3 / 64 * r ^ 4) =
        (37 * t + 111 * t ^ 2 + 137 * t ^ 3 + 89 * t ^ 4 + 47 * t ^ 5 + 21 * t ^ 6 + 3 * t ^ 7) /
          (64 * r ^ 3) by field_simp [hr_pos.ne']; rw [show r = 1 + t by ring]; ring]
    positivity

private lemma integral_norm_sq_steinhaus_all {κ : Type*} [Fintype κ] (b : κ → ℝ) :
    ∫ z : κ → Circle, ‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 2
        ∂Measure.pi (fun _ : κ ↦ TauCeti.haarProb Circle) =
      ∑ j : κ, b j ^ 2 := by
  let a : κ → ℂ := fun j ↦ (b j : ℂ)
  have h2 := congrArg (· ^ 2) (steinhausMoment_two_scalar a)
  rw [← Real.rpow_two (steinhausMoment 2 a), steinhausMoment_rpow two_ne_zero a] at h2
  have hnorm : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ j : κ, b j ^ 2 := by
    simpa [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ ℂ) (WithLp.toLp 2 a)
  rw [hnorm] at h2
  refine Eq.trans ?_ h2
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Real.rpow_two]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma integral_norm_pow_four_steinhaus_le {κ : Type*} [Fintype κ]
    (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∫ z : κ → Circle, ‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 4
        ∂Measure.pi (fun _ : κ ↦ TauCeti.haarProb Circle) ≤
      2 * (∑ j : κ, b j ^ 2) ^ 2 := by
  classical
  let μ : Measure (κ → Circle) := Measure.pi fun _ : κ ↦ TauCeti.haarProb Circle
  have hterm4 (q : κ × κ × κ × κ) :
      ∫ z : κ → Circle,
          ((z q.1 : ℂ) * (z q.2.1 : ℂ)⁻¹ * (z q.2.2.1 : ℂ) * (z q.2.2.2 : ℂ)⁻¹) ∂μ =
        if (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1)
          then (1 : ℂ) else 0 := by
    let e : κ → ℤ := fun m ↦ (if m = q.1 then 1 else 0) - (if m = q.2.1 then 1 else 0) +
      (if m = q.2.2.1 then 1 else 0) - (if m = q.2.2.2 then 1 else 0)
    have hprod_eq (z : κ → Circle) :
        (z q.1 : ℂ) * (z q.2.1 : ℂ)⁻¹ * (z q.2.2.1 : ℂ) * (z q.2.2.2 : ℂ)⁻¹ =
          ∏ m : κ, (z m : ℂ) ^ e m := by
      have hzpow (x : κ) (s : ℤ) : (z x : ℂ) ^ s =
          ∏ m : κ, (z m : ℂ) ^ (if m = x then s else 0) := by
        rw [Finset.prod_eq_single x (fun m _ hm ↦ by simp [hm])
          (fun hx ↦ absurd (Finset.mem_univ x) hx)]
        simp
      conv_lhs =>
        rw [← zpow_one (z q.1 : ℂ), ← zpow_neg_one (z q.2.1 : ℂ), ← zpow_one (z q.2.2.1 : ℂ),
          ← zpow_neg_one (z q.2.2.2 : ℂ), hzpow q.1 1, hzpow q.2.1 (-1), hzpow q.2.2.1 1,
          hzpow q.2.2.2 (-1)]
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp only [e, sub_eq_add_neg, zpow_add₀ (Circle.coe_ne_zero (z m))]; split_ifs <;> simp
    rw [show (fun z : κ → Circle ↦ (z q.1 : ℂ) * (z q.2.1 : ℂ)⁻¹ * (z q.2.2.1 : ℂ) *
        (z q.2.2.2 : ℂ)⁻¹) = fun z ↦ ∏ m : κ, (z m : ℂ) ^ e m from funext hprod_eq,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : κ ↦ Circle)
        (μ := fun _ : κ ↦ TauCeti.haarProb Circle) (fun m (ζ : Circle) ↦ (ζ : ℂ) ^ e m)]
    trans ∏ m : κ, if e m = 0 then (1 : ℂ) else 0
    · exact Finset.prod_congr rfl fun m _ ↦ Circle.integral_zpow_haarProb _
    · rcases q with ⟨i, j, k, l⟩
      by_cases hcond : (i = j ∧ k = l) ∨ (i = l ∧ k = j)
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hcond h)]
        exact Finset.prod_eq_one fun m _ ↦ by
          have hem : e m = 0 := by rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [e] <;> ring
          simp [hem]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hcond)]
        by_cases hm0 : ∃ m : κ, e m ≠ 0
        · obtain ⟨m, hm⟩ := hm0; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
        · exfalso; push Not at hm0
          have hj0 := hm0 j; dsimp [e] at hj0
          have hij_or_kj : j = i ∨ j = k := by
            by_contra hnot; push Not at hnot
            simp only [hnot.1, hnot.2] at hj0; split_ifs at hj0 <;> omega
          rcases hij_or_kj with rfl | rfl
          · have hk0 := hm0 k; dsimp [e] at hk0
            have hkl : k = l := by
              by_contra h; simp only at hk0; split_ifs at hk0 <;> omega
            exact hcond (Or.inl ⟨rfl, hkl⟩)
          · have hi0 := hm0 i; dsimp [e] at hi0
            have hil : i = l := by
              by_contra h; simp only at hi0; split_ifs at hi0 <;> omega
            exact hcond (Or.inr ⟨hil, rfl⟩)
  have hsum4 : ((∫ z : κ → Circle, ‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 4 ∂μ : ℝ) : ℂ) =
      ∑ q : κ × κ × κ × κ, ((b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 : ℝ) : ℂ) *
        if (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1) then 1 else 0 := by
    have hcongr : (fun z : κ → Circle ↦ ((‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 4 : ℝ) : ℂ)) =
        fun z : κ → Circle ↦ ∑ q : κ × κ × κ × κ,
          ((b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 : ℝ) : ℂ) *
            ((z q.1 : ℂ) * (z q.2.1 : ℂ)⁻¹ * (z q.2.2.1 : ℂ) * (z q.2.2.2 : ℂ)⁻¹) := by
      ext z
      have hsq1 : ((‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          (∑ i : κ, (b i : ℂ) * (z i : ℂ)) * ∑ j : κ, (b j : ℂ) * (z j : ℂ)⁻¹ := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      rw [show (‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 4 : ℝ) =
        (‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 2) ^ 2 by ring, Complex.ofReal_pow, hsq1, sq,
        Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast; ring
    have hint4 (q : κ × κ × κ × κ) : Integrable (fun z : κ → Circle ↦
        ((b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 : ℝ) : ℂ) *
          ((z q.1 : ℂ) * (z q.2.1 : ℂ)⁻¹ * (z q.2.2.1 : ℂ) * (z q.2.2.2 : ℂ)⁻¹)) μ :=
      (Continuous.integrable_of_hasCompactSupport
        (by fun_prop (disch := intro w; exact Circle.coe_ne_zero _))
        (HasCompactSupport.of_compactSpace _))
    trans ∫ z : κ → Circle, ((‖∑ j : κ, (b j : ℂ) * (z j : ℂ)‖ ^ 4 : ℝ) : ℂ) ∂μ
    · exact (integral_ofReal (μ := μ)).symm
    rw [hcongr, integral_finsetSum _ fun q _ ↦ hint4 q]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hterm4]
  have hreal := congrArg Complex.re hsum4
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, apply_ite Complex.re, Complex.one_re, Complex.zero_re] at hreal
  rw [hreal]
  have hsum_sq : (∑ q : κ × κ × κ × κ, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
      (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (1 : ℝ) else 0)) = (∑ j : κ, b j ^ 2) ^ 2 := by
    have heq : (∑ q : κ × κ × κ × κ, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
        (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (1 : ℝ) else 0)) =
        ∑ i : κ, ∑ k : κ, b i ^ 2 * b k ^ 2 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun j _ hij ↦ Finset.sum_eq_zero fun k _ ↦
        Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hij]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun l _ hkl ↦ by simp [Ne.symm hkl])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp [sq]; ring
    rw [heq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hsum_swap : (∑ q : κ × κ × κ × κ, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
      (if q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1 then (1 : ℝ) else 0)) = (∑ j : κ, b j ^ 2) ^ 2 := by
    let σ : (κ × κ × κ × κ) ≃ (κ × κ × κ × κ) :=
      { toFun := fun q ↦ (q.1, q.2.2.2, q.2.2.1, q.2.1)
        invFun := fun q ↦ (q.1, q.2.2.2, q.2.2.1, q.2.1)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp σ]; simpa [σ, mul_comm, mul_left_comm, mul_assoc] using hsum_sq
  calc ∑ q : κ × κ × κ × κ, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
        (if (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1)
          then (1 : ℝ) else 0)
      ≤ ∑ q : κ × κ × κ × κ,
          (b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
            (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 1 else 0) +
           b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 *
            (if q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1 then 1 else 0)) :=
        Finset.sum_le_sum fun q _ ↦ by
          have hnn : 0 ≤ b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (hb _) (hb _)) (hb _)) (hb _)
          have H : (if (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1)
              then (1 : ℝ) else 0) ≤
              (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 1 else 0) +
              (if q.1 = q.2.2.2 ∧ q.2.2.1 = q.2.1 then 1 else 0) := by
            split_ifs <;> first | linarith | tauto
          linarith [mul_le_mul_of_nonneg_left H hnn]
    _ = 2 * (∑ j : κ, b j ^ 2) ^ 2 := by rw [Finset.sum_add_distrib, hsum_sq, hsum_swap, two_mul]

/-- Regime 1 of Sawa's $L^1$--$L^2$ lower bound: if `b : ι → ℝ` is nonnegative with
`∑ i, b i ^ 2 = 1` and some coordinate satisfies `4 / 5 ≤ b i₀`, then
`√π / 2 ≤ steinhausMoment 1 (fun i ↦ (b i : ℂ))`. -/
theorem sawa_large_coord {ι : Type*} [Fintype ι] (b : ι → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb_sq : ∑ i, b i ^ 2 = 1) {i₀ : ι} (hi₀ : 4 / 5 ≤ b i₀) :
    √Real.pi / 2 ≤ steinhausMoment 1 (fun i ↦ ((b i : ℝ) : ℂ)) := by
  classical
  have ha0 : 0 < b i₀ := lt_of_lt_of_le (by norm_num) hi₀
  let p : ι → Prop := (· = i₀)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Circle) p
  have hmp_e := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι ↦ TauCeti.haarProb Circle) p
  let u := MeasurableEquiv.piUnique (fun _ : {j : ι // p j} ↦ Circle)
  have hmp_u := MeasureTheory.measurePreserving_piUnique
    (fun _ : {j : ι // p j} ↦ TauCeti.haarProb Circle)
  let μ' : Measure ({j : ι // ¬p j} → Circle) := Measure.pi fun _ ↦ TauCeti.haarProb Circle
  let W : ({j : ι // ¬p j} → Circle) → ℂ := fun z' ↦
    ∑ j : {j : ι // ¬p j}, (b j.val : ℂ) * (z' j : ℂ)
  have hu_eq (xy1 : {j : ι // p j} → Circle) : u xy1 = xy1 ⟨i₀, rfl⟩ := rfl
  have hsum_split (z : ι → Circle) :
      ∑ i : ι, (z i : ℂ) • ((b i : ℝ) : ℂ) =
        (b i₀ : ℂ) * (u (e z).1 : ℂ) + W (e z).2 := by
    trans ∑ i : ι, (b i : ℂ) * (z i : ℂ)
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i ↦ (b i : ℂ) * (z i : ℂ))]
    have h1 : ∑ i ∈ Finset.univ.filter p, (b i : ℂ) * (z i : ℂ) =
        (b i₀ : ℂ) * (u (e z).1 : ℂ) := by
      have hf : Finset.univ.filter p = {i₀} := by ext j; simp [p]
      rw [hf, Finset.sum_singleton]; rfl
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬p i), (b i : ℂ) * (z i : ℂ) = W (e z).2 := by
      dsimp [W, e]
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i ↦ ¬p i))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
    rw [h1, h2]
  rw [steinhausMoment_one_eq_integral]
  have hint_prod : Integrable (fun xy : Circle × ({j : ι // ¬p j} → Circle) ↦
      ‖(b i₀ : ℂ) * (xy.1 : ℂ) + W xy.2‖) ((TauCeti.haarProb Circle).prod μ') :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have he_eq : ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • ((b i : ℝ) : ℂ)‖
      ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) =
      ∫ z' : {j : ι // ¬p j} → Circle,
        (∫ ζ : Circle, ‖(b i₀ : ℂ) * (ζ : ℂ) + W z'‖ ∂TauCeti.haarProb Circle) ∂μ' := by
    have hcongr1 : ∫ z : ι → Circle, ‖∑ i : ι, (z i : ℂ) • ((b i : ℝ) : ℂ)‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) =
        ∫ z : ι → Circle, ‖(b i₀ : ℂ) * (u (e z).1 : ℂ) + W (e z).2‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hsum_split z])
    have hint_p : Integrable (fun xy : ({j : ι // p j} → Circle) ×
        ({j : ι // ¬p j} → Circle) ↦ ‖(b i₀ : ℂ) * (u xy.1 : ℂ) + W xy.2‖)
        ((Measure.pi fun _ ↦ TauCeti.haarProb Circle).prod μ') := by
      simp_rw [hu_eq]
      exact Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hcomp : ∫ z : ι → Circle, ‖(b i₀ : ℂ) * (u (e z).1 : ℂ) + W (e z).2‖
        ∂Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) =
        ∫ xy : ({j : ι // p j} → Circle) × ({j : ι // ¬p j} → Circle),
          ‖(b i₀ : ℂ) * (u xy.1 : ℂ) + W xy.2‖
          ∂((Measure.pi fun _ ↦ TauCeti.haarProb Circle).prod μ') := by
      convert hmp_e.integral_comp' (g := fun xy : (Subtype p → Circle) ×
        ({i : ι // ¬p i} → Circle) ↦ ‖(b i₀ : ℂ) * (u xy.1 : ℂ) + W xy.2‖)
    refine hcongr1.trans (hcomp.trans ((integral_prod_symm _ hint_p).trans ?_))
    refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
    dsimp only
    exact hmp_u.integral_comp' (g := fun ζ : Circle ↦ ‖(b i₀ : ℂ) * (ζ : ℂ) + W z'‖)
  rw [he_eq]
  have hcond : ∀ z' : {j : ι // ¬p j} → Circle,
      b i₀ + ‖W z'‖ ^ 2 / (4 * b i₀) - 3 * ‖W z'‖ ^ 4 / (64 * b i₀ ^ 3) ≤
        ∫ ζ : Circle, ‖(b i₀ : ℂ) * (ζ : ℂ) + W z'‖ ∂TauCeti.haarProb Circle := fun z' ↦ by
    rw [sawaCircleAvg_mul_add ha0 (W z')]
    have hge := sawaCircleAvg_ge (‖W z'‖ / b i₀) (by positivity)
    refine le_trans (le_of_eq (by field_simp [ha0.ne']))
      (mul_le_mul_of_nonneg_left hge ha0.le)
  have hint_W2 : Integrable (fun z' ↦ ‖W z'‖ ^ 2) μ' :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hint_W4 : Integrable (fun z' ↦ ‖W z'‖ ^ 4) μ' :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hint_lb : Integrable (fun z' : {j : ι // ¬p j} → Circle ↦
      b i₀ + ‖W z'‖ ^ 2 / (4 * b i₀) - 3 * ‖W z'‖ ^ 4 / (64 * b i₀ ^ 3)) μ' :=
    ((integrable_const _).add (hint_W2.div_const _)).sub ((hint_W4.const_mul _).div_const _)
  have hmono := integral_mono hint_lb hint_prod.integral_prod_right hcond
  change (∫ z' : {j : ι // ¬p j} → Circle,
      (b i₀ + ‖W z'‖ ^ 2 / (4 * b i₀)) - 3 * ‖W z'‖ ^ 4 / (64 * b i₀ ^ 3) ∂μ') ≤
    ∫ z' : {j : ι // ¬p j} → Circle,
      (∫ ζ : Circle, ‖(b i₀ : ℂ) * (ζ : ℂ) + W z'‖ ∂TauCeti.haarProb Circle) ∂μ' at hmono
  rw [integral_sub (f := fun z' : {j : ι // ¬p j} → Circle ↦ b i₀ + ‖W z'‖ ^ 2 / (4 * b i₀))
      (g := fun z' : {j : ι // ¬p j} → Circle ↦ 3 * ‖W z'‖ ^ 4 / (64 * b i₀ ^ 3))
      ((integrable_const _).add (hint_W2.div_const _)) ((hint_W4.const_mul _).div_const _),
    integral_add (f := fun _ : {j : ι // ¬p j} → Circle ↦ b i₀)
      (g := fun z' : {j : ι // ¬p j} → Circle ↦ ‖W z'‖ ^ 2 / (4 * b i₀))
      (integrable_const _) (hint_W2.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_div,
    integral_const_mul] at hmono
  have hW_sum : ∑ j : {j : ι // ¬p j}, b j.val ^ 2 = 1 - b i₀ ^ 2 := by
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i ↦ b i ^ 2)
    have h1 : ∑ i ∈ Finset.univ.filter p, b i ^ 2 = b i₀ ^ 2 := by
      have hf : Finset.univ.filter p = {i₀} := by ext j; simp [p]
      rw [hf, Finset.sum_singleton]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬p i), b i ^ 2 =
        ∑ j : {j : ι // ¬p j}, b j.val ^ 2 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i ↦ ¬p i))]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
    linarith [hs, h1, h2, hb_sq]
  have hW2 : ∫ z' : {j : ι // ¬p j} → Circle, ‖W z'‖ ^ 2 ∂μ' = 1 - b i₀ ^ 2 := by
    rw [integral_norm_sq_steinhaus_all (fun j : {j : ι // ¬p j} ↦ b j.val), hW_sum]
  have hW4 : ∫ z' : {j : ι // ¬p j} → Circle, ‖W z'‖ ^ 4 ∂μ' ≤ 2 * (1 - b i₀ ^ 2) ^ 2 := by
    simpa [W, hW_sum] using integral_norm_pow_four_steinhaus_le
      (fun j : {j : ι // ¬p j} ↦ b j.val) (fun j ↦ hb0 j.val)
  have hlower :
      b i₀ + (1 - b i₀ ^ 2) / (4 * b i₀) - 3 * (2 * (1 - b i₀ ^ 2) ^ 2) / (64 * b i₀ ^ 3) ≤
      ∫ z' : {j : ι // ¬p j} → Circle,
        (∫ ζ : Circle, ‖(b i₀ : ℂ) * (ζ : ℂ) + W z'‖ ∂TauCeti.haarProb Circle) ∂μ' := by
    rw [hW2] at hmono
    have hdiv : 3 * (∫ z', ‖W z'‖ ^ 4 ∂μ') / (64 * b i₀ ^ 3) ≤
        3 * (2 * (1 - b i₀ ^ 2) ^ 2) / (64 * b i₀ ^ 3) := by gcongr
    linarith
  refine le_trans ?_ hlower
  set x := b i₀ ^ 2
  have hx16 : 16 / 25 ≤ x := by nlinarith
  have hnum_nn : 0 ≤ 21 * x ^ 2 + 14 * x - 3 := by nlinarith
  have heq_rat : b i₀ + (1 - x) / (4 * b i₀) - 3 * (2 * (1 - x) ^ 2) / (64 * b i₀ ^ 3) =
      (21 * x ^ 2 + 14 * x - 3) / (32 * b i₀ ^ 3) := by
    field_simp [ha0.ne']; simp only [x]; ring
  rw [heq_rat]
  set u := x - 16 / 25
  have hu : 0 ≤ u := sub_nonneg.2 hx16
  have hpoly_pos : 805 * x ^ 3 < (21 * x ^ 2 + 14 * x - 3) ^ 2 := by
    have hid : (21 * x ^ 2 + 14 * x - 3) ^ 2 - 805 * x ^ 3 =
        396201 / 390625 + 3146444 / 15625 * u + 460726 / 625 * u ^ 2 +
          22799 / 25 * u ^ 3 + 441 * u ^ 4 := by
      rw [show x = 16 / 25 + u by ring]; ring
    linarith [show 0 < 396201 / 390625 + 3146444 / 15625 * u + 460726 / 625 * u ^ 2 +
      22799 / 25 * u ^ 3 + 441 * u ^ 4 by positivity]
  have hpi_sq : (√Real.pi / 2) ^ 2 < ((21 * x ^ 2 + 14 * x - 3) / (32 * b i₀ ^ 3)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, div_pow, mul_pow, show (b i₀ ^ 3) ^ 2 = x ^ 3 by
      simp only [x]; ring, lt_div_iff₀ (by positivity)]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h805 : Real.pi / 2 ^ 2 * (32 ^ 2 * x ^ 3) ≤ 805 * x ^ 3 := by
      have hx3 : 0 ≤ x ^ 3 := by positivity
      nlinarith
    exact h805.trans_lt hpoly_pos
  exact (le_of_sq_le_sq hpi_sq.le (div_nonneg hnum_nn (by positivity)))

end SawaLarge

end BanachLocalTheory

end
