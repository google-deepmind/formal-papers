module

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs
public import PaperLib.Analysis.Polynomial.RestrictedZeros.TrigMajorant
public import PaperLib.Analysis.Polynomial.RestrictedZeros.TuranConstants

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Babenko–Pichugov and Tyrygin Sharp Weighted Turán Inequalities

Sharp weighted $L^\infty$ and $L^p$ reverse Markov (Turán-type) inequalities for degree-$n$
complex polynomials all of whose zeros lie in $[-1, 1]$ (`Polynomial.unitIntervalZeroClass n`),
Turán's unweighted $L^\infty$ reverse Markov inequality, and exact extremal attainment at
$(X + 1)^n$.

## Main declarations

- **Sharp weighted inequalities**:
  `Polynomial.babenkoPichugov_weighted_lpNorm_top_ge`,
  `Polynomial.turan_lpNorm_derivative_top_gt_sqrt_two_exp`,
  `Polynomial.turan_lpNorm_derivative_top_gt`, `Polynomial.tyrygin_weighted_lpNorm_ofReal_ge`,
  `Polynomial.tyrygin_weighted_lpNorm_ge`.
- **Extremal polynomial $(X + 1)^n$**:
  `Polynomial.X_add_one_pow_mem_unitIntervalZeroClass`,
  `Polynomial.lpNorm_X_add_one_pow_top_eq`,
  `Polynomial.tyrygin_weighted_lpNorm_X_add_one_pow_eq`,
  `Polynomial.babenkoPichugov_weighted_lpNorm_top_X_add_one_pow_eq`.

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

open scoped Polynomial ENNReal

namespace Polynomial

open MeasureTheory Filter

/-! ### Trigonometric Reduction and Scaling Helpers -/

private lemma real_monic_poly_cos_eq_trig_prod {n : ℕ} {α : Fin n → ℝ} :
    ∃ β : Fin (2 * n) → ℝ, ∀ θ : ℝ,
      (∏ k : Fin n, (Real.cos θ - Real.cos (α k))) =
        (-2 : ℝ) ^ n * ∏ j : Fin (2 * n), Real.sin ((θ - β j) / 2) := by
  let β : Fin (2 * n) → ℝ := fun j ↦
    if h : j.val < n then α ⟨j.val, h⟩ else -α ⟨j.val - n, by omega⟩
  refine ⟨β, fun θ ↦ ?_⟩
  have hterm : ∀ k : Fin n,
      Real.cos θ - Real.cos (α k) =
        (-2 : ℝ) * (Real.sin ((θ - α k) / 2) * Real.sin ((θ + α k) / 2)) := by
    intro k
    have h := Real.cos_sub_cos θ (α k)
    linarith
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Fintype.prod_equiv (finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n)))
    (Sum.elim (fun k ↦ Real.sin ((θ - α k) / 2)) (fun k ↦ Real.sin ((θ + α k) / 2)))
    (fun j ↦ Real.sin ((θ - β j) / 2)) (fun x ↦ by
      rcases x with k | k
      · simp [β, finSumFinEquiv]
      · simp [β, finSumFinEquiv, sub_neg_eq_add]),
    Fintype.prod_sum_type]
  rfl

private lemma lpNorm_weighted_deriv_scaling (c : ℂ) (Q : ℝ[X]) (p : ℝ≥0∞) (γ : ℝ) :
    lpNorm (fun x : ℝ ↦ ‖(C c * Q.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)‖ *
        (1 - x ^ 2) ^ γ) p (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      ‖c‖ * lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ γ) p
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hfun : (fun x : ℝ ↦ ‖(C c * Q.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)‖ *
      (1 - x ^ 2) ^ γ) =
      ‖c‖ • (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ γ) := by
    ext x
    change ‖(C c * Q.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ γ =
      ‖c‖ * (‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ γ)
    rw [derivative_C_mul, eval_mul, eval_C, derivative_map, eval_map,
      ← Complex.coe_algebraMap, eval₂_hom, Complex.coe_algebraMap, norm_mul,
      Complex.norm_real, mul_assoc]
  rw [hfun]
  have hs := lpNorm_const_smul (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)) (p := p) (‖c‖)
    (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ γ)
  simpa [Real.norm_eq_abs] using hs

private lemma lpNorm_eval_scaling (c : ℂ) (Q : ℝ[X]) :
    lpNorm (fun x : ℝ ↦ (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      ‖c‖ * lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hfun : (fun x : ℝ ↦ (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)) =
      c • (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ)) := by
    ext x
    change (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = c * ((Q.eval x : ℝ) : ℂ)
    rw [eval_mul, eval_C, eval_map, ← Complex.coe_algebraMap, eval₂_hom, Complex.coe_algebraMap]
  rw [hfun]
  have hs := lpNorm_const_smul (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)) (p := ⊤) c
    (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ))
  have hreal : lpNorm (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have hab : (-1 : ℝ) < 1 := by norm_num
    have hcontC : ContinuousOn (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp Q.continuous).continuousOn
    have hcontR : ContinuousOn (fun x : ℝ ↦ Q.eval x) (Set.Icc (-1 : ℝ) 1) :=
      Q.continuous.continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcontC, lpNorm_restrict_Icc_top_eq_sSup hab hcontR]
    simp only [Complex.norm_real]
  rw [hs, hreal]
  simp

private lemma integral_Icc_cos_subst (f : ℝ → ℝ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, f x =
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := f)
    Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hcomp
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, (f ∘ Real.cos) θ * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, (f ∘ Real.cos) θ * Real.sin θ) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  change ∫ x in (-1 : ℝ)..1, f x = ∫ θ in (0 : ℝ)..Real.pi, (f ∘ Real.cos) θ * Real.sin θ
  linarith [hcomp, hneg]

private lemma norm_eval_X_add_one_pow_deriv {n : ℕ} {x : ℝ} (hx1 : 0 ≤ x + 1) :
    ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ = (n : ℝ) * (x + 1) ^ (n - 1) := by
  have hderiv : ((X + 1 : ℂ[X]) ^ n).derivative = C (n : ℂ) * (X + 1 : ℂ[X]) ^ (n - 1) := by
    rw [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one,
      C_eq_natCast]
  rw [hderiv, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
    norm_mul, Complex.norm_real, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hx1]

private lemma X_add_one_pow_deriv_cos_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} :
    (n : ℝ) * (Real.cos θ + 1) ^ (n - 1) * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
      2 ^ n * tyryginKernel n θ := by
  have hcos1 : Real.cos θ + 1 = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hpow_c : (2 * Real.cos (θ / 2) ^ 2) ^ (n - 1) =
      2 ^ (n - 1) * Real.cos (θ / 2) ^ (2 * n - 2) := by
    rw [mul_pow, ← pow_mul, show 2 * (n - 1) = 2 * n - 2 by omega]
  have hp2 : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hpc : Real.cos (θ / 2) ^ (2 * n - 2) * Real.cos (θ / 2) =
      Real.cos (θ / 2) ^ (2 * n - 1) := by
    conv_rhs => rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ]
  rw [hcos1, hpow_c, tyryginKernel_apply]
  have h1 : (n : ℝ) * (2 ^ (n - 1) * Real.cos (θ / 2) ^ (2 * n - 2)) *
      (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
      (2 ^ (n - 1) * 2) * ((n : ℝ) *
        (Real.cos (θ / 2) ^ (2 * n - 2) * Real.cos (θ / 2)) * Real.sin (θ / 2)) := by ring
  rw [h1, hp2, hpc]

private lemma monic_real_trig_reduction {n : ℕ} (Q : ℝ[X]) {r : Fin n → ℝ}
    (hr : ∀ k, r k ∈ Set.Icc (-1 : ℝ) 1) (hQ : Q = ∏ k : Fin n, (X - C (r k) : ℝ[X])) :
    ∃ (β : Fin (2 * n) → ℝ) (θ₀ : ℝ),
      let T : ℝ → ℝ := fun θ ↦ (-2 : ℝ) ^ n * ∏ j : Fin (2 * n), Real.sin ((θ - β j) / 2)
      (∀ θ, Q.eval (Real.cos θ) = T θ) ∧
      (∀ θ, deriv T θ = -Q.derivative.eval (Real.cos θ) * Real.sin θ) ∧
      IsMaxOn (fun θ ↦ |T θ|) Set.univ θ₀ ∧
      |T θ₀| = lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ∧
      0 < |T θ₀| := by
  let α : Fin n → ℝ := fun k ↦ Real.arccos (r k)
  have hcos_α : ∀ k, Real.cos (α k) = r k := fun k ↦ Real.cos_arccos (hr k).1 (hr k).2
  obtain ⟨β, hβ⟩ := real_monic_poly_cos_eq_trig_prod (α := α)
  let T : ℝ → ℝ := fun θ ↦ (-2 : ℝ) ^ n * ∏ j : Fin (2 * n), Real.sin ((θ - β j) / 2)
  have hQT : ∀ θ : ℝ, Q.eval (Real.cos θ) = T θ := by
    intro θ
    rw [hQ, eval_prod]
    simp only [eval_sub, eval_X, eval_C, ← hcos_α]
    exact hβ θ
  have hT_deriv : ∀ θ : ℝ, deriv T θ = -Q.derivative.eval (Real.cos θ) * Real.sin θ := by
    intro θ
    have hfun : T = fun t : ℝ ↦ Q.eval (Real.cos t) := by ext t; exact (hQT t).symm
    have hcos_d : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    have hQ_d : HasDerivAt (fun x : ℝ ↦ Q.eval x) (Q.derivative.eval (Real.cos θ)) (Real.cos θ) :=
      Q.hasDerivAt (Real.cos θ)
    have hcomp : HasDerivAt T (Q.derivative.eval (Real.cos θ) * -Real.sin θ) θ := by
      have h1 := hQ_d.comp θ hcos_d
      change HasDerivAt (fun t : ℝ ↦ Q.eval (Real.cos t)) _ θ at h1
      rwa [← hfun] at h1
    rw [hcomp.deriv]
    ring
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcontQ : ContinuousOn (fun x : ℝ ↦ Q.eval x) (Set.Icc (-1 : ℝ) 1) :=
    Q.continuous.continuousOn
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_norm_eq_lpNorm_top hab hcontQ
  let θ₀ : ℝ := Real.arccos x₀
  have hcos_θ₀ : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀.1 hx₀.2
  have hTθ₀_eq :
      |T θ₀| = lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    rw [← hQT θ₀, hcos_θ₀]
    simpa [Real.norm_eq_abs] using hx₀_eq
  have hmax : IsMaxOn (fun θ ↦ |T θ|) Set.univ θ₀ := by
    intro θ _
    change |T θ| ≤ |T θ₀|
    rw [← hQT θ, hTθ₀_eq]
    exact norm_le_lpNorm_restrict_Icc_top hab hcontQ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_sub_C_ne_zero (r k)
  have hpos : 0 < |T θ₀| := by
    rw [hTθ₀_eq]
    have hQ_pos := lpNorm_eval_Icc_pos hab ENNReal.top_ne_zero
      (show Q.map (algebraMap ℝ ℂ) ≠ 0 from
        (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hQ0)
    have hcontC : ContinuousOn (fun x : ℝ ↦ (Q.map (algebraMap ℝ ℂ)).eval (x : ℂ))
        (Set.Icc (-1 : ℝ) 1) :=
      ((Q.map (algebraMap ℝ ℂ)).continuous.comp Complex.continuous_ofReal).continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcontC] at hQ_pos
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcontQ]
    convert hQ_pos using 3
    rw [eval_map, ← Complex.coe_algebraMap, eval₂_hom, Complex.coe_algebraMap, Complex.norm_real]
  exact ⟨β, θ₀, hQT, hT_deriv, hmax, hTθ₀_eq, hpos⟩

/-! ### Babenko–Pichugov Weighted $L^\infty$ and Turán's Inequality -/

/-- **Babenko–Pichugov Sharp Weighted $L^\infty$ Reverse Markov Inequality**: for every $n \ge 1$
and $P \in \Pi_n$,
$\|P'(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]} \ge A_\infty(n)\,\|P\|_{L^\infty[-1, 1]}$. -/
public theorem babenkoPichugov_weighted_lpNorm_top_ge {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    babenkoPichugovConst n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨c, r, hc, hr, rfl⟩ := exists_fin_roots_of_mem_unitIntervalZeroClass hP
  let Q : ℝ[X] := ∏ k : Fin n, (X - C (r k) : ℝ[X])
  have hQ : Q = ∏ k : Fin n, (X - C (r k) : ℝ[X]) := rfl
  have hsqrt_eq : (fun x : ℝ ↦ ‖(C c * Q.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)‖ *
      √(1 - x ^ 2)) =
      fun x : ℝ ↦ ‖(C c * Q.map (algebraMap ℝ ℂ)).derivative.eval (x : ℂ)‖ *
        (1 - x ^ 2) ^ (1 / 2 : ℝ) := by
    ext x
    rw [Real.sqrt_eq_rpow]
  rw [hsqrt_eq, lpNorm_weighted_deriv_scaling, lpNorm_eval_scaling]
  have hc_pos : 0 ≤ ‖c‖ := norm_nonneg c
  calc
    babenkoPichugovConst n * (‖c‖ * lpNorm (fun x : ℝ ↦ Q.eval x) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)))
      = ‖c‖ * (babenkoPichugovConst n * lpNorm (fun x : ℝ ↦ Q.eval x) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by ring
    _ ≤ ‖c‖ * lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ (1 / 2 : ℝ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos
        obtain ⟨β, θ₀, hQT, hT_deriv, hmax, hT_norm, hT_pos⟩ :=
          monic_real_trig_reduction Q hr hQ
        let c₀ : ℝ := (-2 : ℝ) ^ n
        have hc₀ : c₀ ≠ 0 := pow_ne_zero n (by norm_num)
        obtain ⟨θ_left, θ_right, _, _, hθ_r_pos, _, hS0_l, hS0_r, hS_Ioo, hS_pos_deriv, _⟩ :=
          Real.exists_trig_slope_majorant_of_isMaxOn hn c₀ hc₀ β hmax
        let T : ℝ → ℝ := fun θ ↦ c₀ * ∏ j : Fin (2 * n), Real.sin ((θ - β j) / 2)
        let S : ℝ → ℝ := fun θ ↦ T (θ₀ + θ) / T θ₀
        have hS_cont : Continuous S := by
          refine Continuous.div_const ?_ _
          exact continuous_const.mul (continuous_finsetProd _ fun j _ ↦
            Real.continuous_sin.comp
              (((continuous_const.add continuous_id).sub continuous_const).div_const 2))
        let y₀ : ℝ := (1 - 1 / (2 * (n : ℝ))) ^ n
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h12n_pos : 0 < 1 - 1 / (2 * (n : ℝ)) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        have h12n_lt : 1 - 1 / (2 * (n : ℝ)) < 1 := by
          rw [sub_lt_self_iff]; positivity
        have hy₀_pos : 0 < y₀ := pow_pos h12n_pos n
        have hy₀_lt : y₀ < 1 := pow_lt_one₀ h12n_pos.le h12n_lt (by omega)
        have hS0 : S 0 = 1 := by
          have hT0 : T θ₀ ≠ 0 := abs_pos.mp hT_pos
          simp [S, hT0]
        have hS_right : S θ_right = 0 := hS0_r
        have hivt : y₀ ∈ Set.Icc (S θ_right) (S 0) := by
          rw [hS_right, hS0]
          exact ⟨hy₀_pos.le, hy₀_lt.le⟩
        obtain ⟨θs, hθs_mem, hS_θs⟩ := intermediate_value_Icc' hθ_r_pos.le hS_cont.continuousOn hivt
        have hθs_Ioo : θs ∈ Set.Ioo 0 θ_right := by
          refine ⟨lt_of_le_of_ne hθs_mem.1 ?_, lt_of_le_of_ne hθs_mem.2 ?_⟩
          · rintro rfl; rw [hS0] at hS_θs; linarith
          · rintro rfl; rw [hS_right] at hS_θs; linarith
        have hslope := (hS_pos_deriv θs hθs_Ioo).2
        have hA_eq_slope : babenkoPichugovConst n =
            (n : ℝ) * S θs ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θs ^ (1 / (n : ℝ))) := by
          rw [hS_θs]
          dsimp [y₀]
          have hpow1 : ((1 - 1 / (2 * (n : ℝ))) ^ n) ^ (1 - 1 / (2 * (n : ℝ))) =
              (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1 / 2) := by
            rw [← Real.rpow_natCast (1 - 1 / (2 * (n : ℝ))) n, ← Real.rpow_mul h12n_pos.le]
            congr 1
            field_simp [(by positivity : (n : ℝ) ≠ 0)]
          have hpow2 : ((1 - 1 / (2 * (n : ℝ))) ^ n) ^ (1 / (n : ℝ)) =
              1 - 1 / (2 * (n : ℝ)) := by
            rw [← Real.rpow_natCast (1 - 1 / (2 * (n : ℝ))) n, ← Real.rpow_mul h12n_pos.le,
              mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
          rw [hpow1, hpow2, show 1 - (1 - 1 / (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) by ring,
            one_div, Real.sqrt_inv, Real.sqrt_mul zero_le_two, babenkoPichugovConst_def]
          have hn_pos : (0 : ℝ) < n := by linarith
          rw [div_eq_mul_inv, mul_inv, one_div]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          rw [Real.sq_sqrt hn_pos.le]
        have hS_deriv_eq : |deriv S θs| =
            ‖Q.derivative.eval (Real.cos (θ₀ + θs))‖ * (1 - Real.cos (θ₀ + θs) ^ 2) ^ (1 / 2 : ℝ) /
              |T θ₀| := by
          have hTd : HasDerivAt T (deriv T (θ₀ + θs)) (θ₀ + θs) := by
            have hT_fun : T = fun t ↦ Q.eval (Real.cos t) := by ext t; exact (hQT t).symm
            have h1 : HasDerivAt (fun t : ℝ ↦ Q.eval (Real.cos t))
                (Q.derivative.eval (Real.cos (θ₀ + θs)) * (-Real.sin (θ₀ + θs))) (θ₀ + θs) :=
              (Q.hasDerivAt (Real.cos (θ₀ + θs))).comp (θ₀ + θs) (Real.hasDerivAt_cos (θ₀ + θs))
            have h1' : HasDerivAt T
                (Q.derivative.eval (Real.cos (θ₀ + θs)) * (-Real.sin (θ₀ + θs))) (θ₀ + θs) := by
              rw [hT_fun]
              exact h1
            exact h1'.deriv ▸ h1'
          have hSd : HasDerivAt S (deriv T (θ₀ + θs) / T θ₀) θs := by
            have hadd : HasDerivAt (fun t ↦ θ₀ + t) 1 θs := by
              simpa using (hasDerivAt_id θs).const_add θ₀
            have hc := (hTd.comp θs hadd).div_const (T θ₀)
            simpa [Function.comp_def, S] using hc
          rw [hSd.deriv, abs_div, hT_deriv (θ₀ + θs), abs_mul, abs_neg, Real.norm_eq_abs,
            ← Real.sqrt_eq_rpow]
          have hcs : 1 - Real.cos (θ₀ + θs) ^ 2 = Real.sin (θ₀ + θs) ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq (θ₀ + θs)]
          rw [hcs, Real.sqrt_sq_eq_abs]
        have hderiv_nonneg : babenkoPichugovConst n ≤ |deriv S θs| := by
          rw [hA_eq_slope]
          exact hslope.trans (neg_le_abs _)
        have hab : (-1 : ℝ) < 1 := by norm_num
        have hcontW : ContinuousOn
            (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ (1 / 2 : ℝ)) (Set.Icc (-1 : ℝ) 1) :=
          ContinuousOn.mul Q.derivative.continuous.norm.continuousOn
            ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
              (fun _ _ ↦ Or.inr (by norm_num)))
        have hpt_le : ‖Q.derivative.eval (Real.cos (θ₀ + θs))‖ *
            (1 - Real.cos (θ₀ + θs) ^ 2) ^ (1 / 2 : ℝ) ≤
            lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ (1 / 2 : ℝ)) ⊤
              (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
          have hmem : Real.cos (θ₀ + θs) ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
          have hnorm := norm_le_lpNorm_restrict_Icc_top hab hcontW hmem
          have hnn : 0 ≤ ‖Q.derivative.eval (Real.cos (θ₀ + θs))‖ *
              (1 - Real.cos (θ₀ + θs) ^ 2) ^ (1 / 2 : ℝ) := by
            refine mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ?_ _)
            have := Real.cos_sq_le_one (θ₀ + θs)
            linarith
          rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
        rw [hS_deriv_eq, le_div_iff₀ hT_pos] at hderiv_nonneg
        rw [← hT_norm]
        exact hderiv_nonneg.trans hpt_le

/-- **Turán's Unweighted $L^\infty$ Reverse Markov Inequality** (exponential-constant form):
for $n \ge 1$ and $P \in \Pi_n$,
$\|P'\|_{L^\infty[-1, 1]} > \frac{\sqrt{n}}{\sqrt{2e}}\,\|P\|_{L^\infty[-1, 1]}$. -/
public theorem turan_lpNorm_derivative_top_gt_sqrt_two_exp {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    (√(n : ℝ) / √(2 * Real.exp 1)) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
  have hP_pos := lpNorm_eval_Icc_pos (by norm_num : (-1 : ℝ) < 1) ENNReal.top_ne_zero hP0
  have hlt1 : (√(n : ℝ) / √(2 * Real.exp 1)) *
      lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      babenkoPichugovConst n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    mul_lt_mul_of_pos_right (sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst hn) hP_pos
  have hle_deriv : lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have hab : (-1 : ℝ) < 1 := by norm_num
    have hcontD : ContinuousOn (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
      (P.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
    have hcontW : ContinuousOn
        (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
      ContinuousOn.mul hcontD.norm (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcontW, lpNorm_restrict_Icc_top_eq_sSup hab hcontD]
    refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hpt : ‖‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)‖ ≤ ‖P.derivative.eval (x : ℂ)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x]))
        (norm_nonneg _)).trans_eq (mul_one _)
    exact hpt.trans (le_csSup (isCompact_Icc.image_of_continuousOn hcontD.norm).bddAbove
      ⟨x, hx, rfl⟩)
  exact hlt1.trans_le ((babenkoPichugov_weighted_lpNorm_top_ge hn hP).trans hle_deriv)

/-- **Turán's Unweighted $L^\infty$ Reverse Markov Inequality** (classic $1/6$ form):
for $n \ge 1$ and $P \in \Pi_n$,
$\|P'\|_{L^\infty[-1, 1]} > \frac{1}{6}\sqrt{n}\,\|P\|_{L^\infty[-1, 1]}$. -/
public theorem turan_lpNorm_derivative_top_gt {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    ((1 / 6 : ℝ) * √(n : ℝ)) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
  have hP_pos : 0 < lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero hP0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2e : 2 * Real.exp 1 < 36 := by linarith [Real.exp_one_lt_d9]
  have hsqrt_lt : √(2 * Real.exp 1) < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hc_lt : (1 / 6 : ℝ) * √(n : ℝ) < √(n : ℝ) / √(2 * Real.exp 1) := by
    rw [show (1 / 6 : ℝ) * √(n : ℝ) = √(n : ℝ) / 6 by ring]
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr (by positivity))
      hsqrt_lt
  exact (mul_lt_mul_of_pos_right hc_lt hP_pos).trans
    (turan_lpNorm_derivative_top_gt_sqrt_two_exp hn hP)

/-! ### Tyrygin Sharp Weighted $L^p$ Inequality and Extremal Attainment -/

private noncomputable def tyryginSlopeMajorant (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) * y ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - y ^ (1 / (n : ℝ)))

private lemma tyryginSlopeMajorant_contOn {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (tyryginSlopeMajorant n) (Set.Icc 0 1) := by
  have h1 : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr h1))
  · exact (continuousOn_const.sub
      (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity)))).sqrt

private lemma integral_tyryginSlopeMajorant_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp_pos : 0 < p) :
    ∫ y in (0 : ℝ)..1, (tyryginSlopeMajorant n y) ^ (p - 1) =
      (tyryginConst (ENNReal.ofReal p) n) ^ p := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  rw [← integral_tyryginKernel_rpow hn hp_pos]
  let f : ℝ → ℝ := fun θ ↦ Real.cos (θ / 2) ^ (2 * n)
  have hf_deriv : ∀ θ ∈ Set.uIcc 0 Real.pi,
      HasDerivAt f (-(n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) θ :=
      (hasDerivAt_id θ).div_const 2
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (x / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ / 2)).comp θ hlin
    have hpow := hcos.pow (2 * n)
    convert hpow using 1
    push_cast; ring
  let g : ℝ → ℝ := fun y ↦ (tyryginSlopeMajorant n y) ^ (p - 1)
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi)
    (f := f) (f' := fun θ ↦ -(n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2)) (g := g)
    (by fun_prop)
    (fun θ hθ ↦ hf_deriv θ (Set.Ioo_subset_Icc_self hθ))
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      have h := tyryginKernel_nonneg (n := n) (Set.Ioo_subset_Icc_self hθ)
      rw [tyryginKernel_apply] at h
      linarith)
  have hf0 : f 0 = 1 := by simp [f]
  have hfπ : f Real.pi = 0 := by
    dsimp [f]
    rw [Real.cos_pi_div_two, zero_pow (by omega)]
  rw [hf0, hfπ, intervalIntegral.integral_symm 0 1] at hcov
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (tyryginKernel n θ) ^ p =
      -(∫ θ in (0 : ℝ)..Real.pi, (g ∘ f) θ *
        (-(n : ℝ) * Real.cos (θ / 2) ^ (2 * n - 1) * Real.sin (θ / 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · have h2n1 : 2 * n - 1 ≠ 0 := by omega
      simp [tyryginKernel_apply, g, f, zero_pow h2n1, Real.zero_rpow hp_pos.ne']
    · have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [Real.pi_pos])
      have hker_pos : 0 < tyryginKernel n θ := by rw [tyryginKernel_apply]; positivity
      have hΦf : tyryginSlopeMajorant n (f θ) = tyryginKernel n θ := by
        dsimp only [tyryginSlopeMajorant, f]
        rw [tyryginKernel_apply]
        have h1 : (Real.cos (θ / 2) ^ (2 * n)) ^ (1 - 1 / (2 * (n : ℝ))) =
            Real.cos (θ / 2) ^ (2 * n - 1) := by
          rw [← Real.rpow_natCast (Real.cos (θ / 2)) (2 * n), ← Real.rpow_mul hcos_pos.le,
            ← Real.rpow_natCast (Real.cos (θ / 2)) (2 * n - 1),
            Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          congr 1; field_simp [(by positivity : (n : ℝ) ≠ 0)]
        have h2 : (Real.cos (θ / 2) ^ (2 * n)) ^ (1 / (n : ℝ)) = Real.cos (θ / 2) ^ 2 := by
          rw [← Real.rpow_natCast (Real.cos (θ / 2)) (2 * n), ← Real.rpow_mul hcos_pos.le,
            ← Real.rpow_natCast (Real.cos (θ / 2)) 2]
          congr 1; push_cast; field_simp [(by positivity : (n : ℝ) ≠ 0)]
        have h3 : 1 - Real.cos (θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        rw [h1, h2, h3, Real.sqrt_sq hsin_pos.le]
      dsimp only [Function.comp_def, g]
      rw [hΦf]
      have heq : (tyryginKernel n θ) ^ p =
          (tyryginKernel n θ) ^ (p - 1) * tyryginKernel n θ := by
        rw [← Real.rpow_add_one hker_pos.ne', sub_add_cancel]
      rw [heq, tyryginKernel_apply]
      ring
  rw [hcongr, hcov, neg_neg]

private lemma branch_integral_rpow_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hS_cont : Continuous S) (hS_deriv : ∀ θ, HasDerivAt S (deriv S θ) θ)
    (hS_deriv_cont : Continuous (deriv S))
    (hSa : S a = 1) (hSb : S b = 0)
    (hS_Ioo : ∀ θ ∈ Set.Ioo a b, 0 < S θ ∧ S θ < 1)
    (hS_slope : ∀ θ ∈ Set.Ioo a b,
      0 < tyryginSlopeMajorant n (S θ) ∧ tyryginSlopeMajorant n (S θ) ≤ -deriv S θ) :
    (tyryginConst (ENNReal.ofReal p) n) ^ p ≤ ∫ θ in a..b, |deriv S θ| ^ p := by
  have hp_pos : 0 < p := by linarith
  rw [← integral_tyryginSlopeMajorant_rpow hn hp_pos]
  have hΦ_cov : ∫ θ in a..b, (tyryginSlopeMajorant n (S θ)) ^ (p - 1) * (-deriv S θ) =
      ∫ y in (0 : ℝ)..1, (tyryginSlopeMajorant n y) ^ (p - 1) := by
    have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := a) (b := b)
      (f := S) (f' := deriv S) (g := fun y ↦ (tyryginSlopeMajorant n y) ^ (p - 1))
      hS_cont.continuousOn
      (fun θ _ ↦ hS_deriv θ)
      (fun θ hθ ↦ by
        rw [min_eq_left hab.le, max_eq_right hab.le] at hθ
        linarith [(hS_slope θ hθ).1, (hS_slope θ hθ).2])
    rw [hSa, hSb, intervalIntegral.integral_symm 0 1] at hcov
    have hneg : ∫ θ in a..b, (tyryginSlopeMajorant n (S θ)) ^ (p - 1) * (-deriv S θ) =
        -(∫ θ in a..b, ((fun y ↦ (tyryginSlopeMajorant n y) ^ (p - 1)) ∘ S) θ * deriv S θ) := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]; rfl
    rw [hneg, hcov, neg_neg]
  rw [← hΦ_cov]
  have hint1 : IntervalIntegrable
      (fun θ ↦ (tyryginSlopeMajorant n (S θ)) ^ (p - 1) * (-deriv S θ)) volume a b := by
    have hcont_l : ContinuousOn
        (fun θ ↦ (tyryginSlopeMajorant n (S θ)) ^ (p - 1) * (-deriv S θ)) (Set.Icc a b) := by
      refine ContinuousOn.mul ?_ hS_deriv_cont.neg.continuousOn
      refine ((tyryginSlopeMajorant_contOn hn).comp hS_cont.continuousOn fun θ hθ ↦ ?_).rpow_const
        (fun _ _ ↦ Or.inr (by linarith))
      rcases eq_or_lt_of_le hθ.1 with rfl | h0
      · rw [hSa]; exact ⟨zero_le_one, le_rfl⟩
      · rcases eq_or_lt_of_le hθ.2 with rfl | h1
        · rw [hSb]; exact ⟨le_rfl, zero_le_one⟩
        · have hm := hS_Ioo θ ⟨h0, h1⟩
          exact ⟨hm.1.le, hm.2.le⟩
    exact hcont_l.intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun θ ↦ |deriv S θ| ^ p) volume a b :=
    (hS_deriv_cont.abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)).intervalIntegrable a b
  refine intervalIntegral.integral_mono_on hab.le hint1 hint2 fun θ hθ ↦ ?_
  rcases eq_or_lt_of_le hθ.1 with rfl | h0
  · have hΦ1 : tyryginSlopeMajorant n (S a) = 0 := by rw [hSa]; simp [tyryginSlopeMajorant]
    rw [hΦ1]
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have hle := neg_le_abs (deriv S a)
      linarith
    · rw [Real.zero_rpow (by linarith), zero_mul]
      exact Real.rpow_nonneg (abs_nonneg _) p
  · rcases eq_or_lt_of_le hθ.2 with rfl | h1
    · have hΦ0 : tyryginSlopeMajorant n (S θ) = 0 := by
        rw [hSb]
        dsimp [tyryginSlopeMajorant]
        have h1e : 1 - 1 / (2 * (n : ℝ)) ≠ 0 := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith [show 1 / (2 * (n : ℝ)) ≤ 1 / 2 by
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith]
        rw [Real.zero_rpow h1e, mul_zero, zero_mul]
      rw [hΦ0]
      rcases eq_or_lt_of_le hp with rfl | hp_gt
      · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
        have hle := neg_le_abs (deriv S θ)
        linarith
      · rw [Real.zero_rpow (by linarith), zero_mul]
        exact Real.rpow_nonneg (abs_nonneg _) p
    · have hst := hS_slope θ ⟨h0, h1⟩
      have hΦ_pos : 0 < tyryginSlopeMajorant n (S θ) := hst.1
      have hle_neg : tyryginSlopeMajorant n (S θ) ≤ -deriv S θ := hst.2
      have hle_abs : -deriv S θ ≤ |deriv S θ| := neg_le_abs _
      calc
        (tyryginSlopeMajorant n (S θ)) ^ (p - 1) * (-deriv S θ)
          ≤ (-deriv S θ) ^ (p - 1) * (-deriv S θ) := by
            have hpow_le : (tyryginSlopeMajorant n (S θ)) ^ (p - 1) ≤ (-deriv S θ) ^ (p - 1) :=
              Real.rpow_le_rpow hΦ_pos.le hle_neg (by linarith)
            exact mul_le_mul_of_nonneg_right hpow_le (by linarith)
        _ = (-deriv S θ) ^ p := by
            rw [← Real.rpow_add_one (by linarith : -deriv S θ ≠ 0), sub_add_cancel]
        _ ≤ |deriv S θ| ^ p := Real.rpow_le_rpow (by linarith) hle_abs hp_pos.le

/-- **Tyrygin's Sharp Weighted $L^p$ Reverse Markov Inequality** (finite-$p$ form): for every
$1 \le p < \infty$, $n \ge 1$, and $P \in \Pi_n$,
$\|P'(x)(1 - x^2)^{(p - 1)/(2p)}\|_{L^p[-1, 1]} \ge A_p(n)\,\|P\|_{L^\infty[-1, 1]}$. -/
public theorem tyrygin_weighted_lpNorm_ofReal_ge {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) :
    tyryginConst (ENNReal.ofReal p) n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p)))
        (ENNReal.ofReal p) (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨c, r, hc, hr, rfl⟩ := exists_fin_roots_of_mem_unitIntervalZeroClass hP
  let Q : ℝ[X] := ∏ k : Fin n, (X - C (r k) : ℝ[X])
  have hQ : Q = ∏ k : Fin n, (X - C (r k) : ℝ[X]) := rfl
  rw [lpNorm_weighted_deriv_scaling, lpNorm_eval_scaling]
  rw [← mul_assoc, mul_comm (tyryginConst (ENNReal.ofReal p) n) ‖c‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  obtain ⟨β, θ₀, hQT, hT_deriv, hmax, hT_norm, hT_pos⟩ :=
    monic_real_trig_reduction Q hr hQ
  let c₀ : ℝ := (-2 : ℝ) ^ n
  have hc₀ : c₀ ≠ 0 := pow_ne_zero n (by norm_num)
  obtain ⟨θ_left, θ_right, hθ_l_ge, hθ_l_neg, hθ_r_pos, hθ_r_le, hS0_l, hS0_r,
      hS_Ioo, hS_pos_deriv, hS_neg_deriv⟩ :=
    Real.exists_trig_slope_majorant_of_isMaxOn hn c₀ hc₀ β hmax
  let T : ℝ → ℝ := fun θ ↦ c₀ * ∏ j : Fin (2 * n), Real.sin ((θ - β j) / 2)
  let S : ℝ → ℝ := fun θ ↦ T (θ₀ + θ) / T θ₀
  have hT_ne : T θ₀ ≠ 0 := abs_pos.mp hT_pos
  have hS0 : S 0 = 1 := by simp [S, hT_ne]
  have hTd_cont : Continuous (fun θ ↦ -Q.derivative.eval (Real.cos θ) * Real.sin θ) :=
    (Q.derivative.continuous.comp Real.continuous_cos).neg.mul Real.continuous_sin
  have hT_deriv_all : ∀ θ : ℝ, HasDerivAt T (deriv T θ) θ := by
    intro θ
    have hfun : T = fun t : ℝ ↦ Q.eval (Real.cos t) := by ext t; exact (hQT t).symm
    have h1 : HasDerivAt (fun t : ℝ ↦ Q.eval (Real.cos t))
        (Q.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
      (Q.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h1' : HasDerivAt T (Q.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ := by
      rw [hfun]
      exact h1
    exact h1'.deriv ▸ h1'
  have hS_deriv_all : ∀ θ : ℝ, HasDerivAt S (deriv S θ) θ := by
    intro θ
    have hadd : HasDerivAt (fun t : ℝ ↦ θ₀ + t) 1 θ := by
      simpa using (hasDerivAt_id θ).const_add θ₀
    have hc1 := ((hT_deriv_all (θ₀ + θ)).comp θ hadd).div_const (T θ₀)
    have hc1' : HasDerivAt S (deriv T (θ₀ + θ) * 1 / T θ₀) θ := by
      simpa [Function.comp_def, S] using hc1
    exact hc1'.deriv ▸ hc1'
  have hS_cont : Continuous S :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hS_deriv_all θ).continuousAt
  have hS_deriv_cont : Continuous (deriv S) := by
    have hfun : deriv S = fun θ ↦ deriv T (θ₀ + θ) / T θ₀ := by
      ext θ
      have hadd : HasDerivAt (fun t : ℝ ↦ θ₀ + t) 1 θ := by
        simpa using (hasDerivAt_id θ).const_add θ₀
      have hc1 := ((hT_deriv_all (θ₀ + θ)).comp θ hadd).div_const (T θ₀)
      have hc1' : HasDerivAt S (deriv T (θ₀ + θ) * 1 / T θ₀) θ := by
        simpa [Function.comp_def, S] using hc1
      simpa using hc1'.deriv
    rw [hfun]
    refine Continuous.div_const ?_ _
    have hTd_eq : deriv T = fun θ ↦ -Q.derivative.eval (Real.cos θ) * Real.sin θ := by
      ext θ
      exact hT_deriv θ
    rw [hTd_eq]
    exact hTd_cont.comp (continuous_const.add continuous_id)
  have hcontW : ContinuousOn
      (fun x : ℝ ↦ ‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p)))
      (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul Q.derivative.continuous.norm.continuousOn ?_
    refine (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr ?_
    exact div_nonneg (sub_nonneg.mpr hp) (by positivity)
  rw [lpNorm_restrict_Icc_ofReal_eq hp_pos hcontW]
  have h_cov_cos : ∫ x in Set.Icc (-1 : ℝ) 1,
      ‖‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p))‖ ^ p =
      ∫ θ in (0 : ℝ)..Real.pi, |deriv T θ| ^ p := by
    have hnorm_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p))‖ ^ p =
          |Q.derivative.eval x| ^ p * (1 - x ^ 2) ^ ((p - 1) / 2) := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hpow_nn : 0 ≤ (1 - x ^ 2) ^ ((p - 1) / (2 * p)) := Real.rpow_nonneg h1x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hpow_nn), Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) hpow_nn, ← Real.rpow_mul h1x]
      congr 2
      field_simp [hp_pos.ne']
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hnorm_eq,
      integral_Icc_cos_subst]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1cos : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hT_deriv θ, abs_mul, abs_neg, abs_of_nonneg hsin_nn,
      Real.mul_rpow (abs_nonneg _) hsin_nn, h1cos,
      ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_nn]
    rcases eq_or_lt_of_le hsin_nn with hsin0 | hsin_pos
    · rw [← hsin0]
      simp [Real.zero_rpow hp_pos.ne']
    · have hp_eq : ((2 : ℕ) : ℝ) * ((p - 1) / 2) + 1 = p := by norm_num; ring
      rw [mul_assoc, ← Real.rpow_add_one hsin_pos.ne', hp_eq]
  have hT'_even : ∀ θ : ℝ, |deriv T (-θ)| ^ p = |deriv T θ| ^ p := by
    intro θ
    rw [hT_deriv (-θ), hT_deriv θ, Real.cos_neg, Real.sin_neg]
    simp
  have hT'_per : Function.Periodic (fun θ ↦ |deriv T θ| ^ p) (2 * Real.pi) := by
    intro θ
    change |deriv T (θ + 2 * Real.pi)| ^ p = |deriv T θ| ^ p
    rw [hT_deriv (θ + 2 * Real.pi), hT_deriv θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h_half_period : ∫ θ in (0 : ℝ)..Real.pi, |deriv T θ| ^ p =
      (1 / 2 : ℝ) * ∫ θ in θ_left..(θ_left + 2 * Real.pi), |deriv T (θ₀ + θ)| ^ p := by
    have h_sym :
        ∫ θ in (-Real.pi)..0, |deriv T θ| ^ p = ∫ θ in (0 : ℝ)..Real.pi, |deriv T θ| ^ p := by
      have hcomp :=
        intervalIntegral.integral_comp_neg (fun θ ↦ |deriv T θ| ^ p) (a := (0 : ℝ)) (b := Real.pi)
      simpa only [neg_zero, hT'_even] using hcomp.symm
    have h_2pi : ∫ θ in (-Real.pi)..Real.pi, |deriv T θ| ^ p =
        2 * ∫ θ in (0 : ℝ)..Real.pi, |deriv T θ| ^ p := by
      have hcont_Td : Continuous (fun θ ↦ |deriv T θ| ^ p) := by
        have hTd_eq : deriv T = fun θ ↦ -Q.derivative.eval (Real.cos θ) * Real.sin θ := by
          ext θ
          exact hT_deriv θ
        rw [hTd_eq]
        exact hTd_cont.abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_Td.intervalIntegrable (-Real.pi) 0) (hcont_Td.intervalIntegrable 0 Real.pi), h_sym,
        two_mul]
    have hshift : ∫ θ in θ_left..(θ_left + 2 * Real.pi), |deriv T (θ₀ + θ)| ^ p =
        ∫ θ in (θ₀ + θ_left)..(θ₀ + θ_left + 2 * Real.pi), |deriv T θ| ^ p := by
      have h := intervalIntegral.integral_comp_add_left (fun θ ↦ |deriv T θ| ^ p) θ₀
        (a := θ_left) (b := θ_left + 2 * Real.pi)
      simpa only [add_assoc] using h
    have hper_eq := hT'_per.intervalIntegral_add_eq (θ₀ + θ_left) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
    rw [hshift, hper_eq, h_2pi]
    ring
  have h_branch_pos : (tyryginConst (ENNReal.ofReal p) n) ^ p ≤
      ∫ θ in (0 : ℝ)..θ_right, |deriv S θ| ^ p :=
    branch_integral_rpow_ge hn hp hθ_r_pos hS_cont hS_deriv_all hS_deriv_cont hS0 hS0_r
      (fun θ hθ ↦ hS_Ioo θ (Or.inr hθ)) (fun θ hθ ↦ hS_pos_deriv θ hθ)
  have h_branch_neg : (tyryginConst (ENNReal.ofReal p) n) ^ p ≤
      ∫ θ in θ_left..0, |deriv S θ| ^ p := by
    let S_ref : ℝ → ℝ := fun θ ↦ S (-θ)
    have hS_ref_deriv : ∀ θ, HasDerivAt S_ref (-deriv S (-θ)) θ := fun θ ↦ by
      simpa [Function.comp_def, S_ref] using (hS_deriv_all (-θ)).comp θ (hasDerivAt_neg θ)
    have hS_ref_deriv_eq : ∀ θ, deriv S_ref θ = -deriv S (-θ) := fun θ ↦
      (hS_ref_deriv θ).deriv
    have hS_ref_deriv_cont : Continuous (deriv S_ref) := by
      rw [show deriv S_ref = fun θ ↦ -deriv S (-θ) by ext θ; exact hS_ref_deriv_eq θ]
      exact (hS_deriv_cont.comp continuous_neg).neg
    have hge := branch_integral_rpow_ge hn hp (neg_pos.mpr hθ_l_neg) (hS_cont.comp continuous_neg)
      (fun θ ↦ (hS_ref_deriv θ).deriv ▸ hS_ref_deriv θ) hS_ref_deriv_cont
      (by change S (-0) = 1; simpa using hS0)
      (by change S (-(-θ_left)) = 0; rw [neg_neg]; exact hS0_l)
      (fun θ hθ ↦ hS_Ioo (-θ) (Or.inl ⟨by linarith [hθ.2], neg_lt_zero.mpr hθ.1⟩))
      (fun θ hθ ↦ by
        have h := hS_neg_deriv (-θ) ⟨by linarith [hθ.2], neg_lt_zero.mpr hθ.1⟩
        change 0 < tyryginSlopeMajorant n (S (-θ)) ∧
          tyryginSlopeMajorant n (S (-θ)) ≤ -deriv S_ref θ
        rwa [hS_ref_deriv_eq θ, neg_neg])
    have hcongr : ∫ θ in (0 : ℝ)..(-θ_left), |deriv S_ref θ| ^ p =
        ∫ θ in (0 : ℝ)..(-θ_left), |deriv S (-θ)| ^ p :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [hS_ref_deriv_eq θ, abs_neg]
    have hcomp : ∫ θ in (0 : ℝ)..(-θ_left), |deriv S (-θ)| ^ p =
        ∫ θ in θ_left..0, |deriv S θ| ^ p := by
      have h := intervalIntegral.integral_comp_neg (fun θ ↦ |deriv S θ| ^ p)
        (a := (0 : ℝ)) (b := (-θ_left))
      simpa only [neg_zero, neg_neg] using h
    change (tyryginConst (ENNReal.ofReal p) n) ^ p ≤
        ∫ θ in (0 : ℝ)..(-θ_left), |deriv S_ref θ| ^ p at hge
    rwa [hcongr, hcomp] at hge
  have hS_total_ge : 2 * (tyryginConst (ENNReal.ofReal p) n) ^ p ≤
      ∫ θ in θ_left..(θ_left + 2 * Real.pi), |deriv S θ| ^ p := by
    have hcont_Sd : Continuous (fun θ ↦ |deriv S θ| ^ p) :=
      hS_deriv_cont.abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)
    have h1 := hcont_Sd.intervalIntegrable (μ := volume) θ_left 0
    have h2 := hcont_Sd.intervalIntegrable (μ := volume) 0 θ_right
    have h3 := hcont_Sd.intervalIntegrable (μ := volume) θ_right (θ_left + 2 * Real.pi)
    have hnonneg : 0 ≤ ∫ θ in θ_right..(θ_left + 2 * Real.pi), |deriv S θ| ^ p :=
      intervalIntegral.integral_nonneg (by linarith [hθ_l_ge, hθ_r_le])
        fun θ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    linarith
  have hS_T_rel : ∫ θ in θ_left..(θ_left + 2 * Real.pi), |deriv T (θ₀ + θ)| ^ p =
      |T θ₀| ^ p * ∫ θ in θ_left..(θ_left + 2 * Real.pi), |deriv S θ| ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hadd : HasDerivAt (fun t : ℝ ↦ θ₀ + t) 1 θ := by
      simpa using (hasDerivAt_id θ).const_add θ₀
    have hc1 := ((hT_deriv_all (θ₀ + θ)).comp θ hadd).div_const (T θ₀)
    have hc1' : HasDerivAt S (deriv T (θ₀ + θ) * 1 / T θ₀) θ := by
      simpa [Function.comp_def, S] using hc1
    have hSd_eq : deriv S θ = deriv T (θ₀ + θ) / T θ₀ := by
      simpa using hc1'.deriv
    rw [hSd_eq, abs_div, Real.div_rpow (abs_nonneg _) hT_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hT_pos p).ne']
  have h_int_pow : (tyryginConst (ENNReal.ofReal p) n * |T θ₀|) ^ p ≤
      ∫ x in Set.Icc (-1 : ℝ) 1,
        ‖‖Q.derivative.eval x‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p))‖ ^ p := by
    rw [h_cov_cos, h_half_period, hS_T_rel, Real.mul_rpow
      (tyryginConst_pos (by simp [hp]) hn).le hT_pos.le]
    nlinarith [Real.rpow_pos_of_pos hT_pos p]
  have hA_nn : 0 ≤ tyryginConst (ENNReal.ofReal p) n * |T θ₀| :=
    mul_nonneg (tyryginConst_pos (by simp [hp]) hn).le (abs_nonneg _)
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn p) h_int_pow (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul hA_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one, hT_norm] at h_rpow
  exact h_rpow

/-- **Tyrygin's Sharp Weighted $L^p$ Reverse Markov Inequality**
(extended-real $p \in [1, \infty]$): for every $p \in [1, \infty]$, $n \ge 1$, and $P \in \Pi_n$,
$\|P'(x)(1 - x^2)^{(1 - p^{-1})/2}\|_{L^p[-1, 1]} \ge A_p(n)\,\|P\|_{L^\infty[-1, 1]}$. -/
public theorem tyrygin_weighted_lpNorm_ge {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    tyryginConst p n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [tyryginConst_top, ENNReal.toReal_top, inv_zero, sub_zero]
    have hsqrt : (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ (1 / 2 : ℝ)) =
        fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2) := by
      ext x; rw [Real.sqrt_eq_rpow]
    rw [hsqrt]
    exact babenkoPichugov_weighted_lpNorm_top_ge hn hP
  · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    have h_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    have hexp : (1 - p.toReal⁻¹) / 2 = (p.toReal - 1) / (2 * p.toReal) := by
      field_simp [hp_pos.ne']
    rw [hexp, ← h_ofReal]
    convert tyrygin_weighted_lpNorm_ofReal_ge hp1 hn hP using 3
    rw [ENNReal.toReal_ofReal hp_pos.le]

/-- Membership of the extremal polynomial $(X + 1)^n$ in `Polynomial.unitIntervalZeroClass n`. -/
public theorem X_add_one_pow_mem_unitIntervalZeroClass (n : ℕ) :
    ((X + 1 : ℂ[X]) ^ n) ∈ unitIntervalZeroClass n := by
  refine ⟨?_, ?_⟩
  · have hdeg1 : (X + 1 : ℂ[X]).degree = 1 := degree_X_add_C 1
    rw [degree_pow, hdeg1, nsmul_eq_mul, mul_one]
  · intro z hz
    have hne : ((X + 1 : ℂ[X]) ^ n) ≠ 0 := pow_ne_zero n (X_add_C_ne_zero 1)
    rw [mem_rootSet_of_ne hne, coe_aeval_eq_eval, eval_pow, eval_add, eval_X, eval_one,
      pow_eq_zero_iff'] at hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz.1
    exact ⟨-1, ⟨le_rfl, by norm_num⟩, by simp [hz1]⟩

/-- Uniform norm of $(X + 1)^n$ on $[-1, 1]$ equals $2^n$. -/
public theorem lpNorm_X_add_one_pow_top_eq (n : ℕ) :
    lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) = (2 : ℝ) ^ n := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ))
      (Set.Icc (-1 : ℝ) 1) :=
    (((X + 1 : ℂ[X]) ^ n).continuous.comp Complex.continuous_ofReal).continuousOn
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hcont]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [eval_pow, eval_add, eval_X, eval_one, norm_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [hx.1])]
    exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) n
  · refine le_csSup (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
        ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp only [eval_pow, eval_add, eval_X, eval_one, Complex.ofReal_one, norm_pow]
    norm_num

/-- Exact extremal equality in Tyrygin's weighted $L^p$ inequality for $(X + 1)^n$
($1 \le p < \infty$, $n \ge 1$). -/
public theorem tyrygin_weighted_lpNorm_X_add_one_pow_eq {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    lpNorm (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ *
        (1 - x ^ 2) ^ ((p - 1) / (2 * p)))
        (ENNReal.ofReal p) (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      tyryginConst (ENNReal.ofReal p) n *
        lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hp_pos : 0 < p := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ *
      (1 - x ^ 2) ^ ((p - 1) / (2 * p))) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul
      ((((X + 1 : ℂ[X]) ^ n).derivative.continuous.comp
        Complex.continuous_ofReal).norm.continuousOn) ?_
    exact (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr (div_nonneg (sub_nonneg.mpr hp) (by positivity))
  rw [lpNorm_restrict_Icc_ofReal_eq hp_pos hcont, lpNorm_X_add_one_pow_top_eq n]
  have hcov : ∫ x in Set.Icc (-1 : ℝ) 1,
      ‖‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p))‖ ^ p =
      ((2 : ℝ) ^ n) ^ p * ∫ θ in (0 : ℝ)..Real.pi, (tyryginKernel n θ) ^ p := by
    have hfn : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ ((p - 1) / (2 * p))‖ ^ p =
          ((n : ℝ) * (x + 1) ^ (n - 1)) ^ p * (1 - x ^ 2) ^ ((p - 1) / 2) := by
      intro x hx
      have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [norm_eval_X_add_one_pow_deriv hx1, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1x _)),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg h1x _), ← Real.rpow_mul h1x]
      congr 2
      field_simp [hp_pos.ne']
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hfn,
      integral_Icc_cos_subst, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have h1cos : 1 - Real.cos θ ^ 2 = (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2 := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [h] at hsc
      linarith
    have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    rw [h1cos, hsin_eq, ← Real.rpow_natCast (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    rcases eq_or_lt_of_le (mul_nonneg (mul_nonneg zero_le_two hsin_nn) hcos_nn) with h0 | hpos
    · have hsc0 : Real.sin (θ / 2) * Real.cos (θ / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hsc0 with hs0 | hc0
      · rw [hs0, tyryginKernel_apply, hs0]
        simp [Real.zero_rpow hp_pos.ne']
      · have hcos1 : Real.cos θ + 1 = 2 * Real.cos (θ / 2) ^ 2 := by
          have h := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at h
          linarith
        have h2n1 : 2 * n - 1 ≠ 0 := by omega
        rw [tyryginKernel_apply, hcos1, hc0]
        simp [zero_pow h2n1, Real.zero_rpow hp_pos.ne']
    · have h2p : ((2 : ℕ) : ℝ) * ((p - 1) / 2) + 1 = p := by norm_num; ring
      rw [mul_assoc, ← Real.rpow_add_one hpos.ne', h2p]
      have hker_nn : 0 ≤ tyryginKernel n θ := tyryginKernel_nonneg ⟨hθ.1, hθ.2⟩
      have hcos_p : 0 ≤ (n : ℝ) * (Real.cos θ + 1) ^ (n - 1) := by
        have : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
        positivity
      rw [← Real.mul_rpow hcos_p hpos.le, X_add_one_pow_deriv_cos_eq hn,
        Real.mul_rpow (by positivity) hker_nn]
  rw [hcov, integral_tyryginKernel_rpow hn hp_pos, Real.mul_rpow (by positivity)
    (Real.rpow_nonneg (tyryginConst_pos (by simp [hp]) hn).le p),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (tyryginConst_pos (by simp [hp]) hn).le,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one, mul_comm]

/-- Exact extremal equality in the Babenko–Pichugov weighted $L^\infty$ inequality for $(X + 1)^n$
($n \ge 1$). -/
public theorem babenkoPichugov_weighted_lpNorm_top_X_add_one_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    lpNorm (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      babenkoPichugovConst n *
        lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcontW : ContinuousOn
      (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2))
      (Set.Icc (-1 : ℝ) 1) :=
    ContinuousOn.mul
      ((((X + 1 : ℂ[X]) ^ n).derivative.continuous.comp
        Complex.continuous_ofReal).norm.continuousOn)
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hcontW, lpNorm_X_add_one_pow_top_eq n]
  have h_eval : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        x = Real.cos θ ∧
        ‖‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)‖ =
          2 ^ n * tyryginKernel n θ := by
    intro x hx
    refine ⟨Real.arccos x, ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩,
      (Real.cos_arccos hx.1 hx.2).symm, ?_⟩
    set θ := Real.arccos x
    have hcos_θ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hsin_θ : Real.sin θ = √(1 - x ^ 2) := by rw [Real.sin_arccos]
    have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
      norm_eval_X_add_one_pow_deriv hx1, ← hsin_θ, ← hcos_θ,
      show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)]
    exact X_add_one_pow_deriv_cos_eq hn
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨θ, _, _, heq⟩ := h_eval x hx
    dsimp only
    rw [heq, mul_comm (babenkoPichugovConst n) ((2 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left (tyryginKernel_le_babenkoPichugovConst hn θ) (by positivity)
  · obtain ⟨θ₀, hθ0_mem, hθ0_eq⟩ := exists_tyryginKernel_eq_babenkoPichugovConst hn
    let x₀ : ℝ := Real.cos θ₀
    have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    obtain ⟨θ', hθ'_mem, hcos', heq⟩ := h_eval x₀ hx₀_mem
    have hθ'_eq : θ' = θ₀ := by
      have h1 : Real.cos θ' = Real.cos θ₀ := by linarith
      have h2 := congrArg Real.arccos h1
      rwa [Real.arccos_cos hθ'_mem.1 hθ'_mem.2, Real.arccos_cos hθ0_mem.1 hθ0_mem.2] at h2
    rw [hθ'_eq, hθ0_eq] at heq
    rw [mul_comm (babenkoPichugovConst n) ((2 : ℝ) ^ n), ← heq]
    exact le_csSup (isCompact_Icc.image_of_continuousOn hcontW.norm).bddAbove ⟨x₀, hx₀_mem, rfl⟩

end Polynomial
