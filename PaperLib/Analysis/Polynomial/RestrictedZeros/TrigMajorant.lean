module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Trigonometric Slope Majorant for Real-Zero Trigonometric Polynomials

Sharp pointwise derivative lower bound on normalized shifts of degree-$2n$ real-zero
trigonometric polynomials $T(\theta) = c_0 \prod_{j=1}^{2n} \sin((\theta - \beta_j)/2)$ around
a global maximum $|T(\theta_0)| = \max_{\theta \in \mathbb{R}} |T(\theta)|$.

## Main declarations

- `Real.exists_trig_slope_majorant_of_isMaxOn`: existence of adjacent zeros
  $-\pi \le \theta_- < 0 < \theta_+ \le \pi$ of $S(\theta) = T(\theta_0 + \theta)/T(\theta_0)$
  with $0 < S(\theta) < 1$ on $(\theta_-, 0) \cup (0, \theta_+)$ and the pointwise slope majorant
  $\pm S'(\theta) \ge n S(\theta)^{1 - 1/(2n)} \sqrt{1 - S(\theta)^{1/n}}$.

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

private lemma shifted_trig_formula {n : ℕ} (c₀ : ℝ) (β : Fin (2 * n) → ℝ) (θ₀ : ℝ)
    (hT0 : c₀ * ∏ j : Fin (2 * n), sin ((θ₀ - β j) / 2) ≠ 0) :
    ∃ u : Fin (2 * n) → ℝ, (∀ j, u j ∈ Set.Ioo 0 π) ∧
      ∀ θ : ℝ, (c₀ * ∏ j : Fin (2 * n), sin ((θ₀ + θ - β j) / 2)) /
          (c₀ * ∏ j : Fin (2 * n), sin ((θ₀ - β j) / 2)) =
        ∏ j : Fin (2 * n), sin (u j - θ / 2) / sin (u j) := by
  have hc0 : c₀ ≠ 0 := fun h ↦ hT0 (by simp [h])
  have hsin0 : ∀ j : Fin (2 * n), sin ((θ₀ - β j) / 2) ≠ 0 := fun j h ↦
    hT0 (by rw [Finset.prod_eq_zero (Finset.mem_univ j) h, mul_zero])
  have hquot_eq : ∀ j : Fin (2 * n), ∃ u ∈ Set.Ioo 0 π,
      ∀ θ : ℝ, sin ((θ₀ + θ - β j) / 2) / sin ((θ₀ - β j) / 2) = sin (u - θ / 2) / sin u := by
    intro j
    set α : ℝ := β j - θ₀
    let k : ℤ := ⌊α / (2 * π)⌋
    let γ : ℝ := α - k * (2 * π)
    have hγ0 : 0 ≤ γ := Int.sub_floor_div_mul_nonneg α (by positivity)
    have hγ2π : γ < 2 * π := Int.sub_floor_div_mul_lt α (by positivity)
    have hγ_ne : γ ≠ 0 := by
      intro h0
      have hα_eq : α = k * (2 * π) := by linarith [show γ = α - k * (2 * π) from rfl]
      have hsin_eq : sin ((θ₀ - β j) / 2) = 0 := by
        have : (θ₀ - β j) / 2 = (-k : ℤ) * π := by
          have : α = β j - θ₀ := rfl
          push_cast; linarith
        rw [this, sin_int_mul_pi]
      exact hsin0 j hsin_eq
    refine ⟨γ / 2, ⟨by positivity, by linarith⟩, fun θ ↦ ?_⟩
    have h1 : (θ₀ + θ - β j) / 2 = -((γ / 2 - θ / 2) + k * π) := by
      have : γ = α - k * (2 * π) := rfl
      have : α = β j - θ₀ := rfl
      linarith
    have h2 : (θ₀ - β j) / 2 = -(γ / 2 + k * π) := by
      have : γ = α - k * (2 * π) := rfl
      have : α = β j - θ₀ := rfl
      linarith
    rw [h1, h2, sin_neg, sin_neg, neg_div_neg_eq, sin_add_int_mul_pi, sin_add_int_mul_pi]
    have hpow : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    rw [mul_div_mul_left _ _ hpow]
  choose u hu_mem hu_eq using hquot_eq
  refine ⟨u, hu_mem, fun θ ↦ ?_⟩
  rw [mul_div_mul_left _ _ hc0, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ hu_eq j θ

private lemma hasDerivAt_trig_ratio_prod {n : ℕ} (u : Fin (2 * n) → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ j : Fin (2 * n), sin (u j - t / 2) / sin (u j))
      (-(1 / 2 : ℝ) * ∑ j : Fin (2 * n),
        (∏ k ∈ Finset.univ.erase j, sin (u k - θ / 2) / sin (u k)) *
          (cos (u j - θ / 2) / sin (u j))) θ := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n))),
      HasDerivAt (fun t : ℝ ↦ sin (u j - t / 2) / sin (u j))
        (-(1 / 2 : ℝ) * (cos (u j - θ / 2) / sin (u j))) θ := by
    intro j _
    have hlin : HasDerivAt (fun t : ℝ ↦ u j - t / 2) (-(1 / 2 : ℝ)) θ := by
      simpa using ((hasDerivAt_id θ).div_const 2).const_sub (u j)
    have hsin : HasDerivAt (fun t : ℝ ↦ sin (u j - t / 2))
        (cos (u j - θ / 2) * -(1 / 2 : ℝ)) θ := by
      simpa [Function.comp_def] using (hasDerivAt_sin (u j - θ / 2)).comp θ hlin
    have hdiv := hsin.div_const (sin (u j))
    convert hdiv using 1
    ring
  have hprod := HasDerivAt.fun_finsetProd hterm
  convert hprod using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  ring

private lemma trig_slope_right_step {n : ℕ} (hn : 1 ≤ n) (u' : Fin (2 * n) → ℝ)
    (hu'_mem : ∀ j, u' j ∈ Set.Ioo 0 π)
    (hcot' : ∑ j : Fin (2 * n), cos (u' j) / sin (u' j) = 0)
    {θ_r : ℝ} (hθ_r_le : ∀ j, θ_r / 2 ≤ u' j) (hθ_r_pi : θ_r ≤ π)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 θ_r) :
    let S' : ℝ → ℝ := fun t ↦ ∏ j : Fin (2 * n), sin (u' j - t / 2) / sin (u' j)
    (0 < S' θ ∧ S' θ < 1) ∧
    0 < n * S' θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S' θ ^ (1 / (n : ℝ))) ∧
    n * S' θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S' θ ^ (1 / (n : ℝ))) ≤ -deriv S' θ := by
  intro S'
  have hu'_sin_pos : ∀ j, 0 < sin (u' j) := fun j ↦
    sin_pos_of_pos_of_lt_pi (hu'_mem j).1 (hu'_mem j).2
  have hu'_sin_ne : ∀ j, sin (u' j) ≠ 0 := fun j ↦ (hu'_sin_pos j).ne'
  set t : ℝ := θ / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [hθ.1]
  have ht_lt_pi2 : t < π / 2 := by dsimp [t]; linarith [hθ.2, hθ_r_pi]
  have hcos_t : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht_lt_pi2⟩
  have hsin_t : 0 < sin t := sin_pos_of_pos_of_lt_pi ht_pos (by linarith [pi_pos])
  let s : ℝ := sin t / cos t
  have hs_pos : 0 < s := div_pos hsin_t hcos_t
  let c : Fin (2 * n) → ℝ := fun j ↦ cos (u' j) / sin (u' j)
  let w : Fin (2 * n) → ℝ := fun j ↦ 1 - c j * s
  have hw_eq : ∀ j, w j = sin (u' j - t) / (sin (u' j) * cos t) := by
    intro j
    dsimp [w, c, s]
    rw [sin_sub]
    field_simp [(hu'_sin_pos j).ne', hcos_t.ne']
  have hw_pos : ∀ j, 0 < w j := by
    intro j
    rw [hw_eq j]
    have h1 : 0 < u' j - t := by
      have := hθ_r_le j
      dsimp [t]; linarith [hθ.2]
    have h2 : u' j - t < π := by linarith [(hu'_mem j).2]
    exact div_pos (sin_pos_of_pos_of_lt_pi h1 h2) (mul_pos (hu'_sin_pos j) hcos_t)
  have hsum_w : ∑ j : Fin (2 * n), w j = 2 * n := by
    have : ∑ j : Fin (2 * n), (1 - c j * s) =
        (∑ _j : Fin (2 * n), (1 : ℝ)) - (∑ j : Fin (2 * n), c j) * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
    rw [show (fun j ↦ w j) = fun j ↦ 1 - c j * s from rfl, this, hcot', zero_mul, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]
  have hr_sq' : (1 / cos t) ^ 2 = 1 + s ^ 2 := by
    dsimp [s]
    have hsc := sin_sq_add_cos_sq t
    field_simp [hcos_t.ne']
    linarith
  let r : ℝ := 1 / cos t
  have hr_gt : 1 < r := by
    dsimp [r]
    rw [one_lt_div hcos_t]
    have := sin_sq_add_cos_sq t
    nlinarith [sq_pos_of_pos hsin_t]
  have hs_eq_sqrt : s = √(r ^ 2 - 1) := by
    have : r ^ 2 - 1 = s ^ 2 := by linarith [hr_sq']
    rw [this, sqrt_sq hs_pos.le]
  have hS'_factor : S' θ = (cos t) ^ (2 * n) * ∏ j : Fin (2 * n), w j := by
    dsimp [S']
    have hfac : ∀ j, sin (u' j - θ / 2) / sin (u' j) = cos t * w j := by
      intro j
      rw [hw_eq j, show θ / 2 = t from rfl]
      field_simp [(hu'_sin_pos j).ne', hcos_t.ne']
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set y : ℝ := S' θ
  have hy_pos : 0 < y := by
    rw [hS'_factor]
    exact mul_pos (pow_pos hcos_t _) (Finset.prod_pos fun j _ ↦ hw_pos j)
  have hN_pos : (0 : ℝ) < 2 * n := by positivity
  have hamgm1 : ∏ j : Fin (2 * n), w j ≤ 1 := by
    let wt : Fin (2 * n) → ℝ := fun _ ↦ 1 / (2 * (n : ℝ))
    have hwt_nn : ∀ j ∈ Finset.univ, 0 ≤ wt j := fun _ _ ↦ by positivity
    have hwt_sum : ∑ j : Fin (2 * n), wt j = 1 := by
      simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    have ham := geom_mean_le_arith_mean_weighted Finset.univ wt w hwt_nn hwt_sum
      (fun j _ ↦ (hw_pos j).le)
    have hprod_rpow : ∏ j : Fin (2 * n), w j ^ wt j =
        (∏ j : Fin (2 * n), w j) ^ (1 / (2 * (n : ℝ))) := by
      rw [← finsetProd_rpow Finset.univ w (fun j _ ↦ (hw_pos j).le)]
    have hsum_wt : ∑ j : Fin (2 * n), wt j * w j = 1 := by
      rw [← Finset.mul_sum]
      change (1 / (2 * (n : ℝ))) * ∑ j : Fin (2 * n), w j = 1
      rw [hsum_w]
      field_simp
    rw [hprod_rpow, hsum_wt] at ham
    have hle_pow := rpow_le_rpow (rpow_nonneg (Finset.prod_nonneg fun j _ ↦ (hw_pos j).le) _)
      ham (by positivity : (0 : ℝ) ≤ 2 * n)
    rwa [one_rpow, ← rpow_mul (Finset.prod_nonneg fun j _ ↦ (hw_pos j).le),
      one_div_mul_cancel hN_pos.ne', rpow_one] at hle_pow
  have hy_lt : y < 1 := by
    rw [hS'_factor]
    have hcos_lt : cos t ^ (2 * n) < 1 := by
      have hcos_lt1 : cos t < 1 := by
        have := sin_sq_add_cos_sq t
        nlinarith [sq_pos_of_pos hsin_t]
      exact pow_lt_one₀ hcos_t.le hcos_lt1 (by omega)
    calc
      cos t ^ (2 * n) * ∏ j : Fin (2 * n), w j ≤ cos t ^ (2 * n) * 1 := by gcongr
      _ = cos t ^ (2 * n) := mul_one _
      _ < 1 := hcos_lt
  let A : ℝ := y ^ (-(1 / (2 * (n : ℝ))))
  have hA_pos : 0 < A := rpow_pos_of_pos hy_pos _
  have hA_pow : A ^ (2 * (n : ℝ)) = y⁻¹ := by
    dsimp [A]
    rw [← rpow_mul hy_pos.le, neg_mul, one_div_mul_cancel hN_pos.ne', rpow_neg_one]
  have hA_ge_r : r ≤ A := by
    have hpow_le : r ^ (2 * n) ≤ y⁻¹ := by
      have hr_pow : r ^ (2 * n) = (cos t ^ (2 * n))⁻¹ := by
        dsimp [r]; rw [one_div, inv_pow]
      rw [hr_pow, hS'_factor]
      have h1 : cos t ^ (2 * n) * ∏ j : Fin (2 * n), w j ≤ cos t ^ (2 * n) := by
        simpa using mul_le_mul_of_nonneg_left hamgm1 (pow_nonneg hcos_t.le (2 * n))
      exact inv_anti₀ (mul_pos (pow_pos hcos_t _) (Finset.prod_pos fun j _ ↦ hw_pos j)) h1
    have hr_rpow : r ^ (2 * (n : ℝ)) ≤ A ^ (2 * (n : ℝ)) := by
      rw [hA_pow]
      convert hpow_le using 1
      rw [← rpow_natCast r (2 * n)]
      push_cast; rfl
    exact (rpow_le_rpow_iff (by positivity) hA_pos.le hN_pos).mp hr_rpow
  have hA_gt_one : 1 < A := lt_of_lt_of_le hr_gt hA_ge_r
  have hS'_deriv := hasDerivAt_trig_ratio_prod u' θ
  have hderiv_val : -deriv S' θ =
      (n : ℝ) * y * ((1 + s ^ 2) / s * ((1 / (2 * (n : ℝ))) * ∑ j : Fin (2 * n), (w j)⁻¹) -
        1 / s) := by
    rw [hS'_deriv.deriv]
    have hprod_ne : ∀ j : Fin (2 * n),
        (∏ k ∈ Finset.univ.erase j, sin (u' k - θ / 2) / sin (u' k)) *
          (cos (u' j - θ / 2) / sin (u' j)) =
          y * (cos (u' j - t) / sin (u' j - t)) := by
      intro j
      have hsin_ujt : sin (u' j - t) ≠ 0 := by
        have h1 : 0 < u' j - t := by
          have := hθ_r_le j; dsimp [t]; linarith [hθ.2]
        have h2 : u' j - t < π := by linarith [(hu'_mem j).2]
        exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
      have hy_split : y = (sin (u' j - θ / 2) / sin (u' j)) *
          ∏ k ∈ Finset.univ.erase j, sin (u' k - θ / 2) / sin (u' k) := by
        dsimp [y, S']
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [hy_split, show θ / 2 = t from rfl]
      field_simp [hu'_sin_ne j, hsin_ujt]
    have hcot_term : ∀ j : Fin (2 * n),
        cos (u' j - t) / sin (u' j - t) = (c j + s) / (1 - c j * s) := by
      intro j
      have hsin_ujt : sin (u' j - t) ≠ 0 := by
        have h1 : 0 < u' j - t := by
          have := hθ_r_le j; dsimp [t]; linarith [hθ.2]
        have h2 : u' j - t < π := by linarith [(hu'_mem j).2]
        exact (sin_pos_of_pos_of_lt_pi h1 h2).ne'
      have hwj : 1 - c j * s ≠ 0 := (hw_pos j).ne'
      dsimp [c, s] at hwj ⊢
      rw [cos_sub, sin_sub]
      field_simp [hu'_sin_ne j, hcos_t.ne', hsin_ujt]
    have hsplit_term : ∀ j : Fin (2 * n),
        (c j + s) / (1 - c j * s) = ((1 + s ^ 2) / s) * (w j)⁻¹ - 1 / s := by
      intro j
      have hwj : w j ≠ 0 := (hw_pos j).ne'
      have hc_eq : c j = (1 - w j) / s := by dsimp [w]; field_simp [hs_pos.ne']; ring
      rw [show 1 - c j * s = w j from rfl, hc_eq]
      field_simp [hs_pos.ne', hwj]
      ring
    simp_rw [hprod_ne, hcot_term, hsplit_term]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hN_pos.ne']
  have hamgm2 : A * r⁻¹ ≤ (1 / (2 * (n : ℝ))) * ∑ j : Fin (2 * n), (w j)⁻¹ := by
    let wt : Fin (2 * n) → ℝ := fun _ ↦ 1 / (2 * (n : ℝ))
    have hwt_nn : ∀ j ∈ Finset.univ, 0 ≤ wt j := fun _ _ ↦ by positivity
    have hwt_sum : ∑ j : Fin (2 * n), wt j = 1 := by
      simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    have ham := geom_mean_le_arith_mean_weighted Finset.univ wt (fun j ↦ (w j)⁻¹)
      hwt_nn hwt_sum (fun j _ ↦ (inv_pos.mpr (hw_pos j)).le)
    have hprod_eq : ∏ j : Fin (2 * n), ((w j)⁻¹) ^ wt j = A * r⁻¹ := by
      have hprod_rpow_inv : ∏ j : Fin (2 * n), ((w j)⁻¹) ^ (1 / (2 * (n : ℝ))) =
          (∏ j : Fin (2 * n), (w j)⁻¹) ^ (1 / (2 * (n : ℝ))) := by
        rw [← Real.finsetProd_rpow Finset.univ (fun j ↦ (w j)⁻¹)
          (fun j _ ↦ (inv_pos.mpr (hw_pos j)).le) (1 / (2 * (n : ℝ)))]
      have hprod_inv : ∏ j : Fin (2 * n), (w j)⁻¹ = (∏ j : Fin (2 * n), w j)⁻¹ :=
        Finset.prod_inv_distrib (f := w)
      have hprod_w : ∏ j : Fin (2 * n), w j = y * r ^ (2 * n) := by
        rw [hS'_factor]
        have hrcos : cos t ^ (2 * n) * r ^ (2 * n) = 1 := by
          dsimp [r]; rw [← mul_pow, mul_one_div_cancel hcos_t.ne', one_pow]
        calc
          ∏ j : Fin (2 * n), w j = 1 * ∏ j : Fin (2 * n), w j := (one_mul _).symm
          _ = (cos t ^ (2 * n) * r ^ (2 * n)) * ∏ j : Fin (2 * n), w j := by rw [hrcos]
          _ = (cos t ^ (2 * n) * ∏ j : Fin (2 * n), w j) * r ^ (2 * n) := by ring
      change ∏ j : Fin (2 * n), ((w j)⁻¹) ^ (1 / (2 * (n : ℝ))) = A * r⁻¹
      rw [hprod_rpow_inv, hprod_inv, hprod_w, mul_inv,
        mul_rpow (inv_nonneg.mpr hy_pos.le) (by positivity)]
      congr 1
      · rw [inv_rpow hy_pos.le, ← rpow_neg hy_pos.le]
      · rw [← rpow_natCast r (2 * n), inv_rpow (by positivity),
          ← rpow_mul (by positivity)]
        push_cast
        rw [mul_one_div_cancel hN_pos.ne', rpow_one]
    have hsum_eq : ∑ j : Fin (2 * n), wt j * (w j)⁻¹ =
        (1 / (2 * (n : ℝ))) * ∑ j : Fin (2 * n), (w j)⁻¹ := by
      rw [← Finset.mul_sum]
    rwa [hprod_eq, hsum_eq] at ham
  have hAr_bound : √(A ^ 2 - 1) ≤ (A * r - 1) / s := by
    have hA2_pos : 0 ≤ A ^ 2 - 1 := by nlinarith [hA_gt_one]
    have hAr_pos : 0 < A * r - 1 := by nlinarith [hA_ge_r, hr_gt]
    rw [hs_eq_sqrt, le_div_iff₀ (sqrt_pos.mpr (by nlinarith [hr_gt])), ← sqrt_mul hA2_pos]
    have hsq_le : (A ^ 2 - 1) * (r ^ 2 - 1) ≤ (A * r - 1) ^ 2 := by
      have : (A * r - 1) ^ 2 - (A ^ 2 - 1) * (r ^ 2 - 1) = (A - r) ^ 2 := by ring
      linarith [sq_nonneg (A - r)]
    exact sqrt_le_iff.mpr ⟨hAr_pos.le, hsq_le⟩
  have hA2_eq : A ^ 2 = y ^ (-(1 / (n : ℝ))) := by
    dsimp [A]
    rw [← rpow_natCast, ← rpow_mul hy_pos.le]
    push_cast; congr 1; ring
  have h_target_pos :
      0 < n * y ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - y ^ (1 / (n : ℝ))) := by
    have hy_pow_pos : 0 < y ^ (1 - 1 / (2 * (n : ℝ))) := rpow_pos_of_pos hy_pos _
    have hy_pow_lt : y ^ (1 / (n : ℝ)) < 1 := rpow_lt_one hy_pos.le hy_lt (by positivity)
    exact mul_pos (mul_pos (by positivity) hy_pow_pos) (sqrt_pos.mpr (sub_pos.mpr hy_pow_lt))
  have h_target_eq :
      n * y ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - y ^ (1 / (n : ℝ))) =
        (n : ℝ) * y * √(A ^ 2 - 1) := by
    have hy_inv_eq : y ^ (-(1 / (2 * (n : ℝ)))) * y ^ (1 / (2 * (n : ℝ))) = 1 := by
      rw [← rpow_add hy_pos, neg_add_cancel, rpow_zero]
    have h1 : y ^ (1 - 1 / (2 * (n : ℝ))) = y * y ^ (-(1 / (2 * (n : ℝ)))) := by
      rw [sub_eq_add_neg, rpow_add hy_pos, rpow_one]
    have h2 : √(1 - y ^ (1 / (n : ℝ))) = y ^ (1 / (2 * (n : ℝ))) * √(A ^ 2 - 1) := by
      rw [hA2_eq]
      have hpos_pow : 0 < y ^ (1 / (2 * (n : ℝ))) := rpow_pos_of_pos hy_pos _
      rw [← sqrt_sq hpos_pow.le, ← sqrt_mul (sq_nonneg _)]
      congr 1
      have hsq : (y ^ (1 / (2 * (n : ℝ)))) ^ 2 = y ^ (1 / (n : ℝ)) := by
        rw [← rpow_natCast, ← rpow_mul hy_pos.le]
        push_cast; congr 1; ring
      rw [mul_sub, mul_one, hsq, ← rpow_add hy_pos, add_neg_cancel, rpow_zero]
    rw [h1, h2]
    calc
      n * (y * y ^ (-(1 / (2 * (n : ℝ))))) * (y ^ (1 / (2 * (n : ℝ))) * √(A ^ 2 - 1)) =
          n * y * ((y ^ (-(1 / (2 * (n : ℝ)))) * y ^ (1 / (2 * (n : ℝ)))) * √(A ^ 2 - 1)) := by
        ring
      _ = n * y * √(A ^ 2 - 1) := by rw [hy_inv_eq, one_mul]
  have h_deriv_ge : (n : ℝ) * y * √(A ^ 2 - 1) ≤ -deriv S' θ := by
    rw [hderiv_val]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      √(A ^ 2 - 1) ≤ (A * r - 1) / s := hAr_bound
      _ = (r ^ 2 / s) * (A * r⁻¹) - 1 / s := by
        have hr_ne : r ≠ 0 := by positivity
        field_simp [hs_pos.ne', hr_ne]
      _ ≤ ((1 + s ^ 2) / s) * ((1 / (2 * (n : ℝ))) *
            ∑ j : Fin (2 * n), (w j)⁻¹) - 1 / s := by
        rw [← hr_sq']
        have hnonneg : 0 ≤ r ^ 2 / s := by positivity
        linarith [mul_le_mul_of_nonneg_left hamgm2 hnonneg]
  exact ⟨⟨hy_pos, hy_lt⟩, h_target_pos, h_target_eq ▸ h_deriv_ge⟩

/-- **Pointwise Trigonometric Slope Majorant for Real-Zero Trigonometric Polynomials**:
for any $n \ge 1$, real shifts $\beta_1, \dots, \beta_{2n}$, nonzero $c_0 \in \mathbb{R}$, and
global maximizer $\theta_0$ of $|T(\theta)|$ for
$T(\theta) = c_0 \prod_{j=1}^{2n} \sin((\theta - \beta_j)/2)$, the normalized shift
$S(\theta) = T(\theta_0 + \theta) / T(\theta_0)$ vanishes at endpoints
$-\pi \le \theta_- < 0 < \theta_+ \le \pi$, satisfies $0 < S(\theta) < 1$ on
$(\theta_-, 0) \cup (0, \theta_+)$, and obeys the pointwise slope lower bound
$n S(\theta)^{1 - 1/(2n)} \sqrt{1 - S(\theta)^{1/n}}$ on both $(\theta_-, 0)$ (with $+S'(\theta)$)
and $(0, \theta_+)$ (with $-S'(\theta)$). -/
theorem exists_trig_slope_majorant_of_isMaxOn {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ) (hc₀ : c₀ ≠ 0)
    (β : Fin (2 * n) → ℝ) {θ₀ : ℝ}
    (hmax : IsMaxOn (fun θ ↦ |c₀ * ∏ j : Fin (2 * n), sin ((θ - β j) / 2)|) Set.univ θ₀) :
    let T : ℝ → ℝ := fun θ ↦ c₀ * ∏ j : Fin (2 * n), sin ((θ - β j) / 2)
    let S : ℝ → ℝ := fun θ ↦ T (θ₀ + θ) / T θ₀
    ∃ θ_left θ_right : ℝ,
      -π ≤ θ_left ∧ θ_left < 0 ∧ 0 < θ_right ∧ θ_right ≤ π ∧
      S θ_left = 0 ∧ S θ_right = 0 ∧
      (∀ θ ∈ Set.Ioo θ_left 0 ∪ Set.Ioo 0 θ_right, 0 < S θ ∧ S θ < 1) ∧
      (∀ θ ∈ Set.Ioo 0 θ_right,
        0 < n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ∧
        n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ≤ -deriv S θ) ∧
      (∀ θ ∈ Set.Ioo θ_left 0,
        0 < n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ∧
        n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ≤ deriv S θ) := by
  intro T S
  have hT0_ne : T θ₀ ≠ 0 := by
    intro h0
    have hT_zero : ∀ θ : ℝ, T θ = 0 := fun θ ↦ by
      have hle : |T θ| ≤ |T θ₀| := hmax (Set.mem_univ θ)
      rw [h0, abs_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    let bad : Set ℝ := ⋃ j : Fin (2 * n), {θ : ℝ | sin ((θ - β j) / 2) = 0}
    have hbad_finite : (bad ∩ Set.Ioo 0 (2 * π)).Finite := by
      rw [Set.iUnion_inter]
      refine Set.finite_iUnion fun j ↦ ?_
      have hfin : ({θ : ℝ | sin ((θ - β j) / 2) = 0} ∩ Set.Ioo 0 (2 * π)).Subsingleton := by
        intro θ₁ ⟨h1, hθ1⟩ θ₂ ⟨h2, hθ2⟩
        obtain ⟨k₁, hk1⟩ := sin_eq_zero_iff.mp h1
        obtain ⟨k₂, hk2⟩ := sin_eq_zero_iff.mp h2
        have hdiff_lt : |((k₁ : ℝ) - k₂)| < 1 := by
          have : ((k₁ : ℝ) - k₂) * (2 * π) = θ₁ - θ₂ := by linarith
          rw [abs_lt]
          constructor <;> nlinarith [pi_pos, hθ1.1, hθ1.2, hθ2.1, hθ2.2]
        have hk_eq : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · have : (k₁ : ℝ) - k₂ ≤ -1 := by exact_mod_cast (by omega : k₁ - k₂ ≤ -1)
            linarith [(abs_lt.mp hdiff_lt).1]
          · exact heq
          · have : 1 ≤ (k₁ : ℝ) - k₂ := by exact_mod_cast (by omega : 1 ≤ k₁ - k₂)
            linarith [(abs_lt.mp hdiff_lt).2]
        have : θ₁ - θ₂ = ((k₁ : ℝ) - k₂) * (2 * π) := by linarith
        rw [hk_eq, sub_self, zero_mul] at this
        linarith
      exact hfin.finite
    have hdiff : (Set.Ioo (0 : ℝ) (2 * π) \ bad).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hsub : Set.Ioo (0 : ℝ) (2 * π) ⊆ bad ∩ Set.Ioo 0 (2 * π) :=
        Set.subset_inter hne Set.Subset.rfl
      exact (Set.Ioo_infinite (by positivity : (0 : ℝ) < 2 * π)) (hbad_finite.subset hsub)
    obtain ⟨θ, _, hθ_not_bad⟩ := hdiff
    have hTj : ∀ j : Fin (2 * n), sin ((θ - β j) / 2) ≠ 0 := by
      intro j hj
      exact hθ_not_bad (Set.mem_iUnion.mpr ⟨j, hj⟩)
    exact hc₀ (by
      have := hT_zero θ
      dsimp [T] at this
      rw [mul_eq_zero, Finset.prod_eq_zero_iff] at this
      rcases this with rfl | ⟨j, _, hj⟩
      · exact rfl
      · exact False.elim (hTj j hj))
  obtain ⟨u, hu_mem, hS_eq⟩ := shifted_trig_formula c₀ β θ₀ hT0_ne
  have hu_sin_pos : ∀ j, 0 < sin (u j) := fun j ↦ sin_pos_of_pos_of_lt_pi (hu_mem j).1 (hu_mem j).2
  have hu_sin_ne : ∀ j, sin (u j) ≠ 0 := fun j ↦ (hu_sin_pos j).ne'
  have hS_fun : S = fun θ ↦ ∏ j : Fin (2 * n), sin (u j - θ / 2) / sin (u j) := funext hS_eq
  have hS_max : IsMaxOn (fun θ ↦ |S θ|) Set.univ 0 := by
    intro θ _
    dsimp [S]
    rw [add_zero, div_self hT0_ne, abs_one, abs_div]
    exact (div_le_one (abs_pos.mpr hT0_ne)).mpr (hmax (Set.mem_univ _))
  have hS_deriv : ∀ θ : ℝ, HasDerivAt S
      (-(1 / 2 : ℝ) * ∑ j : Fin (2 * n),
        (∏ k ∈ Finset.univ.erase j, sin (u k - θ / 2) / sin (u k)) *
          (cos (u j - θ / 2) / sin (u j))) θ := by
    intro θ
    rw [hS_fun]
    exact hasDerivAt_trig_ratio_prod u θ
  have hcot_sum : ∑ j : Fin (2 * n), cos (u j) / sin (u j) = 0 := by
    have hS0 : S 0 = 1 := by simp [S, hT0_ne]
    have hlocal : IsLocalMax S 0 := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      have h1 : |S θ| ≤ |S 0| := hS_max (Set.mem_univ θ)
      rw [hS0, abs_one] at h1
      exact (le_abs_self (S θ)).trans (h1.trans_eq hS0.symm)
    have hd0 := hlocal.hasDerivAt_eq_zero (hS_deriv 0)
    simp only [sub_zero, zero_div, div_self (hu_sin_ne _), Finset.prod_const_one, one_mul,
      neg_mul, neg_eq_zero, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hd0
    exact hd0
  have hne_fin : (Finset.univ : Finset (Fin (2 * n))).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, by omega⟩⟩
  obtain ⟨jmin, _, hjmin_le⟩ := Finset.exists_min_image Finset.univ u hne_fin
  obtain ⟨jmax, _, hjmax_ge⟩ := Finset.exists_max_image Finset.univ u hne_fin
  let umin := u jmin
  let umax := u jmax
  have humin_le_pi2 : umin ≤ π / 2 := by
    by_contra hgt
    push Not at hgt
    have hneg : ∀ j : Fin (2 * n), cos (u j) / sin (u j) < 0 := by
      intro j
      have hj_gt : π / 2 < u j := lt_of_lt_of_le hgt (hjmin_le j (Finset.mem_univ j))
      have hcos : cos (u j) < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt hj_gt (lt_trans (hu_mem j).2 (by linarith [pi_pos]))
      exact div_neg_of_neg_of_pos hcos (hu_sin_pos j)
    have hsum_neg : ∑ j : Fin (2 * n), cos (u j) / sin (u j) < 0 :=
      Finset.sum_neg (fun j _ ↦ hneg j) hne_fin
    linarith [hcot_sum]
  have hpi2_le_umax : π / 2 ≤ umax := by
    by_contra hlt
    push Not at hlt
    have hpos : ∀ j : Fin (2 * n), 0 < cos (u j) / sin (u j) := by
      intro j
      have hj_lt : u j < π / 2 := lt_of_le_of_lt (hjmax_ge j (Finset.mem_univ j)) hlt
      have hcos : 0 < cos (u j) := cos_pos_of_mem_Ioo ⟨by linarith [(hu_mem j).1, pi_pos], hj_lt⟩
      exact div_pos hcos (hu_sin_pos j)
    have hsum_pos : 0 < ∑ j : Fin (2 * n), cos (u j) / sin (u j) :=
      Finset.sum_pos (fun j _ ↦ hpos j) hne_fin
    linarith [hcot_sum]
  let θ_right : ℝ := 2 * umin
  let θ_left : ℝ := 2 * umax - 2 * π
  have hθ_right_pos : 0 < θ_right := by dsimp [θ_right, umin]; linarith [(hu_mem jmin).1]
  have hθ_right_le : θ_right ≤ π := by dsimp [θ_right]; linarith
  have hθ_left_ge : -π ≤ θ_left := by dsimp [θ_left]; linarith
  have hθ_left_neg : θ_left < 0 := by dsimp [θ_left, umax]; linarith [(hu_mem jmax).2]
  have hS_right : S θ_right = 0 := by
    rw [hS_fun]
    refine Finset.prod_eq_zero (Finset.mem_univ jmin) ?_
    simp [θ_right, umin]
  have hS_left : S θ_left = 0 := by
    rw [hS_fun]
    refine Finset.prod_eq_zero (Finset.mem_univ jmax) ?_
    have : u jmax - θ_left / 2 = π := by dsimp [θ_left, umax]; ring
    simp [this]
  have hpos_part : ∀ θ ∈ Set.Ioo 0 θ_right,
      (0 < S θ ∧ S θ < 1) ∧
      0 < n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ∧
      n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ≤ -deriv S θ := by
    intro θ hθ
    have hstep := trig_slope_right_step hn u hu_mem hcot_sum
      (fun j ↦ by dsimp [θ_right, umin]; linarith [hjmin_le j (Finset.mem_univ j)])
      hθ_right_le hθ
    dsimp only at hstep
    have hpt : (∏ j : Fin (2 * n), sin (u j - θ / 2) / sin (u j)) = S θ := by
      rw [hS_fun]
    have hderiv_eq : deriv (fun t ↦ ∏ j : Fin (2 * n), sin (u j - t / 2) / sin (u j)) θ =
        deriv S θ := by
      rw [hS_fun]
    rw [hpt, hderiv_eq] at hstep
    exact hstep
  have hneg_part : ∀ θ ∈ Set.Ioo θ_left 0,
      (0 < S θ ∧ S θ < 1) ∧
      0 < n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ∧
      n * S θ ^ (1 - 1 / (2 * (n : ℝ))) * √(1 - S θ ^ (1 / (n : ℝ))) ≤ deriv S θ := by
    intro θ hθ
    let u' : Fin (2 * n) → ℝ := fun j ↦ π - u j
    have hu'_mem : ∀ j, u' j ∈ Set.Ioo 0 π := fun j ↦
      ⟨sub_pos.mpr (hu_mem j).2, sub_lt_self π (hu_mem j).1⟩
    have hcot' : ∑ j : Fin (2 * n), cos (u' j) / sin (u' j) = 0 := by
      simp only [u', cos_pi_sub, sin_pi_sub, neg_div, Finset.sum_neg_distrib, neg_eq_zero,
        hcot_sum]
    have hθ'_le : ∀ j, (-θ_left) / 2 ≤ u' j := by
      intro j
      dsimp [u', θ_left, umax]
      linarith [hjmax_ge j (Finset.mem_univ j)]
    have hθ'_pi : -θ_left ≤ π := by linarith
    have hmem' : -θ ∈ Set.Ioo 0 (-θ_left) := ⟨neg_pos.mpr hθ.2, neg_lt_neg hθ.1⟩
    have hS_refl : (fun t ↦ ∏ j : Fin (2 * n), sin (u' j - t / 2) / sin (u' j)) =
        fun t ↦ S (-t) := by
      ext t
      rw [hS_fun]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1 : u' j - t / 2 = π - (u j - (-t) / 2) := by dsimp [u']; ring
      rw [h1, sin_pi_sub, sin_pi_sub]
    have hderiv_refl : -deriv (fun t ↦ S (-t)) (-θ) = deriv S θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) (-θ) := hasDerivAt_neg (-θ)
      have hSd : HasDerivAt S (deriv S θ) (-(-θ)) := by
        rw [neg_neg]
        exact (hS_deriv θ).deriv ▸ hS_deriv θ
      have h2 : HasDerivAt (fun t : ℝ ↦ S (-t)) (deriv S θ * (-1)) (-θ) :=
        hSd.comp (-θ) h1
      rw [h2.deriv]
      ring
    have hres := trig_slope_right_step hn u' hu'_mem hcot' hθ'_le hθ'_pi hmem'
    dsimp only at hres
    have hS_pt : (∏ j : Fin (2 * n), sin (u' j - -θ / 2) / sin (u' j)) = S θ := by
      have := congrArg (fun f : ℝ → ℝ ↦ f (-θ)) hS_refl
      simpa [neg_neg] using this
    have hderiv_pt : deriv (fun t ↦ ∏ j : Fin (2 * n), sin (u' j - t / 2) / sin (u' j)) (-θ) =
        deriv (fun t ↦ S (-t)) (-θ) := by
      rw [hS_refl]
    rw [hS_pt, hderiv_pt, hderiv_refl] at hres
    exact hres
  refine ⟨θ_left, θ_right, hθ_left_ge, hθ_left_neg, hθ_right_pos, hθ_right_le, hS_left, hS_right,
    ?_, ?_, ?_⟩
  · rintro θ (hθ | hθ)
    · exact (hneg_part θ hθ).1
    · exact (hpos_part θ hθ).1
  · intro θ hθ
    exact ⟨(hpos_part θ hθ).2.1, (hpos_part θ hθ).2.2⟩
  · intro θ hθ
    exact ⟨(hneg_part θ hθ).2.1, (hneg_part θ hθ).2.2⟩

end Real
