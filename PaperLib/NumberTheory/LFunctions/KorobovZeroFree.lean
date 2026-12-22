module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import PaperLib.NumberTheory.LFunctions.DirichletZeroFree
import PaperLib.NumberTheory.LFunctions.RichertStripBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unconditional Richert Strip Bound and Korobov–Vinogradov Zero-Free Region for $\zeta(s)$

Proves the unconditional Richert vertical-strip upper bound and the unconditional
Korobov–Vinogradov zero-free region
\[
  \mathrm{Re}(s) \ge 1 - \frac{c_0}{(\log H)^{2/3}(\log\log H)^{1/3}},
  \qquad H = \max(|\mathrm{Im}(s)|, 3),
\]
for the Riemann zeta function `riemannZeta`, together with its specialization to the finite zero
box `RiemannZeta.zetaZerosInBox` and a critical-line sharpness upper bound on `c₀` via Hardy's
first critical-line zero `riemannZetaCriticalLineZero 0`. Every theorem in this module is proved
unconditionally under standard Lean axioms.

## Main declarations

* `RiemannZeta.exists_norm_riemannZeta_le_richert`: unconditional Richert vertical-strip bound
  `‖riemannZeta s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2)) * Real.log H` for all
  `7 / 8 ≤ s.re ≤ 2` and `1 ≤ |s.im|`, with `H = |s.im| + 3`.
* `RiemannZeta.exists_korobov_vinogradov_zero_free_region`: unconditional Korobov–Vinogradov
  zero-free region for `riemannZeta`.
* `RiemannZeta.re_lt_korobov_vinogradov_of_mem_zetaZerosInBox`: abscissa bound for zeros in
  `RiemannZeta.zetaZerosInBox σ T` (`3 ≤ T`) given any Korobov–Vinogradov zero-free constant.
* `RiemannZeta.exists_re_lt_korobov_vinogradov_zetaZerosInBox`: unconditional abscissa bound for
  zeros in `RiemannZeta.zetaZerosInBox σ T` (`3 ≤ T`).
* `RiemannZeta.korobov_vinogradov_const_le_of_zero_free`: critical-line sharpness bound showing
  that any valid Korobov–Vinogradov constant `c₀` is strictly bounded above in terms of
  `riemannZetaCriticalLineOrdinate 0`.

## References

* Xiumin Ren, Wei Zhang, *Averages of exponential twists of the von Mangoldt function*,
  arXiv:2203.12168 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Finset Metric
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Logarithmic denominator properties and unconditional Richert strip bound -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have hexp : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma kvDenom_pos {x : ℝ} (hx : 3 ≤ x) :
    0 < (Real.log x) ^ (2 / 3 : ℝ) * (Real.log (Real.log x)) ^ (1 / 3 : ℝ) := by
  have h1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have h2 : 0 < Real.log (Real.log x) := Real.log_pos h1
  positivity

private lemma kvDenom_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    (Real.log x) ^ (2 / 3 : ℝ) * (Real.log (Real.log x)) ^ (1 / 3 : ℝ) ≤
      (Real.log y) ^ (2 / 3 : ℝ) * (Real.log (Real.log y)) ^ (1 / 3 : ℝ) := by
  have hx1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hllog : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log (by linarith) hlog
  have hllx : 0 < Real.log (Real.log x) := Real.log_pos hx1
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) hlog (by norm_num))
    (Real.rpow_le_rpow hllx.le hllog (by norm_num))
    (Real.rpow_nonneg hllx.le _) (Real.rpow_nonneg (by linarith) _)

/-- **Unconditional Richert vertical-strip bound for `riemannZeta`**: proved under standard Lean
axioms, there exist constants `B > 0` and `C > 0` such that for every `s : ℂ` with
`7 / 8 ≤ s.re ≤ 2` and `1 ≤ |s.im|`, setting `H := |s.im| + 3`,
`‖riemannZeta s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2)) * Real.log H`. -/
theorem exists_norm_riemannZeta_le_richert :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ s : ℂ, 7 / 8 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        let H : ℝ := |s.im| + 3
        ‖riemannZeta s‖ ≤
          C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
  obtain ⟨B, hB, C₁, hC₁, H₁, hH₁, hrich⟩ :=
    DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound 2
      (DirichletCharacter.hasPrimePowCharSumBound_of_prime Nat.prime_two)
  set C : ℝ := max C₁ (2 * (H₁ + 2) + 2)
  refine ⟨B, hB, C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun s hlo hhi him1 ↦ ?_⟩
  dsimp only
  set H : ℝ := |s.im| + 3
  have hpow_ge1 : (1 : ℝ) ≤ H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log H := (one_lt_log_of_three_le (by linarith)).le
  by_cases hH_big : H₁ ≤ H
  · have hbd := hrich s hlo hhi him1 hH_big
    have hC₁_le : C₁ ≤ C := le_max_left _ _
    have hpow_nn : 0 ≤ H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) := by linarith
    have hlog_nn : 0 ≤ Real.log H := by linarith
    exact hbd.trans (by gcongr)
  · push Not at hH_big
    have hem := norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith)
      (by intro h0; rw [h0, abs_zero] at him1; linarith)
    simp only [Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, Real.one_rpow] at hem
    have hsnorm : ‖s‖ ≤ H₁ + 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im s
      have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hhi⟩
      linarith
    have htri := norm_add_le (riemannZeta s - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have h1div : (1 : ℝ) / |s.im| ≤ 1 := div_le_one_of_le₀ him1 (by linarith)
    have h2div : ‖s‖ / s.re ≤ 2 * (H₁ + 2) := by
      have h1 : ‖s‖ / s.re ≤ (H₁ + 2) / (7 / 8 : ℝ) :=
        div_le_div₀ (by linarith) hsnorm (by norm_num) hlo
      linarith
    have hC_ge : 2 * (H₁ + 2) + 2 ≤ C := le_max_right _ _
    have hC_nn : 0 ≤ C := by linarith
    calc ‖riemannZeta s‖ ≤ C := by linarith
      _ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) := le_mul_of_one_le_right hC_nn hpow_ge1
      _ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H :=
          le_mul_of_one_le_right (mul_nonneg hC_nn (by linarith)) hlog_ge1

private lemma richert_ball_bound_zeta {B_raw C_raw B C_R H R η t t₀ : ℝ}
    (hB_raw : 0 < B_raw) (hB_ge : B_raw ≤ B) (hCR1 : 1 ≤ C_R) (hCR_ge : C_raw ≤ C_R)
    (hH16 : 16 ≤ H) (ht16 : 16 ≤ |t|) (htH : |t| ≤ H) (ht₀_lo : |t| ≤ |t₀|)
    (ht₀_hi : |t₀| ≤ 2 * |t|) (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hrich : ∀ z : ℂ, 7 / 8 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      let Hz : ℝ := |z.im| + 3
      ‖riemannZeta z‖ ≤ C_raw * Hz ^ (B_raw * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    simpa only [s₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using (Complex.abs_re_le_norm (z - s₀)).trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    simpa only [s₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using (Complex.abs_im_le_norm (z - s₀)).trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hz_im1 : 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub t₀ z.im
    rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  set Hz : ℝ := |z.im| + 3
  have hHz_le : Hz ≤ 4 * H := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀
    linarith [(abs_le.mp him_d).2]
  have hbd := hrich z hz_lo hz_hi hz_im1
  have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_d).1])
  have hexp_le : B_raw * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
    mul_le_mul hB_ge (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
      (by positivity) (by linarith)
  have hpow_le : Hz ^ (B_raw * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
      (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
    (Real.rpow_le_rpow (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)
  have hlog_le : Real.log Hz ≤ Real.log (4 * H) :=
    Real.log_le_log (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
  have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlogHz_nn : 0 ≤ Real.log Hz :=
    Real.log_nonneg (by dsimp only [Hz]; linarith [abs_nonneg z.im])
  have hCR_nn : 0 ≤ C_R := by linarith
  exact hbd.trans (by gcongr)

/-! ### Section 2: Parameterized 3-4-1 and Blaschke contradiction for `riemannZeta` -/

private lemma zero_free_zeta_of_params {C₀ C_R B H R η M : ℝ} {s : ℂ}
    (hCR1 : 1 ≤ C_R) (hH16 : 16 ≤ H) (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le_R8 : η ≤ R / 8) (hM_ge2 : 2 ≤ M)
    (hM_eq : M = (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hkey : 3 * C₀ + 40 * Real.log M / R ≤ 1 / (4 * η))
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    (hball : ∀ t₀ : ℝ, |s.im| ≤ |t₀| → |t₀| ≤ 2 * |s.im| →
      ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
        ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (him1 : 1 ≤ |s.im|) (h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η) :
    riemannZeta s ≠ 0 := by
  intro hζ0
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1 hζ0
  push Not at hs_ge1
  have hη_half : η ≤ 1 / 2 := by linarith
  set β : ℝ := s.re
  set t : ℝ := s.im
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have hs₁_im : 1 ≤ |s₁.im| := by simpa [s₁, t] using him1
  have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs₂_im : 1 ≤ |s₂.im| := by
    have : s₂.im = 2 * t := by simp [s₂]
    rw [this, h2t]; linarith
  have hbd1 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₁)
    (by linarith) hs₁_im hR_pos (by linarith) hM_ge2 (by
      rw [hM_eq]
      exact DirichletCharacter.richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₁_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith))
        (hball t le_rfl (by linarith [abs_nonneg t])))
  have hbd2 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂)
    (by linarith) hs₂_im hR_pos (by linarith) hM_ge2 (by
      rw [hM_eq]
      exact DirichletCharacter.richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith))
        (hball (2 * t) (by rw [h2t]; linarith [abs_nonneg t]) (by rw [h2t])))
  have hs₁_sub : s₁ - s = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, t]
  have hdist_s : ‖s₁ - s‖ = 1 + η - β := by
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hs_ge1])]
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hs_mem : s ∈ zetaZerosInClosedBall s₁ (R / 2) := by
    refine mem_zetaZerosInClosedBall.mpr ⟨?_, (riemannZeta₁_eq_zero_iff hs_ne1).mpr hζ0⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_s]
    linarith only [h1mβ_le, hη_le_R8, hη_pos]
  have hterm_s : 15 / (16 * (1 + η - β)) ≤
      (zetaZeroOrder s : ℝ) *
        ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - (1 + η - s.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ zetaZeroOrder s := by
      exact_mod_cast zetaZeroOrder_pos_of_eq_zero hζ0 hs_ne1
    rw [hdist_s]
    have hx_pos : 0 < 1 + η - β := by linarith only [hη_pos, hs_ge1]
    have hx_le : 1 + η - β ≤ R / 4 := by linarith only [h1mβ_le, hη_le_R8, hη_pos]
    have h1 : 15 / (16 * (1 + η - β)) ≤
        (1 + η - β) / (1 + η - β) ^ 2 - (1 + η - β) / R ^ 2 := by
      have hsq : 16 * (1 + η - β) ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : (1 + η - β) / R ^ 2 ≤ 1 / (16 * (1 + η - β)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]; linarith
      have hsimp : (1 + η - β) / (1 + η - β) ^ 2 = 1 / (1 + η - β) := by
        rw [sq]; field_simp [hx_pos.ne']
      rw [hsimp]
      have hdiff : 1 / (1 + η - β) - 1 / (16 * (1 + η - β)) = 15 / (16 * (1 + η - β)) := by
        field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle : 15 / (16 * (1 + η - β)) ≤
      ∑ r ∈ zetaZerosInClosedBall s₁ (R / 2),
        (zetaZeroOrder r : ℝ) *
          ((1 + η - r.re) / ‖s₁ - r‖ ^ 2 - (1 + η - r.re) / R ^ 2) :=
    hterm_s.trans
      (single_le_sum (fun r hr ↦ DirichletCharacter.zeta_blaschke_term_nonneg hη_pos hR_pos hr)
        hs_mem)
  rw [hs₁_re] at hbd1
  rw [hs₂_re] at hbd2
  have h1_bd : -(logDeriv riemannZeta s₁).re ≤
      8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by linarith only [hbd1, hsingle]
  have h2_bd : -(logDeriv riemannZeta s₂).re ≤ 8 * Real.log M / R := by
    have hnn := sum_nonneg fun r hr ↦
      DirichletCharacter.zeta_blaschke_term_nonneg (t₀ := 2 * t) hη_pos hR_pos hr
    linarith only [hbd2, hnn]
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 := DirichletCharacter.three_four_one_logDeriv_LFunction_nonneg
    (1 : DirichletCharacter ℂ 1) (σ := 1 + η) (by linarith only [hη_pos]) t
  simp only [DirichletCharacter.LFunction_modOne_eq] at h341
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hs_ge1]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey, h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hs_ge1]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]

/-! ### Section 3: Unconditional Korobov–Vinogradov zero-free region -/

private lemma exists_kv_asymptotic_threshold (C₀ C_R c_r c_η : ℝ) (hcr_pos : 0 < c_r) :
    ∃ H₂ : ℝ, 16 ≤ H₂ ∧ ∀ H : ℝ, H₂ ≤ H →
      (16 : ℝ) ≤ Real.log H ∧
      (2 : ℝ) ≤ Real.log (Real.log H) ∧
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 ∧
      Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4 ≤ Real.log (Real.log H) ∧
      3 * C₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
  have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hLL_top : Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    rw [Real.rpow_one]
  have hR_small : ∀ᶠ H : ℝ in atTop,
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
    have hpow0 : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        hc.tendsto.comp hratio0
    filter_upwards [(hpow0.comp hL_top).eventually (ge_mem_nhds (by positivity :
      (0 : ℝ) < 1 / (16 * c_r)))] with H hH
    have hH' : (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / (16 * c_r) := hH
    calc c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ)
        ≤ c_r * (1 / (16 * c_r)) := mul_le_mul_of_nonneg_left hH' hcr_pos.le
      _ = 1 / 16 := by field_simp [hcr_pos.ne']
  have hK_ev : ∀ᶠ H : ℝ in atTop,
      3 * C₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    have hpow_top : Tendsto (fun L : ℝ ↦ L ^ (2 / 3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [(hpow_top.comp hL_top).eventually_ge_atTop (3 * C₀ * c_r / 20),
      hL_top.eventually_ge_atTop (0 : ℝ),
      hLL_top.eventually_ge_atTop (1 : ℝ)] with H hLpow hL_nn hLL1
    have hLpow' : 3 * C₀ * c_r / 20 ≤ (Real.log H) ^ (2 / 3 : ℝ) := hLpow
    have h1 : 3 * C₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) / c_r) := by
      rw [← mul_div_assoc, le_div_iff₀ hcr_pos]; linarith
    have h2 : (Real.log H) ^ (2 / 3 : ℝ) / c_r ≤
        (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r := by
      rw [mul_div_right_comm]
      exact le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hL_nn _) hcr_pos.le)
        (Real.one_le_rpow hLL1 (by norm_num))
    linarith
  have hev : ∀ᶠ H : ℝ in atTop,
      (16 : ℝ) ≤ Real.log H ∧ (2 : ℝ) ≤ Real.log (Real.log H) ∧
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 ∧
      Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4 ≤ Real.log (Real.log H) ∧
      3 * C₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    filter_upwards [hL_top.eventually_ge_atTop (16 : ℝ), hLL_top.eventually_ge_atTop (2 : ℝ),
      hR_small, hLL_top.eventually_ge_atTop (Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4),
      hK_ev] with H h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rcases eventually_atTop.mp hev with ⟨H₂_raw, hH₂_raw⟩
  exact ⟨max H₂_raw 16, le_max_right _ _, fun H hH ↦ hH₂_raw H ((le_max_left _ _).trans hH)⟩

private lemma exists_korobov_vinogradov_large_im :
    ∃ A₁ > (0 : ℝ), ∃ H₂ : ℝ, 16 ≤ H₂ ∧
      ∀ s : ℂ, H₂ ≤ |s.im| →
        let H : ℝ := |s.im|
        1 - A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤ s.re →
        riemannZeta s ≠ 0 := by
  obtain ⟨B_raw, hB_raw, C_raw, _, hrich⟩ := exists_norm_riemannZeta_le_richert
  obtain ⟨C₀, _, hpole⟩ := DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le
  set B : ℝ := max 1 B_raw
  set C_R : ℝ := max 1 C_raw
  have hB1 : 1 ≤ B := le_max_left _ _
  have hCR1 : 1 ≤ C_R := le_max_left _ _
  set c_r : ℝ := B ^ (-(2 / 3 : ℝ))
  have hcr_pos : 0 < c_r := by positivity
  have hBcr : B * c_r ^ (3 / 2 : ℝ) = 1 := by
    dsimp only [c_r]
    rw [← Real.rpow_mul (by linarith), show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by linarith)
  set c_η : ℝ := c_r / 2000
  have hcη_pos : 0 < c_η := by positivity
  set A₁ : ℝ := c_η / 13
  obtain ⟨H₂, hH₂_16, hH₂⟩ := exists_kv_asymptotic_threshold C₀ C_R c_r c_η hcr_pos
  refine ⟨A₁, by positivity, H₂, hH₂_16, fun s him_big hre_lo ↦ ?_⟩
  set H : ℝ := |s.im|
  have hH16 : 16 ≤ H := hH₂_16.trans him_big
  rcases hH₂ H him_big with ⟨hL16, hLL2, hR_16, hlog_dom, hK_bd⟩
  set L : ℝ := Real.log H
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  set R : ℝ := c_r * (LL / L) ^ (2 / 3 : ℝ)
  set η : ℝ := c_η / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R8 : η ≤ R / 8 := by
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_ge1 : (1 : ℝ) ≤ LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLL_pos]; norm_num; linarith
    have h1 : 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) ≤ (LL / L) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hLL_pos.le hL_pos.le, div_le_div_iff₀ (by positivity) hL23_pos]
      linarith [le_mul_of_one_le_right hL23_pos.le hLL_ge1]
    calc η = (c_r / 2000) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
          dsimp only [η, c_η]; ring
      _ ≤ (c_r / 2000) * (LL / L) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c_r / 8) * (LL / L) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = R / 8 := by dsimp only [R]; ring
  have h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η := by
    have hA₁_eq : A₁ / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) = (1 / 13 : ℝ) * η := by
      dsimp only [A₁, η]; ring
    linarith
  set M : ℝ := (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H)
  have hM_ge2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * C_R / η := by rw [le_div_iff₀ hη_pos]; nlinarith
    have hpow1 : (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hlog1 : (1 : ℝ) ≤ Real.log (4 * H) := (one_lt_log_of_three_le (by linarith)).le
    exact (h1.trans (le_mul_of_one_le_right (by linarith) hpow1)).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hlog1)
  have hBR32 : B * R ^ (3 / 2 : ℝ) = LL / L := by
    have h1 : ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = LL / L := by
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc B * R ^ (3 / 2 : ℝ)
        = (B * c_r ^ (3 / 2 : ℝ)) * ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          dsimp only [R]; rw [Real.mul_rpow hcr_pos.le (by positivity)]; ring
      _ = LL / L := by rw [hBcr, h1, one_mul]
  have hlogM_le : Real.log M ≤ 5 * LL := by
    have h4H_pos : 0 < 4 * H := by positivity
    have hlog4H_pos : 0 < Real.log (4 * H) := Real.log_pos (by linarith)
    have hlog4H_le : Real.log (4 * H) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) (by linarith : H ≠ 0)]
      linarith [Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ H)]
    have hlog_log4H : Real.log (Real.log (4 * H)) ≤ Real.log 2 + LL :=
      (Real.log_le_log hlog4H_pos hlog4H_le).trans_eq (Real.log_mul (by norm_num) hL_pos.ne')
    have hlog_invη : Real.log (2 * C_R / η) ≤ Real.log (2 * C_R / c_η) + LL := by
      have hrew : 2 * C_R / η = (2 * C_R / c_η) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
        dsimp only [η]; field_simp [hcη_pos.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hLL_le_L : LL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hpow_le : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L :=
        calc L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL_pos.le hLL_le_L (by norm_num))
                (by positivity)
          _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith [Real.log_le_log (by positivity) hpow_le]
    have hterm2 : (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) ≤ 2 * LL := by
      rw [hBR32]
      calc (LL / L) * Real.log (4 * H) ≤ (LL / L) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog4H_le (by positivity)
        _ = 2 * LL := by field_simp [hL_pos.ne']
    dsimp only [M]
    rw [Real.log_mul (by positivity) hlog4H_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos h4H_pos _).ne', Real.log_rpow h4H_pos]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set T_term : ℝ := L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) / c_r
  have hlogM_div : 40 * Real.log M / R ≤ 200 * T_term := by
    have hR_rew : R = c_r * LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      dsimp only [R]; rw [Real.div_rpow hLL_pos.le hL_pos.le]; ring
    have hLL_div : LL / LL ^ (2 / 3 : ℝ) = LL ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLL_pos _).ne', ← Real.rpow_add hLL_pos]; norm_num
    calc 40 * Real.log M / R ≤ 40 * (5 * LL) / R :=
          div_le_div_of_nonneg_right (by linarith) hR_pos.le
      _ = 200 * (L ^ (2 / 3 : ℝ) * (LL / LL ^ (2 / 3 : ℝ)) / c_r) := by
          rw [hR_rew]
          have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          have hLL23 : LL ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
          field_simp [hcr_pos.ne', hL23, hLL23]; ring
      _ = 200 * T_term := by rw [hLL_div]
  have h1_4η : 1 / (4 * η) = 500 * T_term := by
    dsimp only [η, c_η, T_term]
    have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hLL13 : LL ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [hcr_pos.ne', hL23, hLL13]; ring
  have hT_nn : 0 ≤ T_term := by positivity
  exact zero_free_zeta_of_params hCR1 hH16 hR_pos hR_16 hη_pos hη_le_R8 hM_ge2 rfl
    (by linarith) hpole
    (fun t₀ ht₀_lo ht₀_hi ↦ richert_ball_bound_zeta hB_raw (le_max_right _ _) hCR1
      (le_max_right _ _) hH16 hH16 le_rfl ht₀_lo ht₀_hi hR_pos hR_16 hη_pos (by linarith) hrich)
    (by linarith) h1mβ_le

/-- **Unconditional Korobov–Vinogradov zero-free region for `riemannZeta`**: proved under standard
Lean axioms, there exists `c₀ > 0` such that for every `s : ℂ`, setting `H := max |s.im| 3`,
if `1 - c₀ / ((Real.log H) ^ (2 / 3) * (Real.log (Real.log H)) ^ (1 / 3)) ≤ s.re`, then
`riemannZeta s ≠ 0`. -/
theorem exists_korobov_vinogradov_zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ s : ℂ,
        let H : ℝ := max |s.im| 3
        1 - c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤
          s.re →
        riemannZeta s ≠ 0 := by
  obtain ⟨A₁, hA₁_pos, H₂, hH₂_16, hlarge⟩ := exists_korobov_vinogradov_large_im
  obtain ⟨c_v, α, hc_v, hα_pos, _, hzf_v⟩ := exists_vinogradov_zero_free_region
  set δ_box : ℝ := c_v / (Real.log (H₂ + 3)) ^ α
  have hlogH₂_pos : 0 < Real.log (H₂ + 3) := by
    linarith [one_lt_log_of_three_le (by linarith : 3 ≤ H₂ + 3)]
  have hδ_pos : 0 < δ_box := div_pos hc_v (Real.rpow_pos_of_pos hlogH₂_pos α)
  set D₃ : ℝ := (Real.log 3) ^ (2 / 3 : ℝ) * (Real.log (Real.log 3)) ^ (1 / 3 : ℝ)
  have hD₃_pos : 0 < D₃ := kvDenom_pos le_rfl
  set c₀ : ℝ := min A₁ (δ_box * D₃)
  refine ⟨c₀, lt_min hA₁_pos (mul_pos hδ_pos hD₃_pos), fun s ↦ ?_⟩
  dsimp only
  set H : ℝ := max |s.im| 3
  intro hre_lo
  have hH_ge3 : 3 ≤ H := le_max_right _ _
  have hD_pos := kvDenom_pos hH_ge3
  by_cases him_big : H₂ ≤ |s.im|
  · have hH_eq : H = |s.im| := max_eq_left (by linarith)
    have hc₀_le : c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤
        A₁ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hD_pos.le
    rw [hH_eq] at hc₀_le hre_lo
    exact hlarge s him_big (by linarith)
  · push Not at him_big
    have hc₀_div : c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤
        δ_box :=
      (div_le_div₀ (mul_nonneg hδ_pos.le hD₃_pos.le) (min_le_right _ _) hD₃_pos
        (kvDenom_mono le_rfl hH_ge3)).trans_eq (mul_div_cancel_right₀ δ_box hD₃_pos.ne')
    have hlog_pos : 0 < Real.log (|s.im| + 3) := by
      linarith [one_lt_log_of_three_le (by linarith [abs_nonneg s.im] : 3 ≤ |s.im| + 3)]
    have hlog_le : Real.log (|s.im| + 3) ≤ Real.log (H₂ + 3) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hδ_le : δ_box ≤ c_v / (Real.log (|s.im| + 3)) ^ α :=
      div_le_div_of_nonneg_left hc_v.le (Real.rpow_pos_of_pos hlog_pos α)
        (Real.rpow_le_rpow hlog_pos.le hlog_le hα_pos.le)
    exact hzf_v s (by linarith)

/-! ### Section 4: Zero-box corollaries and critical-line sharpness -/

/-- Any zero `ρ ∈ zetaZerosInBox σ T` (`3 ≤ T`) satisfies the strict Korobov–Vinogradov abscissa
upper bound for every valid positive zero-free constant `c₀`, proved under standard Lean axioms. -/
theorem re_lt_korobov_vinogradov_of_mem_zetaZerosInBox {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hzf : ∀ s : ℂ,
      let H : ℝ := max |s.im| 3
      1 - c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤
        s.re →
      riemannZeta s ≠ 0)
    {σ T : ℝ} (hT : 3 ≤ T) {ρ : ℂ} (hρ : ρ ∈ zetaZerosInBox σ T) :
    ρ.re < 1 - c₀ / ((Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
  set H : ℝ := max |ρ.im| 3
  have hH_ge3 : 3 ≤ H := le_max_right _ _
  have hdiv : c₀ / ((Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ)) ≤
      c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) :=
    div_le_div_of_nonneg_left hc₀.le (kvDenom_pos hH_ge3) (kvDenom_mono hH_ge3 (max_le him hT))
  by_contra hnot
  push Not at hnot
  exact hzf ρ (by linarith) hζ

/-- **Unconditional Korobov–Vinogradov abscissa bound on `zetaZerosInBox`**: proved under standard
Lean axioms, there exists `c₀ > 0` such that for all `T ≥ 3` and every `ρ ∈ zetaZerosInBox σ T`,
`ρ.re < 1 - c₀ / ((Real.log T) ^ (2 / 3) * (Real.log (Real.log T)) ^ (1 / 3))`. -/
theorem exists_re_lt_korobov_vinogradov_zetaZerosInBox :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {σ T : ℝ}, 3 ≤ T → ∀ ρ ∈ zetaZerosInBox σ T,
      ρ.re < 1 - c₀ / ((Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨c₀, hc₀, hzf⟩ := exists_korobov_vinogradov_zero_free_region
  exact ⟨c₀, hc₀, fun hT _ hρ ↦ re_lt_korobov_vinogradov_of_mem_zetaZerosInBox hc₀ hzf hT hρ⟩

/-- **Critical-line sharpness of the Korobov–Vinogradov constant**: proved under standard Lean
axioms via Hardy's first critical-line zero `riemannZetaCriticalLineZero 0`, any constant `c₀ : ℝ`
satisfying the Korobov–Vinogradov zero-free implication obeys the strict upper bound
`c₀ < (1 / 2) * ((Real.log H₀) ^ (2 / 3) * (Real.log (Real.log H₀)) ^ (1 / 3))` with
`H₀ = max (riemannZetaCriticalLineOrdinate 0) 3`. -/
theorem korobov_vinogradov_const_le_of_zero_free {c₀ : ℝ}
    (hzf : ∀ s : ℂ,
      let H : ℝ := max |s.im| 3
      1 - c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) ≤
        s.re →
      riemannZeta s ≠ 0) :
    c₀ < (1 / 2 : ℝ) *
      ((Real.log (max (riemannZetaCriticalLineOrdinate 0) 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (max (riemannZetaCriticalLineOrdinate 0) 3))) ^ (1 / 3 : ℝ)) := by
  set ρ₀ : ℂ := riemannZetaCriticalLineZero 0
  set τ₀ : ℝ := riemannZetaCriticalLineOrdinate 0
  have hζ₀ : riemannZeta ρ₀ = 0 := riemannZeta_criticalLineZero_eq_zero 0
  have hre₀ : ρ₀.re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  have habs₀ : |ρ₀.im| = τ₀ := by
    rw [riemannZetaCriticalLineZero_im 0, abs_of_pos (riemannZetaCriticalLineOrdinate_pos 0)]
  set H₀ : ℝ := max τ₀ 3
  have hD₀_pos := kvDenom_pos (le_max_right τ₀ 3)
  have hlt : ρ₀.re <
      1 - c₀ / ((Real.log H₀) ^ (2 / 3 : ℝ) * (Real.log (Real.log H₀)) ^ (1 / 3 : ℝ)) := by
    by_contra hge
    push Not at hge
    exact hzf ρ₀ (by rw [habs₀]; exact hge) hζ₀
  rw [hre₀] at hlt
  exact (div_lt_iff₀ hD₀_pos).mp (by linarith)

end RiemannZeta
