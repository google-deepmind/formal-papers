module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.LindelofMu
public import PaperLib.NumberTheory.LFunctions.SimplePole

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Continuous

/-!
# Functional-Equation Factor, Lindelöf Convexity Bounds, and Derivative Bounds for L-Functions

This module develops the functional-equation factor, Lindelöf growth function `μ_L(σ)`,
Phragmén–Lindelöf convexity bounds, and holomorphic derivative estimates for general uncompleted
analytic L-functions `d.lFunction` (`TauCeti.LFunctions.AnalyticLFunctionData`).

## Main declarations

* `AnalyticLFunctionData.feFactor`, `AnalyticLFunctionData.feFactor_def`,
  `AnalyticLFunctionData.HasFunctionalEquation.lFunction_eq_feFactor_mul_dual`,
  `AnalyticLFunctionData.analyticAt_feFactor`,
  `AnalyticLFunctionData.exists_analyticOnNhd_feFactor`,
  `AnalyticLFunctionData.exists_gammaFactor_ratio_strip_bounds`,
  `AnalyticLFunctionData.exists_feFactor_strip_bounds`,
  `AnalyticLFunctionData.hasVerticalStripGrowth_feFactor`,
  `AnalyticLFunctionData.lindelofMu_feFactor`:
  the functional-equation factor `W(s, d) = ε_d · N_d^(1/2 - s) · γ_d(s)⁻¹ · γ_{d^∨}(1 - s)`,
  its large-height holomorphy, uniform two-sided vertical-strip Stirling comparability, polynomial
  vertical-strip growth, and exact Lindelöf exponent `max 0 (deg(d) · (1 / 2 - σ))`.
* `AnalyticLFunctionData.convexOn_lindelofMu_lFunction`,
  `AnalyticLFunctionData.continuous_lindelofMu_lFunction`,
  `AnalyticLFunctionData.lindelofMu_lFunction_eq_zero_of_one_le`,
  `AnalyticLFunctionData.exists_left_strip_bound_lFunction`,
  `AnalyticLFunctionData.lindelofMu_lFunction_le_of_nonpos`,
  `AnalyticLFunctionData.lindelofMu_lFunction_le_of_mem_Icc`,
  `AnalyticLFunctionData.exists_uniform_strip_bound_lFunction`,
  `AnalyticLFunctionData.exists_uniform_convexity_bound_lFunction`,
  `AnalyticLFunctionData.exists_uniform_convexity_bound_lFunction_half_one`,
  `AnalyticLFunctionData.exists_critical_line_convexity_bound_lFunction`,
  `AnalyticLFunctionData.exists_one_line_convexity_bound_lFunction`:
  global convexity and continuity of `lindelofMu d.lFunction`, boundary bounds on `[1, ∞)` and
  `(-∞, 0]`, the critical-strip convexity bound `μ_L(σ) ≤ deg(d) · (1 - σ) / 2`, and uniform
  vertical-strip, critical-line, and one-line convexity bounds.
* `AnalyticLFunctionData.iteratedDeriv_lFunction_eq_sum_feFactor_comp`,
  `AnalyticLFunctionData.iteratedDeriv_lFunction_eq_sum_feFactor`,
  `AnalyticLFunctionData.exists_height_iteratedDeriv_lFunction_eq_sum_feFactor`,
  `AnalyticLFunctionData.hasVerticalStripGrowth_iteratedDeriv_feFactor`,
  `AnalyticLFunctionData.lindelofMu_iteratedDeriv_feFactor_le`,
  `AnalyticLFunctionData.hasVerticalStripGrowth_iteratedDeriv_lFunction`,
  `AnalyticLFunctionData.lindelofMu_iteratedDeriv_lFunction_le`,
  `AnalyticLFunctionData.lindelofMu_iteratedDeriv_lFunction_eq_zero_of_one_le`,
  `AnalyticLFunctionData.lindelofMu_iteratedDeriv_lFunction_le_of_nonpos`,
  `AnalyticLFunctionData.lindelofMu_iteratedDeriv_lFunction_le_of_mem_Icc`,
  `AnalyticLFunctionData.exists_uniform_strip_bound_iteratedDeriv_lFunction`,
  `AnalyticLFunctionData.exists_uniform_convexity_bound_iteratedDeriv_lFunction`:
  exact Leibniz expansion for `iteratedDeriv k d.lFunction` via the functional equation and Cauchy
  preservation of vertical-strip growth, Lindelöf exponents, and uniform convexity bounds for all
  holomorphic derivatives of `d.feFactor` and `d.lFunction`.

## References

* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Complex ComplexConjugate Filter Lindelof Set TauCeti.LFunctions Topology
open PaperLib.LSeries (lFunction)
open scoped Real

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-! ### Section 1: Functional-equation factor and uniform vertical-strip Stirling bounds -/

private lemma multiset_map_abs_le_sum {α : Type*} (m : Multiset α) (f : α → ℝ) {x : α}
    (hx : x ∈ m) : |f x| ≤ (m.map fun y ↦ |f y|).sum :=
  Multiset.single_le_sum (fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity)
    (|f x|) (Multiset.mem_map_of_mem (fun y ↦ |f y|) hx)

private lemma multiset_map_abs_sum_nonneg {α : Type*} (m : Multiset α) (f : α → ℝ) :
    0 ≤ (m.map fun y ↦ |f y|).sum :=
  Multiset.sum_nonneg fun _ h ↦ by rcases Multiset.mem_map.mp h with ⟨_, _, rfl⟩; positivity

private lemma multiset_prod_norm_bounds {α : Type*} (m : Multiset α) (f : α → ℂ) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (hbd : ∀ x ∈ m, lo ≤ ‖f x‖ ∧ ‖f x‖ ≤ hi) :
    lo ^ m.card ≤ ‖(m.map f).prod‖ ∧ ‖(m.map f).prod‖ ≤ hi ^ m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have hx := hbd x (Multiset.mem_cons_self x m)
    have ihm := ih fun y hy ↦ hbd y (Multiset.mem_cons_of_mem hy)
    exact ⟨mul_le_mul hx.1 ihm.1 (pow_nonneg hlo _) (norm_nonneg _),
      mul_le_mul hx.2 ihm.2 (norm_nonneg _) ((norm_nonneg _).trans hx.2)⟩

private lemma rpow_add_le_const_mul {t y e : ℝ} (ht : 4 ≤ |t|) (hy : |y| ≤ |t| / 2) :
    (2 : ℝ) ^ (-|e|) * |t| ^ e ≤ |t + y| ^ e ∧ |t + y| ^ e ≤ (2 : ℝ) ^ |e| * |t| ^ e := by
  have htpos : 0 < |t| := by linarith
  have hlo : (1 / 2 : ℝ) * |t| ≤ |t + y| := by
    have := abs_sub_abs_le_abs_sub t (-y); rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hhi : |t + y| ≤ 2 * |t| := (abs_add_le t y).trans (by linarith)
  have hpos : 0 < |t + y| := by linarith
  have h12 : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rcases le_or_gt 0 e with he0 | he0
  · rw [abs_of_nonneg he0]
    exact ⟨by rw [← h12, ← Real.mul_rpow (by norm_num) htpos.le]
              exact Real.rpow_le_rpow (by positivity) hlo he0,
      (Real.rpow_le_rpow hpos.le hhi he0).trans_eq (Real.mul_rpow zero_le_two htpos.le)⟩
  · rw [abs_of_neg he0, neg_neg]
    exact ⟨(Real.mul_rpow zero_le_two htpos.le).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos hpos hhi he0.le),
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlo he0.le).trans_eq
        (by rw [Real.mul_rpow (by norm_num) htpos.le, h12])⟩

private lemma single_gammaR_ratio_strip_bounds {σ₁ σ₂ mR mI g₁ g₂ σ t : ℝ}
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hG : ∀ a ∈ Icc (min (σ₁ - mR) (1 - σ₂ - mR) / 2) (max (σ₂ + mR) (1 - σ₁ + mR) / 2),
      ∀ b : ℝ, 1 ≤ |b| →
        g₁ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2) ≤ ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ∧
        ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ≤ g₂ * |b| ^ (a - 1 / 2) * Real.exp (-π * |b| / 2))
    (hσm : σ ∈ Icc σ₁ σ₂) (hmI : 0 ≤ mI) (ht : 2 * (2 + mI) ≤ |t|)
    {μ : ℂ} (hzre : |μ.re| ≤ mR) (hzim : |μ.im| ≤ mI - 1) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    let M : ℝ := max |1 / 2 - σ₁| |1 / 2 - σ₂|
    Complex.Gammaℝ (s + μ) ≠ 0 ∧ Complex.Gammaℝ (1 - s + conj μ) ≠ 0 ∧
      (2 * π) ^ (-M) * (g₁ / g₂) * (2 : ℝ) ^ (-M) * |t| ^ (1 / 2 - σ) ≤
        ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ ∧
      ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ ≤
        (2 * π) ^ M * (g₂ / g₁) * (2 : ℝ) ^ M * |t| ^ (1 / 2 - σ) := by
  intro s M; set b₁ : ℝ := (t + μ.im) / 2
  have hb₁_abs : |b₁| = |t + μ.im| / 2 := by dsimp [b₁]; rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
  have htμ_ge : 4 ≤ |t + μ.im| := by
    have := abs_sub_abs_le_abs_sub t (-μ.im); rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hb₁_ge : 1 ≤ |b₁| := by rw [hb₁_abs]; linarith
  have hz1_eq : (s + μ) / 2 = (((σ + μ.re) / 2 : ℝ) : ℂ) + (b₁ : ℂ) * I := by
    apply Complex.ext <;> simp [s, b₁, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hz2_eq : (1 - s + conj μ) / 2 = (((1 - σ + μ.re) / 2 : ℝ) : ℂ) + ((-b₁ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [s, b₁, Complex.div_ofNat_re]
    · simp only [s, b₁, Complex.div_ofNat_im, add_im, sub_im, one_im, conj_im, ofReal_re,
        ofReal_im, mul_im, I_re, I_im]; ring
  have hB1 := hG ((σ + μ.re) / 2) ⟨div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (by linarith [neg_abs_le μ.re, hσm.1])) zero_le_two,
    div_le_div_of_nonneg_right
      ((by linarith [le_abs_self μ.re, hσm.2] : σ + μ.re ≤ σ₂ + mR).trans (le_max_left _ _))
      zero_le_two⟩ b₁ hb₁_ge
  have hB2 := hG ((1 - σ + μ.re) / 2) ⟨div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (by linarith [neg_abs_le μ.re, hσm.2])) zero_le_two,
    div_le_div_of_nonneg_right
      ((by linarith [le_abs_self μ.re, hσm.1] : 1 - σ + μ.re ≤ 1 - σ₁ + mR).trans
        (le_max_right _ _)) zero_le_two⟩ (-b₁) (by rwa [abs_neg])
  rw [← hz1_eq] at hB1; rw [← hz2_eq, abs_neg] at hB2
  have hneG : ∀ {z : ℂ} {a : ℝ}, g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-π * |b₁| / 2) ≤
      ‖Complex.Gamma z‖ → Complex.Gamma z ≠ 0 := fun {z a} h h0 ↦ by
    rw [h0, norm_zero] at h
    linarith [show 0 < g₁ * |b₁| ^ (a - 1 / 2) * Real.exp (-π * |b₁| / 2) by positivity]
  have hneR : ∀ z : ℂ, Complex.Gamma (z / 2) ≠ 0 → Complex.Gammaℝ z ≠ 0 := fun z hz ↦ by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) hz
  have hnorm_split : ‖(Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)‖ =
      (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
        (‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖) := by
    have hp : ‖((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2)‖ =
        (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) := by
      rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
      congr 1; simp only [s, Complex.div_ofNat_re, neg_div, neg_re, add_re, sub_re, one_re,
        conj_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_inv,
      show ((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Complex.Gamma ((s + μ) / 2))⁻¹ *
          ((Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2) * Complex.Gamma ((1 - s + conj μ) / 2)) =
        (((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹ * (Real.pi : ℂ) ^ (-(1 - s + conj μ) / 2)) *
          (Complex.Gamma ((1 - s + conj μ) / 2) / Complex.Gamma ((s + μ) / 2)) by ring,
      norm_mul, hp, norm_div]
  have hpow_b : |b₁| ^ ((1 - σ + μ.re) / 2 - 1 / 2) / |b₁| ^ ((σ + μ.re) / 2 - 1 / 2) =
      (2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ) := by
    rw [← Real.rpow_sub (by linarith : 0 < |b₁|),
      show (1 - σ + μ.re) / 2 - 1 / 2 - ((σ + μ.re) / 2 - 1 / 2) = 1 / 2 - σ by ring, hb₁_abs,
      div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two, mul_comm]
  have hpow := rpow_add_le_const_mul (by linarith) (show |μ.im| ≤ |t| / 2 by linarith)
    (e := 1 / 2 - σ)
  have hq_lo : (g₁ / g₂) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) ≤
      ‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖ := by
    rw [show (g₁ / g₂) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) =
      (g₁ * |b₁| ^ ((1 - σ + μ.re) / 2 - 1 / 2) * Real.exp (-π * |b₁| / 2)) /
        (g₂ * |b₁| ^ ((σ + μ.re) / 2 - 1 / 2) * Real.exp (-π * |b₁| / 2)) by
      rw [← hpow_b]; field_simp]
    exact div_le_div₀ (by positivity) hB2.1 (norm_pos_iff.mpr (hneG hB1.1)) hB1.2
  have hq_hi : ‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖ ≤
      (g₂ / g₁) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ)) :=
    (div_le_div₀ (by positivity) hB2.2 (by positivity) hB1.1).trans_eq <| by
      rw [← hpow_b]; field_simp
  have hM_abs : |1 / 2 - σ| ≤ M := abs_le.mpr
    ⟨by linarith [neg_abs_le (1 / 2 - σ₂), le_max_right |1 / 2 - σ₁| |1 / 2 - σ₂|, hσm.2],
     by linarith [le_abs_self (1 / 2 - σ₁), le_max_left |1 / 2 - σ₁| |1 / 2 - σ₂|, hσm.1]⟩
  have h2pi_ge : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have hK_eq : (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) * (2 : ℝ) ^ (-(1 / 2 - σ)) =
      (2 * π) ^ (σ - 1 / 2) := by
    rw [show (2 * σ - 1) / 2 = σ - 1 / 2 by ring, show -(1 / 2 - σ) = σ - 1 / 2 by ring,
      mul_comm, ← Real.mul_rpow zero_le_two Real.pi_pos.le]
  have hK_lo : (2 * π) ^ (-M) ≤ (2 * π) ^ (σ - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le h2pi_ge (by linarith [(abs_le.mp hM_abs).2])
  have hK_hi : (2 * π) ^ (σ - 1 / 2) ≤ (2 * π) ^ M :=
    Real.rpow_le_rpow_of_exponent_le h2pi_ge (by linarith [(abs_le.mp hM_abs).1])
  have h2_lo : (2 : ℝ) ^ (-M) ≤ (2 : ℝ) ^ (-|1 / 2 - σ|) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hM_abs)
  have h2_hi : (2 : ℝ) ^ |1 / 2 - σ| ≤ (2 : ℝ) ^ M :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hM_abs
  rw [hnorm_split]; refine ⟨hneR _ (hneG hB1.1), hneR _ (hneG hB2.1), ?_, ?_⟩
  · calc (2 * π) ^ (-M) * (g₁ / g₂) * (2 : ℝ) ^ (-M) * |t| ^ (1 / 2 - σ)
        ≤ (2 * π) ^ (σ - 1 / 2) * (g₁ / g₂) * ((2 : ℝ) ^ (-|1 / 2 - σ|) * |t| ^ (1 / 2 - σ)) := by
          rw [mul_assoc ((2 * π) ^ (-M) * (g₁ / g₂))]; gcongr
      _ ≤ (2 * π) ^ (σ - 1 / 2) * (g₁ / g₂) * |t + μ.im| ^ (1 / 2 - σ) := by gcongr; exact hpow.1
      _ = (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
            ((g₁ / g₂) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ))) := by
          rw [← hK_eq]; ring
      _ ≤ (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
            (‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖) :=
          mul_le_mul_of_nonneg_left hq_lo (by positivity)
  · calc (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
          (‖Complex.Gamma ((1 - s + conj μ) / 2)‖ / ‖Complex.Gamma ((s + μ) / 2)‖)
        ≤ (Real.pi : ℝ) ^ ((2 * σ - 1) / 2) *
            ((g₂ / g₁) * ((2 : ℝ) ^ (-(1 / 2 - σ)) * |t + μ.im| ^ (1 / 2 - σ))) :=
          mul_le_mul_of_nonneg_left hq_hi (by positivity)
      _ = (2 * π) ^ (σ - 1 / 2) * (g₂ / g₁) * |t + μ.im| ^ (1 / 2 - σ) := by
          rw [← hK_eq]; ring
      _ ≤ (2 * π) ^ (σ - 1 / 2) * (g₂ / g₁) * ((2 : ℝ) ^ |1 / 2 - σ| * |t| ^ (1 / 2 - σ)) := by
          gcongr; exact hpow.2
      _ ≤ (2 * π) ^ M * (g₂ / g₁) * (2 : ℝ) ^ M * |t| ^ (1 / 2 - σ) := by
          rw [mul_assoc ((2 * π) ^ M * (g₂ / g₁))]; gcongr

private lemma gammaFactor_ne_zero_of_im_gt (d : AnalyticLFunctionData) {z : ℂ}
    (hz : (d.gammaR.map fun μ ↦ |μ.im|).sum + (d.gammaC.map fun ν ↦ |ν.im|).sum < |z.im|) :
    d.gammaFactor z ≠ 0 := by
  intro h0
  have hR0 := multiset_map_abs_sum_nonneg d.gammaR Complex.im
  have hC0 := multiset_map_abs_sum_nonneg d.gammaC Complex.im
  rcases (d.gammaFactor_eq_zero_iff z).mp h0 with ⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩
  · have him := congrArg Complex.im hn
    simp only [add_im, neg_im, mul_im, re_ofNat, natCast_im, mul_zero, im_ofNat, natCast_re,
      zero_mul, add_zero, neg_zero] at him
    have hμle := multiset_map_abs_le_sum d.gammaR Complex.im hμ
    have habs : |z.im| = |μ.im| := by rw [show z.im = -μ.im by linarith, abs_neg]
    linarith
  · have him := congrArg Complex.im hn
    simp only [add_im, neg_im, natCast_im, neg_zero] at him
    have hνle := multiset_map_abs_le_sum d.gammaC Complex.im hν
    have habs : |z.im| = |ν.im| := by rw [show z.im = -ν.im by linarith, abs_neg]
    linarith

private lemma dual_gammaFactor_one_sub_ne_zero_of_im_gt (d : AnalyticLFunctionData) {z : ℂ}
    (hz : (d.gammaR.map fun μ ↦ |μ.im|).sum + (d.gammaC.map fun ν ↦ |ν.im|).sum < |z.im|) :
    d.dual.gammaFactor (1 - z) ≠ 0 := by
  refine gammaFactor_ne_zero_of_im_gt d.dual ?_
  have hR : (d.dual.gammaR.map fun μ ↦ |μ.im|).sum = (d.gammaR.map fun μ ↦ |μ.im|).sum := by
    simp [dual_gammaR, Multiset.map_map]
  have hC : (d.dual.gammaC.map fun ν ↦ |ν.im|).sum = (d.gammaC.map fun ν ↦ |ν.im|).sum := by
    simp [dual_gammaC, Multiset.map_map]
  have him : |(1 - z).im| = |z.im| := by simp
  linarith

private lemma polarOrder_eq_zero_of_im_gt (d : AnalyticLFunctionData) {z : ℂ}
    (hz : (∑ p ∈ d.polarOrder.support, |p.im|) < |z.im|) : d.polarOrder z = 0 := by
  by_contra hne
  have := Finset.single_le_sum (f := fun p : ℂ ↦ |p.im|) (fun _ _ ↦ abs_nonneg _)
    (Finsupp.mem_support_iff.mpr hne)
  linarith

private lemma strip_poly_of_hasVerticalStripGrowth {f : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f) (a : ℝ) :
    ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ := by
  intro σ₁ σ₂ _ hσ
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := TauCeti.hasVerticalStripGrowth_iff.mp hf σ₁ σ₂ hσ
  refine ⟨C * (2 : ℝ) ^ A, by positivity, A, hA, max 1 T₀, le_max_left _ _, fun σ hσm t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 T₀).trans ht
  have hstep := hbd ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσm)
    (by simpa using (le_max_right 1 T₀).trans ht)
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at hstep
  calc ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A := hstep
    _ ≤ C * (2 * |t|) ^ A := by gcongr; linarith
    _ = C * (2 : ℝ) ^ A * |t| ^ A := by rw [Real.mul_rpow zero_le_two (abs_nonneg t), mul_assoc]

/-- The archimedean and conductor functional-equation factor
`W(s, d) = ε_d · N_d^(1/2 - s) · γ_d(s)⁻¹ · γ_{d^∨}(1 - s)` appearing in the asymmetric
functional equation `d.lFunction s = d.feFactor s * d.dual.lFunction (1 - s)`. -/
def feFactor (d : AnalyticLFunctionData) (s : ℂ) : ℂ :=
  d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
    d.invGammaFactor s * d.dual.gammaFactor (1 - s)

/-- Definitional expansion of `AnalyticLFunctionData.feFactor`. -/
theorem feFactor_def (d : AnalyticLFunctionData) (s : ℂ) :
    d.feFactor s =
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        d.invGammaFactor s * d.dual.gammaFactor (1 - s) := by
  rfl

/-- Asymmetric functional equation written in terms of `AnalyticLFunctionData.feFactor`. -/
theorem HasFunctionalEquation.lFunction_eq_feFactor_mul_dual
    {d : AnalyticLFunctionData} (hF : d.HasFunctionalEquation)
    (hM : d.HasMeromorphicContinuation) {s : ℂ}
    (hs : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    lFunction d s = d.feFactor s * lFunction d.dual (1 - s) := by
  rw [feFactor_def]
  exact PaperLib.LSeries.HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub
    hF hM hs hγ

/-- At any point `s` where `d.dual.gammaFactor (1 - s) ≠ 0`, `d.feFactor` is analytic at `s`. -/
theorem analyticAt_feFactor (d : AnalyticLFunctionData) {s : ℂ}
    (hγ : d.dual.gammaFactor (1 - s) ≠ 0) : AnalyticAt ℂ d.feFactor s := by
  have hpos : 0 < (((d.conductor : ℕ) : ℂ).re) := by exact_mod_cast d.conductor.pos
  have hN : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - z)) s := by
    fun_prop (disch := exact Or.inl hpos)
  have hdual : AnalyticAt ℂ (fun z : ℂ ↦ d.dual.gammaFactor (1 - z)) s :=
    (d.dual.analyticAt_gammaFactor hγ).comp (analyticAt_const.sub analyticAt_id)
  have heq : d.feFactor = fun z : ℂ ↦ d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - z) *
      d.invGammaFactor z * d.dual.gammaFactor (1 - z) := funext d.feFactor_def
  rw [heq]
  exact ((analyticAt_const.mul hN).mul (d.analyticAt_invGammaFactor s)).mul hdual

/-- The functional-equation factor `d.feFactor` is analytic on `{z : ℂ | T_p < |z.im|}` for an
explicit height threshold `T_p ≥ 1`. -/
theorem exists_analyticOnNhd_feFactor (d : AnalyticLFunctionData) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧ AnalyticOnNhd ℂ d.feFactor {z : ℂ | T_p < |z.im|} := by
  let T_p : ℝ := (d.gammaR.map fun μ ↦ |μ.im|).sum + (d.gammaC.map fun ν ↦ |ν.im|).sum + 1
  refine ⟨T_p, by
      linarith [multiset_map_abs_sum_nonneg d.gammaR Complex.im,
        multiset_map_abs_sum_nonneg d.gammaC Complex.im],
    fun z hz ↦ d.analyticAt_feFactor (dual_gammaFactor_one_sub_ne_zero_of_im_gt d ?_)⟩
  dsimp [T_p] at hz; linarith

/-- Uniform two-sided vertical-strip Stirling comparability for the archimedean ratio
`d.invGammaFactor s * d.dual.gammaFactor (1 - s)` on `σ ∈ [σ₁, σ₂]` at large height `|t|`. -/
theorem exists_gammaFactor_ratio_strip_bounds (d : AnalyticLFunctionData) (σ₁ σ₂ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 4 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        d.gammaFactor s ≠ 0 ∧ d.dual.gammaFactor (1 - s) ≠ 0 ∧
        c₁ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) ≤
          ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ ∧
        ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ ≤
          c₂ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := by
  let e := d.legendreSplit
  let mR : ℝ := (e.gammaR.map fun μ ↦ |μ.re|).sum + 1
  let mI : ℝ := (e.gammaR.map fun μ ↦ |μ.im|).sum + 1
  have hmI : 0 ≤ mI := add_nonneg (multiset_map_abs_sum_nonneg _ _) zero_le_one
  obtain ⟨g₁, g₂, hg₁, hg₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds
    (min (σ₁ - mR) (1 - σ₂ - mR) / 2) (max (σ₂ + mR) (1 - σ₁ + mR) / 2)
  let M : ℝ := max |1 / 2 - σ₁| |1 / 2 - σ₂|
  let p₁ : ℝ := (2 * π) ^ (-M) * (g₁ / g₂) * (2 : ℝ) ^ (-M)
  let p₂ : ℝ := (2 * π) ^ M * (g₂ / g₁) * (2 : ℝ) ^ M
  refine ⟨p₁ ^ e.gammaR.card, p₂ ^ e.gammaR.card, 2 * (2 + mI), by dsimp [p₁]; positivity,
    by dsimp [p₂]; positivity, by linarith, fun σ hσm t ht ↦ ?_⟩
  intro s
  have hR := fun μ (hμ : μ ∈ e.gammaR) ↦ single_gammaR_ratio_strip_bounds hg₁ hg₂ hG hσm hmI ht
    ((multiset_map_abs_le_sum e.gammaR Complex.re hμ).trans (by dsimp [mR]; linarith))
    ((multiset_map_abs_le_sum e.gammaR Complex.im hμ).trans (by dsimp [mI]; linarith))
  have hgam_s : d.gammaFactor s ≠ 0 := by
    rw [← d.gammaFactor_legendreSplit s, gammaFactor_def]
    simp only [legendreSplit_gammaC, Multiset.map_zero, Multiset.prod_zero, mul_one]
    exact Multiset.prod_ne_zero fun hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, h0⟩; exact (hR μ hμ).1 h0
  have hgam_d : d.dual.gammaFactor (1 - s) ≠ 0 := by
    rw [← d.dual.gammaFactor_legendreSplit (1 - s), ← d.dual_legendreSplit, gammaFactor_def]
    simp only [dual_gammaR, dual_gammaC, legendreSplit_gammaC, Multiset.map_zero,
      Multiset.prod_zero, mul_one, Multiset.map_map]
    exact Multiset.prod_ne_zero fun hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, h0⟩; exact (hR μ hμ).2.1 h0
  have hprod_eq : d.invGammaFactor s * d.dual.gammaFactor (1 - s) =
      (e.gammaR.map fun μ ↦ (Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ)).prod := by
    rw [← d.invGammaFactor_legendreSplit s, ← d.dual.gammaFactor_legendreSplit (1 - s),
      ← d.dual_legendreSplit, invGammaFactor_eq_prod, gammaFactor_def]
    simp only [dual_gammaR, dual_gammaC, legendreSplit_gammaC, Multiset.map_zero,
      Multiset.prod_zero, mul_one, Multiset.map_map, Function.comp_def, ← Multiset.prod_map_mul]
    rfl
  have hcard : (d.degree : ℝ) = e.gammaR.card := by
    have := d.degree_legendreSplit
    rw [degree_def, legendreSplit_gammaC, Multiset.card_zero, mul_zero, add_zero] at this
    exact_mod_cast this.symm
  have hbd := multiset_prod_norm_bounds e.gammaR
    (fun μ ↦ (Complex.Gammaℝ (s + μ))⁻¹ * Complex.Gammaℝ (1 - s + conj μ))
    (p₁ * |t| ^ (1 / 2 - σ)) (p₂ * |t| ^ (1 / 2 - σ))
    (by dsimp [p₁]; positivity) fun μ hμ ↦ (hR μ hμ).2.2
  have hpow_c : ∀ c : ℝ, (c * |t| ^ (1 / 2 - σ)) ^ e.gammaR.card =
      c ^ e.gammaR.card * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := fun c ↦ by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (abs_nonneg _), hcard]
    congr 1; congr 1; ring
  rw [hpow_c, hpow_c, ← hprod_eq] at hbd; exact ⟨hgam_s, hgam_d, hbd.1, hbd.2⟩

/-- Uniform two-sided vertical-strip Stirling comparability for `d.feFactor` on `σ ∈ [σ₁, σ₂]`
at large height `|t|`, assuming `‖d.rootNumber‖ = 1`. -/
theorem exists_feFactor_strip_bounds
    {d : AnalyticLFunctionData} (hε : ‖d.rootNumber‖ = 1) (σ₁ σ₂ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 4 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        d.gammaFactor s ≠ 0 ∧ d.dual.gammaFactor (1 - s) ≠ 0 ∧
        c₁ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) ≤ ‖d.feFactor s‖ ∧
        ‖d.feFactor s‖ ≤ c₂ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := by
  obtain ⟨g₁, g₂, T₀, hg₁, hg₂, hT₀, hgam⟩ := d.exists_gammaFactor_ratio_strip_bounds σ₁ σ₂
  have hNpos : (0 : ℝ) < (d.conductor : ℝ) := Nat.cast_pos.mpr d.conductor.pos
  have hNge1 : (1 : ℝ) ≤ (d.conductor : ℝ) := Nat.one_le_cast.mpr d.conductor.pos
  refine ⟨(d.conductor : ℝ) ^ (1 / 2 - σ₂) * g₁, (d.conductor : ℝ) ^ (1 / 2 - σ₁) * g₂,
    T₀, by positivity, by positivity, hT₀, fun σ hσm t ht ↦ ?_⟩
  intro s
  obtain ⟨hsγ, hdγ, hlo, hhi⟩ := hgam σ hσm t ht
  have hnorm : ‖d.feFactor s‖ = (d.conductor : ℝ) ^ (1 / 2 - σ) *
      ‖d.invGammaFactor s * d.dual.gammaFactor (1 - s)‖ := by
    have hN : ‖((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s)‖ = (d.conductor : ℝ) ^ (1 / 2 - σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      congr 1; simp [s]
    rw [feFactor_def, mul_assoc (d.rootNumber * _), norm_mul, norm_mul, hε,
      one_mul, hN]
  have hNlo : (d.conductor : ℝ) ^ (1 / 2 - σ₂) ≤ (d.conductor : ℝ) ^ (1 / 2 - σ) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [hσm.2])
  have hNhi : (d.conductor : ℝ) ^ (1 / 2 - σ) ≤ (d.conductor : ℝ) ^ (1 / 2 - σ₁) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [hσm.1])
  refine ⟨hsγ, hdγ, ?_, ?_⟩
  · rw [hnorm, mul_assoc]
    exact mul_le_mul hNlo hlo (by positivity) (by positivity)
  · rw [hnorm, mul_assoc]
    exact mul_le_mul hNhi hhi (norm_nonneg _) (by positivity)

/-- Assuming `‖d.rootNumber‖ = 1`, the functional-equation factor `d.feFactor` has polynomial
vertical-strip growth (`TauCeti.HasVerticalStripGrowth`). -/
theorem hasVerticalStripGrowth_feFactor
    {d : AnalyticLFunctionData} (hε : ‖d.rootNumber‖ = 1) :
    TauCeti.HasVerticalStripGrowth d.feFactor := by
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b _
  obtain ⟨_, c₂, T₀, _, hc₂, hT₀, hbd⟩ := d.exists_feFactor_strip_bounds hε a b
  let A : ℝ := max 0 ((d.degree : ℝ) * (1 / 2 - a))
  refine ⟨c₂, hc₂, A, le_max_left _ _, T₀, by linarith, fun s hs ht ↦ ?_⟩
  have hstep := (hbd s.re hs s.im ht).2.2.2
  rw [Complex.re_add_im s] at hstep
  have hexp : (d.degree : ℝ) * (1 / 2 - s.re) ≤ A :=
    (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (Nat.cast_nonneg d.degree)).trans
      (le_max_right _ _)
  calc ‖d.feFactor s‖ ≤ c₂ * |s.im| ^ ((d.degree : ℝ) * (1 / 2 - s.re)) := hstep
    _ ≤ c₂ * |s.im| ^ A := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hc₂.le
    _ ≤ c₂ * (1 + |s.im|) ^ A := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (le_max_left _ _)) hc₂.le

/-- Exact Lindelöf growth exponent of `d.feFactor` along every vertical line `Re s = σ`, assuming
`‖d.rootNumber‖ = 1`. -/
theorem lindelofMu_feFactor
    {d : AnalyticLFunctionData} (hε : ‖d.rootNumber‖ = 1) (σ : ℝ) :
    lindelofMu d.feFactor σ = max 0 ((d.degree : ℝ) * (1 / 2 - σ)) := by
  set e : ℝ := (d.degree : ℝ) * (1 / 2 - σ)
  obtain ⟨c₁, c₂, T₀, hc₁, hc₂, hT₀, hbd⟩ := d.exists_feFactor_strip_bounds hε σ σ
  have hord : HasVerticalLineOrder d.feFactor σ (max 0 e) := by
    rw [hasVerticalLineOrder_def]
    refine ⟨c₂, hc₂, T₀, by linarith, fun t ht ↦ ?_⟩
    have hhi := (hbd σ ⟨le_rfl, le_rfl⟩ t ht).2.2.2
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 e)) hc₂.le)
  refine le_antisymm (lindelofMu_le_of_hasVerticalLineOrder (le_max_left 0 e) hord)
    (max_le (lindelofMu_nonneg d.feFactor σ) ?_)
  rw [lindelofMu_def]
  refine le_csInf ⟨max 0 e, le_max_left 0 e, hord⟩ fun k hk ↦ ?_
  by_contra hlt; push Not at hlt
  obtain ⟨C, _, T₁, _, hbd_k⟩ := (hasVerticalLineOrder_def _ _ _).mp hk.2
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hlt)).eventually_gt_atTop (C / c₁))
  let t : ℝ := max (max T₀ T₁) T₂
  have ht_pos : 0 < t := by linarith [le_max_left T₀ T₁, le_max_left (max T₀ T₁) T₂]
  have hlo := (hbd σ ⟨le_rfl, le_rfl⟩ t
    (by rw [abs_of_pos ht_pos]; exact (le_max_left T₀ T₁).trans (le_max_left _ _))).2.2.1
  have hhi := hbd_k t
    (by rw [abs_of_pos ht_pos]; exact (le_max_right T₀ T₁).trans (le_max_left _ _))
  rw [abs_of_pos ht_pos] at hlo hhi
  have hgt : C / c₁ < t ^ (e - k) := hT₂ t (le_max_right _ _)
  rw [Real.rpow_sub ht_pos, div_lt_div_iff₀ hc₁ (Real.rpow_pos_of_pos ht_pos k)] at hgt
  linarith

/-! ### Section 2: Lindelöf μ-function and convexity bounds for `d.lFunction` -/

private lemma differentiableOn_lFunction_of_one_lt_abs_im {d : AnalyticLFunctionData}
    (hP : d.HasAtMostSimplePoleAtOne) (a : ℝ) :
    DifferentiableOn ℂ (lFunction d) {z : ℂ | a < z.re ∧ (1 : ℝ) < |z.im|} :=
  fun z hz ↦ (hP.1 z fun h1 ↦ by
    have hz2 : (1 : ℝ) < |z.im| := hz.2
    rw [h1, one_im, abs_zero] at hz2; linarith).differentiableAt.differentiableWithinAt

private lemma norm_LSeries_le_of_re_ge {c : ℕ → ℂ} {σ₀ : ℝ}
    (hsum : Summable fun n ↦ ‖LSeries.term c (σ₀ : ℂ) n‖) {z : ℂ} (hz : σ₀ ≤ z.re) :
    ‖LSeries c z‖ ≤ ∑' n, ‖LSeries.term c (σ₀ : ℂ) n‖ := by
  have hle : ∀ n : ℕ, ‖LSeries.term c z n‖ ≤ ‖LSeries.term c (σ₀ : ℂ) n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
      gcongr; exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have hsum_z : Summable fun n ↦ ‖LSeries.term c z n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum
  exact (norm_tsum_le_tsum_norm hsum_z).trans (hsum_z.tsum_le_tsum hle hsum)

/-- **Global convexity of the Lindelöf function** for an uncompleted analytic L-function
`d.lFunction`. -/
theorem convexOn_lindelofMu_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) :
    ConvexOn ℝ Set.univ (lindelofMu (lFunction d)) := by
  have hstrip := hP.hasVerticalStripGrowth_lFunction hG hD hM hF hFO
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  let a : ℝ := min x y - 1
  exact (convexOn_lindelofMu (a := a) ⟨1, le_rfl, differentiableOn_lFunction_of_one_lt_abs_im hP a⟩
    (strip_poly_of_hasVerticalStripGrowth hstrip a)).2
    (show a < x by dsimp [a]; linarith [min_le_left x y])
    (show a < y by dsimp [a]; linarith [min_le_right x y]) hp hq hpq

/-- **Global continuity of the Lindelöf function** for an uncompleted analytic L-function
`d.lFunction`. -/
theorem continuous_lindelofMu_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) :
    Continuous (lindelofMu (lFunction d)) :=
  continuousOn_univ.mp
    ((convexOn_lindelofMu_lFunction hG hD hM hF hFO hP).continuousOn isOpen_univ)

/-- The Lindelöf exponent of `d.lFunction` vanishes identically on the closed half-line `[1, ∞)`. -/
theorem lindelofMu_lFunction_eq_zero_of_one_le {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (σ : ℝ) (hσ : 1 ≤ σ) :
    lindelofMu (lFunction d) σ = 0 := by
  refine lindelofMu_eq_zero_of_ge_of_forall_gt
    ((continuous_lindelofMu_lFunction hG hD hM hF hFO hP).continuousOn.mono
      (Set.subset_univ (Set.Ioi (0 : ℝ))))
    zero_lt_one (fun τ hτ ↦ ?_) σ hσ
  let T₀ : ℝ := (∑ p ∈ d.polarOrder.support, |p.im|) +
    (d.gammaR.map fun μ ↦ |μ.im|).sum + (d.gammaC.map fun ν ↦ |ν.im|).sum + 1
  have hT₀ : 1 ≤ T₀ := by
    dsimp [T₀]
    linarith [Finset.sum_nonneg (s := d.polarOrder.support) fun p _ ↦ abs_nonneg p.im,
      multiset_map_abs_sum_nonneg d.gammaR Complex.im,
      multiset_map_abs_sum_nonneg d.gammaC Complex.im]
  rw [lindelofMu_congr (g := LSeries d.coeff) ⟨T₀, hT₀, fun t ht ↦ ?_⟩]
  · exact lindelofMu_eq_zero_of_LSeries
      (hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le.mp hG) (fun _ _ ↦ rfl) τ hτ
  · let s : ℂ := (τ : ℂ) + (t : ℂ) * I
    have hsre : 1 < s.re := by simpa [s] using hτ
    have hsim : |s.im| = |t| := by simp [s]
    have hp : d.polarOrder s = 0 := polarOrder_eq_zero_of_im_gt d (by
      rw [hsim]; dsimp [T₀] at ht
      linarith [multiset_map_abs_sum_nonneg d.gammaR Complex.im,
        multiset_map_abs_sum_nonneg d.gammaC Complex.im])
    have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_im_gt d (by
      rw [hsim]; dsimp [T₀] at ht
      linarith [Finset.sum_nonneg (s := d.polarOrder.support) fun p _ ↦ abs_nonneg p.im])
    exact PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries hD hM hsre hp hγ

/-- **Uniform left-half-plane bound** for `d.lFunction`: on any closed vertical strip
`[σ₁, σ₂] ⊂ (-∞, 0)`, `‖d.lFunction (σ + t * I)‖ ≤ C * |t| ^ (deg(d) * (1 / 2 - σ))` uniformly
at sufficiently large height `|t|`. -/
theorem exists_left_strip_bound_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : σ₂ < 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := by
  obtain ⟨_, c₂, T_fe, _, hc₂, hT_fe, hfe⟩ :=
    d.exists_feFactor_strip_bounds hF.norm_rootNumber σ₁ σ₂
  let σ₀ : ℝ := 1 - σ₂
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hsum : Summable fun n ↦ ‖LSeries.term d.dual.coeff (σ₀ : ℂ) n‖ :=
    (hG.dual.LSeriesSummable (s := (σ₀ : ℂ)) (by simpa using hσ₀)).norm
  let M : ℝ := ∑' n, ‖LSeries.term d.dual.coeff (σ₀ : ℂ) n‖
  have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ norm_nonneg _
  let T_pol : ℝ := (∑ p ∈ d.polarOrder.support, |p.im|) + 1
  refine ⟨c₂ * (M + 1), by positivity, max T_fe T_pol,
    le_max_of_le_left (by linarith), fun σ hσm t ht ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hfe_s := hfe σ hσm t ((le_max_left T_fe T_pol).trans ht)
  have hp : d.polarOrder s = 0 := polarOrder_eq_zero_of_im_gt d (by
    have h1 := (le_max_right T_fe T_pol).trans ht
    simpa [s, T_pol] using show (∑ p ∈ d.polarOrder.support, |p.im|) < |t| by
      dsimp [T_pol] at h1; linarith)
  have hdual_hp : d.dual.polarOrder (1 - s) = 0 := by
    rw [dual_polarOrder_apply, map_sub, map_one, hF.polarOrder_one_sub_conj, hp]
  have h1s_re : σ₀ ≤ (1 - s).re := by simp [s, σ₀]; linarith [hσm.2]
  have hdual_eq : lFunction d.dual (1 - s) = LSeries d.dual.coeff (1 - s) :=
    PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries
      hD.dual hM.dual (hσ₀.trans_le h1s_re) hdual_hp hfe_s.2.1
  have hdual_le : ‖lFunction d.dual (1 - s)‖ ≤ M + 1 :=
    (hdual_eq ▸ norm_LSeries_le_of_re_ge hsum h1s_re).trans (by linarith)
  rw [hF.lFunction_eq_feFactor_mul_dual hM hp hfe_s.2.1, norm_mul]
  calc ‖d.feFactor s‖ * ‖lFunction d.dual (1 - s)‖
      ≤ (c₂ * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ))) * (M + 1) :=
        mul_le_mul hfe_s.2.2.2 hdual_le (norm_nonneg _) (by positivity)
    _ = c₂ * (M + 1) * |t| ^ ((d.degree : ℝ) * (1 / 2 - σ)) := by ring

/-- Left-half-plane upper bound on the Lindelöf exponent of `d.lFunction`:
`lindelofMu d.lFunction σ ≤ deg(d) * (1 / 2 - σ)` for all `σ ≤ 0`. -/
theorem lindelofMu_lFunction_le_of_nonpos {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (σ : ℝ) (hσ : σ ≤ 0) :
    lindelofMu (lFunction d) σ ≤ (d.degree : ℝ) * (1 / 2 - σ) := by
  have hneg : ∀ τ : ℝ, τ < 0 → lindelofMu (lFunction d) τ ≤ (d.degree : ℝ) * (1 / 2 - τ) := by
    intro τ hτ
    obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_left_strip_bound_lFunction hG hD hM hF τ hτ
    exact lindelofMu_le_of_hasVerticalLineOrder
      (mul_nonneg (Nat.cast_nonneg d.degree) (by linarith))
      ((hasVerticalLineOrder_def _ _ _).mpr
        ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd τ ⟨le_rfl, le_rfl⟩ t ht⟩)
  rcases eq_or_lt_of_le hσ with rfl | hlt
  · let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
    have hu : Tendsto u atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h1 : Tendsto (fun n ↦ lindelofMu (lFunction d) (u n)) atTop
        (𝓝 (lindelofMu (lFunction d) 0)) :=
      ((continuous_lindelofMu_lFunction hG hD hM hF hFO hP).tendsto 0).comp hu
    have h2 : Tendsto (fun n ↦ (d.degree : ℝ) * (1 / 2 - u n)) atTop
        (𝓝 ((d.degree : ℝ) * (1 / 2 - 0))) :=
      (tendsto_const_nhds.sub hu).const_mul (d.degree : ℝ)
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n ↦ hneg (u n) (neg_lt_zero.mpr (by positivity)))
  · exact hneg σ hlt

/-- **Convexity bound for the Lindelöf exponent** in the critical strip:
`lindelofMu d.lFunction σ ≤ deg(d) * ((1 - σ) / 2)` for all `σ ∈ [0, 1]`. -/
theorem lindelofMu_lFunction_le_of_mem_Icc {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu (lFunction d) σ ≤ (d.degree : ℝ) * ((1 - σ) / 2) := by
  have hconv := (convexOn_lindelofMu_lFunction hG hD hM hF hFO hP).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
  have h0 := lindelofMu_lFunction_le_of_nonpos hG hD hM hF hFO hP 0 le_rfl
  have h1 := lindelofMu_lFunction_eq_zero_of_one_le hG hD hM hF hFO hP 1 le_rfl
  rw [h1, mul_zero, add_zero] at hconv
  calc lindelofMu (lFunction d) σ
      ≤ (1 - σ) * lindelofMu (lFunction d) 0 := hconv
    _ ≤ (1 - σ) * ((d.degree : ℝ) * (1 / 2 - 0)) :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hσ.2)
    _ = (d.degree : ℝ) * ((1 - σ) / 2) := by ring

/-- **Uniform vertical-strip bound with Lindelöf exponent `μ_L(σ) + ε`** on any compact strip
`[σ₁, σ₂]`. -/
theorem exists_uniform_strip_bound_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (lindelofMu (lFunction d) σ + ε) :=
  exists_uniform_strip_bound_lindelofMu (a := σ₁ - 1)
    ⟨1, le_rfl, differentiableOn_lFunction_of_one_lt_abs_im hP (σ₁ - 1)⟩
    (strip_poly_of_hasVerticalStripGrowth
      (hP.hasVerticalStripGrowth_lFunction hG hD hM hF hFO) (σ₁ - 1))
    (sub_one_lt σ₁) hσ hε

/-- **Uniform critical-strip convexity bound**: for every `ε > 0`,
`‖d.lFunction (σ + t * I)‖ ≤ C * |t| ^ (deg(d) * ((1 - σ) / 2) + ε)` uniformly on `σ ∈ [0, 1]`
and `T₀ ≤ |t|`. -/
theorem exists_uniform_convexity_bound_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((d.degree : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_strip_bound_lFunction hG hD hM hF hFO hP (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_lFunction_le_of_mem_Icc hG hD hM hF hFO hP σ hσm]))
    hC.le

/-- **Uniform convexity bound on `[1 / 2, 1]`**: for every `ε > 0`,
`‖d.lFunction (σ + t * I)‖ ≤ C * |t| ^ (deg(d) * ((1 - σ) / 2) + ε)` uniformly on
`σ ∈ [1 / 2, 1]` and `T₀ ≤ |t|`. -/
theorem exists_uniform_convexity_bound_lFunction_half_one {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((d.degree : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_lFunction hG hD hM hF hFO hP hε
  exact ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ hbd σ ⟨by linarith [hσm.1], hσm.2⟩ t ht⟩

/-- **Critical-line convexity bound**: for every `ε > 0`,
`‖d.lFunction (1 / 2 + t * I)‖ ≤ C * |t| ^ (deg(d) / 4 + ε)` for all `T₀ ≤ |t|`. -/
theorem exists_critical_line_convexity_bound_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((d.degree : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_lFunction hG hD hM hF hFO hP hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  have hstep := hbd (1 / 2) (by constructor <;> norm_num) t ht
  rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; rfl,
    show (d.degree : ℝ) * ((1 - (1 / 2 : ℝ)) / 2) + ε = (d.degree : ℝ) / 4 + ε by ring] at hstep
  exact hstep

/-- **One-line convexity bound**: for every `ε > 0`,
`‖d.lFunction (1 + t * I)‖ ≤ C * |t| ^ ε` for all `T₀ ≤ |t|`. -/
theorem exists_one_line_convexity_bound_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖lFunction d ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_lFunction hG hD hM hF hFO hP hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-! ### Section 3: Holomorphic derivatives and Leibniz functional equation -/

/-- **Unexpanded Leibniz functional equation** for iterated derivatives of `d.lFunction`: at any
point `s` with `d.polarOrder s = 0` and `d.dual.gammaFactor (1 - s) ≠ 0`,
`iteratedDeriv k d.lFunction s` expands by the product rule on
`d.feFactor * (d.dual.lFunction ∘ (1 - ·))`. -/
theorem iteratedDeriv_lFunction_eq_sum_feFactor_comp {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    {s : ℂ} (hp : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) (k : ℕ) :
    iteratedDeriv k (lFunction d) s =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * iteratedDeriv m d.feFactor s *
        iteratedDeriv (k - m) (fun z ↦ lFunction d.dual (1 - z)) s := by
  have hfe_an : AnalyticAt ℂ d.feFactor s := d.analyticAt_feFactor hγ
  have hdual_hp : d.dual.polarOrder (1 - s) = 0 := by
    rw [dual_polarOrder_apply, map_sub, map_one, hF.polarOrder_one_sub_conj, hp]
  have hdual_an : AnalyticAt ℂ (fun z ↦ lFunction d.dual (1 - z)) s :=
    (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
      hM.dual hdual_hp).comp (analyticAt_const.sub analyticAt_id)
  have hγ_ev : ∀ᶠ z in 𝓝 s, d.dual.gammaFactor (1 - z) ≠ 0 :=
    ((d.dual.analyticAt_gammaFactor hγ).comp
      (analyticAt_const.sub analyticAt_id)).continuousAt.eventually_ne hγ
  have hp_ev : ∀ᶠ z in 𝓝 s, d.polarOrder z = 0 := by
    filter_upwards [d.polarOrder.support.finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simpa [Finsupp.mem_support_iff] using hp)] with z hz
    simpa [Finsupp.mem_support_iff] using hz
  have hev : lFunction d =ᶠ[𝓝 s] fun z ↦ d.feFactor z * lFunction d.dual (1 - z) := by
    filter_upwards [hp_ev, hγ_ev] with z hzp hzγ
    exact hF.lFunction_eq_feFactor_mul_dual hM hzp hzγ
  rw [hev.iteratedDeriv_eq k]
  exact iteratedDeriv_fun_mul (hfe_an.contDiffAt.of_le le_top) (hdual_an.contDiffAt.of_le le_top)

/-- **Signed Leibniz functional equation** for iterated derivatives of `d.lFunction`: at any point
`s` with `d.polarOrder s = 0` and `d.dual.gammaFactor (1 - s) ≠ 0`,
`L^{(k)}(d, s) = ∑_{m=0}^k C(k, m) (-1)^{k - m} W^{(m)}(s, d) L^{(k - m)}(d^∨, 1 - s)`. -/
theorem iteratedDeriv_lFunction_eq_sum_feFactor {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    {s : ℂ} (hp : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) (k : ℕ) :
    iteratedDeriv k (lFunction d) s =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * ((-1 : ℂ) ^ (k - m)) *
        iteratedDeriv m d.feFactor s * iteratedDeriv (k - m) (lFunction d.dual) (1 - s) := by
  rw [iteratedDeriv_lFunction_eq_sum_feFactor_comp hM hF hp hγ k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsub := congrFun (iteratedDeriv_comp_const_sub (k - m) (lFunction d.dual) (1 : ℂ)) s
  simp only [smul_eq_mul] at hsub
  rw [hsub]; ring

/-- Uniform large-height validity of the signed Leibniz functional equation for all derivative
orders `k : ℕ`. -/
theorem exists_height_iteratedDeriv_lFunction_eq_sum_feFactor {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧ ∀ k : ℕ, ∀ s : ℂ, T_p < |s.im| →
      iteratedDeriv k (lFunction d) s =
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * ((-1 : ℂ) ^ (k - m)) *
          iteratedDeriv m d.feFactor s * iteratedDeriv (k - m) (lFunction d.dual) (1 - s) := by
  let T_p : ℝ := (∑ p ∈ d.polarOrder.support, |p.im|) +
    (d.gammaR.map fun μ ↦ |μ.im|).sum + (d.gammaC.map fun ν ↦ |ν.im|).sum + 1
  have hP0 : 0 ≤ ∑ p ∈ d.polarOrder.support, |p.im| :=
    Finset.sum_nonneg fun p _ ↦ abs_nonneg p.im
  have hR0 := multiset_map_abs_sum_nonneg d.gammaR Complex.im
  have hC0 := multiset_map_abs_sum_nonneg d.gammaC Complex.im
  refine ⟨T_p, by dsimp [T_p]; linarith, fun k s hs ↦
    iteratedDeriv_lFunction_eq_sum_feFactor hM hF
      (polarOrder_eq_zero_of_im_gt d (by dsimp [T_p] at hs; linarith))
      (dual_gammaFactor_one_sub_ne_zero_of_im_gt d (by dsimp [T_p] at hs; linarith)) k⟩

/-- Every iterated complex derivative of `d.feFactor` has polynomial vertical-strip growth,
assuming `‖d.rootNumber‖ = 1`. -/
theorem hasVerticalStripGrowth_iteratedDeriv_feFactor
    {d : AnalyticLFunctionData} (hε : ‖d.rootNumber‖ = 1) (m : ℕ) :
    TauCeti.HasVerticalStripGrowth (iteratedDeriv m d.feFactor) := by
  obtain ⟨T_p, hTp, han⟩ := d.exists_analyticOnNhd_feFactor
  exact hasVerticalStripGrowth_iteratedDeriv (d.hasVerticalStripGrowth_feFactor hε)
    (fun _ _ _ ↦ ⟨T_p, by linarith, han.differentiableOn.mono fun _ hz ↦ hz.2.2⟩) m

/-- Cauchy upper bound on the Lindelöf exponent of `iteratedDeriv m d.feFactor`, assuming
`‖d.rootNumber‖ = 1`. -/
theorem lindelofMu_iteratedDeriv_feFactor_le
    {d : AnalyticLFunctionData} (hε : ‖d.rootNumber‖ = 1) (m : ℕ) (σ : ℝ) :
    lindelofMu (iteratedDeriv m d.feFactor) σ ≤ max 0 ((d.degree : ℝ) * (1 / 2 - σ)) := by
  obtain ⟨T_p, hTp, han⟩ := d.exists_analyticOnNhd_feFactor
  rw [← d.lindelofMu_feFactor hε σ]
  exact lindelofMu_iteratedDeriv_le (a := σ - 1)
    ⟨T_p, hTp, han.differentiableOn.mono fun _ hz ↦ hz.2⟩
    (strip_poly_of_hasVerticalStripGrowth (d.hasVerticalStripGrowth_feFactor hε) (σ - 1))
    m (sub_one_lt σ)

/-- Every iterated complex derivative of `d.lFunction` has polynomial vertical-strip growth. -/
theorem hasVerticalStripGrowth_iteratedDeriv_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) (k : ℕ) :
    TauCeti.HasVerticalStripGrowth (iteratedDeriv k (lFunction d)) :=
  hasVerticalStripGrowth_iteratedDeriv
    (hP.hasVerticalStripGrowth_lFunction hG hD hM hF hFO)
    (fun a _ _ ↦ ⟨1, zero_le_one,
      (differentiableOn_lFunction_of_one_lt_abs_im hP a).mono fun _ hz ↦ ⟨hz.1, hz.2.2⟩⟩) k

/-- Cauchy monotonicity of the Lindelöf exponent for iterated derivatives of `d.lFunction`:
`lindelofMu (iteratedDeriv k d.lFunction) σ ≤ lindelofMu d.lFunction σ`. -/
theorem lindelofMu_iteratedDeriv_lFunction_le {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne) (k : ℕ) (σ : ℝ) :
    lindelofMu (iteratedDeriv k (lFunction d)) σ ≤ lindelofMu (lFunction d) σ :=
  lindelofMu_iteratedDeriv_le (a := σ - 1)
    ⟨1, le_rfl, differentiableOn_lFunction_of_one_lt_abs_im hP (σ - 1)⟩
    (strip_poly_of_hasVerticalStripGrowth
      (hP.hasVerticalStripGrowth_lFunction hG hD hM hF hFO) (σ - 1))
    k (sub_one_lt σ)

/-- Every iterated derivative of `d.lFunction` has vanishing Lindelöf exponent on `[1, ∞)`. -/
theorem lindelofMu_iteratedDeriv_lFunction_eq_zero_of_one_le {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (k : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) :
    lindelofMu (iteratedDeriv k (lFunction d)) σ = 0 :=
  le_antisymm
    ((lindelofMu_iteratedDeriv_lFunction_le hG hD hM hF hFO hP k σ).trans_eq
      (lindelofMu_lFunction_eq_zero_of_one_le hG hD hM hF hFO hP σ hσ))
    (lindelofMu_nonneg _ _)

/-- Left-half-plane upper bound on the Lindelöf exponent of `iteratedDeriv k d.lFunction`. -/
theorem lindelofMu_iteratedDeriv_lFunction_le_of_nonpos {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (k : ℕ) (σ : ℝ) (hσ : σ ≤ 0) :
    lindelofMu (iteratedDeriv k (lFunction d)) σ ≤ (d.degree : ℝ) * (1 / 2 - σ) :=
  (lindelofMu_iteratedDeriv_lFunction_le hG hD hM hF hFO hP k σ).trans
    (lindelofMu_lFunction_le_of_nonpos hG hD hM hF hFO hP σ hσ)

/-- Critical-strip convexity bound on the Lindelöf exponent of `iteratedDeriv k d.lFunction`. -/
theorem lindelofMu_iteratedDeriv_lFunction_le_of_mem_Icc {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (k : ℕ) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu (iteratedDeriv k (lFunction d)) σ ≤ (d.degree : ℝ) * ((1 - σ) / 2) :=
  (lindelofMu_iteratedDeriv_lFunction_le hG hD hM hF hFO hP k σ).trans
    (lindelofMu_lFunction_le_of_mem_Icc hG hD hM hF hFO hP σ hσ)

/-- Uniform vertical-strip bound for `iteratedDeriv k d.lFunction` with exponent
`lindelofMu d.lFunction σ + ε` on any compact strip `[σ₁, σ₂]`. -/
theorem exists_uniform_strip_bound_iteratedDeriv_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (k : ℕ) {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (lFunction d) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (lindelofMu (lFunction d) σ + ε) :=
  exists_uniform_strip_bound_iteratedDeriv_lindelofMu (a := σ₁ - 1)
    ⟨1, le_rfl, differentiableOn_lFunction_of_one_lt_abs_im hP (σ₁ - 1)⟩
    (strip_poly_of_hasVerticalStripGrowth
      (hP.hasVerticalStripGrowth_lFunction hG hD hM hF hFO) (σ₁ - 1))
    k (sub_one_lt σ₁) hσ hε

/-- **Uniform critical-strip convexity bound for holomorphic derivatives**: for every `k : ℕ` and
`ε > 0`, `‖iteratedDeriv k d.lFunction (σ + t * I)‖ ≤ C * |t| ^ (deg(d) * ((1 - σ) / 2) + ε)`
uniformly on `σ ∈ [0, 1]` and `T₀ ≤ |t|`. -/
theorem exists_uniform_convexity_bound_iteratedDeriv_lFunction {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hP : d.HasAtMostSimplePoleAtOne)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (lFunction d) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((d.degree : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_strip_bound_iteratedDeriv_lFunction hG hD hM hF hFO hP k (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_lFunction_le_of_mem_Icc hG hD hM hF hFO hP σ hσm]))
    hC.le

end TauCeti.LFunctions.AnalyticLFunctionData
