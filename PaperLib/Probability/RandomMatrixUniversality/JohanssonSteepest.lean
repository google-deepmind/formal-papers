module

public import PaperLib.Probability.RandomMatrixUniversality.JohanssonContour
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Steepest-Descent Phase Bounds for the Johansson Kernel

This file proves the path-integral phase perturbation identities and unified global
steepest-descent phase bounds for `ProbabilityTheory.empiricalRePhase` on the vertical line
`c_w + i y` (`y ∈ ℝ`) and the Joukowsky ellipse `joukowskyEllipse t α θ` (`θ ∈ [-π, π]`).

## Main Results

* `ProbabilityTheory.rpow_edge_bounds`, `ProbabilityTheory.rpow_rho_identities`:
  edge-scaling power identities for `N ≥ (32 / t²)⁴`.
* `ProbabilityTheory.empiricalRePhase_sub_semicircleRePhase_eq_re_integral`:
  path-integral representation of the empirical-vs-semicircle phase difference along any `C¹`
  curve in `exteriorCompact t`.
* `ProbabilityTheory.empiricalRePhase_vertical_upper`:
  unified vertical upper bound `N (F_N(c_w + i y) - F_N(2 - t)) ≤ 2 - (t³ / 2176) N^{2/3} y²`.
* `ProbabilityTheory.empiricalRePhase_ellipse_lower`:
  unified ellipse lower bound
  `N (F_N(z(θ)) - F_N(2 - t)) ≥ -2 + (1/4) N^{2/3} (1 - cos θ) + (3/(8t)) N (1 - cos θ)²`.
-/

open MeasureTheory Filter Topology Complex
open scoped BigOperators Real ComplexConjugate

namespace ProbabilityTheory

public section

/-! ### Section 1: Power-Scale Helpers and Path-Integral Phase Perturbation -/

/-- Edge-scaling power upper bounds `N^{-1/4} ≤ t² / 32` and `N^{-1/3} ≤ t² / 32` for
`N ≥ (32 / t²)⁴`. -/
theorem rpow_edge_bounds {t : ℝ} (ht0 : 0 < t) {N : ℕ} (hN : 0 < N)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ)) :
    (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ t ^ 2 / 32 ∧
      (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ t ^ 2 / 32 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h4 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ t ^ 2 / 32 := by
    have h1 : (32 / t ^ 2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hbase : 0 < 32 / t ^ 2 := by positivity
      calc (32 / t ^ 2 : ℝ) = ((32 / t ^ 2) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hbase.le]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN_lo) (by norm_num)
    calc (N : ℝ) ^ (-(1 : ℝ) / 4) = ((N : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
          rw [← Real.rpow_neg hNpos.le]; congr 1; ring
      _ ≤ (32 / t ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
      _ = t ^ 2 / 32 := by rw [inv_div]
  exact ⟨h4, (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans h4⟩

/-- Exact power-scaling identities for `ρ = t * N^{-1/3}`. -/
theorem rpow_rho_identities {t : ℝ} (ht0 : 0 < t) {N : ℕ} (hN : 0 < N) :
    let ρ := t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    (N : ℝ) ^ ((1 : ℝ) / 3) * ρ = t ∧
      (N : ℝ) ^ ((2 : ℝ) / 3) * ρ ^ 2 = t ^ 2 ∧
      (N : ℝ) * ρ ^ 3 = t ^ 3 ∧
      (N : ℝ) * ρ = t * (N : ℝ) ^ ((2 : ℝ) / 3) ∧
      (N : ℝ) * ρ ^ 4 ≤ t ^ 4 := by
  intro ρ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h1 : (N : ℝ) ^ ((1 : ℝ) / 3) * ρ = t := by
    dsimp only [ρ]; rw [mul_comm t, ← mul_assoc, ← Real.rpow_add hNpos]; norm_num
  have h2 : (N : ℝ) ^ ((2 : ℝ) / 3) * ρ ^ 2 = t ^ 2 := by
    dsimp only [ρ]; rw [mul_pow, mul_comm (t ^ 2), ← mul_assoc, sq, ← mul_assoc,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have h3 : (N : ℝ) * ρ ^ 3 = t ^ 3 := by
    dsimp only [ρ]; rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
      mul_comm (t ^ 3), ← mul_assoc]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num
  have h4 : (N : ℝ) * ρ = t * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [ρ]; rw [mul_comm t, ← mul_assoc]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num; ring
  have h5 : (N : ℝ) * ρ ^ 4 ≤ t ^ 4 := by
    have hle1 : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    rw [show ρ ^ 4 = ρ ^ 3 * ρ by ring, ← mul_assoc, h3]
    dsimp only [ρ]
    calc t ^ 3 * (t * (N : ℝ) ^ (-(1 : ℝ) / 3))
        ≤ t ^ 3 * (t * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 ht0.le) (pow_pos ht0 3).le
      _ = t ^ 4 := by ring
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma phase_err_coeff_bounds {t δ₀ η : ℝ} (ht0 : 0 < t) {N : ℕ} (hN : 0 < N)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5) :
    let R := t ^ 2 / 8
    δ₀ / R ^ 3 ≤ t ^ 3 / 10 ^ 7 ∧
      4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12) + 48 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 6) ≤
        t ^ 3 / 10 ^ 4 ∧
      4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6) + 80 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤
        t ^ 3 / 10 ^ 4 := by
  intro R
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hδR : δ₀ / R ^ 3 ≤ t ^ 3 / 10 ^ 7 := by
    have hR3 : R ^ 3 = t ^ 6 / 512 := by dsimp only [R]; ring
    rw [hR3, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : δ₀ * 512 ≤ t ^ 9 / 10 ^ 10 * 512 := by linarith
    have h2 : t ^ 3 / 10 ^ 7 * t ^ 6 = 1000 * (t ^ 9 / 10 ^ 10) := by ring
    have hpos9 : 0 < t ^ 9 / 10 ^ 10 := by positivity
    linarith
  have h12 : (N : ℝ) ^ (-(1 : ℝ) / 12) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h6 : (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h4 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hp12 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 12) := (Real.rpow_pos_of_pos hNpos _).le
  have hp6 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos hNpos _).le
  have hp4 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := (Real.rpow_pos_of_pos hNpos _).le
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  refine ⟨hδR, ?_, ?_⟩
  · have ha : 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12) ≤ 4 * (t ^ 3 / 10 ^ 5) := by
      calc 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12)
          ≤ 4 * (t ^ 3 / 10 ^ 5) * (N : ℝ) ^ (-(1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_right (by linarith) hp12
        _ ≤ 4 * (t ^ 3 / 10 ^ 5) * 1 := mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 4 * (t ^ 3 / 10 ^ 5) := mul_one _
    have hb : 48 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ 48 * (t ^ 3 / 10 ^ 7) := by
      rw [show 48 * δ₀ / R ^ 3 = 48 * (δ₀ / R ^ 3) by ring]
      calc 48 * (δ₀ / R ^ 3) * (N : ℝ) ^ (-(1 : ℝ) / 6)
          ≤ 48 * (t ^ 3 / 10 ^ 7) * (N : ℝ) ^ (-(1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (by linarith) hp6
        _ ≤ 48 * (t ^ 3 / 10 ^ 7) * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 48 * (t ^ 3 / 10 ^ 7) := mul_one _
    linarith
  · have ha : 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ 4 * (t ^ 3 / 10 ^ 5) := by
      calc 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6)
          ≤ 4 * (t ^ 3 / 10 ^ 5) * (N : ℝ) ^ (-(1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (by linarith) hp6
        _ ≤ 4 * (t ^ 3 / 10 ^ 5) * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 4 * (t ^ 3 / 10 ^ 5) := mul_one _
    have hb : 80 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 80 * (t ^ 3 / 10 ^ 7) := by
      rw [show 80 * δ₀ / R ^ 3 = 80 * (δ₀ / R ^ 3) by ring]
      calc 80 * (δ₀ / R ^ 3) * (N : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ 80 * (t ^ 3 / 10 ^ 7) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (by linarith) hp4
        _ ≤ 80 * (t ^ 3 / 10 ^ 7) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 80 * (t ^ 3 / 10 ^ 7) := mul_one _
    linarith

private lemma hasDerivAt_log_norm_comp {γ : ℝ → ℂ} {γ' : ℂ} {u : ℝ} (hγ : HasDerivAt γ γ' u)
    (hne : γ u ≠ 0) :
    HasDerivAt (fun s ↦ Real.log ‖γ s‖) ((γ u)⁻¹ * γ').re u := by
  have hnorm_sq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2)
      (2 * ((γ u).re * γ'.re + (γ u).im * γ'.im)) u := by
    have hre : HasDerivAt (fun s ↦ (γ s).re) γ'.re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hγ
    have him : HasDerivAt (fun s ↦ (γ s).im) γ'.im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hγ
    have hsum := (hre.fun_pow 2).fun_add (him.fun_pow 2)
    have heq : (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ (γ s).re ^ 2 + (γ s).im ^ 2 :=
      funext fun s ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; convert hsum using 1; ring
  have hpos : 0 < ‖γ u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hlog2 := (hnorm_sq.log hpos.ne').const_mul ((2 : ℝ)⁻¹)
  have heq_log : (fun s ↦ Real.log ‖γ s‖) =ᶠ[𝓝 u] fun s ↦ (2 : ℝ)⁻¹ * Real.log (‖γ s‖ ^ 2) := by
    filter_upwards [hγ.continuousAt.eventually_ne hne] with s hs
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  refine (hlog2.congr_of_eventuallyEq heq_log).congr_deriv ?_
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, ← Complex.sq_norm]
  field_simp [hpos.ne']; ring

private lemma continuousOn_scaledSemicircleDensity (t : ℝ) (S : Set ℝ) :
    ContinuousOn (scaledSemicircleDensity t) S := by
  rw [show scaledSemicircleDensity t = fun x ↦
    (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2) from
    funext (scaledSemicircleDensity_def t)]
  exact Continuous.continuousOn (by fun_prop)

private lemma exteriorCompact_norm_le {t : ℝ} {z : ℂ} (hz : z ∈ exteriorCompact t) :
    ‖z‖ ≤ 4 / t + 4 := by
  rw [exteriorCompact_def] at hz; exact hz.1

private lemma exteriorCompact_dist_ge {t : ℝ} {z : ℂ} (hz : z ∈ exteriorCompact t)
    {x : ℝ} (hx : x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))) :
    t ^ 2 / 32 ≤ ‖z - (x : ℂ)‖ := by
  rw [exteriorCompact_def] at hz; exact hz.2 x hx

private lemma semicircleLogPotential_sub_eq_re_integral {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) {γ γ' : ℝ → ℂ}
    (hγ_deriv : ∀ u ∈ Set.Icc u₀ u₁, HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousOn γ' (Set.Icc u₀ u₁))
    (hγ_mem : ∀ u ∈ Set.Icc u₀ u₁, γ u ∈ exteriorCompact t) :
    (∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
        Real.log ‖γ u₁ - (x : ℂ)‖ * scaledSemicircleDensity t x) -
      (∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
        Real.log ‖γ u₀ - (x : ℂ)‖ * scaledSemicircleDensity t x) =
      (∫ u in u₀..u₁, scaledSemicircleCauchy t (γ u) * γ' u).re := by
  set S := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
  let Φ : ℝ → ℝ := fun u ↦ ∫ x in S, Real.log ‖γ u - (x : ℂ)‖ * scaledSemicircleDensity t x
  have hγ_cont : ContinuousOn γ (Set.Icc u₀ u₁) := fun u hmem ↦
    (hγ_deriv u hmem).continuousAt.continuousWithinAt
  obtain ⟨Mγ', hMγ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont
  have hρ_cont : ContinuousOn (scaledSemicircleDensity t) S :=
    continuousOn_scaledSemicircleDensity t S
  have hρ_nn (x : ℝ) : 0 ≤ scaledSemicircleDensity t x := by
    rw [scaledSemicircleDensity_def]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hpos32 : (0 : ℝ) < t ^ 2 / 32 := by positivity
  have hne_sub (u : ℝ) (hu_m : u ∈ Set.Icc u₀ u₁) (x : ℝ) (hx : x ∈ S) : γ u - (x : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (ne_ofReal_of_mem_exteriorCompact ht0 (hγ_mem u hu_m) x hx)
  have hΦ_deriv (u : ℝ) (hu_mem : u ∈ Set.Ioo u₀ u₁) :
      HasDerivAt Φ (scaledSemicircleCauchy t (γ u) * γ' u).re u := by
    have huIcc : u ∈ Set.Icc u₀ u₁ := Set.Ioo_subset_Icc_self hu_mem
    have hε : 0 < min (u - u₀) (u₁ - u) := lt_min (sub_pos.mpr hu_mem.1) (sub_pos.mpr hu_mem.2)
    have hsub : Metric.ball u (min (u - u₀) (u₁ - u)) ⊆ Set.Icc u₀ u₁ := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith [min_le_left (u - u₀) (u₁ - u)],
        by linarith [min_le_right (u - u₀) (u₁ - u)]⟩
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
      (F := fun s x ↦ Real.log ‖γ s - (x : ℂ)‖ * scaledSemicircleDensity t x)
      (F' := fun s x ↦ ((γ s - (x : ℂ))⁻¹ * γ' s).re * scaledSemicircleDensity t x)
      (bound := fun x ↦ ((32 / t ^ 2) * Mγ') * scaledSemicircleDensity t x)
      (Metric.ball_mem_nhds u hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds u hε) fun s hs ↦
        ((ContinuousOn.log (ContinuousOn.norm (continuousOn_const.sub
          Complex.continuous_ofReal.continuousOn)) fun x hx ↦
            norm_ne_zero_iff.mpr (hne_sub s (hsub hs) x hx)).mul hρ_cont).aestronglyMeasurable
          measurableSet_Icc)
      (((ContinuousOn.log (ContinuousOn.norm (continuousOn_const.sub
        Complex.continuous_ofReal.continuousOn)) fun x hx ↦
          norm_ne_zero_iff.mpr (hne_sub u huIcc x hx)).mul hρ_cont).integrableOn_compact
        isCompact_Icc)
      (((Complex.continuous_re.comp_continuousOn (((continuousOn_const.sub
        Complex.continuous_ofReal.continuousOn).inv₀ fun x hx ↦
          hne_sub u huIcc x hx).mul continuousOn_const)).mul hρ_cont).aestronglyMeasurable
        measurableSet_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn x)]
        refine mul_le_mul_of_nonneg_right ?_ (hρ_nn x)
        calc |((γ s - (x : ℂ))⁻¹ * γ' s).re|
            ≤ ‖(γ s - (x : ℂ))⁻¹ * γ' s‖ := Complex.abs_re_le_norm _
          _ = ‖γ s - (x : ℂ)‖⁻¹ * ‖γ' s‖ := by rw [norm_mul, norm_inv]
          _ ≤ (32 / t ^ 2) * Mγ' := by
              refine mul_le_mul ?_ (hMγ' s (hsub hs)) (norm_nonneg _) (by positivity)
              calc ‖γ s - (x : ℂ)‖⁻¹ ≤ (t ^ 2 / 32)⁻¹ :=
                    inv_anti₀ hpos32 (exteriorCompact_dist_ge (hγ_mem s (hsub hs)) hx)
                _ = 32 / t ^ 2 := by rw [inv_div]))
      ((continuousOn_const.mul hρ_cont).integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx s hs ↦
        (hasDerivAt_log_norm_comp ((hγ_deriv s (hsub hs)).sub_const (x : ℂ))
          (hne_sub s (hsub hs) x hx)).mul_const _))
    have hre_eq : (∫ x in S, ((γ u - (x : ℂ))⁻¹ * γ' u).re * scaledSemicircleDensity t x) =
        (scaledSemicircleCauchy t (γ u) * γ' u).re := by
      rw [scaledSemicircleCauchy_def, ← integral_mul_const]
      have hint_c : IntegrableOn (fun x : ℝ ↦
          (γ u - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) * γ' u) S volume :=
        ((((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).inv₀ fun x hx ↦
          hne_sub u huIcc x hx).mul (Complex.continuous_ofReal.comp_continuousOn hρ_cont)).mul
          continuousOn_const).integrableOn_compact isCompact_Icc
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [Complex.reCLM_apply]
      have h1 : (γ u - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) * γ' u =
          ((γ u - (x : ℂ))⁻¹ * γ' u) * (scaledSemicircleDensity t x : ℂ) := by ring
      rw [h1]; simp [Complex.mul_re]
    have hd := hdom.2
    rwa [hre_eq] at hd
  have hΦ_cont : ContinuousOn Φ (Set.Icc u₀ u₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    set M := max (|Real.log (t ^ 2 / 32)|) (|Real.log (4 / t + 6)|)
    have hbd (u : ℝ) (hu_m : u ∈ Set.Icc u₀ u₁) (x : ℝ) (hx : x ∈ S) :
        |Real.log ‖γ u - (x : ℂ)‖| ≤ M := by
      have hlo : t ^ 2 / 32 ≤ ‖γ u - (x : ℂ)‖ := exteriorCompact_dist_ge (hγ_mem u hu_m) hx
      have hhi : ‖γ u - (x : ℂ)‖ ≤ 4 / t + 6 := by
        have htri := norm_sub_le (γ u) (x : ℂ)
        have hx2 : |x| ≤ 2 := (abs_le.mpr hx).trans (by
          have : Real.sqrt (1 - t) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
          linarith)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        linarith [exteriorCompact_norm_le (hγ_mem u hu_m)]
      rw [abs_le]
      exact ⟨by linarith [Real.log_le_log hpos32 hlo, neg_abs_le (Real.log (t ^ 2 / 32)),
          le_max_left (|Real.log (t ^ 2 / 32)|) (|Real.log (4 / t + 6)|)],
        by linarith [Real.log_le_log (lt_of_lt_of_le hpos32 hlo) hhi,
          le_abs_self (Real.log (4 / t + 6)),
          le_max_right (|Real.log (t ^ 2 / 32)|) (|Real.log (4 / t + 6)|)]⟩
    refine continuous_of_dominated (μ := volume.restrict S)
      (F := fun (s : Set.Icc u₀ u₁) x ↦ Real.log ‖γ s.val - (x : ℂ)‖ * scaledSemicircleDensity t x)
      (bound := fun x ↦ M * scaledSemicircleDensity t x)
      (fun s ↦ ((ContinuousOn.log (ContinuousOn.norm (continuousOn_const.sub
        Complex.continuous_ofReal.continuousOn)) fun x hx ↦
          norm_ne_zero_iff.mpr (hne_sub s.val s.property x hx)).mul hρ_cont).aestronglyMeasurable
        measurableSet_Icc)
      (fun s ↦ (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn x)]
        exact mul_le_mul_of_nonneg_right (hbd s.val s.property x hx) (hρ_nn x)))
      ((continuousOn_const.mul hρ_cont).integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx ↦
        (Continuous.log ((continuousOn_iff_continuous_domRestrict.mp hγ_cont |>.sub
          continuous_const).norm) fun s ↦ norm_ne_zero_iff.mpr (hne_sub s.val s.property x hx)).mul
          continuous_const))
  have hgsc_cont : ContinuousOn (fun u ↦ scaledSemicircleCauchy t (γ u) * γ' u) (Set.Icc u₀ u₁) :=
    ((differentiableOn_scaledSemicircleCauchy ht1).continuousOn.comp hγ_cont fun u hu_m ↦
      ne_ofReal_of_mem_exteriorCompact ht0 (hγ_mem u hu_m)).mul hγ'_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hΦ_cont hΦ_deriv
    (((Complex.continuous_re.comp_continuousOn hgsc_cont).mono
      (by rw [Set.uIcc_of_le hu])).intervalIntegrable)
  rw [← hftc]
  have hint_c : IntervalIntegrable (fun u ↦ scaledSemicircleCauchy t (γ u) * γ' u) volume u₀ u₁ :=
    (hgsc_cont.mono (by rw [Set.uIcc_of_le hu])).intervalIntegrable
  rw [← Complex.reCLM_apply]
  exact ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_c

/-- Exact path-integral identity for the phase perturbation
`(F_N(γ(u₁)) - F_N(γ(u₀))) - (F_sc(γ(u₁)) - F_sc(γ(u₀)))` along any `C¹` curve in
`exteriorCompact t`. -/
theorem empiricalRePhase_sub_semicircleRePhase_eq_re_integral {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) {γ γ' : ℝ → ℂ}
    (hγ_deriv : ∀ u ∈ Set.Icc u₀ u₁, HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousOn γ' (Set.Icc u₀ u₁))
    (hγ_mem : ∀ u ∈ Set.Icc u₀ u₁, γ u ∈ exteriorCompact t) :
    (empiricalRePhase t a (γ u₁) - empiricalRePhase t a (γ u₀)) -
        (semicircleRePhase t (γ u₁) - semicircleRePhase t (γ u₀)) =
      (∫ u in u₀..u₁, (empiricalCauchy a (γ u) - scaledSemicircleCauchy t (γ u)) * γ' u).re := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ_av (u : ℝ) (hu_m : u ∈ Set.Icc u₀ u₁) (m : Fin N) : γ u ≠ (a m : ℂ) := by
    have hge := norm_sub_a_ge_of_mem_exteriorCompact ha_supp (hγ_mem u hu_m) m
    intro h; rw [h, sub_self, norm_zero] at hge
    have hpos : (0 : ℝ) < t ^ 2 / 64 := by positivity
    linarith
  have hemp_prod := prod_div_eq_exp_integral_empiricalCauchy hN a hu hγ_deriv hγ'_cont hγ_av
  have hemp_log :
      (N : ℝ)⁻¹ * (∑ m : Fin N, Real.log ‖γ u₁ - (a m : ℂ)‖) -
        (N : ℝ)⁻¹ * (∑ m : Fin N, Real.log ‖γ u₀ - (a m : ℂ)‖) =
      (∫ u in u₀..u₁, empiricalCauchy a (γ u) * γ' u).re := by
    have hnorm := congrArg (fun z : ℂ ↦ Real.log ‖z‖) hemp_prod
    rw [Complex.norm_exp, Real.log_exp] at hnorm
    have hreN : ((N : ℂ) * ∫ u in u₀..u₁, empiricalCauchy a (γ u) * γ' u).re =
        (N : ℝ) * (∫ u in u₀..u₁, empiricalCauchy a (γ u) * γ' u).re := by simp [Complex.mul_re]
    rw [hreN, norm_prod, Real.log_prod fun m _ ↦ norm_ne_zero_iff.mpr
      (div_ne_zero (sub_ne_zero.mpr (hγ_av u₁ ⟨hu, le_rfl⟩ m))
        (sub_ne_zero.mpr (hγ_av u₀ ⟨le_rfl, hu⟩ m)))] at hnorm
    have hsum : (∑ m : Fin N, Real.log ‖(γ u₁ - (a m : ℂ)) / (γ u₀ - (a m : ℂ))‖) =
        (∑ m : Fin N, Real.log ‖γ u₁ - (a m : ℂ)‖) -
          ∑ m : Fin N, Real.log ‖γ u₀ - (a m : ℂ)‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ_av u₁ ⟨hu, le_rfl⟩ m)))
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ_av u₀ ⟨le_rfl, hu⟩ m)))]
    rw [hsum] at hnorm; rw [← mul_sub, hnorm, inv_mul_cancel_left₀ hNpos.ne']
  have hsc_log := semicircleLogPotential_sub_eq_re_integral ht0 ht1 hu hγ_deriv hγ'_cont hγ_mem
  have hγ_cont : ContinuousOn γ (Set.Icc u₀ u₁) := fun u hmem ↦
    (hγ_deriv u hmem).continuousAt.continuousWithinAt
  have hint_emp : IntervalIntegrable (fun u ↦ empiricalCauchy a (γ u) * γ' u) volume u₀ u₁ := by
    have hc : ContinuousOn (fun u ↦ empiricalCauchy a (γ u) * γ' u) (Set.Icc u₀ u₁) := by
      refine ContinuousOn.mul ?_ hγ'_cont
      simp_rw [empiricalCauchy_def]
      refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun m _ ↦ ?_)
      exact (hγ_cont.sub continuousOn_const).inv₀ fun u hmem ↦ sub_ne_zero.mpr (hγ_av u hmem m)
    exact (hc.mono (by rw [Set.uIcc_of_le hu])).intervalIntegrable
  have hint_sc :
      IntervalIntegrable (fun u ↦ scaledSemicircleCauchy t (γ u) * γ' u) volume u₀ u₁ :=
    ((((differentiableOn_scaledSemicircleCauchy ht1).continuousOn.comp hγ_cont fun u hmem ↦
      ne_ofReal_of_mem_exteriorCompact ht0 (hγ_mem u hmem)).mul hγ'_cont).mono
      (by rw [Set.uIcc_of_le hu])).intervalIntegrable
  have hsub_int :
      (∫ u in u₀..u₁, (empiricalCauchy a (γ u) - scaledSemicircleCauchy t (γ u)) * γ' u) =
      (∫ u in u₀..u₁, empiricalCauchy a (γ u) * γ' u) -
        (∫ u in u₀..u₁, scaledSemicircleCauchy t (γ u) * γ' u) := by
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub hint_emp hint_sc
  rw [hsub_int, Complex.sub_re, ← hemp_log, ← hsc_log, empiricalRePhase_def, empiricalRePhase_def,
    semicircleRePhase_def, semicircleRePhase_def]
  ring

private lemma im_empiricalCauchy_sub_scaledSemicircle_eq_zero {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 8) {N : ℕ} {a : Fin N → ℝ} {x : ℝ} (hx : |x - (2 - t)| < t ^ 2 / 8) :
    (empiricalCauchy a (x : ℂ) - scaledSemicircleCauchy t (x : ℂ)).im = 0 := by
  have hx_mem : (x : ℂ) ∈ exteriorCompact t :=
    closedBall_saddle_subset_exteriorCompact ht0 ht1 (by
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]; exact hx.le)
  have hemp : (empiricalCauchy a (x : ℂ)).im = 0 := by
    have hreal : empiricalCauchy a (x : ℂ) =
        (((N : ℝ)⁻¹ * ∑ m : Fin N, (x - a m)⁻¹ : ℝ) : ℂ) := by
      rw [empiricalCauchy_def]; push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  have hsc : (scaledSemicircleCauchy t (x : ℂ)).im = 0 := by
    rw [scaledSemicircleCauchy_def]
    set S := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
    have hint : IntegrableOn (fun u : ℝ ↦ (x - u)⁻¹ * scaledSemicircleDensity t u) S volume :=
      (((continuousOn_const.sub continuousOn_id).inv₀ fun u hu h ↦ by
        dsimp only [Pi.sub_apply, id_eq] at h
        have hge := exteriorCompact_dist_ge hx_mem hu
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h, abs_zero] at hge
        have hpos : (0 : ℝ) < t ^ 2 / 32 := by positivity
        linarith).mul
        (continuousOn_scaledSemicircleDensity t S)).integrableOn_compact isCompact_Icc
    have heq : (∫ u in S, ((x : ℂ) - (u : ℂ))⁻¹ * (scaledSemicircleDensity t u : ℂ)) =
        Complex.ofRealCLM (∫ u in S, (x - u)⁻¹ * scaledSemicircleDensity t u) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ hint]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      simp [Complex.ofRealCLM_apply]
    rw [heq, Complex.ofRealCLM_apply, Complex.ofReal_im]
  rw [Complex.sub_im, hemp, hsc, sub_self]

/-- Local real-part phase error bound inside `Metric.closedBall (2 - t) (t² / 16)`. -/
private lemma abs_phase_err_local_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀ : 0 ≤ δ₀) (hη : 0 ≤ η)
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (hN_h : 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (t ^ 2 / 8) / 2)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {w : ℂ} (hw : ‖w‖ ≤ (t ^ 2 / 8) / 2) :
    let R := t ^ 2 / 8
    let D₁ := 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12) + 48 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 6)
    let D₂ := 4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6) + 80 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 4)
    (N : ℝ) * |(empiricalRePhase t a (((2 - t : ℝ) : ℂ) + w) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t (((2 - t : ℝ) : ℂ) + w) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤
      η * (N : ℝ) ^ ((1 : ℝ) / 3) * |w.re| +
        (D₁ / 2) * (N : ℝ) ^ ((2 : ℝ) / 3) * (w.re ^ 2 + w.im ^ 2) +
        (D₂ / 6) * (N : ℝ) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) +
        (2 * δ₀ / R ^ 3) * (N : ℝ) * (w.re ^ 2 + w.im ^ 2) ^ 2 := by
  intro R D₁ D₂
  set z₀ : ℂ := ((2 - t : ℝ) : ℂ)
  set Δ : ℂ → ℂ := fun ζ ↦ empiricalCauchy a ζ - scaledSemicircleCauchy t ζ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR : 0 < R := by dsimp only [R]; positivity
  have hball_sub : Metric.closedBall z₀ R ⊆ exteriorCompact t :=
    closedBall_saddle_subset_exteriorCompact ht0 ht1
  have hΔ_diff : DifferentiableOn ℂ Δ (Metric.closedBall z₀ R) := by
    refine DifferentiableOn.sub ?_ ?_
    · intro ζ hζ
      rw [show empiricalCauchy a = fun ξ ↦ ((N : ℂ)⁻¹ * ∑ m : Fin N, (ξ - (a m : ℂ))⁻¹) from
        funext (empiricalCauchy_def a)]
      refine DifferentiableWithinAt.const_mul (DifferentiableWithinAt.fun_sum fun m _ ↦ ?_) _
      refine (differentiableWithinAt_id.sub_const _).inv ?_
      have hge := norm_sub_a_ge_of_mem_exteriorCompact ha_supp (hball_sub hζ) m
      intro h; rw [h, norm_zero] at hge
      have hpos : (0 : ℝ) < t ^ 2 / 64 := by positivity
      linarith
    · exact (differentiableOn_scaledSemicircleCauchy (by linarith)).mono fun ζ hζ ↦
        ne_ofReal_of_mem_exteriorCompact ht0 (hball_sub hζ)
  have hΔ_bd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖Δ ζ‖ ≤ δ₀ := fun ζ hζ ↦ hglob ζ (hball_sub hζ)
  set h : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 4)
  have hh : 0 < h := Real.rpow_pos_of_pos hNpos _
  set ε : ℝ := η * (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hε_j (j : Fin 3) : ‖Δ (z₀ + (((j : ℝ) * h : ℝ) : ℂ))‖ ≤ ε := by
    have hmul : (N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h2 := mul_le_mul_of_nonneg_left (h3pt j) (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)).le
    rw [← mul_assoc, hmul, one_mul] at h2
    exact h2.trans_eq (mul_comm _ _)
  have h0 : ‖Δ z₀‖ ≤ ε := by have := hε_j 0; simpa using this
  obtain ⟨hd1_raw, hd2_raw⟩ := norm_deriv_and_iteratedDeriv_two_of_three_points
    hR hδ₀ hh hN_h hΔ_diff hΔ_bd hε_j
  have hd1 : ‖deriv Δ z₀‖ ≤ D₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hp1 : (N : ℝ) ^ (-(2 : ℝ) / 3) / h =
        (N : ℝ) ^ (-(1 : ℝ) / 12) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp only [h]; rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]; congr 1; norm_num
    have hp2 : h ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp only [h]; rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
    refine hd1_raw.trans_eq ?_; dsimp only [D₁, ε]
    calc 4 * (η * (N : ℝ) ^ (-(2 : ℝ) / 3)) / h + 48 * δ₀ * h ^ 2 / R ^ 3
        = 4 * η * ((N : ℝ) ^ (-(2 : ℝ) / 3) / h) + 48 * δ₀ / R ^ 3 * h ^ 2 := by ring
      _ = _ := by rw [hp1, hp2]; ring
  have hd2 : ‖iteratedDeriv 2 Δ z₀‖ ≤ D₂ := by
    have hp1 : (N : ℝ) ^ (-(2 : ℝ) / 3) / h ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 6) := by
      dsimp only [h]; rw [sq, ← Real.rpow_add hNpos, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]; congr 1; norm_num
    refine hd2_raw.trans_eq ?_; dsimp only [D₂, ε]
    calc 4 * (η * (N : ℝ) ^ (-(2 : ℝ) / 3)) / h ^ 2 + 80 * δ₀ * h / R ^ 3
        = 4 * η * ((N : ℝ) ^ (-(2 : ℝ) / 3) / h ^ 2) + 80 * δ₀ / R ^ 3 * h := by ring
      _ = _ := by rw [hp1]
  have him0 : ∀ x : ℝ, |x - (2 - t)| < R → (Δ (x : ℂ)).im = 0 := fun x hx ↦
    im_empiricalCauchy_sub_scaledSemicircle_eq_zero ht0 ht1 hx
  have hΔ_an : DifferentiableOn ℂ Δ (Metric.ball z₀ R) := hΔ_diff.mono Metric.ball_subset_closedBall
  have him1 := im_deriv_eq_zero_of_im_eq_zero hΔ_an him0
  have hΔ'_diff : DifferentiableOn ℂ (deriv Δ) (Metric.ball z₀ R) :=
    ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      hΔ_an).deriv.differentiableOn
  have him2 : ∀ x : ℝ, |x - (2 - t)| < R → (iteratedDeriv 2 Δ (x : ℂ)).im = 0 := fun x hx ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact im_deriv_eq_zero_of_im_eq_zero hΔ'_diff him1 x hx
  have h0im : (Δ z₀).im = 0 := him0 (2 - t) (by simpa using hR)
  have h1im : (deriv Δ z₀).im = 0 := him1 (2 - t) (by simpa using hR)
  have h2im : (iteratedDeriv 2 Δ z₀).im = 0 := him2 (2 - t) (by simpa using hR)
  have hpath : (empiricalRePhase t a (z₀ + w) - empiricalRePhase t a z₀) -
      (semicircleRePhase t (z₀ + w) - semicircleRePhase t z₀) =
      (∫ u in (0 : ℝ)..1, Δ (z₀ + (u : ℂ) * w) * w).re := by
    have h := empiricalRePhase_sub_semicircleRePhase_eq_re_integral ht0 (by linarith) hN ha_supp
      zero_le_one (γ := fun u : ℝ ↦ z₀ + (u : ℂ) * w) (γ' := fun _ ↦ w)
      (fun u _ ↦ by
        simpa using (hasDerivAt_const u z₀).fun_add
          ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w))
      continuousOn_const
      (fun u hu ↦ hball_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.1]
        have h1' : u * ‖w‖ ≤ 1 * (R / 2) := mul_le_mul hu.2 hw (norm_nonneg w) zero_le_one
        linarith))
    simpa [Δ] using h
  have htay := norm_integral_taylor3_remainder_le hR hδ₀ hΔ_diff hΔ_bd hw
  set I := ∫ u in (0 : ℝ)..1, Δ (z₀ + (u : ℂ) * w) * w
  set P := Δ z₀ * w + (2 : ℂ)⁻¹ * deriv Δ z₀ * w ^ 2 + (6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * w ^ 3
  have hPre : P.re = (Δ z₀).re * w.re + (deriv Δ z₀).re / 2 * (w.re ^ 2 - w.im ^ 2) +
      (iteratedDeriv 2 Δ z₀).re / 6 * (w.re ^ 3 - 3 * w.re * w.im ^ 2) := by
    have hw2_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    have hw3_re : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
      rw [pow_succ, sq]; simp [Complex.mul_re, Complex.mul_im]; ring
    have hmul_re (c ζ : ℂ) (hc : c.im = 0) : (c * ζ).re = c.re * ζ.re := by
      rw [Complex.mul_re, hc, zero_mul, sub_zero]
    dsimp only [P]; rw [Complex.add_re, Complex.add_re, hmul_re _ _ h0im]
    have h2' : ((2 : ℂ)⁻¹ * deriv Δ z₀ * w ^ 2).re = (deriv Δ z₀).re / 2 * (w ^ 2).re := by
      rw [mul_assoc, Complex.mul_re, show ((2 : ℂ)⁻¹).re = 1 / 2 by norm_num,
        show ((2 : ℂ)⁻¹).im = 0 by norm_num, zero_mul, sub_zero, hmul_re _ _ h1im]; ring
    have h3' : ((6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * w ^ 3).re =
        (iteratedDeriv 2 Δ z₀).re / 6 * (w ^ 3).re := by
      rw [mul_assoc, Complex.mul_re, show ((6 : ℂ)⁻¹).re = 1 / 6 by norm_num,
        show ((6 : ℂ)⁻¹).im = 0 by norm_num, zero_mul, sub_zero, hmul_re _ _ h2im]; ring
    rw [h2', h3', hw2_re, hw3_re]
  have hP_abs : |P.re| ≤ ε * |w.re| + (D₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) / 2) * (w.re ^ 2 + w.im ^ 2) +
      (D₂ / 6) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) := by
    rw [hPre]
    have hc0 : |(Δ z₀).re| ≤ ε := (Complex.abs_re_le_norm _).trans h0
    have hc1 : |(deriv Δ z₀).re| ≤ D₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      (Complex.abs_re_le_norm _).trans hd1
    have hc2 : |(iteratedDeriv 2 Δ z₀).re| ≤ D₂ := (Complex.abs_re_le_norm _).trans hd2
    have ht1' : |(Δ z₀).re * w.re| ≤ ε * |w.re| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
    have ht2' : |(deriv Δ z₀).re / 2 * (w.re ^ 2 - w.im ^ 2)| ≤
        (D₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) / 2) * (w.re ^ 2 + w.im ^ 2) := by
      rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul (div_le_div_of_nonneg_right hc1 zero_le_two) ?_ (abs_nonneg _) (by
        have : 0 ≤ D₁ := by dsimp only [D₁]; positivity
        positivity)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have ht3' : |(iteratedDeriv 2 Δ z₀).re / 6 * (w.re ^ 3 - 3 * w.re * w.im ^ 2)| ≤
        (D₂ / 6) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) := by
      rw [abs_mul, abs_div, show |(6 : ℝ)| = 6 by norm_num]
      refine mul_le_mul (div_le_div_of_nonneg_right hc2 (by norm_num)) ?_ (abs_nonneg _) (by
        have : 0 ≤ D₂ := by dsimp only [D₂]; positivity
        positivity)
      calc |w.re ^ 3 - 3 * w.re * w.im ^ 2|
          ≤ |w.re ^ 3| + |3 * w.re * w.im ^ 2| := abs_sub _ _
        _ = |w.re| ^ 3 + 3 * |w.re| * w.im ^ 2 := by
            rw [abs_pow, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num,
              abs_of_nonneg (sq_nonneg w.im)]
    calc |(Δ z₀).re * w.re + (deriv Δ z₀).re / 2 * (w.re ^ 2 - w.im ^ 2) +
            (iteratedDeriv 2 Δ z₀).re / 6 * (w.re ^ 3 - 3 * w.re * w.im ^ 2)|
        ≤ |(Δ z₀).re * w.re + (deriv Δ z₀).re / 2 * (w.re ^ 2 - w.im ^ 2)| +
            |(iteratedDeriv 2 Δ z₀).re / 6 * (w.re ^ 3 - 3 * w.re * w.im ^ 2)| := abs_add_le _ _
      _ ≤ (|(Δ z₀).re * w.re| + |(deriv Δ z₀).re / 2 * (w.re ^ 2 - w.im ^ 2)|) +
            |(iteratedDeriv 2 Δ z₀).re / 6 * (w.re ^ 3 - 3 * w.re * w.im ^ 2)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add ht1' ht2') ht3'
  have hI_abs : |I.re| ≤ |P.re| + (2 * δ₀ / R ^ 3) * (w.re ^ 2 + w.im ^ 2) ^ 2 := by
    have hdiff : |I.re - P.re| ≤ (2 * δ₀ / R ^ 3) * (w.re ^ 2 + w.im ^ 2) ^ 2 := by
      have h1' : |I.re - P.re| ≤ ‖I - P‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have hsq_w : ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
        have h2' : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
          _ = _ := by rw [h2']
      have h2' : ‖I - P‖ ≤ 2 * δ₀ * ‖w‖ ^ 4 / R ^ 3 := by simpa only [I, P, sub_sub] using htay
      refine h1'.trans (h2'.trans_eq ?_); rw [hsq_w]; ring
    have := abs_add_le (I.re - P.re) P.re; rw [sub_add_cancel] at this; linarith
  rw [hpath]
  have hN_mul := mul_le_mul_of_nonneg_left (hI_abs.trans (add_le_add hP_abs le_rfl)) hNpos.le
  have hpA : (N : ℝ) * ε = η * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [ε]; rw [mul_comm η, ← mul_assoc]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; ring_nf
  have hpB : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num
  refine hN_mul.trans_eq ?_
  calc (N : ℝ) * (ε * |w.re| + D₁ * (N : ℝ) ^ (-(1 : ℝ) / 3) / 2 * (w.re ^ 2 + w.im ^ 2) +
          D₂ / 6 * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) +
          2 * δ₀ / R ^ 3 * (w.re ^ 2 + w.im ^ 2) ^ 2)
      = ((N : ℝ) * ε) * |w.re| + (D₁ / 2) * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) *
          (w.re ^ 2 + w.im ^ 2) + (D₂ / 6) * (N : ℝ) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) +
          2 * δ₀ / R ^ 3 * (N : ℝ) * (w.re ^ 2 + w.im ^ 2) ^ 2 := by ring
    _ = _ := by rw [hpA, hpB]

/-! ### Section 2: Unified Steepest-Descent Phase Bounds on Vertical and Ellipse Contours -/

private lemma semicircle_vertical_scaled_upper {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : |s| ≤ Real.sqrt (2 * t)) :
    let c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    (N : ℝ) * (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ)) ≤
      1 - (t ^ 3 / 1088) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 - (1 / 1088) * (N : ℝ) * s ^ 4 := by
  intro c_w
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  obtain ⟨_, _, hρ3, hρ1, _⟩ := rpow_rho_identities ht0 hN
  have hcw_lo : 2 - t ≤ c_w := by
    dsimp only [c_w]; linarith [mul_pos ht0 (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3))]
  have hcw_hi : c_w ≤ 2 := by
    dsimp only [c_w]
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : -(1 : ℝ) / 3 ≤ 0)]
  have hsc_re := (semicircleRePhase_real_sub_saddle_bounds ht0 (by linarith) hcw_lo).2
  have hsc_v := semicircleRePhase_vertical_sub_le ht0 ht1 hcw_lo hcw_hi hs
  have hsub : c_w - (2 - t) = t * (N : ℝ) ^ (-(1 : ℝ) / 3) := by dsimp only [c_w]; ring
  have hcube : (N : ℝ) * ((c_w - (2 - t)) ^ 3 / (3 * t ^ 3)) = 1 / 3 := by
    rw [hsub, ← mul_div_assoc, hρ3]; field_simp [ht0.ne']
  have hN23 : (N : ℝ) * (c_w - (2 - t)) = t * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [hsub]; exact hρ1
  have hadd := add_le_add hsc_re hsc_v
  rw [sub_add_sub_cancel'] at hadd
  have hmul := mul_le_mul_of_nonneg_left hadd hNpos.le
  calc (N : ℝ) * (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))
      ≤ (N : ℝ) * ((c_w - (2 - t)) ^ 3 / (3 * t ^ 3)) -
          (t ^ 2 / 1088) * ((N : ℝ) * (c_w - (2 - t))) * s ^ 2 -
          (1 / 1088) * (N : ℝ) * s ^ 4 := by linarith
    _ ≤ _ := by rw [hcube, hN23]; linarith

private lemma empiricalRePhase_vertical_local_err {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {s : ℝ} (hloc : |s| ≤ (t ^ 2 / 8) / 4) :
    let c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    (N : ℝ) * |(empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤
      1 + (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 + (1 / 1088) * (N : ℝ) * s ^ 4 := by
  intro c_w
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht1_le : t ≤ 1 := by linarith
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have ht3_le : t ^ 3 ≤ 1 := by nlinarith
  have ht4_le : t ^ 4 ≤ 1 := by nlinarith
  have ht3_pos : 0 < t ^ 3 := pow_pos ht0 3
  obtain ⟨hNr4, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  obtain ⟨hρ, hρ2, hρ3, hρ1, hρ4⟩ := rpow_rho_identities ht0 hN
  obtain ⟨hδR, hD1_le, hD2_le⟩ := phase_err_coeff_bounds ht0 hN hδ₀ hη
  set x := t * (N : ℝ) ^ (-(1 : ℝ) / 3)
  have hx_pos : 0 < x := mul_pos ht0 (Real.rpow_pos_of_pos hNpos _)
  set w : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
  have hzw : ((2 - t : ℝ) : ℂ) + w = (c_w : ℂ) + (s : ℂ) * Complex.I := by
    dsimp only [w, c_w, x]; push_cast; ring
  have hw_norm : ‖w‖ ≤ (t ^ 2 / 8) / 2 := by
    have htri := norm_add_le (x : ℂ) ((s : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one] at htri
    have hxle : x ≤ (t ^ 2 / 8) / 4 := by dsimp only [x]; nlinarith [hNr3]
    linarith
  have herr := abs_phase_err_local_le ht0 ht1 hN ha_supp hδ₀_nn hη_nn hglob
    (by linarith [hNr4]) h3pt hw_norm
  dsimp only at herr
  have hw_re : w.re = x := by dsimp only [w]; simp
  have hw_im : w.im = s := by dsimp only [w]; simp
  rw [hzw, hw_re, hw_im, abs_of_pos hx_pos] at herr
  have ht1a : η * (N : ℝ) ^ ((1 : ℝ) / 3) * x ≤ 1 / 4 := by
    rw [mul_assoc, hρ]; nlinarith [hη, ht3_le, ht1_le]
  have hN23s2 : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by positivity
  have ht2a : (4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12) +
        48 * δ₀ / (t ^ 2 / 8) ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 6)) / 2 *
      (N : ℝ) ^ ((2 : ℝ) / 3) * (x ^ 2 + s ^ 2) ≤
      1 / 4 + (t ^ 3 / 20000) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by
    rw [mul_assoc, mul_add, hρ2]
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD1_le zero_le_two)
      (by positivity : 0 ≤ t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2)
    have h1' : (t ^ 3 / 10 ^ 4 / 2) * t ^ 2 ≤ 1 / 4 := by
      have : t ^ 3 * t ^ 2 ≤ 1 * 1 := mul_le_mul ht3_le ht2_le (sq_nonneg t) zero_le_one
      linarith [show (t ^ 3 / 10 ^ 4 / 2) * t ^ 2 = (t ^ 3 * t ^ 2) / 20000 by ring]
    linarith [show (t ^ 3 / 10 ^ 4 / 2) * (t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) =
      (t ^ 3 / 10 ^ 4 / 2) * t ^ 2 + (t ^ 3 / 20000) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 by ring]
  have ht3a : (4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6) +
        80 * δ₀ / (t ^ 2 / 8) ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 4)) / 6 *
      (N : ℝ) * (x ^ 3 + 3 * x * s ^ 2) ≤
      1 / 4 + (t ^ 3 / 20000) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by
    have h1 : (N : ℝ) * (x ^ 3 + 3 * x * s ^ 2) =
        t ^ 3 + 3 * t * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by
      rw [mul_add, hρ3]; linear_combination 3 * s ^ 2 * hρ1
    rw [mul_assoc, h1]
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hD2_le (by norm_num : (0 : ℝ) ≤ 6))
      (by positivity : 0 ≤ t ^ 3 + 3 * t * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2)
    have h2' : (t ^ 3 / 10 ^ 4 / 6) * t ^ 3 ≤ 1 / 4 := by
      have : t ^ 3 * t ^ 3 ≤ 1 * 1 := mul_le_mul ht3_le ht3_le ht3_pos.le zero_le_one
      linarith [show (t ^ 3 / 10 ^ 4 / 6) * t ^ 3 = (t ^ 3 * t ^ 3) / 60000 by ring]
    have h3' : (t ^ 3 / 10 ^ 4 / 6) * (3 * t) * ((N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) ≤
        (t ^ 3 / 20000) * ((N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hN23s2
      have : t ^ 3 * t ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1_le ht3_pos.le
      linarith [show (t ^ 3 / 10 ^ 4 / 6) * (3 * t) = (t ^ 3 * t) / 20000 by ring]
    linarith [show (t ^ 3 / 10 ^ 4 / 6) * (t ^ 3 + 3 * t * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) =
      (t ^ 3 / 10 ^ 4 / 6) * t ^ 3 +
      (t ^ 3 / 10 ^ 4 / 6) * (3 * t) * ((N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) by ring]
  have ht4a : 2 * δ₀ / (t ^ 2 / 8) ^ 3 * (N : ℝ) * (x ^ 2 + s ^ 2) ^ 2 ≤
      1 / 4 + (1 / 1088) * (N : ℝ) * s ^ 4 := by
    have hsq4 : (x ^ 2 + s ^ 2) ^ 2 ≤ 2 * x ^ 4 + 2 * s ^ 4 :=
      (le_add_of_nonneg_right (sq_nonneg (x ^ 2 - s ^ 2))).trans_eq (by ring)
    have hmulN : (N : ℝ) * (x ^ 2 + s ^ 2) ^ 2 ≤ 2 * t ^ 4 + 2 * (N : ℝ) * s ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hsq4 hNpos.le
      have h2 : (N : ℝ) * (2 * x ^ 4 + 2 * s ^ 4) =
          2 * ((N : ℝ) * x ^ 4) + 2 * (N : ℝ) * s ^ 4 := by ring
      linarith only [h1, h2, hρ4]
    have h2δ : 2 * δ₀ / (t ^ 2 / 8) ^ 3 ≤ 2 * (t ^ 3 / 10 ^ 7) := by
      rw [show 2 * δ₀ / (t ^ 2 / 8) ^ 3 = 2 * (δ₀ / (t ^ 2 / 8) ^ 3) by ring]; linarith only [hδR]
    rw [mul_assoc]
    have hmul := mul_le_mul h2δ hmulN (by positivity) (by positivity)
    have h1' : 2 * (t ^ 3 / 10 ^ 7) * (2 * t ^ 4) ≤ 1 / 4 := by
      have h34 : t ^ 3 * t ^ 4 ≤ 1 * 1 := mul_le_mul ht3_le ht4_le (by positivity) zero_le_one
      linarith only [h34,
        show 2 * (t ^ 3 / 10 ^ 7) * (2 * t ^ 4) = 4 * (t ^ 3 * t ^ 4) / 10 ^ 7 by ring]
    have h2' : 2 * (t ^ 3 / 10 ^ 7) * (2 * (N : ℝ) * s ^ 4) ≤ (1 / 1088) * (N : ℝ) * s ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right
        (show 4 * (t ^ 3 / 10 ^ 7) ≤ 1 / 1088 by linarith only [ht3_le])
        (by positivity : 0 ≤ (N : ℝ) * s ^ 4)
      linarith only [hm, show 2 * (t ^ 3 / 10 ^ 7) * (2 * (N : ℝ) * s ^ 4) =
        4 * (t ^ 3 / 10 ^ 7) * ((N : ℝ) * s ^ 4) by ring]
    linarith only [hmul, h1', h2', show 2 * (t ^ 3 / 10 ^ 7) * (2 * t ^ 4 + 2 * (N : ℝ) * s ^ 4) =
      2 * (t ^ 3 / 10 ^ 7) * (2 * t ^ 4) + 2 * (t ^ 3 / 10 ^ 7) * (2 * (N : ℝ) * s ^ 4) by ring]
  have hcoeff : (t ^ 3 / 20000 + t ^ 3 / 20000) * ((N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) ≤
      (t ^ 3 / 2176) * ((N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [ht3_pos]) hN23s2
  linarith only [herr, ht1a, ht2a, ht3a, ht4a, hcoeff]

private lemma empiricalRePhase_vertical_macro_err {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀)
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    {c_w s : ℝ} (hcw_lo : 2 - t ≤ c_w) (hcw_hi : c_w ≤ 2) (hs : |s| ≤ Real.sqrt (2 * t)) :
    |(empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤ 2 * δ₀ := by
  have herr_re : |(empiricalRePhase t a (c_w : ℂ) - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t (c_w : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤
      δ₀ * (c_w - (2 - t)) := by
    have hpath := empiricalRePhase_sub_semicircleRePhase_eq_re_integral ht0 (by linarith) hN
      ha_supp hcw_lo (γ := fun u : ℝ ↦ (u : ℂ)) (γ' := fun _ ↦ 1)
      (fun u _ ↦ Complex.ofRealCLM.hasDerivAt (x := u)) continuousOn_const
      (fun u hu ↦ real_mem_exteriorCompact ht0 ht1
        (by nlinarith [two_sub_t_sub_two_sqrt_ge ht0 (by linarith), hu.1, sq_nonneg t])
        (hu.2.trans hcw_hi))
    rw [hpath]
    calc |(∫ u in (2 - t)..c_w,
            (empiricalCauchy a (u : ℂ) - scaledSemicircleCauchy t (u : ℂ)) * 1).re|
        ≤ ‖∫ u in (2 - t)..c_w,
            (empiricalCauchy a (u : ℂ) - scaledSemicircleCauchy t (u : ℂ)) * 1‖ :=
          Complex.abs_re_le_norm _
      _ ≤ δ₀ * |c_w - (2 - t)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
            rw [Set.uIoc_of_le hcw_lo] at hu; rw [mul_one]
            exact hglob (u : ℂ) (real_mem_exteriorCompact ht0 ht1
              (by nlinarith [two_sub_t_sub_two_sqrt_ge ht0 (by linarith), hu.1, sq_nonneg t])
              (hu.2.trans hcw_hi))
      _ = δ₀ * (c_w - (2 - t)) := by rw [abs_of_nonneg (by linarith)]
  have herr_im : |(empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a (c_w : ℂ)) -
        (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          semicircleRePhase t (c_w : ℂ))| ≤ δ₀ * |s| := by
    have hstep (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ Real.sqrt (2 * t)) :
        |(empiricalRePhase t a ((c_w : ℂ) + (r : ℂ) * Complex.I) -
            empiricalRePhase t a (c_w : ℂ)) -
          (semicircleRePhase t ((c_w : ℂ) + (r : ℂ) * Complex.I) -
            semicircleRePhase t (c_w : ℂ))| ≤ δ₀ * r := by
      have hpath := empiricalRePhase_sub_semicircleRePhase_eq_re_integral ht0 (by linarith) hN
        ha_supp hr0 (γ := fun u : ℝ ↦ (c_w : ℂ) + (u : ℂ) * Complex.I) (γ' := fun _ ↦ Complex.I)
        (fun u _ ↦ by
          simpa using (hasDerivAt_const u (c_w : ℂ)).fun_add
            ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I))
        continuousOn_const
        (fun u hu ↦ vertical_mem_exteriorCompact ht0 ht1 hcw_lo hcw_hi
          (by rw [abs_of_nonneg hu.1]; exact hu.2.trans hr))
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpath
      rw [hpath]
      calc |(∫ u in (0 : ℝ)..r, (empiricalCauchy a ((c_w : ℂ) + (u : ℂ) * Complex.I) -
              scaledSemicircleCauchy t ((c_w : ℂ) + (u : ℂ) * Complex.I)) * Complex.I).re|
          ≤ ‖∫ u in (0 : ℝ)..r, (empiricalCauchy a ((c_w : ℂ) + (u : ℂ) * Complex.I) -
              scaledSemicircleCauchy t ((c_w : ℂ) + (u : ℂ) * Complex.I)) * Complex.I‖ :=
            Complex.abs_re_le_norm _
        _ ≤ δ₀ * |r - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              rw [Set.uIoc_of_le hr0] at hu; rw [norm_mul, Complex.norm_I, mul_one]
              exact hglob _ (vertical_mem_exteriorCompact ht0 ht1 hcw_lo hcw_hi
                (by rw [abs_of_nonneg hu.1.le]; exact hu.2.trans hr))
        _ = δ₀ * r := by rw [sub_zero, abs_of_nonneg hr0]
    have hconj (ζ : ℂ) : empiricalRePhase t a (starRingEnd ℂ ζ) = empiricalRePhase t a ζ ∧
        semicircleRePhase t (starRingEnd ℂ ζ) = semicircleRePhase t ζ := by
      have hquad : ((starRingEnd ℂ ζ - 2) ^ 2 / (2 * (t : ℂ))).re =
          ((ζ - 2) ^ 2 / (2 * (t : ℂ))).re := by
        have h1 : (starRingEnd ℂ ζ - 2) ^ 2 / (2 * (t : ℂ)) =
            starRingEnd ℂ ((ζ - 2) ^ 2 / (2 * (t : ℂ))) := by
          simp [map_div₀, map_pow, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [h1, Complex.conj_re]
      refine ⟨?_, ?_⟩
      · simp only [empiricalRePhase_def, hquad]; congr 2
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; rw [show starRingEnd ℂ ζ - (a m : ℂ) = starRingEnd ℂ (ζ - (a m : ℂ)) by
          simp [Complex.conj_ofReal], Complex.norm_conj]
      · simp only [semicircleRePhase_def, hquad]; congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        congr 2; rw [show starRingEnd ℂ ζ - (x : ℂ) = starRingEnd ℂ (ζ - (x : ℂ)) by
          simp [Complex.conj_ofReal], Complex.norm_conj]
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]; exact hstep s hs0 (by rwa [abs_of_nonneg hs0] at hs)
    · rw [abs_of_nonpos hs0]
      have h := hstep (-s) (by linarith) (by rwa [abs_of_nonpos hs0] at hs)
      have hc := hconj ((c_w : ℂ) + ((-s : ℝ) : ℂ) * Complex.I)
      have hstar : starRingEnd ℂ ((c_w : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) =
          (c_w : ℂ) + (s : ℂ) * Complex.I := by
        simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hstar] at hc; rwa [← hc.1, ← hc.2] at h
  have hlen1 : c_w - (2 - t) ≤ 1 := by linarith
  have hlen2 : |s| ≤ 1 := hs.trans (by rw [Real.sqrt_le_one]; linarith)
  have htri := abs_add_le
    ((empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) - empiricalRePhase t a (c_w : ℂ)) -
      (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) - semicircleRePhase t (c_w : ℂ)))
    ((empiricalRePhase t a (c_w : ℂ) - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
      (semicircleRePhase t (c_w : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ)))
  have hcancel :
      ((empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) - empiricalRePhase t a (c_w : ℂ)) -
        (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) - semicircleRePhase t (c_w : ℂ))) +
      ((empiricalRePhase t a (c_w : ℂ) - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t (c_w : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ))) =
      (empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
        empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
      (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ)) := by ring
  rw [hcancel] at htri
  have hm1 := mul_le_mul_of_nonneg_left hlen1 hδ₀_nn
  have hm2 := mul_le_mul_of_nonneg_left hlen2 hδ₀_nn
  linarith

/-- Unified vertical steepest-descent upper bound for all `y ∈ ℝ`:
`N (F_N(c_w + i y) - F_N(2 - t)) ≤ 2 - (t³ / 2176) N^{2/3} y²`. -/
theorem empiricalRePhase_vertical_upper {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    (y : ℝ) :
    (N : ℝ) * (empiricalRePhase t a ((((2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) +
          (y : ℂ) * Complex.I) -
        empiricalRePhase t a ((2 - t : ℝ) : ℂ)) ≤
      2 - (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * y ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set c_w : ℝ := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
  have hcw_lo : 2 - t ≤ c_w := by
    dsimp only [c_w]; linarith [mul_pos ht0 (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3))]
  have hcw_hi : c_w ≤ 2 := by
    dsimp only [c_w]
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : -(1 : ℝ) / 3 ≤ 0)]
  have hbd_mid (s : ℝ) (hs : |s| ≤ Real.sqrt (2 * t)) :
      (N : ℝ) * (empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) ≤
        2 - (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by
    have hsc := semicircle_vertical_scaled_upper ht0 ht1 hN hs
    dsimp only at hsc
    rw [show (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3) = c_w from rfl] at hsc
    have habs := mul_le_mul_of_nonneg_left (le_abs_self
      ((empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ)))) hNpos.le
    by_cases hloc : |s| ≤ (t ^ 2 / 8) / 4
    · have herr := empiricalRePhase_vertical_local_err ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
        hN_lo hglob h3pt hloc
      dsimp only at herr
      rw [show (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3) = c_w from rfl] at herr
      have hhalf : (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 +
          (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 =
          (t ^ 3 / 1088) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by ring
      linarith
    · push Not at hloc
      have herr := empiricalRePhase_vertical_macro_err ht0 ht1 hN ha_supp hδ₀_nn hglob
        hcw_lo hcw_hi hs
      have hs4 : ((t ^ 2 / 8) / 4) ^ 4 ≤ s ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) hloc.le 4
        simpa [sq_abs, show s ^ 4 = (s ^ 2) ^ 2 by ring,
          show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring] using h1
      have h2δ : 2 * δ₀ ≤ (1 / 1088) * s ^ 4 := by
        have hR4 : ((t ^ 2 / 8) / 4) ^ 4 = t ^ 8 / 1048576 := by ring
        have ht9 : t ^ 9 ≤ t ^ 8 := by
          rw [show t ^ 9 = t ^ 8 * t by ring]
          exact mul_le_of_le_one_right (pow_pos ht0 8).le (by linarith)
        have h1 : 2 * δ₀ ≤ (1 / 1088) * (t ^ 8 / 1048576) := by
          have : 2 * δ₀ ≤ 2 * (t ^ 8 / 10 ^ 10) := by linarith
          linarith [pow_pos ht0 8]
        exact h1.trans (mul_le_mul_of_nonneg_left (hR4 ▸ hs4) (by norm_num))
      have h2δN := mul_le_mul_of_nonneg_left h2δ hNpos.le
      have herrN := mul_le_mul_of_nonneg_left herr hNpos.le
      have hhalf : (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 ≤
          (t ^ 3 / 1088) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by
        have hnn : 0 ≤ t ^ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 := by positivity
        linarith [show (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 =
          (1 / 2176) * (t ^ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) by ring,
          show (t ^ 3 / 1088) * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 =
          (1 / 1088) * (t ^ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2) by ring]
      linarith [show (N : ℝ) * (1 / 1088 * s ^ 4) = 1 / 1088 * (N : ℝ) * s ^ 4 by ring]
  by_cases hy : |y| ≤ Real.sqrt (2 * t)
  · exact hbd_mid y hy
  · push Not at hy
    have htail := empiricalRePhase_vertical_tail_le ht0 hN a c_w y hy.le
    have hmid := hbd_mid (Real.sqrt (2 * t)) (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    have hsq2t : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    rw [hsq2t] at hmid
    have hy2 : 2 * t ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.le 2; rwa [hsq2t, sq_abs] at this
    have hN_ge : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hslope : (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / (4 * t) := by
      rw [le_div_iff₀ (by positivity)]
      have ht4 : t ^ 4 ≤ 1 := by
        have : t ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h1 : (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * (4 * t) =
          (t ^ 4 / 544) * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
      rw [h1]
      calc (t ^ 4 / 544) * (N : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (1 / 544) * (N : ℝ) :=
            mul_le_mul (by linarith) hN_ge (Real.rpow_pos_of_pos hNpos _).le (by norm_num)
        _ ≤ (N : ℝ) := by linarith
    have hmul_tail := mul_le_mul_of_nonneg_left htail hNpos.le
    have hdiff_tail := mul_le_mul_of_nonneg_right hslope (by linarith : 0 ≤ y ^ 2 - 2 * t)
    linarith [show (N : ℝ) * (-(y ^ 2 - 2 * t) / (4 * t)) =
        -((N : ℝ) / (4 * t) * (y ^ 2 - 2 * t)) by ring,
      show (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * y ^ 2 =
        (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * (2 * t) +
        (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * (y ^ 2 - 2 * t) by ring]

private lemma semicircle_ellipse_scaled_lower {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ)) (θ : ℝ) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3);
    -1 + (1 / 2) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.cos θ) +
        (1 / (2 * t)) * (N : ℝ) * (1 - Real.cos θ) ^ 2 ≤
      (N : ℝ) * (semicircleRePhase t (joukowskyEllipse t α θ) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ)) := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨_, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  have hα_lo : 1 - t / 4 ≤ α := by dsimp only [α]; nlinarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)]
  have hα_pos : 0 < α := by linarith
  have hα_gt : Real.sqrt (1 - t) < α := by
    have : Real.sqrt (1 - t) < 1 - t / 2 := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  have h1 := semicircleRePhase_joukowskyA_sub_saddle_ge ht0 ht1 hα_lo hα_hi
  have h2 := semicircleRePhase_joukowskyEllipse_sub ht0 (by linarith) hα_gt θ
  have hcube : (N : ℝ) * (-(1 - α) ^ 3) = -1 := by
    rw [show 1 - α = (N : ℝ) ^ (-(1 : ℝ) / 3) by dsimp only [α]; ring, mul_neg,
      ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    conv_lhs => arg 1; lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num
  have hα3 : t / 4 ≤ α ^ 3 - (1 - t) := by
    have := pow_le_pow_left₀ (by linarith) hα_lo 3; nlinarith
  have hc1 : (1 / 2) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
      (N : ℝ) * ((2 / t) * (1 - α) * (α ^ 3 - (1 - t)) / α ^ 2) := by
    have hN23 : (N : ℝ) * (1 - α) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show 1 - α = (N : ℝ) ^ (-(1 : ℝ) / 3) by dsimp only [α]; ring]
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have hdiv : 1 / 2 ≤ (2 / t) * (α ^ 3 - (1 - t)) / α ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hα_pos)]
      have : 1 / 2 ≤ (2 / t) * (α ^ 3 - (1 - t)) := by
        rw [show (2 / t) * (α ^ 3 - (1 - t)) = 2 * (α ^ 3 - (1 - t)) / t by ring,
          le_div_iff₀ ht0]; linarith
      nlinarith
    calc (1 / 2) * (N : ℝ) ^ ((2 : ℝ) / 3)
        ≤ ((2 / t) * (α ^ 3 - (1 - t)) / α ^ 2) * (N : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hdiv (Real.rpow_pos_of_pos hNpos _).le
      _ = _ := by rw [← hN23]; ring
  have hc2 : 1 / (2 * t) ≤ (α ^ 2 + (1 - t) / α ^ 2) / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    have hnn : 0 ≤ (1 - t) / α ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    have hα2 : 1 / 2 ≤ α ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ α ^ 2 + (1 - t) / α ^ 2 by linarith)
      (by linarith : 0 ≤ 2 * t)
    linarith only [hm]
  have hsplit : semicircleRePhase t (joukowskyEllipse t α θ) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ) =
      (semicircleRePhase t ((joukowskyA t α : ℝ) : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ)) +
        (semicircleRePhase t (joukowskyEllipse t α θ) -
          semicircleRePhase t ((joukowskyA t α : ℝ) : ℂ)) := by ring
  rw [hsplit, h2, mul_add]
  have hm1 := mul_le_mul_of_nonneg_left h1 hNpos.le; rw [hcube] at hm1
  have hlam_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hterm1 := mul_le_mul_of_nonneg_right hc1 hlam_nn
  have hterm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hNpos.le)
    (sq_nonneg (1 - Real.cos θ))
  linarith [show (N : ℝ) * (((2 / t) * (1 - α) * (α ^ 3 - (1 - t)) / α ^ 2) * (1 - Real.cos θ) +
      ((α ^ 2 + (1 - t) / α ^ 2) / t) * (1 - Real.cos θ) ^ 2) =
      ((N : ℝ) * ((2 / t) * (1 - α) * (α ^ 3 - (1 - t)) / α ^ 2)) * (1 - Real.cos θ) +
      ((α ^ 2 + (1 - t) / α ^ 2) / t) * (N : ℝ) * (1 - Real.cos θ) ^ 2 by ring]

private lemma ellipse_offset_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    {θ : ℝ} (hloc : 1 - Real.cos θ ≤ (t ^ 2 / 8) ^ 2 / 128) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
    let w := joukowskyEllipse t α θ - ((2 - t : ℝ) : ℂ)
    let ρ := t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    let lam := 1 - Real.cos θ
    |w.re| ≤ 2 * ρ + 2 * lam ∧ w.im ^ 2 ≤ 8 * lam ∧
      w.re ^ 2 + w.im ^ 2 ≤ 8 * ρ ^ 2 + 24 * lam ∧ ‖w‖ ≤ (t ^ 2 / 8) / 2 := by
  intro α w ρ lam
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  obtain ⟨_, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  set R := t ^ 2 / 8; set A := joukowskyA t α; set B := joukowskyB t α
  have hR : 0 < R := by dsimp only [R]; positivity
  have hα_lo : 1 - t / 4 ≤ α := by dsimp only [α]; nlinarith
  have hα_pos : 0 < α := by linarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)]
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; linarith [Real.cos_le_one θ]
  have hlam_le2 : lam ≤ 2 := by dsimp only [lam]; linarith [Real.neg_one_le_cos θ]
  have hA_gap : (2 - t) - A = (1 - α) * (α - (1 - t)) / α := by
    dsimp only [A]; rw [joukowskyA_def]; field_simp [hα_pos.ne']; ring
  have hA_gap_nn : 0 ≤ (2 - t) - A := by
    rw [hA_gap]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hα_pos.le
  have hA_gap_hi : (2 - t) - A ≤ 2 * ρ := by
    rw [hA_gap, show 1 - α = (N : ℝ) ^ (-(1 : ℝ) / 3) by dsimp only [α]; ring,
      div_le_iff₀ hα_pos]; dsimp only [ρ]
    have h1 : α - (1 - t) ≤ 2 * t * α := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)).le
    linarith only [h2, show (N : ℝ) ^ (-(1 : ℝ) / 3) * (2 * t * α) =
      2 * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) * α by ring]
  have hA_pos : 0 < A := by
    dsimp only [A]; rw [joukowskyA_def]; exact add_pos hα_pos (div_pos (by linarith) hα_pos)
  have hA_le2 : A ≤ 2 := by linarith
  have hB_le2 : B ≤ 2 := by
    dsimp only [B]; rw [joukowskyB_def]
    have : 0 ≤ (1 - t) / α := div_nonneg (by linarith) hα_pos.le; linarith
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [joukowskyB_def, sub_nonneg, div_le_iff₀ hα_pos]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
  have hw_re : w.re = -(((2 - t) - A) + A * lam) := by
    dsimp only [w, A, lam]
    simp only [joukowskyEllipse_def, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
      sub_zero, add_zero]; ring
  have hw_im : w.im = B * Real.sin θ := by
    dsimp only [w, B]
    simp only [joukowskyEllipse_def, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
      zero_add, add_zero, sub_zero]
  have hsin2 : Real.sin θ ^ 2 ≤ 2 * lam := by
    have h1 : Real.sin θ ^ 2 = lam * (1 + Real.cos θ) := by
      dsimp only [lam]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one θ]) hlam_nn).trans_eq
      (mul_comm _ _)
  have hre_abs : |w.re| ≤ 2 * ρ + 2 * lam := by
    rw [hw_re, abs_neg, abs_of_nonneg (add_nonneg hA_gap_nn (mul_nonneg hA_pos.le hlam_nn))]
    linarith only [hA_gap_hi, mul_le_mul_of_nonneg_right hA_le2 hlam_nn]
  have him2 : w.im ^ 2 ≤ 8 * lam := by
    rw [hw_im, mul_pow]
    have hB2 : B ^ 2 ≤ 4 := (sq B).symm ▸
      (mul_le_mul hB_le2 hB_le2 hB_nn zero_le_two).trans_eq (by norm_num)
    exact (mul_le_mul hB2 hsin2 (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsq_xy : w.re ^ 2 + w.im ^ 2 ≤ 8 * ρ ^ 2 + 24 * lam := by
    have hre2 : w.re ^ 2 ≤ (2 * ρ + 2 * lam) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg w.re) hre_abs 2; rwa [sq_abs] at this
    have h2 : (2 * ρ + 2 * lam) ^ 2 ≤ 8 * ρ ^ 2 + 8 * lam ^ 2 :=
      (le_add_of_nonneg_right (sq_nonneg (2 * ρ - 2 * lam))).trans_eq (by ring)
    have hlam2 : lam ^ 2 ≤ 2 * lam := (sq lam).symm ▸ mul_le_mul_of_nonneg_right hlam_le2 hlam_nn
    linarith only [hre2, h2, hlam2, him2]
  have hw_norm : ‖w‖ ≤ R / 2 := by
    have hρ2_le : 8 * ρ ^ 2 ≤ R ^ 2 / 16 := by
      have h1 : ρ ≤ t ^ 3 / 32 := (mul_le_mul_of_nonneg_left hNr3 ht0.le).trans_eq (by ring)
      have h2 := pow_le_pow_left₀ (by dsimp only [ρ]; positivity) h1 2
      have ht6 : 8 * t ^ 6 ≤ t ^ 4 := by
        rw [show 8 * t ^ 6 = t ^ 4 * (8 * t ^ 2) by ring]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith)
      linarith only [h2, ht6, show (t ^ 3 / 32) ^ 2 = t ^ 6 / 1024 by ring,
        show R ^ 2 / 16 = t ^ 4 / 1024 by dsimp only [R]; ring]
    have hsq : ‖w‖ ^ 2 ≤ (R / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      linarith only [hsq_xy, hloc, hρ2_le,
        show R ^ 2 / 16 + 24 * (R ^ 2 / 128) = (R / 2) ^ 2 by ring]
    have h0 : 0 ≤ (R / 2 - ‖w‖) * (R / 2 + ‖w‖) := by
      linarith only [hsq, show (R / 2 - ‖w‖) * (R / 2 + ‖w‖) = (R / 2) ^ 2 - ‖w‖ ^ 2 by ring]
    have hnn := nonneg_of_mul_nonneg_left h0
      (add_pos_of_pos_of_nonneg (half_pos hR) (norm_nonneg w))
    linarith only [hnn]
  exact ⟨hre_abs, him2, hsq_xy, hw_norm⟩

private lemma empiricalRePhase_ellipse_local_err {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {θ : ℝ} (hloc : 1 - Real.cos θ ≤ (t ^ 2 / 8) ^ 2 / 128) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
    (N : ℝ) * |(empiricalRePhase t a (joukowskyEllipse t α θ) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t (joukowskyEllipse t α θ) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤
      1 + (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.cos θ) +
        (1 / (8 * t)) * (N : ℝ) * (1 - Real.cos θ) ^ 2 := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have ht1_le : t ≤ 1 := by linarith
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have ht3_le : t ^ 3 ≤ 1 := by nlinarith
  have ht4_le : t ^ 4 ≤ 1 := by nlinarith
  have ht3_pos : 0 < t ^ 3 := pow_pos ht0 3
  obtain ⟨hNr4, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  obtain ⟨hρ, hρ2, hρ3, hρ1, hρ4⟩ := rpow_rho_identities ht0 hN
  obtain ⟨hδR, hD1_le, hD2_le⟩ := phase_err_coeff_bounds ht0 hN hδ₀ hη
  set R := t ^ 2 / 8; set lam := 1 - Real.cos θ; set ρ := t * (N : ℝ) ^ (-(1 : ℝ) / 3)
  set w : ℂ := joukowskyEllipse t α θ - ((2 - t : ℝ) : ℂ)
  have hzw : ((2 - t : ℝ) : ℂ) + w = joukowskyEllipse t α θ := by dsimp only [w]; ring
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; linarith [Real.cos_le_one θ]
  obtain ⟨hre_abs, him2, hsq_xy, hw_norm⟩ := ellipse_offset_bounds ht0 ht1 hN hN_lo hloc
  change |w.re| ≤ 2 * ρ + 2 * lam at hre_abs
  change w.im ^ 2 ≤ 8 * lam at him2
  change w.re ^ 2 + w.im ^ 2 ≤ 8 * ρ ^ 2 + 24 * lam at hsq_xy
  change ‖w‖ ≤ (t ^ 2 / 8) / 2 at hw_norm
  have herr := abs_phase_err_local_le ht0 ht1 hN ha_supp hδ₀_nn hη_nn hglob
    (by linarith only [hNr4]) h3pt hw_norm
  dsimp only at herr; rw [hzw] at herr
  rw [show t ^ 2 / 8 = R from rfl] at herr
  have hN13_le_23 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN23lam : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * lam := by positivity
  have hNlam2 : 0 ≤ (N : ℝ) * lam ^ 2 := by positivity
  have ht1a : η * (N : ℝ) ^ ((1 : ℝ) / 3) * |w.re| ≤
      1 / 4 + (1 / 16) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam := by
    have h1 := mul_le_mul_of_nonneg_left hre_abs
      (mul_nonneg hη_nn (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3)).le)
    have h2 : η * (N : ℝ) ^ ((1 : ℝ) / 3) * (2 * ρ + 2 * lam) =
        2 * η * t + 2 * η * (N : ℝ) ^ ((1 : ℝ) / 3) * lam := by
      rw [mul_add]; linear_combination 2 * η * hρ
    have h3 : 2 * η * (N : ℝ) ^ ((1 : ℝ) / 3) * lam ≤
        (1 / 16) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hη, ht3_le]) hN13_le_23
        (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3)).le (by norm_num)) hlam_nn
    have h2ηt : 2 * η * t ≤ 1 / 4 := by
      linarith only [mul_le_mul hη ht1_le ht0.le (by positivity), ht3_le]
    linarith only [h1, h2, h3, h2ηt]
  have ht2a : (4 * η * (N : ℝ) ^ (-(1 : ℝ) / 12) +
        48 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 6)) / 2 *
      (N : ℝ) ^ ((2 : ℝ) / 3) * (w.re ^ 2 + w.im ^ 2) ≤
      1 / 4 + (1 / 16) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam := by
    have h1 : (N : ℝ) ^ ((2 : ℝ) / 3) * (w.re ^ 2 + w.im ^ 2) ≤
        8 * t ^ 2 + 24 * (N : ℝ) ^ ((2 : ℝ) / 3) * lam := by
      have := mul_le_mul_of_nonneg_left hsq_xy (Real.rpow_pos_of_pos hNpos ((2 : ℝ) / 3)).le
      linear_combination this + 8 * hρ2
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hD1_le zero_le_two) h1 (by positivity)
      (by positivity)
    rw [mul_assoc]
    have ha : (t ^ 3 / 10 ^ 4 / 2) * (8 * t ^ 2) ≤ 1 / 4 := by
      linarith only [mul_le_mul ht3_le ht2_le (sq_nonneg t) zero_le_one,
        show (t ^ 3 / 10 ^ 4 / 2) * (8 * t ^ 2) = 4 * (t ^ 3 * t ^ 2) / 10 ^ 4 by ring]
    have hb : (t ^ 3 / 10 ^ 4 / 2) * 24 * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) ≤
        (1 / 16) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht3_le]) hN23lam
    linarith only [hmul, ha, hb,
      show (t ^ 3 / 10 ^ 4 / 2) * (8 * t ^ 2 + 24 * (N : ℝ) ^ ((2 : ℝ) / 3) * lam) =
        (t ^ 3 / 10 ^ 4 / 2) * (8 * t ^ 2) +
        (t ^ 3 / 10 ^ 4 / 2) * 24 * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) by ring]
  have ht3a : (4 * η * (N : ℝ) ^ (-(1 : ℝ) / 6) +
        80 * δ₀ / R ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 4)) / 6 *
      (N : ℝ) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) ≤
      1 / 4 + (1 / 16) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam + (1 / (16 * t)) * (N : ℝ) * lam ^ 2 := by
    have hcub : |w.re| ^ 3 + 3 * |w.re| * w.im ^ 2 ≤
        16 * ρ ^ 3 + 112 * ρ * lam + 80 * lam ^ 2 := by
      have hfac : |w.re| ^ 3 + 3 * |w.re| * w.im ^ 2 = |w.re| * (w.re ^ 2 + 3 * w.im ^ 2) := by
        rw [← sq_abs w.re]; ring
      have hprod := mul_le_mul hre_abs (show w.re ^ 2 + 3 * w.im ^ 2 ≤ 8 * ρ ^ 2 + 40 * lam by
        linarith only [hsq_xy, him2]) (by positivity) (by positivity)
      have hρ_le1 : ρ ≤ 1 := by
        dsimp only [ρ]
        linarith only [mul_le_mul ht1_le hNr3 (Real.rpow_pos_of_pos hNpos _).le zero_le_one, ht2_le]
      have h16 : (80 + 16 * ρ) * ρ * lam ≤ 112 * ρ * lam :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hρ_le1])
          (by dsimp only [ρ]; positivity)) hlam_nn
      rw [hfac]
      linarith only [hprod, h16, show (2 * ρ + 2 * lam) * (8 * ρ ^ 2 + 40 * lam) =
        16 * ρ ^ 3 + (80 + 16 * ρ) * ρ * lam + 80 * lam ^ 2 by ring]
    have hmulN : (N : ℝ) * (|w.re| ^ 3 + 3 * |w.re| * w.im ^ 2) ≤
        16 * t ^ 3 + 112 * t * (N : ℝ) ^ ((2 : ℝ) / 3) * lam + 80 * (N : ℝ) * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcub hNpos.le
      linear_combination this + 16 * hρ3 + 112 * lam * hρ1
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hD2_le (by norm_num : (0 : ℝ) ≤ 6))
      hmulN (by positivity) (by positivity)
    rw [mul_assoc]
    have h31 : t ^ 3 * t ≤ 1 := by linarith only [mul_le_mul ht3_le ht1_le ht0.le zero_le_one]
    have ha : (t ^ 3 / 10 ^ 4 / 6) * (16 * t ^ 3) ≤ 1 / 4 := by
      linarith only [mul_le_mul ht3_le ht3_le ht3_pos.le zero_le_one,
        show (t ^ 3 / 10 ^ 4 / 6) * (16 * t ^ 3) = 16 * (t ^ 3 * t ^ 3) / 60000 by ring]
    have hb : (t ^ 3 / 10 ^ 4 / 6) * (112 * t) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) ≤
        (1 / 16) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) :=
      mul_le_mul_of_nonneg_right (by linarith only [h31,
        show (t ^ 3 / 10 ^ 4 / 6) * (112 * t) = 112 * (t ^ 3 * t) / 60000 by ring]) hN23lam
    have hc : (t ^ 3 / 10 ^ 4 / 6) * 80 * ((N : ℝ) * lam ^ 2) ≤
        (1 / (16 * t)) * ((N : ℝ) * lam ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hNlam2
      rw [le_div_iff₀ (by positivity)]
      linarith only [h31, show (t ^ 3 / 10 ^ 4 / 6) * 80 * (16 * t) =
        1280 * (t ^ 3 * t) / 60000 by ring]
    linarith only [hmul, ha, hb, hc, show (t ^ 3 / 10 ^ 4 / 6) *
        (16 * t ^ 3 + 112 * t * (N : ℝ) ^ ((2 : ℝ) / 3) * lam + 80 * (N : ℝ) * lam ^ 2) =
      (t ^ 3 / 10 ^ 4 / 6) * (16 * t ^ 3) +
      (t ^ 3 / 10 ^ 4 / 6) * (112 * t) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) +
      (t ^ 3 / 10 ^ 4 / 6) * 80 * ((N : ℝ) * lam ^ 2) by ring]
  have ht4a : 2 * δ₀ / R ^ 3 * (N : ℝ) * (w.re ^ 2 + w.im ^ 2) ^ 2 ≤
      1 / 4 + (1 / (16 * t)) * (N : ℝ) * lam ^ 2 := by
    have hsq4 : (w.re ^ 2 + w.im ^ 2) ^ 2 ≤ 128 * ρ ^ 4 + 1152 * lam ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hsq_xy 2).trans
        ((le_add_of_nonneg_right (sq_nonneg (8 * ρ ^ 2 - 24 * lam))).trans_eq (by ring))
    have hmulN : (N : ℝ) * (w.re ^ 2 + w.im ^ 2) ^ 2 ≤
        128 * t ^ 4 + 1152 * (N : ℝ) * lam ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hsq4 hNpos.le, hρ4,
        show (N : ℝ) * (128 * ρ ^ 4 + 1152 * lam ^ 2) =
          128 * ((N : ℝ) * ρ ^ 4) + 1152 * (N : ℝ) * lam ^ 2 by ring]
    have h2δ : 2 * δ₀ / R ^ 3 ≤ 2 * (t ^ 3 / 10 ^ 7) := by
      rw [show 2 * δ₀ / R ^ 3 = 2 * (δ₀ / R ^ 3) by ring]; linarith only [hδR]
    rw [mul_assoc]
    have hmul := mul_le_mul h2δ hmulN (by positivity) (by positivity)
    have ha : 2 * (t ^ 3 / 10 ^ 7) * (128 * t ^ 4) ≤ 1 / 4 := by
      linarith only [mul_le_mul ht3_le ht4_le (by positivity) zero_le_one,
        show 2 * (t ^ 3 / 10 ^ 7) * (128 * t ^ 4) = 256 * (t ^ 3 * t ^ 4) / 10 ^ 7 by ring]
    have hc : 2 * (t ^ 3 / 10 ^ 7) * 1152 * ((N : ℝ) * lam ^ 2) ≤
        (1 / (16 * t)) * ((N : ℝ) * lam ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hNlam2
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul ht3_le ht1_le ht0.le zero_le_one,
        show 2 * (t ^ 3 / 10 ^ 7) * 1152 * (16 * t) = 36864 * (t ^ 3 * t) / 10 ^ 7 by ring]
    linarith only [hmul, ha, hc,
      show 2 * (t ^ 3 / 10 ^ 7) * (128 * t ^ 4 + 1152 * (N : ℝ) * lam ^ 2) =
        2 * (t ^ 3 / 10 ^ 7) * (128 * t ^ 4) +
        2 * (t ^ 3 / 10 ^ 7) * 1152 * ((N : ℝ) * lam ^ 2) by ring]
  have h18 : (1 / (16 * t) + 1 / (16 * t)) * ((N : ℝ) * lam ^ 2) =
      (1 / (8 * t)) * ((N : ℝ) * lam ^ 2) := by field_simp [ht0.ne']; ring
  have h316 : (1 / 16 + 1 / 16 + 1 / 16 : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) ≤
      (1 / 4) * ((N : ℝ) ^ ((2 : ℝ) / 3) * lam) :=
    mul_le_mul_of_nonneg_right (by norm_num) hN23lam
  linarith only [herr, ht1a, ht2a, ht3a, ht4a, h18, h316]

private lemma empiricalRePhase_ellipse_macro_err {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
    |(empiricalRePhase t a (joukowskyEllipse t α θ) -
          empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
        (semicircleRePhase t (joukowskyEllipse t α θ) -
          semicircleRePhase t ((2 - t : ℝ) : ℂ))| ≤ 17 * δ₀ := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨_, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  have hα_lo : 1 - t / 4 ≤ α := by dsimp only [α]; nlinarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)]
  have hα_pos : 0 < α := by linarith
  set A := joukowskyA t α; set B := joukowskyB t α
  have hA_gap : (2 - t) - A = (1 - α) * (α - (1 - t)) / α := by
    dsimp only [A]; rw [joukowskyA_def]; field_simp [hα_pos.ne']; ring
  have hA_gap_nn : 0 ≤ (2 - t) - A := by
    rw [hA_gap]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hα_pos.le
  have hA_gap_le1 : (2 - t) - A ≤ 1 := by
    rw [hA_gap, div_le_iff₀ hα_pos]; nlinarith [hNr3, show 1 - α = (N : ℝ) ^ (-(1 : ℝ) / 3) by
      dsimp only [α]; ring]
  have hA_pos : 0 < A := by
    dsimp only [A]; rw [joukowskyA_def]; exact add_pos hα_pos (div_pos (by linarith) hα_pos)
  have hA_le2 : A ≤ 2 := by linarith
  have hB_pos : 0 < B := by
    dsimp only [B]; rw [joukowskyB_def, sub_pos, div_lt_iff₀ hα_pos]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
  have hB_le2 : B ≤ 2 := by
    dsimp only [B]; rw [joukowskyB_def]
    have : 0 ≤ (1 - t) / α := div_nonneg (by linarith) hα_pos.le
    linarith
  have herr_seg : |(empiricalRePhase t a ((2 - t : ℝ) : ℂ) - empiricalRePhase t a (A : ℂ)) -
        (semicircleRePhase t ((2 - t : ℝ) : ℂ) - semicircleRePhase t (A : ℂ))| ≤ δ₀ := by
    have hA_lo : 2 * Real.sqrt (1 - t) + t ^ 2 / 32 ≤ A := by
      have := joukowskyA_sub_two_sqrt_ge ht0 ht1 hα_lo hα_hi
      dsimp only [A]; nlinarith [sq_nonneg t]
    have hpath := empiricalRePhase_sub_semicircleRePhase_eq_re_integral ht0 (by linarith) hN
      ha_supp (by linarith : A ≤ 2 - t) (γ := fun u : ℝ ↦ (u : ℂ)) (γ' := fun _ ↦ 1)
      (fun u _ ↦ Complex.ofRealCLM.hasDerivAt (x := u)) continuousOn_const
      (fun u hu ↦ real_mem_exteriorCompact ht0 ht1 (by linarith [hu.1]) (by linarith [hu.2]))
    rw [hpath]
    calc |(∫ u in A..(2 - t),
            (empiricalCauchy a (u : ℂ) - scaledSemicircleCauchy t (u : ℂ)) * 1).re|
        ≤ ‖∫ u in A..(2 - t),
            (empiricalCauchy a (u : ℂ) - scaledSemicircleCauchy t (u : ℂ)) * 1‖ :=
          Complex.abs_re_le_norm _
      _ ≤ δ₀ * |(2 - t) - A| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
            rw [Set.uIoc_of_le (by linarith : A ≤ 2 - t)] at hu; rw [mul_one]
            exact hglob (u : ℂ) (real_mem_exteriorCompact ht0 ht1 (by linarith [hu.1])
              (by linarith [hu.2]))
      _ ≤ δ₀ * 1 := by
          rw [abs_of_nonneg hA_gap_nn]; exact mul_le_mul_of_nonneg_left hA_gap_le1 hδ₀_nn
      _ = δ₀ := mul_one _
  have herr_arc :
      |(empiricalRePhase t a (joukowskyEllipse t α θ) - empiricalRePhase t a (A : ℂ)) -
        (semicircleRePhase t (joukowskyEllipse t α θ) - semicircleRePhase t (A : ℂ))| ≤
      16 * δ₀ := by
    have hstep (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ : φ ≤ Real.pi) :
        |(empiricalRePhase t a (joukowskyEllipse t α φ) - empiricalRePhase t a (A : ℂ)) -
          (semicircleRePhase t (joukowskyEllipse t α φ) - semicircleRePhase t (A : ℂ))| ≤
        4 * Real.pi * δ₀ := by
      let E' : ℝ → ℂ := fun s ↦ (-(A * Real.sin s) : ℝ) + ((B * Real.cos s : ℝ) : ℂ) * Complex.I
      have hE_d (s : ℝ) : HasDerivAt (joukowskyEllipse t α) (E' s) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ ((A * Real.cos u : ℝ) : ℂ))
            ((-(A * Real.sin s) : ℝ) : ℂ) s := by
          have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
            ((Real.hasDerivAt_cos s).const_mul A)
          simpa [Function.comp_def, Complex.ofRealCLM_apply, mul_neg] using hd
        have h2 : HasDerivAt (fun u : ℝ ↦ ((B * Real.sin u : ℝ) : ℂ) * Complex.I)
            (((B * Real.cos s : ℝ) : ℂ) * Complex.I) s := by
          have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
            ((Real.hasDerivAt_sin s).const_mul B)).mul_const Complex.I
          simpa [Function.comp_def, Complex.ofRealCLM_apply] using hd
        have hfn : joukowskyEllipse t α = fun u : ℝ ↦
            ((A * Real.cos u : ℝ) : ℂ) + ((B * Real.sin u : ℝ) : ℂ) * Complex.I :=
          funext (joukowskyEllipse_def t α)
        rw [hfn]; exact h1.fun_add h2
      have hpath := empiricalRePhase_sub_semicircleRePhase_eq_re_integral ht0 (by linarith) hN
        ha_supp hφ0 (γ := joukowskyEllipse t α) (γ' := E')
        (fun s _ ↦ hE_d s) (Continuous.continuousOn (by dsimp only [E']; fun_prop))
        (fun s _ ↦ joukowskyEllipse_mem_exteriorCompact ht0 ht1 hα_lo hα_hi s)
      rw [show joukowskyEllipse t α 0 = (A : ℂ) by simp [joukowskyEllipse_def, A]] at hpath
      rw [hpath]
      calc |(∫ s in (0 : ℝ)..φ, (empiricalCauchy a (joukowskyEllipse t α s) -
              scaledSemicircleCauchy t (joukowskyEllipse t α s)) * E' s).re|
          ≤ ‖∫ s in (0 : ℝ)..φ, (empiricalCauchy a (joukowskyEllipse t α s) -
              scaledSemicircleCauchy t (joukowskyEllipse t α s)) * E' s‖ :=
            Complex.abs_re_le_norm _
        _ ≤ (4 * δ₀) * |φ - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
              rw [norm_mul]
              have hE'_le : ‖E' s‖ ≤ 4 := by
                dsimp only [E']
                calc ‖((-(A * Real.sin s) : ℝ) : ℂ) + ((B * Real.cos s : ℝ) : ℂ) * Complex.I‖
                    ≤ ‖((-(A * Real.sin s) : ℝ) : ℂ)‖ +
                        ‖((B * Real.cos s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = |A * Real.sin s| + |B * Real.cos s| := by
                      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
                  _ ≤ 4 := by
                      rw [abs_mul, abs_mul, abs_of_pos hA_pos, abs_of_pos hB_pos]
                      nlinarith [Real.abs_sin_le_one s, Real.abs_cos_le_one s]
              calc ‖empiricalCauchy a (joukowskyEllipse t α s) -
                      scaledSemicircleCauchy t (joukowskyEllipse t α s)‖ * ‖E' s‖
                  ≤ δ₀ * 4 := mul_le_mul (hglob _
                      (joukowskyEllipse_mem_exteriorCompact ht0 ht1 hα_lo hα_hi s))
                    hE'_le (norm_nonneg _) hδ₀_nn
                _ = 4 * δ₀ := mul_comm _ _
        _ ≤ 4 * Real.pi * δ₀ := by rw [sub_zero, abs_of_nonneg hφ0]; nlinarith
    have h4pi : 4 * Real.pi * δ₀ ≤ 16 * δ₀ := by nlinarith [Real.pi_lt_four]
    have hconj (φ : ℝ) : empiricalRePhase t a (joukowskyEllipse t α (-φ)) =
        empiricalRePhase t a (joukowskyEllipse t α φ) ∧
        semicircleRePhase t (joukowskyEllipse t α (-φ)) =
        semicircleRePhase t (joukowskyEllipse t α φ) := by
      have hE : joukowskyEllipse t α (-φ) = starRingEnd ℂ (joukowskyEllipse t α φ) := by
        rw [joukowskyEllipse_def, joukowskyEllipse_def, Real.cos_neg, Real.sin_neg,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hquad : ((starRingEnd ℂ (joukowskyEllipse t α φ) - 2) ^ 2 / (2 * (t : ℂ))).re =
          ((joukowskyEllipse t α φ - 2) ^ 2 / (2 * (t : ℂ))).re := by
        have h1 : (starRingEnd ℂ (joukowskyEllipse t α φ) - 2) ^ 2 / (2 * (t : ℂ)) =
            starRingEnd ℂ ((joukowskyEllipse t α φ - 2) ^ 2 / (2 * (t : ℂ))) := by
          simp [map_div₀, map_pow, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [h1, Complex.conj_re]
      rw [hE]; refine ⟨?_, ?_⟩
      · simp only [empiricalRePhase_def, hquad]; congr 2
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; rw [show starRingEnd ℂ (joukowskyEllipse t α φ) - (a m : ℂ) =
          starRingEnd ℂ (joukowskyEllipse t α φ - (a m : ℂ)) by simp [Complex.conj_ofReal],
          Complex.norm_conj]
      · simp only [semicircleRePhase_def, hquad]; congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        congr 2; rw [show starRingEnd ℂ (joukowskyEllipse t α φ) - (x : ℂ) =
          starRingEnd ℂ (joukowskyEllipse t α φ - (x : ℂ)) by simp [Complex.conj_ofReal],
          Complex.norm_conj]
    rcases le_total 0 θ with hθ0 | hθ0
    · exact (hstep θ hθ0 hθ.2).trans h4pi
    · have h := (hstep (-θ) (by linarith) (by linarith [hθ.1])).trans h4pi
      have hc := hconj (-θ); rw [neg_neg] at hc; rwa [← hc.1, ← hc.2] at h
  have htri := abs_sub
    ((empiricalRePhase t a (joukowskyEllipse t α θ) - empiricalRePhase t a (A : ℂ)) -
      (semicircleRePhase t (joukowskyEllipse t α θ) - semicircleRePhase t (A : ℂ)))
    ((empiricalRePhase t a ((2 - t : ℝ) : ℂ) - empiricalRePhase t a (A : ℂ)) -
      (semicircleRePhase t ((2 - t : ℝ) : ℂ) - semicircleRePhase t (A : ℂ)))
  have hcancel :
      ((empiricalRePhase t a (joukowskyEllipse t α θ) - empiricalRePhase t a (A : ℂ)) -
        (semicircleRePhase t (joukowskyEllipse t α θ) - semicircleRePhase t (A : ℂ))) -
      ((empiricalRePhase t a ((2 - t : ℝ) : ℂ) - empiricalRePhase t a (A : ℂ)) -
        (semicircleRePhase t ((2 - t : ℝ) : ℂ) - semicircleRePhase t (A : ℂ))) =
      (empiricalRePhase t a (joukowskyEllipse t α θ) -
        empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
      (semicircleRePhase t (joukowskyEllipse t α θ) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ)) := by ring
  rw [hcancel] at htri; linarith [herr_seg, herr_arc]

/-- Unified Joukowsky-ellipse steepest-descent lower bound for all `θ ∈ [-π, π]`:
`N (F_N(z(θ)) - F_N(2 - t)) ≥ -2 + (1 / 4) N^{2/3} (1 - cos θ) + (3 / (8 t)) N (1 - cos θ)²`. -/
theorem empiricalRePhase_ellipse_lower {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3);
    -2 + (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.cos θ) +
        (3 / (8 * t)) * (N : ℝ) * (1 - Real.cos θ) ^ 2 ≤
      (N : ℝ) * (empiricalRePhase t a (joukowskyEllipse t α θ) -
        empiricalRePhase t a ((2 - t : ℝ) : ℂ)) := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsc := semicircle_ellipse_scaled_lower ht0 ht1 hN hN_lo θ
  dsimp only at hsc
  rw [show 1 - (N : ℝ) ^ (-(1 : ℝ) / 3) = α from rfl] at hsc
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le
    ((empiricalRePhase t a (joukowskyEllipse t α θ) -
        empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
      (semicircleRePhase t (joukowskyEllipse t α θ) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ)))) hNpos.le
  rw [mul_neg] at hneg
  have h38 : (1 / (2 * t) - 1 / (8 * t)) * ((N : ℝ) * (1 - Real.cos θ) ^ 2) =
      (3 / (8 * t)) * ((N : ℝ) * (1 - Real.cos θ) ^ 2) := by field_simp [ht0.ne']; ring
  by_cases hloc : 1 - Real.cos θ ≤ (t ^ 2 / 8) ^ 2 / 128
  · have herr := empiricalRePhase_ellipse_local_err ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
      hN_lo hglob h3pt hloc
    dsimp only at herr
    rw [show 1 - (N : ℝ) ^ (-(1 : ℝ) / 3) = α from rfl] at herr
    linarith only [hsc, hneg, herr, h38]
  · push Not at hloc
    have herr := empiricalRePhase_ellipse_macro_err ht0 ht1 hN ha_supp hδ₀_nn hN_lo hglob hθ
    dsimp only at herr
    rw [show 1 - (N : ℝ) ^ (-(1 : ℝ) / 3) = α from rfl] at herr
    have hlam2 : ((t ^ 2 / 8) ^ 2 / 128) ^ 2 ≤ (1 - Real.cos θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hloc.le 2
    have h17δ : 17 * δ₀ ≤ (1 / (8 * t)) * (1 - Real.cos θ) ^ 2 := by
      have hR4 : ((t ^ 2 / 8) ^ 2 / 128) ^ 2 = t ^ 8 / 67108864 := by ring
      rw [hR4] at hlam2
      have ht9 : t ^ 9 ≤ t ^ 7 := by
        rw [show t ^ 9 = t ^ 7 * t ^ 2 by ring]
        exact mul_le_of_le_one_right (pow_pos ht0 7).le (by nlinarith)
      have h1 : 17 * δ₀ ≤ (1 / (8 * t)) * (t ^ 8 / 67108864) := by
        rw [show (1 / (8 * t)) * (t ^ 8 / 67108864) = t ^ 7 / 536870912 by
          field_simp [ht0.ne']; ring]
        have : 17 * δ₀ ≤ 17 * (t ^ 7 / 10 ^ 10) := by linarith only [hδ₀, ht9]
        linarith only [this, pow_pos ht0 7]
      exact h1.trans (mul_le_mul_of_nonneg_left hlam2 (by positivity))
    have hlam_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have h14 : (1 / 4) * ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.cos θ)) ≤
        (1 / 2) * ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.cos θ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have herrN := mul_le_mul_of_nonneg_left herr hNpos.le
    have h17N := mul_le_mul_of_nonneg_left h17δ hNpos.le
    have heq1 : (N : ℝ) * (1 / (8 * t) * (1 - Real.cos θ) ^ 2) =
        1 / (8 * t) * (N : ℝ) * (1 - Real.cos θ) ^ 2 := by ring
    linarith only [hsc, hneg, herrN, h17N, h38, h14, heq1]

end

end ProbabilityTheory
