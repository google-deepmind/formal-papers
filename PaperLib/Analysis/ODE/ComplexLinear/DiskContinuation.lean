module

public import PaperLib.Analysis.ODE.ComplexLinear.Cauchy

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Global Disk Continuation for Holomorphic Linear ODEs

This module extends `PaperLib.Analysis.ODE.ComplexLinear.Cauchy` from small disks around a point
to the full open disk of holomorphy `Metric.ball z₀ R` (`0 < R`) and to all of `ℂ`. Using Cauchy
integral bounds on compact subdisks, radial step induction, and convex-midpoint analytic
continuation, it establishes a uniform Cauchy-majorant step radius, global disk and entire
existence and uniqueness for `n × n` first-order linear systems and scalar `n`-th order linear
ODEs, a sharp unit-disk example `ψ(z) = (1 - z)⁻¹`, and a global entire Airy fundamental pair.

## Main results

- `PaperLib.ODE.exists_uniform_ball_complex_linear_system`: uniform Cauchy-majorant step radius on
  closed subdisks `Metric.closedBall z₀ r` (`r < R`).
- `PaperLib.ODE.exists_analyticOnNhd_ball_complex_linear_system_of_ball`,
  `PaperLib.ODE.existsUnique_analyticOnNhd_ball_complex_linear_system`: global holomorphic
  existence and uniqueness on `Metric.ball z₀ R` for `n × n` first-order systems.
- `PaperLib.ODE.exists_analyticOnNhd_univ_complex_linear_system`,
  `PaperLib.ODE.existsUnique_analyticOnNhd_univ_complex_linear_system`: entire existence and
  uniqueness on `ℂ` for `n × n` first-order systems.
- `PaperLib.ODE.exists_analyticOnNhd_ball_scalar_linear_ode_of_ball`,
  `PaperLib.ODE.existsUnique_analyticOnNhd_ball_scalar_linear_ode`: global holomorphic existence
  and uniqueness on `Metric.ball z₀ R` for scalar `n`-th order linear ODEs (`1 ≤ n`).
- `PaperLib.ODE.exists_analyticOnNhd_univ_scalar_linear_ode`,
  `PaperLib.ODE.existsUnique_analyticOnNhd_univ_scalar_linear_ode`: entire existence and
  uniqueness on `ℂ` for scalar `n`-th order linear ODEs (`1 ≤ n`).
- `PaperLib.ODE.exists_airy_entire_fundamental_pair`: global entire Airy fundamental pair on `ℂ`.

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics 86, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999.
  DOI: `10.1007/978-1-4612-1506-6`.
- J. B. Conway, *Functions of One Complex Variable I*, Springer, 1978.
  DOI: `10.1007/978-1-4612-6313-5`.
* Emir Baysazan, Tolga Birkandan, Ismail Eyuphan Unver, *Analysis of scalar fields with series
  convolution*, arXiv:2405.16986 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ODE

open Filter Metric Set
open scoped Matrix Topology NNReal

/-! ### 1. Uniform Cauchy-Majorant Step Radius on Compact Subdisks -/

section UniformStep

/-- Formal Taylor coefficients of the vector solution `y(z) = ∑ k, (z - c)^k • yc k` of
`y'(z) = A(z) *ᵥ y(z)` with `y(c) = y₀` when `A(z) = ∑ k, (z - c)^k • Fc k`. -/
private noncomputable def vecSeriesCoeff {n : ℕ} (Fc : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (y₀ : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0 => y₀
  | k + 1 =>
    (((k + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)

/-- Cauchy majorant bound `‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k`. -/
private lemma vecSeriesCoeff_bound {n : ℕ} {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {y₀ : Fin n → ℂ} {ε M B ρ : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hB : 0 ≤ B) (hρε : ε⁻¹ ≤ ρ) (hρM : (n : ℝ) * M ≤ ρ)
    (hy₀ : ∀ i : Fin n, ‖y₀ i‖ ≤ B)
    (hFc : ∀ k : ℕ, ∀ i j : Fin n, ‖Fc k i j‖ ≤ M * (ε⁻¹) ^ k) :
    ∀ k : ℕ, ∀ i : Fin n, ‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k := by
  have hρ0 : 0 ≤ ρ := (inv_nonneg.mpr hε.le).trans hρε
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro i; simpa [vecSeriesCoeff] using hy₀ i
    | succ k =>
      intro i
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ‖(Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ ≤ (n : ℝ) * M * B * ρ ^ k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc ‖(Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖
            ≤ ∑ l : Fin n, ‖Fc j i l‖ * ‖vecSeriesCoeff Fc y₀ (k - j) l‖ := by
              simpa [Matrix.mulVec, dotProduct] using
                norm_sum_le Finset.univ fun l ↦ Fc j i l * vecSeriesCoeff Fc y₀ (k - j) l
          _ ≤ ∑ _l : Fin n, (M * ρ ^ j) * (B * ρ ^ (k - j)) := Finset.sum_le_sum fun l _ ↦
              mul_le_mul ((hFc j i l).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hρε j) hM))
                (ih (k - j) (by omega) l) (norm_nonneg _) (mul_nonneg hM (pow_nonneg hρ0 _))
          _ = (n : ℝ) * M * B * ρ ^ k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [show (n : ℝ) * (M * ρ ^ j * (B * ρ ^ (k - j))) =
              (n : ℝ) * M * B * (ρ ^ j * ρ ^ (k - j)) by ring, ← pow_add,
              Nat.add_sub_of_le hjk]
      have hsum_le :
          ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ ≤
            ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * M * B * ρ ^ k) := by
        rw [Finset.sum_apply]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc ‖vecSeriesCoeff Fc y₀ (k + 1) i‖
          = (((k + 1 : ℕ) : ℝ)⁻¹) *
              ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ := by
            rw [vecSeriesCoeff, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
              Complex.norm_natCast]
        _ ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * ((n : ℝ) * M * B * ρ ^ k)) := by gcongr
        _ = ((n : ℝ) * M) * (B * ρ ^ k) := by field_simp [hk1_pos.ne']
        _ ≤ ρ * (B * ρ ^ k) := mul_le_mul_of_nonneg_right hρM (mul_nonneg hB (pow_nonneg hρ0 k))
        _ = B * ρ ^ (k + 1) := by rw [pow_succ']; ring

/-- Power-series analyticity helper on `Metric.ball c δ` from geometric coefficient bounds. -/
private lemma analyticOnNhd_tsum_of_geom_bound {s : ℕ → ℂ} {c : ℂ} {B ρ δ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ ≤ 1 / (2 * ρ))
    (hs : ∀ k : ℕ, ‖s k‖ ≤ B * ρ ^ k) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' k : ℕ, (z - c) ^ k * s k) (ball c δ) := by
  let δ_nn : ℝ≥0 := ⟨δ, hδ.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ s
  have hδρ_le : δ * ρ ≤ 1 := by
    have h1 : δ * (2 * ρ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδρ; nlinarith
  have hrad : (δ_nn : ENNReal) ≤ p.radius := FormalMultilinearSeries.le_radius_of_bound p B
    fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm ℂ s k]
      calc ‖s k‖ * (δ_nn : ℝ) ^ k ≤ (B * ρ ^ k) * δ ^ k :=
            mul_le_mul_of_nonneg_right (hs k) (pow_nonneg hδ.le k)
        _ = B * (δ * ρ) ^ k := by rw [mul_pow]; ring
        _ ≤ B * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδρ_le k) hB
        _ = B := by simp
  have hfps : HasFPowerSeriesOnBall (fun z ↦ ∑' k : ℕ, (z - c) ^ k * s k) p c
      (δ_nn : ENNReal) := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hδ, fun {w} hw ↦ ?_⟩
    rw [Metric.eball_coe, mem_ball, dist_zero_right] at hw
    have hwρ_lt : ‖w‖ * ρ < 1 := (mul_lt_mul_of_pos_right hw hρ).trans_le hδρ_le
    have hsumm : Summable fun k : ℕ ↦ w ^ k * s k := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hwρ_lt).mul_left B) fun k ↦ by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_left (hs k) (by positivity)).trans_eq (by rw [mul_pow]; ring)
    simpa only [add_sub_cancel_left, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, mul_comm (s _)] using hsumm.hasSum
  have hana := hfps.analyticOnNhd
  rwa [Metric.eball_coe] at hana

/-- Termwise complex differentiation and Cauchy-product verification for `vecSeriesCoeff`. -/
private lemma hasDerivAt_tsum_vecSeriesCoeff {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ} {y₀ : Fin n → ℂ} {c : ℂ} {ε M B ρ δ : ℝ}
    (hε_pos : 0 < ε) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hρ_pos : 0 < ρ) (hδ_le_ε : δ ≤ ε)
    (hδ_le_ρ : δ ≤ 1 / (2 * ρ)) (hε_inv : ε⁻¹ ≤ ρ)
    (hFc : ∀ k : ℕ, ∀ i j : Fin n, ‖Fc k i j‖ ≤ M * (ε⁻¹) ^ k)
    (hyc_bound : ∀ k : ℕ, ∀ i : Fin n, ‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k)
    (hA_hasSum : ∀ z ∈ ball c ε, ∀ i j : Fin n,
      HasSum (fun k ↦ (z - c) ^ k * Fc k i j) (A z i j))
    {z : ℂ} (hz : z ∈ ball c δ) (i : Fin n) :
    HasDerivAt (fun w ↦ ∑' k : ℕ, (w - c) ^ k * vecSeriesCoeff Fc y₀ k i)
      ((A z *ᵥ fun j ↦ ∑' k : ℕ, (z - c) ^ k * vecSeriesCoeff Fc y₀ k j) i) z := by
  let yc := vecSeriesCoeff Fc y₀
  have hdist_lt : ‖z - c‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
  let r' : ℝ := (‖z - c‖ + δ) / 2
  have hr'_gt : ‖z - c‖ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < δ := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := (norm_nonneg _).trans_lt hr'_gt
  let q : ℝ := r' * ρ
  have hq0 : 0 ≤ q := mul_nonneg hr'_pos.le hρ_pos.le
  have hq_lt1 : q < 1 := by
    have h1 : r' * (2 * ρ) < 1 := (lt_div_iff₀ (by positivity)).mp (hr'_lt.trans_le hδ_le_ρ)
    dsimp [q]; linarith
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) * B * ρ * q ^ (k - 1)
  have hu_summ : Summable u := by
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).summable
    have h2 : Summable fun k : ℕ ↦ (B * ρ) * ((k + 1 : ℝ) * q ^ k) :=
      ((h1.add (summable_geometric_of_lt_one hq0 hq_lt1)).congr fun k ↦ by ring).mul_left (B * ρ)
    rw [← summable_nat_add_iff 1]; exact h2.congr fun k ↦ by simp [u]; ring
  have hterm_d : ∀ (k : ℕ) (w : ℂ), w ∈ ball c r' →
      HasDerivAt (fun ζ : ℂ ↦ (ζ - c) ^ k * yc k i)
        ((k : ℂ) * (w - c) ^ (k - 1) * yc k i) w := fun k w _ ↦ by
    simpa [mul_assoc] using (((hasDerivAt_id w).sub_const c).pow k).mul_const (yc k i)
  have hterm_b : ∀ (k : ℕ) (w : ℂ), w ∈ ball c r' →
      ‖(k : ℂ) * (w - c) ^ (k - 1) * yc k i‖ ≤ u k := fun k w hw ↦ by
    cases k with
    | zero => simp [u]
    | succ l =>
      have hw_le : ‖w - c‖ ≤ r' := (by simpa [mem_ball, dist_eq_norm] using hw : _ < r').le
      calc ‖((l + 1 : ℕ) : ℂ) * (w - c) ^ l * yc (l + 1) i‖
          = ((l + 1 : ℕ) : ℝ) * ‖w - c‖ ^ l * ‖yc (l + 1) i‖ := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ((l + 1 : ℕ) : ℝ) * r' ^ l * (B * ρ ^ (l + 1)) := by
            have := hB0; gcongr; exact hyc_bound (l + 1) i
        _ = u (l + 1) := by simp only [u, q, Nat.add_sub_cancel, mul_pow, pow_succ']; ring
  have hg0 : Summable fun k : ℕ ↦ (c - c) ^ k * yc k i :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
    (convex_ball c r').isPreconnected hterm_d hterm_b (Metric.mem_ball_self hr'_pos) hg0
    (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  have hz_q : ‖z - c‖ * ρ < 1 := (mul_lt_mul_of_pos_right hr'_gt hρ_pos).trans hq_lt1
  have habs : ∀ (s : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ k, ‖s k‖ ≤ C * ρ ^ k) →
      Summable fun k : ℕ ↦ ‖(z - c) ^ k * s k‖ := fun s C _ hs ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (hs k) (by positivity)).trans_eq (by rw [mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) hz_q).mul_left C)
  have hA_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - c) ^ k * Fc k i l‖ := fun l ↦
    habs _ M hM0 fun k ↦ (hFc k i l).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hε_pos.le) hε_inv k) hM0)
  have hyc_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - c) ^ k * yc k l‖ := fun l ↦
    habs _ B hB0 fun k ↦ hyc_bound k l
  have hshift : (∑' k : ℕ, (k : ℂ) * (z - c) ^ (k - 1) * yc k i) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (z - c) ^ k * yc (k + 1) i := by
    have hsumm : Summable fun k : ℕ ↦ (k : ℂ) * (z - c) ^ (k - 1) * yc k i :=
      Summable.of_norm_bounded hu_summ fun k ↦
        hterm_b k z (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    rw [hsumm.tsum_eq_zero_add]; simp
  have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * (z - c) ^ k * yc (k + 1) i =
      ∑ l : Fin n, ∑ j ∈ Finset.range (k + 1),
        ((z - c) ^ j * Fc j i l) * ((z - c) ^ (k - j) * yc (k - j) l) := fun k ↦ by
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [yc, vecSeriesCoeff, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec,
      dotProduct, smul_eq_mul]
    rw [show ((k + 1 : ℕ) : ℂ) * (z - c) ^ k * (((k + 1 : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l) =
      (z - c) ^ k * ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l by
      field_simp [hk1_ne], Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show (z - c) ^ k = (z - c) ^ j * (z - c) ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring
  have hcauchy : ∀ l : Fin n, (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
      ((z - c) ^ j * Fc j i l) * ((z - c) ^ (k - j) * yc (k - j) l)) =
      A z i l * ∑' k : ℕ, (z - c) ^ k * yc k l := fun l ↦ by
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hA_abs l) (hyc_abs l),
      (hA_hasSum z (Metric.ball_subset_ball hδ_le_ε hz) i l).tsum_eq]
  have hderiv_eq : (∑' k : ℕ, (k : ℂ) * (z - c) ^ (k - 1) * yc k i) =
      (A z *ᵥ fun j ↦ ∑' k : ℕ, (z - c) ^ k * yc k j) i := by
    rw [hshift]; simp_rw [hterm_eq]
    rw [Summable.tsum_finsetSum fun l _ ↦
      (hasSum_sum_range_mul_of_summable_norm (hA_abs l) (hyc_abs l)).summable]
    simp_rw [hcauchy]; simp [Matrix.mulVec, dotProduct]
  rwa [hderiv_eq] at hderiv_tsum

/-- Uniform Cauchy integral coefficient bound on circles from a pointwise norm bound. -/
private lemma norm_cauchyPowerSeries_le_of_sphere_bound {f : ℂ → ℂ} {c : ℂ} {ε M : ℝ}
    (hε : 0 < ε) (hf : ∀ z ∈ sphere c ε, ‖f z‖ ≤ M) (k : ℕ) :
    ‖cauchyPowerSeries f c ε k‖ ≤ M * ε⁻¹ ^ k := by
  have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap c ε θ)‖) ≤ (2 * Real.pi) * M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ ↦ ‖f (circleMap c ε θ)‖) (a := 0) (b := 2 * Real.pi) fun θ _ ↦ by
      simpa only [Real.norm_eq_abs, abs_norm] using hf _ (circleMap_mem_sphere c hε.le θ)
    exact (le_abs_self _).trans (by simpa [abs_of_pos Real.two_pi_pos, mul_comm] using h)
  calc
    ‖cauchyPowerSeries f c ε k‖
        ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap c ε θ)‖) * ε⁻¹ ^ k := by
          simpa only [abs_of_pos hε] using norm_cauchyPowerSeries_le f c ε k
    _ ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * M)) * ε⁻¹ ^ k := by gcongr
    _ = M * ε⁻¹ ^ k := by rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Uniform Cauchy-majorant step size lemma: if `A : ℂ → Matrix (Fin n) (Fin n) ℂ` is entrywise
complex-analytic on `Metric.ball z₀ R` and `r < R`, then there exists a uniform step radius `δ > 0`
with `δ ≤ (R - r) / 2` such that around every base point `c ∈ Metric.closedBall z₀ r` and for every
initial vector `y₀ : Fin n → ℂ`, there exists an entrywise complex-analytic solution `y` of
`y'(z) = A(z) *ᵥ y(z)` on `Metric.ball c δ` satisfying `y c = y₀`. -/
theorem exists_uniform_ball_complex_linear_system {n : ℕ} {z₀ : ℂ} {r R : ℝ}
    (hr : r < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball z₀ R)) :
    ∃ δ > 0, δ ≤ (R - r) / 2 ∧
      ∀ c ∈ closedBall z₀ r, ∀ y₀ : Fin n → ℂ,
        ∃ y : ℂ → Fin n → ℂ, y c = y₀ ∧
          (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball c δ)) ∧
          ∀ z ∈ ball c δ, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  let ε_nn : ℝ≥0 := ⟨(R - r) / 2, by linarith⟩
  let ε : ℝ := ε_nn
  have hε_eq : ε = (R - r) / 2 := rfl
  have hε_pos : 0 < ε := by rw [hε_eq]; linarith
  cases n with
  | zero =>
    exact ⟨ε, hε_pos, hε_eq.le, fun _ _ y₀ ↦
      ⟨fun _ ↦ y₀, rfl, fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i⟩⟩
  | succ m =>
    let N := m + 1
    let K : Set ℂ := closedBall z₀ (r + ε)
    have hK_sub : K ⊆ ball z₀ R := fun z hz ↦ by
      rw [mem_ball]; exact (mem_closedBall.mp hz).trans_lt (by rw [hε_eq]; linarith)
    choose Mij hMij using fun i j : Fin N ↦
      (isCompact_closedBall z₀ (r + ε)).exists_bound_of_continuousOn
        (((hA i j).continuousOn.mono hK_sub).norm)
    let M : ℝ := max 1 (Finset.sup' Finset.univ Finset.univ_nonempty fun ij : Fin N × Fin N ↦
      Mij ij.1 ij.2)
    have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    have hA_bound : ∀ z ∈ K, ∀ i j : Fin N, ‖A z i j‖ ≤ M := fun z hz i j ↦
      (by simpa using hMij i j z hz : ‖A z i j‖ ≤ Mij i j).trans
        ((Finset.le_sup' (fun ij : Fin N × Fin N ↦ Mij ij.1 ij.2)
          (Finset.mem_univ (i, j))).trans (le_max_right _ _))
    let ρ : ℝ := max ε⁻¹ ((N : ℝ) * M)
    have hρ_pos : 0 < ρ := (inv_pos.mpr hε_pos).trans_le (le_max_left _ _)
    let δ : ℝ := min ε (1 / (2 * ρ))
    have hδ_pos : 0 < δ := lt_min hε_pos (by positivity)
    refine ⟨δ, hδ_pos, (min_le_left _ _).trans hε_eq.le, fun c hc y₀ ↦ ?_⟩
    have hc_sub : closedBall c ε ⊆ K := fun z hz ↦ by
      rw [mem_closedBall] at hz hc ⊢
      exact (dist_triangle z c z₀).trans ((add_le_add hz hc).trans_eq (add_comm ε r))
    have hfps : ∀ i j : Fin N, HasFPowerSeriesOnBall (fun z ↦ A z i j)
        (cauchyPowerSeries (fun z ↦ A z i j) c ε) c (ε_nn : ENNReal) := fun i j ↦
      ((hA i j).differentiableOn.mono (hc_sub.trans hK_sub)).hasFPowerSeriesOnBall hε_pos
    let Fc : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k ↦
      Matrix.of fun i j ↦ cauchyPowerSeries (fun z ↦ A z i j) c ε k (fun _ ↦ 1)
    have hA_hasSum : ∀ z ∈ ball c ε, ∀ i j : Fin N,
        HasSum (fun k ↦ (z - c) ^ k * Fc k i j) (A z i j) := fun z hz i j ↦ by
      have heb : z ∈ Metric.eball c (ε_nn : ENNReal) := by
        rw [Metric.mem_eball, edist_dist]
        simpa [ε, ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr
          (mem_ball.mp hz)
      convert (hfps i j).hasSum_sub heb using 1
      ext k
      have h1 : (fun _ : Fin k ↦ z - c) = fun _ : Fin k ↦ (z - c) • (1 : ℂ) := by ext _; simp
      simp [Fc, h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, smul_eq_mul]
    have hFc : ∀ k : ℕ, ∀ i j : Fin N, ‖Fc k i j‖ ≤ M * (ε⁻¹) ^ k := fun k i j ↦ by
      have hle := norm_cauchyPowerSeries_le_of_sphere_bound hε_pos
        (fun z hz ↦ hA_bound z (hc_sub (sphere_subset_closedBall hz)) i j) k
      have h1 := (cauchyPowerSeries (fun z ↦ A z i j) c ε k).le_opNorm (fun _ : Fin k ↦ (1 : ℂ))
      simp only [Finset.prod_const, norm_one, one_pow, mul_one] at h1; exact h1.trans hle
    let B : ℝ := max 1 (Finset.sup' Finset.univ Finset.univ_nonempty fun i : Fin N ↦ ‖y₀ i‖)
    have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    let yc : ℕ → Fin N → ℂ := vecSeriesCoeff Fc y₀
    have hyc_bound : ∀ k : ℕ, ∀ i : Fin N, ‖yc k i‖ ≤ B * ρ ^ k :=
      vecSeriesCoeff_bound hε_pos hM0 hB0 (le_max_left _ _) (le_max_right _ _) (fun i ↦
        (Finset.le_sup' (fun l : Fin N ↦ ‖y₀ l‖) (Finset.mem_univ i)).trans (le_max_right _ _)) hFc
    let y : ℂ → Fin N → ℂ := fun z i ↦ ∑' k : ℕ, (z - c) ^ k * yc k i
    have hy_c : y c = y₀ := by
      ext i; simpa [y, yc, vecSeriesCoeff] using
        (tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk] : (∑' k, (c - c) ^ k * yc k i) = _)
    exact ⟨y, hy_c,
      fun i ↦ analyticOnNhd_tsum_of_geom_bound hB0 hρ_pos hδ_pos (min_le_right _ _)
        (fun k ↦ hyc_bound k i),
      fun z hz i ↦ hasDerivAt_tsum_vecSeriesCoeff hε_pos hM0 hB0 hρ_pos (min_le_left _ _)
        (min_le_right _ _) (le_max_left _ _) hFc hyc_bound hA_hasSum hz i⟩

end UniformStep

/-! ### 2. Global Disk Continuation for First-Order Linear Systems -/

section SystemContinuation

/-- Radial extension helper: given a solution `y` on `ball z₀ r₀` (`0 < r₀`) and uniform local
existence with step `δ > 0` on `ball z₀ r₀`, analytic continuation via the convex midpoint
`(c₁ + c₂) / 2` extends `y` to a solution on `ball z₀ (r₀ + δ / 2)`. -/
private lemma exists_extension_step_complex_linear_system {n : ℕ} {z₀ : ℂ} {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA_cont : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) (ball z₀ r₀))
    (hloc : ∀ c ∈ ball z₀ r₀, ∀ w₀ : Fin n → ℂ,
      ∃ yc : ℂ → Fin n → ℂ, yc c = w₀ ∧
        (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ yc z i) (ball c δ)) ∧
        ∀ z ∈ ball c δ, ∀ i : Fin n, HasDerivAt (fun w ↦ yc w i) ((A z *ᵥ yc z) i) z)
    {y : ℂ → Fin n → ℂ} {y₀ : Fin n → ℂ} (hy₀ : y z₀ = y₀)
    (hy_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ r₀))
    (hy_ode : ∀ z ∈ ball z₀ r₀, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z) :
    ∃ y' : ℂ → Fin n → ℂ, y' z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y' z i) (ball z₀ (r₀ + δ / 2))) ∧
      ∀ z ∈ ball z₀ (r₀ + δ / 2), ∀ i : Fin n,
        HasDerivAt (fun w ↦ y' w i) ((A z *ᵥ y' z) i) z := by
  classical
  have hcover : ∀ z ∈ ball z₀ (r₀ + δ / 2), ∃ c ∈ ball z₀ r₀, z ∈ ball c δ := by
    intro z hz
    by_cases hzin : z ∈ ball z₀ r₀
    · exact ⟨z, hzin, mem_ball_self hδ⟩
    · have hdz_ge : r₀ ≤ dist z z₀ := by simpa [mem_ball] using hzin
      have hdz_lt : dist z z₀ < r₀ + δ / 2 := mem_ball.mp hz
      have hdz_pos : 0 < dist z z₀ := hr₀.trans_le hdz_ge
      let s : ℝ := r₀ - min (r₀ / 2) (δ / 4)
      have hs_pos : 0 < s := by have := min_le_left (r₀ / 2) (δ / 4); dsimp [s]; linarith
      have hs_lt : s < r₀ := by
        have : 0 < min (r₀ / 2) (δ / 4) := lt_min (by positivity) (by positivity)
        dsimp [s]; linarith
      let c : ℂ := z₀ + ((s / dist z z₀ : ℝ) : ℂ) * (z - z₀)
      refine ⟨c, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hs_pos.le hdz_pos.le), div_mul_eq_mul_div,
          ← dist_eq_norm z z₀, mul_div_cancel_right₀ _ hdz_pos.ne']
        exact hs_lt
      · have hzc : z - c = ((1 - s / dist z z₀ : ℝ) : ℂ) * (z - z₀) := by
          dsimp [c]; push_cast; ring
        have hcoeff_nn : 0 ≤ 1 - s / dist z z₀ := by
          rw [sub_nonneg, div_le_one hdz_pos]; exact hs_lt.le.trans hdz_ge
        rw [mem_ball, dist_eq_norm, hzc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hcoeff_nn, ← dist_eq_norm z z₀, sub_mul, one_mul,
          div_mul_cancel₀ _ hdz_pos.ne']
        have hm := min_le_right (r₀ / 2) (δ / 4); dsimp [s] at *; linarith
  choose Yc hYc_init hYc_ana hYc_ode using fun c (hc : c ∈ ball z₀ r₀) ↦ hloc c hc (y c)
  have hYc_eq_y : ∀ (c : ℂ) (hc : c ∈ ball z₀ r₀),
      EqOn (Yc c hc) y (ball z₀ r₀ ∩ ball c δ) := by
    intro c hc
    have hopen : IsOpen (ball z₀ r₀ ∩ ball c δ) := isOpen_ball.inter isOpen_ball
    have hc_in : c ∈ ball z₀ r₀ ∩ ball c δ := ⟨hc, mem_ball_self hδ⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen c hc_in
    have hev : Yc c hc =ᶠ[𝓝 c] y := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self hρ_pos))
      (eqOn_ball_of_complex_linear_system hρ_pos
        (fun i j ↦ (hA_cont i j).mono (hρ_sub.trans inter_subset_left))
        (fun z hz i ↦ hYc_ode c hc z (hρ_sub hz |>.2) i)
        (fun z hz i ↦ hy_ode z (hρ_sub hz |>.1) i) (hYc_init c hc))
    intro z hz; ext i
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hYc_ana c hc i).mono inter_subset_right) ((hy_ana i).mono inter_subset_left)
      ((convex_ball z₀ r₀).inter (convex_ball c δ)).isPreconnected hc_in
      (hev.mono fun _ hw ↦ congr_fun hw i) hz
  have hYc_compat : ∀ (c₁ : ℂ) (hc₁ : c₁ ∈ ball z₀ r₀) (c₂ : ℂ) (hc₂ : c₂ ∈ ball z₀ r₀),
      EqOn (Yc c₁ hc₁) (Yc c₂ hc₂) (ball c₁ δ ∩ ball c₂ δ) := by
    intro c₁ hc₁ c₂ hc₂ z hz
    let m : ℂ := midpoint ℝ c₁ c₂
    have hdist_c₁₂ : dist c₁ c₂ < 2 * δ := (dist_triangle c₁ z c₂).trans_lt
      (by rw [dist_comm c₁ z]; linarith [mem_ball.mp hz.1, mem_ball.mp hz.2])
    have hm_c₁ : m ∈ ball c₁ δ := by
      rw [mem_ball, dist_midpoint_left, Real.norm_of_nonneg (by positivity)]; linarith
    have hm_c₂ : m ∈ ball c₂ δ := by
      rw [mem_ball, dist_midpoint_right, Real.norm_of_nonneg (by positivity)]; linarith
    have hev_m : Yc c₁ hc₁ =ᶠ[𝓝 m] Yc c₂ hc₂ := Filter.eventually_of_mem
      (((isOpen_ball.inter isOpen_ball).inter isOpen_ball).mem_nhds
        ⟨⟨(convex_ball z₀ r₀).midpoint_mem hc₁ hc₂, hm_c₁⟩, hm_c₂⟩)
      fun w hw ↦ (hYc_eq_y c₁ hc₁ ⟨hw.1.1, hw.1.2⟩).trans (hYc_eq_y c₂ hc₂ ⟨hw.1.1, hw.2⟩).symm
    ext i
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hYc_ana c₁ hc₁ i).mono inter_subset_left) ((hYc_ana c₂ hc₂ i).mono inter_subset_right)
      ((convex_ball c₁ δ).inter (convex_ball c₂ δ)).isPreconnected ⟨hm_c₁, hm_c₂⟩
      (hev_m.mono fun _ hw ↦ congr_fun hw i) hz
  choose cz hcz_mem hcz_ball using fun z (hz : z ∈ ball z₀ (r₀ + δ / 2)) ↦ hcover z hz
  let y' : ℂ → Fin n → ℂ := fun z ↦
    if hz : z ∈ ball z₀ (r₀ + δ / 2) then Yc (cz z hz) (hcz_mem z hz) z else y₀
  have hy'_eqOn : ∀ (c : ℂ) (hc : c ∈ ball z₀ r₀),
      EqOn y' (Yc c hc) (ball z₀ (r₀ + δ / 2) ∩ ball c δ) := fun c hc w hw ↦ by
    dsimp [y']; split_ifs with h
    · exact hYc_compat (cz w hw.1) (hcz_mem w hw.1) c hc ⟨hcz_ball w hw.1, hw.2⟩
    · exact absurd hw.1 h
  have hy'_init : y' z₀ = y₀ := by
    rw [hy'_eqOn z₀ (mem_ball_self hr₀) ⟨mem_ball_self (by linarith), mem_ball_self hδ⟩,
      hYc_init z₀ (mem_ball_self hr₀), hy₀]
  have hnb : ∀ z (hz : z ∈ ball z₀ (r₀ + δ / 2)),
      (ball z₀ (r₀ + δ / 2) ∩ ball (cz z hz) δ) ∈ 𝓝 z := fun z hz ↦
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz, hcz_ball z hz⟩
  refine ⟨y', hy'_init, fun i z hz ↦ ?_, fun z hz i ↦ ?_⟩
  · exact (hYc_ana (cz z hz) (hcz_mem z hz) i z (hcz_ball z hz)).congr
      (Filter.eventually_of_mem (hnb z hz) fun w hw ↦
        congr_fun (hy'_eqOn (cz z hz) (hcz_mem z hz) hw).symm i)
  · rw [hy'_eqOn (cz z hz) (hcz_mem z hz) ⟨hz, hcz_ball z hz⟩]
    exact (hYc_ode (cz z hz) (hcz_mem z hz) z (hcz_ball z hz) i).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hnb z hz) fun w hw ↦
        congr_fun (hy'_eqOn (cz z hz) (hcz_mem z hz) hw) i)

/-- Existence of an entrywise complex-analytic solution on every strictly smaller open disk
`Metric.ball z₀ r` (`0 < r < R`) by radial step induction. -/
private lemma exists_analyticOnNhd_subball_complex_linear_system {n : ℕ} {z₀ : ℂ} {r R : ℝ}
    (hr0 : 0 < r) (hrR : r < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball z₀ R))
    (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ r)) ∧
      ∀ z ∈ ball z₀ r, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  obtain ⟨δ, hδ_pos, _, hloc⟩ := exists_uniform_ball_complex_linear_system hrR hA
  have hstep : ∀ k : ℕ, ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ (min r ((k + 1 : ℕ) * (δ / 2))))) ∧
      ∀ z ∈ ball z₀ (min r ((k + 1 : ℕ) * (δ / 2))), ∀ i : Fin n,
        HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
    intro k; induction k with
    | zero =>
      obtain ⟨y, hy₀, hy_ana, hy_ode⟩ := hloc z₀ (mem_closedBall_self hr0.le) y₀
      have hsub : ball z₀ (min r ((1 : ℕ) * (δ / 2))) ⊆ ball z₀ δ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (by norm_num; linarith))
      exact ⟨y, hy₀, fun i ↦ (hy_ana i).mono hsub, fun z hz i ↦ hy_ode z (hsub hz) i⟩
    | succ k ih =>
      obtain ⟨y, hy₀, hy_ana, hy_ode⟩ := ih
      let r₀ : ℝ := min r ((k + 1 : ℕ) * (δ / 2))
      have hr₀_pos : 0 < r₀ := lt_min hr0 (by positivity)
      have hr₀_le : r₀ ≤ r := min_le_left _ _
      obtain ⟨y', hy'₀, hy'_ana, hy'_ode⟩ := exists_extension_step_complex_linear_system hr₀_pos
        hδ_pos
        (fun i j ↦ (hA i j).continuousOn.mono (Metric.ball_subset_ball (hr₀_le.trans hrR.le)))
        (fun c hc w₀ ↦ hloc c (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball hr₀_le hc)) w₀) hy₀ hy_ana hy_ode
      have hle_ext : min r ((k + 1 + 1 : ℕ) * (δ / 2)) ≤ r₀ + δ / 2 := by
        rcases le_or_gt r ((k + 1 : ℕ) * (δ / 2)) with h | h
        · exact (min_le_left _ _).trans (by dsimp [r₀]; rw [min_eq_left h]; linarith)
        · exact (min_le_right _ _).trans
            (by dsimp [r₀]; rw [min_eq_right h.le]; push_cast; linarith)
      have hsub : ball z₀ (min r ((k + 1 + 1 : ℕ) * (δ / 2))) ⊆ ball z₀ (r₀ + δ / 2) :=
        Metric.ball_subset_ball hle_ext
      exact ⟨y', hy'₀, fun i ↦ (hy'_ana i).mono hsub, fun z hz i ↦ hy'_ode z (hsub hz) i⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (r / (δ / 2))
  have hK_le : r ≤ ((K + 1 : ℕ) : ℝ) * (δ / 2) := by
    have h1 : r < (K : ℝ) * (δ / 2) := (div_lt_iff₀ (by positivity)).mp hK
    push_cast; linarith
  obtain ⟨y, hy₀, hy_ana, hy_ode⟩ := hstep K
  rw [min_eq_left hK_le] at hy_ana hy_ode
  exact ⟨y, hy₀, hy_ana, hy_ode⟩

/-- Global disk existence for `n × n` holomorphic linear differential systems: if `0 < R` and
`A : ℂ → Matrix (Fin n) (Fin n) ℂ` is entrywise complex-analytic on the entire open disk
`Metric.ball z₀ R`, then for every initial vector `y₀ : Fin n → ℂ` there exists an entrywise
complex-analytic solution `y` on `Metric.ball z₀ R` satisfying `y z₀ = y₀` and
`y'(z) = A(z) *ᵥ y(z)` at every `z ∈ Metric.ball z₀ R`. -/
theorem exists_analyticOnNhd_ball_complex_linear_system_of_ball {n : ℕ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball z₀ R))
    (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ R)) ∧
      ∀ z ∈ ball z₀ R, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  classical
  choose Yr hYr₀ hYr_ana hYr_ode using
    fun r (hr : r ∈ Ioo 0 R) ↦ exists_analyticOnNhd_subball_complex_linear_system hr.1 hr.2 hA y₀
  let rz : ℂ → ℝ := fun z ↦ (dist z z₀ + R) / 2
  have hrz_mem : ∀ z ∈ ball z₀ R, rz z ∈ Ioo 0 R := fun z hz ↦
    ⟨by dsimp [rz]; linarith [dist_nonneg (x := z) (y := z₀)],
      by dsimp [rz]; linarith [mem_ball.mp hz]⟩
  let y : ℂ → Fin n → ℂ := fun z ↦
    if hz : z ∈ ball z₀ R then Yr (rz z) (hrz_mem z hz) z else y₀
  have hy_eqOn : ∀ (r : ℝ) (hr : r ∈ Ioo 0 R), EqOn y (Yr r hr) (ball z₀ r) := fun r hr w hw ↦ by
    have hwR : w ∈ ball z₀ R := Metric.ball_subset_ball hr.2.le hw
    dsimp [y]; split_ifs
    let m : ℝ := min r (rz w)
    have hwm : w ∈ ball z₀ m := by
      rw [mem_ball, lt_min_iff]; exact ⟨mem_ball.mp hw, by dsimp [rz]; linarith [mem_ball.mp hwR]⟩
    exact eqOn_ball_of_complex_linear_system (lt_min hr.1 (hrz_mem w hwR).1)
      (fun i j ↦ (hA i j).continuousOn.mono
        (Metric.ball_subset_ball ((min_le_left _ _).trans hr.2.le)))
      (fun ζ hζ i ↦ hYr_ode (rz w) (hrz_mem w hwR) ζ
        (Metric.ball_subset_ball (min_le_right _ _) hζ) i)
      (fun ζ hζ i ↦ hYr_ode r hr ζ (Metric.ball_subset_ball (min_le_left _ _) hζ) i)
      ((hYr₀ (rz w) (hrz_mem w hwR)).trans (hYr₀ r hr).symm) hwm
  have hhalf : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hy₀ : y z₀ = y₀ := by
    rw [hy_eqOn (R / 2) hhalf (mem_ball_self hhalf.1), hYr₀ (R / 2) hhalf]
  refine ⟨y, hy₀, fun i z hz ↦ ?_, fun z hz i ↦ ?_⟩
  · have hzr : z ∈ ball z₀ (rz z) := by rw [mem_ball]; dsimp [rz]; linarith [mem_ball.mp hz]
    exact (hYr_ana (rz z) (hrz_mem z hz) i z hzr).congr (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hzr) fun w hw ↦ congr_fun (hy_eqOn (rz z) (hrz_mem z hz) hw).symm i)
  · have hzr : z ∈ ball z₀ (rz z) := by rw [mem_ball]; dsimp [rz]; linarith [mem_ball.mp hz]
    rw [hy_eqOn (rz z) (hrz_mem z hz) hzr]
    exact (hYr_ode (rz z) (hrz_mem z hz) z hzr i).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hzr) fun w hw ↦ congr_fun (hy_eqOn (rz z) (hrz_mem z hz) hw) i)

/-- Global disk existence and uniqueness for `n × n` holomorphic linear differential systems: if
`0 < R` and `A` is entrywise complex-analytic on `Metric.ball z₀ R`, then for every initial vector
`y₀ : Fin n → ℂ` there exists an entrywise complex-analytic solution `y` on `Metric.ball z₀ R` with
`y z₀ = y₀`, and any solution `y'` on `Metric.ball z₀ R` with `y' z₀ = y₀` agrees with `y` on
`Metric.ball z₀ R`. -/
theorem existsUnique_analyticOnNhd_ball_complex_linear_system {n : ℕ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball z₀ R))
    (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ,
      (y z₀ = y₀ ∧
        (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ R)) ∧
        ∀ z ∈ ball z₀ R, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z) ∧
      ∀ y' : ℂ → Fin n → ℂ, y' z₀ = y₀ →
        (∀ z ∈ ball z₀ R, ∀ i : Fin n, HasDerivAt (fun w ↦ y' w i) ((A z *ᵥ y' z) i) z) →
        EqOn y' y (ball z₀ R) := by
  obtain ⟨y, hy₀, hy_ana, hy_ode⟩ :=
    exists_analyticOnNhd_ball_complex_linear_system_of_ball hR hA y₀
  exact ⟨y, ⟨hy₀, hy_ana, hy_ode⟩, fun y' hy'₀ hy'_ode ↦ eqOn_ball_of_complex_linear_system hR
    (fun i j ↦ (hA i j).continuousOn) hy'_ode hy_ode (hy'₀.trans hy₀.symm)⟩

/-- Global entire existence for `n × n` holomorphic linear differential systems: if
`A : ℂ → Matrix (Fin n) (Fin n) ℂ` is entrywise entire (`AnalyticOnNhd ℂ _ univ`), then for any
base point `z₀ : ℂ` and initial vector `y₀ : Fin n → ℂ` there exists an entrywise entire solution
`y` satisfying `y z₀ = y₀` and `y'(z) = A(z) *ᵥ y(z)` everywhere on `ℂ`. -/
theorem exists_analyticOnNhd_univ_complex_linear_system {n : ℕ}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ)
    (z₀ : ℂ) (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) univ) ∧
      ∀ z : ℂ, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  choose Yk hYk₀ hYk_ana hYk_ode using fun k : ℕ ↦
    exists_analyticOnNhd_ball_complex_linear_system_of_ball (R := (k + 1 : ℕ)) (by positivity)
      (fun i j ↦ (hA i j).mono (subset_univ _)) (z₀ := z₀) y₀
  let y : ℂ → Fin n → ℂ := fun z ↦ Yk (Nat.floor (dist z z₀)) z
  have hy_eqOn : ∀ k : ℕ, EqOn y (Yk k) (ball z₀ (k + 1 : ℕ)) := fun k w hw ↦ by
    let m : ℕ := Nat.floor (dist w z₀)
    have hm_mem : w ∈ ball z₀ (m + 1 : ℕ) := by
      rw [mem_ball]; exact_mod_cast Nat.lt_floor_add_one (dist w z₀)
    exact eqOn_ball_of_complex_linear_system (lt_min (by positivity) (by positivity))
      (fun i j ↦ (hA i j).continuousOn.mono (subset_univ _))
      (fun ζ hζ i ↦ hYk_ode m ζ (Metric.ball_subset_ball (min_le_left _ _) hζ) i)
      (fun ζ hζ i ↦ hYk_ode k ζ (Metric.ball_subset_ball (min_le_right _ _) hζ) i)
      ((hYk₀ m).trans (hYk₀ k).symm) (by rw [mem_ball, lt_min_iff]; exact ⟨hm_mem, hw⟩)
  refine ⟨y, by rw [hy_eqOn 0 (mem_ball_self (by positivity)), hYk₀ 0], fun i z _ ↦ ?_,
    fun z i ↦ ?_⟩
  · have hzk : z ∈ ball z₀ ((Nat.floor (dist z z₀) : ℕ) + 1 : ℕ) := by
      rw [mem_ball]; exact_mod_cast Nat.lt_floor_add_one (dist z z₀)
    exact (hYk_ana _ i z hzk).congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzk) fun w hw ↦
      congr_fun (hy_eqOn _ hw).symm i)
  · have hzk : z ∈ ball z₀ ((Nat.floor (dist z z₀) : ℕ) + 1 : ℕ) := by
      rw [mem_ball]; exact_mod_cast Nat.lt_floor_add_one (dist z z₀)
    rw [hy_eqOn _ hzk]
    exact (hYk_ode _ z hzk i).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hzk) fun w hw ↦ congr_fun (hy_eqOn _ hw) i)

/-- Global entire existence and uniqueness on `ℂ` for `n × n` holomorphic linear differential
systems with entrywise entire coefficients. -/
theorem existsUnique_analyticOnNhd_univ_complex_linear_system {n : ℕ}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ)
    (z₀ : ℂ) (y₀ : Fin n → ℂ) :
    ∃! y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) univ) ∧
      ∀ z : ℂ, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  obtain ⟨y, hy₀, hy_ana, hy_ode⟩ := exists_analyticOnNhd_univ_complex_linear_system hA z₀ y₀
  refine ⟨y, ⟨hy₀, hy_ana, hy_ode⟩, fun y' ⟨hy'₀, _, hy'_ode⟩ ↦ ?_⟩
  ext z i
  exact congr_fun (eqOn_ball_of_complex_linear_system (δ := dist z z₀ + 1)
    (by linarith [dist_nonneg (x := z) (y := z₀)])
    (fun l m ↦ (hA l m).continuousOn.mono (subset_univ _))
    (fun w _ ↦ hy'_ode w) (fun w _ ↦ hy_ode w) (hy'₀.trans hy₀.symm)
    (by rw [mem_ball]; linarith)) i

end SystemContinuation

/-! ### 3. Global Disk Continuation for Scalar `n`-th Order Linear ODEs -/

section ScalarContinuation

/-- Entrywise analyticity of the companion matrix from analytic scalar coefficients. -/
private lemma analyticOnNhd_companionMatrix {n : ℕ} {U : Set ℂ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) U) :
    ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ companionMatrix n a z i j) U := fun i j ↦ by
  by_cases hi : i.val + 1 < n
  · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact analyticOnNhd_const
  · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg

/-- Extraction of a scalar `n`-th order ODE solution from a companion-system solution on an open
set `U ⊆ ℂ`. -/
private lemma scalar_ode_of_companion_sol {n : ℕ} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U)
    {a : Fin n → ℂ → ℂ} {y : ℂ → Fin n → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U) {v₀ : Fin n → ℂ}
    (hy₀ : y z₀ = v₀) (hy_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) U)
    (hy_deriv : ∀ z ∈ U, ∀ i : Fin n,
      HasDerivAt (fun w ↦ y w i) ((companionMatrix n a z *ᵥ y z) i) z) :
    AnalyticOnNhd ℂ (fun z ↦ y z ⟨0, hn⟩) U ∧
      (∀ j : Fin n, iteratedDeriv j.val (fun z ↦ y z ⟨0, hn⟩) z₀ = v₀ j) ∧
      ∀ z ∈ U, iteratedDeriv n (fun z ↦ y z ⟨0, hn⟩) z +
        ∑ j : Fin n, a j z * iteratedDeriv j.val (fun z ↦ y z ⟨0, hn⟩) z = 0 := by
  let ψ : ℂ → ℂ := fun z ↦ y z ⟨0, hn⟩
  have hjet : ∀ (k : ℕ) (hk : k < n), ∀ z ∈ U, iteratedDeriv k ψ z = y z ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _ z _; simp [ψ]
    | succ k ih =>
      intro hk z hz; have hk' : k < n := Nat.lt_of_succ_lt hk
      have hev : iteratedDeriv k ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨k, hk'⟩ :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hk' w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨k, hk'⟩).deriv,
        companionMatrix_mulVec_apply_of_lt a z (y z) hk]
  refine ⟨hy_ana ⟨0, hn⟩, fun j ↦ by rw [hjet j.val j.isLt z₀ hz₀, hy₀], fun z hz ↦ ?_⟩
  let m : ℕ := n - 1
  have hm_lt : m < n := Nat.sub_lt hn zero_lt_one
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  have hev : iteratedDeriv m ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨m, hm_lt⟩ :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hjet m hm_lt w hw
  have hnot_lt : ¬ ((⟨m, hm_lt⟩ : Fin n).val + 1 < n) := by simp [hm_succ]
  have hm_eq : iteratedDeriv (m + 1) ψ z = -∑ j : Fin n, a j z * iteratedDeriv j.val ψ z := by
    rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨m, hm_lt⟩).deriv,
      companionMatrix_mulVec_apply_of_not_lt a z (y z) hnot_lt]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j.val j.isLt z hz]
  rw [hm_succ] at hm_eq; rw [hm_eq, neg_add_cancel]

/-- Global disk existence for scalar `n`-th order linear Cauchy problems (`1 ≤ n`): if `0 < R` and
all coefficients `a j : ℂ → ℂ` are complex-analytic on `Metric.ball z₀ R`, then for any initial
jet `v₀ : Fin n → ℂ` there exists a complex-analytic solution `ψ` on `Metric.ball z₀ R` satisfying
`iteratedDeriv j.val ψ z₀ = v₀ j` for all `j : Fin n` and
`iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0` on `Metric.ball z₀ R`. -/
theorem exists_analyticOnNhd_ball_scalar_linear_ode_of_ball {n : ℕ} (hn : 1 ≤ n)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) (ball z₀ R)) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball z₀ R) ∧
      (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
      ∀ z ∈ ball z₀ R,
        iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0 := by
  obtain ⟨y, hy₀, hy_ana, hy_deriv⟩ := exists_analyticOnNhd_ball_complex_linear_system_of_ball
    hR (analyticOnNhd_companionMatrix ha) v₀
  exact ⟨fun z ↦ y z ⟨0, hn⟩, scalar_ode_of_companion_sol hn isOpen_ball
    (mem_ball_self hR) hy₀ hy_ana hy_deriv⟩

/-- Global disk existence and uniqueness for scalar `n`-th order linear Cauchy problems (`1 ≤ n`)
on `Metric.ball z₀ R` (`0 < R`). -/
theorem existsUnique_analyticOnNhd_ball_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) (ball z₀ R)) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ,
      (AnalyticOnNhd ℂ ψ (ball z₀ R) ∧
        (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
        ∀ z ∈ ball z₀ R,
          iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0) ∧
      ∀ ψ' : ℂ → ℂ,
        AnalyticOnNhd ℂ ψ' (ball z₀ R) →
        (∀ j : Fin n, iteratedDeriv j.val ψ' z₀ = v₀ j) →
        (∀ z ∈ ball z₀ R,
          iteratedDeriv n ψ' z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ' z = 0) →
        EqOn ψ' ψ (ball z₀ R) := by
  obtain ⟨ψ, hψ_ana, hψ_init, hψ_ode⟩ :=
    exists_analyticOnNhd_ball_scalar_linear_ode_of_ball hn hR ha v₀
  exact ⟨ψ, ⟨hψ_ana, hψ_init, hψ_ode⟩, fun ψ' hψ'_ana hψ'_init hψ'_ode ↦
    eqOn_ball_of_scalar_linear_ode hR (fun j ↦ (ha j).continuousOn)
      hψ'_ana hψ_ana hψ'_ode hψ_ode fun j ↦ (hψ'_init j).trans (hψ_init j).symm⟩

/-- Global entire existence for scalar `n`-th order linear Cauchy problems (`1 ≤ n`) with entire
coefficients `a j`. -/
theorem exists_analyticOnNhd_univ_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ)
    (z₀ : ℂ) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ univ ∧
      (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
      ∀ z : ℂ, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0 := by
  obtain ⟨y, hy₀, hy_ana, hy_deriv⟩ := exists_analyticOnNhd_univ_complex_linear_system
    (analyticOnNhd_companionMatrix ha) z₀ v₀
  have h := scalar_ode_of_companion_sol hn isOpen_univ (mem_univ z₀) hy₀ hy_ana
    fun z _ ↦ hy_deriv z
  exact ⟨fun z ↦ y z ⟨0, hn⟩, h.1, h.2.1, fun z ↦ h.2.2 z (mem_univ z)⟩

/-- Global entire existence and uniqueness on `ℂ` for scalar `n`-th order linear Cauchy problems
(`1 ≤ n`) with entire coefficients `a j`. -/
theorem existsUnique_analyticOnNhd_univ_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ)
    (z₀ : ℂ) (v₀ : Fin n → ℂ) :
    ∃! ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ univ ∧
      (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
      ∀ z : ℂ, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0 := by
  obtain ⟨ψ, hψ_ana, hψ_init, hψ_ode⟩ :=
    exists_analyticOnNhd_univ_scalar_linear_ode hn ha z₀ v₀
  refine ⟨ψ, ⟨hψ_ana, hψ_init, hψ_ode⟩, fun ψ' ⟨hψ'_ana, hψ'_init, hψ'_ode⟩ ↦ ?_⟩
  ext z
  exact eqOn_ball_of_scalar_linear_ode (δ := dist z z₀ + 1)
    (by linarith [dist_nonneg (x := z) (y := z₀)])
    (fun j ↦ (ha j).continuousOn.mono (subset_univ _)) (hψ'_ana.mono (subset_univ _))
    (hψ_ana.mono (subset_univ _)) (fun w _ ↦ hψ'_ode w) (fun w _ ↦ hψ_ode w)
    (fun j ↦ (hψ'_init j).trans (hψ_init j).symm) (by rw [mem_ball]; linarith)

end ScalarContinuation

/-! ### 4. Concrete Witnesses and Boundary-Singularity Sharpness -/

section Witnesses

/-- Concrete unit-disk witness and boundary-singularity sharpness:
1. On `Metric.ball (0 : ℂ) 1`, the coefficient `a₀(z) = -(1 - z)⁻¹` is complex-analytic and the
   first-order Cauchy problem `ψ'(z) - (1 - z)⁻¹ ψ(z) = 0`, `ψ(0) = 1` admits a unique
   complex-analytic solution on `Metric.ball (0 : ℂ) 1`, explicitly `ψ(z) = (1 - z)⁻¹`.
2. This disk radius is sharp: no continuous function on `Metric.ball (0 : ℂ) 2` can agree with
   `(1 - z)⁻¹` on `Metric.ball (0 : ℂ) 1`, and in particular no complex-analytic function on
   `Metric.ball (0 : ℂ) 2` can solve `φ'(z) - (1 - z)⁻¹ φ(z) = 0` on `Metric.ball (0 : ℂ) 1` with
   `φ(0) = 1`. -/
private theorem inv_one_sub_disk_sharpness_witness :
    (∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) ∧
      ψ 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv ψ z - (1 - z)⁻¹ * ψ z = 0) ∧
      EqOn ψ (fun z ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) ∧
      ∀ ψ' : ℂ → ℂ, AnalyticOnNhd ℂ ψ' (ball (0 : ℂ) 1) → ψ' 0 = 1 →
        (∀ z ∈ ball (0 : ℂ) 1, deriv ψ' z - (1 - z)⁻¹ * ψ' z = 0) →
        EqOn ψ' ψ (ball (0 : ℂ) 1)) ∧
    (¬ ∃ φ : ℂ → ℂ,
      ContinuousOn φ (ball (0 : ℂ) 2) ∧
      EqOn φ (fun z ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1)) ∧
    ¬ ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (ball (0 : ℂ) 2) ∧
      φ 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv φ z - (1 - z)⁻¹ * φ z = 0 := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, (1 - z) ≠ 0 := fun z hz heq ↦ by
    have hlt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    have : z = 1 := (sub_eq_zero.mp heq).symm
    rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt
  let a : Fin 1 → ℂ → ℂ := fun _ z ↦ -(1 - z)⁻¹
  have ha : ∀ j : Fin 1, AnalyticOnNhd ℂ (a j) (ball (0 : ℂ) 1) := fun _ z hz ↦
    ((analyticAt_const.sub analyticAt_id).inv (hne z hz)).neg
  obtain ⟨ψ, ⟨hψ_ana, hψ_init, hψ_ode⟩, hψ_uniq⟩ :=
    existsUnique_analyticOnNhd_ball_scalar_linear_ode (by decide : 1 ≤ 1) zero_lt_one ha ![1]
  have hψ_0 : ψ 0 = 1 := by simpa using hψ_init 0
  have hψ_d : ∀ z ∈ ball (0 : ℂ) 1, deriv ψ z - (1 - z)⁻¹ * ψ z = 0 := fun z hz ↦ by
    have h := hψ_ode z hz; rw [Fin.sum_univ_one] at h
    simpa [a, iteratedDeriv_one, iteratedDeriv_zero, sub_eq_add_neg, neg_mul] using h
  let g : ℂ → ℂ := fun z ↦ (1 - z)⁻¹
  have hg_ode : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 1 g z + ∑ j : Fin 1, a j z * iteratedDeriv j.val g z = 0 := fun z hz ↦ by
    have hd := ((hasDerivAt_id' z).const_sub (1 : ℂ)).inv (hne z hz)
    have hderiv_g : deriv g z = (1 - z)⁻¹ * (1 - z)⁻¹ := by
      change deriv (fun x : ℂ ↦ 1 - x)⁻¹ z = (1 - z)⁻¹ * (1 - z)⁻¹
      rw [hd.deriv]; field_simp [hne z hz]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_one, iteratedDeriv_zero, a, g]
    rw [show deriv (fun z ↦ (1 - z)⁻¹) z = (1 - z)⁻¹ * (1 - z)⁻¹ from hderiv_g]; ring
  have hψ_eq_g : EqOn ψ g (ball (0 : ℂ) 1) :=
    (hψ_uniq g (fun z hz ↦ (analyticAt_const.sub analyticAt_id).inv (hne z hz))
      (fun j ↦ by rw [Subsingleton.elim j 0]; simp [g]) hg_ode).symm
  have hno_cont : ¬ ∃ φ : ℂ → ℂ,
      ContinuousOn φ (ball (0 : ℂ) 2) ∧ EqOn φ g (ball (0 : ℂ) 1) := by
    rintro ⟨φ, hφ_cont, hφ_eq⟩
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
    have hφ_at_1 : ContinuousAt φ 1 := hφ_cont.continuousAt (isOpen_ball.mem_nhds h1)
    let u : ℕ → ℂ := fun k ↦ ((1 - ((k + 2 : ℝ)⁻¹) : ℝ) : ℂ)
    have hu_mem : ∀ k : ℕ, u k ∈ ball (0 : ℂ) 1 := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 2 : ℝ)⁻¹) := by positivity
      have hk_le : ((k + 2 : ℝ)⁻¹) ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hprod_eq : ∀ k : ℕ, (1 - u k) * φ (u k) = 1 := fun k ↦ by
      rw [hφ_eq (hu_mem k)]; simp [g, mul_inv_cancel₀ (hne (u k) (hu_mem k))]
    have hu_tend : Tendsto u atTop (𝓝 (1 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ ↦ (1 - ((k + 2 : ℝ)⁻¹))) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact (Complex.continuous_ofReal.tendsto 1).comp hreal
    have hprod_tend : Tendsto (fun k : ℕ ↦ (1 - u k) * φ (u k)) atTop (𝓝 ((1 - 1) * φ 1)) :=
      (tendsto_const_nhds.sub hu_tend).mul (hφ_at_1.tendsto.comp hu_tend)
    simp only [hprod_eq, sub_self, zero_mul] at hprod_tend
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hprod_tend)
  refine ⟨⟨ψ, hψ_ana, hψ_0, hψ_d, hψ_eq_g, fun ψ' hψ'_ana hψ'0 hψ'_d ↦
    hψ_uniq ψ' hψ'_ana (fun j ↦ by rw [Subsingleton.elim j 0]; simpa using hψ'0) fun z hz ↦ by
      rw [Fin.sum_univ_one]
      simpa [a, iteratedDeriv_one, iteratedDeriv_zero, sub_eq_add_neg, neg_mul] using hψ'_d z hz⟩,
    hno_cont, ?_⟩
  rintro ⟨φ, hφ_ana, hφ0, hφ_d⟩
  refine hno_cont ⟨φ, hφ_ana.continuousOn, fun z hz ↦ ?_⟩
  exact (hψ_uniq φ (hφ_ana.mono (Metric.ball_subset_ball (by norm_num)))
    (fun j ↦ by rw [Subsingleton.elim j 0]; simpa using hφ0) (fun w hw ↦ by
      rw [Fin.sum_univ_one]
      simpa [a, iteratedDeriv_one, iteratedDeriv_zero, sub_eq_add_neg, neg_mul] using hφ_d w hw)
    hz).trans (hψ_eq_g hz)

/-- Global entire Airy fundamental pair: there exist entire functions `ψ₁, ψ₂ : ℂ → ℂ` solving
`ψ''(z) - z * ψ(z) = 0` everywhere on `ℂ` with `ψ₁ 0 = 1`, `deriv ψ₁ 0 = 0`, `ψ₂ 0 = 0`,
`deriv ψ₂ 0 = 1`, constant unit Wronskian `ψ₁(z) ψ₂'(z) - ψ₂(z) ψ₁'(z) = 1` for all `z : ℂ`,
and `ℂ`-linear independence on `ℂ`. -/
theorem exists_airy_entire_fundamental_pair :
    ∃ ψ₁ ψ₂ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ₁ univ ∧ AnalyticOnNhd ℂ ψ₂ univ ∧
      ψ₁ 0 = 1 ∧ deriv ψ₁ 0 = 0 ∧ ψ₂ 0 = 0 ∧ deriv ψ₂ 0 = 1 ∧
      (∀ z : ℂ, iteratedDeriv 2 ψ₁ z - z * ψ₁ z = 0 ∧ iteratedDeriv 2 ψ₂ z - z * ψ₂ z = 0) ∧
      (∀ z : ℂ, ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z = 1) ∧
      ∀ c₁ c₂ : ℂ, (∀ z : ℂ, c₁ * ψ₁ z + c₂ * ψ₂ z = 0) → c₁ = 0 ∧ c₂ = 0 := by
  let a : Fin 2 → ℂ → ℂ := ![fun z ↦ -z, fun _ ↦ 0]
  have ha : ∀ j : Fin 2, AnalyticOnNhd ℂ (a j) univ := fun j ↦ by
    fin_cases j
    · exact analyticOnNhd_id.neg
    · exact analyticOnNhd_const
  obtain ⟨ψ₁, hψ₁_ana, hψ₁_init, hψ₁_ode⟩ :=
    exists_analyticOnNhd_univ_scalar_linear_ode (by decide : 1 ≤ 2) ha 0 ![1, 0]
  obtain ⟨ψ₂, hψ₂_ana, hψ₂_init, hψ₂_ode⟩ :=
    exists_analyticOnNhd_univ_scalar_linear_ode (by decide : 1 ≤ 2) ha 0 ![0, 1]
  have hψ₁_0 : ψ₁ 0 = 1 := by simpa using hψ₁_init 0
  have hψ₁_d0 : deriv ψ₁ 0 = 0 := by simpa using hψ₁_init 1
  have hψ₂_0 : ψ₂ 0 = 0 := by simpa using hψ₂_init 0
  have hψ₂_d0 : deriv ψ₂ 0 = 1 := by simpa using hψ₂_init 1
  have hairy : ∀ ψ : ℂ → ℂ,
      (∀ z : ℂ, iteratedDeriv 2 ψ z + ∑ j : Fin 2, a j z * iteratedDeriv j.val ψ z = 0) →
      ∀ z : ℂ, iteratedDeriv 2 ψ z - z * ψ z = 0 := fun ψ hode z ↦ by
    have h := hode z; rw [Fin.sum_univ_two] at h
    simp only [a, Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, iteratedDeriv_zero, iteratedDeriv_one] at h
    linear_combination h
  have hairy₁ := hairy ψ₁ hψ₁_ode
  have hairy₂ := hairy ψ₂ hψ₂_ode
  have hwronsk : ∀ z : ℂ, ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z = 1 := fun z ↦ by
    have hw := wronskian_eq_const_on_ball_of_second_order_complex_ode (a₀ := fun w ↦ -w)
      (δ := ‖z‖ + 1) (by linarith [norm_nonneg z]) (hψ₁_ana.mono (subset_univ _))
      (hψ₂_ana.mono (subset_univ _)) (fun w _ ↦ by linear_combination hairy₁ w)
      (fun w _ ↦ by linear_combination hairy₂ w) z (by rw [mem_ball, dist_zero_right]; linarith)
    rw [hw, hψ₁_0, hψ₂_d0, hψ₂_0, hψ₁_d0]; ring
  have hlin : ∀ c₁ c₂ : ℂ, (∀ z : ℂ, c₁ * ψ₁ z + c₂ * ψ₂ z = 0) → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have hc₁ : c₁ = 0 := by have h0 := hc 0; rw [hψ₁_0, hψ₂_0] at h0; linear_combination h0
    refine ⟨hc₁, ?_⟩
    have hev : (fun z ↦ c₂ * ψ₂ z) = fun _ ↦ (0 : ℂ) := by
      ext z; have h := hc z; rw [hc₁, zero_mul, zero_add] at h; exact h
    have hd : deriv (fun z ↦ c₂ * ψ₂ z) 0 = 0 := by rw [hev]; simp
    rwa [deriv_const_mul_field, hψ₂_d0, mul_one] at hd
  exact ⟨ψ₁, ψ₂, hψ₁_ana, hψ₂_ana, hψ₁_0, hψ₁_d0, hψ₂_0, hψ₂_d0,
    fun z ↦ ⟨hairy₁ z, hairy₂ z⟩, hwronsk, hlin⟩

end Witnesses

end PaperLib.ODE
