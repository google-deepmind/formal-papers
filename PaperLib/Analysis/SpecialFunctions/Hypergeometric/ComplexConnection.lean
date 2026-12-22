module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Complex-Parameter Connection Formula for Gauss's Hypergeometric Function on `(0, 1)`

Extends `Real.ordinaryHypergeometric_connection_one_sub` to complex parameters `a, b, c : ℂ` and
real arguments `x ∈ (0, 1)` by one-variable analytic continuation in `c`, `a`, and `b` over
countable-complement domains in `ℂ` and boundary-limit passage for positive integer `c`.

## Main declarations

* `Complex.ordinaryHypergeometric_ofReal`: real-to-complex coercion of `₂F₁`.
* `Complex.analyticOnNhd_ordinaryHypergeometric_param`: parametric holomorphy of `₂F₁`.
* `Complex.ordinaryHypergeometric_connection_one_sub`: Gauss's two-branch hypergeometric
  connection formula on `(0, 1)` for all `a, b, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`) and
  `c - a - b ∉ ℤ`.

## References

* Peter Collas, David Klein, *Exact Solutions for Compactly Supported Parabolic and Landau
  Quantum Barriers*, arXiv:2601.06369 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace Complex

section CoercionAndBounds

/-- Real-to-complex coercion of `ordinaryHypergeometric`. -/
theorem ordinaryHypergeometric_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpoch : ∀ (m : ℕ) (r : ℝ),
      Complex.ofReal ((ascPochhammer ℝ m).eval r) = (ascPochhammer ℂ m).eval (r : ℂ) := by
    intro m r
    induction m with
    | zero => simp
    | succ m ihm => simp [ascPochhammer_succ_eval, ihm]
  simp only [smul_eq_mul]
  push_cast
  rw [hpoch n a, hpoch n b, hpoch n c]

private lemma tendsto_ascPochhammer_eval (n : ℕ) {u : ℕ → ℂ} {a : ℂ}
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun k ↦ (ascPochhammer ℂ n).eval (u k)) atTop (𝓝 ((ascPochhammer ℂ n).eval a)) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [ascPochhammer_succ_eval] using ih.mul (hu.add tendsto_const_nhds)

private lemma norm_ascPochhammer_le_of_norm_le {N : ℕ} (hN : (1 : ℝ) < N) {y : ℂ} (hy : ‖y‖ ≤ N)
    {M n : ℕ} (hn : n ≤ M) :
    ‖(ascPochhammer ℂ n).eval y‖ ≤ (ascPochhammer ℝ M).eval (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : ∀ m : ℕ, ‖(ascPochhammer ℂ m).eval y‖ ≤ (ascPochhammer ℝ m).eval (N : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
      refine mul_le_mul ih ?_ (norm_nonneg _) (ascPochhammer_pos m (N : ℝ) hN0).le
      calc ‖y + (m : ℂ)‖ ≤ ‖y‖ + ‖(m : ℂ)‖ := norm_add_le y (m : ℂ)
        _ = ‖y‖ + (m : ℝ) := by rw [norm_natCast]
        _ ≤ (N : ℝ) + m := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (h1 n).trans ?_
  induction d with
  | zero => simp
  | succ d ihd =>
    rw [← add_assoc, ascPochhammer_succ_eval]
    calc (ascPochhammer ℝ n).eval (N : ℝ)
        ≤ (ascPochhammer ℝ (n + d)).eval (N : ℝ) * 1 := by
          rw [mul_one]; exact ihd (Nat.le_add_right n d)
      _ ≤ (ascPochhammer ℝ (n + d)).eval (N : ℝ) * ((N : ℝ) + ↑(n + d)) :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (n + d)])
            (ascPochhammer_pos (n + d) (N : ℝ) hN0).le

private lemma quad_ratio_step {r N n : ℝ} (hr1 : r < 1) (hN : 1 ≤ N)
    (h1 : 4 * N ^ 2 < (1 - r) * n) (h2 : 2 * N < n) :
    r * ((n + N) * (n + N)) ≤ (n + 1) * (n - N) := by
  have h3 : r * N ^ 2 ≤ N ^ 2 := by nlinarith
  have h4 : (2 * r + 1) * N * n ≤ 3 * N * n := by nlinarith
  have h5 : 4 * N ^ 2 * n ≤ (1 - r) * n ^ 2 := by nlinarith
  have h6 : 4 * N * n ≤ 4 * N ^ 2 * n := by nlinarith
  nlinarith

private lemma norm_hgCoeff_bound_of_ball {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {u₀ v₀ w₀ : ℂ},
      ‖u₀ - a‖ < η → ‖v₀ - b‖ < η → ‖w₀ - c‖ < η →
        ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C * (r⁻¹) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (‖a‖ + 1) (max (‖b‖ + 1) (‖c‖ + 1)))
  have hNa : ‖a‖ + 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNb : ‖b‖ + 1 < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hNc : ‖c‖ + 1 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (by linarith [norm_nonneg a]) hNa
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * (N : ℝ)) (4 * ((N : ℝ) ^ 2) / (1 - r)))
  have hM_2N : 2 * (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM_quad : 4 * ((N : ℝ) ^ 2) / (1 - r) < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM_pos : 0 < M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j < M, δ ≤ ‖c + j‖ := by
    obtain ⟨j, _, hmin⟩ := exists_min_image (range M) (fun n ↦ ‖c + n‖)
      (nonempty_range_iff.mpr hM_pos.ne')
    exact ⟨‖c + j‖, norm_pos_iff.mpr (hc j), fun n hn ↦ hmin n (mem_range.mpr hn)⟩
  set η : ℝ := min (1 / 2) (δ / 2)
  have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) one_pos
  have hpoch_pos : 0 < (ascPochhammer ℝ M).eval (N : ℝ) :=
    ascPochhammer_pos M (N : ℝ) (by linarith)
  set C : ℝ := ((ascPochhammer ℝ M).eval (N : ℝ) ^ 2) / ((min (δ / 2) 1) ^ M)
  refine ⟨η, C, lt_min (by norm_num) (half_pos hδ_pos), by positivity, ?_⟩
  intro u₀ v₀ w₀ hu₀ hv₀ hw₀
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ δ / 2 := min_le_right _ _
  have hu_le : ‖u₀‖ ≤ N := by
    have htri := norm_add_le (u₀ - a) a
    rw [sub_add_cancel] at htri
    linarith
  have hv_le : ‖v₀‖ ≤ N := by
    have htri := norm_add_le (v₀ - b) b
    rw [sub_add_cancel] at htri
    linarith
  have hw_le : ‖w₀‖ ≤ N := by
    have htri := norm_add_le (w₀ - c) c
    rw [sub_add_cancel] at htri
    linarith
  have hlow_j : ∀ j < M, min (δ / 2) 1 ≤ ‖w₀ + j‖ := fun j hj ↦ by
    have h1 := hδ j hj
    have htri := norm_add_le (w₀ + (j : ℂ)) (c - w₀)
    have hadd : w₀ + (j : ℂ) + (c - w₀) = c + (j : ℂ) := by ring
    rw [hadd, norm_sub_rev] at htri
    exact (min_le_left _ _).trans (by linarith)
  have hhigh_j : ∀ j : ℕ, M ≤ j → (j : ℝ) - N ≤ ‖w₀ + j‖ := fun j _ ↦ by
    have htri := norm_add_le (w₀ + (j : ℂ)) (-w₀)
    rw [add_neg_cancel_comm, norm_natCast, norm_neg] at htri
    linarith
  have hle_M : ∀ n ≤ M, ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C * (r⁻¹) ^ n := by
    intro n hn
    have hden_c : (min (δ / 2) 1) ^ M ≤ ‖(ascPochhammer ℂ n).eval w₀‖ := by
      have h1 : ∀ m ≤ M, (min (δ / 2) 1) ^ m ≤ ‖(ascPochhammer ℂ m).eval w₀‖ := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ascPochhammer_succ_eval, norm_mul]
          exact mul_le_mul (ih (by omega)) (hlow_j m (by omega)) hmin_pos.le (norm_nonneg _)
      exact (pow_le_pow_of_le_one hmin_pos.le (min_le_right _ _) hn).trans (h1 n hn)
    have hbase : ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C := by
      simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv]
      have h1 : ‖(n ! : ℂ)‖⁻¹ ≤ 1 := by
        rw [norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
      have h3 := mul_le_mul h1 (norm_ascPochhammer_le_of_norm_le hN1 hu_le hn)
        (norm_nonneg _) zero_le_one
      have h4 := mul_le_mul h3 (norm_ascPochhammer_le_of_norm_le hN1 hv_le hn)
        (norm_nonneg _) (by positivity)
      exact (mul_le_mul h4 (inv_anti₀ (pow_pos hmin_pos M) hden_c)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq (by dsimp only [C]; ring)
    exact hbase.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ((one_le_inv₀ hr0).mpr hr1.le)))
  intro n
  by_cases hn : n ≤ M
  · exact hle_M n hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    clear hn; induction d with
    | zero => simpa using hle_M M le_rfl
    | succ d ih =>
      have hmn : M ≤ M + d := by omega
      have hmnR : (M : ℝ) ≤ (M + d : ℕ) := by exact_mod_cast hmn
      have hw_pos : (0 : ℝ) < ((M + d : ℕ) : ℝ) - N := by linarith
      have hwn_ne : w₀ + ((M + d : ℕ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (hw_pos.trans_le (hhigh_j (M + d) hmn))
      have hrec : ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + (d + 1))‖ =
          ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + d)‖ *
            (‖u₀ + ((M + d : ℕ) : ℂ)‖ * ‖v₀ + ((M + d : ℕ) : ℂ)‖ /
              ((((M + d : ℕ) : ℝ) + 1) * ‖w₀ + ((M + d : ℕ) : ℂ)‖)) := by
        rw [show M + (d + 1) = (M + d) + 1 by omega]
        simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, ascPochhammer_succ_eval,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, norm_mul, norm_inv]
        have hmd1 : ‖(M : ℂ) + d + 1‖ = (M : ℝ) + d + 1 := by
          rw [← Nat.cast_add, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, norm_natCast]
          push_cast; ring
        rw [hmd1]
        have hwn' : w₀ + ((M : ℂ) + d) ≠ 0 := by push_cast at hwn_ne; exact hwn_ne
        field_simp [Nat.cast_ne_zero.mpr (M + d).factorial_ne_zero, norm_ne_zero_iff.mpr hwn']
      have hratio : ‖u₀ + ((M + d : ℕ) : ℂ)‖ * ‖v₀ + ((M + d : ℕ) : ℂ)‖ /
          ((((M + d : ℕ) : ℝ) + 1) * ‖w₀ + ((M + d : ℕ) : ℂ)‖) ≤ r⁻¹ := by
        have hm_norm : ‖((M + d : ℕ) : ℂ)‖ = ((M + d : ℕ) : ℝ) := norm_natCast _
        have ha_bd : ‖u₀ + ((M + d : ℕ) : ℂ)‖ ≤ ((M + d : ℕ) : ℝ) + N := by
          linarith [norm_add_le u₀ ((M + d : ℕ) : ℂ)]
        have hb_bd : ‖v₀ + ((M + d : ℕ) : ℂ)‖ ≤ ((M + d : ℕ) : ℝ) + N := by
          linarith [norm_add_le v₀ ((M + d : ℕ) : ℂ)]
        have hnum := mul_le_mul ha_bd hb_bd (norm_nonneg _) (by positivity)
        have hden := mul_le_mul_of_nonneg_left (hhigh_j (M + d) hmn)
          (by positivity : (0 : ℝ) ≤ ((M + d : ℕ) : ℝ) + 1)
        have hden_pos : (0 : ℝ) < (((M + d : ℕ) : ℝ) + 1) * ‖w₀ + ((M + d : ℕ) : ℂ)‖ :=
          mul_pos (by positivity) (hw_pos.trans_le (hhigh_j (M + d) hmn))
        have h1 : 4 * (N : ℝ) ^ 2 < (1 - r) * ((M + d : ℕ) : ℝ) :=
          ((div_lt_iff₀ (sub_pos.mpr hr1)).mp hM_quad).trans_le
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmnR (sub_pos.mpr hr1).le)
        have hstep := quad_ratio_step hr1 hN1.le h1 (hM_2N.trans_le hmnR)
        rw [div_le_iff₀ hden_pos, mul_comm (r⁻¹), ← div_eq_mul_inv, le_div_iff₀ hr0, mul_comm _ r]
        exact ((mul_le_mul_of_nonneg_left hnum hr0.le).trans hstep).trans hden
      rw [hrec, show M + (d + 1) = (M + d) + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hratio (by positivity) (by positivity)

private lemma tendsto_ordinaryHypergeometric_param {a b c x : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : ‖x‖ < 1) {u v w : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (hw : Tendsto w atTop (𝓝 c)) :
    Tendsto (fun k ↦ ordinaryHypergeometric (u k) (v k) (w k) x) atTop
      (𝓝 (ordinaryHypergeometric a b c x)) := by
  set r : ℝ := (‖x‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg x]
  have hx_lt_r : ‖x‖ < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨η, C, hη_pos, _, hcoeff⟩ := norm_hgCoeff_bound_of_ball (a := a) (b := b) hc hr0 hr1
  have hbound_sum : Summable (fun n : ℕ ↦ C * (‖x‖ / r) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hr0.le)
      ((div_lt_one hr0).mpr hx_lt_r)).mul_left C
  have htsum : Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient (u k) (v k) (w k) n * x ^ n)
      atTop (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * x ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hpc_ne : (ascPochhammer ℂ n).eval c ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact hc j (by linear_combination hj)
      exact ((((tendsto_ascPochhammer_eval n hu).const_mul ((n ! : ℂ)⁻¹)).mul
        (tendsto_ascPochhammer_eval n hv)).mul
          ((tendsto_ascPochhammer_eval n hw).inv₀ hpc_ne)).mul_const (x ^ n)
    · have hev : ∀ {f : ℕ → ℂ} {l : ℂ}, Tendsto f atTop (𝓝 l) →
          ∀ᶠ k in atTop, ‖f k - l‖ < η := fun hf ↦ by
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf η hη_pos
        exact eventually_atTop.mpr ⟨K, fun k hk ↦ by simpa [Complex.dist_eq] using hK k hk⟩
      filter_upwards [hev hu, hev hv, hev hw] with k huk hvk hwk n
      rw [norm_mul, norm_pow]
      calc ‖ordinaryHypergeometricCoefficient (u k) (v k) (w k) n‖ * ‖x‖ ^ n
          ≤ (C * (r⁻¹) ^ n) * ‖x‖ ^ n :=
            mul_le_mul_of_nonneg_right (hcoeff huk hvk hwk n) (pow_nonneg (norm_nonneg x) n)
        _ = C * (‖x‖ / r) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_comm (‖x‖ ^ n)]; ring
  rw [← (hasSum_ordinaryHypergeometric a b c hx).tsum_eq]
  exact htsum.congr fun k ↦ (hasSum_ordinaryHypergeometric (u k) (v k) (w k) hx).tsum_eq

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ n).eval z) := by
  induction n with
  | zero => simp only [ascPochhammer_zero, eval_one]; exact differentiable_const 1
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    exact ih.mul (differentiable_id.add_const _)

/-- Parametric holomorphy of `₂F₁(a(w), b(w); c(w); x)` on any open set `U ⊆ ℂ` avoiding the
lower-parameter poles `c(w) + n = 0` (`n : ℕ`), when `a, b, c : ℂ → ℂ` are holomorphic on `U`
and `‖x‖ < 1`. -/
theorem analyticOnNhd_ordinaryHypergeometric_param {a b c : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, ∀ n : ℕ, c w + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ordinaryHypergeometric (a w) (b w) (c w) x) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  intro z₀ hz₀
  set r : ℝ := (‖x‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg x]
  have hx_lt_r : ‖x‖ < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨η, C, hη_pos, _, hcoeff⟩ :=
    norm_hgCoeff_bound_of_ball (a := a z₀) (b := b z₀) (hc_ne z₀ hz₀) hr0 hr1
  have hcont_a : ContinuousWithinAt a U z₀ := (ha z₀ hz₀).continuousWithinAt
  have hcont_b : ContinuousWithinAt b U z₀ := (hb z₀ hz₀).continuousWithinAt
  have hcont_c : ContinuousWithinAt c U z₀ := (hc z₀ hz₀).continuousWithinAt
  have hnhds : ∀ᶠ w in 𝓝 z₀,
      w ∈ U ∧ ‖a w - a z₀‖ < η ∧ ‖b w - b z₀‖ < η ∧ ‖c w - c z₀‖ < η := by
    have hU_mem : ∀ᶠ w in 𝓝 z₀, w ∈ U := hU.mem_nhds hz₀
    refine hU_mem.and ?_
    have hU_nhds : 𝓝[U] z₀ = 𝓝 z₀ := nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz₀)
    rw [← hU_nhds]
    exact (((Metric.tendsto_nhds.mp hcont_a η hη_pos).and
      (Metric.tendsto_nhds.mp hcont_b η hη_pos)).and
      (Metric.tendsto_nhds.mp hcont_c η hη_pos)).mono fun _ h ↦
        ⟨by simpa [Complex.dist_eq] using h.1.1, by simpa [Complex.dist_eq] using h.1.2,
          by simpa [Complex.dist_eq] using h.2⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  let V : Set ℂ := Metric.ball z₀ δ
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hVU : V ⊆ U := fun w hw ↦ (hδ hw).1
  let term : ℕ → ℂ → ℂ := fun n w ↦ ordinaryHypergeometricCoefficient (a w) (b w) (c w) n * x ^ n
  have hbound : ∀ n : ℕ, ∀ w ∈ V, ‖term n w‖ ≤ C * (‖x‖ / r) ^ n := fun n w hw ↦ by
    have hw' := hδ hw
    rw [norm_mul, norm_pow]
    calc ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) n‖ * ‖x‖ ^ n
        ≤ (C * (r⁻¹) ^ n) * ‖x‖ ^ n :=
          mul_le_mul_of_nonneg_right (hcoeff hw'.2.1 hw'.2.2.1 hw'.2.2.2 n)
            (pow_nonneg (norm_nonneg x) n)
      _ = C * (‖x‖ / r) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_comm (‖x‖ ^ n)]; ring
  have hsum_bound : Summable (fun n : ℕ ↦ C * (‖x‖ / r) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hr0.le)
      ((div_lt_one hr0).mpr hx_lt_r)).mul_left C
  have hunif : TendstoUniformlyOn (fun s : Finset ℕ ↦ fun w ↦ ∑ n ∈ s, term n w)
      (fun w ↦ ∑' n : ℕ, term n w) atTop V :=
    tendstoUniformlyOn_tsum hsum_bound hbound
  have hdiff_fin : ∀ s : Finset ℕ, DifferentiableOn ℂ (fun w ↦ ∑ n ∈ s, term n w) V := by
    intro s
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    have haV : DifferentiableOn ℂ a V := ha.mono hVU
    have hbV : DifferentiableOn ℂ b V := hb.mono hVU
    have hcV : DifferentiableOn ℂ c V := hc.mono hVU
    have hpa : DifferentiableOn ℂ (fun w ↦ (ascPochhammer ℂ n).eval (a w)) V :=
      (differentiable_ascPochhammer_eval n).comp_differentiableOn haV
    have hpb : DifferentiableOn ℂ (fun w ↦ (ascPochhammer ℂ n).eval (b w)) V :=
      (differentiable_ascPochhammer_eval n).comp_differentiableOn hbV
    have hpc : DifferentiableOn ℂ (fun w ↦ (ascPochhammer ℂ n).eval (c w)) V :=
      (differentiable_ascPochhammer_eval n).comp_differentiableOn hcV
    have hpc_ne : ∀ w ∈ V, (ascPochhammer ℂ n).eval (c w) ≠ 0 := fun w hw ↦ by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hc_ne w (hVU hw) j (by linear_combination hj)
    have hterm_eq : term n = fun w ↦
        (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval (a w) * (ascPochhammer ℂ n).eval (b w) *
          ((ascPochhammer ℂ n).eval (c w))⁻¹ * x ^ n := rfl
    rw [hterm_eq]
    exact ((((differentiableOn_const _).mul hpa).mul hpb).mul (hpc.inv hpc_ne)).mul
      (differentiableOn_const _)
  have hdiff_lim : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, term n w) V :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hdiff_fin) hV_open
  have hlim_eq : Set.EqOn (fun w ↦ ∑' n : ℕ, term n w)
      (fun w ↦ ordinaryHypergeometric (a w) (b w) (c w) x) V := fun w _ ↦
    (hasSum_ordinaryHypergeometric (a w) (b w) (c w) hx).tsum_eq
  exact ((hdiff_lim.congr fun w hw ↦ (hlim_eq hw).symm) z₀
    (Metric.mem_ball_self hδ_pos)).differentiableAt
    (hV_open.mem_nhds (Metric.mem_ball_self hδ_pos)) |>.differentiableWithinAt

end CoercionAndBounds

section ConnectionAnalyticContinuation

private def connRHS (a b c : ℂ) (x : ℝ) : ℂ :=
  (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) *
    ordinaryHypergeometric a b (a + b - c + 1) (1 - (x : ℂ)) +
  (((1 - x : ℝ) : ℂ) ^ (c - a - b)) *
    (Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b)) *
    ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - (x : ℂ))

private lemma connRHS_ofReal (a b c x : ℝ) (hx : x < 1) :
    connRHS (a : ℂ) (b : ℂ) (c : ℂ) x =
      (((Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
          ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
        (1 - x) ^ (c - a - b) *
          (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
          ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x) : ℝ) : ℂ) := by
  have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx).le
  have hpow : (((1 - x : ℝ) : ℂ) ^ ((c : ℂ) - a - b)) = (((1 - x) ^ (c - a - b) : ℝ) : ℂ) := by
    rw [← ofReal_sub, ← ofReal_sub, ofReal_cpow h1x]
  simp only [connRHS, ← ofReal_one, ← ofReal_sub, ← ofReal_add, Gamma_ofReal,
    ordinaryHypergeometric_ofReal]
  simp only [← ofReal_sub] at hpow
  rw [hpow]
  push_cast; rfl

private lemma isClosed_range_add_intCast (w : ℂ) :
    IsClosed (Set.range (fun k : ℤ ↦ w + (k : ℂ))) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hre_dist : ∀ k : ℤ, ‖z - (w + (k : ℂ))‖ ≥ |z.re - w.re - k| := fun k ↦ by
    have h := Complex.abs_re_le_norm (z - (w + (k : ℂ)))
    simpa [sub_re, add_re, intCast_re, sub_sub] using h
  let m : ℤ := ⌊z.re - w.re⌋
  have h0 : z ≠ w + (m : ℂ) := fun h ↦ hz ⟨m, h.symm⟩
  have h1 : z ≠ w + ((m + 1 : ℤ) : ℂ) := fun h ↦ hz ⟨m + 1, h.symm⟩
  have hδ_le0 : min ‖z - (w + (m : ℂ))‖ ‖z - (w + ((m + 1 : ℤ) : ℂ))‖ ≤ ‖z - (w + (m : ℂ))‖ :=
    min_le_left _ _
  have hδ_le1 : min ‖z - (w + (m : ℂ))‖ ‖z - (w + ((m + 1 : ℤ) : ℂ))‖ ≤
      ‖z - (w + ((m + 1 : ℤ) : ℂ))‖ := min_le_right _ _
  set δ : ℝ := min ‖z - (w + (m : ℂ))‖ ‖z - (w + ((m + 1 : ℤ) : ℂ))‖
  have hδ : 0 < δ := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr h0))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
  refine ⟨Metric.ball z (min δ 1 / 2), fun u hu ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  rintro ⟨k, rfl⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hu
  have hle : ‖z - (w + (k : ℂ))‖ < min δ 1 / 2 := by simpa [norm_sub_rev] using hu
  have hre_lt : |z.re - w.re - k| < 1 / 2 :=
    (hre_dist k).trans_lt (hle.trans_le (by linarith [min_le_right δ 1]))
  have hm_le : (m : ℝ) ≤ z.re - w.re := Int.floor_le _
  have hm_lt : z.re - w.re < (m : ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt k m with hkm | hmk
  · rcases eq_or_lt_of_le hkm with rfl | hlt
    · linarith [min_le_left δ 1]
    · have hk1 : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [(abs_lt.mp hre_lt).2]
  · have hmk1 : m + 1 ≤ k := Int.add_one_le_of_lt hmk
    rcases eq_or_lt_of_le hmk1 with rfl | hlt
    · linarith [min_le_left δ 1]
    · have hk2 : (m : ℝ) + 2 ≤ (k : ℝ) := by
        have h' : ((m + 1 + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Int.add_one_le_of_lt hlt
        push_cast at h'; linarith
      linarith [(abs_lt.mp hre_lt).1]

private lemma isClosed_range_sub_intCast (w : ℂ) :
    IsClosed (Set.range (fun k : ℤ ↦ w - (k : ℂ))) := by
  have heq : Set.range (fun k : ℤ ↦ w - (k : ℂ)) = Set.range (fun k : ℤ ↦ w + (k : ℂ)) := by
    ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by simpa [sub_eq_add_neg] using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨-k, by simpa [sub_eq_add_neg] using hk⟩⟩
  rw [heq]
  exact isClosed_range_add_intCast w

private lemma analyticAt_Gamma_of_not_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    AnalyticAt ℂ Gamma z := by
  have h0 : IsClosed (Set.range (Int.cast : ℤ → ℂ)) := by
    simpa using isClosed_range_add_intCast 0
  have hdiff : DifferentiableOn ℂ Gamma (Set.range (Int.cast : ℤ → ℂ))ᶜ := fun w hw ↦
    (differentiableAt_Gamma w fun m hm ↦
      hw ⟨-(m : ℤ), by simpa using hm.symm⟩).differentiableWithinAt
  exact (hdiff.analyticOnNhd h0.isOpen_compl) z fun ⟨k, hk⟩ ↦ hz k hk.symm

private lemma one_sub_norm_lt_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(1 - x : ℂ)‖ < 1 := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
  linarith [hx.1]

private lemma analyticOnNhd_connRHS_c (a b : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let U : Set ℂ := (Set.range (Int.cast : ℤ → ℂ) ∪ Set.range (fun k : ℤ ↦ a + b + k))ᶜ
    AnalyticOnNhd ℂ (fun c : ℂ ↦ connRHS a b c x) U := by
  intro U c hcU
  have hc_int : ∀ k : ℤ, c ≠ k := fun k hk ↦ hcU (Or.inl ⟨k, hk.symm⟩)
  have hcab_int : ∀ k : ℤ, c - a - b ≠ k := fun k hk ↦
    hcU (Or.inr ⟨k, by dsimp only; rw [← hk]; ring⟩)
  have h0 : IsClosed (Set.range (Int.cast : ℤ → ℂ)) := by
    simpa using isClosed_range_add_intCast 0
  have hU_open : IsOpen U :=
    (h0.union (isClosed_range_add_intCast (a + b))).isOpen_compl
  have h1x : ‖(1 - x : ℂ)‖ < 1 := one_sub_norm_lt_one hx
  have hg1 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric a b (a + b - w + 1) (1 - (x : ℂ))) c := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const a)
      (differentiableOn_const b) (((differentiableOn_const (a + b)).sub differentiableOn_id).add
        (differentiableOn_const 1)) (fun w hw n hn ↦ ?_) h1x c hcU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw (Or.inr ⟨(n : ℤ) + 1, by
      dsimp only; push_cast; rw [← add_zero w, ← hn]; ring⟩)
  have hg2 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric (w - a) (w - b) (w - a - b + 1) (1 - (x : ℂ))) c := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open
      (differentiableOn_id.sub (differentiableOn_const a))
      (differentiableOn_id.sub (differentiableOn_const b))
      (((differentiableOn_id.sub (differentiableOn_const a)).sub
        (differentiableOn_const b)).add (differentiableOn_const 1))
      (fun w hw n hn ↦ ?_) h1x c hcU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw (Or.inr ⟨-((n : ℤ) + 1), by
      dsimp only; push_cast; rw [← sub_zero w, ← hn]; ring⟩)
  have hGc : AnalyticAt ℂ Gamma c := analyticAt_Gamma_of_not_int hc_int
  have hGcab : AnalyticAt ℂ (fun w ↦ Gamma (w - a - b)) c :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ w - a - b) (analyticAt_Gamma_of_not_int hcab_int)
      ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)
  have hGabc : AnalyticAt ℂ (fun w ↦ Gamma (a + b - w)) c :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ a + b - w)
      (analyticAt_Gamma_of_not_int fun k hk ↦ hcab_int (-k) (by push_cast; rw [← hk]; ring))
      (analyticAt_const.sub analyticAt_id)
  have hinvG : ∀ f : ℂ → ℂ, AnalyticAt ℂ f c → AnalyticAt ℂ (fun w ↦ (Gamma (f w))⁻¹) c :=
    fun f hf ↦ (differentiable_one_div_Gamma.analyticAt _).comp hf
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (w - a - b)) c := by
    have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
    have heq : (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (w - a - b)) =
        fun w ↦ exp (log ((1 - x : ℝ) : ℂ) * (w - a - b)) :=
      funext fun w ↦ cpow_def_of_ne_zero h1x_ne (w - a - b)
    rw [heq]
    exact (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)).cexp
  have hconn : (fun w : ℂ ↦ connRHS a b w x) = fun w ↦
      (Gamma w * Gamma (w - a - b) * ((Gamma (w - a))⁻¹ * (Gamma (w - b))⁻¹)) *
        ordinaryHypergeometric a b (a + b - w + 1) (1 - (x : ℂ)) +
      ((1 - x : ℝ) : ℂ) ^ (w - a - b) *
        (Gamma w * Gamma (a + b - w) * ((Gamma a)⁻¹ * (Gamma b)⁻¹)) *
        ordinaryHypergeometric (w - a) (w - b) (w - a - b + 1) (1 - (x : ℂ)) := by
    ext w; simp only [connRHS, div_eq_mul_inv]; ring
  rw [hconn]
  exact (((hGc.mul hGcab).mul ((hinvG _ (analyticAt_id.sub analyticAt_const)).mul
      (hinvG _ (analyticAt_id.sub analyticAt_const)))).mul hg1).add
    ((hpow.mul ((hGc.mul hGabc).mul analyticAt_const)).mul hg2)

private lemma exists_real_not_mem_countable (S : Set ℂ) (hS : S.Countable) :
    ∃ r : ℝ, (r : ℂ) ∉ S := by
  have hpre : ((fun r : ℝ ↦ (r : ℂ)) ⁻¹' S).Countable :=
    hS.preimage ofReal_injective
  have huniv : ¬ (Set.univ : Set ℝ).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_real, not_le]
    exact Cardinal.aleph0_lt_continuum
  by_contra h; push Not at h
  exact huniv (hpre.mono fun r _ ↦ h r)

private lemma frequently_ofReal_mem {U : Set ℂ} (hU : IsOpen U) {c₀ : ℝ} (hc₀ : (c₀ : ℂ) ∈ U)
    {P : ℂ → Prop} (hP : ∀ c : ℝ, (c : ℂ) ∈ U → P (c : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (c₀ : ℂ), P z := by
  rw [Filter.frequently_iff]
  intro s hs
  rw [mem_nhdsWithin] at hs
  obtain ⟨t, ht_open, htc₀, hts⟩ := hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hU.inter ht_open) (c₀ : ℂ) ⟨hc₀, htc₀⟩
  have hball : dist ((c₀ + δ / 2 : ℝ) : ℂ) (c₀ : ℂ) < δ := by
    rw [Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have hsub : c₀ + δ / 2 - c₀ = δ / 2 := by ring
    rw [hsub, abs_div, abs_of_pos hδ_pos]
    norm_num; linarith
  have hmem : ((c₀ + δ / 2 : ℝ) : ℂ) ∈ U ∩ t := hδ hball
  have hne : ((c₀ + δ / 2 : ℝ) : ℂ) ≠ (c₀ : ℂ) := by
    intro h
    have := ofReal_injective h
    linarith
  exact ⟨((c₀ + δ / 2 : ℝ) : ℂ), hts ⟨hmem.2, hne⟩, hP (c₀ + δ / 2) hmem.1⟩

private lemma connection_real_ab_complex_c (a b : ℝ) {c : ℂ}
    (hc : ∀ k : ℤ, c ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) c (x : ℂ) = connRHS (a : ℂ) (b : ℂ) c x := by
  let S : Set ℂ := Set.range (Int.cast : ℤ → ℂ) ∪ Set.range (fun k : ℤ ↦ (a + b : ℂ) + k)
  let U : Set ℂ := Sᶜ
  have hS_count : S.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have h0 : IsClosed (Set.range (Int.cast : ℤ → ℂ)) := by
    simpa using isClosed_range_add_intCast 0
  have hU_open : IsOpen U :=
    (h0.union (isClosed_range_add_intCast (a + b : ℂ))).isOpen_compl
  have hU_pre : IsPreconnected U :=
    (hS_count.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  have hcU : c ∈ U := fun h ↦ by
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hc k hk.symm
    · exact hcab k (by dsimp only at hk; rw [← hk]; ring)
  obtain ⟨c₀, hc₀⟩ := exists_real_not_mem_countable S hS_count
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric (a : ℂ) (b : ℂ) w (x : ℂ)) U :=
    analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const _)
      (differentiableOn_const _) differentiableOn_id
      (fun w hw n hn ↦ by
        simp only [id_eq] at hn
        exact hw (Or.inl ⟨-(n : ℤ), by push_cast; rw [← sub_zero w, ← hn]; ring⟩)) hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ connRHS (a : ℂ) (b : ℂ) w x) U := by
    intro w hw
    exact analyticOnNhd_connRHS_c (a : ℂ) (b : ℂ) hx w
      (by simpa [U, S, ofReal_add] using hw)
  have hfreq : ∃ᶠ w in 𝓝[≠] (c₀ : ℂ),
      ordinaryHypergeometric (a : ℂ) (b : ℂ) w (x : ℂ) = connRHS (a : ℂ) (b : ℂ) w x := by
    refine frequently_ofReal_mem hU_open hc₀ fun r hr ↦ ?_
    have hr_nat : ∀ n : ℕ, r + n ≠ 0 := fun n hn ↦
      hr (Or.inl ⟨-(n : ℤ), by
        have h' : ((r + (n : ℝ) : ℝ) : ℂ) = (0 : ℂ) := by exact_mod_cast hn
        push_cast at h' ⊢
        rw [← sub_zero (r : ℂ), ← h']; ring⟩)
    have hr_cab : ∀ k : ℤ, r - a - b ≠ k := fun k hk ↦
      hr (Or.inr ⟨k, by
        dsimp only
        have h' : ((a + b + (k : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
          exact_mod_cast (by linarith : a + b + (k : ℝ) = r)
        simpa [ofReal_add, ofReal_intCast] using h'⟩)
    rw [ordinaryHypergeometric_ofReal, connRHS_ofReal a b r x hx.2,
      Real.ordinaryHypergeometric_connection_one_sub hr_nat hr_cab hx]
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hU_pre hc₀ hfreq hcU

private lemma analyticOnNhd_connRHS_a (b c : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let U : Set ℂ := (Set.range (fun k : ℤ ↦ c - b - k))ᶜ
    AnalyticOnNhd ℂ (fun a : ℂ ↦ connRHS a b c x) U := by
  intro U a haU
  have hcab_int : ∀ k : ℤ, c - a - b ≠ k := fun k hk ↦
    haU ⟨k, by dsimp only; rw [← hk]; ring⟩
  have hU_open : IsOpen U := (isClosed_range_sub_intCast (c - b)).isOpen_compl
  have h1x : ‖(1 - x : ℂ)‖ < 1 := one_sub_norm_lt_one hx
  have hg1 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric w b (w + b - c + 1) (1 - (x : ℂ))) a := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open differentiableOn_id
      (differentiableOn_const b)
      (((differentiableOn_id.add (differentiableOn_const b)).sub (differentiableOn_const c)).add
        (differentiableOn_const 1)) (fun w hw n hn ↦ ?_) h1x a haU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw ⟨(n : ℤ) + 1, by
      dsimp only; push_cast; rw [← sub_zero w, ← hn]; ring⟩
  have hg2 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric (c - w) (c - b) (c - w - b + 1) (1 - (x : ℂ))) a := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open
      ((differentiableOn_const c).sub differentiableOn_id) (differentiableOn_const (c - b))
      ((((differentiableOn_const c).sub differentiableOn_id).sub (differentiableOn_const b)).add
        (differentiableOn_const 1)) (fun w hw n hn ↦ ?_) h1x a haU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw ⟨-((n : ℤ) + 1), by
      dsimp only; push_cast; rw [← add_zero w, ← hn]; ring⟩
  have hGcab : AnalyticAt ℂ (fun w ↦ Gamma (c - w - b)) a :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ c - w - b) (analyticAt_Gamma_of_not_int hcab_int)
      ((analyticAt_const.sub analyticAt_id).sub analyticAt_const)
  have hGabc : AnalyticAt ℂ (fun w ↦ Gamma (w + b - c)) a :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ w + b - c)
      (analyticAt_Gamma_of_not_int fun k hk ↦ hcab_int (-k) (by push_cast; rw [← hk]; ring))
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const)
  have hinvG : ∀ f : ℂ → ℂ, AnalyticAt ℂ f a → AnalyticAt ℂ (fun w ↦ (Gamma (f w))⁻¹) a :=
    fun f hf ↦ (differentiable_one_div_Gamma.analyticAt _).comp hf
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - w - b)) a := by
    have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
    have heq : (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - w - b)) =
        fun w ↦ exp (log ((1 - x : ℝ) : ℂ) * (c - w - b)) :=
      funext fun w ↦ cpow_def_of_ne_zero h1x_ne (c - w - b)
    rw [heq]
    exact (analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).sub analyticAt_const)).cexp
  have hconn : (fun w : ℂ ↦ connRHS w b c x) = fun w ↦
      (Gamma c * Gamma (c - w - b) * ((Gamma (c - w))⁻¹ * (Gamma (c - b))⁻¹)) *
        ordinaryHypergeometric w b (w + b - c + 1) (1 - (x : ℂ)) +
      ((1 - x : ℝ) : ℂ) ^ (c - w - b) *
        (Gamma c * Gamma (w + b - c) * ((Gamma w)⁻¹ * (Gamma b)⁻¹)) *
        ordinaryHypergeometric (c - w) (c - b) (c - w - b + 1) (1 - (x : ℂ)) := by
    ext w; simp only [connRHS, div_eq_mul_inv]; ring
  rw [hconn]
  exact (((analyticAt_const.mul hGcab).mul ((hinvG _ (analyticAt_const.sub analyticAt_id)).mul
      analyticAt_const)).mul hg1).add
    ((hpow.mul ((analyticAt_const.mul hGabc).mul ((hinvG _ analyticAt_id).mul
      analyticAt_const))).mul hg2)

private lemma connection_complex_a_real_b_complex_c (a : ℂ) (b : ℝ) {c : ℂ}
    (hc : ∀ k : ℤ, c ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a (b : ℂ) c (x : ℂ) = connRHS a (b : ℂ) c x := by
  let S : Set ℂ := Set.range (fun k : ℤ ↦ c - (b : ℂ) - k)
  let U : Set ℂ := Sᶜ
  have hS_count : S.Countable := Set.countable_range _
  have hU_open : IsOpen U := (isClosed_range_sub_intCast (c - (b : ℂ))).isOpen_compl
  have hU_pre : IsPreconnected U :=
    (hS_count.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  have haU : a ∈ U := fun ⟨k, hk⟩ ↦ hcab k (by dsimp only at hk; rw [← hk]; ring)
  obtain ⟨a₀, ha₀⟩ := exists_real_not_mem_countable S hS_count
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric w (b : ℂ) c (x : ℂ)) U :=
    analyticOnNhd_ordinaryHypergeometric_param hU_open differentiableOn_id
      (differentiableOn_const _) (differentiableOn_const _)
      (fun _ _ n hn ↦ hc (-(n : ℤ)) (by push_cast; rw [← sub_zero c, ← hn]; ring)) hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ connRHS w (b : ℂ) c x) U :=
    analyticOnNhd_connRHS_a (b : ℂ) c hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (a₀ : ℂ),
      ordinaryHypergeometric w (b : ℂ) c (x : ℂ) = connRHS w (b : ℂ) c x := by
    refine frequently_ofReal_mem hU_open ha₀ fun r hr ↦ ?_
    have hr_cab : ∀ k : ℤ, c - (r : ℂ) - (b : ℂ) ≠ k := fun k hk ↦
      hr ⟨k, by dsimp only; rw [← hk]; ring⟩
    exact connection_real_ab_complex_c r b hc hr_cab hx
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hU_pre ha₀ hfreq haU

private lemma analyticOnNhd_connRHS_b (a c : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let U : Set ℂ := (Set.range (fun k : ℤ ↦ c - a - k))ᶜ
    AnalyticOnNhd ℂ (fun b : ℂ ↦ connRHS a b c x) U := by
  intro U b hbU
  have hcab_int : ∀ k : ℤ, c - a - b ≠ k := fun k hk ↦
    hbU ⟨k, by dsimp only; rw [← hk]; ring⟩
  have hU_open : IsOpen U := (isClosed_range_sub_intCast (c - a)).isOpen_compl
  have h1x : ‖(1 - x : ℂ)‖ < 1 := one_sub_norm_lt_one hx
  have hg1 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric a w (a + w - c + 1) (1 - (x : ℂ))) b := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const a)
      differentiableOn_id
      ((((differentiableOn_const a).add differentiableOn_id).sub (differentiableOn_const c)).add
        (differentiableOn_const 1)) (fun w hw n hn ↦ ?_) h1x b hbU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw ⟨(n : ℤ) + 1, by
      dsimp only; push_cast; rw [← sub_zero w, ← hn]; ring⟩
  have hg2 : AnalyticAt ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric (c - a) (c - w) (c - a - w + 1) (1 - (x : ℂ))) b := by
    refine analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const (c - a))
      ((differentiableOn_const c).sub differentiableOn_id)
      (((differentiableOn_const (c - a)).sub differentiableOn_id).add (differentiableOn_const 1))
      (fun w hw n hn ↦ ?_) h1x b hbU
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hn
    exact hw ⟨-((n : ℤ) + 1), by
      dsimp only; push_cast; rw [← add_zero w, ← hn]; ring⟩
  have hGcab : AnalyticAt ℂ (fun w ↦ Gamma (c - a - w)) b :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ c - a - w) (analyticAt_Gamma_of_not_int hcab_int)
      (analyticAt_const.sub analyticAt_id)
  have hGabc : AnalyticAt ℂ (fun w ↦ Gamma (a + w - c)) b :=
    AnalyticAt.comp (g := Gamma) (f := fun w ↦ a + w - c)
      (analyticAt_Gamma_of_not_int fun k hk ↦ hcab_int (-k) (by push_cast; rw [← hk]; ring))
      ((analyticAt_const.add analyticAt_id).sub analyticAt_const)
  have hinvG : ∀ f : ℂ → ℂ, AnalyticAt ℂ f b → AnalyticAt ℂ (fun w ↦ (Gamma (f w))⁻¹) b :=
    fun f hf ↦ (differentiable_one_div_Gamma.analyticAt _).comp hf
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - a - w)) b := by
    have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
    have heq : (fun w : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - a - w)) =
        fun w ↦ exp (log ((1 - x : ℝ) : ℂ) * (c - a - w)) :=
      funext fun w ↦ cpow_def_of_ne_zero h1x_ne (c - a - w)
    rw [heq]
    exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp
  have hconn : (fun w : ℂ ↦ connRHS a w c x) = fun w ↦
      (Gamma c * Gamma (c - a - w) * ((Gamma (c - a))⁻¹ * (Gamma (c - w))⁻¹)) *
        ordinaryHypergeometric a w (a + w - c + 1) (1 - (x : ℂ)) +
      ((1 - x : ℝ) : ℂ) ^ (c - a - w) *
        (Gamma c * Gamma (a + w - c) * ((Gamma a)⁻¹ * (Gamma w)⁻¹)) *
        ordinaryHypergeometric (c - a) (c - w) (c - a - w + 1) (1 - (x : ℂ)) := by
    ext w; simp only [connRHS, div_eq_mul_inv]; ring
  rw [hconn]
  exact (((analyticAt_const.mul hGcab).mul (analyticAt_const.mul
      (hinvG _ (analyticAt_const.sub analyticAt_id)))).mul hg1).add
    ((hpow.mul ((analyticAt_const.mul hGabc).mul (analyticAt_const.mul
      (hinvG _ analyticAt_id)))).mul hg2)

private lemma connection_complex_of_not_int (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℤ, c ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (x : ℂ) = connRHS a b c x := by
  let S : Set ℂ := Set.range (fun k : ℤ ↦ c - a - k)
  let U : Set ℂ := Sᶜ
  have hS_count : S.Countable := Set.countable_range _
  have hU_open : IsOpen U := (isClosed_range_sub_intCast (c - a)).isOpen_compl
  have hU_pre : IsPreconnected U :=
    (hS_count.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isPreconnected
  have hbU : b ∈ U := fun ⟨k, hk⟩ ↦ hcab k (by dsimp only at hk; rw [← hk]; ring)
  obtain ⟨b₀, hb₀⟩ := exists_real_not_mem_countable S hS_count
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ ordinaryHypergeometric a w c (x : ℂ)) U :=
    analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const _)
      differentiableOn_id (differentiableOn_const _)
      (fun _ _ n hn ↦ hc (-(n : ℤ)) (by push_cast; rw [← sub_zero c, ← hn]; ring)) hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ connRHS a w c x) U :=
    analyticOnNhd_connRHS_b a c hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (b₀ : ℂ),
      ordinaryHypergeometric a w c (x : ℂ) = connRHS a w c x := by
    refine frequently_ofReal_mem hU_open hb₀ fun r hr ↦ ?_
    have hr_cab : ∀ k : ℤ, c - a - (r : ℂ) ≠ k := fun k hk ↦
      hr ⟨k, by dsimp only; rw [← hk]; ring⟩
    exact connection_complex_a_real_b_complex_c a r hc hr_cab hx
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hU_pre hb₀ hfreq hbU

end ConnectionAnalyticContinuation

section MainTheorem

/-- **Gauss's two-branch hypergeometric connection formula on `(0, 1)` for complex parameters**:
for all complex `a, b, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`) and `c - a - b ∉ ℤ`, and every
`x ∈ (0, 1)`,
```
₂F₁(a, b; c; x) =
  (Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))) * ₂F₁(a, b; a + b - c + 1; 1 - x) +
  (1 - x)^(c - a - b) * (Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))) *
    ₂F₁(c - a, c - b; c - a - b + 1; 1 - x).
``` -/
theorem ordinaryHypergeometric_connection_one_sub {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : ∀ k : ℤ, c - a - b ≠ k) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (x : ℂ) =
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) *
        ordinaryHypergeometric a b (a + b - c + 1) (1 - (x : ℂ)) +
      ((1 - x : ℝ) : ℂ) ^ (c - a - b) *
        (Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b)) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - (x : ℂ)) := by
  change ordinaryHypergeometric a b c (x : ℂ) = connRHS a b c x
  let seq : ℕ → ℂ := fun m ↦ c + (((m : ℝ) + 1)⁻¹ : ℂ) * I
  have hseq_lim : Tendsto seq atTop (𝓝 c) := by
    have h0 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ : ℂ) * I) atTop (𝓝 0) := by
      have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ by rw [one_div]
      simpa using (continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const I
    simpa [seq] using tendsto_const_nhds.add h0
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have h1x_norm : ‖(1 - (x : ℂ))‖ < 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hx.2)]
    linarith [hx.1]
  have hL : Tendsto (fun m : ℕ ↦ ordinaryHypergeometric a b (seq m) (x : ℂ)) atTop
      (𝓝 (ordinaryHypergeometric a b c (x : ℂ))) :=
    tendsto_ordinaryHypergeometric_param hc hx_norm tendsto_const_nhds tendsto_const_nhds hseq_lim
  have hγ₁ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n hn ↦
    hcab ((n : ℤ) + 1) (by push_cast; linear_combination -hn)
  have hγ₂ : ∀ n : ℕ, (c - a - b + 1) + n ≠ 0 := fun n hn ↦
    hcab (-((n : ℤ) + 1)) (by push_cast; linear_combination hn)
  have hR_hg1 : Tendsto
      (fun m : ℕ ↦ ordinaryHypergeometric a b (a + b - seq m + 1) (1 - (x : ℂ)))
      atTop (𝓝 (ordinaryHypergeometric a b (a + b - c + 1) (1 - (x : ℂ)))) :=
    tendsto_ordinaryHypergeometric_param hγ₁ h1x_norm tendsto_const_nhds tendsto_const_nhds
      (((tendsto_const_nhds.sub hseq_lim).add tendsto_const_nhds))
  have hR_hg2 : Tendsto
      (fun m : ℕ ↦ ordinaryHypergeometric (seq m - a) (seq m - b) (seq m - a - b + 1)
        (1 - (x : ℂ)))
      atTop (𝓝 (ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - (x : ℂ)))) :=
    tendsto_ordinaryHypergeometric_param hγ₂ h1x_norm
      (hseq_lim.sub tendsto_const_nhds) (hseq_lim.sub tendsto_const_nhds)
      (((hseq_lim.sub tendsto_const_nhds).sub tendsto_const_nhds).add tendsto_const_nhds)
  have hGc : ContinuousAt Gamma c :=
    (differentiableAt_Gamma c fun n hn ↦ hc n (by linear_combination hn)).continuousAt
  have hGcab : ContinuousAt Gamma (c - a - b) :=
    (differentiableAt_Gamma (c - a - b) fun n hn ↦
      hcab (-(n : ℤ)) (by simpa using hn)).continuousAt
  have hGabc : ContinuousAt Gamma (a + b - c) :=
    (differentiableAt_Gamma (a + b - c) fun n hn ↦
      hcab (n : ℤ) (by push_cast; linear_combination -hn)).continuousAt
  have hinvG : ∀ {f : ℕ → ℂ} {l : ℂ}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun m ↦ (Gamma (f m))⁻¹) atTop (𝓝 (Gamma l)⁻¹) := fun hf ↦
    differentiable_one_div_Gamma.continuous.continuousAt.tendsto.comp hf
  have hC1 : Tendsto (fun m : ℕ ↦
      Gamma (seq m) * Gamma (seq m - a - b) / (Gamma (seq m - a) * Gamma (seq m - b))) atTop
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
    simp only [div_eq_mul_inv, mul_inv]
    exact ((hGc.tendsto.comp hseq_lim).mul
      (hGcab.tendsto.comp ((hseq_lim.sub tendsto_const_nhds).sub tendsto_const_nhds))).mul
      ((hinvG (hseq_lim.sub tendsto_const_nhds)).mul (hinvG (hseq_lim.sub tendsto_const_nhds)))
  have hC2 : Tendsto (fun m : ℕ ↦
      Gamma (seq m) * Gamma (a + b - seq m) / (Gamma a * Gamma b)) atTop
      (𝓝 (Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b))) := by
    simp only [div_eq_mul_inv]
    exact ((hGc.tendsto.comp hseq_lim).mul
      (hGabc.tendsto.comp (tendsto_const_nhds.sub hseq_lim))).mul tendsto_const_nhds
  have hpow : Tendsto (fun m : ℕ ↦ ((1 - x : ℝ) : ℂ) ^ (seq m - a - b)) atTop
      (𝓝 (((1 - x : ℝ) : ℂ) ^ (c - a - b))) := by
    have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
    have heq : (fun m : ℕ ↦ ((1 - x : ℝ) : ℂ) ^ (seq m - a - b)) =
        fun m ↦ exp (log ((1 - x : ℝ) : ℂ) * (seq m - a - b)) :=
      funext fun m ↦ cpow_def_of_ne_zero h1x_ne (seq m - a - b)
    rw [heq, cpow_def_of_ne_zero h1x_ne (c - a - b)]
    exact (continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul
      ((hseq_lim.sub tendsto_const_nhds).sub tendsto_const_nhds)))
  have hR : Tendsto (fun m : ℕ ↦ connRHS a b (seq m) x) atTop (𝓝 (connRHS a b c x)) :=
    (hC1.mul hR_hg1).add ((hpow.mul hC2).mul hR_hg2)
  have hev : ∀ᶠ m : ℕ in atTop,
      ordinaryHypergeometric a b (seq m) (x : ℂ) = connRHS a b (seq m) x := by
    have ht : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hm1 : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ ≠ -c.im := by
      by_cases hcim : c.im = 0
      · exact Eventually.of_forall fun m ↦ by rw [hcim, neg_zero]; positivity
      · have hball : ∀ᶠ m : ℕ in atTop, |((m : ℝ) + 1)⁻¹ - 0| < |c.im| :=
          eventually_atTop.mpr
            (Metric.tendsto_atTop.mp (ht.congr fun m ↦ by rw [one_div]) |c.im| (abs_pos.mpr hcim))
        filter_upwards [hball] with m hm heq
        rw [sub_zero, abs_of_pos (by positivity)] at hm
        have : |((m : ℝ) + 1)⁻¹| = |c.im| := by rw [heq, abs_neg]
        rw [abs_of_pos (by positivity)] at this
        linarith
    have hm2 : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ ≠ -(c - a - b).im := by
      by_cases hcim : (c - a - b).im = 0
      · exact Eventually.of_forall fun m ↦ by rw [hcim, neg_zero]; positivity
      · have hball : ∀ᶠ m : ℕ in atTop, |((m : ℝ) + 1)⁻¹ - 0| < |(c - a - b).im| :=
          eventually_atTop.mpr
            (Metric.tendsto_atTop.mp (ht.congr fun m ↦ by rw [one_div])
              |(c - a - b).im| (abs_pos.mpr hcim))
        filter_upwards [hball] with m hm heq
        rw [sub_zero, abs_of_pos (by positivity)] at hm
        have : |((m : ℝ) + 1)⁻¹| = |(c - a - b).im| := by rw [heq, abs_neg]
        rw [abs_of_pos (by positivity)] at this
        linarith
    filter_upwards [hm1, hm2] with m h1 h2
    refine connection_complex_of_not_int a b (fun k hk ↦ ?_) (fun k hk ↦ ?_) hx
    · have him := congr_arg Complex.im hk
      simp only [seq, add_im, mul_im, I_re, I_im, mul_one, mul_zero,
        add_zero, intCast_im] at him
      have hre : (((m : ℝ) + 1)⁻¹ : ℂ).re = ((m : ℝ) + 1)⁻¹ := by
        exact_mod_cast (rfl : ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹)
      rw [hre] at him
      exact h1 (by linarith)
    · have him := congr_arg Complex.im hk
      simp only [seq, sub_im, add_im, mul_im, I_re, I_im, mul_one,
        mul_zero, add_zero, intCast_im] at him
      have hre : (((m : ℝ) + 1)⁻¹ : ℂ).re = ((m : ℝ) + 1)⁻¹ := by
        exact_mod_cast (rfl : ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹)
      rw [hre] at him
      simp only [sub_im] at h2
      exact h2 (by linarith)
  exact tendsto_nhds_unique hL (hR.congr' (hev.mono fun m hm ↦ hm.symm))

end MainTheorem

end Complex

end
