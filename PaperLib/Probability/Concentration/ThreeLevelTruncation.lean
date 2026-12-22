module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Moments.Basic

/-!
# Three-Level Iterated-Logarithm Truncation

This module provides the scalar Khinchin–Kolmogorov one-series bridge and the three-level
iterated-logarithm truncation approximation infrastructure used in the Hartman–Wintner law of the
iterated logarithm:

- `ProbabilityTheory.iIndepFun.ae_exists_tendsto_sum_range_of_summable_sq`: scalar
  Khinchin–Kolmogorov one-series theorem derived from the Hilbert-space one-series theorem.
- Strict monotonicity of `u / log (log u)` on `[21, ∞)`, harmonic summation bounds, and
  three-level truncation decomposition (`smallTrunc`, `smallCentered`) with expectation, `L²`
  boundedness, asymptotic variance convergence, and almost-sure `o(√(n * log (log n)))` remainder
  estimates.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_exists_tendsto_sum_range_of_summable_sq`: scalar
  Khinchin–Kolmogorov one-series convergence bridge.
- `ProbabilityTheory.smallTrunc`, `ProbabilityTheory.smallCentered`: lower-level iterated-logarithm
  truncation and centered truncation at scale `τ * √(i / log (log i))` for `i ≥ 21`.
- `ProbabilityTheory.integral_smallCentered_eq_zero`,
  `ProbabilityTheory.memLp_two_smallCentered`,
  `ProbabilityTheory.integral_smallCentered_sq_le`,
  `ProbabilityTheory.tendsto_integral_smallCentered_sq`: expectation, `L²` membership, second-moment
  domination, and asymptotic variance convergence for `smallCentered`.
- `ProbabilityTheory.ae_tendsto_sum_sub_smallCentered_div_atTop`: almost-sure
  `o(√(n * log (log n)))` approximation of partial sums by `smallCentered`.

## References

* Ashwin Ram, Aaditya Ramdas, *An Asymptotic Law of the Iterated Logarithm for
  $\mathrm{KL}_{\inf}$*, arXiv:2602.05259 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

namespace iIndepFun

/-- **Scalar Khinchin–Kolmogorov one-series theorem**: if `(X k)_{k ∈ ℕ}` are mutually independent,
mean-zero, square-integrable real random variables with summable second moments
`Summable (fun k ↦ ∫ ω, X k ω ^ 2 ∂μ)`, then `∑ k ∈ Finset.range N, X k ω` converges in `ℝ`
`μ`-almost surely. -/
theorem ae_exists_tendsto_sum_range_of_summable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0) (hsum : Summable (fun k ↦ ∫ ω, X k ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, X k ω) atTop (𝓝 S) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight u₀
  have he_norm : ∀ r : ℝ, ‖e r‖ = |r| := fun r ↦ by
    change ‖r • u₀‖ = |r|; rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ e (X k ω)
  have hindY : iIndepFun Y μ := hind.comp (fun _ ↦ e) fun _ ↦ e.continuous.measurable
  have hLpY : ∀ k, MemLp (Y k) 2 μ := fun k ↦ e.comp_memLp' (hLp k)
  have hmeanY : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    change ∫ ω, e (X k ω) ∂μ = 0
    rw [e.integral_comp_comm ((hLp k).integrable one_le_two), hmean k, map_zero]
  have hsumY : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) :=
    hsum.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Y, he_norm, sq_abs])
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hindY hLpY hmeanY hsumY]
    with ω ⟨S, hS⟩
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hproj : ∀ N, proj (∑ k ∈ Finset.range N, Y k ω) = ∑ k ∈ Finset.range N, X k ω := fun N ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [proj, Y, e, u₀]
  exact ⟨proj S, by
    simpa only [Function.comp_def, hproj] using proj.continuous.tendsto S |>.comp hS⟩

end iIndepFun

/-- Numerical bound `Real.exp 3 < 21` ensuring `3 < log u` and `1 < log (log u)` for `u ≥ 21`. -/
lemma exp_three_lt_twenty_one : Real.exp 3 < (21 : ℝ) := by
  calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    _ < (27183 / 10000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos _).le (by norm_num)
    _ < 21 := by norm_num

/-- Every real number `u ≥ 21` satisfies `3 < Real.log u`. -/
lemma three_lt_log_of_twenty_one_le {u : ℝ} (hu : 21 ≤ u) : 3 < Real.log u :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_three_lt_twenty_one.trans_le hu)

/-- Every real number `u ≥ 21` satisfies `1 < Real.log (Real.log u)`. -/
lemma one_lt_log_log_of_twenty_one_le_real {u : ℝ} (hu : 21 ≤ u) :
    1 < Real.log (Real.log u) := by
  have hlog : 3 < Real.log u := three_lt_log_of_twenty_one_le hu
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr
    ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans hlog)

/-- The function `u ↦ u / Real.log (Real.log u)` is strictly increasing on `[21, ∞)`. -/
lemma strictMonoOn_div_log_log :
    StrictMonoOn (fun u : ℝ ↦ u / Real.log (Real.log u)) (Ici 21) := by
  let g : ℝ → ℝ := fun u ↦ u / Real.log (Real.log u)
  have hg_deriv : ∀ u : ℝ, 21 ≤ u →
      HasDerivAt g ((Real.log (Real.log u) - (Real.log u)⁻¹) / (Real.log (Real.log u)) ^ 2) u :=
      fun u hu ↦ by
    have hu_pos : 0 < u := by linarith
    have hlog_gt3 : 3 < Real.log u := three_lt_log_of_twenty_one_le hu
    have hll_gt1 : 1 < Real.log (Real.log u) := one_lt_log_log_of_twenty_one_le_real hu
    have hd_ll : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) ((Real.log u)⁻¹ * u⁻¹) u :=
      (Real.hasDerivAt_log (by linarith)).comp u (Real.hasDerivAt_log hu_pos.ne')
    refine ((hasDerivAt_id u).div hd_ll (by linarith)).congr_deriv ?_
    simp only [id_eq]
    field_simp [hu_pos.ne', (show Real.log u ≠ 0 by linarith),
      (show Real.log (Real.log u) ≠ 0 by linarith)]
  refine strictMonoOn_of_deriv_pos (convex_Ici 21)
    (fun u (hu : 21 ≤ u) ↦ (hg_deriv u hu).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]; intro u (hu : 21 < u); rw [(hg_deriv u hu.le).deriv]
  have hlog_gt3 : 3 < Real.log u := three_lt_log_of_twenty_one_le hu.le
  have hll_gt1 : 1 < Real.log (Real.log u) := one_lt_log_log_of_twenty_one_le_real hu.le
  have hinv_lt : (Real.log u)⁻¹ < 1 / 3 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

private lemma sum_inv_Icc_le_one_add_log_div {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ∑ i ∈ Finset.Icc m₁ m₂, (1 / (i : ℝ)) ≤ 1 + (Real.log (m₂ : ℝ) - Real.log (m₁ : ℝ)) := by
  refine Nat.le_induction ?_ ?_ m₂ hm
  · simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, add_zero]
    exact div_le_one_of_le₀ (by exact_mod_cast hm₁) (by positivity)
  · intro k hk ih
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hm₁.trans hk)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have halg : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

/-- Monotonicity on `ℕ` of the iterated-logarithm scale `n ↦ √(n * log (log n))` (which vanishes
for `n ≤ 2` under Mathlib's totalized `Real.sqrt` and `Real.log` conventions). -/
lemma monotone_lilScale :
    Monotone (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  intro i j hij
  dsimp only
  by_cases hi3 : 3 ≤ i
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hlog_i : 1 < Real.log (i : ℝ) := (Real.lt_log_iff_exp_lt hi_pos).mpr
      ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
        (by exact_mod_cast hi3))
    have hll_i_pos : 0 < Real.log (Real.log (i : ℝ)) := Real.log_pos hlog_i
    exact Real.sqrt_le_sqrt (mul_le_mul hij_r
      (Real.log_le_log (by linarith) (Real.log_le_log hi_pos hij_r)) hll_i_pos.le
      (Nat.cast_nonneg j))
  · have hi_le2 : i ≤ 2 := by omega
    have h0 : Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ))) = 0 := by
      interval_cases i
      · simp
      · simp
      · refine Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at h; exact h
        exact Real.log_nonpos hlog2_pos.le hlog2_le1
    rw [h0]; exact Real.sqrt_nonneg _

private lemma exists_const_tsum_middle_trunc_le {τ : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ C > 0, ∀ (x : ℝ) (N : ℕ),
      (∑ i ∈ Finset.range N,
        if 21 ≤ i ∧ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| ∧
            |x| ≤ Real.sqrt (i : ℝ)
          then x ^ 2 / ((i : ℝ) * Real.log (Real.log (i : ℝ)))
          else 0) ≤ C * x ^ 2 := by
  let Mτ : ℝ := max 21 (21 / τ ^ 2)
  have hMτ_ge : 21 ≤ Mτ := le_max_left _ _
  let Uτ : ℝ := 4 * Mτ * Real.log (Real.log Mτ)
  let K₁ : ℝ := 1 + Real.log (1 / τ ^ 2)
  have h1_div_τ2 : 1 ≤ 1 / τ ^ 2 := (one_le_div (sq_pos_of_pos hτ_pos)).mpr (by nlinarith)
  have hK₁_ge1 : 1 ≤ K₁ := by dsimp only [K₁]; linarith [Real.log_nonneg h1_div_τ2]
  let K₂ : ℝ := (4 / τ ^ 2) * (Real.log K₁ + 1)
  have hK₂_ge4 : 4 ≤ K₂ := by
    dsimp only [K₂]
    have h1 : 4 ≤ 4 / τ ^ 2 := by
      calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
        _ ≤ 4 * (1 / τ ^ 2) := mul_le_mul_of_nonneg_left h1_div_τ2 (by norm_num)
        _ = 4 / τ ^ 2 := by ring
    have h2 : 1 ≤ Real.log K₁ + 1 := by linarith [Real.log_nonneg hK₁_ge1]
    nlinarith
  let C : ℝ := max ((Nat.floor Uτ + 1 : ℕ) : ℝ) (2 + Real.log K₂)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x N ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  let M : ℝ := max 21 (x ^ 2 / τ ^ 2)
  have hM_ge21 : 21 ≤ M := le_max_left _ _
  have hlogM_gt3 : 3 < Real.log M := three_lt_log_of_twenty_one_le hM_ge21
  have hllM_gt1 : 1 < Real.log (Real.log M) := one_lt_log_log_of_twenty_one_le_real hM_ge21
  let u₀ : ℝ := 4 * M * Real.log (Real.log M)
  have hu₀_gt84 : 84 < u₀ := by dsimp only [u₀]; nlinarith
  have h_active_lt_u₀ : ∀ i : ℕ, 21 ≤ i →
      τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| → (i : ℝ) < u₀ := by
    intro i hi21 hlt
    have hi21_r : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi21
    have hlli_gt1 : 1 < Real.log (Real.log (i : ℝ)) := one_lt_log_log_of_twenty_one_le_real hi21_r
    have hsq_lt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), sq_abs] at hsq_lt
    have hgi_lt : (i : ℝ) / Real.log (Real.log (i : ℝ)) < x ^ 2 / τ ^ 2 :=
      (lt_div_iff₀' (sq_pos_of_pos hτ_pos)).mpr hsq_lt
    have h_logu0 : Real.log u₀ < (Real.log M) ^ 2 := by
      have hlog4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hlllM : Real.log (Real.log (Real.log M)) < Real.log M := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log M)),
          Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log M)]
      have h_eq : Real.log u₀ = Real.log 4 + Real.log M + Real.log (Real.log (Real.log M)) := by
        dsimp only [u₀]
        rw [Real.log_mul (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]
      nlinarith
    have h_llu0 : Real.log (Real.log u₀) < 2 * Real.log (Real.log M) := by
      have hllu0_lt := Real.log_lt_log
        (three_lt_log_of_twenty_one_le (by linarith) |>.trans' zero_lt_three) h_logu0
      rwa [Real.log_pow, Nat.cast_ofNat] at hllu0_lt
    have hgu0_gt : 2 * M < u₀ / Real.log (Real.log u₀) := by
      rw [lt_div_iff₀ (lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le_real (by linarith)))]
      dsimp only [u₀]; nlinarith
    have hgi_lt_gu0 : (i : ℝ) / Real.log (Real.log (i : ℝ)) < u₀ / Real.log (Real.log u₀) :=
      hgi_lt.trans (lt_of_le_of_lt (le_max_right 21 _) (by linarith))
    by_contra! hge
    exact not_le_of_gt hgi_lt_gu0
      (strictMonoOn_div_log_log.monotoneOn (by linarith : (21 : ℝ) ≤ u₀) hi21_r hge)
  let term : ℕ → ℝ := fun i ↦
    if 21 ≤ i ∧ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| ∧
        |x| ≤ Real.sqrt (i : ℝ)
      then x ^ 2 / ((i : ℝ) * Real.log (Real.log (i : ℝ)))
      else 0
  have hterm_nn : ∀ i, 0 ≤ term i := fun i ↦ by
    dsimp only [term]; split_ifs with h
    · have hlli := one_lt_log_log_of_twenty_one_le_real (by exact_mod_cast h.1 : (21 : ℝ) ≤ i)
      exact div_nonneg (sq_nonneg x) (by positivity)
    · exact le_rfl
  have h_nat_le_floor : ∀ {i : ℕ} {U : ℝ}, (i : ℝ) < U → i ≤ Nat.floor U := fun {i U} hlt ↦ by
    by_contra! hgt
    linarith [Nat.lt_floor_add_one U, (by exact_mod_cast hgt : (Nat.floor U : ℝ) + 1 ≤ (i : ℝ))]
  by_cases hx2_lt : x ^ 2 < 21
  · have hM_le : M ≤ Mτ := max_le_max le_rfl (div_le_div_of_nonneg_right hx2_lt.le (sq_nonneg τ))
    have hu₀_le : u₀ ≤ Uτ := mul_le_mul (by linarith)
      (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hM_le))
      (by linarith) (by positivity)
    have h_sub_range : ∑ i ∈ Finset.range N, term i ≤
        ∑ i ∈ Finset.range (Nat.floor Uτ + 1), term i := by
      classical
      rw [← Finset.sum_filter_ne_zero (s := Finset.range N)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hterm_nn i
      have hne : term i ≠ 0 := (Finset.mem_filter.mp hi).2
      by_cases h : 21 ≤ i ∧ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| ∧
          |x| ≤ Real.sqrt (i : ℝ)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (h_nat_le_floor ((h_active_lt_u₀ i h.1 h.2.1).trans_le hu₀_le)))
      · rw [show term i = 0 from ite_eq_right h] at hne; exact absurd rfl hne
    have hterm_le_x2 : ∀ i, term i ≤ x ^ 2 := fun i ↦ by
      dsimp only [term]; split_ifs with h
      · have hi21 : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h.1
        have hlli := one_lt_log_log_of_twenty_one_le_real hi21
        exact div_le_self (sq_nonneg x) (by nlinarith)
      · exact sq_nonneg x
    exact (h_sub_range.trans (Finset.sum_le_sum fun i _ ↦ hterm_le_x2 i)).trans
      ((by simp : _ = ((Nat.floor Uτ + 1 : ℕ) : ℝ) * x ^ 2).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)))
  · have hx2_ge : 21 ≤ x ^ 2 := not_lt.mp hx2_lt
    have hx2_div_ge : 21 ≤ x ^ 2 / τ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h1_div_τ2 (sq_nonneg x),
        show x ^ 2 * (1 / τ ^ 2) = x ^ 2 / τ ^ 2 by ring]
    have hM_eq : M = x ^ 2 / τ ^ 2 := max_eq_right hx2_div_ge
    let m₁ : ℕ := Nat.ceil (x ^ 2)
    let m₂ : ℕ := Nat.floor u₀
    have hm₁_ge21 : 21 ≤ m₁ := by exact_mod_cast hx2_ge.trans (Nat.le_ceil _)
    have h_active_Icc : ∀ {i : ℕ},
        (21 ≤ i ∧ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| ∧
          |x| ≤ Real.sqrt (i : ℝ)) → m₁ ≤ i ∧ i ≤ m₂ ∧ x ^ 2 ≤ (i : ℝ) := fun {i} h ↦ by
      have hsq := pow_le_pow_left₀ (abs_nonneg x) h.2.2 2
      rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg i)] at hsq
      exact ⟨Nat.ceil_le.mpr hsq, h_nat_le_floor (h_active_lt_u₀ i h.1 h.2.1), hsq⟩
    by_cases hm_empty : m₂ < m₁
    · rw [Finset.sum_eq_zero fun i _ ↦ ?_]; · positivity
      split_ifs with h
      · obtain ⟨h1, h2, _⟩ := h_active_Icc h; omega
      · rfl
    · have hm_le : m₁ ≤ m₂ := not_lt.mp hm_empty
      have hlog_x2_gt3 : 3 < Real.log (x ^ 2) := three_lt_log_of_twenty_one_le hx2_ge
      have hll_x2_gt1 : 1 < Real.log (Real.log (x ^ 2)) :=
        one_lt_log_log_of_twenty_one_le_real hx2_ge
      have h_sub_Icc : ∑ i ∈ Finset.range N, term i ≤ ∑ i ∈ Finset.Icc m₁ m₂, term i := by
        classical
        rw [← Finset.sum_filter_ne_zero (s := Finset.range N)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hterm_nn i
        have hne : term i ≠ 0 := (Finset.mem_filter.mp hi).2
        by_cases h : 21 ≤ i ∧ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |x| ∧
            |x| ≤ Real.sqrt (i : ℝ)
        · obtain ⟨h1, h2, _⟩ := h_active_Icc h; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
        · rw [show term i = 0 from ite_eq_right h] at hne; exact absurd rfl hne
      have hterm_le_inv : ∀ i ∈ Finset.Icc m₁ m₂,
          term i ≤ (x ^ 2 / Real.log (Real.log (x ^ 2))) * (1 / (i : ℝ)) := fun i _ ↦ by
        dsimp only [term]; split_ifs with h
        · obtain ⟨_, _, hx_sq_le⟩ := h_active_Icc h
          have hll_le := Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hx_sq_le)
          have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
          exact (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
            (mul_le_mul_of_nonneg_left hll_le hi_pos.le)).trans_eq (by ring)
        · exact mul_nonneg (div_nonneg (sq_nonneg x) (by linarith))
            (one_div_nonneg.mpr (Nat.cast_nonneg i))
      have h_harm : ∑ i ∈ Finset.Icc m₁ m₂, (1 / (i : ℝ)) ≤ 1 + Real.log (u₀ / x ^ 2) := by
        have h1 := sum_inv_Icc_le_one_add_log_div (by omega : 1 ≤ m₁) hm_le
        have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hm_le)
        have hlog_m₂ : Real.log (m₂ : ℝ) ≤ Real.log u₀ :=
          Real.log_le_log hm₂_pos (Nat.floor_le (by linarith))
        have hlog_m₁ : Real.log (x ^ 2) ≤ Real.log (m₁ : ℝ) :=
          Real.log_le_log hx2_pos (Nat.le_ceil _)
        rw [Real.log_div (by linarith) hx2_pos.ne']; linarith
      have h_ratio_le : u₀ / x ^ 2 ≤ K₂ * Real.log (Real.log (x ^ 2)) := by
        have h_eq : u₀ / x ^ 2 = (4 / τ ^ 2) * Real.log (Real.log (x ^ 2 / τ ^ 2)) := by
          dsimp only [u₀]; rw [hM_eq]; field_simp [hx2_pos.ne', hτ_pos.ne']
        have h_log_div : Real.log (x ^ 2 / τ ^ 2) ≤ K₁ * Real.log (x ^ 2) := by
          rw [show x ^ 2 / τ ^ 2 = x ^ 2 * (1 / τ ^ 2) by ring,
            Real.log_mul hx2_pos.ne' (by positivity)]
          dsimp only [K₁]; nlinarith [Real.log_nonneg h1_div_τ2]
        have h_ll_div : Real.log (Real.log (x ^ 2 / τ ^ 2)) ≤
            (Real.log K₁ + 1) * Real.log (Real.log (x ^ 2)) := by
          have h1 := Real.log_le_log
            (three_lt_log_of_twenty_one_le hx2_div_ge |>.trans' zero_lt_three) h_log_div
          rw [Real.log_mul (by linarith) (by linarith)] at h1
          nlinarith [Real.log_nonneg hK₁_ge1]
        rw [h_eq]
        exact (mul_le_mul_of_nonneg_left h_ll_div (by positivity)).trans_eq
          (by dsimp only [K₂]; ring)
      have h_one_add : 1 + Real.log (u₀ / x ^ 2) ≤
          (2 + Real.log K₂) * Real.log (Real.log (x ^ 2)) := by
        have h1 := Real.log_le_log (div_pos (by linarith) hx2_pos) h_ratio_le
        rw [Real.log_mul (by linarith) (by linarith)] at h1
        have hlll : Real.log (Real.log (Real.log (x ^ 2))) ≤ Real.log (Real.log (x ^ 2)) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log (x ^ 2)))]
        nlinarith [Real.log_pos (by linarith : (1 : ℝ) < K₂)]
      calc ∑ i ∈ Finset.range N, term i
          ≤ (x ^ 2 / Real.log (Real.log (x ^ 2))) * ∑ i ∈ Finset.Icc m₁ m₂, (1 / (i : ℝ)) := by
            rw [Finset.mul_sum]; exact h_sub_Icc.trans (Finset.sum_le_sum hterm_le_inv)
        _ ≤ (x ^ 2 / Real.log (Real.log (x ^ 2))) *
              ((2 + Real.log K₂) * Real.log (Real.log (x ^ 2))) :=
            mul_le_mul_of_nonneg_left (h_harm.trans h_one_add)
              (div_nonneg (sq_nonneg x) (by linarith))
        _ = (2 + Real.log K₂) * x ^ 2 := by
            field_simp [(show Real.log (Real.log (x ^ 2)) ≠ 0 by linarith)]
        _ ≤ C * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)

private lemma tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div
    {x b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    {L : ℝ} (hL : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, x i / b i) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ i ∈ Finset.range n, x i) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, x i / b i
  have hb_pos : ∀ n, 0 < b n := fun n ↦ lt_of_lt_of_le hb0 (hb_mono (Nat.zero_le n))
  have h_abel : ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.range n, x i =
        b (n - 1) * S n - ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, sub_zero, S]
      field_simp [hb0.ne']
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_sub_cancel]
      have hS_succ : S (k + 1) = S k + x k / b k := Finset.sum_range_succ _ k
      have hxb : x k = b k * (S (k + 1) - S k) := by
        rw [hS_succ]; field_simp [(hb_pos k).ne']; ring
      have h_sum_split : ∑ i ∈ Finset.range k, (b (i + 1) - b i) * S (i + 1) =
          ∑ i ∈ Finset.range (k - 1), (b (i + 1) - b i) * S (i + 1) +
            (b k - b (k - 1)) * S k := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hk1, Finset.sum_range_succ]
        rw [Nat.sub_add_cancel hk]
      rw [h_sum_split, hxb]; ring
  have hS_lim : Tendsto S atTop (𝓝 L) := hL
  have h_cesaro : Tendsto (fun n : ℕ ↦
      (b n)⁻¹ * (b (n - 1) * S n - ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hS_lim (ε / 4) (by positivity)
    let M_S : ℝ := ∑ i ∈ Finset.range (N₁ + 1), |S i| + 1
    have hM_pos : 0 < M_S := by positivity
    let C₀ : ℝ := (|L| + 1) * b 0 + 2 * b (N₁ + 1) * M_S + 2 * b (N₁ + 1) * (|L| + 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hb_top.eventually_ge_atTop (4 * C₀ / ε + 1))
    refine ⟨max (N₁ + 2) (max N₂ 2), fun n hn ↦ ?_⟩
    have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_geN1 : N₁ + 2 ≤ n := (le_max_left _ _).trans hn
    have hn_geN2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hbn_pos : 0 < b n := hb_pos n
    have hbn_ge : 4 * C₀ / ε + 1 ≤ b n := hN₂ n hn_geN2
    have h_diff_split :
        b (n - 1) * S n - ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1) =
          b (n - 1) * (S n - L) -
            ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L) + b 0 * L := by
      have htel : ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * L =
          (b (n - 1) - b 0) * L := by
        rw [← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ b i) (n - 1)]
      have hrew : ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L) =
          ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1) -
            ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * L := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, htel]; ring
    have h_tail_sum :
        |∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)| ≤
          (b (N₁ + 1) - b 0) * (M_S + |L|) + (b (n - 1) - b N₁) * (ε / 4) := by
      have hsplit : Finset.range (n - 1) =
          Finset.range N₁ ∪ Finset.Ico N₁ (n - 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N₁) (Finset.Ico N₁ (n - 1)) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ i ∈ Finset.range N₁, (b (i + 1) - b i) * (S (i + 1) - L)|
            ≤ ∑ i ∈ Finset.range N₁, (b (i + 1) - b i) * |S (i + 1) - L| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ i)))])
          _ ≤ ∑ i ∈ Finset.range N₁, (b (i + 1) - b i) * (M_S + |L|) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
                (sub_nonneg.mpr (hb_mono (Nat.le_succ i)))
              have hi_lt : i + 1 < N₁ + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
              have hS_le : |S (i + 1)| ≤ M_S := by
                have hmem : i + 1 ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr hi_lt
                have h1 : |S (i + 1)| ≤ ∑ j ∈ Finset.range (N₁ + 1), |S j| :=
                  Finset.single_le_sum (f := fun j ↦ |S j|) (fun _ _ ↦ abs_nonneg _) hmem
                linarith
              exact (abs_sub _ _).trans (add_le_add hS_le le_rfl)
          _ = (b N₁ - b 0) * (M_S + |L|) := by
              rw [← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ b i) N₁]
          _ ≤ (b (N₁ + 1) - b 0) * (M_S + |L|) := by
              gcongr; exact hb_mono (Nat.le_succ N₁)
      · calc |∑ i ∈ Finset.Ico N₁ (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)|
            ≤ ∑ i ∈ Finset.Ico N₁ (n - 1), (b (i + 1) - b i) * |S (i + 1) - L| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ i)))])
          _ ≤ ∑ i ∈ Finset.Ico N₁ (n - 1), (b (i + 1) - b i) * (ε / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
                (sub_nonneg.mpr (hb_mono (Nat.le_succ i)))
              exact (hN₁ (i + 1) (by have := (Finset.mem_Ico.mp hi).1; omega)).le
          _ = (b (n - 1) - b N₁) * (ε / 4) := by
              rw [← Finset.sum_mul, Finset.sum_Ico_sub (fun i ↦ b i) (by omega)]
    have h_abs_all :
        |b (n - 1) * S n - ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1)| ≤
          b n * (ε / 2) + C₀ := by
      have hSn : |S n - L| ≤ ε / 4 := (hN₁ n (by omega)).le
      have hbn1_le : b (n - 1) ≤ b n := hb_mono (Nat.sub_le n 1)
      have hbn1_nn : 0 ≤ b (n - 1) := (hb_pos (n - 1)).le
      have h0L : |b 0 * L| ≤ (|L| + 1) * b 0 := by
        rw [abs_mul, abs_of_pos hb0]; nlinarith [hb0.le]
      have h_bN : (b (N₁ + 1) - b 0) * (M_S + |L|) ≤
          2 * b (N₁ + 1) * M_S + 2 * b (N₁ + 1) * (|L| + 1) := by
        have h1 : b (N₁ + 1) - b 0 ≤ b (N₁ + 1) := by linarith [hb0.le]
        have h2 : 0 ≤ b (N₁ + 1) := (hb_pos (N₁ + 1)).le
        have h3 : (b (N₁ + 1) - b 0) * (M_S + |L|) ≤ b (N₁ + 1) * (M_S + |L|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        nlinarith [hM_pos, abs_nonneg L]
      have h_tail2 : (b (n - 1) - b N₁) * (ε / 4) ≤ b n * (ε / 4) := by
        have h1 : b (n - 1) - b N₁ ≤ b n := by linarith [hbn1_le, (hb_pos N₁).le]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [h_diff_split]
      have h_tri1 :
          |b (n - 1) * (S n - L) -
              ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L) + b 0 * L| ≤
            |b (n - 1) * (S n - L)| +
              |∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)| + |b 0 * L| := by
        calc |b (n - 1) * (S n - L) -
                ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L) + b 0 * L|
            ≤ |b (n - 1) * (S n - L) -
                ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)| + |b 0 * L| :=
              abs_add_le _ _
          _ ≤ (|b (n - 1) * (S n - L)| +
                |∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)|) + |b 0 * L| :=
              add_le_add (abs_sub _ _) le_rfl
      calc |b (n - 1) * (S n - L) -
              ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L) + b 0 * L|
          ≤ |b (n - 1) * (S n - L)| +
              |∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * (S (i + 1) - L)| + |b 0 * L| :=
            h_tri1
        _ ≤ b n * (ε / 4) + ((b (N₁ + 1) - b 0) * (M_S + |L|) + (b (n - 1) - b N₁) * (ε / 4)) +
              (|L| + 1) * b 0 := by
            refine add_le_add (add_le_add ?_ h_tail_sum) h0L
            rw [abs_mul, abs_of_nonneg hbn1_nn]
            exact mul_le_mul hbn1_le hSn (abs_nonneg _) hbn_pos.le
        _ ≤ b n * (ε / 2) + C₀ := by dsimp only [C₀]; linarith
    have h_C0_nn : 0 ≤ C₀ := by
      have h_bN1 : 0 ≤ b (N₁ + 1) := (hb_pos (N₁ + 1)).le
      have h_b0 : 0 ≤ b 0 := hb0.le
      dsimp only [C₀]; positivity
    have h_C0 : C₀ / b n < ε / 2 := by
      rw [div_lt_iff₀ hbn_pos]
      have hmul := mul_le_mul_of_nonneg_right hbn_ge (by positivity : 0 ≤ ε / 2)
      have h_eq1 : (4 * C₀ / ε + 1) * (ε / 2) = 2 * C₀ + ε / 2 := by
        field_simp [hε.ne']; ring
      linarith
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hbn_pos)]
    calc (b n)⁻¹ * |b (n - 1) * S n - ∑ i ∈ Finset.range (n - 1), (b (i + 1) - b i) * S (i + 1)|
        ≤ (b n)⁻¹ * (b n * (ε / 2) + C₀) :=
          mul_le_mul_of_nonneg_left h_abs_all (inv_pos.mpr hbn_pos).le
      _ = ε / 2 + C₀ / b n := by field_simp [hbn_pos.ne']
      _ < ε := by linarith
  refine h_cesaro.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [h_abel n hn]

private lemma integrable_of_measurable_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

private lemma memLp_two_of_measurable_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

/-- Lower-level iterated-logarithm truncation of `Y i` at threshold `τ * √(i / log (log i))` for
`i ≥ 21`, set to `0` for `i < 21` (where `log (log i)` need not exceed `1`). -/
noncomputable def smallTrunc {Ω : Type*} (Y : ℕ → Ω → ℝ) (τ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if 21 ≤ i ∧ |Y i ω| ≤ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) then Y i ω else 0

/-- Definitional unfolding of `ProbabilityTheory.smallTrunc`. -/
lemma smallTrunc_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (τ : ℝ) (i : ℕ) (ω : Ω) :
    smallTrunc Y τ i ω =
      if 21 ≤ i ∧ |Y i ω| ≤ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
        then Y i ω else 0 := by rfl

/-- Centered lower-level iterated-logarithm truncation `smallTrunc Y τ i ω - ∫ smallTrunc Y τ i ∂μ`
for `i ≥ 21`, set to `0` for `i < 21`. -/
noncomputable def smallCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (τ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if 21 ≤ i then smallTrunc Y τ i ω - ∫ ω', smallTrunc Y τ i ω' ∂μ else 0

/-- Definitional unfolding of `ProbabilityTheory.smallCentered`. -/
lemma smallCentered_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (τ : ℝ) (i : ℕ) (ω : Ω) :
    smallCentered μ Y τ i ω =
      if 21 ≤ i then smallTrunc Y τ i ω - ∫ ω', smallTrunc Y τ i ω' ∂μ else 0 := by rfl

/-- `smallTrunc Y τ i` is measurable whenever `Y i` is measurable. -/
lemma measurable_smallTrunc {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (τ : ℝ) (i : ℕ) : Measurable (smallTrunc Y τ i) :=
  Measurable.ite ((MeasurableSet.const (21 ≤ i)).inter
    (measurableSet_le (continuous_abs.measurable.comp (hY i)) measurable_const))
    (hY i) measurable_const

/-- `smallCentered μ Y τ i` is measurable whenever `Y i` is measurable. -/
lemma measurable_smallCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (τ : ℝ) (i : ℕ) :
    Measurable (smallCentered μ Y τ i) := by
  unfold smallCentered; split_ifs
  · exact (measurable_smallTrunc hY τ i).sub_const _
  · exact measurable_const

/-- Mutual independence is preserved by coordinatewise `smallCentered` truncation. -/
lemma iIndepFun_smallCentered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ) (τ : ℝ) : iIndepFun (smallCentered μ Y τ) μ := by
  let φ : ℕ → ℝ → ℝ := fun i x ↦
    if 21 ≤ i then
      (if 21 ≤ i ∧ |x| ≤ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) then x else 0) -
        ∫ ω', smallTrunc Y τ i ω' ∂μ
    else 0
  have hφ : ∀ i, Measurable (φ i) := fun i ↦ by
    by_cases hi : 21 ≤ i
    · dsimp only [φ]; simp only [hi, ↓reduceIte]
      exact (Measurable.ite ((MeasurableSet.const _).inter
        (measurableSet_le continuous_abs.measurable measurable_const))
        measurable_id measurable_const).sub_const _
    · dsimp only [φ]; simp only [hi, ↓reduceIte]; exact measurable_const
  exact hind.comp φ hφ

/-- Pointwise magnitude bound for `smallTrunc Y τ i` when `0 ≤ τ`. -/
lemma abs_smallTrunc_le {Ω : Type*} {Y : ℕ → Ω → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (i : ℕ) (ω : Ω) :
    |smallTrunc Y τ i ω| ≤
      if 21 ≤ i then τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) else 0 := by
  dsimp only [smallTrunc]; split_ifs with h1 h2
  · exact h1.2
  · exfalso; exact h2 h1.1
  · rw [abs_zero]; positivity
  · simp

/-- Uniform pointwise bound `|smallCentered μ Y τ i ω| ≤ 2 * τ * √(N / log (log N))` for all
`i < N` with `21 ≤ N` on a probability space. -/
lemma abs_smallCentered_le_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {τ : ℝ} (hτ : 0 ≤ τ)
    {i N : ℕ} (hiN : i < N) (hN21 : 21 ≤ N) (ω : Ω) :
    |smallCentered μ Y τ i ω| ≤
      2 * τ * Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ))) := by
  dsimp only [smallCentered]
  by_cases hi21 : 21 ≤ i
  · simp only [hi21, ↓reduceIte]
    set bi : ℝ := Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
    set bN : ℝ := Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ)))
    have hi21_r : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi21
    have hN21_r : (21 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN21
    have hbi_le_bN : bi ≤ bN := Real.sqrt_le_sqrt
      (strictMonoOn_div_log_log.monotoneOn hi21_r hN21_r (by exact_mod_cast hiN.le))
    have hU_le : ∀ ω', |smallTrunc Y τ i ω'| ≤ τ * bi := fun ω' ↦ by
      have h := abs_smallTrunc_le (Y := Y) hτ i ω'
      simp only [hi21, ↓reduceIte] at h; exact h
    have hU_int : Integrable (smallTrunc Y τ i) μ :=
      integrable_of_measurable_abs_le (measurable_smallTrunc hY τ i) hU_le
    have hmean_le : |∫ ω', smallTrunc Y τ i ω' ∂μ| ≤ τ * bi :=
      abs_integral_le_integral_abs.trans
        ((integral_mono hU_int.abs (integrable_const _) hU_le).trans_eq (by simp))
    calc |smallTrunc Y τ i ω - ∫ ω', smallTrunc Y τ i ω' ∂μ|
        ≤ τ * bi + τ * bi := (abs_sub _ _).trans (add_le_add (hU_le ω) hmean_le)
      _ ≤ 2 * τ * bN := by linarith [mul_le_mul_of_nonneg_left hbi_le_bN hτ]
  · simp only [hi21, ↓reduceIte, abs_zero]; positivity

/-- Every centered small-truncated increment `smallCentered μ Y τ i` has expectation zero on a
probability space whenever each `Y i` is measurable and `0 ≤ τ`. -/
lemma integral_smallCentered_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : ℕ) : ∫ ω, smallCentered μ Y τ i ω ∂μ = 0 := by
  dsimp only [smallCentered]; split_ifs with hi21
  · have h_tr_int : Integrable (smallTrunc Y τ i) μ :=
      integrable_of_measurable_abs_le (measurable_smallTrunc hY τ i)
        fun ω ↦ abs_smallTrunc_le hτ i ω
    rw [integral_sub h_tr_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, sub_self]
  · simp

/-- Every centered small-truncated increment `smallCentered μ Y τ i` belongs to `L²(μ)` on a finite
measure space whenever each `Y i` is measurable and `0 ≤ τ`. -/
lemma memLp_two_smallCentered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : ℕ) : MemLp (smallCentered μ Y τ i) 2 μ := by
  unfold smallCentered; split_ifs with hi21
  · exact (memLp_two_of_measurable_abs_le (measurable_smallTrunc hY τ i)
      fun ω ↦ abs_smallTrunc_le hτ i ω).sub (memLp_const _)
  · exact memLp_const 0

/-- On a probability space, for identically distributed measurable random variables `(Y i)` with
`MemLp (Y 0) 2 μ` and `0 ≤ τ`, the second moment of `smallCentered μ Y τ i` never exceeds
`∫ ω, (Y 0 ω) ^ 2 ∂μ`. -/
lemma integral_smallCentered_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hLp0 : MemLp (Y 0) 2 μ) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : ℕ) :
    ∫ ω, (smallCentered μ Y τ i ω) ^ 2 ∂μ ≤ ∫ ω, (Y 0 ω) ^ 2 ∂μ := by
  dsimp only [smallCentered]; split_ifs with hi21
  · have h_tr_Lp : MemLp (smallTrunc Y τ i) 2 μ :=
      memLp_two_of_measurable_abs_le (measurable_smallTrunc hY τ i)
        fun ω ↦ abs_smallTrunc_le hτ i ω
    have h_var_sub : ∫ ω, (smallTrunc Y τ i ω - ∫ ω', smallTrunc Y τ i ω' ∂μ) ^ 2 ∂μ ≤
        ∫ ω, (smallTrunc Y τ i ω) ^ 2 ∂μ := by
      have h1 := variance_eq_sub h_tr_Lp
      rw [variance_eq_integral h_tr_Lp.aemeasurable] at h1
      simp only [Pi.pow_apply] at h1
      change ∫ ω, (smallTrunc Y τ i ω - μ[smallTrunc Y τ i]) ^ 2 ∂μ ≤ _
      linarith [sq_nonneg (μ[smallTrunc Y τ i])]
    have h_tr_le_Y : ∫ ω, (smallTrunc Y τ i ω) ^ 2 ∂μ ≤ ∫ ω, (Y i ω) ^ 2 ∂μ := by
      have hYi2_int : Integrable (fun ω ↦ (Y i ω) ^ 2) μ :=
        ((hident i).comp (measurable_id.pow_const 2)).integrable_iff.mpr hLp0.integrable_sq
      refine integral_mono h_tr_Lp.integrable_sq hYi2_int fun ω ↦ ?_
      dsimp only [smallTrunc]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (Y i ω)
    exact h_var_sub.trans (h_tr_le_Y.trans_eq
      ((hident i).comp (measurable_id.pow_const 2) |>.integral_eq))
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact integral_nonneg fun ω ↦ sq_nonneg (Y 0 ω)

/-- As `i → ∞`, for identically distributed measurable centered `L²(μ)` random variables `(Y i)`
and `0 < τ`, the second moment of `smallCentered μ Y τ i` converges to `∫ ω, (Y 0 ω) ^ 2 ∂μ`. -/
lemma tendsto_integral_smallCentered_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hLp0 : MemLp (Y 0) 2 μ)
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun i : ℕ ↦ ∫ ω, (smallCentered μ Y τ i ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (Y 0 ω) ^ 2 ∂μ)) := by
  let thresh : ℕ → ℝ := fun i ↦ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
  have h_thresh_top : Tendsto thresh atTop atTop := by
    have h_sqrt_div : Tendsto (fun i : ℕ ↦ Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))))
        atTop atTop := by
      rw [tendsto_atTop]; intro B
      let M : ℝ := max B 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      have h_ratio_zero : Tendsto (fun i : ℕ ↦ Real.log (Real.log (i : ℝ)) / (i : ℝ))
          atTop (𝓝 0) := by
        simpa only [Real.rpow_one] using tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one
      filter_upwards [eventually_ge_atTop 16,
        h_ratio_zero.eventually (Iio_mem_nhds (by positivity : 0 < 1 / M ^ 2))] with i hi16 hlt
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hll_pos : 0 < Real.log (Real.log (i : ℝ)) :=
        lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi16)
      have hlt' : Real.log (Real.log (i : ℝ)) / (i : ℝ) < 1 / M ^ 2 := hlt
      rw [div_lt_div_iff₀ hi_pos (sq_pos_of_pos hM_pos), one_mul] at hlt'
      have hM_sq_le : M ^ 2 ≤ (i : ℝ) / Real.log (Real.log (i : ℝ)) :=
        (le_div_iff₀ hll_pos).mpr (by linarith)
      exact (le_max_left B 1).trans ((Real.sqrt_sq hM_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt hM_sq_le))
    exact Tendsto.const_mul_atTop hτ h_sqrt_div
  have h_tr_sq_tendsto :
      Tendsto (fun i : ℕ ↦ ∫ ω, (smallTrunc Y τ i ω) ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, (Y 0 ω) ^ 2 ∂μ)) := by
    let f_i : ℕ → Ω → ℝ := fun i ω ↦
      if 21 ≤ i ∧ |Y 0 ω| ≤ thresh i then (Y 0 ω) ^ 2 else 0
    have h_eq_fi : ∀ i, ∫ ω, (smallTrunc Y τ i ω) ^ 2 ∂μ = ∫ ω, f_i i ω ∂μ := fun i ↦ by
      let g_i : ℝ → ℝ := fun x ↦ if 21 ≤ i ∧ |x| ≤ thresh i then x ^ 2 else 0
      have hg_meas : Measurable g_i := Measurable.ite
        ((MeasurableSet.const (21 ≤ i)).inter
          (measurableSet_le continuous_abs.measurable measurable_const))
        (measurable_id.pow_const 2) measurable_const
      have h1 : ∀ ω, (smallTrunc Y τ i ω) ^ 2 = (g_i ∘ Y i) ω := fun ω ↦ by
        dsimp only [smallTrunc, g_i, thresh, Function.comp_apply]; split_ifs <;> simp
      simp_rw [h1]
      exact (hident i).comp hg_meas |>.integral_eq
    simp_rw [h_eq_fi]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (Y 0 ω) ^ 2)
      (fun i ↦ (Measurable.ite ((MeasurableSet.const _).inter
        (measurableSet_le (continuous_abs.measurable.comp (hY 0)) measurable_const))
        ((hY 0).pow_const 2) measurable_const).aestronglyMeasurable)
      hLp0.integrable_sq
      (fun i ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [f_i]; split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg])
      (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_thresh_top.eventually_ge_atTop |Y 0 ω|)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max 21 N₁)).mono fun i hi ↦ ?_)
    simp [f_i, (le_max_left 21 N₁).trans hi, hN₁ i ((le_max_right 21 N₁).trans hi)]
  have h_mean_sq_tendsto :
      Tendsto (fun i : ℕ ↦ (∫ ω, smallTrunc Y τ i ω ∂μ) ^ 2) atTop (𝓝 0) := by
    have h_eq_mean : ∀ i ≥ 21, ∫ ω, smallTrunc Y τ i ω ∂μ =
        -∫ ω, (if thresh i < |Y 0 ω| then Y 0 ω else 0) ∂μ := fun i hi21 ↦ by
      let g_i : ℝ → ℝ := fun x ↦ if |x| ≤ thresh i then x else 0
      have hg_meas : Measurable g_i := Measurable.ite
        (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const
      have h1 : ∀ ω, smallTrunc Y τ i ω = (g_i ∘ Y i) ω := fun ω ↦ by
        dsimp only [smallTrunc, g_i, thresh, Function.comp_apply]; simp [hi21]
      simp_rw [h1]
      rw [(hident i).comp hg_meas |>.integral_eq]
      have h_sum : (fun ω ↦ (g_i ∘ Y 0) ω + (if thresh i < |Y 0 ω| then Y 0 ω else 0)) = Y 0 := by
        ext ω; dsimp only [g_i, Function.comp_apply]
        by_cases h : |Y 0 ω| ≤ thresh i
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      have h_int1 : Integrable (g_i ∘ Y 0) μ :=
        (hLp0.integrable one_le_two).abs.mono' (hg_meas.comp (hY 0)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            dsimp only [g_i, Function.comp_apply]; split_ifs <;> simp [Real.norm_eq_abs])
      have h_int2 : Integrable (fun ω ↦ if thresh i < |Y 0 ω| then Y 0 ω else 0) μ :=
        (hLp0.integrable one_le_two).abs.mono'
          (Measurable.ite (measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hY 0))) (hY 0)
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by split_ifs <;> simp [Real.norm_eq_abs])
      have hadd := integral_add h_int1 h_int2
      change ∫ ω, ((g_i ∘ Y 0) ω + (if thresh i < |Y 0 ω| then Y 0 ω else 0)) ∂μ = _ at hadd
      rw [h_sum, hmean0] at hadd
      linarith
    have h_mean_zero : Tendsto (fun i : ℕ ↦ ∫ ω, smallTrunc Y τ i ω ∂μ) atTop (𝓝 0) := by
      have h_tail : Tendsto (fun i : ℕ ↦ ∫ ω, (if thresh i < |Y 0 ω| then Y 0 ω else 0) ∂μ)
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂μ by simp]
        refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Y 0 ω|)
          (fun i ↦ (Measurable.ite (measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hY 0))) (hY 0)
            measurable_const).aestronglyMeasurable)
          (hLp0.integrable one_le_two).abs
          (fun i ↦ Eventually.of_forall fun ω ↦ by
            split_ifs <;> simp [Real.norm_eq_abs, abs_nonneg])
          (Eventually.of_forall fun ω ↦ ?_)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_thresh_top.eventually_ge_atTop |Y 0 ω|)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₁).mono fun i hi ↦ ?_)
        simp [not_lt.mpr (hN₁ i hi)]
      exact (h_tail.neg.congr' ((eventually_ge_atTop 21).mono fun i hi ↦
        (h_eq_mean i hi).symm)).trans (by simp)
    simpa using h_mean_zero.pow 2
  have h_eq_sub : ∀ᶠ i : ℕ in atTop,
      ∫ ω, (smallCentered μ Y τ i ω) ^ 2 ∂μ =
        ∫ ω, (smallTrunc Y τ i ω) ^ 2 ∂μ - (∫ ω, smallTrunc Y τ i ω ∂μ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 21] with i hi21
    have h_tr_Lp : MemLp (smallTrunc Y τ i) 2 μ :=
      memLp_two_of_measurable_abs_le (measurable_smallTrunc hY τ i)
        fun ω ↦ abs_smallTrunc_le hτ.le i ω
    have h1 := variance_eq_sub h_tr_Lp
    rw [variance_eq_integral h_tr_Lp.aemeasurable] at h1
    simp only [Pi.pow_apply, smallCentered, ite_eq_left hi21] at h1 ⊢
    exact h1
  simpa using (h_tr_sq_tendsto.sub h_mean_sq_tendsto).congr' (h_eq_sub.mono fun _ h ↦ h.symm)

/-- **Three-level iterated-logarithm truncation approximation**: for mutually independent,
identically distributed, measurable centered `L²(μ)` random variables `(Y i)` and any
`τ ∈ (0, 1]`, the partial sums of `Y i - smallCentered μ Y τ i` are `o(√(n * log (log n)))`
`μ`-almost surely. -/
lemma ae_tendsto_sum_sub_smallCentered_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hLp0 : MemLp (Y 0) 2 μ)
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0) {τ : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ ≤ 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))⁻¹ *
        ∑ i ∈ Finset.range n, (Y i ω - smallCentered μ Y τ i ω)) atTop (𝓝 0) := by
  set σ2 : ℝ := ∫ ω, Y 0 ω ^ 2 ∂μ
  have hY0_int : Integrable (Y 0) μ := hLp0.integrable one_le_two
  have hY0_sq_int : Integrable (fun ω ↦ Y 0 ω ^ 2) μ := hLp0.integrable_sq
  let b : ℕ → ℝ := fun i ↦ Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
  let a : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have ha_top : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 16] with n hn16
    exact Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (Nat.cast_nonneg n) (one_lt_log_log_of_sixteen_le hn16).le)
  let V : ℕ → Ω → ℝ := fun i ω ↦
    if 21 ≤ i ∧ τ * b i < |Y i ω| ∧ |Y i ω| ≤ Real.sqrt (i : ℝ) then Y i ω else 0
  let Vtilde : ℕ → Ω → ℝ := fun i ω ↦
    if 21 ≤ i then V i ω - ∫ ω', V i ω' ∂μ else 0
  let Z : ℕ → Ω → ℝ := fun i ω ↦
    if i < 21 ∨ Real.sqrt (i : ℝ) < |Y i ω| then Y i ω else 0
  let drift : ℕ → ℝ := fun i ↦
    if 21 ≤ i then (∫ ω, smallTrunc Y τ i ω ∂μ) + (∫ ω, V i ω ∂μ) else 0
  have h_tb_lt : ∀ {i : ℕ}, 21 ≤ i → τ * b i < Real.sqrt (i : ℝ) := fun {i} hi21 ↦ by
    have hi21_r : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi21
    have hll := one_lt_log_log_of_twenty_one_le_real hi21_r
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
    have hdiv_lt : (i : ℝ) / Real.log (Real.log (i : ℝ)) < (i : ℝ) :=
      div_lt_self hi_pos hll
    have hsqrt_lt : b i < Real.sqrt (i : ℝ) :=
      Real.sqrt_lt_sqrt (div_nonneg hi_pos.le (by linarith)) hdiv_lt
    exact (mul_le_mul_of_nonneg_right hτ1 (Real.sqrt_nonneg _)).trans_lt
      (by rw [one_mul]; exact hsqrt_lt)
  have h_pt_decomp : ∀ i ω,
      Y i ω - smallCentered μ Y τ i ω = Vtilde i ω + drift i + Z i ω := fun i ω ↦ by
    by_cases hi21 : 21 ≤ i
    · have htb : τ * b i < Real.sqrt (i : ℝ) := h_tb_lt hi21
      simp only [smallCentered, smallTrunc, Vtilde, V, drift, Z, hi21, not_lt.mpr hi21, false_or,
        true_and, ↓reduceIte, b]
      by_cases h1 : |Y i ω| ≤ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
      · have h2 : ¬ (τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < |Y i ω| ∧
            |Y i ω| ≤ Real.sqrt (i : ℝ)) := fun h ↦ not_lt_of_ge h1 h.1
        have h3 : ¬ Real.sqrt (i : ℝ) < |Y i ω| := not_lt_of_ge (h1.trans htb.le)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
      · by_cases h2 : |Y i ω| ≤ Real.sqrt (i : ℝ)
        · rw [ite_eq_right h1, ite_eq_left ⟨lt_of_not_ge h1, h2⟩,
            ite_eq_right (not_lt_of_ge h2)]; ring
        · rw [ite_eq_right h1, ite_eq_right (fun h : _ ∧ _ ↦ h2 h.2),
            ite_eq_left (lt_of_not_ge h2)]; ring
    · simp only [smallCentered, Vtilde, drift, Z, hi21, lt_of_not_ge hi21, true_or, ↓reduceIte]
      ring
  have hV_meas : ∀ i, Measurable (V i) := fun i ↦
    Measurable.ite ((MeasurableSet.const (21 ≤ i)).inter
      ((measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY_meas i))).inter
        (measurableSet_le (continuous_abs.measurable.comp (hY_meas i)) measurable_const)))
      (hY_meas i) measurable_const
  have hU_int : ∀ i, Integrable (smallTrunc Y τ i) μ := fun i ↦
    integrable_of_measurable_abs_le (measurable_smallTrunc hY_meas τ i)
      fun ω ↦ abs_smallTrunc_le hτ_pos.le i ω
  have hV_int : ∀ i, Integrable (V i) μ := fun i ↦
    integrable_of_measurable_abs_le (hV_meas i) (B := Real.sqrt (i : ℝ)) fun ω ↦ by
      dsimp only [V]; split_ifs with h
      · exact h.2.2
      · rw [abs_zero]; exact Real.sqrt_nonneg _
  have hdrift_bound : ∀ i : ℕ, 1 ≤ i → |drift i| ≤ σ2 / Real.sqrt (i : ℝ) := fun i hi1 ↦ by
    by_cases hi21 : 21 ≤ i
    · have htb := h_tb_lt hi21
      have hUV_eq : ∀ ω, smallTrunc Y τ i ω + V i ω =
          MeasureTheory.truncClosedBall (Real.sqrt (i : ℝ)) (Y i ω) := fun ω ↦ by
        rw [MeasureTheory.truncClosedBall_apply, Real.norm_eq_abs]
        simp only [smallTrunc, V, hi21, true_and, b]
        by_cases h1 : |Y i ω| ≤ τ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
        · rw [ite_eq_left h1, ite_eq_right (fun h : _ ∧ _ ↦ not_lt_of_ge h1 h.1),
            ite_eq_left (h1.trans htb.le), add_zero]
        · by_cases h2 : |Y i ω| ≤ Real.sqrt (i : ℝ)
          · rw [ite_eq_right h1, ite_eq_left ⟨lt_of_not_ge h1, h2⟩, ite_eq_left h2, zero_add]
          · rw [ite_eq_right h1, ite_eq_right (fun h : _ ∧ _ ↦ h2 h.2), ite_eq_right h2, add_zero]
      have h_id_trunc : ∫ ω, MeasureTheory.truncClosedBall (Real.sqrt (i : ℝ)) (Y i ω) ∂μ =
          ∫ ω, MeasureTheory.truncClosedBall (Real.sqrt (i : ℝ)) (Y 0 ω) ∂μ :=
        (hident i).comp (MeasureTheory.measurable_truncClosedBall _) |>.integral_eq
      have hdrift_eq : drift i =
          -∫ ω, (Y 0 ω - MeasureTheory.truncClosedBall (Real.sqrt (i : ℝ)) (Y 0 ω)) ∂μ := by
        dsimp only [drift]; simp only [hi21, ↓reduceIte]
        rw [← integral_add (hU_int i) (hV_int i)]
        change ∫ ω, smallTrunc Y τ i ω + V i ω ∂μ = _
        simp_rw [hUV_eq]
        rw [h_id_trunc, integral_sub hY0_int
          (MeasureTheory.integrable_truncClosedBall_comp hY0_int.aemeasurable _),
          hmean0, zero_sub, neg_neg]
      rw [hdrift_eq, abs_neg]
      have htail_int : Integrable
          (fun ω ↦ Y 0 ω - MeasureTheory.truncClosedBall (Real.sqrt (i : ℝ)) (Y 0 ω)) μ :=
        hY0_int.sub (MeasureTheory.integrable_truncClosedBall_comp hY0_int.aemeasurable _)
      have hsq_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi1)
      refine abs_integral_le_integral_abs.trans
        ((integral_mono htail_int.abs (hY0_sq_int.div_const _) fun ω ↦ ?_).trans_eq
          (integral_div _ _))
      rw [MeasureTheory.truncClosedBall_apply, Real.norm_eq_abs]
      split_ifs with hle
      · simp [div_nonneg (sq_nonneg _) hsq_pos.le]
      · rw [sub_zero, le_div_iff₀ hsq_pos, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left (lt_of_not_ge hle).le (abs_nonneg _)
    · simp only [drift, hi21, ↓reduceIte, abs_zero]
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Real.sqrt_nonneg _)
  have h_sum_inv_sqrt : ∀ n : ℕ, ∑ i ∈ Finset.Ico 1 n, (1 / Real.sqrt (i : ℝ)) ≤
      2 * Real.sqrt (n : ℝ) := fun n ↦ by
    rcases le_or_gt n 1 with hn1 | hn1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hstep : ∀ i ∈ Finset.Ico 1 n,
          1 / Real.sqrt (i : ℝ) ≤ 2 * (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) := by
        intro i hi
        have hi_ge1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_ge1
        have hsq_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
        have hdiff_sq : (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) *
            (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) = 1 := by
          calc (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) *
                (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
              = Real.sqrt (i : ℝ) ^ 2 - Real.sqrt ((i - 1 : ℕ) : ℝ) ^ 2 := by ring
            _ = 1 := by
                rw [Real.sq_sqrt hi_pos.le, Real.sq_sqrt (Nat.cast_nonneg _),
                  Nat.cast_sub hi_ge1, Nat.cast_one]; ring
        have hle_prev : Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ Real.sqrt (i : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le i 1)
        rw [div_le_iff₀ hsq_pos, ← hdiff_sq]
        nlinarith
      calc ∑ i ∈ Finset.Ico 1 n, (1 / Real.sqrt (i : ℝ))
          ≤ 2 * ∑ k ∈ Finset.Ico 0 (n - 1),
              (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
            rw [Finset.mul_sum]; refine (Finset.sum_le_sum hstep).trans_eq ?_
            refine Finset.sum_bij (fun i _ ↦ i - 1)
              (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
              (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
              (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Ico] at hk ⊢; omega, by omega⟩)
              fun i hi ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1]
        _ = 2 * (Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt ((0 : ℕ) : ℝ)) := by
            rw [Finset.sum_Ico_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) (by omega)]
        _ ≤ 2 * Real.sqrt (n : ℝ) := by
            rw [Nat.cast_zero, Real.sqrt_zero, sub_zero]
            exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)) (by norm_num)
  have hdrift_lim : Tendsto (fun n : ℕ ↦ (a n)⁻¹ * ∑ i ∈ Finset.range n, drift i)
      atTop (𝓝 0) := by
    have hll_top : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hmaj : Tendsto (fun n : ℕ ↦ 2 * σ2 / Real.sqrt (Real.log (Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hll_top).const_mul (2 * σ2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn16)
    have han_pos : 0 < a n := Real.sqrt_pos.mpr (mul_pos hn_pos hll_pos)
    have hsum_abs : |∑ i ∈ Finset.range n, drift i| ≤ 2 * σ2 * Real.sqrt (n : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n), Finset.sum_range_one]
      have h0 : drift 0 = 0 := ite_eq_right (by decide : ¬ 21 ≤ 0)
      rw [h0, zero_add]
      calc |∑ i ∈ Finset.Ico 1 n, drift i|
          ≤ ∑ i ∈ Finset.Ico 1 n, σ2 * (1 / Real.sqrt (i : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
              rw [mul_one_div]; exact hdrift_bound i (Finset.mem_Ico.mp hi).1)
        _ ≤ 2 * σ2 * Real.sqrt (n : ℝ) := by
            rw [← Finset.mul_sum]
            exact (mul_le_mul_of_nonneg_left (h_sum_inv_sqrt n)
              (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr han_pos)]
    refine (mul_le_mul_of_nonneg_left hsum_abs (inv_pos.mpr han_pos).le).trans_eq ?_
    dsimp only [a]; rw [Real.sqrt_mul hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hll_pos).ne']
  have hZ_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (a n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω) atTop (𝓝 0) := by
    have htsum_lt : (∑' i : ℕ, μ {ω | Real.sqrt (i : ℝ) < |Y i ω|}) < ∞ := by
      have h_eq : ∀ i : ℕ, μ {ω | Real.sqrt (i : ℝ) < |Y i ω|} =
          μ {ω | (Y 0 ω) ^ 2 ∈ Ioi (i : ℝ)} := fun i ↦ by
        have hset : {ω | Real.sqrt (i : ℝ) < |Y i ω|} = {ω | (i : ℝ) < (Y i ω) ^ 2} := by
          ext ω; simp only [Set.mem_ofPred_eq]
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (Nat.cast_nonneg i), sq_abs] at hsq
          · rw [← sq_abs] at hlt
            exact (Real.sqrt_lt' (abs_pos.mpr fun h0 ↦ by
              simp [h0] at hlt; linarith [Nat.cast_nonneg (α := ℝ) i])).mpr hlt
        rw [hset]
        exact (hident i).comp (measurable_id.pow_const 2) |>.measure_mem_eq measurableSet_Ioi
      simp_rw [h_eq]
      exact @tsum_prob_mem_Ioi_lt_top Ω ⟨μ⟩ ‹IsProbabilityMeasure μ›
        (fun ω ↦ (Y 0 ω) ^ 2) hY0_sq_int (fun _ ↦ sq_nonneg _)
    filter_upwards [ae_eventually_notMem htsum_lt.ne] with ω hω
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hω
    let I : ℕ := max 21 I₀
    have hZ_zero : ∀ i ≥ I, Z i ω = 0 := fun i hi ↦ by
      have h21 : ¬ i < 21 := not_lt.mpr ((le_max_left 21 I₀).trans hi)
      have hsq : ¬ Real.sqrt (i : ℝ) < |Y i ω| := hI₀ i ((le_max_right 21 I₀).trans hi)
      dsimp only [Z]; exact ite_eq_right (not_or.mpr ⟨h21, hsq⟩)
    have hlim0 : Tendsto (fun n : ℕ ↦ (a n)⁻¹ * ∑ i ∈ Finset.range I, Z i ω) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ha_top).mul_const _
    refine hlim0.congr' ((eventually_ge_atTop I).mono fun n hn ↦ ?_)
    dsimp only
    rw [← Finset.sum_range_add_sum_Ico _ hn,
      Finset.sum_eq_zero fun i hi ↦ hZ_zero i (Finset.mem_Ico.mp hi).1, add_zero]
  have hVtilde_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (a n)⁻¹ * ∑ i ∈ Finset.range n, Vtilde i ω) atTop (𝓝 0) := by
    let a' : ℕ → ℝ := fun i ↦ max 1 (a i)
    have ha'_pos0 : 0 < a' 0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha'_pos : ∀ i, 0 < a' i := fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha'_mono : Monotone a' := fun i j hij ↦ max_le_max le_rfl (monotone_lilScale hij)
    have ha'_top : Tendsto a' atTop atTop :=
      tendsto_atTop_mono (fun i ↦ le_max_right 1 (a i)) ha_top
    have ha'_eq_a : ∀ i ≥ 16, a' i = a i := fun i hi16 ↦ by
      have hll : 1 < Real.log (Real.log (i : ℝ)) := one_lt_log_log_of_sixteen_le hi16
      have hi_ge : (16 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi16
      exact max_eq_right (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith))
    let Xv : ℕ → Ω → ℝ := fun i ω ↦ Vtilde i ω / a' i
    have hXv_meas : ∀ i, Measurable (Xv i) := fun i ↦ by
      dsimp only [Xv, Vtilde]; split_ifs
      · exact ((hV_meas i).sub_const _).div_const _
      · exact measurable_const.div_const _
    have hind_Xv : iIndepFun Xv μ := by
      let φ : ℕ → ℝ → ℝ := fun i x ↦
        (if 21 ≤ i then
          (if 21 ≤ i ∧ τ * b i < |x| ∧ |x| ≤ Real.sqrt (i : ℝ) then x else 0) - ∫ ω', V i ω' ∂μ
         else 0) / a' i
      have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ by
        dsimp only [φ]; split_ifs
        · exact ((Measurable.ite
            ((MeasurableSet.const _).inter
              ((measurableSet_lt measurable_const continuous_abs.measurable).inter
                (measurableSet_le continuous_abs.measurable measurable_const)))
            measurable_id measurable_const).sub_const _).div_const _
        · exact measurable_const.div_const _
      exact hind.comp φ hφ_meas
    have hLp_Xv : ∀ i, MemLp (Xv i) 2 μ := fun i ↦
      memLp_two_of_measurable_abs_le (hXv_meas i)
        (B := (Real.sqrt (i : ℝ) + |∫ ω', V i ω' ∂μ|) / a' i) fun ω ↦ by
          dsimp only [Xv, Vtilde]; rw [abs_div, abs_of_pos (ha'_pos i)]
          refine div_le_div_of_nonneg_right ?_ (ha'_pos i).le
          split_ifs
          · refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
            dsimp only [V]
            split_ifs with h
            · exact h.2.2
            · rw [abs_zero]; exact Real.sqrt_nonneg _
          · rw [abs_zero]; positivity
    have hmean_Xv : ∀ i, ∫ ω, Xv i ω ∂μ = 0 := fun i ↦ by
      dsimp only [Xv, Vtilde]; split_ifs with hi21
      · rw [integral_div, integral_sub (hV_int i) (integrable_const _), integral_const,
          smul_eq_mul, probReal_univ, one_mul, sub_self, zero_div]
      · simp
    obtain ⟨Cτ, _, hCτ_bound⟩ := exists_const_tsum_middle_trunc_le hτ_pos hτ1
    have hsum_Xv : Summable (fun i ↦ ∫ ω, Xv i ω ^ 2 ∂μ) := by
      refine summable_of_sum_range_le (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (c := Cτ * σ2) fun N ↦ ?_
      let g : ℕ → ℝ → ℝ := fun i x ↦
        if 21 ≤ i ∧ τ * b i < |x| ∧ |x| ≤ Real.sqrt (i : ℝ)
          then x ^ 2 / ((i : ℝ) * Real.log (Real.log (i : ℝ)))
          else 0
      have hg_meas : ∀ i, Measurable (g i) := fun i ↦
        Measurable.ite
          ((MeasurableSet.const (21 ≤ i)).inter
            ((measurableSet_lt measurable_const continuous_abs.measurable).inter
              (measurableSet_le continuous_abs.measurable measurable_const)))
          ((measurable_id.pow_const 2).div_const _) measurable_const
      have hg_int : ∀ i, Integrable (fun ω ↦ g i (Y 0 ω)) μ := fun i ↦
        hY0_sq_int.mono' ((hg_meas i).comp (hY_meas 0)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            dsimp only [g]; split_ifs with h
            · have hi21_r : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h.1
              have hlli := one_lt_log_log_of_twenty_one_le_real hi21_r
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
              exact div_le_self (sq_nonneg _) (by nlinarith)
            · simp [sq_nonneg])
      have h_term_le : ∀ i, ∫ ω, Xv i ω ^ 2 ∂μ ≤ ∫ ω, g i (Y 0 ω) ∂μ := fun i ↦ by
        dsimp only [Xv, Vtilde]
        by_cases hi21 : 21 ≤ i
        · simp only [hi21, ↓reduceIte]
          have ha'_eq : a' i = a i := ha'_eq_a i (by omega)
          have hai_sq : (a i) ^ 2 = (i : ℝ) * Real.log (Real.log (i : ℝ)) := by
            dsimp only [a]
            have hi21_r : (21 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi21
            have hll := one_lt_log_log_of_twenty_one_le_real hi21_r
            exact Real.sq_sqrt (by positivity)
          have hVi_Lp : MemLp (V i) 2 μ :=
            memLp_two_of_measurable_abs_le (hV_meas i) (B := Real.sqrt (i : ℝ)) fun ω ↦ by
              dsimp only [V]
              split_ifs with h
              · exact h.2.2
              · rw [abs_zero]; exact Real.sqrt_nonneg _
          have h_var_le : ∫ ω, (V i ω - ∫ ω', V i ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, V i ω ^ 2 ∂μ := by
            have h1 := variance_eq_sub hVi_Lp
            rw [variance_eq_integral hVi_Lp.aemeasurable] at h1
            simp only [Pi.pow_apply] at h1
            change ∫ ω, (V i ω - μ[V i]) ^ 2 ∂μ ≤ _
            linarith [sq_nonneg (μ[V i])]
          have h_div_le : ∫ ω, ((V i ω - ∫ ω', V i ω' ∂μ) / a' i) ^ 2 ∂μ ≤
              (∫ ω, V i ω ^ 2 ∂μ) / (a' i) ^ 2 := by
            simp_rw [div_pow]; rw [integral_div]
            exact div_le_div_of_nonneg_right h_var_le (sq_nonneg _)
          have h_id_eq : (∫ ω, V i ω ^ 2 ∂μ) / (a' i) ^ 2 = ∫ ω, g i (Y 0 ω) ∂μ := by
            rw [ha'_eq, hai_sq, ← integral_div]
            have hpt : (fun ω ↦ V i ω ^ 2 / ((i : ℝ) * Real.log (Real.log (i : ℝ)))) =
                fun ω ↦ g i (Y i ω) := by ext ω; dsimp only [V, g]; split_ifs <;> simp
            rw [hpt]
            exact (hident i).comp (hg_meas i) |>.integral_eq
          exact h_div_le.trans_eq h_id_eq
        · simp only [hi21, ↓reduceIte, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, integral_zero]
          exact integral_nonneg fun ω ↦ by dsimp only [g]; simp [hi21]
      calc ∑ i ∈ Finset.range N, ∫ ω, Xv i ω ^ 2 ∂μ
          ≤ ∫ ω, (∑ i ∈ Finset.range N, g i (Y 0 ω)) ∂μ :=
            (Finset.sum_le_sum fun i _ ↦ h_term_le i).trans_eq
              (integral_finsetSum _ fun i _ ↦ hg_int i).symm
        _ ≤ ∫ ω, Cτ * (Y 0 ω) ^ 2 ∂μ :=
            integral_mono (integrable_finsetSum _ fun i _ ↦ hg_int i)
              (hY0_sq_int.const_mul Cτ) fun ω ↦ hCτ_bound (Y 0 ω) N
        _ = Cτ * σ2 := integral_const_mul _ _
    filter_upwards [hind_Xv.ae_exists_tendsto_sum_range_of_summable_sq hLp_Xv hmean_Xv hsum_Xv]
      with ω ⟨L, hL⟩
    have hkron := tendsto_inv_mul_sum_range_zero_of_tendsto_sum_div
      ha'_pos0 ha'_mono ha'_top hL
    refine hkron.congr' ((eventually_ge_atTop 16).mono fun n hn16 ↦ ?_)
    dsimp only; rw [ha'_eq_a n hn16]
  filter_upwards [hZ_lim, hVtilde_lim] with ω hZω hVω
  have hsum3 := (hVω.add hdrift_lim).add hZω
  simp only [add_zero] at hsum3
  refine hsum3.congr fun n ↦ ?_
  simp_rw [h_pt_decomp, Finset.sum_add_distrib]
  ring

end ProbabilityTheory
