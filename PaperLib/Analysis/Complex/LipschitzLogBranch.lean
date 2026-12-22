module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Lipschitz Logarithm Lifting and Complex Taylor Approximation

This module develops two foundational complex-analytic tools for quantitative exponential and
partition-function approximation:

1. **Quadrilateral Lipschitz logarithm-branch lifting on real normed spaces**:
   Given a nowhere-vanishing map `F : E → ℂ` on a real normed space satisfying the multiplicative
   increment condition `F x = Complex.exp α * F y` with `‖α‖ ≤ K * ‖x - y‖` for all `x, y : E`,
   `Complex.exists_lipschitzWith_exp_eq` (together with its unbundled nonnegative-real variant
   `Complex.exists_lipschitz_exp_eq`) lifts `F` to a global `K`-Lipschitz continuous logarithm
   `ψ : E → ℂ` normalized at `0` by `ψ 0 = Complex.log (F 0)`. The proof lifts `F` continuously on
   the contractible space `E` and subdivides line segments into sufficiently small increments so
   that every step has norm `< π / 2`, ruling out nonzero `2πiℤ` monodromy jumps.
2. **Complex Taylor approximation, Cauchy bounds, and Borel–Carathéodory logarithm bounds**:
   We define the degree-`k` complex Taylor polynomial `Complex.taylorSum`, establish Cauchy's
   coefficient bound `Complex.norm_iteratedDeriv_div_factorial_le_of_diffContOnCl` and
   quantitative Taylor error
   bounds `Complex.norm_sub_taylorSum_le_of_closedBall` and
   `Complex.exists_nat_norm_sub_taylorSum_le`, combine
   `TauCeti.exists_differentiableOn_eqOn_exp_comp` with `Complex.borelCaratheodory_zero` in
   `Complex.exists_holomorphic_log_branch_borelCaratheodory` and
   `Complex.exists_taylorSum_relApprox_of_nonvanishing` to achieve `O(log log M - log ε)` degree
   bounds for relative approximation of nonvanishing holomorphic functions, prove the triangular
   iterated-derivative recurrence `Complex.iteratedDeriv_comp_exp_succ`, and supply the holomorphic
   domain reduction `Complex.differentiableOn_comp_map_closedBall`.

## Main declarations

* `Complex.exists_lipschitzWith_exp_eq`, `Complex.exists_lipschitz_exp_eq`,
  `Complex.exists_lipschitzWith_exp_eq_euclidean_witness`: global Lipschitz logarithm-branch
  lifting on real normed spaces and nontrivial witness on `EuclideanSpace ℝ (Fin 2)`.
* `Complex.taylorSum`, `Complex.taylorSum_def`, `Complex.taylorSum_self`,
  `Complex.taylorSum_zero`, `Complex.taylorSum_succ`: complex Taylor polynomials and basic
  identities.
* `Complex.norm_iteratedDeriv_div_factorial_le_of_diffContOnCl`,
  `Complex.norm_iteratedDeriv_div_factorial_le_of_differentiableOn`,
  `Complex.norm_sub_taylorSum_le_of_closedBall`, `Complex.exists_nat_norm_sub_taylorSum_le`:
  Cauchy coefficient bounds and additive Taylor approximation on closed discs.
* `Complex.exists_holomorphic_log_branch_borelCaratheodory`,
  `Complex.exists_taylorSum_relApprox_of_nonvanishing`, `Complex.norm_exp_taylorSum_sub_le`:
  holomorphic logarithm branches with Borel–Carathéodory bounds and logarithmic-degree relative
  approximation.
* `Complex.iteratedDeriv_comp_exp_succ`: triangular recurrence for iterated derivatives of
  `Complex.exp ∘ f` at `0`.
* `Complex.differentiableOn_comp_map_closedBall`,
  `Complex.exists_taylorSum_relApprox_comp_closedBall`,
  `Complex.exists_taylorSum_relApprox_witness`: holomorphic domain reduction and non-vacuity
  witness.

## References

* Alexander Barvinok, *Computing Gaussian and exponential integrals in ${\Bbb R}^n$*,
  arXiv:2606.23556 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric Real Set Topology
open scoped NNReal

/-! ### Quadrilateral Lipschitz logarithm-branch lifting -/

private lemma continuous_of_exists_exp_mul_le {E : Type*} [NormedAddCommGroup E]
    {F : E → ℂ} {K : ℝ≥0}
    (hquad : ∀ x y : E, ∃ α : ℂ, F x = Complex.exp α * F y ∧ ‖α‖ ≤ (K : ℝ) * ‖x - y‖) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hK1 : 0 < (K : ℝ) + 1 := by positivity
  have hFx1 : 0 < ‖F x‖ + 1 := by positivity
  refine ⟨min (1 / ((K : ℝ) + 1)) (ε / (2 * ((K : ℝ) + 1) * (‖F x‖ + 1))), by positivity, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  obtain ⟨α, hα, hα_norm⟩ := hquad y x
  have hα_le_one : ‖α‖ ≤ 1 := by
    calc ‖α‖ ≤ (K : ℝ) * ‖y - x‖ := hα_norm
      _ ≤ ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) := by
        gcongr
        · linarith
        · exact hy.le.trans (min_le_left _ _)
      _ = 1 := mul_one_div_cancel hK1.ne'
  have hdiff : F y - F x = (Complex.exp α - 1) * F x := by
    rw [hα]
    ring
  calc ‖F y - F x‖
      = ‖(Complex.exp α - 1) * F x‖ := by rw [hdiff]
    _ = ‖Complex.exp α - 1‖ * ‖F x‖ := norm_mul _ _
    _ ≤ (2 * ‖α‖) * ‖F x‖ := by
      gcongr
      exact Complex.norm_exp_sub_one_le hα_le_one
    _ ≤ 2 * ((K : ℝ) * ‖y - x‖) * ‖F x‖ := by gcongr
    _ < 2 * ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * (‖F x‖ + 1))) * (‖F x‖ + 1) := by
      have hy2 : ‖y - x‖ < ε / (2 * ((K : ℝ) + 1) * (‖F x‖ + 1)) :=
        hy.trans_le (min_le_right _ _)
      calc 2 * ((K : ℝ) * ‖y - x‖) * ‖F x‖
          ≤ 2 * (((K : ℝ) + 1) * ‖y - x‖) * (‖F x‖ + 1) := by
            gcongr <;> linarith
        _ < 2 * (((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * (‖F x‖ + 1)))) * (‖F x‖ + 1) := by
            gcongr
        _ = 2 * ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * (‖F x‖ + 1))) * (‖F x‖ + 1) := by
            ring
    _ = ε := by
      field_simp

private lemma lipschitzWith_of_continuous_exp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E → ℂ} {F : E → ℂ} {K : ℝ≥0}
    (hψ : Continuous ψ) (hF_ne : ∀ x, F x ≠ 0) (hexp : ∀ x, Complex.exp (ψ x) = F x)
    (hquad : ∀ x y : E, ∃ α : ℂ, F x = Complex.exp α * F y ∧ ‖α‖ ≤ (K : ℝ) * ‖x - y‖) :
    LipschitzWith K ψ := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  let γ : ℝ → E := fun s ↦ (1 - s) • x + s • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_sub : ∀ s t : ℝ, γ t - γ s = (t - s) • (y - x) := by
    intro s t
    simp only [γ]
    module
  have huc : UniformContinuousOn (ψ ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hψ.comp hγ_cont).continuousOn
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (Real.pi / 2)
    (div_pos Real.pi_pos two_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) ((K : ℝ) * ‖y - x‖ / (Real.pi / 2)))
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
    have h1 : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith [le_max_left (1 / δ) ((K : ℝ) * ‖y - x‖ / (Real.pi / 2))]
  have hN_inv_lt : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) :=
      (le_max_left (1 / δ) ((K : ℝ) * ‖y - x‖ / (Real.pi / 2))).trans_lt hN
    exact (one_div_lt hδ hN_pos_real).mp h1
  have hK_step_lt : (K : ℝ) * ‖y - x‖ / (N : ℝ) < Real.pi / 2 := by
    have h2 : (K : ℝ) * ‖y - x‖ / (Real.pi / 2) < (N : ℝ) :=
      (le_max_right (1 / δ) ((K : ℝ) * ‖y - x‖ / (Real.pi / 2))).trans_lt hN
    exact (div_lt_iff₀ hN_pos_real).mpr
      ((div_lt_iff₀ (div_pos Real.pi_pos two_pos)).mp h2 |>.trans_eq (mul_comm _ _))
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hs_mem : ∀ k ≤ N, s k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨div_nonneg (Nat.cast_nonneg k) hN_pos_real.le, ?_⟩
    exact (div_le_one hN_pos_real).mpr (Nat.cast_le.mpr hk)
  have hstep : ∀ k ∈ Finset.range N,
      ‖ψ (γ (s (k + 1))) - ψ (γ (s k))‖ ≤ ((K : ℝ) / (N : ℝ)) * ‖y - x‖ := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hsk0 : s k ∈ Set.Icc (0 : ℝ) 1 := hs_mem k hk_lt.le
    have hsk1 : s (k + 1) ∈ Set.Icc (0 : ℝ) 1 := hs_mem (k + 1) hk_lt
    have hs_diff : s (k + 1) - s k = 1 / (N : ℝ) := by
      simp only [s, Nat.cast_add, Nat.cast_one]
      ring
    have hdist_s : dist (s (k + 1)) (s k) < δ := by
      rw [Real.dist_eq, hs_diff, abs_of_pos (one_div_pos.mpr hN_pos_real)]
      exact hN_inv_lt
    have hψ_step : ‖ψ (γ (s (k + 1))) - ψ (γ (s k))‖ < Real.pi / 2 := by
      rw [← dist_eq_norm]
      exact hδ_unif (s (k + 1)) hsk1 (s k) hsk0 hdist_s
    obtain ⟨α, hα, hα_norm⟩ := hquad (γ (s (k + 1))) (γ (s k))
    have hα_bound : ‖α‖ ≤ ((K : ℝ) / (N : ℝ)) * ‖y - x‖ := by
      calc ‖α‖ ≤ (K : ℝ) * ‖γ (s (k + 1)) - γ (s k)‖ := hα_norm
        _ = (K : ℝ) * ‖(s (k + 1) - s k) • (y - x)‖ := by rw [hγ_sub]
        _ = (K : ℝ) * (|s (k + 1) - s k| * ‖y - x‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ = (K : ℝ) * ((1 / (N : ℝ)) * ‖y - x‖) := by
          rw [hs_diff, abs_of_pos (one_div_pos.mpr hN_pos_real)]
        _ = ((K : ℝ) / (N : ℝ)) * ‖y - x‖ := by ring
    have hα_lt : ‖α‖ < Real.pi / 2 := by
      calc ‖α‖ ≤ ((K : ℝ) / (N : ℝ)) * ‖y - x‖ := hα_bound
        _ = (K : ℝ) * ‖y - x‖ / (N : ℝ) := by ring
        _ < Real.pi / 2 := hK_step_lt
    have hexp_one : Complex.exp (ψ (γ (s (k + 1))) - ψ (γ (s k)) - α) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, hexp, hexp, hα]
      have hFk : F (γ (s k)) ≠ 0 := hF_ne (γ (s k))
      have hαe : Complex.exp α ≠ 0 := Complex.exp_ne_zero α
      field_simp
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hm_norm : ‖(m : ℂ) * (2 * ↑Real.pi * Complex.I)‖ < Real.pi := by
      rw [← hm]
      calc ‖ψ (γ (s (k + 1))) - ψ (γ (s k)) - α‖
          ≤ ‖ψ (γ (s (k + 1))) - ψ (γ (s k))‖ + ‖α‖ := norm_sub_le _ _
        _ < Real.pi / 2 + Real.pi / 2 := add_lt_add hψ_step hα_lt
        _ = Real.pi := add_halves Real.pi
    have hm_abs : |(m : ℝ)| * (2 * Real.pi) < Real.pi := by
      simpa [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] using hm_norm
    have hm_zero : m = 0 := by
      have hm_lt_one : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hm_lt_one)
    have hψ_eq_α : ψ (γ (s (k + 1))) - ψ (γ (s k)) = α := by
      rw [hm_zero, Int.cast_zero, zero_mul] at hm
      exact sub_eq_zero.mp hm
    rw [hψ_eq_α]
    exact hα_bound
  have hγ0 : γ (s 0) = x := by
    simp [γ, s]
  have hγ1 : γ (s N) = y := by
    simp [γ, s, div_self hN_pos_real.ne']
  have htelescope : ψ y - ψ x =
      ∑ k ∈ Finset.range N, (ψ (γ (s (k + 1))) - ψ (γ (s k))) := by
    rw [Finset.sum_range_sub (fun k ↦ ψ (γ (s k))) N, hγ1, hγ0]
  calc ‖ψ x - ψ y‖
      = ‖ψ y - ψ x‖ := norm_sub_rev _ _
    _ = ‖∑ k ∈ Finset.range N, (ψ (γ (s (k + 1))) - ψ (γ (s k)))‖ := by rw [htelescope]
    _ ≤ ∑ k ∈ Finset.range N, ‖ψ (γ (s (k + 1))) - ψ (γ (s k))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, ((K : ℝ) / (N : ℝ)) * ‖y - x‖ := Finset.sum_le_sum hstep
    _ = (N : ℝ) * (((K : ℝ) / (N : ℝ)) * ‖y - x‖) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (K : ℝ) * ‖y - x‖ := by
      field_simp
    _ = (K : ℝ) * ‖x - y‖ := by rw [norm_sub_rev]

/-- If a nowhere-vanishing map `F : E → ℂ` on a real normed space satisfies the multiplicative
increment condition `F x = Complex.exp α * F y` with `‖α‖ ≤ K * ‖x - y‖` for all `x, y : E`,
then `F` admits a global `K`-Lipschitz continuous logarithm `ψ : E → ℂ` normalized by
`ψ 0 = Complex.log (F 0)` and `Complex.exp (ψ x) = F x` for all `x : E`. -/
theorem exists_lipschitzWith_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} {K : ℝ≥0} (hF0 : F 0 ≠ 0)
    (hquad : ∀ x y : E,
      ∃ α : ℂ, F x = Complex.exp α * F y ∧ ‖α‖ ≤ (K : ℝ) * ‖x - y‖) :
    ∃ ψ : E → ℂ, LipschitzWith K ψ ∧ ψ 0 = Complex.log (F 0) ∧
      ∀ x, Complex.exp (ψ x) = F x := by
  have hF_ne : ∀ x : E, F x ≠ 0 := by
    intro x
    obtain ⟨α, hα, _⟩ := hquad x 0
    rw [hα]
    exact mul_ne_zero (Complex.exp_ne_zero α) hF0
  have hF_cont : Continuous F := continuous_of_exists_exp_mul_le hquad
  have hsc : IsSimplyConnected (Set.univ : Set E) :=
    have : ContractibleSpace (Set.univ : Set E) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  have hF_not_mem : (0 : ℂ) ∉ F '' Set.univ := by
    rintro ⟨x, -, hx⟩
    exact hF_ne x hx
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hF_cont.continuousOn hF_not_mem
  have hψ₀_cont' : Continuous ψ₀ := continuousOn_univ.mp hψ₀_cont
  let ψ : E → ℂ := fun x ↦ ψ₀ x + (Complex.log (F 0) - ψ₀ 0)
  have hψ_cont : Continuous ψ := hψ₀_cont'.add continuous_const
  have hψ_zero : ψ 0 = Complex.log (F 0) := by
    simp [ψ]
  have hψ_exp : ∀ x : E, Complex.exp (ψ x) = F x := by
    intro x
    have h0 : Complex.exp (ψ₀ 0) = F 0 := hψ₀_exp (Set.mem_univ 0)
    have hx : Complex.exp (ψ₀ x) = F x := hψ₀_exp (Set.mem_univ x)
    simp only [ψ, Complex.exp_add, Complex.exp_sub, Complex.exp_log hF0, h0, hx]
    field_simp
  exact ⟨ψ, lipschitzWith_of_continuous_exp_eq hψ_cont hF_ne hψ_exp hquad, hψ_zero, hψ_exp⟩

/-- Unbundled nonnegative-real version of `Complex.exists_lipschitzWith_exp_eq`: for `0 ≤ K`,
if `F : E → ℂ` satisfies `F 0 ≠ 0` and `F x = Complex.exp α * F y` with `‖α‖ ≤ K * ‖x - y‖`
for all `x, y : E`, then there exists `ψ : E → ℂ` with `‖ψ x - ψ y‖ ≤ K * ‖x - y‖`,
`ψ 0 = Complex.log (F 0)`, and `Complex.exp (ψ x) = F x`. -/
theorem exists_lipschitz_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} {K : ℝ} (hK : 0 ≤ K) (hF0 : F 0 ≠ 0)
    (hquad : ∀ x y : E, ∃ α : ℂ, F x = Complex.exp α * F y ∧ ‖α‖ ≤ K * ‖x - y‖) :
    ∃ ψ : E → ℂ, (∀ x y : E, ‖ψ x - ψ y‖ ≤ K * ‖x - y‖) ∧
      ψ 0 = Complex.log (F 0) ∧ ∀ x, Complex.exp (ψ x) = F x := by
  let K₀ : ℝ≥0 := ⟨K, hK⟩
  obtain ⟨ψ, hLip, h0, hexp⟩ := exists_lipschitzWith_exp_eq (K := K₀) hF0 hquad
  exact ⟨ψ, fun x y ↦ hLip.norm_sub_le x y, h0, hexp⟩

/-- Nontrivial benchmark witness on `EuclideanSpace ℝ (Fin 2)` for
`Complex.exists_lipschitzWith_exp_eq`: the non-constant-modulus map
`x ↦ 2 + Complex.exp (Complex.I * ((x 0 : ℂ) + (x 1 : ℂ)))` admits a global `2`-Lipschitz
logarithm branch normalized at `0` by `Complex.log 3`. -/
theorem exists_lipschitzWith_exp_eq_euclidean_witness :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℂ,
      LipschitzWith 2 ψ ∧ ψ 0 = Complex.log 3 ∧
        ∀ x, Complex.exp (ψ x) =
          (2 : ℂ) + Complex.exp (Complex.I * ((x 0 : ℂ) + (x 1 : ℂ))) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ (2 : ℂ) + Complex.exp (Complex.I * ((x 0 : ℂ) + (x 1 : ℂ)))
  have hF0 : F 0 ≠ 0 := by
    have hval : F 0 = 3 := by
      simp only [F, PiLp.zero_apply, Complex.ofReal_zero, add_zero, mul_zero, Complex.exp_zero]
      norm_num
    rw [hval]
    norm_num
  have hre : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ (F x).re := by
    intro x
    have hcos : -1 ≤ Real.cos (x 0 + x 1) := Real.neg_one_le_cos _
    have hF_re : (F x).re = 2 + Real.cos (x 0 + x 1) := by
      simp only [F, Complex.add_re]
      rw [show (2 : ℂ).re = 2 by rfl,
        show Complex.I * ((x 0 : ℂ) + (x 1 : ℂ)) = ((x 0 + x 1 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    linarith
  have hlog_lip :
      ∀ z w : ℂ, 1 ≤ z.re → 1 ≤ w.re → ‖Complex.log z - Complex.log w‖ ≤ ‖z - w‖ := by
    intro z w hz hw
    let S : Set ℂ := {u : ℂ | 1 ≤ u.re}
    have hS_conv : Convex ℝ S := convex_halfSpace_re_ge 1
    have hdiff : ∀ u ∈ S, DifferentiableAt ℂ Complex.log u := by
      intro u hu
      have hu_slit : u ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [show 1 ≤ u.re from hu]))
      exact Complex.differentiableAt_log hu_slit
    have hderiv : ∀ u ∈ S, ‖deriv Complex.log u‖ ≤ (1 : ℝ) := by
      intro u hu
      have hu_slit : u ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [show 1 ≤ u.re from hu]))
      have hu_norm : 1 ≤ ‖u‖ := (by linarith [show 1 ≤ u.re from hu] : 1 ≤ u.re).trans
        (Complex.re_le_norm u)
      rw [Complex.deriv_log hu_slit, norm_inv]
      exact inv_le_one_of_one_le₀ hu_norm
    simpa only [one_mul] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hS_conv hw hz
  have hexp_lip : ∀ u v : ℝ,
      ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
    intro u v
    let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      simpa [g, mul_comm] using hlin.cexp
    have hg_norm : ∀ t : ℝ, ‖deriv g t‖ ≤ (1 : ℝ) := by
      intro t
      rw [(hg_deriv t).deriv, norm_mul, Complex.norm_I, one_mul,
        show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    simpa [g, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hg_deriv t).differentiableAt)
        (fun t _ ↦ hg_norm t) convex_univ (Set.mem_univ v) (Set.mem_univ u)
  have hquad : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ∃ α : ℂ, F x = Complex.exp α * F y ∧ ‖α‖ ≤ ((2 : ℝ≥0) : ℝ) * ‖x - y‖ := by
    intro x y
    have hFx_ne : F x ≠ 0 := by
      intro h0
      have h1 : 1 ≤ (F x).re := hre x
      rw [h0, Complex.zero_re] at h1
      linarith
    have hFy_ne : F y ≠ 0 := by
      intro h0
      have h1 : 1 ≤ (F y).re := hre y
      rw [h0, Complex.zero_re] at h1
      linarith
    refine ⟨Complex.log (F x) - Complex.log (F y), ?_, ?_⟩
    · rw [Complex.exp_sub, Complex.exp_log hFx_ne, Complex.exp_log hFy_ne, div_mul_cancel₀ _ hFy_ne]
    · have hF_diff : F x - F y =
          Complex.exp (Complex.I * ((x 0 + x 1 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((y 0 + y 1 : ℝ) : ℂ)) := by
        simp only [F]
        push_cast
        ring
      have hcoord0 : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have hcoord1 : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
      calc ‖Complex.log (F x) - Complex.log (F y)‖
          ≤ ‖F x - F y‖ := hlog_lip (F x) (F y) (hre x) (hre y)
        _ = ‖Complex.exp (Complex.I * ((x 0 + x 1 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((y 0 + y 1 : ℝ) : ℂ))‖ := by rw [hF_diff]
        _ ≤ |(x 0 + x 1) - (y 0 + y 1)| := hexp_lip (x 0 + x 1) (y 0 + y 1)
        _ = |(x 0 - y 0) + (x 1 - y 1)| := by ring_nf
        _ ≤ |x 0 - y 0| + |x 1 - y 1| := abs_add_le _ _
        _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add hcoord0 hcoord1
        _ = ((2 : ℝ≥0) : ℝ) * ‖x - y‖ := by norm_num; ring
  obtain ⟨ψ, hLip, h0, hexp⟩ := exists_lipschitzWith_exp_eq (K := (2 : ℝ≥0)) hF0 hquad
  have hlog3 : Complex.log (F 0) = Complex.log 3 := by
    have hval : F 0 = 3 := by
      simp only [F, PiLp.zero_apply, Complex.ofReal_zero, add_zero, mul_zero, Complex.exp_zero]
      norm_num
    rw [hval]
  exact ⟨ψ, hLip, h0.trans hlog3, hexp⟩

/-! ### Complex Taylor polynomial approximation and Borel–Carathéodory bounds -/

/-- The degree-`k` complex Taylor polynomial of `f : ℂ → ℂ` centered at `c` evaluated at `z`:
`∑ l ∈ Finset.range (k + 1), (iteratedDeriv l f c / (Nat.factorial l : ℂ)) * (z - c) ^ l`. -/
noncomputable def taylorSum (k : ℕ) (f : ℂ → ℂ) (c z : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (k + 1),
    (iteratedDeriv l f c / (Nat.factorial l : ℂ)) * (z - c) ^ l

/-- Definitional formula for `Complex.taylorSum`. -/
theorem taylorSum_def (k : ℕ) (f : ℂ → ℂ) (c z : ℂ) :
    taylorSum k f c z =
      ∑ l ∈ Finset.range (k + 1),
        (iteratedDeriv l f c / (Nat.factorial l : ℂ)) * (z - c) ^ l :=
  rfl

/-- Evaluating `Complex.taylorSum k f c` at the expansion center `c` returns `f c`. -/
@[simp]
theorem taylorSum_self (k : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    taylorSum k f c c = f c := by
  rw [taylorSum_def, Finset.sum_range_succ']
  simp

/-- The degree-`0` Taylor polynomial `Complex.taylorSum 0 f c z` is the constant `f c`. -/
@[simp]
theorem taylorSum_zero (f : ℂ → ℂ) (c z : ℂ) :
    taylorSum 0 f c z = f c := by
  simp [taylorSum_def]

/-- Recurrence relation for `Complex.taylorSum` from degree `k` to `k + 1`. -/
theorem taylorSum_succ (k : ℕ) (f : ℂ → ℂ) (c z : ℂ) :
    taylorSum (k + 1) f c z =
      taylorSum k f c z +
        (iteratedDeriv (k + 1) f c / (Nat.factorial (k + 1) : ℂ)) * (z - c) ^ (k + 1) := by
  rw [taylorSum_def, taylorSum_def, Finset.sum_range_succ]

/-- Cauchy coefficient bound on `Metric.closedBall 0 ρ`: if `0 < ρ`, `f` is complex
differentiable on `Metric.ball 0 ρ` and continuous on its closure, and `‖f z‖ ≤ M` on
`Metric.closedBall 0 ρ`, then `‖iteratedDeriv l f 0 / (Nat.factorial l : ℂ)‖ ≤ M / ρ ^ l`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_diffContOnCl {f : ℂ → ℂ} {ρ M : ℝ}
    (l : ℕ)
    (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M) :
    ‖iteratedDeriv l f 0 / (Nat.factorial l : ℂ)‖ ≤ M / ρ ^ l := by
  have hcauchy : ‖iteratedDeriv l f 0‖ ≤ (Nat.factorial l : ℝ) * M / ρ ^ l :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
      (fun z hz ↦ hM z (Metric.sphere_subset_closedBall hz))
  have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  rw [norm_div, Complex.norm_natCast]
  calc ‖iteratedDeriv l f 0‖ / (Nat.factorial l : ℝ)
      ≤ ((Nat.factorial l : ℝ) * M / ρ ^ l) / (Nat.factorial l : ℝ) :=
        div_le_div_of_nonneg_right hcauchy hfac_pos.le
    _ = M / ρ ^ l := by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hfac_pos.ne']

/-- Variant of `Complex.norm_iteratedDeriv_div_factorial_le_of_diffContOnCl` assuming
complex differentiability on the closed disc `Metric.closedBall 0 ρ`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_differentiableOn {f : ℂ → ℂ} {ρ M : ℝ}
    (l : ℕ) (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M) :
    ‖iteratedDeriv l f 0 / (Nat.factorial l : ℂ)‖ ≤ M / ρ ^ l := by
  have hcl : DiffContOnCl ℂ f (Metric.ball 0 ρ) :=
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono (by rw [closure_ball (0 : ℂ) hρ.ne'])⟩
  exact norm_iteratedDeriv_div_factorial_le_of_diffContOnCl l hρ hcl hM

/-- Quantitative Taylor remainder bound at `1` on a closed disc of radius `ρ > 1`: if `0 ≤ M`,
`f` is complex differentiable on `Metric.ball 0 ρ` and continuous on its closure, and
`‖f z‖ ≤ M` on `Metric.closedBall 0 ρ`, then
`‖f 1 - taylorSum k f 0 1‖ ≤ M / ((ρ - 1) * ρ ^ k)`. -/
theorem norm_sub_taylorSum_le_of_closedBall {f : ℂ → ℂ} {ρ M : ℝ} (k : ℕ)
    (hρ : 1 < ρ) (hM0 : 0 ≤ M) (hf : DiffContOnCl ℂ f (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M) :
    ‖f 1 - taylorSum k f 0 1‖ ≤ M / ((ρ - 1) * ρ ^ k) := by
  have hρ_pos : 0 < ρ := by linarith
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hρ
  let u : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (Nat.factorial n : ℂ)
  have hu_sum : HasSum u (f 1) := by
    have hterm_eq :
        ∀ n : ℕ, ((Nat.factorial n : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n • iteratedDeriv n f 0) = u n := by
      intro n
      simp [u, div_eq_inv_mul]
    simpa only [hterm_eq] using Complex.hasSum_taylorSeries_on_ball hf.differentiableOn h1_ball
  have hu_tail : HasSum (fun l ↦ u (l + (k + 1))) (f 1 - taylorSum k f 0 1) := by
    have htail := (hasSum_nat_add_iff' (k + 1)).2 hu_sum
    have hpoly : ∑ i ∈ Finset.range (k + 1), u i = taylorSum k f 0 1 := by
      rw [taylorSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u]
    simpa only [hpoly] using htail
  have hgeom_sum : HasSum (fun l : ℕ ↦ (ρ⁻¹) ^ (l + (k + 1))) (((ρ - 1) * ρ ^ k)⁻¹) := by
    have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
    have hinv_lt_one : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    have hbase : HasSum (fun l : ℕ ↦ (ρ⁻¹) ^ (k + 1) * (ρ⁻¹) ^ l)
        ((ρ⁻¹) ^ (k + 1) * (1 - ρ⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one hinv_nonneg hinv_lt_one).mul_left ((ρ⁻¹) ^ (k + 1))
    have hval : (ρ⁻¹) ^ (k + 1) * (1 - ρ⁻¹)⁻¹ = ((ρ - 1) * ρ ^ k)⁻¹ := by
      have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
      have hρ1_ne : ρ - 1 ≠ 0 := by linarith
      calc (ρ⁻¹) ^ (k + 1) * (1 - ρ⁻¹)⁻¹
          = (ρ ^ (k + 1))⁻¹ * (ρ * (ρ - 1)⁻¹) := by
            rw [inv_pow]
            congr 1
            field_simp
        _ = (ρ * ρ ^ k)⁻¹ * (ρ * (ρ - 1)⁻¹) := by rw [pow_succ']
        _ = ((ρ - 1) * ρ ^ k)⁻¹ := by
            rw [mul_inv, mul_inv]
            field_simp
    rw [hval] at hbase
    refine hbase.congr_fun fun l ↦ ?_
    rw [← pow_add, add_comm]
  have hterm_le : ∀ l : ℕ, ‖u (l + (k + 1))‖ ≤ M * (ρ⁻¹) ^ (l + (k + 1)) := by
    intro l
    have hcb : ‖u (l + (k + 1))‖ ≤ M / ρ ^ (l + (k + 1)) :=
      norm_iteratedDeriv_div_factorial_le_of_diffContOnCl (l + (k + 1)) hρ_pos hf hM
    simpa [div_eq_mul_inv, inv_pow] using hcb
  have htail_norm_le : ‖f 1 - taylorSum k f 0 1‖ ≤ M * (((ρ - 1) * ρ ^ k)⁻¹) :=
    hu_tail.norm_le_of_bounded (hgeom_sum.mul_left M) hterm_le
  have h_inv_le : ((ρ - 1) * ρ ^ k)⁻¹ ≤ ((ρ - 1) * ρ ^ k)⁻¹ := le_rfl
  calc ‖f 1 - taylorSum k f 0 1‖
      ≤ M * (((ρ - 1) * ρ ^ k)⁻¹) := htail_norm_le
    _ ≤ M * (((ρ - 1) * ρ ^ k)⁻¹) := mul_le_mul_of_nonneg_left h_inv_le hM0
    _ = M / ((ρ - 1) * ρ ^ k) := (div_eq_mul_inv M ((ρ - 1) * ρ ^ k)).symm

/-- Logarithmic degree bound for additive Taylor approximation at `1`: for `0 < M`, `1 < ρ`,
`0 < ε`, and any degree `k ≥ Nat.ceil (Real.log (M / ((ρ - 1) * ε)) / Real.log ρ)`, the
Taylor polynomial of `f` at `0` approximates `f 1` within `ε`. -/
theorem exists_nat_norm_sub_taylorSum_le {f : ℂ → ℂ} {ρ M ε : ℝ} {k : ℕ}
    (hρ : 1 < ρ) (hM0 : 0 < M) (hε : 0 < ε)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hk : Nat.ceil (Real.log (M / ((ρ - 1) * ε)) / Real.log ρ) ≤ k) :
    ‖f 1 - taylorSum k f 0 1‖ ≤ ε := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hlog_ρ : 0 < Real.log ρ := Real.log_pos hρ
  have hratio_pos : 0 < M / ((ρ - 1) * ε) := by positivity
  have hdiv_le : Real.log (M / ((ρ - 1) * ε)) / Real.log ρ ≤ (k : ℝ) :=
    Nat.ceil_le.mp hk
  have hlog_le : Real.log (M / ((ρ - 1) * ε)) ≤ Real.log (ρ ^ k) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog_ρ).mp hdiv_le
  have hexp_le : M / ((ρ - 1) * ε) ≤ ρ ^ k := by
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hratio_pos, Real.exp_log (pow_pos hρ_pos k)] at hexp
  have hpow_pos : 0 < ρ ^ k := pow_pos hρ_pos k
  have hrem_le : M / ((ρ - 1) * ρ ^ k) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hρ1 hpow_pos)]
    have h1 : M ≤ ρ ^ k * ((ρ - 1) * ε) := (div_le_iff₀ (mul_pos hρ1 hε)).mp hexp_le
    linarith
  exact (norm_sub_taylorSum_le_of_closedBall k hρ hM0.le hf hM).trans hrem_le

/-- Holomorphic logarithm branch with Borel–Carathéodory supremum bound on the intermediate
disc `Metric.closedBall 0 ((ρ + 1) / 2)`: if `1 < ρ`, `1 < M`, `g` is complex differentiable
and nonvanishing on `Metric.closedBall 0 ρ` with `g 0 = 1` and `‖g z‖ ≤ M`, then there
exists a holomorphic branch `f` of `log ∘ g` on `Metric.ball 0 ρ` with `f 0 = 0` and
`‖f z‖ ≤ (2 * ρ + 2) / (ρ - 1) * Real.log M` for all `z ∈ Metric.closedBall 0 ((ρ + 1) / 2)`. -/
theorem exists_holomorphic_log_branch_borelCaratheodory {g : ℂ → ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (hg0 : g 0 = 1)
    (hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, g z ≠ 0 ∧ ‖g z‖ ≤ M) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) ((ρ + 1) / 2),
        ‖f z‖ ≤ (2 * ρ + 2) / (ρ - 1) * Real.log M := by
  have hρ_pos : 0 < ρ := by linarith
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) ρ) :=
    have : ContractibleSpace (Metric.ball (0 : ℂ) ρ) :=
      (convex_ball (0 : ℂ) ρ).contractibleSpace (Metric.nonempty_ball.mpr hρ_pos)
    SimplyConnectedSpace.ofContractible _
  have hg_ne : (0 : ℂ) ∉ g '' Metric.ball (0 : ℂ) ρ := by
    rintro ⟨z, hz, hz0⟩
    exact (hg_bound z (Metric.ball_subset_closedBall hz)).1 hz0
  obtain ⟨f₀, hf₀_diff, hf₀_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball
      (hg.mono Metric.ball_subset_closedBall) hg_ne
  let f : ℂ → ℂ := fun z ↦ f₀ z - f₀ 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 ρ) := hf₀_diff.sub_const (f₀ 0)
  have hf0 : f 0 = 0 := sub_self (f₀ 0)
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ_pos
  have hf₀_0_exp : Complex.exp (f₀ 0) = 1 := by
    have h := hf₀_eq h0_ball
    simpa only [Function.comp_apply, hg0] using h
  have hf_eq : Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ) := by
    intro z hz
    simp only [Function.comp_apply, f, Complex.exp_sub, hf₀_0_exp, div_one]
    exact hf₀_eq hz
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hf_re : Set.MapsTo f (Metric.ball 0 ρ) {w : ℂ | w.re ≤ Real.log M} := by
    intro z hz
    rw [Set.mem_ofPred_eq]
    have hexp_norm : Real.exp (f z).re ≤ M := by
      rw [← Complex.norm_exp, show Complex.exp (f z) = g z from hf_eq hz]
      exact (hg_bound z (Metric.ball_subset_closedBall hz)).2
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_norm
    rwa [Real.log_exp] at hlog
  refine ⟨f, hf_diff, hf0, hf_eq, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ (ρ + 1) / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hbc : ‖f z‖ ≤ 2 * Real.log M * ‖z‖ / (ρ - ‖z‖) :=
    Complex.borelCaratheodory_zero hlogM_pos hf_diff hf_re hρ_pos hz_ball hf0
  have hdenom_pos : 0 < (ρ - 1) / 2 := by linarith
  have hdenom_le : (ρ - 1) / 2 ≤ ρ - ‖z‖ := by linarith
  calc ‖f z‖
      ≤ 2 * Real.log M * ‖z‖ / (ρ - ‖z‖) := hbc
    _ ≤ 2 * Real.log M * ((ρ + 1) / 2) / ((ρ - 1) / 2) := by
        gcongr
    _ = (2 * ρ + 2) / (ρ - 1) * Real.log M := by
        have hρ1_pos : 0 < ρ - 1 := by linarith
        rw [div_mul_eq_mul_div, div_eq_div_iff hdenom_pos.ne' hρ1_pos.ne']
        ring

/-- Relative Taylor approximation of a nonvanishing holomorphic function on `Metric.closedBall 0 ρ`:
for `1 < ρ`, `1 < M`, and `0 < ε`, the normalized holomorphic logarithm branch `f` of `g` on
`Metric.ball 0 ρ` satisfies `‖f 1 - taylorSum k f 0 1‖ ≤ ε` for some degree
`k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /`
`Real.log ((ρ + 1) / 2))`. -/
theorem exists_taylorSum_relApprox_of_nonvanishing {g : ℂ → ℂ} {ρ M ε : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M) (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (hg0 : g 0 = 1)
    (hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, g z ≠ 0 ∧ ‖g z‖ ≤ M) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) g (Metric.ball 0 ρ) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
          Real.log ((ρ + 1) / 2)) ∧
        ‖f 1 - taylorSum k f 0 1‖ ≤ ε := by
  obtain ⟨f, hf_diff, hf0, hf_eq, hf_bound⟩ :=
    exists_holomorphic_log_branch_borelCaratheodory hρ hM1 hg hg0 hg_bound
  let r : ℝ := (ρ + 1) / 2
  let M' : ℝ := (2 * ρ + 2) / (ρ - 1) * Real.log M
  have hr1 : 1 < r := by
    simp only [r]
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt_ρ : r < ρ := by
    simp only [r]
    linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hM'_pos : 0 < M' := by
    simp only [M']
    have hnum : 0 < 2 * ρ + 2 := by linarith
    have hden : 0 < ρ - 1 := by linarith
    positivity
  have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) ρ :=
    Metric.closedBall_subset_ball hr_lt_ρ
  have hf_cl : DiffContOnCl ℂ f (Metric.ball 0 r) :=
    ⟨hf_diff.mono (Metric.ball_subset_ball hr_lt_ρ.le),
      hf_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) hr_pos.ne']; exact hcb_sub)⟩
  have hratio_eq : M' / ((r - 1) * ε) =
      (4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε) := by
    simp only [M', r]
    have hρ1_pos : 0 < ρ - 1 := by linarith
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  let k : ℕ := Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
    Real.log ((ρ + 1) / 2))
  have hk_le : Nat.ceil (Real.log (M' / ((r - 1) * ε)) / Real.log r) ≤ k := by
    rw [hratio_eq]
  exact ⟨f, hf_diff, hf0, hf_eq, k, le_rfl,
    exists_nat_norm_sub_taylorSum_le hr1 hM'_pos hε hf_cl hf_bound hk_le⟩

/-- Multiplicative relative-error bound for the exponential of a Taylor approximation: if
`‖f 1 - taylorSum k f 0 1‖ ≤ ε` with `ε ≤ 1`, then
`‖Complex.exp (taylorSum k f 0 1) - Complex.exp (f 1)‖ ≤ 2 * ε * ‖Complex.exp (f 1)‖`. -/
theorem norm_exp_taylorSum_sub_le {f : ℂ → ℂ} {k : ℕ} {ε : ℝ}
    (hε : ‖f 1 - taylorSum k f 0 1‖ ≤ ε) (hε1 : ε ≤ 1) :
    ‖Complex.exp (taylorSum k f 0 1) - Complex.exp (f 1)‖ ≤
      2 * ε * ‖Complex.exp (f 1)‖ := by
  have hnorm_le_one : ‖taylorSum k f 0 1 - f 1‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact hε.trans hε1
  have hfactor : Complex.exp (taylorSum k f 0 1) - Complex.exp (f 1) =
      (Complex.exp (taylorSum k f 0 1 - f 1) - 1) * Complex.exp (f 1) := by
    rw [Complex.exp_sub]
    field_simp
  rw [hfactor, norm_mul]
  have h1 : ‖Complex.exp (taylorSum k f 0 1 - f 1) - 1‖ ≤ 2 * ε := by
    calc ‖Complex.exp (taylorSum k f 0 1 - f 1) - 1‖
        ≤ 2 * ‖taylorSum k f 0 1 - f 1‖ := Complex.norm_exp_sub_one_le hnorm_le_one
      _ = 2 * ‖f 1 - taylorSum k f 0 1‖ := by rw [norm_sub_rev]
      _ ≤ 2 * ε := by gcongr
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Triangular recurrence relating the iterated derivatives at `0` of `g = Complex.exp ∘ f`
and `f` on an open neighborhood `U` of `0`:
`iteratedDeriv (k + 1) g 0 = ∑ l ∈ Finset.range (k + 1), ...`. -/
theorem iteratedDeriv_comp_exp_succ {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : ∀ z ∈ U, Complex.exp (f z) = g z) (k : ℕ) :
    iteratedDeriv (k + 1) g 0 =
      ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) * iteratedDeriv (k + 1 - l) f 0 * iteratedDeriv l g 0 := by
  have hderiv_eq : deriv g =ᶠ[nhds 0] (fun z ↦ deriv f z * g z) := by
    filter_upwards [hU.mem_nhds h0] with z hz
    have hcomp_eq : (Complex.exp ∘ f) =ᶠ[nhds z] g :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfg
    have hfz : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hU.mem_nhds hz)
    rw [← hcomp_eq.deriv.eq_of_nhds, deriv_comp z Complex.differentiableAt_exp hfz,
      Complex.deriv_exp, hfg z hz]
    ring
  have hdf_cont : ContDiffAt ℂ k (deriv f) 0 :=
    ((hf.deriv hU).contDiffOn hU).contDiffAt (hU.mem_nhds h0)
  have hg_cont : ContDiffAt ℂ k g 0 :=
    (hg.contDiffOn hU).contDiffAt (hU.mem_nhds h0)
  rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq k, iteratedDeriv_fun_mul hdf_cont hg_cont]
  simp_rw [← iteratedDeriv_succ']
  rw [← Finset.sum_range_reflect (fun l ↦
    (Nat.choose k l : ℂ) * iteratedDeriv (l + 1) f 0 * iteratedDeriv (k - l) g 0) (k + 1)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h0_sub : k + 1 - 1 - l = k - l := by omega
  have h1 : k - l + 1 = k + 1 - l := by omega
  have h2 : k - (k - l) = l := by omega
  rw [h0_sub, Nat.choose_symm hlk, h1, h2]

/-- Domain reduction for composition `g ∘ φ` along a holomorphic map `φ` sending
`Metric.closedBall 0 ρ` into `U` with `φ 0 = 0` and `φ 1 = 1`. -/
theorem differentiableOn_comp_map_closedBall {U : Set ℂ} {g φ : ℂ → ℂ} {ρ M : ℝ}
    (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hg_bound : ∀ w ∈ U, g w ≠ 0 ∧ ‖g w‖ ≤ M)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall 0 ρ))
    (hmap : Set.MapsTo φ (Metric.closedBall 0 ρ) U)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    DifferentiableOn ℂ (g ∘ φ) (Metric.closedBall 0 ρ) ∧
      (g ∘ φ) 0 = 1 ∧ (g ∘ φ) 1 = g 1 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, (g ∘ φ) z ≠ 0 ∧ ‖(g ∘ φ) z‖ ≤ M :=
  ⟨hg.comp hφ hmap, by simp [hφ0, hg0], by simp [hφ1], fun z hz ↦ hg_bound (φ z) (hmap hz)⟩

/-- Relative Taylor approximation of `g 1` via a holomorphic map `φ` sending
`Metric.closedBall 0 ρ` into a domain `U` on which `g` is holomorphic, nonvanishing,
normalized by `g 0 = 1`, and bounded by `M > 1`. -/
theorem exists_taylorSum_relApprox_comp_closedBall {U : Set ℂ} {g φ : ℂ → ℂ} {ρ M ε : ℝ}
    (hρ : 1 < ρ) (hM1 : 1 < M) (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hg_bound : ∀ w ∈ U, g w ≠ 0 ∧ ‖g w‖ ≤ M)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall 0 ρ))
    (hmap : Set.MapsTo φ (Metric.closedBall 0 ρ) U)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) (g ∘ φ) (Metric.ball 0 ρ) ∧
      Complex.exp (f 1) = g 1 ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
          Real.log ((ρ + 1) / 2)) ∧
        ‖f 1 - taylorSum k f 0 1‖ ≤ ε := by
  obtain ⟨hcomp_diff, hcomp0, hcomp1, hcomp_bound⟩ :=
    differentiableOn_comp_map_closedBall hg hg0 hg_bound hφ hmap hφ0 hφ1
  obtain ⟨f, hf_diff, hf0, hf_eq, k, hk, happrox⟩ :=
    exists_taylorSum_relApprox_of_nonvanishing hρ hM1 hε hcomp_diff hcomp0 hcomp_bound
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hρ
  have hf1_eq : Complex.exp (f 1) = g 1 := by
    have h1 := hf_eq h1_ball
    change Complex.exp (f 1) = (g ∘ φ) 1 at h1
    rw [h1, hcomp1]
  exact ⟨f, hf_diff, hf0, hf_eq, hf1_eq, k, hk, happrox⟩

/-- Concrete non-vacuity benchmark witness for
`Complex.exists_taylorSum_relApprox_of_nonvanishing`
using `g z = Complex.exp z` on `Metric.closedBall 0 2` with `M = Real.exp 2`. -/
theorem exists_taylorSum_relApprox_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 2) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) Complex.exp (Metric.ball 0 2) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil (Real.log (24 / ε) / Real.log (3 / 2)) ∧
        ‖f 1 - taylorSum k f 0 1‖ ≤ ε := by
  have hρ : (1 : ℝ) < 2 := by norm_num
  have hM1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 2,
      Complex.exp z ≠ 0 ∧ ‖Complex.exp z‖ ≤ Real.exp 2 := by
    intro z hz
    refine ⟨Complex.exp_ne_zero z, ?_⟩
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  obtain ⟨f, hf_diff, hf0, hf_eq, k, hk, happrox⟩ :=
    exists_taylorSum_relApprox_of_nonvanishing hρ hM1 hε
      Complex.differentiable_exp.differentiableOn Complex.exp_zero hg_bound
  have hceil_eq :
      Nat.ceil (Real.log ((4 * ((2 : ℝ) + 1) * Real.log (Real.exp 2)) /
        (((2 : ℝ) - 1) ^ 2 * ε)) / Real.log (((2 : ℝ) + 1) / 2)) =
      Nat.ceil (Real.log (24 / ε) / Real.log (3 / 2)) := by
    rw [Real.log_exp]
    norm_num
  exact ⟨f, hf_diff, hf0, hf_eq, k, hceil_eq ▸ hk, happrox⟩

end Complex
