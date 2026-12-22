module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedDefect

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries

/-!
# Quenched Variance Bound and Gaussian Poincaré Fluctuation Bound for Extended Perturbed SK

Proves for every `1 ≤ N`, `m ≤ N`, and `β_eff ^ 2 ≤ β ^ 2`:
1. `integral_integral_sqrt_pertExtTermVar_le`: pointwise FTC in `u_p` integrated over
   `u_p ∈ [1, 2]` gives `∫ u, ∫ q, √(pertExtTermVar N m β_eff h u p q) ≤ 2`.
2. `integral_integral_abs_pertExtTermMean_sub_le`: Talagrand's derivative-monotonicity MVT +
   `variance_logSumExp_linear_le` gives `L¹` concentration of `pertExtTermMean` uniform in
   `m ≤ N` and `β_eff ^ 2 ≤ β ^ 2`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section QuenchedVarianceBound

private lemma pertHamiltonian_update_param_eq {N : ℕ} (s : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (t : ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin N → Bool) :
    pertHamiltonian s (Function.update u p t) z σ =
      pertHamiltonian s (Function.update u p 0) z σ +
        (s * pertWeight p.val * pertTermField p z σ) * t := by
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have h1 : (∑ r : Fin N, pertWeight r.val * Function.update u p t r * pertTermField r z σ) =
      pertWeight p.val * t * pertTermField p z σ +
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.val * Function.update u p t r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have h0 : (∑ r : Fin N, pertWeight r.val * Function.update u p 0 r * pertTermField r z σ) =
      0 + ∑ r ∈ Finset.univ.erase p,
          pertWeight r.val * Function.update u p 0 r * pertTermField r z σ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
      mul_zero, zero_mul]
  have her :
      (∑ r ∈ Finset.univ.erase p,
          pertWeight r.val * Function.update u p t r * pertTermField r z σ) =
        ∑ r ∈ Finset.univ.erase p,
          pertWeight r.val * Function.update u p 0 r * pertTermField r z σ :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr),
        Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [h1, h0, her]
  ring

private lemma hasDerivAt_pertExtWeight_update_param {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ)
    (p : Fin N) (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) (x : ℝ) :
    HasDerivAt
      (fun t ↦ pertExtWeight β_eff h (pertScale N) (Function.update u p t) g z σ)
      (pertExtWeight β_eff h (pertScale N) (Function.update u p x) g z σ *
        (pertScale N * pertWeight p.val * pertTermField p z (pertExtSpinRestr σ) -
          ∑ σ' : Fin (N + m) → Bool,
            pertExtWeight β_eff h (pertScale N) (Function.update u p x) g z σ' *
              (pertScale N * pertWeight p.val * pertTermField p z (pertExtSpinRestr σ'))))
      x := by
  let a : (Fin (N + m) → Bool) → ℝ :=
    fun τ ↦ pertScale N * pertWeight p.val * pertTermField p z (pertExtSpinRestr τ)
  let b : (Fin (N + m) → Bool) → ℝ := fun τ ↦
    β_eff * skHamiltonian g τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
      pertHamiltonian (pertScale N) (Function.update u p 0) z (pertExtSpinRestr τ)
  have hexp_eq (t : ℝ) (τ : Fin (N + m) → Bool) :
      Real.exp (β_eff * skHamiltonian g τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
          pertHamiltonian (pertScale N) (Function.update u p t) z (pertExtSpinRestr τ)) =
        Real.exp (b τ + a τ * t) := by
    rw [pertHamiltonian_update_param_eq]
    congr 1; dsimp only [a, b]; ring
  have hnum (τ : Fin (N + m) → Bool) :
      HasDerivAt (fun t ↦ Real.exp (b τ + a τ * t)) (Real.exp (b τ + a τ * x) * a τ) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ b τ + a τ * t) (a τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a τ)).const_add (b τ)
    simpa only [mul_comm] using hlin.exp
  have hden :
      HasDerivAt
        (fun t ↦ pertExtPartition N m β_eff h (pertScale N) (Function.update u p t) g z)
        (∑ τ : Fin (N + m) → Bool, Real.exp (b τ + a τ * x) * a τ) x := by
    have hfun :
        (fun t ↦ pertExtPartition N m β_eff h (pertScale N) (Function.update u p t) g z) =
        fun t ↦ ∑ τ : Fin (N + m) → Bool, Real.exp (b τ + a τ * t) := by
      ext t; rw [pertExtPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq t τ
    rw [hfun]
    exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt
        (fun t ↦ Real.exp (β_eff * skHamiltonian g σ +
          h * ∑ i : Fin (N + m), isingSpin (σ i) +
          pertHamiltonian (pertScale N) (Function.update u p t) z (pertExtSpinRestr σ)))
        (Real.exp (b σ + a σ * x) * a σ) x := by
    have hfun :
        (fun t ↦ Real.exp (β_eff * skHamiltonian g σ +
          h * ∑ i : Fin (N + m), isingSpin (σ i) +
          pertHamiltonian (pertScale N) (Function.update u p t) z (pertExtSpinRestr σ))) =
        fun t ↦ Real.exp (b σ + a σ * t) := funext fun t ↦ hexp_eq t σ
    rw [hfun]
    exact hnum σ
  have hz_pos := pertExtPartition_pos N m β_eff h (pertScale N) (Function.update u p x) g z
  have hdiv := hnum_σ.div hden hz_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z := pertExtPartition N m β_eff h (pertScale N) (Function.update u p x) g z
  have hw_eq (τ : Fin (N + m) → Bool) :
      pertExtWeight β_eff h (pertScale N) (Function.update u p x) g z τ =
        Real.exp (b τ + a τ * x) / Z := by
    change Real.exp _ / _ = _; rw [hexp_eq x τ]
  simp_rw [hw_eq, hexp_eq x σ, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  dsimp only [a]
  field_simp [hz_pos.ne']

lemma hasDerivAt_pertExtTermMean_update {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ pertExtTermMean N m β_eff h (Function.update u p s) p q)
      (pertScale N * pertWeight p.val *
        pertExtTermVar N m β_eff h (Function.update u p t) p q) t := by
  have hsum : HasDerivAt (fun s ↦ pertExtTermMean N m β_eff h (Function.update u p s) p q)
      (∑ σ : Fin (N + m) → Bool,
        (pertExtWeight β_eff h (pertScale N) (Function.update u p t) q.1 q.2 σ *
          (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ) -
            ∑ σ' : Fin (N + m) → Bool,
              pertExtWeight β_eff h (pertScale N) (Function.update u p t) q.1 q.2 σ' *
                (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ')))) *
          pertTermField p q.2 (pertExtSpinRestr σ)) t := by
    have hfun : (fun s ↦ pertExtTermMean N m β_eff h (Function.update u p s) p q) =
        fun s ↦ ∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) (Function.update u p s) q.1 q.2 σ *
            pertTermField p q.2 (pertExtSpinRestr σ) := rfl
    rw [hfun]
    exact HasDerivAt.fun_sum fun σ _ ↦
      (hasDerivAt_pertExtWeight_update_param β_eff h u p q.1 q.2 σ t).mul_const _
  refine hsum.congr_deriv ?_
  rw [pertExtTermVar_def]
  let w : (Fin (N + m) → Bool) → ℝ := fun σ ↦
    pertExtWeight β_eff h (pertScale N) (Function.update u p t) q.1 q.2 σ
  let M : ℝ := pertExtTermMean N m β_eff h (Function.update u p t) p q
  have hM : ∑ σ : Fin (N + m) → Bool,
      w σ * pertTermField p q.2 (pertExtSpinRestr σ) = M := rfl
  have hw1 : ∑ σ : Fin (N + m) → Bool, w σ = 1 := sum_pertExtWeight _ _ _ _ _ _
  have hinner : (∑ σ' : Fin (N + m) → Bool,
      w σ' * (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ'))) =
      pertScale N * pertWeight p.val * M := by
    calc ∑ σ', w σ' *
          (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ'))
        = pertScale N * pertWeight p.val *
            ∑ σ', w σ' * pertTermField p q.2 (pertExtSpinRestr σ') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ' _ ↦ by ring
      _ = pertScale N * pertWeight p.val * M := by rw [hM]
  change (∑ σ : Fin (N + m) → Bool,
      w σ * (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ) -
        ∑ σ' : Fin (N + m) → Bool,
          w σ' * (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ'))) *
        pertTermField p q.2 (pertExtSpinRestr σ)) =
    pertScale N * pertWeight p.val *
      ∑ σ : Fin (N + m) → Bool, w σ * (pertTermField p q.2 (pertExtSpinRestr σ) - M) ^ 2
  simp_rw [hinner]
  have hL : (∑ σ : Fin (N + m) → Bool,
      w σ * (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ) -
        pertScale N * pertWeight p.val * M) * pertTermField p q.2 (pertExtSpinRestr σ)) =
      pertScale N * pertWeight p.val *
        ((∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2) := by
    calc ∑ σ : Fin (N + m) → Bool,
          w σ * (pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr σ) -
            pertScale N * pertWeight p.val * M) * pertTermField p q.2 (pertExtSpinRestr σ)
        = pertScale N * pertWeight p.val *
            ∑ σ, (w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 -
              M * (w σ * pertTermField p q.2 (pertExtSpinRestr σ))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = pertScale N * pertWeight p.val *
            ((∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) -
              M * ∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = pertScale N * pertWeight p.val *
            ((∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2) := by
          rw [hM, sq]
  have hR : (∑ σ : Fin (N + m) → Bool,
        w σ * (pertTermField p q.2 (pertExtSpinRestr σ) - M) ^ 2) =
      (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
    calc ∑ σ : Fin (N + m) → Bool, w σ * (pertTermField p q.2 (pertExtSpinRestr σ) - M) ^ 2
        = ∑ σ, (w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 -
            2 * M * (w σ * pertTermField p q.2 (pertExtSpinRestr σ)) + M ^ 2 * w σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) -
            2 * M * (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ)) +
            M ^ 2 * ∑ σ, w σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
          rw [hM, hw1]; ring
  rw [hL, hR]

lemma pertExtTermVar_nonneg {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    0 ≤ pertExtTermVar N m β_eff h u p q := by
  rw [pertExtTermVar_def]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (pertExtWeight_nonneg _ _ _ _ _ _ _) (sq_nonneg _)

lemma monotone_pertExtTermMean_update {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    Monotone (fun t ↦ pertExtTermMean N m β_eff h (Function.update u p t) p q) :=
  monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_pertExtTermMean_update β_eff h u p q t).differentiableAt)
    (fun t ↦ by
      rw [(hasDerivAt_pertExtTermMean_update β_eff h u p q t).deriv]
      exact mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val))
        (pertExtTermVar_nonneg β_eff h _ p q))

private lemma pertTermField_abs_le_B {N m : ℕ} (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) (σ : Fin N → Bool) :
    |pertTermField p q.2 σ| ≤
      (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [abs_mul, Finset.abs_prod]
  simp [abs_isingSpin]

lemma integrable_pertExtFieldBound_sq (N m : ℕ) (p : Fin N) :
    Integrable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2)
      (pertExtGZMeasure N m) := by
  have hz_mem (α : Fin (p.val + 1) → Fin N) :
      MemLp (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        |q.2 ⟨p, α⟩|) 2 (pertExtGZMeasure N m) := by
    have hz : MemLp (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) 2
        (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      rw [pertCouplingMeasure_def]
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp
    rw [pertExtGZMeasure_def]
    exact hz.comp_measurePreserving measurePreserving_snd
  have hsum_mem :
      MemLp (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
          ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) 2 (pertExtGZMeasure N m) := by
    have hsum := memLp_finsetSum' (Finset.univ : Finset (Fin (p.val + 1) → Fin N))
      fun α _ ↦ hz_mem α
    have hsum' :
        MemLp (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) 2 (pertExtGZMeasure N m) := by
      rw [show (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) =
          ∑ α : Fin (p.val + 1) → Fin N, fun q ↦ |q.2 ⟨p, α⟩| by ext q; simp]
      exact hsum
    exact hsum'.const_mul _
  exact hsum_mem.integrable_sq

lemma pertExtTermVar_le_bound_sq {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    pertExtTermVar N m β_eff h u p q ≤
      ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2 := by
  set B : ℝ := (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
    ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|
  set w : (Fin (N + m) → Bool) → ℝ := fun σ ↦
    pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ
  set M : ℝ := pertExtTermMean N m β_eff h u p q
  have hM : ∑ σ : Fin (N + m) → Bool,
      w σ * pertTermField p q.2 (pertExtSpinRestr σ) = M := rfl
  have hw1 : ∑ σ : Fin (N + m) → Bool, w σ = 1 := sum_pertExtWeight _ _ _ _ _ _
  have hexp : pertExtTermVar N m β_eff h u p q =
      (∑ σ : Fin (N + m) → Bool,
        w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
    rw [pertExtTermVar_def]
    calc ∑ σ : Fin (N + m) → Bool, w σ * (pertTermField p q.2 (pertExtSpinRestr σ) - M) ^ 2
        = ∑ σ, (w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 -
            2 * M * (w σ * pertTermField p q.2 (pertExtSpinRestr σ)) + M ^ 2 * w σ) :=
          Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) -
            2 * M * (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ)) +
            M ^ 2 * ∑ σ, w σ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ σ, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2) - M ^ 2 := by
          rw [hM, hw1]; ring
  calc pertExtTermVar N m β_eff h u p q
      ≤ ∑ σ : Fin (N + m) → Bool, w σ * pertTermField p q.2 (pertExtSpinRestr σ) ^ 2 := by
        rw [hexp]; linarith [sq_nonneg M]
    _ ≤ ∑ σ : Fin (N + m) → Bool, w σ * B ^ 2 := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
          (pertExtWeight_nonneg _ _ _ _ _ _ _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (pertTermField_abs_le_B p q (pertExtSpinRestr σ)) 2
    _ = B ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma continuous_pertExtWeight_u (N m : ℕ) (β_eff h s : ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) :
    Continuous (fun u : Fin N → ℝ ↦ pertExtWeight β_eff h s u g z σ) := by
  have hnum (τ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
      Real.exp (β_eff * skHamiltonian g τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
        pertHamiltonian s u z (pertExtSpinRestr τ))) := by
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
      (continuous_const.mul (continuous_apply q)).mul continuous_const)
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
  exact (pertExtPartition_pos N m β_eff h s u g z).ne'

lemma continuous_pertExtTermMean_slice (N m : ℕ) (β_eff h : ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ pertExtTermMean N m β_eff h u p q) := by
  simp_rw [pertExtTermMean_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pertExtWeight_u N m β_eff h (pertScale N) q.1 q.2 σ).mul continuous_const

lemma continuous_pertExtTermVar_slice (N m : ℕ) (β_eff h : ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦ pertExtTermVar N m β_eff h u p q) := by
  simp_rw [pertExtTermVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pertExtWeight_u N m β_eff h (pertScale N) q.1 q.2 σ).mul
      ((continuous_const.sub (continuous_pertExtTermMean_slice N m β_eff h p q)).pow 2)

private lemma continuous_pertExtTermVar_q (N m : ℕ) (β_eff h : ℝ) (p : Fin N)
    (u : Fin N → ℝ) :
    Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pertExtTermVar N m β_eff h u p q) := by
  simp_rw [pertExtTermVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pertExtWeight_gz N m β_eff h (pertScale N) u σ).mul
      ((((continuous_pertTermField p (pertExtSpinRestr σ)).comp continuous_snd).sub
        (continuous_pertExtTermMean N m β_eff h u p)).pow 2)

lemma aesm_pertExtTermMean_slice (N m : ℕ) (β_eff h : ℝ) (p : Fin N) (u : Fin N → ℝ) :
    AEStronglyMeasurable (fun q ↦ pertExtTermMean N m β_eff h u p q) (pertExtGZMeasure N m) :=
  (continuous_pertExtTermMean N m β_eff h u p).aestronglyMeasurable

lemma aesm_pertExtTermVar_slice (N m : ℕ) (β_eff h : ℝ) (p : Fin N) (u : Fin N → ℝ) :
    AEStronglyMeasurable (fun q ↦ pertExtTermVar N m β_eff h u p q) (pertExtGZMeasure N m) :=
  (continuous_pertExtTermVar_q N m β_eff h p u).aestronglyMeasurable

private lemma continuous_pertExtWeight_update_tq {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ)
    (p : Fin N) (σ : Fin (N + m) → Bool) :
    Continuous
      (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
        pertExtWeight β_eff h (pertScale N) (Function.update u p x.1) x.2.1 x.2.2 σ) := by
  have hnum (τ : Fin (N + m) → Bool) :
      Continuous
        (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
          Real.exp (β_eff * skHamiltonian x.2.1 τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
            pertHamiltonian (pertScale N) (Function.update u p x.1) x.2.2
              (pertExtSpinRestr τ))) := by
    refine Real.continuous_exp.comp ?_
    have h1 : Continuous
        (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
          β_eff * skHamiltonian x.2.1 τ) := by
      simp_rw [skHamiltonian_def]
      exact continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ
        fun k _ ↦ (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).mul
          continuous_const).mul continuous_const))
    have h2 : Continuous
        (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
          pertHamiltonian (pertScale N) (Function.update u p x.1) x.2.2
            (pertExtSpinRestr τ)) := by
      have heq :
          (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
            pertHamiltonian (pertScale N) (Function.update u p x.1) x.2.2
              (pertExtSpinRestr τ)) =
          fun x ↦ pertHamiltonian (pertScale N) (Function.update u p 0) x.2.2
              (pertExtSpinRestr τ) +
            (pertScale N * pertWeight p.val *
              pertTermField p x.2.2 (pertExtSpinRestr τ)) * x.1 := by
        ext x; exact pertHamiltonian_update_param_eq _ u p x.1 x.2.2 (pertExtSpinRestr τ)
      rw [heq]
      have h0 : Continuous
          (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
            pertHamiltonian (pertScale N) (Function.update u p 0) x.2.2
              (pertExtSpinRestr τ)) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
          continuous_const.mul ((continuous_pertTermField q (pertExtSpinRestr τ)).comp
            (continuous_snd.comp continuous_snd)))
      exact h0.add ((continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr τ)).comp
        (continuous_snd.comp continuous_snd))).mul continuous_fst)
    exact (h1.add continuous_const).add h2
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun x ↦ ?_
  exact (pertExtPartition_pos N m β_eff h (pertScale N)
    (Function.update u p x.1) x.2.1 x.2.2).ne'

private lemma continuous_pertExtTermVar_update_tq {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ)
    (p : Fin N) :
    Continuous
      (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
        pertExtTermVar N m β_eff h (Function.update u p x.1) p x.2) := by
  have hm : Continuous
      (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
        pertExtTermMean N m β_eff h (Function.update u p x.1) p x.2) := by
    simp_rw [pertExtTermMean_def]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      (continuous_pertExtWeight_update_tq β_eff h u p σ).mul
        ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
          (continuous_snd.comp continuous_snd))
  simp_rw [pertExtTermVar_def]
  exact continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pertExtWeight_update_tq β_eff h u p σ).mul
      ((((continuous_pertTermField p (pertExtSpinRestr σ)).comp
        (continuous_snd.comp continuous_snd)).sub hm).pow 2)

private lemma continuous_function_update_param {N : ℕ} (u : Fin N → ℝ) (p : Fin N) :
    Continuous (fun t : ℝ ↦ Function.update u p t) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = p
  · rw [hj]
    exact continuous_id.congr (fun t ↦ (Function.update_self p t u).symm)
  · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t u).symm)

private lemma integral_pertExtTermMean_update_sub_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N) :
    (∫ q, pertExtTermMean N m β_eff h (Function.update u p 2) p q ∂pertExtGZMeasure N m) -
      (∫ q, pertExtTermMean N m β_eff h (Function.update u p 1) p q ∂pertExtGZMeasure N m) ≤
      4 * (pertScale N * pertWeight p.val) := by
  rw [integral_pertExtTermMean_eq hN m β_eff h (Function.update u p 2) p,
    integral_pertExtTermMean_eq hN m β_eff h (Function.update u p 1) p,
    Function.update_self, Function.update_self]
  have hbnd1 (u' : Fin N → ℝ) :
      |∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
          ∂(pertExtOverlapLawAt N m β_eff h u' : Measure OverlapArray)| ≤ 1 := by
    have h1 : |∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
          ∂(pertExtOverlapLawAt N m β_eff h u' : Measure OverlapArray)| ≤
        ∫ Q, |(Q (0, 1) : ℝ) ^ (p.val + 1)|
          ∂(pertExtOverlapLawAt N m β_eff h u' : Measure OverlapArray) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q : OverlapArray ↦ (Q (0, 1) : ℝ) ^ (p.val + 1))
    refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const (1 : ℝ)) (.of_forall fun Q ↦ ?_)).trans_eq
      (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]))
    dsimp only; rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (Q (0, 1)).property)
  have h2 := abs_le.mp (hbnd1 (Function.update u p 2))
  have h1 := abs_le.mp (hbnd1 (Function.update u p 1))
  have hc : 0 ≤ pertScale N * pertWeight p.val :=
    mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val)
  have hup : 1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
      ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p 2) : Measure OverlapArray) ≤
      2 := by
    linarith
  have hlo : 0 ≤ 1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
      ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p 1) : Measure OverlapArray) := by
    linarith
  nlinarith

lemma integral_integral_pertExtTermVar_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β_eff h : ℝ)
    (p : Fin N) :
    ∫ u, ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m
      ∂pertParamMeasure N ≤ 4 := by
  let B : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
      ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) ^ 2
  have hB_int : Integrable B (pertExtGZMeasure N m) := integrable_pertExtFieldBound_sq N m p
  have hvar_int (u : Fin N → ℝ) :
      Integrable (pertExtTermVar N m β_eff h u p) (pertExtGZMeasure N m) :=
    hB_int.mono' (aesm_pertExtTermVar_slice N m β_eff h p u)
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pertExtTermVar_nonneg β_eff h u p q)]
        exact pertExtTermVar_le_bound_sq β_eff h u p q)
  have hG_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) :=
      continuous_of_dominated (F := fun u q ↦ pertExtTermVar N m β_eff h u p q)
        (aesm_pertExtTermVar_slice N m β_eff h p)
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pertExtTermVar_nonneg β_eff h u p q)]
          exact pertExtTermVar_le_bound_sq β_eff h u p q)
        hB_int (.of_forall (continuous_pertExtTermVar_slice N m β_eff h p))
    have hbdd : ∀ u : Fin N → ℝ,
        ‖∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m‖ ≤
          ∫ q, B q ∂pertExtGZMeasure N m := fun u ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun q ↦ pertExtTermVar_nonneg β_eff h u p q)]
      exact integral_mono (hvar_int u) hB_int (pertExtTermVar_le_bound_sq β_eff h u p)
    exact Integrable.of_bound hcont.aestronglyMeasurable (∫ q, B q ∂pertExtGZMeasure N m)
      (.of_forall hbdd)
  have hG_int' : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m)
      (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    rwa [← pertParamMeasure_def]
  rw [pertParamMeasure_def, ← TauCeti.integral_integral_update_pi
    (fun _ : Fin N ↦ pertUnifMeasure) p hG_int']
  have hinner_le (u : Fin N → ℝ) :
      ∫ t, (∫ q, pertExtTermVar N m β_eff h (Function.update u p t) p q
          ∂pertExtGZMeasure N m) ∂pertUnifMeasure ≤ 4 := by
    have hprod_int :
        Integrable
          (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
            pertExtTermVar N m β_eff h (Function.update u p x.1) p x.2)
          (pertUnifMeasure.prod (pertExtGZMeasure N m)) := by
      have hcont :
          Continuous
            (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
              pertExtTermVar N m β_eff h (Function.update u p x.1) p x.2) :=
        continuous_pertExtTermVar_update_tq β_eff h u p
      exact (hB_int.comp_snd pertUnifMeasure).mono' hcont.aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pertExtTermVar_nonneg β_eff h _ p x.2)]
          exact pertExtTermVar_le_bound_sq β_eff h _ p x.2)
    rw [← integral_prod
      (fun x : ℝ × ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) ↦
        pertExtTermVar N m β_eff h (Function.update u p x.1) p x.2) hprod_int,
      integral_prod_symm _ hprod_int]
    have hftc (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
        pertScale N * pertWeight p.val *
            ∫ t, pertExtTermVar N m β_eff h (Function.update u p t) p q ∂pertUnifMeasure =
          pertExtTermMean N m β_eff h (Function.update u p 2) p q -
            pertExtTermMean N m β_eff h (Function.update u p 1) p q := by
      rw [pertUnifMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_pertExtTermMean_update β_eff h u p q t) ?_
      have hcont : Continuous (fun t ↦ pertScale N * pertWeight p.val *
          pertExtTermVar N m β_eff h (Function.update u p t) p q) :=
        continuous_const.mul ((continuous_pertExtTermVar_slice N m β_eff h p q).comp
          (continuous_function_update_param u p))
      exact hcont.intervalIntegrable 1 2
    have hq_int : Integrable (fun q ↦
        ∫ t, pertExtTermVar N m β_eff h (Function.update u p t) p q ∂pertUnifMeasure)
        (pertExtGZMeasure N m) := hprod_int.integral_prod_right
    have hc_pos : 0 < pertScale N * pertWeight p.val := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hs : 0 < pertScale N := Real.rpow_pos_of_pos hNpos _
      have hw : 0 < pertWeight p.val := by change 0 < ((2 : ℝ) ^ (p.val + 1))⁻¹; positivity
      exact mul_pos hs hw
    have hmul_le :
        pertScale N * pertWeight p.val *
            (∫ q, ∫ t, pertExtTermVar N m β_eff h (Function.update u p t) p q
              ∂pertUnifMeasure ∂pertExtGZMeasure N m) ≤
          4 * (pertScale N * pertWeight p.val) := by
      rw [← integral_const_mul]
      calc (∫ q, pertScale N * pertWeight p.val *
            ∫ t, pertExtTermVar N m β_eff h (Function.update u p t) p q ∂pertUnifMeasure
              ∂pertExtGZMeasure N m)
          = ∫ q, (pertExtTermMean N m β_eff h (Function.update u p 2) p q -
              pertExtTermMean N m β_eff h (Function.update u p 1) p q)
              ∂pertExtGZMeasure N m :=
            integral_congr_ae (.of_forall hftc)
        _ = (∫ q, pertExtTermMean N m β_eff h (Function.update u p 2) p q
              ∂pertExtGZMeasure N m) -
              (∫ q, pertExtTermMean N m β_eff h (Function.update u p 1) p q
                ∂pertExtGZMeasure N m) :=
            integral_sub (integrable_pertExtTermMean N m β_eff h (Function.update u p 2) p)
              (integrable_pertExtTermMean N m β_eff h (Function.update u p 1) p)
        _ ≤ 4 * (pertScale N * pertWeight p.val) :=
            integral_pertExtTermMean_update_sub_le hN m β_eff h u p
    nlinarith
  have houter_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ t, ∫ q, pertExtTermVar N m β_eff h (Function.update u p t) p q ∂pertExtGZMeasure N m
        ∂pertUnifMeasure) (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi
      (fun _ : Fin N ↦ pertUnifMeasure) p
    have hG' : Integrable
        (fun u ↦ ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m)
        (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
      rwa [← pertParamMeasure_def]
    exact (hmp.integrable_comp_of_integrable hG').integral_prod_left
  exact (integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun t ↦
      integral_nonneg fun q ↦ pertExtTermVar_nonneg β_eff h _ p q)
    (integrable_const (4 : ℝ)) (.of_forall hinner_le)).trans_eq
    (by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul])

lemma integral_integral_sqrt_pertExtTermVar_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β_eff h : ℝ)
    (p : Fin N) :
    ∫ u, ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q)
      ∂pertExtGZMeasure N m ∂pertParamMeasure N ≤ 2 := by
  let B0 : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ * ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_sq_int : Integrable (fun q ↦ B0 q ^ 2) (pertExtGZMeasure N m) :=
    integrable_pertExtFieldBound_sq N m p
  have hsqrt_le' {y : ℝ} (hy : 0 ≤ y) : Real.sqrt y ≤ y / 4 + 1 := by
    nlinarith [sq_nonneg (Real.sqrt y - 2), Real.mul_self_sqrt hy]
  have hvar_int (u : Fin N → ℝ) :
      Integrable (pertExtTermVar N m β_eff h u p) (pertExtGZMeasure N m) :=
    hB_sq_int.mono' (aesm_pertExtTermVar_slice N m β_eff h p u)
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pertExtTermVar_nonneg β_eff h u p q)]
        exact pertExtTermVar_le_bound_sq β_eff h u p q)
  have hsqrt_var_int (u : Fin N → ℝ) :
      Integrable (fun q ↦ Real.sqrt (pertExtTermVar N m β_eff h u p q))
        (pertExtGZMeasure N m) :=
    ((hB_sq_int.div_const 4).add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (aesm_pertExtTermVar_slice N m β_eff h p u))
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (hsqrt_le' (pertExtTermVar_nonneg β_eff h u p q)).trans
          (add_le_add (div_le_div_of_nonneg_right (pertExtTermVar_le_bound_sq β_eff h u p q)
            (by norm_num)) le_rfl))
  have houter_var_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) :=
      continuous_of_dominated (F := fun u q ↦ pertExtTermVar N m β_eff h u p q)
        (aesm_pertExtTermVar_slice N m β_eff h p)
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pertExtTermVar_nonneg β_eff h u p q)]
          exact pertExtTermVar_le_bound_sq β_eff h u p q)
        hB_sq_int (.of_forall (continuous_pertExtTermVar_slice N m β_eff h p))
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, B0 q ^ 2 ∂pertExtGZMeasure N m) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun q ↦ pertExtTermVar_nonneg β_eff h u p q)]
        exact integral_mono (hvar_int u) hB_sq_int (pertExtTermVar_le_bound_sq β_eff h u p))
  have houter_sqrt_int : Integrable (fun u : Fin N → ℝ ↦
      ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q) ∂pertExtGZMeasure N m)
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q) ∂pertExtGZMeasure N m) :=
      continuous_of_dominated (F := fun u q ↦ Real.sqrt (pertExtTermVar N m β_eff h u p q))
        (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
          (aesm_pertExtTermVar_slice N m β_eff h p u))
        (fun u ↦ .of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (hsqrt_le' (pertExtTermVar_nonneg β_eff h u p q)).trans
            (add_le_add (div_le_div_of_nonneg_right (pertExtTermVar_le_bound_sq β_eff h u p q)
              (by norm_num)) le_rfl))
        ((hB_sq_int.div_const 4).add (integrable_const (1 : ℝ)))
        (.of_forall fun q ↦ (continuous_pertExtTermVar_slice N m β_eff h p q).sqrt)
    exact ((houter_var_int.div_const 4).add (integrable_const (1 : ℝ))).mono'
      hcont.aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun q ↦ Real.sqrt_nonneg _)]
        calc ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q) ∂pertExtGZMeasure N m
            ≤ ∫ q, (pertExtTermVar N m β_eff h u p q / 4 + 1) ∂pertExtGZMeasure N m :=
              integral_mono (hsqrt_var_int u)
                ((hvar_int u |>.div_const 4).add (integrable_const 1))
                (fun q ↦ hsqrt_le' (pertExtTermVar_nonneg β_eff h u p q))
          _ = (∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) / 4 + 1 := by
              rw [integral_add ((hvar_int u).div_const 4) (integrable_const 1),
                integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one])
  calc ∫ u, ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q)
          ∂pertExtGZMeasure N m ∂pertParamMeasure N
      ≤ ∫ u, ((∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) / 4 + 1)
          ∂pertParamMeasure N := by
        refine integral_mono houter_sqrt_int ((houter_var_int.div_const 4).add (integrable_const 1))
          fun u ↦ ?_
        calc ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q) ∂pertExtGZMeasure N m
            ≤ ∫ q, (pertExtTermVar N m β_eff h u p q / 4 + 1) ∂pertExtGZMeasure N m :=
              integral_mono (hsqrt_var_int u)
                ((hvar_int u |>.div_const 4).add (integrable_const 1))
                (fun q ↦ hsqrt_le' (pertExtTermVar_nonneg β_eff h u p q))
          _ = (∫ q, pertExtTermVar N m β_eff h u p q ∂pertExtGZMeasure N m) / 4 + 1 := by
              rw [integral_add ((hvar_int u).div_const 4) (integrable_const 1),
                integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ = (∫ u, ∫ q, pertExtTermVar N m β_eff h u p q
          ∂pertExtGZMeasure N m ∂pertParamMeasure N) / 4 + 1 := by
        rw [integral_add (houter_var_int.div_const 4) (integrable_const 1),
          integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ 4 / 4 + 1 := by linarith [integral_integral_pertExtTermVar_le hN m β_eff h p]
    _ = 2 := by norm_num

end QuenchedVarianceBound

section PoincareFluctuationBound

private lemma hasDerivAt_logPertExtPartition_update (N m : ℕ) (β_eff h : ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.log (pertExtPartition N m β_eff h (pertScale N)
        (Function.update u p s) q.1 q.2))
      (pertScale N * pertWeight p.val * pertExtTermMean N m β_eff h (Function.update u p t) p q)
      t := by
  let a : (Fin (N + m) → Bool) → ℝ :=
    fun τ ↦ pertScale N * pertWeight p.val * pertTermField p q.2 (pertExtSpinRestr τ)
  let b : (Fin (N + m) → Bool) → ℝ := fun τ ↦
    β_eff * skHamiltonian q.1 τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
      pertHamiltonian (pertScale N) (Function.update u p 0) q.2 (pertExtSpinRestr τ)
  have hexp_eq (s : ℝ) (τ : Fin (N + m) → Bool) :
      Real.exp (β_eff * skHamiltonian q.1 τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
          pertHamiltonian (pertScale N) (Function.update u p s) q.2 (pertExtSpinRestr τ)) =
        Real.exp (b τ + a τ * s) := by
    rw [pertHamiltonian_update_param_eq]
    congr 1; dsimp only [a, b]; ring
  have hnum (τ : Fin (N + m) → Bool) :
      HasDerivAt (fun s ↦ Real.exp (b τ + a τ * s)) (Real.exp (b τ + a τ * t) * a τ) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ b τ + a τ * s) (a τ) t := by
      simpa using ((hasDerivAt_id t).const_mul (a τ)).const_add (b τ)
    simpa only [mul_comm] using hlin.exp
  have hZ :
      HasDerivAt (fun s ↦ pertExtPartition N m β_eff h (pertScale N)
          (Function.update u p s) q.1 q.2)
        (∑ τ : Fin (N + m) → Bool, Real.exp (b τ + a τ * t) * a τ) t := by
    have hfun : (fun s ↦ pertExtPartition N m β_eff h (pertScale N)
          (Function.update u p s) q.1 q.2) =
        fun s ↦ ∑ τ : Fin (N + m) → Bool, Real.exp (b τ + a τ * s) := by
      ext s; rw [pertExtPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq s τ
    rw [hfun]
    exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hZ_pos := pertExtPartition_pos N m β_eff h (pertScale N) (Function.update u p t) q.1 q.2
  refine (hZ.log hZ_pos.ne').congr_deriv ?_
  rw [pertExtTermMean_def]
  calc (∑ τ : Fin (N + m) → Bool, Real.exp (b τ + a τ * t) * a τ) /
        pertExtPartition N m β_eff h (pertScale N) (Function.update u p t) q.1 q.2
      = ∑ τ : Fin (N + m) → Bool, (Real.exp (b τ + a τ * t) /
          pertExtPartition N m β_eff h (pertScale N) (Function.update u p t) q.1 q.2) * a τ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
    _ = ∑ τ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) (Function.update u p t) q.1 q.2 τ * a τ := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        congr 1; change Real.exp (b τ + a τ * t) / _ = Real.exp _ / _; rw [hexp_eq t τ]
    _ = pertScale N * pertWeight p.val * ∑ τ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) (Function.update u p t) q.1 q.2 τ *
            pertTermField p q.2 (pertExtSpinRestr τ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [a]; ring

private lemma variance_logPertExtPartition_le {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {β β_eff : ℝ} (hβ : β_eff ^ 2 ≤ β ^ 2) (h : ℝ) (u : Fin N → ℝ)
    (hu : ∀ r : Fin N, |u r| ≤ 3) :
    let Φ : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ :=
      fun q ↦ Real.log (pertExtPartition N m β_eff h (pertScale N) u q.1 q.2)
    MemLp Φ 2 (pertExtGZMeasure N m) ∧
      variance Φ (pertExtGZMeasure N m) ≤ (β ^ 2 + 3) * (N : ℝ) := by
  classical
  let ι := (Fin (N + m) × Fin (N + m)) ⊕ PertSpinIdx N N
  let b : (Fin (N + m) → Bool) → ℝ := fun σ ↦ h * ∑ i : Fin (N + m), isingSpin (σ i)
  let c : ι → (Fin (N + m) → Bool) → ℝ := Sum.elim
    (fun (k : Fin (N + m) × Fin (N + m)) σ ↦
      β_eff * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
        isingSpin (σ k.1) * isingSpin (σ k.2))
    (fun (idx : PertSpinIdx N N) σ ↦
      pertScale N * pertWeight idx.1.val * u idx.1 *
        (Real.sqrt ((N : ℝ) ^ (idx.1.val + 1)))⁻¹ *
        ∏ j : Fin (idx.1.val + 1), isingSpin (pertExtSpinRestr σ (idx.2 j)))
  let Φι : (ι → ℝ) → ℝ := fun v ↦
    Real.log (∑ σ : Fin (N + m) → Bool, Real.exp (b σ + ∑ idx : ι, v idx * c idx σ))
  let Φ : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ :=
    fun q ↦ Real.log (pertExtPartition N m β_eff h (pertScale N) u q.1 q.2)
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (pertExtGZMeasure N m) := by
    rw [pertExtGZMeasure_def, skCouplingMeasure_def, pertCouplingMeasure_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : ι ↦ gaussianReal 0 1)
  have hΦ_comp : Φ ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ) = Φι := by
    ext v
    dsimp only [Function.comp_apply, Φ, Φι]
    rw [pertExtPartition_def]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    have hsum_ι : (∑ idx : ι, v idx * c idx σ) =
        (∑ k : Fin (N + m) × Fin (N + m),
          β_eff * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
            ((v ∘ Sum.inl) k * isingSpin (σ k.1) * isingSpin (σ k.2))) +
        ∑ p : Fin N, ∑ α : Fin (p.val + 1) → Fin N,
          pertScale N * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            ((v ∘ Sum.inr) ⟨p, α⟩ *
              ∏ j : Fin (p.val + 1), isingSpin (pertExtSpinRestr σ (α j))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c, Sum.elim_inl, Function.comp_apply]; ring
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [c, Sum.elim_inr, Function.comp_apply]; ring
    have hsk : β_eff * skHamiltonian (v ∘ Sum.inl) σ =
        ∑ k : Fin (N + m) × Fin (N + m), β_eff * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
          ((v ∘ Sum.inl) k * isingSpin (σ k.1) * isingSpin (σ k.2)) := by
      rw [skHamiltonian_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hpt : pertHamiltonian (pertScale N) u (v ∘ Sum.inr) (pertExtSpinRestr σ) =
        ∑ p : Fin N, ∑ α : Fin (p.val + 1) → Fin N,
          pertScale N * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            ((v ∘ Sum.inr) ⟨p, α⟩ *
              ∏ j : Fin (p.val + 1), isingSpin (pertExtSpinRestr σ (α j))) := by
      rw [pertHamiltonian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pertTermField_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    change β_eff * skHamiltonian (v ∘ Sum.inl) σ + b σ +
        pertHamiltonian (pertScale N) u (v ∘ Sum.inr) (pertExtSpinRestr σ) =
      b σ + ∑ idx : ι, v idx * c idx σ
    rw [hsk, hpt, hsum_ι]
    ring
  have hpoinc := variance_logSumExp_linear_le b c
  have hΦι_cont : Continuous Φι := by
    refine Continuous.log (continuous_finsetSum Finset.univ fun σ _ ↦
      Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
        fun idx _ ↦ (continuous_apply idx).mul continuous_const))) fun v ↦ ?_
    exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let C₀ : ℝ := ∑ idx : ι, ‖c idx‖
  have hC₀_ge (idx : ι) : ‖c idx‖ ≤ C₀ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ idx)
  have hgrowth (v : ι → ℝ) :
      |Φι v| ≤ Real.log (Fintype.card (Fin (N + m) → Bool) : ℝ) + ‖b‖ +
        C₀ * ∑ idx : ι, |v idx| := by
    have hE (σ : Fin (N + m) → Bool) :
        |b σ + ∑ idx : ι, v idx * c idx σ| ≤ ‖b‖ + C₀ * ∑ idx : ι, |v idx| := by
      have hb : |b σ| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b σ
      have hs : |∑ idx : ι, v idx * c idx σ| ≤ C₀ * ∑ idx : ι, |v idx| := by
        calc |∑ idx : ι, v idx * c idx σ|
            ≤ ∑ idx : ι, |v idx * c idx σ| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ idx : ι, |v idx| * |c idx σ| := Finset.sum_congr rfl fun idx _ ↦ abs_mul _ _
          _ ≤ ∑ idx : ι, |v idx| * C₀ := Finset.sum_le_sum fun idx _ ↦
              mul_le_mul_of_nonneg_left
                (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c idx) σ).trans (hC₀_ge idx))
                (abs_nonneg _)
          _ = C₀ * ∑ idx : ι, |v idx| := by rw [← Finset.sum_mul, mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + C₀ * ∑ idx : ι, |v idx|
    set Zι : ℝ := ∑ σ : Fin (N + m) → Bool, Real.exp (b σ + ∑ idx : ι, v idx * c idx σ)
    have hZι_pos : 0 < Zι := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (Fin (N + m) → Bool))
    have hlo : Real.exp (-M) ≤ Zι :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE σ₀))).trans
        (Finset.single_le_sum (f := fun σ : Fin (N + m) → Bool ↦
          Real.exp (b σ + ∑ idx : ι, v idx * c idx σ)) (fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.mem_univ σ₀))
    have hhi : Zι ≤ (Fintype.card (Fin (N + m) → Bool) : ℝ) * Real.exp M := by
      calc Zι ≤ ∑ _σ : Fin (N + m) → Bool, Real.exp M :=
            Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hE σ))
        _ = (Fintype.card (Fin (N + m) → Bool) : ℝ) * Real.exp M := by simp
    have hlog_lo : -M ≤ Φι v := by
      have h1 := Real.log_le_log (Real.exp_pos (-M)) hlo; rwa [Real.log_exp] at h1
    have hlog_hi : Φι v ≤ Real.log (Fintype.card (Fin (N + m) → Bool) : ℝ) + M := by
      have h1 := Real.log_le_log hZι_pos hhi
      rwa [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
        Real.log_exp] at h1
    have hcard_nn : 0 ≤ Real.log (Fintype.card (Fin (N + m) → Bool) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hΦι_mem : MemLp Φι 2 μι := by
    have hz_mem (idx : ι) : MemLp (fun v : ι → ℝ ↦ |v idx|) 2 μι := by
      have hmp_ev := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) idx
      have h2 : MemLp (fun y : ℝ ↦ |y|) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
      simpa [Function.comp_def, Real.norm_eq_abs] using h2.comp_measurePreserving hmp_ev
    have hsum_mem : MemLp (fun v : ι → ℝ ↦ ∑ idx : ι, |v idx|) 2 μι := by
      have hs := memLp_finsetSum' (Finset.univ : Finset ι) fun idx _ ↦ hz_mem idx
      rw [show (fun v : ι → ℝ ↦ ∑ idx : ι, |v idx|) = ∑ idx : ι, fun v ↦ |v idx| by
        ext v; simp]
      exact hs
    exact ((memLp_const _).add (hsum_mem.const_mul C₀)).mono hΦι_cont.aestronglyMeasurable
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact (hgrowth v).trans (le_abs_self _))
  have hΦ_eq : Φ = Φι ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ).symm := by
    ext q; change Φ q = Φι ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ).symm q)
    rw [← hΦ_comp]; simp
  have hΦ_mem : MemLp Φ 2 (pertExtGZMeasure N m) := by
    rw [hΦ_eq]; exact hΦι_mem.comp_measurePreserving hmp.symm
  have hvar_eq : variance Φ (pertExtGZMeasure N m) = variance Φι μι := by
    rw [variance_eq_sub hΦ_mem, variance_eq_sub hΦι_mem]
    simp_rw [Pi.pow_apply]
    have hi1 : ∫ v, Φι v ∂μι = ∫ q, Φ q ∂pertExtGZMeasure N m := by
      rw [← hΦ_comp]; exact hmp.integral_comp' Φ
    have hi2 : ∫ v, Φι v ^ 2 ∂μι = ∫ q, Φ q ^ 2 ∂pertExtGZMeasure N m := by
      rw [← hΦ_comp]; exact hmp.integral_comp' (fun q ↦ Φ q ^ 2)
    rw [hi1, hi2]
  have hsum_sq_le : ∑ idx : ι, ‖c idx‖ ^ 2 ≤ (β ^ 2 + 3) * (N : ℝ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hsk_le :
        ∑ k : Fin (N + m) × Fin (N + m), ‖c (Sum.inl k)‖ ^ 2 ≤ β ^ 2 * (N : ℝ) := by
      have hKpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm (k : Fin (N + m) × Fin (N + m)) :
          ‖c (Sum.inl k)‖ ^ 2 ≤ β_eff ^ 2 * (2 * ((N + m : ℕ) : ℝ))⁻¹ := by
        have hnorm :
            ‖c (Sum.inl k)‖ ≤ |β_eff| * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ ↦ ?_
          dsimp only [c, Sum.elim_inl]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin,
            mul_one, mul_one, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        calc ‖c (Sum.inl k)‖ ^ 2
            ≤ (|β_eff| * (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = β_eff ^ 2 * (2 * ((N + m : ℕ) : ℝ))⁻¹ := by
              rw [mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
      have hKm : ((N + m : ℕ) : ℝ) / 2 ≤ (N : ℝ) := by
        have hle : ((N + m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
          norm_cast; omega
        linarith
      calc ∑ k : Fin (N + m) × Fin (N + m), ‖c (Sum.inl k)‖ ^ 2
          ≤ ∑ _k : Fin (N + m) × Fin (N + m), β_eff ^ 2 * (2 * ((N + m : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ((N + m : ℕ) : ℝ) * ((N + m : ℕ) : ℝ) *
              (β_eff ^ 2 * (2 * ((N + m : ℕ) : ℝ))⁻¹) := by simp [mul_assoc]
        _ = ((N + m : ℕ) : ℝ) / 2 * β_eff ^ 2 := by field_simp [hKpos.ne']
        _ ≤ (N : ℝ) * β ^ 2 :=
            mul_le_mul hKm hβ (sq_nonneg _) (Nat.cast_nonneg N)
        _ = β ^ 2 * (N : ℝ) := by ring
    have hpt_le :
        ∑ p : Fin N, ∑ α : Fin (p.val + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2 ≤
          3 * (N : ℝ) := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hterm (p : Fin N) (α : Fin (p.val + 1) → Fin N) :
          ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2 ≤
            pertScale N ^ 2 * pertWeight p.val ^ 2 * 9 * ((N : ℝ) ^ (p.val + 1))⁻¹ := by
        have hnorm : ‖c (Sum.inr ⟨p, α⟩)‖ ≤
            pertScale N * pertWeight p.val * 3 * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ := by
          have hrhs_nn :
              0 ≤ pertScale N * pertWeight p.val * 3 * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ :=
            mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val))
              (by norm_num)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun σ ↦ ?_
          dsimp only [c, Sum.elim_inr]
          have hprod : |∏ j : Fin (p.val + 1), isingSpin (pertExtSpinRestr σ (α j))| = 1 := by
            rw [Finset.abs_prod]; simp [abs_isingSpin]
          rw [Real.norm_eq_abs, abs_mul, hprod, mul_one, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pertScale_nonneg N), abs_of_nonneg (pertWeight_nonneg p.val),
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu p)
              (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val)))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        calc ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
            ≤ (pertScale N * pertWeight p.val * 3 * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = pertScale N ^ 2 * pertWeight p.val ^ 2 * 9 * ((N : ℝ) ^ (p.val + 1))⁻¹ := by
              rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; ring
      have hp_sum (p : Fin N) :
          ∑ α : Fin (p.val + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2 ≤
            9 * pertScale N ^ 2 * pertWeight p.val ^ 2 := by
        calc ∑ α : Fin (p.val + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
            ≤ ∑ _α : Fin (p.val + 1) → Fin N,
                pertScale N ^ 2 * pertWeight p.val ^ 2 * 9 * ((N : ℝ) ^ (p.val + 1))⁻¹ :=
              Finset.sum_le_sum fun α _ ↦ hterm p α
          _ = (N : ℝ) ^ (p.val + 1) *
                (pertScale N ^ 2 * pertWeight p.val ^ 2 * 9 * ((N : ℝ) ^ (p.val + 1))⁻¹) := by simp
          _ = 9 * pertScale N ^ 2 * pertWeight p.val ^ 2 := by
              have hpow : (N : ℝ) ^ (p.val + 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
              field_simp [hpow]
      have hscale : pertScale N ^ 2 ≤ (N : ℝ) := by
        have hs_def : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
        rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
        have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact (Real.rpow_le_rpow_of_exponent_le h1N (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq
          (Real.rpow_one _)
      calc ∑ p : Fin N, ∑ α : Fin (p.val + 1) → Fin N, ‖c (Sum.inr ⟨p, α⟩)‖ ^ 2
          ≤ ∑ p : Fin N, 9 * pertScale N ^ 2 * pertWeight p.val ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hp_sum p
        _ = 9 * pertScale N ^ 2 * ∑ p : Fin N, pertWeight p.val ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 9 * pertScale N ^ 2 * (1 / 3) :=
            mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le N) (by positivity)
        _ = 3 * pertScale N ^ 2 := by ring
        _ ≤ 3 * (N : ℝ) := by linarith
    linarith
  exact ⟨hΦ_mem, by rw [hvar_eq]; exact hpoinc.trans hsum_sq_le⟩

private lemma integral_abs_sub_integral_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ ≤ Real.sqrt (variance X μ) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  set d : ℝ := ∫ ω, |X ω - m| ∂μ
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY : Integrable (fun ω ↦ |X ω - m|) μ := (hX1.sub (integrable_const m)).abs
  have hY_sq : Integrable (fun ω ↦ |X ω - m| ^ 2) μ := by
    simpa only [sq_abs, Pi.sub_apply] using (hX.sub (memLp_const m)).integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, (|X ω - m| - d) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hexpand : ∫ ω, (|X ω - m| - d) ^ 2 ∂μ = (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2 := by
    have hfun : (fun ω ↦ (|X ω - m| - d) ^ 2) =
        fun ω ↦ (|X ω - m| ^ 2 - 2 * d * |X ω - m|) + d ^ 2 := funext fun _ ↦ by ring
    rw [hfun, integral_add (f := fun ω ↦ |X ω - m| ^ 2 - 2 * d * |X ω - m|)
        (g := fun _ ↦ d ^ 2) (hY_sq.sub (hY.const_mul (2 * d))) (integrable_const (d ^ 2)),
      integral_sub (f := fun ω ↦ |X ω - m| ^ 2) (g := fun ω ↦ 2 * d * |X ω - m|)
        hY_sq (hY.const_mul (2 * d)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [sq_abs]
    change (∫ ω, (X ω - m) ^ 2 ∂μ) - 2 * d * d + d ^ 2 =
      (∫ ω, (X ω - m) ^ 2 ∂μ) - d ^ 2
    ring
  have hvar_eq : variance X μ = ∫ ω, (X ω - m) ^ 2 ∂μ :=
    variance_eq_integral hX.aemeasurable
  rw [hexpand, ← hvar_eq] at hsq_nn
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma pertExtTermMean_abs_le_B0 {N m : ℕ} (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    |pertExtTermMean N m β_eff h u p q| ≤
      (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩| := by
  rw [pertExtTermMean_def]
  calc |∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
            pertTermField p q.2 (pertExtSpinRestr σ)|
      ≤ ∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (pertExtWeight_nonneg _ _ _ _ _ _ _)]
    _ ≤ ∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
            ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
              ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (pertTermField_abs_le_B p q (pertExtSpinRestr σ))
            (pertExtWeight_nonneg _ _ _ _ _ _ _)
    _ = (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
          ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩| := by
        rw [← Finset.sum_mul, sum_pertExtWeight, one_mul]

lemma integrable_pertExtFieldBound_one (N m : ℕ) (p : Fin N) :
    Integrable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|) (pertExtGZMeasure N m) := by
  have hz_mem (α : Fin (p.val + 1) → Fin N) :
      Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|) (pertCouplingMeasure N N) :=
    (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
      ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  exact (integrable_finsetSum Finset.univ fun α _ ↦
    (hz_mem α).comp_snd (skCouplingMeasure (N + m))).const_mul _

lemma integral_integral_abs_pertExtTermMean_sub_le {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {β β_eff : ℝ} (hβ : β_eff ^ 2 ≤ β ^ 2) (h : ℝ) (p : Fin N) :
    pertScale N * pertWeight p.val *
        ∫ u, ∫ q, |pertExtTermMean N m β_eff h u p q -
          ∫ q', pertExtTermMean N m β_eff h u p q' ∂pertExtGZMeasure N m|
          ∂pertExtGZMeasure N m ∂pertParamMeasure N ≤
      4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.val) ^ 2 := by
  set c_p : ℝ := pertScale N * pertWeight p.val
  have hc_nn : 0 ≤ c_p := mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val)
  let B0 : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ * ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB0_int : Integrable B0 (pertExtGZMeasure N m) := integrable_pertExtFieldBound_one N m p
  let E_mean : (Fin N → ℝ) → ℝ :=
    fun u ↦ ∫ q', pertExtTermMean N m β_eff h u p q' ∂pertExtGZMeasure N m
  have hE_mean_cont : Continuous E_mean :=
    continuous_of_dominated (F := fun u q ↦ pertExtTermMean N m β_eff h u p q)
      (aesm_pertExtTermMean_slice N m β_eff h p)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact pertExtTermMean_abs_le_B0 β_eff h u p q)
      hB0_int (.of_forall (continuous_pertExtTermMean_slice N m β_eff h p))
  have hE_bdd (u : Fin N → ℝ) : |E_mean u| ≤ ∫ q', B0 q' ∂pertExtGZMeasure N m := by
    have h1 :
        |E_mean u| ≤ ∫ q', |pertExtTermMean N m β_eff h u p q'| ∂pertExtGZMeasure N m := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun q' ↦ pertExtTermMean N m β_eff h u p q')
    exact h1.trans (integral_mono (integrable_pertExtTermMean N m β_eff h u p).abs hB0_int
      (pertExtTermMean_abs_le_B0 β_eff h u p))
  let fluc : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, |pertExtTermMean N m β_eff h u p q - E_mean u| ∂pertExtGZMeasure N m
  have hfluc_cont : Continuous fluc := by
    refine continuous_of_dominated
      (F := fun u q ↦ |pertExtTermMean N m β_eff h u p q - E_mean u|)
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        ((aesm_pertExtTermMean_slice N m β_eff h p u).sub aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ ?_)
      (hB0_int.add (integrable_const (∫ q', B0 q' ∂pertExtGZMeasure N m)))
      (.of_forall fun q ↦
        ((continuous_pertExtTermMean_slice N m β_eff h p q).sub hE_mean_cont).abs)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (pertExtTermMean_abs_le_B0 β_eff h u p q) (hE_bdd u))
  have hfluc_bnd (u : Fin N → ℝ) : fluc u ≤ 2 * ∫ q', B0 q' ∂pertExtGZMeasure N m := by
    have h1 (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
        |pertExtTermMean N m β_eff h u p q - E_mean u| ≤
          B0 q + ∫ q', B0 q' ∂pertExtGZMeasure N m :=
      (abs_sub _ _).trans (add_le_add (pertExtTermMean_abs_le_B0 β_eff h u p q) (hE_bdd u))
    calc ∫ q, |pertExtTermMean N m β_eff h u p q - E_mean u| ∂pertExtGZMeasure N m
        ≤ ∫ q, (B0 q + ∫ q', B0 q' ∂pertExtGZMeasure N m) ∂pertExtGZMeasure N m :=
          integral_mono ((integrable_pertExtTermMean N m β_eff h u p).sub (integrable_const _)).abs
            (hB0_int.add (integrable_const _)) h1
      _ = 2 * ∫ q', B0 q' ∂pertExtGZMeasure N m := by
          rw [integral_add hB0_int (integrable_const _), integral_const, probReal_univ, one_smul]
          ring
  have hfluc_int : Integrable fluc (pertParamMeasure N) :=
    Integrable.of_bound hfluc_cont.aestronglyMeasurable (2 * ∫ q', B0 q' ∂pertExtGZMeasure N m)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hfluc_bnd u)
  set ε : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 8)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hε_le_one : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by norm_num)
  have hε_inv : ε⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_neg hNpos.le]; congr 1; norm_num
  have hinner_u (u : Fin N → ℝ) (hu : ∀ r : Fin N, u r ∈ Set.Icc (1 : ℝ) 2) :
      c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure ≤
        4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε + 24 * ε * c_p ^ 2 := by
    let φ : ℝ → ℝ := fun s ↦ E_mean (Function.update u p s)
    have hφ_cont : Continuous φ := hE_mean_cont.comp (continuous_function_update_param u p)
    have hφ_bnd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 3) : |φ s| ≤ 6 * c_p := by
      dsimp only [φ, E_mean]
      rw [integral_pertExtTermMean_eq hN m β_eff h (Function.update u p s) p, Function.update_self]
      have hint_bnd :
          |∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
              ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p s) :
                Measure OverlapArray)| ≤ 1 := by
        have h1 : |∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
              ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p s) :
                Measure OverlapArray)| ≤
            ∫ Q, |(Q (0, 1) : ℝ) ^ (p.val + 1)|
              ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p s) :
                Measure OverlapArray) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun Q : OverlapArray ↦ (Q (0, 1) : ℝ) ^ (p.val + 1))
        refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const (1 : ℝ)) (.of_forall fun Q ↦ ?_)).trans_eq
          (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]))
        dsimp only; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (Q (0, 1)).property)
      rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
      have hs_abs : |s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have h1_abs : |1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.val + 1)
          ∂(pertExtOverlapLawAt N m β_eff h (Function.update u p s) :
            Measure OverlapArray)| ≤ 2 :=
        (abs_sub _ _).trans (by rw [abs_one]; linarith)
      calc c_p * |s| * |1 - _|
          ≤ c_p * 3 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hs_abs hc_nn) h1_abs
            (abs_nonneg _) (by positivity)
        _ = 6 * c_p := by ring
    let F : (Fin N → ℝ) →
        ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ :=
      fun v q ↦ Real.log (pertExtPartition N m β_eff h (pertScale N) v q.1 q.2)
    have hpt_t (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
        c_p * fluc (Function.update u p t) ≤
          4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε)) := by
      let u0 := Function.update u p t
      let up := Function.update u p (t + ε)
      let um := Function.update u p (t - ε)
      have hub (s : ℝ) (hs : |s| ≤ 3) :
          ∀ r : Fin N, |Function.update u p s r| ≤ 3 := fun r ↦ by
        by_cases hr : r = p
        · rw [hr]; simpa [Function.update_self] using hs
        · rw [Function.update_of_ne hr]
          exact abs_le.mpr ⟨by linarith [(hu r).1], by linarith [(hu r).2]⟩
      have hv0 := variance_logPertExtPartition_le hN hm hβ h u0
        (hub t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hvp := variance_logPertExtPartition_le hN hm hβ h up
        (hub (t + ε) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hvm := variance_logPertExtPartition_le hN hm hβ h um
        (hub (t - ε) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hF0_int : Integrable (F u0) (pertExtGZMeasure N m) := hv0.1.integrable one_le_two
      have hFp_int : Integrable (F up) (pertExtGZMeasure N m) := hvp.1.integrable one_le_two
      have hFm_int : Integrable (F um) (pertExtGZMeasure N m) := hvm.1.integrable one_le_two
      have hmvt_q (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
          ε * (c_p * pertExtTermMean N m β_eff h u0 p q) ≤ F up q - F u0 q ∧
          F up q - F u0 q ≤ ε * (c_p * pertExtTermMean N m β_eff h up p q) ∧
          ε * (c_p * pertExtTermMean N m β_eff h um p q) ≤ F u0 q - F um q ∧
          F u0 q - F um q ≤ ε * (c_p * pertExtTermMean N m β_eff h u0 p q) := by
        have hcont_m :
            Continuous (fun s : ℝ ↦
              c_p * pertExtTermMean N m β_eff h (Function.update u p s) p q) :=
          continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_pertExtTermMean_update β_eff h u p q s).continuousAt)
        have hftc_p : F up q - F u0 q =
            ∫ s in t..(t + ε), c_p * pertExtTermMean N m β_eff h (Function.update u p s) p q :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_logPertExtPartition_update N m β_eff h u p q s)
            (hcont_m.intervalIntegrable t (t + ε))).symm
        have hftc_m : F u0 q - F um q =
            ∫ s in (t - ε)..t, c_p * pertExtTermMean N m β_eff h (Function.update u p s) p q :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hasDerivAt_logPertExtPartition_update N m β_eff h u p q s)
            (hcont_m.intervalIntegrable (t - ε) t)).symm
        have hmono := monotone_pertExtTermMean_update β_eff h u p q
        have htp : t ≤ t + ε := by linarith
        have htm : t - ε ≤ t := by linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hftc_p, show ε * (c_p * pertExtTermMean N m β_eff h u0 p q) =
              ∫ _s in t..(t + ε), c_p * pertExtTermMean N m β_eff h u0 p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htp intervalIntegrable_const
            (hcont_m.intervalIntegrable t (t + ε)) fun s hs ↦
              mul_le_mul_of_nonneg_left (hmono hs.1) hc_nn
        · rw [hftc_p, show ε * (c_p * pertExtTermMean N m β_eff h up p q) =
              ∫ _s in t..(t + ε), c_p * pertExtTermMean N m β_eff h up p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htp (hcont_m.intervalIntegrable t (t + ε))
            intervalIntegrable_const fun s hs ↦ mul_le_mul_of_nonneg_left (hmono hs.2) hc_nn
        · rw [hftc_m, show ε * (c_p * pertExtTermMean N m β_eff h um p q) =
              ∫ _s in (t - ε)..t, c_p * pertExtTermMean N m β_eff h um p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htm intervalIntegrable_const
            (hcont_m.intervalIntegrable (t - ε) t) fun s hs ↦
              mul_le_mul_of_nonneg_left (hmono hs.1) hc_nn
        · rw [hftc_m, show ε * (c_p * pertExtTermMean N m β_eff h u0 p q) =
              ∫ _s in (t - ε)..t, c_p * pertExtTermMean N m β_eff h u0 p q by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          exact intervalIntegral.integral_mono_on htm (hcont_m.intervalIntegrable (t - ε) t)
            intervalIntegrable_const fun s hs ↦ mul_le_mul_of_nonneg_left (hmono hs.2) hc_nn
      set EF0 : ℝ := ∫ q', F u0 q' ∂pertExtGZMeasure N m
      set EFp : ℝ := ∫ q', F up q' ∂pertExtGZMeasure N m
      set EFm : ℝ := ∫ q', F um q' ∂pertExtGZMeasure N m
      set EA : ℝ := (EFp - EF0) / ε
      set EB : ℝ := (EF0 - EFm) / ε
      have hM0_int := integrable_pertExtTermMean N m β_eff h u0 p
      have hMp_int := integrable_pertExtTermMean N m β_eff h up p
      have hMm_int := integrable_pertExtTermMean N m β_eff h um p
      have hEA_ge : c_p * φ t ≤ EA := by
        have hle := integral_mono (hM0_int.const_mul (ε * c_p)) (hFp_int.sub hF0_int)
          fun q ↦ by
            change ε * c_p * pertExtTermMean N m β_eff h u0 p q ≤ F up q - F u0 q
            linarith [(hmvt_q q).1]
        have hsub : (∫ q, (F up - F u0) q ∂pertExtGZMeasure N m) = EFp - EF0 :=
          integral_sub hFp_int hF0_int
        rw [integral_const_mul, hsub] at hle
        exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hEA_le : EA ≤ c_p * φ (t + ε) := by
        have hle := integral_mono (hFp_int.sub hF0_int) (hMp_int.const_mul (ε * c_p))
          fun q ↦ by
            change F up q - F u0 q ≤ ε * c_p * pertExtTermMean N m β_eff h up p q
            linarith [(hmvt_q q).2.1]
        have hsub : (∫ q, (F up - F u0) q ∂pertExtGZMeasure N m) = EFp - EF0 :=
          integral_sub hFp_int hF0_int
        rw [integral_const_mul, hsub] at hle
        exact (div_le_iff₀ hε_pos).mpr (by linarith)
      have hEB_le : EB ≤ c_p * φ t := by
        have hle := integral_mono (hF0_int.sub hFm_int) (hM0_int.const_mul (ε * c_p))
          fun q ↦ by
            change F u0 q - F um q ≤ ε * c_p * pertExtTermMean N m β_eff h u0 p q
            linarith [(hmvt_q q).2.2.2]
        have hsub : (∫ q, (F u0 - F um) q ∂pertExtGZMeasure N m) = EF0 - EFm :=
          integral_sub hF0_int hFm_int
        rw [integral_const_mul, hsub] at hle
        exact (div_le_iff₀ hε_pos).mpr (by linarith)
      have hEB_ge : c_p * φ (t - ε) ≤ EB := by
        have hle := integral_mono (hMm_int.const_mul (ε * c_p)) (hF0_int.sub hFm_int)
          fun q ↦ by
            change ε * c_p * pertExtTermMean N m β_eff h um p q ≤ F u0 q - F um q
            linarith [(hmvt_q q).2.2.1]
        have hsub : (∫ q, (F u0 - F um) q ∂pertExtGZMeasure N m) = EF0 - EFm :=
          integral_sub hF0_int hFm_int
        rw [integral_const_mul, hsub] at hle
        exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hpt_q (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
          c_p * |pertExtTermMean N m β_eff h u0 p q - φ t| ≤
            (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε)) := by
        rw [← abs_of_nonneg hc_nn, ← abs_mul, mul_sub]
        have hEFp_le : F up q - EFp ≤ |F up q - EFp| := le_abs_self _
        have hEF0_le : EF0 - F u0 q ≤ |F u0 q - EF0| := by rw [abs_sub_comm]; exact le_abs_self _
        have hEFm_le : F um q - EFm ≤ |F um q - EFm| := le_abs_self _
        have hnnp : 0 ≤ |F up q - EFp| := abs_nonneg _
        have hnn0 : 0 ≤ |F u0 q - EF0| := abs_nonneg _
        have hnnm : 0 ≤ |F um q - EFm| := abs_nonneg _
        have hEA' : c_p * φ t * ε ≤ EFp - EF0 := (le_div_iff₀ hε_pos).mp hEA_ge
        have hEA'' : EFp - EF0 ≤ c_p * φ (t + ε) * ε := (div_le_iff₀ hε_pos).mp hEA_le
        have hEB' : c_p * φ (t - ε) * ε ≤ EF0 - EFm := (le_div_iff₀ hε_pos).mp hEB_ge
        have hEB'' : EF0 - EFm ≤ c_p * φ t * ε := (div_le_iff₀ hε_pos).mp hEB_le
        have h1 : ε * (c_p * pertExtTermMean N m β_eff h u0 p q - c_p * φ t) ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          have hm := (hmvt_q q).1; linarith
        have h2 : ε * (c_p * φ t - c_p * pertExtTermMean N m β_eff h u0 p q) ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          have hm := (hmvt_q q).2.2.2; linarith
        have habs_le : ε * |c_p * pertExtTermMean N m β_eff h u0 p q - c_p * φ t| ≤
            |F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε))) := by
          by_cases hpos : 0 ≤ c_p * pertExtTermMean N m β_eff h u0 p q - c_p * φ t
          · rw [abs_of_nonneg hpos]; exact h1
          · rw [abs_of_neg (not_le.mp hpos)]; simpa [neg_sub] using h2
        have hdiv : |c_p * pertExtTermMean N m β_eff h u0 p q - c_p * φ t| ≤
            (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm| +
              ε * (c_p * (φ (t + ε) - φ (t - ε)))) / ε :=
          (le_div_iff₀ hε_pos).mpr (by linarith [habs_le])
        refine hdiv.trans_eq ?_; rw [abs_of_nonneg hc_nn]; field_simp [hε_pos.ne']
      have hfluc_u0_int :
          Integrable (fun q ↦ c_p * |pertExtTermMean N m β_eff h u0 p q - φ t|)
            (pertExtGZMeasure N m) :=
        ((hM0_int.sub (integrable_const (φ t))).abs).const_mul c_p
      have hDp_int : Integrable (fun q ↦ |F up q - EFp|) (pertExtGZMeasure N m) :=
        (hFp_int.sub (integrable_const EFp)).abs
      have hD0_int : Integrable (fun q ↦ |F u0 q - EF0|) (pertExtGZMeasure N m) :=
        (hF0_int.sub (integrable_const EF0)).abs
      have hDm_int : Integrable (fun q ↦ |F um q - EFm|) (pertExtGZMeasure N m) :=
        (hFm_int.sub (integrable_const EFm)).abs
      have hRHS_int :
          Integrable (fun q ↦
              (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
                c_p * (φ (t + ε) - φ (t - ε))) (pertExtGZMeasure N m) :=
        (((hDp_int.add (hD0_int.const_mul 2)).add hDm_int).div_const ε).add (integrable_const _)
      have hq_int := integral_mono hfluc_u0_int hRHS_int hpt_q
      rw [integral_const_mul] at hq_int
      have hRHS_eq :
          (∫ q, ((|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε))) ∂pertExtGZMeasure N m) =
            ((∫ q, |F up q - EFp| ∂pertExtGZMeasure N m) +
              2 * (∫ q, |F u0 q - EF0| ∂pertExtGZMeasure N m) +
              (∫ q, |F um q - EFm| ∂pertExtGZMeasure N m)) / ε +
              c_p * (φ (t + ε) - φ (t - ε)) := by
        have h12 := hDp_int.add (hD0_int.const_mul 2)
        have h123 := h12.add hDm_int
        have hs1 : (∫ q, ((|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε +
              c_p * (φ (t + ε) - φ (t - ε))) ∂pertExtGZMeasure N m) =
            (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε
              ∂pertExtGZMeasure N m) +
              ∫ _q, c_p * (φ (t + ε) - φ (t - ε)) ∂pertExtGZMeasure N m :=
          integral_add (h123.div_const ε) (integrable_const _)
        have hs2 : (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|) / ε
              ∂pertExtGZMeasure N m) =
            (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|)
              ∂pertExtGZMeasure N m) / ε :=
          integral_div ε _
        have hs3 : (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0| + |F um q - EFm|)
              ∂pertExtGZMeasure N m) =
            (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0|) ∂pertExtGZMeasure N m) +
              ∫ q, |F um q - EFm| ∂pertExtGZMeasure N m :=
          integral_add h12 hDm_int
        have hs4 : (∫ q, (|F up q - EFp| + 2 * |F u0 q - EF0|) ∂pertExtGZMeasure N m) =
            (∫ q, |F up q - EFp| ∂pertExtGZMeasure N m) +
              ∫ q, 2 * |F u0 q - EF0| ∂pertExtGZMeasure N m :=
          integral_add hDp_int (hD0_int.const_mul 2)
        rw [hs1, hs2, hs3, hs4, integral_const_mul, integral_const, probReal_univ, one_smul]
      have hb_p : ∫ q, |F up q - EFp| ∂pertExtGZMeasure N m ≤
          Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance hvp.1).trans (Real.sqrt_le_sqrt hvp.2)
      have hb_0 : ∫ q, |F u0 q - EF0| ∂pertExtGZMeasure N m ≤
          Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance hv0.1).trans (Real.sqrt_le_sqrt hv0.2)
      have hb_m : ∫ q, |F um q - EFm| ∂pertExtGZMeasure N m ≤
          Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) :=
        (integral_abs_sub_integral_le_sqrt_variance hvm.1).trans (Real.sqrt_le_sqrt hvm.2)
      have hdiv_le :
          ((∫ q, |F up q - EFp| ∂pertExtGZMeasure N m) +
            2 * (∫ q, |F u0 q - EF0| ∂pertExtGZMeasure N m) +
            (∫ q, |F um q - EFm| ∂pertExtGZMeasure N m)) / ε ≤
            4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε_pos.le
      calc c_p * fluc (Function.update u p t)
          = c_p * ∫ q, |pertExtTermMean N m β_eff h u0 p q - φ t| ∂pertExtGZMeasure N m := rfl
        _ ≤ _ := hq_int
        _ = _ := hRHS_eq
        _ ≤ 4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε +
              c_p * (φ (t + ε) - φ (t - ε)) := add_le_add hdiv_le le_rfl
    have hfluc_t_int :
        Integrable (fun t ↦ c_p * fluc (Function.update u p t)) pertUnifMeasure := by
      have hcont : Continuous (fun t ↦ c_p * fluc (Function.update u p t)) :=
        continuous_const.mul (hfluc_cont.comp (continuous_function_update_param u p))
      rw [pertUnifMeasure_def]
      exact hcont.continuousOn.integrableOn_Icc
    have hdiff_t_int :
        Integrable (fun t ↦
            4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε)))
          pertUnifMeasure := by
      have hcont : Continuous (fun t ↦
          4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε + c_p * (φ (t + ε) - φ (t - ε))) :=
        continuous_const.add (continuous_const.mul
          ((hφ_cont.comp (continuous_id.add continuous_const)).sub
            (hφ_cont.comp (continuous_id.sub continuous_const))))
      rw [pertUnifMeasure_def]
      exact hcont.continuousOn.integrableOn_Icc
    have hae_t : ∀ᵐ t ∂pertUnifMeasure, t ∈ Set.Icc (1 : ℝ) 2 := by
      rw [pertUnifMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    have ht_mono := integral_mono_ae hfluc_t_int hdiff_t_int (hae_t.mono hpt_t)
    rw [integral_const_mul,
      integral_add (integrable_const _) (by
        have hcont : Continuous (fun t ↦ c_p * (φ (t + ε) - φ (t - ε))) :=
          continuous_const.mul ((hφ_cont.comp (continuous_id.add continuous_const)).sub
            (hφ_cont.comp (continuous_id.sub continuous_const)))
        rw [pertUnifMeasure_def]
        exact hcont.continuousOn.integrableOn_Icc),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at ht_mono
    have hφ_int_le :
        ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure ≤ 24 * ε * c_p := by
      have hphi_p : IntervalIntegrable (fun x ↦ φ (x + ε)) volume 1 2 :=
        (hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 1 2
      have hphi_m : IntervalIntegrable (fun x ↦ φ (x - ε)) volume 1 2 :=
        (hφ_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 1 2
      rw [pertUnifMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_sub hphi_p hphi_m,
        intervalIntegral.integral_comp_add_right φ ε,
        intervalIntegral.integral_comp_sub_right φ ε]
      have hsplit1 :
          ∫ s in (1 + ε)..(2 + ε), φ s =
            (∫ s in (1 + ε)..(2 - ε), φ s) + ∫ s in (2 - ε)..(2 + ε), φ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (1 + ε) (2 - ε))
          (hφ_cont.intervalIntegrable (2 - ε) (2 + ε))).symm
      have hsplit2 :
          ∫ s in (1 - ε)..(2 - ε), φ s =
            (∫ s in (1 - ε)..(1 + ε), φ s) + ∫ s in (1 + ε)..(2 - ε), φ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (1 - ε) (1 + ε))
          (hφ_cont.intervalIntegrable (1 + ε) (2 - ε))).symm
      have htele :
          (∫ s in (1 + ε)..(2 + ε), φ s) - (∫ s in (1 - ε)..(2 - ε), φ s) =
            (∫ s in (2 - ε)..(2 + ε), φ s) - (∫ s in (1 - ε)..(1 + ε), φ s) := by
        rw [hsplit1, hsplit2]; ring
      rw [htele]
      have hI2 : |∫ s in (2 - ε)..(2 + ε), φ s| ≤ (6 * c_p) * (2 * ε) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 - ε) (b := 2 + ε)
          (C := 6 * c_p) (f := φ) fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs; rw [Real.norm_eq_abs]
          exact hφ_bnd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa only [Real.norm_eq_abs, add_sub_sub_cancel, ← two_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * ε)] using hle
      have hI1 : |∫ s in (1 - ε)..(1 + ε), φ s| ≤ (6 * c_p) * (2 * ε) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - ε) (b := 1 + ε)
          (C := 6 * c_p) (f := φ) fun s hs ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hs; rw [Real.norm_eq_abs]
          exact hφ_bnd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa only [Real.norm_eq_abs, add_sub_sub_cancel, ← two_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * ε)] using hle
      linarith [(abs_le.mp hI2).2, (abs_le.mp hI1).1]
    have hmul_le :
        c_p * ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure ≤ 24 * ε * c_p ^ 2 := by
      calc c_p * ∫ t, (φ (t + ε) - φ (t - ε)) ∂pertUnifMeasure
          ≤ c_p * (24 * ε * c_p) := mul_le_mul_of_nonneg_left hφ_int_le hc_nn
        _ = 24 * ε * c_p ^ 2 := by ring
    exact ht_mono.trans (add_le_add le_rfl hmul_le)
  have houter_int :
      Integrable
        (fun u : Fin N → ℝ ↦ c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure)
        (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin N ↦ pertUnifMeasure) p
    have hfluc' : Integrable fluc (Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
      rwa [← pertParamMeasure_def]
    exact (hmp.integrable_comp_of_integrable hfluc').integral_prod_left.const_mul c_p
  have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure),
      ∀ r : Fin N, u r ∈ Set.Icc (1 : ℝ) 2 := by
    simpa [pertParamMeasure_def] using ae_pertParamMeasure_mem N
  have hpi_le := integral_mono_ae houter_int (integrable_const _) (hae_u.mono hinner_u)
  rw [integral_const, probReal_univ, one_smul] at hpi_le
  have hrewrite :
      pertScale N * pertWeight p.val * ∫ u, fluc u ∂pertParamMeasure N =
        ∫ u : Fin N → ℝ, c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure
          ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure) := by
    rw [integral_const_mul, pertParamMeasure_def,
      ← TauCeti.integral_integral_update_pi _ p (by rwa [← pertParamMeasure_def])]
  rw [hrewrite]
  calc ∫ u : Fin N → ℝ, c_p * ∫ t, fluc (Function.update u p t) ∂pertUnifMeasure
          ∂(Measure.pi fun _ : Fin N ↦ pertUnifMeasure)
      ≤ 4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) / ε + 24 * ε * c_p ^ 2 := hpi_le
    _ = 4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (pertScale N * pertWeight p.val) ^ 2 := by
        rw [div_eq_mul_inv, hε_inv]

end PoincareFluctuationBound

end ProbabilityTheory
