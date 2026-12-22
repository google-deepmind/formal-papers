module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Moments.Azuma

/-!
# Warnke's Differential Equation Method for Discrete-Time Random Processes

This module develops a self-contained formalization of Warnke's quantitative version of Wormald's
differential equation method (L. Warnke, *On Wormald's Differential Equation Method*,
Combinatorics, Probability and Computing, 2019), together with the maximal two-sided
Azuma--Hoeffding inequality and local Picard--Lindelöf existence and uniqueness on open domains:

1. **Maximal two-sided Azuma--Hoeffding inequality**
   (`ProbabilityTheory.measureReal_partialSups_abs_ge_le_of_bounded_martingale`): combining
   Doob's maximal inequality for exponential submartingales with the conditional Hoeffding
   exponential moment bound gives a sharp sub-Gaussian bound on the running maximum of a
   bounded-increment martingale.
2. **Local ODE existence and global uniqueness on open domains**
   (`ProbabilityTheory.exists_unique_ode_on_open_domain`,
   `ProbabilityTheory.warnke_differential_equation_method_unique`): Picard--Lindelöf local
   existence and Grönwall uniqueness for systems `y' = F (τ, y)` on open domains
   `D ⊆ ℝ × (Fin a → ℝ)` under coordinatewise `ℓ_∞`-Lipschitz and uniform boundedness hypotheses.
3. **Warnke's differential equation method**
   (`ProbabilityTheory.warnke_differential_equation_method`): high-probability trajectory
   concentration of a multi-dimensional adapted process `Y : Fin a → ℕ → Ω → ℝ` around the scaled
   ODE trajectory `t ↦ n · y(t / n)` up to step `⌊σ * n⌋₊`, allowing rare large jumps controlled
   by a conditional tail probability `γ` and absolute bound `θ`.
4. **Nontrivial witness** (`ProbabilityTheory.exists_nontrivial_warnke_dem_witness`): a concrete
   non-degenerate instantiation on `Bool` with nontrivial variance, non-constant ODE solution, and
   strictly positive probability lower bound.

## Main declarations

* `ProbabilityTheory.measureReal_partialSups_abs_ge_le_of_bounded_martingale`
* `ProbabilityTheory.exists_unique_ode_on_open_domain`
* `ProbabilityTheory.warnke_differential_equation_method_unique`
* `ProbabilityTheory.warnke_differential_equation_method`
* `ProbabilityTheory.exists_nontrivial_warnke_dem_witness`

## References

* Patrick Bennett, Colin Cooper, Alan Frieze, *Rainbow Greedy Matching Algorithms*,
  arXiv:2307.00657 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Maximal two-sided Azuma--Hoeffding inequality -/

section MaximalAzuma

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private lemma ae_abs_le_of_bounded_steps {X : ℕ → Ω → ℝ} {N : ℕ} {c : ℝ}
    (hX0 : X 0 =ᵐ[μ] 0) (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c)
    {m : ℕ} (hm : m ≤ N) :
    ∀ᵐ ω ∂μ, |X m ω| ≤ (m : ℝ) * c := by
  induction m with
  | zero =>
    filter_upwards [hX0] with ω hω
    simp only [Pi.zero_apply, hω, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hm
    filter_upwards [ih hkN.le, hstep k hkN] with ω h1 h2
    have htri : |X (k + 1) ω| ≤ |X k ω| + |X (k + 1) ω - X k ω| := by
      simpa only [add_sub_cancel] using abs_add_le (X k ω) (X (k + 1) ω - X k ω)
    push_cast
    linarith

private lemma integrable_exp_mul_of_bounded_steps [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    (hM0 : M 0 =ᵐ[μ] 0) {N : ℕ} {c : ℝ}
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c)
    {lam : ℝ} (hlam : 0 ≤ lam) {m : ℕ} (hm : m ≤ N) :
    Integrable (fun ω ↦ Real.exp (lam * M m ω)) μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ Real.exp (lam * M m ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable (((hM m).mono (ℱ.le m)).const_mul lam)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (lam * ((m : ℝ) * c))) ?_
  filter_upwards [ae_abs_le_of_bounded_steps hM0 hstep hm] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam

private lemma submartingale_exp_stopped [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : M 0 =ᵐ[μ] 0) {N : ℕ} {c lam : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) :
    Submartingale (fun t ω ↦ Real.exp (lam * M (min t N) ω)) ℱ μ := by
  let Y : ℕ → Ω → ℝ := fun t ω ↦ Real.exp (lam * M (min t N) ω)
  have hadp : StronglyAdapted ℱ Y := fun t ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((hM.stronglyMeasurable (min t N)).mono (ℱ.mono (min_le_left t N))).const_mul lam)
  have hint : ∀ t, Integrable (Y t) μ := fun t ↦
    integrable_exp_mul_of_bounded_steps hM.stronglyAdapted hM0 hstep hlam (min_le_right t N)
  refine submartingale_nat hadp hint fun k ↦ ?_
  by_cases hk : k < N
  · have h1 : min (k + 1) N = k + 1 := min_eq_left (Nat.succ_le_of_lt hk)
    have h2 : min k N = k := min_eq_left hk.le
    let Δ : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
    let G : Ω → ℝ := fun ω ↦ Real.exp (lam * Δ ω)
    have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
    have hG_meas : StronglyMeasurable G :=
      Real.continuous_exp.comp_stronglyMeasurable
        ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM.stronglyMeasurable k).mono (ℱ.le k))).const_mul lam)
    have hG_int : Integrable G μ := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable (Real.exp (lam * c)) ?_
      filter_upwards [hstep k hk] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
    have hfact : Y (k + 1) = Y k * G := by
      ext ω
      simp only [Y, G, Δ, Pi.mul_apply, h1, h2]
      rw [← Real.exp_add]
      congr 1
      ring
    have hpull : μ[Y (k + 1) | ℱ k] =ᵐ[μ] Y k * μ[G | ℱ k] := by
      rw [hfact]
      exact condExp_mul_of_stronglyMeasurable_left (hadp k) (hfact ▸ hint (k + 1)) hG_int
    have hlin_int : Integrable (fun ω ↦ 1 + lam * Δ ω) μ :=
      (integrable_const (1 : ℝ)).add (hΔ_int.const_mul lam)
    have hlin_le : (fun ω ↦ 1 + lam * Δ ω) ≤ᵐ[μ] G :=
      ae_of_all _ fun ω ↦ by simpa only [G, add_comm] using Real.add_one_le_exp (lam * Δ ω)
    have hce_lin : μ[fun ω ↦ 1 + lam * Δ ω | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hlin_eq : (fun ω ↦ 1 + lam * Δ ω) = (fun _ ↦ (1 : ℝ)) + lam • Δ := rfl
      rw [hlin_eq]
      have hadd := condExp_add (integrable_const (μ := μ) (1 : ℝ)) (hΔ_int.smul lam) (ℱ k)
      have hsmul := condExp_smul (μ := μ) lam Δ (ℱ k)
      have hzero : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
        have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
        have hself := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
          (hM.integrable k)
        filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ k)] with ω hs hm
        change μ[M (k + 1) - M k | ℱ k] ω = 0
        rw [hs, Pi.sub_apply, hm, hself, sub_self]
      have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
      filter_upwards [hadd, hsmul, hzero] with ω ha hs hz
      simp only [Pi.add_apply, hc1, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hs hz
      rw [ha, hs, hz, mul_zero, add_zero]
    have hce_ge_one : (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] μ[G | ℱ k] := by
      filter_upwards [hce_lin, condExp_mono hlin_int hG_int hlin_le (m := ℱ k)] with ω h1 h2
      linarith
    filter_upwards [hpull, hce_ge_one] with ω hp hge
    rw [hp, Pi.mul_apply]
    have hYk_pos : 0 ≤ Y k ω := (Real.exp_pos _).le
    calc Y k ω = Y k ω * 1 := (mul_one _).symm
      _ ≤ Y k ω * μ[G | ℱ k] ω := mul_le_mul_of_nonneg_left hge hYk_pos
  · have h1 : min (k + 1) N = N := min_eq_right (Nat.le_succ_of_le (not_lt.mp hk))
    have h2 : min k N = N := min_eq_right (not_lt.mp hk)
    have heq : Y (k + 1) = Y k := by ext ω; simp only [Y, h1, h2]
    change Y k ≤ᵐ[μ] μ[Y (k + 1) | ℱ k]
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)]

private lemma integral_exp_mul_martingale_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : M 0 =ᵐ[μ] 0) {N : ℕ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {m : ℕ} (hm : m ≤ N) :
    ∫ ω, Real.exp (lam * M m ω) ∂μ ≤ Real.exp ((m : ℝ) * c ^ 2 * lam ^ 2 / 2) := by
  induction m with
  | zero =>
    have h0 : (fun ω ↦ Real.exp (lam * M 0 ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hM0] with ω hω
      have hω0 : M 0 ω = 0 := hω
      simp only [hω0, mul_zero, Real.exp_zero]
    rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hm
    let Δ : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
    let W : Ω → ℝ := fun ω ↦ Real.exp (lam * M k ω)
    let G : Ω → ℝ := fun ω ↦ Real.exp (lam * Δ ω)
    have hW_meas : StronglyMeasurable[ℱ k] W :=
      Real.continuous_exp.comp_stronglyMeasurable ((hM.stronglyMeasurable k).const_mul lam)
    have hW_int : Integrable W μ :=
      integrable_exp_mul_of_bounded_steps hM.stronglyAdapted hM0 hstep hlam hkN.le
    have hWG_int : Integrable (W * G) μ := by
      have heq : W * G = fun ω ↦ Real.exp (lam * M (k + 1) ω) := by
        ext ω; simp only [W, G, Δ, Pi.mul_apply, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact integrable_exp_mul_of_bounded_steps hM.stronglyAdapted hM0 hstep hlam hm
    have hG_meas : StronglyMeasurable G :=
      Real.continuous_exp.comp_stronglyMeasurable
        ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM.stronglyMeasurable k).mono (ℱ.le k))).const_mul lam)
    have hG_int : Integrable G μ := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable (Real.exp (lam * c)) ?_
      filter_upwards [hstep k hkN] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
    have hΔ_meas : AEMeasurable Δ μ :=
      (((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k))).measurable.aemeasurable
    have hΔ_mem : ∀ᵐ ω ∂μ, Δ ω ∈ Set.Icc (-c) c := by
      filter_upwards [hstep k hkN] with ω hω
      exact abs_le.mp hω
    have hΔ_zero : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
      have hself := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
        (hM.integrable k)
      filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ k)] with ω hs hm
      change μ[M (k + 1) - M k | ℱ k] ω = 0
      rw [hs, Pi.sub_apply, hm, hself, sub_self]
    have hhoeff := TauCeti.Probability.condExp_exp_mul_le (ℱ.le k) hΔ_meas hΔ_mem hΔ_zero lam
    have hnorm_c : ((‖c - (-c)‖₊ : ℝ) / 2) = c := by
      rw [sub_neg_eq_add, ← two_mul, coe_nnNorm, Real.norm_of_nonneg (by linarith)]
      ring
    have hhoeff' : μ[G | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (c ^ 2 * lam ^ 2 / 2) := by
      filter_upwards [hhoeff] with ω hω
      rw [← hnorm_c]
      exact hω
    have hpull := condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int hG_int
    have hstep_ae : μ[W * G | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (c ^ 2 * lam ^ 2 / 2) * W ω := by
      filter_upwards [hpull, hhoeff'] with ω hp hh
      rw [hp, Pi.mul_apply, mul_comm (W ω)]
      exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    have heq_fn : (fun ω ↦ Real.exp (lam * M (k + 1) ω)) = W * G := by
      ext ω; simp only [W, G, Δ, Pi.mul_apply, ← Real.exp_add]; congr 1; ring
    calc ∫ ω, Real.exp (lam * M (k + 1) ω) ∂μ
        = ∫ ω, (W * G) ω ∂μ := by rw [heq_fn]
      _ = ∫ ω, μ[W * G | ℱ k] ω ∂μ := (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ ω, Real.exp (c ^ 2 * lam ^ 2 / 2) * W ω ∂μ :=
          integral_mono_ae integrable_condExp (hW_int.const_mul _) hstep_ae
      _ = Real.exp (c ^ 2 * lam ^ 2 / 2) * ∫ ω, W ω ∂μ := integral_const_mul _ _
      _ ≤ Real.exp (c ^ 2 * lam ^ 2 / 2) * Real.exp ((k : ℝ) * c ^ 2 * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (ih hkN.le) (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * c ^ 2 * lam ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

private lemma measureReal_exists_le_ge_le_of_martingale [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : M 0 =ᵐ[μ] 0) {N : ℕ} {c ε : ℝ} (hN : 0 < N) (hc : 0 < c) (hε : 0 ≤ ε)
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) :
    μ.real {ω | ∃ t ≤ N, ε ≤ M t ω} ≤ Real.exp (-ε ^ 2 / (2 * (N : ℝ) * c ^ 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let lam : ℝ := ε / ((N : ℝ) * c ^ 2)
  have hlam : 0 ≤ lam := by positivity
  let Y : ℕ → Ω → ℝ := fun t ω ↦ Real.exp (lam * M (min t N) ω)
  have hY : Submartingale Y ℱ μ := submartingale_exp_stopped hM hM0 hlam hstep
  let l : ℝ≥0 := ⟨Real.exp (lam * ε), (Real.exp_pos _).le⟩
  have hl_pos : 0 < (l : ℝ) := Real.exp_pos _
  have hdoob := hY.mul_measure_exists_le_le_le l N (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have htoReal : (l : ℝ) * μ.real {ω | ∃ t ≤ N, (l : ℝ) ≤ Y t ω} ≤ ∫ ω, Y N ω ∂μ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
    have hnn : 0 ≤ ∫ ω, Y N ω ∂μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hnn] at h1
    exact h1
  have hsub : {ω | ∃ t ≤ N, ε ≤ M t ω} ⊆ {ω | ∃ t ≤ N, (l : ℝ) ≤ Y t ω} := by
    rintro ω ⟨t, htN, hMt⟩
    refine ⟨t, htN, ?_⟩
    change Real.exp (lam * ε) ≤ Y t ω
    dsimp only [Y]
    rw [min_eq_left htN, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hMt hlam
  have hYN : ∫ ω, Y N ω ∂μ ≤ Real.exp ((N : ℝ) * c ^ 2 * lam ^ 2 / 2) := by
    simpa only [Y, min_self] using integral_exp_mul_martingale_le hM hM0 hc.le hlam hstep le_rfl
  have hmul_le : Real.exp (lam * ε) * μ.real {ω | ∃ t ≤ N, ε ≤ M t ω} ≤
      Real.exp ((N : ℝ) * c ^ 2 * lam ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl_pos.le).trans (htoReal.trans hYN)
  have hdiv : μ.real {ω | ∃ t ≤ N, ε ≤ M t ω} ≤
      Real.exp ((N : ℝ) * c ^ 2 * lam ^ 2 / 2 - lam * ε) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmul_le
  refine hdiv.trans_eq ?_
  congr 1
  dsimp only [lam]
  field_simp [hN_pos.ne', hc.ne']
  ring

/-- **Maximal two-sided Azuma--Hoeffding inequality**: for a martingale `M` adapted to a
filtration `ℱ` on a probability space `(Ω, mΩ, μ)` with `M 0 =ᵐ[μ] 0` and one-step increments
bounded almost surely by `c > 0` up to horizon `N > 0`, the running maximum satisfies
`μ.real {ω | ∃ t ≤ N, ε ≤ |M t ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * N * c ^ 2))` for every
`ε ≥ 0`. -/
theorem measureReal_partialSups_abs_ge_le_of_bounded_martingale [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {N : ℕ} {c ε : ℝ} (hN : 0 < N) (hc : 0 < c) (hε : 0 ≤ ε)
    (hstep : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) :
    μ.real {ω | ∃ t ≤ N, ε ≤ |M t ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * c ^ 2)) := by
  have hM0_neg : (-M) 0 =ᵐ[μ] 0 := by
    filter_upwards [hM0] with ω hω
    simp only [Pi.neg_apply, Pi.zero_apply, hω, neg_zero]
  have hstep_neg : ∀ k < N, ∀ᵐ ω ∂μ, |(-M) (k + 1) ω - (-M) k ω| ≤ c := fun k hk ↦ by
    filter_upwards [hstep k hk] with ω hω
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have hupper := measureReal_exists_le_ge_le_of_martingale hM hM0 hN hc hε hstep
  have hlower := measureReal_exists_le_ge_le_of_martingale hM.neg hM0_neg hN hc hε hstep_neg
  have hsub : {ω | ∃ t ≤ N, ε ≤ |M t ω|} ⊆
      {ω | ∃ t ≤ N, ε ≤ M t ω} ∪ {ω | ∃ t ≤ N, ε ≤ (-M) t ω} := by
    rintro ω ⟨t, htN, habs⟩
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨t, htN, hpos⟩
    · exact Or.inr ⟨t, htN, hneg⟩
  calc μ.real {ω | ∃ t ≤ N, ε ≤ |M t ω|}
      ≤ μ.real ({ω | ∃ t ≤ N, ε ≤ M t ω} ∪ {ω | ∃ t ≤ N, ε ≤ (-M) t ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ t ≤ N, ε ≤ M t ω} + μ.real {ω | ∃ t ≤ N, ε ≤ (-M) t ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * c ^ 2)) := by linarith

end MaximalAzuma

/-! ### ODE existence and uniqueness on open domains -/

section ODEExistUnique

private lemma lipschitzOnWith_slice {a : ℕ} {D : Set (ℝ × (Fin a → ℝ))}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {L : ℝ}
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D) (τ : ℝ) :
    LipschitzOnWith (Real.toNNReal L) (fun w ↦ F (τ, w)) {w | (τ, w) ∈ D} := by
  intro w₁ hw₁ w₂ hw₂
  rw [edist_pi_le_iff]
  intro k
  have hk := hLip k hw₁ hw₂
  have hed : edist (τ, w₁) (τ, w₂) = edist w₁ w₂ := by
    simp only [Prod.edist_eq, edist_self, max_eq_right zero_le]
  simpa only [hed] using hk

private lemma hasDerivWithinAt_Ici_of_Icc {a : ℕ} {f : ℝ → Fin a → ℝ}
    {f' : ℝ → Fin a → ℝ} {t₀ t₁ τ : ℝ}
    (hf : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt f (f' t) (Set.Icc t₀ t₁) t)
    (hτ : τ ∈ Set.Ico t₀ t₁) :
    HasDerivWithinAt f (f' τ) (Set.Ici τ) τ := by
  refine (hf τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin ?_
  have hmem : Set.Ico τ t₁ ∈ 𝓝[Set.Ici τ] τ := by
    rw [← Set.Ici_inter_Iio]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds hτ.2)
  exact Filter.mem_of_superset hmem fun t ht ↦ ⟨hτ.1.trans ht.1, ht.2.le⟩

private lemma eqOn_of_ode_on_Icc {a : ℕ} {D : Set (ℝ × (Fin a → ℝ))}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {L t₀ t₁ : ℝ}
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D)
    {y₁ y₂ : ℝ → Fin a → ℝ} (hy0 : y₁ t₀ = y₂ t₀)
    (hy₁_mem : ∀ τ ∈ Set.Ico t₀ t₁, (τ, y₁ τ) ∈ D)
    (hy₂_mem : ∀ τ ∈ Set.Ico t₀ t₁, (τ, y₂ τ) ∈ D)
    (hy₁_deriv : ∀ τ ∈ Set.Icc t₀ t₁, HasDerivWithinAt y₁ (F (τ, y₁ τ)) (Set.Icc t₀ t₁) τ)
    (hy₂_deriv : ∀ τ ∈ Set.Icc t₀ t₁, HasDerivWithinAt y₂ (F (τ, y₂ τ)) (Set.Icc t₀ t₁) τ) :
    Set.EqOn y₁ y₂ (Set.Icc t₀ t₁) :=
  ODE_solution_unique_of_mem_Icc_right
    (v := fun τ w ↦ F (τ, w)) (s := fun τ ↦ {w | (τ, w) ∈ D}) (K := Real.toNNReal L)
    (fun τ _ ↦ lipschitzOnWith_slice hLip τ)
    (fun τ hτ ↦ (hy₁_deriv τ hτ).continuousWithinAt)
    (fun _ hτ ↦ hasDerivWithinAt_Ici_of_Icc hy₁_deriv hτ)
    (fun τ hτ ↦ hy₁_mem τ hτ)
    (fun τ hτ ↦ (hy₂_deriv τ hτ).continuousWithinAt)
    (fun _ hτ ↦ hasDerivWithinAt_Ici_of_Icc hy₂_deriv hτ)
    (fun τ hτ ↦ hy₂_mem τ hτ)
    hy0

/-- **Local Picard--Lindelöf existence and uniqueness on an open domain**: given an open set
`D ⊆ ℝ × (Fin a → ℝ)` containing `(t₀, y₀)` on which `F` is coordinatewise `ℓ_∞`-Lipschitz with
constant `L ≥ 0` and bounded in magnitude by `R ≥ 0`, there exist `δ > 0` and a unique solution
`y : ℝ → Fin a → ℝ` on `[t₀, t₀ + δ]` with `y t₀ = y₀` staying inside `D` and satisfying
`HasDerivWithinAt y (F (τ, y τ)) (Set.Icc t₀ (t₀ + δ)) τ`. -/
theorem exists_unique_ode_on_open_domain
    {a : ℕ} {D : Set (ℝ × (Fin a → ℝ))} (hD_open : IsOpen D)
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {L R : ℝ} (_hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D)
    (hF_bound : ∀ z ∈ D, ∀ k, |F z k| ≤ R)
    {t₀ : ℝ} {y₀ : Fin a → ℝ} (hmem : (t₀, y₀) ∈ D) :
    ∃ δ > 0, ∃ y : ℝ → Fin a → ℝ,
      y t₀ = y₀ ∧
      (∀ τ ∈ Set.Icc t₀ (t₀ + δ), (τ, y τ) ∈ D) ∧
      (∀ τ ∈ Set.Icc t₀ (t₀ + δ),
        HasDerivWithinAt y (F (τ, y τ)) (Set.Icc t₀ (t₀ + δ)) τ) ∧
      ∀ z : ℝ → Fin a → ℝ, z t₀ = y₀ →
        (∀ τ ∈ Set.Icc t₀ (t₀ + δ), (τ, z τ) ∈ D) →
        (∀ τ ∈ Set.Icc t₀ (t₀ + δ),
          HasDerivWithinAt z (F (τ, z τ)) (Set.Icc t₀ (t₀ + δ)) τ) →
        Set.EqOn z y (Set.Icc t₀ (t₀ + δ)) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open (t₀, y₀) hmem
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  have hcb_sub : Metric.closedBall (t₀, y₀) ρ ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hRM : R ≤ M := le_max_left R 1
  have h1M : 1 ≤ M := le_max_right R 1
  let δ : ℝ := ρ / M
  have hδ_pos : 0 < δ := div_pos hρ_pos hM_pos
  have hδ_le_ρ : δ ≤ ρ := div_le_self hρ_pos.le h1M
  have hRδ_le : R * δ ≤ ρ := by
    calc R * δ ≤ M * (ρ / M) := mul_le_mul_of_nonneg_right hRM hδ_pos.le
      _ = ρ := mul_div_cancel₀ ρ hM_pos.ne'
  have hbox : ∀ τ ∈ Set.Icc t₀ (t₀ + δ), ∀ w ∈ Metric.closedBall y₀ ρ, (τ, w) ∈ D := by
    intro τ hτ w hw
    refine hcb_sub ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, Metric.mem_closedBall.mp hw⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith [hτ.2]
  have hρ_coe : (Real.toNNReal ρ : ℝ) = ρ := Real.coe_toNNReal ρ hρ_pos.le
  have hR_coe : (Real.toNNReal R : ℝ) = R := Real.coe_toNNReal R hR
  have hpl : IsPicardLindelof (fun τ w ↦ F (τ, w))
      (tmin := t₀) (tmax := t₀ + δ) ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩
      y₀ (Real.toNNReal ρ) 0 (Real.toNNReal R) (Real.toNNReal L) := by
    refine
      { lipschitzOnWith := fun τ hτ ↦
          (lipschitzOnWith_slice hLip τ).mono fun w hw ↦ hbox τ hτ w (hρ_coe ▸ hw)
        continuousOn := fun w hw ↦ by
          have hw' : w ∈ Metric.closedBall y₀ ρ := hρ_coe ▸ hw
          have hlip_t : LipschitzOnWith (Real.toNNReal L) (fun τ ↦ F (τ, w))
              (Set.Icc t₀ (t₀ + δ)) := by
            intro τ₁ hτ₁ τ₂ hτ₂
            rw [edist_pi_le_iff]
            intro k
            have hk := hLip k (hbox τ₁ hτ₁ w hw') (hbox τ₂ hτ₂ w hw')
            have hed : edist (τ₁, w) (τ₂, w) = edist τ₁ τ₂ := by
              simp only [Prod.edist_eq, edist_self, max_eq_left zero_le]
            simpa only [hed] using hk
          exact hlip_t.continuousOn
        norm_le := fun τ hτ w hw ↦ by
          rw [hR_coe, pi_norm_le_iff_of_nonneg hR]
          intro k
          simpa only [Real.norm_eq_abs] using hF_bound (τ, w) (hbox τ hτ w (hρ_coe ▸ hw)) k
        mul_max_le := by
          rw [hR_coe, hρ_coe]
          have hmax : max (t₀ + δ - t₀) (t₀ - t₀) = δ := by
            rw [add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le]
          rw [hmax, NNReal.coe_zero, sub_zero]
          exact hRδ_le }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  let y : ℝ → Fin a → ℝ := α.compProj
  have hy0 : y t₀ = y₀ := by
    have ht₀_mem : t₀ ∈ Set.Icc t₀ (t₀ + δ) := Set.left_mem_Icc.mpr (by linarith)
    change α.compProj t₀ = y₀
    rw [ODE.FunSpace.compProj_of_mem ht₀_mem, ← hα, ODE.FunSpace.next_apply₀]
  have hy_cb : ∀ τ ∈ Set.Icc t₀ (t₀ + δ), y τ ∈ Metric.closedBall y₀ ρ := fun τ _ ↦
    hρ_coe ▸ α.compProj_mem_closedBall hpl.mul_max_le
  have hy_mem : ∀ τ ∈ Set.Icc t₀ (t₀ + δ), (τ, y τ) ∈ D := fun τ hτ ↦
    hbox τ hτ (y τ) (hy_cb τ hτ)
  have hy_deriv : ∀ τ ∈ Set.Icc t₀ (t₀ + δ),
      HasDerivWithinAt y (F (τ, y τ)) (Set.Icc t₀ (t₀ + δ)) τ := fun τ hτ ↦ by
    refine (ODE.hasDerivWithinAt_picard_Icc (Set.left_mem_Icc.mpr (by linarith))
      hpl.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun τ' _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) y₀ hτ).congr_of_mem ?_ hτ
    intro τ' hτ'
    change α.compProj τ' = _
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hτ', ODE.FunSpace.next_apply]
  refine ⟨δ, hδ_pos, y, hy0, hy_mem, hy_deriv, fun z hz0 hz_mem hz_deriv ↦ ?_⟩
  exact eqOn_of_ode_on_Icc hLip (hz0.trans hy0.symm)
    (fun τ hτ ↦ hz_mem τ (Set.Ico_subset_Icc_self hτ))
    (fun τ hτ ↦ hy_mem τ (Set.Ico_subset_Icc_self hτ))
    hz_deriv hy_deriv

/-- **Global uniqueness of ODE trajectories on `[0, σ]`**: any two solutions `y₁, y₂` of
`y' = F (τ, y)` on `[0, σ]` with `y₁ 0 = y₂ 0` that remain inside a domain `D` where `F` is
coordinatewise `ℓ_∞`-Lipschitz agree everywhere on `[0, σ]`. -/
theorem warnke_differential_equation_method_unique
    {a : ℕ} {D : Set (ℝ × (Fin a → ℝ))}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {L σ : ℝ}
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D)
    {y₁ y₂ : ℝ → Fin a → ℝ} (hy0 : y₁ 0 = y₂ 0)
    (hy₁_mem : ∀ τ ∈ Set.Ico 0 σ, (τ, y₁ τ) ∈ D)
    (hy₂_mem : ∀ τ ∈ Set.Ico 0 σ, (τ, y₂ τ) ∈ D)
    (hy₁_deriv : ∀ τ ∈ Set.Icc 0 σ, HasDerivWithinAt y₁ (F (τ, y₁ τ)) (Set.Icc 0 σ) τ)
    (hy₂_deriv : ∀ τ ∈ Set.Icc 0 σ, HasDerivWithinAt y₂ (F (τ, y₂ τ)) (Set.Icc 0 σ) τ) :
    Set.EqOn y₁ y₂ (Set.Icc 0 σ) :=
  eqOn_of_ode_on_Icc hLip hy0 hy₁_mem hy₂_mem hy₁_deriv hy₂_deriv

end ODEExistUnique

/-! ### Warnke's differential equation method -/

section DifferentialEquationMethod

private lemma hasDerivAt_coord_of_Ioo {a : ℕ} {y : ℝ → Fin a → ℝ}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {σ τ : ℝ}
    (hy_deriv : ∀ t ∈ Set.Icc 0 σ, HasDerivWithinAt y (F (t, y t)) (Set.Icc 0 σ) t)
    (hτ : τ ∈ Set.Ioo 0 σ) (k : Fin a) :
    HasDerivAt (fun t ↦ y t k) (F (τ, y τ) k) τ := by
  have h1 : HasDerivAt y (F (τ, y τ)) τ :=
    (hy_deriv τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  exact (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp_hasDerivAt τ h1

private lemma euler_step_bound {a n : ℕ} {D : Set (ℝ × (Fin a → ℝ))}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ} {L R σ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 1 ≤ R)
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D)
    (hF_bound : ∀ z ∈ D, ∀ k, |F z k| ≤ R)
    {y : ℝ → Fin a → ℝ}
    (hy_deriv : ∀ τ ∈ Set.Icc 0 σ, HasDerivWithinAt y (F (τ, y τ)) (Set.Icc 0 σ) τ)
    (hy_mem : ∀ τ ∈ Set.Ico 0 σ, (τ, y τ) ∈ D)
    {s : ℕ} (hs : ((s + 1 : ℕ) : ℝ) / n ≤ σ) (k : Fin a) :
    |F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
      (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n)| ≤ L * R / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t₀ : ℝ := (s : ℝ) / n
  set t₁ : ℝ := ((s + 1 : ℕ) : ℝ) / n
  have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (Nat.cast_nonneg s) hn_pos.le
  have ht_sub : t₁ - t₀ = 1 / n := by
    dsimp only [t₀, t₁]
    push_cast
    ring
  have ht_lt : t₀ < t₁ := by linarith [div_pos zero_lt_one hn_pos]
  have hIcc_sub : Set.Icc t₀ t₁ ⊆ Set.Icc 0 σ := fun τ hτ ↦ ⟨ht₀_nonneg.trans hτ.1, hτ.2.trans hs⟩
  have hy_cont : ∀ j, ContinuousOn (fun τ ↦ y τ j) (Set.Icc 0 σ) := fun j ↦
    (continuous_apply j).comp_continuousOn fun τ hτ ↦ (hy_deriv τ hτ).continuousWithinAt
  let g : ℝ → ℝ := fun τ ↦ y τ k - F (t₀, y t₀) k * (τ - t₀)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    ((hy_cont k).mono hIcc_sub).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_deriv : ∀ τ ∈ Set.Ioo t₀ t₁,
      HasDerivAt g (F (τ, y τ) k - F (t₀, y t₀) k) τ := fun τ hτ ↦ by
    have hτ' : τ ∈ Set.Ioo 0 σ := ⟨ht₀_nonneg.trans_lt hτ.1, hτ.2.trans_le hs⟩
    have h1 := hasDerivAt_coord_of_Ioo hy_deriv hτ' k
    have h2 : HasDerivAt (fun t ↦ F (t₀, y t₀) k * (t - t₀)) (F (t₀, y t₀) k) τ := by
      have hid : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 τ := (hasDerivAt_id' τ).sub_const t₀
      simpa only [mul_one] using hid.const_mul (F (t₀, y t₀) k)
    exact h1.sub h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun τ ↦ F (τ, y τ) k - F (t₀, y t₀) k) ht_lt hg_cont hg_deriv
  have hident : F (t₀, y t₀) k - (y t₁ k * n - y t₀ k * n) =
      -(F (c, y c) k - F (t₀, y t₀) k) := by
    rw [hslope]
    dsimp only [g]
    rw [sub_self, mul_zero, sub_zero, ht_sub]
    field_simp [hn_pos.ne']
    ring
  rw [hident, abs_neg]
  have hc_Ico : c ∈ Set.Ico 0 σ := ⟨ht₀_nonneg.trans hc.1.le, hc.2.trans_le hs⟩
  have ht₀_Ico : t₀ ∈ Set.Ico 0 σ := ⟨ht₀_nonneg, ht_lt.trans_le hs⟩
  have hdist_y : ∀ j : Fin a, dist (y c j) (y t₀ j) ≤ R / n := fun j ↦ by
    have hIcc_c : Set.Icc t₀ c ⊆ Set.Icc 0 σ := fun τ hτ ↦
      ⟨ht₀_nonneg.trans hτ.1, hτ.2.trans (hc.2.le.trans hs)⟩
    obtain ⟨ξ, hξ, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ y τ j)
      (fun τ ↦ F (τ, y τ) j) hc.1 ((hy_cont j).mono hIcc_c) fun τ hτ ↦
        hasDerivAt_coord_of_Ioo hy_deriv
          ⟨ht₀_nonneg.trans_lt hτ.1, hτ.2.trans_le (hc.2.le.trans hs)⟩ j
    have hξ_Ico : ξ ∈ Set.Ico 0 σ :=
      ⟨ht₀_nonneg.trans hξ.1.le, hξ.2.trans (hc.2.trans_le hs)⟩
    have hdiff_pos : 0 < c - t₀ := sub_pos.mpr hc.1
    have hdiff_le : c - t₀ ≤ 1 / n := by linarith [hc.2]
    have hy_eq : y c j - y t₀ j = F (ξ, y ξ) j * (c - t₀) := by
      rw [hξ_slope, div_mul_cancel₀ _ hdiff_pos.ne']
    rw [Real.dist_eq, hy_eq, abs_mul, abs_of_pos hdiff_pos]
    calc |F (ξ, y ξ) j| * (c - t₀)
        ≤ R * (1 / n) := mul_le_mul (hF_bound _ (hy_mem ξ hξ_Ico) j) hdiff_le hdiff_pos.le
          (by linarith)
      _ = R / n := by ring
  have hdist_prod : dist (c, y c) (t₀, y t₀) ≤ R / n := by
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ R / n)).mpr hdist_y⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have h1 : c - t₀ ≤ 1 / n := by linarith [hc.2]
    exact h1.trans (div_le_div_of_nonneg_right hR hn_pos.le)
  have hlip_c := (hLip k).dist_le_mul (c, y c) (hy_mem c hc_Ico) (t₀, y t₀) (hy_mem t₀ ht₀_Ico)
  rw [Real.coe_toNNReal L hL.le] at hlip_c
  calc |F (c, y c) k - F (t₀, y t₀) k|
      = dist (F (c, y c) k) (F (t₀, y t₀) k) := (Real.dist_eq _ _).symm
    _ ≤ L * dist (c, y c) (t₀, y t₀) := hlip_c
    _ ≤ L * (R / n) := mul_le_mul_of_nonneg_left hdist_prod hL.le
    _ = L * R / n := by ring

private lemma gronwall_seq_bound {L R T δ θ γ ε : ℝ} {n t : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hR : 1 ≤ R) (hT : 0 < T) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ)
    (hε : (δ + γ * θ) * min T L⁻¹ + R / n < ε) (ht : (t : ℝ) ≤ T * n) :
    (2 * ε * n + (δ + γ * θ + L * R / n) * n / L) * (1 + L / n) ^ t -
      (δ + γ * θ + L * R / n) * n / L < 3 * Real.exp (L * T) * ε * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_pos : 0 < R := by linarith
  have hε_pos : 0 < ε := by
    have h1 : 0 ≤ (δ + γ * θ) * min T L⁻¹ :=
      mul_nonneg (add_nonneg hδ (mul_nonneg hγ hθ)) (le_min hT.le (inv_nonneg.mpr hL.le))
    have h2 : 0 < R / n := div_pos hR_pos hn_pos
    linarith
  set p : ℝ := (1 + L / n) ^ t
  have hp_le : p ≤ Real.exp (L * T) := by
    have h1 : 1 + L / n ≤ Real.exp (L / n) := by
      simpa only [add_comm] using Real.add_one_le_exp (L / n)
    have h2 : p ≤ (Real.exp (L / n)) ^ t :=
      pow_le_pow_left₀ (by positivity) h1 t
    rw [← Real.exp_natCast_mul] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hmul : (t : ℝ) * (L / n) ≤ (T * n) * (L / n) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hp_sub_le_exp : p - 1 ≤ Real.exp (L * T) := by linarith
  have hp_sub_le_mul : p - 1 ≤ L * T * Real.exp (L * T) := by
    have h1 : 1 - L * T ≤ Real.exp (-(L * T)) := by
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(L * T))
    have h2 : (1 - L * T) * Real.exp (L * T) ≤ 1 := by
      calc (1 - L * T) * Real.exp (L * T)
          ≤ Real.exp (-(L * T)) * Real.exp (L * T) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hcoeff_le : (n : ℝ) / L * (p - 1) ≤ min T L⁻¹ * n * Real.exp (L * T) := by
    have hle1 : (n : ℝ) / L * (p - 1) ≤ T * n * Real.exp (L * T) := by
      calc (n : ℝ) / L * (p - 1)
          ≤ (n : ℝ) / L * (L * T * Real.exp (L * T)) :=
            mul_le_mul_of_nonneg_left hp_sub_le_mul (by positivity)
        _ = T * n * Real.exp (L * T) := by field_simp [hL.ne']
    have hle2 : (n : ℝ) / L * (p - 1) ≤ L⁻¹ * n * Real.exp (L * T) := by
      calc (n : ℝ) / L * (p - 1)
          ≤ (n : ℝ) / L * Real.exp (L * T) :=
            mul_le_mul_of_nonneg_left hp_sub_le_exp (by positivity)
        _ = L⁻¹ * n * Real.exp (L * T) := by ring
    rcases min_cases T L⁻¹ with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rwa [hmin]
    · rwa [hmin]
  have hterm1 : 2 * ε * n * p ≤ 2 * ε * n * Real.exp (L * T) :=
    mul_le_mul_of_nonneg_left hp_le (by positivity)
  have hterm2 : (δ + γ * θ) * ((n : ℝ) / L * (p - 1)) ≤
      (δ + γ * θ) * min T L⁻¹ * n * Real.exp (L * T) := by
    have := mul_le_mul_of_nonneg_left hcoeff_le (add_nonneg hδ (mul_nonneg hγ hθ))
    linarith
  have hterm3 : (L * R / n) * ((n : ℝ) / L * (p - 1)) ≤ R / n * n * Real.exp (L * T) := by
    have heq : (L * R / n) * ((n : ℝ) / L * (p - 1)) = R * (p - 1) := by
      field_simp [hL.ne', hn_pos.ne']
    have heq2 : R / n * n * Real.exp (L * T) = R * Real.exp (L * T) := by
      field_simp [hn_pos.ne']
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_left hp_sub_le_exp hR_pos.le
  have hrew : (2 * ε * n + (δ + γ * θ + L * R / n) * n / L) * p -
      (δ + γ * θ + L * R / n) * n / L =
      2 * ε * n * p + (δ + γ * θ) * ((n : ℝ) / L * (p - 1)) +
      (L * R / n) * ((n : ℝ) / L * (p - 1)) := by ring
  have hstrict :
      ((δ + γ * θ) * min T L⁻¹ + R / n) * (n * Real.exp (L * T)) <
        ε * (n * Real.exp (L * T)) :=
    mul_lt_mul_of_pos_right hε (mul_pos hn_pos (Real.exp_pos _))
  rw [hrew]
  linarith

/-- **Warnke's differential equation method** (L. Warnke, *On Wormald's Differential Equation
Method*, 2019): let `Y : Fin a → ℕ → Ω → ℝ` be an adapted, integrable discrete-time process on a
probability space `(Ω, mΩ, μ)` whose one-step conditional drift approximates an `ℓ_∞`-Lipschitz,
`R`-bounded vector field `F` on `D ⊆ ℝ × (Fin a → ℝ)` within `δ` while staying in `D`, and whose
increments are bounded by `θ` and exceed `φ > 0` with conditional probability at most `γ`. If
`y : ℝ → Fin a → ℝ` solves `y' = F (τ, y)` on `[0, σ]` (`0 ≤ σ ≤ T`) with initial value
`y 0 = yHat` approximated within `ε * n` by `Y · 0`, and the `3 * exp (L * T) * ε`-tube around
`(τ, y τ)` for `τ ∈ [0, σ)` lies in `D`, then whenever `(δ + γ * θ) * min T L⁻¹ + R / n < ε`,
the scaled trajectory stays within `3 * exp (L * T) * ε * n` of `n * y (t / n)` for all
`t ≤ ⌊σ * n⌋₊` with probability at least
`1 - 2 * a * exp (-n * ε ^ 2 / (8 * T * φ ^ 2)) - a * T * n * γ`. -/
theorem warnke_differential_equation_method
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a n : ℕ} (hn : 0 < n)
    {D : Set (ℝ × (Fin a → ℝ))}
    {F : ℝ × (Fin a → ℝ) → Fin a → ℝ}
    {L R T δ θ φ γ ε σ : ℝ}
    (hL : 0 < L) (hR : 1 ≤ R) (hT : 0 < T) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hφ : 0 < φ)
    (hγ : 0 ≤ γ) (hσ0 : 0 ≤ σ) (hσT : σ ≤ T)
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L) (fun z ↦ F z k) D)
    (hF_bound : ∀ z ∈ D, ∀ k, |F z k| ≤ R)
    {ℱ : Filtration ℕ mΩ}
    {Y : Fin a → ℕ → Ω → ℝ}
    (hY_meas : ∀ k t, StronglyMeasurable[ℱ t] (Y k t))
    (hY_int : ∀ k t, Integrable (Y k t) μ)
    (hTrend : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun j ↦ Y j t ω / n) ∈ D →
      |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω -
        F ((t : ℝ) / n, fun j ↦ Y j t ω / n) k| ≤ δ)
    (hStep_abs : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun j ↦ Y j t ω / n) ∈ D →
      |Y k (t + 1) ω - Y k t ω| ≤ θ)
    (hStep_prob : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun j ↦ Y j t ω / n) ∈ D →
      μ[{ω' | φ < |Y k (t + 1) ω' - Y k t ω'|}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω ≤ γ)
    {yHat : Fin a → ℝ}
    (hInit : ∀ᵐ ω ∂μ, ∀ k, |Y k 0 ω - yHat k * n| ≤ ε * n)
    {y : ℝ → Fin a → ℝ}
    (hy0 : y 0 = yHat)
    (hy_deriv : ∀ τ ∈ Set.Icc 0 σ, HasDerivWithinAt y (F (τ, y τ)) (Set.Icc 0 σ) τ)
    (hy_dist : ∀ τ ∈ Set.Ico 0 σ, ∀ w : Fin a → ℝ,
      (∀ k, |w k - y τ k| < 3 * Real.exp (L * T) * ε) → (τ, w) ∈ D)
    (hε : (δ + γ * θ) * min T L⁻¹ + R / n < ε) :
    1 - 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) - (a : ℝ) * T * n * γ ≤
      μ.real {ω | ∀ t ≤ ⌊σ * n⌋₊, ∀ k,
        |Y k t ω - y ((t : ℝ) / n) k * n| < 3 * Real.exp (L * T) * ε * n} := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_pos : 0 < R := by linarith
  have hε_pos : 0 < ε := by
    have h1 : 0 ≤ (δ + γ * θ) * min T L⁻¹ :=
      mul_nonneg (add_nonneg hδ (mul_nonneg hγ hθ)) (le_min hT.le (inv_nonneg.mpr hL.le))
    have h2 : 0 < R / n := div_pos hR_pos hn_pos
    linarith
  set N : ℕ := ⌊σ * n⌋₊
  set B : ℝ := 3 * Real.exp (L * T) * ε * n
  have hN_le_σn : (N : ℝ) ≤ σ * n := Nat.floor_le (mul_nonneg hσ0 hn_pos.le)
  have hN_le_Tn : (N : ℝ) ≤ T * n := hN_le_σn.trans (mul_le_mul_of_nonneg_right hσT hn_pos.le)
  have hεn_lt_B : ε * n < B := by
    have hexp_ge : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL.le hT.le)
    have hεn_pos : 0 < ε * n := mul_pos hε_pos hn_pos
    dsimp only [B]
    nlinarith
  by_cases hN0 : N = 0
  · have hG_ae : ∀ᵐ ω ∂μ, ∀ t ≤ N, ∀ k, |Y k t ω - y ((t : ℝ) / n) k * n| < B := by
      filter_upwards [hInit] with ω hω t ht k
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero (hN0 ▸ ht)
      simp only [Nat.cast_zero, zero_div, hy0]
      exact (hω k).trans_lt hεn_lt_B
    have hset_ae :
        ({ω | ∀ t ≤ N, ∀ k, |Y k t ω - y ((t : ℝ) / n) k * n| < B} : Set Ω) =ᵐ[μ] Set.univ := by
      filter_upwards [hG_ae] with ω hω
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
    rw [measureReal_congr hset_ae, probReal_univ]
    have hsub1 : 0 ≤ 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := by
      positivity
    have hsub2 : 0 ≤ (a : ℝ) * T * n * γ := by positivity
    linarith
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  let A : ℕ → Set Ω :=
    fun s ↦ {ω | ∀ r ≤ s, ∀ j : Fin a, |Y j r ω - y ((r : ℝ) / n) j * n| < B}
  have hA_meas : ∀ s, MeasurableSet[ℱ s] (A s) := fun s ↦ by
    have hrew : A s = ⋂ r ∈ Finset.range (s + 1), ⋂ j : Fin a,
        {ω | |Y j r ω - y ((r : ℝ) / n) j * n| < B} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [hrew]
    refine Finset.measurableSet_biInter _ fun r hr ↦ MeasurableSet.iInter fun j ↦ ?_
    have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmeas_Yr : Measurable[ℱ s] (Y j r) :=
      ((hY_meas j r).mono (ℱ.mono hr_le)).measurable
    exact measurableSet_lt (continuous_abs.measurable.comp (hmeas_Yr.sub measurable_const))
      measurable_const
  have hA_mem_D : ∀ {s}, s < N → ∀ {ω}, ω ∈ A s →
      ((s : ℝ) / n, fun j ↦ Y j s ω / n) ∈ D := fun {s} hs {ω} hω ↦ by
    have hs_lt : (s : ℝ) / n < σ := by
      rw [div_lt_iff₀ hn_pos]
      exact (Nat.cast_lt.mpr hs).trans_le hN_le_σn
    refine hy_dist ((s : ℝ) / n) ⟨div_nonneg (Nat.cast_nonneg s) hn_pos.le, hs_lt⟩ _ fun j ↦ ?_
    have hj : |Y j s ω - y ((s : ℝ) / n) j * n| < B := hω s le_rfl j
    have heq : Y j s ω / n - y ((s : ℝ) / n) j = (Y j s ω - y ((s : ℝ) / n) j * n) / n := by
      field_simp [hn_pos.ne']
    rw [heq, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    exact hj
  have hy_mem_D : ∀ τ ∈ Set.Ico 0 σ, (τ, y τ) ∈ D := fun τ hτ ↦
    hy_dist τ hτ (y τ) fun k ↦ by
      rw [sub_self, abs_zero]
      positivity
  let Δ : Fin a → ℕ → Ω → ℝ := fun k s ω ↦ Y k (s + 1) ω - Y k s ω
  have hΔ_meas : ∀ k s, StronglyMeasurable[ℱ (s + 1)] (Δ k s) := fun k s ↦
    (hY_meas k (s + 1)).sub ((hY_meas k s).mono (ℱ.mono (Nat.le_succ s)))
  have hΔ_int : ∀ k s, Integrable (Δ k s) μ := fun k s ↦
    (hY_int k (s + 1)).sub (hY_int k s)
  let J : ℕ → Fin a → Set Ω := fun s k ↦ {ω | φ < |Δ k s ω|}
  have hJ_meas_F : ∀ s k, MeasurableSet[ℱ (s + 1)] (J s k) := fun s k ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hΔ_meas k s).measurable)
  have hJ_meas : ∀ s k, MeasurableSet (J s k) := fun s k ↦ ℱ.le (s + 1) _ (hJ_meas_F s k)
  let BadJump : ℕ → Fin a → Set Ω := fun s k ↦ A s ∩ J s k
  have hBadJump_le : ∀ s < N, ∀ k : Fin a, μ.real (BadJump s k) ≤ γ := fun s hs k ↦ by
    let ind : Ω → ℝ := (J s k).indicator (fun _ ↦ (1 : ℝ))
    have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator (hJ_meas s k)
    have hprob_eq : μ.real (BadJump s k) = ∫ ω in A s, ind ω ∂μ := by
      rw [setIntegral_indicator (hJ_meas s k), setIntegral_const, smul_eq_mul, mul_one]
    have hcond_eq : ∫ ω in A s, ind ω ∂μ = ∫ ω in A s, μ[ind | ℱ s] ω ∂μ :=
      (setIntegral_condExp (ℱ.le s) hind_int (hA_meas s)).symm
    have hae_le : ∀ᵐ ω ∂(μ.restrict (A s)), μ[ind | ℱ s] ω ≤ γ := by
      filter_upwards [ae_restrict_of_ae (hStep_prob s k),
        ae_restrict_mem (ℱ.le s _ (hA_meas s))] with ω hstep hωA
      exact hstep (hA_mem_D hs hωA)
    calc μ.real (BadJump s k)
        = ∫ ω in A s, μ[ind | ℱ s] ω ∂μ := hprob_eq.trans hcond_eq
      _ ≤ ∫ _ in A s, γ ∂μ :=
          setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (integrable_const γ).integrableOn hae_le
      _ = μ.real (A s) * γ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right measureReal_le_one hγ
      _ = γ := one_mul γ
  let E_jump : Set Ω := ⋃ s ∈ Finset.range N, ⋃ k ∈ (Finset.univ : Finset (Fin a)), BadJump s k
  have hE_jump_le : μ.real E_jump ≤ (a : ℝ) * T * n * γ := by
    calc μ.real E_jump
        ≤ ∑ s ∈ Finset.range N,
            μ.real (⋃ k ∈ (Finset.univ : Finset (Fin a)), BadJump s k) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ s ∈ Finset.range N, ∑ k : Fin a, μ.real (BadJump s k) :=
          Finset.sum_le_sum fun s _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range N, ∑ _ : Fin a, γ :=
          Finset.sum_le_sum fun s hs ↦
            Finset.sum_le_sum fun k _ ↦ hBadJump_le s (Finset.mem_range.mp hs) k
      _ = (N : ℝ) * ((a : ℝ) * γ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ (T * n) * ((a : ℝ) * γ) :=
          mul_le_mul_of_nonneg_right hN_le_Tn (mul_nonneg (Nat.cast_nonneg a) hγ)
      _ = (a : ℝ) * T * n * γ := by ring
  let Δt : Fin a → ℕ → Ω → ℝ :=
    fun k s ω ↦ (A s).indicator (fun ω' ↦ if |Δ k s ω'| ≤ φ then Δ k s ω' else 0) ω
  have hΔt_meas : ∀ k s, StronglyMeasurable[ℱ (s + 1)] (Δt k s) := fun k s ↦ by
    refine StronglyMeasurable.indicator ?_ (ℱ.mono (Nat.le_succ s) _ (hA_meas s))
    have hset : MeasurableSet[ℱ (s + 1)] {ω' | |Δ k s ω'| ≤ φ} :=
      measurableSet_le (continuous_abs.measurable.comp (hΔ_meas k s).measurable) measurable_const
    exact (hΔ_meas k s).ite hset stronglyMeasurable_const
  have hΔt_abs : ∀ k s ω, |Δt k s ω| ≤ φ := fun k s ω ↦ by
    dsimp only [Δt]
    by_cases hω : ω ∈ A s
    · rw [Set.indicator_of_mem hω]
      split_ifs with hle
      · exact hle
      · rw [abs_zero]; exact hφ.le
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact hφ.le
  have hΔt_int : ∀ k s, Integrable (Δt k s) μ := fun k s ↦
    Integrable.of_bound ((hΔt_meas k s).mono (ℱ.le (s + 1))).aestronglyMeasurable φ
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hΔt_abs k s ω)
  have hcond_Δt_abs : ∀ k s, ∀ᵐ ω ∂μ, |μ[Δt k s | ℱ s] ω| ≤ φ := fun k s ↦ by
    have hup : μ[Δt k s | ℱ s] ≤ᵐ[μ] fun _ ↦ φ := by
      have h := condExp_mono (hΔt_int k s) (integrable_const φ)
        (ae_of_all _ fun ω ↦ (abs_le.mp (hΔt_abs k s ω)).2) (m := ℱ s)
      rwa [condExp_const (ℱ.le s) φ] at h
    have hlo : (fun _ ↦ -φ) ≤ᵐ[μ] μ[Δt k s | ℱ s] := by
      have h := condExp_mono (integrable_const (-φ)) (hΔt_int k s)
        (ae_of_all _ fun ω ↦ (abs_le.mp (hΔt_abs k s ω)).1) (m := ℱ s)
      rwa [condExp_const (ℱ.le s) (-φ)] at h
    filter_upwards [hlo, hup] with ω h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  let Dmg : Fin a → ℕ → Ω → ℝ := fun k s ω ↦ Δt k s ω - μ[Δt k s | ℱ s] ω
  let M : Fin a → ℕ → Ω → ℝ := fun k t ω ↦ ∑ s ∈ Finset.range t, Dmg k s ω
  have hM_mg : ∀ k, Martingale (M k) ℱ μ := fun k ↦ by
    have hadp : StronglyAdapted ℱ (M k) := fun t ↦ by
      have hfn : M k t = ∑ s ∈ Finset.range t, Dmg k s := by
        ext ω; simp only [M, Finset.sum_apply]
      rw [hfn]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        ((hΔt_meas k s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).sub
          (stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hs).le))
    have hint : ∀ t, Integrable (M k t) μ := fun t ↦ by
      have hfn : M k t = ∑ s ∈ Finset.range t, Dmg k s := by
        ext ω; simp only [M, Finset.sum_apply]
      rw [hfn]
      exact integrable_finsetSum' _ fun s _ ↦ (hΔt_int k s).sub integrable_condExp
    refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun s ↦ ?_
    have hstep_eq : M k (s + 1) - M k s = Δt k s - μ[Δt k s | ℱ s] := by
      ext ω
      simp only [M, Dmg, Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
    rw [hstep_eq]
    filter_upwards [condExp_sub (hΔt_int k s) (integrable_condExp (m := ℱ s) (μ := μ)
      (f := Δt k s)) (ℱ s)] with ω hω
    have hce : μ[μ[Δt k s | ℱ s] | ℱ s] = μ[Δt k s | ℱ s] :=
      condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_condExp integrable_condExp
    simp only [Pi.zero_apply, hω, Pi.sub_apply, hce, sub_self]
  let E_mg : Set Ω := ⋃ k ∈ (Finset.univ : Finset (Fin a)), {ω | ∃ t ≤ N, ε * n ≤ |M k t ω|}
  have hE_mg_le :
      μ.real E_mg ≤ 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := by
    have hcoord : ∀ k : Fin a, μ.real {ω | ∃ t ≤ N, ε * n ≤ |M k t ω|} ≤
        2 * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := fun k ↦ by
      have hM0 : M k 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [M]
      have hMstep : ∀ s < N, ∀ᵐ ω ∂μ, |M k (s + 1) ω - M k s ω| ≤ 2 * φ := fun s _ ↦ by
        filter_upwards [hcond_Δt_abs k s] with ω hω
        have hdiff : M k (s + 1) ω - M k s ω = Δt k s ω - μ[Δt k s | ℱ s] ω := by
          simp only [M, Dmg, Finset.sum_range_succ, add_sub_cancel_left]
        rw [hdiff]
        calc |Δt k s ω - μ[Δt k s | ℱ s] ω|
            ≤ |Δt k s ω| + |μ[Δt k s | ℱ s] ω| := abs_sub _ _
          _ ≤ φ + φ := add_le_add (hΔt_abs k s ω) hω
          _ = 2 * φ := by ring
      have haz := measureReal_partialSups_abs_ge_le_of_bounded_martingale
        (hM_mg k) hM0 hN_pos (by positivity : (0 : ℝ) < 2 * φ)
        (mul_nonneg hε_pos.le hn_pos.le) hMstep
      refine haz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hden1 : 0 < 2 * (N : ℝ) * (2 * φ) ^ 2 := by positivity
      have hden2 : 0 < 8 * T * φ ^ 2 := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hmul : (N : ℝ) * (8 * (n : ℝ) * ε ^ 2 * φ ^ 2) ≤
          (T * n) * (8 * (n : ℝ) * ε ^ 2 * φ ^ 2) :=
        mul_le_mul_of_nonneg_right hN_le_Tn (by positivity)
      linarith
    calc μ.real E_mg
        ≤ ∑ k : Fin a, μ.real {ω | ∃ t ≤ N, ε * n ≤ |M k t ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ : Fin a, 2 * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hDrift_ae : ∀ s < N, ∀ k : Fin a, ∀ᵐ ω ∂μ, ω ∈ A s →
      |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ := by
    intro s hs k
    let Rrem : Ω → ℝ := (A s).indicator ((J s k).indicator (Δ k s))
    let Bnd : Ω → ℝ := (A s).indicator (fun ω ↦ θ * (J s k).indicator (fun _ ↦ (1 : ℝ)) ω)
    have hAs_mΩ : MeasurableSet (A s) := ℱ.le s _ (hA_meas s)
    have hRrem_int : Integrable Rrem μ :=
      ((hΔ_int k s).indicator (hJ_meas s k)).indicator hAs_mΩ
    have hBnd_int : Integrable Bnd μ :=
      (((integrable_const (1 : ℝ)).indicator (hJ_meas s k)).const_mul θ).indicator hAs_mΩ
    have hΔt_eq : Δt k s = (A s).indicator (Δ k s) - Rrem := by
      ext ω
      simp only [Δt, Rrem, Pi.sub_apply]
      by_cases hωA : ω ∈ A s
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]
        by_cases hle : |Δ k s ω| ≤ φ
        · have hnotJ : ω ∉ J s k := not_lt.mpr hle
          simp only [hle, ↓reduceIte, Set.indicator_of_notMem hnotJ, sub_zero]
        · have hmemJ : ω ∈ J s k := not_le.mp hle
          simp only [hle, ↓reduceIte, Set.indicator_of_mem hmemJ, sub_self]
      · simp only [Set.indicator_of_notMem hωA, sub_zero]
    have hRrem_le : Rrem ≤ᵐ[μ] Bnd := by
      filter_upwards [hStep_abs s k] with ω hstep
      dsimp only [Rrem, Bnd]
      by_cases hωA : ω ∈ A s
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]
        by_cases hωJ : ω ∈ J s k
        · rw [Set.indicator_of_mem hωJ, Set.indicator_of_mem hωJ, mul_one]
          exact (le_abs_self _).trans (hstep (hA_mem_D hs hωA))
        · rw [Set.indicator_of_notMem hωJ, Set.indicator_of_notMem hωJ, mul_zero]
      · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
    have hRrem_ge : (-Bnd) ≤ᵐ[μ] Rrem := by
      filter_upwards [hStep_abs s k] with ω hstep
      dsimp only [Rrem, Bnd, Pi.neg_apply]
      by_cases hωA : ω ∈ A s
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]
        by_cases hωJ : ω ∈ J s k
        · rw [Set.indicator_of_mem hωJ, Set.indicator_of_mem hωJ, mul_one]
          exact (abs_le.mp (hstep (hA_mem_D hs hωA))).1
        · rw [Set.indicator_of_notMem hωJ, Set.indicator_of_notMem hωJ, mul_zero, neg_zero]
      · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA, neg_zero]
    have hce_sub := condExp_sub ((hΔ_int k s).indicator hAs_mΩ) hRrem_int (ℱ s)
    have hce_indΔ := condExp_indicator (hΔ_int k s) (hA_meas s)
    have hce_indB := condExp_indicator
      (((integrable_const (μ := μ) (1 : ℝ)).indicator (hJ_meas s k)).const_mul θ) (hA_meas s)
    have hce_smul := condExp_smul (μ := μ) θ ((J s k).indicator (fun _ ↦ (1 : ℝ))) (ℱ s)
    have hce_R_up := condExp_mono hRrem_int hBnd_int hRrem_le (m := ℱ s)
    have hce_R_lo := condExp_mono hBnd_int.neg hRrem_int hRrem_ge (m := ℱ s)
    have hce_negB := condExp_neg (μ := μ) Bnd (ℱ s)
    filter_upwards [hce_sub, hce_indΔ, hce_indB, hce_smul, hce_R_up, hce_R_lo, hce_negB,
      hTrend s k, hStep_prob s k] with ω hsub hindΔ hindB hsmul hRup hRlo hnegB htr hpr hωA
    have h1 : μ[Δt k s | ℱ s] ω = μ[Δ k s | ℱ s] ω - μ[Rrem | ℱ s] ω := by
      rw [hΔt_eq, hsub, Pi.sub_apply, hindΔ, Set.indicator_of_mem hωA]
    have h2 : μ[Bnd | ℱ s] ω =
        θ * μ[(J s k).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω := by
      dsimp only [Bnd]
      rw [hindB, Set.indicator_of_mem hωA]
      change μ[θ • (J s k).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω = _
      simpa only [Pi.smul_apply, smul_eq_mul] using hsmul
    have hR_abs : |μ[Rrem | ℱ s] ω| ≤ γ * θ := by
      have hB_le : μ[Bnd | ℱ s] ω ≤ γ * θ := by
        rw [h2, mul_comm γ θ]
        exact mul_le_mul_of_nonneg_left (hpr (hA_mem_D hs hωA)) hθ
      rw [abs_le]
      have hneg_val : μ[-Bnd | ℱ s] ω = -μ[Bnd | ℱ s] ω := hnegB
      exact ⟨by linarith [hRlo, hneg_val], hRup.trans hB_le⟩
    have htr_ω := htr (hA_mem_D hs hωA)
    have hsplit : μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k =
        (μ[Δ k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) - μ[Rrem | ℱ s] ω := by
      rw [h1]; ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add htr_ω hR_abs)
  have hGood_ae : ∀ᵐ ω ∂μ,
      (∀ k, |Y k 0 ω - yHat k * n| ≤ ε * n) ∧
      (∀ s < N, ∀ k, ω ∈ A s →
        |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ) := by
    have h2 : ∀ᵐ ω ∂μ, ∀ s : ℕ, s < N → ∀ k : Fin a, ω ∈ A s →
        |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ := by
      rw [ae_all_iff]
      intro s
      by_cases hs : s < N
      · rw [ae_all_iff]
        intro _
        rw [ae_all_iff]
        exact fun k ↦ hDrift_ae s hs k
      · exact ae_of_all _ fun _ h ↦ absurd h hs
    filter_upwards [hInit, h2] with ω h1 h2'
    exact ⟨h1, h2'⟩
  let BadNull : Set Ω :=
    {ω | ¬ ((∀ k, |Y k 0 ω - yHat k * n| ≤ ε * n) ∧
      (∀ s < N, ∀ k, ω ∈ A s →
        |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ))}
  have hBadNull_zero : μ.real BadNull = 0 := by
    have hμ0 : μ BadNull = 0 := ae_iff.mp hGood_ae
    rw [Measure.real, hμ0, ENNReal.toReal_zero]
  set c₀ : ℝ := δ + γ * θ + L * R / n
  let e : ℕ → ℝ := fun t ↦ (2 * ε * n + c₀ * n / L) * (1 + L / n) ^ t - c₀ * n / L
  have he_lt : ∀ t ≤ N, e t < B := fun t ht ↦
    gronwall_seq_bound hn hL hR hT hδ hθ hγ hε ((Nat.cast_le.mpr ht).trans hN_le_Tn)
  have he_nonneg : ∀ t, 0 ≤ e t := fun t ↦ by
    have hpow : 1 ≤ (1 + L / n) ^ t := one_le_pow₀ (by linarith [div_pos hL hn_pos])
    have hc₀_nn : 0 ≤ c₀ * n / L := by positivity
    have h1 : 0 ≤ 2 * ε * n := by positivity
    dsimp only [e]
    nlinarith
  have he_step : ∀ s, c₀ + L / n * e s = e (s + 1) - e s := fun s ↦ by
    dsimp only [e]
    rw [pow_succ]
    field_simp [hL.ne', hn_pos.ne']
    ring
  have hcompl_sub : (A N)ᶜ ⊆ BadNull ∪ E_jump ∪ E_mg := by
    intro ω hω_notA
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnotNull, hnotJump⟩, hnotMg⟩
    have hgood : (∀ k, |Y k 0 ω - yHat k * n| ≤ ε * n) ∧
        (∀ s < N, ∀ k, ω ∈ A s →
          |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ) :=
      not_not.mp hnotNull
    have hnoJump : ∀ s < N, ∀ k : Fin a, ω ∈ A s → |Δ k s ω| ≤ φ := fun s hs k hωA ↦ by
      by_contra hlt
      apply hnotJump
      exact Set.mem_biUnion (Finset.mem_range.mpr hs)
        (Set.mem_biUnion (Finset.mem_univ k) ⟨hωA, not_le.mp hlt⟩)
    have hnoMg : ∀ k : Fin a, ∀ t ≤ N, |M k t ω| < ε * n := fun k t ht ↦ by
      by_contra hge
      apply hnotMg
      exact Set.mem_biUnion (Finset.mem_univ k) ⟨t, ht, not_lt.mp hge⟩
    have hind : ∀ t ≤ N, ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| < e t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro htN k
        have hmemA_prev : ∀ s < t, ω ∈ A s := fun s hs r hr j ↦
          (ih r (hr.trans_lt hs) ((hr.trans_lt hs).le.trans htN) j).trans
            (he_lt r ((hr.trans_lt hs).le.trans htN))
        have hY_tel : Y k t ω - Y k 0 ω =
            M k t ω + ∑ s ∈ Finset.range t, μ[Δt k s | ℱ s] ω := by
          have h1 : Y k t ω - Y k 0 ω = ∑ s ∈ Finset.range t, Δ k s ω := by
            clear ih hmemA_prev
            induction t with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ← ihm (Nat.le_of_succ_le htN)]
              dsimp only [Δ]
              ring
          rw [h1]
          dsimp only [M, Dmg]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hst : s < t := Finset.mem_range.mp hs
          have hωAs : ω ∈ A s := hmemA_prev s hst
          have hleφ : |Δ k s ω| ≤ φ := hnoJump s (hst.trans_le htN) k hωAs
          have hΔt_val : Δt k s ω = Δ k s ω := by
            dsimp only [Δt]
            simp only [Set.indicator_of_mem hωAs, hleφ, ↓reduceIte]
          rw [hΔt_val]
          ring
        have hy_tel : y ((t : ℝ) / n) k * n - y 0 k * n =
            ∑ s ∈ Finset.range t,
              (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n) := by
          clear ih hmemA_prev hY_tel
          induction t with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← ihm (Nat.le_of_succ_le htN)]
            ring
        have hdecomp : Y k t ω - y ((t : ℝ) / n) k * n =
            (Y k 0 ω - y 0 k * n) + M k t ω +
              ∑ s ∈ Finset.range t,
                ((μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
                 (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k) +
                 (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
                   (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n))) := by
          have hsum_split :
              ∑ s ∈ Finset.range t,
                ((μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
                 (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k) +
                 (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
                   (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n))) =
              (∑ s ∈ Finset.range t, μ[Δt k s | ℱ s] ω) -
                ∑ s ∈ Finset.range t,
                  (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hsum_split, ← hy_tel]
          linarith [hY_tel]
        have hterm_le : ∀ s ∈ Finset.range t,
            |(μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
             (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k) +
             (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
               (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n))| ≤
              e (s + 1) - e s := fun s hs ↦ by
          have hst : s < t := Finset.mem_range.mp hs
          have hsN : s < N := hst.trans_le htN
          have hωAs : ω ∈ A s := hmemA_prev s hst
          have h1 : |μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k| ≤ δ + γ * θ :=
            hgood.2 s hsN k hωAs
          have h2 : |F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k -
              F ((s : ℝ) / n, y ((s : ℝ) / n)) k| ≤ L / n * e s := by
            have hs_Ico : (s : ℝ) / n ∈ Set.Ico 0 σ := by
              refine ⟨div_nonneg (Nat.cast_nonneg s) hn_pos.le, ?_⟩
              rw [div_lt_iff₀ hn_pos]
              exact (Nat.cast_lt.mpr hsN).trans_le hN_le_σn
            have hlip_s := (hLip k).dist_le_mul
              ((s : ℝ) / n, fun j ↦ Y j s ω / n) (hA_mem_D hsN hωAs)
              ((s : ℝ) / n, y ((s : ℝ) / n)) (hy_mem_D _ hs_Ico)
            rw [Real.coe_toNNReal L hL.le] at hlip_s
            have hdist_le : dist ((s : ℝ) / n, fun j ↦ Y j s ω / n)
                ((s : ℝ) / n, y ((s : ℝ) / n)) ≤ e s / n := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
                dist_pi_le_iff (div_nonneg (he_nonneg s) hn_pos.le)]
              intro j
              rw [Real.dist_eq]
              have heq : Y j s ω / n - y ((s : ℝ) / n) j =
                  (Y j s ω - y ((s : ℝ) / n) j * n) / n := by field_simp [hn_pos.ne']
              rw [heq, abs_div, abs_of_pos hn_pos]
              exact div_le_div_of_nonneg_right (ih s hst hsN.le j).le hn_pos.le
            calc |F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k -
                    F ((s : ℝ) / n, y ((s : ℝ) / n)) k|
                = dist (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k)
                    (F ((s : ℝ) / n, y ((s : ℝ) / n)) k) := (Real.dist_eq _ _).symm
              _ ≤ L * dist ((s : ℝ) / n, fun j ↦ Y j s ω / n)
                    ((s : ℝ) / n, y ((s : ℝ) / n)) := hlip_s
              _ ≤ L * (e s / n) := mul_le_mul_of_nonneg_left hdist_le hL.le
              _ = L / n * e s := by ring
          have hs1_le : ((s + 1 : ℕ) : ℝ) / n ≤ σ := by
            rw [div_le_iff₀ hn_pos]
            exact (Nat.cast_le.mpr (Nat.succ_le_of_lt hsN)).trans hN_le_σn
          have h3 := euler_step_bound hn hL hR hLip hF_bound hy_deriv hy_mem_D hs1_le k
          rw [← he_step s]
          have htri1 := abs_add_le
            ((μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
             (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k))
            (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
              (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n))
          have htri2 := abs_add_le
            (μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k)
            (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k)
          dsimp only [c₀]
          linarith
        have hsum_e : ∑ s ∈ Finset.range t, (e (s + 1) - e s) = e t - e 0 :=
          Finset.sum_range_sub e t
        have he0 : e 0 = 2 * ε * n := by simp [e]
        have h0_lt : |Y k 0 ω - y 0 k * n| + |M k t ω| < e 0 := by
          rw [hy0, he0]
          linarith [hgood.1 k, hnoMg k t htN]
        have hsum_le :
            |∑ s ∈ Finset.range t,
              ((μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
               (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k) +
               (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
                 (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n)))| ≤
              e t - e 0 := by
          rw [← hsum_e]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
        rw [hdecomp]
        have htri1 := abs_add_le ((Y k 0 ω - y 0 k * n) + M k t ω)
          (∑ s ∈ Finset.range t,
            ((μ[Δt k s | ℱ s] ω - F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k) +
             (F ((s : ℝ) / n, fun j ↦ Y j s ω / n) k - F ((s : ℝ) / n, y ((s : ℝ) / n)) k) +
             (F ((s : ℝ) / n, y ((s : ℝ) / n)) k -
               (y (((s + 1 : ℕ) : ℝ) / n) k * n - y ((s : ℝ) / n) k * n))))
        have htri2 := abs_add_le (Y k 0 ω - y 0 k * n) (M k t ω)
        linarith
    exact hω_notA fun t ht k ↦ (hind t ht k).trans (he_lt t ht)
  have hcompl_le : μ.real (A N)ᶜ ≤
      (a : ℝ) * T * n * γ + 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := by
    calc μ.real (A N)ᶜ
        ≤ μ.real (BadNull ∪ E_jump ∪ E_mg) := measureReal_mono hcompl_sub
      _ ≤ μ.real (BadNull ∪ E_jump) + μ.real E_mg := measureReal_union_le _ _
      _ ≤ μ.real BadNull + μ.real E_jump + μ.real E_mg :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ 0 + (a : ℝ) * T * n * γ +
            2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) := by
          rw [hBadNull_zero]
          exact add_le_add (add_le_add le_rfl hE_jump_le) hE_mg_le
      _ = (a : ℝ) * T * n * γ + 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) :=
          by ring
  have hcompl_eq : μ.real (A N)ᶜ = 1 - μ.real (A N) :=
    probReal_compl_eq_one_sub (ℱ.le N _ (hA_meas N))
  change 1 - 2 * (a : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * T * φ ^ 2)) - (a : ℝ) * T * n * γ ≤
    μ.real (A N)
  linarith

end DifferentialEquationMethod

/-! ### Non-vacuity witness on a nontrivial probability space -/

section Witnesses

private def demCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]

/-- Concrete non-degenerate witness on the fair-coin probability space `Bool`: all hypotheses of
`ProbabilityTheory.warnke_differential_equation_method` are jointly inhabited by a process `Y`
with nontrivial variance (`Y 0 1 true ≠ Y 0 1 false`) tracking a non-constant ODE trajectory
(`y 1 0 ≠ y 0 0`) on a proper open domain, yielding a strictly positive concentration lower
bound. -/
theorem exists_nontrivial_warnke_dem_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Y : Fin 1 → ℕ → Bool → ℝ) (y : ℝ → Fin 1 → ℝ),
      IsProbabilityMeasure μ ∧
      Y 0 1 true ≠ Y 0 1 false ∧
      y 1 0 ≠ y 0 0 ∧
      (∀ k t, StronglyMeasurable[ℱ t] (Y k t)) ∧
      (∀ k t, Integrable (Y k t) μ) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (fun _ ↦ (1 : ℝ)) (Set.Icc 0 1) τ) ∧
      0 < 1 - 2 * (1 : ℝ) * Real.exp (-((100 : ℝ) * 1 ^ 2) / (8 * 1 * 2 ^ 2)) -
        (1 : ℝ) * 1 * 100 * 0 ∧
      1 - 2 * (1 : ℝ) * Real.exp (-((100 : ℝ) * 1 ^ 2) / (8 * 1 * 2 ^ 2)) -
        (1 : ℝ) * 1 * 100 * 0 ≤
        μ.real {ω | ∀ t ≤ ⌊(1 : ℝ) * (100 : ℕ)⌋₊, ∀ k : Fin 1,
          |Y k t ω - y ((t : ℝ) / (100 : ℕ)) k * (100 : ℕ)| <
            3 * Real.exp (1 * 1) * 1 * (100 : ℕ)} := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let Y : Fin 1 → ℕ → Bool → ℝ :=
    fun _ t b ↦ (t : ℝ) + if t = 0 then 0 else if b then 1 else -1
  let y : ℝ → Fin 1 → ℝ := fun τ _ ↦ τ
  let D : Set (ℝ × (Fin 1 → ℝ)) := Set.Ioo (-1 : ℝ) 2 ×ˢ Set.univ
  let F : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 1
  have hY_meas : ∀ k t, StronglyMeasurable[demCoinFiltration t] (Y k t) := fun k t ↦ by
    cases t with
    | zero =>
      change StronglyMeasurable[⊥] (Y k 0)
      have h0 : Y k 0 = fun _ ↦ (0 : ℝ) := by ext b; simp [Y]
      rw [h0]
      exact stronglyMeasurable_const
    | succ t =>
      change StronglyMeasurable (Y k (t + 1))
      exact (measurable_of_finite _).stronglyMeasurable
  have hY_int : ∀ k t, Integrable (Y k t) μ := fun _ _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hTrend : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / (100 : ℕ), fun j ↦ Y j t ω / (100 : ℕ)) ∈ D →
      |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | demCoinFiltration t] ω -
        F ((t : ℝ) / (100 : ℕ), fun j ↦ Y j t ω / (100 : ℕ)) k| ≤ 0 := fun t k ↦ by
    cases t with
    | zero =>
      change ∀ᵐ ω ∂μ, _ → |μ[fun ω' ↦ Y k 1 ω' - Y k 0 ω' | ⊥] ω - 1| ≤ 0
      have hconst : μ[fun ω' ↦ Y k 1 ω' - Y k 0 ω' | ⊥] =
          fun _ ↦ ∫ ω', (Y k 1 ω' - Y k 0 ω') ∂μ := by simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ _ ↦ ?_
      have hint : ∫ ω', (Y k 1 ω' - Y k 0 ω') ∂μ = 1 := by
        dsimp only [μ]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        simp only [Y, Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.cast_zero, add_zero, sub_zero]
        norm_num
      rw [hint, sub_self, abs_zero]
    | succ t =>
      have hdiff : (fun ω' ↦ Y k (t + 1 + 1) ω' - Y k (t + 1) ω') = fun _ ↦ (1 : ℝ) := by
        ext b
        cases b <;> simp [Y]
      change ∀ᵐ ω ∂μ, _ → |μ[fun ω' ↦ Y k (t + 1 + 1) ω' - Y k (t + 1) ω' | inferInstance] ω - 1|
        ≤ 0
      rw [hdiff, condExp_const le_rfl]
      exact ae_of_all _ fun _ _ ↦ by norm_num
  have hStep_abs : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / (100 : ℕ), fun j ↦ Y j t ω / (100 : ℕ)) ∈ D →
      |Y k (t + 1) ω - Y k t ω| ≤ 2 := fun t k ↦
    ae_of_all _ fun b _ ↦ by
      cases t with
      | zero => cases b <;> norm_num [Y]
      | succ t =>
        have hdiff : Y k (t + 1 + 1) b - Y k (t + 1) b = 1 := by
          cases b <;> simp [Y]
        rw [hdiff]
        norm_num
  have hStep_prob : ∀ (t : ℕ) k, ∀ᵐ ω ∂μ, ((t : ℝ) / (100 : ℕ), fun j ↦ Y j t ω / (100 : ℕ)) ∈ D →
      μ[{ω' | (2 : ℝ) < |Y k (t + 1) ω' - Y k t ω'|}.indicator (fun _ ↦ (1 : ℝ)) |
        demCoinFiltration t] ω ≤ 0 := fun t k ↦ by
    have hempty : {ω' : Bool | (2 : ℝ) < |Y k (t + 1) ω' - Y k t ω'|} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      cases t with
      | zero => cases b <;> norm_num [Y]
      | succ t =>
        have hdiff : Y k (t + 1 + 1) b - Y k (t + 1) b = 1 := by
          cases b <;> simp [Y]
        rw [hdiff]
        norm_num
    rw [hempty, Set.indicator_empty, show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
    exact ae_of_all _ fun _ _ ↦ le_rfl
  have hy_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (F (τ, y τ)) (Set.Icc 0 1) τ := fun τ _ ↦ by
    have hfun : (fun t : ℝ ↦ t • (fun _ : Fin 1 ↦ (1 : ℝ))) = y := by
      ext t _
      simp [y]
    rw [← hfun]
    simpa only [one_smul, F] using
      ((hasDerivAt_id' τ).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).smul_const
        (fun _ : Fin 1 ↦ (1 : ℝ))
  have hLip : ∀ k : Fin 1, LipschitzOnWith (Real.toNNReal 1) (fun z ↦ F z k) D := fun _ ↦
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [F]
  have hbound := warnke_differential_equation_method (μ := μ) (a := 1) (n := 100)
    (by decide) (D := D) (F := F) (L := 1) (R := 1) (T := 1) (δ := 0) (θ := 2) (φ := 2) (γ := 0)
    (ε := 1) (σ := 1) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    le_rfl zero_le_one le_rfl
    hLip
    (fun _ _ _ ↦ by simp [F])
    hY_meas hY_int hTrend hStep_abs hStep_prob
    (yHat := fun _ ↦ 0)
    (ae_of_all _ fun b _ ↦ by norm_num [Y])
    rfl hy_deriv
    (fun τ hτ _ _ ↦ ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, trivial⟩)
    (by norm_num)
  have hpos : 0 < 1 - 2 * (1 : ℝ) * Real.exp (-((100 : ℝ) * 1 ^ 2) / (8 * 1 * 2 ^ 2)) -
      (1 : ℝ) * 1 * 100 * 0 := by
    have hexp : Real.exp (-((100 : ℝ) * 1 ^ 2) / (8 * 1 * 2 ^ 2)) = (Real.exp (25 / 8))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      norm_num
    rw [hexp]
    have hgt : (2 : ℝ) < Real.exp (25 / 8) := by
      have h1 := Real.add_one_lt_exp (by norm_num : (25 / 8 : ℝ) ≠ 0)
      linarith
    have hinv : (Real.exp (25 / 8))⁻¹ < 1 / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    linarith
  refine ⟨μ, demCoinFiltration, Y, y, inferInstance, ?_, ?_, hY_meas, hY_int, hy_deriv, hpos,
    by simpa using hbound⟩
  · norm_num [Y]
  · norm_num [y]

end Witnesses

end ProbabilityTheory
