/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Method of Steps and Integral Grönwall Bounds for Constant-Delay Equations

Reusable theory under standard Lean axioms for constant-delay retarded differential equations
$q'(t) = F(q(t), q(t - \Delta))$ on real normed and Banach spaces:

1. **Integral Grönwall inequality** for bounded interval-integrable functions
   (`ODE.norm_le_exp_of_le_add_integral`, `ODE.abs_le_exp_of_le_add_integral`), proved via iterated
   Picard integration without requiring continuity.
2. **Global solution predicate and uniqueness** (`ODE.IsDelayDiffSolOn`, `ODE.isDelayDiffSolOn_def`,
   `ODE.isDelayDiffSolOn_iff`, `ODE.IsDelayDiffSolOn.eqOn_history`,
   `ODE.IsDelayDiffSolOn.continuousOn`, `ODE.IsDelayDiffSolOn.hasDerivWithinAt`,
   `ODE.IsDelayDiffSolOn.hasDerivAt_of_pos`, `ODE.IsDelayDiffSolOn.integral_eq_sub`,
   `ODE.eqOn_of_isDelayDiffSolOn`).
3. **Method-of-steps global existence, uniqueness, and nonnegativity**: subdividing each delay step
   $[k \Delta, (k + 1) \Delta]$ into subintervals of length $\delta = \Delta / m$ with
   $K \delta \le 1 / 2$ via `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`
   (`ODE.exists_isDelayDiffSolOn`, `ODE.exists_unique_isDelayDiffSolOn`, `ODE.delayDiffSol`,
   `ODE.delayDiffSol_def`, `ODE.delayDiffSol_of_lt`, `ODE.delayDiffSol_spec`,
   `ODE.delayDiffSol_isDelayDiffSolOn`, `ODE.delayDiffSol_unique`), plus componentwise
   nonnegativity preservation on `Fin N → ℝ` (`ODE.isDelayDiffSolOn_nonneg`).
4. **Delayed integral perturbation convergence** on `Fin N → ℝ` under both uniform history
   convergence (`ODE.tendstoUniformlyOn_delayIntegral_of_uniform_history`) and pointwise history
   convergence with bounded drift via dominated convergence
   (`ODE.tendstoUniformlyOn_delayIntegral_of_pointwise_history`).
5. **Non-vacuity witnesses**: exponential solution (`ODE.isDelayDiffSolOn_exp`), cooperative
   nonnegativity (`ODE.isDelayDiffSolOn_nonneg_cooperative_witness`), and uniform perturbation
   convergence (`ODE.tendstoUniformlyOn_delayIntegral_const_perturbation_witness`).

## Main declarations

* Integral Grönwall bounds: `ODE.norm_le_exp_of_le_add_integral`,
  `ODE.abs_le_exp_of_le_add_integral`.
* Solution predicate & calculus: `ODE.IsDelayDiffSolOn`, `ODE.isDelayDiffSolOn_def`,
  `ODE.isDelayDiffSolOn_iff`, `ODE.IsDelayDiffSolOn.eqOn_history`,
  `ODE.IsDelayDiffSolOn.continuousOn`, `ODE.IsDelayDiffSolOn.hasDerivWithinAt`,
  `ODE.IsDelayDiffSolOn.hasDerivAt_of_pos`, `ODE.IsDelayDiffSolOn.integral_eq_sub`,
  `ODE.eqOn_of_isDelayDiffSolOn`.
* Method-of-steps well-posedness & nonnegativity: `ODE.exists_isDelayDiffSolOn`,
  `ODE.exists_unique_isDelayDiffSolOn`, `ODE.delayDiffSol`, `ODE.delayDiffSol_def`,
  `ODE.delayDiffSol_of_lt`, `ODE.delayDiffSol_spec`, `ODE.delayDiffSol_isDelayDiffSolOn`,
  `ODE.delayDiffSol_unique`, `ODE.isDelayDiffSolOn_nonneg`.
* Perturbation convergence: `ODE.tendstoUniformlyOn_delayIntegral_of_uniform_history`,
  `ODE.tendstoUniformlyOn_delayIntegral_of_pointwise_history`.
* Concrete witnesses: `ODE.isDelayDiffSolOn_exp`,
  `ODE.isDelayDiffSolOn_nonneg_cooperative_witness`,
  `ODE.tendstoUniformlyOn_delayIntegral_const_perturbation_witness`.

## References

* Philip Doldo, Jamol Pender, *Mean Field Queues with Delayed Information*, arXiv:2112.05899
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Integral Grönwall Inequality for Bounded Integrable Functions -/

section IntegralGronwall

private lemma hasDerivAt_scaled_sub_pow_div_factorial (L a : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun r ↦ (L * (r - a)) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
      (L * (L * (s - a)) ^ m / (Nat.factorial m : ℝ)) s := by
  have hsa : HasDerivAt (fun r ↦ L * (r - a)) L s := by
    simpa using ((hasDerivAt_id' s).sub_const a).const_mul L
  have hpow := (hsa.pow (m + 1)).div_const (Nat.factorial (m + 1) : ℝ)
  refine hpow.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

private lemma hasDerivAt_sum_scaled_pow (α L a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt
      (fun r ↦ α * ∑ k ∈ Finset.range n, (L * (r - a)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (α * ∑ k ∈ Finset.range n, L * (L * (s - a)) ^ k / (Nat.factorial k : ℝ)) s := by
  induction n with
  | zero =>
    simp [hasDerivAt_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ, mul_add]
    exact ih.add ((hasDerivAt_scaled_sub_pow_div_factorial L a n s).const_mul α)

/-- **Integral Grönwall inequality** for bounded interval-integrable functions in a normed group:
if `u : ℝ → E` has `IntervalIntegrable` norm on `[a, b]`, is bounded on `[a, b]`, and satisfies
`‖u t‖ ≤ α + L * ∫ s in a..t, ‖u s‖` for all `t ∈ [a, b]` with `0 ≤ α` and `0 ≤ L`, then
`‖u t‖ ≤ α * Real.exp (L * (t - a))` on `[a, b]`. -/
theorem norm_le_exp_of_le_add_integral {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {a b α L : ℝ} (hab : a ≤ b) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hint : IntervalIntegrable (fun s ↦ ‖u s‖) volume a b)
    (hbdd : ∃ M, ∀ s ∈ Icc a b, ‖u s‖ ≤ M)
    (h : ∀ t ∈ Icc a b, ‖u t‖ ≤ α + L * ∫ s in a..t, ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ α * Real.exp (L * (t - a)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hpow : ∀ n : ℕ, ∀ t ∈ Icc a b,
      ‖u t‖ ≤ α * (∑ k ∈ Finset.range n, (L * (t - a)) ^ k / (Nat.factorial k : ℝ)) +
        M * (L * (t - a)) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using hM t ht
    | succ n ih =>
      intro t ht
      let g : ℝ → ℝ := fun s ↦
        α * (∑ k ∈ Finset.range n, (L * (s - a)) ^ k / (Nat.factorial k : ℝ)) +
          M * (L * (s - a)) ^ n / (Nat.factorial n : ℝ)
      let G : ℝ → ℝ := fun s ↦
        α * (∑ k ∈ Finset.range n, (L * (s - a)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) +
          M * ((L * (s - a)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      have hG_deriv : ∀ s : ℝ, HasDerivAt G (L * g s) s := by
        intro s
        have hd := (hasDerivAt_sum_scaled_pow α L a n s).add
          ((hasDerivAt_scaled_sub_pow_div_factorial L a n s).const_mul M)
        refine hd.congr_deriv ?_
        dsimp only [g]
        simp_rw [mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · ring
      have hGa : G a = 0 := by
        simp [G, zero_pow (Nat.succ_ne_zero _)]
      have hint_Lg : IntervalIntegrable (fun s ↦ L * g s) volume a t :=
        (by fun_prop : Continuous (fun s ↦ L * g s)).intervalIntegrable a t
      have hint_G : ∫ s in a..t, L * g s = G t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s) hint_Lg,
          hGa, sub_zero]
      have hint_at : IntervalIntegrable (fun s ↦ ‖u s‖) volume a t := by
        refine hint.mono_set ?_
        rw [uIcc_of_le ht.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right ht.2
      have hint_mono : L * ∫ s in a..t, ‖u s‖ ≤ G t := by
        rw [← intervalIntegral.integral_const_mul, ← hint_G]
        refine intervalIntegral.integral_mono_on ht.1 (hint_at.const_mul L) hint_Lg ?_
        intro s hs
        exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) hL
      have hstep : ‖u t‖ ≤ α + G t := by linarith [h t ht, hint_mono]
      refine hstep.trans_eq ?_
      rw [Finset.sum_range_succ']
      simp only [G, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring
  intro t ht
  set x : ℝ := L * (t - a)
  have hx : 0 ≤ x := mul_nonneg hL (sub_nonneg.mpr ht.1)
  have hbound : ∀ n : ℕ, ‖u t‖ ≤ α * Real.exp x + M * (x ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have h1 := hpow n t ht
    have h2 : ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
      Real.sum_le_exp_of_nonneg hx n
    have h3 : α * (∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ)) ≤ α * Real.exp x :=
      mul_le_mul_of_nonneg_left h2 hα
    nlinarith [show M * x ^ n / (Nat.factorial n : ℝ) = M * (x ^ n / (Nat.factorial n : ℝ)) by ring]
  have hzero : Tendsto (fun n : ℕ ↦ M * (x ^ n / (Nat.factorial n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) x).const_mul M
  have htend : Tendsto (fun n : ℕ ↦ α * Real.exp x + M * (x ^ n / (Nat.factorial n : ℝ)))
      atTop (𝓝 (α * Real.exp x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

/-- Scalar real specialization of `ODE.norm_le_exp_of_le_add_integral` using `|u t|`. -/
theorem abs_le_exp_of_le_add_integral {u : ℝ → ℝ} {a b α L : ℝ}
    (hab : a ≤ b) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hint : IntervalIntegrable (fun s ↦ |u s|) volume a b)
    (hbdd : ∃ M, ∀ s ∈ Icc a b, |u s| ≤ M)
    (h : ∀ t ∈ Icc a b, |u t| ≤ α + L * ∫ s in a..t, |u s|) :
    ∀ t ∈ Icc a b, |u t| ≤ α * Real.exp (L * (t - a)) := by
  simpa only [Real.norm_eq_abs] using
    norm_le_exp_of_le_add_integral (E := ℝ) hab hα hL
      (by simpa only [Real.norm_eq_abs] using hint)
      (by simpa only [Real.norm_eq_abs] using hbdd)
      (by simpa only [Real.norm_eq_abs] using h)

end IntegralGronwall

/-! ### 2. Constant-Delay Retarded Differential Equations and Solution API -/

section DelayDiffSol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `q : ℝ → E` is a **global constant-delay retarded solution** with delay `Δ`, vector
field `F : E → E → E`, and initial history `φ : ℝ → E` if `q = φ` on `[-Δ, 0]`, `q` is continuous
on `[-Δ, ∞)`, and `q` has derivative `F (q t) (q (t - Δ))` within `[0, ∞)` at every `t ≥ 0`. -/
def IsDelayDiffSolOn (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) (q : ℝ → E) : Prop :=
  (∀ s ∈ Icc (-Δ) 0, q s = φ s) ∧ ContinuousOn q (Ici (-Δ)) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt q (F (q t) (q (t - Δ))) (Ici 0) t

/-- Definitional unfolding of `ODE.IsDelayDiffSolOn`. -/
theorem isDelayDiffSolOn_def (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) (q : ℝ → E) :
    IsDelayDiffSolOn F Δ φ q =
      ((∀ s ∈ Icc (-Δ) 0, q s = φ s) ∧ ContinuousOn q (Ici (-Δ)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt q (F (q t) (q (t - Δ))) (Ici 0) t) :=
  rfl

/-- Equivalent characterization of `ODE.IsDelayDiffSolOn`. -/
@[simp, grind =]
theorem isDelayDiffSolOn_iff (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) (q : ℝ → E) :
    IsDelayDiffSolOn F Δ φ q ↔
      (∀ s ∈ Icc (-Δ) 0, q s = φ s) ∧ ContinuousOn q (Ici (-Δ)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt q (F (q t) (q (t - Δ))) (Ici 0) t :=
  Iff.rfl

/-- Agreement of a constant-delay solution with its initial history on `[-Δ, 0]`. -/
theorem IsDelayDiffSolOn.eqOn_history {F : E → E → E} {Δ : ℝ} {φ q : ℝ → E}
    (hq : IsDelayDiffSolOn F Δ φ q) : ∀ s ∈ Icc (-Δ) 0, q s = φ s :=
  hq.1

/-- Continuity of a constant-delay solution on `[-Δ, ∞)`. -/
theorem IsDelayDiffSolOn.continuousOn {F : E → E → E} {Δ : ℝ} {φ q : ℝ → E}
    (hq : IsDelayDiffSolOn F Δ φ q) : ContinuousOn q (Ici (-Δ)) :=
  hq.2.1

/-- Within-interval derivative of a constant-delay solution at any `t ∈ [0, ∞)`. -/
theorem IsDelayDiffSolOn.hasDerivWithinAt {F : E → E → E} {Δ : ℝ} {φ q : ℝ → E}
    (hq : IsDelayDiffSolOn F Δ φ q) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt q (F (q t) (q (t - Δ))) (Ici 0) t :=
  hq.2.2 t ht

/-- Two-sided derivative of a constant-delay solution at any strictly positive time `t > 0`. -/
theorem IsDelayDiffSolOn.hasDerivAt_of_pos {F : E → E → E} {Δ : ℝ} {φ q : ℝ → E}
    (hq : IsDelayDiffSolOn F Δ φ q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt q (F (q t) (q (t - Δ))) t :=
  (hq.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

omit [NormedSpace ℝ E] in
private lemma continuousOn_delayComp {F : E → E → E} {Δ a b : ℝ} {q : ℝ → E}
    (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) (hq : ContinuousOn q (Ici (-Δ)))
    (hF : Continuous (Function.uncurry F)) :
    ContinuousOn (fun s ↦ F (q s) (q (s - Δ))) (Icc a b) := by
  have h1 : ContinuousOn q (Icc a b) :=
    hq.mono fun s hs ↦ mem_Ici.mpr (by linarith [ha, hΔ, hs.1])
  have h2 : ContinuousOn (fun s ↦ q (s - Δ)) (Icc a b) := by
    refine hq.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro s hs
    exact mem_Ici.mpr (by linarith [ha, hs.1])
  exact hF.comp_continuousOn (h1.prodMk h2)

/-- Integral formulation of a constant-delay solution on a Banach space:
`q t = φ 0 + ∫ s in 0..t, F (q s) (q (s - Δ))` for all `t ≥ 0` whenever `0 ≤ Δ` and
`Function.uncurry F` is continuous. -/
theorem IsDelayDiffSolOn.integral_eq_sub [CompleteSpace E]
    {F : E → E → E} {Δ : ℝ} {φ q : ℝ → E}
    (hq : IsDelayDiffSolOn F Δ φ q) (hΔ : 0 ≤ Δ)
    (hF : Continuous (Function.uncurry F)) {t : ℝ} (ht : 0 ≤ t) :
    q t = φ 0 + ∫ s in 0..t, F (q s) (q (s - Δ)) := by
  have hcont_q : ContinuousOn q (Icc 0 t) :=
    hq.continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hΔ, hs.1])
  have hint : IntervalIntegrable (fun s ↦ F (q s) (q (s - Δ))) volume 0 t :=
    (continuousOn_delayComp le_rfl hΔ hq.continuousOn hF).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_q
    (fun s hs ↦ hq.hasDerivAt_of_pos hs.1) hint
  have hq0 : q 0 = φ 0 := hq.eqOn_history 0 ⟨neg_nonpos.mpr hΔ, le_rfl⟩
  rw [hftc, hq0, add_sub_cancel]

/-- **Global uniqueness** for constant-delay retarded equations on `[-Δ, ∞)`: if `0 < Δ`,
`Function.uncurry F` is continuous, and `F · z` is `K`-Lipschitz uniformly in `z`, then any two
solutions with the same initial history `φ` on `[-Δ, 0]` agree on `[-Δ, ∞)`. -/
theorem eqOn_of_isDelayDiffSolOn {F : E → E → E} {Δ : ℝ} {φ q₁ q₂ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z))
    (hq₁ : IsDelayDiffSolOn F Δ φ q₁) (hq₂ : IsDelayDiffSolOn F Δ φ q₂) :
    EqOn q₁ q₂ (Ici (-Δ)) := by
  have hstep : ∀ k : ℕ, EqOn q₁ q₂ (Icc (-Δ) ((k : ℝ) * Δ)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simp only [Nat.cast_zero, zero_mul] at hs
      exact (hq₁.eqOn_history s hs).trans (hq₂.eqOn_history s hs).symm
    | succ k ih =>
      let a : ℝ := (k : ℝ) * Δ
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
      have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hΔ.le
      have hab : a ≤ b := by
        simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      have hsub_ab : Icc a b ⊆ Ici (-Δ) :=
        fun s hs ↦ mem_Ici.mpr (by linarith [hΔ, ha_nonneg, hs.1])
      have hcont_diff : ContinuousOn (fun s ↦ q₁ s - q₂ s) (Icc a b) :=
        (hq₁.continuousOn.mono hsub_ab).sub (hq₂.continuousOn.mono hsub_ab)
      have hint_norm : IntervalIntegrable (fun s ↦ ‖q₁ s - q₂ s‖) volume a b :=
        hcont_diff.norm.intervalIntegrable_of_Icc hab
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
      have ha_eq : q₁ a = q₂ a := ih ⟨by linarith, le_rfl⟩
      have hgr_ineq : ∀ t ∈ Icc a b,
          ‖q₁ t - q₂ t‖ ≤ 0 + (K : ℝ) * ∫ s in a..t, ‖q₁ s - q₂ s‖ := by
        intro t ht
        obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ (q₁ t - q₂ t)
        have hcont_g : ContinuousOn (fun s ↦ g (q₁ s - q₂ s)) (Icc a t) :=
          g.continuous.comp_continuousOn (hcont_diff.mono (Icc_subset_Icc_right ht.2))
        have hderiv_g : ∀ s ∈ Ioo a t,
            HasDerivAt (fun r ↦ g (q₁ r - q₂ r))
              (g (F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ)))) s := by
          intro s hs
          have hs_pos : 0 < s := ha_nonneg.trans_lt hs.1
          exact g.hasFDerivAt.comp_hasDerivAt s
            ((hq₁.hasDerivAt_of_pos hs_pos).sub (hq₂.hasDerivAt_of_pos hs_pos))
        have hint_g : IntervalIntegrable
            (fun s ↦ g (F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ)))) volume a t := by
          have hc1 : ContinuousOn (fun s ↦ F (q₁ s) (q₁ (s - Δ))) (Icc a t) :=
            continuousOn_delayComp ha_nonneg hΔ.le hq₁.continuousOn hF
          have hc2 : ContinuousOn (fun s ↦ F (q₂ s) (q₂ (s - Δ))) (Icc a t) :=
            continuousOn_delayComp ha_nonneg hΔ.le hq₂.continuousOn hF
          exact (g.continuous.comp_continuousOn (hc1.sub hc2)).intervalIntegrable_of_Icc ht.1
        have hftc :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_g hderiv_g hint_g
        have hga : g (q₁ a - q₂ a) = 0 := by simp [ha_eq]
        rw [hga, sub_zero] at hftc
        have hint_rhs : IntervalIntegrable (fun s ↦ (K : ℝ) * ‖q₁ s - q₂ s‖) volume a t :=
          ((hcont_diff.mono (Icc_subset_Icc_right ht.2)).norm.const_mul
            (K : ℝ)).intervalIntegrable_of_Icc ht.1
        have hval : ‖q₁ t - q₂ t‖ = g (q₁ t - q₂ t) := by simpa using hg_val.symm
        rw [zero_add, hval, ← hftc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1 hint_g hint_rhs ?_
        intro s hs
        have hs_del : s - Δ ∈ Icc (-Δ) a := by
          refine ⟨by linarith [ha_nonneg, hs.1], ?_⟩
          have hs_le_b : s ≤ b := hs.2.trans ht.2
          simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hs_le_b ⊢
          linarith
        have hdel_eq : q₁ (s - Δ) = q₂ (s - Δ) := ih hs_del
        calc g (F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ)))
            ≤ ‖g (F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ)))‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ))‖ := g.le_opNorm _
          _ ≤ 1 * ‖F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₂ (s - Δ))‖ :=
              mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
          _ = ‖F (q₁ s) (q₁ (s - Δ)) - F (q₂ s) (q₁ (s - Δ))‖ := by rw [one_mul, hdel_eq]
          _ ≤ (K : ℝ) * ‖q₁ s - q₂ s‖ := (hLip (q₁ (s - Δ))).norm_sub_le (q₁ s) (q₂ s)
      have hgr := norm_le_exp_of_le_add_integral hab le_rfl K.coe_nonneg hint_norm ⟨M, hM⟩ hgr_ineq
      intro t ht
      by_cases hta : t ≤ a
      · exact ih ⟨ht.1, hta⟩
      · have ht_ab : t ∈ Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
        have hzero : ‖q₁ t - q₂ t‖ ≤ 0 := by simpa using hgr t ht_ab
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / Δ)
  have htk : t ≤ (k : ℝ) * Δ := ((div_lt_iff₀ hΔ).mp hk).le
  exact hstep k ⟨ht, htk⟩

end DelayDiffSol

/-! ### 3. Global Existence, Uniqueness, and Nonnegativity via Method of Steps -/

section MethodOfSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def IsDelayDiffSolUpTo (F : E → E → E) (Δ T : ℝ) (φ q : ℝ → E) : Prop :=
  (∀ s ∈ Icc (-Δ) 0, q s = φ s) ∧ ContinuousOn q (Icc (-Δ) T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt q (F (q t) (q (t - Δ))) (Icc 0 T) t

private lemma glue_delayStep {F : E → E → E} {Δ t₁ t₂ : ℝ} {φ w γ : ℝ → E}
    (hΔ : 0 < Δ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₁ : t₂ ≤ t₁ + Δ)
    (hw : IsDelayDiffSolUpTo F Δ t₁ φ w) (hγ₀ : γ t₁ = w t₁)
    (hγ : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt γ (F (γ s) (w (s - Δ))) (Icc t₁ t₂) s) :
    let w' : ℝ → E := fun s ↦ if s ≤ t₁ then w s else γ s
    IsDelayDiffSolUpTo F Δ t₂ φ w' ∧ ∀ s ≤ t₁, w' s = w s := by
  intro w'
  have hw_le : ∀ s ≤ t₁, w' s = w s := by
    intro s hs
    dsimp [w']
    split_ifs
    rfl
  have hw_ge : ∀ s ≥ t₁, w' s = γ s := by
    intro s hs
    dsimp [w']
    split_ifs with h
    · obtain rfl := le_antisymm h hs
      exact hγ₀.symm
    · rfl
  refine ⟨⟨?_, ?_, ?_⟩, hw_le⟩
  · intro s hs
    rw [hw_le s (hs.2.trans ht₁)]
    exact hw.1 s hs
  · have hunion : Icc (-Δ) t₂ = Icc (-Δ) t₁ ∪ Icc t₁ t₂ :=
      (Icc_union_Icc_eq_Icc (by linarith) ht₁₂).symm
    rw [hunion]
    have hcont_γ : ContinuousOn γ (Icc t₁ t₂) := fun s hs ↦ (hγ s hs).continuousWithinAt
    exact (hw.2.1.congr fun s hs ↦ hw_le s hs.2).union_of_isClosed
      (hcont_γ.congr fun s hs ↦ hw_ge s hs.1) isClosed_Icc isClosed_Icc
  · intro s hs
    have hdel_le : s - Δ ≤ t₁ := by linarith [hs.2, ht₂₁]
    have hdel_eq : w' (s - Δ) = w (s - Δ) := hw_le (s - Δ) hdel_le
    rw [hdel_eq]
    rcases lt_trichotomy s t₁ with hlt | rfl | hgt
    · have hnhds : 𝓝[Icc 0 t₁] s = 𝓝[Icc 0 t₂] s := by
        refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hlt) ?_
        ext r
        simp only [mem_inter_iff, mem_Icc, mem_Iio]
        exact ⟨fun ⟨⟨h0, _⟩, hr⟩ ↦ ⟨⟨h0, hr.le.trans ht₁₂⟩, hr⟩,
          fun ⟨⟨h0, _⟩, hr⟩ ↦ ⟨⟨h0, hr.le⟩, hr⟩⟩
      have hd : HasDerivWithinAt w (F (w s) (w (s - Δ))) (Icc 0 t₁) s :=
        hw.2.2 s ⟨hs.1, hlt.le⟩
      have hd' : HasDerivWithinAt w' (F (w s) (w (s - Δ))) (Icc 0 t₁) s :=
        hd.congr (fun r hr ↦ hw_le r hr.2) (hw_le s hlt.le)
      rw [hw_le s hlt.le]
      exact hd'.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin)
    · rw [hw_le s le_rfl]
      rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · have hd0 : HasDerivWithinAt γ (F (w 0) (w (0 - Δ))) (Icc 0 t₂) 0 := by
          simpa [hγ₀] using hγ 0 hs
        exact hd0.congr (fun r hr ↦ hw_ge r hr.1) (by rw [hw_ge 0 le_rfl, hγ₀])
      · have hunion : Icc 0 t₂ = Icc 0 s ∪ Icc s t₂ := (Icc_union_Icc_eq_Icc ht₁ ht₁₂).symm
        rw [hunion]
        have hd1 : HasDerivWithinAt w' (F (w s) (w (s - Δ))) (Icc 0 s) s :=
          (hw.2.2 s ⟨ht₁, le_rfl⟩).congr (fun r hr ↦ hw_le r hr.2) (hw_le s le_rfl)
        have hd2 : HasDerivWithinAt w' (F (w s) (w (s - Δ))) (Icc s t₂) s := by
          have hd : HasDerivWithinAt γ (F (w s) (w (s - Δ))) (Icc s t₂) s := by
            simpa [hγ₀] using hγ s ⟨le_rfl, ht₁₂⟩
          exact hd.congr (fun r hr ↦ hw_ge r hr.1) (by rw [hw_ge s le_rfl, hγ₀])
        exact hd1.union hd2
    · have hnhds : 𝓝[Icc t₁ t₂] s = 𝓝[Icc 0 t₂] s := by
        refine nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds hgt) ?_
        ext r
        simp only [mem_inter_iff, mem_Icc, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, hr⟩ ↦ ⟨⟨ht₁.trans hr.le, h2⟩, hr⟩,
          fun ⟨⟨_, h2⟩, hr⟩ ↦ ⟨⟨hr.le, h2⟩, hr⟩⟩
      have hd : HasDerivWithinAt γ (F (γ s) (w (s - Δ))) (Icc t₁ t₂) s :=
        hγ s ⟨hgt.le, hs.2⟩
      have hd' : HasDerivWithinAt w' (F (γ s) (w (s - Δ))) (Icc t₁ t₂) s :=
        hd.congr (fun r hr ↦ hw_ge r hr.1) (hw_ge s hgt.le)
      rw [hw_ge s hgt.le]
      exact hd'.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin)

private lemma exists_picard_substep [CompleteSpace E] {F : E → E → E} {Δ t₁ t₂ : ℝ} {δ : ℝ≥0}
    {K : ℝ≥0} {w : ℝ → E} (ht₁₂ : t₁ ≤ t₂) (hsub : t₂ - t₁ ≤ δ)
    (hKδ : (K : ℝ) * (δ : ℝ) ≤ 1 / 2)
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z))
    (hw_del : ContinuousOn (fun s ↦ w (s - Δ)) (Icc t₁ t₂)) :
    ∃ γ : ℝ → E, γ t₁ = w t₁ ∧
      ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt γ (F (γ s) (w (s - Δ))) (Icc t₁ t₂) s := by
  let x₀ : E := w t₁
  have hcont₀ : ContinuousOn (fun s ↦ F x₀ (w (s - Δ))) (Icc t₁ t₂) :=
    hF.comp_continuousOn (continuousOn_const.prodMk hw_del)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ t₁ ⟨le_rfl, ht₁₂⟩)
  let Mnn : ℝ≥0 := ⟨M₀, hM₀_nonneg⟩
  let a : ℝ≥0 := 2 * Mnn * δ
  let L : ℝ≥0 := K * a + Mnn
  have hL_eq : (L : ℝ) = (K : ℝ) * (a : ℝ) + M₀ := by
    change (K * a + Mnn).toReal = _
    rw [NNReal.coe_add, NNReal.coe_mul]
    rfl
  have ha_eq : (a : ℝ) = 2 * M₀ * (δ : ℝ) := by
    change (2 * Mnn * δ).toReal = _
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]
    rfl
  have hpl : IsPicardLindelof (fun s y ↦ F y (w (s - Δ))) ⟨t₁, ⟨le_rfl, ht₁₂⟩⟩ x₀ a 0 L K := by
    refine ⟨fun t _ ↦ (hLip (w (t - Δ))).lipschitzOnWith, fun x _ ↦ ?_, fun t ht y hy ↦ ?_, ?_⟩
    · exact hF.comp_continuousOn (continuousOn_const.prodMk hw_del)
    · rw [mem_closedBall_iff_norm] at hy
      rw [hL_eq]
      have h1 : ‖F y (w (t - Δ))‖ ≤ ‖F y (w (t - Δ)) - F x₀ (w (t - Δ))‖ +
          ‖F x₀ (w (t - Δ))‖ := norm_le_norm_sub_add _ _
      have h2 : ‖F y (w (t - Δ)) - F x₀ (w (t - Δ))‖ ≤ (K : ℝ) * ‖y - x₀‖ :=
        (hLip (w (t - Δ))).norm_sub_le y x₀
      have h3 : (K : ℝ) * ‖y - x₀‖ ≤ (K : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left hy K.coe_nonneg
      linarith [hM₀ t ht]
    · have hmax : max (t₂ - t₁) (t₁ - t₁) = t₂ - t₁ := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr ht₁₂)]
      rw [hmax, NNReal.coe_zero, sub_zero]
      have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
      calc (L : ℝ) * (t₂ - t₁)
          ≤ (L : ℝ) * (δ : ℝ) := mul_le_mul_of_nonneg_left hsub hL_nonneg
        _ = ((K : ℝ) * (δ : ℝ)) * (a : ℝ) + M₀ * (δ : ℝ) := by rw [hL_eq]; ring
        _ ≤ (1 / 2) * (a : ℝ) + (1 / 2) * (a : ℝ) := by
            have h1 : ((K : ℝ) * (δ : ℝ)) * (a : ℝ) ≤ (1 / 2) * (a : ℝ) :=
              mul_le_mul_of_nonneg_right hKδ a.coe_nonneg
            have h2 : M₀ * (δ : ℝ) = (1 / 2) * (a : ℝ) := by rw [ha_eq]; ring
            linarith
        _ = (a : ℝ) := by ring
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_delayStep_succ [CompleteSpace E] {F : E → E → E} {Δ : ℝ} {φ w : ℝ → E}
    {K : ℝ≥0} (hΔ : 0 < Δ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (k : ℕ)
    (hw : IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ) φ w) :
    ∃ w' : ℝ → E, IsDelayDiffSolUpTo F Δ (((k + 1 : ℕ) : ℝ) * Δ) φ w' ∧
      ∀ s ≤ (k : ℝ) * Δ, w' s = w s := by
  let m : ℕ := Nat.floor (2 * (K : ℝ) * Δ) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let δ_val : ℝ := Δ / (m : ℝ)
  have hδ_pos : 0 < δ_val := div_pos hΔ hm_pos
  let δ : ℝ≥0 := ⟨δ_val, hδ_pos.le⟩
  have hKδ : (K : ℝ) * (δ : ℝ) ≤ 1 / 2 := by
    have hlt : 2 * (K : ℝ) * Δ < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (2 * (K : ℝ) * Δ)
    change (K : ℝ) * (Δ / (m : ℝ)) ≤ 1 / 2
    rw [← mul_div_assoc, div_le_iff₀ hm_pos]
    linarith
  have hsub : ∀ j : ℕ, j ≤ m →
      ∃ wj : ℝ → E, IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ + (j : ℝ) * δ_val) φ wj ∧
        ∀ s ≤ (k : ℝ) * Δ, wj s = w s := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨w, ?_, fun _ _ ↦ rfl⟩
      simpa using hw
    | succ j ih =>
      intro hj
      obtain ⟨wj, hwj, hwj_eq⟩ := ih (Nat.le_of_succ_le hj)
      let t₁ : ℝ := (k : ℝ) * Δ + (j : ℝ) * δ_val
      let t₂ : ℝ := (k : ℝ) * Δ + ((j + 1 : ℕ) : ℝ) * δ_val
      have ht₁ : 0 ≤ t₁ := by positivity
      have ht₁₂ : t₁ ≤ t₂ := by
        simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]
        linarith
      have ht₂₁ : t₂ ≤ t₁ + Δ := by
        simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]
        nlinarith [show δ_val ≤ Δ from div_le_self hΔ.le (by exact_mod_cast Nat.succ_pos _)]
      have ht₂_le_end : t₂ ≤ (k : ℝ) * Δ + Δ := by
        have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
        have hmul : ((j + 1 : ℕ) : ℝ) * δ_val ≤ (m : ℝ) * δ_val :=
          mul_le_mul_of_nonneg_right hj_le hδ_pos.le
        have hmδ : (m : ℝ) * δ_val = Δ := mul_div_cancel₀ Δ hm_pos.ne'
        linarith
      have hw_del : ContinuousOn (fun s ↦ wj (s - Δ)) (Icc t₁ t₂) := by
        refine hwj.2.1.comp (continuous_id.sub continuous_const).continuousOn ?_
        intro s hs
        refine ⟨by linarith [ht₁, hs.1], ?_⟩
        calc s - Δ ≤ t₂ - Δ := sub_le_sub_right hs.2 Δ
          _ ≤ (k : ℝ) * Δ := by linarith
          _ ≤ t₁ := by linarith [mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]
      have hlen : t₂ - t₁ ≤ (δ : ℝ) := by
        change t₂ - t₁ ≤ δ_val
        simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]
        linarith
      obtain ⟨γ, hγ₀, hγ⟩ := exists_picard_substep ht₁₂ hlen hKδ hF hLip hw_del
      obtain ⟨hw', hw'_eq⟩ := glue_delayStep hΔ ht₁ ht₁₂ ht₂₁ hwj hγ₀ hγ
      refine ⟨fun s ↦ if s ≤ t₁ then wj s else γ s, hw', fun s hs ↦ ?_⟩
      have hst₁ : s ≤ t₁ := hs.trans (by linarith [mul_nonneg (Nat.cast_nonneg j) hδ_pos.le])
      exact (hw'_eq s hst₁).trans (hwj_eq s hs)
  obtain ⟨wm, hwm, hwm_eq⟩ := hsub m le_rfl
  have hend : (k : ℝ) * Δ + (m : ℝ) * δ_val = ((k + 1 : ℕ) : ℝ) * Δ := by
    simp only [δ_val, mul_div_cancel₀ Δ hm_pos.ne', Nat.cast_add, Nat.cast_one]
    ring
  rw [hend] at hwm
  exact ⟨wm, hwm, hwm_eq⟩

private lemma exists_delayStep_seq [CompleteSpace E] {F : E → E → E} {Δ : ℝ} {φ : ℝ → E}
    {K : ℝ≥0} (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    ∃ qSeq : ℕ → ℝ → E,
      (∀ k : ℕ, IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ) φ (qSeq k)) ∧
      (∀ k : ℕ, ∀ s ≤ (k : ℝ) * Δ, qSeq (k + 1) s = qSeq k s) := by
  have hbase : IsDelayDiffSolUpTo F Δ ((0 : ℕ) * Δ) φ φ := by
    simp only [Nat.cast_zero, zero_mul]
    refine ⟨fun _ _ ↦ rfl, hφ, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
    simpa [Real.norm_eq_abs] using tendsto_pure_nhds
      (fun y : ℝ ↦ |y|⁻¹ * ‖φ y - φ 0 - y • F (φ 0) (φ (-Δ))‖) 0
  choose next hnext_sol hnext_eq using
    fun (k : ℕ) (w : ℝ → E) (hw : IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ) φ w) ↦
      exists_delayStep_succ hΔ hF hLip k hw
  let step : ∀ k : ℕ, { w : ℝ → E // IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ) φ w } →
      { w : ℝ → E // IsDelayDiffSolUpTo F Δ (((k + 1 : ℕ) : ℝ) * Δ) φ w } :=
    fun k ⟨w, hw⟩ ↦ ⟨next k w hw, hnext_sol k w hw⟩
  let build : ∀ k : ℕ, { w : ℝ → E // IsDelayDiffSolUpTo F Δ ((k : ℝ) * Δ) φ w } :=
    Nat.rec ⟨φ, hbase⟩ step
  refine ⟨fun k ↦ (build k).val, fun k ↦ (build k).property, fun k s hs ↦ ?_⟩
  exact hnext_eq k (build k).val (build k).property s hs

private lemma exists_isDelayDiffSolOn_with_lt [CompleteSpace E] {F : E → E → E} {Δ : ℝ}
    {φ : ℝ → E} {K : ℝ≥0} (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    ∃ q : ℝ → E, IsDelayDiffSolOn F Δ φ q ∧ ∀ t < -Δ, q t = 0 := by
  obtain ⟨qSeq, hq_sol, hq_eq⟩ := exists_delayStep_seq hΔ hφ hF hLip
  have hstab : ∀ j k : ℕ, j ≤ k → ∀ s ≤ (j : ℝ) * Δ, qSeq k s = qSeq j s := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _ _; rfl
    | succ m hm ih =>
      intro s hs
      have hsm : s ≤ (m : ℝ) * Δ :=
        hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hΔ.le)
      exact (hq_eq m s hsm).trans (ih s hs)
  let q : ℝ → E := fun t ↦
    if t < -Δ then 0 else qSeq (Nat.floor (max t 0 / Δ) + 1) t
  have hq_lt : ∀ t < -Δ, q t = 0 := by
    intro t ht
    dsimp [q]
    split_ifs
    rfl
  have hq_eq_seq : ∀ k : ℕ, ∀ t ∈ Icc (-Δ) ((k : ℝ) * Δ), q t = qSeq k t := by
    intro k t ht
    have hnot : ¬ (t < -Δ) := not_lt.mpr ht.1
    change (if t < -Δ then 0 else qSeq (Nat.floor (max t 0 / Δ) + 1) t) = qSeq k t
    split_ifs
    let k₁ : ℕ := Nat.floor (max t 0 / Δ) + 1
    have htk₁ : t < (k₁ : ℝ) * Δ := by
      have hlt : max t 0 / Δ < (k₁ : ℝ) := by
        simpa [k₁] using Nat.lt_floor_add_one (max t 0 / Δ)
      exact (le_max_left t 0).trans_lt ((div_lt_iff₀ hΔ).mp hlt)
    let m : ℕ := max k₁ k
    exact (hstab k₁ m (le_max_left k₁ k) t htk₁.le).symm.trans
      (hstab k m (le_max_right k₁ k) t ht.2)
  refine ⟨q, ⟨?_, ?_, ?_⟩, hq_lt⟩
  · intro s hs
    have hs1 : s ∈ Icc (-Δ) ((1 : ℕ) * Δ) := ⟨hs.1, hs.2.trans (by simp [hΔ.le])⟩
    rw [hq_eq_seq 1 s hs1]
    exact (hq_sol 1).1 s hs
  · intro t ht
    let k : ℕ := Nat.floor (max t 0 / Δ) + 1
    have htk : t < (k : ℝ) * Δ := (le_max_left t 0).trans_lt
      ((div_lt_iff₀ hΔ).mp (by simpa [k] using Nat.lt_floor_add_one (max t 0 / Δ)))
    have hcont_k : ContinuousWithinAt (qSeq k) (Icc (-Δ) ((k : ℝ) * Δ)) t :=
      (hq_sol k).2.1 t ⟨ht, htk.le⟩
    have hnhds : 𝓝[Icc (-Δ) ((k : ℝ) * Δ)] t = 𝓝[Ici (-Δ)] t := by
      refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds htk) ?_
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, hs⟩ ↦ ⟨h1, hs⟩, fun ⟨h1, hs⟩ ↦ ⟨⟨h1, hs.le⟩, hs⟩⟩
    have hcont_q : ContinuousWithinAt q (Icc (-Δ) ((k : ℝ) * Δ)) t :=
      hcont_k.congr (fun s hs ↦ hq_eq_seq k s hs) (hq_eq_seq k t ⟨ht, htk.le⟩)
    exact hcont_q.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin)
  · intro t ht
    let k : ℕ := Nat.floor (t / Δ) + 1
    have htk : t < (k : ℝ) * Δ :=
      (div_lt_iff₀ hΔ).mp (by simpa [k] using Nat.lt_floor_add_one (t / Δ))
    have ht_Icc : t ∈ Icc 0 ((k : ℝ) * Δ) := ⟨ht, htk.le⟩
    have ht_mem : t ∈ Icc (-Δ) ((k : ℝ) * Δ) := ⟨by linarith [hΔ, ht.out], htk.le⟩
    have hdel_mem : t - Δ ∈ Icc (-Δ) ((k : ℝ) * Δ) := ⟨by linarith [ht.out], by linarith [hΔ, htk]⟩
    have hd_k : HasDerivWithinAt (qSeq k) (F (qSeq k t) (qSeq k (t - Δ)))
        (Icc 0 ((k : ℝ) * Δ)) t := (hq_sol k).2.2 t ht_Icc
    have hnhds : 𝓝[Icc 0 ((k : ℝ) * Δ)] t = 𝓝[Ici 0] t := by
      refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds htk) ?_
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, hs⟩ ↦ ⟨h1, hs⟩, fun ⟨h1, hs⟩ ↦ ⟨⟨h1, hs.le⟩, hs⟩⟩
    have hd_q : HasDerivWithinAt q (F (q t) (q (t - Δ))) (Icc 0 ((k : ℝ) * Δ)) t := by
      rw [hq_eq_seq k t ht_mem, hq_eq_seq k (t - Δ) hdel_mem]
      refine hd_k.congr (fun s hs ↦ hq_eq_seq k s ⟨by linarith [hΔ, hs.1], hs.2⟩)
        (hq_eq_seq k t ht_mem)
    exact hd_q.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin)

/-- **Global existence** via the method of steps: on a real Banach space `E`, for any `0 < Δ`,
continuous initial history `φ` on `[-Δ, 0]`, continuous `Function.uncurry F`, and uniformly
`K`-Lipschitz first argument `F · z`, there exists a global constant-delay solution on `[-Δ, ∞)`. -/
theorem exists_isDelayDiffSolOn [CompleteSpace E] {F : E → E → E} {Δ : ℝ} {φ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    ∃ q : ℝ → E, IsDelayDiffSolOn F Δ φ q := by
  obtain ⟨q, hq, _⟩ := exists_isDelayDiffSolOn_with_lt hΔ hφ hF hLip
  exact ⟨q, hq⟩

/-- **Global existence and uniqueness** on `ℝ`: on a real Banach space `E`, for any `0 < Δ`,
continuous initial history `φ` on `[-Δ, 0]`, continuous `Function.uncurry F`, and uniformly
`K`-Lipschitz first argument `F · z`, there exists a unique curve `q : ℝ → E` satisfying
`ODE.IsDelayDiffSolOn F Δ φ q` and `∀ t < -Δ, q t = 0`. -/
theorem exists_unique_isDelayDiffSolOn [CompleteSpace E]
    {F : E → E → E} {Δ : ℝ} {φ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    ∃! q : ℝ → E, IsDelayDiffSolOn F Δ φ q ∧ ∀ t < -Δ, q t = 0 := by
  obtain ⟨q, hq, hlt⟩ := exists_isDelayDiffSolOn_with_lt hΔ hφ hF hLip
  refine ⟨q, ⟨hq, hlt⟩, fun q' ⟨hq', hlt'⟩ ↦ ?_⟩
  ext t
  rcases lt_or_ge t (-Δ) with ht | ht
  · exact (hlt' t ht).trans (hlt t ht).symm
  · exact eqOn_of_isDelayDiffSolOn hΔ hF hLip hq' hq ht

/-- **Canonical global constant-delay solution** on `ℝ`, equal to `0` on `(-∞, -Δ)` and solving
`q'(t) = F (q t) (q (t - Δ))` on `[0, ∞)` with history `φ` on `[-Δ, 0]`. -/
noncomputable def delayDiffSol (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) : ℝ → E := by
  classical
  exact if h : ∃ q : ℝ → E, IsDelayDiffSolOn F Δ φ q ∧ ∀ t < -Δ, q t = 0 then
    Classical.choose h
  else
    0

/-- Definitional unfolding of `ODE.delayDiffSol`. -/
theorem delayDiffSol_def (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) :
    delayDiffSol F Δ φ = by
      classical
      exact if h : ∃ q : ℝ → E, IsDelayDiffSolOn F Δ φ q ∧ ∀ t < -Δ, q t = 0 then
        Classical.choose h
      else
        0 :=
  rfl

/-- Below `-Δ`, `ODE.delayDiffSol` vanishes identically. -/
@[simp, grind =]
theorem delayDiffSol_of_lt (F : E → E → E) (Δ : ℝ) (φ : ℝ → E) {t : ℝ} (ht : t < -Δ) :
    delayDiffSol F Δ φ t = 0 := by
  classical
  rw [delayDiffSol_def]
  split_ifs with h
  · exact (Classical.choose_spec h).2 t ht
  · rfl

/-- Specification of `ODE.delayDiffSol`: under `0 < Δ`, continuous history `φ` on `[-Δ, 0]`,
continuous `Function.uncurry F`, and uniformly `K`-Lipschitz `F · z`, `ODE.delayDiffSol F Δ φ`
satisfies `ODE.IsDelayDiffSolOn F Δ φ` and vanishes on `(-∞, -Δ)`. -/
theorem delayDiffSol_spec [CompleteSpace E] {F : E → E → E} {Δ : ℝ} {φ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    IsDelayDiffSolOn F Δ φ (delayDiffSol F Δ φ) ∧ ∀ t < -Δ, delayDiffSol F Δ φ t = 0 := by
  classical
  have hex : ∃ q : ℝ → E, IsDelayDiffSolOn F Δ φ q ∧ ∀ t < -Δ, q t = 0 :=
    exists_isDelayDiffSolOn_with_lt hΔ hφ hF hLip
  rw [delayDiffSol_def]
  split_ifs
  exact Classical.choose_spec hex

/-- `ODE.delayDiffSol F Δ φ` is a global constant-delay solution on `[-Δ, ∞)`. -/
theorem delayDiffSol_isDelayDiffSolOn [CompleteSpace E]
    {F : E → E → E} {Δ : ℝ} {φ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hφ : ContinuousOn φ (Icc (-Δ) 0))
    (hF : Continuous (Function.uncurry F)) (hLip : ∀ z, LipschitzWith K (F · z)) :
    IsDelayDiffSolOn F Δ φ (delayDiffSol F Δ φ) :=
  (delayDiffSol_spec hΔ hφ hF hLip).1

/-- Global uniqueness characterization of `ODE.delayDiffSol`: any curve `q : ℝ → E` satisfying
`ODE.IsDelayDiffSolOn F Δ φ q` and `∀ t < -Δ, q t = 0` is equal to `ODE.delayDiffSol F Δ φ`. -/
theorem delayDiffSol_unique {F : E → E → E} {Δ : ℝ} {φ : ℝ → E} {K : ℝ≥0}
    (hΔ : 0 < Δ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z))
    {q : ℝ → E} (hq : IsDelayDiffSolOn F Δ φ q) (hlt : ∀ t < -Δ, q t = 0) :
    q = delayDiffSol F Δ φ := by
  classical
  have hex : ∃ q' : ℝ → E, IsDelayDiffSolOn F Δ φ q' ∧ ∀ t < -Δ, q' t = 0 := ⟨q, hq, hlt⟩
  have hspec := Classical.choose_spec hex
  have hsol : delayDiffSol F Δ φ = Classical.choose hex := by
    rw [delayDiffSol_def]
    split_ifs
    rfl
  rw [hsol]
  ext t
  rcases lt_or_ge t (-Δ) with ht | ht
  · exact (hlt t ht).trans (hspec.2 t ht).symm
  · exact eqOn_of_isDelayDiffSolOn hΔ hF hLip hq hspec.1 ht

/-- **Componentwise nonnegativity preservation** on `Fin N → ℝ`: if `0 < Δ`, `q` solves
`ODE.IsDelayDiffSolOn F Δ φ q`, `φ` is componentwise nonnegative on `[-Δ, 0]`, and `F y z i ≥ 0`
whenever `y i ≤ 0` and `∀ j, 0 ≤ z j`, then `0 ≤ q t i` for all `t ≥ -Δ` and all `i`. -/
theorem isDelayDiffSolOn_nonneg {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ : ℝ}
    {φ q : ℝ → Fin N → ℝ} (hΔ : 0 < Δ) (hq : IsDelayDiffSolOn F Δ φ q)
    (hφ : ∀ s ∈ Icc (-Δ) 0, ∀ i, 0 ≤ φ s i)
    (hF : ∀ y z i, y i ≤ 0 → (∀ j, 0 ≤ z j) → 0 ≤ F y z i) :
    ∀ t ∈ Ici (-Δ), ∀ i, 0 ≤ q t i := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (-Δ) ((k : ℝ) * Δ), ∀ i, 0 ≤ q t i := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      simp only [Nat.cast_zero, zero_mul] at ht
      rw [hq.eqOn_history t ht]
      exact hφ t ht i
    | succ k ih =>
      let a : ℝ := (k : ℝ) * Δ
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
      have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hΔ.le
      intro t ht i
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩ i
      · have hat : a < t := not_le.mp hta
        by_contra hneg
        have ht_neg : q t i < 0 := lt_of_not_ge hneg
        let S : Set ℝ := {s ∈ Icc a t | 0 ≤ q s i}
        have ha_mem : a ∈ S := ⟨⟨le_rfl, hat.le⟩, ih a ⟨by linarith, le_rfl⟩ i⟩
        have hqi_cont : ContinuousOn (fun s ↦ q s i) (Icc a t) :=
          (continuous_apply i).comp_continuousOn
            (hq.continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hΔ, ha_nonneg, hs.1]))
        have hS_closed : IsClosed S :=
          hqi_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
        let s₀ : ℝ := sSup S
        have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨a, ha_mem⟩ hS_bdd
        have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun hEq ↦
          absurd (hEq ▸ hs₀_mem.2) hneg
        have hderiv : ∀ u ∈ Ioo s₀ t,
            HasDerivAt (fun s ↦ q s i) (F (q u) (q (u - Δ)) i) u := by
          intro u hu
          have hu_pos : 0 < u := ha_nonneg.trans_lt (hs₀_mem.1.1.trans_lt hu.1)
          exact (hasDerivAt_pi.mp (hq.hasDerivAt_of_pos hu_pos)) i
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ q s i)
          (fun u ↦ F (q u) (q (u - Δ)) i) hs₀_lt
          (hqi_cont.mono (Icc_subset_Icc_left hs₀_mem.1.1)) hderiv
        have hc_not_mem : c ∉ S := fun hcS ↦
          not_le.mpr hc.1 (le_csSup hS_bdd hcS)
        have hc_Icc : c ∈ Icc a t := ⟨hs₀_mem.1.1.trans hc.1.le, hc.2.le⟩
        have hc_le : q c i ≤ 0 := by
          by_contra hc_pos
          exact hc_not_mem ⟨hc_Icc, (not_le.mp hc_pos).le⟩
        have hc_del : c - Δ ∈ Icc (-Δ) a := by
          refine ⟨by linarith [ha_nonneg, hc_Icc.1], ?_⟩
          have hc_le_b : c ≤ b := hc.2.le.trans ht.2
          simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc_le_b ⊢
          linarith
        have hFc_nonneg : 0 ≤ F (q c) (q (c - Δ)) i :=
          hF (q c) (q (c - Δ)) i hc_le fun j ↦ ih (c - Δ) hc_del j
        have hslope_neg : (q t i - q s₀ i) / (t - s₀) < 0 :=
          div_neg_of_neg_of_pos (by linarith [hs₀_mem.2]) (sub_pos.mpr hs₀_lt)
        linarith
  intro t ht i
  obtain ⟨k, hk⟩ := exists_nat_gt (t / Δ)
  have htk : t ≤ (k : ℝ) * Δ := ((div_lt_iff₀ hΔ).mp hk).le
  exact hstep k t ⟨ht, htk⟩ i

end MethodOfSteps

/-! ### 4. Delayed Integral Perturbation Convergence -/

section PerturbationConvergence

private noncomputable def delayApproxCurve {N : ℕ}
    (F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) (Δ : ℝ)
    (Q : ℕ → ℝ → Fin N → ℝ) (η : ℕ) (t : ℝ) (i : Fin N) : ℝ :=
  Q η 0 i + ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i

private lemma continuousOn_delayApproxCurve {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ T : ℝ}
    {Q : ℕ → ℝ → Fin N → ℝ} {η : ℕ} (hT : 0 ≤ T)
    (hint : ∀ i, IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ)) i) volume 0 T) :
    ContinuousOn (delayApproxCurve F Δ Q η) (Icc 0 T) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  refine continuousOn_const.add ?_
  have hc := intervalIntegral.continuousOn_primitive_interval' (hint i) left_mem_uIcc
  rwa [uIcc_of_le hT] at hc

private lemma delayApproxCurve_sub_q_norm_le {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ a b : ℝ}
    {φ q : ℝ → Fin N → ℝ} (K : ℝ≥0) (hΔ : 0 < Δ)
    (hq : IsDelayDiffSolOn F Δ φ q) (hF : Continuous (Function.uncurry F))
    (Q : ℕ → ℝ → Fin N → ℝ) (η : ℕ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : ∀ i, IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ)) i) volume 0 b) :
    let Y := delayApproxCurve F Δ Q η
    let ψ : ℝ → ℝ := fun s ↦
      max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ - (K : ℝ) * ‖Y s - q s‖) 0
    IntervalIntegrable ψ volume a b ∧
    ∀ t ∈ Icc a b,
      ‖Y t - q t‖ ≤ (‖Y a - q a‖ + ∫ s in a..b, ψ s) * Real.exp ((K : ℝ) * (b - a)) := by
  intro Y ψ
  have hcont_Y : ContinuousOn Y (Icc 0 b) :=
    continuousOn_delayApproxCurve (ha.trans hab) hint
  have hcont_q : ContinuousOn q (Icc 0 b) :=
    hq.continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hΔ, hs.1])
  have hcont_Yq : ContinuousOn (fun s ↦ Y s - q s) (Icc a b) :=
    (hcont_Y.sub hcont_q).mono (Icc_subset_Icc_left ha)
  have hint_Q : IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ))) volume a b := by
    have hsum : ∀ s : Finset (Fin N), IntervalIntegrable
        (fun r ↦ ∑ i ∈ s, F (Q η r) (Q η (r - Δ)) i • Pi.single i (1 : ℝ)) volume a b := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have hi_int : IntervalIntegrable (fun r ↦ F (Q η r) (Q η (r - Δ)) i) volume a b :=
          (hint i).mono_set (by
            rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
            exact Icc_subset_Icc_left ha)
        exact IntervalIntegrable.add ⟨hi_int.1.smul_const _, hi_int.2.smul_const _⟩ ih
    refine (hsum Finset.univ).congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    ext j
    simp [Pi.single_apply]
  have hint_q : IntervalIntegrable (fun s ↦ F (q s) (q (s - Δ))) volume a b :=
    (continuousOn_delayComp ha hΔ.le hq.continuousOn hF).intervalIntegrable_of_Icc hab
  have hint_diff : IntervalIntegrable
      (fun s ↦ F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))) volume a b :=
    hint_Q.sub hint_q
  have hint_ψ : IntervalIntegrable ψ volume a b := by
    have hsub : IntervalIntegrable
        (fun s ↦ ‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ - (K : ℝ) * ‖Y s - q s‖)
        volume a b :=
      hint_diff.norm.sub ((hcont_Yq.norm.const_mul (K : ℝ)).intervalIntegrable_of_Icc hab)
    exact ⟨hsub.1.sup intervalIntegrable_const.1, hsub.2.sup intervalIntegrable_const.2⟩
  refine ⟨hint_ψ, fun t ht ↦ ?_⟩
  have hint_t : ∀ s ∈ Icc a b, ‖Y s - q s‖ ≤
      (‖Y a - q a‖ + ∫ r in a..b, ψ r) + (K : ℝ) * ∫ r in a..s, ‖Y r - q r‖ := by
    intro s hs
    have hsub_s : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have hint_diff_s : IntervalIntegrable
        (fun r ↦ F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))) volume a s :=
      hint_diff.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact hsub_s)
    have hint_ψ_s : IntervalIntegrable ψ volume a s :=
      hint_ψ.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact hsub_s)
    have hint_norm_s : IntervalIntegrable (fun r ↦ ‖Y r - q r‖) volume a s :=
      (hcont_Yq.mono hsub_s).norm.intervalIntegrable_of_Icc hs.1
    have hcoord : ∀ i : Fin N, |(Y s - q s) i| ≤ ‖Y a - q a‖ +
        ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ := by
      intro i
      have hQi_0a : IntervalIntegrable (fun r ↦ F (Q η r) (Q η (r - Δ)) i) volume 0 a :=
        (hint i).mono_set (by
          rw [uIcc_of_le ha, uIcc_of_le (ha.trans hab)]
          exact Icc_subset_Icc_right (hs.1.trans hs.2))
      have hQi_as : IntervalIntegrable (fun r ↦ F (Q η r) (Q η (r - Δ)) i) volume a s :=
        (hint i).mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le (ha.trans hab)]
          exact (Icc_subset_Icc_left ha).trans (Icc_subset_Icc_right hs.2))
      have hYi : Y s i - Y a i = ∫ r in a..s, F (Q η r) (Q η (r - Δ)) i := by
        simp only [Y, delayApproxCurve]
        have hadj := intervalIntegral.integral_add_adjacent_intervals hQi_0a hQi_as
        linarith
      have hq_0s_int : IntervalIntegrable (fun r ↦ F (q r) (q (r - Δ))) volume 0 s :=
        (continuousOn_delayComp le_rfl hΔ.le hq.continuousOn hF).intervalIntegrable_of_Icc
          (ha.trans hs.1)
      have hq_0a_int : IntervalIntegrable (fun r ↦ F (q r) (q (r - Δ))) volume 0 a :=
        (continuousOn_delayComp le_rfl hΔ.le hq.continuousOn hF).intervalIntegrable_of_Icc ha
      have hqi_0a : IntervalIntegrable (fun r ↦ F (q r) (q (r - Δ)) i) volume 0 a :=
        ((continuous_apply i).comp_continuousOn
          (continuousOn_delayComp le_rfl hΔ.le hq.continuousOn hF)).intervalIntegrable_of_Icc ha
      have hqi_as : IntervalIntegrable (fun r ↦ F (q r) (q (r - Δ)) i) volume a s :=
        ((continuous_apply i).comp_continuousOn
          (continuousOn_delayComp ha hΔ.le hq.continuousOn hF)).intervalIntegrable_of_Icc hs.1
      have hqi : q s i - q a i = ∫ r in a..s, F (q r) (q (r - Δ)) i := by
        let pr : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
        have hqs : q s i = φ 0 i + ∫ r in 0..s, F (q r) (q (r - Δ)) i := by
          have h1 := congr_fun (hq.integral_eq_sub hΔ.le hF (ha.trans hs.1)) i
          have h2 := (pr.intervalIntegral_comp_comm hq_0s_int).symm
          simpa [pr] using h1.trans (congr_arg (φ 0 i + ·) h2)
        have hqa : q a i = φ 0 i + ∫ r in 0..a, F (q r) (q (r - Δ)) i := by
          have h1 := congr_fun (hq.integral_eq_sub hΔ.le hF ha) i
          have h2 := (pr.intervalIntegral_comp_comm hq_0a_int).symm
          simpa [pr] using h1.trans (congr_arg (φ 0 i + ·) h2)
        have hadj := intervalIntegral.integral_add_adjacent_intervals hqi_0a hqi_as
        linarith
      have hsub_int : (Y s - q s) i = (Y a - q a) i +
          ∫ r in a..s, (F (Q η r) (Q η (r - Δ)) i - F (q r) (q (r - Δ)) i) := by
        rw [Pi.sub_apply, Pi.sub_apply, intervalIntegral.integral_sub hQi_as hqi_as]
        linarith
      calc |(Y s - q s) i|
          ≤ |(Y a - q a) i| +
              |∫ r in a..s, (F (Q η r) (Q η (r - Δ)) i - F (q r) (q (r - Δ)) i)| := by
            rw [hsub_int]
            exact abs_add_le _ _
        _ ≤ ‖Y a - q a‖ +
              ∫ r in a..s, |F (Q η r) (Q η (r - Δ)) i - F (q r) (q (r - Δ)) i| := by
            refine add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Y a - q a) i) ?_
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm
                (f := fun r ↦ F (Q η r) (Q η (r - Δ)) i - F (q r) (q (r - Δ)) i) hs.1
        _ ≤ ‖Y a - q a‖ +
              ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ := by
            gcongr
            refine intervalIntegral.integral_mono_on hs.1 (hQi_as.sub hqi_as).abs
              hint_diff_s.norm fun r _ ↦ ?_
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))) i
    have hrhs_nonneg : 0 ≤ ‖Y a - q a‖ +
        ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ :=
      add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg hs.1 fun r _ ↦ norm_nonneg _)
    have hnorm_s : ‖Y s - q s‖ ≤ ‖Y a - q a‖ +
        ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ := by
      rw [pi_norm_le_iff_of_nonneg hrhs_nonneg]
      intro i
      simpa only [Real.norm_eq_abs] using hcoord i
    have hint_split : ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ ≤
        (∫ r in a..b, ψ r) + (K : ℝ) * ∫ r in a..s, ‖Y r - q r‖ := by
      have hmono1 : ∫ r in a..s, ‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ ≤
          ∫ r in a..s, (ψ r + (K : ℝ) * ‖Y r - q r‖) := by
        refine intervalIntegral.integral_mono_on hs.1 hint_diff_s.norm
          (hint_ψ_s.add (hint_norm_s.const_mul (K : ℝ))) fun r _ ↦ ?_
        have hle := le_max_left
          (‖F (Q η r) (Q η (r - Δ)) - F (q r) (q (r - Δ))‖ - (K : ℝ) * ‖Y r - q r‖) 0
        linarith
      have hmono2 : ∫ r in a..s, ψ r ≤ ∫ r in a..b, ψ r :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Filter.Eventually.of_forall fun r ↦ le_max_right _ 0) hint_ψ
      rw [intervalIntegral.integral_add hint_ψ_s (hint_norm_s.const_mul (K : ℝ)),
        intervalIntegral.integral_const_mul] at hmono1
      linarith
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Yq
  have hα : 0 ≤ ‖Y a - q a‖ + ∫ s in a..b, ψ s :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun s _ ↦ le_max_right _ 0)
  have hgr := norm_le_exp_of_le_add_integral hab hα K.coe_nonneg
    (hcont_Yq.norm.intervalIntegrable_of_Icc hab) ⟨M, hM⟩ hint_t t ht
  refine hgr.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg)) hα

private lemma tendstoUniformlyOn_delayIntegral_step {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ a b : ℝ}
    {φ q : ℝ → Fin N → ℝ} {K : ℝ≥0} (hΔ : 0 < Δ)
    (hq : IsDelayDiffSolOn F Δ φ q) (hF : Continuous (Function.uncurry F))
    (Q : ℕ → ℝ → Fin N → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : ∀ᶠ η in atTop,
      ∀ i, IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ)) i) volume 0 b)
    (herr : TendstoUniformlyOn
      (fun η t i ↦ Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i)
      0 atTop (Icc 0 b))
    (ha_lim : Tendsto (fun η ↦ Q η a) atTop (𝓝 (q a)))
    (hψ_lim : Tendsto (fun η ↦ ∫ s in a..b,
      max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
        (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0) atTop (𝓝 0)) :
    TendstoUniformlyOn Q q atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at herr ⊢
  intro ε hε
  let C : ℝ := Real.exp ((K : ℝ) * (b - a))
  have hC_pos : 0 < C := Real.exp_pos _
  let ε₁ : ℝ := ε / (4 * C)
  let ε₂ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have ha_ev : ∀ᶠ η in atTop, ‖Q η a - q a‖ < ε₁ := by
    have h := Metric.tendsto_nhds.mp ha_lim ε₁ hε₁
    refine h.mono fun η hη ↦ ?_
    rwa [dist_eq_norm] at hη
  have herr_ev : ∀ᶠ η in atTop, ∀ t ∈ Icc 0 b,
      ‖Q η t - delayApproxCurve F Δ Q η t‖ < min ε₁ ε₂ := by
    refine (herr (min ε₁ ε₂) (lt_min hε₁ hε₂)).mono fun η hη t ht ↦ ?_
    have hdt := hη t ht
    have heq : (fun i ↦ Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i) =
        Q η t - delayApproxCurve F Δ Q η t := by
      ext i
      simp [delayApproxCurve, sub_sub]
    rwa [Pi.zero_apply, dist_zero_left, heq] at hdt
  have hψ_ev : ∀ᶠ η in atTop, ∫ s in a..b,
      max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
        (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0 < ε₁ := by
    have h := Metric.tendsto_nhds.mp hψ_lim ε₁ hε₁
    refine h.mono fun η hη ↦ ?_
    rw [Real.dist_eq, sub_zero] at hη
    exact (le_abs_self _).trans_lt hη
  filter_upwards [hint, ha_ev, herr_ev, hψ_ev] with η hη_int hη_a hη_err hη_ψ t ht
  have hgr := (delayApproxCurve_sub_q_norm_le K hΔ hq hF Q η ha hab hη_int).2 t ht
  have ha_mem : a ∈ Icc 0 b := ⟨ha, hab⟩
  have ht_mem : t ∈ Icc 0 b := ⟨ha.trans ht.1, ht.2⟩
  have hYa : ‖delayApproxCurve F Δ Q η a - q a‖ ≤ ‖Q η a - q a‖ +
      ‖Q η a - delayApproxCurve F Δ Q η a‖ := by
    calc ‖delayApproxCurve F Δ Q η a - q a‖
        = ‖(Q η a - q a) - (Q η a - delayApproxCurve F Δ Q η a)‖ := by ring_nf
      _ ≤ ‖Q η a - q a‖ + ‖Q η a - delayApproxCurve F Δ Q η a‖ := norm_sub_le _ _
  have hYa_lt : ‖delayApproxCurve F Δ Q η a - q a‖ < 2 * ε₁ := by
    have := (hη_err a ha_mem).trans_le (min_le_left _ _)
    linarith
  have hY_lt : ‖delayApproxCurve F Δ Q η t - q t‖ < 3 * ε₁ * C := by
    have h1 : ‖delayApproxCurve F Δ Q η a - q a‖ + ∫ s in a..b,
        max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
          (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0 < 3 * ε₁ := by linarith
    exact hgr.trans_lt (mul_lt_mul_of_pos_right h1 hC_pos)
  have h3ε₁C : 3 * ε₁ * C = 3 * ε / 4 := by
    simp only [ε₁]
    field_simp
  have herr_t : ‖Q η t - delayApproxCurve F Δ Q η t‖ < ε₂ :=
    (hη_err t ht_mem).trans_le (min_le_right _ _)
  rw [dist_comm, dist_eq_norm]
  calc ‖Q η t - q t‖
      = ‖(Q η t - delayApproxCurve F Δ Q η t) + (delayApproxCurve F Δ Q η t - q t)‖ := by
        ring_nf
    _ ≤ ‖Q η t - delayApproxCurve F Δ Q η t‖ + ‖delayApproxCurve F Δ Q η t - q t‖ :=
        norm_add_le _ _
    _ < ε₂ + 3 * ε₁ * C := add_lt_add herr_t hY_lt
    _ = ε := by rw [h3ε₁C]; simp [ε₂]; ring

/-- **Delayed integral perturbation convergence (uniform history)**: on `Fin N → ℝ`, if `0 < Δ`,
`q` solves `ODE.IsDelayDiffSolOn F Δ φ q`, `Function.uncurry F` is continuous, `F · z` is
`K`-Lipschitz uniformly in `z`, `Q η` has interval-integrable delayed drift on `[0, T]` for large
`η`, `Q η → φ` uniformly on `[-Δ, 0]`, and the integral residual
`err η t i = Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i` converges uniformly to `0`
on `[0, T]` for each `T ≥ 0`, then `Q η → q` uniformly on `[-Δ, T]` for every `T ≥ 0`. -/
theorem tendstoUniformlyOn_delayIntegral_of_uniform_history {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ : ℝ}
    {φ q : ℝ → Fin N → ℝ} {K : ℝ≥0} (hΔ : 0 < Δ)
    (hq : IsDelayDiffSolOn F Δ φ q) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (Q : ℕ → ℝ → Fin N → ℝ)
    (hint : ∀ T ≥ 0, ∀ᶠ η in atTop,
      ∀ i, IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ)) i) volume 0 T)
    (hhist : TendstoUniformlyOn (fun η s ↦ Q η s) φ atTop (Icc (-Δ) 0))
    (herr : ∀ T ≥ 0, TendstoUniformlyOn
      (fun η t i ↦ Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i)
      0 atTop (Icc 0 T)) :
    ∀ T ≥ 0, TendstoUniformlyOn Q q atTop (Icc (-Δ) T) := by
  have hstep : ∀ k : ℕ, TendstoUniformlyOn Q q atTop (Icc (-Δ) ((k : ℝ) * Δ)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      rw [Metric.tendstoUniformlyOn_iff] at hhist ⊢
      intro ε hε
      refine (hhist ε hε).mono fun η hη s hs ↦ ?_
      simpa [hq.eqOn_history s hs] using hη s hs
    | succ k ih =>
      let a : ℝ := (k : ℝ) * Δ
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hΔ.le
      have hab : a ≤ b := by
        simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      have ha_lim : Tendsto (fun η ↦ Q η a) atTop (𝓝 (q a)) :=
        ih.tendsto_at ⟨by linarith, le_rfl⟩
      have hψ_lim : Tendsto (fun η ↦ ∫ s in a..b,
          max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
            (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0) atTop (𝓝 0) := by
        obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hq.continuousOn.mono (fun s (hs : s ∈ Icc (-Δ) b) ↦ mem_Ici.mpr hs.1))
        let R' : ℝ := max R 0 + 1
        have hcomp : IsCompact (closedBall (0 : Fin N → ℝ) R' ×ˢ closedBall (0 : Fin N → ℝ) R') :=
          (isCompact_closedBall 0 R').prod (isCompact_closedBall 0 R')
        have hunif := hcomp.uniformContinuousOn_of_continuous hF.continuousOn
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hε_pos : 0 < ε / (2 * (b - a + 1)) := by positivity
        obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
          (ε / (2 * (b - a + 1))) hε_pos
        have herr_ev : ∀ᶠ η in atTop, ∀ t ∈ Icc 0 b,
            ‖Q η t - delayApproxCurve F Δ Q η t‖ < ε / (2 * (K + 1) * (b - a + 1)) := by
          refine ((Metric.tendstoUniformlyOn_iff.mp (herr b (ha.trans hab)))
            (ε / (2 * (K + 1) * (b - a + 1))) (by positivity)).mono fun η hη t ht ↦ ?_
          have hdt := hη t ht
          have heq : (fun i ↦ Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i) =
              Q η t - delayApproxCurve F Δ Q η t := by
            ext i
            simp [delayApproxCurve, sub_sub]
          rwa [Pi.zero_apply, dist_zero_left, heq] at hdt
        have hih_ev : ∀ᶠ η in atTop, ∀ r ∈ Icc (-Δ) a, ‖Q η r - q r‖ < min δ 1 := by
          refine ((Metric.tendstoUniformlyOn_iff.mp ih) (min δ 1) (lt_min hδ zero_lt_one)).mono
            fun η hη r hr ↦ ?_
          have hdr := hη r hr
          rwa [dist_comm, dist_eq_norm] at hdr
        filter_upwards [hint b (ha.trans hab), herr_ev, hih_ev] with η hη_int hη_err hη_del
        let ψ : ℝ → ℝ := fun s ↦
          max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
            (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0
        have hint_ψ := (delayApproxCurve_sub_q_norm_le K hΔ hq hF Q η ha hab hη_int).1
        have hpt : ∀ s ∈ Icc a b,
            ψ s ≤ (K : ℝ) * (ε / (2 * (K + 1) * (b - a + 1))) + ε / (2 * (b - a + 1)) := by
          intro s hs
          have hs_del : s - Δ ∈ Icc (-Δ) a := by
            refine ⟨by linarith [ha, hs.1], ?_⟩
            have hs_b := hs.2
            simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hs_b ⊢
            linarith
          have hq_mem1 : q s ∈ closedBall (0 : Fin N → ℝ) R' := by
            rw [mem_closedBall, dist_zero_right]
            exact (hR s ⟨by linarith [hΔ, ha, hs.1], hs.2⟩).trans (by linarith [le_max_left R 0])
          have hq_mem2 : q (s - Δ) ∈ closedBall (0 : Fin N → ℝ) R' := by
            rw [mem_closedBall, dist_zero_right]
            exact (hR (s - Δ) ⟨hs_del.1, hs_del.2.trans hab⟩).trans (by linarith [le_max_left R 0])
          have hQ_mem2 : Q η (s - Δ) ∈ closedBall (0 : Fin N → ℝ) R' := by
            rw [mem_closedBall, dist_zero_right]
            have h1 : ‖Q η (s - Δ) - q (s - Δ)‖ < 1 :=
              (hη_del (s - Δ) hs_del).trans_le (min_le_right _ _)
            have h2 : ‖q (s - Δ)‖ ≤ R := hR (s - Δ) ⟨hs_del.1, hs_del.2.trans hab⟩
            calc ‖Q η (s - Δ)‖ = ‖(Q η (s - Δ) - q (s - Δ)) + q (s - Δ)‖ := by ring_nf
              _ ≤ ‖Q η (s - Δ) - q (s - Δ)‖ + ‖q (s - Δ)‖ := norm_add_le _ _
              _ ≤ 1 + R := add_le_add h1.le h2
              _ ≤ R' := by linarith [le_max_left R 0]
          have hdist_prod : dist (q s, Q η (s - Δ)) (q s, q (s - Δ)) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
            exact (hη_del (s - Δ) hs_del).trans_le (min_le_left _ _)
          have hF_del : ‖F (q s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ <
              ε / (2 * (b - a + 1)) := by
            simpa [dist_eq_norm] using hδ_unif (q s, Q η (s - Δ)) ⟨hq_mem1, hQ_mem2⟩
              (q s, q (s - Δ)) ⟨hq_mem1, hq_mem2⟩ hdist_prod
          have hF_cur : ‖F (Q η s) (Q η (s - Δ)) - F (q s) (Q η (s - Δ))‖ ≤
              (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖ +
                (K : ℝ) * ‖Q η s - delayApproxCurve F Δ Q η s‖ := by
            calc ‖F (Q η s) (Q η (s - Δ)) - F (q s) (Q η (s - Δ))‖
                ≤ (K : ℝ) * ‖Q η s - q s‖ := (hLip (Q η (s - Δ))).norm_sub_le (Q η s) (q s)
              _ = (K : ℝ) * ‖(delayApproxCurve F Δ Q η s - q s) +
                    (Q η s - delayApproxCurve F Δ Q η s)‖ := by ring_nf
              _ ≤ (K : ℝ) * (‖delayApproxCurve F Δ Q η s - q s‖ +
                    ‖Q η s - delayApproxCurve F Δ Q η s‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) K.coe_nonneg
              _ = _ := by ring
          have htri : ‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ ≤
              ‖F (Q η s) (Q η (s - Δ)) - F (q s) (Q η (s - Δ))‖ +
                ‖F (q s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have herr_s := hη_err s ⟨ha.trans hs.1, hs.2⟩
          refine max_le ?_ (by positivity)
          nlinarith [K.coe_nonneg]
        let M_pt : ℝ := (K : ℝ) * (ε / (2 * (K + 1) * (b - a + 1))) + ε / (2 * (b - a + 1))
        have hint_le : ∫ s in a..b, ψ s ≤ (b - a) * M_pt := by
          have hc := intervalIntegral.integral_mono_on hab hint_ψ
            (intervalIntegrable_const (c := M_pt)) hpt
          simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
        have hint_nonneg : 0 ≤ ∫ s in a..b, ψ s :=
          intervalIntegral.integral_nonneg hab fun s _ ↦ le_max_right _ 0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
        have hK_le : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        have hba_lt : (b - a) / (b - a + 1) < 1 :=
          (div_lt_one (by positivity)).mpr (lt_add_one _)
        have hM_eq : (b - a) * M_pt =
            ((b - a) / (b - a + 1)) * (((K : ℝ) / ((K : ℝ) + 1)) * (ε / 2) + ε / 2) := by
          simp only [M_pt]
          field_simp
        have hinner : ((K : ℝ) / ((K : ℝ) + 1)) * (ε / 2) + ε / 2 ≤ ε := by
          have h1 : ((K : ℝ) / ((K : ℝ) + 1)) * (ε / 2) ≤ 1 * (ε / 2) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
          linarith
        calc ∫ s in a..b, ψ s
            ≤ (b - a) * M_pt := hint_le
          _ = ((b - a) / (b - a + 1)) * (((K : ℝ) / ((K : ℝ) + 1)) * (ε / 2) + ε / 2) := hM_eq
          _ ≤ ((b - a) / (b - a + 1)) * ε :=
              mul_le_mul_of_nonneg_left hinner (div_nonneg (sub_nonneg.mpr hab) (by positivity))
          _ < 1 * ε := mul_lt_mul_of_pos_right hba_lt hε
          _ = ε := one_mul ε
      have hab_step : TendstoUniformlyOn Q q atTop (Icc a b) :=
        tendstoUniformlyOn_delayIntegral_step hΔ hq hF Q ha hab
          (hint b (ha.trans hab)) (herr b (ha.trans hab)) ha_lim hψ_lim
      rw [Metric.tendstoUniformlyOn_iff] at ih hab_step ⊢
      intro ε hε
      filter_upwards [ih ε hε, hab_step ε hε] with η hη1 hη2 t ht
      by_cases hta : t ≤ a
      · exact hη1 t ⟨ht.1, hta⟩
      · exact hη2 t ⟨(not_le.mp hta).le, ht.2⟩
  intro T hT
  obtain ⟨k, hk⟩ := exists_nat_gt (T / Δ)
  have hTk : T ≤ (k : ℝ) * Δ := ((div_lt_iff₀ hΔ).mp hk).le
  exact (hstep k).mono (Icc_subset_Icc_right hTk)

/-- **Delayed integral perturbation convergence (pointwise history with bounded drift)**: on
`Fin N → ℝ`, if `0 < Δ`, `q` solves `ODE.IsDelayDiffSolOn F Δ φ q`, `Function.uncurry F` is
continuous, `F · z` is `K`-Lipschitz uniformly in `z`, `‖F y z‖ ≤ M` uniformly, `Q η` has
interval-integrable delayed drift on `[0, T]` for large `η`, `Q η s → φ s` pointwise on `[-Δ, 0]`,
and the integral residual converges uniformly to `0` on `[0, T]` for each `T ≥ 0`, then
`Q η → q` uniformly on `[0, T]` for every `T ≥ 0`. -/
theorem tendstoUniformlyOn_delayIntegral_of_pointwise_history {N : ℕ}
    {F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)} {Δ : ℝ}
    {φ q : ℝ → Fin N → ℝ} {K : ℝ≥0} (hΔ : 0 < Δ)
    (hq : IsDelayDiffSolOn F Δ φ q) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z))
    (hbdd : ∃ M, ∀ y z, ‖F y z‖ ≤ M) (Q : ℕ → ℝ → Fin N → ℝ)
    (hint : ∀ T ≥ 0, ∀ᶠ η in atTop,
      ∀ i, IntervalIntegrable (fun s ↦ F (Q η s) (Q η (s - Δ)) i) volume 0 T)
    (hhist : ∀ s ∈ Icc (-Δ) 0, Tendsto (fun η ↦ Q η s) atTop (𝓝 (φ s)))
    (herr : ∀ T ≥ 0, TendstoUniformlyOn
      (fun η t i ↦ Q η t i - Q η 0 i - ∫ s in 0..t, F (Q η s) (Q η (s - Δ)) i)
      0 atTop (Icc 0 T)) :
    ∀ T ≥ 0, TendstoUniformlyOn Q q atTop (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hbdd
  have hstep : ∀ k : ℕ, TendstoUniformlyOn Q q atTop (Icc 0 ((k : ℝ) * Δ)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self, tendstoUniformlyOn_singleton_iff_tendsto]
      rw [hq.eqOn_history 0 ⟨neg_nonpos.mpr hΔ.le, le_rfl⟩]
      exact hhist 0 ⟨neg_nonpos.mpr hΔ.le, le_rfl⟩
    | succ k ih =>
      let a : ℝ := (k : ℝ) * Δ
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hΔ.le
      have hab : a ≤ b := by
        simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      have ha_lim : Tendsto (fun η ↦ Q η a) atTop (𝓝 (q a)) :=
        ih.tendsto_at ⟨ha, le_rfl⟩
      have hψ_lim : Tendsto (fun η ↦ ∫ s in a..b,
          max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
            (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0) atTop (𝓝 0) := by
        let ψ : ℕ → ℝ → ℝ := fun η s ↦
          max (‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ -
            (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖) 0
        have hconv : Tendsto (fun η ↦ ∫ s in a..b, ψ η s) atTop
            (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (μ := volume) (fun _ ↦ 2 * M) ?_ ?_ ?_ ?_
          · refine (hint b (ha.trans hab)).mono fun η hη_int ↦ ?_
            have hint_ψ := (delayApproxCurve_sub_q_norm_le K hΔ hq hF Q η ha hab hη_int).1
            rw [uIoc_of_le hab]
            exact hint_ψ.1.aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun η ↦ ae_of_all _ fun s _ ↦ ?_
            have h0 : 0 ≤ ψ η s := le_max_right _ 0
            have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (Q η s) (Q η (s - Δ)))
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            refine max_le ?_ (by linarith)
            have h1 : ‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖ ≤ 2 * M := by
              calc ‖F (Q η s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖
                  ≤ ‖F (Q η s) (Q η (s - Δ))‖ + ‖F (q s) (q (s - Δ))‖ := norm_sub_le _ _
                _ ≤ M + M := add_le_add (hM _ _) (hM _ _)
                _ = 2 * M := by ring
            have hkn : 0 ≤ (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖ :=
              mul_nonneg K.coe_nonneg (norm_nonneg _)
            linarith
          · exact intervalIntegrable_const
          · refine ae_of_all _ fun s hs ↦ ?_
            rw [uIoc_of_le hab] at hs
            have hs_Icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
            have hs_del : s - Δ ∈ Icc (-Δ) a := by
              refine ⟨by linarith [ha, hs_Icc.1], ?_⟩
              have hs_b := hs_Icc.2
              simp only [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hs_b ⊢
              linarith
            have hdel_tend : Tendsto (fun η ↦ Q η (s - Δ)) atTop (𝓝 (q (s - Δ))) := by
              by_cases hs0 : s - Δ ≤ 0
              · rw [hq.eqOn_history (s - Δ) ⟨hs_del.1, hs0⟩]
                exact hhist (s - Δ) ⟨hs_del.1, hs0⟩
              · exact ih.tendsto_at ⟨(not_le.mp hs0).le, hs_del.2⟩
            have hF_tend : Tendsto (fun η ↦ ‖F (q s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖)
                atTop (𝓝 0) := by
              have hc : Continuous (fun z ↦ ‖F (q s) z - F (q s) (q (s - Δ))‖) :=
                ((hF.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
              simpa [Function.comp_def] using (hc.tendsto (q (s - Δ))).comp hdel_tend
            have herr_tend : Tendsto (fun η ↦ ‖Q η s - delayApproxCurve F Δ Q η s‖)
                atTop (𝓝 0) := by
              have h0 := (herr b (ha.trans hab)).tendsto_at ⟨ha.trans hs_Icc.1, hs_Icc.2⟩
              have h1 : Tendsto (fun η ↦ ‖Q η s - delayApproxCurve F Δ Q η s‖)
                  atTop (𝓝 ‖(0 : Fin N → ℝ)‖) := by
                refine h0.norm.congr fun η ↦ ?_
                congr 1
                ext i
                simp [delayApproxCurve, sub_sub]
              simpa using h1
            have hupper : Tendsto (fun η ↦ (K : ℝ) * ‖Q η s - delayApproxCurve F Δ Q η s‖ +
                ‖F (q s) (Q η (s - Δ)) - F (q s) (q (s - Δ))‖) atTop (𝓝 0) := by
              simpa using (herr_tend.const_mul (K : ℝ)).add hF_tend
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
              (fun η ↦ le_max_right _ 0) fun η ↦ max_le ?_ (by positivity)
            have h1 : ‖F (Q η s) (Q η (s - Δ)) - F (q s) (Q η (s - Δ))‖ ≤
                (K : ℝ) * ‖delayApproxCurve F Δ Q η s - q s‖ +
                  (K : ℝ) * ‖Q η s - delayApproxCurve F Δ Q η s‖ := by
              calc ‖F (Q η s) (Q η (s - Δ)) - F (q s) (Q η (s - Δ))‖
                  ≤ (K : ℝ) * ‖Q η s - q s‖ := (hLip (Q η (s - Δ))).norm_sub_le (Q η s) (q s)
                _ = (K : ℝ) * ‖(delayApproxCurve F Δ Q η s - q s) +
                      (Q η s - delayApproxCurve F Δ Q η s)‖ := by ring_nf
                _ ≤ (K : ℝ) * (‖delayApproxCurve F Δ Q η s - q s‖ +
                      ‖Q η s - delayApproxCurve F Δ Q η s‖) :=
                    mul_le_mul_of_nonneg_left (norm_add_le _ _) K.coe_nonneg
                _ = _ := by ring
            have h2 := norm_sub_le_norm_sub_add_norm_sub
              (F (Q η s) (Q η (s - Δ))) (F (q s) (Q η (s - Δ))) (F (q s) (q (s - Δ)))
            linarith
        simpa using hconv
      have hab_step : TendstoUniformlyOn Q q atTop (Icc a b) :=
        tendstoUniformlyOn_delayIntegral_step hΔ hq hF Q ha hab
          (hint b (ha.trans hab)) (herr b (ha.trans hab)) ha_lim hψ_lim
      rw [Metric.tendstoUniformlyOn_iff] at ih hab_step ⊢
      intro ε hε
      filter_upwards [ih ε hε, hab_step ε hε] with η hη1 hη2 t ht
      by_cases hta : t ≤ a
      · exact hη1 t ⟨ht.1, hta⟩
      · exact hη2 t ⟨(not_le.mp hta).le, ht.2⟩
  intro T hT
  obtain ⟨k, hk⟩ := exists_nat_gt (T / Δ)
  have hTk : T ≤ (k : ℝ) * Δ := ((div_lt_iff₀ hΔ).mp hk).le
  exact (hstep k).mono (Icc_subset_Icc_right hTk)

end PerturbationConvergence

/-! ### 5. Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Concrete global solution witness: `Real.exp` satisfies `ODE.IsDelayDiffSolOn` for the
linear delayed equation `q'(t) = Real.exp 1 * q(t - 1)` with `Δ = 1` and initial history
`Real.exp`. -/
theorem isDelayDiffSolOn_exp :
    IsDelayDiffSolOn (fun (_ z : ℝ) ↦ Real.exp 1 * z) 1 Real.exp Real.exp := by
  refine ⟨fun _ _ ↦ rfl, Real.continuous_exp.continuousOn, fun t _ ↦ ?_⟩
  have hderiv : HasDerivAt Real.exp (Real.exp 1 * Real.exp (t - 1)) t := by
    have heq : Real.exp 1 * Real.exp (t - 1) = Real.exp t := by
      rw [← Real.exp_add]
      ring_nf
    rw [heq]
    exact Real.hasDerivAt_exp t
  exact hderiv.hasDerivWithinAt

/-- Concrete nonnegativity witness on `Fin 2 → ℝ`: for a cooperative delayed linear system
`F y z i = -y i + z (1 - i)` with `Δ = 1` and nonnegative history `φ`, any solution `q`
remains componentwise nonnegative on `[-1, ∞)`. -/
theorem isDelayDiffSolOn_nonneg_cooperative_witness
    {φ q : ℝ → Fin 2 → ℝ}
    (hq : IsDelayDiffSolOn (fun (y z : Fin 2 → ℝ) i ↦ -y i + z (1 - i)) 1 φ q)
    (hφ : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ i, 0 ≤ φ s i) :
    ∀ t ∈ Ici (-1 : ℝ), ∀ i, 0 ≤ q t i := by
  refine isDelayDiffSolOn_nonneg zero_lt_one hq hφ fun y z i hy hz ↦ ?_
  linarith [hz (1 - i)]

/-- Concrete perturbation convergence witness: constant history perturbation `Q η s = φ s + c η`
with `c η → 0` and exact delayed integration converges uniformly on every `[-1, T]` (`T ≥ 0`) to
the unique solution `q` of `q'(t) = -q(t - 1)`. -/
theorem tendstoUniformlyOn_delayIntegral_const_perturbation_witness
    {φ q : ℝ → Fin 1 → ℝ} (hq : IsDelayDiffSolOn (fun (_ z : Fin 1 → ℝ) ↦ -z) 1 φ q)
    (c : ℕ → Fin 1 → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (Q : ℕ → ℝ → Fin 1 → ℝ)
    (hQ_hist : ∀ η, ∀ s ∈ Icc (-1 : ℝ) 0, Q η s = φ s + c η)
    (hQ_int : ∀ η, ∀ t ≥ 0, ∀ i,
      Q η t i = Q η 0 i + ∫ s in 0..t, (-Q η (s - 1)) i)
    (hint : ∀ T ≥ 0, ∀ᶠ η in atTop,
      ∀ i, IntervalIntegrable (fun s ↦ (-Q η (s - 1)) i) volume 0 T) :
    ∀ T ≥ 0, TendstoUniformlyOn Q q atTop (Icc (-1) T) := by
  refine tendstoUniformlyOn_delayIntegral_of_uniform_history (K := 0) zero_lt_one hq
    continuous_snd.neg (fun z ↦ (LipschitzWith.const _).weaken le_rfl) Q hint ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine (Metric.tendsto_nhds.mp hc ε hε).mono fun η hη s hs ↦ ?_
    rw [hQ_hist η s hs, dist_comm, dist_eq_norm, add_sub_cancel_left]
    simpa [dist_zero_right] using hη
  · intro T _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.Eventually.of_forall fun η t ht ↦ ?_
    simpa [Pi.zero_apply, dist_zero_left, hQ_int η t ht.1] using hε

end Witnesses

end ODE

end
