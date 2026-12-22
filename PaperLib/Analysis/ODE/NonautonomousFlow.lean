module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Nonautonomous Globally Lipschitz Flows and Smooth Dependence

This module develops (under standard Lean axioms) theory for nonautonomous globally Lipschitz
ordinary differential
equations `γ'(s) = F s (γ s)`, `γ t₀ = x₀`, on real Banach spaces `E`, together with Grönwall
stability, support trapping, global-in-time gluing, higher-order smooth dependence on initial data,
derivative growth bounds, and differentiation with respect to initial time.

## Main declarations

- `ODE.nonautFlow`, `ODE.nonautFlow_def`, `ODE.nonautFlow_init`, `ODE.continuousOn_nonautFlow`,
  `ODE.nonautFlow_eq_integral`, `ODE.hasDerivWithinAt_nonautFlow`, `ODE.hasDerivAt_nonautFlow`,
  `ODE.eq_nonautFlow_of_hasDerivAt`, `ODE.eq_nonautFlow_of_hasDerivWithinAt`: canonical solution
  curve on `[a, b]` of `γ' = F s (γ s)` with `γ t₀ = x₀`, constructed via a Bielecki-weighted
  Picard contraction on `C(Icc a b, E)`, with integral characterization, differentiability, and
  Grönwall uniqueness.
- `ODE.nonautFlow_comp`, `ODE.nonautFlow_inv`, `ODE.dist_nonautFlow_le`,
  `ODE.dist_nonautFlow_self_le`, `ODE.exp_neg_mul_norm_sub_le_nonautFlow`: flow cocycle and
  inverse laws, perturbed-field Grönwall comparison, and two-sided exponential bi-Lipschitz bounds.
- `ODE.nonautFlow_eq_const_of_notMem`, `ODE.nonautFlow_mem_of_mem`,
  `ODE.nonautFlow_mem_union_singleton`: support trapping for spatially vanishing fields.
- `ODE.nonautFlowGlobal`, `ODE.nonautFlowGlobal_def`, `ODE.nonautFlowGlobal_init`,
  `ODE.nonautFlowGlobal_eq_nonautFlow`, `ODE.hasDerivAt_nonautFlowGlobal`,
  `ODE.eq_nonautFlowGlobal_of_hasDerivAt`: global-in-time solution on `ℝ` glued from
  compact-interval flows.
- `ODE.contDiff_nonautFlow_path`, `ODE.contDiff_nonautFlow`, `ODE.contDiff_infty_nonautFlow`:
  `C^(n+1)` and `C^∞` smooth dependence on initial state via the Banach-space implicit function
  theorem on `C(Icc a b, E)`.
- `ODE.norm_fderiv_nonautFlow_le`, `ODE.norm_iteratedFDeriv_nonautFlow_le`: first-order and
  higher-order exponential Grönwall bounds on spatial derivatives of the flow.
- `ODE.hasDerivWithinAt_nonautFlow_initTime`: backward Kolmogorov / transport derivative identity
  with respect to initial time `t₀`.

## References

* Xiongping Dai, *Time-preserving structural stability of hyperbolic differential dynamics with
  noncompact phase spaces*, arXiv:0805.2679 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Existence, Uniqueness, Cocycle Laws, and Grönwall Stability on `[a, b]` -/

section NonautFlowPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral bound for the Bielecki exponential weight `exp (2 * k * |s - t₀|)` in both time
directions from `t₀`. -/
private lemma norm_intervalIntegral_le_bielecki {g : ℝ → E} {k M t₀ t : ℝ} (hk : 0 < k)
    (hM : 0 ≤ M)
    (hg_bound : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ M * Real.exp (2 * k * |s - t₀|)) :
    ‖∫ s in t₀..t, g s‖ ≤ M / (2 * k) * Real.exp (2 * k * |t - t₀|) := by
  have h2k : 0 < 2 * k := by positivity
  have hnn : 0 ≤ M / (2 * k) := by positivity
  rcases le_total t₀ t with ht | ht
  · have hstep : ‖∫ s in t₀..t, g s‖ ≤ ∫ s in t₀..t, M * Real.exp (2 * k * (s - t₀)) :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun s hs ↦ by
          simpa [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] using
            hg_bound s (by rw [uIcc_of_le ht]; exact ⟨hs.1.le, hs.2⟩))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ M / (2 * k) * Real.exp (2 * k * (r - t₀)))
      (f' := fun s ↦ M * Real.exp (2 * k * (s - t₀)))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ 2 * k * (r - t₀)) (2 * k) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (2 * k)
        convert (h1.exp).const_mul (M / (2 * k)) using 1; field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (a := t₀) (b := t)
    rw [heval, sub_self, mul_zero, Real.exp_zero, mul_one] at hstep
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hstep : ‖∫ s in t..t₀, g s‖ ≤ ∫ s in t..t₀, M * Real.exp (2 * k * (t₀ - s)) :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun s hs ↦ by
          have habs : |s - t₀| = t₀ - s := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          simpa [habs] using hg_bound s (by rw [uIcc_of_ge ht]; exact ⟨hs.1.le, hs.2⟩))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ -(M / (2 * k) * Real.exp (2 * k * (t₀ - r))))
      (f' := fun s ↦ M * Real.exp (2 * k * (t₀ - s)))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ 2 * k * (t₀ - r)) (-(2 * k)) s := by
          simpa using ((hasDerivAt_const s t₀).sub (hasDerivAt_id s)).const_mul (2 * k)
        convert ((h1.exp).const_mul (M / (2 * k))).neg using 1; field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (a := t) (b := t₀)
    rw [heval, sub_self, mul_zero, Real.exp_zero, mul_one] at hstep
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)]; linarith

/-- Bielecki-weighted curve `γ_u(t) = x₀ + exp (2 * k * |t - t₀|) • u(t)` on `[a, b]`. -/
private noncomputable def bieleckiCurve {a b : ℝ} (hab : a ≤ b) (k t₀ : ℝ) (x₀ : E)
    (u : C(Icc a b, E)) (t : ℝ) : E :=
  x₀ + Real.exp (2 * k * |t - t₀|) • u (projIcc a b hab t)

private lemma continuous_bieleckiCurve {a b : ℝ} (hab : a ≤ b) (k t₀ : ℝ) (x₀ : E)
    (u : C(Icc a b, E)) : Continuous (bieleckiCurve hab k t₀ x₀ u) := by
  have h1 : Continuous fun t : ℝ ↦ u (projIcc a b hab t) := u.continuous.comp continuous_projIcc
  unfold bieleckiCurve; fun_prop

/-- The Bielecki-weighted Picard operator on `C(Icc a b, E)`. -/
private noncomputable def bieleckiPicard {F : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) (k t₀ : ℝ) (x₀ : E)
    (u : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t ↦ Real.exp (-(2 * k * |(t : ℝ) - t₀|)) •
      ∫ s in t₀..(t : ℝ), F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u s), by
    have hcomp : Continuous fun s : ℝ ↦
        F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u s) :=
      hF_cont.comp_continuous
        ((continuous_subtypeVal.comp (continuous_projIcc (h := hab))).prodMk
          (continuous_bieleckiCurve hab k t₀ x₀ u)) fun s ↦ ⟨(projIcc a b hab s).property,
              mem_univ _⟩
    have hw : Continuous fun r : ℝ ↦ Real.exp (-(2 * k * |r - t₀|)) := by fun_prop
    exact (hw.smul (intervalIntegral.continuous_primitive (fun c d ↦ hcomp.intervalIntegrable c d)
      t₀)).comp continuous_subtypeVal⟩

private lemma contractingWith_bieleckiPicard {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ContractingWith (1 / 2 : ℝ≥0)
      (bieleckiPicard (ht₀.1.trans ht₀.2) hF_cont (max K 0 + 1) t₀ x₀) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set k : ℝ := max K 0 + 1
  have hk : 0 < k := by positivity
  have hKk : K ≤ k := (le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ContinuousMap.dist_le (by positivity)]
  intro t
  rw [dist_eq_norm]
  have hcont (u : C(Icc a b, E)) : Continuous fun s : ℝ ↦
      F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u s) :=
    hF_cont.comp_continuous
      ((continuous_subtypeVal.comp (continuous_projIcc (h := hab))).prodMk
        (continuous_bieleckiCurve hab k t₀ x₀ u)) fun s ↦ ⟨(projIcc a b hab s).property, mem_univ _⟩
  change ‖Real.exp (-(2 * k * |(t : ℝ) - t₀|)) •
      (∫ s in t₀..(t : ℝ), F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u₁ s)) -
    Real.exp (-(2 * k * |(t : ℝ) - t₀|)) •
      (∫ s in t₀..(t : ℝ), F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u₂ s))‖ ≤ _
  rw [← smul_sub, ← intervalIntegral.integral_sub ((hcont u₁).intervalIntegrable _ _)
    ((hcont u₂).intervalIntegrable _ _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : ∀ s ∈ uIcc t₀ (t : ℝ),
      ‖F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u₁ s) -
        F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u₂ s)‖ ≤
      (k * dist u₁ u₂) * Real.exp (2 * k * |s - t₀|) := fun s _ ↦ by
    have hdiff : bieleckiCurve hab k t₀ x₀ u₁ s - bieleckiCurve hab k t₀ x₀ u₂ s =
        Real.exp (2 * k * |s - t₀|) • (u₁ (projIcc a b hab s) - u₂ (projIcc a b hab s)) := by
      simp [bieleckiCurve, smul_sub]
    calc _ ≤ K * ‖bieleckiCurve hab k t₀ x₀ u₁ s - bieleckiCurve hab k t₀ x₀ u₂ s‖ :=
            hF_lip _ (projIcc a b hab s).property _ _
      _ ≤ k * ‖bieleckiCurve hab k t₀ x₀ u₁ s - bieleckiCurve hab k t₀ x₀ u₂ s‖ :=
            mul_le_mul_of_nonneg_right hKk (norm_nonneg _)
      _ = k * (Real.exp (2 * k * |s - t₀|) *
            dist (u₁ (projIcc a b hab s)) (u₂ (projIcc a b hab s))) := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, dist_eq_norm]
      _ ≤ k * (Real.exp (2 * k * |s - t₀|) * dist u₁ u₂) := by
            gcongr; exact ContinuousMap.dist_apply_le_dist _
      _ = (k * dist u₁ u₂) * Real.exp (2 * k * |s - t₀|) := by ring
  have hint := norm_intervalIntegral_le_bielecki hk (mul_nonneg hk.le dist_nonneg) hbound
  refine (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans_eq ?_
  have hexp : Real.exp (-(2 * k * |(t : ℝ) - t₀|)) * Real.exp (2 * k * |(t : ℝ) - t₀|) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hk0 : k ≠ 0 := hk.ne'
  calc Real.exp (-(2 * k * |(t : ℝ) - t₀|)) *
        ((k * dist u₁ u₂) / (2 * k) * Real.exp (2 * k * |(t : ℝ) - t₀|))
    _ = (Real.exp (-(2 * k * |(t : ℝ) - t₀|)) * Real.exp (2 * k * |(t : ℝ) - t₀|)) *
        ((k * dist u₁ u₂) / (2 * k)) := by ring
    _ = 1 / 2 * dist u₁ u₂ := by rw [hexp, one_mul]; field_simp

private lemma exists_picard_sol_on_Icc [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, F s (γ s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set k : ℝ := max K 0 + 1
  have hC := contractingWith_bieleckiPicard ht₀ hF_cont hF_lip x₀
  set u := hC.fixedPoint (bieleckiPicard hab hF_cont k t₀ x₀)
  refine ⟨bieleckiCurve hab k t₀ x₀ u, (continuous_bieleckiCurve hab k t₀ x₀ u).continuousOn,
    fun t ht ↦ ?_⟩
  have hpt : Real.exp (-(2 * k * |t - t₀|)) •
      ∫ s in t₀..t, F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u s) = u ⟨t, ht⟩ :=
    congrArg (fun w : C(Icc a b, E) ↦ w ⟨t, ht⟩) hC.fixedPoint_isFixedPt
  have hcongr : ∫ s in t₀..t, F (projIcc a b hab s) (bieleckiCurve hab k t₀ x₀ u s) =
      ∫ s in t₀..t, F s (bieleckiCurve hab k t₀ x₀ u s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ ht hs)]
  rw [bieleckiCurve, projIcc_of_mem hab ht, ← hpt, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, hcongr]

/-- **Canonical nonautonomous ODE flow on `[a, b]`**: for a vector field `F : ℝ → E → E`,
interval endpoints `a b : ℝ`, initial time `t₀ : ℝ`, and initial state `x₀ : E`,
`ODE.nonautFlow F a b t₀ x₀` is the unique continuous solution on `[a, b]` of the Picard integral
equation `γ(t) = x₀ + ∫ s in t₀..t, F s (γ s)` when one exists, and defaults to `fun _ ↦ x₀`
otherwise. -/
noncomputable def nonautFlow (F : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) : ℝ → E :=
  @dite _ (∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, F s (γ s))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ x₀)

/-- Defining equality for `ODE.nonautFlow`. -/
theorem nonautFlow_def (F : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) :
    nonautFlow F a b t₀ x₀ =
      @dite _ (∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
          ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, F s (γ s))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ x₀) := rfl

/-- `ODE.nonautFlow` always satisfies the initial condition at `t₀ ∈ [a, b]`. -/
@[simp, grind =]
theorem nonautFlow_init (F : ℝ → E → E) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    nonautFlow F a b t₀ x₀ t₀ = x₀ := by
  rw [nonautFlow_def]
  by_cases h : ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, F s (γ s)
  · rw [dite_eq_left h]
    have hspec := (Classical.choose_spec h).2 t₀ ht₀
    simpa only [intervalIntegral.integral_same, add_zero] using hspec
  · rw [dite_eq_right h]

/-- Continuity of `ODE.nonautFlow F a b t₀ x₀` on `[a, b]`. -/
theorem continuousOn_nonautFlow [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ContinuousOn (nonautFlow F a b t₀ x₀) (Icc a b) := by
  have hex := exists_picard_sol_on_Icc ht₀ hF_cont hF_lip x₀
  rw [nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Picard integral equation for `ODE.nonautFlow F a b t₀ x₀` on `[a, b]`. -/
theorem nonautFlow_eq_integral [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    nonautFlow F a b t₀ x₀ t = x₀ + ∫ s in t₀..t, F s (nonautFlow F a b t₀ x₀ s) := by
  have hex := exists_picard_sol_on_Icc ht₀ hF_cont hF_lip x₀
  rw [nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2 t ht

/-- Within-interval derivative of `ODE.nonautFlow F a b t₀ x₀` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_nonautFlow [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (nonautFlow F a b t₀ x₀) (F t (nonautFlow F a b t₀ x₀ t)) (Icc a b) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hcomp : ContinuousOn (fun s ↦ F s (nonautFlow F a b t₀ x₀ s)) (Icc a b) :=
    hF_cont.comp (continuousOn_id.prodMk (continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀))
      fun s hs ↦ ⟨hs, mem_univ _⟩
  let g : ℝ → E := fun s ↦ F (projIcc a b hab s) (nonautFlow F a b t₀ x₀ (projIcc a b hab s))
  have hg_cont : Continuous g :=
    hcomp.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).property
  have hprim : HasDerivAt (fun r ↦ x₀ + ∫ s in t₀..r, g s) (F t (nonautFlow F a b t₀ x₀ t)) t := by
    simpa only [g, projIcc_of_mem hab ht] using
      (hg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x₀
  have hEq : ∀ r ∈ Icc a b, nonautFlow F a b t₀ x₀ r = x₀ + ∫ s in t₀..r, g s := fun r hr ↦ by
    rw [nonautFlow_eq_integral ht₀ hF_cont hF_lip x₀ hr]
    exact congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc ht₀ hr hs)])
  exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)

/-- Interior derivative of `ODE.nonautFlow F a b t₀ x₀` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_nonautFlow [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (nonautFlow F a b t₀ x₀) (F t (nonautFlow F a b t₀ x₀ t)) t :=
  (hasDerivWithinAt_nonautFlow ht₀ hF_cont hF_lip x₀ (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- **Grönwall uniqueness**: any curve continuous on `[a, b]` with `γ t₀ = x₀` solving
`γ'(t) = F t (γ t)` at interior points `(a, b)` coincides with `ODE.nonautFlow F a b t₀ x₀`. -/
theorem eq_nonautFlow_of_hasDerivAt [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) {x₀ : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ t₀ = x₀)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (F t (γ t)) t) :
    EqOn γ (nonautFlow F a b t₀ x₀) (Icc a b) := fun t ht ↦ by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ γ s - nonautFlow F a b t₀ x₀ s)
    (f' := fun s ↦ F s (γ s) - F s (nonautFlow F a b t₀ x₀ s)) (δ := 0) (K := K) (ε := 0) ht₀
    (hγ_cont.sub (continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀))
    (fun s hs ↦ (hγ_deriv s hs).sub (hasDerivAt_nonautFlow ht₀ hF_cont hF_lip x₀ hs))
    (by simp [hγ_init, nonautFlow_init F ht₀])
    (fun s hs ↦ by simpa only [add_zero] using hF_lip s (Ioo_subset_Icc_self hs) _ _) t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Grönwall uniqueness from within-interval derivatives** on `[a, b]`. -/
theorem eq_nonautFlow_of_hasDerivWithinAt [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) {x₀ : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ t₀ = x₀)
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (F t (γ t)) (Icc a b) t) :
    EqOn γ (nonautFlow F a b t₀ x₀) (Icc a b) :=
  eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip hγ_cont hγ_init fun t ht ↦
    (hγ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Flow cocycle (groupoid) law**: restarting `ODE.nonautFlow` from time `s ∈ [a, b]` at
`nonautFlow F a b t₀ x₀ s` reproduces `nonautFlow F a b t₀ x₀` on `[a, b]`. -/
theorem nonautFlow_comp [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ s t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    nonautFlow F a b s (nonautFlow F a b t₀ x₀ s) t = nonautFlow F a b t₀ x₀ t :=
  (eq_nonautFlow_of_hasDerivAt hs hF_cont hF_lip
    (continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀) rfl
    (fun _ hτ ↦ hasDerivAt_nonautFlow ht₀ hF_cont hF_lip x₀ hτ) ht).symm

/-- **Inverse flow law**: flowing from `t₀` to `s` and then back from `s` to `t₀` recovers `x₀`. -/
theorem nonautFlow_inv [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ s : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    nonautFlow F a b s (nonautFlow F a b t₀ x₀ s) t₀ = x₀ := by
  rw [nonautFlow_comp ht₀ hs ht₀ hF_cont hF_lip x₀, nonautFlow_init F ht₀ x₀]

/-- **Two-field Grönwall stability**: distance between flows of two globally Lipschitz fields `F₁`
and `F₂` starting from `x₀` and `y₀` at `t₀ ∈ [a, b]`. -/
theorem dist_nonautFlow_le [CompleteSpace E] {F₁ F₂ : ℝ → E → E} {a b K₁ K₂ ε t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF₁_cont : ContinuousOn (uncurry F₁) (Icc a b ×ˢ univ))
    (hF₁_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F₁ τ x - F₁ τ y‖ ≤ K₁ * ‖x - y‖)
    (hF₂_cont : ContinuousOn (uncurry F₂) (Icc a b ×ˢ univ))
    (hF₂_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F₂ τ x - F₂ τ y‖ ≤ K₂ * ‖x - y‖)
    (hpert : ∀ τ ∈ Icc a b, ∀ x, ‖F₁ τ x - F₂ τ x‖ ≤ ε) (x₀ y₀ : E) :
    dist (nonautFlow F₁ a b t₀ x₀ t) (nonautFlow F₂ a b t₀ y₀ t) ≤
      gronwallBound (dist x₀ y₀) K₁ ε |t - t₀| := by
  rw [dist_eq_norm]
  refine TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ nonautFlow F₁ a b t₀ x₀ s - nonautFlow F₂ a b t₀ y₀ s)
    (f' := fun s ↦ F₁ s (nonautFlow F₁ a b t₀ x₀ s) - F₂ s (nonautFlow F₂ a b t₀ y₀ s)) ht₀
    ((continuousOn_nonautFlow ht₀ hF₁_cont hF₁_lip x₀).sub
      (continuousOn_nonautFlow ht₀ hF₂_cont hF₂_lip y₀))
    (fun s hs ↦ (hasDerivAt_nonautFlow ht₀ hF₁_cont hF₁_lip x₀ hs).sub
      (hasDerivAt_nonautFlow ht₀ hF₂_cont hF₂_lip y₀ hs))
    (by simp [nonautFlow_init F₁ ht₀, nonautFlow_init F₂ ht₀, dist_eq_norm]) (fun s hs ↦ ?_) t ht
  rw [← sub_add_sub_cancel _ (F₁ s (nonautFlow F₂ a b t₀ y₀ s))]
  exact (norm_add_le _ _).trans
    (add_le_add (hF₁_lip s (Ioo_subset_Icc_self hs) _ _) (hpert s (Ioo_subset_Icc_self hs) _))

/-- **Exponential Lipschitz upper bound** for `ODE.nonautFlow` with respect to initial state. -/
theorem dist_nonautFlow_self_le [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x₀ y₀ : E) :
    dist (nonautFlow F a b t₀ x₀ t) (nonautFlow F a b t₀ y₀ t) ≤
      dist x₀ y₀ * Real.exp (K * |t - t₀|) := by
  simpa only [gronwallBound_ε0] using
    dist_nonautFlow_le (ε := 0) ht₀ ht hF_cont hF_lip hF_cont hF_lip
      (fun _ _ _ ↦ by simp) x₀ y₀

/-- **Exponential bi-Lipschitz lower bound** for `ODE.nonautFlow` with respect to initial state. -/
theorem exp_neg_mul_norm_sub_le_nonautFlow [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x y : E) :
    Real.exp (-K * |t - t₀|) * ‖x - y‖ ≤
      ‖nonautFlow F a b t₀ x t - nonautFlow F a b t₀ y t‖ := by
  have hback := dist_nonautFlow_self_le ht ht₀ hF_cont hF_lip
    (nonautFlow F a b t₀ x t) (nonautFlow F a b t₀ y t)
  rw [nonautFlow_inv ht₀ ht hF_cont hF_lip x, nonautFlow_inv ht₀ ht hF_cont hF_lip y,
    dist_eq_norm, dist_eq_norm, abs_sub_comm] at hback
  refine (mul_le_mul_of_nonneg_left hback (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_comm (Real.exp (-K * |t - t₀|)), mul_assoc, ← Real.exp_add]
  ring_nf; simp

/-- **Support trapping (exterior fixity)**: if `F` vanishes outside a set `S` on `[a, b]`, then
any trajectory starting outside `S` remains constant at `x₀`. -/
theorem nonautFlow_eq_const_of_notMem [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    {S : Set E} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hsupp : ∀ τ ∈ Icc a b, ∀ x, x ∉ S → F τ x = 0) {x₀ : E} (hx₀ : x₀ ∉ S) :
    nonautFlow F a b t₀ x₀ t = x₀ :=
  (eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip (γ := fun _ ↦ x₀) continuousOn_const rfl
    (fun τ hτ ↦ by
      rw [hsupp τ (Ioo_subset_Icc_self hτ) x₀ hx₀]; exact hasDerivAt_const τ x₀) ht).symm

/-- **Support trapping (interior invariance)**: if `F` vanishes outside `S` on `[a, b]`, then any
trajectory starting in `S` remains in `S` for all `t ∈ [a, b]`. -/
theorem nonautFlow_mem_of_mem [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    {S : Set E} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hsupp : ∀ τ ∈ Icc a b, ∀ x, x ∉ S → F τ x = 0) {x₀ : E} (hx₀ : x₀ ∈ S) :
    nonautFlow F a b t₀ x₀ t ∈ S := by
  by_contra hnot
  have hback := nonautFlow_eq_const_of_notMem ht ht₀ hF_cont hF_lip hsupp hnot
  rw [nonautFlow_inv ht₀ ht hF_cont hF_lip x₀] at hback
  exact hnot (hback ▸ hx₀)

/-- **Support trapping (combined)**: every trajectory starting at `x₀` remains inside `S ∪ {x₀}`. -/
theorem nonautFlow_mem_union_singleton [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    {S : Set E} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hsupp : ∀ τ ∈ Icc a b, ∀ x, x ∉ S → F τ x = 0) (x₀ : E) :
    nonautFlow F a b t₀ x₀ t ∈ S ∪ {x₀} := by
  by_cases hx₀ : x₀ ∈ S
  · exact Or.inl (nonautFlow_mem_of_mem ht₀ ht hF_cont hF_lip hsupp hx₀)
  · exact Or.inr (nonautFlow_eq_const_of_notMem ht₀ ht hF_cont hF_lip hsupp hx₀)

/-- **Global-in-time nonautonomous ODE flow on `ℝ`**, defined via `ODE.nonautFlow` on
`[min t₀ t, max t₀ t]`. -/
noncomputable def nonautFlowGlobal (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  nonautFlow F (min t₀ t) (max t₀ t) t₀ x₀ t

/-- Defining equality for `ODE.nonautFlowGlobal`. -/
theorem nonautFlowGlobal_def (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlowGlobal F t₀ x₀ t = nonautFlow F (min t₀ t) (max t₀ t) t₀ x₀ t := rfl

/-- Initial condition for `ODE.nonautFlowGlobal`. -/
@[simp, grind =]
theorem nonautFlowGlobal_init (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) :
    nonautFlowGlobal F t₀ x₀ t₀ = x₀ :=
  nonautFlow_init F ⟨min_le_left _ _, le_max_left _ _⟩ x₀

/-- Agreement of `ODE.nonautFlowGlobal` with `ODE.nonautFlow` on `[a, b]` containing `t₀, t`. -/
theorem nonautFlowGlobal_eq_nonautFlow [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    nonautFlowGlobal F t₀ x₀ t = nonautFlow F a b t₀ x₀ t := by
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc a b := fun s hs ↦
    ⟨(le_min ht₀.1 ht.1).trans hs.1, hs.2.trans (max_le ht₀.2 ht.2)⟩
  exact (eq_nonautFlow_of_hasDerivAt (a := min t₀ t) (b := max t₀ t)
    ⟨min_le_left _ _, le_max_left _ _⟩ (hF_cont.mono (prod_mono_left hsub))
    (fun τ hτ ↦ hF_lip τ (hsub hτ)) ((continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀).mono hsub)
    (nonautFlow_init F ht₀ x₀)
    (fun τ hτ ↦ (hasDerivWithinAt_nonautFlow ht₀ hF_cont hF_lip x₀
      (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2) (Ioo_subset_Icc_self.trans hsub)))
    ⟨min_le_right _ _, le_max_right _ _⟩).symm

/-- Global derivative of `ODE.nonautFlowGlobal` on `ℝ`. -/
theorem hasDerivAt_nonautFlowGlobal [CompleteSpace E] {F : ℝ → E → E} {K : ℝ}
    (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ τ : ℝ, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (nonautFlowGlobal F t₀ x₀) (F t (nonautFlowGlobal F t₀ x₀ t)) t := by
  let a := min t₀ t - 1; let b := max t₀ t + 1
  have ht₀ : t₀ ∈ Icc a b := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  rw [nonautFlowGlobal_eq_nonautFlow ht₀ (Ioo_subset_Icc_self ht) hF_cont.continuousOn
    (fun τ _ ↦ hF_lip τ) x₀]
  refine (hasDerivAt_nonautFlow ht₀ hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀
    ht).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact nonautFlowGlobal_eq_nonautFlow ht₀ hs hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) x₀

/-- Global uniqueness on `ℝ` for `ODE.nonautFlowGlobal`. -/
theorem eq_nonautFlowGlobal_of_hasDerivAt [CompleteSpace E] {F : ℝ → E → E} {K : ℝ}
    (hF_cont : Continuous (uncurry F))
    (hF_lip : ∀ τ : ℝ, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) {t₀ : ℝ} {x₀ : E} {γ : ℝ → E}
    (hγ_init : γ t₀ = x₀) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F t (γ t)) t) (t : ℝ) :
    γ t = nonautFlowGlobal F t₀ x₀ t :=
  eq_nonautFlow_of_hasDerivAt ⟨min_le_left _ _, le_max_left _ _⟩ hF_cont.continuousOn
    (fun τ _ ↦ hF_lip τ) (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) hγ_init
    (fun s _ ↦ hγ_deriv s) ⟨min_le_right _ _, le_max_right _ _⟩

end NonautFlowPicard

/-! ### 2. Smooth Dependence on Initial State, Derivative Bounds, and Initial-Time Derivative -/

section SmoothDependence

universe u

/-- Volterra integral operator anchored at `t₀ ∈ [a, b]` on `C(Icc a b, E)`. -/
private noncomputable def volterraOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  let hab : a ≤ b := ht₀.1.trans ht₀.2
  ContinuousMap.intervalIntegralOperator a b hab -
    (ContinuousLinearMap.const ℝ (Icc a b)).comp
      ((ContinuousMap.evalCLM (R := ℝ) (⟨t₀, ht₀⟩ : Icc a b)).comp
        (ContinuousMap.intervalIntegralOperator a b hab))

private lemma volterraOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (f : C(Icc a b, E)) (t : Icc a b) :
    volterraOp ht₀ f t = ∫ s in t₀..(t : ℝ), f (projIcc a b (ht₀.1.trans ht₀.2) s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hc : Continuous fun s : ℝ ↦ f (projIcc a b hab s) :=
    f.continuous.comp (continuous_projIcc (h := hab))
  simp only [volterraOp, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.const_apply_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.intervalIntegralOperator_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a t₀) (hc.intervalIntegrable t₀ t), add_sub_cancel_left]

/-- Nonautonomous Nemytskii (superposition) operator `γ ↦ (t ↦ G t (γ t))` on `C(K, E)`. -/
private noncomputable def nemytskii {K : Type*} [TopologicalSpace K]
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : K → E → F) (hG : Continuous (uncurry G)) (γ : C(K, E)) : C(K, F) :=
  ⟨fun t ↦ G t (γ t), hG.comp (continuous_id.prodMk γ.continuous)⟩

private lemma continuous_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : K → E → F) (hG : Continuous (uncurry G)) :
    Continuous (nemytskii G hG) := by
  rw [continuous_iff_continuousAt]
  intro γ
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (uncurry G)
      (fun _ _ ↦ hG.continuousAt) (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)
  have hpair : dist (t, γ t) (t, h t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hlt : dist (G t (γ t)) (G t (h t)) < ε / 2 := hd hpair (mem_range_self t)
  rw [dist_comm, dist_eq_norm] at hlt
  exact hlt.le

private lemma hasFDerivAt_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_diff : ∀ t, Differentiable ℝ (G t))
    (hG_fderiv : Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2)) (γ : C(K, E)) :
    HasFDerivAt (nemytskii G hG_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t),
          hG_fderiv.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let Df : K × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ _ ↦ hG_fderiv.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hpair : dist (t, γ t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hseg
    have hlt : dist (Df (t, γ t)) (Df (t, z)) < c := hd hpair (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  simp only [sub_apply, nemytskii, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hG_diff t z)) hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma continuous_fderiv_of_iter1 {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : K → E → F} (h1 : Continuous fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) :
    Continuous fun p : K × E ↦ fderiv ℝ (G p.1) p.2 := by
  have hfun : (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ E F) ∘
        (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1

private lemma contDiff_nemytskii_nat {K : Type*} [MetricSpace K] [CompactSpace K]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ m (G t))
    (hG_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ m (nemytskii G hG_cont) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_nemytskii G hG_cont)
  | succ m ih =>
    have hG_fderiv_cont := continuous_fderiv_of_iter1 (hG_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hG'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (G p.1) p.2) := by
        ext p; simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hG_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskii (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont γ),
      (ContinuousLinearMap.contDiff _).comp (ih (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont
        (fun t ↦ (hG_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hG'_iter),
      fun γ ↦ hasFDerivAt_nemytskii G hG_cont
        (fun t ↦ (hG_smooth t).differentiable (by simp)) hG_fderiv_cont γ⟩

private lemma contDiff_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ (n : ℕ∞ω) (G t))
    (hG_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n →
      Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ (n : ℕ∞ω) (nemytskii G hG_cont) := by
  induction n using ENat.recTopCoe with
  | top =>
    exact contDiff_infty.mpr fun m ↦ contDiff_nemytskii_nat m G hG_cont
      (fun t ↦ (hG_smooth t).of_le (by simp)) (fun k _ ↦ hG_iter k le_top)
  | coe m =>
    exact contDiff_nemytskii_nat m G hG_cont hG_smooth (fun k hk ↦ hG_iter k (by exact_mod_cast hk))

private lemma continuousOn_uncurry_of_iteratedFDeriv_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F} {s : Set ℝ}
    (h0 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) (s ×ˢ univ)) :
    ContinuousOn (uncurry G) (s ×ˢ univ) := by
  have hfun : uncurry G = (continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) := by
    ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h0

/-- Invertibility of the linearized Volterra operator `id - volterraOp ht₀ ∘L applyCLM A` on
`C(Icc a b, E)`. -/
private lemma isInvertible_sub_volterraOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (A : C(Icc a b, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (volterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap A)).IsInvertible := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set L : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
    ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (volterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap A)
  have hL_apply (h : C(Icc a b, E)) (t : Icc a b) :
      L h t = h t - ∫ s in t₀..(t : ℝ), A (projIcc a b hab s) (h (projIcc a b hab s)) := by
    change (ContinuousLinearMap.id ℝ C(Icc a b, E) h -
      volterraOp ht₀ (ContinuousMap.applyContinuousLinearMap A h)) t = _
    simp only [sub_apply, ContinuousLinearMap.id_apply, volterraOp_apply,
      ContinuousMap.applyContinuousLinearMap_apply]
  have hinj : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro h hh
    have heq (t : Icc a b) : h t = ∫ s in t₀..(t : ℝ),
        A (projIcc a b hab s) (h (projIcc a b hab s)) :=
      sub_eq_zero.mp ((hL_apply h t).symm.trans (congrArg (fun w : C(Icc a b, E) ↦ w t) hh))
    let H : ℝ → E := fun r ↦ h (projIcc a b hab r)
    have hH_cont : Continuous H := h.continuous.comp (continuous_projIcc (h := hab))
    have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H (A (projIcc a b hab r) (H r)) r := fun r hr ↦ by
      have hgc : Continuous fun s : ℝ ↦ A (projIcc a b hab s) (H s) :=
        (A.continuous.comp (continuous_projIcc (h := hab))).clm_apply hH_cont
      refine (hgc.integral_hasStrictDerivAt t₀ r).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
      simpa only [H, projIcc_of_mem hab hs] using heq ⟨s, hs⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := H)
      (f' := fun r ↦ A (projIcc a b hab r) (H r)) (δ := 0) (K := ‖A‖) (ε := 0) ht₀
      hH_cont.continuousOn hH_deriv
      (by have h0 := heq ⟨t₀, ht₀⟩; simp only [intervalIntegral.integral_same] at h0
          simp [H, projIcc_of_mem hab ht₀, h0])
      (fun r _ ↦ by
        rw [add_zero]
        exact ((A _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _)))
    ext t
    have ht0 := hgr t t.property; rw [gronwallBound_ε0_δ0] at ht0
    simpa only [H, projIcc_of_mem hab t.property, zero_apply] using norm_le_zero_iff.mp ht0
  have hsurj : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]; intro g
    set F_lin : ℝ → E → E := fun s y ↦ A (projIcc a b hab s) (y + g (projIcc a b hab s))
    have hF_cont : ContinuousOn (uncurry F_lin) (Icc a b ×ˢ univ) :=
      ((A.continuous.comp ((continuous_projIcc (h := hab)).comp continuous_fst)).clm_apply
        (continuous_snd.add
          (g.continuous.comp ((continuous_projIcc (h := hab)).comp continuous_fst)))).continuousOn
    have hF_lip : ∀ s ∈ Icc a b, ∀ x y, ‖F_lin s x - F_lin s y‖ ≤ ‖A‖ * ‖x - y‖ := fun s _ x y ↦ by
      simp only [F_lin, ← map_sub, add_sub_add_right_eq_sub]
      exact ((A _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
    obtain ⟨γ, hγ_cont, hγ_int⟩ := exists_picard_sol_on_Icc ht₀ hF_cont hF_lip (0 : E)
    refine ⟨⟨fun t ↦ γ t + g t,
      (hγ_cont.comp_continuous continuous_subtypeVal fun t ↦ t.property).add g.continuous⟩, ?_⟩
    ext t; rw [show (L.toLinearMap _) t = L _ t from rfl, hL_apply]
    have hγt := hγ_int t t.property; rw [zero_add] at hγt
    have hcongr : ∫ s in t₀..(t : ℝ), A (projIcc a b hab s)
        (γ (projIcc a b hab s) + g (projIcc a b hab s)) = ∫ s in t₀..(t : ℝ), F_lin s (γ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        simp [F_lin, projIcc_of_mem hab (uIcc_subset_Icc ht₀ t.property hs)]
    simpa only [ContinuousMap.coe_mk, hcongr, ← hγt] using add_sub_cancel_left (γ t) (g t)
  exact ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, rfl⟩

/-- **Smooth dependence of the full path-valued flow** `x ↦ (t ↦ ODE.nonautFlow F a b t₀ x t)`
from `E` into `C(Icc a b, E)` for any Banach space `E` and regularity order `n + 1` (`n : ℕ∞`,
covering both finite orders and `C^∞`). -/
theorem contDiff_nonautFlow_path {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ∞} {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_smooth : ∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (F t))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖) :
    ContDiff ℝ (n + 1) (fun x : E ↦
      (⟨fun t : Icc a b ↦ nonautFlow F a b t₀ x t,
        (continuousOn_nonautFlow ht₀ hF_cont hF_lip x).comp_continuous continuous_subtypeVal
          fun t ↦ t.property⟩ : C(Icc a b, E))) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let G : Icc a b → E → E := fun t x ↦ F t x
  have hG_cont : Continuous (uncurry G) :=
    hF_cont.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.property, mem_univ _⟩
  have hG_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      Continuous (fun p : Icc a b × E ↦ iteratedFDeriv ℝ k (G p.1) p.2) := fun k hk ↦
    (hF_iter k hk).comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.property, mem_univ _⟩
  have hG_fderiv_cont := continuous_fderiv_of_iter1 (hG_iter 1 (by simp))
  let Φ : E → C(Icc a b, E) := fun x ↦
    ⟨fun t : Icc a b ↦ nonautFlow F a b t₀ x t,
      (continuousOn_nonautFlow ht₀ hF_cont hF_lip x).comp_continuous continuous_subtypeVal
        fun t ↦ t.property⟩
  let R : E × C(Icc a b, E) → C(Icc a b, E) := fun p ↦
    p.2 - ContinuousMap.const _ p.1 - volterraOp ht₀ (nemytskii G hG_cont p.2)
  have hN_smooth : ContDiff ℝ (n + 1) (nemytskii G hG_cont) := by
    exact_mod_cast contDiff_nemytskii (n := n + 1) G hG_cont
      (fun t ↦ by exact_mod_cast hF_smooth t t.property) hG_iter
  have hR_smooth : ContDiff ℝ (n + 1) R :=
    (contDiff_snd.sub ((ContinuousLinearMap.const ℝ (Icc a b)).contDiff.comp contDiff_fst)).sub
      ((volterraOp ht₀).contDiff.comp (hN_smooth.comp contDiff_snd))
  have hR_zero (x : E) : R (x, Φ x) = 0 := by
    ext t
    simp only [R, sub_apply, ContinuousMap.const_apply, volterraOp_apply,
      zero_apply, sub_eq_zero, sub_sub, add_apply]
    have hcongr : ∫ s in t₀..(t : ℝ), nemytskii G hG_cont (Φ x) (projIcc a b hab s) =
        ∫ s in t₀..(t : ℝ), F s (nonautFlow F a b t₀ x s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        simp [nemytskii, G, Φ, projIcc_of_mem hab (uIcc_subset_Icc ht₀ t.property hs)]
    rw [hcongr]
    exact nonautFlow_eq_integral ht₀ hF_cont hF_lip x t.property
  rw [contDiff_iff_contDiffAt]; intro x₀
  have hR_at : ContDiffAt ℝ (n + 1) R (x₀, Φ x₀) := hR_smooth.contDiffAt
  have hn : ((n : ℕ∞ω) + 1) ≠ 0 := by simp
  have hpartial : HasFDerivAt (fun γ ↦ R (x₀, γ))
      (ContinuousLinearMap.id ℝ C(Icc a b, E) -
        (volterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap
          ⟨fun t ↦ fderiv ℝ (G t) (Φ x₀ t),
            hG_fderiv_cont.comp (continuous_id.prodMk (Φ x₀).continuous)⟩)) (Φ x₀) := by
    have hv : HasFDerivAt (volterraOp ht₀) (volterraOp ht₀) (nemytskii G hG_cont (Φ x₀)) := by
      rw [hasFDerivAt_iff_isLittleO]; simp [map_sub]
    change HasFDerivAt
      (fun γ ↦ γ - ContinuousMap.const _ x₀ - volterraOp ht₀ (nemytskii G hG_cont γ)) _ (Φ x₀)
    exact ((hasFDerivAt_id (Φ x₀)).sub_const (ContinuousMap.const _ x₀)).sub
      (hv.comp (Φ x₀) (hasFDerivAt_nemytskii G hG_cont
        (fun t ↦ (hF_smooth t t.property).differentiable (by simp)) hG_fderiv_cont (Φ x₀)))
  have hinv :
      (fderiv ℝ R (x₀, Φ x₀) ∘L ContinuousLinearMap.inr ℝ E C(Icc a b, E)).IsInvertible := by
    rw [((hR_at.differentiableAt hn).hasFDerivAt.comp (Φ x₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ (Φ x₀))).unique hpartial]
    exact isInvertible_sub_volterraOp ht₀ _
  obtain ⟨U, hU, hx₀U, hψU⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_smooth.contDiffOn isOpen_univ
      (mem_univ (x₀, Φ x₀)) hn hinv
  set ψ : E → C(Icc a b, E) := hR_at.implicitFunction hn hinv
  refine (hψU.contDiffAt (hU.mem_nhds hx₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hR_at.eventually_apply_implicitFunction hn hinv] with x hx
  rw [hR_zero x₀] at hx; change R (x, ψ x) = 0 at hx
  have hpic (t : ℝ) (ht : t ∈ Icc a b) :
      ψ x ⟨t, ht⟩ = x + ∫ s in t₀..t, F s (ψ x (projIcc a b hab s)) := by
    have hpt := congrArg (fun w : C(Icc a b, E) ↦ w ⟨t, ht⟩) hx
    simp only [R, sub_apply, add_apply, ContinuousMap.const_apply,
      volterraOp_apply, zero_apply, sub_sub, sub_eq_zero] at hpt
    exact hpt.trans (congrArg (x + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      change F (projIcc a b hab s) (ψ x (projIcc a b hab s)) = _
      rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ ht hs)]))
  let γ : ℝ → E := fun r ↦ ψ x (projIcc a b hab r)
  have hγ_cont : Continuous γ := (ψ x).continuous.comp (continuous_projIcc (h := hab))
  have hγ_eq := eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip hγ_cont.continuousOn
    (by have h0 := hpic t₀ ht₀; simp only [intervalIntegral.integral_same, add_zero] at h0
        simpa only [γ, projIcc_of_mem hab ht₀] using h0)
    (fun t ht ↦ by
      have hfc : Continuous fun s : ℝ ↦ F (projIcc a b hab s) (γ s) :=
        hF_cont.comp_continuous
          ((continuous_subtypeVal.comp (continuous_projIcc (h := hab))).prodMk hγ_cont)
          fun s ↦ ⟨(projIcc a b hab s).property, mem_univ _⟩
      have hprim := (hfc.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x
      rw [projIcc_of_mem hab (Ioo_subset_Icc_self ht)] at hprim
      refine hprim.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ ?_)
      have hcongr : ∫ s in t₀..r, F (projIcc a b hab s) (γ s) = ∫ s in t₀..r, F s (γ s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ hr hs)]
      simpa only [γ, projIcc_of_mem hab hr, hcongr] using hpic r hr)
  ext t
  simpa only [γ, Φ, ContinuousMap.coe_mk, projIcc_of_mem hab t.property] using
      (hγ_eq t.property).symm

/-- **Smooth dependence on initial state**: for any fixed `t₀, t ∈ [a, b]`, the time-evolution map
`x ↦ ODE.nonautFlow F a b t₀ x t` is `C^(n+1)` on `E` (for any finite `n` or `n = ∞`). -/
theorem contDiff_nonautFlow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ∞} {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ (n + 1) (F τ))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) :
    ContDiff ℝ (n + 1) (fun x : E ↦ nonautFlow F a b t₀ x t) :=
  ((ContinuousMap.evalCLM (R := ℝ) (⟨t, ht⟩ : Icc a b) : C(Icc a b, E) →L[ℝ] E).contDiff).comp
    (contDiff_nonautFlow_path ht₀
      (continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0 (by simp)))
      hF_smooth hF_iter hF_lip)

/-- **`C^∞` smooth dependence on initial state** from a uniform bound `‖fderiv ℝ (F τ) x‖ ≤ K`. -/
theorem contDiff_infty_nonautFlow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (F τ) x‖ ≤ K) :
    ContDiff ℝ ∞ (fun x : E ↦ nonautFlow F a b t₀ x t) := by
  have hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := fun τ hτ x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_smooth τ hτ).differentiable (by simp) z)
      (fun z _ ↦ hF_deriv_le τ hτ z) (mem_univ y) (mem_univ x)
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  simpa [htop] using contDiff_nonautFlow (n := (⊤ : ℕ∞)) ht₀ ht
    (by simpa [htop] using hF_smooth) (fun k _ ↦ hF_iter k) hF_lip

/-- **Grönwall first-derivative bound**:
`‖fderiv ℝ (fun x ↦ ODE.nonautFlow F a b t₀ x t) x‖ ≤ Real.exp (K * |t - t₀|)`. -/
theorem norm_fderiv_nonautFlow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (x : E) :
    ‖fderiv ℝ (fun y : E ↦ nonautFlow F a b t₀ y t) x‖ ≤ Real.exp (K * |t - t₀|) := by
  have hlip : LipschitzWith (Real.exp (K * |t - t₀|)).toNNReal
      (fun y : E ↦ nonautFlow F a b t₀ y t) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact dist_nonautFlow_self_le ht₀ ht hF_cont hF_lip y z
  simpa only [Real.coe_toNNReal _ (Real.exp_pos _).le] using
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hlip

private lemma norm_iteratedFDeriv_clm_apply_sub_leading {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {A : E → E →L[ℝ] E} {b : E → E}
    (hA : ContDiff ℝ m A) (hb : ContDiff ℝ m b) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x -
        (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x)‖ ≤
      ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
        ‖iteratedFDeriv ℝ (m - i) b x‖ := by
  have hsplit : (fun y ↦ A y (b y)) = (fun y ↦ A x (b y)) + (fun y ↦ (A y - A x) (b y)) := by
    ext y; simp
  have hadd : iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x =
      (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x) +
        iteratedFDeriv ℝ m (fun y ↦ (A y - A x) (b y)) x := by
    have h1 : ContDiff ℝ m (fun y ↦ A x (b y)) := (A x).contDiff.comp hb
    have h2 : ContDiff ℝ m (fun y ↦ (A y - A x) (b y)) := (hA.sub contDiff_const).clm_apply hb
    rw [hsplit, iteratedFDeriv_add h1 h2, Pi.add_apply]
    exact congrArg (· + _) ((A x).iteratedFDeriv_comp_left hb.contDiffAt le_rfl)
  rw [hadd, add_sub_cancel_left]
  refine (norm_iteratedFDeriv_clm_apply (hA.sub contDiff_const) hb x le_rfl).trans ?_
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos m),
    Finset.sum_insert (by simp), show Finset.Ico (0 + 1) m.succ = Finset.Icc 1 m by ext; simp]
  simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconst : iteratedFDeriv ℝ i (fun _ : E ↦ A x) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1) (A x),
      Pi.zero_apply]
  have hs := congrFun (iteratedFDeriv_sub
    (hA.of_le (by exact_mod_cast (Finset.mem_Icc.mp hi).2)) (contDiff_const (c := A x))) x
  simp only [Pi.sub_apply, hconst, sub_zero] at hs
  rw [show iteratedFDeriv ℝ i (fun y ↦ A y - A x) x = iteratedFDeriv ℝ i A x from hs]

private lemma iteratedFDeriv_nonautFlow_hasDerivAt {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {m : ℕ} (hm1 : 1 ≤ m)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ((m : ℕ∞) + 1) (F τ))
    (hF_iter : ∀ j : ℕ, (j : ℕ∞) ≤ (m : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (x : E) (v : Fin (m + 1) → E) :
    ContinuousOn (fun s ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y s) x v)
      (Icc a b) ∧
    iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y t₀) x v = 0 ∧
    ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y r) x v)
        (iteratedFDeriv ℝ (m + 1) (fun y ↦ F s (nonautFlow F a b t₀ y s)) x v) s := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hF_cont := continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0 (by simp))
  have hpath := contDiff_nonautFlow_path (n := (m : ℕ∞)) ht₀ hF_cont hF_smooth hF_iter hF_lip
  let Φ : E → C(Icc a b, E) := fun y ↦ ⟨fun s : Icc a b ↦ nonautFlow F a b t₀ y s,
    (continuousOn_nonautFlow ht₀ hF_cont hF_lip y).comp_continuous continuous_subtypeVal
      fun s ↦ s.property⟩
  let G : Icc a b → E → E := fun s y ↦ F s y
  have hG_cont : Continuous (uncurry G) :=
    hF_cont.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.property, mem_univ _⟩
  have hN : ContDiff ℝ ((m : ℕ∞) + 1) (nemytskii G hG_cont) := by
    exact_mod_cast contDiff_nemytskii (n := (m + 1 : ℕ∞)) G hG_cont
      (fun s ↦ by exact_mod_cast hF_smooth s s.property)
      (fun r hr ↦ (hF_iter r hr).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.property, mem_univ _⟩)
  let Ψ : E → C(Icc a b, E) := fun y ↦ nemytskii G hG_cont (Φ y)
  have hNΦ : ContDiff ℝ ((m : ℕ∞) + 1) Ψ := hN.comp hpath
  have hΦ_eq : Φ = (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) +
      (fun y ↦ volterraOp ht₀ (Ψ y)) := by
    ext y s
    simp only [Φ, Ψ, Pi.add_apply, add_apply, ContinuousLinearMap.const_apply_apply,
      volterraOp_apply, ContinuousMap.coe_mk]
    have hcongr : ∫ r in t₀..(s : ℝ), nemytskii G hG_cont (Φ y) (projIcc a b hab r) =
        ∫ r in t₀..(s : ℝ), F r (nonautFlow F a b t₀ y r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        simp [nemytskii, G, Φ, projIcc_of_mem hab (uIcc_subset_Icc ht₀ s.property hr)]
    rw [hcongr]; exact nonautFlow_eq_integral ht₀ hF_cont hF_lip y s.property
  have hiter_const : iteratedFDeriv ℝ (m + 1)
      (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      show (fun y : E ↦ fderiv ℝ (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) y) =
        fun _ ↦ ContinuousLinearMap.const ℝ (Icc a b) by
          ext y w s; exact congrArg (fun L : E →L[ℝ] C(Icc a b, E) ↦ L w s)
            (ContinuousLinearMap.fderiv
              (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E))),
      iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp hm1), Pi.zero_apply, map_zero]
  have hiter_Φ : iteratedFDeriv ℝ (m + 1) Φ x =
      (volterraOp ht₀).compContinuousMultilinearMap (iteratedFDeriv ℝ (m + 1) Ψ x) := by
    have h1 : ContDiff ℝ (m + 1 : ℕ)
        (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) :=
      (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E)).contDiff
    have h2 : ContDiff ℝ (m + 1 : ℕ) (fun y ↦ volterraOp ht₀ (Ψ y)) := by
      exact_mod_cast (volterraOp ht₀).contDiff.comp hNΦ
    rw [(congrArg (fun f ↦ iteratedFDeriv ℝ (m + 1) f x) hΦ_eq).trans
      (congrFun (iteratedFDeriv_add h1 h2) x), Pi.add_apply, hiter_const, zero_add]
    exact (volterraOp ht₀).iteratedFDeriv_comp_left (f := Ψ) hNΦ.contDiffAt (by simp)
  let ψ_path : C(Icc a b, E) := iteratedFDeriv ℝ (m + 1) Φ x v
  let rhs_path : C(Icc a b, E) := iteratedFDeriv ℝ (m + 1) Ψ x v
  have hψ_eval (s : Icc a b) :
      ψ_path s = iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y s) x v :=
    (congrArg (fun M ↦ M v) ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := m + 1) hpath.contDiffAt (by simp))).symm
  have hrhs_eval (s : Icc a b) :
      rhs_path s = iteratedFDeriv ℝ (m + 1) (fun y ↦ F s (nonautFlow F a b t₀ y s)) x v :=
    (congrArg (fun M ↦ M v) ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := m + 1) hNΦ.contDiffAt (by simp))).symm
  have hψ_int (s : Icc a b) : ψ_path s = ∫ r in t₀..(s : ℝ), rhs_path (projIcc a b hab r) := by
    simpa only [ψ_path, rhs_path, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, volterraOp_apply] using congrArg (fun M ↦ M v s) hiter_Φ
  refine ⟨(ψ_path.continuous.comp (continuous_projIcc (h := hab))).continuousOn.congr
      fun s hs ↦ by simp only [Function.comp_apply, projIcc_of_mem hab hs, hψ_eval ⟨s, hs⟩],
    by rw [← hψ_eval ⟨t₀, ht₀⟩, hψ_int ⟨t₀, ht₀⟩, intervalIntegral.integral_same], fun s hs ↦ ?_⟩
  have hprim :=
    ((rhs_path.continuous.comp (continuous_projIcc (h := hab))).integral_hasStrictDerivAt
      t₀ s).hasDerivAt
  simp only [Function.comp_apply, projIcc_of_mem hab (Ioo_subset_Icc_self hs),
    hrhs_eval ⟨s, Ioo_subset_Icc_self hs⟩] at hprim
  exact hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ by
    dsimp only; rw [← hψ_eval ⟨r, hr⟩, hψ_int ⟨r, hr⟩])

private lemma gronwallBound_zero_le {K ε τ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε τ ≤ ε * τ * Real.exp (K * τ) := by
  unfold gronwallBound; split_ifs with hK0
  · simp [hK0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp : Real.exp (K * τ) - 1 ≤ K * τ * Real.exp (K * τ) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * τ)))
        (Real.exp_pos (K * τ)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    calc 0 * Real.exp (K * τ) + ε / K * (Real.exp (K * τ) - 1)
      _ = ε / K * (Real.exp (K * τ) - 1) := by ring
      _ ≤ ε / K * (K * τ * Real.exp (K * τ)) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hε hKpos.le)
      _ = ε * τ * Real.exp (K * τ) := by field_simp

private lemma norm_iteratedFDeriv_comp_rhs_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {G Φ : E → E} {K M D : ℝ} (hM : 0 ≤ M) (hD : 0 < D)
    (hG : ContDiff ℝ ((m : ℕ∞) + 1) G) (hΦ : ContDiff ℝ ((m : ℕ∞) + 1) Φ)
    (hG_deriv : ∀ y, ‖fderiv ℝ G y‖ ≤ K)
    (hG_bound : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤ M)
    (x : E) (hD_bound : ∀ q, 1 ≤ q → q ≤ m → ‖iteratedFDeriv ℝ q Φ x‖ ≤ D ^ q)
    (v : Fin (m + 1) → E) :
    ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v‖ ≤
      K * ‖iteratedFDeriv ℝ (m + 1) Φ x v‖ +
        (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)) * M * D ^ (m + 1) *
          ∏ i : Fin (m + 1), ‖v i‖ := by
  set S_m : ℝ := ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)
  let A : E → E →L[ℝ] E := fun y ↦ fderiv ℝ G (Φ y)
  let b : E → E := fun y ↦ fderiv ℝ Φ y (v (Fin.last m))
  have hA : ContDiff ℝ m A := (hG.fderiv_right (m := m) (by simp)).comp (hΦ.of_le (by simp))
  have hb : ContDiff ℝ m b := (hΦ.fderiv_right (m := m) (by simp)).clm_apply contDiff_const
  have hfderiv_comp : (fun y ↦ fderiv ℝ (fun z ↦ G (Φ z)) y) =
      fun y ↦ (A y).comp (fderiv ℝ Φ y) := by
    ext y w
    exact congrArg (fun L : E →L[ℝ] E ↦ L w)
      (fderiv_comp y (hG.differentiable (by simp) _) (hΦ.differentiable (by simp) y))
  have hrhs : iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v =
      iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right, hfderiv_comp]
    exact (congrArg (fun M ↦ M (Fin.init v))
      ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
        (f := fun y ↦ (A y).comp (fderiv ℝ Φ y)) (i := m) (x := x)
        (hA.clm_comp (hΦ.fderiv_right (m := m) (by simp))).contDiffAt (by simp))).symm
  have hψ : iteratedFDeriv ℝ (m + 1) Φ x v = iteratedFDeriv ℝ m b x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right]
    exact (congrArg (fun M ↦ M (Fin.init v))
      ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
        (f := fun y ↦ fderiv ℝ Φ y) (i := m) (x := x)
        (hΦ.fderiv_right (m := m) (by simp)).contDiffAt (by simp))).symm
  have hsum : ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
      ‖iteratedFDeriv ℝ (m - i) b x‖ ≤ S_m * M * D ^ (m + 1) * ‖v (Fin.last m)‖ := by
    simp only [S_m, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hAi : ‖iteratedFDeriv ℝ i A x‖ ≤ (Nat.factorial i : ℝ) * M * D ^ i :=
      norm_iteratedFDeriv_comp_le (hG.fderiv_right (m := m) (by simp)) (hΦ.of_le (by simp))
        (by exact_mod_cast him) x
        (fun q hq ↦ by rw [norm_iteratedFDeriv_fderiv]
                       exact hG_bound (q + 1) (Nat.succ_le_succ (Nat.zero_le _))
                         (Nat.succ_le_succ (hq.trans him)) _)
        (fun q hq1 hqi ↦ hD_bound q hq1 (hqi.trans him))
    have hbi : ‖iteratedFDeriv ℝ (m - i) b x‖ ≤ D ^ (m - i + 1) * ‖v (Fin.last m)‖ := by
      have hclm := (ContinuousLinearMap.apply ℝ E (v (Fin.last m))).norm_iteratedFDeriv_comp_left
        (f := fun y ↦ fderiv ℝ Φ y) (x := x) (n := m - i)
        (hΦ.fderiv_right (m := m) (by simp)).contDiffAt (by exact_mod_cast Nat.sub_le m i)
      rw [norm_iteratedFDeriv_fderiv] at hclm
      exact (hclm.trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun L ↦ (L.le_opNorm _).trans_eq (mul_comm _ _))
        (hD_bound (m - i + 1) (by omega) (by omega))
        (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)
    calc _ ≤ (m.choose i : ℝ) * ((Nat.factorial i : ℝ) * M * D ^ i) *
              (D ^ (m - i + 1) * ‖v (Fin.last m)‖) := by gcongr
      _ = (m.choose i : ℝ) * (Nat.factorial i : ℝ) * M * (D ^ i * D ^ (m - i + 1)) *
            ‖v (Fin.last m)‖ := by ring
      _ = (m.choose i : ℝ) * (Nat.factorial i : ℝ) * M * D ^ (m + 1) * ‖v (Fin.last m)‖ := by
            rw [← pow_add, show i + (m - i + 1) = m + 1 by omega]
  have htri : ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v‖ ≤
      ‖A x (iteratedFDeriv ℝ (m + 1) Φ x v)‖ +
      ‖(iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x -
        (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x)) (Fin.init v)‖ := by
    rw [hrhs, hψ]; simpa only [sub_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, add_sub_cancel] using
      norm_add_le (A x (iteratedFDeriv ℝ m b x (Fin.init v)))
        (iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x (Fin.init v) -
          A x (iteratedFDeriv ℝ m b x (Fin.init v)))
  refine htri.trans (add_le_add (((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hG_deriv _) (norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_))
  calc _ ≤ (S_m * M * D ^ (m + 1) * ‖v (Fin.last m)‖) * ∏ i : Fin m, ‖Fin.init v i‖ :=
        mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_clm_apply_sub_leading hA hb x).trans hsum)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = S_m * M * D ^ (m + 1) * ((∏ i : Fin m, ‖v i.castSucc‖) * ‖v (Fin.last m)‖) := by
        simp only [Fin.init_def]; ring
    _ = S_m * M * D ^ (m + 1) * ∏ i : Fin (m + 1), ‖v i‖ := by
        rw [← Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ ‖v i‖)]

private lemma norm_iteratedFDeriv_nonautFlow_step {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K M t₀ A : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hA1 : 1 ≤ A) (ht₀ : t₀ ∈ Icc a b) {m : ℕ} (hm1 : 1 ≤ m)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ((m : ℕ∞) + 1) (F τ))
    (hF_iter : ∀ j : ℕ, (j : ℕ∞) ≤ (m : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K)
    (hF_bound : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ τ ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ j (F τ) y‖ ≤ M)
    (hA : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Icc a b, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y : E ↦ nonautFlow F a b t₀ y t) x‖ ≤
        A * Real.exp ((j : ℝ) ^ 2 * K * |t - t₀|))
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ (m + 1) (fun y : E ↦ nonautFlow F a b t₀ y t) x‖ ≤
      (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)) * M * A ^ (m + 1) *
        (b - a) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|) := by
  have hF_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖F τ y - F τ z‖ ≤ K * ‖y - z‖ := fun τ hτ y z ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hF_smooth τ hτ).differentiable (by simp) w)
      (fun w _ ↦ hF_deriv_le τ hτ w) (mem_univ z) (mem_univ y)
  set S_m : ℝ := ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)
  have hS_nn : 0 ≤ S_m := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hA_nn : 0 ≤ A := by linarith
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  obtain ⟨hψ_cont, hψ_init, hψ_deriv⟩ :=
    iteratedFDeriv_nonautFlow_hasDerivAt ht₀ hm1 hF_smooth hF_iter hF_lip x v
  set D_t : ℝ := A * Real.exp ((m : ℝ) * K * |t - t₀|)
  have hD_pos : 0 < D_t := by positivity
  set ε_t : ℝ := S_m * M * D_t ^ (m + 1) * ∏ i : Fin (m + 1), ‖v i‖
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc a b := fun r hr ↦
    ⟨(le_min ht₀.1 ht.1).trans hr.1, hr.2.trans (max_le ht₀.2 ht.2)⟩
  have hbound : ∀ r ∈ Ioo (min t₀ t) (max t₀ t),
      ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ F r (nonautFlow F a b t₀ y r)) x v‖ ≤
        K * ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y r) x v‖ + ε_t := fun r hr ↦ by
    have hr_mem : r ∈ Icc a b := hsub (Ioo_subset_Icc_self hr)
    have hr_dist : |r - t₀| ≤ |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hr
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2, le_abs_self (t - t₀), neg_le_abs (t - t₀)]
      · rw [min_eq_right hle, max_eq_left hle] at hr
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2, le_abs_self (t - t₀), neg_le_abs (t - t₀)]
    refine norm_iteratedFDeriv_comp_rhs_le hM hD_pos (hF_smooth r hr_mem)
      (contDiff_nonautFlow (n := (m : ℕ∞)) ht₀ hr_mem hF_smooth hF_iter hF_lip)
      (hF_deriv_le r hr_mem) (fun j hj1 hj2 ↦ hF_bound j hj1 hj2 r hr_mem) x (fun q hq1 hqm ↦ ?_) v
    refine (hA q hq1 hqm r hr_mem x).trans ?_
    rw [mul_pow, ← exp_natCast_mul]
    have hqm' : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
    exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_right₀ hA1 hq1)
      (Real.exp_le_exp.mpr (calc (q : ℝ) ^ 2 * K * |r - t₀|
        _ ≤ (q : ℝ) ^ 2 * K * |t - t₀| := by gcongr
        _ = (q : ℝ) * ((q : ℝ) * K * |t - t₀|) := by ring
        _ ≤ (q : ℝ) * ((m : ℝ) * K * |t - t₀|) := by gcongr)) (Real.exp_pos _).le (by positivity)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun r ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y r) x v)
    (f' := fun r ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ F r (nonautFlow F a b t₀ y r)) x v)
    (a := min t₀ t) (b := max t₀ t) (t₀ := t₀) (δ := 0) (K := K) (ε := ε_t)
    ⟨min_le_left _ _, le_max_left _ _⟩ (hψ_cont.mono hsub)
    (fun r hr ↦ hψ_deriv r ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1) hr.1,
      lt_of_lt_of_le hr.2 (max_le ht₀.2 ht.2)⟩)
    (by simp [hψ_init]) hbound t ⟨min_le_right _ _, le_max_right _ _⟩
  have habs_le : |t - t₀| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hexp_comb : D_t ^ (m + 1) * Real.exp (K * |t - t₀|) ≤
      A ^ (m + 1) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|) := by
    rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hpoly : ((m + 1 : ℕ) : ℝ) * (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have hKabs : 0 ≤ K * |t - t₀| := mul_nonneg hK (abs_nonneg _)
    nlinarith
  calc ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ nonautFlow F a b t₀ y t) x v‖
    _ ≤ ε_t * |t - t₀| * Real.exp (K * |t - t₀|) :=
        hgr.trans (gronwallBound_zero_le hK (by positivity))
    _ = S_m * M * |t - t₀| * (D_t ^ (m + 1) * Real.exp (K * |t - t₀|)) *
          ∏ i : Fin (m + 1), ‖v i‖ := by simp only [ε_t]; ring
    _ ≤ S_m * M * (b - a) * (A ^ (m + 1) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|)) *
          ∏ i : Fin (m + 1), ‖v i‖ := by gcongr
    _ = _ := by ring

/-- **Higher-order derivative Grönwall bounds**: if `F τ` is `C^k` in `x` (`1 ≤ k`) with continuous
spatial derivatives up to order `k` on `[a, b] × E`, `‖fderiv ℝ (F τ) y‖ ≤ K`, and
`‖iteratedFDeriv ℝ j (F τ) y‖ ≤ M` for `1 ≤ j ≤ k`, then there exists `C ≥ 0` such that
`‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤ C * exp (k ^ 2 * K * |t - t₀|)`. -/
theorem norm_iteratedFDeriv_nonautFlow_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K M t₀ : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ht₀ : t₀ ∈ Icc a b) {k : ℕ} (hk : 1 ≤ k)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ k (F τ))
    (hF_iter : ∀ j ≤ k,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K)
    (hF_bound : ∀ j, 1 ≤ j → j ≤ k → ∀ τ ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ j (F τ) y‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y : E ↦ nonautFlow F a b t₀ y t) x‖ ≤
        C * Real.exp ((k : ℝ) ^ 2 * K * |t - t₀|) := by
  have hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := fun τ hτ x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_smooth τ hτ).differentiable
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)) z)
      (fun z _ ↦ hF_deriv_le τ hτ z) (mem_univ y) (mem_univ x)
  have hF_cont := continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0 (Nat.zero_le k))
  suffices hstrong : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Icc a b, ∀ x : E,
        ‖iteratedFDeriv ℝ j (fun y : E ↦ nonautFlow F a b t₀ y t) x‖ ≤
          C * Real.exp ((j : ℝ) ^ 2 * K * |t - t₀|) by
    obtain ⟨C, hC1, hC⟩ := hstrong k hk le_rfl
    exact ⟨C, by linarith, fun t ht x ↦ hC k hk le_rfl t ht x⟩
  intro m hm hmk
  induction m with
  | zero => exact absurd hm (by omega)
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; refine ⟨1, le_rfl, fun j hj1 hj2 t ht x ↦ ?_⟩
      obtain rfl : j = 1 := le_antisymm hj2 hj1
      simpa only [norm_iteratedFDeriv_one, Nat.cast_one, one_pow, one_mul] using
        norm_fderiv_nonautFlow_le ht₀ ht hF_cont hF_lip x
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨A, hA1, hA⟩ := ih hm1 (Nat.le_of_succ_le hmk)
      set S_m : ℝ := ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)
      refine ⟨max A (S_m * M * A ^ (m + 1) * (b - a)), hA1.trans (le_max_left _ _),
        fun j hj1 hj2 t ht x ↦ ?_⟩
      by_cases hjm : j ≤ m
      · exact (hA j hj1 hjm t ht x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · obtain rfl : j = m + 1 := by omega
        exact (norm_iteratedFDeriv_nonautFlow_step hK hM hA1 ht₀ hm1
          (fun τ hτ ↦ (hF_smooth τ hτ).of_le (by exact_mod_cast hmk))
          (fun r hr ↦ hF_iter r (le_trans (by exact_mod_cast hr) hmk))
          hF_deriv_le (fun r hr1 hr2 ↦ hF_bound r hr1 (hr2.trans hmk)) hA ht x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Derivative of `ODE.nonautFlow` with respect to initial time `t₀`** (backward Kolmogorov /
transport identity on any Banach space `E`):
`∂_{t₀} nonautFlow F a b t₀ x s = fderiv ℝ (fun y ↦ nonautFlow F a b t₀ y s) x (-F t₀ x)`. -/
theorem hasDerivWithinAt_nonautFlow_initTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    {x : E} (hdiff : DifferentiableAt ℝ (fun y : E ↦ nonautFlow F a b t y s) x) :
    HasDerivWithinAt (fun u : ℝ ↦ nonautFlow F a b u x s)
      (fderiv ℝ (fun y : E ↦ nonautFlow F a b t y s) x (-F t x)) (Icc a b) t := by
  set K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hF_lip' : ∀ τ ∈ Icc a b, ∀ y z, ‖F τ y - F τ z‖ ≤ K' * ‖y - z‖ := fun τ hτ y z ↦
    (hF_lip τ hτ y z).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have hstep : HasDerivWithinAt (fun u : ℝ ↦ nonautFlow F a b u x t) (-F t x) (Icc a b) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun τ ↦ F τ x)
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
    obtain ⟨δ, hδ, hδ_bound⟩ :=
      Metric.continuousWithinAt_iff.mp (hF_cont (t, x) ⟨ht, mem_univ _⟩) c hc
    have hgr_tend : Tendsto (fun u : ℝ ↦ gronwallBound 0 K' (max C 0) |u - t|) (𝓝 t) (𝓝 0) := by
      have hcont : Continuous fun u : ℝ ↦ gronwallBound 0 K' (max C 0) |u - t| := by
        unfold gronwallBound; split_ifs <;> fun_prop
      simpa only [sub_self, abs_zero, gronwallBound_x0] using (hcont.continuousAt (x := t)).tendsto
    have hnear : ∀ᶠ u in 𝓝[Icc a b] t,
        |u - t| < δ ∧ gronwallBound 0 K' (max C 0) |u - t| < δ :=
      nhdsWithin_le_nhds ((Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun u hu ↦ by
        simpa only [Metric.mem_ball, Real.dist_eq] using hu).and
        (hgr_tend.eventually (Iio_mem_nhds hδ)))
    filter_upwards [self_mem_nhdsWithin, hnear] with u hu ⟨hu_dist, hu_gr⟩
    have hintF : IntervalIntegrable (fun τ ↦ F τ (nonautFlow F a b u x τ)) volume t u :=
      ((hF_cont.comp (continuousOn_id.prodMk (continuousOn_nonautFlow hu hF_cont hF_lip x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc ht hu)).intervalIntegrable
    rw [nonautFlow_init F ht x, nonautFlow_eq_integral hu hF_cont hF_lip x ht,
      add_sub_cancel_left, intervalIntegral.integral_symm,
      show (u - t) • (-F t x) = -(∫ _ in t..u, F t x) by
        rw [intervalIntegral.integral_const, smul_neg],
      sub_neg_eq_add, neg_add_eq_sub,
      ← intervalIntegral.integral_sub continuousOn_const.intervalIntegrable hintF]
    have hclose : ∀ τ ∈ uIcc t u, ‖F t x - F τ (nonautFlow F a b u x τ)‖ ≤ c := fun τ hτ ↦ by
      have hτ_mem : τ ∈ Icc a b := uIcc_subset_Icc ht hu hτ
      have hτ_abs : |τ - t| ≤ |u - t| ∧ |τ - u| ≤ |u - t| := by
        rw [mem_uIcc] at hτ
        rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by rw [abs_le]; constructor <;> linarith [le_abs_self (u - t), neg_le_abs (u - t)],
                 by rw [abs_le]; constructor <;> linarith [le_abs_self (u - t), neg_le_abs (u - t)]⟩
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun r ↦ nonautFlow F a b u x r - x) (f' := fun r ↦ F r (nonautFlow F a b u x r))
        (δ := 0) (K := K') (ε := max C 0) hu
        ((continuousOn_nonautFlow hu hF_cont hF_lip x).sub continuousOn_const)
        (fun r hr ↦ (hasDerivAt_nonautFlow hu hF_cont hF_lip x hr).sub_const x)
        (by simp [nonautFlow_init F hu])
        (fun r hr ↦ by
          rw [← sub_add_cancel (F r (nonautFlow F a b u x r)) (F r x)]
          exact (norm_add_le _ _).trans (add_le_add (hF_lip' r (Ioo_subset_Icc_self hr) _ _)
            ((hC r (Ioo_subset_Icc_self hr)).trans (le_max_left C 0)))) τ hτ_mem
      have hpair : dist (τ, nonautFlow F a b u x τ) (t, x) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact max_lt (hτ_abs.1.trans_lt hu_dist)
          (hgr.trans_lt
            ((gronwallBound_mono le_rfl (le_max_right C 0) hK' hτ_abs.2).trans_lt hu_gr))
      have hdist := hδ_bound ⟨hτ_mem, mem_univ _⟩ hpair
      rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun τ hτ ↦ hclose τ (uIoc_subset_uIcc hτ))
  have hdiff' : HasFDerivAt (fun y : E ↦ nonautFlow F a b t y s)
      (fderiv ℝ (fun y : E ↦ nonautFlow F a b t y s) x) (nonautFlow F a b t x t) := by
    simpa only [nonautFlow_init F ht x] using hdiff.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivWithinAt (f := fun u : ℝ ↦ nonautFlow F a b u x t) t hdiff'
    hstep).congr (fun u hu ↦ (nonautFlow_comp hu ht hs hF_cont hF_lip x).symm)
    (nonautFlow_comp ht ht hs hF_cont hF_lip x).symm

end SmoothDependence

end ODE
