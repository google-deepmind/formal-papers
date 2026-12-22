module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof

import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Cauchy–Peano Local Existence and One-Sided Lipschitz Dissipative ODEs

This module develops two complementary nonlinear existence, uniqueness, and stability mechanisms for
ordinary differential equations beyond two-sided spatial Lipschitz hypotheses:

1. **Cauchy–Peano local existence on proper normed spaces**: for a jointly continuous vector field
   `f : ℝ → E → E` bounded in norm by `L ≥ 0` on `Icc tmin tmax ×ˢ closedBall x₀ a` with
   `L * max (tmax - t₀) (t₀ - tmin) ≤ a` on a proper real normed space `E` (including every
   finite-dimensional real normed space), the clamped Picard integral operator on
   `C(Icc tmin tmax, E)` admits a fixed point via `TauCeti.centeredRadialRetraction`, the
   Arzelà–Ascoli compactness criterion `ArzelaAscoli.isCompact_closure_range_of_equicontinuous`,
   and Schauder's fixed-point theorem `TauCeti.schauderFixedPoint_closedConvex_continuousOn`. We
   derive integral-form, `HasDerivWithinAt`, `IsIntegralCurveOn`, interior `Ioo` `HasDerivAt`,
   and neighborhood `ContinuousAt` local existence corollaries.
2. **One-sided Lipschitz (dissipative) vector fields on real inner product spaces**: we define
   `ODE.IsOneSidedLipschitzOn` (`⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2` on `s`), its `L = 0`
   specialization `ODE.IsDissipativeOn`, algebraic closure properties (monotonicity in `L` and `s`,
   sums, nonnegative scalar multiples, negation of monotone operators, affine shifts by `-c • id`,
   and the bridge from two-sided `LipschitzOnWith`), and the Grönwall contraction inequality
   bounding perturbed and exact trajectories for any real sign of `L`. From this we deduce forward
   uniqueness on `Icc`, `Ioo`, `Ici`, and `univ` without upper Lipschitz bounds, uniqueness and
   exponential global attraction of equilibria under strong dissipativity (`L = -μ < 0`), and the
   non-Lipschitz cubic dissipation witness `ODE.cubicDissipativeField` (`x ↦ -(‖x‖ ^ 2) • x`)
   together with `[Nontrivial E]` separation witnesses.

## Main declarations

- `ODE.exists_eq_forall_mem_Icc_eq_picard_of_continuousOn`,
  `ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn`: Cauchy–Peano local existence in
  Picard integral and `HasDerivWithinAt` differential forms on `Icc tmin tmax`.
- `ODE.exists_isIntegralCurveOn_Icc_of_continuousOn`,
  `ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn`,
  `ODE.exists_isIntegralCurveAt_of_continuousAt_uncurry`,
  `ODE.exists_isIntegralCurveAt_of_continuousAt`: integral-curve, interior `Ioo`, and neighborhood
  Cauchy–Peano corollaries.
- `ODE.IsOneSidedLipschitzOn`, `ODE.IsDissipativeOn`: one-sided Lipschitz and dissipative predicates
  on subsets of a real inner product space, with closure and `LipschitzOnWith` bridge lemmas.
- `ODE.norm_sub_le_gronwallBound_of_isOneSidedLipschitzOn`,
  `ODE.norm_sub_le_mul_exp_of_isOneSidedLipschitzOn`,
  `ODE.solution_unique_of_isOneSidedLipschitzOn`,
  `ODE.solution_unique_of_isOneSidedLipschitzOn_Ioo`,
  `ODE.solution_unique_of_isOneSidedLipschitzOn_Ici`,
  `ODE.solution_unique_of_isOneSidedLipschitzOn_univ`: perturbed Grönwall trajectory bound, exact
  exponential contraction/expansion bound, and forward uniqueness theorems.
- `ODE.eq_of_isOneSidedLipschitzOn_neg_of_apply_eq_zero`,
  `ODE.norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn`,
  `ODE.tendsto_equilibrium_of_isOneSidedLipschitzOn`: equilibrium uniqueness and exponential
  asymptotic stability for strongly dissipative autonomous systems.
- `ODE.cubicDissipativeField`, `ODE.isDissipativeOn_cubicDissipativeField`,
  `ODE.not_lipschitzWith_cubicDissipativeField`, `ODE.not_isDissipativeOn_id`: cubic dissipation
  field and `[Nontrivial E]` positive/negative separation witnesses.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace ODE

/-! ## Cauchy–Peano Local Existence on Proper Normed Spaces -/

section PeanoProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Cauchy–Peano local existence theorem (Picard integral form)** on a proper real normed space:
if `f : ℝ → E → E` is jointly continuous and bounded in norm by `L ≥ 0` on
`Icc tmin tmax ×ˢ closedBall x₀ a` with `t₀ ∈ Icc tmin tmax`, `0 ≤ a`, and
`L * max (tmax - t₀) (t₀ - tmin) ≤ a`, then there exists a continuous curve `α : ℝ → E` taking
values in `closedBall x₀ a` with `α t₀ = x₀` that satisfies the Picard integral equation
`α t = picard f t₀ x₀ α t` for every `t ∈ Icc tmin tmax`. -/
theorem exists_eq_forall_mem_Icc_eq_picard_of_continuousOn
    {f : ℝ → E → E} {tmin tmax t₀ a L : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc tmin tmax) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, α t = picard f t₀ x₀ α t := by
  have hle : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let t₀' : Icc tmin tmax := ⟨t₀, ht₀⟩
  let ret : E → E := TauCeti.centeredRadialRetraction x₀ a
  have hret_lip : LipschitzWith 2 ret := TauCeti.lipschitzWith_centeredRadialRetraction ha
  have hret_cont : Continuous ret := hret_lip.continuous
  have hret_mem : ∀ x, ret x ∈ closedBall x₀ a :=
    TauCeti.centeredRadialRetraction_mem_closedBall ha
  let extCurve (γ : C(Icc tmin tmax, E)) (t : ℝ) : E := ret (γ (projIcc tmin tmax hle t))
  have hext_cont (γ : C(Icc tmin tmax, E)) : Continuous (extCurve γ) :=
    hret_cont.comp (γ.continuous.comp continuous_projIcc)
  have hext_mem (γ : C(Icc tmin tmax, E)) (t : ℝ) : extCurve γ t ∈ closedBall x₀ a :=
    hret_mem _
  have hcomp_cont (γ : C(Icc tmin tmax, E)) :
      ContinuousOn (fun τ ↦ f τ (extCurve γ τ)) (Icc tmin tmax) :=
    continuousOn_comp hf_cont (hext_cont γ).continuousOn fun τ _ ↦ hext_mem γ τ
  have hint (γ : C(Icc tmin tmax, E)) (t : Icc tmin tmax) :
      IntervalIntegrable (fun τ ↦ f τ (extCurve γ τ)) volume t₀ t.val :=
    (hcomp_cont γ).mono (uIcc_subset_Icc ht₀ t.property) |>.intervalIntegrable
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hlip_pic (γ : C(Icc tmin tmax, E)) :
      LipschitzWith Lnn (fun t : Icc tmin tmax ↦ picard f t₀ x₀ (extCurve γ) t.val) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, picard_apply, picard_apply, add_sub_add_left_eq_sub,
      integral_interval_sub_left (hint γ t₁) (hint γ t₂), Subtype.dist_eq, Real.dist_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc tmin tmax :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc t₂.property t₁.property) hτ
    exact hf_bound τ hτ' _ (hext_mem γ τ)
  let P (γ : C(Icc tmin tmax, E)) : C(Icc tmin tmax, E) :=
    ⟨fun t ↦ picard f t₀ x₀ (extCurve γ) t.val, (hlip_pic γ).continuous⟩
  have hP_t₀ (γ : C(Icc tmin tmax, E)) : P γ t₀' = x₀ := by simp [P, t₀']
  have hP_ball (γ : C(Icc tmin tmax, E)) (t : Icc tmin tmax) : P γ t ∈ closedBall x₀ a := by
    rw [mem_closedBall, ← hP_t₀ γ]
    calc dist (P γ t) (P γ t₀')
      _ ≤ Lnn * dist t t₀' := (hlip_pic γ).dist_le_mul t t₀'
      _ = L * |t.val - t₀| := by
        change L * dist t t₀' = L * |t.val - t₀|; rw [Subtype.dist_eq, Real.dist_eq]
      _ ≤ L * max (tmax - t₀) (t₀ - tmin) := by
        gcongr; exact abs_sub_le_max_sub t.property.1 t.property.2 t₀
      _ ≤ a := hmul
  let Cset : Set C(Icc tmin tmax, E) :=
    {γ | γ t₀' = x₀ ∧ ∀ t : Icc tmin tmax, γ t ∈ closedBall x₀ a}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {γ : C(Icc tmin tmax, E) | γ t₀' = x₀} :=
      isClosed_eq (continuous_eval_const t₀') continuous_const
    have h2 : IsClosed {γ : C(Icc tmin tmax, E) | ∀ t, γ t ∈ closedBall x₀ a} := by
      have heq : {γ : C(Icc tmin tmax, E) | ∀ t, γ t ∈ closedBall x₀ a} =
          ⋂ t : Icc tmin tmax, (fun γ : C(Icc tmin tmax, E) ↦ γ t) ⁻¹' closedBall x₀ a := by
        ext γ; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
    exact h1.inter h2
  have hC_conv : Convex ℝ Cset := by
    intro γ₁ hγ₁ γ₂ hγ₂ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨?_, fun t ↦ ?_⟩
    · simp only [add_apply, smul_apply, hγ₁.1, hγ₂.1, ← add_smul,
        hsum, one_smul]
    · simp only [add_apply, smul_apply]
      exact convex_closedBall x₀ a (hγ₁.2 t) (hγ₂.2 t) hc₁ hc₂ hsum
  have hC_ne : Cset.Nonempty :=
    ⟨ContinuousMap.const _ x₀, rfl, fun _ ↦ mem_closedBall_self ha⟩
  have hP_maps : MapsTo P Cset Cset := fun γ _ ↦ ⟨hP_t₀ γ, hP_ball γ⟩
  have hP_cont : Continuous P := by
    rw [Metric.continuous_iff]
    intro γ ε hε
    have hK_prod : IsCompact (Icc tmin tmax ×ˢ closedBall x₀ a) :=
      isCompact_Icc.prod (isCompact_closedBall x₀ a)
    have huc := hK_prod.uniformContinuousOn_of_continuous hf_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    let ε' : ℝ := ε / (tmax - tmin + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨δ, hδ, huc_δ⟩ := huc ε' hε'
    refine ⟨δ / 2, half_pos hδ, fun γ' hdist ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    rw [dist_eq_norm]
    have hsub : P γ' t - P γ t = ∫ τ in t₀..t.val, (f τ (extCurve γ' τ) - f τ (extCurve γ τ)) := by
      simp only [P, ContinuousMap.coe_mk, picard_apply, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub (hint γ' t) (hint γ t)).symm
    rw [hsub]
    have hbound_int : ‖∫ τ in t₀..t.val, (f τ (extCurve γ' τ) - f τ (extCurve γ τ))‖ ≤
        ε' * |t.val - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc tmin tmax := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ t.property) hτ
      have hdist_ret : dist (τ, extCurve γ' τ) (τ, extCurve γ τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have hd1 : dist (γ' (projIcc tmin tmax hle τ)) (γ (projIcc tmin tmax hle τ)) < δ / 2 :=
          (ContinuousMap.dist_apply_le_dist _).trans_lt hdist
        calc dist (extCurve γ' τ) (extCurve γ τ)
          _ ≤ (2 : ℝ≥0) * dist (γ' (projIcc tmin tmax hle τ)) (γ (projIcc tmin tmax hle τ)) :=
            hret_lip.dist_le_mul _ _
          _ < 2 * (δ / 2) := by rw [NNReal.coe_ofNat]; linarith
          _ = δ := by ring
      rw [← dist_eq_norm]
      exact (huc_δ (τ, extCurve γ' τ) ⟨hτ', hext_mem γ' τ⟩
        (τ, extCurve γ τ) ⟨hτ', hext_mem γ τ⟩ hdist_ret).le
    have habs_le : |t.val - t₀| ≤ tmax - tmin :=
      abs_sub_le_iff.mpr ⟨by linarith [t.property.2, ht₀.1], by linarith [t.property.1, ht₀.2]⟩
    calc ‖∫ τ in t₀..t.val, (f τ (extCurve γ' τ) - f τ (extCurve γ τ))‖
      _ ≤ ε' * |t.val - t₀| := hbound_int
      _ ≤ ε' * (tmax - tmin) := mul_le_mul_of_nonneg_left habs_le hε'.le
      _ < ε' * (tmax - tmin + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hP_compact : IsCompact (closure (P '' Cset)) := by
    have hequi : Equicontinuous (fun γ : Cset ↦ ⇑(P γ.val)) :=
      (LipschitzWith.uniformEquicontinuous (fun γ : Cset ↦ ⇑(P γ.val)) Lnn
        fun γ ↦ hlip_pic γ.val).equicontinuous
    have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := fun γ : Cset ↦ P γ.val) hequi
      (fun t ↦ ⟨closedBall x₀ a, isCompact_closedBall x₀ a, fun γ ↦ hP_ball γ.val t⟩)
    have himg : P '' Cset = range (fun γ : Cset ↦ P γ.val) := image_eq_range P Cset
    rwa [himg]
  obtain ⟨γ, hγC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hC_closed hC_conv hC_ne hP_cont.continuousOn hP_maps hP_compact
  let α : ℝ → E := fun t ↦ γ (projIcc tmin tmax hle t)
  have hα_cont : Continuous α := γ.continuous.comp continuous_projIcc
  have hα_t₀ : α t₀ = x₀ := by
    change γ (projIcc tmin tmax hle t₀) = x₀; rw [projIcc_of_mem hle ht₀]; exact hγC.1
  have hα_ball (t : ℝ) : α t ∈ closedBall x₀ a := hγC.2 _
  have hext_eq : extCurve γ = α :=
    funext fun t ↦ TauCeti.centeredRadialRetraction_of_mem_closedBall (hα_ball t)
  refine ⟨α, hα_cont, hα_t₀, fun t _ ↦ hα_ball t, fun s hs ↦ ?_⟩
  have hs' : P γ ⟨s, hs⟩ = γ ⟨s, hs⟩ := congrArg (· ⟨s, hs⟩) hfix.eq
  simpa only [P, ContinuousMap.coe_mk, hext_eq, α, projIcc_of_mem hle hs] using hs'.symm

/-- **Cauchy–Peano local existence theorem** on a proper real normed space: if `f : ℝ → E → E` is
jointly continuous and bounded in norm by `L ≥ 0` on `Icc tmin tmax ×ˢ closedBall x₀ a` with
`t₀ ∈ Icc tmin tmax`, `0 ≤ a`, and `L * max (tmax - t₀) (t₀ - tmin) ≤ a`, then there exists a
continuous curve `α : ℝ → E` with `α t₀ = x₀` staying in `closedBall x₀ a` on `Icc tmin tmax` and
satisfying `HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t` for every `t ∈ Icc tmin tmax`. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
    {f : ℝ → E → E} {tmin tmax t₀ a L : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc tmin tmax) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα_cont, hα_t₀, hα_ball, hα_pic⟩ :=
    exists_eq_forall_mem_Icc_eq_picard_of_continuousOn ht₀ ha hL hmul hf_cont hf_bound
  refine ⟨α, hα_cont, hα_t₀, hα_ball, fun t ht ↦ ?_⟩
  exact (hasDerivWithinAt_picard_Icc ht₀ hf_cont hα_cont.continuousOn hα_ball x₀ ht).congr
    hα_pic (hα_pic t ht)

/-- Integral-curve formulation of the Cauchy–Peano local existence theorem on `Icc tmin tmax`. -/
theorem exists_isIntegralCurveOn_Icc_of_continuousOn
    {f : ℝ → E → E} {tmin tmax t₀ a L : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc tmin tmax) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      IsIntegralCurveOn α f (Icc tmin tmax) :=
  exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn ht₀ ha hL hmul hf_cont hf_bound

/-- Interior `HasDerivAt` consequence of the Cauchy–Peano local existence theorem: on the open
interval `Ioo tmin tmax`, the Cauchy–Peano solution has ordinary two-sided derivative
`f t (α t)`. -/
theorem exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn
    {f : ℝ → E → E} {tmin tmax t₀ a L : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc tmin tmax) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Ioo tmin tmax, HasDerivAt α (f t (α t)) t := by
  obtain ⟨α, hα_cont, hα_t₀, hα_ball, hα_deriv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn ht₀ ha hL hmul hf_cont hf_bound
  refine ⟨α, hα_cont, hα_t₀, hα_ball, fun t ht ↦ ?_⟩
  exact (hα_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Local neighborhood version of the Cauchy–Peano existence theorem: if `uncurry f` is continuous
on a neighborhood of `(t₀, x₀)` in `ℝ × E`, then `f` admits a local integral curve passing through
`x₀` at time `t₀`. -/
theorem exists_isIntegralCurveAt_of_continuousAt_uncurry
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {s : Set (ℝ × E)}
    (hs : s ∈ 𝓝 (t₀, x₀)) (hf : ContinuousOn (uncurry f) s) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ IsIntegralCurveAt α f t₀ := by
  have hcont_at : ContinuousAt (uncurry f) (t₀, x₀) := hf.continuousAt hs
  have hbdd_nhds : {p : ℝ × E | ‖uncurry f p‖ ≤ ‖f t₀ x₀‖ + 1} ∈ 𝓝 (t₀, x₀) :=
    hcont_at.norm.eventually (ge_mem_nhds (by dsimp [uncurry]; linarith))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hbdd_nhds)
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hbox_sub : Icc (t₀ - r) (t₀ + r) ×ˢ closedBall x₀ r ⊆ ball (t₀, x₀) δ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_ball, Prod.dist_eq]
    have ht_dist : dist t t₀ ≤ r :=
      Real.dist_eq t t₀ ▸ abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hx_dist : dist x x₀ ≤ r := mem_closedBall.mp hx
    exact (max_le ht_dist hx_dist).trans_lt (half_lt_self hδ)
  let L : ℝ := ‖f t₀ x₀‖ + 1
  have hL_pos : 0 < L := by positivity
  let ε : ℝ := min r (r / L)
  have hε_pos : 0 < ε := lt_min hr (div_pos hr hL_pos)
  have hε_le_r : ε ≤ r := min_le_left _ _
  have hsub_ε : Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ r ⊆
      Icc (t₀ - r) (t₀ + r) ×ˢ closedBall x₀ r :=
    prod_subset_prod_left (Icc_subset_Icc (by linarith) (by linarith))
  have hf_cont_ε : ContinuousOn (uncurry f) (Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ r) :=
    hf.mono fun p hp ↦ (hsub (hbox_sub (hsub_ε hp))).1
  have hf_bound_ε : ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ x ∈ closedBall x₀ r, ‖f t x‖ ≤ L := by
    intro t ht x hx
    have hmem : (t, x) ∈ Icc (t₀ - ε) (t₀ + ε) ×ˢ closedBall x₀ r := ⟨ht, hx⟩
    exact (hsub (hbox_sub (hsub_ε hmem))).2
  have ht₀_mem : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hmul : L * max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) ≤ r := by
    have hmax : max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) = ε := by
      rw [show t₀ + ε - t₀ = ε by ring, show t₀ - (t₀ - ε) = ε by ring, max_self]
    rw [hmax]
    calc L * ε ≤ L * (r / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = r := mul_div_cancel₀ r hL_pos.ne'
  obtain ⟨α, hα_cont, hα_t₀, -, hα_ic⟩ :=
    exists_isIntegralCurveOn_Icc_of_continuousOn ht₀_mem hr.le hL_pos.le hmul hf_cont_ε hf_bound_ε
  refine ⟨α, hα_cont, hα_t₀, hα_ic.isIntegralCurveAt ?_⟩
  exact Icc_mem_nhds (by linarith) (by linarith)

/-- Autonomous neighborhood version of the Cauchy–Peano local existence theorem: if `g : E → E` is
continuous on a neighborhood of `x₀` in a proper real normed space `E`, then for every initial time
`t₀ : ℝ`, `x' = g(x)` admits a local integral curve with `α t₀ = x₀`. -/
theorem exists_isIntegralCurveAt_of_continuousAt
    {g : E → E} {x₀ : E} {u : Set E} (hu : u ∈ 𝓝 x₀) (hg : ContinuousOn g u) (t₀ : ℝ) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧ IsIntegralCurveAt α (fun _ ↦ g) t₀ := by
  have hprod : univ ×ˢ u ∈ 𝓝 (t₀, x₀) := prod_mem_nhds univ_mem hu
  have hg_prod : ContinuousOn (uncurry fun _ : ℝ ↦ g) (univ ×ˢ u) :=
    hg.comp continuousOn_snd fun _ hp ↦ hp.2
  exact exists_isIntegralCurveAt_of_continuousAt_uncurry hprod hg_prod

end PeanoProper

/-! ## One-Sided Lipschitz and Dissipative Vector Fields on Real Inner Product Spaces -/

section OneSidedLipschitzDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map `g : E → E` on a real inner product space is **one-sided Lipschitz** with real constant
`L : ℝ` (of arbitrary sign) on a subset `s : Set E` if
`⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2` for all `x, y ∈ s`. -/
def IsOneSidedLipschitzOn (g : E → E) (L : ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2

/-- Defining equality for `ODE.IsOneSidedLipschitzOn`. -/
theorem isOneSidedLipschitzOn_def (g : E → E) (L : ℝ) (s : Set E) :
    IsOneSidedLipschitzOn g L s = (∀ x ∈ s, ∀ y ∈ s, ⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2) := rfl

/-- Equivalence unfolding `ODE.IsOneSidedLipschitzOn` to its pointwise inner-product inequality on
`s`. -/
@[grind =]
theorem isOneSidedLipschitzOn_iff {g : E → E} {L : ℝ} {s : Set E} :
    IsOneSidedLipschitzOn g L s ↔ ∀ x ∈ s, ∀ y ∈ s, ⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2 := Iff.rfl

/-- A map `g : E → E` on a real inner product space is **dissipative** on `s : Set E` if it is
one-sided Lipschitz with constant `0` on `s`, i.e., `⟪g x - g y, x - y⟫ ≤ 0` for all `x, y ∈ s`. -/
def IsDissipativeOn (g : E → E) (s : Set E) : Prop := IsOneSidedLipschitzOn g 0 s

/-- Defining equality for `ODE.IsDissipativeOn` as `0`-one-sided Lipschitz continuity. -/
theorem isDissipativeOn_def (g : E → E) (s : Set E) :
    IsDissipativeOn g s = IsOneSidedLipschitzOn g 0 s := rfl

/-- Equivalence unfolding `ODE.IsDissipativeOn` to its pointwise nonpositive inner-product
inequality on `s`. -/
@[grind =]
theorem isDissipativeOn_iff {g : E → E} {s : Set E} :
    IsDissipativeOn g s ↔ ∀ x ∈ s, ∀ y ∈ s, ⟪g x - g y, x - y⟫ ≤ 0 := by
  simp [isDissipativeOn_def, isOneSidedLipschitzOn_iff]

/-- Equivalence between `ODE.IsDissipativeOn g s` and `ODE.IsOneSidedLipschitzOn g 0 s`. -/
theorem isDissipativeOn_iff_isOneSidedLipschitzOn_zero {g : E → E} {s : Set E} :
    IsDissipativeOn g s ↔ IsOneSidedLipschitzOn g 0 s := Iff.rfl

/-- Monotonicity of `ODE.IsOneSidedLipschitzOn` in the one-sided Lipschitz constant `L`. -/
theorem IsOneSidedLipschitzOn.mono_const {g : E → E} {L₁ L₂ : ℝ} {s : Set E}
    (h : IsOneSidedLipschitzOn g L₁ s) (hL : L₁ ≤ L₂) : IsOneSidedLipschitzOn g L₂ s :=
  fun x hx y hy ↦ (h x hx y hy).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))

/-- Antitonicity of `ODE.IsOneSidedLipschitzOn` with respect to domain inclusion. -/
theorem IsOneSidedLipschitzOn.mono_set {g : E → E} {L : ℝ} {s₁ s₂ : Set E}
    (h : IsOneSidedLipschitzOn g L s₂) (hs : s₁ ⊆ s₂) : IsOneSidedLipschitzOn g L s₁ :=
  fun x hx y hy ↦ h x (hs hx) y (hs hy)

/-- Restriction of a dissipative map to a smaller subset. -/
theorem IsDissipativeOn.mono {g : E → E} {s₁ s₂ : Set E}
    (h : IsDissipativeOn g s₂) (hs : s₁ ⊆ s₂) : IsDissipativeOn g s₁ :=
  IsOneSidedLipschitzOn.mono_set h hs

/-- Every dissipative map on `s` is one-sided Lipschitz on `s` with any constant `L ≥ 0`. -/
theorem IsDissipativeOn.isOneSidedLipschitzOn {g : E → E} {s : Set E}
    (h : IsDissipativeOn g s) {L : ℝ} (hL : 0 ≤ L) : IsOneSidedLipschitzOn g L s :=
  IsOneSidedLipschitzOn.mono_const h hL

/-- Every map is vacuously one-sided Lipschitz on the empty set. -/
theorem isOneSidedLipschitzOn_empty (g : E → E) (L : ℝ) : IsOneSidedLipschitzOn g L ∅ := by
  simp [isOneSidedLipschitzOn_iff]

/-- Every map is vacuously dissipative on the empty set. -/
theorem isDissipativeOn_empty (g : E → E) : IsDissipativeOn g ∅ := by
  simp [isDissipativeOn_iff]

/-- Every constant vector field is dissipative on any subset `s`. -/
theorem isDissipativeOn_const (c : E) (s : Set E) : IsDissipativeOn (fun _ : E ↦ c) s := by
  simp [isDissipativeOn_iff]

/-- Constant vector fields are one-sided Lipschitz with any nonnegative constant `L ≥ 0`. -/
theorem isOneSidedLipschitzOn_const (c : E) {L : ℝ} (hL : 0 ≤ L) (s : Set E) :
    IsOneSidedLipschitzOn (fun _ : E ↦ c) L s :=
  (isDissipativeOn_const c s).isOneSidedLipschitzOn hL

/-- The identity map on `E` is one-sided Lipschitz with constant `1` on any subset `s`. -/
theorem isOneSidedLipschitzOn_id (s : Set E) : IsOneSidedLipschitzOn (id : E → E) 1 s := by
  intro x _ y _; simp

/-- The scalar multiple `x ↦ c • x` is one-sided Lipschitz with constant `c` (of any sign). -/
theorem isOneSidedLipschitzOn_smul_id (c : ℝ) (s : Set E) :
    IsOneSidedLipschitzOn (fun x : E ↦ c • x) c s := by
  intro x _ y _; rw [← smul_sub, inner_smul_left]; simp

/-- Pointwise sums of one-sided Lipschitz maps add their one-sided Lipschitz constants. -/
theorem IsOneSidedLipschitzOn.add {g₁ g₂ : E → E} {L₁ L₂ : ℝ} {s : Set E}
    (h₁ : IsOneSidedLipschitzOn g₁ L₁ s) (h₂ : IsOneSidedLipschitzOn g₂ L₂ s) :
    IsOneSidedLipschitzOn (fun x ↦ g₁ x + g₂ x) (L₁ + L₂) s := by
  intro x hx y hy
  have hsub : (g₁ x + g₂ x) - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by abel
  rw [hsub, inner_add_left, add_mul]
  exact add_le_add (h₁ x hx y hy) (h₂ x hx y hy)

/-- Pointwise sums of dissipative maps on `s` remain dissipative on `s`. -/
theorem IsDissipativeOn.add {g₁ g₂ : E → E} {s : Set E}
    (h₁ : IsDissipativeOn g₁ s) (h₂ : IsDissipativeOn g₂ s) :
    IsDissipativeOn (fun x ↦ g₁ x + g₂ x) s := by
  simpa only [isDissipativeOn_iff_isOneSidedLipschitzOn_zero, add_zero] using
    IsOneSidedLipschitzOn.add h₁ h₂

/-- Scaling a one-sided Lipschitz map by `c ≥ 0` scales its constant by `c`. -/
theorem IsOneSidedLipschitzOn.smul {g : E → E} {L c : ℝ} {s : Set E}
    (h : IsOneSidedLipschitzOn g L s) (hc : 0 ≤ c) :
    IsOneSidedLipschitzOn (fun x ↦ c • g x) (c * L) s := fun x hx y hy ↦ by
  rw [← smul_sub, inner_smul_left, conj_trivial, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx y hy) hc

/-- Scaling a dissipative map by `c ≥ 0` preserves dissipativity. -/
theorem IsDissipativeOn.smul {g : E → E} {c : ℝ} {s : Set E}
    (h : IsDissipativeOn g s) (hc : 0 ≤ c) : IsDissipativeOn (fun x ↦ c • g x) s := by
  simpa only [isDissipativeOn_iff_isOneSidedLipschitzOn_zero, mul_zero] using
    IsOneSidedLipschitzOn.smul h hc

/-- Subtracting `μ • id` shifts the one-sided Lipschitz constant from `L` to `L - μ`. -/
theorem IsOneSidedLipschitzOn.sub_smul_id {g : E → E} {L μ : ℝ} {s : Set E}
    (h : IsOneSidedLipschitzOn g L s) : IsOneSidedLipschitzOn (fun x ↦ g x - μ • x) (L - μ) s := by
  simpa only [sub_eq_add_neg, neg_smul] using h.add (isOneSidedLipschitzOn_smul_id (-μ) s)

/-- Negating a monotone operator (`⟪m x - m y, x - y⟫ ≥ 0` on `s`) yields a dissipative vector
field on `s`. -/
theorem isDissipativeOn_neg_iff {m : E → E} {s : Set E} :
    IsDissipativeOn (fun x ↦ -m x) s ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪m x - m y, x - y⟫ := by
  rw [isDissipativeOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  have hneg : -m x - -m y = -(m x - m y) := by abel
  rw [hneg, inner_neg_left, neg_nonpos]

end OneSidedLipschitzDefs

/-- Every `K`-Lipschitz map on a subset `s` of a real inner product space is one-sided Lipschitz on
`s` with constant `K`. -/
theorem _root_.LipschitzOnWith.isOneSidedLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {K : ℝ≥0} {s : Set E} (hg : LipschitzOnWith K g s) :
    IsOneSidedLipschitzOn g K s := by
  intro x hx y hy
  calc ⟪g x - g y, x - y⟫
    _ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ ((K : ℝ) * ‖x - y‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (hg.norm_sub_le hx hy) (norm_nonneg _)
    _ = (K : ℝ) * ‖x - y‖ ^ 2 := by ring

/-- Every globally `K`-Lipschitz map on a real inner product space is one-sided Lipschitz with
constant `K` on any subset `s`. -/
theorem _root_.LipschitzWith.isOneSidedLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → E} {K : ℝ≥0}
    (hg : LipschitzWith K g) (s : Set E) : IsOneSidedLipschitzOn g K s :=
  hg.lipschitzOnWith.isOneSidedLipschitzOn

/-! ## Trajectory Contraction, Uniqueness, and Equilibrium Stability -/

section DissipativeTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-sided Lipschitz perturbed trajectory bound**: if `v t` is one-sided Lipschitz with real
constant `L` (of any sign!) on `s t` for every `t ∈ Ico a b`, and `x, y : ℝ → E` are continuous on
`Icc a b` with right derivatives `x' t`, `y' t` on `Ico a b` having defects at most `εx` and `εy`
from `v t (x t)` and `v t (y t)`, staying in `s t` on `Ico a b`, and satisfying
`‖x a - y a‖ ≤ δ`, then `‖x t - y t‖ ≤ gronwallBound δ L (εx + εy) (t - a)` for all
`t ∈ Icc a b`. -/
theorem norm_sub_le_gronwallBound_of_isOneSidedLipschitzOn
    {v : ℝ → E → E} {s : ℝ → Set E} {L εx εy δ a b : ℝ} {x y x' y' : ℝ → E}
    (hv : ∀ t ∈ Ico a b, IsOneSidedLipschitzOn (v t) L (s t)) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (x' t) (Ici t) t)
    (hx_err : ∀ t ∈ Ico a b, ‖x' t - v t (x t)‖ ≤ εx) (hxs : ∀ t ∈ Ico a b, x t ∈ s t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hy_err : ∀ t ∈ Ico a b, ‖y' t - v t (y t)‖ ≤ εy) (hys : ∀ t ∈ Ico a b, y t ∈ s t)
    (ha : ‖x a - y a‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound δ L (εx + εy) (t - a) := by
  let w : ℝ → E := fun t ↦ x t - y t
  let φ : ℝ → ℝ := fun t ↦ ‖w t‖
  let φ' : ℝ → ℝ := fun t ↦ L * φ t + (εx + εy)
  have hφ_cont : ContinuousOn φ (Icc a b) := continuous_norm.comp_continuousOn (hx.sub hy)
  refine le_gronwallBound_of_liminf_deriv_right_le (f := φ) (f' := φ') hφ_cont ?_ ha
    (fun t _ ↦ le_rfl)
  intro t ht r hr
  have hw_deriv : HasDerivWithinAt w (x' t - y' t) (Ici t) t := (hx' t ht).sub (hy' t ht)
  by_cases hwt : w t = 0
  · have hxy : x t = y t := sub_eq_zero.mp hwt
    have hφt : φ t = 0 := by simp [φ, hwt]
    have hnorm_w' : ‖x' t - y' t‖ ≤ εx + εy := by
      have hdecomp : x' t - y' t = (x' t - v t (x t)) - (y' t - v t (y t)) := by rw [hxy]; abel
      rw [hdecomp]
      exact (norm_sub_le _ _).trans (add_le_add (hx_err t ht) (hy_err t ht))
    have hr' : ‖x' t - y' t‖ < r :=
      hnorm_w'.trans_lt (by simpa only [φ', hφt, mul_zero, zero_add] using hr)
    exact hw_deriv.liminf_right_slope_norm_le hr'
  · have hpos : 0 < ‖w t‖ := norm_pos_iff.mpr hwt
    have hd_φ : HasDerivWithinAt φ (⟪x' t - y' t, w t⟫ / ‖w t‖) (Ici t) t :=
      ((TauCeti.hasFDerivAt_norm_of_ne hwt).comp_hasDerivWithinAt t hw_deriv).congr_deriv <| by
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_comm (w t), inv_mul_eq_div]
    have hinner : ⟪x' t - y' t, w t⟫ ≤ L * ‖w t‖ ^ 2 + (εx + εy) * ‖w t‖ := by
      have hsplit : x' t - y' t =
          (v t (x t) - v t (y t)) + (x' t - v t (x t)) - (y' t - v t (y t)) := by abel
      rw [hsplit, inner_sub_left, inner_add_left]
      have h1 : ⟪v t (x t) - v t (y t), w t⟫ ≤ L * ‖w t‖ ^ 2 :=
        hv t ht (x t) (hxs t ht) (y t) (hys t ht)
      have h2 : ⟪x' t - v t (x t), w t⟫ ≤ εx * ‖w t‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_err t ht) hpos.le)
      have h3 : -⟪y' t - v t (y t), w t⟫ ≤ εy * ‖w t‖ := by
        rw [← inner_neg_left]
        exact (real_inner_le_norm _ _).trans
          (norm_neg (y' t - v t (y t)) ▸ mul_le_mul_of_nonneg_right (hy_err t ht) hpos.le)
      linarith
    have hdiv : ⟪x' t - y' t, w t⟫ / ‖w t‖ ≤ φ' t :=
      (div_le_iff₀ hpos).mpr (hinner.trans_eq (by dsimp [φ', φ]; ring))
    have hslope := hd_φ.liminf_right_slope_le (hdiv.trans_lt hr)
    simpa only [slope_def_field, div_eq_inv_mul] using hslope

/-- **Exact-solution exponential growth/contraction bound** under a one-sided Lipschitz condition of
arbitrary real constant `L`: for exact right-differentiable solutions `x, y` on `Icc a b`,
`‖x t - y t‖ ≤ ‖x a - y a‖ * exp (L * (t - a))` for every `t ∈ Icc a b`. When `L = 0`
(dissipative), trajectories are nonexpansive; when `L < 0` (strongly dissipative), trajectories
contract exponentially. -/
theorem norm_sub_le_mul_exp_of_isOneSidedLipschitzOn
    {v : ℝ → E → E} {s : ℝ → Set E} {L a b : ℝ} {x y : ℝ → E}
    (hv : ∀ t ∈ Ico a b, IsOneSidedLipschitzOn (v t) L (s t)) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ico a b, x t ∈ s t) (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (hys : ∀ t ∈ Ico a b, y t ∈ s t) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ ‖x a - y a‖ * Real.exp (L * (t - a)) := by
  intro t ht
  have h := norm_sub_le_gronwallBound_of_isOneSidedLipschitzOn (εx := 0) (εy := 0) hv hx hx'
    (fun _ _ ↦ by simp) hxs hy hy' (fun _ _ ↦ by simp) hys le_rfl t ht
  rwa [add_zero, gronwallBound_ε0] at h

/-- **Forward ODE uniqueness under a one-sided Lipschitz condition** on `Icc a b`: two continuous
curves `x, y` on `Icc a b` with right derivatives `v t (x t)` and `v t (y t)` on `Ico a b` that
agree at the left endpoint `a` coincide on all of `Icc a b`, without any upper Lipschitz bound on
`v`. -/
theorem solution_unique_of_isOneSidedLipschitzOn
    {v : ℝ → E → E} {s : ℝ → Set E} {L a b : ℝ} {x y : ℝ → E}
    (hv : ∀ t ∈ Ico a b, IsOneSidedLipschitzOn (v t) L (s t)) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ico a b, x t ∈ s t) (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (hys : ∀ t ∈ Ico a b, y t ∈ s t) (ha : x a = y a) :
    EqOn x y (Icc a b) := by
  intro t ht
  have h := norm_sub_le_mul_exp_of_isOneSidedLipschitzOn hv hx hx' hxs hy hy' hys t ht
  rw [ha, sub_self, norm_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Forward uniqueness on `Ici t₀` under a one-sided Lipschitz condition. -/
theorem solution_unique_of_isOneSidedLipschitzOn_Ici
    {v : ℝ → E → E} {s : ℝ → Set E} {L t₀ : ℝ} {x y : ℝ → E}
    (hv : ∀ t ∈ Ici t₀, IsOneSidedLipschitzOn (v t) L (s t)) (hx : ContinuousOn x (Ici t₀))
    (hx' : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxs : ∀ t ∈ Ici t₀, x t ∈ s t) (hy : ContinuousOn y (Ici t₀))
    (hy' : ∀ t ∈ Ici t₀, HasDerivWithinAt y (v t (y t)) (Ici t) t)
    (hys : ∀ t ∈ Ici t₀, y t ∈ s t) (ht₀ : x t₀ = y t₀) :
    EqOn x y (Ici t₀) := by
  intro t ht
  exact solution_unique_of_isOneSidedLipschitzOn (b := t) (fun τ hτ ↦ hv τ hτ.1)
    (hx.mono Icc_subset_Ici_self) (fun τ hτ ↦ hx' τ hτ.1) (fun τ hτ ↦ hxs τ hτ.1)
    (hy.mono Icc_subset_Ici_self) (fun τ hτ ↦ hy' τ hτ.1) (fun τ hτ ↦ hys τ hτ.1) ht₀ ⟨ht, le_rfl⟩

/-- Forward uniqueness on `[t₀, b)` inside an open interval `Ioo a b` under a one-sided Lipschitz
condition. Note that unlike two-sided Lipschitz conditions, one-sided dissipativity is inherently
time-oriented (backward uniqueness can fail as distinct trajectories merge in forward time). -/
theorem solution_unique_of_isOneSidedLipschitzOn_Ioo
    {v : ℝ → E → E} {s : ℝ → Set E} {L a b t₀ : ℝ} {x y : ℝ → E}
    (hv : ∀ t ∈ Ioo a b, IsOneSidedLipschitzOn (v t) L (s t)) (ht₀ : t₀ ∈ Ioo a b)
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t (x t)) t ∧ x t ∈ s t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (v t (y t)) t ∧ y t ∈ s t) (heq : x t₀ = y t₀) :
    EqOn x y (Ico t₀ b) := by
  intro t ht
  have hsub : Icc t₀ t ⊆ Ioo a b :=
    fun τ hτ ↦ ⟨lt_of_lt_of_le ht₀.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  exact solution_unique_of_isOneSidedLipschitzOn
    (fun τ hτ ↦ hv τ (hsub (Ico_subset_Icc_self hτ)))
    (HasDerivAt.continuousOn fun τ hτ ↦ (hx τ (hsub hτ)).1)
    (fun τ hτ ↦ (hx τ (hsub (Ico_subset_Icc_self hτ))).1.hasDerivWithinAt)
    (fun τ hτ ↦ (hx τ (hsub (Ico_subset_Icc_self hτ))).2)
    (HasDerivAt.continuousOn fun τ hτ ↦ (hy τ (hsub hτ)).1)
    (fun τ hτ ↦ (hy τ (hsub (Ico_subset_Icc_self hτ))).1.hasDerivWithinAt)
    (fun τ hτ ↦ (hy τ (hsub (Ico_subset_Icc_self hτ))).2)
    heq ⟨ht.1, le_rfl⟩

/-- Global forward uniqueness on `Ici t₀` for everywhere-differentiable global solutions of a
one-sided Lipschitz ODE on `E`. -/
theorem solution_unique_of_isOneSidedLipschitzOn_univ
    {v : ℝ → E → E} {s : ℝ → Set E} {L t₀ : ℝ} {x y : ℝ → E}
    (hv : ∀ t, IsOneSidedLipschitzOn (v t) L (s t))
    (hx : ∀ t, HasDerivAt x (v t (x t)) t ∧ x t ∈ s t)
    (hy : ∀ t, HasDerivAt y (v t (y t)) t ∧ y t ∈ s t) (heq : x t₀ = y t₀) :
    EqOn x y (Ici t₀) :=
  solution_unique_of_isOneSidedLipschitzOn_Ici (fun t _ ↦ hv t)
    (HasDerivAt.continuousOn fun t _ ↦ (hx t).1) (fun t _ ↦ (hx t).1.hasDerivWithinAt)
    (fun t _ ↦ (hx t).2) (HasDerivAt.continuousOn fun t _ ↦ (hy t).1)
    (fun t _ ↦ (hy t).1.hasDerivWithinAt) (fun t _ ↦ (hy t).2) heq

/-! ### Strong Dissipativity and Exponential Equilibrium Stability -/

/-- **Uniqueness of equilibrium under strong dissipativity**: if `g : E → E` is one-sided Lipschitz
with constant `-μ < 0` (`0 < μ`) on `s`, then `g` has at most one zero in `s`. -/
theorem eq_of_isOneSidedLipschitzOn_neg_of_apply_eq_zero
    {g : E → E} {s : Set E} {μ : ℝ} {xStar y : E} (hg : IsOneSidedLipschitzOn g (-μ) s)
    (hμ : 0 < μ) (hxStar_mem : xStar ∈ s) (hxStar : g xStar = 0) (hy_mem : y ∈ s) (hy : g y = 0) :
    y = xStar := by
  have h := hg y hy_mem xStar hxStar_mem
  rw [hy, hxStar, sub_self, inner_zero_left] at h
  have hsq_nonpos : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_zero : ‖y - xStar‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- **Exponential contraction toward an equilibrium** for a strongly dissipative autonomous ODE: if
`g : E → E` satisfies `IsOneSidedLipschitzOn g (-μ) univ` with `g xStar = 0`, and `x : ℝ → E` is
continuous on `Ici t₀` with right derivative `g (x t)` for every `t ≥ t₀`, then
`‖x t - xStar‖ ≤ ‖x t₀ - xStar‖ * exp (-μ * (t - t₀))` for all `t ≥ t₀`. -/
theorem norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn
    {g : E → E} {μ t₀ : ℝ} {xStar : E} {x : ℝ → E} (hg : IsOneSidedLipschitzOn g (-μ) univ)
    (hxStar : g xStar = 0) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (g (x t)) (Ici t) t) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - xStar‖ ≤ ‖x t₀ - xStar‖ * Real.exp (-μ * (t - t₀)) := by
  have hy_deriv : ∀ τ ∈ Ico t₀ t, HasDerivWithinAt (fun _ : ℝ ↦ xStar) (g xStar) (Ici τ) τ :=
    fun τ _ ↦ hxStar ▸ hasDerivWithinAt_const τ (Ici τ) xStar
  exact norm_sub_le_mul_exp_of_isOneSidedLipschitzOn (v := fun _ ↦ g) (s := fun _ ↦ univ)
    (fun _ _ ↦ hg) (hx_cont.mono Icc_subset_Ici_self) (fun τ hτ ↦ hx_deriv τ hτ.1)
    (fun _ _ ↦ mem_univ _) continuousOn_const hy_deriv (fun _ _ ↦ mem_univ _) t ⟨ht, le_rfl⟩

/-- **Global exponential asymptotic stability of equilibrium**: under strong dissipativity
`IsOneSidedLipschitzOn g (-μ) univ` with `0 < μ` and equilibrium `g xStar = 0`, every forward
trajectory `x : ℝ → E` on `Ici t₀` converges to `xStar` as `t → +∞`. -/
theorem tendsto_equilibrium_of_isOneSidedLipschitzOn
    {g : E → E} {μ t₀ : ℝ} {xStar : E} {x : ℝ → E} (hg : IsOneSidedLipschitzOn g (-μ) univ)
    (hμ : 0 < μ) (hxStar : g xStar = 0) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (g (x t)) (Ici t) t) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp_zero : Tendsto (fun t : ℝ ↦ ‖x t₀ - xStar‖ * Real.exp (-μ * (t - t₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -μ * (t - t₀)) atTop atBot :=
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul ‖x t₀ - xStar‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn hg hxStar hx_cont hx_deriv ht

end DissipativeTrajectories

/-! ## Non-Lipschitz Cubic Dissipation and `[Nontrivial]` Separation Witnesses -/

section CubicWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **cubic dissipative vector field** `g(x) = -‖x‖² • x` on a real normed space `E`: globally
smooth and dissipative (`0`-one-sided Lipschitz) on every real inner product space, yet not
globally `K`-Lipschitz for any `K ≥ 0` whenever `E` is nontrivial. -/
def cubicDissipativeField (x : E) : E := -(‖x‖ ^ 2) • x

/-- Defining equality for `ODE.cubicDissipativeField`. -/
theorem cubicDissipativeField_def (x : E) : cubicDissipativeField x = -(‖x‖ ^ 2) • x := rfl

/-- Pointwise evaluation formula for `ODE.cubicDissipativeField`. -/
@[simp, grind =]
theorem cubicDissipativeField_apply (x : E) : cubicDissipativeField x = -(‖x‖ ^ 2) • x := rfl

/-- `ODE.cubicDissipativeField` vanishes at the origin. -/
theorem cubicDissipativeField_zero : cubicDissipativeField (0 : E) = 0 := by simp

/-- `ODE.cubicDissipativeField` is odd (`g(-x) = -g(x)`). -/
theorem cubicDissipativeField_neg (x : E) :
    cubicDissipativeField (-x) = -cubicDissipativeField x := by simp [neg_smul]

/-- Cubic homogeneity `g(c • x) = c³ • g(x)` of `ODE.cubicDissipativeField`. -/
theorem cubicDissipativeField_smul (c : ℝ) (x : E) :
    cubicDissipativeField (c • x) = c ^ 3 • cubicDissipativeField x := by
  rw [cubicDissipativeField_apply, cubicDissipativeField_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, neg_smul, neg_smul, smul_neg, smul_smul, smul_smul]
  have hmul : c ^ 2 * ‖x‖ ^ 2 * c = c ^ 3 * ‖x‖ ^ 2 := by ring
  rw [hmul]

/-- The norm of `ODE.cubicDissipativeField x` equals `‖x‖ ^ 3`. -/
theorem norm_cubicDissipativeField (x : E) :
    ‖cubicDissipativeField x‖ = ‖x‖ ^ 3 := by
  simp only [cubicDissipativeField_apply, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  ring

/-- The cubic vector field `x ↦ -(‖x‖ ^ 2) • x` is dissipative (`0`-one-sided Lipschitz) on the
entire real inner product space `E`. -/
theorem isDissipativeOn_cubicDissipativeField :
    IsDissipativeOn (cubicDissipativeField (E := E)) univ := by
  rw [isDissipativeOn_iff]
  intro x _ y _
  rw [cubicDissipativeField_apply, cubicDissipativeField_apply,
    inner_sub_left, inner_sub_right, inner_sub_right, neg_smul, neg_smul,
    inner_neg_left, inner_neg_left, inner_neg_left, inner_neg_left,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial, real_inner_self_eq_norm_sq]
  have hcomm : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm x y
  rw [hcomm]
  have hexp :
      -(‖x‖ ^ 2 * ‖x‖ ^ 2) - -(‖x‖ ^ 2 * ⟪x, y⟫) -
        (-(‖y‖ ^ 2 * ⟪x, y⟫) - -(‖y‖ ^ 2 * ‖y‖ ^ 2)) =
      -(‖x‖ ^ 2 * ‖x‖ ^ 2) + (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫ - ‖y‖ ^ 2 * ‖y‖ ^ 2 := by ring
  rw [hexp]
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsum : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  have h1 : (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left hcs hsum
  have h2 : -(‖x‖ ^ 2 * ‖x‖ ^ 2) + (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) - ‖y‖ ^ 2 * ‖y‖ ^ 2 =
      -(‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) := by ring
  have h3 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- One-sided Lipschitz (`L = 0`) restatement of `isDissipativeOn_cubicDissipativeField`. -/
theorem isOneSidedLipschitzOn_cubicDissipativeField :
    IsOneSidedLipschitzOn (cubicDissipativeField (E := E)) 0 univ :=
  isDissipativeOn_cubicDissipativeField

/-- On any nontrivial real inner product space `E`, `cubicDissipativeField` is not globally
`K`-Lipschitz for any `K : ℝ≥0`, separating `IsDissipativeOn` / `IsOneSidedLipschitzOn` from
global `LipschitzWith`. -/
theorem not_lipschitzWith_cubicDissipativeField [Nontrivial E] (K : ℝ≥0) :
    ¬ LipschitzWith K (cubicDissipativeField (E := E)) := by
  intro hlip
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E (max (K : ℝ) 1)
  have hv_pos : 0 < ‖v‖ := (zero_lt_one.trans_le (le_max_right _ _)).trans hv
  have hK : (K : ℝ) < ‖v‖ ^ 2 := by nlinarith [le_max_left (K : ℝ) 1, le_max_right (K : ℝ) 1]
  have hd := hlip.dist_le_mul v 0
  rw [cubicDissipativeField_zero, dist_zero_right, dist_zero_right,
    norm_cubicDissipativeField] at hd
  have hlt : (K : ℝ) * ‖v‖ < ‖v‖ ^ 3 := by
    calc (K : ℝ) * ‖v‖ < ‖v‖ ^ 2 * ‖v‖ := mul_lt_mul_of_pos_right hK hv_pos
      _ = ‖v‖ ^ 3 := by ring
  linarith

/-- On any nontrivial real inner product space `E`, the identity map `id : E → E` is **not**
dissipative on `univ` (it is one-sided Lipschitz with sharp constant `1 > 0`, providing a
nontrivial negative witness for `IsDissipativeOn`). -/
theorem not_isDissipativeOn_id [Nontrivial E] :
    ¬ IsDissipativeOn (id : E → E) univ := by
  rw [isDissipativeOn_iff]
  push Not
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine ⟨e, mem_univ e, 0, mem_univ 0, ?_⟩
  simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr he)

/-- On any nontrivial real inner product space `E`, the cubic field `-cubicDissipativeField`
(`x ↦ (‖x‖ ^ 2) • x`) is not one-sided Lipschitz on `univ` for **any** real constant `L : ℝ`,
providing a nontrivial negative witness for `IsOneSidedLipschitzOn`. -/
theorem not_isOneSidedLipschitzOn_neg_cubicDissipativeField [Nontrivial E] (L : ℝ) :
    ¬ IsOneSidedLipschitzOn (fun x : E ↦ -cubicDissipativeField x) L univ := by
  rw [isOneSidedLipschitzOn_iff]
  push Not
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E (max L 1)
  have hv_pos : 0 < ‖v‖ := (zero_lt_one.trans_le (le_max_right _ _)).trans hv
  have hL : L < ‖v‖ ^ 2 := by nlinarith [le_max_left L 1, le_max_right L 1]
  refine ⟨v, mem_univ v, 0, mem_univ 0, ?_⟩
  rw [cubicDissipativeField_zero, neg_zero, sub_zero, sub_zero, cubicDissipativeField_apply,
    neg_smul, neg_neg, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  exact mul_lt_mul_of_pos_right hL (sq_pos_of_pos hv_pos)

end CubicWitness

end ODE
