module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Semilinear Evolution Equations and Collocation Convergence on Banach Spaces

This module develops the abstract Banach-space theory of semilinear Cauchy problems
$$u'(t) = -u(t) + H(u(t)) + g(t), \qquad t \in [0, T], \qquad u(0) = v,$$
for a globally Lipschitz nonlinearity $H : E \to E$ and continuous forcing $g : [0, T] \to E$,
together with projection/collocation approximations $u_P$ solving the projected problem with
$(P \circ H, P v, P \circ g)$ for bounded linear operators $P : E \to E$ (following Avitabile and
Atkinson).

## Main declarations

* `IntegralEquation.IsSemilinearEvolutionSolution`,
  `IntegralEquation.isSemilinearEvolutionSolution_def`,
  `IntegralEquation.isSemilinearEvolutionSolution_iff`,
  `IntegralEquation.IsSemilinearEvolutionSolution.continuousOn`,
  `IntegralEquation.IsSemilinearEvolutionSolution.apply_zero`,
  `IntegralEquation.IsSemilinearEvolutionSolution.hasDerivWithinAt`,
  `IntegralEquation.IsSemilinearEvolutionSolution.congr`,
  `IntegralEquation.isSemilinearEvolutionSolution_congr`,
  `IntegralEquation.IsSemilinearEvolutionSolution.contDiffOn_one`:
  predicate, basic API, and $C^1$ regularity for solutions on $[0, T]$.
* `IntegralEquation.isSemilinearEvolutionSolution_iff_integral`,
  `IntegralEquation.isSemilinearEvolutionSolution_iff_duhamel`:
  equivalence with the Volterra integral equation and Duhamel variation-of-constants formula.
* `IntegralEquation.exists_norm_eq_apply`,
  `IntegralEquation.IsSemilinearEvolutionSolution.eqOn`:
  supremum-norm attainment on $[0, T]$ and Grönwall uniqueness.
* `IntegralEquation.semilinearEvolutionSolution`,
  `IntegralEquation.semilinearEvolutionSolutionFun`,
  `IntegralEquation.semilinearEvolutionSolutionFun_def`,
  `IntegralEquation.semilinearEvolutionSolutionFun_coe`,
  `IntegralEquation.semilinearEvolutionSolutionFun_of_mem`,
  `IntegralEquation.isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun`,
  `IntegralEquation.semilinearEvolutionSolution_zero`,
  `IntegralEquation.semilinearEvolutionSolutionFun_zero`,
  `IntegralEquation.eqOn_semilinearEvolutionSolutionFun`,
  `IntegralEquation.eq_semilinearEvolutionSolution`,
  `IntegralEquation.exists_isSemilinearEvolutionSolution`,
  `IntegralEquation.semilinearEvolutionSolution_duhamel`,
  `IntegralEquation.contDiffOn_one_semilinearEvolutionSolutionFun`:
  global existence and canonical solution trajectory via a weighted Banach contraction on
  $C([0, T], E)$.
* `IntegralEquation.IsSemilinearEvolutionSolution.mem_closed_submodule`,
  `IntegralEquation.collocationEvolutionSolution`,
  `IntegralEquation.collocationEvolutionSolution_def`,
  `IntegralEquation.collocationEvolutionSolutionFun`,
  `IntegralEquation.collocationEvolutionSolutionFun_def`,
  `IntegralEquation.collocationEvolutionSolutionFun_coe`,
  `IntegralEquation.isSemilinearEvolutionSolution_collocationEvolutionSolutionFun`,
  `IntegralEquation.collocationEvolutionSolution_zero`,
  `IntegralEquation.collocationEvolutionSolution_apply_fixed`,
  `IntegralEquation.collocationEvolutionSolutionFun_apply_fixed`:
  closed-subspace invariance and projected collocation solutions.
* `IntegralEquation.norm_compLeftContinuous_sub_collocationEvolutionSolution_le`,
  `IntegralEquation.norm_sub_collocationEvolutionSolution_le`,
  `IntegralEquation.le_norm_sub_collocationEvolutionSolution`,
  `IntegralEquation.exists_norm_le_of_tendsto_pointwise`,
  `IntegralEquation.tendsto_norm_sub_compLeftContinuous`,
  `IntegralEquation.tendsto_collocationEvolutionSolution`,
  `IntegralEquation.exists_pos_quasiOptimality_bounds`:
  single-projector and sequence two-sided quasi-optimality and uniform convergence via
  Banach–Steinhaus and compactness.
* `IntegralEquation.norm_sub_perturbedCollocationSolution_le`,
  `IntegralEquation.norm_sub_perturbedCollocationSolution_le_add`:
  Grönwall perturbation stability for approximate nonlinearities $\tilde{H}$.
* `IntegralEquation.isSemilinearEvolutionSolution_exp_neg_real`,
  `IntegralEquation.not_isSemilinearEvolutionSolution_const_one_real`:
  nontrivial witnesses on $\mathbb{R}$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace IntegralEquation

/-! ### 1. Semilinear Cauchy Problem, Integral Equivalence, and Uniqueness -/

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- Supremum-norm attainment on a nonempty compact interval `[0, T]`. -/
theorem exists_norm_eq_apply {T : ℝ} (hT : 0 ≤ T) (u : C(Icc 0 T, E)) :
    ∃ t : Icc 0 T, ‖u‖ = ‖u t‖ := by
  have : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (u.continuous.norm.continuousOn)
  refine ⟨t, le_antisymm ?_ (u.norm_coe_le_norm t)⟩
  exact (ContinuousMap.norm_le u (norm_nonneg (u t))).2 fun s ↦ ht (mem_univ s)

variable [NormedSpace ℝ E]

/-- A function `u : ℝ → E` solves the semilinear Cauchy problem
`u'(t) = -u(t) + H (u(t)) + g(t)` on `[0, T]` with initial value `v` if `u` is continuous on
`[0, T]`, `u 0 = v`, and `u` has derivative `-u(t) + H (u(t)) + g(t)` within `[0, T]` at every
`t ∈ [0, T]`. -/
@[expose] def IsSemilinearEvolutionSolution (T : ℝ) (H : E → E) (v : E) (g : ℝ → E)
    (u : ℝ → E) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    u 0 = v ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-u t + H (u t) + g t) (Icc 0 T) t

theorem isSemilinearEvolutionSolution_def (T : ℝ) (H : E → E) (v : E) (g u : ℝ → E) :
    IsSemilinearEvolutionSolution T H v g u =
      (ContinuousOn u (Icc 0 T) ∧
        u 0 = v ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-u t + H (u t) + g t) (Icc 0 T) t) :=
  rfl

@[simp, grind =]
theorem isSemilinearEvolutionSolution_iff (T : ℝ) (H : E → E) (v : E) (g u : ℝ → E) :
    IsSemilinearEvolutionSolution T H v g u ↔
      ContinuousOn u (Icc 0 T) ∧
        u 0 = v ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-u t + H (u t) + g t) (Icc 0 T) t :=
  Iff.rfl

theorem IsSemilinearEvolutionSolution.continuousOn {T : ℝ} {H : E → E} {v : E} {g u : ℝ → E}
    (hu : IsSemilinearEvolutionSolution T H v g u) : ContinuousOn u (Icc 0 T) :=
  hu.1

theorem IsSemilinearEvolutionSolution.apply_zero {T : ℝ} {H : E → E} {v : E} {g u : ℝ → E}
    (hu : IsSemilinearEvolutionSolution T H v g u) : u 0 = v :=
  hu.2.1

theorem IsSemilinearEvolutionSolution.hasDerivWithinAt {T : ℝ} {H : E → E} {v : E} {g u : ℝ → E}
    (hu : IsSemilinearEvolutionSolution T H v g u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt u (-u t + H (u t) + g t) (Icc 0 T) t :=
  hu.2.2 t ht

/-- Solutions are invariant under agreement on `[0, T]` when `0 ≤ T`. -/
theorem IsSemilinearEvolutionSolution.congr {T : ℝ} (hT : 0 ≤ T) {H : E → E} {v : E}
    {g u₁ u₂ : ℝ → E} (hu₁ : IsSemilinearEvolutionSolution T H v g u₁)
    (heq : EqOn u₁ u₂ (Icc 0 T)) : IsSemilinearEvolutionSolution T H v g u₂ := by
  refine ⟨hu₁.continuousOn.congr heq.symm, ?_, fun t ht ↦ ?_⟩
  · rw [← heq (left_mem_Icc.mpr hT), hu₁.apply_zero]
  · have hd := (hu₁.hasDerivWithinAt ht).congr (fun s hs ↦ (heq hs).symm) (heq ht).symm
    rwa [heq ht] at hd

theorem isSemilinearEvolutionSolution_congr {T : ℝ} (hT : 0 ≤ T) {H : E → E} {v : E}
    {g u₁ u₂ : ℝ → E} (heq : EqOn u₁ u₂ (Icc 0 T)) :
    IsSemilinearEvolutionSolution T H v g u₁ ↔ IsSemilinearEvolutionSolution T H v g u₂ :=
  ⟨fun h ↦ h.congr hT heq, fun h ↦ h.congr hT heq.symm⟩

/-- Every solution on `[0, T]` with `0 < T`, continuous `H`, and continuous `g` on `[0, T]` is
continuously differentiable (`C^1`) on `[0, T]`. -/
theorem IsSemilinearEvolutionSolution.contDiffOn_one {T : ℝ} (hT : 0 < T) {H : E → E}
    (hH : Continuous H) {v : E} {g u : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hu : IsSemilinearEvolutionSolution T H v g u) : ContDiffOn ℝ 1 u (Icc 0 T) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin huniq]
  refine ⟨fun t ht ↦ (hu.hasDerivWithinAt ht).differentiableWithinAt, ?_⟩
  have hrhs : ContinuousOn (fun t ↦ -u t + H (u t) + g t) (Icc 0 T) :=
    (hu.continuousOn.neg.add (hH.comp_continuousOn hu.continuousOn)).add hg
  refine hrhs.congr fun t ht ↦ ?_
  exact (hu.hasDerivWithinAt ht).derivWithin (huniq t ht)

/-- Integrating-factor derivative equivalence: `d/dt (e^t u(t)) = e^t (H(u(t)) + g(t))` within
`[0, T]` if and only if `u'(t) = -u(t) + H(u(t)) + g(t)` within `[0, T]`. -/
private lemma hasDerivWithinAt_exp_smul_iff {H : E → E} {g u : ℝ → E} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ Real.exp r • u r) (Real.exp t • (H (u t) + g t)) s t ↔
      HasDerivWithinAt u (-u t + H (u t) + g t) s t := by
  constructor
  · intro h
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) s t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa using h1.hasDerivWithinAt (s := s)
    have hmul := hexp.smul h
    have hcongr : ∀ r, Real.exp (-r) • (Real.exp r • u r) = u r := fun r ↦ by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have hval : Real.exp (-t) • (Real.exp t • (H (u t) + g t)) +
        (-Real.exp (-t)) • (Real.exp t • u t) = -u t + H (u t) + g t := by
      rw [neg_smul, smul_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul, one_smul]
      abel
    rw [hval] at hmul
    exact hmul.congr (fun r _ ↦ (hcongr r).symm) (hcongr t).symm
  · intro h
    have hexp : HasDerivWithinAt Real.exp (Real.exp t) s t :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt
    have hmul := hexp.smul h
    have hval : Real.exp t • (-u t + H (u t) + g t) + Real.exp t • u t =
        Real.exp t • (H (u t) + g t) := by
      rw [← smul_add]
      congr 1
      abel
    rwa [hval] at hmul

variable [CompleteSpace E]

/-- Fundamental theorem of calculus (Part 1) within `[0, T]` for a function continuous on `[0, T]`,
proved by extending continuously via `Set.projIcc`. -/
private lemma hasDerivWithinAt_intervalIntegral_Icc {f : ℝ → E} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let fext : ℝ → E := fun s ↦ f (Set.projIcc 0 T hT s)
  have hfext : Continuous fext :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hd : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, fext s) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable 0 t)
      (hfext.stronglyMeasurableAtFilter _ _) hfext.continuousAt
  have heq : ∀ r ∈ Icc 0 T, (∫ s in (0 : ℝ)..r, f s) = ∫ s in (0 : ℝ)..r, fext s := by
    intro r hr
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
    simp [fext, Set.projIcc_of_mem hT hsT]
  have hft : fext t = f t := by simp [fext, Set.projIcc_of_mem hT ht]
  rw [hft] at hd
  exact hd.hasDerivWithinAt.congr heq (heq t ht)

/-- Fundamental theorem of calculus (Part 2) on `[0, t] ⊆ [0, T]` from a `HasDerivWithinAt`
hypothesis on `[0, T]`. -/
private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {u f : ℝ → E} {T t : ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (f s) (Icc 0 T) s) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, f s = u t - u 0 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu.mono hsub) ?_
    ((hf.mono hsub).intervalIntegrable_of_Icc ht.1)
  intro s hs
  have hsT : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
  have hnhds : Icc 0 T ∈ 𝓝 s :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 (hs.2.trans_le ht.2)) Ioo_subset_Icc_self
  exact (hd s hsT).hasDerivAt hnhds

/-- Equivalence between the semilinear Cauchy problem on `[0, T]` and its direct Volterra integral
form `u(t) = v + ∫₀ᵗ (-u(s) + H(u(s)) + g(s)) ds`. -/
theorem isSemilinearEvolutionSolution_iff_integral {T : ℝ} (hT : 0 ≤ T) {H : E → E}
    (hH : Continuous H) {v : E} {g u : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    IsSemilinearEvolutionSolution T H v g u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, u t = v + ∫ s in (0 : ℝ)..t, (-u s + H (u s) + g s) := by
  constructor
  · intro hu
    refine ⟨hu.continuousOn, fun t ht ↦ ?_⟩
    have hf : ContinuousOn (fun s ↦ -u s + H (u s) + g s) (Icc 0 T) :=
      (hu.continuousOn.neg.add (hH.comp_continuousOn hu.continuousOn)).add hg
    have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hu.continuousOn hf
      (fun s hs ↦ hu.hasDerivWithinAt hs) ht
    rw [hint, hu.apply_zero, add_sub_cancel]
  · rintro ⟨hu, heq⟩
    have hf : ContinuousOn (fun s ↦ -u s + H (u s) + g s) (Icc 0 T) :=
      (hu.neg.add (hH.comp_continuousOn hu)).add hg
    refine ⟨hu, ?_, fun t ht ↦ ?_⟩
    · simpa using heq 0 (left_mem_Icc.mpr hT)
    · have hd := (hasDerivWithinAt_intervalIntegral_Icc hf ht).const_add v
      exact hd.congr heq (heq t ht)

/-- Equivalence between the semilinear Cauchy problem on `[0, T]` and the Duhamel
variation-of-constants integral equation
`u(t) = e^{-t} v + ∫₀ᵗ e^{-(t - s)} (H(u(s)) + g(s)) ds`. -/
theorem isSemilinearEvolutionSolution_iff_duhamel {T : ℝ} (hT : 0 ≤ T) {H : E → E}
    (hH : Continuous H) {v : E} {g u : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    IsSemilinearEvolutionSolution T H v g u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = Real.exp (-t) • v +
            ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (H (u s) + g s) := by
  have hduhamel_rew : ∀ (t : ℝ),
      Real.exp (-t) • v + ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (H (u s) + g s) =
        Real.exp (-t) • (v + ∫ s in (0 : ℝ)..t, Real.exp s • (H (u s) + g s)) := by
    intro t
    rw [smul_add, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  constructor
  · intro hu
    refine ⟨hu.continuousOn, fun t ht ↦ ?_⟩
    have hw_cont : ContinuousOn (fun s ↦ Real.exp s • u s) (Icc 0 T) :=
      Real.continuous_exp.continuousOn.smul hu.continuousOn
    have hf_cont : ContinuousOn (fun s ↦ Real.exp s • (H (u s) + g s)) (Icc 0 T) :=
      Real.continuous_exp.continuousOn.smul ((hH.comp_continuousOn hu.continuousOn).add hg)
    have hwd : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun r ↦ Real.exp r • u r)
          (Real.exp s • (H (u s) + g s)) (Icc 0 T) s :=
      fun s hs ↦ hasDerivWithinAt_exp_smul_iff.mpr (hu.hasDerivWithinAt hs)
    have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hw_cont hf_cont hwd ht
    have hw0 : Real.exp 0 • u 0 = v := by simp [hu.apply_zero]
    rw [hduhamel_rew t, hint, hw0, add_sub_cancel, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul]
  · rintro ⟨hu, heq⟩
    have hf_cont : ContinuousOn (fun s ↦ Real.exp s • (H (u s) + g s)) (Icc 0 T) :=
      Real.continuous_exp.continuousOn.smul ((hH.comp_continuousOn hu).add hg)
    have hweq : ∀ t ∈ Icc 0 T,
        Real.exp t • u t = v + ∫ s in (0 : ℝ)..t, Real.exp s • (H (u s) + g s) := by
      intro t ht
      rw [heq t ht, hduhamel_rew t, smul_smul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_smul]
    refine ⟨hu, ?_, fun t ht ↦ ?_⟩
    · simpa using heq 0 (left_mem_Icc.mpr hT)
    · rw [← hasDerivWithinAt_exp_smul_iff]
      have hd := (hasDerivWithinAt_intervalIntegral_Icc hf_cont ht).const_add v
      exact hd.congr hweq (hweq t ht)

/-- **Uniqueness on `[0, T]`** via Duhamel's formula and Grönwall's integral inequality: two
solutions of the same semilinear Cauchy problem with globally Lipschitz `H` and continuous `g`
coincide on `[0, T]`. -/
theorem IsSemilinearEvolutionSolution.eqOn {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) {v : E} {g u₁ u₂ : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hu₁ : IsSemilinearEvolutionSolution T H v g u₁)
    (hu₂ : IsSemilinearEvolutionSolution T H v g u₂) : EqOn u₁ u₂ (Icc 0 T) := by
  have hd₁ := (isSemilinearEvolutionSolution_iff_duhamel hT hH.continuous hg).mp hu₁
  have hd₂ := (isSemilinearEvolutionSolution_iff_duhamel hT hH.continuous hg).mp hu₂
  have hφ : ContinuousOn (fun t ↦ ‖u₁ t - u₂ t‖) (Icc 0 T) :=
    (hu₁.continuousOn.sub hu₂.continuousOn).norm
  have hgron : ∀ t ∈ Icc 0 T,
      ‖u₁ t - u₂ t‖ ≤ 0 + (L : ℝ) * ∫ s in (0 : ℝ)..t, ‖u₁ s - u₂ s‖ := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    have hcont₁ : ContinuousOn (fun s ↦ Real.exp (-(t - s)) • (H (u₁ s) + g s)) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((hH.continuous.comp_continuousOn hu₁.continuousOn).add hg)).mono hsub
    have hcont₂ : ContinuousOn (fun s ↦ Real.exp (-(t - s)) • (H (u₂ s) + g s)) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((hH.continuous.comp_continuousOn hu₂.continuousOn).add hg)).mono hsub
    have hdiff : u₁ t - u₂ t =
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (H (u₁ s) - H (u₂ s)) := by
      rw [hd₁.2 t ht, hd₂.2 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hcont₁.intervalIntegrable_of_Icc ht.1)
          (hcont₂.intervalIntegrable_of_Icc ht.1)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← smul_sub, add_sub_add_right_eq_sub]
    have hnorm_cont : ContinuousOn (fun s ↦ (L : ℝ) * ‖u₁ s - u₂ s‖) (Icc 0 t) :=
      continuousOn_const.mul (hφ.mono hsub)
    have hint_diff : IntervalIntegrable
        (fun s ↦ ‖Real.exp (-(t - s)) • (H (u₁ s) - H (u₂ s))‖) volume 0 t := by
      have hsub_cont : ContinuousOn
          (fun s ↦ Real.exp (-(t - s)) • (H (u₁ s) - H (u₂ s))) (Icc 0 t) :=
        (hexp_cont.continuousOn.smul
          ((hH.continuous.comp_continuousOn hu₁.continuousOn).sub
            (hH.continuous.comp_continuousOn hu₂.continuousOn))).mono hsub
      exact hsub_cont.norm.intervalIntegrable_of_Icc ht.1
    calc ‖u₁ t - u₂ t‖
        = ‖∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (H (u₁ s) - H (u₂ s))‖ := by rw [hdiff]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖Real.exp (-(t - s)) • (H (u₁ s) - H (u₂ s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (L : ℝ) * ‖u₁ s - u₂ s‖ := by
          refine intervalIntegral.integral_mono_on ht.1 hint_diff
            (hnorm_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
          calc Real.exp (-(t - s)) * ‖H (u₁ s) - H (u₂ s)‖
              ≤ 1 * ‖H (u₁ s) - H (u₂ s)‖ := by gcongr
            _ = ‖H (u₁ s) - H (u₂ s)‖ := one_mul _
            _ ≤ (L : ℝ) * ‖u₁ s - u₂ s‖ := hH.norm_sub_le (u₁ s) (u₂ s)
      _ = 0 + (L : ℝ) * ∫ s in (0 : ℝ)..t, ‖u₁ s - u₂ s‖ := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  intro t ht
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc L.coe_nonneg
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hgron) ht (hgron t ht)
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Basic

/-! ### 2. Global Existence via Weighted Banach Contraction -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential weight parameter `λ = 2 L + 1` making the Duhamel Picard operator a
`(1/2)`-contraction in the standard supremum norm on `C([0, T], E)`. -/
private def picardWeight (L : ℝ≥0) : ℝ :=
  2 * (L : ℝ) + 1

private lemma picardWeight_pos (L : ℝ≥0) : 0 < picardWeight L := by
  unfold picardWeight
  positivity

/-- The integrand `s ↦ e^s (H(e^{λ s} w(proj(s))) + g(proj(s)))` appearing in the weighted
Duhamel Picard operator. -/
private noncomputable def picardIntegrand {T : ℝ} (hT : 0 ≤ T) (H : E → E) (L : ℝ≥0) (g : ℝ → E)
    (w : C(Icc 0 T, E)) (s : ℝ) : E :=
  Real.exp s • (H (Real.exp (picardWeight L * s) • w (Set.projIcc 0 T hT s)) +
    g (Set.projIcc 0 T hT s))

private lemma continuous_picardIntegrand {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : Continuous H) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (w : C(Icc 0 T, E)) :
    Continuous (picardIntegrand hT H L g w) := by
  unfold picardIntegrand
  have hw : Continuous fun s : ℝ ↦ w (Set.projIcc 0 T hT s) := w.continuous.comp continuous_projIcc
  have hgext : Continuous fun s : ℝ ↦ g (Set.projIcc 0 T hT s) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_projIcc
  have harg : Continuous fun s : ℝ ↦ Real.exp (picardWeight L * s) • w (Set.projIcc 0 T hT s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hw
  exact Real.continuous_exp.smul ((hH.comp harg).add hgext)

/-- The weighted Duhamel Picard operator on `C([0, T], E)`. -/
private noncomputable def picardOp {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (w : C(Icc 0 T, E)) : C(Icc 0 T, E) where
  toFun t :=
    Real.exp (-(picardWeight L + 1) * (t : ℝ)) •
      (v + ∫ s in (0 : ℝ)..(t : ℝ), picardIntegrand hT H L g w s)
  continuous_toFun := by
    have hint : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, picardIntegrand hT H L g w s :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_picardIntegrand hT hH.continuous hg w).intervalIntegrable a b) 0
    have hfull : Continuous fun r : ℝ ↦
        Real.exp (-(picardWeight L + 1) * r) •
          (v + ∫ s in (0 : ℝ)..r, picardIntegrand hT H L g w s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_const.add hint)
    exact hfull.comp continuous_subtypeVal

/-- The weighted Picard operator is a `(1 / 2)`-contraction in the standard supremum norm on
`C([0, T], E)`. -/
private lemma contractingWith_picardOp {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ContractingWith (1 / 2 : ℝ≥0) (picardOp hT hH v hg) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ha : 0 < picardWeight L + 1 := by linarith [picardWeight_pos L]
  have hi₁ : IntervalIntegrable (picardIntegrand hT H L g w₁) volume 0 (t : ℝ) :=
    (continuous_picardIntegrand hT hH.continuous hg w₁).intervalIntegrable 0 (t : ℝ)
  have hi₂ : IntervalIntegrable (picardIntegrand hT H L g w₂) volume 0 (t : ℝ) :=
    (continuous_picardIntegrand hT hH.continuous hg w₂).intervalIntegrable 0 (t : ℝ)
  have hsub : picardOp hT hH v hg w₁ t - picardOp hT hH v hg w₂ t =
      Real.exp (-(picardWeight L + 1) * (t : ℝ)) •
        ∫ s in (0 : ℝ)..(t : ℝ),
          (picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s) := by
    simp only [picardOp, ContinuousMap.coe_mk]
    rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s‖ ≤
        ((L : ℝ) * dist w₁ w₂) * Real.exp ((picardWeight L + 1) * s) := by
    intro s _
    unfold picardIntegrand
    rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlip :
        ‖H (Real.exp (picardWeight L * s) • w₁ (Set.projIcc 0 T hT s)) -
          H (Real.exp (picardWeight L * s) • w₂ (Set.projIcc 0 T hT s))‖ ≤
        (L : ℝ) * (Real.exp (picardWeight L * s) * dist w₁ w₂) := by
      have h1 := hH.norm_sub_le
        (Real.exp (picardWeight L * s) • w₁ (Set.projIcc 0 T hT s))
        (Real.exp (picardWeight L * s) • w₂ (Set.projIcc 0 T hT s))
      have hdist : ‖w₁ (Set.projIcc 0 T hT s) - w₂ (Set.projIcc 0 T hT s)‖ ≤ dist w₁ w₂ := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (Set.projIcc 0 T hT s)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact h1.trans (by gcongr)
    calc Real.exp s *
          ‖H (Real.exp (picardWeight L * s) • w₁ (Set.projIcc 0 T hT s)) -
            H (Real.exp (picardWeight L * s) • w₂ (Set.projIcc 0 T hT s))‖
        ≤ Real.exp s * ((L : ℝ) * (Real.exp (picardWeight L * s) * dist w₁ w₂)) := by gcongr
      _ = ((L : ℝ) * dist w₁ w₂) * (Real.exp (picardWeight L * s) * Real.exp s) := by ring
      _ = ((L : ℝ) * dist w₁ w₂) * Real.exp ((picardWeight L + 1) * s) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hint_exp : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((picardWeight L + 1) * s) ≤
      Real.exp ((picardWeight L + 1) * (t : ℝ)) / (picardWeight L + 1) := by
    rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) ha.ne', integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ),
        (picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s)‖ ≤
      ((L : ℝ) * dist w₁ w₂) *
        (Real.exp ((picardWeight L + 1) * (t : ℝ)) / (picardWeight L + 1)) := by
    calc ‖∫ s in (0 : ℝ)..(t : ℝ),
          (picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s)‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          ‖picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          ((L : ℝ) * dist w₁ w₂) * Real.exp ((picardWeight L + 1) * s) := by
          refine intervalIntegral.integral_mono_on ht0 ?_ ?_ hpt
          · exact ((continuous_picardIntegrand hT hH.continuous hg w₁).sub
              (continuous_picardIntegrand hT hH.continuous hg w₂)).norm.intervalIntegrable
              0 (t : ℝ)
          · exact (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
              0 (t : ℝ)
      _ = ((L : ℝ) * dist w₁ w₂) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((picardWeight L + 1) * s) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((L : ℝ) * dist w₁ w₂) *
          (Real.exp ((picardWeight L + 1) * (t : ℝ)) / (picardWeight L + 1)) := by
          gcongr
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hratio : (L : ℝ) / (picardWeight L + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 2)]
    unfold picardWeight
    linarith
  calc Real.exp (-(picardWeight L + 1) * (t : ℝ)) *
        ‖∫ s in (0 : ℝ)..(t : ℝ),
          (picardIntegrand hT H L g w₁ s - picardIntegrand hT H L g w₂ s)‖
      ≤ Real.exp (-(picardWeight L + 1) * (t : ℝ)) *
        (((L : ℝ) * dist w₁ w₂) *
          (Real.exp ((picardWeight L + 1) * (t : ℝ)) / (picardWeight L + 1))) := by gcongr
    _ = ((L : ℝ) / (picardWeight L + 1)) * dist w₁ w₂ *
        (Real.exp (-(picardWeight L + 1) * (t : ℝ)) *
          Real.exp ((picardWeight L + 1) * (t : ℝ))) := by ring
    _ = ((L : ℝ) / (picardWeight L + 1)) * dist w₁ w₂ := by
        rw [← Real.exp_add, show -(picardWeight L + 1) * (t : ℝ) +
          (picardWeight L + 1) * (t : ℝ) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := mul_le_mul_of_nonneg_right hratio dist_nonneg

variable [CompleteSpace E]

/-- The unique fixed point of the weighted Picard operator on `C([0, T], E)`. -/
private noncomputable def picardFixedPoint {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    C(Icc 0 T, E) :=
  ContractingWith.fixedPoint _ (contractingWith_picardOp hT hH v hg)

/-- The canonical continuous solution `u ∈ C([0, T], E)` of the semilinear Cauchy problem
`u'(t) = -u(t) + H(u(t)) + g(t)`, `u(0) = v`, constructed via the weighted Banach fixed-point
theorem on `C([0, T], E)`. -/
noncomputable def semilinearEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    C(Icc 0 T, E) :=
  { toFun := fun t ↦ Real.exp (picardWeight L * (t : ℝ)) • picardFixedPoint hT hH v hg t
    continuous_toFun :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (picardFixedPoint hT hH v hg).continuous }

/-- Extension of `semilinearEvolutionSolution` to all of `ℝ` via `Set.projIcc 0 T hT`. -/
@[expose] noncomputable def semilinearEvolutionSolutionFun {T : ℝ} (hT : 0 ≤ T) {H : E → E}
    {L : ℝ≥0} (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (t : ℝ) : E :=
  semilinearEvolutionSolution hT hH v hg (Set.projIcc 0 T hT t)

theorem semilinearEvolutionSolutionFun_def {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (t : ℝ) :
    semilinearEvolutionSolutionFun hT hH v hg t =
      semilinearEvolutionSolution hT hH v hg (Set.projIcc 0 T hT t) :=
  rfl

@[simp, grind =]
theorem semilinearEvolutionSolutionFun_coe {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (t : Icc 0 T) :
    semilinearEvolutionSolutionFun hT hH v hg (t : ℝ) =
      semilinearEvolutionSolution hT hH v hg t := by
  simp [semilinearEvolutionSolutionFun, Set.projIcc_of_mem hT t.property]

theorem semilinearEvolutionSolutionFun_of_mem {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    semilinearEvolutionSolutionFun hT hH v hg t =
      semilinearEvolutionSolution hT hH v hg ⟨t, ht⟩ :=
  semilinearEvolutionSolutionFun_coe hT hH v hg ⟨t, ht⟩

/-- The canonical trajectory `semilinearEvolutionSolutionFun` solves the semilinear Cauchy problem
on `[0, T]`. -/
theorem isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun {T : ℝ} (hT : 0 ≤ T)
    {H : E → E} {L : ℝ≥0} (hH : LipschitzWith L H) (v : E) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) :
    IsSemilinearEvolutionSolution T H v g (semilinearEvolutionSolutionFun hT hH v hg) := by
  rw [isSemilinearEvolutionSolution_iff_duhamel hT hH.continuous hg]
  refine ⟨((semilinearEvolutionSolution hT hH v hg).continuous.comp
      continuous_projIcc).continuousOn, fun t ht ↦ ?_⟩
  have hfix : picardOp hT hH v hg (picardFixedPoint hT hH v hg) = picardFixedPoint hT hH v hg :=
    ContractingWith.fixedPoint_isFixedPt _
  have hpt := DFunLike.congr_fun hfix ⟨t, ht⟩
  simp only [picardOp, ContinuousMap.coe_mk] at hpt
  have hval : semilinearEvolutionSolutionFun hT hH v hg t =
      Real.exp (-t) •
        (v + ∫ s in (0 : ℝ)..t, picardIntegrand hT H L g (picardFixedPoint hT hH v hg) s) := by
    rw [semilinearEvolutionSolutionFun_of_mem hT hH v hg ht]
    change Real.exp (picardWeight L * t) • picardFixedPoint hT hH v hg ⟨t, ht⟩ = _
    rw [← hpt, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hval, smul_add, ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hproj : Set.projIcc 0 T hT s = ⟨s, hsT⟩ := Set.projIcc_of_mem hT hsT
  have hu_s : Real.exp (picardWeight L * s) • picardFixedPoint hT hH v hg (Set.projIcc 0 T hT s) =
      semilinearEvolutionSolutionFun hT hH v hg s := by
    rw [hproj, semilinearEvolutionSolutionFun_of_mem hT hH v hg hsT]
    rfl
  simp only [picardIntegrand]
  rw [hu_s, hproj, smul_smul, ← Real.exp_add]
  congr 2
  ring

@[simp]
theorem semilinearEvolutionSolution_zero {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    semilinearEvolutionSolution hT hH v hg ⟨0, left_mem_Icc.mpr hT⟩ = v := by
  rw [← semilinearEvolutionSolutionFun_coe hT hH v hg ⟨0, left_mem_Icc.mpr hT⟩]
  exact (isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg).apply_zero

@[simp]
theorem semilinearEvolutionSolutionFun_zero {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    semilinearEvolutionSolutionFun hT hH v hg 0 = v :=
  (isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg).apply_zero

/-- Any solution of the semilinear Cauchy problem coincides with `semilinearEvolutionSolutionFun`
on `[0, T]`. -/
theorem eqOn_semilinearEvolutionSolutionFun {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) {v : E} {g u : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hu : IsSemilinearEvolutionSolution T H v g u) :
    EqOn u (semilinearEvolutionSolutionFun hT hH v hg) (Icc 0 T) :=
  hu.eqOn hT hH hg (isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg)

/-- Any continuous map `u : C([0, T], E)` whose `projIcc`-extension solves the semilinear Cauchy
problem equals `semilinearEvolutionSolution`. -/
theorem eq_semilinearEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) {v : E} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {u : C(Icc 0 T, E)}
    (hu : IsSemilinearEvolutionSolution T H v g (fun t ↦ u (Set.projIcc 0 T hT t))) :
    u = semilinearEvolutionSolution hT hH v hg := by
  ext t
  have heq := eqOn_semilinearEvolutionSolutionFun hT hH hg hu t.property
  simpa [Set.projIcc_of_mem hT t.property] using heq

/-- **Global existence** of a solution to the semilinear Cauchy problem on `[0, T]` for any
globally Lipschitz nonlinearity `H` and continuous forcing `g` on `[0, T]`. -/
theorem exists_isSemilinearEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ u : ℝ → E, IsSemilinearEvolutionSolution T H v g u :=
  ⟨semilinearEvolutionSolutionFun hT hH v hg,
    isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg⟩

/-- Duhamel variation-of-constants identity for the canonical solution
`semilinearEvolutionSolution`. -/
theorem semilinearEvolutionSolution_duhamel {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (t : Icc 0 T) :
    semilinearEvolutionSolution hT hH v hg t =
      Real.exp (-(t : ℝ)) • v +
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-((t : ℝ) - s)) •
            (H (semilinearEvolutionSolutionFun hT hH v hg s) + g s) := by
  have hd := (isSemilinearEvolutionSolution_iff_duhamel hT hH.continuous hg).mp
    (isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg)
  simpa using hd.2 (t : ℝ) t.property

/-- The canonical solution trajectory `semilinearEvolutionSolutionFun` is `C^1` on `[0, T]`
whenever `0 < T`. -/
theorem contDiffOn_one_semilinearEvolutionSolutionFun {T : ℝ} (hT : 0 < T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ContDiffOn ℝ 1 (semilinearEvolutionSolutionFun hT.le hH v hg) (Icc 0 T) :=
  (isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT.le hH v hg).contDiffOn_one hT
    hH.continuous hg

end Existence

/-! ### 3. Closed Subspace Invariance and Projected Collocation Problem -/

section SubspaceAndCollocation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Closed subspace invariance.** If `X` is a closed linear subspace of a Banach space `E` that
contains `v`, is invariant under `H`, and contains `g(t)` for all `t ∈ [0, T]`, then the unique
solution of the semilinear Cauchy problem remains in `X` throughout `[0, T]`. -/
theorem IsSemilinearEvolutionSolution.mem_closed_submodule {T : ℝ} (hT : 0 ≤ T) {H : E → E}
    {L : ℝ≥0} (hH : LipschitzWith L H) {v : E} {g u : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hu : IsSemilinearEvolutionSolution T H v g u) {X : Submodule ℝ E}
    (hX : IsClosed (X : Set E)) (hvX : v ∈ X) (hHX : ∀ x ∈ X, H x ∈ X)
    (hgX : ∀ t ∈ Icc 0 T, g t ∈ X) : ∀ t ∈ Icc 0 T, u t ∈ X := by
  classical
  have : CompleteSpace X := hX.completeSpace_coe
  let HX : X → X := fun x ↦ ⟨H x, hHX x x.property⟩
  have hHX_lip : LipschitzWith L HX := fun x y ↦ hH (x : E) (y : E)
  let vX : X := ⟨v, hvX⟩
  let gX : ℝ → X := fun t ↦ if ht : t ∈ Icc 0 T then ⟨g t, hgX t ht⟩ else 0
  have hgX_coe : ∀ t ∈ Icc 0 T, (gX t : E) = g t := fun t ht ↦ by
    simp only [gX, dite_eq_left, ht]
  have hgX_cont : ContinuousOn gX (Icc 0 T) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_iff_continuous_domRestrict.mp hg).congr (fun t ↦
      (hgX_coe t t.property).symm)
  obtain ⟨uX, huX⟩ := exists_isSemilinearEvolutionSolution hT hHX_lip vX hgX_cont
  let u' : ℝ → E := fun t ↦ (uX t : E)
  have hu' : IsSemilinearEvolutionSolution T H v g u' := by
    refine ⟨continuous_subtypeVal.comp_continuousOn huX.continuousOn, ?_, fun t ht ↦ ?_⟩
    · exact congrArg Subtype.val huX.apply_zero
    · have hval : ((X.subtypeL : X →L[ℝ] E) (-uX t + HX (uX t) + gX t)) =
          -u' t + H (u' t) + g t := by
        simp [u', HX, hgX_coe t ht]
      rw [← hval]
      exact X.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (huX.hasDerivWithinAt ht)
  intro t ht
  rw [hu.eqOn hT hH hg hu' ht]
  exact (uX t).property

/-- The projected collocation solution `u_P ∈ C([0, T], E)` solving the semilinear Cauchy problem
with projected data `(P ∘ H, P v, P ∘ g)`. -/
@[expose] noncomputable def collocationEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) : C(Icc 0 T, E) :=
  semilinearEvolutionSolution hT (P.lipschitzWith.comp hH) (P v)
    (P.continuous.comp_continuousOn hg)

theorem collocationEvolutionSolution_def {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) :
    collocationEvolutionSolution hT hH v hg P =
      semilinearEvolutionSolution hT (P.lipschitzWith.comp hH) (P v)
        (P.continuous.comp_continuousOn hg) :=
  rfl

/-- Extension of `collocationEvolutionSolution` to all of `ℝ` via `Set.projIcc 0 T hT`. -/
@[expose] noncomputable def collocationEvolutionSolutionFun {T : ℝ} (hT : 0 ≤ T) {H : E → E}
    {L : ℝ≥0} (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) (t : ℝ) : E :=
  collocationEvolutionSolution hT hH v hg P (Set.projIcc 0 T hT t)

theorem collocationEvolutionSolutionFun_def {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) (t : ℝ) :
    collocationEvolutionSolutionFun hT hH v hg P t =
      collocationEvolutionSolution hT hH v hg P (Set.projIcc 0 T hT t) :=
  rfl

@[simp, grind =]
theorem collocationEvolutionSolutionFun_coe {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) (t : Icc 0 T) :
    collocationEvolutionSolutionFun hT hH v hg P (t : ℝ) =
      collocationEvolutionSolution hT hH v hg P t := by
  simp [collocationEvolutionSolutionFun, Set.projIcc_of_mem hT t.property]

/-- The collocation trajectory solves the projected semilinear Cauchy problem on `[0, T]`. -/
theorem isSemilinearEvolutionSolution_collocationEvolutionSolutionFun {T : ℝ} (hT : 0 ≤ T)
    {H : E → E} {L : ℝ≥0} (hH : LipschitzWith L H) (v : E) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (P : E →L[ℝ] E) :
    IsSemilinearEvolutionSolution T (P ∘ H) (P v) (P ∘ g)
      (collocationEvolutionSolutionFun hT hH v hg P) :=
  isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT (P.lipschitzWith.comp hH) (P v)
    (P.continuous.comp_continuousOn hg)

@[simp]
theorem collocationEvolutionSolution_zero {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) :
    collocationEvolutionSolution hT hH v hg P ⟨0, left_mem_Icc.mpr hT⟩ = P v :=
  semilinearEvolutionSolution_zero hT (P.lipschitzWith.comp hH) (P v)
    (P.continuous.comp_continuousOn hg)

/-- When `P` is a continuous linear projection (`P ∘ P = P`), the collocation solution stays in the
fixed-point range of `P` on `[0, T]`. -/
theorem collocationEvolutionSolutionFun_apply_fixed {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {P : E →L[ℝ] E} (hP : P.comp P = P) :
    ∀ t ∈ Icc 0 T,
      P (collocationEvolutionSolutionFun hT hH v hg P t) =
        collocationEvolutionSolutionFun hT hH v hg P t := by
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P
  have hQ_apply : ∀ x, Q x = 0 ↔ P x = x := fun x ↦ by
    change x - P x = 0 ↔ P x = x
    rw [sub_eq_zero, eq_comm]
  have hP_idem : ∀ x, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP x
  have hsol := isSemilinearEvolutionSolution_collocationEvolutionSolutionFun hT hH v hg P
  have hmem := hsol.mem_closed_submodule hT (P.lipschitzWith.comp hH)
    (P.continuous.comp_continuousOn hg) (X := LinearMap.ker Q.toLinearMap)
    (ContinuousLinearMap.isClosed_ker Q)
    (by simp [LinearMap.mem_ker, hQ_apply, hP_idem])
    (fun x _ ↦ by simp [LinearMap.mem_ker, hQ_apply, hP_idem])
    (fun t _ ↦ by simp [LinearMap.mem_ker, hQ_apply, hP_idem])
  intro t ht
  exact (hQ_apply _).mp (hmem t ht)

/-- Pointwise fixed-point invariance of `collocationEvolutionSolution` for an idempotent bounded
linear projection `P`. -/
theorem collocationEvolutionSolution_apply_fixed {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {P : E →L[ℝ] E} (hP : P.comp P = P) (t : Icc 0 T) :
    P (collocationEvolutionSolution hT hH v hg P t) =
      collocationEvolutionSolution hT hH v hg P t := by
  simpa using collocationEvolutionSolutionFun_apply_fixed hT hH v hg hP (t : ℝ) t.property

end SubspaceAndCollocation

/-! ### 4. Quasi-Optimality, Uniform Convergence, and Perturbation Bounds -/

section ConvergenceAndPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shared Duhamel–Grönwall estimate: if `f` and `h` are continuous on `[0, T]` and satisfy
`f(t) = ∫₀ᵗ e^{-(t - s)} h(s) ds` with `‖h(s)‖ ≤ A + K ‖f(s)‖` for `s ∈ [0, T]` (`A, K ≥ 0`), then
`‖f(t)‖ ≤ A T exp(K T)` for all `t ∈ [0, T]`. -/
private lemma norm_le_of_duhamel_integral_bound {T A K : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {f h : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hduhamel : ∀ t ∈ Icc 0 T, f t = ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • h s)
    (hbound : ∀ s ∈ Icc 0 T, ‖h s‖ ≤ A + K * ‖f s‖) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ A * T * Real.exp (K * T) := by
  have hφ : ContinuousOn (fun t ↦ ‖f t‖) (Icc 0 T) := hf.norm
  have hgron : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ A * T + K * ∫ s in (0 : ℝ)..t, ‖f s‖ := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    have hint_lh : IntervalIntegrable (fun s ↦ ‖Real.exp (-(t - s)) • h s‖) volume 0 t :=
      (hexp_cont.continuousOn.smul (hh.mono hsub)).norm.intervalIntegrable_of_Icc ht.1
    have hbd_cont : ContinuousOn (fun s ↦ A + K * ‖f s‖) (Icc 0 t) :=
      continuousOn_const.add (continuousOn_const.mul (hφ.mono hsub))
    calc ‖f t‖
        = ‖∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • h s‖ := by rw [hduhamel t ht]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖Real.exp (-(t - s)) • h s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (A + K * ‖f s‖) := by
          refine intervalIntegral.integral_mono_on ht.1 hint_lh
            (hbd_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
          calc Real.exp (-(t - s)) * ‖h s‖
              ≤ 1 * ‖h s‖ := by gcongr
            _ = ‖h s‖ := one_mul _
            _ ≤ A + K * ‖f s‖ := hbound s (hsub hs)
      _ = (∫ _ in (0 : ℝ)..t, A) + ∫ s in (0 : ℝ)..t, K * ‖f s‖ :=
          intervalIntegral.integral_add intervalIntegrable_const
            ((continuousOn_const.mul (hφ.mono hsub)).intervalIntegrable_of_Icc ht.1)
      _ = A * t + K * ∫ s in (0 : ℝ)..t, ‖f s‖ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul, mul_comm t A]
      _ ≤ A * T + K * ∫ s in (0 : ℝ)..t, ‖f s‖ := by
          have htT : t ≤ T := ht.2
          gcongr
  intro t ht
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc hK
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hgron) ht (hgron t ht)
  simp only [sub_zero] at hle
  calc ‖f t‖
      ≤ (A * T) * Real.exp (K * t) := hle
    _ ≤ (A * T) * Real.exp (K * T) := by
        gcongr
        exact ht.2

variable [CompleteSpace E]

/-- **Projected-error Grönwall estimate.** The distance between the projected exact solution
`P ∘ u` and the collocation solution `u_P` is controlled by the projection error `‖u - P ∘ u‖`. -/
theorem norm_compLeftContinuous_sub_collocationEvolutionSolution_le {T : ℝ} (hT : 0 ≤ T)
    {H : E → E} {L : ℝ≥0} (hH : LipschitzWith L H) (v : E) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (P : E →L[ℝ] E) :
    ‖P.compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg) -
        collocationEvolutionSolution hT hH v hg P‖ ≤
      (‖P‖ * (L : ℝ) * T * Real.exp (‖P‖ * (L : ℝ) * T)) *
        ‖semilinearEvolutionSolution hT hH v hg -
          P.compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ := by
  set u := semilinearEvolutionSolution hT hH v hg
  set uFun := semilinearEvolutionSolutionFun hT hH v hg
  set uP := collocationEvolutionSolution hT hH v hg P
  set uPFun := collocationEvolutionSolutionFun hT hH v hg P
  set Pu := P.compLeftContinuous ℝ (Icc 0 T) u
  set K : ℝ := ‖P‖ * (L : ℝ)
  have hu_sol := isSemilinearEvolutionSolution_semilinearEvolutionSolutionFun hT hH v hg
  have huP_sol := isSemilinearEvolutionSolution_collocationEvolutionSolutionFun hT hH v hg P
  have hdu_all := (isSemilinearEvolutionSolution_iff_duhamel hT hH.continuous hg).mp hu_sol
  have hduP_all :=
    (isSemilinearEvolutionSolution_iff_duhamel hT (P.continuous.comp hH.continuous)
      (P.continuous.comp_continuousOn hg)).mp huP_sol
  have hf_cont : ContinuousOn (fun t ↦ P (uFun t) - uPFun t) (Icc 0 T) :=
    (P.continuous.comp_continuousOn hu_sol.continuousOn).sub huP_sol.continuousOn
  have hh_cont : ContinuousOn (fun s ↦ P (H (uFun s) - H (uPFun s))) (Icc 0 T) :=
    P.continuous.comp_continuousOn
      ((hH.continuous.comp_continuousOn hu_sol.continuousOn).sub
        (hH.continuous.comp_continuousOn huP_sol.continuousOn))
  have hduhamel : ∀ t ∈ Icc 0 T,
      P (uFun t) - uPFun t =
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • P (H (uFun s) - H (uPFun s)) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    have hf₁_cont : ContinuousOn (fun s ↦ Real.exp (-(t - s)) • (H (uFun s) + g s)) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((hH.continuous.comp_continuousOn hu_sol.continuousOn).add hg)).mono hsub
    have hPf₁_cont : ContinuousOn
        (fun s ↦ Real.exp (-(t - s)) • (P (H (uFun s)) + P (g s))) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((P.continuous.comp_continuousOn (hH.continuous.comp_continuousOn hu_sol.continuousOn)).add
          (P.continuous.comp_continuousOn hg))).mono hsub
    have hf₂_cont : ContinuousOn
        (fun s ↦ Real.exp (-(t - s)) • (P (H (uPFun s)) + P (g s))) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((P.continuous.comp_continuousOn
          (hH.continuous.comp_continuousOn huP_sol.continuousOn)).add
          (P.continuous.comp_continuousOn hg))).mono hsub
    have hPdu : P (uFun t) = Real.exp (-t) • P v +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (P (H (uFun s)) + P (g s)) := by
      have h1 := congrArg P (hdu_all.2 t ht)
      rw [map_add, map_smul,
        ← P.intervalIntegral_comp_comm (hf₁_cont.intervalIntegrable_of_Icc ht.1)] at h1
      refine h1.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [map_smul, map_add]
    have huP_eq : uPFun t = Real.exp (-t) • P v +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (P (H (uPFun s)) + P (g s)) :=
      hduP_all.2 t ht
    rw [hPdu, huP_eq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hPf₁_cont.intervalIntegrable_of_Icc ht.1)
        (hf₂_cont.intervalIntegrable_of_Icc ht.1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub]
  have hbound : ∀ s ∈ Icc 0 T,
      ‖P (H (uFun s) - H (uPFun s))‖ ≤ K * ‖u - Pu‖ + K * ‖P (uFun s) - uPFun s‖ := by
    intro s hsT
    have h1 : ‖uFun s - P (uFun s)‖ ≤ ‖u - Pu‖ := by
      have hu_s : uFun s = u ⟨s, hsT⟩ := semilinearEvolutionSolutionFun_of_mem hT hH v hg hsT
      have heval : (u - Pu) ⟨s, hsT⟩ = uFun s - P (uFun s) := by
        change u ⟨s, hsT⟩ - P (u ⟨s, hsT⟩) = uFun s - P (uFun s)
        rw [hu_s]
      rw [← heval]
      exact (u - Pu).norm_coe_le_norm ⟨s, hsT⟩
    have htri : ‖uFun s - uPFun s‖ ≤ ‖u - Pu‖ + ‖P (uFun s) - uPFun s‖ := by
      calc ‖uFun s - uPFun s‖
          = ‖(uFun s - P (uFun s)) + (P (uFun s) - uPFun s)‖ := by abel_nf
        _ ≤ ‖uFun s - P (uFun s)‖ + ‖P (uFun s) - uPFun s‖ := norm_add_le _ _
        _ ≤ ‖u - Pu‖ + ‖P (uFun s) - uPFun s‖ := by gcongr
    calc ‖P (H (uFun s) - H (uPFun s))‖
        ≤ ‖P‖ * ‖H (uFun s) - H (uPFun s)‖ := P.le_opNorm _
      _ ≤ ‖P‖ * ((L : ℝ) * ‖uFun s - uPFun s‖) := by gcongr; exact hH.norm_sub_le _ _
      _ = K * ‖uFun s - uPFun s‖ := by ring
      _ ≤ K * (‖u - Pu‖ + ‖P (uFun s) - uPFun s‖) := by gcongr
      _ = K * ‖u - Pu‖ + K * ‖P (uFun s) - uPFun s‖ := by ring
  have hmain := norm_le_of_duhamel_integral_bound hT (by positivity : 0 ≤ K * ‖u - Pu‖)
    (by positivity : 0 ≤ K) hf_cont hh_cont hduhamel hbound
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hu_t : uFun (t : ℝ) = u t := semilinearEvolutionSolutionFun_coe hT hH v hg t
  have huP_t : uPFun (t : ℝ) = uP t := collocationEvolutionSolutionFun_coe hT hH v hg P t
  have hval : (Pu - uP) t = P (uFun (t : ℝ)) - uPFun (t : ℝ) := by
    change P (u t) - uP t = P (uFun (t : ℝ)) - uPFun (t : ℝ)
    rw [hu_t, huP_t]
  rw [hval]
  exact (hmain (t : ℝ) t.property).trans_eq (by ring)

/-- **Single-projector upper quasi-optimality bound.** The collocation error `‖u - u_P‖` is
controlled by the projection error `‖u - P ∘ u‖` with an explicit constant depending only on
`‖P‖`, `L`, and `T`. -/
theorem norm_sub_collocationEvolutionSolution_le {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (P : E →L[ℝ] E) :
    ‖semilinearEvolutionSolution hT hH v hg - collocationEvolutionSolution hT hH v hg P‖ ≤
      (1 + ‖P‖ * (L : ℝ) * T * Real.exp (‖P‖ * (L : ℝ) * T)) *
        ‖semilinearEvolutionSolution hT hH v hg -
          P.compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ := by
  set u := semilinearEvolutionSolution hT hH v hg
  set uP := collocationEvolutionSolution hT hH v hg P
  set Pu := P.compLeftContinuous ℝ (Icc 0 T) u
  have hsplit : u - uP = (u - Pu) + (Pu - uP) := by abel
  calc ‖u - uP‖
      = ‖(u - Pu) + (Pu - uP)‖ := by rw [hsplit]
    _ ≤ ‖u - Pu‖ + ‖Pu - uP‖ := norm_add_le _ _
    _ ≤ ‖u - Pu‖ + (‖P‖ * (L : ℝ) * T * Real.exp (‖P‖ * (L : ℝ) * T)) * ‖u - Pu‖ := by
        gcongr
        exact norm_compLeftContinuous_sub_collocationEvolutionSolution_le hT hH v hg P
    _ = (1 + ‖P‖ * (L : ℝ) * T * Real.exp (‖P‖ * (L : ℝ) * T)) * ‖u - Pu‖ := by ring

/-- **Single-projector lower quasi-optimality bound.** When `P` is a bounded linear projection
(`P ∘ P = P`), the collocation error `‖u - u_P‖` dominates `(1 + ‖P‖)⁻¹ ‖u - P ∘ u‖`. -/
theorem le_norm_sub_collocationEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {P : E →L[ℝ] E} (hP : P.comp P = P) :
    (1 + ‖P‖)⁻¹ *
        ‖semilinearEvolutionSolution hT hH v hg -
          P.compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ ≤
      ‖semilinearEvolutionSolution hT hH v hg - collocationEvolutionSolution hT hH v hg P‖ := by
  set u := semilinearEvolutionSolution hT hH v hg
  set uP := collocationEvolutionSolution hT hH v hg P
  set Pu := P.compLeftContinuous ℝ (Icc 0 T) u
  have hpos : 0 < 1 + ‖P‖ := by positivity
  rw [inv_mul_le_iff₀ hpos, ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hfix : P (uP t) = uP t := collocationEvolutionSolution_apply_fixed hT hH v hg hP t
  have hid : (u - Pu) t = (u t - uP t) - P (u t - uP t) := by
    change u t - P (u t) = (u t - uP t) - P (u t - uP t)
    rw [map_sub, hfix]
    abel
  calc ‖(u - Pu) t‖
      = ‖(u t - uP t) - P (u t - uP t)‖ := by rw [hid]
    _ ≤ ‖u t - uP t‖ + ‖P (u t - uP t)‖ := norm_sub_le _ _
    _ ≤ ‖u t - uP t‖ + ‖P‖ * ‖u t - uP t‖ := by gcongr; exact P.le_opNorm _
    _ = (1 + ‖P‖) * ‖(u - uP) t‖ := by simp [add_mul]
    _ ≤ (1 + ‖P‖) * ‖u - uP‖ := by gcongr; exact (u - uP).norm_coe_le_norm t

/-- **Uniform boundedness from strong pointwise convergence.** If a sequence of bounded linear
operators `P n : E →L[ℝ] E` on a Banach space converges pointwise to the identity, then their
operator norms are uniformly bounded (`banach_steinhaus`). -/
theorem exists_norm_le_of_tendsto_pointwise {P : ℕ → E →L[ℝ] E}
    (hP : ∀ x : E, Tendsto (fun n ↦ P n x) atTop (𝓝 x)) :
    ∃ C ≥ 0, ∀ n, ‖P n‖ ≤ C := by
  have hpt : ∀ x : E, ∃ C, ∀ n, ‖P n x‖ ≤ C := by
    intro x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hP x) 1 zero_lt_one
    refine ⟨max (‖x‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n ↦ ‖P n x‖)), ?_⟩
    intro n
    by_cases hn : N ≤ n
    · have hdist := (hN n hn).le
      rw [dist_eq_norm] at hdist
      have htri : ‖P n x‖ ≤ ‖x‖ + ‖P n x - x‖ := norm_le_insert' (P n x) x
      exact le_trans (by linarith) (le_max_left _ _)
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (f := fun k ↦ ‖P k x‖) hmem) (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨max C 0, le_max_right _ _, fun n ↦ (hC n).trans (le_max_left _ _)⟩

/-- **Uniform convergence on compact trajectories.** If `P n → id` pointwise on a Banach space
`E`, then `‖u - P n ∘ u‖ → 0` in `C([0, T], E)` for every continuous trajectory
`u : C([0, T], E)`. -/
theorem tendsto_norm_sub_compLeftContinuous {T : ℝ} {P : ℕ → E →L[ℝ] E}
    (hP : ∀ x : E, Tendsto (fun n ↦ P n x) atTop (𝓝 x)) (u : C(Icc 0 T, E)) :
    Tendsto (fun n ↦ ‖u - (P n).compLeftContinuous ℝ (Icc 0 T) u‖) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_tendsto_pointwise hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (C + 2))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hcomp : IsCompact (Set.range u) := isCompact_range u.continuous
  obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover
    (fun y : E ↦ Metric.ball y δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hF_ev : ∀ᶠ n in atTop, ∀ y ∈ F, ‖y - P n y‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro y _
    obtain ⟨Ny, hNy⟩ := Metric.tendsto_atTop.mp (hP y) (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨Ny, fun n hn ↦ ?_⟩
    have hdist := hNy n hn
    rwa [dist_eq_norm, norm_sub_rev] at hdist
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hF_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ContinuousMap.norm_lt_iff _ hε]
  intro t
  have hmem : u t ∈ ⋃ y ∈ F, Metric.ball y δ := hFcov (Set.mem_range_self t)
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hmem
  obtain ⟨y, hyF, hyδ⟩ := hmem
  have hsplit : u t - P n (u t) = (u t - y) + (y - P n y) + P n (y - u t) := by
    rw [map_sub]
    abel
  have hstep : ‖u t - P n (u t)‖ ≤ (1 + C) * ‖u t - y‖ + ‖y - P n y‖ := by
    calc ‖u t - P n (u t)‖
        = ‖((u t - y) + (y - P n y)) + P n (y - u t)‖ := by rw [hsplit]
      _ ≤ ‖(u t - y) + (y - P n y)‖ + ‖P n (y - u t)‖ := norm_add_le _ _
      _ ≤ (‖u t - y‖ + ‖y - P n y‖) + ‖P n‖ * ‖y - u t‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact (P n).le_opNorm _
      _ ≤ (‖u t - y‖ + ‖y - P n y‖) + C * ‖u t - y‖ := by
          rw [norm_sub_rev y (u t)]
          gcongr
          exact hC n
      _ = (1 + C) * ‖u t - y‖ + ‖y - P n y‖ := by ring
  have h1 : (1 + C) * ‖u t - y‖ < ε / 2 := by
    calc (1 + C) * ‖u t - y‖
        ≤ (C + 2) * ‖u t - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 2) * δ := mul_lt_mul_of_pos_left hyδ (by linarith)
      _ = ε / 2 := by dsimp [δ]; field_simp
  have h2 : ‖y - P n y‖ < ε / 2 := hN n hn y hyF
  change ‖u t - P n (u t)‖ < ε
  linarith

/-- **Avitabile's uniform convergence theorem for collocation.** If `P n → id` pointwise on a
Banach space `E`, then the collocation solutions `u_n` converge uniformly on `[0, T]` to the exact
solution `u`. -/
theorem tendsto_collocationEvolutionSolution {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {P : ℕ → E →L[ℝ] E} (hP : ∀ x : E, Tendsto (fun n ↦ P n x) atTop (𝓝 x)) :
    Tendsto
      (fun n ↦ ‖semilinearEvolutionSolution hT hH v hg -
        collocationEvolutionSolution hT hH v hg (P n)‖)
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_tendsto_pointwise hP
  set u := semilinearEvolutionSolution hT hH v hg
  let M : ℝ := 1 + C * (L : ℝ) * T * Real.exp (C * (L : ℝ) * T)
  have hproj := tendsto_norm_sub_compLeftContinuous hP u
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hproj.const_mul M)
  have hMn : 1 + ‖P n‖ * (L : ℝ) * T * Real.exp (‖P n‖ * (L : ℝ) * T) ≤ M := by
    dsimp [M]
    gcongr
    · exact hC n
    · exact hC n
  exact (norm_sub_collocationEvolutionSolution_le hT hH v hg (P n)).trans
    (mul_le_mul_of_nonneg_right hMn (norm_nonneg _))

/-- **Two-sided uniform quasi-optimality bounds.** For a pointwise strongly convergent sequence of
bounded linear projections `P n` (`P n ∘ P n = P n`), there exist uniform constants `m, M > 0`
such that `m ‖u - P n ∘ u‖ ≤ ‖u - u_n‖ ≤ M ‖u - P n ∘ u‖` for all `n`. -/
theorem exists_pos_quasiOptimality_bounds {T : ℝ} (hT : 0 ≤ T) {H : E → E} {L : ℝ≥0}
    (hH : LipschitzWith L H) (v : E) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {P : ℕ → E →L[ℝ] E} (hP_idem : ∀ n, (P n).comp (P n) = P n)
    (hP : ∀ x : E, Tendsto (fun n ↦ P n x) atTop (𝓝 x)) :
    ∃ m > 0, ∃ M > 0, ∀ n,
      m * ‖semilinearEvolutionSolution hT hH v hg -
          (P n).compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ ≤
        ‖semilinearEvolutionSolution hT hH v hg -
          collocationEvolutionSolution hT hH v hg (P n)‖ ∧
      ‖semilinearEvolutionSolution hT hH v hg -
          collocationEvolutionSolution hT hH v hg (P n)‖ ≤
        M * ‖semilinearEvolutionSolution hT hH v hg -
          (P n).compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_tendsto_pointwise hP
  refine ⟨(1 + C)⁻¹, by positivity, 1 + C * (L : ℝ) * T * Real.exp (C * (L : ℝ) * T),
    by positivity, fun n ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_norm_sub_collocationEvolutionSolution hT hH v hg (hP_idem n))
    gcongr
    exact hC n
  · refine (norm_sub_collocationEvolutionSolution_le hT hH v hg (P n)).trans ?_
    gcongr
    · exact hC n
    · exact hC n

/-- **Grönwall perturbation bound for approximate nonlinearities.** Comparing the collocation
solution `u_P` (for `P ∘ H`) and the perturbed collocation solution `ũ` (for `P ∘ H̃`, where
`H̃` is `L̃`-Lipschitz), the uniform error `‖u_P - ũ‖` is bounded by
`T exp (‖P‖ L̃ T) ‖P ∘ H ∘ u_P - P ∘ H̃ ∘ u_P‖`. -/
theorem norm_sub_perturbedCollocationSolution_le {T : ℝ} (hT : 0 ≤ T) {H Htilde : E → E}
    {L Ltilde : ℝ≥0} (hH : LipschitzWith L H) (hHtilde : LipschitzWith Ltilde Htilde) (v : E)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (P : E →L[ℝ] E) :
    ‖collocationEvolutionSolution hT hH v hg P -
        collocationEvolutionSolution hT hHtilde v hg P‖ ≤
      (T * Real.exp (‖P‖ * (Ltilde : ℝ) * T)) *
        ‖P.compLeftContinuous ℝ (Icc 0 T)
            ((ContinuousMap.mk H hH.continuous).comp (collocationEvolutionSolution hT hH v hg P)) -
          P.compLeftContinuous ℝ (Icc 0 T)
            ((ContinuousMap.mk Htilde hHtilde.continuous).comp
              (collocationEvolutionSolution hT hH v hg P))‖ := by
  set uP := collocationEvolutionSolution hT hH v hg P
  set uPFun := collocationEvolutionSolutionFun hT hH v hg P
  set uT := collocationEvolutionSolution hT hHtilde v hg P
  set uTFun := collocationEvolutionSolutionFun hT hHtilde v hg P
  set res : C(Icc 0 T, E) :=
    P.compLeftContinuous ℝ (Icc 0 T) ((ContinuousMap.mk H hH.continuous).comp uP) -
      P.compLeftContinuous ℝ (Icc 0 T) ((ContinuousMap.mk Htilde hHtilde.continuous).comp uP)
  set K : ℝ := ‖P‖ * (Ltilde : ℝ)
  have huP_sol := isSemilinearEvolutionSolution_collocationEvolutionSolutionFun hT hH v hg P
  have huT_sol := isSemilinearEvolutionSolution_collocationEvolutionSolutionFun hT hHtilde v hg P
  have hduP_all :=
    (isSemilinearEvolutionSolution_iff_duhamel hT (P.continuous.comp hH.continuous)
      (P.continuous.comp_continuousOn hg)).mp huP_sol
  have hduT_all :=
    (isSemilinearEvolutionSolution_iff_duhamel hT (P.continuous.comp hHtilde.continuous)
      (P.continuous.comp_continuousOn hg)).mp huT_sol
  have hf_cont : ContinuousOn (fun t ↦ uPFun t - uTFun t) (Icc 0 T) :=
    huP_sol.continuousOn.sub huT_sol.continuousOn
  have hh_cont : ContinuousOn (fun s ↦ P (H (uPFun s)) - P (Htilde (uTFun s))) (Icc 0 T) :=
    (P.continuous.comp_continuousOn (hH.continuous.comp_continuousOn huP_sol.continuousOn)).sub
      (P.continuous.comp_continuousOn (hHtilde.continuous.comp_continuousOn huT_sol.continuousOn))
  have hduhamel : ∀ t ∈ Icc 0 T,
      uPFun t - uTFun t =
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (P (H (uPFun s)) - P (Htilde (uTFun s))) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
    have hf₁_cont : ContinuousOn
        (fun s ↦ Real.exp (-(t - s)) • (P (H (uPFun s)) + P (g s))) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((P.continuous.comp_continuousOn
          (hH.continuous.comp_continuousOn huP_sol.continuousOn)).add
          (P.continuous.comp_continuousOn hg))).mono hsub
    have hf₂_cont : ContinuousOn
        (fun s ↦ Real.exp (-(t - s)) • (P (Htilde (uTFun s)) + P (g s))) (Icc 0 t) :=
      (hexp_cont.continuousOn.smul
        ((P.continuous.comp_continuousOn
          (hHtilde.continuous.comp_continuousOn huT_sol.continuousOn)).add
          (P.continuous.comp_continuousOn hg))).mono hsub
    have h1 : uPFun t = Real.exp (-t) • P v +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (P (H (uPFun s)) + P (g s)) :=
      hduP_all.2 t ht
    have h2 : uTFun t = Real.exp (-t) • P v +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • (P (Htilde (uTFun s)) + P (g s)) :=
      hduT_all.2 t ht
    rw [h1, h2, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable_of_Icc ht.1)
        (hf₂_cont.intervalIntegrable_of_Icc ht.1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← smul_sub, add_sub_add_right_eq_sub]
  have hbound : ∀ s ∈ Icc 0 T,
      ‖P (H (uPFun s)) - P (Htilde (uTFun s))‖ ≤ ‖res‖ + K * ‖uPFun s - uTFun s‖ := by
    intro s hsT
    have hres_s : ‖P (H (uPFun s)) - P (Htilde (uPFun s))‖ ≤ ‖res‖ := by
      have huP_s : uPFun s = uP ⟨s, hsT⟩ :=
        collocationEvolutionSolutionFun_coe hT hH v hg P ⟨s, hsT⟩
      have heval : res ⟨s, hsT⟩ = P (H (uPFun s)) - P (Htilde (uPFun s)) := by
        change P (H (uP ⟨s, hsT⟩)) - P (Htilde (uP ⟨s, hsT⟩)) =
          P (H (uPFun s)) - P (Htilde (uPFun s))
        rw [huP_s]
      rw [← heval]
      exact res.norm_coe_le_norm ⟨s, hsT⟩
    have hsplit : P (H (uPFun s)) - P (Htilde (uTFun s)) =
        (P (H (uPFun s)) - P (Htilde (uPFun s))) + P (Htilde (uPFun s) - Htilde (uTFun s)) := by
      rw [map_sub]
      abel
    calc ‖P (H (uPFun s)) - P (Htilde (uTFun s))‖
        = ‖(P (H (uPFun s)) - P (Htilde (uPFun s))) +
              P (Htilde (uPFun s) - Htilde (uTFun s))‖ := by rw [hsplit]
      _ ≤ ‖P (H (uPFun s)) - P (Htilde (uPFun s))‖ +
            ‖P (Htilde (uPFun s) - Htilde (uTFun s))‖ := norm_add_le _ _
      _ ≤ ‖res‖ + ‖P‖ * ‖Htilde (uPFun s) - Htilde (uTFun s)‖ := by gcongr; exact P.le_opNorm _
      _ ≤ ‖res‖ + ‖P‖ * ((Ltilde : ℝ) * ‖uPFun s - uTFun s‖) := by
          gcongr; exact hHtilde.norm_sub_le _ _
      _ = ‖res‖ + K * ‖uPFun s - uTFun s‖ := by ring
  have hmain := norm_le_of_duhamel_integral_bound hT (norm_nonneg res) (by positivity : 0 ≤ K)
    hf_cont hh_cont hduhamel hbound
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hval : (uP - uT) t = uPFun (t : ℝ) - uTFun (t : ℝ) := by simp [uP, uT, uPFun, uTFun]
  rw [hval]
  exact (hmain (t : ℝ) t.property).trans_eq (by ring)

/-- **Total error bound for perturbed collocation** combining the projection quasi-optimality bound
and the Grönwall nonlinearity perturbation bound via the triangle inequality. -/
theorem norm_sub_perturbedCollocationSolution_le_add {T : ℝ} (hT : 0 ≤ T) {H Htilde : E → E}
    {L Ltilde : ℝ≥0} (hH : LipschitzWith L H) (hHtilde : LipschitzWith Ltilde Htilde) (v : E)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (P : E →L[ℝ] E) :
    ‖semilinearEvolutionSolution hT hH v hg -
        collocationEvolutionSolution hT hHtilde v hg P‖ ≤
      (1 + ‖P‖ * (L : ℝ) * T * Real.exp (‖P‖ * (L : ℝ) * T)) *
          ‖semilinearEvolutionSolution hT hH v hg -
            P.compLeftContinuous ℝ (Icc 0 T) (semilinearEvolutionSolution hT hH v hg)‖ +
        (T * Real.exp (‖P‖ * (Ltilde : ℝ) * T)) *
          ‖P.compLeftContinuous ℝ (Icc 0 T)
              ((ContinuousMap.mk H hH.continuous).comp
                (collocationEvolutionSolution hT hH v hg P)) -
            P.compLeftContinuous ℝ (Icc 0 T)
              ((ContinuousMap.mk Htilde hHtilde.continuous).comp
                (collocationEvolutionSolution hT hH v hg P))‖ := by
  set u := semilinearEvolutionSolution hT hH v hg
  set uP := collocationEvolutionSolution hT hH v hg P
  set uT := collocationEvolutionSolution hT hHtilde v hg P
  have hsplit : u - uT = (u - uP) + (uP - uT) := by abel
  calc ‖u - uT‖
      = ‖(u - uP) + (uP - uT)‖ := by rw [hsplit]
    _ ≤ ‖u - uP‖ + ‖uP - uT‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
        (norm_sub_collocationEvolutionSolution_le hT hH v hg P)
        (norm_sub_perturbedCollocationSolution_le hT hH hHtilde v hg P)

end ConvergenceAndPerturbation

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial positive witness on `ℝ`: `t ↦ exp (-t)` solves the homogeneous semilinear Cauchy
problem `u' = -u` with `u(0) = 1` on `[0, T]` for every `T : ℝ`. -/
theorem isSemilinearEvolutionSolution_exp_neg_real (T : ℝ) :
    IsSemilinearEvolutionSolution T (fun _ : ℝ ↦ (0 : ℝ)) 1 (fun _ ↦ 0)
      (fun t ↦ Real.exp (-t)) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, by simp, fun t _ ↦ ?_⟩
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  simpa using h1.hasDerivWithinAt (s := Icc 0 T)

/-- Nontrivial negative witness on `ℝ`: the constant curve `1` does not solve `u' = -u`, `u(0) = 1`
on `[0, 1]`. -/
theorem not_isSemilinearEvolutionSolution_const_one_real :
    ¬ IsSemilinearEvolutionSolution 1 (fun _ : ℝ ↦ (0 : ℝ)) 1 (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro h
  have hd₁ : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (-1 + 0 + 0) (Icc (0 : ℝ) 1) 0 :=
    h.hasDerivWithinAt ⟨le_rfl, zero_le_one⟩
  have hd₂ : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Icc (0 : ℝ) 1) 0 :=
    hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (1 : ℝ)
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  have heq : (-1 + 0 + 0 : ℝ) = 0 := by
    rw [← hd₁.derivWithin huniq, hd₂.derivWithin huniq]
  norm_num at heq

end Witnesses

end IntegralEquation
